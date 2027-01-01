#!/bin/sh
# Multi-Target Native Backend Phase 3B Verification & Differential Oracle Suite
# (Windows x86_64 PE/COFF `.obj` + Win64 ABI)
#
#   Part A (all hosts: macOS arm64, Linux arm64/x86_64, Windows x86_64):
#     1. Cross-target PE/COFF (`IMAGE_FILE_MACHINE_AMD64`, `0x8664`) binary structure,
#        `.text`/`.rdata`/`.data`/`.bss`/`.CRT$XCU`, `IMAGE_REL_AMD64_REL32`/`ADDR64`,
#        18-byte symbol records (inline `<=8B` & COFF string table `>8B`), `__chkstk`
#        large-frame stack probe, callee-saved `movaps` XMM6..XMM15, plus `llvm-readobj`
#        and `llvm-objdump` validation.
#     2. Verbatim cold Z3 (`--no-cache`) negative mutation checks for all Phase 3B
#        verified kernels (when `z3` is available on the host).
#   Part B (Windows x86_64 native runner):
#     Full end-to-end compile + link + execute differential oracle (`--backend=native`
#     vs LLVM `-O0`) covering arithmetic/`INT_MIN/-1`, IEEE floats/NaN/XMM6..XMM15
#     preservation, 20-arg stack spills + RC zero-leak, Win64 C ABI structs (1/2/3/4/8/
#     12/16/24B + `sret` in `rcx`/`rax` + variadic float dual-pass + callbacks + `Cell`
#     out-params), `>4KB` stack frame `__chkstk`, `.CRT$XCU` static init + `--no-main`/
#     `--boot-sym`/`.a` archive, `std.conc`/L3 effects, `std.simd`, and multi-CGU cache.

set -eu

UNAME_S="$(uname -s)"
UNAME_M="$(uname -m)"
IS_WIN=0
EXE_EXT=""
if [ "${OS:-}" = "Windows_NT" ] || case "$UNAME_S" in MINGW*|MSYS*|CYGWIN*) true ;; *) false ;; esac; then
    IS_WIN=1
    EXE_EXT=".exe"
elif [ "$UNAME_S" = "Darwin" ]; then
    export MACOSX_DEPLOYMENT_TARGET=14.0
fi

if command -v python3 >/dev/null 2>&1 && python3 --version >/dev/null 2>&1; then
    PYTHON="python3"
else
    PYTHON="python"
fi

SIDRA_IN="${SIDRA_BIN:-./build/sidra${EXE_EXT}}"
if [ -n "${SIDRA_RUNTIME:-}" ]; then
    RUNTIME_IN="$SIDRA_RUNTIME"
elif [ -f "./build/libsidra_runtime.a" ]; then
    RUNTIME_IN="./build/libsidra_runtime.a"
else
    RUNTIME_IN="$HOME/.sidra/lib/libsidra_runtime.a"
fi
SIDRA="$(cd "$(dirname "$SIDRA_IN")" && pwd)/$(basename "$SIDRA_IN")"
RUNTIME="$(cd "$(dirname "$RUNTIME_IN")" && pwd)/$(basename "$RUNTIME_IN")"
CC="${CC:-clang}"

TMPDIR_P3B="$(mktemp -d "${TMPDIR:-/tmp}/sidra_native_p3b.XXXXXX")"
if [ "$IS_WIN" -eq 1 ] && command -v cygpath >/dev/null 2>&1; then
    TMPDIR_P3B="$(cygpath -m "$TMPDIR_P3B")"
    SIDRA="$(cygpath -m "$SIDRA")"
    RUNTIME="$(cygpath -m "$RUNTIME")"
fi
trap 'rm -rf "$TMPDIR_P3B"' EXIT

PASS=0
FAIL=0

run_oracle() {
    name="$1"
    src="$TMPDIR_P3B/${name}.sdr"
    bin_llvm="$TMPDIR_P3B/${name}_llvm${EXE_EXT}"
    bin_nat="$TMPDIR_P3B/${name}_nat${EXE_EXT}"
    out_llvm="$TMPDIR_P3B/${name}_llvm.out"
    out_nat="$TMPDIR_P3B/${name}_nat.out"

    cat > "$src"

    if ! "$SIDRA" build --no-project --no-cache -O0 --runtime "$RUNTIME" -o "$bin_llvm" "$src" >/dev/null 2>"$TMPDIR_P3B/${name}_llvm.err"; then
        echo "[FAIL] $name: LLVM compile failed"
        cat "$TMPDIR_P3B/${name}_llvm.err"
        FAIL=$((FAIL + 1))
        return
    fi
    if ! "$SIDRA" build --no-project --no-cache --backend=native --runtime "$RUNTIME" -o "$bin_nat" "$src" >/dev/null 2>"$TMPDIR_P3B/${name}_nat.err"; then
        echo "[FAIL] $name: native compile failed"
        cat "$TMPDIR_P3B/${name}_nat.err"
        FAIL=$((FAIL + 1))
        return
    fi

    set +e
    "$bin_llvm" > "$out_llvm" 2>&1
    rc_llvm=$?
    "$bin_nat" > "$out_nat" 2>&1
    rc_nat=$?
    set -e

    if [ "$rc_llvm" -ne "$rc_nat" ] || ! cmp -s "$out_llvm" "$out_nat"; then
        echo "[FAIL] $name: parity mismatch (llvm_rc=$rc_llvm nat_rc=$rc_nat)"
        diff -u "$out_llvm" "$out_nat" || true
        FAIL=$((FAIL + 1))
    else
        echo "[PASS] $name (exit=$rc_nat)"
        PASS=$((PASS + 1))
    fi
}

# ============================================================================
# PART A: Cross-Target PE/COFF Structure, Relocation & Disasm Check (All Hosts)
# ============================================================================

cat > "$TMPDIR_P3B/cross_coff.sdr" <<'EOF'
use std.str.{intToStr, floatToStr}
use std.bits.{popCount, leadingZeros, trailingZeros}
use std.simd.{I64x4, splat, reduceAdd}

extern data S8 { a: Int }
extern data Big16 { x: Int, y: Float }
extern data Big24 { x: Int, y: Int, z: Int }

def gCounter: Cell Int = cell 0
extern init def bootInit(): Void = { gCounter <- @gCounter + 11 }

// Short symbol name (<= 8 bytes -> inline COFF symbol name)
pub extern "s8fn" def s8fn(s: S8, k: Int): S8 =
    S8 { a: s.a + k + @gCounter }

// Long symbol name (> 8 bytes -> COFF string table offset) + Win64 sret (16B/24B)
pub extern "sidra_win64_make_big24" def sidraWin64MakeBig24(a: Int, b: Int, c: Int, d: Float): Big24 =
    Big24 { x: a + 1, y: b + 2, z: c + floatToInt(d) }

pub extern "sidra_win64_take_big16" def sidraWin64TakeBig16(m: Big16, k: Int): Float =
    intToFloat(m.x + k) + m.y

// Force >= 4096-byte stack frame via unboxed tuples of I64x4 (32B each -> 6144B+ locals)
// so Win64 prologue emits `call __chkstk` + `sub rsp, rax`
def mk4(x: Int): (I64x4, I64x4, I64x4, I64x4) =
    (splat(x), splat(x + 1), splat(x + 2), splat(x + 3))

def mk16(x: Int): ((I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4)) =
    (mk4(x), mk4(x + 1), mk4(x + 2), mk4(x + 3))

def mk64(x: Int): (((I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4)), ((I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4)), ((I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4)), ((I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4))) =
    (mk16(x), mk16(x + 4), mk16(x + 8), mk16(x + 12))

def bigStackProbe(x: Int): Int = {
    let a = mk64(x);
    let b = mk64(x + 16);
    let c = mk64(x + 32);
    let ((a0, _, _, _), _, _, _) = a;
    let (_, _, _, (_, _, _, bLast)) = b;
    let ((c0, _, _, _), _, _, _) = c;
    let (v0, _, _, _) = a0;
    let (_, _, _, v1) = bLast;
    let (v2, _, _, _) = c0;
    reduceAdd(v0) + reduceAdd(v1) + reduceAdd(v2)
}

def helperFp(x: Float): Float = x * 1.25 + 0.5

def xmmCalleeSaveTest(a: Float): Float = {
    let f0 = helperFp(a + 1.0);
    let f1 = helperFp(a + 2.0);
    let f2 = helperFp(a + 3.0);
    let f3 = helperFp(a + 4.0);
    let f4 = helperFp(a + 5.0);
    let f5 = helperFp(a + 6.0);
    let f6 = helperFp(a + 7.0);
    let f7 = helperFp(a + 8.0);
    let f8 = helperFp(a + 9.0);
    let f9 = helperFp(a + 10.0);
    f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8 + f9
}

def main(): Void = {
    let b = sidraWin64MakeBig24(10, 20, 30, 4.0);
    let s = s8fn(S8 { a: b.x + b.y + b.z }, popCount(0x5555) + leadingZeros(1 << 20) + trailingZeros(1 << 20));
    let m = Big16 { x: s.a, y: xmmCalleeSaveTest(1.5) };
    let r = sidraWin64TakeBig16(m, bigStackProbe(3));
    printLn("coff:" + floatToStr(r))
}
EOF

SIDRA_NATIVE_TARGET=windows-x86_64 "$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P3B/cross_win64.obj" "$TMPDIR_P3B/cross_coff.sdr"

READOBJ_BIN=""
OBJDUMP_BIN=""
for cand in llvm-readobj-20 llvm-readobj /opt/homebrew/Cellar/llvm@20/20.1.8/bin/llvm-readobj /opt/homebrew/opt/llvm/bin/llvm-readobj; do
    if command -v "$cand" >/dev/null 2>&1 || [ -x "$cand" ]; then
        READOBJ_BIN="$cand"
        break
    fi
done
for cand in llvm-objdump-20 llvm-objdump /opt/homebrew/Cellar/llvm@20/20.1.8/bin/llvm-objdump /opt/homebrew/opt/llvm/bin/llvm-objdump; do
    if command -v "$cand" >/dev/null 2>&1 || [ -x "$cand" ]; then
        OBJDUMP_BIN="$cand"
        break
    fi
done

if "$PYTHON" - "$TMPDIR_P3B/cross_win64.obj" "$READOBJ_BIN" "$OBJDUMP_BIN" <<'PY'
import struct, subprocess, sys

obj_path, readobj_bin, objdump_bin = sys.argv[1], sys.argv[2], sys.argv[3]
data = open(obj_path, "rb").read()
assert len(data) >= 20, f"COFF too small: {len(data)}"

# 1. Parse IMAGE_FILE_HEADER (20B)
machine, n_sects, timestamp, ptr_symtab, n_syms, opt_hdr_sz, chars = struct.unpack_from("<HHIIIHH", data, 0)
assert machine == 0x8664, f"expected IMAGE_FILE_MACHINE_AMD64 (0x8664), got 0x{machine:x}"
assert n_sects == 5, f"expected 5 sections (.text/.rdata/.data/.bss/.CRT$XCU), got {n_sects}"
assert opt_hdr_sz == 0, f"expected OptionalHeaderSize=0, got {opt_hdr_sz}"
assert ptr_symtab % 4 == 0 and ptr_symtab + n_syms * 18 + 4 <= len(data)

# 2. Parse IMAGE_SECTION_HEADER table (40B each)
sects = {}
sect_list = []
for i in range(n_sects):
    off = 20 + i * 40
    raw_name, vsz, vaddr, raw_sz, ptr_raw, ptr_rel, ptr_ln, n_rel, n_ln, schars = struct.unpack_from("<8sIIIIIIHHI", data, off)
    name = raw_name.split(b"\x00", 1)[0].decode("ascii")
    rec = {
        "num": i + 1, "name": name, "vsz": vsz, "vaddr": vaddr,
        "raw_sz": raw_sz, "ptr_raw": ptr_raw, "ptr_rel": ptr_rel,
        "n_rel": n_rel, "chars": schars,
    }
    sects[name] = rec
    sect_list.append(rec)

assert [s["name"] for s in sect_list] == [".text", ".rdata", ".data", ".bss", ".CRT$XCU"], f"unexpected section order: {[s['name'] for s in sect_list]}"
assert (sects[".text"]["chars"] & 0xFEFFFFFF) == 0x60500020
assert sects[".rdata"]["chars"] == 0x40400040
assert (sects[".data"]["chars"] & 0xFEFFFFFF) == 0xC0400040
assert sects[".bss"]["chars"] == 0xC0400080
assert sects[".bss"]["ptr_raw"] == 0 and sects[".bss"]["raw_sz"] > 0, f"bad .bss: {sects['.bss']}"
assert sects[".CRT$XCU"]["chars"] == 0x40400040 and sects[".CRT$XCU"]["raw_sz"] >= 8 and sects[".CRT$XCU"]["n_rel"] >= 1
assert sects[".text"]["ptr_raw"] % 16 == 0 and sects[".text"]["raw_sz"] > 0
assert sects[".rdata"]["ptr_raw"] % 8 == 0 and sects[".rdata"]["raw_sz"] > 0
assert sects[".data"]["ptr_raw"] % 8 == 0

# 3. Parse COFF string table & 18B symbol table records
strtab_off = ptr_symtab + n_syms * 18
(strtab_sz,) = struct.unpack_from("<I", data, strtab_off)
assert strtab_sz >= 4 and strtab_off + strtab_sz == len(data), f"COFF string table size mismatch: {strtab_off}+{strtab_sz} != {len(data)}"
strtab = data[strtab_off:strtab_off + strtab_sz]

syms = []
sym_by_name = {}
saw_inline_short = False
saw_strtab_long = False
for i in range(n_syms):
    soff = ptr_symtab + i * 18
    raw8, val, snum, stype, sclass, naux = struct.unpack_from("<8sIhHBB", data, soff)
    assert naux == 0
    z0, st_off = struct.unpack_from("<II", raw8, 0)
    if z0 == 0:
        assert st_off >= 4 and st_off < strtab_sz, f"bad COFF string table offset {st_off}"
        end = strtab.index(0, st_off)
        nm = strtab[st_off:end].decode("utf-8")
        assert len(nm) > 8, f"short name '{nm}' unexpectedly placed in COFF string table"
        saw_strtab_long = True
    else:
        nm = raw8.split(b"\x00", 1)[0].decode("ascii")
        assert 1 <= len(nm) <= 8
        saw_inline_short = True
    assert not nm.startswith("_main") and not nm.startswith("_s8fn"), f"Darwin '_' prefix leaked into COFF symbol: {nm}"
    assert nm not in sym_by_name, f"duplicate symbol {nm}"
    entry = (nm, val, snum, stype, sclass)
    syms.append(entry)
    sym_by_name[nm] = entry

assert saw_inline_short and saw_strtab_long, "expected both inline (<=8B) and string-table (>8B) COFF symbols"
for exp_fn in ["main", "s8fn", "sidra_win64_make_big24", "sidra_win64_take_big16"]:
    assert exp_fn in sym_by_name, f"missing exported COFF symbol {exp_fn}"
    _, val, snum, stype, sclass = sym_by_name[exp_fn]
    assert snum == 1 and stype == 0x20 and sclass == 2, f"bad COFF func sym {exp_fn}: {sym_by_name[exp_fn]}"
for ext_sym in ["__chkstk", "sdr_print_ln"]:
    assert ext_sym in sym_by_name, f"missing undef external symbol {ext_sym}"
    _, val, snum, stype, sclass = sym_by_name[ext_sym]
    assert snum == 0 and stype == 0 and sclass == 2, f"bad undef sym {ext_sym}: {sym_by_name[ext_sym]}"

# 4. Verify .text, .data, and .CRT$XCU relocations (10B records)
def parse_relocs(sec):
    out = []
    n = sec["n_rel"]
    base = sec["ptr_rel"]
    if sec["chars"] & 0x01000000:
        (n_real, _, _) = struct.unpack_from("<IIH", data, base)
        n = n_real - 1
        base += 10
    for i in range(n):
        va, sidx, rtype = struct.unpack_from("<IIH", data, base + i * 10)
        assert 0 <= va < sec["raw_sz"], f"reloc va {va} out of {sec['name']} ({sec['raw_sz']})"
        assert 0 <= sidx < n_syms, f"reloc sym idx {sidx} out of range ({n_syms})"
        out.append((va, syms[sidx][0], rtype))
    return out

text_rels = parse_relocs(sects[".text"])
assert any(rt == 4 for _, _, rt in text_rels), "expected IMAGE_REL_AMD64_REL32 (4) in .text"
assert any(nm == "__chkstk" and rt == 4 for _, nm, rt in text_rels), "expected __chkstk REL32 call reloc for >4KB frame"
assert all(rt == 4 for _, _, rt in text_rels), f"unexpected .text reloc types: {set(rt for _, _, rt in text_rels)}"

xcu_rels = parse_relocs(sects[".CRT$XCU"])
assert len(xcu_rels) >= 1 and all(rt == 1 for _, _, rt in xcu_rels), f"expected IMAGE_REL_AMD64_ADDR64 (1) in .CRT$XCU, got {xcu_rels}"

if sects[".data"]["n_rel"] > 0:
    data_rels = parse_relocs(sects[".data"])
    assert all(rt == 1 for _, _, rt in data_rels), f"expected IMAGE_REL_AMD64_ADDR64 (1) in .data, got {data_rels}"

# 5. Cross-verify with llvm-readobj & llvm-objdump when available
if readobj_bin:
    ro = subprocess.check_output([readobj_bin, "--file-header", "--sections", "--relocations", "--symbols", obj_path], text=True)
    assert "COFF-x86-64" in ro and "IMAGE_FILE_MACHINE_AMD64 (0x8664)" in ro, f"llvm-readobj header mismatch:\n{ro[:1000]}"
    for tok in [".text", ".rdata", ".data", ".bss", ".CRT$XCU", "IMAGE_REL_AMD64_REL32", "IMAGE_REL_AMD64_ADDR64", "__chkstk"]:
        assert tok in ro, f"missing {tok} in llvm-readobj output"

if objdump_bin:
    dis = subprocess.check_output([objdump_bin, "-d", "-r", obj_path], text=True)
    assert "<unknown>" not in dis and "(bad)" not in dis, f"invalid x86_64 instruction in COFF disassembly:\n{dis[:1500]}"
    for tok in ["pushq", "movaps", "callq", "leaq", "retq", "IMAGE_REL_AMD64_REL32", "__chkstk"]:
        assert tok in dis, f"missing expected Win64 mnemonic/reloc '{tok}' in disassembly"
PY
then
    echo "[PASS] 01_cross_target_coff64_and_disasm (0x8664 COFF, .text/.rdata/.data/.bss/.CRT\$XCU, __chkstk, movaps XMM6..15, readobj/objdump)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 01_cross_target_coff64_and_disasm"
    FAIL=$((FAIL + 1))
fi

if [ "$FAIL" -eq 0 ] && [ -n "$OBJDUMP_BIN" ]; then
    # R1 regression: two consecutive 24B indirect copies + 5th stack arg (40B outgoing area -> flLocalsOff must be 16B aligned)
    cat > "$TMPDIR_P3B/win64_indirect_align.sdr" <<'EOF'
extern data Triple { x: Int, y: Int, z: Int }
extern "consume_aligned" def consumeAligned(a: Triple, b: Triple, c: Int, d: Int, e: Int): Int
def main(): Void = {
    let t = Triple { x: 10, y: 20, z: 30 };
    if (consumeAligned(t, t, 1, 2, 3) == 0) panic("zero")
}
EOF
    SIDRA_NATIVE_TARGET=windows-x86_64 "$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P3B/win64_indirect_align.obj" "$TMPDIR_P3B/win64_indirect_align.sdr"
    if "$PYTHON" - "$TMPDIR_P3B/win64_indirect_align.obj" "$OBJDUMP_BIN" <<'PY'
import re, subprocess, sys
obj_path, objdump_bin = sys.argv[1], sys.argv[2]
dis = subprocess.check_output([objdump_bin, "-d", "-r", obj_path], text=True)
m = re.search(r"<__sdr_nfn_main>:(.*?)(?:\n\n|\Z)", dis, re.S)
assert m, f"missing __sdr_nfn_main in disassembly:\n{dis}"
fn_dis = m.group(1)
# Extract frame allocation size and verify 16B alignment
sm = re.search(r"subq\s+\$0x([0-9a-fA-F]+),\s+%rsp", fn_dis)
assert sm, f"missing subq $imm, %rsp in __sdr_nfn_main:\n{fn_dis}"
frame_sz = int(sm.group(1), 16)
assert frame_sz % 16 == 0, f"frame size 0x{frame_sz:x} not 16B aligned"
# Locate the two indirect-copy leaq 0xNN(%rsp) addresses passed to consume_aligned (local Triple may fold directly into 0x30(%rsp))
leas = [int(x, 16) for x in re.findall(r"leaq\s+0x([0-9a-fA-F]+)\(%rsp\)", fn_dis)]
assert len(leas) >= 2, f"expected >= 2 stack slot leaq for indirect copies, got {leas}\n{fn_dis}"
copy1, copy2 = leas[-2], leas[-1]
assert copy1 >= 48 and copy1 % 16 == 0, f"first 24B indirect copy offset 0x{copy1:x} not 16B aligned (>= 0x30 after 40B out area):\n{fn_dis}"
assert copy2 >= copy1 + 24 and copy2 % 16 == 0, f"second 24B indirect copy offset 0x{copy2:x} not 16B aligned or overlaps copy1 0x{copy1:x}:\n{fn_dis}"
print(f"WIN64_INDIRECT_ALIGN_OK frame=0x{frame_sz:x} copy1=0x{copy1:x} copy2=0x{copy2:x}")
PY
    then
        echo "[PASS] 01b_win64_indirect_copy_16b_align_disasm (40B out area + 2x24B indirect copies strictly 16B aligned)"
        PASS=$((PASS + 1))
    else
        echo "[FAIL] 01b_win64_indirect_copy_16b_align_disasm"
        FAIL=$((FAIL + 1))
    fi
fi

# ============================================================================
# PART A.2: Cold Z3 Verbatim Negative Mutation Suite (All Phase 3B Kernels)
# ============================================================================

if command -v z3 >/dev/null 2>&1; then
    if "$PYTHON" - "$SIDRA" "$TMPDIR_P3B" <<'PY'
import pathlib, subprocess, sys

sidra, tmp_root = sys.argv[1], pathlib.Path(sys.argv[2]) / "z3_mutants_p3b"
tmp_root.mkdir(parents=True, exist_ok=True)

def slice_between(path, start_marker, end_marker=None, extra_prefix=""):
    src = pathlib.Path(path).read_text(encoding="utf-8")
    i = src.index(start_marker)
    j = src.index(end_marker, i) if end_marker else len(src)
    return extra_prefix + src[i:j]

def run_verify(sdr_path):
    p = subprocess.run([sidra, "verify", "--no-cache", str(sdr_path)], capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr

def verify_mutants(group, base_code, mutants):
    base_file = tmp_root / f"{group}_base.sdr"
    base_file.write_text(base_code, encoding="utf-8")
    rc, out = run_verify(base_file)
    assert rc == 0, f"[{group}] unmodified kernel failed cold verify:\n{out}"
    for mname, target_fn, old, new in mutants:
        assert old in base_code, f"[{group}/{mname}] mutation anchor not found: {old!r}"
        mut_code = base_code.replace(old, new, 1)
        mfile = tmp_root / f"{group}_mut_{mname}.sdr"
        mfile.write_text(mut_code, encoding="utf-8")
        mrc, mout = run_verify(mfile)
        assert mrc != 0, f"[{group}/{mname}] mutant unexpectedly passed Z3!"
        assert target_fn in mout and ("FAILED" in mout or "FAIL" in mout), (
            f"[{group}/{mname}] failed without naming {target_fn} as FAILED:\n{mout}"
        )

# Group 1: target.sdr (Windows support, .bss, COFF direct sym addr)
target_pure = slice_between(
    "src/backend/target.sdr", "pub data TargetArch", "/// Format an object-level",
    extra_prefix="use std.option.{Option, Some, None}\n"
)
verify_mutants("target_win64", target_pure, [
    ("win_supported", "targetSpecOf", "tsUseBssForZeroData: true,\n      tsSupported: true,\n    },\n  }", "tsUseBssForZeroData: true,\n      tsSupported: false,\n    },\n  }"),
    ("win_bss", "targetSpecOf", "tsUseBssForZeroData: true,\n      tsSupported: true,\n    },\n  }", "tsUseBssForZeroData: false,\n      tsSupported: true,\n    },\n  }"),
    ("win_shadow", "targetSpecOf", "tsHasShadowSpace: true,", "tsHasShadowSpace: false,"),
    ("coff_direct_sym", "objSymAddrUsesDirect", "OfCoff64 -> true,", "OfCoff64 -> isDefinedInObj,"),
    ("classify_win64", "classifyNativeTarget", "else if (osCode == 2 && archCode == 1) Some(NtWindowsX86_64)", "else if (osCode == 2 && archCode == 1) None"),
])

# Group 2: coff.sdr (all 8 PE/COFF verified kernels)
coff_prefix = (
    slice_between("src/backend/target.sdr", "pub data TargetArch", "pub data TargetSpec")
    + "\n"
    + slice_between("src/backend/target.sdr", "pub data ObjSect", "pub data ObjSymDef")
    + "\n"
)
coff_pure = slice_between("src/backend/coff.sdr", "/// Round `off`", "// 2. Little-Endian", extra_prefix=coff_prefix)
verify_mutants("coff", coff_pure, [
    ("align_bug", "coffAlignUp", "(off + a - 1) & (0 - a)", "off"),
    ("mach_amd64", "coffMachineId", "TaX86_64 -> 34404,", "TaX86_64 -> 332,"),
    ("reloc_rel32", "coffRelocTypeCode", "OrkX64Pc32 -> 4,", "OrkX64Pc32 -> 2,"),
    ("reloc_addr32nb", "coffRelocTypeCode", "OrkCoffAddr32Nb -> 3,", "OrkCoffAddr32Nb -> 2,"),
    ("sect_xcu_num", "coffSectNumber", "OsInitArray -> if (hasInitSect) 5 else 0,", "OsInitArray -> 4,"),
    ("sect_bss_flags", "coffSectCharacteristics", "OsBss -> 3225419904,", "OsBss -> 3225419840,"),
    ("sect_ovfl_flag", "coffSectCharacteristics", "if (hasExtendedRelocs) base | 16777216 else base", "base"),
    ("reloc_ovfl_65535", "coffPlanRelocHeader", "if (rawCount >= 65535) {", "if (rawCount > 65535) {"),
    ("sym_undef_static", "coffPlanSymbolMeta", "csmStorageClass: if (!isDefined || isGlobal) 2 else 3,", "csmStorageClass: if (isGlobal) 2 else 3,"),
    ("sym_strtab_len", "coffPlanSymbolMeta", "csmUseStrTab: nameLen > 8,", "csmUseStrTab: nameLen >= 8,"),
    ("layout_sym_stride", "coffPlanLayout", "let symtabBytes = symCount * 18;", "let symtabBytes = symCount * 24;"),
    ("layout_strtab_hdr", "coffPlanLayout", "let strtabTotal = 4 + strtabPayloadLen;", "let strtabTotal = strtabPayloadLen;"),
])

# Group 3: x86_64_enc.sdr (Win64 GP arg regs, volatile FP scratch, __chkstk probe threshold)
x64_pure = slice_between("src/backend/x86_64_enc.sdr", "/// Round `n` up", "// 3. Low-Level")
verify_mutants("x64_win64_enc", x64_pure, [
    ("win64_gp_arg0", "x64Win64GpArgReg", "= if (idx == 0) 1", "= if (idx == 0) 7"),
    ("win64_fp_scratch", "x64FpScratchReg", "= if (isWin64) (if (idx == 0) 4 else 5)", "= if (isWin64) (if (idx == 0) 14 else 15)"),
    ("win64_chkstk_4096", "x64NeedsStackProbe", "= isWin64 && frameBytes >= 4096", "= isWin64 && frameBytes > 4096"),
])

# Group 4: roast/abi.sdr (`classifyWin64Struct` & `cBufRequiredAlign`: 1/2/4/8B vs non-pow2/large indirect 16B align)
abi_win64 = slice_between("src/backend/roast/abi.sdr", "/// Win64 (`windows-x86_64`)", "/// Unified `Cell T`")
verify_mutants("abi_win64", abi_win64, [
    ("win64_struct_16b_reg", "classifyWin64Struct", "= if (byteSz == 1 || byteSz == 2 || byteSz == 4 || byteSz == 8) WacGpReg(byteSz)", "= if (byteSz <= 16) WacGpReg(byteSz)"),
    ("win64_struct_3b_reg", "classifyWin64Struct", "= if (byteSz == 1 || byteSz == 2 || byteSz == 4 || byteSz == 8) WacGpReg(byteSz)", "= if (byteSz <= 8) WacGpReg(byteSz)"),
    ("win64_cbuf_align_8", "cBufRequiredAlign", "WacIndirect(_, _) -> 16,", "WacIndirect(_, _) -> 8,"),
    ("win64_cbuf_nat16_align_8", "cBufRequiredAlign", "= if (naturalAlign >= 16) 16", "= if (naturalAlign >= 16) 8"),
])

# Group 4b: roast/emit.sdr (`planLocalStackSlot`: slot alignment, separation, and capacity)
emit_slot = slice_between("src/backend/roast/emit.sdr", "pub data StackSlotAlloc", "pub def allocStackSlotAligned")
verify_mutants("emit_stack_slot", emit_slot, [
    ("slot_unaligned_start", "planLocalStackSlot", "let off = (curLocalBytes + alignBytes - 1) & (0 - alignBytes);", "let off = curLocalBytes;"),
    ("slot_under_cap", "planLocalStackSlot", "let sz = (reqBytes + 7) & (0 - 8);", "let sz = 0;"),
])

# Group 5: regalloc.sdr (`win64PlaceArg`, `win64PlanCallInit`, `raPlanFrameLayout` 16B locals/XMM stride, `raLocalSlotSpOffset`)
ra_win64_prefix = (
    slice_between("src/backend/x86_64_enc.sdr", "/// Verified Win64 GP argument", "/// Verified volatile XMM")
    + "\n"
    + slice_between("src/backend/arm64_enc.sdr", "/// Round `rawBytes` up", "/// Exact check whether")
    + "\n"
    + slice_between("src/backend/regalloc.sdr", "/// Verified pair count", "/// Result of one Darwin")
    + "\n"
)
ra_win64 = (
    ra_win64_prefix
    + slice_between("src/backend/regalloc.sdr", "/// Unified Win64 (`windows-x86_64`)", "/// Place a `CallArgKind` through the verified `win64PlaceArg`")
    + "\n"
    + slice_between("src/backend/regalloc.sdr", "pub verified def raPlanFrameLayout(", "// 2. Allocation Result Types")
)
verify_mutants("regalloc_win64", ra_win64, [
    ("win64_fp_dualpass", "win64PlaceArg", "w64DualPassGp: isCAbi,", "w64DualPassGp: false,"),
    ("win64_stack_advance", "win64PlaceArg", "w64NextStackOff: curStackOff + 8,", "w64NextStackOff: curStackOff,"),
    ("win64_sret_reg", "win64PlanCallInit", "wcipSretPhysReg: 1,", "wcipSretPhysReg: 7,"),
    ("win64_sret_cursor", "win64PlanCallInit", "wcipStartSlotIdx: 1,", "wcipStartSlotIdx: 0,"),
    ("win64_shadow_32", "win64PlanCallInit", "wcipShadowSpaceBytes: 32,\n      wcipRetSretInRax: false,", "wcipShadowSpaceBytes: 0,\n      wcipRetSretInRax: false,"),
    ("ra_locals_align_8", "raPlanFrameLayout", "let localsOff = arm64Align16(maxOutStackBytes);", "let localsOff = (maxOutStackBytes + 7) & (0 - 8);"),
    ("ra_xmm16_stride", "raPlanFrameLayout", "let fpBytes = if (fpSaveBytesEach == 16) savedFpCount * 16 else raPairCount(savedFpCount) * 16;", "let fpBytes = raPairCount(savedFpCount) * 16;"),
    ("ra_slot_sp_misalign", "raLocalSlotSpOffset", "= localsOff + slotOff", "= localsOff + slotOff + 8"),
])

print("ALL_34_COLD_Z3_P3B_MUTANTS_REFUTED")
PY
    then
        echo "[PASS] 02_cold_z3_negative_mutants (34/34 verbatim cold Z3 mutants refuted across Phase 3B kernels)"
        PASS=$((PASS + 1))
    else
        echo "[FAIL] 02_cold_z3_negative_mutants"
        FAIL=$((FAIL + 1))
    fi
else
    echo "[SKIP] 02_cold_z3_negative_mutants (z3 not installed on this runner)"
fi

# ============================================================================
# PART B: Real Windows x86_64 End-to-End Differential Execution Oracle
# ============================================================================

if [ "$IS_WIN" -ne 1 ]; then
    echo ""
    echo "Native Backend Phase 3B (non-Windows host $UNAME_S/$UNAME_M): PASS=$PASS FAIL=$FAIL"
    [ "$FAIL" -eq 0 ]
    exit 0
fi

# 3. Arithmetic, INT_MIN / -1, Int32 wraparound, shifts, bit ops
run_oracle "03_arith_overflow_div_bits" <<'EOF'
use std.str.intToStr
use std.bits.{popCount, leadingZeros, trailingZeros}

def main(): Void = {
    let iMin = -9223372036854775807 - 1;
    let qMin = iMin / -1;
    let rMin = iMin % -1;
    let q32 = (-2147483648i32) / (-1i32);
    let r32 = (-2147483648i32) % (-1i32);
    let sh = (1 << 40) >>> 12;
    let ashr = (-1024) >> 3;
    let pc = popCount(0) + popCount(-1) + popCount(0x5555555555555555);
    let clz = leadingZeros(0) + leadingZeros(1) + leadingZeros(1 << 40);
    let ctz = trailingZeros(0) + trailingZeros(1) + trailingZeros(1 << 40);
    printLn(
        intToStr(qMin) + "|" + intToStr(rMin) + "|"
        + intToStr(i32ToInt(q32)) + "|" + intToStr(i32ToInt(r32)) + "|"
        + intToStr(sh) + "|" + intToStr(ashr) + "|"
        + intToStr(pc) + "|" + intToStr(clz) + "|" + intToStr(ctz)
    )
}
EOF

# 4. IEEE 754 Float/Float32, NaN/Inf/-0.0, conversions & XMM6..XMM15 callee-save stress
run_oracle "04_ieee_float_nan_xmm_callee_save" <<'EOF'
use std.str.{intToStr, floatToStr}

def mixFp(a: Float, b: Float, c: Float, d: Float, e: Float, f: Float): Float =
    (a * b) + (c / d) - (e + f)

def deepXmmStress(seed: Float): Float = {
    let x0 = mixFp(seed + 1.0, 2.0, 9.0, 3.0, 0.5, 0.25);
    let x1 = mixFp(seed + 2.0, 1.5, 8.0, 2.0, 0.25, 0.5);
    let x2 = mixFp(seed + 3.0, 1.25, 7.0, 2.0, 0.125, 0.25);
    let x3 = mixFp(seed + 4.0, 0.5, 6.0, 3.0, 0.5, 0.5);
    let x4 = mixFp(seed + 5.0, 2.5, 5.0, 2.0, 1.0, 0.25);
    let x5 = mixFp(seed + 6.0, 0.75, 4.0, 2.0, 0.25, 0.125);
    let x6 = mixFp(seed + 7.0, 1.5, 3.0, 1.5, 0.5, 0.25);
    let x7 = mixFp(seed + 8.0, 0.5, 10.0, 4.0, 0.25, 0.25);
    let x8 = mixFp(seed + 9.0, 1.25, 12.0, 3.0, 0.75, 0.25);
    let x9 = mixFp(seed + 10.0, 0.75, 14.0, 2.0, 0.5, 0.5);
    let x10 = mixFp(seed + 11.0, 2.0, 16.0, 4.0, 0.25, 0.25);
    let x11 = mixFp(seed + 12.0, 1.5, 18.0, 3.0, 0.5, 0.5);
    // Clobber volatile XMM0..XMM5 via another call while all 12 floats stay live across it
    let _clob = mixFp(99.0, 88.0, 77.0, 11.0, 66.0, 55.0);
    x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11
}

def main(): Void = {
    let nan = 0.0 / 0.0;
    let inf = 1.0 / 0.0;
    let nz = -0.0;
    let eqNan = if (nan == nan) 1 else 0;
    let neNan = if (nan != nan) 1 else 0;
    let ltNan = if (nan < 1.0) 1 else 0;
    let f32v = 3.5f32 * 2.0f32 + 1.25f32;
    let bitsNz = floatToBits64(nz);
    let bitsF32 = f32ToBits32(f32v);
    let stress = deepXmmStress(1.25);
    printLn(
        intToStr(eqNan) + "|" + intToStr(neNan) + "|" + intToStr(ltNan) + "|"
        + intToStr(if (inf > 1.0e300) 1 else 0) + "|" + intToStr(bitsNz) + "|" + intToStr(bitsF32) + "|"
        + floatToStr(stress) + "|" + floatToStr(f32ToFloat(f32v))
    )
}
EOF

# 5. 20-arg positional + stack spill + closures + ADTs + RC zero-leak
run_oracle "05_20arg_spill_and_rc_zero_leak" <<'EOF'
use std.str.{intToStr, floatToStr}

data Tree { Leaf(Int), Node(Tree, Tree) }

def sum20(
    a0: Int, f1: Float, a2: Int, f3: Float,
    a4: Int, f5: Float, a6: Int, f7: Float,
    a8: Int, f9: Float, a10: Int, f11: Float,
    a12: Int, f13: Float, a14: Int, f15: Float,
    a16: Int, f17: Float, a18: Int, s19: String
): String = {
    let iSum = a0 + a2 + a4 + a6 + a8 + a10 + a12 + a14 + a16 + a18;
    let fSum = f1 + f3 + f5 + f7 + f9 + f11 + f13 + f15 + f17;
    s19 + ":" + intToStr(iSum) + ":" + floatToStr(fSum)
}

def mkTree(d: Int, v: Int): Tree =
    if (d <= 0) Leaf(v) else Node(mkTree(d - 1, v * 2), mkTree(d - 1, v * 2 + 1))

def sumTree(t: Tree): Int = match t {
    Leaf(x) -> x,
    Node(l, r) -> sumTree(l) + sumTree(r),
}

def workOnce(k: Int): Int = {
    let t = mkTree(6, k);
    let f = (x: Int) -> x + sumTree(t);
    let s = sum20(1, 1.5, 2, 2.5, 3, 3.5, 4, 4.5, 5, 5.5, 6, 6.5, 7, 7.5, 8, 8.5, 9, 9.5, 10, "ok");
    f(strLen(s))
}

def main(): Void = {
    let warm = workOnce(1);
    let live0 = gcHeapLiveBytes();
    let total = for (i = 0, acc = 0) {
        if (i < 50) continue(i + 1, acc + workOnce(i % 5))
        else acc
    };
    let live1 = gcHeapLiveBytes();
    let leak = live1 - live0;
    if (leak != 0) panic("unexpected RC heap leak: " + intToStr(leak));
    printLn(intToStr(warm) + "|" + intToStr(total) + "|leak=" + intToStr(leak))
}
EOF

# 6. Full Win64 C ABI: 1/2/3/4/8/12/16/24B structs, sret+RCX/RAX, variadic FP dual-pass, callbacks, XMM6..15 preservation, Cell out-param
cat > "$TMPDIR_P3B/win64_cabi_helper.c" <<'EOF'
#include <stdint.h>
#include <stdarg.h>
#include <emmintrin.h>

typedef struct { uint8_t a; } S1;
typedef struct { uint8_t a; uint8_t b; } S2;
typedef struct { uint8_t a; uint8_t b; uint8_t c; } S3;
typedef struct { int32_t a; } S4;
typedef struct { int32_t a; int32_t b; } S8;
typedef struct { double d; } S8f;
typedef struct { int32_t a; int32_t b; int32_t c; } S12;
typedef struct { int64_t a; double b; } S16;
typedef struct { int64_t x; int64_t y; int64_t z; } S24;

S1 c_s1(S1 x, int64_t k) { S1 r = { (uint8_t)(x.a + k) }; return r; }
S2 c_s2(S2 x, int64_t k) { S2 r = { (uint8_t)(x.a + k), (uint8_t)(x.b + 2 * k) }; return r; }
S3 c_s3(S3 x, double d, int64_t k) {
    // Mutate local copy `x` to confirm caller passed a fresh temporary copy on Win64
    x.a += 1;
    S3 r = { (uint8_t)(x.a + k), (uint8_t)(x.b + (int)d), (uint8_t)(x.c + 3) };
    return r;
}
S4 c_s4(S4 x, int32_t k) { S4 r = { x.a + k }; return r; }
S8 c_s8(S8 x, int32_t k) { S8 r = { x.a + k, x.b - k }; return r; }
S8f c_s8f(S8f x, double d) { S8f r = { x.d + d }; return r; }
S12 c_s12(S12 x, int32_t k) { S12 r = { x.a + k, x.b + 2 * k, x.c + 3 * k }; return r; }

// sret in RCX (slot 0), explicit args in XMM1 (slot 1), R8 (slot 2), R9 (slot 3, &in), [rsp+32] (slot 4, m)
S16 c_s16_sret_mixed(double d, int64_t k, S16 in, int64_t m) {
    in.a += 1000; // mutate caller temp copy
    S16 r = { in.a - 1000 + k + m, in.b + d };
    return r;
}

S24 c_s24_sret_many(int64_t a, double b, S24 in, int64_t c, double d) {
    S24 r = { in.x + a + (int64_t)b, in.y + c, in.z + (int64_t)d };
    return r;
}

// Win64 variadic helper reading mixed double/int64 across slots 1,2,3 (home space!) and stack slots 4,5
int64_t c_win64_vararg(int64_t tag, ...) {
    va_list ap;
    va_start(ap, tag);
    double d1 = va_arg(ap, double);
    int64_t i2 = va_arg(ap, int64_t);
    double d3 = va_arg(ap, double);
    int64_t i4 = va_arg(ap, int64_t);
    double d5 = va_arg(ap, double);
    va_end(ap);
    return tag + (int64_t)(d1 * 10.0) + i2 + (int64_t)(d3 * 10.0) + i4 + (int64_t)(d5 * 10.0);
}

void *c_get_vararg_fp(void) { return (void *)&c_win64_vararg; }

void c_cell_out_s16(int64_t a, double b, S16 *out) {
    out->a = a * 3;
    out->b = b * 2.5;
}

// R1 regression: verify 16-byte alignment of consecutive 24B & 16B Win64 indirect copies
// with a 5th stack argument (40B outgoing area), including hardware-aligned 128-bit MOVDQA loads.
int64_t c_check_win64_indirect_align(S24 a, S24 b, S16 c, int64_t d, int64_t e) {
    int ok_a = (((uintptr_t)&a & 15) == 0) ? 1 : 0;
    int ok_b = (((uintptr_t)&b & 15) == 0) ? 1 : 0;
    int ok_c = (((uintptr_t)&c & 15) == 0) ? 1 : 0;
    __m128i va = _mm_load_si128((const __m128i *)&a);
    __m128i vb = _mm_load_si128((const __m128i *)&b);
    __m128i vc = _mm_load_si128((const __m128i *)&c);
    int64_t la = _mm_cvtsi128_si64(va);
    int64_t lb = _mm_cvtsi128_si64(vb);
    int64_t lc = _mm_cvtsi128_si64(vc);
    a.x += 500;
    b.x += 600;
    return (ok_a * 4 + ok_b * 2 + ok_c) * 10000 + la + lb + lc + a.z + b.z + d + e;
}

typedef S16 (*sidra_s16_cb)(double, int64_t, S16, int64_t);

// Verify Sidra callback preserves Win64 callee-saved XMM6..XMM15 (full 128-bit!) and returns sret in RAX
int64_t c_invoke_cb_check_xmm(sidra_s16_cb cb, S16 in) {
    __m128d keep6 = _mm_set_pd(11.25 + in.b, 22.5 + in.b);
    __m128d keep7 = _mm_set_pd(33.75 + in.b, 44.125 + in.b);
    __m128d keep8 = _mm_set_pd(55.5 + in.b, 66.25 + in.b);
    __m128d keep9 = _mm_set_pd(77.75 + in.b, 88.5 + in.b);
    __asm__ __volatile__("" : "+x"(keep6), "+x"(keep7), "+x"(keep8), "+x"(keep9));
    S16 out = cb(3.5, 10, in, 20);
    __asm__ __volatile__("" : "+x"(keep6), "+x"(keep7), "+x"(keep8), "+x"(keep9));
    double v6[2], v7[2], v8[2], v9[2];
    _mm_storeu_pd(v6, keep6);
    _mm_storeu_pd(v7, keep7);
    _mm_storeu_pd(v8, keep8);
    _mm_storeu_pd(v9, keep9);
    int ok = (
        v6[0] == 22.5 + in.b && v6[1] == 11.25 + in.b
        && v7[0] == 44.125 + in.b && v7[1] == 33.75 + in.b
        && v8[0] == 66.25 + in.b && v8[1] == 55.5 + in.b
        && v9[0] == 88.5 + in.b && v9[1] == 77.75 + in.b
    ) ? 1 : 0;
    return ok * 100000 + out.a * 10 + (int64_t)(out.b * 2.0);
}
EOF

"$CC" -O1 -c "$TMPDIR_P3B/win64_cabi_helper.c" -o "$TMPDIR_P3B/win64_cabi_helper.o"

cat > "$TMPDIR_P3B/06_win64_cabi.sdr" <<'EOF'
use std.str.{intToStr, floatToStr}
use sys.ffi.{fnPtrTyped}

extern data S1 { a: Char }
extern data S2 { a: Char, b: Char }
extern data S3 { a: Char, b: Char, c: Char }
extern data S4 { a: Int32 }
extern data S8 { a: Int32, b: Int32 }
extern data S8f { d: Float }
extern data S12 { a: Int32, b: Int32, c: Int32 }
extern data S16 { a: Int, b: Float }
extern data S24 { x: Int, y: Int, z: Int }

extern "c_s1" def cS1(x: S1, k: Int): S1
extern "c_s2" def cS2(x: S2, k: Int): S2
extern "c_s3" def cS3(x: S3, d: Float, k: Int): S3
extern "c_s4" def cS4(x: S4, k: Int32): S4
extern "c_s8" def cS8(x: S8, k: Int32): S8
extern "c_s8f" def cS8f(x: S8f, d: Float): S8f
extern "c_s12" def cS12(x: S12, k: Int32): S12
extern "c_s16_sret_mixed" def cS16SretMixed(d: Float, k: Int, inp: S16, m: Int): S16
extern "c_s24_sret_many" def cS24SretMany(a: Int, b: Float, inp: S24, c: Int, d: Float): S24
extern "c_cell_out_s16" def cCellOutS16(a: Int, b: Float, out: Cell S16): Void
extern "c_invoke_cb_check_xmm" def cInvokeCbCheckXmm(cb: CFnPtr ((Float, Int, S16, Int) -> S16), inp: S16): Int

def sidraS16Cb(d: Float, k: Int, inp: S16, m: Int): S16 = {
    // Exercise heavy FP register pressure inside callback to test Win64 XMM6..XMM15 save/restore
    let f0 = d + 1.0;
    let f1 = f0 * 2.0;
    let f2 = f1 + 3.0;
    let f3 = f2 * 0.5;
    let f4 = f3 + 4.0;
    let f5 = f4 - 1.5;
    let f6 = f5 + 0.5;
    let f7 = f6 - f0 - f1 - f2 - f3 - f4 - f5 + d;
    S16 { a: inp.a + k + m, b: inp.b + f7 - f6 + f0 + f1 + f2 + f3 + f4 + f5 }
}

def main(): Void = {
    let r1 = cS1(S1 { a: intToChar(10) }, 5);
    let r2 = cS2(S2 { a: intToChar(2), b: intToChar(3) }, 4);
    let s3Orig = S3 { a: intToChar(10), b: intToChar(20), c: intToChar(30) };
    let r3 = cS3(s3Orig, 4.0, 2);
    let r4 = cS4(S4 { a: 100i32 }, 23i32);
    let r8 = cS8(S8 { a: 50i32, b: 80i32 }, 15i32);
    let r8f = cS8f(S8f { d: 1.5 }, 2.25);
    let r12 = cS12(S12 { a: 1i32, b: 2i32, c: 3i32 }, 10i32);
    let s16Orig = S16 { a: 7, b: 2.5 };
    let r16 = cS16SretMixed(1.5, 10, s16Orig, 20);
    let s24Orig = S24 { x: 10, y: 20, z: 30 };
    let r24 = cS24SretMany(5, 6.0, s24Orig, 7, 8.0);
    let outCell: Cell S16 = cell (S16 { a: 0, b: 0.0 });
    cCellOutS16(9, 4.0, outCell);
    let outVal = @outCell;
    let cbRes = cInvokeCbCheckXmm(fnPtrTyped(sidraS16Cb), S16 { a: 5, b: 1.5 });
    printLn(
        intToStr(charToInt(r1.a)) + "|"
        + intToStr(charToInt(r2.a)) + "," + intToStr(charToInt(r2.b)) + "|"
        + intToStr(charToInt(r3.a)) + "," + intToStr(charToInt(r3.b)) + "," + intToStr(charToInt(r3.c)) + ":" + intToStr(charToInt(s3Orig.a)) + "|"
        + intToStr(i32ToInt(r4.a)) + "|"
        + intToStr(i32ToInt(r8.a)) + "," + intToStr(i32ToInt(r8.b)) + "|"
        + floatToStr(r8f.d) + "|"
        + intToStr(i32ToInt(r12.a)) + "," + intToStr(i32ToInt(r12.b)) + "," + intToStr(i32ToInt(r12.c)) + "|"
        + intToStr(r16.a) + "," + floatToStr(r16.b) + ":" + intToStr(s16Orig.a) + "|"
        + intToStr(r24.x) + "," + intToStr(r24.y) + "," + intToStr(r24.z) + "|"
        + intToStr(outVal.a) + "," + floatToStr(outVal.b) + "|"
        + intToStr(cbRes)
    )
}
EOF

CABI_OK=0
if "$SIDRA" build --no-project --no-cache -O0 -c -o "$TMPDIR_P3B/06_llvm.o" "$TMPDIR_P3B/06_win64_cabi.sdr" >/dev/null 2>"$TMPDIR_P3B/06_llvm.err" \
&& "$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P3B/06_nat.o" "$TMPDIR_P3B/06_win64_cabi.sdr" >/dev/null 2>"$TMPDIR_P3B/06_nat.err" \
&& "$CC" "$TMPDIR_P3B/06_llvm.o" "$TMPDIR_P3B/win64_cabi_helper.o" "$RUNTIME" -lws2_32 -lbcrypt -ladvapi32 -Wl,/STACK:16777216 -o "$TMPDIR_P3B/06_llvm${EXE_EXT}" 2>>"$TMPDIR_P3B/06_llvm.err" \
&& "$CC" "$TMPDIR_P3B/06_nat.o" "$TMPDIR_P3B/win64_cabi_helper.o" "$RUNTIME" -lws2_32 -lbcrypt -ladvapi32 -Wl,/STACK:16777216 -o "$TMPDIR_P3B/06_nat${EXE_EXT}" 2>>"$TMPDIR_P3B/06_nat.err"; then
    "$TMPDIR_P3B/06_llvm${EXE_EXT}" > "$TMPDIR_P3B/06_llvm.out" 2>&1
    "$TMPDIR_P3B/06_nat${EXE_EXT}" > "$TMPDIR_P3B/06_nat.out" 2>&1
    if cmp -s "$TMPDIR_P3B/06_llvm.out" "$TMPDIR_P3B/06_nat.out"; then
        CABI_OK=1
    fi
fi
if [ "$CABI_OK" -eq 1 ]; then
    echo "[PASS] 06_win64_c_abi_structs_sret_callbacks ($(cat "$TMPDIR_P3B/06_nat.out"))"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 06_win64_c_abi_structs_sret_callbacks"
    cat "$TMPDIR_P3B/06_llvm.err" "$TMPDIR_P3B/06_nat.err" 2>/dev/null || true
    diff -u "$TMPDIR_P3B/06_llvm.out" "$TMPDIR_P3B/06_nat.out" 2>/dev/null || true
    FAIL=$((FAIL + 1))
fi

# 6b. Win64 direct & indirect variadic FP dual-pass (`225:225`) + 16B indirect aggregate copy alignment (`70447:10`)
cat > "$TMPDIR_P3B/06b_win64_vararg.sdr" <<'EOF'
use std.str.intToStr
use sys.ffi.{fnPtrTyped}

extern data S16 { a: Int, b: Float }
extern data S24 { x: Int, y: Int, z: Int }

extern "c_win64_vararg" def cWin64Vararg(tag: Int, d1: Float, i2: Int, d3: Float, i4: Int, d5: Float): Int
extern ptr def callVarargFp(fp: CFnPtr ((Int, Float, Int, Float, Int, Float) -> Int), tag: Int, d1: Float, i2: Int, d3: Float, i4: Int, d5: Float): Int
extern "c_check_win64_indirect_align" def cCheckWin64IndirectAlign(a: S24, b: S24, c: S16, d: Int, e: Int): Int

def main(): Void = {
    let vaDir = cWin64Vararg(100, 1.5, 20, 2.5, 30, 3.5);
    let vaInd = callVarargFp(fnPtrTyped(cWin64Vararg), 100, 1.5, 20, 2.5, 30, 3.5);
    let s24Orig = S24 { x: 10, y: 20, z: 30 };
    let s16Orig = S16 { a: 7, b: 2.5 };
    let alignRes = cCheckWin64IndirectAlign(s24Orig, S24 { x: 40, y: 50, z: 60 }, s16Orig, 100, 200);
    printLn(intToStr(vaDir) + ":" + intToStr(vaInd) + "|" + intToStr(alignRes) + ":" + intToStr(s24Orig.x))
}
EOF

VA_OK=0
if "$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P3B/06b_nat.o" "$TMPDIR_P3B/06b_win64_vararg.sdr" >/dev/null 2>"$TMPDIR_P3B/06b_nat.err" \
&& "$CC" "$TMPDIR_P3B/06b_nat.o" "$TMPDIR_P3B/win64_cabi_helper.o" "$RUNTIME" -lws2_32 -lbcrypt -ladvapi32 -Wl,/STACK:16777216 -o "$TMPDIR_P3B/06b_nat${EXE_EXT}" 2>>"$TMPDIR_P3B/06b_nat.err"; then
    OUT_VA="$("$TMPDIR_P3B/06b_nat${EXE_EXT}")"
    if [ "$OUT_VA" = "225:225|70447:10" ]; then
        VA_OK=1
    fi
fi
if [ "$VA_OK" -eq 1 ]; then
    echo "[PASS] 06b_win64_variadic_and_16b_indirect_align (225:225|70447:10)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 06b_win64_variadic_and_16b_indirect_align (got '${OUT_VA:-}')"
    cat "$TMPDIR_P3B/06b_nat.err" 2>/dev/null || true
    FAIL=$((FAIL + 1))
fi

# 7. Large stack frame (> 10KB via unboxed I64x4 tuples) exercising real Win64 `__chkstk` guard-page probing
run_oracle "07_large_stack_chkstk" <<'EOF'
use std.str.intToStr
use std.simd.{I64x4, splat, reduceAdd}

def mk4(x: Int): (I64x4, I64x4, I64x4, I64x4) =
    (splat(x), splat(x + 1), splat(x + 2), splat(x + 3))

def mk16(x: Int): ((I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4)) =
    (mk4(x), mk4(x + 1), mk4(x + 2), mk4(x + 3))

def mk64(x: Int): (((I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4)), ((I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4)), ((I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4)), ((I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4), (I64x4, I64x4, I64x4, I64x4))) =
    (mk16(x), mk16(x + 4), mk16(x + 8), mk16(x + 12))

def probeOver10KB(seed: Int): Int = {
    let b0 = mk64(seed);
    let b1 = mk64(seed + 10);
    let b2 = mk64(seed + 20);
    let b3 = mk64(seed + 30);
    let b4 = mk64(seed + 40);
    let ((a0, _, _, _), _, _, _) = b0;
    let (_, (a1, _, _, _), _, _) = b1;
    let (_, _, (a2, _, _, _), _) = b2;
    let (_, _, _, (a3, _, _, _)) = b3;
    let (_, _, _, (_, _, _, a4)) = b4;
    let (v0, _, _, _) = a0;
    let (_, v1, _, _) = a1;
    let (_, _, v2, _) = a2;
    let (_, _, _, v3) = a3;
    let (_, _, _, v4) = a4;
    reduceAdd(v0) + reduceAdd(v1) + reduceAdd(v2) + reduceAdd(v3) + reduceAdd(v4)
}

def main(): Void = printLn("chkstk:" + intToStr(probeOver10KB(7)))
EOF

# 8. `.CRT$XCU` static init (priority order) + `--no-main --boot-sym` + static archive linked into C host
run_oracle "08a_crt_xcu_static_init" <<'EOF'
use std.str.intToStr

def log: Cell String = cell ""
extern init(200) def initSecond(): Void = { log <- @log + "B" }
extern init(100) def initFirst(): Void = { log <- @log + "A" }
extern init(300) def initThird(): Void = { log <- @log + "C" }

def main(): Void = printLn("xcu:" + @log)
EOF

cat > "$TMPDIR_P3B/08b_lib.sdr" <<'EOF'
def gBias: Cell Int = cell 100
extern init def libInit(): Void = { gBias <- @gBias + 23 }
pub extern "sidra_win_add" def sidraWinAdd(x: Int, y: Int): Int = x + y + @gBias
def main(): Void = { gBias <- @gBias + 7 }
EOF

cat > "$TMPDIR_P3B/08b_host.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>
extern void my_win_boot(void);
extern int64_t sidra_win_add(int64_t x, int64_t y);
int main(void) {
    my_win_boot();
    printf("arc:%lld\n", (long long)sidra_win_add(10, 20));
    return 0;
}
EOF

ARC_OK=0
if "$SIDRA" build --no-project --no-cache --backend=native --no-main --boot-sym my_win_boot --runtime "$RUNTIME" -o "$TMPDIR_P3B/libwin_p3b.a" "$TMPDIR_P3B/08b_lib.sdr" >/dev/null 2>"$TMPDIR_P3B/08b.err" \
&& "$CC" "$TMPDIR_P3B/08b_host.c" "$TMPDIR_P3B/libwin_p3b.a" -lws2_32 -lbcrypt -ladvapi32 -Wl,/STACK:16777216 -o "$TMPDIR_P3B/08b_host${EXE_EXT}" 2>>"$TMPDIR_P3B/08b.err"; then
    OUT_ARC="$("$TMPDIR_P3B/08b_host${EXE_EXT}")"
    if [ "$OUT_ARC" = "arc:160" ]; then
        ARC_OK=1
    fi
fi
if [ "$ARC_OK" -eq 1 ]; then
    echo "[PASS] 08b_no_main_boot_sym_archive (arc:160)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 08b_no_main_boot_sym_archive (got '${OUT_ARC:-}')"
    cat "$TMPDIR_P3B/08b.err" 2>/dev/null || true
    FAIL=$((FAIL + 1))
fi

# 9. `std.conc` (atomic, MVar, Chan, spawn/await, Fiber, parTabulate, Actor) + L3 algebraic effects
run_oracle "09_conc_fiber_actor_effects" <<'EOF'
use std.str.intToStr
use std.conc.{
    atomicNew, atomicAdd, atomicLoad,
    mvarEmpty, mvarPut, mvarTake,
    chanNew, chanSend, chanRecv,
    spawn, await,
    fiberSpawn, fiberYield, fiberAwait,
    actorSpawn, actorSend, actorCall, actorStop
}

effect Yield { def emit(x: Int): Int }

def runGen(): Int / Yield = {
    let a = Yield.emit(10);
    let b = Yield.emit(20);
    a + b
}

def main(): Void = {
    let at = atomicNew(0);
    let mv = mvarEmpty();
    let t1 = spawn(() -> {
        let _ = atomicAdd(at, 17);
        mvarPut(mv, 42);
        1
    });
    let mvVal = mvarTake(mv);
    let _ = await(t1);
    let ch = chanNew(4);
    let f1 = fiberSpawn(() -> { let _ = chanSend(ch, 100); fiberYield(); let _ = chanSend(ch, 200); 7 });
    let cSum = (chanRecv(ch) ?? -1) + (chanRecv(ch) ?? -1) + fiberAwait(f1);
    let arr = parTabulate(16, i -> i * i);
    let arrSum = for (i = 0, acc = 0) {
        if (i < immArrayLen(arr)) continue(i + 1, acc + immArrayGet(arr, i))
        else acc
    };
    let act = actorSpawn(() -> cell 10);
    actorSend(act, (st: Cell Int) -> { st <- @st + 5 });
    let actRes = await(actorCall(act, (st: Cell Int) -> { st <- @st + 20; @st }));
    actorStop(act);
    let effSum = match runGen() {
        v -> v,
        effect Yield.emit(v), k -> resumeWith(k, v * 3),
    };
    printLn(intToStr(atomicLoad(at)) + "|" + intToStr(mvVal) + "|" + intToStr(cSum) + "|" + intToStr(arrSum) + "|" + intToStr(actRes) + "|" + intToStr(effSum))
}
EOF

# 10. `std.simd` full parity (128-bit & 256-bit, saturating, swizzleZero, fma, roundeven -0.0, simdMaskFirst)
run_oracle "10_simd_full_parity" <<'EOF'
use std.simd.*
use std.str.{intToStr, floatToStr}

def main(): Void = {
    let a: I32x4 = iota();
    let b: I32x4 = splat(10);
    let c = (a * b) + (b - a);
    let mn = simdMin(a, splat(2));
    let mx = simdMax(a, splat(2));
    let mask = c >~ splat(25);
    let sel = select(mask, c, splat(-7));
    let u200: U8x16 = splat(200);
    let u100: U8x16 = splat(100);
    let u10: U8x16 = splat(10);
    let u50: U8x16 = splat(50);
    let su = addSat(u200, u100);
    let sd = subSat(u10, u50);
    let tbl: U8x16 = iota();
    let idx5: U8x16 = splat(5);
    let sw = swizzleZero(tbl, replace(idx5, 0, 14));
    let fa: F64x2 = splat(2.5);
    let fb: F64x2 = splat(4.0);
    let fm = simdFma(fa, fb, splat(1.5));
    let fn12: F64x2 = splat(-1.2);
    let fp12: F64x2 = splat(1.2);
    let fp25: F64x2 = splat(2.5);
    let fr = simdFloor(fn12) + simdCeil(fp12) + simdRound(fp25);
    let f9: F64x2 = splat(9.0);
    let fs = simdSqrt(f9);
    let fNanV: F64x2 = splat(0.0 / 0.0);
    let f7V: F64x2 = splat(7.0);
    let fnan = simdMin(fNanV, f7V);
    let fmax = simdMax(f7V, fNanV);
    let v8: I32x8 = iota();
    let v8b = (v8 + splat(1)) * splat(3);
    let f32s: F32x4 = splat(1.5f32);
    let castV: I32x4 = castSimd(replace(f32s, 0, 0.0f32 / 0.0f32));
    let r64a: F64x2 = simdRound(splat(-0.25));
    let r64b: F64x2 = simdRound(splat(-0.5));
    let r32a: F32x4 = simdRound(splat(-0.25f32));
    let m32x4: Mask L4 Float32 = simdMaskFirst(3);
    let m64x4: Mask L4 Float = simdMaskFirst(2);
    printLn(
        intToStr(reduceAdd(sel)) + "|" + intToStr(reduceAdd(mn)) + "|" + intToStr(reduceAdd(mx)) + "|"
        + intToStr(bitmask(mask)) + "|" + intToStr(reduceAdd(su)) + "|" + intToStr(reduceAdd(sd)) + "|"
        + intToStr(extract(sw, 0)) + "|" + intToStr(extract(sw, 1)) + "|"
        + floatToStr(reduceAdd(fm)) + "|" + floatToStr(reduceAdd(fr)) + "|"
        + floatToStr(extract(fs, 0)) + "|" + floatToStr(extract(fnan, 0)) + "|" + floatToStr(extract(fmax, 0)) + "|"
        + intToStr(reduceAdd(v8b)) + "|" + intToStr(reduceAdd(castV)) + "|"
        + intToStr(floatToBits64(extract(r64a, 0))) + ":" + intToStr(floatToBits64(extract(r64b, 0))) + ":"
        + intToStr(f32ToBits32(extract(r32a, 0))) + "|" + intToStr(bitmask(m32x4)) + ":" + intToStr(bitmask(m64x4))
    )
}
EOF

# 11. Multi-CGU native COFF build + warm cache hit + 1-module incremental rebuild
PROJ_DIR="$TMPDIR_P3B/mcgu_proj"
CACHE_DIR="$TMPDIR_P3B/mcgu_cache"
mkdir -p "$PROJ_DIR/src"
cat > "$PROJ_DIR/sidra.toml" <<'EOF'
name = "mcgu_p3b"
version = "0.1.0"
EOF
cat > "$PROJ_DIR/src/mod_a.sdr" <<'EOF'
pub def valA(x: Int): Int = x * 3 + 1
EOF
cat > "$PROJ_DIR/src/mod_b.sdr" <<'EOF'
pub def valB(x: Int): Int = x * 5 + 2
EOF
cat > "$PROJ_DIR/src/main.sdr" <<'EOF'
use std.str.intToStr
use mod_a.valA
use mod_b.valB
def main(): Void = printLn(intToStr(valA(10) + valB(10)))
EOF

MCGU_OK=0
if (
    cd "$PROJ_DIR" \
    && SIDRA_CACHE_DIR="$CACHE_DIR" SIDRA_CACHE_STATS=1 "$SIDRA" build --backend=native -O0 --runtime "$RUNTIME" -o "$PROJ_DIR/app1${EXE_EXT}" >"$TMPDIR_P3B/mcgu_b1.log" 2>&1 \
    && O1="$("$PROJ_DIR/app1${EXE_EXT}")" && [ "$O1" = "83" ] \
    && SIDRA_CACHE_DIR="$CACHE_DIR" SIDRA_CACHE_STATS=1 "$SIDRA" build --backend=native -O0 --runtime "$RUNTIME" -o "$PROJ_DIR/app2${EXE_EXT}" >"$TMPDIR_P3B/mcgu_b2.log" 2>&1 \
    && O2="$("$PROJ_DIR/app2${EXE_EXT}")" && [ "$O2" = "83" ] \
    && grep -qE "project_hit=1|cgu_hit=[1-9]" "$TMPDIR_P3B/mcgu_b2.log" \
    && printf 'pub def valA(x: Int): Int = x * 4 + 1\n' > "$PROJ_DIR/src/mod_a.sdr" \
    && SIDRA_CACHE_DIR="$CACHE_DIR" SIDRA_CACHE_STATS=1 "$SIDRA" build --backend=native -O0 --runtime "$RUNTIME" -o "$PROJ_DIR/app3${EXE_EXT}" >"$TMPDIR_P3B/mcgu_b3.log" 2>&1 \
    && O3="$("$PROJ_DIR/app3${EXE_EXT}")" && [ "$O3" = "93" ] \
    && grep -qE "cgu_hit=[1-9]" "$TMPDIR_P3B/mcgu_b3.log"
); then
    MCGU_OK=1
fi
if [ "$MCGU_OK" -eq 1 ]; then
    echo "[PASS] 11_multi_cgu_native_incremental (83 -> 83 [warm hit] -> 93 [incremental cgu hit])"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 11_multi_cgu_native_incremental"
    cat "$TMPDIR_P3B/mcgu_b1.log" "$TMPDIR_P3B/mcgu_b2.log" "$TMPDIR_P3B/mcgu_b3.log" 2>/dev/null || true
    FAIL=$((FAIL + 1))
fi

echo ""
echo "Native Backend Phase 3B Summary (Windows x86_64): PASS=$PASS FAIL=$FAIL"
[ "$FAIL" -eq 0 ]

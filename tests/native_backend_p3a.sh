#!/bin/sh
# Multi-Target Native Backend Phase 3A Verification & Differential Oracle Suite
#
# Runs on macOS arm64, Linux arm64, and Linux x86_64:
#   Part A (all hosts): Cross-target ELF64 (linux-x86_64 & linux-arm64) binary structure,
#                       relocation, symbol-table, and disassembly verification +
#                       cold Z3 negative mutation checks for all Phase 3A verified kernels.
#   Part B (macOS arm64, Linux arm64, Linux x86_64):
#                       Full end-to-end compile + link + execute differential oracle
#                       (`--backend=native` vs LLVM `-O0`) covering arithmetic/overflow,
#                       IEEE floats/NaN, >8-arg stack spills, ADTs/closures/RC zero-leak,
#                       full C ABI structs/sret/variadic/callbacks/exports, `.init_array`,
#                       `--no-main`/`--boot-sym`/`.a` archive, `std.conc`/L3 effects,
#                       `std.simd`, and multi-CGU native `.o` caching.

set -eu

SIDRA_IN="${SIDRA_BIN:-./build/sidra}"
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
UNAME_S="$(uname -s)"
UNAME_M="$(uname -m)"

if [ "$UNAME_S" = "Darwin" ]; then
    export MACOSX_DEPLOYMENT_TARGET=14.0
fi

TMPDIR_P3A="$(mktemp -d "${TMPDIR:-/tmp}/sidra_native_p3a.XXXXXX")"
trap 'rm -rf "$TMPDIR_P3A"' EXIT

PASS=0
FAIL=0

run_oracle() {
    name="$1"
    src="$TMPDIR_P3A/${name}.sdr"
    bin_llvm="$TMPDIR_P3A/${name}_llvm"
    bin_nat="$TMPDIR_P3A/${name}_nat"
    out_llvm="$TMPDIR_P3A/${name}_llvm.out"
    out_nat="$TMPDIR_P3A/${name}_nat.out"

    cat > "$src"

    if ! "$SIDRA" build --no-project --no-cache -O0 --runtime "$RUNTIME" -o "$bin_llvm" "$src" >/dev/null 2>"$TMPDIR_P3A/${name}_llvm.err"; then
        echo "[FAIL] $name: LLVM compile failed"
        cat "$TMPDIR_P3A/${name}_llvm.err"
        FAIL=$((FAIL + 1))
        return
    fi
    if ! "$SIDRA" build --no-project --no-cache --backend=native --runtime "$RUNTIME" -o "$bin_nat" "$src" >/dev/null 2>"$TMPDIR_P3A/${name}_nat.err"; then
        echo "[FAIL] $name: native compile failed"
        cat "$TMPDIR_P3A/${name}_nat.err"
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
# PART A: Cross-Target ELF64 Structure & Disassembly Verification (All Hosts)
# ============================================================================

cat > "$TMPDIR_P3A/cross_elf.sdr" <<'EOF'
use std.str.intToStr
use std.bits.{popCount, leadingZeros, trailingZeros}

extern data Mix16 { a: Int, b: Float }
extern data Big24 { x: Int, y: Int, z: Int }

def gCounter: Cell Int = cell 0
extern init def bootInit(): Void = { gCounter <- @gCounter + 7 }

pub extern "sidra_mix_sum" def sidraMixSum(m: Mix16, k: Int): Int =
    m.a + k + @gCounter

pub extern "sidra_make_big" def sidraMakeBig(a: Int, b: Int, c: Int): Big24 =
    Big24 { x: a + 1, y: b + 2, z: c + 3 }

def fib(n: Int): Int =
    if (n <= 1) n else fib(n - 1) + fib(n - 2)

def main(): Void = {
    let b = sidraMakeBig(10, 20, 30);
    let m = Mix16 { a: b.x + b.y + b.z, b: 2.5 };
    let v = sidraMixSum(m, fib(8) + popCount(0x5555) + leadingZeros(1 << 20) + trailingZeros(1 << 20));
    printLn("elf:" + intToStr(v))
}
EOF

SIDRA_NATIVE_TARGET=linux-x86_64 "$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P3A/cross_x64.o" "$TMPDIR_P3A/cross_elf.sdr"
SIDRA_NATIVE_TARGET=linux-arm64 "$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P3A/cross_arm64.o" "$TMPDIR_P3A/cross_elf.sdr"

OBJDUMP_BIN=""
OBJDUMP_MULTIARCH=0
for cand in llvm-objdump-20 llvm-objdump /opt/homebrew/Cellar/llvm@20/20.1.8/bin/llvm-objdump /opt/homebrew/opt/llvm/bin/llvm-objdump; do
    if command -v "$cand" >/dev/null 2>&1; then
        OBJDUMP_BIN="$cand"
        OBJDUMP_MULTIARCH=1
        break
    elif [ -x "$cand" ]; then
        OBJDUMP_BIN="$cand"
        OBJDUMP_MULTIARCH=1
        break
    fi
done
if [ -z "$OBJDUMP_BIN" ] && command -v objdump >/dev/null 2>&1; then
    OBJDUMP_BIN="objdump"
fi

if python3 - "$TMPDIR_P3A/cross_x64.o" "$TMPDIR_P3A/cross_arm64.o" "$OBJDUMP_BIN" "$OBJDUMP_MULTIARCH" "$UNAME_M" <<'PY'
import struct, subprocess, sys

x64_path, arm64_path, objdump_bin, multiarch_flag, host_arch = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4] == "1", sys.argv[5]

def parse_elf64(path, expected_machine, expected_text_relocs, expected_data_reloc):
    data = open(path, "rb").read()
    assert len(data) >= 64, f"ELF too small: {len(data)}"
    assert data[:4] == b"\x7fELF", "bad ELF magic"
    assert data[4] == 2, "not ELFCLASS64"
    assert data[5] == 1, "not ELFDATA2LSB"
    assert data[6] == 1, "not EV_CURRENT"
    e_type, e_machine, e_version, e_entry, e_phoff, e_shoff, e_flags, e_ehsize, e_phentsize, e_phnum, e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
    assert e_type == 1, f"expected ET_REL(1), got {e_type}"
    assert e_machine == expected_machine, f"expected e_machine={expected_machine}, got {e_machine}"
    assert e_ehsize == 64 and e_shentsize == 64
    assert e_shoff % 8 == 0 and e_shoff + e_shnum * 64 <= len(data)
    assert e_shstrndx < e_shnum

    shdrs = []
    for i in range(e_shnum):
        shdrs.append(struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * 64))
    shstr_off, shstr_sz = shdrs[e_shstrndx][4], shdrs[e_shstrndx][5]
    shstr = data[shstr_off:shstr_off + shstr_sz]
    def get_cstr(buf, off):
        end = buf.index(0, off)
        return buf[off:end].decode("utf-8")

    sects = {}
    for i, s in enumerate(shdrs):
        nm = get_cstr(shstr, s[0])
        sects[nm] = (i, s)

    for req in [".text", ".rodata", ".data", ".bss", ".note.GNU-stack", ".symtab", ".strtab", ".shstrtab", ".init_array", ".rela.text", ".rela.init_array"]:
        assert req in sects, f"missing required section {req} in {path}: {list(sects.keys())}"

    # Verify section types & flags
    assert sects[".text"][1][1] == 1 and sects[".text"][1][2] == 6  # PROGBITS, ALLOC|EXEC
    assert sects[".rodata"][1][1] == 1 and sects[".rodata"][1][2] == 2  # PROGBITS, ALLOC
    assert sects[".data"][1][1] == 1 and sects[".data"][1][2] == 3  # PROGBITS, WRITE|ALLOC
    assert sects[".bss"][1][1] == 8 and sects[".bss"][1][2] == 3  # NOBITS, WRITE|ALLOC
    assert sects[".bss"][1][5] > 0, "expected non-empty .bss for zero-initialized globals/init state"
    assert sects[".note.GNU-stack"][1][1] == 1 and sects[".note.GNU-stack"][1][2] == 0  # NX stack
    assert sects[".init_array"][1][1] == 14 and sects[".init_array"][1][2] == 3  # SHT_INIT_ARRAY

    # Verify symtab invariants: index 0 STN_UNDEF, all STB_LOCAL before STB_GLOBAL, sh_info == firstGlobal
    sym_sh = sects[".symtab"][1]
    str_sh = sects[".strtab"][1]
    strtab = data[str_sh[4]:str_sh[4] + str_sh[5]]
    n_syms = sym_sh[5] // 24
    first_global = sym_sh[7]
    assert n_syms > 5
    syms = []
    seen_names = set()
    for i in range(n_syms):
        st_name, st_info, st_other, st_shndx, st_value, st_size = struct.unpack_from("<IBBHQQ", data, sym_sh[4] + i * 24)
        bind = st_info >> 4
        stype = st_info & 0xF
        nm = get_cstr(strtab, st_name) if st_name > 0 else ""
        if i == 0:
            assert st_name == 0 and st_info == 0 and st_shndx == 0
        else:
            assert nm not in seen_names, f"duplicate symbol {nm}"
            seen_names.add(nm)
            assert not nm.startswith("_main") and not nm.startswith("_sidra_"), f"Darwin '_' prefix leaked into Linux ELF symbol: {nm}"
            if i < first_global:
                assert bind == 0, f"expected STB_LOCAL before sh_info={first_global}, got bind={bind} for {nm}"
            else:
                assert bind == 1, f"expected STB_GLOBAL at/after sh_info={first_global}, got bind={bind} for {nm}"
        syms.append((nm, bind, stype, st_shndx, st_value, st_size))

    sym_by_name = {s[0]: s for s in syms}
    for exp_fn in ["main", "sidra_mix_sum", "sidra_make_big"]:
        assert exp_fn in sym_by_name, f"missing global function {exp_fn}"
        s = sym_by_name[exp_fn]
        assert s[1] == 1 and s[2] == 2 and s[3] == sects[".text"][0] and s[5] > 0, f"bad func sym {exp_fn}: {s}"
    assert "sdr_print_ln" in sym_by_name and sym_by_name["sdr_print_ln"][3] == 0, "expected SHN_UNDEF sdr_print_ln"

    # Verify .rela.text relocations
    rela_sh = sects[".rela.text"][1]
    text_sz = sects[".text"][1][5]
    seen_rtypes = set()
    for i in range(rela_sh[5] // 24):
        r_off, r_info, r_addend = struct.unpack_from("<QQq", data, rela_sh[4] + i * 24)
        sym_idx = r_info >> 32
        rtype = r_info & 0xFFFFFFFF
        assert 0 <= r_off < text_sz, f"reloc offset {r_off} out of .text ({text_sz})"
        assert 1 <= sym_idx < n_syms, f"bad reloc sym_idx {sym_idx}"
        seen_rtypes.add((rtype, r_addend))
    for req_rt in expected_text_relocs:
        assert any(rt == req_rt for rt, _ in seen_rtypes), f"expected reloc type {req_rt} in {path}, saw {seen_rtypes}"

    # Verify .rela.init_array
    ri_sh = sects[".rela.init_array"][1]
    assert ri_sh[5] >= 24
    r_off, r_info, r_addend = struct.unpack_from("<QQq", data, ri_sh[4])
    assert (r_info & 0xFFFFFFFF) == expected_data_reloc and r_addend == 0

parse_elf64(x64_path, 62, [2, 4], 1)     # EM_X86_64: R_X86_64_PC32(2), R_X86_64_PLT32(4), R_X86_64_64(1)
parse_elf64(arm64_path, 183, [275, 277, 283], 257)  # EM_AARCH64: ADR_PREL_PG_HI21(275), ADD_ABS_LO12_NC(277), CALL26(283), ABS64(257)

if objdump_bin:
    if multiarch_flag or host_arch in ("x86_64", "amd64"):
        dis_x64 = subprocess.check_output([objdump_bin, "-d", "-r", x64_path], text=True)
        assert "<unknown>" not in dis_x64 and "(bad)" not in dis_x64, f"invalid x86_64 encoding in disassembly:\n{dis_x64[:1200]}"
        assert "push" in dis_x64 and "call" in dis_x64 and "ret" in dis_x64 and "lea" in dis_x64, f"missing x86_64 mnemonics:\n{dis_x64[:1200]}"
        assert "R_X86_64_PLT32" in dis_x64 and "R_X86_64_PC32" in dis_x64

    if multiarch_flag or host_arch in ("aarch64", "arm64"):
        dis_arm = subprocess.check_output([objdump_bin, "-d", "-r", arm64_path], text=True)
        assert "<unknown>" not in dis_arm and ".word" not in dis_arm, f"invalid arm64 encoding in disassembly:\n{dis_arm[:1200]}"
        assert "adrp" in dis_arm and "R_AARCH64_CALL26" in dis_arm and "R_AARCH64_ADR_PREL_PG_HI21" in dis_arm
PY
then
    echo "[PASS] 01_cross_target_elf64_and_disasm (EM_X86_64 & EM_AARCH64 headers, .bss, .init_array, .symtab, .rela, disasm)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 01_cross_target_elf64_and_disasm"
    FAIL=$((FAIL + 1))
fi

# ============================================================================
# PART A2: Cold Z3 Negative Mutation Checks for Phase 3A Verified Kernels
# ============================================================================
if command -v z3 >/dev/null 2>&1; then
    if python3 - "$SIDRA" "$TMPDIR_P3A" <<'PY'
import os, pathlib, subprocess, sys

sidra, tmpdir = sys.argv[1], sys.argv[2]

def slice_between(path, start_marker, end_marker=None, extra_prefix=""):
    txt = pathlib.Path(path).read_text(encoding="utf-8")
    i = txt.index(start_marker)
    j = txt.index(end_marker, i) if end_marker else len(txt)
    return extra_prefix + txt[i:j]

def verify_mutants(group_name, base_src, mutants):
    base_path = os.path.join(tmpdir, f"p3a_base_{group_name}.sdr")
    pathlib.Path(base_path).write_text(base_src, encoding="utf-8")
    checked = set()
    for m_name, fn_name, old_s, new_s in mutants:
        if fn_name not in checked:
            r0 = subprocess.run([sidra, "verify", "--no-cache", "--fn", fn_name, base_path], capture_output=True, text=True)
            assert r0.returncode == 0, f"Unmutated {fn_name} in {group_name} failed:\n{r0.stdout}\n{r0.stderr}"
            checked.add(fn_name)
        assert old_s in base_src, f"Mutant target missing in {group_name}/{m_name}: {old_s!r}"
        mut_src = base_src.replace(old_s, new_s, 1)
        mut_path = os.path.join(tmpdir, f"p3a_mut_{group_name}_{m_name}.sdr")
        pathlib.Path(mut_path).write_text(mut_src, encoding="utf-8")
        r = subprocess.run([sidra, "verify", "--no-cache", "--fn", fn_name, mut_path], capture_output=True, text=True)
        out_all = (r.stdout + "\n" + r.stderr)
        assert r.returncode != 0, f"Mutant {group_name}/{m_name} ({fn_name}) NOT refuted by Z3!"
        assert fn_name in out_all and ("FAIL" in out_all or "postcondition" in out_all or "refuted" in out_all.lower() or "could not prove" in out_all.lower()), \
            f"Mutant {group_name}/{m_name} ({fn_name}) failed without a named verification refutation:\n{out_all}"

# Group 1: target.sdr
target_pure = slice_between("src/backend/target.sdr", "pub data TargetArch", "/// Format an object-level", extra_prefix="use std.option.{Option, Some, None}\n")
verify_mutants("target", target_pure, [
    ("linux_underscore", "targetSpecOf", "tsSymUnderscorePrefix: false,\n      tsGpArgCount: 8,", "tsSymUnderscorePrefix: true,\n      tsGpArgCount: 8,"),
    ("x64_gp_count", "targetSpecOf", "tsGpArgCount: 6,", "tsGpArgCount: 8,"),
    ("elf_global_direct", "objSymAddrUsesDirect", "OfElf64 -> isDefinedInObj && !isGlobal,", "OfElf64 -> isDefinedInObj,"),
    ("classify_linux_x64", "classifyNativeTarget", "else if (osCode == 1 && archCode == 1) Some(NtLinuxX86_64)", "else if (osCode == 1 && archCode == 1) Some(NtLinuxArm64)"),
])

# Group 2: elf.sdr
elf_prefix = slice_between("src/backend/target.sdr", "pub data TargetArch", "pub data TargetSpec") + "\n" + slice_between("src/backend/target.sdr", "pub data ObjSect", "pub data ObjSymDef") + "\n"
elf_pure = slice_between("src/backend/elf.sdr", "/// Round `off`", "// 2. Little-Endian", extra_prefix=elf_prefix)
verify_mutants("elf", elf_pure, [
    ("machine_x64", "elfMachineId", "TaX86_64 -> 62,", "TaX86_64 -> 183,"),
    ("sym_info_bind", "elfSymInfoByte", "<< 4) | (symType & 15)", "<< 3) | (symType & 15)"),
    ("rela_info_shift", "elfPackRelaInfo", "(symIdx << 32) | (rType & 4294967295)", "(symIdx << 16) | (rType & 4294967295)"),
    ("reloc_plt32", "elfRelocTypeCode", "(TaX86_64, OrkX64Plt32) -> 4,", "(TaX86_64, OrkX64Plt32) -> 2,"),
    ("reloc_call26", "elfRelocTypeCode", "(TaArm64, OrkArm64Branch26) -> 283,", "(TaArm64, OrkArm64Branch26) -> 282,"),
    ("reloc_mismatch_nonzero", "elfRelocTypeCode", "_ -> 0,", "_ -> 42,"),
    ("layout_shnum", "elfPlanLayout", "let shnum = 9\n      + (if (initFuncCount > 0) 2 else 0)", "let shnum = 9\n      + (if (initFuncCount > 0) 1 else 0)"),
])

# Group 3: x86_64_enc.sdr
x64_pure = slice_between("src/backend/x86_64_enc.sdr", "/// Round `n` up", "// 3. Low-Level")
verify_mutants("x64_enc", x64_pure, [
    ("rex_prefix_hi", "x64RexByte", "= 64\n  | (if (w) 8 else 0)", "= 48\n  | (if (w) 8 else 0)"),
    ("modrm_shift", "x64ModRmByte", "(modBits << 6) | ((reg & 7) << 3)", "(modBits << 6) | ((reg & 7) << 2)"),
    ("byte_reg_sil", "x64NeedsRex", "= w || reg >= 8 || rm >= 8 || (isByteReg && (reg >= 4 || rm >= 4))", "= w || reg >= 8 || rm >= 8 || (isByteReg && (reg >= 8 || rm >= 8))"),
    ("rbp_disp0_trap", "x64PlanMemMod", "if (disp == 0 && baseLow3 != 5)", "if (disp == 0)"),
    ("rsp_sib_missing", "x64PlanMemMod", "let needsSib = baseLow3 == 4;", "let needsSib = false;"),
    ("sysv_arg0_rdi", "x64SysVGpArgReg", "if (idx == 0) 7", "if (idx == 0) 6"),
    ("sysv_ret_rdx", "sysvX64StructSlotRegs", "else (if (eb0IsFp) 0 else 2)", "else (if (eb0IsFp) 0 else 1)"),
    ("sysv_arg_eb1_collision", "sysvX64StructSlotRegs", "x64SysVGpArgReg(if (eb0IsFp) gpBase else gpBase + 1)", "x64SysVGpArgReg(gpBase)"),
    ("frame_align16", "x64FramePreservesAlign16", "((8 + 8 + frameBytes) & 15) == 0", "((8 + frameBytes) & 15) == 0"),
])

# Group 4: SysV AMD64 struct classifier + placement + sret init SSOT
abi_sysv = slice_between("src/backend/roast/abi.sdr", "/// SysV AMD64", "/// Unified `Cell T`")
verify_mutants("abi_sysv", abi_sysv, [
    ("eb_int_dom", "mergeSysVAmd64EightbyteClass", "else if (acc == 1 || leaf == 1) 1", "else if (acc == 2 || leaf == 2) 2"),
    ("struct_gt16_mem", "classifySysVAmd64Struct", "if (byteSz > 16) SacMemory(byteSz, align)", "if (byteSz > 32) SacMemory(byteSz, align)"),
])

ra_sysv = slice_between("src/backend/regalloc.sdr", "/// Unified SysV AMD64", "/// Place a `CallArgKind` through the verified `sysvX64PlaceArg`")
verify_mutants("ra_sysv", ra_sysv, [
    ("sysv_struct_partial_consume", "sysvX64PlaceArg", "sxpNextGp: curGp, sxpNextFp: curFp, sxpNextStackOff: curStackOff + sSz,", "sxpNextGp: 6, sxpNextFp: curFp, sxpNextStackOff: curStackOff + sSz,"),
    ("sysv_gp_bound", "sysvX64PlaceArg", "if (curGp < 6) {", "if (curGp < 8) {"),
    ("sysv_sret_cursor_zero", "sysvX64PlanCallInit", "scipStartGpIdx: 1,", "scipStartGpIdx: 0,"),
    ("sysv_sret_reg_wrong", "sysvX64PlanCallInit", "scipSretPhysReg: 7,", "scipSretPhysReg: 0,"),
])

# Group 5: SIMD scalar unary load, roundeven sign-bit masks, and scalar-to-lane cast
simd_p3a = slice_between("src/backend/roast/simd.sdr", "/// Verified load-width selector for scalar SIMD unary", "/// Mutually exclusive destination-initialization")
verify_mutants("simd_p3a", simd_p3a, [
    ("simd_abs_raw_load", "planSimdScalarUnaryLoad", "if (elemBytes == 1) SsulSigned8", "if (elemBytes == 1) SsulRaw8"),
    ("simd_round_sign_zero", "fpRoundEvenSignMask", "fsbmSignMask: -9223372036854775807 - 1,", "fsbmSignMask: 0,"),
    ("simd_round_f32_sign_zero", "fpRoundEvenSignMask", "fsbmSignMask: 2147483648,", "fsbmSignMask: 0,"),
    ("simd_splat_int_to_f32_identity", "planSimdScalarToLaneCast", "else if (srcKind == 0) SslcI64ToF32", "else if (srcKind == 0) SslcIdentity"),
    ("simd_splat_int_to_f64_identity", "planSimdScalarToLaneCast", "else if (srcKind == 0) SslcI64ToF64", "else if (srcKind == 0) SslcIdentity"),
    ("simd_splat_f64_to_f32_identity", "planSimdScalarToLaneCast", "else if (srcKind == 4) SslcFpTrunc", "else if (srcKind == 4) SslcIdentity"),
    ("simd_splat_i32_to_u64_sext", "planSimdScalarToLaneCast", "(if (dstUnsigned) SslcZext32 else SslcSext32)", "SslcSext32"),
])
PY
    then
        echo "[PASS] 02_phase3a_verified_mutants (33/33 target, ELF64, x86_64, SysV ABI & SIMD mutants refuted by Z3)"
        PASS=$((PASS + 1))
    else
        echo "[FAIL] 02_phase3a_verified_mutants"
        FAIL=$((FAIL + 1))
    fi
else
    echo "[SKIP] 02_phase3a_verified_mutants (z3 not found)"
fi

# ============================================================================
# PART B: Live Native Differential Oracle (Darwin arm64, Linux arm64, Linux x86_64)
# ============================================================================

HOST_SUPPORTED=0
if [ "$UNAME_S" = "Darwin" ] && [ "$UNAME_M" = "arm64" ]; then
    HOST_SUPPORTED=1
elif [ "$UNAME_S" = "Linux" ] && { [ "$UNAME_M" = "x86_64" ] || [ "$UNAME_M" = "aarch64" ] || [ "$UNAME_M" = "arm64" ]; }; then
    HOST_SUPPORTED=1
fi

if [ "$HOST_SUPPORTED" -eq 0 ]; then
    echo "SKIP Part B: host $UNAME_S/$UNAME_M not in Phase 3A live targets"
    echo "Native Backend Phase 3A Summary: PASS=$PASS FAIL=$FAIL"
    [ "$FAIL" -eq 0 ]
    exit $?
fi

# 3. Core arithmetic, INT_MIN / -1 safety, bitwise, shifts, clz/ctz/popCount, Int32
run_oracle "03_int_arith_divmin_bits" <<'EOF'
use std.str.intToStr
use std.bits.{popCount, leadingZeros, trailingZeros}

def noinlineMin(): Int = -9223372036854775807 - 1
def noinlineNeg1(): Int = -1

def main(): Void = {
    let a = 1234567890123;
    let b = -9876543;
    printLn(intToStr(a + b));
    printLn(intToStr(a - b));
    printLn(intToStr(a * 7));
    printLn(intToStr(a / b));
    printLn(intToStr(a % b));
    printLn(intToStr(noinlineMin() / noinlineNeg1()));
    printLn(intToStr(noinlineMin() % noinlineNeg1()));
    printLn(intToStr((a & 65535) | (b & 255) ^ 170));
    printLn(intToStr((1 << 40) + (4096 >> 3) + ((-16) >>> 60)));
    printLn(intToStr(popCount(0)));
    printLn(intToStr(popCount(-1)));
    printLn(intToStr(popCount(0x5555555555555555)));
    printLn(intToStr(leadingZeros(0)));
    printLn(intToStr(leadingZeros(1 << 20)));
    printLn(intToStr(trailingZeros(0)));
    printLn(intToStr(trailingZeros(1 << 20)));
    let x32: Int32 = -2147483647i32 - 1i32;
    let y32: Int32 = -1i32;
    printLn(intToStr(i32ToInt(x32 / y32)));
    printLn(intToStr(i32ToInt(x32 % y32)))
}
EOF

# 4. IEEE-754 Float/Float32, NaN comparisons, conversions, min/max/sqrt/abs/neg
run_oracle "04_float_ieee_nan_conv" <<'EOF'
use std.str.{intToStr, floatToStr}
use std.math.{sqrt, abs}

def b2i(b: Bool): Int = if (b) 1 else 0

def main(): Void = {
    let a = 3.5;
    let b = -1.25;
    let nan = 0.0 / 0.0;
    printLn(floatToStr(a + b));
    printLn(floatToStr(a - b));
    printLn(floatToStr(a * b));
    printLn(floatToStr(a / b));
    printLn(floatToStr(sqrt(9.0)));
    printLn(floatToStr(abs(-7.5)));
    printLn(intToStr(b2i(nan == nan) * 100000 + b2i(nan != nan) * 10000 + b2i(nan < 1.0) * 1000 + b2i(nan <= 1.0) * 100 + b2i(nan > 1.0) * 10 + b2i(nan >= 1.0)));
    printLn(intToStr(b2i(1.0 < 2.0) * 1000 + b2i(2.0 <= 2.0) * 100 + b2i(3.0 > 2.0) * 10 + b2i(2.0 >= 3.0)));
    let f32a: Float32 = 1.5f32;
    let f32b: Float32 = -0.5f32;
    printLn(floatToStr(f32ToFloat(f32a + f32b) + f32ToFloat(f32a * f32b)));
    printLn(intToStr(floatToBits64(-0.0)));
    printLn(intToStr(f32ToBits32(-2.5f32)));
    printLn(intToStr(floatToInt(42.9) + floatToInt(-42.9)))
}
EOF

# 5. Multi-arg (>8 GP & >8 FP) stack spills, closures, ADTs, RC zero-leak
run_oracle "05_multiarg_adt_closure_rc" <<'EOF'
use std.str.intToStr

data Tree { Leaf(Int), Node(Tree, Int, Tree) }

def makeTree(d: Int, seed: Int): Tree =
    if (d <= 0) Leaf(seed)
    else Node(makeTree(d - 1, seed * 2 + 1), seed, makeTree(d - 1, seed * 2 + 2))

def sumTree(t: Tree): Int = match t {
    Leaf(x) -> x,
    Node(l, v, r) -> sumTree(l) + v + sumTree(r),
}

def sumMany(
    a0: Int, a1: Int, a2: Int, a3: Int, a4: Int, a5: Int, a6: Int, a7: Int, a8: Int, a9: Int,
    f0: Float, f1: Float, f2: Float, f3: Float, f4: Float, f5: Float, f6: Float, f7: Float, f8: Float, f9: Float
): Int =
    a0 + a1 * 2 + a2 * 3 + a3 * 4 + a4 * 5 + a5 * 6 + a6 * 7 + a7 * 8 + a8 * 9 + a9 * 10
    + floatToInt(f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8 + f9)

def applyTwice(f: Int -> Int, x: Int): Int = f(f(x))

def runWork(): Int = {
    let t = makeTree(7, 1);
    let s = sumTree(t);
    let k = 11;
    let c = applyTwice(x -> x + k, 5);
    let m = sumMany(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0);
    s + c + m
}

def main(): Void = {
    let base = gcHeapLiveBytes();
    let r1 = runWork();
    let r2 = runWork();
    let after = gcHeapLiveBytes();
    let leak = after - base;
    if (leak != 0) panic("unexpected RC heap leak: " + intToStr(leak));
    printLn(intToStr(r1) + "|" + intToStr(r2) + "|leak=" + intToStr(leak))
}
EOF

# 6. Full C ABI FFI: mixed GP/FP stack args, <=16B int/float/mixed structs, >16B sret structs (incl. 5 & 6 explicit GP args direct + indirect), Cell out-param, callbacks, exports, variadic
cat > "$TMPDIR_P3A/06_ffi_c.c" <<'EOF'
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdarg.h>
#include <string.h>

typedef struct { int64_t a; double b; } MixIntDbl;
typedef struct { double a; int64_t b; } MixDblInt;
typedef struct { float x; float y; float z; } Vec3f;
typedef struct { int64_t a; int64_t b; int64_t c; int64_t d; } Big32;

int64_t c_many_args(
    int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6, int64_t a7, int64_t a8,
    double d0, double d1, double d2, double d3, double d4, double d5, double d6, double d7, double d8
) {
    return a0 + a1*2 + a2*3 + a3*4 + a4*5 + a5*6 + a6*7 + a7*8 + a8*9
         + (int64_t)(d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8);
}

MixIntDbl c_swap_mix(MixDblInt in, int64_t delta) {
    MixIntDbl out;
    out.a = in.b + delta;
    out.b = in.a * 2.0;
    return out;
}

Vec3f c_scale_vec3f(Vec3f v, float s) {
    Vec3f r = { v.x * s, v.y * s, v.z * s };
    return r;
}

Big32 c_add_big32(Big32 x, Big32 y, int64_t k) {
    Big32 r = { x.a + y.a + k, x.b + y.b + k, x.c + y.c + k, x.d + y.d + k };
    return r;
}

Big32 c_big32_5gp(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e) {
    Big32 r = { a + b, c + d, e, a + e * 10 };
    return r;
}

Big32 c_big32_6gp(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t f) {
    Big32 r = { a + f, b + e, c + d, f * 100 + e * 10 + a };
    return r;
}

void c_fill_out(int64_t *pi, int32_t *pi32, MixIntDbl *pm) {
    *pi = *pi + 100;
    *pi32 = *pi32 - 7;
    pm->a += 5;
    pm->b += 1.5;
}

typedef Big32 (*big_cb_t)(MixIntDbl, int64_t);
int64_t c_invoke_big_cb(big_cb_t cb, MixIntDbl m, int64_t k) {
    Big32 r = cb(m, k);
    return r.a + r.b * 10 + r.c * 100 + r.d * 1000;
}

typedef Big32 (*big6_cb_t)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
int64_t c_invoke_big6_cb(big6_cb_t cb) {
    Big32 r = cb(1, 2, 3, 4, 5, 6);
    return r.a + r.b * 10 + r.c * 100 + r.d * 1000;
}

int64_t c_fmt_variadic(double x, double y, int64_t k) {
    char buf[64];
    int n = snprintf(buf, sizeof(buf), "%.1f:%.1f:%lld", x, y, (long long)k);
    return (int64_t)n + (int64_t)(unsigned char)buf[0];
}

extern int64_t sidra_exported_mix(MixIntDbl m, Big32 b);
int64_t c_call_sidra_export(void) {
    MixIntDbl m = { 7, 3.5 };
    Big32 b = { 1, 2, 3, 4 };
    return sidra_exported_mix(m, b);
}
EOF

cat > "$TMPDIR_P3A/06_ffi_sdr.sdr" <<'EOF'
use std.str.{intToStr, floatToStr}
use sys.ffi.{fnPtrTyped}

extern data MixIntDbl { a: Int, b: Float }
extern data MixDblInt { a: Float, b: Int }
extern data Vec3f { x: Float32, y: Float32, z: Float32 }
extern data Big32 { a: Int, b: Int, c: Int, d: Int }

extern "c_many_args" def cManyArgs(
    a0: Int, a1: Int, a2: Int, a3: Int, a4: Int, a5: Int, a6: Int, a7: Int, a8: Int,
    d0: Float, d1: Float, d2: Float, d3: Float, d4: Float, d5: Float, d6: Float, d7: Float, d8: Float
): Int
extern "c_swap_mix" def cSwapMix(x: MixDblInt, delta: Int): MixIntDbl
extern "c_scale_vec3f" def cScaleVec3f(v: Vec3f, s: Float32): Vec3f
extern "c_add_big32" def cAddBig32(x: Big32, y: Big32, k: Int): Big32
extern "c_big32_5gp" def cBig32_5gp(a: Int, b: Int, c: Int, d: Int, e: Int): Big32
extern "c_big32_6gp" def cBig32_6gp(a: Int, b: Int, c: Int, d: Int, e: Int, f: Int): Big32
extern ptr def callBig6Ind(fp: CFnPtr ((Int, Int, Int, Int, Int, Int) -> Big32), a: Int, b: Int, c: Int, d: Int, e: Int, f: Int): Big32
extern "c_fill_out" def cFillOut(pi: Cell Int, pi32: Cell Int32, pm: Cell MixIntDbl): Void
extern "c_invoke_big_cb" def cInvokeBigCb(cb: CFnPtr ((MixIntDbl, Int) -> Big32), m: MixIntDbl, k: Int): Int
extern "c_invoke_big6_cb" def cInvokeBig6Cb(cb: CFnPtr ((Int, Int, Int, Int, Int, Int) -> Big32)): Int
extern "c_fmt_variadic" def cFmtVariadic(x: Float, y: Float, k: Int): Int
extern "c_call_sidra_export" def cCallSidraExport(): Int

def makeBigCb(m: MixIntDbl, k: Int): Big32 =
    Big32 { a: m.a + k, b: floatToInt(m.b) + 1, c: k * 2, d: 3 }

def makeBig6Cb(a: Int, b: Int, c: Int, d: Int, e: Int, f: Int): Big32 =
    Big32 { a: a + f, b: b + e, c: c + d, d: f * 100 + e * 10 + a }

pub extern "sidra_exported_mix" def sidraExportedMix(m: MixIntDbl, b: Big32): Int =
    m.a + floatToInt(m.b * 2.0) + b.a + b.b * 2 + b.c * 3 + b.d * 4

def main(): Void = {
    let r1 = cManyArgs(1, 2, 3, 4, 5, 6, 7, 8, 9, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0);
    let sw = cSwapMix(MixDblInt { a: 4.25, b: 10 }, 5);
    let v3 = cScaleVec3f(Vec3f { x: 1.0f32, y: 2.0f32, z: 3.0f32 }, 2.5f32);
    let b32 = cAddBig32(Big32 { a: 1, b: 2, c: 3, d: 4 }, Big32 { a: 10, b: 20, c: 30, d: 40 }, 5);
    let b5 = cBig32_5gp(1, 2, 3, 4, 5);
    let b6 = cBig32_6gp(1, 2, 3, 4, 5, 6);
    let b6i = callBig6Ind(fnPtrTyped(cBig32_6gp), 1, 2, 3, 4, 5, 6);
    let cb6 = cInvokeBig6Cb(fnPtrTyped(makeBig6Cb));
    let ci: Cell Int = cell 23;
    let ci32: Cell Int32 = cell 50i32;
    let cm: Cell MixIntDbl = cell MixIntDbl { a: 11, b: 2.5 };
    cFillOut(ci, ci32, cm);
    let mOut = @cm;
    let cbRes = cInvokeBigCb(fnPtrTyped(makeBigCb), MixIntDbl { a: 4, b: 5.0 }, 6);
    let varRes = cFmtVariadic(1.5, 2.5, 99);
    let expRes = cCallSidraExport();
    printLn(
        intToStr(r1) + "|" + intToStr(sw.a) + ":" + floatToStr(sw.b)
        + "|" + floatToStr(f32ToFloat(v3.x + v3.y + v3.z))
        + "|" + intToStr(b32.a + b32.b + b32.c + b32.d)
        + "|" + intToStr(b5.a + b5.b + b5.c + b5.d) + ":" + intToStr(b6.d) + ":" + intToStr(b6i.d) + ":" + intToStr(cb6)
        + "|" + intToStr(@ci) + ":" + intToStr(i32ToInt(@ci32)) + ":" + intToStr(mOut.a) + ":" + floatToStr(mOut.b)
        + "|" + intToStr(cbRes) + "|" + intToStr(varRes) + "|" + intToStr(expRes)
    )
}
EOF

"$CC" -c "$TMPDIR_P3A/06_ffi_c.c" -o "$TMPDIR_P3A/06_ffi_c.o"
"$SIDRA" build --no-project --no-cache -O0 -c -o "$TMPDIR_P3A/06_llvm.o" "$TMPDIR_P3A/06_ffi_sdr.sdr"
"$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P3A/06_nat.o" "$TMPDIR_P3A/06_ffi_sdr.sdr"
"$CC" "$TMPDIR_P3A/06_llvm.o" "$TMPDIR_P3A/06_ffi_c.o" "$RUNTIME" -lm -pthread -o "$TMPDIR_P3A/06_llvm"
"$CC" "$TMPDIR_P3A/06_nat.o" "$TMPDIR_P3A/06_ffi_c.o" "$RUNTIME" -lm -pthread -o "$TMPDIR_P3A/06_nat"
OUT_L=$("$TMPDIR_P3A/06_llvm")
OUT_N=$("$TMPDIR_P3A/06_nat")
if [ "$OUT_L" = "$OUT_N" ]; then
    echo "[PASS] 06_c_abi_structs_sret_cb_variadic ($OUT_N)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 06_c_abi_structs_sret_cb_variadic: llvm='$OUT_L' nat='$OUT_N'"
    FAIL=$((FAIL + 1))
fi

# 6b. Linux direct variadic C callee (`va_arg` double + int64 -> verifies SysV AMD64 `al` XMM count directly)
if [ "$UNAME_S" = "Linux" ]; then
    cat > "$TMPDIR_P3A/06b_va_c.c" <<'EOF'
#include <stdint.h>
#include <stdarg.h>

int64_t c_direct_variadic(int64_t count, ...) {
    va_list ap;
    va_start(ap, count);
    double d1 = va_arg(ap, double);
    double d2 = va_arg(ap, double);
    int64_t k = va_arg(ap, int64_t);
    va_end(ap);
    return count * 1000 + (int64_t)(d1 * 10.0 + d2 * 10.0) + k;
}
EOF
    cat > "$TMPDIR_P3A/06b_va.sdr" <<'EOF'
use std.str.intToStr
extern "c_direct_variadic" def cDirectVariadic(count: Int, d1: Float, d2: Float, k: Int): Int
def main(): Void = printLn(intToStr(cDirectVariadic(3, 1.5, 2.5, 7)))
EOF
    "$CC" -c "$TMPDIR_P3A/06b_va_c.c" -o "$TMPDIR_P3A/06b_va_c.o"
    "$SIDRA" build --no-project --no-cache -O0 -c -o "$TMPDIR_P3A/06b_va_llvm.o" "$TMPDIR_P3A/06b_va.sdr"
    "$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P3A/06b_va_nat.o" "$TMPDIR_P3A/06b_va.sdr"
    "$CC" "$TMPDIR_P3A/06b_va_llvm.o" "$TMPDIR_P3A/06b_va_c.o" "$RUNTIME" -lm -pthread -o "$TMPDIR_P3A/06b_va_llvm"
    "$CC" "$TMPDIR_P3A/06b_va_nat.o" "$TMPDIR_P3A/06b_va_c.o" "$RUNTIME" -lm -pthread -o "$TMPDIR_P3A/06b_va_nat"
    VA_OUT_L=$("$TMPDIR_P3A/06b_va_llvm")
    VA_OUT_N=$("$TMPDIR_P3A/06b_va_nat")
    if [ "$VA_OUT_L" = "3047" ] && [ "$VA_OUT_N" = "3047" ]; then
        echo "[PASS] 06b_linux_direct_variadic_al ($VA_OUT_N)"
        PASS=$((PASS + 1))
    else
        echo "[FAIL] 06b_linux_direct_variadic_al: expected 3047, got llvm='$VA_OUT_L' nat='$VA_OUT_N'"
        FAIL=$((FAIL + 1))
    fi
fi

# 7. `.init_array` / `__mod_init_func` + C constructor in both link orders
cat > "$TMPDIR_P3A/07_init.sdr" <<'EOF'
use std.str.intToStr
def gBase: Int = 100
def gAcc: Cell Int = cell 0
extern init def setupCtor(): Void = { gAcc <- @gAcc + 16 }
pub extern "sidra_init_query" def sidraInitQuery(): Int = gBase + @gAcc
def main(): Void = printLn("main:" + intToStr(sidraInitQuery()))
EOF
cat > "$TMPDIR_P3A/07_ctor.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>
extern int64_t sidra_init_query(void);
__attribute__((constructor))
static void early_ctor(void) { printf("c_ctor:%lld\n", (long long)sidra_init_query()); }
EOF
"$CC" -c "$TMPDIR_P3A/07_ctor.c" -o "$TMPDIR_P3A/07_ctor.o"
"$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P3A/07_sdr.o" "$TMPDIR_P3A/07_init.sdr"
"$CC" "$TMPDIR_P3A/07_ctor.o" "$TMPDIR_P3A/07_sdr.o" "$RUNTIME" -lm -pthread -o "$TMPDIR_P3A/07_cf"
"$CC" "$TMPDIR_P3A/07_sdr.o" "$TMPDIR_P3A/07_ctor.o" "$RUNTIME" -lm -pthread -o "$TMPDIR_P3A/07_sf"
CF_OUT=$("$TMPDIR_P3A/07_cf")
SF_OUT=$("$TMPDIR_P3A/07_sf")
EXP_INIT="$(printf 'c_ctor:116\nmain:116')"
if [ "$CF_OUT" = "$EXP_INIT" ] && [ "$SF_OUT" = "$EXP_INIT" ]; then
    echo "[PASS] 07_init_array_both_link_orders"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 07_init_array_both_link_orders: cf='$CF_OUT' sf='$SF_OUT'"
    FAIL=$((FAIL + 1))
fi

# 8. `--no-main` / `--boot-sym` / `--export` / `.a` static library
cat > "$TMPDIR_P3A/08_lib.sdr" <<'EOF'
def gSeed: Int = 55
pub def compute(x: Int): Int = gSeed + x * 3
EOF
cat > "$TMPDIR_P3A/08_host.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>
extern void my_boot(void);
extern int64_t compute(int64_t x);
int main(void) {
    my_boot();
    printf("%lld:%lld\n", (long long)compute(10), (long long)compute(20));
    return 0;
}
EOF
"$SIDRA" build --no-project --no-cache --backend=native --runtime "$RUNTIME" --no-main --boot-sym my_boot --export compute -o "$TMPDIR_P3A/libmod.a" "$TMPDIR_P3A/08_lib.sdr"
"$CC" "$TMPDIR_P3A/08_host.c" "$TMPDIR_P3A/libmod.a" -lm -pthread -o "$TMPDIR_P3A/08_host"
LIB_OUT=$("$TMPDIR_P3A/08_host")
if [ "$LIB_OUT" = "85:115" ]; then
    echo "[PASS] 08_no_main_static_archive ($LIB_OUT)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 08_no_main_static_archive: got '$LIB_OUT'"
    FAIL=$((FAIL + 1))
fi

# 9. `std.conc` (AtomicInt, MVar, Chan, Task, Fiber, Actor, parTabulate) + L3 algebraic effects
run_oracle "09_conc_and_effects" <<'EOF'
use std.str.intToStr
use std.conc.{
    atomicNew, atomicAdd, atomicLoad, atomicCas,
    mvarEmpty, mvarPut, mvarTake,
    chanNew, chanSend, chanRecv,
    spawn, await,
    fiberSpawn, fiberYield, fiberAwait,
    actorSpawn, actorCall, actorSend, actorStop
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

# 10. `std.simd` parity (128-bit & 256-bit int/float, saturating, shifts, swizzleZero, fma, reductions, casts)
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
    // R1 regressions: unsigned narrow `simdAbs` (128-bit & 256-bit) and `simdRound` IEEE -0.0 sign-bit preservation
    let absU8: U8x16 = simdAbs(splat(254));
    let absU8Min: U8x16 = simdAbs(splat(128));
    let absU16: U16x8 = simdAbs(splat(65534));
    let absU32: U32x4 = simdAbs(splat(4294967294));
    let absU8w: U8x32 = simdAbs(splat(254));
    let absU16w: U16x16 = simdAbs(splat(65534));
    let absU32w: U32x8 = simdAbs(splat(4294967294));
    let r64a: F64x2 = simdRound(splat(-0.25));
    let r64b: F64x2 = simdRound(splat(-0.5));
    let r64c: F64x2 = simdRound(splat(-0.0));
    let r64d: F64x2 = simdRound(splat(0.5));
    let r64e: F64x2 = simdRound(splat(-1.5));
    let r32a: F32x4 = simdRound(splat(-0.25f32));
    let r32b: F32x4 = simdRound(splat(-0.5f32));
    let r32c: F32x4 = simdRound(splat(-0.0f32));
    let r32d: F32x4 = simdRound(splat(0.5f32));
    let r32e: F32x4 = simdRound(splat(-1.5f32));
    // R2 regressions: `simdMaskFirst(0..4)` on F32x4 & F64x4 (Int -> FP scalar splat sitofp) + tail sum
    let f32Vals: F32x4 = splat(3.0f32);
    let f64Vals: F64x4 = splat(3.0);
    let f32Bms = for (n = 0, s = "") {
        if (n <= 4) {
            let m: Mask L4 Float32 = simdMaskFirst(n);
            let sum = f32ToInt(reduceAdd(select(m, f32Vals, zero())));
            let part = intToStr(bitmask(m)) + "/" + intToStr(sum);
            continue(n + 1, if (n == 0) part else s + ":" + part)
        } else s
    };
    let f64Bms = for (n = 0, s = "") {
        if (n <= 4) {
            let m: Mask L4 Float = simdMaskFirst(n);
            let sum = floatToInt(reduceAdd(select(m, f64Vals, zero())));
            let part = intToStr(bitmask(m)) + "/" + intToStr(sum);
            continue(n + 1, if (n == 0) part else s + ":" + part)
        } else s
    };
    let m64x2: Mask L2 Float = simdMaskFirst(1);
    let m32x8: Mask L8 Float32 = simdMaskFirst(5);
    printLn(
        intToStr(reduceAdd(sel)) + "|" + intToStr(reduceAdd(mn)) + "|" + intToStr(reduceAdd(mx)) + "|"
        + intToStr(bitmask(mask)) + "|" + intToStr(reduceAdd(su)) + "|" + intToStr(reduceAdd(sd)) + "|"
        + intToStr(extract(sw, 0)) + "|" + intToStr(extract(sw, 1)) + "|"
        + floatToStr(reduceAdd(fm)) + "|" + floatToStr(reduceAdd(fr)) + "|"
        + floatToStr(extract(fs, 0)) + "|" + floatToStr(extract(fnan, 0)) + "|" + floatToStr(extract(fmax, 0)) + "|"
        + intToStr(reduceAdd(v8b)) + "|" + intToStr(reduceAdd(castV))
    );
    printLn(
        intToStr(extract(absU8, 0)) + ":" + intToStr(extract(absU8Min, 0)) + ":" + intToStr(extract(absU16, 0)) + ":" + intToStr(extract(absU32, 0))
        + "|" + intToStr(extract(absU8w, 0)) + ":" + intToStr(extract(absU16w, 0)) + ":" + intToStr(extract(absU32w, 0))
    );
    printLn(
        intToStr(floatToBits64(extract(r64a, 0))) + ":" + intToStr(floatToBits64(extract(r64b, 0))) + ":" + intToStr(floatToBits64(extract(r64c, 0)))
        + ":" + intToStr(floatToBits64(extract(r64d, 0))) + ":" + intToStr(floatToBits64(extract(r64e, 0)))
        + "|" + intToStr(f32ToBits32(extract(r32a, 0))) + ":" + intToStr(f32ToBits32(extract(r32b, 0))) + ":" + intToStr(f32ToBits32(extract(r32c, 0)))
        + ":" + intToStr(f32ToBits32(extract(r32d, 0))) + ":" + intToStr(f32ToBits32(extract(r32e, 0)))
    );
    printLn(f32Bms + "|" + f64Bms + "|" + intToStr(bitmask(m64x2)) + ":" + intToStr(bitmask(m32x8)))
}
EOF

# 11. Multi-CGU native `.o` build + warm cache hit + 1-module incremental rebuild (chained assertions + cache-hit check)
PROJ_DIR="$TMPDIR_P3A/mcgu_proj"
CACHE_DIR="$TMPDIR_P3A/mcgu_cache"
mkdir -p "$PROJ_DIR/src"
cat > "$PROJ_DIR/sidra.toml" <<'EOF'
name = "mcgu_p3a"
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
    && SIDRA_CACHE_DIR="$CACHE_DIR" SIDRA_CACHE_STATS=1 "$SIDRA" build --backend=native -O0 --runtime "$RUNTIME" -o "$PROJ_DIR/app1" >"$TMPDIR_P3A/mcgu_b1.log" 2>&1 \
    && O1="$("$PROJ_DIR/app1")" && [ "$O1" = "83" ] \
    && SIDRA_CACHE_DIR="$CACHE_DIR" SIDRA_CACHE_STATS=1 "$SIDRA" build --backend=native -O0 --runtime "$RUNTIME" -o "$PROJ_DIR/app2" >"$TMPDIR_P3A/mcgu_b2.log" 2>&1 \
    && O2="$("$PROJ_DIR/app2")" && [ "$O2" = "83" ] \
    && grep -qE "project_hit=1|cgu_hit=[1-9]" "$TMPDIR_P3A/mcgu_b2.log" \
    && printf 'pub def valA(x: Int): Int = x * 4 + 1\n' > "$PROJ_DIR/src/mod_a.sdr" \
    && SIDRA_CACHE_DIR="$CACHE_DIR" SIDRA_CACHE_STATS=1 "$SIDRA" build --backend=native -O0 --runtime "$RUNTIME" -o "$PROJ_DIR/app3" >"$TMPDIR_P3A/mcgu_b3.log" 2>&1 \
    && O3="$("$PROJ_DIR/app3")" && [ "$O3" = "93" ] \
    && grep -qE "cgu_hit=[1-9]" "$TMPDIR_P3A/mcgu_b3.log"
); then
    MCGU_OK=1
fi
if [ "$MCGU_OK" -eq 1 ]; then
    echo "[PASS] 11_multi_cgu_native_incremental (83 -> 83 [warm hit] -> 93 [incremental cgu hit])"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 11_multi_cgu_native_incremental"
    cat "$TMPDIR_P3A/mcgu_b1.log" "$TMPDIR_P3A/mcgu_b2.log" "$TMPDIR_P3A/mcgu_b3.log" 2>/dev/null || true
    FAIL=$((FAIL + 1))
fi

# 12. R2 fail-closed whole-project cache gate: pure Sidra hits `project_hit=1`, any external
#     `link_flags` (`libfoo.a`, `-L/-l`, `-Wl,-T`, or `LIBRARY_PATH`) fails closed (never skips link),
#     and flag-list boundaries (`["-DX=1,-DY=2"]` vs `["-DX=1", "-DY=2"]`) produce distinct project keys.
if python3 - "$SIDRA" "$RUNTIME" "$CC" "$TMPDIR_P3A" <<'PY'
import os, subprocess, sys

sidra, runtime, cc, root = [os.path.abspath(x) if i != 2 else x for i, x in enumerate(sys.argv[1:5])]

def make_archive(work_dir, lib_path, val):
    c_path = os.path.join(work_dir, f"foo_{val}.c")
    o_path = os.path.join(work_dir, f"foo_{val}.o")
    with open(c_path, "w") as f:
        f.write(f"#include <stdint.h>\nint64_t r1_foo_val(void) {{ return {val}; }}\n")
    subprocess.check_call([cc, "-c", c_path, "-o", o_path])
    if os.path.exists(lib_path):
        os.remove(lib_path)
    subprocess.check_call(["ar", "rcs", lib_path, o_path])

def build_and_run(proj_dir, cache_dir, out_bin, extra_env=None):
    env = dict(os.environ, SIDRA_CACHE_DIR=cache_dir, SIDRA_CACHE_STATS="1")
    env.pop("LIBRARY_PATH", None)
    env.pop("CCC_OVERRIDE_OPTIONS", None)
    if extra_env:
        env.update(extra_env)
    p = subprocess.run(
        [sidra, "build", "--backend=native", "--runtime", runtime, "-o", out_bin],
        cwd=proj_dir, env=env, capture_output=True, text=True,
    )
    assert p.returncode == 0, f"build failed:\n{p.stdout}\n{p.stderr}"
    out = subprocess.check_output([out_bin], text=True).strip()
    return out, p.stdout + p.stderr

# 12a. Pure Sidra project (empty `link_flags`, `LIBRARY_PATH`, and `CCC_OVERRIDE_OPTIONS`) hits `project_hit=1`,
#      while non-empty `LIBRARY_PATH` or `CCC_OVERRIDE_OPTIONS` fails closed without skipping link.
d_pure = os.path.join(root, "r2_pure_proj")
os.makedirs(os.path.join(d_pure, "src"))
cache_pure = os.path.join(root, "r2_pure_cache")
out_pure = os.path.join(d_pure, "app")
with open(os.path.join(d_pure, "sidra.toml"), "w") as f:
    f.write('[package]\nname = "r2_pure"\nversion = "0.1.0"\nentry = "src/main.sdr"\n')
with open(os.path.join(d_pure, "src", "main.sdr"), "w") as f:
    f.write('def main(): Void = printLn("PURE_OK")\n')

p1, pl1 = build_and_run(d_pure, cache_pure, out_pure)
assert p1 == "PURE_OK" and "project_hit=1" not in pl1, (p1, pl1)
p2, pl2 = build_and_run(d_pure, cache_pure, out_pure)
assert p2 == "PURE_OK" and "project_hit=1" in pl2, (p2, pl2)
p3, pl3 = build_and_run(d_pure, cache_pure, out_pure, extra_env={"LIBRARY_PATH": d_pure})
assert p3 == "PURE_OK" and "project_hit=1" not in pl3, (p3, pl3)
p4, pl4 = build_and_run(d_pure, cache_pure, out_pure, extra_env={"CCC_OVERRIDE_OPTIONS": "#"})
assert p4 == "PURE_OK" and "project_hit=1" not in pl4, (p4, pl4)

# 12b. Any external `link_flags` (direct `libfoo.a`, symlinked archive, or `-L/-l`) fails closed
#      (no `project_hit=1`) and immediately picks up replaced archives while reusing cached CGUs.
d_arc = os.path.join(root, "r1_arc_proj")
os.makedirs(os.path.join(d_arc, "src"))
lib_foo = os.path.join(d_arc, "libfoo.a")
cache_arc = os.path.join(root, "r1_arc_cache")
out_arc = os.path.join(d_arc, "app")
make_archive(d_arc, lib_foo, 111)
with open(os.path.join(d_arc, "sidra.toml"), "w") as f:
    f.write(f'[package]\nname = "r1_arc"\nversion = "0.1.0"\nentry = "src/main.sdr"\n\n[target.native]\nlink_flags = ["{lib_foo}"]\n')
with open(os.path.join(d_arc, "src", "main.sdr"), "w") as f:
    f.write('use std.str.intToStr\nextern "r1_foo_val" def fooVal(): Int\ndef main(): Void = printLn(intToStr(fooVal()))\n')

o1, l1 = build_and_run(d_arc, cache_arc, out_arc)
assert o1 == "111" and "project_hit=1" not in l1, (o1, l1)
o2, l2 = build_and_run(d_arc, cache_arc, out_arc)
assert o2 == "111" and "project_hit=1" not in l2 and "cgu_hit=1" in l2, (o2, l2)
make_archive(d_arc, lib_foo, 222)
o3, l3 = build_and_run(d_arc, cache_arc, out_arc)
assert o3 == "222" and "project_hit=1" not in l3, (o3, l3)

make_archive(d_arc, lib_foo, 333)
with open(os.path.join(d_arc, "sidra.toml"), "w") as f:
    f.write(f'[package]\nname = "r1_arc"\nversion = "0.1.0"\nentry = "src/main.sdr"\n\n[target.native]\nlink_flags = ["-L", "{d_arc}", "-lfoo"]\n')
o5, l5 = build_and_run(d_arc, cache_arc, out_arc)
assert o5 == "333" and "project_hit=1" not in l5, (o5, l5)
make_archive(d_arc, lib_foo, 444)
o6, l6 = build_and_run(d_arc, cache_arc, out_arc)
assert o6 == "444" and "project_hit=1" not in l6, (o6, l6)

# 12c. Flag-list boundary preservation: `["-DX=1,-DY=2"]` vs `["-DX=1", "-DY=2"]` must produce distinct project keys
d_flg = os.path.join(root, "r1_flag_proj")
os.makedirs(os.path.join(d_flg, "src"))
cache_flg = os.path.join(root, "r1_flag_cache")
out_flg = os.path.join(d_flg, "app")
with open(os.path.join(d_flg, "helper.c"), "w") as f:
    f.write("#include <stdint.h>\n#ifdef Y\nint64_t r1_flag_val(void) { return 200; }\n#else\nint64_t r1_flag_val(void) { return 100; }\n#endif\n")
with open(os.path.join(d_flg, "src", "main.sdr"), "w") as f:
    f.write('use std.str.intToStr\nextern "r1_flag_val" def flagVal(): Int\ndef main(): Void = printLn(intToStr(flagVal()))\n')

def write_flags_toml(flags_toml):
    with open(os.path.join(d_flg, "sidra.toml"), "w") as f:
        f.write(f'[package]\nname = "r1_flag"\nversion = "0.1.0"\nentry = "src/main.sdr"\n\n[target.native]\nc_sources = ["helper.c"]\nc_flags = {flags_toml}\n')

write_flags_toml('["-DX=1,-DY=2"]')
f1, fl1 = build_and_run(d_flg, cache_flg, out_flg)
assert f1 == "100" and "project_hit=1" not in fl1, (f1, fl1)
write_flags_toml('["-DX=1", "-DY=2"]')
f2, fl2 = build_and_run(d_flg, cache_flg, out_flg)
assert f2 == "200" and "project_hit=1" not in fl2, (f2, fl2)
write_flags_toml('["-DX=1,-DY=2"]')
f3, fl3 = build_and_run(d_flg, cache_flg, out_flg)
assert f3 == "100" and "project_hit=1" not in fl3, (f3, fl3)

deps_files = []
for dirpath, _dirs, fns in os.walk(cache_flg):
    for fn in fns:
        if fn.startswith("p_") and fn.endswith(".deps"):
            deps_files.append(fn)
assert len(set(deps_files)) >= 2, f"expected distinct project cache keys for distinct flag boundaries, got {deps_files}"
PY
then
    echo "[PASS] 12_r1_proj_cache_link_inputs_and_flag_boundaries (pure project_hit, ext link_flags/LIBRARY_PATH fail-closed, flag boundary keys)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 12_r1_proj_cache_link_inputs_and_flag_boundaries"
    FAIL=$((FAIL + 1))
fi

# ── Test 13: Cross-module noreturn summary cache invalidation & SIDRA_JOBS=1/4 parity ──
if python3 - "$SIDRA" "$RUNTIME" "$TMPDIR_P3A" <<'PY'
import hashlib, os, subprocess, sys
sidra, rt, root = sys.argv[1], sys.argv[2], sys.argv[3]
proj = os.path.join(root, "r1_noreturn_proj")
os.makedirs(os.path.join(proj, "src"), exist_ok=True)
cache_dir = os.path.join(root, "r1_noreturn_cache")
with open(os.path.join(proj, "sidra.toml"), "w") as f:
    f.write('[package]\nname = "r1_nr"\nversion = "0.1.0"\nentry = "src/main.sdr"\n')
with open(os.path.join(proj, "src", "main.sdr"), "w") as f:
    f.write('use helper.{maybeStop}\npub def main(): Void = { maybeStop(); printLn("AFTER") }\n')

# Step A: block-end panic in external module -> SIDRA_JOBS=1 and SIDRA_JOBS=4 MUST match identically.
with open(os.path.join(proj, "src", "helper.sdr"), "w") as f:
    f.write('pub def maybeStop(): Void = { let _ = 1; panic("stop") }\n')

def build_bin(out_path, jobs, no_cache):
    env = dict(os.environ, SIDRA_CACHE_DIR=cache_dir, SIDRA_JOBS=str(jobs))
    cmd = [sidra, "build", "--backend=native", "-O0", "--runtime", rt, "-o", out_path]
    if no_cache:
        cmd.append("--no-cache")
    p = subprocess.run(cmd, cwd=proj, env=env, capture_output=True, text=True)
    assert p.returncode == 0, f"build failed (jobs={jobs}, no_cache={no_cache}):\n{p.stdout}\n{p.stderr}"

bin_j1 = os.path.join(root, "r1_nr_j1")
bin_j4 = os.path.join(root, "r1_nr_j4")
build_bin(bin_j1, 1, True)
build_bin(bin_j4, 4, True)
d1 = subprocess.check_output(["objdump", "-d", bin_j1], text=True).splitlines()[2:]
d4 = subprocess.check_output(["objdump", "-d", bin_j4], text=True).splitlines()[2:]
assert d1 == d4, "SIDRA_JOBS=1 vs 4 disassembly mismatch on block-end panic"
# Verify the instruction immediately after the call to `maybeStop` inside the Sidra `main`
# function (not anywhere else in the binary) is a noreturn trap (`brk` on ARM64, `ud2` on x86_64).
in_main = False
saw_call_then_trap = False
for i, ln in enumerate(d1):
    if ln.endswith(">:"):
        in_main = ("_sdr_nf_main" in ln)
    elif in_main and "maybeStop" in ln and i + 1 < len(d1):
        nxt = d1[i + 1]
        if "brk" in nxt or "ud2" in nxt:
            saw_call_then_trap = True
            break
assert saw_call_then_trap, "expected brk/ud2 immediately after maybeStop call inside _sdr_nf_main"

# Step B: warm cached build with panic -> then flip helper to normal printLn (same signature!).
# Caller CGU cache key MUST invalidate so warm binary prints SAFE + AFTER (never stale trap).
bin_warm = os.path.join(root, "r1_nr_warm")
build_bin(bin_warm, 4, False)
p_panic = subprocess.run([bin_warm], capture_output=True, text=True)
assert p_panic.returncode != 0, f"expected panic exit, got {p_panic.returncode}"

with open(os.path.join(proj, "src", "helper.sdr"), "w") as f:
    f.write('pub def maybeStop(): Void = { printLn("SAFE") }\n')
build_bin(bin_warm, 4, False)
p_ok = subprocess.run([bin_warm], capture_output=True, text=True)
assert p_ok.returncode == 0 and p_ok.stdout.strip() == "SAFE\nAFTER", (p_ok.returncode, p_ok.stdout, p_ok.stderr)
PY
then
    echo "[PASS] 13_r1_noreturn_summary_cache_and_j1_j4 (block-end panic j1==j4 & warm noreturn->return invalidation)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 13_r1_noreturn_summary_cache_and_j1_j4"
    FAIL=$((FAIL + 1))
fi

echo ""
echo "Native Backend Phase 3A Summary: PASS=$PASS FAIL=$FAIL"
[ "$FAIL" -eq 0 ]

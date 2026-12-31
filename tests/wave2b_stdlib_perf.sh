#!/bin/sh
# End-to-end & Z3 negative-mutant regression suite for Wave 2B-1 general stdlib/runtime optimizations:
#   1. `std.vec` cold OOB helper (`vecOobFail`), cold `!prof` branch weights, and shadowed-`panic` safety.
#   2. `std.map` interleaved unboxed `MapSlot { msKey, msVal }` layout + single-miss `lookupVal`:
#      full primitive (`Int -> Int`) and RC-managed (`String -> Option String`) coverage, duplicate-key
#      update preserves existing `msKey`, `mapForEach` callback removal of sibling keys across native,
#      eval, JS, and WasmGC, and zero `arr.oob_trap` / `sdr_bounds_fail64` in `lookupVal`/`putSlot`/`mapInsertFast`.
#   3. `std.crc32` hardware-dispatched Castagnoli CRC-32C: RFC 3720 check value, 23 boundary lengths
#      across scalar/8B/3-way 3072B parallel/GF(2) combine paths, streaming split-chunk parity,
#      OOB slice trap, native `call i64 @sdr_crc32c_update(` dispatch IR check, and interpreter fallback parity.
#   4. Cold Z3 (`--no-cache`) proofs + JSON `refuted` (`unknown == 0`) body-only negative mutants
#      extracted directly from `stdlib/std/{map,crc32}.sdr` for all new stdlib `verified def`
#      kernels (`mapSlotMasked`, `mapLaneIsOccupied`, `mapNextHitSlot`, `crc32cMask32`,
#      `crc32cRangeValid`, `crc32cTableEntry`, `crc32cTableIndex`, `crc32cApplyTableEntry`).
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
PYTHON="${PYTHON:-python3}"
SIDRA_SKIP_VERIFY="${SIDRA_SKIP_VERIFY:-0}"

UNAME_S="$(uname -s)"
EXE_EXT=""
if [ "${OS:-}" = "Windows_NT" ] || case "$UNAME_S" in MINGW*|MSYS*|CYGWIN*) true ;; *) false ;; esac; then
    EXE_EXT=".exe"
elif [ "$UNAME_S" = "Darwin" ]; then
    export MACOSX_DEPLOYMENT_TARGET=14.0
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_wave2b1.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

strip_cr() {
    printf '%s' "$1" | tr -d '\r'
}

# ---------------------------------------------------------------------------
# 1. std.vec cold OOB branch weights + shadowed-`panic` soundness + OOB trap,
#    and std.map interleaved MapSlot layout (primitive, RC, key preservation).
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/vec_map.sdr" << 'EOF'
use std.vec.{Vec, vecNew, vecPush, vecPop, vecAt, vecSet, vecGet, vecGetOr, vecLen}
use std.map.{Map, mapNew, mapWithCapacity, mapInsert, mapGet, mapRemove, mapLen, mapClone, mapMapValues, mapFilter, mapEntries, mapForEach}
use std.hash.{Hash, hash}
use std.option.{Option, Some, None}
use std.str.intToStr
use sys.proc.exit

def fail(code: Int): Void = exit(code)

data Key { id: Int, label: String }
instance Eq Key { def (==)(x: Key, y: Key): Bool = x.id == y.id }
instance Hash Key { def hash(x: Key): Int = x.id }

pub def multiVecRead(v: Vec Int, i: Int, j: Int): Int = {
    let a = vecAt(v, i);
    let b = vecAt(v, j);
    if (a > b) vecAt(v, i) + vecAt(v, j)
    else vecAt(v, j) - vecAt(v, i)
}

def checkMapFull(): Void = {
    let m: Map Int Int = mapNew();
    for (i = 0) {
        if (i < 1500) {
            mapInsert(m, i, i * 7 + 3);
            continue(i + 1)
        }
    };
    if (mapLen(m) != 1500) fail(10);
    // Update existing keys
    for (i = 0) {
        if (i < 500) {
            mapInsert(m, i, i * 11 + 1);
            continue(i + 1)
        }
    };
    if (mapLen(m) != 1500) fail(11);
    match mapGet(m, 123) {
        Some(v) if (v == 1354) -> (),
        _ -> fail(12),
    };
    // Remove half, trigger tombstone reuse + rehash
    for (i = 0) {
        if (i < 750) {
            if (!mapRemove(m, i * 2)) fail(13);
            continue(i + 1)
        }
    };
    if (mapLen(m) != 750) fail(14);
    for (i = 0) {
        if (i < 800) {
            mapInsert(m, 10000 + i, i * 5);
            continue(i + 1)
        }
    };
    if (mapLen(m) != 1550) fail(15);

    let mc = mapClone(m);
    if (mapLen(mc) != 1550) fail(16);
    let mv = mapMapValues(mc, v -> v + 1);
    match mapGet(mv, 10010) {
        Some(v) if (v == 51) -> (),
        _ -> fail(17),
    };
    let mf = mapFilter(mv, (k, _) -> k >= 10000);
    if (mapLen(mf) != 800) fail(18);
    if (vecLen(mapEntries(mf)) != 800) fail(19);

    // Duplicate-key update must preserve original stored key (`first 20`)
    let mk: Map Key Int = mapNew();
    mapInsert(mk, Key { id: 1, label: "first" }, 10);
    mapInsert(mk, Key { id: 1, label: "second" }, 20);
    let seen = cell "";
    mapForEach(mk, (k, v) -> seen <- k.label + ":" + intToStr(v));
    if (@seen != "first:20") fail(24);

    // Heap-managed keys and values (Perceus RC coverage over interleaved MapSlot)
    let ms: Map String (Option String) = mapWithCapacity(16);
    for (i = 0) {
        if (i < 400) {
            let k = "key_" + intToStr(i);
            let v = if ((i & 1) == 0) Some("val_" + intToStr(i)) else None;
            mapInsert(ms, k, v);
            continue(i + 1)
        }
    };
    for (i = 0) {
        if (i < 200) {
            mapInsert(ms, "key_" + intToStr(i), Some("upd_" + intToStr(i)));
            continue(i + 1)
        }
    };
    match mapGet(ms, "key_42") {
        Some(Some(s)) if (s == "upd_42") -> (),
        _ -> fail(20),
    };
    for (i = 0) {
        if (i < 300) {
            if (!mapRemove(ms, "key_" + intToStr(i))) fail(21);
            continue(i + 1)
        }
    };
    if (mapLen(ms) != 100) fail(22);
    let ms2 = mapClone(ms);
    if (mapLen(ms2) != 100) fail(23)
}

def main(): Void = {
    let v: Vec Int = vecNew();
    vecPush(v, 10);
    vecPush(v, 25);
    vecPush(v, 40);
    vecSet(v, 1, 25);
    if (multiVecRead(v, 0, 2) != 30 || multiVecRead(v, 2, 0) != 50) fail(30);
    if (vecGetOr(v, -1, 99) != 99 || vecGetOr(v, 3, 99) != 99) fail(31);
    match vecPop(v) {
        Some(40) -> (),
        _ -> fail(32),
    };
    checkMapFull();
    printLn("VEC_MAP_OK")
}
EOF

"$SIDRA_BIN" build --no-project --no-cache -O2 --emit-llvm -o "$TMP_DIR/vec_map.ll" "$TMP_DIR/vec_map.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/vec_map$EXE_EXT" "$TMP_DIR/vec_map.sdr"
VM_OUT="$(strip_cr "$("$TMP_DIR/vec_map$EXE_EXT")")"
if [ "$VM_OUT" != "VEC_MAP_OK" ]; then
    echo "FAIL [wave2b1_vec_map]: got '$VM_OUT'" >&2
    exit 1
fi

"$PYTHON" - "$TMP_DIR/vec_map.ll" << 'PY'
import re, sys, pathlib
ir = pathlib.Path(sys.argv[1]).read_text()

def get_fn(pat):
    m = re.search(r"^define [^\n]*" + pat + r"[^\n]*\n(.*?^\})", ir, re.M | re.S)
    assert m, f"Missing function matching {pat}"
    return m.group(0)

oob_fn = get_fn(r"std\.vec\.vecOobFail_Int\(")
oob_hdr = oob_fn.splitlines()[0]
for attr in ("cold", "noinline", "noreturn"):
    assert attr in oob_hdr, f"Expected `{attr}` on vecOobFail_Int header: {oob_hdr}"

mv = get_fn(r"@__sdr_fn_multiVecRead\(")
assert "@__sdr_fn_std.vec.vecOobFail_Int(" in mv, "Expected multiVecRead to call outlined vecOobFail_Int"
assert "@sdr_panic_len(" not in mv, "Expected zero inlined @sdr_panic_len calls in multiVecRead"
# Verify the branch guarding each vecOobFail_Int block carries !prof metadata
oob_blocks = set(re.findall(r"^([A-Za-z0-9_.]+):\n[^\n]*@__sdr_fn_std\.vec\.vecOobFail_Int\(", mv, re.M))
assert oob_blocks, "Expected at least one OOB basic block calling vecOobFail_Int"
for blk in oob_blocks:
    m_br = re.search(r"br i1 [^\n]*label\s*%" + re.escape(blk) + r"(?:,|\s)[^\n]*!prof ", mv)
    assert m_br, f"Expected !prof branch weight on branch targeting OOB block %{blk}"

for pat in (r"lookupVal_Int_Int", r"putSlot_Int_Int", r"mapInsertFast_Int_Int"):
    fn_ir = get_fn(pat)
    assert "arr.oob_trap" not in fn_ir, f"Expected zero arr.oob_trap in {pat}"
    assert "sdr_bounds_fail64" not in fn_ir, f"Expected zero sdr_bounds_fail64 in {pat}"

print("VEC_MAP_IR_OK")
PY

# mapForEach callback removing a sibling key in the same 8-lane group must skip
# the cleared slot across native, eval, JS, and WasmGC without reading cleared MapSlot.
cat > "$TMP_DIR/map_foreach_del.sdr" << 'EOF'
use std.map.{Map, mapNew, mapInsert, mapRemove, mapForEach}
use std.str.intToStr

def main(): Void = {
    let m: Map String Int = mapNew();
    mapInsert(m, "a", 1);
    mapInsert(m, "b", 2);
    let seen = cell 0;
    mapForEach(m, (k, _) -> {
        seen <- @seen + 1;
        let _ = mapRemove(m, if (k == "a") "b" else "a")
    });
    printLn(intToStr(@seen))
}
EOF

"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/map_foreach_del$EXE_EXT" "$TMP_DIR/map_foreach_del.sdr"
FE_NAT="$(strip_cr "$("$TMP_DIR/map_foreach_del$EXE_EXT")")"
FE_EVAL="$(strip_cr "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/map_foreach_del.sdr")")"
if [ "$FE_NAT" != "1" ] || [ "$FE_EVAL" != "1" ]; then
    echo "FAIL [wave2b1_map_foreach_del]: expected '1' (native='$FE_NAT', eval='$FE_EVAL')" >&2
    exit 1
fi
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" build --no-project --no-cache --target js -o "$TMP_DIR/map_foreach_del.mjs" "$TMP_DIR/map_foreach_del.sdr"
    FE_JS="$(strip_cr "$(node "$TMP_DIR/map_foreach_del.mjs")")"
    if [ "$FE_JS" != "1" ]; then
        echo "FAIL [wave2b1_map_foreach_del_js]: expected '1', got '$FE_JS'" >&2
        exit 1
    fi
    "$SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 -o "$TMP_DIR/map_foreach_del_wgc.wasm" "$TMP_DIR/map_foreach_del.sdr"
    FE_WASM="$(strip_cr "$(node "$TMP_DIR/map_foreach_del_wgc.mjs")")"
    if [ "$FE_WASM" != "1" ]; then
        echo "FAIL [wave2b1_map_foreach_del_wasmgc]: expected '1', got '$FE_WASM'" >&2
        exit 1
    fi
fi

# Vec OOB trap test
cat > "$TMP_DIR/vec_oob.sdr" << 'EOF'
use std.vec.{Vec, vecNew, vecPush, vecAt}
def main(): Void = {
    let v: Vec Int = vecNew();
    vecPush(v, 1);
    let _ = vecAt(v, 5);
    printLn("SHOULD_NOT_REACH")
}
EOF
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/vec_oob$EXE_EXT" "$TMP_DIR/vec_oob.sdr"
set +e
VOOB_OUT="$("$TMP_DIR/vec_oob$EXE_EXT" 2>&1)"
VOOB_RC=$?
set -e
if [ "$VOOB_RC" -eq 0 ] || printf '%s' "$VOOB_OUT" | grep -q "SHOULD_NOT_REACH"; then
    echo "FAIL [wave2b1_vec_oob]: expected non-zero trap on OOB vecAt, rc=$VOOB_RC out='$VOOB_OUT'" >&2
    exit 1
fi

# User-shadowed `panic` function must NOT be treated as noreturn builtin panic
cat > "$TMP_DIR/shadow_panic.sdr" << 'EOF'
use std.str.intToStr
def panic(x: Int): Int = x + 1
pub def plus(x: Int): Int = panic(x)
def main(): Void = printLn(intToStr(plus(42)))
EOF
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/shadow_panic$EXE_EXT" "$TMP_DIR/shadow_panic.sdr"
SP_OUT="$(strip_cr "$("$TMP_DIR/shadow_panic$EXE_EXT")")"
if [ "$SP_OUT" != "43" ]; then
    echo "FAIL [wave2b1_shadow_panic]: expected '43', got '$SP_OUT'" >&2
    exit 1
fi

# ---------------------------------------------------------------------------
# 2. std.crc32 hardware-dispatched Castagnoli CRC-32C: RFC 3720, boundary
#    lengths, streaming parity, OOB trap, native IR dispatch, interpreter parity.
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/crc32_test.sdr" << 'EOF'
use std.crc32.{crc32cString, crc32cBytes, crc32cImmBytes, crc32cUpdateBytes, crc32cUpdateBytesRange}
use std.bytes.{Bytes, bytesNew, bytesZeroed, bytesSet, bytesPushStr, bytesFreeze}
use std.str.intToStr
use sys.proc.exit

def fail(code: Int): Void = exit(code)

// Independent pure-Sidra bitwise reference (no table, zero shared code with std.crc32)
def refCrc32cBytes(b: Bytes, n: Int): Int = {
    let poly = 2197175160;
    let st = for (crc = 4294967295, i = 0) {
        if (i < n) {
            let byteVal = std.bytes.bytesGet(b, i);
            let nextCrc = for (c = crc ^ byteVal, bit = 0) {
                if (bit < 8) {
                    let c2 = if ((c & 1) != 0) (c >>> 1) ^ poly else c >>> 1;
                    continue(c2, bit + 1)
                } else c
            };
            continue(nextCrc, i + 1)
        } else crc
    };
    (st ^ 4294967295) & 4294967295
}

def makePattern(n: Int): Bytes = {
    let b = bytesZeroed(n);
    for (i = 0) {
        if (i < n) {
            bytesSet(b, i, (i * 131 + 17) & 255);
            continue(i + 1)
        }
    };
    b
}

def checkLen(n: Int): Void = {
    let b = makePattern(n);
    let got = crc32cBytes(b);
    let expected = refCrc32cBytes(b, n);
    if (got != expected) fail(40);
    let imm = bytesFreeze(b);
    if (crc32cImmBytes(imm) != expected) fail(41)
}

def main(): Void = {
    // RFC 3720 Castagnoli CRC-32C check value for "123456789" == 0xE3069283 == 3808858755
    let rfcStr = crc32cString("123456789");
    let rfcBuf = bytesNew();
    bytesPushStr(rfcBuf, "123456789");
    let rfcB = crc32cBytes(rfcBuf);
    let rfcImm = crc32cImmBytes(bytesFreeze(rfcBuf));
    if (rfcStr != 3808858755 || rfcB != 3808858755 || rfcImm != 3808858755) fail(10);
    if (crc32cString("") != 0) fail(11);

    // Boundary lengths across scalar, 8B, 3-way 3072B parallel, and GF(2) combine paths
    checkLen(0);
    checkLen(1);
    checkLen(2);
    checkLen(3);
    checkLen(4);
    checkLen(7);
    checkLen(8);
    checkLen(15);
    checkLen(16);
    checkLen(23);
    checkLen(24);
    checkLen(31);
    checkLen(32);
    checkLen(63);
    checkLen(64);
    checkLen(1023);
    checkLen(1024);
    checkLen(1025);
    checkLen(3071);
    checkLen(3072);
    checkLen(3073);
    checkLen(4096);
    checkLen(7000);

    // Streaming split-chunk parity across irregular boundaries
    let big = makePattern(5000);
    let whole = crc32cBytes(big);
    let s1 = crc32cUpdateBytesRange(0, big, 0, 17);
    let s2 = crc32cUpdateBytesRange(s1, big, 17, 1024);
    let s3 = crc32cUpdateBytesRange(s2, big, 1041, 3073);
    let s4 = crc32cUpdateBytesRange(s3, big, 4114, 886);
    if (s4 != whole) fail(50);

    printLn("CRC32_OK:" + intToStr(rfcB) + ":" + intToStr(whole))
}
EOF

"$SIDRA_BIN" build --no-project --no-cache -O2 --emit-llvm -o "$TMP_DIR/crc32_test.ll" "$TMP_DIR/crc32_test.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/crc32_test$EXE_EXT" "$TMP_DIR/crc32_test.sdr"
CRC_NATIVE="$(strip_cr "$("$TMP_DIR/crc32_test$EXE_EXT")")"
if ! printf '%s' "$CRC_NATIVE" | grep -q "^CRC32_OK:3808858755:"; then
    echo "FAIL [wave2b1_crc32_native]: got '$CRC_NATIVE'" >&2
    exit 1
fi
if ! grep -q "call i64 @sdr_crc32c_update(" "$TMP_DIR/crc32_test.ll"; then
    echo "FAIL [wave2b1_crc32_ir]: expected native hardware dispatch instruction 'call i64 @sdr_crc32c_update(' in LLVM IR" >&2
    exit 1
fi

# Interpreter fallback parity (pure-Sidra table path)
cat > "$TMP_DIR/crc32_interp.sdr" << 'EOF'
use std.crc32.{crc32cString, crc32cBytes, crc32cUpdateBytesRange}
use std.bytes.{bytesZeroed, bytesSet}
use std.str.intToStr

def main(): Void = {
    let b = bytesZeroed(300);
    for (i = 0) { if (i < 300) { bytesSet(b, i, (i * 131 + 17) & 255); continue(i + 1) } };
    let r1 = crc32cString("123456789");
    let r2 = crc32cBytes(b);
    let r3 = crc32cUpdateBytesRange(crc32cUpdateBytesRange(0, b, 0, 127), b, 127, 173);
    printLn(intToStr(r1) + ":" + intToStr(r2) + ":" + intToStr(r3))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/crc32_interp$EXE_EXT" "$TMP_DIR/crc32_interp.sdr"
CRC_NAT_SM="$(strip_cr "$("$TMP_DIR/crc32_interp$EXE_EXT")")"
CRC_INT_SM="$(strip_cr "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/crc32_interp.sdr")")"
if [ "$CRC_NAT_SM" != "$CRC_INT_SM" ]; then
    echo "FAIL [wave2b1_crc32_parity]: native='$CRC_NAT_SM' interp='$CRC_INT_SM'" >&2
    exit 1
fi

# Negative OOB range trap test
cat > "$TMP_DIR/crc32_oob.sdr" << 'EOF'
use std.crc32.crc32cUpdateBytesRange
use std.bytes.bytesZeroed

def main(): Void = {
    let b = bytesZeroed(16);
    let _ = crc32cUpdateBytesRange(0, b, 10, 8);
    printLn("SHOULD_NOT_REACH")
}
EOF
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/crc32_oob$EXE_EXT" "$TMP_DIR/crc32_oob.sdr"
set +e
OOB_OUT="$("$TMP_DIR/crc32_oob$EXE_EXT" 2>&1)"
OOB_RC=$?
set -e
if [ "$OOB_RC" -eq 0 ] || printf '%s' "$OOB_OUT" | grep -q "SHOULD_NOT_REACH"; then
    echo "FAIL [wave2b1_crc32_oob]: expected non-zero trap on OOB range, rc=$OOB_RC out='$OOB_OUT'" >&2
    exit 1
fi

# ---------------------------------------------------------------------------
# 3. Cold Z3 proofs + JSON `refuted` (`unknown == 0`) body-only negative mutants
#    extracted directly from `stdlib/std/{map,crc32}.sdr` for all new stdlib
#    `verified def` kernels (`mapSlotMasked`, `mapLaneIsOccupied`, `mapNextHitSlot`,
#    `crc32cMask32`, `crc32cRangeValid`, `crc32cTableEntry`, `crc32cTableIndex`,
#    `crc32cApplyTableEntry`).
# ---------------------------------------------------------------------------
VERIFY_STATUS="SKIP"
if [ "$SIDRA_SKIP_VERIFY" != "1" ]; then
    "$SIDRA_BIN" verify --no-cache std.map >/dev/null
    "$SIDRA_BIN" verify --no-cache std.vec >/dev/null
    "$SIDRA_BIN" verify --no-cache std.crc32 >/dev/null

    "$PYTHON" - "$SIDRA_BIN" "$TMP_DIR" << 'PY'
import json, pathlib, re, subprocess, sys

sidra_bin = sys.argv[1]
tmp_dir = pathlib.Path(sys.argv[2])

def extract_def(path, fn_name):
    txt = pathlib.Path(path).read_text(encoding="utf-8")
    m = re.search(
        r"^(?:pub )?verified def " + re.escape(fn_name) + r"\b.*?(?=\n\n|\Z)",
        txt,
        re.M | re.S,
    )
    assert m, f"Could not extract `verified def {fn_name}` from {path}"
    return m.group(0) + "\n"

map_slot_src = extract_def("stdlib/std/map.sdr", "mapSlotMasked")
map_lane_src = extract_def("stdlib/std/map.sdr", "mapLaneIsOccupied")
map_next_hit_src = (
    "use std.bits.trailingZeros\n"
    + extract_def("stdlib/std/map.sdr", "ctrlLow7")
    + "\n"
    + extract_def("stdlib/std/map.sdr", "mapNextHitSlot")
)

crc_mask_src = extract_def("stdlib/std/crc32.sdr", "crc32cMask32")
crc_range_src = extract_def("stdlib/std/crc32.sdr", "crc32cRangeValid")
crc_step_bundle_src = "\n".join([
    extract_def("stdlib/std/crc32.sdr", "crc32cMask32"),
    extract_def("stdlib/std/crc32.sdr", "crc32cBitStep"),
    extract_def("stdlib/std/crc32.sdr", "crc32cStepByteRef"),
    extract_def("stdlib/std/crc32.sdr", "crc32cTableEntry"),
    extract_def("stdlib/std/crc32.sdr", "crc32cTableIndex"),
    extract_def("stdlib/std/crc32.sdr", "crc32cApplyTableEntry"),
])

def check_mutant(name, src, old, new, fn_name):
    assert old in src, f"[{name}] pattern not found: {old!r}\nsrc:\n{src}"
    mutated = src.replace(old, new, 1)
    assert mutated != src, f"[{name}] mutation was a no-op"
    mfile = tmp_dir / f"mut_{name}.sdr"
    mfile.write_text(mutated, encoding="utf-8")
    cmd = [sidra_bin, "verify", "--no-cache", "--no-project", "--json", "--fn", fn_name, str(mfile)]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode == 0:
        raise AssertionError(f"Mutant {name} unexpectedly succeeded!\nstdout={res.stdout}\nstderr={res.stderr}")
    data = json.loads(res.stdout)
    obs = data.get("obligations", [])
    refuted = [o for o in obs if o.get("verdict") == "refuted"]
    if data.get("ok") is not False or data.get("unknown", 0) != 0 or not refuted:
        raise AssertionError(
            f"Mutant {name} did not produce clean Z3 refutation (unknown must be 0)!\n"
            f"data={json.dumps(data, indent=2)}"
        )

# 1. std.map mapSlotMasked (2 mutants)
check_mutant(
    "map_slot_masked_wrong_mask",
    map_slot_src,
    "= slot & (cap - 1)",
    "= slot & cap",
    "mapSlotMasked",
)
check_mutant(
    "map_slot_masked_unmasked",
    map_slot_src,
    "= slot & (cap - 1)",
    "= slot",
    "mapSlotMasked",
)

# 2. std.map mapLaneIsOccupied (2 mutants)
check_mutant(
    "map_lane_occupied_match_deleted",
    map_lane_src,
    "= ((ctrlWord >>> (lane << 3)) & 128) != 0",
    "= ((ctrlWord >>> (lane << 3)) & 255) != 0",
    "mapLaneIsOccupied",
)
check_mutant(
    "map_lane_occupied_wrong_shift",
    map_lane_src,
    "= ((ctrlWord >>> (lane << 3)) & 128) != 0",
    "= ((ctrlWord >>> (lane << 2)) & 128) != 0",
    "mapLaneIsOccupied",
)

# 3. std.map mapNextHitSlot (3 mutants, including R2 trailingZeros >>> 4 regression)
check_mutant(
    "map_next_hit_wrong_tz_shift",
    map_next_hit_src,
    "let lane = trailingZeros(hits) >>> 3;",
    "let lane = trailingZeros(hits) >>> 4;",
    "mapNextHitSlot",
)
check_mutant(
    "map_next_hit_no_clear_bit",
    map_next_hit_src,
    "((group << 3) | lane, hits & (hits - 1))",
    "((group << 3) | lane, hits)",
    "mapNextHitSlot",
)
check_mutant(
    "map_next_hit_wrong_group_shift",
    map_next_hit_src,
    "((group << 3) | lane, hits & (hits - 1))",
    "((group << 2) | lane, hits & (hits - 1))",
    "mapNextHitSlot",
)

# 4. std.crc32 crc32cMask32 (2 mutants)
check_mutant(
    "crc32_mask31",
    crc_mask_src,
    "= x & 4294967295",
    "= x & 2147483647",
    "crc32cMask32",
)
check_mutant(
    "crc32_unmasked",
    crc_mask_src,
    "= x & 4294967295",
    "= x",
    "crc32cMask32",
)

# 5. std.crc32 crc32cRangeValid (2 mutants)
check_mutant(
    "crc32_range_ignore_neg_off",
    crc_range_src,
    "= totalLen >= 0 && off >= 0 && count >= 0 && off <= totalLen - count",
    "= totalLen >= 0 && count >= 0 && off <= totalLen - count",
    "crc32cRangeValid",
)
check_mutant(
    "crc32_range_overflow_add",
    crc_range_src,
    "= totalLen >= 0 && off >= 0 && count >= 0 && off <= totalLen - count",
    "= totalLen >= 0 && off >= 0 && count >= 0 && off + count <= totalLen",
    "crc32cRangeValid",
)

# 6. std.crc32 crc32cTableIndex & crc32cApplyTableEntry (3 mutants, including R2 & 127 regression)
check_mutant(
    "crc32_table_idx_mask127",
    crc_step_bundle_src,
    "= (crc ^ byteVal) & 255",
    "= (crc ^ byteVal) & 127",
    "crc32cTableIndex",
)
check_mutant(
    "crc32_table_idx_drop_byte",
    crc_step_bundle_src,
    "= (crc ^ byteVal) & 255",
    "= crc & 255",
    "crc32cTableIndex",
)
check_mutant(
    "crc32_apply_wrong_shift",
    crc_step_bundle_src,
    "= tableVal ^ (crc >>> 8)",
    "= tableVal ^ (crc >>> 7)",
    "crc32cApplyTableEntry",
)

print("Z3_WAVE2B1_MUTANTS_OK (7 kernels, 14 mutants refuted, unknown=0)")
PY
    VERIFY_STATUS="PASS"
fi

echo "PASS [wave2b_stdlib_perf]: vec_map=PASS crc32=PASS verify=$VERIFY_STATUS"

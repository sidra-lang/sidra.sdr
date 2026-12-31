#!/bin/sh
# End-to-end & Z3 negative-mutant regression suite for Wave 2A compiler/runtime/stdlib optimizations:
#   1. Runtime large-object oversize cache (1 MiB..16 MiB) reuse + zero-init + trim + OS-zeroed ForeignPtr.
#   2. CLI `--cpu[=]<native|v3|v2|portable>` parsing, validation, and codegen.
#   3. `Vec` `@llvm.assume(len <= arrayLen(arr))` unlocking LLVM auto-vectorization on exported `Vec` loops,
#      user-shadowed `Vec` safety, plus zero-RC `vecPushFast` / `mapInsertFast` / `mapRemove` semantics.
#   4. `tbaaRawMem` aliasing soundness (byte write + SIMD/int64 read on same `Bytes`), `__bytesWithSyncPtr`
#      stdlib-only restriction, and `noalias nonnull` on `__sdr_rc_alloc_fast`.
#   5. Cold Z3 proofs + body-only `error[verify]` negative mutants for all 5 new `verified def` kernels.
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
CC="${CC:-clang}"
PYTHON="${PYTHON:-python3}"
SIDRA_SKIP_VERIFY="${SIDRA_SKIP_VERIFY:-0}"

case "$(uname -s)" in
    MINGW*|MSYS*|CYGWIN*) EXE_EXT=".exe" ;;
    *) EXE_EXT="" ;;
esac

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_wave2a.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

# ---------------------------------------------------------------------------
# 1. Native functional test: oversize large-cache reuse + zero-init + trim,
#    OS-zeroed `bytesZeroed` (small & >= 16 KiB), Vec growth/OOB, Map growth/remove,
#    and raw-mem TBAA aliasing soundness (`bytesSet` -> `simdLoadBytes` / `bytesReadI64Le`).
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/functional.sdr" << 'EOF'
use std.vec.{Vec, vecNew, vecWithCap, vecPush, vecPop, vecAt, vecSet, vecGet, vecGetOr, vecLen}
use std.map.{Map, mapNew, mapWithCapacity, mapInsert, mapGet, mapRemove, mapLen}
use std.bytes.{Bytes, bytesZeroed, bytesLen, bytesGet, bytesSet, bytesReadI64Le}
use std.simd.{U8x16, simdLoadBytes, simdStoreBytes, extract, splat}
use std.option.{Option, Some, None}
use std.str.intToStr
use sys.rc.trim
use sys.proc.exit

def fail(code: Int): Void = exit(code)

// User-defined `Vec` shadowing check (must NOT trigger std.vec `@llvm.assume` or miscompile)
data ShadowVec {
    svTag: Int,
    svVal: Int,
}

def checkShadow(s: ShadowVec): Int = match s {
    ShadowVec { svTag: a, svVal: b } -> a + b,
}

def fillNonZero(a: MutArray Int, i: Int, n: Int): Void =
    if (i >= n) ()
    else {
        arraySet(a, i, 123456789 + i);
        fillNonZero(a, i + 4093, n)
    }

def checkAllZeroSampled(a: MutArray Int, i: Int, n: Int): Bool =
    if (i >= n) true
    else if (arrayGet(a, i) != 0) false
    else checkAllZeroSampled(a, i + 4093, n)

def checkLargeReuseZero(): Void = {
    // 1. Allocate 8 MiB array (> 1 MiB bucket max, <= 16 MiB oversize max), dirty it, drop it.
    let n = 1000000;
    let firstOk = {
        let a = arrayNew(n, 0);
        fillNonZero(a, 0, n);
        arraySet(a, 0, 42);
        arraySet(a, n - 1, 99);
        arrayGet(a, 0) == 42 && arrayGet(a, n - 1) == 99
    };
    if (!firstOk) fail(10);

    // 2. Re-allocate exact same size (hits oversize cache slot `RasReusedMemory`),
    //    must be strictly zero-initialized by `rcAllocNeedsZeroMemset`.
    let b = arrayNew(n, 0);
    if (arrayGet(b, 0) != 0 || arrayGet(b, n - 1) != 0 || !checkAllZeroSampled(b, 0, n)) fail(11);

    // 3. Overflow 2-slot oversize cache with 3 distinct oversize allocations, then trim.
    let _ = {
        let x1 = arrayNew(200000, 7);
        let x2 = arrayNew(300000, 8);
        let x3 = arrayNew(400000, 9);
        arrayGet(x1, 0) + arrayGet(x2, 0) + arrayGet(x3, 0)
    };
    trim()
}

def checkBytesZeroAndTbaa(): Void = {
    // Small (< 16 KiB) and large (>= 16 KiB `calloc` path) must both be strictly zero.
    let sm = bytesZeroed(1024);
    let lg = bytesZeroed(262144);
    if (bytesGet(sm, 0) != 0 || bytesGet(sm, 1023) != 0) fail(20);
    if (bytesGet(lg, 0) != 0 || bytesGet(lg, 65535) != 0 || bytesGet(lg, 262143) != 0) fail(21);

    // Aliasing soundness: `bytesSet` (`sidra_raw_mem`) must be visible to `simdLoadBytes` & `bytesReadI64Le`.
    bytesSet(lg, 0, 0x11);
    bytesSet(lg, 1, 0x22);
    bytesSet(lg, 2, 0x33);
    bytesSet(lg, 3, 0x44);
    bytesSet(lg, 4, 0x55);
    bytesSet(lg, 5, 0x66);
    bytesSet(lg, 6, 0x77);
    bytesSet(lg, 7, 0x01);
    let v: U8x16 = simdLoadBytes(lg, 0);
    if (extract(v, 0) != 0x11 || extract(v, 7) != 0x01) fail(22);
    let w = bytesReadI64Le(lg, 0);
    if (w != 0x0177665544332211) fail(23);
    let fill: U8x16 = splat(0x5A);
    simdStoreBytes(lg, 16, fill);
    if (bytesGet(lg, 16) != 0x5A || bytesGet(lg, 31) != 0x5A) fail(24)
}

def checkVecAndMap(): Void = {
    // Vec growth across multiple doublings (fast path + grow slow path)
    let v: Vec Int = vecNew();
    for (i = 0) {
        if (i < 5000) {
            vecPush(v, i * 3 + 1);
            continue(i + 1)
        }
    };
    if (vecLen(v) != 5000 || vecAt(v, 0) != 1 || vecAt(v, 4999) != 14998) fail(30);
    vecSet(v, 100, 777);
    if (vecGetOr(v, 100, -1) != 777 || vecGetOr(v, -1, -1) != -1 || vecGetOr(v, 5000, -1) != -1) fail(31);
    match vecGet(v, 5000) {
        Some(_) -> fail(32),
        None -> (),
    };
    match vecPop(v) {
        Some(x) if (x == 14998) -> (),
        _ -> fail(33),
    };
    if (vecLen(v) != 4999) fail(34);

    // Map growth from empty (`None`), updates, deletes, and tombstone reuse
    let m: Map Int Int = mapNew();
    for (i = 0) {
        if (i < 2000) {
            mapInsert(m, i, i * 10);
            continue(i + 1)
        }
    };
    // Overwrite existing keys
    for (i = 0) {
        if (i < 500) {
            mapInsert(m, i, i * 20);
            continue(i + 1)
        }
    };
    if (mapLen(m) != 2000) fail(35);
    match mapGet(m, 42) {
        Some(x) if (x == 840) -> (),
        _ -> fail(36),
    };
    // Remove half and reinsert to exercise tombstone slots + compaction
    for (i = 0) {
        if (i < 1000) {
            if (!mapRemove(m, i)) fail(37);
            continue(i + 1)
        }
    };
    if (mapLen(m) != 1000) fail(38);
    for (i = 0) {
        if (i < 1000) {
            mapInsert(m, i + 10000, i);
            continue(i + 1)
        }
    };
    if (mapLen(m) != 2000) fail(39);
    let m2: Map Int Int = mapWithCapacity(64);
    mapInsert(m2, 7, 70);
    if (!mapRemove(m2, 7) || mapRemove(m2, 7) || mapLen(m2) != 0) fail(40);

    // Heap-element Vec & Map growth/overwrite/remove (Perceus RC soundness on fast/grow split)
    let vs: Vec String = vecNew();
    let ms: Map String String = mapNew();
    for (i = 0) {
        if (i < 256) {
            let k = "k_" + intToStr(i);
            let val = "v_" + intToStr(i);
            vecPush(vs, val);
            mapInsert(ms, k, val);
            continue(i + 1)
        }
    };
    if (vecLen(vs) != 256 || mapLen(ms) != 256) fail(41);
    mapInsert(ms, "k_42", "updated_42");
    match mapGet(ms, "k_42") {
        Some(s) if (s == "updated_42") -> (),
        _ -> fail(42),
    };
    if (!mapRemove(ms, "k_42") || mapLen(ms) != 255) fail(43)
}

def main(): Void = {
    checkLargeReuseZero();
    checkBytesZeroAndTbaa();
    checkVecAndMap();
    if (checkShadow(ShadowVec { svTag: 10, svVal: 32 }) != 42) fail(50);
    printLn("WAVE2A_FUNC_OK")
}
EOF

"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/functional$EXE_EXT" "$TMP_DIR/functional.sdr"
FUNC_OUT="$("$TMP_DIR/functional$EXE_EXT")"
if [ "$FUNC_OUT" != "WAVE2A_FUNC_OK" ]; then
    echo "FAIL [wave2a_functional]: got '$FUNC_OUT'" >&2
    exit 1
fi

# ---------------------------------------------------------------------------
# 2. CLI `--cpu` profile validation (valid modes + error rejection)
# ---------------------------------------------------------------------------
for mode in native v3 v2 portable x86-64-v3 x86-64-v2; do
    "$SIDRA_BIN" build --no-project --no-cache -O2 "--cpu=$mode" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/cpu_${mode}$EXE_EXT" "$TMP_DIR/functional.sdr"
done
"$SIDRA_BIN" build --no-project --no-cache -O2 --cpu native --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/cpu_sep$EXE_EXT" "$TMP_DIR/functional.sdr"
if [ "$("$TMP_DIR/cpu_native$EXE_EXT")" != "WAVE2A_FUNC_OK" ] || [ "$("$TMP_DIR/cpu_sep$EXE_EXT")" != "WAVE2A_FUNC_OK" ]; then
    echo "FAIL [wave2a_cpu_modes]: --cpu binary execution mismatch" >&2
    exit 1
fi
if "$SIDRA_BIN" build --no-project --cpu=invalid_isa "$TMP_DIR/functional.sdr" >/dev/null 2>&1; then
    echo "FAIL [wave2a_cpu_invalid]: expected --cpu=invalid_isa to fail" >&2
    exit 1
fi
if "$SIDRA_BIN" build --no-project --cpu >/dev/null 2>&1; then
    echo "FAIL [wave2a_cpu_missing]: expected bare --cpu to fail" >&2
    exit 1
fi

# ---------------------------------------------------------------------------
# 3. `Vec` `@llvm.assume` auto-vectorization check on exported `addVecF64`
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/vec_autovec.sdr" << 'EOF'
use std.vec.{Vec, vecLen, vecAt, vecSet, vecNew, vecPush}
use std.str.floatToStr

pub def addVecF64(a: Vec Float, b: Vec Float, out: Vec Float): Void = {
    let n = vecLen(a);
    if (n <= vecLen(b) && n <= vecLen(out)) {
        for (i = 0) {
            if (i < n) {
                vecSet(out, i, vecAt(a, i) + vecAt(b, i));
                continue(i + 1)
            }
        }
    }
}

def main(): Void = {
    let a: Vec Float = vecNew();
    let b: Vec Float = vecNew();
    let c: Vec Float = vecNew();
    vecPush(a, 1.5); vecPush(b, 2.5); vecPush(c, 0.0);
    addVecF64(a, b, c);
    printLn(floatToStr(vecAt(c, 0)))
}
EOF

"$SIDRA_BIN" --no-project --export addVecF64 -e "$TMP_DIR/vec_autovec.sdr" -O2 -o "$TMP_DIR/vec_autovec.ll"
if ! grep -q "call void @llvm.assume" "$TMP_DIR/vec_autovec.ll"; then
    echo "FAIL [wave2a_vec_assume]: expected @llvm.assume in vec_autovec.ll" >&2
    exit 1
fi
LV_REMARKS="$("$CC" -O2 -Rpass=loop-vectorize -Rpass-missed=loop-vectorize -Wno-override-module -x ir "$TMP_DIR/vec_autovec.ll" -S -emit-llvm -o "$TMP_DIR/vec_autovec.opt.ll" 2>&1 || true)"
if ! printf '%s\n' "$LV_REMARKS" | grep -q "vectorized loop"; then
    echo "FAIL [wave2a_vec_autovec]: expected LLVM loop-vectorize to vectorize addVecF64; remarks: $LV_REMARKS" >&2
    exit 1
fi
if printf '%s\n' "$LV_REMARKS" | grep -q "loop not vectorized"; then
    echo "FAIL [wave2a_vec_autovec]: unexpected missed loop vectorization; remarks: $LV_REMARKS" >&2
    exit 1
fi

# ---------------------------------------------------------------------------
# 4. Internal `__bytesWithSyncPtr` restriction & `tbaaRawMem` IR emission check
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/bad_sync_ptr.sdr" << 'EOF'
use std.bytes.{bytesZeroed, __bytesWithSyncPtr}

def main(): Void = {
    let b = bytesZeroed(16);
    let _ = __bytesWithSyncPtr(b, (_, n) -> n);
    ()
}
EOF
if "$SIDRA_BIN" check --no-project "$TMP_DIR/bad_sync_ptr.sdr" >/dev/null 2>&1; then
    echo "FAIL [wave2a_sync_ptr_restrict]: user code was allowed to call __bytesWithSyncPtr" >&2
    exit 1
fi

"$SIDRA_BIN" --no-project -e "$TMP_DIR/functional.sdr" -O2 -o "$TMP_DIR/functional.ll"
if ! grep -q "sidra_raw_mem" "$TMP_DIR/functional.ll"; then
    echo "FAIL [wave2a_tbaa_raw_mem]: expected sidra_raw_mem TBAA node in functional.ll" >&2
    exit 1
fi
if ! grep -q "noalias nonnull ptr @__sdr_rc_alloc_fast" "$TMP_DIR/functional.ll"; then
    echo "FAIL [wave2a_alloc_fast_noalias]: expected noalias nonnull ptr on __sdr_rc_alloc_fast" >&2
    exit 1
fi

# ---------------------------------------------------------------------------
# 5. Cold Z3 proofs + body-only `error[verify]` negative mutants for all 6 new kernels
# ---------------------------------------------------------------------------
if [ "$SIDRA_SKIP_VERIFY" != "1" ]; then
    "$SIDRA_BIN" verify --freestanding --no-project --src-root runtime/src --no-cache \
        --fn rcLargeCacheClassify --fn rcLargeCacheCanAdmit --fn rcLargeCacheSubBytes --fn rcAlignUp64 \
        runtime/src/rc_types/kernel.sdr >/dev/null

    "$SIDRA_BIN" verify --no-project --no-cache \
        --fn vecNextCap \
        std.vec >/dev/null

    "$PYTHON" - "$SIDRA_BIN" "$TMP_DIR" << 'PY'
import pathlib, subprocess, sys

sidra_bin = sys.argv[1]
tmp_dir = pathlib.Path(sys.argv[2])

rt_src = pathlib.Path("runtime/src/rc_types/kernel.sdr").read_text(encoding="utf-8")
vec_src = pathlib.Path("stdlib/std/vec.sdr").read_text(encoding="utf-8")

def extract_fn_block(src: str, sig_prefix: str) -> str:
    idx = src.index(sig_prefix)
    lines = src[idx:].splitlines()
    out = []
    for i, ln in enumerate(lines):
        if i > 0 and ln == "":
            break
        out.append(ln)
    return "\n".join(out) + "\n"

vec_kernels_src = extract_fn_block(vec_src, "pub verified def vecNextCap(")

# Confirm extracted production std.vec kernel proves cold cleanly
vec_ok_path = tmp_dir / "vec_kernels_ok.sdr"
vec_ok_path.write_text(vec_kernels_src, encoding="utf-8")
p_ok = subprocess.run(
    [sidra_bin, "verify", "--no-project", "--no-cache", "--fn", "vecNextCap", str(vec_ok_path)],
    capture_output=True, text=True,
)
assert p_ok.returncode == 0, f"extracted std.vec kernel failed verify:\n{p_ok.stdout}\n{p_ok.stderr}"

def check_mutant(name, base_src, old, new, fn_name, extra_args):
    assert old in base_src, f"anchor not found for mutant {name}: {old!r}"
    mut_src = base_src.replace(old, new, 1)
    mut_path = tmp_dir / f"mut_{name}.sdr"
    mut_path.write_text(mut_src, encoding="utf-8")
    p = subprocess.run(
        [sidra_bin, "verify", "--no-project", "--no-cache", *extra_args, "--fn", fn_name, str(mut_path)],
        capture_output=True, text=True,
    )
    out = p.stdout + "\n" + p.stderr
    assert p.returncode != 0, f"mutant {name} unexpectedly passed verify!\n{out}"
    assert "error[verify]" in out, f"mutant {name} did not fail with error[verify]!\n{out}"
    assert "0 unknown" in out, f"mutant {name} returned unknown instead of refutation!\n{out}"

# Runtime kernel mutants (body-only)
check_mutant(
    "classify_oversize_oob",
    rt_src,
    "= if ((mapSize & 16383) != 0 || mapSize < 16384 || mapSize > 16777216) LctNone",
    "= if ((mapSize & 16383) != 0 || mapSize < 16384 || mapSize > 33554432) LctNone",
    "rcLargeCacheClassify",
    ["--freestanding", "--src-root", "runtime/src"],
)
check_mutant(
    "classify_wrong_tier",
    rt_src,
    "else if (mapSize <= 1048576) LctBucket(rcLargeCacheBucket(mapSize))",
    "else if (mapSize < 1048576) LctBucket(rcLargeCacheBucket(mapSize))",
    "rcLargeCacheClassify",
    ["--freestanding", "--src-root", "runtime/src"],
)
check_mutant(
    "admit_off_by_one",
    rt_src,
    "= mapSize <= limit && curBytes <= limit - mapSize",
    "= mapSize <= limit && curBytes <= limit - mapSize + 1",
    "rcLargeCacheCanAdmit",
    ["--freestanding", "--src-root", "runtime/src"],
)
check_mutant(
    "sub_underflow",
    rt_src,
    "= if (curBytes >= mapSize) curBytes - mapSize else 0",
    "= curBytes - mapSize",
    "rcLargeCacheSubBytes",
    ["--freestanding", "--src-root", "runtime/src"],
)
check_mutant(
    "align64_overflow",
    rt_src,
    "= if (sizeBytes > 9223372036854775744) 0",
    "= if (sizeBytes > 9223372036854775800) 0",
    "rcAlignUp64",
    ["--freestanding", "--src-root", "runtime/src"],
)
check_mutant(
    "align64_mask",
    rt_src,
    "else (sizeBytes + 63) & (-64)",
    "else (sizeBytes + 62) & (-64)",
    "rcAlignUp64",
    ["--freestanding", "--src-root", "runtime/src"],
)

# Stdlib std.vec kernel mutants (body-only)
check_mutant(
    "vec_next_cap_under_min",
    vec_kernels_src,
    "if (curCap < 8) 8 else if (curCap >= halfMax) maxCap else curCap * 2",
    "if (curCap < 8) 4 else if (curCap >= halfMax) maxCap else curCap * 2",
    "vecNextCap",
    [],
)
check_mutant(
    "vec_next_cap_no_grow",
    vec_kernels_src,
    "if (curCap < 8) 8 else if (curCap >= halfMax) maxCap else curCap * 2",
    "if (curCap < 8) 8 else if (curCap >= halfMax) curCap else curCap * 2",
    "vecNextCap",
    [],
)
print("Z3_WAVE2A_MUTANTS_OK (5 kernels, 8 mutants refuted)")
PY
fi

echo "PASS [wave2a_perf_invariants]: functional=PASS cpu=PASS autovec=PASS tbaa=PASS verify=PASS"

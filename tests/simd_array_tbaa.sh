#!/bin/sh
set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
PYTHON="${PYTHON:-python3}"
EXE_EXT="${EXE_EXT:-}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_simd_array_tbaa.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

case "$(uname -s)" in
    Darwin)
        export MACOSX_DEPLOYMENT_TARGET=14.0
        ;;
esac

# ---------------------------------------------------------------------------
# 1. Comprehensive functional, tail/masked, unaligned-offset, alias-safety,
#    and IR verification test across Native (-O2 & --dev), JS, and WasmGC.
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/simd_array_tbaa.sdr" << 'EOF'
use std.simd.{
    F64x2, F64x4, F32x4, F32x8, I64x2, I64x4, U64x2, I32x4, I32x8, U32x4, I16x8, U16x8, I8x16, U8x16, U8x32,
    Mask, Mask64x4, Mask32x4, Mask8x16,
    splat, zero, iota, extract, replace, select, bitmask, simdFma, reduceAdd,
    (<~), (==~), simdMaskFirst,
    simdLoadArr, simdLoadImmArr, simdStoreArr,
    simdLoadArrMasked, simdLoadImmArrMasked, simdStoreArrMasked,
    simdLoadBytes, simdStoreBytes, simdLoadBytesMasked, simdStoreBytesMasked,
    simdLoadStr, simdLoadStrTail, simdLoadStrMasked,
    simdLoadScopedMasked, simdStoreScopedMasked,
    fromArray, toArray
}
use std.bytes.{Bytes, bytesZeroed, bytesFromString, bytesLen, bytesGet, bytesSet, bytesWithPtr}
use std.show.show

pub def makeF64Arr(n: Int, base: Float): MutArray Float = {
    let out = arrayNew(n, 0.0);
    let i = cell 0;
    while (@i < n) {
        let k = @i;
        arraySet(out, k, base + intToFloat(k));
        i <- k + 1
    };
    out
}

pub def dotSimd(a: ImmArray Float, b: ImmArray Float): Float = {
    let na = immArrayLen(a);
    let nb = immArrayLen(b);
    let lim = if (na < nb) na else nb;
    let i = cell 0;
    let z0: F64x4 = zero();
    let acc = cell z0;
    while (@i <= lim - 4) {
        let k = @i;
        let va: F64x4 = simdLoadImmArr(a, k);
        let vb: F64x4 = simdLoadImmArr(b, k);
        acc <- simdFma(va, vb, @acc);
        i <- k + 4
    };
    let rem = lim - @i;
    let tail = if (rem > 0) {
        let m = simdMaskFirst(rem);
        let va: F64x4 = simdLoadImmArrMasked(a, @i, m, zero());
        let vb: F64x4 = simdLoadImmArrMasked(b, @i, m, zero());
        simdFma(va, vb, @acc)
    } else @acc;
    reduceAdd(tail)
}

pub def saxpySimd(alpha: Float, x: ImmArray Float, y: MutArray Float): Void = {
    let ny = arrayLen(y);
    let nx = immArrayLen(x);
    let lim = if (ny < nx) ny else nx;
    let va: F64x4 = splat(alpha);
    let i = cell 0;
    while (@i <= lim - 4) {
        let k = @i;
        let vx: F64x4 = simdLoadImmArr(x, k);
        let vy: F64x4 = simdLoadArr(y, k);
        simdStoreArr(y, k, simdFma(va, vx, vy));
        i <- k + 4
    };
    let rem = lim - @i;
    if (rem > 0) {
        let m = simdMaskFirst(rem);
        let vx: F64x4 = simdLoadImmArrMasked(x, @i, m, zero());
        let vy: F64x4 = simdLoadArrMasked(y, @i, m, zero());
        simdStoreArrMasked(y, @i, m, simdFma(va, vx, vy))
    }
}

pub def blendF64(a: F64x4, b: F64x4): F64x4 =
    select(a <~ b, a, b)

pub def mixedTbaaKernel(dst: MutArray Float, idxArr: MutArray Int, weights: ImmArray Float32, ptrArr: MutArray String): Int = {
    let n = arrayLen(dst);
    let n1 = arrayLen(idxArr);
    let n2 = immArrayLen(weights);
    let n3 = arrayLen(ptrArr);
    let lim0 = if (n < n1) n else n1;
    let lim1 = if (n2 < n3) n2 else n3;
    let lim = if (lim0 < lim1) lim0 else lim1;
    let i = cell 0;
    let accF = cell 0.0;
    let accStr = cell 0;
    while (@i < lim) {
        let k = @i;
        let w = f32ToFloat(immArrayGet(weights, k));
        let iv = intToFloat(arrayGet(idxArr, k));
        let v = iv * w;
        arraySet(dst, k, v);
        accF <- @accF + v;
        accStr <- @accStr + strLen(arrayGet(ptrArr, k));
        i <- k + 1
    };
    floatToInt(@accF) + @accStr
}

// Same-element-type aliasing soundness test: dst and src may alias the exact same MutArray Float.
pub def overlapShiftF64(dst: MutArray Float, src: MutArray Float): Void = {
    let n = arrayLen(dst);
    let i = cell 0;
    while (@i < n - 1) {
        let k = @i;
        arraySet(dst, k + 1, arrayGet(src, k) + 1.0);
        i <- k + 1
    }
}

// Mixed scalar + SIMD aliasing on the SAME MutArray Float (must share sidra_arr_elem_f64 TBAA).
pub def mixedScalarSimdAlias(a: MutArray Float): Float = {
    let v0: F64x4 = splat(10.0) + iota();
    simdStoreArr(a, 0, v0);
    let mid = arrayGet(a, 2); // 12.0
    arraySet(a, 2, 100.0);
    let v1: F64x4 = simdLoadArr(a, 0);
    mid + reduceAdd(v1) // 12 + (10 + 11 + 100 + 13) = 146.0
}

// Immediate freeze + immArrayGet / simdLoadImmArr in same function (must never reorder above memcpy).
pub def freezeAndRead(v: Float): Float = {
    let m = arrayNew(6, v);
    arraySet(m, 3, v + 5.0);
    let imm = arrayFreeze(m);
    let vec: F64x4 = simdLoadImmArr(imm, 1);
    immArrayGet(imm, 0) + reduceAdd(vec)
}

// Unconstrained wraparound arithmetic must remain exact two's-complement (no unsound nuw/nsw).
pub def wrapArithCheck(x: Int, y: Int): Int = {
    let a = x + y;
    let b = a - y;
    let c = x * 3;
    (b ^ c) & 0xFFFF
}

def main(): Void = {
    // 1. F64x4 dot + saxpy with tail (len = 7 = 4 + 3) & aliased immutable dot(imm, imm)
    let a = makeF64Arr(7, 1.0); // [1,2,3,4,5,6,7]
    let b = arrayFreeze(makeF64Arr(7, 2.0)); // [2,3,4,5,6,7,8]
    let dSelf = dotSimd(b, b); // 4+9+16+25+36+49+64 = 203.0
    saxpySimd(2.0, b, a); // [5,8,11,14,17,20,23]
    let dSaxpy = dotSimd(arrayFreeze(a), b); // 10+24+44+70+102+140+184 = 574.0

    // 2. Unaligned starting offsets (off = 1, 3) on MutArray Float & Float32
    let f64Unal: F64x4 = simdLoadArr(a, 1); // [8,11,14,17] -> sum 50.0
    let f64Unal2: F64x2 = fromArray(a, 3); // [14,17] -> sum 31.0
    let f64Back = toArray(f64Unal);
    let toArrSum = arrayGet(f64Back, 0) + arrayGet(f64Back, 3); // 25.0

    let f32Arr = arrayNew(11, floatToF32(0.0));
    let fi = cell 0;
    while (@fi < 11) {
        let k = @fi;
        arraySet(f32Arr, k, intToF32(k + 1));
        fi <- k + 1
    };
    let f32v: F32x4 = simdLoadArr(f32Arr, 1); // [2,3,4,5] -> sum 14
    let f32v8: F32x8 = simdLoadImmArr(arrayFreeze(f32Arr), 3); // [4..11] -> sum 60
    simdStoreArr(f32Arr, 2, f32v + splat(floatToF32(10.0))); // arr[2..5] = [12,13,14,15]
    let f32Check = f32ToInt(reduceAdd(f32v)) + f32ToInt(reduceAdd(f32v8)) + f32ToInt(arrayGet(f32Arr, 2)) + f32ToInt(arrayGet(f32Arr, 5)); // 14+60+12+15 = 101

    // 3. Exact-width MutArray Int32 <-> I32x4/I32x8 AND widened MutArray Int <-> I32x4/I16x8/I8x16
    let i32Arr = arrayNew(9, 0i32);
    let j = cell 0;
    while (@j < 9) { let k = @j; arraySet(i32Arr, k, intToI32(k * 3 - 5)); j <- k + 1 };
    let v32a: I32x4 = simdLoadArr(i32Arr, 1); // [-2, 1, 4, 7] -> sum 10
    let v32b: I32x8 = simdLoadImmArr(arrayFreeze(i32Arr), 1); // [-2,1,4,7,10,13,16,19] -> sum 68
    simdStoreArr(i32Arr, 3, v32a + splat(100)); // i32Arr[3..6] = [98, 101, 104, 107]
    let i32Check = reduceAdd(v32a) + reduceAdd(v32b) + i32ToInt(arrayGet(i32Arr, 3)) + i32ToInt(arrayGet(i32Arr, 6)); // 10+68+98+107 = 283

    let intArr = arrayNew(17, 0);
    let ji = cell 0;
    while (@ji < 17) { let k = @ji; arraySet(intArr, k, k - 3); ji <- k + 1 };
    let vWide32: I32x4 = fromArray(intArr, 1); // [-2, -1, 0, 1] -> sum -2
    let vWide16: I16x8 = simdLoadArr(intArr, 2); // [-1,0,1,2,3,4,5,6] -> sum 20
    let vWide8: I8x16 = simdLoadArr(intArr, 1); // [-2..13] -> sum 88
    let vWide64: I64x4 = simdLoadArr(intArr, 1); // [-2,-1,0,1] -> sum -2
    let wideBack = toArray(vWide32); // [-2,-1,0,1]
    let wideCheck = reduceAdd(vWide32) + reduceAdd(vWide16) + reduceAdd(vWide8) + reduceAdd(vWide64) + arrayGet(wideBack, 0) + arrayGet(wideBack, 3); // -2+20+88-2-2+1 = 103

    // 4. Exact-width MutArray Char <-> U8x16 & I8x16
    let chArr = arrayNew(19, 'a');
    let ci = cell 0;
    while (@ci < 19) { let k = @ci; arraySet(chArr, k, intToChar(65 + k)); ci <- k + 1 };
    let vCh: U8x16 = simdLoadArr(chArr, 1); // 66..81 -> sum 1176
    let vChOut: U8x16 = vCh + splat(1);
    simdStoreArr(chArr, 2, vChOut); // chArr[2] = 67, chArr[17] = 82
    let chCheck = reduceAdd(vCh) + charToInt(arrayGet(chArr, 2)) + charToInt(arrayGet(chArr, 17)); // 1176+67+82 = 1325

    // 5. Masked loads/stores: sparse masks, tails, and all-false masks (even at OOB off!)
    let mArr = arrayNew(5, 0.0);
    arraySet(mArr, 0, 10.0); arraySet(mArr, 1, 20.0); arraySet(mArr, 2, 30.0); arraySet(mArr, 3, 40.0); arraySet(mArr, 4, 50.0);
    let pt: F64x4 = splat(7.0);
    let m0 = simdMaskFirst(0);
    let noOpLoad: F64x4 = simdLoadArrMasked(mArr, -5, m0, pt); // all-false -> returns pt without trapping!
    simdStoreArrMasked(mArr, 99, m0, splat(999.0)); // all-false -> no-op without trapping!
    let mTail = simdMaskFirst(2);
    let tailLoaded: F64x4 = simdLoadArrMasked(mArr, 3, mTail, pt); // [40, 50, 7, 7] -> sum 104
    let id4: F64x4 = iota();
    let sparseMask = id4 ==~ 1.0; // lane 1 only
    simdStoreArrMasked(mArr, 3, sparseMask, splat(555.0)); // updates ONLY mArr[4] = 555.0, leaves mArr[3] = 40.0!
    let maskCheck = floatToInt(reduceAdd(noOpLoad)) + floatToInt(reduceAdd(tailLoaded)) + floatToInt(arrayGet(mArr, 3)) + floatToInt(arrayGet(mArr, 4)); // 28+104+40+555 = 727

    // 6. Masked Bytes & String loads/stores + simdLoadStrTail
    let bbuf = bytesZeroed(19);
    let bi = cell 0;
    while (@bi < 19) { let k = @bi; bytesSet(bbuf, k, k + 1); bi <- k + 1 };
    let bv: U8x16 = simdLoadBytes(bbuf, 1); // 2..17 -> sum 152
    simdStoreBytes(bbuf, 2, bv + splat(10)); // bbuf[2..17] = 12..27
    let bm3: Mask8x16 = simdMaskFirst(3);
    let bTail: U8x16 = simdLoadBytesMasked(bbuf, 16, bm3, splat(1)); // [26,27,19, 1*13] -> sum 72+13 = 85
    let v99: U8x16 = splat(99);
    simdStoreBytesMasked(bbuf, 16, bm3, v99); // bbuf[16..18] = 99, bbuf[15] unchanged (25)
    let sTail: U8x16 = simdLoadStrTail("abcde", 2, 3); // ['c','d','e', 0..0] -> 99+100+101 = 300
    let sMask: U8x16 = simdLoadStrMasked("abcde", 3, simdMaskFirst(2), splat(5)); // ['d','e', 5*14] -> 100+101+70 = 271
    let sMask0: U8x16 = simdLoadStrMasked("abc", -10, simdMaskFirst(0), splat(3)); // 48
    let bScoped = bytesWithPtr(bbuf, (p, _) -> {
        let v: U8x16 = simdLoadScopedMasked(p, 16, simdMaskFirst(3), splat(2));
        let s77: U8x16 = splat(77);
        simdStoreScopedMasked(p, 16, simdMaskFirst(1), s77);
        reduceAdd(v) + bytesGet(bbuf, 16) + bytesGet(bbuf, 17)
    }); // (99*3 + 2*13) + 77 + 99 = 323 + 176 = 499
    let bytesStrCheck = reduceAdd(bv) + reduceAdd(bTail) + bytesGet(bbuf, 15) + reduceAdd(sTail) + reduceAdd(sMask) + reduceAdd(sMask0) + bScoped; // 152+85+25+300+271+48+499 = 1380

    // 7. Native select
    let bl = blendF64(splat(5.0), iota() + splat(3.5)); // min(5, [3.5, 4.5, 5.5, 6.5]) = [3.5, 4.5, 5.0, 5.0] -> 18.0

    // 8. Alias-safety & TBAA & wraparound checks
    let ov = arrayNew(6, 0.0);
    arraySet(ov, 0, 1.0);
    overlapShiftF64(ov, ov); // MUST propagate sequentially -> [1,2,3,4,5,6]
    let ovSum = arrayGet(ov, 0) + arrayGet(ov, 1) + arrayGet(ov, 2) + arrayGet(ov, 3) + arrayGet(ov, 4) + arrayGet(ov, 5); // 21.0
    let aliasMixed = mixedScalarSimdAlias(arrayNew(4, 0.0)); // 146.0
    let frzVal = freezeAndRead(2.0); // 2 + (2+2+7+2) = 15.0
    let mixedRes = mixedTbaaKernel(arrayNew(4, 0.0), arrayNew(4, 3), arrayFreeze(arrayNew(4, floatToF32(2.0))), arrayNew(4, "hi")); // 24 + 8 = 32
    let maxI = 9223372036854775807;
    let wrapOk = wrapArithCheck(maxI, 1); // a = minI, b = maxI, c = maxI - 2 (mod 2^64), (maxI ^ (maxI-2)) & 0xFFFF = 2

    printLn(
        show(floatToInt(dSelf)) + "|" + show(floatToInt(dSaxpy)) + "|"
        + show(floatToInt(reduceAdd(f64Unal))) + "|" + show(floatToInt(reduceAdd(f64Unal2))) + "|" + show(floatToInt(toArrSum)) + "|"
        + show(f32Check) + "|" + show(i32Check) + "|" + show(wideCheck) + "|" + show(chCheck) + "|"
        + show(maskCheck) + "|" + show(bytesStrCheck) + "|" + show(floatToInt(reduceAdd(bl))) + "|"
        + show(floatToInt(ovSum)) + "|" + show(floatToInt(aliasMixed)) + "|" + show(floatToInt(frzVal)) + "|"
        + show(mixedRes) + "|" + show(wrapOk)
    )
}
EOF

EXPECTED="203|574|50|31|25|101|283|103|301|727|612|18|21|146|15|32|2"

# Native -O2 (release)
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/t_o2$EXE_EXT" "$TMP_DIR/simd_array_tbaa.sdr"
OUT_O2="$("$TMP_DIR/t_o2$EXE_EXT")"
if [ "$OUT_O2" != "$EXPECTED" ]; then
    echo "FAIL [simd_array_tbaa_native_o2]: expected '$EXPECTED', got '$OUT_O2'" >&2
    exit 1
fi
echo "PASS [simd_array_tbaa_native_o2]: $OUT_O2"

# Native --dev (-O0)
"$SIDRA_BIN" --dev --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_dev$EXE_EXT" "$TMP_DIR/simd_array_tbaa.sdr"
OUT_DEV="$("$TMP_DIR/t_dev$EXE_EXT")"
if [ "$OUT_DEV" != "$EXPECTED" ]; then
    echo "FAIL [simd_array_tbaa_native_dev]: expected '$EXPECTED', got '$OUT_DEV'" >&2
    exit 1
fi
echo "PASS [simd_array_tbaa_native_dev]: $OUT_DEV"

# JOBS=1 vs JOBS=4 determinism
SIDRA_JOBS=1 "$SIDRA_BIN" -e -o "$TMP_DIR/det1.ll" "$TMP_DIR/simd_array_tbaa.sdr"
SIDRA_JOBS=4 "$SIDRA_BIN" -e -o "$TMP_DIR/det4.ll" "$TMP_DIR/simd_array_tbaa.sdr"
if ! diff -u "$TMP_DIR/det1.ll" "$TMP_DIR/det4.ll" >/dev/null 2>&1; then
    echo "FAIL [simd_array_tbaa_jobs_det]: SIDRA_JOBS=1 vs SIDRA_JOBS=4 IR diverged" >&2
    exit 1
fi
echo "PASS [simd_array_tbaa_jobs_det]: SIDRA_JOBS=1 == SIDRA_JOBS=4"

# JS & WasmGC parity (when node is available)
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t.mjs" "$TMP_DIR/simd_array_tbaa.sdr"
    OUT_JS="$(node "$TMP_DIR/t.mjs")"
    if [ "$OUT_JS" != "$EXPECTED" ]; then
        echo "FAIL [simd_array_tbaa_js]: expected '$EXPECTED', got '$OUT_JS'" >&2
        exit 1
    fi
    echo "PASS [simd_array_tbaa_js]: $OUT_JS"

    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t_wgc.wasm" "$TMP_DIR/simd_array_tbaa.sdr"
    OUT_WGC="$(node "$TMP_DIR/t_wgc.mjs")"
    if [ "$OUT_WGC" != "$EXPECTED" ]; then
        echo "FAIL [simd_array_tbaa_wasmgc]: expected '$EXPECTED', got '$OUT_WGC'" >&2
        exit 1
    fi
    echo "PASS [simd_array_tbaa_wasmgc]: $OUT_WGC"
fi

# ---------------------------------------------------------------------------
# 2. LLVM IR structural assertions (BCE, masked load/store, select, TBAA, nuw/nsw, noalias)
# ---------------------------------------------------------------------------
"$PYTHON" - "$TMP_DIR/det1.ll" << 'PYEOF'
import re, sys

ir = open(sys.argv[1], encoding="utf-8").read()

def get_fn(name):
    m = re.search(rf"^define [^\n]*@__sdr_fn_{re.escape(name)}\([^\n]*\n.*?\n\}}", ir, flags=re.M | re.S)
    assert m, f"missing function __sdr_fn_{name}"
    return m.group(0)

# Fine-grained TBAA tags present
for tag in [
    "sidra_arr_len",
    "sidra_arr_elem_f64",
    "sidra_immarr_elem_f64",
    "sidra_arr_elem_i64",
    "sidra_immarr_elem_f32",
    "sidra_arr_elem_ptr",
    "sidra_str_bytes",
]:
    assert f'!"{tag}"' in ir, f"missing fine-grained TBAA tag {tag}"

# Direct vector load/store + masked load/store + nuw nsw + BCE in dotSimd & saxpySimd
dot_fn = get_fn("dotSimd")
assert "load <4 x double>, ptr" in dot_fn, "dotSimd missing direct <4 x double> load"
assert "align 8" in dot_fn, "dotSimd missing align 8"
assert "@llvm.masked.load.v4f64.p0" in dot_fn, "dotSimd missing @llvm.masked.load.v4f64.p0"
assert "add nuw nsw i64" in dot_fn, "dotSimd missing add nuw nsw i64 on IV"
assert "__sdr_gc_stw_requested" not in dot_fn, "dotSimd must have zero safepoints"
loop_hdr_m = re.search(r"load <4 x double>, ptr .*?add nuw nsw i64", dot_fn, flags=re.S)
assert loop_hdr_m and "sdr_bounds_fail64" not in loop_hdr_m.group(0), "dotSimd main vector loop must elide bounds checks via BCE"

saxpy_fn = get_fn("saxpySimd")
assert "store <4 x double>" in saxpy_fn, "saxpySimd missing direct <4 x double> store"
assert "@llvm.masked.store.v4f64.p0" in saxpy_fn, "saxpySimd missing @llvm.masked.store.v4f64.p0"
assert "add nuw nsw i64" in saxpy_fn, "saxpySimd missing add nuw nsw i64"
loop_saxpy_m = re.search(r"load <4 x double>, ptr .*?store <4 x double>.*?add nuw nsw i64", saxpy_fn, flags=re.S)
assert loop_saxpy_m and "sdr_bounds_fail64" not in loop_saxpy_m.group(0), "saxpySimd main vector loop must elide bounds checks via BCE"

# Native select <4 x i1> (inlined into main or standalone blendF64)
assert "select <4 x i1>" in ir, "missing native select <4 x i1>"

# Sound noalias: present on ImmArray params & fresh factory return, ABSENT on MutArray params
dot_hdr = dot_fn.splitlines()[0]
assert dot_hdr.count("noalias") >= 2, f"dotSimd immutable params should carry noalias: {dot_hdr}"
saxpy_hdr = saxpy_fn.splitlines()[0]
assert "noalias" in saxpy_hdr, f"saxpySimd ImmArray param should carry noalias: {saxpy_hdr}"
ov_hdr = get_fn("overlapShiftF64").splitlines()[0]
assert "noalias" not in ov_hdr, f"overlapShiftF64 mutable MutArray params MUST NOT carry noalias: {ov_hdr}"
mk_hdr = get_fn("makeF64Arr").splitlines()[0]
assert "noalias" in mk_hdr.split("@__sdr_fn_makeF64Arr")[0], f"makeF64Arr fresh return should carry noalias: {mk_hdr}"

# simdLoadStrTail uses masked load and simdLoadBytes uses no blackBox
assert "@llvm.masked.load.v16i8.p0" in ir, "simdLoadStrTail/masked byte load missing @llvm.masked.load.v16i8.p0"
assert "call void @sdr_bench_black_box_mem" not in ir, "bytesWithPtr/simdLoadBytes must not call @sdr_bench_black_box_mem"

print("IR_STRUCTURAL_CHECKS_OK")
PYEOF
echo "PASS [simd_array_tbaa_ir]: BCE, masked load/store, select, TBAA, nuw/nsw, and noalias verified"

# ---------------------------------------------------------------------------
# 3. Exact out-of-bounds traps across Native, JS, and WasmGC
# ---------------------------------------------------------------------------
check_oob_case() {
    tag="$1"
    body="$2"
    cat > "$TMP_DIR/oob_${tag}.sdr" << EOF
use std.simd.{
    F64x4, U8x16, Mask64x4, Mask8x16,
    zero, splat, iota, (==~), simdMaskFirst, reduceAdd,
    simdLoadArr, simdLoadImmArr, simdStoreArr,
    simdLoadArrMasked, simdStoreArrMasked,
    simdLoadBytes, simdStoreBytes, simdLoadBytesMasked, simdStoreBytesMasked,
    simdLoadStrMasked
}
use std.bytes.{bytesZeroed, bytesGet}
use std.show.show
def main(): Void = {
    $body
}
EOF
    "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/oob_${tag}$EXE_EXT" "$TMP_DIR/oob_${tag}.sdr"
    if "$TMP_DIR/oob_${tag}$EXE_EXT" >/dev/null 2>&1; then
        echo "FAIL [simd_oob_${tag}_native]: expected OOB trap" >&2
        exit 1
    fi
    if command -v node >/dev/null 2>&1; then
        "$SIDRA_BIN" --target js -o "$TMP_DIR/oob_${tag}.mjs" "$TMP_DIR/oob_${tag}.sdr"
        if node "$TMP_DIR/oob_${tag}.mjs" >/dev/null 2>&1; then
            echo "FAIL [simd_oob_${tag}_js]: expected OOB trap" >&2
            exit 1
        fi
        "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/oob_${tag}_wgc.wasm" "$TMP_DIR/oob_${tag}.sdr"
        if node "$TMP_DIR/oob_${tag}_wgc.mjs" >/dev/null 2>&1; then
            echo "FAIL [simd_oob_${tag}_wgc]: expected OOB trap" >&2
            exit 1
        fi
    fi
}

check_oob_case "arr_neg" 'let a = arrayNew(8, 1.0); let v: F64x4 = simdLoadArr(a, -1); printLn(show(reduceAdd(v)))'
check_oob_case "arr_hi" 'let a = arrayNew(8, 1.0); let v: F64x4 = simdLoadArr(a, 5); printLn(show(reduceAdd(v)))'
check_oob_case "imm_hi" 'let a = arrayFreeze(arrayNew(4, 1.0)); let v: F64x4 = simdLoadImmArr(a, 1); printLn(show(reduceAdd(v)))'
check_oob_case "store_hi" 'let a = arrayNew(4, 1.0); let v: F64x4 = splat(2.0); simdStoreArr(a, 1, v); printLn("bad")'
check_oob_case "mload_hi" 'let a = arrayNew(5, 1.0); let v: F64x4 = simdLoadArrMasked(a, 4, simdMaskFirst(2), zero()); printLn(show(reduceAdd(v)))'
check_oob_case "mload_neg" 'let a = arrayNew(5, 1.0); let v: F64x4 = simdLoadArrMasked(a, -1, simdMaskFirst(1), zero()); printLn(show(reduceAdd(v)))'
check_oob_case "mstore_hi" 'let a = arrayNew(5, 1.0); let v: F64x4 = splat(9.0); simdStoreArrMasked(a, 4, simdMaskFirst(2), v); printLn("bad")'
check_oob_case "str_masked_hi" 'let v: U8x16 = simdLoadStrMasked("abc", 2, simdMaskFirst(2), zero()); printLn(show(reduceAdd(v)))'
check_oob_case "bytes_hi" 'let b = bytesZeroed(16); let v: U8x16 = simdLoadBytes(b, 1); printLn(show(reduceAdd(v)))'
check_oob_case "bytes_mload_hi" 'let b = bytesZeroed(5); let v: U8x16 = simdLoadBytesMasked(b, 4, simdMaskFirst(2), zero()); printLn(show(reduceAdd(v)))'
echo "PASS [simd_array_tbaa_oob]: all 10 exact OOB traps verified across Native/JS/WasmGC"

# ---------------------------------------------------------------------------
# 4. Internal intrinsic `__gcKeepAlive` rejected in user code
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/bad_keepalive.sdr" << 'EOF'
def main(): Void = __gcKeepAlive(1)
EOF
if "$SIDRA_BIN" check "$TMP_DIR/bad_keepalive.sdr" >/dev/null 2>&1; then
    echo "FAIL [simd_bad_keepalive]: expected __gcKeepAlive to be rejected in user code" >&2
    exit 1
fi
echo "PASS [simd_bad_keepalive]: __gcKeepAlive properly restricted to stdlib"

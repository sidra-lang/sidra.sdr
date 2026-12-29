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
    simdLoadPtrMasked, simdStorePtrMasked,
    fromArray, toArray
}
use std.bytes.{Bytes, bytesZeroed, bytesFromString, bytesLen, bytesGet, bytesSet, bytesWithPtr}
use std.show.show

pub def makeF64Arr(n: Int, base: Float): MutArray Float = {
    let out = arrayNew(n, 0.0);
    for (i = 0) {
        if (i < n) {
            let k = i;
            arraySet(out, k, base + intToFloat(k));
            continue(k + 1)
        }
    };
    out
}

pub def dotSimd(a: ImmArray Float, b: ImmArray Float): Float = {
    let na = immArrayLen(a);
    let nb = immArrayLen(b);
    let lim = if (na < nb) na else nb;
    let z0: F64x4 = zero();
    let (i, acc) = for (i = 0, acc = z0) {
        if (i <= lim - 4) {
            let k = i;
            let va: F64x4 = simdLoadImmArr(a, k);
            let vb: F64x4 = simdLoadImmArr(b, k);
            let acc = simdFma(va, vb, acc);
            continue(k + 4, acc)
        } else (i, acc)
    };
    let rem = lim - i;
    let tail = if (rem > 0) {
        let m = simdMaskFirst(rem);
        let va: F64x4 = simdLoadImmArrMasked(a, i, m, zero());
        let vb: F64x4 = simdLoadImmArrMasked(b, i, m, zero());
        simdFma(va, vb, acc)
    } else acc;
    reduceAdd(tail)
}

pub def saxpySimd(alpha: Float, x: ImmArray Float, y: MutArray Float): Void = {
    let ny = arrayLen(y);
    let nx = immArrayLen(x);
    let lim = if (ny < nx) ny else nx;
    let va: F64x4 = splat(alpha);
    let i = for (i = 0) {
        if (i <= lim - 4) {
            let k = i;
            let vx: F64x4 = simdLoadImmArr(x, k);
            let vy: F64x4 = simdLoadArr(y, k);
            simdStoreArr(y, k, simdFma(va, vx, vy));
            continue(k + 4)
        } else i
    };
    let rem = lim - i;
    if (rem > 0) {
        let m = simdMaskFirst(rem);
        let vx: F64x4 = simdLoadImmArrMasked(x, i, m, zero());
        let vy: F64x4 = simdLoadArrMasked(y, i, m, zero());
        simdStoreArrMasked(y, i, m, simdFma(va, vx, vy))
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
    let (accF, accStr) = for (i = 0, accF = 0.0, accStr = 0) {
        if (i < lim) {
            let k = i;
            let w = f32ToFloat(immArrayGet(weights, k));
            let iv = intToFloat(arrayGet(idxArr, k));
            let v = iv * w;
            arraySet(dst, k, v);
            let accF = accF + v;
            let accStr = accStr + strLen(arrayGet(ptrArr, k));
            continue(k + 1, accF, accStr)
        } else (accF, accStr)
    };
    floatToInt(accF) + accStr
}

// Same-element-type aliasing soundness test: dst and src may alias the exact same MutArray Float.
pub def overlapShiftF64(dst: MutArray Float, src: MutArray Float): Void = {
    let n = arrayLen(dst);
    for (i = 0) {
        if (i < n - 1) {
            let k = i;
            arraySet(dst, k + 1, arrayGet(src, k) + 1.0);
            continue(k + 1)
        }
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
    for (fi = 0) {
        if (fi < 11) {
            let k = fi;
            arraySet(f32Arr, k, intToF32(k + 1));
            continue(k + 1)
        }
    };
    let f32v: F32x4 = simdLoadArr(f32Arr, 1); // [2,3,4,5] -> sum 14
    let f32v8: F32x8 = simdLoadImmArr(arrayFreeze(f32Arr), 3); // [4..11] -> sum 60
    simdStoreArr(f32Arr, 2, f32v + splat(floatToF32(10.0))); // arr[2..5] = [12,13,14,15]
    let f32Check = f32ToInt(reduceAdd(f32v)) + f32ToInt(reduceAdd(f32v8)) + f32ToInt(arrayGet(f32Arr, 2)) + f32ToInt(arrayGet(f32Arr, 5)); // 14+60+12+15 = 101

    // 3. Exact-width MutArray Int32 <-> I32x4/I32x8 AND widened MutArray Int <-> I32x4/I16x8/I8x16
    let i32Arr = arrayNew(9, 0i32);
    for (j = 0) {
        if (j < 9) { let k = j; arraySet(i32Arr, k, intToI32(k * 3 - 5)); continue(k + 1) }
    };
    let v32a: I32x4 = simdLoadArr(i32Arr, 1); // [-2, 1, 4, 7] -> sum 10
    let v32b: I32x8 = simdLoadImmArr(arrayFreeze(i32Arr), 1); // [-2,1,4,7,10,13,16,19] -> sum 68
    simdStoreArr(i32Arr, 3, v32a + splat(100)); // i32Arr[3..6] = [98, 101, 104, 107]
    let i32Check = reduceAdd(v32a) + reduceAdd(v32b) + i32ToInt(arrayGet(i32Arr, 3)) + i32ToInt(arrayGet(i32Arr, 6)); // 10+68+98+107 = 283

    let intArr = arrayNew(17, 0);
    for (ji = 0) { if (ji < 17) { let k = ji; arraySet(intArr, k, k - 3); continue(k + 1) } };
    let vWide32: I32x4 = fromArray(intArr, 1); // [-2, -1, 0, 1] -> sum -2
    let vWide16: I16x8 = simdLoadArr(intArr, 2); // [-1,0,1,2,3,4,5,6] -> sum 20
    let vWide8: I8x16 = simdLoadArr(intArr, 1); // [-2..13] -> sum 88
    let vWide64: I64x4 = simdLoadArr(intArr, 1); // [-2,-1,0,1] -> sum -2
    let wideBack = toArray(vWide32); // [-2,-1,0,1]
    let wideCheck = reduceAdd(vWide32) + reduceAdd(vWide16) + reduceAdd(vWide8) + reduceAdd(vWide64) + arrayGet(wideBack, 0) + arrayGet(wideBack, 3); // -2+20+88-2-2+1 = 103

    // 4. Exact-width MutArray Char <-> U8x16 & I8x16
    let chArr = arrayNew(19, 'a');
    for (ci = 0) {
        if (ci < 19) { let k = ci; arraySet(chArr, k, intToChar(65 + k)); continue(k + 1) }
    };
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
    for (bi = 0) { if (bi < 19) { let k = bi; bytesSet(bbuf, k, k + 1); continue(k + 1) } };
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
        let v: U8x16 = simdLoadPtrMasked(p, 16, simdMaskFirst(3), splat(2));
        let s77: U8x16 = splat(77);
        simdStorePtrMasked(p, 16, simdMaskFirst(1), s77);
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
    zero, splat, iota, extract, (==~), simdMaskFirst, reduceAdd,
    simdLoadArr, simdLoadImmArr, simdStoreArr,
    simdLoadArrMasked, simdStoreArrMasked,
    simdLoadBytes, simdStoreBytes, simdLoadBytesMasked, simdStoreBytesMasked,
    simdLoadBytes4x16, simdLoadImmBytes4U32x4Transpose,
    simdLoadBytes8StridedU32x8Transpose, simdLoadImmBytes8Strided32U32x8Transpose,
    simdLoadStrMasked
}
use std.bytes.{bytesZeroed, bytesGet, bytesFreeze}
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
check_oob_case "bytes4x16_hi" 'let b = bytesZeroed(63); let (v0, _, _, _) = simdLoadBytes4x16(b, 0); printLn(show(reduceAdd(v0)))'
check_oob_case "immbytes4_u32x4_hi" 'let b = bytesFreeze(bytesZeroed(32)); let (w0, _, _, _) = simdLoadImmBytes4U32x4Transpose(b, 0, 4, 8, 17); printLn(show(extract(w0, 0)))'
check_oob_case "bytes8_strided_hi" 'let b = bytesZeroed(127); let (w0, _, _, _) = simdLoadBytes8StridedU32x8Transpose(b, 0, 16); printLn(show(extract(w0, 0)))'
check_oob_case "immbytes8_strided32_hi" 'let b = bytesFreeze(bytesZeroed(255)); let (w0, _, _, _, _, _, _, _) = simdLoadImmBytes8Strided32U32x8Transpose(b, 0, 32); printLn(show(extract(w0, 0)))'
echo "PASS [simd_array_tbaa_oob]: all 14 exact OOB traps verified across Native/JS/WasmGC"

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

# ---------------------------------------------------------------------------
# 5. Teddy swizzle/align/anyNonZero & 4-way/8-way U32x4/U32x8 pack/rot/transpose
#    across Native (-O2, --dev, SIDRA_JOBS=1 vs 4), JS, and WasmGC (-O2, -Oz)
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/simd_teddy_u32_ops.sdr" << 'EOF'
use std.simd.{
    U8x16, U8x32, U32x4, U32x8,
    splat, zero, extract, replace, anyNonZero, (>=~),
    simdU8x16Swizzle, simdU8x16Shr4, simdU8x16LoNib, simdU8x16Bitmask, simdU8x16NonZeroMask,
    prev2Bytes16, prev3Bytes16, alignRightBytes16,
    u8x16FromTwoI64, u8x16FromFourU32, u8x16FromBytes,
    u32x4Pack, u32x4PackI32, u32x4Rotr, u32x4Rotl, u32x4Transpose4,
    u32x8Pack, u32x8Rotr, u32x8Rotl,
    simdLoadBytes4x16, simdLoadImmBytes4x16,
    simdLoadBytes4U32x4Transpose, simdLoadImmBytes4U32x4Transpose,
    simdLoadBytes8StridedU32x8Transpose, simdLoadImmBytes8StridedU32x8Transpose,
    simdLoadBytes8Strided32U32x8Transpose, simdLoadImmBytes8Strided32U32x8Transpose
}
use std.bytes.{bytesZeroed, bytesSet, bytesToImm}
use std.show.show

def boolBit(b: Bool): Int = if (b) 1 else 0

def main(): Void = {
    // 5a. anyNonZero (128-bit & 256-bit)
    let z16: U8x16 = zero();
    let nz16: U8x16 = replace(z16, 15, 1);
    let z32: U8x32 = zero();
    let nz32Lo: U8x32 = replace(z32, 3, 7);
    let nz32Hi: U8x32 = replace(z32, 29, 128);
    let anyCheck =
        boolBit(anyNonZero(z16)) * 1
        + boolBit(anyNonZero(nz16)) * 2
        + boolBit(anyNonZero(z32)) * 4
        + boolBit(anyNonZero(nz32Lo)) * 8
        + boolBit(anyNonZero(nz32Hi)) * 16; // 0 + 2 + 0 + 8 + 16 = 26

    // 5b. Swizzle, nibble split, bitmask, nonZeroMask, prev2/prev3/alignRightBytes16, u8x16From*
    let tbl = u8x16FromBytes(10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25);
    let idx = u8x16FromBytes(0, 15, 16, 255, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12);
    let swz = simdU8x16Swizzle(tbl, idx);
    let swzSum = extract(swz, 0) + extract(swz, 1) + extract(swz, 2) + extract(swz, 3) + extract(swz, 4); // 10+25+0+0+13 = 48

    let raw = u8x16FromTwoI64(0x8000FF017F102345, 0x00810000A55A0F00);
    let loN = simdU8x16LoNib(raw);
    let hiN = simdU8x16Shr4(raw);
    let nibCheck = extract(loN, 0) + extract(hiN, 0) * 16 + extract(loN, 7) + extract(hiN, 7) * 16; // 0x45 + 0x80 = 69 + 128 = 197
    let bm = simdU8x16Bitmask(raw >=~ splat(128)); // lanes with MSB set: lane 5 (0xFF), 7 (0x80), 11 (0xA5), 14 (0x81) -> (1<<5)|(1<<7)|(1<<11)|(1<<14) = 18592
    let nzm = simdU8x16NonZeroMask(raw); // non-zero lanes: 0,1,2,3,4,5,7,9,10,11,14 -> 1+2+4+8+16+32+128+512+1024+2048+16384 = 20159

    let prev = u8x16FromFourU32(0x03020100, 0x07060504, 0x0B0A0908, 0x0F0E0D0C);
    let curr = u8x16FromFourU32(0x13121110, 0x17161514, 0x1B1A1918, 0x1F1E1D1C);
    let p2 = prev2Bytes16(curr, prev);
    let p3 = prev3Bytes16(curr, prev);
    let a5 = alignRightBytes16(curr, prev, 5);
    let a0 = alignRightBytes16(curr, prev, 0);
    let a16 = alignRightBytes16(curr, prev, 16);
    let alignCheck =
        extract(p2, 0) + extract(p2, 1) + extract(p2, 2) // 14+15+16 = 45
        + extract(p3, 0) + extract(p3, 3)                // 13+16 = 29
        + extract(a5, 0) + extract(a5, 5)                // 11+16 = 27
        + extract(a0, 0) + extract(a16, 15);             // 16+15 = 31 -> total 132

    // 5c. U32x4 / U32x8 pack, rotr (0/7/8/12/16/24/32), rotl, transpose4
    let v4 = u32x4Pack(0x12345678, 0x89ABCDEF, 0xDEADBEEF, 0x00000001);
    let v4i = u32x4PackI32(0x12345678i32, -1985229329i32, -559038737i32, 1i32);
    let r4_16 = u32x4Rotr(v4, 16);
    let r4_8 = u32x4Rotr(v4, 8);
    let r4_12 = u32x4Rotr(v4, 12);
    let r4_7 = u32x4Rotr(v4, 7);
    let rt4 = u32x4Rotl(u32x4Rotr(v4, 12), 12);
    let rt4_8 = u32x4Rotl(u32x4Rotr(v4, 8), 8);
    let rot4Check =
        boolBit(extract(v4, 1) == extract(v4i, 1) && extract(v4, 2) == extract(v4i, 2))
        + boolBit(extract(r4_16, 0) == 0x56781234) * 2
        + boolBit(extract(r4_8, 0) == 0x78123456 && extract(r4_8, 3) == 0x01000000) * 4
        + boolBit(extract(r4_12, 0) == 0x67812345) * 8
        + boolBit(extract(r4_7, 3) == 0x02000000) * 16
        + boolBit(extract(rt4, 1) == 0x89ABCDEF && extract(rt4_8, 2) == 0xDEADBEEF) * 32; // 63

    let v8 = u32x8Pack(0x12345678, 0x89ABCDEF, 0xDEADBEEF, 0x00000001, 0x11223344, 0x55667788, 0x99AABBCC, 0xCAFEBABE);
    let r8_16 = u32x8Rotr(v8, 16);
    let r8_8 = u32x8Rotr(v8, 8);
    let r8_7 = u32x8Rotr(v8, 7);
    let rt8_24 = u32x8Rotl(v8, 24);
    let rot8Check =
        boolBit(extract(r8_16, 4) == 0x33441122 && extract(r8_16, 7) == 0xBABECAFE)
        + boolBit(extract(r8_8, 4) == 0x44112233 && extract(r8_8, 7) == 0xBECAFEBA) * 2
        + boolBit(extract(rt8_24, 7) == extract(r8_8, 7)) * 4
        + boolBit(extract(u32x8Rotl(r8_7, 7), 6) == 0x99AABBCC) * 8; // 15

    let (t0, t1, t2, t3) = u32x4Transpose4(
        u32x4Pack(1, 2, 3, 4),
        u32x4Pack(10, 20, 30, 40),
        u32x4Pack(100, 200, 300, 400),
        u32x4Pack(1000, 2000, 3000, 4000)
    );
    let tr4Sum =
        extract(t0, 0) + extract(t0, 3)
        + extract(t1, 1) + extract(t2, 2) + extract(t3, 3); // 1+1000+20+300+4000 = 5321

    // 5d. Packed 4x16, 4-way transposed, and 8-way strided 16B & 32B transposed loads (`Bytes` & `ImmBytes`)
    let buf = bytesZeroed(512);
    let fill = (i: Int) -> {
        for (k = i) {
            if (k < 512) {
                let idx = k;
                bytesSet(buf, idx, (idx * 7 + 3) & 255);
                continue(idx + 1)
            }
        }
    };
    fill(0);
    let imm = bytesToImm(buf);
    let (b0, b1, b2, b3) = simdLoadBytes4x16(buf, 8);
    let (ib0, ib1, ib2, ib3) = simdLoadImmBytes4x16(imm, 8);
    let load4x16Ok = boolBit(
        extract(b0, 0) == extract(ib0, 0)
        && extract(b1, 5) == extract(ib1, 5)
        && extract(b2, 11) == extract(ib2, 11)
        && extract(b3, 15) == extract(ib3, 15)
        && extract(b3, 15) == (((8 + 63) * 7 + 3) & 255)
    );

    let (c0, c1, c2, c3) = simdLoadBytes4U32x4Transpose(buf, 0, 16, 32, 48);
    let (ic0, ic1, ic2, ic3) = simdLoadImmBytes4U32x4Transpose(imm, 0, 16, 32, 48);
    let load4TrOk = boolBit(
        extract(c0, 0) == extract(ic0, 0)
        && extract(c1, 1) == extract(ic1, 1)
        && extract(c2, 2) == extract(ic2, 2)
        && extract(c3, 3) == extract(ic3, 3)
        && extract(c0, 2) == (((3 + 32 * 7) & 255) | (((3 + 33 * 7) & 255) << 8) | (((3 + 34 * 7) & 255) << 16) | (((3 + 35 * 7) & 255) << 24))
    );

    let (s0, s1, s2, s3) = simdLoadBytes8StridedU32x8Transpose(buf, 4, 64);
    let (is0, is1, is2, is3) = simdLoadImmBytes8StridedU32x8Transpose(imm, 4, 64);
    let (d0, d1, d2, d3, d4, d5, d6, d7) = simdLoadBytes8Strided32U32x8Transpose(buf, 4, 64);
    let (id0, id1, id2, id3, id4, id5, id6, id7) = simdLoadImmBytes8Strided32U32x8Transpose(imm, 4, 64);
    let (s4, s5, s6, s7) = simdLoadImmBytes8StridedU32x8Transpose(imm, 20, 64);
    let load8Ok = boolBit(
        extract(s0, 0) == extract(is0, 0)
        && extract(s3, 7) == extract(is3, 7)
        && extract(d0, 0) == extract(s0, 0)
        && extract(d3, 7) == extract(s3, 7)
        && extract(d4, 0) == extract(s4, 0)
        && extract(d7, 7) == extract(s7, 7)
        && extract(d5, 3) == extract(id5, 3)
        && extract(d6, 5) == extract(id6, 5)
    );

    printLn(
        show(anyCheck) + "|" + show(swzSum) + "|" + show(nibCheck) + "|"
        + show(bm) + "|" + show(nzm) + "|" + show(alignCheck) + "|"
        + show(rot4Check) + "|" + show(rot8Check) + "|" + show(tr4Sum) + "|"
        + show(load4x16Ok) + "|" + show(load4TrOk) + "|" + show(load8Ok)
    )
}
EOF

EXPECTED_TEDDY="26|48|197|18592|20159|132|63|15|5321|1|1|1"
SIDRA_JOBS=1 "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/simd_teddy_j1$EXE_EXT" "$TMP_DIR/simd_teddy_u32_ops.sdr"
SIDRA_JOBS=4 "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/simd_teddy_j4$EXE_EXT" "$TMP_DIR/simd_teddy_u32_ops.sdr"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" --dev -o "$TMP_DIR/simd_teddy_dev$EXE_EXT" "$TMP_DIR/simd_teddy_u32_ops.sdr"
OUT_TJ1="$("$TMP_DIR/simd_teddy_j1$EXE_EXT")"
OUT_TJ4="$("$TMP_DIR/simd_teddy_j4$EXE_EXT")"
OUT_TDEV="$("$TMP_DIR/simd_teddy_dev$EXE_EXT")"
if [ "$OUT_TJ1" != "$EXPECTED_TEDDY" ] || [ "$OUT_TJ4" != "$EXPECTED_TEDDY" ] || [ "$OUT_TDEV" != "$EXPECTED_TEDDY" ]; then
    echo "FAIL [simd_teddy_u32_native]: expected '$EXPECTED_TEDDY', got j1='$OUT_TJ1' j4='$OUT_TJ4' dev='$OUT_TDEV'" >&2
    exit 1
fi
echo "PASS [simd_teddy_u32_native]: -O2 (JOBS=1/4) and --dev exact match ($OUT_TJ1)"

if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -O2 -o "$TMP_DIR/simd_teddy.mjs" "$TMP_DIR/simd_teddy_u32_ops.sdr"
    OUT_TJS="$(node "$TMP_DIR/simd_teddy.mjs")"
    if [ "$OUT_TJS" != "$EXPECTED_TEDDY" ]; then
        echo "FAIL [simd_teddy_u32_js]: expected '$EXPECTED_TEDDY', got '$OUT_TJS'" >&2
        exit 1
    fi
    for opt in 2 z; do
        "$SIDRA_BIN" --target wasm-gc "-O${opt}" -o "$TMP_DIR/simd_teddy_wgc_o${opt}.wasm" "$TMP_DIR/simd_teddy_u32_ops.sdr"
        node -e 'const fs=require("fs"); if(!WebAssembly.validate(fs.readFileSync(process.argv[1]))){process.exit(1);}' "$TMP_DIR/simd_teddy_wgc_o${opt}.wasm"
        OUT_TWGC="$(node "$TMP_DIR/simd_teddy_wgc_o${opt}.mjs")"
        if [ "$OUT_TWGC" != "$EXPECTED_TEDDY" ]; then
            echo "FAIL [simd_teddy_u32_wgc_o${opt}]: expected '$EXPECTED_TEDDY', got '$OUT_TWGC'" >&2
            exit 1
        fi
    done
    echo "PASS [simd_teddy_u32_js_wasmgc]: JS and WasmGC (-O2/-Oz) exact match ($OUT_TJS)"
fi

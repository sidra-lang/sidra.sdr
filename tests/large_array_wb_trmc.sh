#!/bin/sh
# Regression & soundness tests for:
#   1. Inline large-array card-table write barrier (`.wbs`, `headerLargeCardBit`)
#   2. Static non-young value & fresh-allocation write barrier elimination
#   3. Round-1 P1 soundness regressions (direct runtime intrinsics, match guard fallthrough,
#      shadowed leaf builtin inside loop, nullable/switch pattern binder shadowing)
#   4. `parTabulate` per-slot write barrier (including >4 KB array with minor GC during callback)
#   5. TRMC `fcLoopDepth` (TLAB inline + TLS hoist) & null-base vs dynamic-base backfill WB
set -eu

SIDRA_TEST_PREFIX="sidra_large_arr_wb"
. "$(dirname "$0")/lib_llvm_test.sh"

extract_fn_ir() {
    ll_file="$1"
    fn_pat="$2"
    awk -v pat="$fn_pat" '
        $0 ~ "^define .*" pat "\\(" { in_fn = 1 }
        in_fn { print }
        in_fn && /^}/ { in_fn = 0 }
    ' "$ll_file"
}

cat > "$TMP_DIR/wb_suite.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.list.{listMap, listAppend}
use std.vec.{Vec, vecWithCap, vecPush, vecSet, vecGetOr, vecLen}
use std.str.{intToStr, floatToStr}
use std.bytes.{Bytes, bytesNew, bytesPushStr, bytesLen}
use sys.gc.{trim, setThresholds}

extern "gc_minor_collection_count" def minorGcCount(): Int

data ThreeTok {
    TNone,
    TOne(String),
    TTwo(String),
}

// User-defined function shadowing leaf builtin `bitAnd` that allocates & triggers GC (P1-3).
def bitAnd(a: Int, b: Int): Int = {
    let junk = cell (arrayNew(4096, "ba"));
    let j = cell 0;
    while (@j < 12) {
        junk <- arrayNew(4096, "ba-" + intToStr(@j));
        j <- @j + 1
    };
    let _ = @junk;
    trim();
    if (a == b) a else (a + b) - a - b + (a % 2)
}

pub def oldConstWrite(arr: MutArray (Option String), n: Int): Int = {
    let i = cell 0;
    while (@i < n) {
        let k = @i;
        arraySet(arr, k, if ((k & 1) == 0) None else Some("const-val"));
        i <- k + 1
    };
    n
}

pub def freshFillCopy(src: MutArray String, n: Int): MutArray String = {
    let dst: MutArray String = arrayNewZeroed(n);
    let i = cell 0;
    while (@i < n) {
        let k = @i;
        arraySet(dst, k, arrayGet(src, k));
        i <- k + 1
    };
    dst
}

pub def freshFillScoped(src: MutArray String, n: Int): Int = {
    let dst: MutArray String = arrayNewZeroed(n);
    let i = cell 0;
    while (@i < n) {
        let k = @i;
        arraySet(dst, k, arrayGet(src, k));
        i <- k + 1
    };
    arrayLen(dst)
}

pub def freshAllocRhs(n: Int): MutArray String = {
    let dst: MutArray String = arrayNewZeroed(n);
    let i = cell 0;
    while (@i < n) {
        let k = @i;
        arraySet(dst, k, "dyn-" + intToStr(k));
        i <- k + 1
    };
    dst
}

// P1-1: `gcTrim()` followed by `floatToStr` (allocCopyNulStr) writing into a just-allocated array.
pub def gcTrimAndFloatToStr(f: Float): MutArray String = {
    let dst: MutArray String = arrayNewZeroed(4);
    trim();
    arraySet(dst, 0, floatToStr(f));
    dst
}

// Round 2 regression 1: `inlinedFmtOpt` / `tryEmitInlinedIntToStrAlloc` emits `@gc_alloc_atomic_uninit`
// directly via `emitAtomicBytes`; `emitBlockLine` must automatically invalidate `dst`.
pub def inlinedIntToStrFreshWrite(x: Int): MutArray String = {
    let dst: MutArray String = arrayNewZeroed(4);
    arraySet(dst, 0, intToStr(x));
    dst
}

// Round 2 regression 2: `floatedBytesPushOpt` emits `ensureExtra`/`bytesPushStr` via
// `emitDirectVoidCall2` (inside a dedicated sub-block so `TmLet`'s body is directly
// `TmApplyDir`); `emitBlockLine` must automatically invalidate `dst`.
pub def floatedBytesPushFreshWrite(buf: Bytes, dyn: String): MutArray String = {
    let dst: MutArray String = arrayNewZeroed(4);
    {
        let tmp = "pfx-" + dyn;
        bytesPushStr(buf, tmp)
    };
    arraySet(dst, 0, dyn);
    dst
}

def guardForceGc(x: Int): Bool = {
    let junk = cell (arrayNew(4096, "g"));
    let j = cell 0;
    while (@j < 12) {
        junk <- arrayNew(4096, "g-" + intToStr(@j));
        j <- @j + 1
    };
    let _ = @junk;
    trim();
    x < 0
}

// P1-2: First arm guard triggers GC and returns false; fallback arm must still emit `.wbs`.
pub def guardFailFreshWrite(x: Int, dyn: String): MutArray String = {
    let dst: MutArray String = arrayNewZeroed(4);
    match x {
        v if (guardForceGc(v)) -> arraySet(dst, 0, "never"),
        _ -> arraySet(dst, 0, dyn),
    };
    dst
}

// P1-3: Loop invokes shadowed `bitAnd` after writing `dst`; next iteration can find `dst` Old.
pub def shadowedLeafInLoop(src: MutArray String, n: Int): MutArray String = {
    let dst: MutArray String = arrayNewZeroed(n);
    let i = cell 0;
    let acc = cell 0;
    while (@i < n) {
        let k = @i;
        arraySet(dst, k, arrayGet(src, k));
        acc <- @acc + bitAnd(k, 1);
        i <- k + 1
    };
    if (@acc < 0) panic("impossible");
    dst
}

pub def shadowedStaticWrite(arr: MutArray String, opt: Option String): Void = {
    let s = "const-outer";
    let v = match opt {
        Some(s) -> s,
        None -> s,
    };
    arraySet(arr, 0, v)
}

pub def shadowedStaticWrite2(arr: MutArray String, dyn: String): Void = {
    let s = "const-outer";
    let s = dyn;
    arraySet(arr, 0, s)
}

// P1-4a: Nullable niche `Some(s)` arm directly writes shadowed dynamic `s` into an Old array.
pub def nullableShadowDirectWrite(arr: MutArray String, opt: Option String): Void = {
    let s = "const-outer";
    match opt {
        None -> (),
        Some(s) -> arraySet(arr, 0, s),
    }
}

// P1-4b: ADT switch arms directly write shadowed dynamic `s` into an Old array.
pub def switchShadowDirectWrite(arr: MutArray String, tok: ThreeTok): Void = {
    let s = "const-outer";
    match tok {
        TNone -> (),
        TOne(s) -> arraySet(arr, 0, s),
        TTwo(s) -> arraySet(arr, 1, s),
    }
}

pub def freshEscapedInLoop(holder: Cell (MutArray String), src: MutArray String, n: Int): Void = {
    let dst: MutArray String = arrayNewZeroed(n);
    let i = cell 0;
    while (@i < n) {
        let k = @i;
        if (k == 0) {
            holder <- dst
        };
        arraySet(dst, k, arrayGet(src, k));
        i <- k + 1
    }
}

pub def heavyTrmcListMap(xs: List Int): List Int =
    listMap(xs, x -> (x + 1) ^ ((x * 3) + 7))

pub def dynTailListAppend(xs: List Int, tail: List Int): List Int =
    listAppend(xs, tail)

pub def parTabulateStrings(n: Int): ImmArray String =
    parTabulate(n, i -> "p-" + intToStr(i))

pub def parTabulateLargeWithGc(n: Int): ImmArray String =
    parTabulate(n, i -> {
        let tag = intToStr(i);
        // Trigger heap churn across chunks so minor GC fires during parTabulate callbacks.
        if ((i % 16) == 0) {
            let _ = arrayNew(2048, "pt-" + tag);
            ()
        };
        "lp-" + tag
    })

def forcePromote(): Void = {
    let junk = cell (arrayNew(8192, "j"));
    let j = cell 0;
    while (@j < 80) {
        junk <- arrayNew(8192, "j-" + intToStr(@j));
        j <- @j + 1
    };
    let _ = @junk;
    ()
}

def listNthOr(xs: List Int, idx: Int, fallback: Int): Int = {
    let cur = cell xs;
    let i = cell 0;
    let out = cell fallback;
    let running = cell true;
    while (@running) {
        match @cur {
            Nil -> { running <- false },
            Cons(h, rest) ->
                if (@i == idx) {
                    out <- h;
                    running <- false
                } else {
                    cur <- rest;
                    i <- @i + 1
                },
        }
    };
    @out
}

def main(): Void = {
    let n = 2048;
    let ptrArr: MutArray (Option String) = arrayNew(n, None);
    let structArr: MutArray (Int, String) = arrayNew(n, (0, ""));
    let vec: Vec (Option String) = vecWithCap(n);
    let i0 = cell 0;
    while (@i0 < n) {
        vecPush(vec, None);
        i0 <- @i0 + 1
    };
    forcePromote();

    // Multi-round old large array mutations across minor GCs (verifies per-card & straddling 16B elems)
    let r = cell 0;
    while (@r < 12) {
        let tag = intToStr(@r);
        let k = cell 0;
        while (@k < n) {
            let idx = @k;
            let s = "v-" + tag + "-" + intToStr(idx);
            arraySet(ptrArr, idx, Some(s));
            arraySet(structArr, idx, (idx + @r, s));
            vecSet(vec, idx, Some(s));
            k <- idx + 1
        };
        let g = cell (arrayNew(4096, "g"));
        let j = cell 0;
        while (@j < 20) {
            g <- arrayNew(4096, "g-" + tag + "-" + intToStr(@j));
            j <- @j + 1
        };
        let _ = @g;
        let checkIdx = (@r * 97) & (n - 1);
        let expected = "v-" + tag + "-" + intToStr(checkIdx);
        let ok1 = match arrayGet(ptrArr, checkIdx) {
            Some(s) -> s == expected,
            None -> false,
        };
        let (sv, ss) = arrayGet(structArr, checkIdx);
        let ok2 = sv == checkIdx + @r && ss == expected;
        let ok3 = match vecGetOr(vec, checkIdx, None) {
            Some(s) -> s == expected,
            None -> false,
        };
        if (!ok1 || !ok2 || !ok3) panic("old large array corruption");
        r <- @r + 1
    };

    // Exercise constant, fresh, P1-1..P1-4, P2-1 parTabulate (>4 KB + minor GC), and P2-2 TRMC helpers
    let _ = oldConstWrite(ptrArr, n);
    let src: MutArray String = arrayNew(64, "seed");
    let copied = freshFillCopy(src, 64);
    let scopedLen = freshFillScoped(src, 64);
    let dynArr = freshAllocRhs(64);
    forcePromote();

    let trimArr = gcTrimAndFloatToStr(3.5);
    let inlIntArr = inlinedIntToStrFreshWrite(123456);
    let fbuf = bytesNew();
    let floatPushArr = floatedBytesPushFreshWrite(fbuf, "fp-" + intToStr(55));
    let gDyn = "gdyn-" + intToStr(42);
    let guardArr = guardFailFreshWrite(7, gDyn);
    let shadowLoopArr = shadowedLeafInLoop(src, 16);

    shadowedStaticWrite(dynArr, Some("dyn-s"));
    shadowedStaticWrite2(dynArr, "dyn-s2");
    nullableShadowDirectWrite(dynArr, Some("null-dyn-" + intToStr(9)));
    let nullRes = arrayGet(dynArr, 0);
    switchShadowDirectWrite(dynArr, TOne("sw1-" + intToStr(11)));
    let sw1Res = arrayGet(dynArr, 0);
    switchShadowDirectWrite(dynArr, TTwo("sw2-" + intToStr(13)));
    let sw2Res = arrayGet(dynArr, 1);

    let holder: Cell (MutArray String) = cell dynArr;
    freshEscapedInLoop(holder, src, 64);
    let ptab = parTabulateStrings(128);

    // P2-1: >4 KB parTabulate (1024 ptr elems = 8200 B > 4096 B) with minor GC during callback
    setThresholds(65536, 16777216);
    let minorBefore = minorGcCount();
    let ptabLg = parTabulateLargeWithGc(1024);
    let minorAfter = minorGcCount();
    if (minorAfter <= minorBefore) panic("expected minor GC during large parTabulate");
    let okPtabLg = cell true;
    let pi = cell 0;
    while (@pi < 1024) {
        let idx = @pi;
        if (immArrayGet(ptabLg, idx) != "lp-" + intToStr(idx)) {
            okPtabLg <- false
        };
        pi <- idx + 1
    };

    let base = [1, 2, 3, 4, 5];
    let base2 = [10, 20, 30];
    let mapped = heavyTrmcListMap(base);
    let mapped2 = heavyTrmcListMap(base2);
    let app = dynTailListAppend(base, [6, 7]);
    let okConst = match arrayGet(ptrArr, 0) { None -> true, Some(_) -> false }
        && match arrayGet(ptrArr, 1) { Some(s) -> s == "const-val", None -> false };
    let okApp = listNthOr(app, 0, -1) == 1
        && listNthOr(app, 4, -1) == 5
        && listNthOr(app, 5, -1) == 6
        && listNthOr(app, 6, -1) == 7
        && listNthOr(app, 7, -1) == -1;
    let okRest = arrayGet(copied, 63) == "seed"
        && scopedLen == 64
        && arrayGet(trimArr, 0) == "3.5"
        && arrayGet(inlIntArr, 0) == "123456"
        && arrayGet(floatPushArr, 0) == "fp-55"
        && bytesLen(fbuf) == 9
        && arrayGet(guardArr, 0) == gDyn
        && arrayGet(shadowLoopArr, 15) == "seed"
        && nullRes == "null-dyn-9"
        && sw1Res == "sw1-11"
        && sw2Res == "sw2-13"
        && arrayGet(@holder, 63) == "seed"
        && immArrayGet(ptab, 127) == "p-127"
        && @okPtabLg
        && match mapped { Cons(h, _) -> h == ((1 + 1) ^ ((1 * 3) + 7)), Nil -> false }
        && match mapped2 { Cons(h, _) -> h == ((10 + 1) ^ ((10 * 3) + 7)), Nil -> false }
        && okApp;
    if (okConst && okRest) printLn("WB_TRMC_OK")
    else panic("helper check failed")
}
EOF

"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/wb_suite.sdr" -o "$TMP_DIR/wb_suite.ll"
"$CC" $HOST_CC_TARGET -O2 -S -emit-llvm -Wno-override-module -x ir "$TMP_DIR/wb_suite.ll" -o "$TMP_DIR/wb_suite_opt.ll"

# 1. Verify `.wbs` helper contains inline large-card fast path matching `gc_large_t`
WBS_IR="$(extract_fn_ir "$TMP_DIR/wb_suite.ll" "@\.wbs")"
for pat in "4194304" "i64 -40" "i64 -32" "i64 -24" "lshr i64" "load atomic i8" "store atomic i8 1" "call void @gc_write_barrier_slot("; do
    if ! printf '%s\n' "$WBS_IR" | grep -qF "$pat"; then
        echo "FAIL [wbs_inline_card]: missing '$pat' in @.wbs" >&2
        printf '%s\n' "$WBS_IR" >&2
        exit 1
    fi
done

# 2. Verify const-value write loop & fresh-fill loops elide `.wbs`
for elide_fn in "@__sdr_fn_oldConstWrite" "@__sdr_fn_freshFillCopy" "@__sdr_fn_freshFillScoped"; do
    FN_IR="$(extract_fn_ir "$TMP_DIR/wb_suite.ll" "$elide_fn")"
    if [ -z "$FN_IR" ]; then
        echo "FAIL [wb_elide]: missing $elide_fn" >&2
        exit 1
    fi
    if printf '%s\n' "$FN_IR" | grep -qE "call void @\.wbs?\(|@gc_write_barrier"; then
        echo "FAIL [wb_elide]: unexpected write barrier in $elide_fn" >&2
        printf '%s\n' "$FN_IR" >&2
        exit 1
    fi
done

# 3. Verify all P1 soundness cases & escaping/allocating paths retain `.wbs`
for keep_fn in \
    "@__sdr_fn_freshAllocRhs" \
    "@__sdr_fn_gcTrimAndFloatToStr" \
    "@__sdr_fn_inlinedIntToStrFreshWrite" \
    "@__sdr_fn_floatedBytesPushFreshWrite" \
    "@__sdr_fn_guardFailFreshWrite" \
    "@__sdr_fn_shadowedLeafInLoop" \
    "@__sdr_fn_shadowedStaticWrite" \
    "@__sdr_fn_shadowedStaticWrite2" \
    "@__sdr_fn_nullableShadowDirectWrite" \
    "@__sdr_fn_switchShadowDirectWrite" \
    "@__sdr_fn_freshEscapedInLoop"; do
    FN_IR="$(extract_fn_ir "$TMP_DIR/wb_suite.ll" "$keep_fn")"
    if [ -z "$FN_IR" ] || ! printf '%s\n' "$FN_IR" | grep -q "call void @\.wbs("; then
        echo "FAIL [wb_keep]: expected @.wbs barrier retained in $keep_fn" >&2
        printf '%s\n' "$FN_IR" >&2
        exit 1
    fi
done

# Verify switchShadowDirectWrite retains `.wbs` in BOTH TOne and TTwo arms (>=2 calls)
SW_IR="$(extract_fn_ir "$TMP_DIR/wb_suite.ll" "@__sdr_fn_switchShadowDirectWrite")"
SW_CNT="$(printf '%s\n' "$SW_IR" | grep -c "call void @\.wbs(" || true)"
if [ "$SW_CNT" -lt 2 ]; then
    echo "FAIL [wb_keep_switch_both_arms]: expected >=2 @.wbs calls in switchShadowDirectWrite, got $SW_CNT" >&2
    printf '%s\n' "$SW_IR" >&2
    exit 1
fi

# Verify Round 2 regression IR shapes really hit the two direct-emit paths
INL_INT_IR="$(extract_fn_ir "$TMP_DIR/wb_suite.ll" "@__sdr_fn_inlinedIntToStrFreshWrite")"
if ! printf '%s\n' "$INL_INT_IR" | grep -q "@gc_alloc_atomic_uninit("; then
    echo "FAIL [r2_inlined_int_shape]: expected direct @gc_alloc_atomic_uninit in inlinedIntToStrFreshWrite" >&2
    printf '%s\n' "$INL_INT_IR" >&2
    exit 1
fi
FLT_PUSH_IR="$(extract_fn_ir "$TMP_DIR/wb_suite.ll" "@__sdr_fn_floatedBytesPushFreshWrite")"
"$PYTHON" - "$FLT_PUSH_IR" << 'PYEOF'
import re, sys
body = sys.argv[1]
assert body, "missing floatedBytesPushFreshWrite IR"
assert "@gc_alloc_atomic_uninit(" not in body, f"unexpected temp concat alloc (floatedBytesPushOpt did not fire):\n{body}"
m_ens = re.search(r"call fastcc void @[^\n]*ensureExtra[^\n]*", body)
assert m_ens is not None, f"missing ensureExtra call in floatedBytesPushFreshWrite:\n{body}"
pushes = list(re.finditer(r"call fastcc void @[^\n]*bytesPushStr[^\n]*", body))
assert len(pushes) == 2, f"expected 2 segmented bytesPushStr calls in floatedBytesPushFreshWrite, got {len(pushes)}:\n{body}"
m_st = re.search(r"store atomic ptr %arg1, ptr [^\n]*", body)
assert m_st is not None, f"missing target store of %arg1 in floatedBytesPushFreshWrite:\n{body}"
m_wb = re.search(r"call void @\.wbs\(", body)
assert m_wb is not None, f"missing @.wbs in floatedBytesPushFreshWrite:\n{body}"
assert m_ens.start() < pushes[0].start() < pushes[1].start() < m_st.start() < m_wb.start(), (
    f"unexpected instruction order in floatedBytesPushFreshWrite:\n{body}"
)
PYEOF

# 4. Verify parTabulate runner uses per-slot `@.wbs`, not coarse `@.wb`
TAB_IR="$(extract_fn_ir "$TMP_DIR/wb_suite.ll" "@__sdr_tabulate_runner__String")"
if [ -z "$TAB_IR" ] || ! printf '%s\n' "$TAB_IR" | grep -q "call void @\.wbs("; then
    echo "FAIL [tabulate_wbs]: expected @.wbs in @__sdr_tabulate_runner__String" >&2
    printf '%s\n' "$TAB_IR" >&2
    exit 1
fi
if printf '%s\n' "$TAB_IR" | grep -q "call void @\.wb("; then
    echo "FAIL [tabulate_no_coarse_wb]: unexpected coarse @.wb in @__sdr_tabulate_runner__String" >&2
    exit 1
fi

# 5. Verify TRMC fcLoopDepth (TLAB inline + TLS hoist) and null-base vs dynamic-base backfill WB (P2-2: strict non-skipping)
"$PYTHON" - "$TMP_DIR/wb_suite.ll" "$TMP_DIR/wb_suite_opt.ll" << 'PYEOF'
import re, sys
pre_ir = open(sys.argv[1], encoding="utf-8").read()
opt_ir = open(sys.argv[2], encoding="utf-8").read()

# Strict existence check for TRMC listMap
m_map = re.search(r'^(define [^\n]*listMap[^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
assert m_map is not None, "missing listMap in pre-O2 IR"
map_body = m_map.group(1)
assert "trmc.loop" in map_body, f"expected TRMC loop in listMap:\n{map_body}"
tlab_calls = re.findall(r'[^\n]*@__sdr_tlab_alloc_masked[^\n]*', map_body)
assert tlab_calls and all("noinline" not in c for c in tlab_calls), f"TRMC listMap TLAB call must be inlineable:\n{map_body}"
# Exactly 1 @.wb call (chain backfill); final null-base retBlk backfill MUST be elided!
wb_calls = re.findall(r'call void @\.wb\(', map_body)
assert len(wb_calls) == 1, f"expected exactly 1 @.wb in listMap (null ret backfill elided), got {len(wb_calls)}:\n{map_body}"

# Strict post-O2 TLS hoist check for TRMC listMap
m_map_opt = re.search(r'^(define [^\n]*listMap[^\n]*\{(?:.*?)^\})', opt_ir, re.M | re.S)
assert m_map_opt is not None, "missing TRMC listMap in post-O2 IR (must not silently skip)"
opt_body = m_map_opt.group(1)
blocks = re.split(r'\n(?=[A-Za-z0-9_.-]+:)', opt_body)
entry_blk = next((b for b in blocks if b.startswith("entry:")), "")
assert "@llvm.threadlocal.address.p0(ptr @__sdr_tls_thread)" in entry_blk, (
    f"TRMC listMap did not hoist TLS address to entry:\n{opt_body}"
)

# Strict existence & backfill WB check for TRMC listAppend (dynamic tail)
m_app = re.search(r'^(define [^\n]*listAppend[^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
assert m_app is not None, "missing listAppend in pre-O2 IR (must not silently skip)"
app_body = m_app.group(1)
assert "trmc.loop" in app_body, f"expected TRMC loop in listAppend:\n{app_body}"
app_wb = re.findall(r'call void @\.wb\(', app_body)
assert len(app_wb) >= 2, f"expected >=2 @.wb in listAppend (chain + dynamic tail retBlk backfill kept), got {len(app_wb)}:\n{app_body}"
PYEOF

# 6. Execute under `--gc-verify` with aggressive minor GC thresholds to verify write-barrier soundness!
"$SIDRA_BIN" --no-project --no-cache -O2 --gc-verify --runtime "$SIDRA_RUNTIME" "$TMP_DIR/wb_suite.sdr" -o "$TMP_DIR/wb_suite$EXE_EXT"
OUT="$(SIDRA_GC_HEAP_WORDS=8192 SIDRA_GC_VERIFY_WB=1 "$TMP_DIR/wb_suite$EXE_EXT")"
if [ "$OUT" != "WB_TRMC_OK" ]; then
    echo "FAIL [wb_suite_exec]: expected WB_TRMC_OK, got: $OUT" >&2
    exit 1
fi
echo "PASS [large_array_wb_trmc]: inline card-table WB, P1/P2 regressions, parTabulate >4KB GC, TRMC fcLoopDepth & --gc-verify"

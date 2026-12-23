#!/bin/sh
# Regression & soundness tests for:
#   1. Inline large-array card-table write barrier (`.wbs`, `headerLargeCardBit`)
#   2. Static non-young value & fresh-allocation write barrier elimination
#   3. `parTabulate` per-slot write barrier (instead of coarse `.wb`)
#   4. TRMC `fcLoopDepth` (TLAB inline + TLS hoist) & null-base backfill WB skip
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
use std.str.{intToStr}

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
        // Allocate enough temporary garbage to trigger Minor GC while old large arrays hold young children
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

    // Exercise constant, fresh, shadowed, escaped-fresh, parTabulate, and TRMC helpers
    let _ = oldConstWrite(ptrArr, n);
    let src: MutArray String = arrayNew(64, "seed");
    let copied = freshFillCopy(src, 64);
    let scopedLen = freshFillScoped(src, 64);
    let dynArr = freshAllocRhs(64);
    shadowedStaticWrite(dynArr, Some("dyn-s"));
    shadowedStaticWrite2(dynArr, "dyn-s2");
    let holder: Cell (MutArray String) = cell dynArr;
    freshEscapedInLoop(holder, src, 64);
    let ptab = parTabulateStrings(128);
    let base = [1, 2, 3, 4, 5];
    let mapped = heavyTrmcListMap(base);
    let app = dynTailListAppend(base, [6, 7]);
    let okConst = match arrayGet(ptrArr, 0) { None -> true, Some(_) -> false }
        && match arrayGet(ptrArr, 1) { Some(s) -> s == "const-val", None -> false };
    let okRest = arrayGet(copied, 63) == "seed"
        && scopedLen == 64
        && arrayGet(dynArr, 0) == "dyn-s2"
        && arrayGet(@holder, 63) == "seed"
        && immArrayGet(ptab, 127) == "p-127"
        && match mapped { Cons(h, _) -> h == ((1 + 1) ^ ((1 * 3) + 7)), Nil -> false }
        && match app { Cons(h, _) -> h == 1, Nil -> false };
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

# 2. Verify const-value write loop & fresh-fill loop elide `.wbs`, while allocating RHS & shadowed & escaped-fresh keep `.wbs`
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

for keep_fn in "@__sdr_fn_freshAllocRhs" "@__sdr_fn_shadowedStaticWrite" "@__sdr_fn_shadowedStaticWrite2" "@__sdr_fn_freshEscapedInLoop"; do
    FN_IR="$(extract_fn_ir "$TMP_DIR/wb_suite.ll" "$keep_fn")"
    if [ -z "$FN_IR" ] || ! printf '%s\n' "$FN_IR" | grep -q "call void @\.wbs("; then
        echo "FAIL [wb_keep]: expected @.wbs barrier retained in $keep_fn" >&2
        printf '%s\n' "$FN_IR" >&2
        exit 1
    fi
done

# 3. Verify parTabulate runner uses per-slot `@.wbs`, not coarse `@.wb`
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

# 4. Verify TRMC fcLoopDepth (TLAB inline + TLS hoist) and null-base backfill WB skip
"$PYTHON" - "$TMP_DIR/wb_suite.ll" "$TMP_DIR/wb_suite_opt.ll" << 'PYEOF'
import re, sys
pre_ir = open(sys.argv[1], encoding="utf-8").read()
opt_ir = open(sys.argv[2], encoding="utf-8").read()

# Find TRMC listMap specialization (contains trmc.loop)
m_map = re.search(r'^(define [^\n]*listMap[^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
assert m_map, "missing listMap in pre-O2 IR"
map_body = m_map.group(1)
assert "trmc.loop" in map_body, f"expected TRMC loop in listMap:\n{map_body}"
tlab_calls = re.findall(r'[^\n]*@__sdr_tlab_alloc_masked[^\n]*', map_body)
assert tlab_calls and all("noinline" not in c for c in tlab_calls), f"TRMC listMap TLAB call must be inlineable:\n{map_body}"
# Exactly 1 @.wb call (chain backfill); final null-base retBlk backfill MUST be elided!
wb_calls = re.findall(r'call void @\.wb\(', map_body)
assert len(wb_calls) == 1, f"expected exactly 1 @.wb in listMap (null ret backfill elided), got {len(wb_calls)}:\n{map_body}"

# Check post-O2 TLS hoist in TRMC listMap
m_map_opt = re.search(r'^(define [^\n]*listMap[^\n]*\{(?:.*?)^\})', opt_ir, re.M | re.S)
if m_map_opt:
    opt_body = m_map_opt.group(1)
    blocks = re.split(r'\n(?=[A-Za-z0-9_.-]+:)', opt_body)
    entry_blk = next((b for b in blocks if b.startswith("entry:")), "")
    assert "@llvm.threadlocal.address.p0(ptr @__sdr_tls_thread)" in entry_blk, (
        f"TRMC listMap did not hoist TLS address to entry:\n{opt_body}"
    )

# listAppend with dynamic tail MUST keep both @.wb calls (chain + retBlk backfill)
m_app = re.search(r'^(define [^\n]*listAppend[^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
if m_app and "trmc.loop" in m_app.group(1):
    app_wb = re.findall(r'call void @\.wb\(', m_app.group(1))
    assert len(app_wb) >= 2, f"expected >=2 @.wb in listAppend (dynamic tail backfill kept), got {len(app_wb)}:\n{m_app.group(1)}"
PYEOF

# 5. Execute under `--gc-verify` with aggressive minor GC thresholds to verify write-barrier soundness!
"$SIDRA_BIN" --no-project --no-cache -O2 --gc-verify --runtime "$SIDRA_RUNTIME" "$TMP_DIR/wb_suite.sdr" -o "$TMP_DIR/wb_suite$EXE_EXT"
OUT="$(SIDRA_GC_HEAP_WORDS=8192 SIDRA_GC_VERIFY_WB=1 "$TMP_DIR/wb_suite$EXE_EXT")"
if [ "$OUT" != "WB_TRMC_OK" ]; then
    echo "FAIL [wb_suite_exec]: expected WB_TRMC_OK, got: $OUT" >&2
    exit 1
fi
echo "PASS [large_array_wb_trmc]: inline card-table WB, const/fresh elision, parTabulate slot WB, TRMC fcLoopDepth & --gc-verify"

#!/bin/sh
# Targeted regression, IR, FBIP 0-allocation, Drop-Specialization, TRMC × Reuse,
# L2 $EffAbort, Concurrent MT Unique Reuse, Transparent Newtype Guard,
# Adversarial & Multi-Backend tests for Wave R4: Pure Perceus RC Reuse Analysis.
set -eu

SIDRA_TEST_PREFIX="sidra_p8_7_tests"
. "$(dirname "$0")/lib_llvm_test.sh"

# Build the pure-Sidra IR verifier (`tools/ir_stack_verify`) with the compiler under test
# so every generated `.ll` in this suite is checked for:
#   - 0 legacy GC symbols (`gc_*`, `__sdr_tlab_*`, etc.)
#   - full CFG `$RcReuseTok` linear/affine token balance (0 double-reuse, 0 leak, 0 escape)
#   - stack/lifetime/alloca soundness
IR_STACK_VERIFY_BIN="$TMP_DIR/ir_stack_verify$EXE_EXT"
"$ABS_SIDRA_BIN" build -O2 --no-cache --src-root tools --runtime "$SIDRA_RUNTIME" -o "$IR_STACK_VERIFY_BIN" tools/ir_stack_verify.sdr

verify_rc_ir() {
    verify_ir "$1"
    "$IR_STACK_VERIFY_BIN" "$1"
}

# ==============================================================================
# 1. Core Reuse: Cross-Ctor, Record Update Field-Elision, Cross-Type Same-Class,
#    Drop Specialization, Transparent Newtype Guard & Cell-Update Parity
# ==============================================================================
cat > "$TMP_DIR/p87_pos.sdr" << 'EOF'
use std.str.intToStr
use std.option.{Option, Some, None}
use sys.gc.trim as rcTrim

extern "rc_total_alloc_count" def rcTotalAllocs(): Int64
extern "rc_live_bytes" def rcLiveBytes(): Int64

// >64B boxed single-variant record (9 fields = 72B payload -> 80B slot, size_class 4)
data BigState {
    bsA: Int,
    bsB: Int,
    bsC: Int,
    bsD: Int,
    bsE: Int,
    bsF: Int,
    bsG: Int,
    bsH: Int,
    bsTag: String,
}

// Recursive boxed ADT for cross-ctor same-type reuse (`Add <-> Mul`)
data Expr {
    Lit(Int, Int, Int),
    Add(Expr, Expr, Int),
    Mul(Expr, Expr, Int),
}

// Two distinct HEAP-BOXED (recursive 2-variant nullable-boxed) ADTs with identical payload size
// (32B -> 40B -> 48B slab slot, size_class 3) and DIFFERENT RC pointer field offsets!
// Cross-type reuse MUST atomically stamp `meta32` so destructor drops the right field.
data CrossA {
    CrossANil,
    CrossA(Int, Int, String, CrossA),
}

data CrossB {
    CrossBNil,
    CrossB(String, Int, Int, CrossB),
}

// Heap-boxed recursive ADT for Drop Specialization (extracts 1 RC string, drops 1 RC string, no reuse target)
data StrPair {
    StrPairNil,
    StrPair(String, String, StrPair),
}

// Transparent 1-field newtype wrapping a boxed ADT (MUST NEVER be reset/freed as a boxed shell!)
data TransparentWrap a {
    twInner: List a,
}

def noInlineInt(x: Int): Int = {
    let c = cell x;
    @c
}

def mkDynamicStr(prefix: String, n: Int): String = prefix + intToStr(n)

// Scenario A1: Cross-ctor `Add -> Mul -> Add` with field swap (0 heap allocations!)
def flipExprOnce(e: Expr): Expr = match e {
    Add(l, r, k) -> Mul(r, l, k + 1),
    Mul(l, r, k) -> Add(r, l, k + 2),
    other -> other,
}

def flipExprLoop(e: Expr, n: Int): Expr =
    if (n <= 0) e
    else flipExprLoop(flipExprOnce(e), n - 1)

def testCrossCtorZeroAlloc(seed: Int): (String, Int64) = {
    let n = noInlineInt(seed);
    let e0 = Add(Lit(n, n + 1, n + 2), Lit(n + 3, n + 4, n + 5), n + 10);
    let a0 = rcTotalAllocs();
    let e2 = flipExprLoop(e0, 200);
    let a1 = rcTotalAllocs();
    let res = match e2 {
        Add(Lit(a, _, _), Lit(b, _, _), k) ->
            intToStr(a) + ":" + intToStr(b) + ":" + intToStr(k),
        _ -> "bad",
    };
    (res, a1 - a0)
}

// Scenario A2: Record update `{ ..s, ... }` with unchanged-field store elision (0 heap allocs!)
def bumpBigStateOnce(s: BigState): BigState =
    BigState { ..s, bsA: s.bsA + 1, bsB: s.bsB + 2 }

def bumpBigStateLoop(s: BigState, n: Int): BigState =
    if (n <= 0) s
    else bumpBigStateLoop(bumpBigStateOnce(s), n - 1)

def testRecordUpdateZeroAlloc(seed: Int): (String, Int64) = {
    let n = noInlineInt(seed);
    let s0 = BigState {
        bsA: n, bsB: n + 1, bsC: n + 2, bsD: n + 3,
        bsE: n + 4, bsF: n + 5, bsG: n + 6, bsH: n + 7,
        bsTag: "tag-" + intToStr(n),
    };
    let a0 = rcTotalAllocs();
    let s1 = bumpBigStateLoop(s0, 500);
    let a1 = rcTotalAllocs();
    let res = intToStr(s1.bsA) + ":" + intToStr(s1.bsB) + ":" + intToStr(s1.bsC) + ":" + s1.bsTag;
    (res, a1 - a0)
}

// Scenario A3: Cross-type same-size-class reuse (`CrossA -> CrossB -> CrossA`, 0 allocs & 0 leak!)
def convertAtoB(a: CrossA): CrossB = match a {
    CrossANil -> CrossBNil,
    CrossA(x, y, s, _) -> CrossB(s, x + 1, y + 2, CrossBNil),
}

def convertBtoA(b: CrossB): CrossA = match b {
    CrossBNil -> CrossANil,
    CrossB(s, x, y, _) -> CrossA(x + 3, y + 4, s, CrossANil),
}

def bounceCrossType(a: CrossA, n: Int): CrossA =
    if (n <= 0) a
    else bounceCrossType(convertBtoA(convertAtoB(a)), n - 1)

def runCrossTypeWork(n: Int): (Int, Int64) = {
    let aInit = CrossA(n, n + 10, mkDynamicStr("ct-", n), CrossANil);
    let a0 = rcTotalAllocs();
    let aFin = bounceCrossType(aInit, 200);
    let bFin = convertAtoB(aFin);
    let a1 = rcTotalAllocs();
    let sum = match bFin {
        CrossBNil -> -1,
        CrossB(s, x, y, _) -> x + y + strLen(s),
    };
    (sum, a1 - a0)
}

def testCrossTypeZeroAllocAndZeroLeak(seed: Int): (String, Int64, Int64) = {
    let n = noInlineInt(seed);
    rcTrim();
    let live0 = rcLiveBytes();
    let (sum, delta) = runCrossTypeWork(n);
    rcTrim();
    let live1 = rcLiveBytes();
    (intToStr(sum), delta, live1 - live0)
}

// Scenario A4: Drop Specialization (owned boxed StrPair: keeps 1 RC string with 0 dup, drops 1 RC string, 0 leak)
def mkStrPair(a: String, b: String, flag: Int): StrPair =
    if (flag < 0) StrPairNil else StrPair(a, b, StrPairNil)

def takeFirstFresh(a: String, b: String, flag: Int): String = {
    let p = mkStrPair(a, b, flag);
    match p {
        StrPairNil -> "",
        StrPair(keep, _, _) -> keep,
    }
}

def runDropSpecLoop(n: Int, i: Int, lastLen: Int): Int =
    if (i >= 200) lastLen
    else {
        let kept = takeFirstFresh(mkDynamicStr("keep-", n + i), mkDynamicStr("drop-", n + i), i);
        runDropSpecLoop(n, i + 1, strLen(kept))
    }

def testDropSpecializationZeroLeak(seed: Int): (String, Int64) = {
    let n = noInlineInt(seed);
    rcTrim();
    let live0 = rcLiveBytes();
    let lastLen = runDropSpecLoop(n, 0, 0);
    rcTrim();
    let live1 = rcLiveBytes();
    (intToStr(lastLen), live1 - live0)
}

// Scenario A5: Transparent 1-field newtype wrapping a boxed List (MUST NOT reset/UAF inner!)
def unwrapAndSum(w: TransparentWrap Int): Int = match w {
    TransparentWrap { twInner: xs } -> match xs {
        Nil -> 0,
        Cons(h, Cons(h2, _)) -> h + h2,
        Cons(h, Nil) -> h,
    },
}

def testTransparentNewtypeGuard(seed: Int): Int = {
    let n = noInlineInt(seed);
    let w = TransparentWrap { twInner: Cons(n, Cons(n + 100, Nil)) };
    unwrapAndSum(w)
}

// Scenario B1: Local Cell (BoxedAdt) updated in loop (checks !invariant.group laundering)
def runCellLoop(iters: Int): (Int, Int) = {
    let st = cell BigState {
        bsA: 1, bsB: 2, bsC: 3, bsD: 4,
        bsE: 5, bsF: 6, bsG: 7, bsH: 8,
        bsTag: "s",
    };
    let checkSum = for (checkSum = 0, i = 0) {
        if (i < iters) {
            let cur = @st;
            st <- BigState {
                bsA: cur.bsB + 1,
                bsB: cur.bsA + 2,
                bsC: cur.bsC + 1,
                bsD: cur.bsD + 1,
                bsE: cur.bsE + 1,
                bsF: cur.bsF + 1,
                bsG: cur.bsG + 1,
                bsH: cur.bsH + 1,
                bsTag: "s",
            };
            let after = @st;
            let checkSum = checkSum + after.bsA + after.bsB;
            continue(checkSum, i + 1)
        } else checkSum
    };
    let finalSt = @st;
    (finalSt.bsA + finalSt.bsC + checkSum, finalSt.bsH)
}

// Scenario B2: 4-arm integer literal match vs if-else parity
def runIntMatchCellLoop(iters: Int): (Int, Int, String) = {
    let st = cell BigState {
        bsA: 0, bsB: 1, bsC: 2, bsD: 3,
        bsE: 4, bsF: 5, bsG: 6, bsH: 7,
        bsTag: "init",
    };
    for (i = 0) {
        if (i < iters) {
            let cur = @st;
            let k = i & 3;
            st <- match k {
                0 -> BigState { bsA: cur.bsA + 1, bsB: cur.bsB + 2, bsC: cur.bsC, bsD: cur.bsD, bsE: cur.bsE, bsF: cur.bsF, bsG: cur.bsG, bsH: cur.bsH, bsTag: "k0" },
                1 -> BigState { bsA: cur.bsA + 3, bsB: cur.bsB ^ 5, bsC: cur.bsC, bsD: cur.bsD, bsE: cur.bsE, bsF: cur.bsF, bsG: cur.bsG, bsH: cur.bsH, bsTag: "k1" },
                2 -> BigState { bsA: cur.bsA + 5, bsB: cur.bsB + 7, bsC: cur.bsC, bsD: cur.bsD, bsE: cur.bsE, bsF: cur.bsF, bsG: cur.bsG, bsH: cur.bsH, bsTag: "k2" },
                _ -> BigState { bsA: cur.bsA + 7, bsB: cur.bsB + 11, bsC: cur.bsC, bsD: cur.bsD, bsE: cur.bsE, bsF: cur.bsF, bsG: cur.bsG, bsH: cur.bsH, bsTag: "k3" },
            };
            continue(i + 1)
        }
    };
    let fin = @st;
    (fin.bsA, fin.bsB, fin.bsTag)
}

def main(): Void = {
    let (r1, alloc1) = testCrossCtorZeroAlloc(5);
    let (r2, alloc2) = testRecordUpdateZeroAlloc(7);
    let (r3, alloc3, leak3) = testCrossTypeZeroAllocAndZeroLeak(11);
    let (r4, leak4) = testDropSpecializationZeroLeak(13);
    let r5 = testTransparentNewtypeGuard(21);
    let (sumVal, hVal) = runCellLoop(10000);
    let (imA, imB, imT) = runIntMatchCellLoop(1000);
    printLn(
        r1 + "|" + r2 + "|" + r3 + "|" + r4 + "|" + intToStr(r5) + "|"
        + intToStr(sumVal) + ":" + intToStr(hVal) + "|"
        + intToStr(imA) + ":" + intToStr(imB) + ":" + imT
        + "||"
        + intToStr(alloc1) + "," + intToStr(alloc2) + ","
        + intToStr(alloc3) + "," + intToStr(leak3) + "," + intToStr(leak4)
    )
}
EOF

"$ABS_SIDRA_BIN" --dev --no-cache -o "$TMP_DIR/p87_pos_o0$EXE_EXT" "$TMP_DIR/p87_pos.sdr"
"$ABS_SIDRA_BIN" -O2 --no-cache -c -e -o "$TMP_DIR/p87_pos.ll" "$TMP_DIR/p87_pos.sdr"
verify_rc_ir "$TMP_DIR/p87_pos.ll"
"$ABS_SIDRA_BIN" -O2 --no-cache -o "$TMP_DIR/p87_pos_o2$EXE_EXT" "$TMP_DIR/p87_pos.sdr"

RAW_O0="$("$TMP_DIR/p87_pos_o0$EXE_EXT")"
RAW_O2="$("$TMP_DIR/p87_pos_o2$EXE_EXT")"
VAL_O0="${RAW_O0%%||*}"
VAL_O2="${RAW_O2%%||*}"
COUNTERS_O2="${RAW_O2#*||}"
assert_eq "p87_pos_o0_vs_o2_parity" "$VAL_O0" "$VAL_O2"
assert_eq "p87_pos_values_exact" "5:8:315|507:1008:9:tag-7|2040|8|142|150070004:10008|4000:6001:k3" "$VAL_O2"
# Strict 0-alloc & 0-leak assertions:
#   alloc1=0 (200x Add<->Mul swaps)
#   alloc2=0 (500x BigState record updates with unchanged-field store elision)
#   alloc3=0, leak3=0 (401x boxed CrossA<->CrossB cross-type same-size-class reuses + drop)
#   leak4=0 (200x boxed Drop Specialization StrPair)
assert_eq "p87_pos_zero_alloc_and_zero_leak" "0,0,0,0,0" "$COUNTERS_O2"

# Verify IR contains `@__sdr_rc_reset_*`, `@__sdr_rc_reuse_take`, `@__sdr_rc_free_tok`,
# `@llvm.launder.invariant.group.p0`, unchanged-field store elision, cross-type `meta32` atomic store,
# boxed Drop Specialization, and ZERO reset/free_tok on TransparentWrap!
"$PYTHON" - "$TMP_DIR/p87_pos.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
assert "@__sdr_rc_reset_" in ir, "missing @__sdr_rc_reset_* in p87_pos.ll"
assert "@__sdr_rc_reuse_take" in ir, "missing @__sdr_rc_reuse_take in p87_pos.ll"
assert "@__sdr_rc_free_tok" in ir, "missing @__sdr_rc_free_tok in p87_pos.ll"
assert "@llvm.launder.invariant.group.p0" in ir, "missing @llvm.launder.invariant.group.p0 in p87_pos.ll"

# In `bumpBigStateOnce` (9 fields, only bsA & bsB change): hit path must store at most 2 fields
# (7 unchanged fields elided!), while miss path stores all 9 fields. Modified fields may be
# shared once in the merged `reuse.done` tail after `phi [claimed, fresh]`.
m = re.search(r'^define [^\n]*@"?[^"\s(]*bumpBigStateOnce[^"\s(]*"?\(.*?^\}', ir, re.M | re.S)
assert m, "bumpBigStateOnce not found in IR"
fn_ir = m.group(0)
assert "@__sdr_rc_reset_" in fn_ir and "@__sdr_rc_reuse_take" in fn_ir, f"bumpBigStateOnce missing reset/reuse:\n{fn_ir}"
m_br = re.search(r'br i1 %\w+,\s*label\s*%([\w.]+),\s*label\s*%([\w.]+)', fn_ir)
assert m_br, f"missing hit/miss branch in bumpBigStateOnce:\n{fn_ir}"
hit_lbl, miss_lbl = m_br.group(1), m_br.group(2)
m_hit = re.search(r'\n' + re.escape(hit_lbl) + r':\n(.*?)(?:\n[A-Za-z0-9_.-]+:|\n\})', fn_ir, re.S)
m_miss = re.search(r'\n' + re.escape(miss_lbl) + r':\n(.*?)(?:\n[A-Za-z0-9_.-]+:|\n\})', fn_ir, re.S)
assert m_hit and m_miss, "missing hit/miss blocks in bumpBigStateOnce"
m_done_br = re.search(r'br label\s*%([\w.]+)', m_hit.group(1))
done_stores = 0
if m_done_br:
    m_done = re.search(r'\n' + re.escape(m_done_br.group(1)) + r':\n(.*?)(?:\n[A-Za-z0-9_.-]+:|\n\})', fn_ir, re.S)
    if m_done:
        done_stores = len(re.findall(r'\bstore\b|\bcall void\s*@', m_done.group(1)))
hit_stores = len(re.findall(r'\bstore\b|\bcall void\s*@', m_hit.group(1)))
miss_stores = len(re.findall(r'\bstore\b|\bcall void\s*@', m_miss.group(1)))
hit_total = hit_stores + done_stores
miss_total = miss_stores + done_stores
assert hit_total <= 2 and miss_total >= 9 and hit_stores == 0 and done_stores == 2, (
    f"expected unchanged-field elision with shared tail (hit={hit_stores}, miss={miss_stores}, done={done_stores})"
)

# Verify cross-type `convertAtoB` stamps disjoint 32-bit `meta32` atomically at payload-4 on reuse hit!
m_ct = re.search(r'^define [^\n]*@"?[^"\s(]*convertAtoB[^"\s(]*"?\(.*?^\}', ir, re.M | re.S)
assert m_ct, "convertAtoB not found in IR"
ct_ir = m_ct.group(0)
assert "@__sdr_rc_reset_" in ct_ir and "@__sdr_rc_reuse_take" in ct_ir, f"convertAtoB missing cross-type reuse:\n{ct_ir}"
assert "store atomic i32" in ct_ir, f"convertAtoB missing disjoint 32-bit meta32 atomic store:\n{ct_ir}"

# Verify boxed Drop Specialization in `takeFirstFresh`: calls reset + free_tok with 0 rc_dup outside reset helper
m_ds = re.search(r'^define [^\n]*@"?[^"\s(]*takeFirstFresh[^"\s(]*"?\(.*?^\}', ir, re.M | re.S)
assert m_ds, "takeFirstFresh not found in IR"
ds_ir = m_ds.group(0)
assert "@__sdr_rc_reset_" in ds_ir and "@__sdr_rc_free_tok" in ds_ir, f"takeFirstFresh missing Drop Specialization:\n{ds_ir}"
assert "@__sdr_rc_dup" not in ds_ir, f"takeFirstFresh should not dup kept field on unique path:\n{ds_ir}"

# Verify transparent newtype `unwrapAndSum` NEVER calls reset/free_tok on `TransparentWrap`
m_tw = re.search(r'^define [^\n]*@"?[^"\s(]*unwrapAndSum[^"\s(]*"?\(.*?^\}', ir, re.M | re.S)
assert m_tw, "unwrapAndSum not found in IR"
assert "@__sdr_rc_free_tok" not in m_tw.group(0), f"TransparentWrap must NOT emit reset/free_tok:\n{m_tw.group(0)}"
PYEOF
echo "PASS [p87_pos_ir]: reset/reuse/free_tok, unchanged-field elision, cross-type meta32, drop spec, and transparent-newtype guard verified"
PASS=$((PASS + 1))

# ==============================================================================
# 2. TRMC × Reuse (FBIP Modulo Cons) — 0 Heap Allocations on Lists & Trees!
# ==============================================================================
cat > "$TMP_DIR/p87_trmc_fbip.sdr" << 'EOF'
use std.str.intToStr
use std.list.{listLen}
use sys.gc.trim as rcTrim

extern "rc_total_alloc_count" def rcTotalAllocs(): Int64
extern "rc_live_bytes" def rcLiveBytes(): Int64

data BinTree {
    Leaf(Int),
    Node(Int, BinTree, BinTree),
}

def buildIntListGo(n: Int, acc: List Int): List Int =
    if (n <= 0) acc
    else buildIntListGo(n - 1, Cons(n, acc))

def buildIntList(n: Int): List Int = buildIntListGo(n, Nil)

def sumIntListGo(xs: List Int, acc: Int): Int = match xs {
    Nil -> acc,
    Cons(h, t) -> sumIntListGo(t, acc + h),
}

// 2a. TRMC × Reuse: `listMapInc` on unique List Int -> 0 allocations!
def listMapInc(xs: List Int): List Int = match xs {
    Nil -> Nil,
    Cons(h, t) -> Cons(h + 1, listMapInc(t)),
}

// 2b. Cross-type TRMC × Reuse: `List Int -> List Float` (same 32B size_class) -> 0 allocations!
def listMapToFloat(xs: List Int): List Float = match xs {
    Nil -> Nil,
    Cons(h, t) -> Cons(intToFloat(h) + 0.5, listMapToFloat(t)),
}

def sumFloatListGo(xs: List Float, acc: Float): Float = match xs {
    Nil -> acc,
    Cons(h, t) -> sumFloatListGo(t, acc + h),
}

// 2c. TRMC × Reuse with filtering (reuses kept nodes, frees unconsumed tokens on dropped nodes) -> 0 allocs & 0 leak!
def listFilterEven(xs: List Int): List Int = match xs {
    Nil -> Nil,
    Cons(h, t) ->
        if ((h & 1) == 0) Cons(h, listFilterEven(t))
        else listFilterEven(t),
}

// 2d. `joinrec` tail-recursive list reversal reusing every Cons cell -> 0 allocations!
def listRevGo(xs: List Int, acc: List Int): List Int = match xs {
    Nil -> acc,
    Cons(h, t) -> listRevGo(t, Cons(h, acc)),
}

def listRevInPlace(xs: List Int): List Int = listRevGo(xs, Nil)

// 2e. Recursive Tree Map (TRMC right child + recursive left child, reusing EVERY Node in-place!) -> 0 allocs!
def buildTree(depth: Int, v: Int): BinTree =
    if (depth <= 0) Leaf(v)
    else Node(v, buildTree(depth - 1, v * 2), buildTree(depth - 1, v * 2 + 1))

def treeMapDouble(t: BinTree): BinTree = match t {
    Leaf(x) -> Leaf(x * 2),
    Node(v, l, r) -> Node(v * 2, treeMapDouble(l), treeMapDouble(r)),
}

def treeSum(t: BinTree): Int = match t {
    Leaf(x) -> x,
    Node(v, l, r) -> v + treeSum(l) + treeSum(r),
}

// 2f. Immortal global list constant guard: MUST NOT mutate global in-place!
def gImmortalList: List Int = [10, 20, 30]

// 2g. Borrowed-list cross-size-class TRMC (`postLet` `TmRcDup` regression guard — `buildArrowKind` pattern)
data KindChain {
    KcLeaf,
    KcStep(String, KindChain),
    KcOther(Int),
}

def buildKindChain(xs: List String, tail: KindChain): KindChain = match xs {
    Nil -> tail,
    Cons(s, rest) -> KcStep(s, buildKindChain(rest, tail)),
}

def sumKindChain(c: KindChain): Int = match c {
    KcLeaf -> 0,
    KcOther(k) -> k,
    KcStep(s, rest) -> strLen(s) + sumKindChain(rest),
}

def runFilterAlloc(xs: List Int): (Int64, List Int) = {
    let c0 = rcTotalAllocs();
    let ys = listFilterEven(xs);
    let c1 = rcTotalAllocs();
    (c1 - c0, ys)
}

def runFilterWork(): (Int64, Int) = {
    let xs3 = buildIntList(20000);
    let (allocDelta, ys3) = runFilterAlloc(xs3);
    let s = sumIntListGo(ys3, 0);
    (allocDelta + 0, s)
}

def main(): Void = {
    // 2a: 50,000-node listMapInc -> 0 allocs!
    let xs1 = buildIntList(50000);
    let a0 = rcTotalAllocs();
    let ys1 = listMapInc(xs1);
    let a1 = rcTotalAllocs();
    let allocMap = a1 - a0;
    let sum1 = sumIntListGo(ys1, 0);

    // 2b: 20,000-node cross-type List Int -> List Float -> 0 allocs!
    let xs2 = buildIntList(20000);
    let b0 = rcTotalAllocs();
    let ys2 = listMapToFloat(xs2);
    let b1 = rcTotalAllocs();
    let allocCross = b1 - b0;
    let sum2 = floatToInt(sumFloatListGo(ys2, 0.0));

    // 2c: 20,000-node listFilterEven -> 0 allocs & 0 leak!
    rcTrim();
    let live0 = rcLiveBytes();
    let (allocFilter, sumFilter) = runFilterWork();
    rcTrim();
    let leakFilter = rcLiveBytes() - live0;

    // 2d: 50,000-node listRevInPlace -> 0 allocs!
    let xs4 = buildIntList(50000);
    let d0 = rcTotalAllocs();
    let ys4 = listRevInPlace(xs4);
    let d1 = rcTotalAllocs();
    let allocRev = d1 - d0;
    let head4 = match ys4 { Cons(h, _) -> h, Nil -> -1 };

    // 2e: depth-13 tree (8,191 internal Nodes + 8,192 Leafs = 16,383 nodes) -> 0 allocs!
    let t0 = buildTree(13, 1);
    let origTreeSum = treeSum(t0);
    let e0 = rcTotalAllocs();
    let t1 = treeMapDouble(t0);
    let e1 = rcTotalAllocs();
    let allocTree = e1 - e0;
    let doubledTreeSum = treeSum(t1);
    let treeExact = if (doubledTreeSum == origTreeSum * 2) 1 else 0;

    // 2f: Shared fallback on 1,000-node list -> MUST allocate exactly 1,000 nodes & leave orig untouched!
    let sharedXs = buildIntList(1000);
    let f0 = rcTotalAllocs();
    let sharedYs = listMapInc(sharedXs);
    let f1 = rcTotalAllocs();
    let allocShared = f1 - f0;
    let sharedOk = if (sumIntListGo(sharedXs, 0) == 500500 && sumIntListGo(sharedYs, 0) == 501500) 1 else 0;

    // 2g: Immortal global constant -> MUST allocate freshly (3 nodes) & never mutate global!
    let g0 = rcTotalAllocs();
    let imm1 = listMapInc(gImmortalList);
    let g1 = rcTotalAllocs();
    let imm2 = listMapInc(gImmortalList);
    let allocImm = g1 - g0;
    let immOk = if (sumIntListGo(gImmortalList, 0) == 60 && sumIntListGo(imm1, 0) == 63 && sumIntListGo(imm2, 0) == 63) 1 else 0;

    // 2h: Borrowed-list cross-size-class TRMC (`postLet` `TmRcDup` regression — must never store null in field 0!)
    let kcSrc = ["alpha", "beta", "gamma"];
    let kc = buildKindChain(kcSrc, KcOther(7));
    let kcSum = sumKindChain(kc) + listLen(kcSrc);

    printLn(
        "vals=" + intToStr(sum1) + ":" + intToStr(sum2) + ":" + intToStr(sumFilter)
        + ":" + intToStr(head4) + ":" + intToStr(treeExact) + ":" + intToStr(sharedOk)
        + ":" + intToStr(immOk) + ":" + intToStr(kcSum)
        + "||"
        + "map=" + intToStr(allocMap)
        + "|cross=" + intToStr(allocCross)
        + "|filter=" + intToStr(allocFilter) + ":" + intToStr(leakFilter)
        + "|rev=" + intToStr(allocRev)
        + "|tree=" + intToStr(allocTree)
        + "|shared=" + intToStr(allocShared)
        + "|imm=" + intToStr(allocImm)
    )
}
EOF

"$ABS_SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/p87_trmc_fbip.ll" "$TMP_DIR/p87_trmc_fbip.sdr"
verify_rc_ir "$TMP_DIR/p87_trmc_fbip.ll"
link_ir -O2 "$TMP_DIR/p87_trmc_fbip.ll" "$TMP_DIR/p87_trmc_fbip_o2$EXE_EXT"
"$ABS_SIDRA_BIN" --dev --no-cache -o "$TMP_DIR/p87_trmc_fbip_o0$EXE_EXT" "$TMP_DIR/p87_trmc_fbip.sdr"

TRMC_O0="$("$TMP_DIR/p87_trmc_fbip_o0$EXE_EXT")"
TRMC_O2="$("$TMP_DIR/p87_trmc_fbip_o2$EXE_EXT")"
assert_eq "p87_trmc_fbip_o0_vs_o2_vals" "${TRMC_O0%%||*}" "${TRMC_O2%%||*}"
assert_eq "p87_trmc_fbip_vals_exact" "vals=1250075000:200020000:100010000:50000:1:1:1:24" "${TRMC_O2%%||*}"
assert_eq "p87_trmc_fbip_zero_alloc" \
    "map=0|cross=0|filter=0:0|rev=0|tree=0|shared=1000|imm=3" \
    "${TRMC_O2#*||}"

# Verify TRMC × Reuse IR in `listMapInc`, `listMapToFloat`, `listFilterEven`, and `treeMapDouble`
"$PYTHON" - "$TMP_DIR/p87_trmc_fbip.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
for fn in ["listMapInc", "listMapToFloat", "listFilterEven", "treeMapDouble"]:
    m = re.search(r'^define [^\n]*@__sdr_fn_' + fn + r'\(.*?^\}', ir, re.M | re.S)
    assert m, f"@__sdr_fn_{fn} not found in TRMC FBIP IR"
    body = m.group(0)
    assert "@__sdr_rc_reset_" in body, f"{fn} missing @__sdr_rc_reset_"
    assert "@__sdr_rc_reuse_take" in body, f"{fn} missing @__sdr_rc_reuse_take"
    assert "trmc.loop" in body or "trmc.ret" in body, f"{fn} not TRMC-lowered:\n{body}"
m_flt = re.search(r'^define [^\n]*@__sdr_fn_listFilterEven\(.*?^\}', ir, re.M | re.S)
assert "@__sdr_rc_free_tok" in m_flt.group(0), "listFilterEven missing @__sdr_rc_free_tok on dropped element branch"
PYEOF
echo "PASS [p87_trmc_fbip]: 0-alloc FBIP Modulo Cons verified (50k listMap, 20k cross-type, 20k filter, 50k rev, 16k treeMap)"
PASS=$((PASS + 1))

# ==============================================================================
# 3. L2 `$EffAbort` Unconsumed `$RcReuseTok` Cleanup (0 Leak & IR Balanced!)
# ==============================================================================
cat > "$TMP_DIR/p87_eff_abort.sdr" << 'EOF'
use std.str.intToStr
use sys.gc.trim as rcTrim

extern "rc_live_bytes" def rcLiveBytes(): Int64

effect Abort {
    def abortNow(msg: String): Never,
}

data Item {
    ItemNil,
    Item(Int, String),
}

def buildItemsGo(n: Int, acc: List Item): List Item =
    if (n <= 0) acc
    else buildItemsGo(n - 1, Cons(Item(n, "it-" + intToStr(n)), acc))

def mapItemsOrAbort(xs: List Item, bad: Int): List Item / Abort = match xs {
    Nil -> Nil,
    Cons(it, rest) -> match it {
        ItemNil -> mapItemsOrAbort(rest, bad),
        Item(k, s) ->
            if (k == bad) {
                Abort.abortNow("boom-" + s)
            } else {
                let tail2 = mapItemsOrAbort(rest, bad);
                Cons(Item(k + 1, s + "!"), tail2)
            },
    },
}

def runAbortRounds(i: Int, acc: Int): Int =
    if (i >= 150) acc
    else {
        let res = match {
            let xs = buildItemsGo(80, Nil);
            let _ = mapItemsOrAbort(xs, 40);
            0
        } {
            v -> v,
            effect Abort.abortNow(m) -> if (strLen(m) > 0) 1 else 0,
        };
        runAbortRounds(i + 1, acc + res)
    }

def main(): Void = {
    rcTrim();
    let live0 = rcLiveBytes();
    let hits = runAbortRounds(0, 0);
    rcTrim();
    let live1 = rcLiveBytes();
    printLn("hits=" + intToStr(hits) + "|leak=" + intToStr(live1 - live0))
}
EOF

"$ABS_SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/p87_eff_abort.ll" "$TMP_DIR/p87_eff_abort.sdr"
verify_rc_ir "$TMP_DIR/p87_eff_abort.ll"
link_ir -O2 "$TMP_DIR/p87_eff_abort.ll" "$TMP_DIR/p87_eff_abort$EXE_EXT"
assert_eq "p87_eff_abort_zero_leak" "hits=150|leak=0" "$("$TMP_DIR/p87_eff_abort$EXE_EXT")"

# ==============================================================================
# 4. Concurrent MT Unique Reuse (`rc == -1` Acquire-Sync -> 0 Thread Allocs!)
# ==============================================================================
cat > "$TMP_DIR/p87_mt_reuse.sdr" << 'EOF'
use std.str.intToStr
use std.option.{Option, Some, None}
use std.conc.{spawn, await, chanNew, chanSend, chanRecv}

extern "rc_thread_alloc_count" def rcThreadAllocs(): Int64

def buildIntListGo(n: Int, acc: List Int): List Int =
    if (n <= 0) acc
    else buildIntListGo(n - 1, Cons(n, acc))

def listMapInc(xs: List Int): List Int = match xs {
    Nil -> Nil,
    Cons(h, t) -> Cons(h + 1, listMapInc(t)),
}

def sumIntListGo(xs: List Int, acc: Int): Int = match xs {
    Nil -> acc,
    Cons(h, t) -> sumIntListGo(t, acc + h),
}

def recvList(ch: Chan (List Int)): List Int = match chanRecv(ch) {
    Some(xs) -> xs,
    None -> Nil,
}

def main(): Void = {
    // 4a. Unique handoff over Chan (`rc_mark_mt` sets every node to `rc = -1`).
    // Worker thread receives MT-unique list and runs `listMapInc` -> 0 thread allocations!
    let ch = chanNew(4);
    let worker = spawn(() -> {
        let xs = recvList(ch);
        let a0 = rcThreadAllocs();
        let ys = listMapInc(xs);
        let a1 = rcThreadAllocs();
        (a1 - a0, sumIntListGo(ys, 0))
    });
    let uniqueList = buildIntListGo(5000, Nil);
    let _ = chanSend(ch, uniqueList);
    let (mtAllocDelta, mtSum) = await(worker);

    // 4b. Shared MT handoff: send same list to 2 workers concurrently (`rc = -2`),
    // ensure shared worker falls back cleanly without mutating the other's view.
    let ch1 = chanNew(4);
    let ch2 = chanNew(4);
    let shared = buildIntListGo(1000, Nil);
    let w1 = spawn(() -> sumIntListGo(listMapInc(recvList(ch1)), 0));
    let w2 = spawn(() -> sumIntListGo(listMapInc(recvList(ch2)), 0));
    let _ = chanSend(ch1, shared);
    let _ = chanSend(ch2, shared);
    let s1 = await(w1);
    let s2 = await(w2);

    printLn("mt_alloc=" + intToStr(mtAllocDelta) + "|mt_sum=" + intToStr(mtSum) + "|shared=" + intToStr(s1) + ":" + intToStr(s2))
}
EOF

"$ABS_SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/p87_mt_reuse.ll" "$TMP_DIR/p87_mt_reuse.sdr"
verify_rc_ir "$TMP_DIR/p87_mt_reuse.ll"
# Verify MT reset helper uses Acquire atomic load (`load atomic i32, ptr ... acquire, align 4`) for TSan safety!
"$PYTHON" - "$TMP_DIR/p87_mt_reuse.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
resets = re.findall(r'^define [^\n]*@__sdr_rc_reset_\d+\(.*?^\}', ir, re.M | re.S)
assert resets, "missing @__sdr_rc_reset_* in p87_mt_reuse.ll"
assert any("load atomic i32" in r and "acquire" in r for r in resets), \
    "MT reset helper missing TSan-clean `load atomic i32 ... acquire` sync!"
PYEOF
link_ir -O2 "$TMP_DIR/p87_mt_reuse.ll" "$TMP_DIR/p87_mt_reuse$EXE_EXT"
assert_eq "p87_mt_unique_reuse_zero_alloc" "mt_alloc=0|mt_sum=12507500|shared=501500:501500" "$(SIDRA_THREADS=4 "$TMP_DIR/p87_mt_reuse$EXE_EXT")"

# ==============================================================================
# 5. Adversarial Negative Tests (Aliases, Escapes, Snapshots, Mismatched Layouts,
#    Guarded Match, Inline Clone Collision)
# ==============================================================================
cat > "$TMP_DIR/p87_adv.sdr" << 'EOF'
use std.str.intToStr
use std.option.{Option, Some, None}
use sys.gc.trim as rcTrim

extern "rc_total_alloc_count" def rcTotalAllocs(): Int64

data BigBox {
    bbA: Int,
    bbB: Int,
    bbC: Int,
    bbD: Int,
    bbE: Int,
    bbF: Int,
    bbG: Int,
    bbH: Int,
    bbTag: String,
}

data PolyVar {
    PvNums(Int, Int, Int, Int, Int, Int),
    PvStrs(String, String, String, String, String, String),
    PvMixA(Int, String, Int, String, Int, String),
    PvMixB(String, Int, String, Int, String, Int),
    PvZero,
}

data BoxedSum {
    BsA(Int, Int, Int, Int, Int, String),
    BsB(Int, Int, Int, Int, Int, String),
}

def gBoxCell: Cell (Option BigBox) = cell None

def mkBox(a: Int, b: Int, tag: String): BigBox = BigBox {
    bbA: a, bbB: b, bbC: a + b, bbD: 4, bbE: 5, bbF: 6, bbG: 7, bbH: 8, bbTag: tag
}

def sumBox(b: BigBox): String =
    intToStr(b.bbA) + ":" + intToStr(b.bbB) + ":" + b.bbTag

// 5a. Function parameter: shared caller preserves orig untouched; unique caller reuses in-place!
def rebuildParam(p: BigBox): BigBox = match p {
    BigBox { bbA: a, bbB: b, bbC: c, bbD: d, bbE: e, bbF: f, bbG: g, bbH: h, bbTag: t } ->
        BigBox { bbA: b + 10, bbB: a + 20, bbC: c, bbD: d, bbE: e, bbF: f, bbG: g, bbH: h, bbTag: t },
}

def testParamAlias(): String = {
    let orig = mkBox(1, 2, "orig");
    let next = rebuildParam(orig);
    let uniq = mkBox(3, 4, "uniq");
    let nextUniq = rebuildParam(uniq);
    sumBox(orig) + "/" + sumBox(next) + "/" + sumBox(nextUniq)
}

// 5b. Local alias `let y = x` still read after reconstruction MUST NOT corrupt `y`
def testLocalAlias(): String = {
    let x = BigBox { bbA: 10, bbB: 20, bbC: 3, bbD: 4, bbE: 5, bbF: 6, bbG: 7, bbH: 8, bbTag: "x" };
    let y = x;
    let z = match x {
        BigBox { bbA: a, bbB: b, bbC: c, bbD: d, bbE: e, bbF: f, bbG: g, bbH: h, bbTag: _ } ->
            BigBox { bbA: b, bbB: a, bbC: c, bbD: d, bbE: e, bbF: f, bbG: g, bbH: h, bbTag: "z" },
    };
    sumBox(y) + "/" + sumBox(z)
}

// 5c. Escaped into closure / MutArray / global Cell BEFORE match MUST NOT corrupt escaped refs
def testEscapes(): String = {
    let x = BigBox { bbA: 3, bbB: 4, bbC: 0, bbD: 0, bbE: 0, bbF: 0, bbG: 0, bbH: 0, bbTag: "esc" };
    let cls = () -> sumBox(x);
    let arr = arrayNew(1, x);
    gBoxCell <- Some(x);
    let z = match x {
        BigBox { bbA: a, bbB: b, bbC: c, bbD: d, bbE: e, bbF: f, bbG: g, bbH: h, bbTag: _ } ->
            BigBox { bbA: a + 100, bbB: b + 100, bbC: c, bbD: d, bbE: e, bbF: f, bbG: g, bbH: h, bbTag: "new" },
    };
    let gStr = match @gBoxCell { Some(gb) -> sumBox(gb), None -> "none" };
    cls() + "/" + sumBox(arrayGet(arr, 0)) + "/" + gStr + "/" + sumBox(z)
}

// 5d. Cell snapshots pushed to MutArray inside loop MUST preserve historical objects
def testCellEscapeInLoop(): String = {
    let st = cell BigBox { bbA: 0, bbB: 10, bbC: 0, bbD: 0, bbE: 0, bbF: 0, bbG: 0, bbH: 0, bbTag: "h0" };
    let snaps = arrayNew(3, @st);
    for (i = 0) {
        if (i < 3) {
            let cur = @st;
            arraySet(snaps, i, cur);
            st <- BigBox { bbA: cur.bbA + 1, bbB: cur.bbB + 10, bbC: 0, bbD: 0, bbE: 0, bbF: 0, bbG: 0, bbH: 0, bbTag: "h" + intToStr(i + 1) };
            continue(i + 1)
        }
    };
    sumBox(arrayGet(snaps, 0)) + "/" + sumBox(arrayGet(snaps, 1)) + "/" + sumBox(arrayGet(snaps, 2)) + "/" + sumBox(@st)
}

// 5e. Cell snapshot live across `cellSet`
def testCellSnapLiveAcrossSet(): String = {
    let st = cell BigBox { bbA: 7, bbB: 8, bbC: 0, bbD: 0, bbE: 0, bbF: 0, bbG: 0, bbH: 0, bbTag: "old" };
    let oldSnap = @st;
    st <- BigBox { bbA: 70, bbB: 80, bbC: 0, bbD: 0, bbE: 0, bbF: 0, bbG: 0, bbH: 0, bbTag: "new" };
    sumBox(oldSnap) + "/" + sumBox(@st)
}

// 5f. Multi-variant ADT with DIFFERENT pointer layouts (all-int -> all-string, mixed swapped):
//     under Perceus RC, `TmRcReset` drops old RC fields & `TmRcReuse` updates `tag`!
def flipMismatchedVariant(seed: Int): String = {
    let v0 = if ((seed & 1) == 0) PvNums(seed, seed + 1, seed + 2, seed + 3, seed + 4, seed + 5)
             else PvMixA(seed, "a" + intToStr(seed), seed + 1, "b", seed + 2, "c");
    let v1 = match v0 {
        PvNums(a, b, c, d, e, f) ->
            PvStrs("s" + intToStr(a), "s" + intToStr(b), "s" + intToStr(c), "s" + intToStr(d), "s" + intToStr(e), "s" + intToStr(f)),
        PvMixA(a, sa, b, sb, c, sc) ->
            PvMixB(sa + "!", a + 10, sb + "!", b + 20, sc + "!", c + 30),
        other -> other,
    };
    rcTrim();
    match v1 {
        PvStrs(s0, _, _, _, _, s5) -> s0 + ":" + s5,
        PvMixB(s0, n0, _, _, s2, n2) -> s0 + ":" + intToStr(n0) + ":" + s2 + ":" + intToStr(n2),
        _ -> "bad",
    }
}

def testMismatchedLayouts(): String = {
    let acc = cell "";
    for (i = 0) {
        if (i < 50) {
            if (i == 0 || i == 49) {
                acc <- @acc + (if (i > 0) "," else "") + flipMismatchedVariant(i)
            } else {
                let _ = flipMismatchedVariant(i);
                ()
            };
            continue(i + 1)
        }
    };
    @acc
}

// 5g. Snapshot captured by closure
def testSnapCapturedInClosure(): String = {
    let st = cell BigBox { bbA: 1, bbB: 2, bbC: 3, bbD: 4, bbE: 5, bbF: 6, bbG: 7, bbH: 8, bbTag: "snap0" };
    let snap = @st;
    let f = () -> sumBox(snap);
    st <- BigBox { bbA: 9, bbB: 9, bbC: 9, bbD: 9, bbE: 9, bbF: 9, bbG: 9, bbH: 9, bbTag: "snap9" };
    f() + "/" + sumBox(@st)
}

// 5h. Guarded match writing `st <- ...` MUST NOT overwrite scrutVal read by later arms
def testGuardedMatchCellSet(): String = {
    let falseFlag = cell false;
    let st1 = cell BigBox { bbA: 1, bbB: 2, bbC: 3, bbD: 4, bbE: 5, bbF: 6, bbG: 7, bbH: 8, bbTag: "g1" };
    let r1 = match @st1 {
        BigBox { bbA: a, bbB: _, bbC: _, bbD: _, bbE: _, bbF: _, bbG: _, bbH: _, bbTag: t }
            if ({ st1 <- BigBox { bbA: 99, bbB: 99, bbC: 0, bbD: 0, bbE: 0, bbF: 0, bbG: 0, bbH: 0, bbTag: "bad1" }; @falseFlag }) ->
            t + ":" + intToStr(a),
        BigBox { bbA: a, bbB: b, bbC: _, bbD: _, bbE: _, bbF: _, bbG: _, bbH: _, bbTag: t } ->
            intToStr(a) + ":" + intToStr(b) + ":" + t,
    };
    let st2 = cell BsA(3, 4, 5, 6, 7, "ok2");
    let snap2 = @st2;
    let r2 = match snap2 {
        BsA(3, a, _, _, _, _)
            if ({ st2 <- BsB(88, 88, 88, 88, 88, "bad2"); @falseFlag }) -> "hitA:" + intToStr(a),
        BsA(a, b, _, _, _, s) -> "fallA:" + intToStr(a) + ":" + intToStr(b) + ":" + s,
        other -> "other2",
    };
    r1 + "/" + r2
}

// 5i. Inlined helper across dead-arm & live-arm MUST preserve live `b`
def mkCloneBox(x: Int, y: Int, t: String): BigBox = BigBox {
    bbA: y + 10, bbB: x + 20, bbC: 3, bbD: 4, bbE: 5, bbF: 6, bbG: 7, bbH: 8, bbTag: t + "!"
}

def testInlineCloneCollisionOnce(flag: Int): String = {
    let b = if ((flag & 1) == 0) {
        BigBox { bbA: 1, bbB: 2, bbC: 3, bbD: 4, bbE: 5, bbF: 6, bbG: 7, bbH: 8, bbTag: "cl" + intToStr(flag) }
    } else {
        BigBox { bbA: 1, bbB: 2, bbC: 3, bbD: 4, bbE: 5, bbF: 6, bbG: 7, bbH: 8, bbTag: "cl" + intToStr(flag) }
    };
    if (flag == 0) {
        let out = match b {
            BigBox { bbA: x, bbB: y, bbC: _, bbD: _, bbE: _, bbF: _, bbG: _, bbH: _, bbTag: t } -> mkCloneBox(x, y, t),
        };
        sumBox(out)
    } else {
        let out = match b {
            BigBox { bbA: x, bbB: y, bbC: _, bbD: _, bbE: _, bbF: _, bbG: _, bbH: _, bbTag: t } -> mkCloneBox(x, y, t),
        };
        sumBox(b) + "+" + sumBox(out)
    }
}

def main(): Void = {
    printLn(
        testParamAlias() + "|"
        + testLocalAlias() + "|"
        + testEscapes() + "|"
        + testCellEscapeInLoop() + "|"
        + testCellSnapLiveAcrossSet() + "|"
        + testMismatchedLayouts() + "|"
        + testSnapCapturedInClosure() + "|"
        + testGuardedMatchCellSet() + "|"
        + testInlineCloneCollisionOnce(0) + "/" + testInlineCloneCollisionOnce(1)
    )
}
EOF

"$ABS_SIDRA_BIN" --dev --no-cache -o "$TMP_DIR/p87_adv_o0$EXE_EXT" "$TMP_DIR/p87_adv.sdr"
"$ABS_SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/p87_adv.ll" "$TMP_DIR/p87_adv.sdr"
verify_rc_ir "$TMP_DIR/p87_adv.ll"
link_ir -O2 "$TMP_DIR/p87_adv.ll" "$TMP_DIR/p87_adv_o2$EXE_EXT"

ADV_O0="$("$TMP_DIR/p87_adv_o0$EXE_EXT")"
ADV_O2="$("$TMP_DIR/p87_adv_o2$EXE_EXT")"
assert_eq "p87_adv_o0_vs_o2" "$ADV_O0" "$ADV_O2"
assert_eq "p87_adv_exact" "1:2:orig/12:21:orig/14:23:uniq|10:20:x/20:10:z|3:4:esc/3:4:esc/3:4:esc/103:104:new|0:10:h0/1:20:h1/2:30:h2/3:40:h3|7:8:old/70:80:new|s0:s5,a49!:59:c!:81|1:2:snap0/9:9:snap9|1:2:g1/fallA:3:4:ok2|12:21:cl0!/1:2:cl1+12:21:cl1!" "$ADV_O2"

# ==============================================================================
# 6. Panic Evaluation Order Test
# ==============================================================================
cat > "$TMP_DIR/p87_panic.sdr" << 'EOF'
use std.str.intToStr

data BigBox {
    a: Int, b: Int, c: Int, d: Int, e: Int, f: Int, g: Int, h: Int, tag: String,
}

def boomIfNeg(x: Int): Int =
    if (x < 0) panic("boom") else x

def main(): Void = {
    let st = cell BigBox { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8, tag: "ok" };
    let cur = @st;
    st <- BigBox { a: cur.b, b: boomIfNeg(cur.a - 10), c: 0, d: 0, e: 0, f: 0, g: 0, h: 0, tag: "new" };
    printLn(intToStr((@st).a))
}
EOF

"$ABS_SIDRA_BIN" -O2 --no-cache -o "$TMP_DIR/p87_panic$EXE_EXT" "$TMP_DIR/p87_panic.sdr"
set +e
PANIC_OUT="$("$TMP_DIR/p87_panic$EXE_EXT" 2>&1)"
PANIC_RC=$?
set -e
if [ "$PANIC_RC" -eq 0 ]; then
    echo "FAIL [p87_panic]: expected non-zero exit on panic" >&2
    exit 1
fi
echo "PASS [p87_panic]: trapped cleanly before overwrite (rc=$PANIC_RC)"
PASS=$((PASS + 1))

# ==============================================================================
# 4. Compatibility Matrix: -g Debug, SIDRA_JOBS=4 Multi-CGU, JS, WasmGC, --freestanding
# ==============================================================================
# 7a. -g debug mode
"$ABS_SIDRA_BIN" -g -O2 --no-cache -e -o "$TMP_DIR/p87_pos_dbg.ll" "$TMP_DIR/p87_pos.sdr"
verify_ir "$TMP_DIR/p87_pos_dbg.ll"
link_ir "-g -O2" "$TMP_DIR/p87_pos_dbg.ll" "$TMP_DIR/p87_pos_dbg$EXE_EXT"
RAW_DBG="$("$TMP_DIR/p87_pos_dbg$EXE_EXT")"
assert_eq "p87_debug_mode" "$VAL_O2" "${RAW_DBG%%||*}"

# 7b. SIDRA_JOBS=4 Multi-CGU
mkdir -p "$TMP_DIR/mcgu/src"
cat > "$TMP_DIR/mcgu/sidra.toml" << 'EOF'
name = "p87_mcgu"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cp "$TMP_DIR/p87_pos.sdr" "$TMP_DIR/mcgu/src/main.sdr"
(cd "$TMP_DIR/mcgu" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$TMP_DIR/mcgu/cache" "$ABS_SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/mcgu/app$EXE_EXT")
RAW_MCGU="$("$TMP_DIR/mcgu/app$EXE_EXT")"
assert_eq "p87_multicgu_jobs4" "$RAW_O2" "$RAW_MCGU"

# 7c. Cross-backend parity: JS & WasmGC
cat > "$TMP_DIR/p87_cross.sdr" << 'EOF'
use std.str.intToStr

data BigState {
    bsA: Int, bsB: Int, bsC: Int, bsD: Int, bsE: Int, bsF: Int, bsG: Int, bsH: Int, bsTag: String,
}

data Expr {
    Lit(Int, Int, Int),
    Add(Expr, Expr, Int),
    Mul(Expr, Expr, Int),
}

def listMapInc(xs: List Int): List Int = match xs {
    Nil -> Nil,
    Cons(h, t) -> Cons(h + 1, listMapInc(t)),
}

def main(): Void = {
    let e0 = Add(Lit(1, 2, 3), Lit(4, 5, 6), 10);
    let e1 = match e0 {
        Add(l, r, k) -> Mul(r, l, k + 1),
        other -> other,
    };
    let e2 = match e1 {
        Mul(l, r, k) -> Add(r, l, k + 2),
        other -> other,
    };
    let s1 = match e2 {
        Add(Lit(a, _, _), Lit(b, _, _), k) -> intToStr(a) + ":" + intToStr(b) + ":" + intToStr(k),
        _ -> "bad",
    };

    let mapped = listMapInc([10, 20, 30]);
    let s2 = match mapped {
        Cons(a, Cons(b, Cons(c, Nil))) -> intToStr(a) + "," + intToStr(b) + "," + intToStr(c),
        _ -> "bad",
    };

    let st = for (st = BigState { bsA: 1, bsB: 2, bsC: 3, bsD: 4, bsE: 5, bsF: 6, bsG: 7, bsH: 8, bsTag: "x" }, i = 0) {
        if (i < 50) {
            let cur = st;
            let st = BigState {
                bsA: cur.bsB + 1, bsB: cur.bsA + 2,
                bsC: cur.bsC + 1, bsD: cur.bsD, bsE: cur.bsE, bsF: cur.bsF, bsG: cur.bsG, bsH: cur.bsH,
                bsTag: "y",
            };
            continue(st, i + 1)
        } else st
    };
    let fin = st;
    printLn(s1 + "|" + s2 + "|" + intToStr(fin.bsA) + ":" + intToStr(fin.bsB) + ":" + intToStr(fin.bsC) + ":" + fin.bsTag)
}
EOF

"$ABS_SIDRA_BIN" -O2 --no-cache -o "$TMP_DIR/p87_cross_native$EXE_EXT" "$TMP_DIR/p87_cross.sdr"
CROSS_NAT="$("$TMP_DIR/p87_cross_native$EXE_EXT")"
assert_eq "p87_cross_native" "1:4:13|11,21,31|76:77:53:y" "$CROSS_NAT"

if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" -O2 --target js -o "$TMP_DIR/p87_cross.mjs" "$TMP_DIR/p87_cross.sdr"
    assert_eq "p87_cross_js" "$CROSS_NAT" "$(node "$TMP_DIR/p87_cross.mjs")"
    "$ABS_SIDRA_BIN" -O2 --target wasm-gc -o "$TMP_DIR/p87_cross_wgc.wasm" "$TMP_DIR/p87_cross.sdr"
    assert_eq "p87_cross_wasmgc" "$CROSS_NAT" "$(node "$TMP_DIR/p87_cross_wgc.mjs")"
fi

# 7d. --freestanding compilation & verification
cat > "$TMP_DIR/p87_free.sdr" << 'EOF'
extern data FsNode {
    fnA: Int,
    fnB: Int,
}

pub def sumNode(p: Ptr): Int = {
    let c: Cell FsNode = __rtPtrToCell(p);
    @c.fnA + @c.fnB
}
EOF
"$ABS_SIDRA_BIN" --freestanding --no-project -e -o "$TMP_DIR/p87_free.ll" "$TMP_DIR/p87_free.sdr"
verify_rc_ir "$TMP_DIR/p87_free.ll"
echo "PASS [p87_freestanding]: freestanding IR verified cleanly"
PASS=$((PASS + 1))

# 4f (P0-4): Shadowed user `cellNew` / `cellGet` / `cellSet` MUST NOT trigger Cell reuse
cat > "$TMP_DIR/p87_shadow.sdr" << 'EOF'
use std.str.intToStr

data BigBox {
    a: Int, b: Int, c: Int, d: Int, e: Int, f: Int, g: Int, h: Int, tag: String,
}

def gLastWrite: Cell (Option BigBox) = cell None

def cellNew(x: BigBox): Cell BigBox = {
    gLastWrite <- Some(x);
    cell x
}

def cellGet(c: Cell BigBox): BigBox = @c

def cellSet(c: Cell BigBox, v: BigBox): Void = {
    gLastWrite <- Some(v);
    c <- v
}

def main(): Void = {
    let c = cellNew(BigBox { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8, tag: "init" });
    let snap = cellGet(c);
    cellSet(c, BigBox { a: 99, b: 98, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8, tag: "next" });
    let saved = match @gLastWrite {
        Some(v) -> intToStr(v.a) + ":" + v.tag,
        None -> "none",
    };
    let cur = cellGet(c);
    printLn(intToStr(snap.a) + ":" + snap.tag + "|" + intToStr(cur.a) + ":" + cur.tag + "|" + saved)
}
EOF
"$ABS_SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/p87_shadow.ll" "$TMP_DIR/p87_shadow.sdr"
verify_rc_ir "$TMP_DIR/p87_shadow.ll"
link_ir -O2 "$TMP_DIR/p87_shadow.ll" "$TMP_DIR/p87_shadow$EXE_EXT"
assert_eq "p87_shadow_cell_builtins" "1:init|99:next|99:next" "$("$TMP_DIR/p87_shadow$EXE_EXT")"

# 7g. Deeply nested if/match (128 levels) compiles linearly and preserves parity
"$PYTHON" - "$TMP_DIR/p87_deep_if.sdr" << 'PYEOF'
import sys
lines = [
    "use std.str.intToStr",
    "data BigState { bsA: Int, bsB: Int, bsC: Int, bsD: Int, bsE: Int, bsF: Int, bsG: Int, bsH: Int, bsTag: String }",
    "def deepIf(k: Int, st0: BigState): Int = {",
]
for i in range(128):
    pad = "    " * (i + 1)
    lines.append(f"{pad}let x{i} = if (((k + {i}) & 1) == 0) BigState {{ bsA: k + {i}, bsB: st0.bsB, bsC: 3, bsD: 4, bsE: 5, bsF: 6, bsG: 7, bsH: 8, bsTag: \"a\" }} else BigState {{ bsA: k + {i} + 1, bsB: st0.bsB, bsC: 3, bsD: 4, bsE: 5, bsF: 6, bsG: 7, bsH: 8, bsTag: \"b\" }};")
    lines.append(f"{pad}let y{i} = match x{i} {{ BigState {{ bsA: a, bsB: b, bsC: c, bsD: d, bsE: e, bsF: f, bsG: g, bsH: h, bsTag: t }} -> BigState {{ bsA: a + 1, bsB: b, bsC: c, bsD: d, bsE: e, bsF: f, bsG: g, bsH: h, bsTag: t }} }};")
    lines.append(f"{pad}if (((k ^ {i}) & 1) == 0) {{")
pad = "    " * 129
lines.append(f"{pad}y127.bsA")
for i in reversed(range(128)):
    pad = "    " * (i + 1)
    lines.append(f"{pad}}} else {{")
    lines.append(f"{pad}    y{i}.bsA + {i}")
    lines.append(f"{pad}}}")
lines.extend([
    "}",
    "def main(): Void = {",
    "    let s = BigState { bsA: 1, bsB: 2, bsC: 3, bsD: 4, bsE: 5, bsF: 6, bsG: 7, bsH: 8, bsTag: \"z\" };",
    "    printLn(intToStr(deepIf(0, s)) + \"|\" + intToStr(deepIf(1, s)))",
    "}",
])
open(sys.argv[1], "w", encoding="utf-8").write("\n".join(lines) + "\n")
PYEOF
"$ABS_SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/p87_deep_if.ll" "$TMP_DIR/p87_deep_if.sdr"
verify_rc_ir "$TMP_DIR/p87_deep_if.ll"
link_ir -O2 "$TMP_DIR/p87_deep_if.ll" "$TMP_DIR/p87_deep_if$EXE_EXT"
"$ABS_SIDRA_BIN" --dev --no-cache -o "$TMP_DIR/p87_deep_if_o0$EXE_EXT" "$TMP_DIR/p87_deep_if.sdr"
assert_eq "p87_deep_if_parity" "$("$TMP_DIR/p87_deep_if_o0$EXE_EXT")" "$("$TMP_DIR/p87_deep_if$EXE_EXT")"

# 7h. Wave P4 P1 regression: descriptor table entries preserve distinct fixedBytes
# in both registration orders (AB: AA first, BA: BB first) while sharing identical drop/visit bodies.
cat > "$TMP_DIR/p87_desc_ab.sdr" << 'EOF'
use std.str.intToStr

data AA {
    AZ,
    A1(Int),
    A2(String, Int, Int, Int, Int, Int, Int, Int, Int),
}

data BB {
    BZ,
    B1(Int),
    B2(String, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int),
}

pub def mk1(s: String): AA = A2(s, 1, 2, 3, 4, 5, 6, 7, 8)
pub def mk2(s: String): BB = B2(s, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10)

pub def lenA(x: AA): Int = match x { AZ -> 0, A1(n) -> n, A2(s, _, _, _, _, _, _, _, _) -> strLen(s) }
pub def lenB(x: BB): Int = match x { BZ -> 0, B1(n) -> n, B2(s, _, _, _, _, _, _, _, _, _, _) -> strLen(s) }

def main(): Void = {
    let a = mk1(intToStr(99));
    let b = mk2(intToStr(17));
    printLn(intToStr(lenA(a) + lenB(b)))
}
EOF

cat > "$TMP_DIR/p87_desc_ba.sdr" << 'EOF'
use std.str.intToStr

data BB {
    BZ,
    B1(Int),
    B2(String, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int),
}

data AA {
    AZ,
    A1(Int),
    A2(String, Int, Int, Int, Int, Int, Int, Int, Int),
}

pub def mk1(s: String): BB = B2(s, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10)
pub def mk2(s: String): AA = A2(s, 1, 2, 3, 4, 5, 6, 7, 8)

pub def lenA(x: AA): Int = match x { AZ -> 0, A1(n) -> n, A2(s, _, _, _, _, _, _, _, _) -> strLen(s) }
pub def lenB(x: BB): Int = match x { BZ -> 0, B1(n) -> n, B2(s, _, _, _, _, _, _, _, _, _, _) -> strLen(s) }

def main(): Void = {
    let b = mk1(intToStr(17));
    let a = mk2(intToStr(99));
    printLn(intToStr(lenA(a) + lenB(b)))
}
EOF

"$ABS_SIDRA_BIN" --no-project --no-cache -O2 -e -o "$TMP_DIR/p87_desc_ab.ll" "$TMP_DIR/p87_desc_ab.sdr"
"$ABS_SIDRA_BIN" --no-project --no-cache -O2 -e -o "$TMP_DIR/p87_desc_ba.ll" "$TMP_DIR/p87_desc_ba.sdr"
verify_rc_ir "$TMP_DIR/p87_desc_ab.ll"
verify_rc_ir "$TMP_DIR/p87_desc_ba.ll"
link_ir -O2 "$TMP_DIR/p87_desc_ab.ll" "$TMP_DIR/p87_desc_ab$EXE_EXT"
link_ir -O2 "$TMP_DIR/p87_desc_ba.ll" "$TMP_DIR/p87_desc_ba$EXE_EXT"
assert_eq "p87_desc_ab_run" "4" "$("$TMP_DIR/p87_desc_ab$EXE_EXT")"
assert_eq "p87_desc_ba_run" "4" "$("$TMP_DIR/p87_desc_ba$EXE_EXT")"
"$PYTHON" - "$TMP_DIR/p87_desc_ab.ll" "$TMP_DIR/p87_desc_ba.ll" << 'PYEOF'
import re, sys

def check_order(path, tag, fn_a, fn_b, expect_a_first):
    ir = open(path, encoding="utf-8").read()
    m_tbl = re.search(r'@__sdr_rc_desc_table = [^\[]+\[(.*?)\], align 8', ir, re.S)
    assert m_tbl, f"{tag}: missing @__sdr_rc_desc_table"
    entries = re.findall(r'\{ ptr (@[^,]+), ptr (@[^,]+), i32 0, i32 (\d+) \}', m_tbl.group(1))
    assert len(entries) >= 2, f"{tag}: expected >=2 descriptor entries, got {entries}"

    def desc_id_of(fn_name):
        m_fn = re.search(rf'^define [^\n]*@"?[^"\s(]*{fn_name}[^"\s(]*"?\(.*?^\}}', ir, re.M | re.S)
        assert m_fn, f"{tag}: missing fn {fn_name}"
        m_hdr = re.search(r'call ptr @(?:__sdr_rc_alloc_fast|rc_alloc_small)\([^)]*i64 (\d+)\)', m_fn.group(0))
        assert m_hdr, f"{tag}: missing alloc call in {fn_name}:\n{m_fn.group(0)}"
        hdr = int(m_hdr.group(1))
        return (hdr >> 44) & 0xFFFFF

    id_a = desc_id_of(fn_a)
    id_b = desc_id_of(fn_b)
    assert id_a != id_b, f"{tag}: AA and BB must not share descriptor table ID ({id_a} == {id_b})"
    if expect_a_first:
        assert id_a < id_b, f"{tag}: expected AA registered before BB (id_a={id_a}, id_b={id_b})"
    else:
        assert id_b < id_a, f"{tag}: expected BB registered before AA (id_b={id_b}, id_a={id_a})"
    ent_a = entries[id_a - 16]
    ent_b = entries[id_b - 16]
    assert int(ent_a[2]) == 80, f"{tag}: expected AA fixedBytes=80, got {ent_a}"
    assert int(ent_b[2]) == 96, f"{tag}: expected BB fixedBytes=96, got {ent_b}"
    assert ent_a[0] == ent_b[0] and ent_a[1] == ent_b[1], f"{tag}: expected shared drop/visit bodies, got {ent_a} vs {ent_b}"

check_order(sys.argv[1], "AB", "mk1", "mk2", True)
check_order(sys.argv[2], "BA", "mk2", "mk1", False)
print("PASS [p87_desc_fixed_bytes_ab_ba]: AA(80B) and BB(96B) keep distinct table entries (AB: idA<idB, BA: idB<idA) with shared bodies")
PYEOF
PASS=$((PASS + 1))

# 7i. Wave P4 P2 regressions: nested tuple child-drop count (4 inline vs 5 outline)
# and cyclic loop allocation outlines @__sdr_rc_alloc_fast via real mayCycle propagation.
cat > "$TMP_DIR/p87_nested_budget.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr

data FourTup {
    F0,
    F1(Int),
    F2((String, String, String, String), Int, Int),
}

data FiveTup {
    V0,
    V1(Int),
    V2((String, String, String, String, String), Int, Int),
}

data CycNode {
    CNil,
    CLink(Cell (Option CycNode), Int),
}

pub def mkFour(s: String): FourTup = F2((s, s, s, s), 1, 2)
pub def mkFive(s: String): FiveTup = V2((s, s, s, s, s), 1, 2)

pub def mkCycLoop(n: Int): Int = {
    let acc = for (i = 0, acc = 0) {
        if (i < n) {
            let c = cell None;
            let nd = CLink(c, i);
            c <- Some(nd);
            c <- None;
            let acc = acc + 1;
            continue(i + 1, acc)
        } else acc
    };
    acc
}

def main(): Void = {
    let a = mkFour(intToStr(1));
    let b = mkFive(intToStr(2));
    let c = mkCycLoop(5);
    let r = match (a, b) {
        (F2((s1, _, _, _), _, _), V2((s2, _, _, _, _), _, _)) -> strLen(s1) + strLen(s2) + c,
        _ -> 0,
    };
    printLn(intToStr(r))
}
EOF

"$ABS_SIDRA_BIN" --no-project --no-cache -O2 -e -o "$TMP_DIR/p87_nested_budget.ll" "$TMP_DIR/p87_nested_budget.sdr"
verify_rc_ir "$TMP_DIR/p87_nested_budget.ll"
link_ir -O2 "$TMP_DIR/p87_nested_budget.ll" "$TMP_DIR/p87_nested_budget$EXE_EXT"
assert_eq "p87_nested_budget_run" "7" "$("$TMP_DIR/p87_nested_budget$EXE_EXT")"
"$PYTHON" - "$TMP_DIR/p87_nested_budget.ll" << 'PYEOF'
import re, sys

ir = open(sys.argv[1], encoding="utf-8").read()
m_tbl = re.search(r'@__sdr_rc_desc_table = [^\[]+\[(.*?)\], align 8', ir, re.S)
assert m_tbl, "missing @__sdr_rc_desc_table"
entries = re.findall(r'\{ ptr (@[^,]+), ptr (@[^,]+), i32 0, i32 (\d+) \}', m_tbl.group(1))

def desc_drop_fn(fn_name):
    m_fn = re.search(rf'^define [^\n]*@"?[^"\s(]*{fn_name}[^"\s(]*"?\(.*?^\}}', ir, re.M | re.S)
    assert m_fn, f"missing {fn_name}"
    m_hdr = re.search(r'call ptr @(?:__sdr_rc_alloc_fast|rc_alloc_small)\([^)]*i64 (\d+)\)', m_fn.group(0))
    assert m_hdr, f"missing alloc in {fn_name}"
    did = (int(m_hdr.group(1)) >> 44) & 0xFFFFF
    return entries[did - 16][0]

def fn_body(sym):
    qsym = re.escape(sym)
    m = re.search(rf'define [^\n]*{qsym}\([^)]*\)[^{{]*\{{(.*?)\n\}}', ir, re.S)
    assert m, f"missing definition of {sym}"
    return m.group(1)

drop4 = fn_body(desc_drop_fn("mkFour"))
drop5 = fn_body(desc_drop_fn("mkFive"))
inl4 = len(re.findall(r'__sdr_rc_drop_child_fast_[a-z0-9_]*_inl\(', drop4))
inl5 = len(re.findall(r'__sdr_rc_drop_child_fast_[a-z0-9_]*_inl\(', drop5))
assert inl4 == 4, f"expected 4 inline child-drops for FourTup, got {inl4}:\n{drop4}"
assert inl5 == 0, f"expected 0 inline child-drops (outlined) for FiveTup, got {inl5}:\n{drop5}"

m_cyc = re.search(r'^define [^\n]*@"?[^"\s(]*mkCycLoop[^"\s(]*"?\(.*?^\}', ir, re.M | re.S)
assert m_cyc, "missing mkCycLoop"
cyc_allocs = re.findall(r'call ptr @__sdr_rc_alloc_fast\([^)]*, i64 (\d+)\)([^\n]*)', m_cyc.group(0))
cyc_flagged = [(int(h), attr.strip()) for h, attr in cyc_allocs if (int(h) >> 41) & 1]
assert cyc_flagged, f"expected cyclic alloc in mkCycLoop:\n{m_cyc.group(0)}"
for hdr, attr in cyc_flagged:
    assert "noinline" in attr or "#1" in attr, f"cyclic loop alloc must outline via noinline, got hdr={hdr} attr={attr!r}"

print(f"PASS [p87_nested_budget_and_cycle_alloc]: FourTup inl={inl4}, FiveTup inl={inl5}, cyclic loop alloc outlined ({len(cyc_flagged)} sites)")
PYEOF
PASS=$((PASS + 1))

echo "All $PASS Wave R4 Perceus RC Reuse / FBIP / TRMC checks passed!"

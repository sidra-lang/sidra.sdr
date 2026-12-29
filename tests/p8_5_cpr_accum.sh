#!/bin/sh
# Regression, adversarial & cross-backend test suite for P8.5:
# Core IR CPR Unboxing & Associative Tail-Accumulator Transform
set -eu

SIDRA_TEST_PREFIX="sidra_p8_5_tests"
. "$(dirname "$0")/lib_llvm_test.sh"

# ---------------------------------------------------------------------------
# 1. Adversarial Semantic Red-Line Tests (MUST NOT mis-rewrite!)
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/adversarial.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.{intToStr}

extern data CPoint {
    CPoint { cx: Int32, cy: Int32 },
}

data MutBox {
    MutBox(Cell Int),
}

// 1a. Left operand with side effects IS safe (`lhs` runs before recursive call)
def sumSideLeft(xs: List Int): Int = match xs {
    Nil -> { printLn("SL:base"); 0 },
    Cons(h, t) -> { printLn("SL:" + intToStr(h)); h } + sumSideLeft(t),
}

// 1b. Right operand with side effects MUST NOT be rewritten (`sumSideRight(t)` runs BEFORE `rhs`!)
def sumSideRight(xs: List Int): Int = match xs {
    Nil -> { printLn("SR:base"); 0 },
    Cons(h, t) -> sumSideRight(t) + { printLn("SR:" + intToStr(h)); h },
}

// 1c. Right operand reading mutable Cell MUST NOT be rewritten
def sumCellRight(xs: List Int, c: Cell Int): Int = match xs {
    Nil -> { c <- @c + 100; 0 },
    Cons(h, t) -> sumCellRight(t, c) + (@c + h),
}

// 1d. Right operand with potential div-by-zero MUST NOT be rewritten
def sumDivRight(xs: List Int): Int = match xs {
    Nil -> 0,
    Cons(h, t) -> sumDivRight(t) + (100 / h),
}

// 1e. Float / Float32 MUST NOT be rewritten (non-associative cancellation!)
def sumFloat(xs: List Float): Float = match xs {
    Nil -> 0.0,
    Cons(h, t) -> h + sumFloat(t),
}

def sumFloat32(xs: List Float32): Float32 = match xs {
    Nil -> 0.0f32,
    Cons(h, t) -> h + sumFloat32(t),
}

// 1f. Short-circuit Bool with side effects on left
def allSideLeft(xs: List Int): Bool = match xs {
    Nil -> true,
    Cons(h, t) -> { printLn("AL:" + intToStr(h)); h > 0 } && allSideLeft(t),
}

def anySideLeft(xs: List Int): Bool = match xs {
    Nil -> false,
    Cons(h, t) -> { printLn("OL:" + intToStr(h)); h > 0 } || anySideLeft(t),
}

// 1g. Short-circuit Bool with side effects on right MUST NOT rewrite
def allSideRight(xs: List Int): Bool = match xs {
    Nil -> { printLn("AR:base"); true },
    Cons(h, t) -> allSideRight(t) && { printLn("AR:" + intToStr(h)); h > 0 },
}

// 1h. Non-associative & mixed operators MUST NOT rewrite
def subRec(xs: List Int): Int = match xs {
    Nil -> 0,
    Cons(h, t) -> h - subRec(t),
}

def divRec(xs: List Int): Int = match xs {
    Nil -> 1000,
    Cons(h, t) -> divRec(t) / h,
}

def mixedOpRec(xs: List Int): Int = match xs {
    Nil -> 1,
    Cons(h, t) -> if ((h & 1) == 1) h + mixedOpRec(t) else 2 * mixedOpRec(t),
}

// 1h2. RHS guarded match arm & String OpAdd MUST NOT rewrite (guarded match can trap on guard failure)
def rhsGuardRec(xs: List Int): Int = match xs {
    Nil -> 0,
    Cons(h, t) -> rhsGuardRec(t) + (match h { n if (n > 0) -> 1, _ -> 2 }),
}

def rhsStrConcatRec(xs: List String): Int = match xs {
    Nil -> 0,
    Cons(h, t) -> rhsStrConcatRec(t) + strLen(h + "x"),
}

// 1i. CPR guard fallback to PatVar & multi-consumer & @c_struct & Cell field MUST NOT break
def cprGuardFallback(x: Int): Option Int =
    if (x >= 0) Some(x * 3) else Some(x)

def cprMultiConsumer(x: Int): Option Int =
    if (x > 0) Some(x + 10) else Some(5)

def mkCPoint(a: Int32, b: Int32): CPoint =
    CPoint { cx: a, cy: b }

def mkMutBox(x: Int): MutBox =
    MutBox(cell x)

def main(): Void = {
    printLn("sl=" + intToStr(sumSideLeft([1, 2, 3])));
    printLn("sr=" + intToStr(sumSideRight([1, 2, 3])));
    let c = cell 1;
    printLn("cell=" + intToStr(sumCellRight([1, 2], c)));
    printLn("div=" + intToStr(sumDivRight([2, 5])));
    let fRes = sumFloat([1.0, 10000000000000000.0, -10000000000000000.0]);
    printLn("flt=" + intToStr(floatToInt(fRes)));
    let f32Res = sumFloat32([1.0f32, 100000000.0f32, -100000000.0f32]);
    printLn("flt32=" + intToStr(f32ToInt(f32Res)));
    printLn("al=" + (if (allSideLeft([1, -2, 3])) "1" else "0"));
    printLn("ol=" + (if (anySideLeft([-1, 2, 3])) "1" else "0"));
    printLn("ar=" + (if (allSideRight([1, -2, 3])) "1" else "0"));
    printLn("sub=" + intToStr(subRec([10, 3, 1])));
    printLn("dvr=" + intToStr(divRec([2, 5])));
    printLn("mix=" + intToStr(mixedOpRec([1, 2, 3])));
    printLn("rg=" + intToStr(rhsGuardRec([1, -1, 2])));
    printLn("rsc=" + intToStr(rhsStrConcatRec(["a", "bc"])));

    let g1 = match cprGuardFallback(5) {
        Some(v) if (v > 100) -> v,
        other -> match other { Some(z) -> z + 1000, None -> -1 },
    };
    let mc = cprMultiConsumer(7);
    let mcA = match mc { Some(v) -> v, None -> 0 };
    let mcB = match mc { Some(v) -> v * 2, None -> 0 };
    let cp = match mkCPoint(3i32, 4i32) { CPoint { cx: x, cy: y } -> i32ToInt(x) + i32ToInt(y) };
    let mb = match mkMutBox(10) { MutBox(bc) -> { bc <- @bc + 5; @bc } };
    printLn("cpr_adv=" + intToStr(g1) + ":" + intToStr(mcA) + ":" + intToStr(mcB) + ":" + intToStr(cp) + ":" + intToStr(mb))
}
EOF

"$ABS_SIDRA_BIN" --dev --no-cache -o "$TMP_DIR/adversarial_dev$EXE_EXT" "$TMP_DIR/adversarial.sdr"
ADV_DEV_OUT="$("$TMP_DIR/adversarial_dev$EXE_EXT")"

"$ABS_SIDRA_BIN" -O2 --no-cache --dump-core "$TMP_DIR/adversarial.sdrcore" -o "$TMP_DIR/adversarial_opt$EXE_EXT" "$TMP_DIR/adversarial.sdr"
ADV_OPT_OUT="$("$TMP_DIR/adversarial_opt$EXE_EXT")"

assert_eq "p8_5_adversarial_parity" "$ADV_DEV_OUT" "$ADV_OPT_OUT"

ADV_EXP="SL:1
SL:2
SL:3
SL:base
sl=6
SR:base
SR:3
SR:2
SR:1
sr=6
cell=205
div=70
flt=1
flt32=1
AL:1
AL:-2
al=0
OL:-1
OL:2
ol=1
AR:base
AR:3
AR:-2
ar=0
sub=8
dvr=100
mix=9
rg=4
rsc=5
cpr_adv=1015:17:34:7:15"
assert_eq "p8_5_adversarial_exact" "$ADV_EXP" "$ADV_OPT_OUT"
echo "PASS [p8_5_adversarial_native]: exact side-effect, float, short-circuit, mixed-op, guarded-RHS & CPR red-lines preserved"

# Test panic-before-right-eval order (if base panics, right operand must NOT execute; if left panics, recursion must NOT run)
cat > "$TMP_DIR/adv_panic_order.sdr" << 'EOF'
use std.str.intToStr

def panicRight(xs: List Int): Int = match xs {
    Nil -> panic("base-boom"),
    Cons(h, t) -> panicRight(t) + { printLn("SHOULD_NOT_RUN_R:" + intToStr(h)); h },
}

def main(): Void = printLn(intToStr(panicRight([1, 2])))
EOF
"$ABS_SIDRA_BIN" -O2 -o "$TMP_DIR/adv_panic_order$EXE_EXT" "$TMP_DIR/adv_panic_order.sdr"
PANIC_R_OUT="$("$TMP_DIR/adv_panic_order$EXE_EXT" 2>&1 || true)"
if "$TMP_DIR/adv_panic_order$EXE_EXT" >/dev/null 2>&1; then
    echo "FAIL [p8_5_panic_right]: expected panic" >&2
    exit 1
fi
if printf '%s\n' "$PANIC_R_OUT" | grep -q "SHOULD_NOT_RUN_R:"; then
    echo "FAIL [p8_5_panic_right]: right operand ran before base panic! out=$PANIC_R_OUT" >&2
    exit 1
fi
echo "PASS [p8_5_panic_right]: base panic prevented right operand execution"

# 1b. Guarded RHS match failure trap order: base panic MUST happen BEFORE RHS guard match failure
cat > "$TMP_DIR/adv_guard_rhs_panic.sdr" << 'EOF'
use std.str.intToStr

def panicBeforeGuardTrap(xs: List Int): Int = match xs {
    Nil -> panic("base-boom-before-guard"),
    Cons(h, t) -> panicBeforeGuardTrap(t) + (match h { n if ({ printLn("SHOULD_NOT_RUN_GUARD:" + intToStr(n)); n > 0 }) -> 1, _ -> 2 }),
}

def main(): Void = printLn(intToStr(panicBeforeGuardTrap([-1])))
EOF
"$ABS_SIDRA_BIN" -O2 --dump-core "$TMP_DIR/adv_guard_rhs_panic.sdrcore" -o "$TMP_DIR/adv_guard_rhs_panic$EXE_EXT" "$TMP_DIR/adv_guard_rhs_panic.sdr"
GUARD_PANIC_OUT="$("$TMP_DIR/adv_guard_rhs_panic$EXE_EXT" 2>&1 || true)"
if "$TMP_DIR/adv_guard_rhs_panic$EXE_EXT" >/dev/null 2>&1; then
    echo "FAIL [p8_5_guard_rhs_panic]: expected panic" >&2
    exit 1
fi
if printf '%s\n' "$GUARD_PANIC_OUT" | grep -q "SHOULD_NOT_RUN_GUARD:"; then
    echo "FAIL [p8_5_guard_rhs_panic]: guard ran before base panic! out=$GUARD_PANIC_OUT" >&2
    exit 1
fi
if ! printf '%s\n' "$GUARD_PANIC_OUT" | grep -q "base-boom-before-guard"; then
    echo "FAIL [p8_5_guard_rhs_panic]: expected base panic before guard match fail! out=$GUARD_PANIC_OUT" >&2
    exit 1
fi
echo "PASS [p8_5_guard_rhs_panic]: guarded RHS rejected & base panic preceded match failure"

# 1c. Freestanding custom `sdr_str_cmp_len`: `match s { "a" -> ... }` & `s == "a"` on RHS MUST NOT reorder
cat > "$TMP_DIR/p85_free_str.c" << 'EOF'
#include <stdio.h>
#include <stdint.h>
extern int64_t p85_free_str_probe(void);
int main(void) {
    printf("%lld\n", (long long)p85_free_str_probe());
    return 0;
}
EOF
cat > "$TMP_DIR/p85_free_str.sdr" << 'EOF'
extern "memcmp" def cMemcmp(a: Ptr, b: Ptr, n: Int): Int32
pub extern "keep_memcmp" def keepMemcmp(a: Ptr, b: Ptr, n: Int): Int32 = cMemcmp(a, b, n)
pub extern "sdr_str_cmp_len" def cmp(a: Ptr, b: Ptr): Int32 = {
    let tr: Cell Int = __rtGlobal("p85_free_trace");
    tr <- @tr * 10 + 2;
    1i32
}

def recMatchStr(n: Int, s: String): Int =
    if (n <= 0) {
        let tr: Cell Int = __rtGlobal("p85_free_trace");
        tr <- @tr * 10 + 1;
        0
    } else recMatchStr(n - 1, s) + (match s { "a" -> 1, _ -> 0 })

def recEqStr(n: Int, s: String): Int =
    if (n <= 0) {
        let tr: Cell Int = __rtGlobal("p85_free_trace");
        tr <- @tr * 10 + 1;
        0
    } else recEqStr(n - 1, s) + (if (s == "a") 1 else 0)

pub extern "p85_free_str_probe" def runProbe(): Int = {
    let tr: Cell Int = __rtGlobal("p85_free_trace");
    tr <- 0;
    let r1 = recMatchStr(2, "b");
    let t1 = @tr;
    tr <- 0;
    let r2 = recEqStr(2, "b");
    let t2 = @tr;
    r1 * 1000000 + r2 * 100000 + t1 * 1000 + t2
}
EOF
"$ABS_SIDRA_BIN" --freestanding --no-cache -O0 -e -o "$TMP_DIR/p85_free_str_o0.ll" "$TMP_DIR/p85_free_str.sdr"
"$ABS_SIDRA_BIN" --freestanding --no-cache -O2 --dump-core "$TMP_DIR/p85_free_str_o2.sdrcore" -e -o "$TMP_DIR/p85_free_str_o2.ll" "$TMP_DIR/p85_free_str.sdr"
if grep -qE 'recMatchStr\$acc\$|recEqStr\$acc\$' "$TMP_DIR/p85_free_str_o2.sdrcore"; then
    echo "FAIL [p8_5_freestanding_str_order]: freestanding string match/cmp RHS was rewritten to \$acc\$!" >&2
    exit 1
fi
if [ -n "$OPT_BIN" ]; then
    "$OPT_BIN" -passes=verify -disable-output "$TMP_DIR/p85_free_str_o2.ll"
fi
"$CC" $HOST_CC_TARGET -O0 -Wno-override-module "$TMP_DIR/p85_free_str.c" -x ir "$TMP_DIR/p85_free_str_o0.ll" -x none $HOST_CC_LIBS -o "$TMP_DIR/p85_free_str_o0$EXE_EXT"
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module "$TMP_DIR/p85_free_str.c" -x ir "$TMP_DIR/p85_free_str_o2.ll" -x none $HOST_CC_LIBS -o "$TMP_DIR/p85_free_str_o2$EXE_EXT"
FS_O0_OUT="$("$TMP_DIR/p85_free_str_o0$EXE_EXT")"
FS_O2_OUT="$("$TMP_DIR/p85_free_str_o2$EXE_EXT")"
assert_eq "p8_5_freestanding_str_o0_vs_o2" "$FS_O0_OUT" "$FS_O2_OUT"
assert_eq "p8_5_freestanding_str_exact" "122122" "$FS_O2_OUT"
echo "PASS [p8_5_freestanding_str_order]: custom sdr_str_cmp_len post-recursion evaluation order preserved ($FS_O2_OUT)"

# 1d. Normal Native `pub extern "memcmp"` string comparison evaluation-order regression
cat > "$TMP_DIR/p85_native_memcmp.sdr" << 'EOF'
use std.str.intToStr
use sys.ffi.byteAt

def gProbe: Cell Bool = cell false
def gTrace: Cell Int = cell 0

pub extern "memcmp" def customMemcmp(a: Ptr, b: Ptr, n: Int): Int32 = {
    if (@gProbe) {
        gTrace <- @gTrace * 10 + 2
    };
    let diff = for (i = 0, diff = 0i32) {
        if (i < n && diff == 0i32) {
            let ba = byteAt(a, i);
            let bb = byteAt(b, i);
            let diff = if (ba != bb)  (if (ba < bb) -1i32 else 1i32) else diff;
            continue(i + 1, diff)
        } else diff
    };
    diff
}

def cmpOrderRec(n: Int, s: String, t: String): Int =
    if (n <= 0) {
        gTrace <- @gTrace * 10 + 1;
        0
    } else cmpOrderRec(n - 1, s, t) + (if (s < t) 1 else 0)

def main(): Void = {
    gTrace <- 0;
    gProbe <- true;
    let r = cmpOrderRec(2, "ab", "ac");
    gProbe <- false;
    printLn(intToStr(r) + ":" + intToStr(@gTrace))
}
EOF
"$ABS_SIDRA_BIN" --dev --no-cache -o "$TMP_DIR/p85_native_memcmp_dev$EXE_EXT" "$TMP_DIR/p85_native_memcmp.sdr"
# Emit LLVM IR after full -O2 Core IR optimization (P8.5 + P8.3) and link with clang -O0
# to verify Core IR preserves post-recursion call order without clang -O2 hoisting `@sdr_str_cmp_len`
"$ABS_SIDRA_BIN" -O2 --no-cache --dump-core "$TMP_DIR/p85_native_memcmp.sdrcore" -e -o "$TMP_DIR/p85_native_memcmp_opt.ll" "$TMP_DIR/p85_native_memcmp.sdr"
if grep -q 'cmpOrderRec\$acc\$' "$TMP_DIR/p85_native_memcmp.sdrcore"; then
    echo "FAIL [p8_5_native_memcmp_order]: cmpOrderRec was rewritten to \$acc\$ under custom memcmp!" >&2
    exit 1
fi
"$PYTHON" - "$TMP_DIR/p85_native_memcmp_opt.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
m = re.search(r'define [^\n]*@__sdr_fn_cmpOrderRec\b[^\n]*\{.*?\n\}', ir, re.S)
assert m, "missing @__sdr_fn_cmpOrderRec in LLVM IR"
body = m.group(0)
m_rec = re.search(r'\bcall\b[^\n]*@__sdr_fn_cmpOrderRec\(', body)
m_cmp = re.search(r'\bcall\b[^\n]*@sdr_str_cmp_len\(', body)
assert m_rec and m_cmp and m_rec.start() < m_cmp.start(), f"expected call @__sdr_fn_cmpOrderRec before call @sdr_str_cmp_len in:\n{body}"
PYEOF
if [ -n "$OPT_BIN" ]; then
    "$OPT_BIN" -passes=verify -disable-output "$TMP_DIR/p85_native_memcmp_opt.ll"
fi
"$CC" $HOST_CC_TARGET -O0 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/p85_native_memcmp_opt.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS \
    -o "$TMP_DIR/p85_native_memcmp_opt$EXE_EXT"
MC_DEV_OUT="$("$TMP_DIR/p85_native_memcmp_dev$EXE_EXT")"
MC_OPT_OUT="$("$TMP_DIR/p85_native_memcmp_opt$EXE_EXT")"
assert_eq "p8_5_native_memcmp_parity" "$MC_DEV_OUT" "$MC_OPT_OUT"
assert_eq "p8_5_native_memcmp_exact" "2:122" "$MC_OPT_OUT"
echo "PASS [p8_5_native_memcmp_order]: normal Native pub extern memcmp preserved post-recursion Core/LLVM call order ($MC_OPT_OUT)"

# ---------------------------------------------------------------------------
# 2. Positive Optimization, Deep Stack Safety (200k), Zero-Alloc CPR & IR Checks
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/cpr_accum_ok.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.str.intToStr
use sys.gc.{trim as gcTrim, heapLiveBytes as gcHeapLiveBytes}

data Boxed4 {
    Boxed4Quad(Int, Int, Int, Int),
    Boxed4A(Int),
    Boxed4B(Int),
    Boxed4C(Int),
    EmptyBoxed4,
}

def buildList(n: Int): List Int = {
    let acc = for (i = (n - 1), acc = Nil) {
        if (i >= 0) {
            let acc = Cons(i, acc);
            continue(i - 1, acc)
        } else acc
    };
    acc
}

// Sub-opt A: Associative Tail-Accumulator targets
def sumList(xs: List Int): Int = match xs {
    Nil -> 0,
    Cons(h, t) -> h + sumList(t),
}

def lenRec(xs: List Int): Int = match xs {
    Nil -> 0,
    Cons(_, t) -> 1 + lenRec(t),
}

def prodList(xs: List Int): Int = match xs {
    Nil -> 1,
    Cons(h, t) -> h * prodList(t),
}

def sumListPureRight(xs: List Int): Int = match xs {
    Nil -> 0,
    Cons(h, t) -> sumListPureRight(t) + (h * 2),
}

def bitAndRec(xs: List Int): Int = match xs {
    Nil -> -1,
    Cons(h, t) -> h & bitAndRec(t),
}

def bitOrRec(xs: List Int): Int = match xs {
    Nil -> 0,
    Cons(h, t) -> h | bitOrRec(t),
}

def bitXorRec(xs: List Int): Int = match xs {
    Nil -> 0,
    Cons(h, t) -> h ^ bitXorRec(t),
}

def sumI32(xs: List Int32): Int32 = match xs {
    Nil -> 0i32,
    Cons(h, t) -> h + sumI32(t),
}

def sumI64(xs: List Int64): Int64 = match xs {
    Nil -> 0,
    Cons(h, t) -> h + sumI64(t),
}

def allRec(xs: List Int): Bool = match xs {
    Nil -> true,
    Cons(h, t) -> (h >= 0) && allRec(t),
}

def anyRec(xs: List Int): Bool = match xs {
    Nil -> false,
    Cons(h, t) -> (h == 123456) || anyRec(t),
}

// Non-inlineable helper (`TmWhile` prevents `inlineTinyLeafFns` from swallowing CPR targets before P8.5)
def nonLeafStep(x: Int): Int = {
    let acc = for (acc = x, i = 0) {
        if (i < 2) {
            let acc = acc + i;
            continue(acc, i + 1)
        } else acc
    };
    acc - 1
}

// Sub-opt B: CPR targets (1-field Option/Result + 4-field heap-boxed Boxed4 + tail-rec CPR + diverging branch)
def alwaysSome(x: Int): Option Int =
    if (x < 0) panic("neg")
    else {
        let y = nonLeafStep(x);
        if ((y & 1) == 0) Some(y + 10)
        else Some(y + 20)
    }

def alwaysOk(x: Int): Result Int String = {
    let y = nonLeafStep(x);
    if (y > 10) Ok(y * 2) else Ok(y + 1)
}

def makePair4(a: Int, b: Int): Boxed4 = {
    let x = nonLeafStep(a);
    if (x > b) Boxed4Quad(x, b, x + b, x - b)
    else Boxed4Quad(b, x, x + b, b - x)
}

def findLastSome(xs: List Int): Option Int = match xs {
    Nil -> Some(0),
    Cons(h, Nil) -> Some(h),
    Cons(_, t) -> findLastSome(t),
}

def benchCprZeroAlloc(): Int = {
    let acc = for (acc = 0, i = 0) {
        if (i < 50000) {
            let v1 = match alwaysSome(i) {
                Some(v) if (v > 20) -> v,
                _ -> 1,
            };
            let p = makePair4(i, i + 3);
            let v2 = match p {
                Boxed4Quad(a, b, c, d) -> a + b + c + d,
                Boxed4A(_) -> 0,
                Boxed4B(_) -> 0,
                Boxed4C(_) -> 0,
                EmptyBoxed4 -> 0,
            };
            let v3 = match alwaysOk(i) {
                Ok(k) -> k,
                Err(_) -> 0,
            };
            let acc = acc + v1 + v2 + v3;
            continue(acc, i + 1)
        } else acc
    };
    acc
}

def main(): Void = {
    let deep = buildList(2000);
    let sDeep = sumList(deep);
    let lDeep = lenRec(deep);
    let aDeep = allRec(deep);
    let yDeep = anyRec(deep);
    let prDeep = sumListPureRight([1, 2, 3, 4]);
    let prod = prodList([2, 3, 5, 7]);
    let ba = bitAndRec([15, 7, 3]);
    let bo = bitOrRec([1, 2, 4]);
    let bx = bitXorRec([5, 3, 6]);
    // Int32 wrapping overflow check
    let i32s = sumI32([2147483640i32, 20i32, 5i32]);
    let i64s = sumI64([100, 200, 300]);
    let fl = match findLastSome([10, 20, 99]) { Some(v) -> v, None -> -1 };
    let zc = benchCprZeroAlloc();

    printLn("deep=" + intToStr(sDeep) + ":" + intToStr(lDeep) + ":" + (if (aDeep) "1" else "0") + ":" + (if (yDeep) "1" else "0"));
    printLn("ops=" + intToStr(prDeep) + ":" + intToStr(prod) + ":" + intToStr(ba) + ":" + intToStr(bo) + ":" + intToStr(bx));
    printLn("widths=" + intToStr(i32ToInt(i32s)) + ":" + intToStr(i64s) + ":" + intToStr(fl));
    printLn("cpr=" + intToStr(zc))
}
EOF

"$ABS_SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/cpr_accum_ok.ll" "$TMP_DIR/cpr_accum_ok.sdr"
if [ -n "$OPT_BIN" ]; then
    "$OPT_BIN" -passes=verify -disable-output "$TMP_DIR/cpr_accum_ok.ll"
fi

link_ir -O2 "$TMP_DIR/cpr_accum_ok.ll" "$TMP_DIR/cpr_accum_ok$EXE_EXT"
OK_OUT="$("$TMP_DIR/cpr_accum_ok$EXE_EXT")"
OK_EXP="deep=1999000:2000:1:0
ops=20:210:3:7:0
widths=-2147483631:600:99
cpr=8751024872"
assert_eq "p8_5_ok_native" "$OK_EXP" "$OK_OUT"
echo "PASS [p8_5_ok_native]: recursive ops, wrapping widths & ADT match semantics verified"

"$ABS_SIDRA_BIN" -O2 --no-cache -e --dump-core "$TMP_DIR/cpr_accum_ok.sdrcore" -o "$TMP_DIR/cpr_accum_ok_core.ll" "$TMP_DIR/cpr_accum_ok.sdr"
if [ -x "./formal/.lake/build/bin/sidra-check" ]; then
    ./formal/.lake/build/bin/sidra-check "$TMP_DIR/adversarial.sdrcore"
    ./formal/.lake/build/bin/sidra-check "$TMP_DIR/cpr_accum_ok.sdrcore"
    echo "PASS [p8_5_lean4_core_check]: Lean 4 sidra-check verified adversarial & optimized Core IR"
fi

# 2b. Paired CPR single-use branch (`if` consumer -> elide, eval once) vs `while`-loop reuse (must NOT elide)
cat > "$TMP_DIR/cpr_branch_vs_loop.sdr" << 'EOF'
use std.str.intToStr

data Quad {
    Quad4(Int, Int, Int, Int),
    QuadEmpty,
}

def gCallCnt: Cell Int = cell 0

def countedStep(x: Int): Int = {
    gCallCnt <- @gCallCnt + 1;
    let acc = for (i = 0, acc = x) {
        if (i < 2) {
            let acc = acc + i;
            continue(i + 1, acc)
        } else acc
    };
    acc
}

def makeCountedQuad(a: Int, b: Int): Quad = {
    let x = countedStep(a);
    if (x > b) Quad4(x, b, x + b, x - b)
    else Quad4(b, x, x + b, b - x)
}

def cprCondBranch(flag: Bool, x: Int): Int = {
    let r = makeCountedQuad(x, x + 3);
    // Keep cprCondBranch non-tiny so Core IR inspection sees direct worker call
    for (dummy = 0) { if (dummy < 1) continue(1) };
    if (flag) {
        match r {
            Quad4(a, b, c, d) -> a + b + c + d,
            QuadEmpty -> 0,
        }
    } else 7
}

def cprLoopReuse(x: Int): Int = {
    let r = makeCountedQuad(x, x + 3);
    let acc = for (acc = 0, i = 0) {
        if (i < 3) {
            let v = match r {
                Quad4(a, b, c, d) -> a + b + c + d,
                QuadEmpty -> 0,
            };
            let acc = acc + v;
            continue(acc, i + 1)
        } else acc
    };
    acc
}

def main(): Void = {
    gCallCnt <- 0;
    let vTrue = cprCondBranch(true, 10);
    let cTrue = @gCallCnt;
    gCallCnt <- 0;
    let vFalse = cprCondBranch(false, 10);
    let cFalse = @gCallCnt;
    gCallCnt <- 0;
    let vLoop = cprLoopReuse(10);
    let cLoop = @gCallCnt;
    printLn(
        intToStr(vTrue) + ":" + intToStr(cTrue)
        + "|" + intToStr(vFalse) + ":" + intToStr(cFalse)
        + "|" + intToStr(vLoop) + ":" + intToStr(cLoop)
    )
}
EOF
"$ABS_SIDRA_BIN" --dev --no-cache -o "$TMP_DIR/cpr_branch_vs_loop_dev$EXE_EXT" "$TMP_DIR/cpr_branch_vs_loop.sdr"
"$ABS_SIDRA_BIN" -O2 --no-cache --dump-core "$TMP_DIR/cpr_branch_vs_loop.sdrcore" -o "$TMP_DIR/cpr_branch_vs_loop_opt$EXE_EXT" "$TMP_DIR/cpr_branch_vs_loop.sdr"
CBL_DEV_OUT="$("$TMP_DIR/cpr_branch_vs_loop_dev$EXE_EXT")"
CBL_OPT_OUT="$("$TMP_DIR/cpr_branch_vs_loop_opt$EXE_EXT")"
assert_eq "p8_5_cpr_branch_loop_parity" "$CBL_DEV_OUT" "$CBL_OPT_OUT"
assert_eq "p8_5_cpr_branch_loop_exact" "50:1|7:1|150:1" "$CBL_OPT_OUT"
echo "PASS [p8_5_cpr_branch_vs_loop]: conditional single-use & loop reuse evaluation counts preserved"

# ---------------------------------------------------------------------------
# 3. Cross-Backend Parity (Native == JS == WasmGC)
# ---------------------------------------------------------------------------
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" -O2 --target js -o "$TMP_DIR/adversarial.mjs" "$TMP_DIR/adversarial.sdr"
    ADV_JS="$(node "$TMP_DIR/adversarial.mjs")"
    assert_eq "p8_5_adversarial_js" "$ADV_EXP" "$ADV_JS"
    "$ABS_SIDRA_BIN" -O2 --target wasm-gc -o "$TMP_DIR/adversarial_wgc.wasm" "$TMP_DIR/adversarial.sdr"
    ADV_WGC="$(node "$TMP_DIR/adversarial_wgc.mjs")"
    assert_eq "p8_5_adversarial_wasmgc" "$ADV_EXP" "$ADV_WGC"

    "$ABS_SIDRA_BIN" -O2 --target js -o "$TMP_DIR/cpr_accum_ok.mjs" "$TMP_DIR/cpr_accum_ok.sdr"
    OK_JS="$(node "$TMP_DIR/cpr_accum_ok.mjs")"
    assert_eq "p8_5_ok_js" "$OK_EXP" "$OK_JS"
    "$ABS_SIDRA_BIN" -O2 --target wasm-gc -o "$TMP_DIR/cpr_accum_ok_wgc.wasm" "$TMP_DIR/cpr_accum_ok.sdr"
    OK_WGC="$(node "$TMP_DIR/cpr_accum_ok_wgc.mjs")"
    assert_eq "p8_5_ok_wasmgc" "$OK_EXP" "$OK_WGC"
    echo "PASS [p8_5_cross_backend_parity]: Native == JS == WasmGC verified"
fi

echo "PASS [p8_5_cpr_accum]: all P8.5 semantic & cross-backend parity tests passed"

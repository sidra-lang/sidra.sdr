#!/bin/sh
# Regression, adversarial & cross-backend test suite for P8.5:
# Core IR CPR Unboxing & Associative Tail-Accumulator Transform
set -eu

CC="${CC:-clang}"
SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
ABS_SIDRA_BIN="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
if [ -f "$SIDRA_RUNTIME" ]; then
    SIDRA_RUNTIME="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
fi
EXE_EXT="${EXE_EXT:-}"
export SIDRA_RUNTIME

PYTHON="${PYTHON:-}"
if [ -z "$PYTHON" ]; then
    if command -v python3 >/dev/null 2>&1 && python3 --version >/dev/null 2>&1; then
        PYTHON="python3"
    else
        PYTHON="python"
    fi
fi

OPT_BIN=""
if command -v opt >/dev/null 2>&1; then OPT_BIN="opt"
elif [ -x /opt/homebrew/Cellar/llvm@20/20.1.8/bin/opt ]; then OPT_BIN="/opt/homebrew/Cellar/llvm@20/20.1.8/bin/opt"
elif [ -x /opt/homebrew/opt/llvm@20/bin/opt ]; then OPT_BIN="/opt/homebrew/opt/llvm@20/bin/opt"
elif [ -x /usr/local/opt/llvm@20/bin/opt ]; then OPT_BIN="/usr/local/opt/llvm@20/bin/opt"
fi

UNAME_S="$(uname -s)"
UNAME_M="$(uname -m)"
IS_WIN=0
HOST_CC_TARGET=""
HOST_CC_LIBS=""
HOST_CC_PTHREAD="-pthread"
if [ "${OS:-}" = "Windows_NT" ] || case "$UNAME_S" in MINGW*|MSYS*|CYGWIN*) true ;; *) false ;; esac; then
    IS_WIN=1
    HOST_CC_LIBS="-lws2_32 -lbcrypt -Wl,/STACK:16777216"
    HOST_CC_PTHREAD=""
    EXE_EXT="${EXE_EXT:-.exe}"
elif [ "$UNAME_S" = "Darwin" ]; then
    export MACOSX_DEPLOYMENT_TARGET=14.0
    case "$UNAME_M" in
        arm64|aarch64) HOST_CC_TARGET="-target arm64-apple-macosx14.0" ;;
        x86_64|amd64)  HOST_CC_TARGET="-target x86_64-apple-macosx14.0" ;;
    esac
else
    HOST_CC_LIBS="-lm -ldl"
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_p8_5_tests.XXXXXX")"
if [ "$IS_WIN" = "1" ] && command -v cygpath >/dev/null 2>&1; then
    TMP_DIR="$(cygpath -m "$TMP_DIR")"
fi
trap 'rm -rf "$TMP_DIR"' EXIT

assert_eq() {
    name="$1"
    expected="$2"
    actual="$3"
    expected="$(printf '%s' "$expected" | tr -d '\r')"
    actual="$(printf '%s' "$actual" | tr -d '\r')"
    if [ "$expected" != "$actual" ]; then
        echo "FAIL [$name]: expected:" >&2
        printf '%s\n' "$expected" >&2
        echo "got:" >&2
        printf '%s\n' "$actual" >&2
        exit 1
    fi
}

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

ADV_DEV_OUT=""
"$ABS_SIDRA_BIN" --dev --no-cache -o "$TMP_DIR/adversarial_dev$EXE_EXT" "$TMP_DIR/adversarial.sdr"
ADV_DEV_OUT="$("$TMP_DIR/adversarial_dev$EXE_EXT")"

ADV_STATS="$(SIDRA_CPR_ACCUM_STATS=1 "$ABS_SIDRA_BIN" -O2 --no-cache --dump-core "$TMP_DIR/adversarial.sdrcore" -o "$TMP_DIR/adversarial_opt$EXE_EXT" "$TMP_DIR/adversarial.sdr" 2>&1)"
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

# Verify forbidden functions were NOT rewritten in adversarial.sdrcore / stats
"$PYTHON" - "$TMP_DIR/adversarial.sdrcore" "$ADV_STATS" << 'PYEOF'
import re, sys

core_txt = open(sys.argv[1], encoding="utf-8").read()
stats_txt = sys.argv[2]
m = re.search(r"\[sidra-cpr-accum\]\s+(.*)", stats_txt)
assert m, f"missing [sidra-cpr-accum] stats in: {stats_txt}"

for forbidden in [
    "sumSideRight", "sumCellRight", "sumDivRight",
    "sumFloat", "sumFloat32", "allSideRight",
    "subRec", "divRec", "mixedOpRec",
    "rhsGuardRec", "rhsStrConcatRec",
]:
    assert f"{forbidden}$acc$" not in core_txt, f"forbidden accum rewrite on {forbidden}!"

for forbidden_cpr in ["mkCPoint", "mkMutBox", "cprGuardFallback", "cprMultiConsumer"]:
    assert f"{forbidden_cpr}$cpr$" not in core_txt, f"forbidden CPR split on {forbidden_cpr}!"

# Safe ones SHOULD have been rewritten!
assert "sumSideLeft$acc$" in core_txt, "expected sumSideLeft to be rewritten"
print(f"PASS [p8_5_adversarial_negative_checks]: {m.group(1)}")
PYEOF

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
if grep -q 'panicBeforeGuardTrap\$acc\$' "$TMP_DIR/adv_guard_rhs_panic.sdrcore"; then
    echo "FAIL [p8_5_guard_rhs_panic]: guarded RHS was rewritten to \$acc\$!" >&2
    exit 1
fi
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
    let i = cell 0;
    let diff = cell 0i32;
    while (@i < n && @diff == 0i32) {
        let ba = byteAt(a, @i);
        let bb = byteAt(b, @i);
        if (ba != bb) diff <- (if (ba < bb) -1i32 else 1i32);
        i <- @i + 1
    };
    @diff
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
m = re.search(r'define [^\n]*@cmpOrderRec\b[^\n]*\{.*?\n\}', ir, re.S)
assert m, "missing @cmpOrderRec in LLVM IR"
body = m.group(0)
m_rec = re.search(r'\bcall\b[^\n]*@cmpOrderRec\(', body)
m_cmp = re.search(r'\bcall\b[^\n]*@sdr_str_cmp_len\(', body)
assert m_rec and m_cmp and m_rec.start() < m_cmp.start(), f"expected call @cmpOrderRec before call @sdr_str_cmp_len in:\n{body}"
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
    let i = cell (n - 1);
    let acc = cell Nil;
    while (@i >= 0) {
        acc <- Cons(@i, @acc);
        i <- @i - 1
    };
    @acc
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
    Nil -> 0i64,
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
    let acc = cell x;
    let i = cell 0;
    while (@i < 2) {
        acc <- @acc + @i;
        i <- @i + 1
    };
    @acc - 1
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
    gcTrim();
    let liveBefore = gcHeapLiveBytes();
    let acc = cell 0;
    let i = cell 0;
    while (@i < 50000) {
        let v1 = match alwaysSome(@i) {
            Some(v) if (v > 20) -> v,
            _ -> 1,
        };
        let p = makePair4(@i, @i + 3);
        let v2 = match p {
            Boxed4Quad(a, b, c, d) -> a + b + c + d,
            Boxed4A(_) -> 0,
            Boxed4B(_) -> 0,
            Boxed4C(_) -> 0,
            EmptyBoxed4 -> 0,
        };
        let v3 = match alwaysOk(@i) {
            Ok(k) -> k,
            Err(_) -> 0,
        };
        acc <- @acc + v1 + v2 + v3;
        i <- @i + 1
    };
    let liveAfter = gcHeapLiveBytes();
    let delta = liveAfter - liveBefore;
    if (delta >= 0 && delta < 4096) @acc else -999999
}

def main(): Void = {
    let deep = buildList(200000);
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
    let i64s = sumI64([100i64, 200i64, 300i64]);
    let fl = match findLastSome([10, 20, 99]) { Some(v) -> v, None -> -1 };
    let zc = benchCprZeroAlloc();

    printLn("deep=" + intToStr(sDeep) + ":" + intToStr(lDeep) + ":" + (if (aDeep) "1" else "0") + ":" + (if (yDeep) "1" else "0"));
    printLn("ops=" + intToStr(prDeep) + ":" + intToStr(prod) + ":" + intToStr(ba) + ":" + intToStr(bo) + ":" + intToStr(bx));
    printLn("widths=" + intToStr(i32ToInt(i32s)) + ":" + intToStr(i64s) + ":" + intToStr(fl));
    printLn("cpr=" + intToStr(zc))
}
EOF

OK_STATS="$(SIDRA_CPR_ACCUM_STATS=1 "$ABS_SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/cpr_accum_ok.ll" "$TMP_DIR/cpr_accum_ok.sdr" 2>&1)"
if ! printf '%s\n' "$OK_STATS" | grep -q '\[sidra-cpr-accum\]'; then
    echo "FAIL [p8_5_stats]: expected [sidra-cpr-accum] line, got: $OK_STATS" >&2
    exit 1
fi
if [ -n "$OPT_BIN" ]; then
    "$OPT_BIN" -passes=verify -disable-output "$TMP_DIR/cpr_accum_ok.ll"
fi

"$PYTHON" - "$OK_STATS" "$TMP_DIR/cpr_accum_ok.ll" << 'PYEOF'
import re, sys

stats_txt = sys.argv[1]
ll_txt = open(sys.argv[2], encoding="utf-8").read()

m = re.search(r"\[sidra-cpr-accum\]\s+(.*)", stats_txt)
assert m, f"missing [sidra-cpr-accum] line in: {stats_txt}"
kv = dict(item.split("=", 1) for item in m.group(1).split())
for k in ["accum_rewritten", "cpr_split", "cpr_elided"]:
    assert int(kv.get(k, 0)) > 0, f"expected {k} > 0, got {kv}"

# Check generated LLVM IR:
# 1) sumList$acc$, lenRec$acc$ exist and only perform tail calls (no non-tail recursion)
for fn in ["sumList", "lenRec"]:
    acc_m = re.search(rf'define [^\n]*@"{re.escape(fn)}\$acc\$[0-9]+"[^\n]*\{{.*?\n\}}', ll_txt, re.S)
    assert acc_m, f"missing {fn}$acc$ in LLVM IR"
    acc_ir = acc_m.group(0)
    calls = re.findall(r'(?:tail\s+)?call[^\n]*@"' + re.escape(fn) + r'\$acc\$[0-9]+"', acc_ir)
    assert calls and all(c.startswith("tail call") for c in calls), f"{fn}$acc$ has non-tail call: {calls}"

# 2) allRec is rewritten to tail-recursive Bool without allocating an acc param
all_m = re.search(r'define [^\n]*@allRec\b[^\n]*\{.*?\n\}', ll_txt, re.S)
assert all_m, "missing allRec in LLVM IR"
all_calls = re.findall(r'(?:tail\s+)?call[^\n]*@allRec\b', all_m.group(0))
assert all_calls and all(c.startswith("tail call") for c in all_calls), f"allRec has non-tail call: {all_calls}"

# 3) benchCprZeroAlloc has ZERO gc_alloc/tlab_alloc calls and ZERO tag switches (cpr workers were unboxed and/or inlined)!
bench_m = re.search(r'define [^\n]*@benchCprZeroAlloc\b[^\n]*\{.*?\n\}', ll_txt, re.S)
assert bench_m, "missing benchCprZeroAlloc in LLVM IR"
bench_ir = bench_m.group(0)
assert "gc_alloc" not in bench_ir and "tlab_alloc" not in bench_ir, f"unexpected GC/TLAB alloc inside benchCprZeroAlloc:\n{bench_ir}"
assert "switch " not in bench_ir, f"unexpected ADT tag switch inside benchCprZeroAlloc:\n{bench_ir}"

print(f"PASS [p8_5_ir_verified]: {m.group(1)}")
PYEOF

"$ABS_SIDRA_BIN" -O2 --no-cache --dump-core "$TMP_DIR/cpr_accum_ok.sdrcore" -o "$TMP_DIR/cpr_accum_ok$EXE_EXT" "$TMP_DIR/cpr_accum_ok.sdr"
OK_OUT="$("$TMP_DIR/cpr_accum_ok$EXE_EXT")"
OK_EXP="deep=19999900000:200000:1:1
ops=20:210:3:7:0
widths=-2147483631:600:99
cpr=8751024872"
assert_eq "p8_5_ok_native" "$OK_EXP" "$OK_OUT"
echo "PASS [p8_5_ok_native]: 200k deep-list stack safety, wrapping widths & zero-alloc CPR verified"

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
    let i = cell 0;
    let acc = cell x;
    while (@i < 2) {
        acc <- @acc + @i;
        i <- @i + 1
    };
    @acc
}

def makeCountedQuad(a: Int, b: Int): Quad = {
    let x = countedStep(a);
    if (x > b) Quad4(x, b, x + b, x - b)
    else Quad4(b, x, x + b, b - x)
}

def cprCondBranch(flag: Bool, x: Int): Int = {
    let r = makeCountedQuad(x, x + 3);
    // Keep cprCondBranch non-tiny so Core IR inspection sees direct worker call
    let dummy = cell 0;
    while (@dummy < 1) { dummy <- 1 };
    if (flag) {
        match r {
            Quad4(a, b, c, d) -> a + b + c + d,
            QuadEmpty -> 0,
        }
    } else 7
}

def cprLoopReuse(x: Int): Int = {
    let r = makeCountedQuad(x, x + 3);
    let acc = cell 0;
    let i = cell 0;
    while (@i < 3) {
        let v = match r {
            Quad4(a, b, c, d) -> a + b + c + d,
            QuadEmpty -> 0,
        };
        acc <- @acc + v;
        i <- @i + 1
    };
    @acc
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
CBL_STATS="$(SIDRA_CPR_ACCUM_STATS=1 "$ABS_SIDRA_BIN" -O2 --no-cache --dump-core "$TMP_DIR/cpr_branch_vs_loop.sdrcore" -o "$TMP_DIR/cpr_branch_vs_loop_opt$EXE_EXT" "$TMP_DIR/cpr_branch_vs_loop.sdr" 2>&1)"
CBL_DEV_OUT="$("$TMP_DIR/cpr_branch_vs_loop_dev$EXE_EXT")"
CBL_OPT_OUT="$("$TMP_DIR/cpr_branch_vs_loop_opt$EXE_EXT")"
assert_eq "p8_5_cpr_branch_loop_parity" "$CBL_DEV_OUT" "$CBL_OPT_OUT"
assert_eq "p8_5_cpr_branch_loop_exact" "50:1|7:1|150:1" "$CBL_OPT_OUT"
"$PYTHON" - "$TMP_DIR/cpr_branch_vs_loop.sdrcore" "$CBL_STATS" << 'PYEOF'
import re, sys

txt = open(sys.argv[1], encoding="utf-8").read()
stats_txt = sys.argv[2]
m_st = re.search(r"\[sidra-cpr-accum\]\s+(.*)", stats_txt)
assert m_st, f"missing [sidra-cpr-accum] stats in: {stats_txt}"
kv = dict(item.split("=", 1) for item in m_st.group(1).split())
assert kv.get("cpr_split") == "1" and kv.get("cpr_elided") == "1", f"expected cpr_split=1 cpr_elided=1, got {kv}"

m_cond = re.search(r'\(fun "[^"]*cprCondBranch".*?(?=\n\s*\(fun |\n\s*\)|\Z)', txt, re.S)
m_loop = re.search(r'\(fun "[^"]*cprLoopReuse".*?(?=\n\s*\(fun |\n\s*\)|\Z)', txt, re.S)
assert m_cond and m_loop, "missing cprCondBranch or cprLoopReuse in Core dump"
cond_ir, loop_ir = m_cond.group(0), m_loop.group(0)
assert "$cpr$" in cond_ir and "(ptuple" in cond_ir, f"expected unboxed CPR tuple in cprCondBranch:\n{cond_ir}"
assert '(make-data "Quad"' not in cond_ir, f"unexpected Quad allocation in cprCondBranch:\n{cond_ir}"
assert "$cpr$" not in loop_ir, f"loop-reused binder must NOT be CPR-elided:\n{loop_ir}"
PYEOF
echo "PASS [p8_5_cpr_branch_vs_loop]: conditional single-use CPR unboxed (1 eval) & loop reuse kept boxed (1 eval)"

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
    echo "PASS [p8_5_cross_backend_parity]: Native == JS == WasmGC verified (including 200k deep list)"
fi

# ---------------------------------------------------------------------------
# 4. `$acc$` / `$cpr$` / C `extLink` Symbol Collision Avoidance Regression
# ---------------------------------------------------------------------------
mkdir -p "$TMP_DIR/ext_clash"
cat > "$TMP_DIR/ext_clash/probe.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr

def sumSample(xs: List Int): Int = match xs {
    Nil -> 0,
    Cons(h, t) -> h + sumSample(t),
}

def cprSample(x: Int): Option Int = {
    let acc = cell x;
    let i = cell 0;
    while (@i < 2) {
        acc <- @acc + @i;
        i <- @i + 1
    };
    let y = @acc - 1;
    if (y > 0) Some(y) else Some(0)
}

extern "ordinaryLink" def externalValue(): Int

def main(): Void = {
    let v = match cprSample(2) { Some(k) -> k, None -> 0 };
    printLn(intToStr(sumSample([1]) + v + externalValue()))
}
EOF
"$ABS_SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/ext_clash/probe.ll" "$TMP_DIR/ext_clash/probe.sdr"
CLASH_SYMS="$("$PYTHON" - "$TMP_DIR/ext_clash/probe.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
m_acc = re.search(r'^define [^\n]*@"(sumSample\$acc\$[0-9]+)"\(', ir, re.M)
m_cpr = re.search(r'^define [^\n]*@"(cprSample\$cpr\$[0-9]+)"\(', ir, re.M)
assert m_acc, "expected synthesized sumSample$acc$ helper in probed IR"
assert m_cpr, "expected synthesized cprSample$cpr$ helper in probed IR"
print(f"{m_acc.group(1)} {m_cpr.group(1)}")
PYEOF
)"
for CLASH_SYM in $CLASH_SYMS; do
    CASE_TAG="$(printf '%s' "$CLASH_SYM" | tr '$' '_')"
    "$PYTHON" - "$TMP_DIR/ext_clash/probe.sdr" "$TMP_DIR/ext_clash/${CASE_TAG}.sdr" "$TMP_DIR/ext_clash/${CASE_TAG}.c" "$CLASH_SYM" << 'PYEOF'
import sys
src_path, out_sdr, out_c, link_name = sys.argv[1:5]
src = open(src_path, encoding="utf-8").read().replace('"ordinaryLink"', f'"{link_name}"')
open(out_sdr, "w", encoding="utf-8").write(src)
open(out_c, "w", encoding="utf-8").write(
    f"#include <stdint.h>\nint64_t {link_name}(void) {{ return 39; }}\n"
)
PYEOF
    "$CC" $HOST_CC_TARGET -O2 -c "$TMP_DIR/ext_clash/${CASE_TAG}.c" -o "$TMP_DIR/ext_clash/${CASE_TAG}.o"
    "$ABS_SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/ext_clash/${CASE_TAG}.ll" "$TMP_DIR/ext_clash/${CASE_TAG}.sdr"
    if [ -n "$OPT_BIN" ]; then
        "$OPT_BIN" -passes=verify -disable-output "$TMP_DIR/ext_clash/${CASE_TAG}.ll"
    fi
    "$PYTHON" - "$TMP_DIR/ext_clash/${CASE_TAG}.ll" "$CLASH_SYM" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
clash_sym = sys.argv[2]
assert re.search(rf'^declare [^\n]*@"{re.escape(clash_sym)}"\(', ir, re.M), f"missing extern declare for {clash_sym}"
assert not re.search(rf'^define [^\n]*@"{re.escape(clash_sym)}"\(', ir, re.M), f"synthesized symbol collided with {clash_sym}!"
assert re.search(r'^define [^\n]*@"sumSample\$acc\$[0-9]+"\(', ir, re.M), "expected non-colliding sumSample$acc$ helper"
assert re.search(r'^define [^\n]*@"cprSample\$cpr\$[0-9]+"\(', ir, re.M), "expected non-colliding cprSample$cpr$ helper"
PYEOF
    "$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
        -x ir "$TMP_DIR/ext_clash/${CASE_TAG}.ll" -x none "$TMP_DIR/ext_clash/${CASE_TAG}.o" "$SIDRA_RUNTIME" $HOST_CC_LIBS \
        -o "$TMP_DIR/ext_clash/${CASE_TAG}$EXE_EXT"
    CLASH_OUT="$("$TMP_DIR/ext_clash/${CASE_TAG}$EXE_EXT")"
    assert_eq "p8_5_extlink_collision_${CASE_TAG}" "42" "$CLASH_OUT"
done
echo "PASS [p8_5_extlink_collision]: \$acc\$ & \$cpr\$ helpers avoided extLink collisions ($CLASH_SYMS -> 42)"

# 4b. Explicit `@c_export` (`pub extern "<cSym>"`) collision avoidance regression
mkdir -p "$TMP_DIR/cexport_clash"
cat > "$TMP_DIR/cexport_clash/probe.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr

def sumSample(xs: List Int): Int = match xs {
    Nil -> 0,
    Cons(h, t) -> h + sumSample(t),
}

def cprSample(x: Int): Option Int = {
    let acc = cell x;
    let i = cell 0;
    while (@i < 2) {
        acc <- @acc + @i;
        i <- @i + 1
    };
    let y = @acc - 1;
    if (y > 0) Some(y) else Some(0)
}

extern "p85_call_cexport" def callCExport(): Int
pub extern "ordinaryCExport" def cExportedVal(): Int = 39

def main(): Void = {
    let v = match cprSample(2) { Some(k) -> k, None -> 0 };
    printLn(intToStr(sumSample([1]) + v + callCExport()))
}
EOF
for CLASH_SYM in $CLASH_SYMS; do
    CASE_TAG="cexp_$(printf '%s' "$CLASH_SYM" | tr '$' '_')"
    "$PYTHON" - "$TMP_DIR/cexport_clash/probe.sdr" "$TMP_DIR/cexport_clash/${CASE_TAG}.sdr" "$TMP_DIR/cexport_clash/${CASE_TAG}.c" "$CLASH_SYM" << 'PYEOF'
import sys
src_path, out_sdr, out_c, link_name = sys.argv[1:5]
src = open(src_path, encoding="utf-8").read().replace('"ordinaryCExport"', f'"{link_name}"')
open(out_sdr, "w", encoding="utf-8").write(src)
open(out_c, "w", encoding="utf-8").write(
    f"#include <stdint.h>\nextern int64_t {link_name}(void);\nint64_t p85_call_cexport(void) {{ return {link_name}(); }}\n"
)
PYEOF
    "$CC" $HOST_CC_TARGET -O2 -c "$TMP_DIR/cexport_clash/${CASE_TAG}.c" -o "$TMP_DIR/cexport_clash/${CASE_TAG}.o"
    "$ABS_SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/cexport_clash/${CASE_TAG}.ll" "$TMP_DIR/cexport_clash/${CASE_TAG}.sdr"
    if [ -n "$OPT_BIN" ]; then
        "$OPT_BIN" -passes=verify -disable-output "$TMP_DIR/cexport_clash/${CASE_TAG}.ll"
    fi
    "$PYTHON" - "$TMP_DIR/cexport_clash/${CASE_TAG}.ll" "$CLASH_SYM" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
clash_sym = sys.argv[2]
defs = re.findall(rf'^define [^\n]*@"{re.escape(clash_sym)}"\(', ir, re.M)
assert len(defs) == 1, f"expected single @c_export definition for {clash_sym}, found {len(defs)}"
assert re.search(r'^define [^\n]*@"sumSample\$acc\$[0-9]+"\(', ir, re.M), "expected non-colliding sumSample$acc$ helper"
assert re.search(r'^define [^\n]*@"cprSample\$cpr\$[0-9]+"\(', ir, re.M), "expected non-colliding cprSample$cpr$ helper"
PYEOF
    "$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
        -x ir "$TMP_DIR/cexport_clash/${CASE_TAG}.ll" -x none "$TMP_DIR/cexport_clash/${CASE_TAG}.o" "$SIDRA_RUNTIME" $HOST_CC_LIBS \
        -o "$TMP_DIR/cexport_clash/${CASE_TAG}$EXE_EXT"
    CEXP_OUT="$("$TMP_DIR/cexport_clash/${CASE_TAG}$EXE_EXT")"
    assert_eq "p8_5_cexport_collision_${CASE_TAG}" "42" "$CEXP_OUT"
done
echo "PASS [p8_5_cexport_collision]: \$acc\$ & \$cpr\$ helpers avoided @c_export collisions ($CLASH_SYMS -> 42)"

echo "PASS [p8_5_cpr_accum]: all P8.5 CPR & associative tail-accumulator tests passed"

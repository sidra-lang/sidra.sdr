#!/bin/sh
# Targeted regression & adversarial tests for P8.3:
# Core IR Pure-Call LICM (`PureTotal`) and Dominator-Based Cross-Safepoint CSE (`PureReadOnly`).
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
    if command -v python3 >/dev/null 2>&1; then PYTHON=python3
    else PYTHON=python; fi
fi

UNAME_S="$(uname -s)"
UNAME_M="$(uname -m)"
HOST_CC_TARGET=""
if [ "$UNAME_S" = "Darwin" ]; then
    export MACOSX_DEPLOYMENT_TARGET=14.0
    case "$UNAME_M" in
        arm64|aarch64) HOST_CC_TARGET="-target arm64-apple-macosx14.0" ;;
        x86_64|amd64)  HOST_CC_TARGET="-target x86_64-apple-macosx14.0" ;;
    esac
fi

OPT_BIN=""
if command -v opt >/dev/null 2>&1; then OPT_BIN="opt"
elif [ -x /opt/homebrew/opt/llvm@20/bin/opt ]; then OPT_BIN="/opt/homebrew/opt/llvm@20/bin/opt"
elif [ -x /usr/local/opt/llvm@20/bin/opt ]; then OPT_BIN="/usr/local/opt/llvm@20/bin/opt"
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_p8_3_tests.XXXXXX")"
if [ "${OS:-}" = "Windows_NT" ] && command -v cygpath >/dev/null 2>&1; then
    TMP_DIR="$(cygpath -m "$TMP_DIR")"
fi
trap 'rm -rf "$TMP_DIR"' EXIT

PASS=0

assert_eq() {
    name="$1"
    expected="$2"
    actual="$3"
    expected="$(printf '%s' "$expected" | tr -d '\r')"
    actual="$(printf '%s' "$actual" | tr -d '\r')"
    if [ "$expected" != "$actual" ]; then
        echo "FAIL [$name]: expected '$expected', got '$actual'" >&2
        exit 1
    fi
    echo "PASS [$name]: $actual"
    PASS=$((PASS + 1))
}

verify_ir() {
    ll="$1"
    if [ -n "$OPT_BIN" ]; then
        "$OPT_BIN" -passes=verify -disable-output "$ll"
    fi
}

# ==============================================================================
# 1. Adversarial Safety Guardrails (Must NEVER misoptimize)
# ==============================================================================
cat > "$TMP_DIR/p83_guardrails.sdr" << 'EOF'
use std.str.{intToStr}
use std.vec.{vecNew, vecPush, vecLen}
use std.map.{mapNew, mapInsert, mapLen}
use std.option.{Option, Some, None}

def gCounter: Cell Int = cell 0
def gMutState: Cell Int = cell 10

// Mutual recursion where `mutRecA` indirectly reads a global `Cell`
def mutRecA(n: Int): Int =
    if (n <= 0) @gMutState
    else mutRecB(n - 1) + 1

def mutRecB(n: Int): Int =
    if (n <= 0) mutRecA(0)
    else mutRecA(n - 1) + 2

def sideTouch(tag: String, v: Int): Int = {
    gCounter <- @gCounter + 1;
    printLn(tag + ":" + intToStr(v));
    v + @gCounter
}

def pureDouble(x: Int): Int = x * 2 + 1

def zeroTripGuard(empty: ImmArray Int, flag: Bool): Int = {
    let acc = cell 0;
    while (flag) {
        let a = immArrayGet(empty, 0);
        let b = 1 / 0;
        let c = floatToInt(0.0 / 0.0);
        let d = i32ToInt(floatToI32(0.0 / 0.0));
        let e = floatToI64(0.0 / 0.0);
        let f = f32ToInt(0.0f32 / 0.0f32);
        acc <- @acc + a + b + c + d + e + f
    };
    @acc
}

def mutCellAndArrayGuard(n: Int): String = {
    let c = cell 1;
    let i = cell 0;
    let sum = cell 0;
    while (@i < n) {
        let v = @c;
        c <- v + 1;
        sum <- @sum + v;
        i <- @i + 1
    };
    let mutArr = arrayNew(2, 5);
    let r0 = arrayGet(mutArr, 0);
    arraySet(mutArr, 0, 99);
    let r1 = arrayGet(mutArr, 0);
    intToStr(@sum) + ":" + intToStr(r0) + ":" + intToStr(r1)
}

def mutIdentityGuard(): String = {
    let c1 = cell 0;
    let c2 = cell 0;
    c1 <- 42;
    let v1 = vecNew();
    let v2 = vecNew();
    vecPush(v1, 7);
    let m1 = mapNew();
    let m2 = mapNew();
    mapInsert(m1, "k", 9);
    intToStr(@c2) + ":" + intToStr(vecLen(v2)) + ":" + intToStr(mapLen(m2))
}

def shadowingGuard(s: String, opt: Option String): String = {
    let a = strLen(s);
    let rMatch = match opt {
        Some(s) -> strLen(s),
        None -> 0,
    };
    let s = "much_longer_shadowed_string";
    let b = strLen(s);
    let x = 10;
    let x = x + 1;
    let y = x + 1;
    let loopSum = cell 0;
    let i = cell 0;
    while (@i < 2) {
        let l1 = strLen(s);
        let s = "xy";
        let l2 = strLen(s);
        loopSum <- @loopSum + l1 + l2;
        i <- @i + 1
    };
    intToStr(a) + ":" + intToStr(rMatch) + ":" + intToStr(b) + ":" + intToStr(y) + ":" + intToStr(@loopSum)
}

def branchGuard(cond: Bool, s: String, x: Int): String = {
    let safeByte = if (cond) strByteAt(s, 99) else 0;
    let chosenPure = if (cond) pureDouble(x) else pureDouble(x + 1);
    let chosenSide = if (cond) sideTouch("then", x) else sideTouch("else", x);
    intToStr(safeByte) + ":" + intToStr(chosenPure) + ":" + intToStr(chosenSide)
}

def argOrderGuard(s: String): Int = {
    let f = (a: Int, b: Int) -> a * 100 + b;
    f(sideTouch("arg0", 1), sideTouch("arg1", 2))
}

def mutualRecGuard(): String = {
    let r1 = mutRecB(4);
    gMutState <- 100;
    let r2 = mutRecB(4);
    intToStr(r1) + ":" + intToStr(r2)
}

def main(): Void = {
    let empty = arrayFreeze(arrayNew(0, 0));
    let z = zeroTripGuard(empty, false);
    let mc = mutCellAndArrayGuard(4);
    let mid = mutIdentityGuard();
    let sh = shadowingGuard("hi", Some("abc"));
    let br = branchGuard(false, "hi", 5);
    let ord = argOrderGuard("ok");
    let mr = mutualRecGuard();
    printLn(intToStr(z) + "|" + mc + "|" + mid + "|" + sh + "|" + br + "|" + intToStr(ord) + "|" + mr)
}
EOF

EXP_GUARD="then/else check"
"$ABS_SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O0 -o "$TMP_DIR/guard_o0$EXE_EXT" "$TMP_DIR/p83_guardrails.sdr"
"$ABS_SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/guard_o2$EXE_EXT" "$TMP_DIR/p83_guardrails.sdr"
"$ABS_SIDRA_BIN" -e -O2 -o "$TMP_DIR/guard_o2.ll" "$TMP_DIR/p83_guardrails.sdr"
verify_ir "$TMP_DIR/guard_o2.ll"

OUT_O0="$("$TMP_DIR/guard_o0$EXE_EXT")"
OUT_O2="$("$TMP_DIR/guard_o2$EXE_EXT")"
assert_eq "p83_guardrails_o0_vs_o2" "$OUT_O0" "$OUT_O2"
EXP_OUT_GUARD="$(printf 'else:5\narg0:1\narg1:2\n0|10:5:99|0:0:0|2:3:27:12:58|0:13:6|305|16:106')"
assert_eq "p83_guardrails_exact_output" "$EXP_OUT_GUARD" "$OUT_O2"

if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" --target js -O2 -o "$TMP_DIR/guard.mjs" "$TMP_DIR/p83_guardrails.sdr"
    assert_eq "p83_guardrails_js" "$EXP_OUT_GUARD" "$(node "$TMP_DIR/guard.mjs")"
    "$ABS_SIDRA_BIN" --target wasm-gc -O2 -o "$TMP_DIR/guard_wgc.wasm" "$TMP_DIR/p83_guardrails.sdr"
    assert_eq "p83_guardrails_wasmgc" "$EXP_OUT_GUARD" "$(node "$TMP_DIR/guard_wgc.mjs")"
fi

# ==============================================================================
# 2. Positive LICM & Cross-Safepoint CSE Verification (Stats + LLVM IR + 3 Backends)
# ==============================================================================
cat > "$TMP_DIR/p83_positive.sdr" << 'EOF'
use std.str.{strHash, strStartsWith, strContains, intToStr}
use std.option.{Option, Some, None}

def pureConfigDecode(k: Int, tag: Option Int): Int =
    match tag {
        Some(v) -> {
            let a = (k * 31) ^ (v + 7);
            let b = (a * 17 + 13) ^ (a >>> 3);
            let c = (b + k * 5) ^ (v * 11 + 3);
            (c & 65535) + (a & 255) + 13
        },
        None -> {
            let a = (k * 17) ^ 99;
            let b = (a * 13 + 7) ^ (a >>> 2);
            (b & 65535) + 29
        },
    }

def pureRecursiveLookup(xs: List Int, target: Int): Int = match xs {
    Nil -> -1,
    Cons(h, t) -> if (h == target) h * 10 else pureRecursiveLookup(t, target),
}

def licmHotLoop(s: String, imm: ImmArray Int, mutArr: MutArray Int, k: Int, opt: Option Int, iters: Int): Int = {
    let acc = cell 0;
    let i = cell 0;
    while (@i < iters) {
        let len1 = strLen(s);
        let len2 = immArrayLen(imm);
        let len3 = arrayLen(mutArr);
        let cfg = pureConfigDecode(k, opt);
        let tagBits = match opt { Some(_) -> 1, None -> 0 };
        acc <- @acc + len1 + len2 + len3 + cfg + tagBits;
        i <- @i + 1
    };
    @acc
}

def cseCrossSafepoint(s: String, pfx: String, sub: String, imm: ImmArray Int, xs: List Int, a: Int, b: Int): Int = {
    let c = cell 0;
    let h1 = strHash(s);
    let sw1 = strStartsWith(s, pfx);
    let ct1 = strContains(s, sub);
    let ia1 = immArrayGet(imm, 1);
    let rec1 = pureRecursiveLookup(xs, 20);
    let q1 = a / b;

    // Intervening safepoints: printLn, GC heap allocation, and Cell mutation
    printLn("safepoint:" + intToStr(h1));
    let tmpAlloc = Cons(h1, Cons(ia1, Nil));
    let allocLen = match tmpAlloc { Cons(_, Cons(_, _)) -> 2, _ -> 0 };
    c <- allocLen + 5;

    let h2 = strHash(s);
    let sw2 = strStartsWith(s, pfx);
    let ct2 = strContains(s, sub);
    let ia2 = immArrayGet(imm, 1);
    let rec2 = pureRecursiveLookup(xs, 20);
    let q2 = a / b;

    let bonus = (if (sw1 && sw2) 10 else 0) + (if (ct1 && ct2) 20 else 0);
    h1 + h2 + ia1 + ia2 + rec1 + rec2 + q1 + q2 + bonus + @c
}

def main(): Void = {
    let m = arrayNew(3, 11);
    let imm = arrayFreeze(m);
    let lRes = licmHotLoop("abcdef", imm, m, 7, Some(4), 5);
    let xs = [10, 20, 30];
    let cRes = cseCrossSafepoint("hello_sidra_world", "hello", "sidra", imm, xs, 84, 3);
    printLn(intToStr(lRes) + "|" + intToStr(cRes))
}
EOF

STATS_ERR="$TMP_DIR/pos_stats.err"
SIDRA_LICM_STATS=1 "$ABS_SIDRA_BIN" -e -O2 -o "$TMP_DIR/p83_positive.ll" "$TMP_DIR/p83_positive.sdr" 2>"$STATS_ERR"
verify_ir "$TMP_DIR/p83_positive.ll"

"$PYTHON" - "$STATS_ERR" "$TMP_DIR/p83_positive.ll" << 'PYEOF'
import re, sys

stats = open(sys.argv[1]).read()
ll = open(sys.argv[2]).read()

m = re.search(r"\[sidra-licm\] licm_hoisted=(\d+) cse_eliminated=(\d+)", stats)
assert m, f"Expected [sidra-licm] stats line, got:\n{stats}"
licm_n, cse_n = int(m.group(1)), int(m.group(2))
assert licm_n >= 4, f"Expected licm_hoisted >= 4, got {licm_n} ({stats})"
assert cse_n >= 5, f"Expected cse_eliminated >= 5, got {cse_n} ({stats})"

def fn_body(name):
    pat = re.compile(r'^define\b[^\n]*@"?(?:\$root\.)?' + re.escape(name) + r'"?\([^\n]*\)\s*(?:[^{]*)\{(.*?)\n\}', re.M | re.S)
    m = pat.search(ll)
    assert m, f"Could not find LLVM function {name}"
    return m.group(1)

licm_ir = fn_body("licmHotLoop")
# Pure config decode must be hoisted out of the loop body and invoked only once before loop entry
cfg_calls = re.findall(r'call\b[^\n]*@"?(?:\$root\.)?pureConfigDecode"?', licm_ir)
assert len(cfg_calls) == 1, f"Expected 1 hoisted pureConfigDecode call in licmHotLoop, got {len(cfg_calls)}"
while_pos = licm_ir.find("while.cond")
if while_pos < 0:
    while_pos = licm_ir.find("br label")
cfg_pos = licm_ir.find("pureConfigDecode")
assert cfg_pos >= 0 and (while_pos < 0 or cfg_pos < while_pos), "pureConfigDecode must appear before loop header"

cse_ir = fn_body("cseCrossSafepoint")
for callee in ["strHash", "strStartsWith", "strContains", "pureRecursiveLookup"]:
    calls = re.findall(r'call\b[^\n]*@"?[^"\s]*' + re.escape(callee) + r'"?\(', cse_ir)
    assert len(calls) == 1, f"Expected exactly 1 call to {callee} in cseCrossSafepoint after CSE, got {len(calls)}"

# Cross-safepoint immArrayGet bounds trap helper or array load should also be deduplicated (only 1 array elem load)
print(f"Verified LICM & CSE IR: licm_hoisted={licm_n}, cse_eliminated={cse_n}")
PYEOF

"$ABS_SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p83_positive$EXE_EXT" "$TMP_DIR/p83_positive.sdr"
EXP_POS="$("$TMP_DIR/p83_positive$EXE_EXT")"
"$ABS_SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O0 -o "$TMP_DIR/p83_positive_o0$EXE_EXT" "$TMP_DIR/p83_positive.sdr"
assert_eq "p83_positive_o2_vs_o0" "$("$TMP_DIR/p83_positive_o0$EXE_EXT")" "$EXP_POS"

if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" --target js -O2 -o "$TMP_DIR/p83_positive.mjs" "$TMP_DIR/p83_positive.sdr"
    assert_eq "p83_positive_js" "$EXP_POS" "$(node "$TMP_DIR/p83_positive.mjs")"
    "$ABS_SIDRA_BIN" --target wasm-gc -O2 -o "$TMP_DIR/p83_positive_wgc.wasm" "$TMP_DIR/p83_positive.sdr"
    assert_eq "p83_positive_wasmgc" "$EXP_POS" "$(node "$TMP_DIR/p83_positive_wgc.mjs")"
fi

# ==============================================================================
# 3. Verified-Opt (`prepareVerifiedOptCore`) + `--dump-core` + Optional Lean 4 Check
# ==============================================================================
cat > "$TMP_DIR/p83_vopt.sdr" << 'EOF'
use std.str.intToStr

pub verified def vPureSum(s: String, n: Int): Int
    requires n >= 0
= {
    let acc = cell 0;
    let i = cell 0;
    while (@i < n) {
        let len = strLen(s);
        acc <- @acc + len + @i;
        i <- @i + 1
    };
    @acc
}

def main(): Void = {
    let r1 = vPureSum("sidra", 4);
    printLn("v:" + intToStr(r1))
}
EOF

if command -v z3 >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" --verified-opt --dump-core "$TMP_DIR/p83_vopt.sdrcore" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p83_vopt$EXE_EXT" "$TMP_DIR/p83_vopt.sdr"
    assert_eq "p83_verified_opt" "v:26" "$("$TMP_DIR/p83_vopt$EXE_EXT")"
fi

"$ABS_SIDRA_BIN" --dump-core "$TMP_DIR/p83_positive.sdrcore" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p83_pos_core$EXE_EXT" "$TMP_DIR/p83_positive.sdr"
if [ -x "./formal/.lake/build/bin/sidra-check" ]; then
    if [ -f "$TMP_DIR/p83_vopt.sdrcore" ]; then
        ./formal/.lake/build/bin/sidra-check "$TMP_DIR/p83_vopt.sdrcore"
    fi
    ./formal/.lake/build/bin/sidra-check "$TMP_DIR/p83_positive.sdrcore"
    echo "PASS [p83_lean_verify_core]: formal sidra-check accepted optimized Core IR"
    PASS=$((PASS + 1))
fi

# ==============================================================================
# 4. Trap-Order Preservation (`cseWrapFloats` non-dominated div0 before strByteAt OOB)
# ==============================================================================
cat > "$TMP_DIR/p83_trap_order.sdr" << 'EOF'
def combineTwo(a: Int, b: Int): Int = {
    let t1 = (a ^ 17) + (b ^ 31);
    let t2 = (t1 * 3 + 5) ^ (a + b * 7);
    let t3 = (t2 + 11) ^ (t1 * 13);
    t1 + t2 + t3
}

def testTrapOrder(cond: Bool, x: Int, s: String): Int = {
    let alt = if (cond) (1 / x) else 0;
    let r = combineTwo(1 / x, strByteAt(s, 99));
    alt + r + strByteAt(s, 99)
}

def main(): Void = {
    let _ = testTrapOrder(false, 0, "hi");
    ()
}
EOF

"$ABS_SIDRA_BIN" -e -O2 -o "$TMP_DIR/p83_trap_order.ll" "$TMP_DIR/p83_trap_order.sdr"
verify_ir "$TMP_DIR/p83_trap_order.ll"
"$ABS_SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p83_trap_order$EXE_EXT" "$TMP_DIR/p83_trap_order.sdr"

set +e
TRAP_NAT_ERR="$("$TMP_DIR/p83_trap_order$EXE_EXT" 2>&1)"
TRAP_NAT_RC=$?
set -e
if [ "$TRAP_NAT_RC" -eq 0 ]; then
    echo "FAIL [p83_trap_order_native]: expected non-zero div0 trap, exited 0" >&2
    exit 1
fi
case "$TRAP_NAT_ERR" in
    *"division or remainder by zero"*) ;;
    *)
        echo "FAIL [p83_trap_order_native]: expected division-by-zero panic before string OOB, got: $TRAP_NAT_ERR" >&2
        exit 1
        ;;
esac
echo "PASS [p83_trap_order_native]: preserved div0 panic before dominated strByteAt OOB"
PASS=$((PASS + 1))

if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" --target js -O2 -o "$TMP_DIR/p83_trap_order.mjs" "$TMP_DIR/p83_trap_order.sdr"
    set +e
    TRAP_JS_ERR="$(node "$TMP_DIR/p83_trap_order.mjs" 2>&1)"
    TRAP_JS_RC=$?
    set -e
    if [ "$TRAP_JS_RC" -eq 0 ]; then
        echo "FAIL [p83_trap_order_js]: expected non-zero div0 trap, exited 0" >&2
        exit 1
    fi
    case "$TRAP_JS_ERR" in
        *"Sidra division by zero"*) ;;
        *)
            echo "FAIL [p83_trap_order_js]: expected Sidra division by zero before string bounds, got: $TRAP_JS_ERR" >&2
            exit 1
            ;;
    esac
    echo "PASS [p83_trap_order_js]: preserved div0 panic before dominated strByteAt OOB"
    PASS=$((PASS + 1))
fi

# ==============================================================================
# 5. Round 1 Regressions: Freestanding TmMatch StrLit, WasmGC extraImports, Heap-Alloc LICM Guard, CRLF
# ==============================================================================

# 5a. CRLF normalization on both expected and actual
assert_eq "p83_crlf_both_sides" "$(printf 'alpha\r\nbeta\r\n')" "$(printf 'alpha\nbeta\n')"
assert_eq "p83_crlf_both_sides_rev" "$(printf 'alpha\nbeta\n')" "$(printf 'alpha\r\nbeta\r\n')"

# 5b. Freestanding `--freestanding` + custom `sdr_str_cmp_len` on TmMatch(PatLit(LitStr))
cat > "$TMP_DIR/p83_free_match.c" << 'EOF'
#include <stdio.h>
#include <stdint.h>
extern int64_t p83_free_match_probe(int64_t flag, int64_t n);
int main(void) {
    int64_t zero = p83_free_match_probe(0, 0);
    int64_t two = p83_free_match_probe(1, 2);
    int64_t cse = p83_free_match_probe(2, 1);
    printf("zero=%lld two=%lld cse=%lld\n", (long long)zero, (long long)two, (long long)cse);
    return 0;
}
EOF

cat > "$TMP_DIR/p83_free_match.sdr" << 'EOF'
extern "memcmp" def cMemcmp(a: Ptr, b: Ptr, n: Int): Int32
pub extern "keep_memcmp" def keepMemcmp(a: Ptr, b: Ptr, n: Int): Int32 = cMemcmp(a, b, n)
pub extern "sdr_str_cmp_len" def cmp(a: Ptr, b: Ptr): Int32 = {
    let n: Cell Int = __rtGlobal("p83_free_str_cmp_cnt");
    n <- @n + 1;
    1i32
}

def matchWord(s: String): Int = match s {
    "alpha" -> 10,
    "delta" -> 20,
    _ -> 1,
}

def loopMatchWords(s: String, iters: Int): Int = {
    let i = cell 0;
    let acc = cell 0;
    while (@i < iters) {
        acc <- @acc + matchWord(s);
        i <- @i + 1
    };
    @acc
}

def twoCallsWithInterveningRead(s: String): Int = {
    let r1 = matchWord(s);
    let n: Cell Int = __rtGlobal("p83_free_str_cmp_cnt");
    n <- @n + 10;
    let r2 = matchWord(s);
    r1 + r2 + @n
}

pub extern "p83_free_match_probe" def runFreeProbe(mode: Int, iters: Int): Int = {
    let cnt: Cell Int = __rtGlobal("p83_free_str_cmp_cnt");
    cnt <- 0;
    if (mode == 0) {
        let _ = loopMatchWords("gamma", iters);
        @cnt
    } else if (mode == 1) {
        let _ = loopMatchWords("gamma", iters);
        @cnt
    } else {
        let _ = twoCallsWithInterveningRead("gamma");
        @cnt
    }
}
EOF

"$ABS_SIDRA_BIN" --freestanding -O0 -e -o "$TMP_DIR/p83_free_match_o0.ll" "$TMP_DIR/p83_free_match.sdr"
"$ABS_SIDRA_BIN" --freestanding -O2 -e -o "$TMP_DIR/p83_free_match_o2.ll" "$TMP_DIR/p83_free_match.sdr"
verify_ir "$TMP_DIR/p83_free_match_o2.ll"
"$CC" $HOST_CC_TARGET -O0 -Wno-override-module -x ir "$TMP_DIR/p83_free_match_o0.ll" -x c "$TMP_DIR/p83_free_match.c" -o "$TMP_DIR/p83_free_match_o0$EXE_EXT"
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir "$TMP_DIR/p83_free_match_o2.ll" -x c "$TMP_DIR/p83_free_match.c" -o "$TMP_DIR/p83_free_match_o2$EXE_EXT"
FREE_O0="$("$TMP_DIR/p83_free_match_o0$EXE_EXT")"
FREE_O2="$("$TMP_DIR/p83_free_match_o2$EXE_EXT")"
assert_eq "p83_freestanding_str_match_exact" "zero=0 two=4 cse=14" "$FREE_O2"
assert_eq "p83_freestanding_str_match_o0_vs_o2" "$FREE_O0" "$FREE_O2"

# 5c. WasmGC `extraImports.sidra.math_log` must NOT be CSE-elided across `printLn`
if command -v node >/dev/null 2>&1; then
    cat > "$TMP_DIR/p83_wgc_math.sdr" << 'EOF'
use std.math.log

pub def runMathLog(x: Float): Float = {
    let a = log(x);
    printLn("mid");
    let b = log(x);
    a + b
}
EOF
    "$ABS_SIDRA_BIN" --target wasm-gc --no-main --export runMathLog -O2 -o "$TMP_DIR/p83_wgc_math.wasm" "$TMP_DIR/p83_wgc_math.sdr"
    cat > "$TMP_DIR/p83_wgc_math_check.mjs" << 'EOF'
import { readFileSync } from "node:fs";
import { instantiate, runMathLog } from "./p83_wgc_math.mjs";

let logCalls = 0;
const logs = [];
globalThis.__sidra_print = (s) => logs.push(s);
const wasmBytes = readFileSync(new URL("./p83_wgc_math.wasm", import.meta.url));
await instantiate(wasmBytes, {
    sidra: {
        math_log(x) {
            logCalls += 1;
            return Math.log(x);
        },
    },
});
const sum = runMathLog(2.5);
const exp = 2 * Math.log(2.5);
if (logCalls !== 2) {
    throw new Error(`Expected sidra.math_log to be called twice across printLn, got ${logCalls}`);
}
if (Math.abs(sum - exp) > 1e-12 || logs.join(",") !== "mid") {
    throw new Error(`Unexpected WasmGC math_log output: sum=${sum}, logs=${logs.join(",")}`);
}
console.log(`calls=${logCalls}`);
EOF
    assert_eq "p83_wasmgc_extra_imports_math_log" "calls=2" "$(node "$TMP_DIR/p83_wgc_math_check.mjs")"
fi

# 5d. Heap-allocating pure constructors (`TmMakeData` / `fnAllocates`) MUST NOT be LICM-hoisted
# out of possibly-0-trip `while` loops, while still preserving Pass B CSE in dominating scope.
cat > "$TMP_DIR/p83_alloc_licm.sdr" << 'EOF'
use std.str.intToStr

data WideBox {
    EmptyWide,
    FullWide(Int, Int, Int, Int, Int, Int, Int, Int),
}

def makeWide(x: Int, nonEmpty: Bool): WideBox =
    if (nonEmpty) {
        let a = (x * 13) + 1;
        let b = (a ^ 7) + 2;
        let c = (b * 3) + 3;
        let d = (c ^ 11) + 4;
        let e = (d + a) * 5;
        let f = (e ^ b) + 6;
        let g = (f + c) * 7;
        let h = (g ^ d) + 8;
        FullWide(a, b, c, d, e, f, g, h)
    } else EmptyWide

def sumWide(w: WideBox): Int = match w {
    EmptyWide -> 0,
    FullWide(a, b, c, d, e, f, g, h) -> a + b + c + d + e + f + g + h,
}

def loopAllocGuard(x: Int, nonEmpty: Bool, iters: Int): Int = {
    let i = cell 0;
    let acc = cell 0;
    while (@i < iters) {
        let w = makeWide(x, nonEmpty);
        acc <- @acc + sumWide(w);
        i <- @i + 1
    };
    @acc
}

def cseAllocDom(x: Int, nonEmpty: Bool): Int = {
    let w1 = makeWide(x, nonEmpty);
    printLn("alloc_cse_mid");
    let w2 = makeWide(x, nonEmpty);
    sumWide(w1) + sumWide(w2)
}

def main(): Void = {
    let z = loopAllocGuard(1, true, 0);
    let l = loopAllocGuard(1, true, 2);
    let c = cseAllocDom(2, true);
    printLn(intToStr(z) + ":" + intToStr(l) + ":" + intToStr(c))
}
EOF

"$ABS_SIDRA_BIN" -e -O2 -o "$TMP_DIR/p83_alloc_licm.ll" "$TMP_DIR/p83_alloc_licm.sdr"
verify_ir "$TMP_DIR/p83_alloc_licm.ll"
"$PYTHON" - "$TMP_DIR/p83_alloc_licm.ll" << 'PYEOF'
import re, sys

ll = open(sys.argv[1]).read()

def fn_body(name):
    pat = re.compile(r'^define\b[^\n]*@"?(?:\$root\.)?' + re.escape(name) + r'"?\([^\n]*\)\s*(?:[^{]*)\{(.*?)\n\}', re.M | re.S)
    m = pat.search(ll)
    assert m, f"Could not find LLVM function {name}"
    return m.group(1)

loop_ir = fn_body("loopAllocGuard")
while_pos = loop_ir.find("while.cond")
if while_pos < 0:
    while_pos = loop_ir.find("br label")
call_pos = loop_ir.find("makeWide")
assert while_pos >= 0, f"Expected loop header in loopAllocGuard\n{loop_ir}"
assert call_pos >= 0, f"Expected makeWide call inside loopAllocGuard\n{loop_ir}"
assert call_pos > while_pos, f"makeWide MUST NOT be hoisted before loop header in loopAllocGuard!\n{loop_ir}"

cse_ir = fn_body("cseAllocDom")
mw_calls = re.findall(r'call\b[^\n]*@"?[^"\s]*makeWide"?\(', cse_ir)
assert len(mw_calls) == 1, f"Expected makeWide CSE'd to 1 call in cseAllocDom, got {len(mw_calls)}\n{cse_ir}"
PYEOF
"$ABS_SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p83_alloc_licm$EXE_EXT" "$TMP_DIR/p83_alloc_licm.sdr"
"$ABS_SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O0 -o "$TMP_DIR/p83_alloc_licm_o0$EXE_EXT" "$TMP_DIR/p83_alloc_licm.sdr"
assert_eq "p83_no_licm_heap_alloc" "$("$TMP_DIR/p83_alloc_licm_o0$EXE_EXT")" "$("$TMP_DIR/p83_alloc_licm$EXE_EXT")"

echo "PASS [p83_pure_licm_all]: $PASS checks passed"

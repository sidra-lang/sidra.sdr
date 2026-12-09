#!/bin/sh
# Targeted positive, adversarial, cross-CGU, C-link, & cross-backend tests for P7.9:
# Zero-Z3 Lightweight Bounds-Check Elimination (`core.bce`) & Small Closure Devirtualization (`core.hof`).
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

OPT_BIN=""
if command -v opt >/dev/null 2>&1; then OPT_BIN="opt"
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
    HOST_CC_LIBS="-lm"
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_p7_9_tests.XXXXXX")"
if [ "$IS_WIN" = "1" ] && command -v cygpath >/dev/null 2>&1; then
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
# 1. Positive BCE IR Verification & Cross-Target Execution
# ==============================================================================
cat > "$TMP_DIR/p79_bce_pos.sdr" << 'EOF'
use std.str.{intToStr, strStartsWith}
use std.control.{forEach}
use std.map.{Map, mapNew, mapInsert, mapKeys}
use std.vec.{Vec, vecLen}

pub def sumArrWhile(a: MutArray Int): Int = {
    let i = cell 0;
    let acc = cell 0;
    while (@i < arrayLen(a)) {
        let slot = @i;
        acc <- @acc + arrayGet(a, slot);
        i <- slot + 1
    };
    @acc
}

pub def fillAndReadImm(n: Int): Int = {
    let arr = arrayNew(n, 0);
    let len = arrayLen(arr);
    let i = cell 0;
    while (@i < len) {
        arraySet(arr, @i, @i * 3 + 1);
        i <- @i + 1
    };
    let imm = arrayFreeze(arr);
    let j = cell 0;
    let sum = cell 0;
    while (@j < immArrayLen(imm)) {
        let slot = @j;
        sum <- @sum + immArrayGet(imm, slot);
        j <- slot + 1
    };
    @sum
}

pub def sumArrRev(a: MutArray Int): Int = {
    let i = cell (arrayLen(a) - 1);
    let acc = cell 0;
    while (@i >= 0) {
        let slot = @i;
        acc <- @acc + arrayGet(a, slot);
        i <- slot - 1
    };
    @acc
}

pub def sumStrWhile(s: String): Int = {
    let i = cell 0;
    let acc = cell 0;
    while (@i < strLen(s)) {
        acc <- @acc + strByteAt(s, @i);
        i <- @i + 1
    };
    @acc
}

pub def guardIfAnd(a: MutArray Int, idx: Int): Int = {
    let n = arrayLen(a);
    let aliasN = n;
    if (0 <= idx && idx < aliasN) arrayGet(a, idx) else -1
}

pub def guardEarlyExit(a: MutArray Int, idx: Int): Int = {
    if (idx < 0 || idx >= arrayLen(a)) panic("bad index")
    else arrayGet(a, idx)
}

pub def guardSeqPanic(a: MutArray Int, idx: Int): Int = {
    if (idx < 0 || idx >= arrayLen(a)) panic("bad index") else ();
    arrayGet(a, idx)
}

pub def guardNestedAndOffset(a: MutArray Int, idx: Int): Int = {
    let n = arrayLen(a);
    if (0 <= idx) {
        if (idx < n - 1) {
            arrayGet(a, idx) + arrayGet(a, idx + 1)
        } else 0
    } else 0
}

pub def guardAddNoOverflow(a: MutArray Int, idx: Int): Int = {
    let n = arrayLen(a);
    if (0 <= idx && idx < n && idx + 1 < n) {
        arrayGet(a, idx) + arrayGet(a, idx + 1)
    } else 0
}

pub def constSizedArray(): Int = {
    let a = arrayNew(4, 10);
    arraySet(a, 0, 5);
    arraySet(a, 3, 20);
    arrayGet(a, 0) + arrayGet(a, 1) + arrayGet(a, 3)
}

pub def stdlibTraversals(s: String): Int = {
    let a = arrayNew(5, 7);
    let arrSum = cell 0;
    forEach(a, x -> arrSum <- @arrSum + x);
    let m: Map String Int = mapNew();
    mapInsert(m, "k1", 10);
    mapInsert(m, "k2", 20);
    let ks = mapKeys(m);
    let starts = if (strStartsWith(s, "he")) 1 else 0;
    @arrSum + vecLen(ks) + starts
}

def main(): Void = {
    let a = arrayNew(4, 0);
    arraySet(a, 0, 2);
    arraySet(a, 1, 4);
    arraySet(a, 2, 6);
    arraySet(a, 3, 8);
    let r1 = sumArrWhile(a);
    let r2 = fillAndReadImm(5);
    let r3 = sumArrRev(a);
    let r4 = sumStrWhile("ABC");
    let r5 = guardIfAnd(a, 2);
    let r6 = guardIfAnd(a, 9);
    let r7 = guardEarlyExit(a, 1);
    let r8 = guardSeqPanic(a, 3);
    let r9 = guardNestedAndOffset(a, 2);
    let r10 = guardAddNoOverflow(a, 1);
    let r11 = constSizedArray();
    let r12 = stdlibTraversals("hello");
    printLn(
        intToStr(r1) + ":" + intToStr(r2) + ":" + intToStr(r3) + ":" + intToStr(r4)
        + ":" + intToStr(r5) + ":" + intToStr(r6) + ":" + intToStr(r7) + ":" + intToStr(r8)
        + ":" + intToStr(r9) + ":" + intToStr(r10) + ":" + intToStr(r11) + ":" + intToStr(r12)
    )
}
EOF

"$ABS_SIDRA_BIN" -O2 -e -o "$TMP_DIR/p79_bce_pos_o2.ll" "$TMP_DIR/p79_bce_pos.sdr" 2>"$TMP_DIR/bce_nostats.err"
verify_ir "$TMP_DIR/p79_bce_pos_o2.ll"
SIDRA_BCE_STATS=1 "$ABS_SIDRA_BIN" -O2 -e -o /dev/null "$TMP_DIR/p79_bce_pos.sdr" 2>"$TMP_DIR/bce_stats.err"

"$PYTHON" - "$TMP_DIR/p79_bce_pos_o2.ll" "$TMP_DIR/bce_stats.err" << 'PYEOF'
import re, sys

ll_path, stats_path = sys.argv[1], sys.argv[2]
with open(ll_path) as f:
    txt = f.read()
with open(stats_path) as f:
    stats = f.read().strip()

print("BCE stats:", stats)
m = re.search(r"\[sidra-bce\] arr_elided=(\d+) str_elided=(\d+)", stats)
assert m and int(m.group(1)) >= 10 and int(m.group(2)) >= 1, f"Unexpected BCE stats: {stats}"

funcs = {}
for block in txt.split("\ndefine ")[1:]:
    hdr, body = block.split("\n", 1)
    nm = re.search(r'@"?([^\s"(]+)"?', hdr).group(1)
    funcs[nm] = body.split("\n}", 1)[0]

zero_oob_targets = [
    "sumArrWhile", "sumArrRev", "sumStrWhile",
    "guardIfAnd", "guardEarlyExit", "guardSeqPanic",
    "guardNestedAndOffset", "guardAddNoOverflow",
]
for t in zero_oob_targets:
    matched = [k for k in funcs if k == t or k.endswith("." + t)]
    assert matched, f"Missing function {t} in IR"
    for k in matched:
        oob = funcs[k].count("sdr_bounds_fail64")
        assert oob == 0, f"Expected 0 sdr_bounds_fail64 in {k}, got {oob}"

# `fillAndReadImm` and `constSizedArray` call `arrayNew(...)` (`arr.bad_len` non-neg check),
# while all `arraySet`/`arrayGet`/`immArrayGet` accesses inside them must have 0 `arr.oob_trap`.
for t in ["fillAndReadImm", "constSizedArray"]:
    fill_matched = [k for k in funcs if k == t or k.endswith("." + t)]
    assert fill_matched, f"Missing {t}"
    for k in fill_matched:
        assert "arr.oob_trap" not in funcs[k], f"Expected 0 arr.oob_trap in {k}"

# Also verify std.map.mapProject / std.str.strStartsWith / Foldable MutArray loop have 0 arr.oob_trap / sdr_bounds_fail64
for pat in ["std.str.strStartsWith", "Foldable_MutArray_std.control.forEach"]:
    matched = [k for k in funcs if pat in k and "$flat$" not in k and "$spec$" not in k]
    assert matched, f"Missing stdlib traversal matching {pat}"
    for k in matched:
        oob = funcs[k].count("sdr_bounds_fail64")
        assert oob == 0, f"Expected 0 sdr_bounds_fail64 in stdlib traversal {k}, got {oob}"

map_proj = [k for k in funcs if "std.map.mapProject" in k and "$flat$" not in k and "$spec$" not in k]
assert map_proj, "Missing std.map.mapProject"
for k in map_proj:
    assert "arr.oob_trap" not in funcs[k], f"Expected 0 arr.oob_trap in {k}"
PYEOF
echo "PASS [p79_bce_pos_ir_zero_oob]: all positive kernels + stdlib traversals have 0 sdr_bounds_fail64"
PASS=$((PASS + 1))

"$ABS_SIDRA_BIN" -O0 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/p79_bce_pos_o0$EXE_EXT" "$TMP_DIR/p79_bce_pos.sdr"
"$ABS_SIDRA_BIN" -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/p79_bce_pos_o2$EXE_EXT" "$TMP_DIR/p79_bce_pos.sdr"
OUT_BCE_O0="$("$TMP_DIR/p79_bce_pos_o0$EXE_EXT")"
OUT_BCE_O2="$("$TMP_DIR/p79_bce_pos_o2$EXE_EXT")"
assert_eq "p79_bce_pos_o0_vs_o2" "$OUT_BCE_O0" "$OUT_BCE_O2"
# r1=20, r2=0+1+4+7+10+13=35, r3=20, r4=65+66+67=198, r5=6, r6=-1, r7=4, r8=8, r9=6+8=14, r10=4+6=10, r11=5+10+20=35, r12=35+2+(strHash("hello")&255)
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" --target js -O2 -o "$TMP_DIR/p79_bce_pos.mjs" "$TMP_DIR/p79_bce_pos.sdr"
    assert_eq "p79_bce_pos_js" "$OUT_BCE_O2" "$(node "$TMP_DIR/p79_bce_pos.mjs")"
    "$ABS_SIDRA_BIN" --target wasm-gc -O2 -o "$TMP_DIR/p79_bce_pos_wgc.wasm" "$TMP_DIR/p79_bce_pos.sdr"
    assert_eq "p79_bce_pos_wasmgc" "$OUT_BCE_O2" "$(node "$TMP_DIR/p79_bce_pos_wgc.mjs")"
fi

# Debug (`-g`) + Freestanding (`--freestanding`) BCE compatibility
"$ABS_SIDRA_BIN" -O2 -g -e -o "$TMP_DIR/p79_bce_dbg.ll" "$TMP_DIR/p79_bce_pos.sdr"
verify_ir "$TMP_DIR/p79_bce_dbg.ll"
"$ABS_SIDRA_BIN" -O2 -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/p79_bce_dbg$EXE_EXT" "$TMP_DIR/p79_bce_pos.sdr"
assert_eq "p79_bce_debug_exec" "$OUT_BCE_O2" "$("$TMP_DIR/p79_bce_dbg$EXE_EXT")"

cat > "$TMP_DIR/p79_fs.sdr" << 'EOF'
pub extern "p79_fs_sum" def fsSum(n: Int): Int = {
    let s = "SidraBCE";
    let i = cell 0;
    let acc = cell 0;
    while (@i < strLen(s)) {
        let p = @i;
        acc <- @acc + strByteAt(s, p);
        i <- p + 1
    };
    @acc + n
}
EOF
cat > "$TMP_DIR/p79_fs_main.c" << 'EOF'
#include <stdio.h>
#include <stdint.h>
extern int64_t p79_fs_sum(int64_t n);
int main(void) { printf("%lld\n", (long long)p79_fs_sum(5)); return 0; }
EOF
"$ABS_SIDRA_BIN" --freestanding -O2 -e "$TMP_DIR/p79_fs.sdr" -o "$TMP_DIR/p79_fs.ll"
verify_ir "$TMP_DIR/p79_fs.ll"
"$PYTHON" - "$TMP_DIR/p79_fs.ll" << 'PYEOF'
import sys
with open(sys.argv[1]) as f:
    txt = f.read()
assert "call void @sdr_bounds_fail64" not in txt, "Expected 0 sdr_bounds_fail64 calls in freestanding fsSum"
PYEOF
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir "$TMP_DIR/p79_fs.ll" -x c "$TMP_DIR/p79_fs_main.c" -o "$TMP_DIR/p79_fs$EXE_EXT"
assert_eq "p79_bce_freestanding" "706" "$("$TMP_DIR/p79_fs$EXE_EXT")"

# ==============================================================================
# 2. Adversarial BCE Negative Tests (MUST Retain Checks & Trap on OOB)
# ==============================================================================
cat > "$TMP_DIR/p79_bce_neg.sdr" << 'EOF'
use std.str.intToStr
use sys.env.{argCount, argAt}

def negIdx(a: MutArray Int): Int = arrayGet(a, -1)

def eqLenIdx(a: MutArray Int): Int = {
    let n = arrayLen(a);
    arrayGet(a, n)
}

def readAfterInc(a: MutArray Int): Int = {
    let i = cell 0;
    let acc = cell 0;
    while (@i < arrayLen(a)) {
        i <- @i + 1;
        acc <- @acc + arrayGet(a, @i)
    };
    @acc
}

def tamperCell(c: Cell Int): Void = {
    c <- -1
}

def escapedCell(a: MutArray Int): Int = {
    let i = cell 0;
    let acc = cell 0;
    while (@i < arrayLen(a)) {
        tamperCell(i);
        acc <- @acc + arrayGet(a, @i);
        i <- @i + 1
    };
    @acc
}

def escapedViaClosure(a: MutArray Int): Int = {
    let i = cell 0;
    let evil = () -> { i <- -1 };
    let acc = cell 0;
    while (@i < arrayLen(a)) {
        evil();
        acc <- @acc + arrayGet(a, @i);
        i <- @i + 1
    };
    @acc
}

def stepTwoWrap(a: MutArray Int): Int = {
    let i = cell 9223372036854775806;
    let acc = cell 0;
    while (@i < arrayLen(a)) {
        acc <- @acc + arrayGet(a, @i);
        i <- @i + 2
    };
    // Force step +2 in a bounded-looking loop starting at max-1:
    // Actually trigger wraparound when entering at i = 0 with step +2 into odd length
    let j = cell 0;
    let n = arrayLen(a);
    while (@j < n) {
        j <- @j + 2;
        acc <- @acc + arrayGet(a, @j - 1)
    };
    @acc
}

def shadowVar(a: MutArray Int): Int = {
    let n = arrayLen(a);
    let n = 9999;
    arrayGet(a, n)
}

def overflowGuardAdd(a: MutArray Int, idx: Int): Int = {
    if (0 <= idx && idx + 1 < arrayLen(a)) {
        arrayGet(a, idx)
    } else 0
}

def nestedWhileMut(a: MutArray Int): Int = {
    let i = cell 0;
    let acc = cell 0;
    let n = arrayLen(a);
    while (@i < n) {
        let k = cell 0;
        while (@k < 1) {
            i <- @i + n;
            k <- @k + 1
        };
        acc <- @acc + arrayGet(a, @i);
        i <- @i + 1
    };
    @acc
}

def negMaskBitAnd(a: MutArray Int, h: Int): Int = {
    let mask = -1;
    if (arrayLen(a) > 0) arrayGet(a, h & mask) else 0
}

def subZeroMaskBitAnd(a: MutArray Int, x: Int, h: Int): Int = {
    let mask = x - 1;
    if (arrayLen(a) > 0 && x <= arrayLen(a)) arrayGet(a, h & mask) else 0
}

def sideEffectLhsBitAnd(a: MutArray Int, h: Int): Int = {
    let m = cell 0;
    if (0 <= @m && @m < arrayLen(a)) {
        arrayGet(a, ({ m <- -1; h }) & @m)
    } else 0
}

def incWrapWhile(a: MutArray Int): Int = {
    let i = cell 9223372036854775807;
    let step = cell 0;
    let acc = cell 0;
    while (@step < 2) {
        if (@i < arrayLen(a)) {
            acc <- @acc + arrayGet(a, @i)
        };
        i <- @i + 1;
        step <- @step + 1
    };
    @acc
}

def decWrapWhile(a: MutArray Int): Int = {
    let minVal = (-9223372036854775807) - 1;
    let i = cell minVal;
    let step = cell 0;
    let acc = cell 0;
    while (@step < 2) {
        if (@i >= 0) {
            acc <- @acc + arrayGet(a, @i)
        };
        i <- @i - 1;
        step <- @step + 1
    };
    @acc
}

def matchGuardMutate(a: MutArray Int, x: Int): Int = {
    let i = cell 0;
    if (0 <= @i && @i < arrayLen(a)) {
        match x {
            k if ({ i <- -1; k == 999 }) -> 1,
            _ -> arrayGet(a, @i),
        }
    } else 0
}

data BoxChain {
    BCNil,
    BCCons(Int, BoxChain),
}

def trmcShadowPat(a: MutArray Int, idx: Int, xs: BoxChain): BoxChain =
    if (0 <= idx && idx < arrayLen(a)) {
        match xs {
            BCNil -> BCNil,
            BCCons(idx, rest) -> BCCons(arrayGet(a, idx), trmcShadowPat(a, 0, rest)),
        }
    } else BCNil

def sumBoxChain(xs: BoxChain): Int = match xs {
    BCNil -> 0,
    BCCons(h, t) -> h + sumBoxChain(t),
}

def whileCondMutEmptyCell(a: MutArray Int, start: Int): Int = {
    let i = cell start;
    let acc = cell 0;
    while (@i >= 0 && @i < arrayLen(a) && { i <- -1; true }) {
        acc <- @acc + arrayGet(a, @i)
    };
    @acc
}

def sideEffectLhsAddNegMask(a: MutArray Int, h: Int): Int = {
    let m = cell 1;
    if (1 <= @m && @m <= arrayLen(a)) {
        arrayGet(a, ({ m <- -1; h }) & (@m + (-1)))
    } else 0
}

def main(): Void = {
    let mode = if (argCount() > 1) argAt(1) else "none";
    let a = arrayNew(3, 11);
    let res =
        if (mode == "neg") negIdx(a)
        else if (mode == "eqlen") eqLenIdx(a)
        else if (mode == "after_inc") readAfterInc(a)
        else if (mode == "escape_fn") escapedCell(a)
        else if (mode == "escape_cls") escapedViaClosure(a)
        else if (mode == "step2") stepTwoWrap(a)
        else if (mode == "shadow") shadowVar(a)
        else if (mode == "ovf_add") overflowGuardAdd(a, 9223372036854775807)
        else if (mode == "nested_while") nestedWhileMut(a)
        else if (mode == "neg_mask") negMaskBitAnd(a, -5)
        else if (mode == "subzero_mask") subZeroMaskBitAnd(a, 0, -5)
        else if (mode == "lhs_effect_mask") sideEffectLhsBitAnd(a, -5)
        else if (mode == "inc_wrap") incWrapWhile(a)
        else if (mode == "dec_wrap") decWrapWhile(a)
        else if (mode == "match_guard") matchGuardMutate(a, 1)
        else if (mode == "trmc_shadow") sumBoxChain(trmcShadowPat(a, 0, BCCons(-1, BCNil)))
        else if (mode == "while_cond_mut") whileCondMutEmptyCell(a, 0)
        else if (mode == "lhs_add_neg_mask") sideEffectLhsAddNegMask(a, -5)
        else 42;
    printLn(intToStr(res))
}
EOF

"$ABS_SIDRA_BIN" -O2 -e -o "$TMP_DIR/p79_bce_neg_o2.ll" "$TMP_DIR/p79_bce_neg.sdr"
verify_ir "$TMP_DIR/p79_bce_neg_o2.ll"
"$PYTHON" - "$TMP_DIR/p79_bce_neg_o2.ll" << 'PYEOF'
import re, sys
with open(sys.argv[1]) as f:
    txt = f.read()
funcs = {}
for block in txt.split("\ndefine ")[1:]:
    hdr, body = block.split("\n", 1)
    nm = re.search(r'@"?([^\s"(]+)"?', hdr).group(1)
    funcs[nm] = body.split("\n}", 1)[0]

must_keep_oob = [
    "negIdx", "eqLenIdx", "readAfterInc", "escapedCell",
    "escapedViaClosure", "stepTwoWrap", "shadowVar",
    "overflowGuardAdd", "nestedWhileMut",
    "negMaskBitAnd", "subZeroMaskBitAnd", "sideEffectLhsBitAnd",
    "incWrapWhile", "decWrapWhile", "matchGuardMutate", "trmcShadowPat",
    "whileCondMutEmptyCell", "sideEffectLhsAddNegMask",
]
for t in must_keep_oob:
    matched = [k for k in funcs if k == t or k.endswith("." + t)]
    assert matched, f"Missing adversarial function {t}"
    for k in matched:
        oob = funcs[k].count("sdr_bounds_fail64")
        assert oob >= 1, f"SAFETY BUG: {k} elided sdr_bounds_fail64 (got {oob})"
PYEOF
echo "PASS [p79_bce_neg_ir_retained]: all 18 adversarial kernels retained @sdr_bounds_fail64"
PASS=$((PASS + 1))

"$ABS_SIDRA_BIN" -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/p79_bce_neg$EXE_EXT" "$TMP_DIR/p79_bce_neg.sdr"
assert_eq "p79_bce_neg_baseline_ok" "42" "$("$TMP_DIR/p79_bce_neg$EXE_EXT")"

for case_name in neg eqlen after_inc escape_fn escape_cls step2 shadow ovf_add nested_while neg_mask subzero_mask lhs_effect_mask inc_wrap dec_wrap match_guard trmc_shadow while_cond_mut lhs_add_neg_mask; do
    set +e
    "$TMP_DIR/p79_bce_neg$EXE_EXT" "$case_name" >"$TMP_DIR/neg_out.txt" 2>"$TMP_DIR/neg_err.txt"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [p79_bce_neg_$case_name]: expected non-zero bounds trap, got exit 0" >&2
        exit 1
    fi
    if ! grep -q "Runtime error: array index" "$TMP_DIR/neg_err.txt"; then
        echo "FAIL [p79_bce_neg_$case_name]: expected bounds error message, got rc=$rc stderr=$(cat "$TMP_DIR/neg_err.txt")" >&2
        exit 1
    fi
    echo "PASS [p79_bce_neg_$case_name]: trapped cleanly (rc=$rc)"
    PASS=$((PASS + 1))
done

# ==============================================================================
# 3. HOF Small-Closure Devirtualization, Alias Propagation & Multi-CGU (`SIDRA_JOBS=4`)
# ==============================================================================
HOF_DIR="$TMP_DIR/hof_proj"
mkdir -p "$HOF_DIR/src"
cat > "$HOF_DIR/sidra.toml" << 'EOF'
[package]
name = "p79_hof_proj"
version = "0.1.0"
edition = "2024"
entry = "src/main.sdr"
EOF

cat > "$HOF_DIR/src/mod_hof.sdr" << 'EOF'
use std.list.listMap

// Non-recursive HOF wrapper (>28 cost or medium size, with 1-4 FV closures)
pub def applyPairStep(n: Int, f: Int -> Int, g: Int -> Int): Int = {
    let a = f(n);
    let b = g(a);
    let c = f(b);
    let d = g(c);
    if (d > 1000) d - 7 else d + 3
}

// `while`-loop HOF across modules
pub def accumRange(limit: Int, init: Int, step: (Int, Int) -> Int): Int = {
    let i = cell 0;
    let acc = cell init;
    while (@i < limit) {
        let idx = @i;
        acc <- step(@acc, idx);
        i <- idx + 1
    };
    @acc
}

// Self-recursive HOF across modules
pub def foldRangeRec(cur: Int, end: Int, acc: Int, step: (Int, Int) -> Int): Int =
    if (cur >= end) acc
    else foldRangeRec(cur + 1, end, step(acc, cur), step)

pub def mapSumList(xs: List Int, f: Int -> Int): Int = {
    let ys = listMap(xs, f);
    let cur = cell ys;
    let sum = cell 0;
    while (match @cur { Nil -> false, Cons(_, _) -> true }) {
        match @cur {
            Nil -> (),
            Cons(h, t) -> { sum <- @sum + h; cur <- t },
        }
    };
    @sum
}
EOF

cat > "$HOF_DIR/src/main.sdr" << 'EOF'
use std.str.intToStr
use mod_hof.{applyPairStep, accumRange, foldRangeRec, mapSumList}

def runCrossModuleHof(k1: Int, k2: Int, k3: Int, k4: Int, flag: Bool): Int = {
    // 1-4 FV small closures + `let` alias + shadowing of original binder
    let f1 = (x: Int) -> x * k1 + k2;
    let fAlias = f1;
    let f1 = 999; // shadows f1; fAlias must keep ClosureSpec!
    let _ = f1;

    let g1 = {
        let bias = k3 + k4;
        (x: Int) -> x + bias - k1
    };
    let rA = applyPairStep(5, fAlias, g1);

    // 4-FV closure into cross-module `while` HOF
    let h4 = (acc: Int, idx: Int) -> acc + idx * k1 + k2 - k3 + k4;
    let hAlias = h4;
    let rB = accumRange(6, 10, hAlias);

    // Small closure into cross-module recursive HOF
    let rC = foldRangeRec(0, 5, 1, (acc: Int, i: Int) -> acc + i * k2 + k3);

    // Known closure pushed directly through `TmApplyCls(TmIf(...))`
    let rD = (if (flag) ((x: Int) -> x + k1 + k4) else ((x: Int) -> x + k2))(10);
    rA + rB + rC + rD
}

def runBranchHof(k1: Int, k2: Int, k4: Int, flag: Bool): Int = {
    let mFn = if (flag) ((x: Int) -> x + k1 + k4) else ((x: Int) -> x + k2);
    let xs: List Int = [1, 2, 3, 4];
    mapSumList(xs, mFn) + mFn(10)
}

def main(): Void = {
    let a = intToStr(runCrossModuleHof(2, 3, 5, 7, true));
    let b = intToStr(runCrossModuleHof(2, 3, 5, 7, false));
    let c = intToStr(runBranchHof(2, 3, 7, true));
    let d = intToStr(runBranchHof(2, 3, 7, false));
    printLn(a + ":" + b + ":" + c + ":" + d)
}
EOF

# Verify single-CGU IR & HOF stats
SIDRA_HOF_STATS=1 "$ABS_SIDRA_BIN" --src-root "$HOF_DIR/src" -O2 -e -o "$TMP_DIR/p79_hof_single.ll" "$HOF_DIR/src/main.sdr" 2>"$TMP_DIR/hof_stats.err"
verify_ir "$TMP_DIR/p79_hof_single.ll"

"$PYTHON" - "$TMP_DIR/p79_hof_single.ll" "$TMP_DIR/hof_stats.err" << 'PYEOF'
import re, sys
ll_path, stats_path = sys.argv[1], sys.argv[2]
with open(ll_path) as f:
    txt = f.read()
with open(stats_path) as f:
    stats = f.read().strip()

print("HOF stats:", stats)
assert "[sidra-hof]" in stats, f"Missing [sidra-hof] line in: {stats}"

call_re = re.compile(r"^\s*(?:%[^\s=]+\s*=\s*)?(?:tail\s+|musttail\s+|notail\s+)?call\b")
fn_sym_re = re.compile(r'@"?[^\s(]+"?\(')

# Check runCrossModuleHof has 0 indirect calls (strict SSA call regex!) and 0 closure heap allocations,
# and check every $spec$ specialization of HOF helpers has 0 indirect calls while verifying each target name!
matched_any = {fn_name: False for fn_name in ["runCrossModuleHof", "applyPairStep", "accumRange", "foldRangeRec"]}
run_bodies = []
for block in txt.split("\ndefine ")[1:]:
    hdr, body = block.split("\n", 1)
    nm = re.search(r'@"?([^\s"(]+)"?', hdr).group(1)
    fn_body = body.split("\n}", 1)[0]
    if nm == "runCrossModuleHof" or nm.endswith(".runCrossModuleHof"):
        matched_any["runCrossModuleHof"] = True
        run_bodies.append(fn_body)
        inds = [l for l in fn_body.split("\n") if call_re.match(l) and " asm " not in l and not fn_sym_re.search(l)]
        assert not inds, f"Expected 0 indirect calls in {nm}, found: {inds}"
        stores = [l for l in fn_body.split("\n") if "store ptr" in l and ".inner.closure." in l]
        assert len(stores) == 0, f"Expected 0 closure heap stores in {nm}, stores={stores}"
    for hof_fn in ["applyPairStep", "accumRange", "foldRangeRec"]:
        if hof_fn in nm and "$spec$" in nm:
            matched_any[hof_fn] = True
            inds = [l for l in fn_body.split("\n") if call_re.match(l) and " asm " not in l and not fn_sym_re.search(l)]
            assert not inds, f"Expected 0 indirect calls in {nm}, found: {inds}"

for hof_fn in ["applyPairStep", "accumRange"]:
    if not matched_any[hof_fn]:
        # Verify completely inlined into runCrossModuleHof (not called unspecialized)
        for rb in run_bodies:
            assert (hof_fn + "(") not in rb, f"Expected {hof_fn} inlined or specialized in runCrossModuleHof"
        matched_any[hof_fn] = True

for fn_name, hit in matched_any.items():
    assert hit, f"Missing target function {fn_name}"
PYEOF
echo "PASS [p79_hof_devirt_ir]: indirect calls eliminated & small closures specialized/inlined"
PASS=$((PASS + 1))

# Multi-CGU (`SIDRA_JOBS=4`) build + IR verification across all CGUs + O0/JS/WasmGC parity
"$ABS_SIDRA_BIN" --src-root "$HOF_DIR/src" -O0 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/p79_hof_o0$EXE_EXT" "$HOF_DIR/src/main.sdr"
OUT_HOF_O0="$("$TMP_DIR/p79_hof_o0$EXE_EXT")"

if [ "$IS_WIN" = "1" ]; then
    (cd "$HOF_DIR" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$HOF_DIR/cache" CC="$CC" "$ABS_SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$HOF_DIR/app_mcgu$EXE_EXT")
else
    MC_WRAP="$HOF_DIR/cc_wrap.sh"
    mkdir -p "$HOF_DIR/cgu_ir"
    cat > "$MC_WRAP" << 'EOF'
#!/bin/sh
is_ir=0
has_dash=0
out_o=""
prev=""
for a in "$@"; do
    if [ "$prev" = "-x" ] && [ "$a" = "ir" ]; then is_ir=1; fi
    if [ "$a" = "-" ]; then has_dash=1; fi
    if [ "$prev" = "-o" ]; then out_o="$a"; fi
    case "$a" in
        *.ll) cp "$a" "$P79_IR_DIR/$(basename "$a")" ;;
    esac
    prev="$a"
done
if [ "$is_ir" = "1" ] && [ "$has_dash" = "1" ]; then
    ll_file="$P79_IR_DIR/$(basename "${out_o:-cgu}").ll"
    cat > "$ll_file"
    exec "$REAL_CC" "$@" < "$ll_file"
fi
exec "$REAL_CC" "$@"
EOF
    chmod +x "$MC_WRAP"
    (cd "$HOF_DIR" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$HOF_DIR/cache" REAL_CC="$CC" P79_IR_DIR="$HOF_DIR/cgu_ir" CC="$MC_WRAP" "$ABS_SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$HOF_DIR/app_mcgu$EXE_EXT")
    set -- "$HOF_DIR/cgu_ir"/*.ll
    [ -e "$1" ] || { echo "FAIL [p79_hof_mcgu]: no CGU IR files captured" >&2; exit 1; }
    for llf in "$@"; do
        verify_ir "$llf"
    done
fi
OUT_HOF_MCGU="$("$HOF_DIR/app_mcgu$EXE_EXT")"
assert_eq "p79_hof_mcgu_vs_o0" "$OUT_HOF_O0" "$OUT_HOF_MCGU"

if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" --src-root "$HOF_DIR/src" --target js -O2 -o "$TMP_DIR/p79_hof.mjs" "$HOF_DIR/src/main.sdr"
    assert_eq "p79_hof_js" "$OUT_HOF_O0" "$(node "$TMP_DIR/p79_hof.mjs")"
    "$ABS_SIDRA_BIN" --src-root "$HOF_DIR/src" --target wasm-gc -O2 -o "$TMP_DIR/p79_hof_wgc.wasm" "$HOF_DIR/src/main.sdr"
    assert_eq "p79_hof_wasmgc" "$OUT_HOF_O0" "$(node "$TMP_DIR/p79_hof_wgc.mjs")"
fi

# ==============================================================================
# 4. C `extern` `extLink` Collision Avoidance Test (`$spec$` / `$flat$`)
# ==============================================================================
cat > "$TMP_DIR/p79_c_helper.c" << 'EOF'
#include <stdint.h>
int64_t p79_c_add100(int64_t x) { return x + 100; }
EOF

cat > "$TMP_DIR/p79_collide_syms.ll" << 'EOF'
define i64 @"p79Hof$spec$0"(i64 %x) {
  %r = add i64 %x, 700
  ret i64 %r
}
define i64 @"p79Hof$spec$1"(i64 %x) {
  %r = add i64 %x, 701
  ret i64 %r
}
define i64 @"p79Hof$spec$2"(i64 %x) {
  %r = add i64 %x, 702
  ret i64 %r
}
define i64 @"p79Hof$spec$3"(i64 %x) {
  %r = add i64 %x, 703
  ret i64 %r
}
define i64 @"p79Hof$spec$4"(i64 %x) {
  %r = add i64 %x, 704
  ret i64 %r
}
define i64 @"p79_cb$flat$0"(i64 %x) {
  %r = add i64 %x, 800
  ret i64 %r
}
EOF

cat > "$TMP_DIR/p79_collide_use.sdr" << 'EOF'
use std.str.intToStr

extern "p79Hof$spec$0" def cSpec0(x: Int): Int
extern "p79Hof$spec$1" def cSpec1(x: Int): Int
extern "p79Hof$spec$2" def cSpec2(x: Int): Int
extern "p79Hof$spec$3" def cSpec3(x: Int): Int
extern "p79Hof$spec$4" def cSpec4(x: Int): Int
extern "p79_cb$flat$0" def cFlat0(x: Int): Int
extern "p79_c_add100" def cHelper(x: Int): Int

def p79Hof(n: Int, f: Int -> Int): Int =
    if (n <= 0) 0 else f(n) + p79Hof(n - 1, f)

def main(): Void = {
    let k = cHelper(5);
    let r1 = p79Hof(3, x -> x + k);
    let r2 = cSpec0(1) + cSpec1(2) + cSpec2(3) + cSpec3(4) + cSpec4(5) + cFlat0(3);
    printLn(intToStr(r1) + ":" + intToStr(r2))
}
EOF

"$ABS_SIDRA_BIN" -O2 -e -o "$TMP_DIR/p79_collide.ll" "$TMP_DIR/p79_collide_use.sdr"
verify_ir "$TMP_DIR/p79_collide.ll"
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -c -x ir "$TMP_DIR/p79_collide.ll" -o "$TMP_DIR/p79_collide_sdr.o"
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -c -x ir "$TMP_DIR/p79_collide_syms.ll" -o "$TMP_DIR/p79_collide_sym.o"
"$CC" $HOST_CC_TARGET -O2 -c "$TMP_DIR/p79_c_helper.c" -o "$TMP_DIR/p79_c_helper.o"
"$CC" $HOST_CC_TARGET -O2 $HOST_CC_PTHREAD "$TMP_DIR/p79_collide_sdr.o" "$TMP_DIR/p79_collide_sym.o" "$TMP_DIR/p79_c_helper.o" "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/p79_collide_bin$EXE_EXT"
# r1 = (1+105)+(2+105)+(3+105) = 321; r2 = 701+703+705+707+709+803 = 4328
assert_eq "p79_c_extlink_collision_link" "321:4328" "$("$TMP_DIR/p79_collide_bin$EXE_EXT")"

echo "All $PASS P7.9 BCE & HOF Devirtualization tests passed!"

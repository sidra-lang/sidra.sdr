#!/bin/sh
# Targeted regression, IR, and adversarial tests for P8.2:
# String Concat & intToStr Direct-Buffer Fusion, Constant Folding, and bytesPushStr Fusion.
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

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_p8_2_tests.XXXXXX")"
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
# 1. Core Semantics: Boundary Values, Concat, strConcat, Standalone, bytesPushStr, NUL/UTF-8
# ==============================================================================
cat > "$TMP_DIR/p82_core.sdr" << 'EOF'
use std.control.{Foldable, forEach}
use std.str.{intToStr, i64ToStr, i32ToStr, boolToStr}
use std.bytes.{Bytes, bytesNew, bytesWithCap, bytesZeroed, bytesLen, bytesGet, bytesPushStr, bytesSliceToString, bytesToString}

def noInlineI64(x: Int): Int = {
    let c = cell x;
    @c
}

def noInlineI32(x: Int32): Int32 = {
    let c = cell x;
    @c
}

def noInlineBool(b: Bool): Bool = {
    let c = cell b;
    @c
}

def noInlineStr(s: String): String = {
    let c = cell s;
    @c
}

def hotConcatFmt(p: String, a: Int, b: Int32, flag: Bool, s: String): String =
    p + intToStr(a) + ":" + i32ToStr(b) + ":" + i64ToStr(a - 1) + ":" + boolToStr(flag) + ":" + s

def hotStrConcatFn(p: String, a: Int, flag: Bool): String =
    strConcat(strConcat(p, intToStr(a)), boolToStr(flag))

def hotConstFold(): String =
    "k=" + intToStr(42) + ",neg=" + intToStr(-7) + ",min=" + intToStr(-9223372036854775808)
    + ",i32=" + i32ToStr(-2147483648i32) + ",b=" + boolToStr(true) + "," + boolToStr(false)

def hotStandalone(x: Int, y: Int32, flag: Bool): String = {
    let a = intToStr(x);
    let b = i64ToStr(x);
    let c = i32ToStr(y);
    let d = boolToStr(flag);
    let e = intToStr(-123);
    let f = i32ToStr(45i32);
    let g = boolToStr(false);
    a + "|" + b + "|" + c + "|" + d + "|" + e + "|" + f + "|" + g
}

def hotBytesPushBuilder(b: Bytes, p: String, x: Int, y: Int32, flag: Bool, tail: String): Void =
    bytesPushStr(b, p + intToStr(x) + ":" + i32ToStr(y) + ":" + boolToStr(flag) + ":" + tail)

def hotBytesPush(p: String, x: Int, y: Int32, flag: Bool, tail: String): String = {
    let b = bytesNew();
    hotBytesPushBuilder(b, p, x, y, flag, tail);
    bytesPushStr(b, "|");
    bytesPushStr(b, intToStr(x));
    bytesPushStr(b, "|");
    bytesPushStr(b, i32ToStr(y));
    bytesPushStr(b, "|");
    bytesPushStr(b, boolToStr(!flag));
    bytesPushStr(b, "|");
    bytesPushStr(b, strConcat("sc=", intToStr(x + 1)));
    bytesToString(b)
}

def hotScopedFmt(x: Int, flag: Bool): Int = {
    let s1 = "sc:" + intToStr(x) + ":" + boolToStr(flag);
    let s2 = "" + intToStr(x);
    strLen(s1) + strLen(s2)
}

def hotBytesPushReserve(s1: String, s2: String, s3: String): String = {
    let b = bytesWithCap(32);
    bytesPushStr(b, "0123456789abcdef0123456789abcdef");
    bytesPushStr(b, s1 + s2 + s3);
    bytesToString(b)
}

def hotBytesPushExactIntReserve(n: Int): String = {
    let b = bytesWithCap(32);
    bytesPushStr(b, "0123456789abcdefghij");
    bytesPushStr(b, "x" + intToStr(n));
    bytesToString(b)
}

def hotBytesPushSingleIntExact(n: Int): String = {
    let b = bytesZeroed(31);
    bytesPushStr(b, intToStr(n));
    intToStr(bytesLen(b)) + ":" + bytesSliceToString(b, 31, bytesLen(b) - 31)
}

def longLetChain(x: Int): String = {
    let k0 = noInlineI64(x + 1);
    let k1 = noInlineI64(k0 + 1);
    let k2 = noInlineI64(k1 + 1);
    let k3 = noInlineI64(k2 + 1);
    let k4 = noInlineI64(k3 + 1);
    let k5 = noInlineI64(k4 + 1);
    let k6 = noInlineI64(k5 + 1);
    let k7 = noInlineI64(k6 + 1);
    let k8 = noInlineI64(k7 + 1);
    let k9 = noInlineI64(k8 + 1);
    let k10 = noInlineI64(k9 + 1);
    let k11 = noInlineI64(k10 + 1);
    let k12 = noInlineI64(k11 + 1);
    "done:" + intToStr(k12)
}

def testEvalOrderAndAlias(): String = {
    let log = bytesNew();
    let step = (tag: String, v: Int) -> {
        bytesPushStr(log, tag + ";");
        v
    };
    let s = "A:" + intToStr(step("first", 11)) + ":B:" + boolToStr({ bytesPushStr(log, "second;"); true }) + ":C:" + intToStr(step("third", 22));
    let b = bytesNew();
    bytesPushStr(b, "a:" + intToStr(bytesLen(b)) + ":" + { bytesPushStr(b, "X"); "b" });
    s + "#" + bytesToString(log) + "#" + bytesToString(b)
}

def testNulAndUtf8(n: Int): String = {
    let s = "中文\0" + intToStr(n) + "\0🚀";
    let b = bytesNew();
    bytesPushStr(b, "前\0" + intToStr(n) + "\0後");
    let bs = bytesToString(b);
    let b0 = strByteAt(s, 6);
    let b1 = bytesGet(b, 3);
    intToStr(strLen(s)) + ":" + intToStr(strLen(bs)) + ":" + intToStr(b0) + ":" + intToStr(b1) + ":" + intToStr(strByteAt(s, 7))
}

def checkBoundary(v: Int): String = {
    let dv = noInlineI64(v);
    let s1 = intToStr(dv);
    let s2 = i64ToStr(dv);
    let s3 = "[" + intToStr(dv) + "]";
    let b = bytesNew();
    bytesPushStr(b, "[" + intToStr(dv) + "]");
    let s4 = bytesToString(b);
    if (s1 == s2 && s3 == s4 && ("[" + s1 + "]") == s3) s1 else "MISMATCH:" + s1 + "/" + s2 + "/" + s3 + "/" + s4
}

def checkBoundary32(v: Int32): String = {
    let dv = noInlineI32(v);
    let s1 = i32ToStr(dv);
    let s2 = "(" + i32ToStr(dv) + ")";
    let b = bytesNew();
    bytesPushStr(b, "(" + i32ToStr(dv) + ")");
    let s3 = bytesToString(b);
    if (s2 == s3 && ("(" + s1 + ")") == s2) s1 else "MISMATCH32:" + s1
}

def main(): Void = {
    let min64 = -9223372036854775807 - 1;
    let max64 = 9223372036854775807;
    let min32 = -2147483647i32 - 1i32;
    let max32 = 2147483647i32;
    let bounds = [
        checkBoundary(0),
        checkBoundary(1),
        checkBoundary(-1),
        checkBoundary(9),
        checkBoundary(10),
        checkBoundary(-10),
        checkBoundary(min64),
        checkBoundary(max64),
        checkBoundary32(0i32),
        checkBoundary32(min32),
        checkBoundary32(max32)
    ];
    let bOut = bytesNew();
    let first = cell true;
    forEach(bounds, x -> {
        if (!@first) bytesPushStr(bOut, ",") else first <- false;
        bytesPushStr(bOut, x)
    });
    printLn(bytesToString(bOut));
    printLn(hotConcatFmt("P:", noInlineI64(-42), noInlineI32(-99i32), noInlineBool(true), "Z"));
    printLn(hotStrConcatFn("S:", noInlineI64(0), noInlineBool(false)));
    printLn(hotConstFold());
    printLn(hotStandalone(noInlineI64(min64), noInlineI32(min32), noInlineBool(true)));
    printLn(hotBytesPush("B:", noInlineI64(-10), noInlineI32(2147483647i32), noInlineBool(false), "end"));
    let segA = noInlineStr("AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA");
    let segB = noInlineStr("BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB");
    let segC = noInlineStr("CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC");
    printLn(hotBytesPushReserve(segA, segB, segC));
    printLn(hotBytesPushExactIntReserve(noInlineI64(1)));
    printLn(hotBytesPushSingleIntExact(noInlineI64(-10)));
    printLn(longLetChain(noInlineI64(1000)));
    printLn(intToStr(hotScopedFmt(noInlineI64(12345), noInlineBool(false))));
    printLn(testEvalOrderAndAlias());
    printLn(testNulAndUtf8(noInlineI64(707)))
}
EOF

SIDRA_STR_FUSION_STATS=1 "$ABS_SIDRA_BIN" -e -O2 -o "$TMP_DIR/p82_core_o2.ll" "$TMP_DIR/p82_core.sdr" 2>"$TMP_DIR/p82_stats.txt"
cat "$TMP_DIR/p82_stats.txt"
"$PYTHON" - "$TMP_DIR/p82_stats.txt" << 'PYEOF'
import re, sys
txt = open(sys.argv[1]).read()
m = re.search(
    r'\[sidra-str-fusion\] concat_int_fused=(\d+) concat_bool_fused=(\d+) concat_lit_folded=(\d+) standalone_int_fused=(\d+) bytes_push_fused=(\d+)',
    txt,
)
assert m, f"Missing [sidra-str-fusion] stats line in:\n{txt}"
vals = [int(x) for x in m.groups()]
assert all(v > 0 for v in vals), f"Expected all 5 fusion counters > 0, got {vals}\n{txt}"
print(f"Stats verified: {vals}")
PYEOF

verify_ir "$TMP_DIR/p82_core_o2.ll"

# LLVM IR assertions on hot functions and @__sdr_fmt_i64_tail
"$PYTHON" - "$TMP_DIR/p82_core_o2.ll" << 'PYEOF'
import re, sys

ll = open(sys.argv[1]).read()

def fn_body(name):
    pat = re.compile(r'^define\b[^\n]*@"?(?:\$root\.)?' + re.escape(name) + r'"?\([^\n]*\)\s*(?:[^{]*)\{(.*?)\n\}', re.M | re.S)
    m = pat.search(ll)
    assert m, f"Could not find LLVM function {name}"
    return m.group(1)

fmt_m = re.search(r'^define internal fastcc i64 @__sdr_fmt_i64_tail\([^\n]*\)\s*[^{]*\{(.*?)\n\}', ll, re.M | re.S)
assert fmt_m, "Missing internal fastcc @__sdr_fmt_i64_tail"
fmt_ir = fmt_m.group(1)
assert "udiv i64" in fmt_ir and "urem i64" in fmt_ir, f"Expected unsigned udiv/urem in @__sdr_fmt_i64_tail\n{fmt_ir}"
assert "ptrtoint" not in fmt_ir, f"Unexpected ptrtoint in @__sdr_fmt_i64_tail\n{fmt_ir}"

cf_ir = fn_body("hotConcatFmt")
assert "@std.str.intToStr" not in cf_ir and "@std.str.i32ToStr" not in cf_ir and "@std.str.i64ToStr" not in cf_ir and "@std.str.boolToStr" not in cf_ir, f"hotConcatFmt still calls std.str formatters:\n{cf_ir}"
assert "@__sdr_fmt_i64_tail" in cf_ir and "!range !" in cf_ir, f"hotConcatFmt should call @__sdr_fmt_i64_tail with !range:\n{cf_ir}"
allocs = re.findall(r'@(?:gc_alloc_atomic_uninit|__sdr_tlab_alloc_atomic)\(', cf_ir)
assert len(allocs) == 1, f"Expected single string allocation in hotConcatFmt, got {len(allocs)}:\n{cf_ir}"

sc_ir = fn_body("hotStrConcatFn")
assert "@std.str.intToStr" not in sc_ir and "@std.str.boolToStr" not in sc_ir, f"hotStrConcatFn still calls std.str formatters:\n{sc_ir}"
assert "@__sdr_fmt_i64_tail" in sc_ir, f"hotStrConcatFn should fuse via @__sdr_fmt_i64_tail:\n{sc_ir}"

fold_ir = fn_body("hotConstFold")
assert "@__sdr_fmt_i64_tail" not in fold_ir and "@gc_alloc" not in fold_ir and "@__sdr_tlab" not in fold_ir, f"hotConstFold should constant-fold to .rodata with 0 allocs:\n{fold_ir}"
assert "k=42,neg=-7,min=-9223372036854775808,i32=-2147483648,b=true,false" in ll, "Expected folded .rodata string constant in IR"

st_ir = fn_body("hotStandalone")
assert "@std.str.intToStr" not in st_ir and "@std.str.i32ToStr" not in st_ir and "@std.str.i64ToStr" not in st_ir and "@std.str.boolToStr" not in st_ir, f"hotStandalone still calls std.str formatters:\n{st_ir}"
assert "@__sdr_fmt_i64_tail" in st_ir, f"hotStandalone should call @__sdr_fmt_i64_tail:\n{st_ir}"

bp_builder_ir = fn_body("hotBytesPushBuilder")
assert "@std.str.intToStr" not in bp_builder_ir and "@std.str.i32ToStr" not in bp_builder_ir and "@std.str.boolToStr" not in bp_builder_ir, f"hotBytesPushBuilder still calls std.str formatters:\n{bp_builder_ir}"
assert "@__sdr_fmt_i64_tail" in bp_builder_ir, f"hotBytesPushBuilder should format ints via @__sdr_fmt_i64_tail:\n{bp_builder_ir}"
assert "bytesPushInt" not in bp_builder_ir, f"hotBytesPushBuilder must not call bytesPushInt:\n{bp_builder_ir}"
assert "std.bytes.bytesPushStr" in bp_builder_ir, f"hotBytesPushBuilder should directly call bytesPushStr:\n{bp_builder_ir}"
assert "std.bytes.ensureExtra" in bp_builder_ir, f"hotBytesPushBuilder should pre-reserve via ensureExtra:\n{bp_builder_ir}"
ensure_idx = bp_builder_ir.index("std.bytes.ensureExtra")
first_push_idx = bp_builder_ir.index("std.bytes.bytesPushStr")
assert ensure_idx < first_push_idx, f"hotBytesPushBuilder must call ensureExtra before pushes:\n{bp_builder_ir}"
assert "@gc_alloc" not in bp_builder_ir and "@__sdr_tlab" not in bp_builder_ir, f"hotBytesPushBuilder must have ZERO heap String allocations:\n{bp_builder_ir}"

res_ir = fn_body("hotBytesPushReserve")
ensure_calls = [m.start() for m in re.finditer(r'call\b[^\n]*ensureExtra"?\(', res_ir)]
push_calls = [m.start() for m in re.finditer(r'call\b[^\n]*bytesPushStr"?\(', res_ir)]
assert len(ensure_calls) == 1 and len(push_calls) == 4, f"hotBytesPushReserve expected 1 pre-reserve ensureExtra + 4 pushes:\n{res_ir}"
assert push_calls[0] < ensure_calls[0] < push_calls[1] < push_calls[2] < push_calls[3], f"ensureExtra must execute strictly before the 3 fused segment pushes:\n{res_ir}"
assert "bytesToString" not in res_ir or len(re.findall(r'@gc_alloc_atomic_uninit\(', res_ir)) <= 2, f"Unexpected temporary concat allocations in hotBytesPushReserve:\n{res_ir}"

exact_int_ir = fn_body("hotBytesPushExactIntReserve")
assert "@__sdr_fmt_i64_tail" in exact_int_ir and "bytesPushInt" not in exact_int_ir, f"hotBytesPushExactIntReserve should format int via @__sdr_fmt_i64_tail:\n{exact_int_ir}"
m_ext = re.search(r'call\b[^\n]*ensureExtra"?\([^\n]+,\s*i64\s+(%r\d+)\)', exact_int_ir)
assert m_ext, f"hotBytesPushExactIntReserve must pass dynamic exact length reg (not 21) to ensureExtra:\n{exact_int_ir}"
exact_pushes = [m.start() for m in re.finditer(r'call\b[^\n]*bytesPushStr"?\(', exact_int_ir)]
assert len(exact_pushes) == 3 and exact_pushes[0] < m_ext.start() < exact_pushes[1] < exact_pushes[2], f"ensureExtra must precede the 2 fused pushes in hotBytesPushExactIntReserve:\n{exact_int_ir}"

single_int_ir = fn_body("hotBytesPushSingleIntExact")
assert "@__sdr_fmt_i64_tail" in single_int_ir and "bytesPushInt" not in single_int_ir, f"hotBytesPushSingleIntExact must use @__sdr_fmt_i64_tail without bytesPushInt:\n{single_int_ir}"
single_pushes = re.findall(r'call\b[^\n]*bytesPushStr"?\(', single_int_ir)
assert len(single_pushes) == 1, f"hotBytesPushSingleIntExact should call bytesPushStr once:\n{single_int_ir}"
assert "@__sdr_tlab" not in single_int_ir, f"Unexpected TLAB alloc in hotBytesPushSingleIntExact:\n{single_int_ir}"

scoped_ir = fn_body("hotScopedFmt")
assert "@__sdr_fmt_i64_tail" in scoped_ir, f"hotScopedFmt should call @__sdr_fmt_i64_tail:\n{scoped_ir}"
assert "@std.str.intToStr" not in scoped_ir and "@std.str.boolToStr" not in scoped_ir, f"hotScopedFmt still calls std.str formatters:\n{scoped_ir}"
assert "llvm.launder.invariant.group" in scoped_ir, f"hotScopedFmt should use ScratchStorage for scoped concat:\n{scoped_ir}"

bp_ir = fn_body("hotBytesPush")
assert "@std.str.intToStr" not in bp_ir and "@std.str.i32ToStr" not in bp_ir and "@std.str.boolToStr" not in bp_ir, f"hotBytesPush still calls std.str formatters:\n{bp_ir}"
assert "@__sdr_fmt_i64_tail" in bp_ir and "std.bytes.bytesPushStr" in bp_ir and "bytesPushInt" not in bp_ir, f"hotBytesPush should directly call @__sdr_fmt_i64_tail + bytesPushStr:\n{bp_ir}"
PYEOF

"$ABS_SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p82_core_o2$EXE_EXT" "$TMP_DIR/p82_core.sdr"
"$ABS_SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O0 -o "$TMP_DIR/p82_core_o0$EXE_EXT" "$TMP_DIR/p82_core.sdr"
OUT_O2="$("$TMP_DIR/p82_core_o2$EXE_EXT")"
OUT_O0="$("$TMP_DIR/p82_core_o0$EXE_EXT")"
EXPECTED_CORE="$(cat << 'EOF'
0,1,-1,9,10,-10,-9223372036854775808,9223372036854775807,0,-2147483648,2147483647
P:-42:-99:-43:true:Z
S:0false
k=42,neg=-7,min=-9223372036854775808,i32=-2147483648,b=true,false
-9223372036854775808|-9223372036854775808|-2147483648|true|-123|45|false
B:-10:2147483647:false:end|-10|2147483647|true|sc=-9
0123456789abcdef0123456789abcdefAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC
0123456789abcdefghijx1
34:-10
done:1013
19
A:11:B:true:C:22#first;second;third;#Xa:0:b
15:11:0:0:55
EOF
)"
assert_eq "p82_core_o2" "$EXPECTED_CORE" "$OUT_O2"
assert_eq "p82_core_o0_vs_o2" "$OUT_O0" "$OUT_O2"
assert_eq "p82_core_gc_stress" "$EXPECTED_CORE" "$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 "$TMP_DIR/p82_core_o2$EXE_EXT")"

# ==============================================================================
# 2. Panic Ordering Guard: RHS panic in bytesPushStr must NOT touch Bytes buffer
# ==============================================================================
cat > "$TMP_DIR/p82_panic_order.sdr" << 'EOF'
use std.str.intToStr
use std.bytes.{bytesNew, bytesLen, bytesPushStr}

def failRight(bLen: Int): String = {
    printLn("before_panic_len=" + intToStr(bLen));
    panic("rhs_boom")
}

def main(): Void = {
    let b = bytesNew();
    bytesPushStr(b, "prefix:" + intToStr(bytesLen(b)) + ":" + failRight(bytesLen(b)))
}
EOF
"$ABS_SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p82_panic_order$EXE_EXT" "$TMP_DIR/p82_panic_order.sdr"
set +e
PANIC_OUT="$("$TMP_DIR/p82_panic_order$EXE_EXT" 2>&1)"
PANIC_RC=$?
set -e
if [ "$PANIC_RC" -eq 0 ]; then
    echo "FAIL [p82_panic_order]: expected non-zero exit code" >&2
    exit 1
fi
if ! printf '%s' "$PANIC_OUT" | grep -q "before_panic_len=0"; then
    echo "FAIL [p82_panic_order]: expected before_panic_len=0 (buffer unmodified before RHS panic), got: $PANIC_OUT" >&2
    exit 1
fi
echo "PASS [p82_panic_order]: RHS panic saw unmodified buffer len=0"
PASS=$((PASS + 1))

# ==============================================================================
# 3. Negative Guard: User-defined intToStr / bytesPushStr & --no-project std/str.sdr
# ==============================================================================
cat > "$TMP_DIR/p82_shadow_local.sdr" << 'EOF'
def intToStr(n: Int): String = if (n == 0) "CUSTOM_ZERO" else "CUSTOM_NUM"

data MyBuf { MyBuf(Cell String) }
def bytesPushStr(b: MyBuf, s: String): Void = match b {
    MyBuf(c) -> c <- @c + "[" + s + "]",
}

def main(): Void = {
    let b = MyBuf(cell "");
    bytesPushStr(b, "v=" + intToStr(0) + ":" + intToStr(42));
    match b { MyBuf(c) -> printLn(@c) }
}
EOF
"$ABS_SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p82_shadow_local$EXE_EXT" "$TMP_DIR/p82_shadow_local.sdr"
assert_eq "p82_shadow_local" "[v=CUSTOM_ZERO:CUSTOM_NUM]" "$("$TMP_DIR/p82_shadow_local$EXE_EXT")"

# Extern-shadowed intToStr / bytesPushStr under --no-project must NEVER be fused
cat > "$TMP_DIR/p82_shadow_ext.c" << 'EOF'
#include <stdio.h>
#include <string.h>
const char *p82_ext_int_to_str(long long n) {
    return n == 0 ? "EXT_Z" : "EXT_N";
}
static char g_ext_buf[256];
static size_t g_ext_len = 0;
void p82_ext_push_str(long long h, const char *s) {
    (void)h;
    size_t sl = strlen(s);
    if (g_ext_len + sl + 2 < sizeof(g_ext_buf)) {
        g_ext_buf[g_ext_len++] = '<';
        memcpy(g_ext_buf + g_ext_len, s, sl);
        g_ext_len += sl;
        g_ext_buf[g_ext_len++] = '>';
        g_ext_buf[g_ext_len] = '\0';
    }
}
const char *p82_ext_finish(void) { return g_ext_buf; }
EOF
cat > "$TMP_DIR/p82_shadow_ext.sdr" << 'EOF'
extern "p82_ext_int_to_str" def intToStr(n: Int): String
extern "p82_ext_push_str" def bytesPushStr(b: Int, s: String): Void
extern "p82_ext_finish" def extFinish(): String

def main(): Void = {
    bytesPushStr(1, "v=" + intToStr(0) + ":" + intToStr(42));
    printLn(extFinish())
}
EOF
"$ABS_SIDRA_BIN" --no-project -e -O2 -o "$TMP_DIR/p82_shadow_ext.ll" "$TMP_DIR/p82_shadow_ext.sdr"
verify_ir "$TMP_DIR/p82_shadow_ext.ll"
"$PYTHON" - "$TMP_DIR/p82_shadow_ext.ll" << 'PYEOF'
import sys
ll = open(sys.argv[1]).read()
assert "@p82_ext_int_to_str" in ll and "@p82_ext_push_str" in ll
assert "@__sdr_fmt_i64_tail" not in ll
PYEOF
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/p82_shadow_ext.ll" -x c "$TMP_DIR/p82_shadow_ext.c" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS \
    -o "$TMP_DIR/p82_shadow_ext$EXE_EXT"
assert_eq "p82_shadow_extern_no_project" "<v=EXT_Z:EXT_N>" "$("$TMP_DIR/p82_shadow_ext$EXE_EXT")"

# ==============================================================================
# 4. Multi-CGU (--jobs 4) + Debug Info (-g)
# ==============================================================================
mkdir -p "$TMP_DIR/mcgu/src"
cat > "$TMP_DIR/mcgu/sidra.toml" << 'EOF'
name = "mcgu_p82"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TMP_DIR/mcgu/src/fmt_a.sdr" << 'EOF'
use std.str.{intToStr, i32ToStr, boolToStr}
pub def fmtA(x: Int, y: Int32, f: Bool): String =
    "A[" + intToStr(x) + "," + i32ToStr(y) + "," + boolToStr(f) + "]"
EOF
cat > "$TMP_DIR/mcgu/src/fmt_b.sdr" << 'EOF'
use std.str.{intToStr, boolToStr}
use std.bytes.{bytesNew, bytesPushStr, bytesToString}
pub def fmtB(x: Int, f: Bool): String = {
    let b = bytesNew();
    bytesPushStr(b, "B{" + intToStr(x) + ":" + boolToStr(f) + "}");
    bytesToString(b)
}
EOF
cat > "$TMP_DIR/mcgu/src/main.sdr" << 'EOF'
use std.str.intToStr
use fmt_a.fmtA
use fmt_b.fmtB
def main(): Void = {
    let a = fmtA(-9223372036854775807 - 1, -2147483647i32 - 1i32, true);
    let b = fmtB(9223372036854775807, false);
    printLn(a + ";" + b + ";" + intToStr(42))
}
EOF
(cd "$TMP_DIR/mcgu" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$TMP_DIR/mcgu_cache" "$ABS_SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/mcgu_app$EXE_EXT")
assert_eq "p82_multicgu_jobs4" "A[-9223372036854775808,-2147483648,true];B{9223372036854775807:false};42" "$("$TMP_DIR/mcgu_app$EXE_EXT")"

"$ABS_SIDRA_BIN" -e -g -O0 -o "$TMP_DIR/p82_core_dbg.ll" "$TMP_DIR/p82_core.sdr"
verify_ir "$TMP_DIR/p82_core_dbg.ll"
"$ABS_SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -g -O0 -o "$TMP_DIR/p82_core_dbg$EXE_EXT" "$TMP_DIR/p82_core.sdr"
assert_eq "p82_debug_info_e2e" "$EXPECTED_CORE" "$("$TMP_DIR/p82_core_dbg$EXE_EXT")"

# ==============================================================================
# 5. Freestanding Mode (--freestanding) + Symbol Collision Check on @__sdr_fmt_i64_tail
# ==============================================================================
cat > "$TMP_DIR/p82_fs_probe.c" << 'EOF'
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

extern int64_t p82_fs_run(int64_t sel);

void *sdr_scoped_alloc(int64_t n) {
    return malloc((size_t)(n > 0 ? n : 1));
}
void sdr_scoped_free(void *p) { free(p); }
void sdr_scoped_ptr_free(void *p) { free(p); }
void sdr_div_zero_fail(void) { abort(); }
void sdr_match_fail(void) { abort(); }
void sdr_bounds_fail64(int64_t a, int64_t b) { (void)a; (void)b; abort(); }
void sdr_contract_fail_len(void *p) { (void)p; abort(); }
void sdr_panic_len(void *p) { (void)p; abort(); }
int32_t sdr_str_cmp_len(void *a, void *b) {
    int64_t la = *(int64_t *)a;
    int64_t lb = *(int64_t *)b;
    if (la != lb) return la < lb ? -1 : 1;
    return memcmp((char *)a + 8, (char *)b + 8, (size_t)la);
}

int main(void) {
    printf("%lld:%lld\n", (long long)p82_fs_run(1), (long long)p82_fs_run(0));
    return 0;
}
EOF

cat > "$TMP_DIR/p82_fs.sdr" << 'EOF'
extern "sdr_scoped_alloc" def fsScopedAlloc(n: Int): Ptr
extern "sdr_scoped_free" def fsScopedFree(p: Ptr): Void

pub extern "p82_fs_run" def fsRun(sel: Int): Int = {
    let a = if (sel != 0) "alpha" else "b";
    let b = if (sel != 0) "omega" else "c";
    let s = a + ":" + b;
    let s2 = "v=" + a + "#" + b + "!";
    let ok = if (sel != 0) s == "alpha:omega" && s2 == "v=alpha#omega!" else s == "b:c" && s2 == "v=b#c!";
    if (ok) strLen(s) * 100 + strLen(s2) else -1
}
EOF
"$ABS_SIDRA_BIN" --freestanding -O2 -e -o "$TMP_DIR/p82_fs.ll" "$TMP_DIR/p82_fs.sdr"
verify_ir "$TMP_DIR/p82_fs.ll"
"$PYTHON" - "$TMP_DIR/p82_fs.ll" << 'PYEOF'
import sys
ll = open(sys.argv[1]).read()
assert "@gc_alloc" not in ll and "@__sdr_tlab" not in ll, f"Freestanding ScopedStorage IR leaked GC calls:\n{ll}"
PYEOF
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir "$TMP_DIR/p82_fs.ll" -x c "$TMP_DIR/p82_fs_probe.c" -o "$TMP_DIR/p82_fs$EXE_EXT"
assert_eq "p82_freestanding_str_concat" "1114:306" "$("$TMP_DIR/p82_fs$EXE_EXT")"

# Hosted collision check: user extern named "__sdr_fmt_i64_tail" + fused intToStr
cat > "$TMP_DIR/p82_sym_col.c" << 'EOF'
#include <stdint.h>
int64_t __sdr_fmt_i64_tail(int64_t x) { return x + 100; }
EOF
cat > "$TMP_DIR/p82_sym_col.sdr" << 'EOF'
use std.str.intToStr
extern "__sdr_fmt_i64_tail" def extHelper(x: Int): Int

def noInline(x: Int): Int = { let c = cell x; @c }

def main(): Void = {
    let r = extHelper(noInline(23));
    printLn("ext=" + intToStr(r) + ",num=" + intToStr(noInline(-42)))
}
EOF
"$ABS_SIDRA_BIN" -e -O2 -o "$TMP_DIR/p82_sym_col.ll" "$TMP_DIR/p82_sym_col.sdr"
verify_ir "$TMP_DIR/p82_sym_col.ll"
"$PYTHON" - "$TMP_DIR/p82_sym_col.ll" << 'PYEOF'
import re, sys
ll = open(sys.argv[1]).read()
assert re.search(r'@"?__sdr_fmt_i64_tail\$\d+"?', ll), "Expected collision-avoided @__sdr_fmt_i64_tail$N helper"
PYEOF
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/p82_sym_col.ll" -x c "$TMP_DIR/p82_sym_col.c" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS \
    -o "$TMP_DIR/p82_sym_col$EXE_EXT"
assert_eq "p82_fmt_symbol_collision_safe" "ext=123,num=-42" "$("$TMP_DIR/p82_sym_col$EXE_EXT")"

# ==============================================================================
# 6. JS & WasmGC Parity
# ==============================================================================
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" --target js -O2 -o "$TMP_DIR/p82_core.mjs" "$TMP_DIR/p82_core.sdr"
    JS_OUT="$(node "$TMP_DIR/p82_core.mjs")"
    assert_eq "p82_js_parity" "$EXPECTED_CORE" "$JS_OUT"

    "$ABS_SIDRA_BIN" --target wasm-gc -O2 -o "$TMP_DIR/p82_core.wasm" "$TMP_DIR/p82_core.sdr"
    cat > "$TMP_DIR/p82_run_wgc.mjs" << 'EOF'
import { readFileSync } from "node:fs";
import { instantiate } from "./p82_core.mjs";
const wasmBytes = readFileSync(new URL("./p82_core.wasm", import.meta.url));
await instantiate(wasmBytes);
EOF
    WGC_OUT="$(node "$TMP_DIR/p82_run_wgc.mjs")"
    assert_eq "p82_wasmgc_parity" "$EXPECTED_CORE" "$WGC_OUT"
fi

# ==============================================================================
# 7. --verified-opt Compatibility (guarded by command -v z3)
# ==============================================================================
if command -v z3 >/dev/null 2>&1; then
    cat > "$TMP_DIR/p82_vopt.sdr" << 'EOF'
use std.str.{intToStr, boolToStr}
pub verified def fmtVerified(x: Int, ok: Bool): String =
    "v=" + intToStr(x) + ":" + boolToStr(ok)
def main(): Void = printLn(fmtVerified(-17, true))
EOF
    "$ABS_SIDRA_BIN" --verified-opt --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p82_vopt$EXE_EXT" "$TMP_DIR/p82_vopt.sdr"
    assert_eq "p82_verified_opt" "v=-17:true" "$("$TMP_DIR/p82_vopt$EXE_EXT")"
fi

echo "All $PASS P8.2 tests passed!"

#!/bin/sh
# End-to-end soundness, IR optimization, backend parity, incremental CGU cache,
# `--equiv`, and cold Z3 body-only negative-mutant regression suite for
# Proof-Carrying Optimization (PCO) Layer 3-4:
#   1. Layer 3 LLVM function & call-site attributes (`willreturn memory(none) nosync nofree`)
#      and fail-closed negative controls (recursion, mutual recursion, loops, panic,
#      unproven division, Cell write, Vec mutation, assume, extern, --contracts=check).
#   2. Layer 3 Core IR & LLVM aggressive LICM, CSE, and Total-Pure DCE (positive hits +
#      preservation of side-effecting / recursive / aborting / checked calls).
#   3. Layer 4 Core IR Verified Partial Evaluation (Int64/Int32/Bool/ADT constructors,
#      multi-hop let propagation, shift masking, wraparound) + strict fail-closed controls
#      (div-by-zero, wMin/-1, IEEE-754 NaN/signed-zero, lexical shadowing, budget cap,
#      --contracts=check).
#   4. Multi-CGU incremental cache invalidation & SIDRA_JOBS=1 vs SIDRA_JOBS=4 parity.
#   5. Cold Z3 (--no-cache) proofs for all Layer 3-4 kernels, universal theorems,
#      `--equiv` equivalence suite, and body-only negative mutants.
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
PYTHON="${PYTHON:-python3}"
SIDRA_SKIP_VERIFY="${SIDRA_SKIP_VERIFY:-0}"

REPO_ROOT="$(pwd)"
case "$SIDRA_BIN" in
    /*) ;;
    *) SIDRA_BIN="$REPO_ROOT/$SIDRA_BIN" ;;
esac
case "$SIDRA_RUNTIME" in
    /*) ;;
    *) SIDRA_RUNTIME="$REPO_ROOT/$SIDRA_RUNTIME" ;;
esac

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_pco_l34.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

strip_cr() {
    printf '%s' "$1" | tr -d '\r'
}

UNAME_S="$(uname -s)"
EXE_EXT=""
if [ "${OS:-}" = "Windows_NT" ] || case "$UNAME_S" in MINGW*|MSYS*|CYGWIN*) true ;; *) false ;; esac; then
    EXE_EXT=".exe"
fi

expect_nonzero_stderr() {
    name="$1"
    src="$2"
    mode="$3"
    want_substr="$4"
    bin="$TMP_DIR/${name}_fail$EXE_EXT"
    "$SIDRA_BIN" build --no-project --no-cache -O2 "--contracts=$mode" --runtime "$SIDRA_RUNTIME" -o "$bin" "$src"
    set +e
    out="$("$bin" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [$name]: expected non-zero exit under --contracts=$mode, got rc=0 out='$out'" >&2
        exit 1
    fi
    if ! printf '%s' "$out" | grep -q "$want_substr"; then
        echo "FAIL [$name]: expected '$want_substr' in stderr, got rc=$rc out='$out'" >&2
        exit 1
    fi
}

# ---------------------------------------------------------------------------
# 1. Layer 3 LLVM Attributes + LICM/CSE/DCE + Fail-Closed Negative Controls
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/pco_l3_attrs.sdr" << 'EOF'
use std.str.intToStr
use std.vec.{Vec, vecNew, vecPush, vecLen}

extern "labs" def extLabs(x: Int): Int

def opaqueVal(x: Int): Int = {
    let c = cell x;
    for (i = 0) {
        if (i < 1) { c <- @c + 0; continue(i + 1) }
    };
    @c
}

pub verified def clampNonNeg(x: Int): Int
    ensures r -> r >= 0
= {
    let a = if (x < 0) 0 else x;
    let b = if (a > 1000000) 1000000 else a;
    let c = if (b < 0) 0 else b;
    if (c > 500000) 500000 else c
}

pub verified def clampPos(x: Int): Int
    ensures r -> r >= 1
= {
    let a = if (x < 1) 1 else x;
    let b = if (a > 1000000) 1000000 else a;
    let c = if (b < 1) 1 else b;
    if (c > 500000) 500000 else c
}

// Non-constant divisor proved total unconditionally by PCO Layer 3.
pub verified def normDivTotal(x: Int, y: Int): Int = {
    let d = if (y <= 0) 1 else y;
    let a = if (x < 0) 0 else x;
    let q = a / d;
    let r = a % d;
    let t1 = if (q < 0) 0 else q;
    let t2 = if (r < 0) 0 else r;
    t1 + t2
}

// Cross-function callee summary proves divisor >= 1 unconditionally.
pub verified def crossFnSafeDiv(x: Int, y: Int): Int = {
    let d = clampPos(y);
    let a = if (x < 0) 0 else x;
    let q = a / d;
    let r = a % d;
    q * 2 + r
}

// Precondition-conditional total-pure: `define` MUST fail closed (no willreturn/memory(none)),
// while a call site proving x >= 0 && d >= 1 gets call-site `willreturn memory(none) nosync nofree`.
pub verified def condSafeDiv(x: Int, d: Int): Int
    requires x >= 0 && d >= 1
= {
    let q = x / d;
    let r = x % d;
    let s1 = q + r;
    let s2 = s1 * 3;
    let s3 = s2 - r;
    let s4 = s3 + q;
    let s5 = s4 ^ 7;
    s5 + s1
}

// Negative control 1: self-recursive verified def (must NOT get willreturn)
pub verified def recCountdown(n: Int): Int =
    if (n <= 0) 0 else 1 + recCountdown(n - 1)

// Negative control 2: mutually recursive verified def SCC (must NOT get willreturn)
pub verified def mutRecA(n: Int): Int =
    if (n <= 0) 0 else mutRecB(n - 1) + 1

pub verified def mutRecB(n: Int): Int =
    if (n <= 0) 0 else mutRecA(n - 1) + 2

// Negative control 3: looping verified def (must NOT get willreturn)
pub verified def loopAccum(n: Int): Int =
    for (i = 0, acc = 0) {
        if (i < n) continue(i + 1, acc + i) else acc
    }

// Negative control 4: may panic (must NOT get willreturn or memory(none))
pub verified def mayPanicFn(x: Int): Int =
    if (x == -999999) panic("triggered") else x + 1

// Negative control 5: unproven integer division (must NOT get willreturn or memory(none))
pub verified def unprovenDivFn(x: Int, y: Int): Int = {
    let q = x / y;
    let r = x % y;
    q + r
}

// Negative control 6: non-local Cell write (must NOT get willreturn or memory(none))
pub verified def cellWriteFn(c: Cell Int, x: Int): Int = {
    c <- @c + x;
    @c
}

// Negative control 7: mutable Vec write (must NOT get willreturn or memory(none))
pub verified def vecWriteFn(v: Vec Int, x: Int): Int = {
    vecPush(v, x);
    vecLen(v)
}

// Negative control 8: assume-guarded division (must NOT get willreturn or memory(none))
pub verified def assumeDivFn(x: Int, y: Int): Int = {
    assume(y >= 1);
    let q = x / y;
    let r = x % y;
    q + r
}

// Negative control 9: extern-backed function (must NOT get willreturn or memory(none))
pub verified def externDivFn(x: Int): Int = {
    let a = extLabs(x);
    let d = if (a < 1) 1 else a;
    a / d
}

// Negative control 10: unary bitwise-not wrapping unproven division/remainder
pub verified def bitNotDivFn(x: Int, d: Int): Int = ~(x / d)
pub verified def bitNotRemFn(x: Int, d: Int): Int = ~(x % d)

// Negative control 11: unary logical-not wrapping unproven division
pub verified def boolNotDivFn(x: Int, d: Int): Bool = !(x / d == 0)

// Negative control 12: tuple wrapping unproven division
pub verified def tupleDivFn(x: Int, d: Int): (Int, Int) = (x / d, 1)

// Negative control 13: unary bitwise-not wrapping conditional callee with unproven requires
pub verified def bitNotCondCalleeFn(x: Int, d: Int): Int = ~(condSafeDiv(x, d))

// Hot loop exercising LICM of `normDivTotal` + call-site attributes on `condSafeDiv`
def hotLoopCaller(n: Int, a: Int, b: Int): Int =
    for (i = 0, acc = 0) {
        if (i < n) {
            let v1 = normDivTotal(a, b);
            let ca = clampNonNeg(a);
            let cb = clampPos(b);
            let v2 = condSafeDiv(ca, cb);
            continue(i + 1, acc + v1 + v2)
        } else acc
    }

// CSE across an opaque Cell write + DCE of dead total-pure calls
def cseAndDceCaller(a: Int, b: Int, sink: Cell Int): Int = {
    let _dead1 = normDivTotal(a, b);
    let _dead2 = crossFnSafeDiv(a, b);
    let x1 = normDivTotal(a, b);
    let _w = cellWriteFn(sink, 1);
    let x2 = normDivTotal(a, b);
    x1 + x2 + @sink
}

def main(): Void = {
    let a = opaqueVal(100);
    let b = opaqueVal(7);
    let n = opaqueVal(5);
    let sink = cell 0;
    let v = vecNew();
    let r1 = normDivTotal(a, b);
    let r2 = crossFnSafeDiv(a, b);
    let r3 = hotLoopCaller(n, a, b);
    let r4 = cseAndDceCaller(a, b, sink);
    let r5 = recCountdown(opaqueVal(4));
    let r6 = mutRecA(opaqueVal(4));
    let r7 = loopAccum(opaqueVal(5));
    let r8 = mayPanicFn(a);
    let r9 = unprovenDivFn(a, b);
    let r10 = vecWriteFn(v, 99);
    let r11 = assumeDivFn(a, b);
    let r12 = externDivFn(a);
    let r13 = bitNotDivFn(a, b);
    let r14 = bitNotRemFn(a, b);
    let r15 = if (boolNotDivFn(a, b)) 1 else 0;
    let (r16, _) = tupleDivFn(a, b);
    let r17 = bitNotCondCalleeFn(a, b);
    printLn(
        intToStr(r1) + "," + intToStr(r2) + "," + intToStr(r3) + "," + intToStr(r4)
        + "," + intToStr(r5) + "," + intToStr(r6) + "," + intToStr(r7) + "," + intToStr(r8)
        + "," + intToStr(r9) + "," + intToStr(r10) + "," + intToStr(r11) + "," + intToStr(r12)
        + "," + intToStr(r13) + "," + intToStr(r14) + "," + intToStr(r15) + "," + intToStr(r16)
        + "," + intToStr(r17)
    )
}
EOF

L3_LL="$TMP_DIR/pco_l3_attrs.ll"
L3_CORE="$TMP_DIR/pco_l3_attrs.core"
L3_STATS="$TMP_DIR/pco_l3_stats.txt"
SIDRA_LICM_STATS=1 "$SIDRA_BIN" -O2 -e --dump-core "$L3_CORE" -o "$L3_LL" "$TMP_DIR/pco_l3_attrs.sdr" 2> "$L3_STATS"
if [ -x /opt/homebrew/opt/llvm@20/bin/opt ]; then
    /opt/homebrew/opt/llvm@20/bin/opt -passes=verify -disable-output "$L3_LL"
elif command -v opt >/dev/null 2>&1; then
    opt -passes=verify -disable-output "$L3_LL"
fi

"$PYTHON" - "$L3_LL" "$L3_CORE" "$L3_STATS" << 'PY'
import re, sys

ir = open(sys.argv[1]).read()
core = open(sys.argv[2]).read()
stats = open(sys.argv[3]).read()

def get_define_header(name):
    m = re.search(rf'^define [^\n]*@(?:__sdr_fn_)?{re.escape(name)}\([^\n]*\{{', ir, re.M)
    assert m, f"Missing define for @{name} in LLVM IR"
    return m.group(0)

def get_fn_body(name):
    m = re.search(rf'^define [^\n]*@(?:__sdr_fn_)?{re.escape(name)}\([^\n]*\{{.*?\n\}}', ir, re.M | re.S)
    assert m, f"Missing body for @{name} in LLVM IR"
    return m.group(0)

# Positive Layer 3 LLVM body attributes: willreturn memory(none) nosync nofree
for pos_fn in ["clampNonNeg", "clampPos", "normDivTotal", "crossFnSafeDiv"]:
    hdr = get_define_header(pos_fn)
    assert "willreturn" in hdr and "memory(none)" in hdr and "nosync" in hdr and "nofree" in hdr, (
        f"Expected willreturn memory(none) nosync nofree on @{pos_fn}, got: {hdr}"
    )

# Positive: normDivTotal and crossFnSafeDiv must have zero sdr_div_zero_fail
for div_fn in ["normDivTotal", "crossFnSafeDiv"]:
    body = get_fn_body(div_fn)
    assert "sdr_div_zero_fail" not in body, f"Unexpected sdr_div_zero_fail in @{div_fn}:\n{body}"

# Conditional total-pure: condSafeDiv `define` must NOT carry willreturn or memory(none)
cond_hdr = get_define_header("condSafeDiv")
assert "willreturn" not in cond_hdr and "memory(none)" not in cond_hdr, (
    f"condSafeDiv define must fail closed (requires guard needed), got: {cond_hdr}"
)
# Call site in hotLoopCaller MUST carry call-site `willreturn memory(none) nosync nofree`
hot_body = get_fn_body("hotLoopCaller")
assert re.search(r'call[^\n]*@(?:__sdr_fn_)?condSafeDiv\([^\n]*willreturn memory\(none\) nosync nofree', hot_body), (
    f"Expected call-site willreturn memory(none) nosync nofree for proven @condSafeDiv call:\n{hot_body}"
)

# Negative controls: recursion & loops MUST NOT have willreturn
for no_wr in ["recCountdown", "mutRecA", "mutRecB", "loopAccum"]:
    hdr = get_define_header(no_wr)
    assert "willreturn" not in hdr, f"Fail-closed violation: @{no_wr} must NOT have willreturn: {hdr}"

# Negative controls: panic, unproven div (including nested inside unary/tuple/cond-call),
# Cell write, Vec write, assume, extern MUST NOT have willreturn or memory(none)
for impure_fn in [
    "mayPanicFn", "unprovenDivFn", "cellWriteFn", "vecWriteFn", "assumeDivFn", "externDivFn",
    "bitNotDivFn", "bitNotRemFn", "boolNotDivFn", "tupleDivFn", "bitNotCondCalleeFn",
]:
    hdr = get_define_header(impure_fn)
    assert "willreturn" not in hdr and "memory(none)" not in hdr, (
        f"Fail-closed violation: @{impure_fn} must NOT have willreturn/memory(none): {hdr}"
    )

# Verify LICM, CSE, and DCE stats fired
m_licm = re.search(r'licm_hoisted=(\d+)', stats)
m_cse = re.search(r'cse_eliminated=(\d+)', stats)
m_dce = re.search(r'dce_eliminated=(\d+)', stats)
assert m_licm and int(m_licm.group(1)) >= 1, f"Expected licm_hoisted >= 1, got: {stats}"
assert m_cse and int(m_cse.group(1)) >= 1, f"Expected cse_eliminated >= 1, got: {stats}"
assert m_dce and int(m_dce.group(1)) >= 2, f"Expected dce_eliminated >= 2, got: {stats}"

# Verify cseAndDceCaller has only ONE call to normDivTotal and ZERO calls to crossFnSafeDiv
cse_body = get_fn_body("cseAndDceCaller")
assert len(re.findall(r'@(?:__sdr_fn_)?normDivTotal\(', cse_body)) == 1, f"Expected CSE+DCE to leave 1 @normDivTotal call:\n{cse_body}"
assert not re.search(r'@(?:__sdr_fn_)?crossFnSafeDiv\(', cse_body), f"Expected DCE to remove dead @crossFnSafeDiv call:\n{cse_body}"
assert re.search(r'@(?:__sdr_fn_)?cellWriteFn\(', cse_body) or "store i64" in cse_body, (
    f"Side-effecting @cellWriteFn store must NEVER be DCE'd:\n{cse_body}"
)

print(f"PASS [l3_attrs_licm_cse_dce]: {stats.strip()}")
PY

# Runtime parity for Section 1: -O0 vs -O2 vs --contracts=check
L3_O0="$TMP_DIR/l3_o0$EXE_EXT"
L3_O2="$TMP_DIR/l3_o2$EXE_EXT"
L3_CHK="$TMP_DIR/l3_chk$EXE_EXT"
"$SIDRA_BIN" build --no-project --no-cache -O0 --runtime "$SIDRA_RUNTIME" -o "$L3_O0" "$TMP_DIR/pco_l3_attrs.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$L3_O2" "$TMP_DIR/pco_l3_attrs.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --contracts=check --runtime "$SIDRA_RUNTIME" -o "$L3_CHK" "$TMP_DIR/pco_l3_attrs.sdr"
OUT_O0="$(strip_cr "$("$L3_O0")")"
OUT_O2="$(strip_cr "$("$L3_O2")")"
OUT_CHK="$(strip_cr "$("$L3_CHK")")"
if [ "$OUT_O0" != "$OUT_O2" ] || [ "$OUT_O0" != "$OUT_CHK" ]; then
    echo "FAIL [l3_parity]: O0='$OUT_O0' O2='$OUT_O2' CHK='$OUT_CHK'" >&2
    exit 1
fi
echo "PASS [l3_runtime_parity]: $OUT_O2"

# Verify --contracts=check fail-closed: checked function with failing requires is NEVER DCE'd or marked willreturn
cat > "$TMP_DIR/l3_check_dead_call.sdr" << 'EOF'
pub verified def mustBePositive(x: Int): Int
    requires x > 0
= x + 1

def main(): Void = {
    let _unused = mustBePositive(-5);
    printLn("should-not-reach")
}
EOF
L3_CHK_LL="$TMP_DIR/l3_check_dead_call.ll"
"$SIDRA_BIN" -O2 --contracts=check -e -o "$L3_CHK_LL" "$TMP_DIR/l3_check_dead_call.sdr"
"$PYTHON" - "$L3_CHK_LL" << 'PY'
import re, sys
ir = open(sys.argv[1]).read()
m = re.search(r'^define [^\n]*@(?:__sdr_fn_)?mustBePositive\([^\n]*\{', ir, re.M)
assert m, "Missing define @mustBePositive under --contracts=check"
assert "willreturn" not in m.group(0) and "memory(none)" not in m.group(0), (
    f"Checked function must NOT carry willreturn/memory(none): {m.group(0)}"
)
PY
expect_nonzero_stderr "l3_check_dead_call" "$TMP_DIR/l3_check_dead_call.sdr" "check" "requires"

# Verify dead call to mayPanicFn is NEVER DCE'd under --contracts=erase
cat > "$TMP_DIR/l3_dead_panic.sdr" << 'EOF'
pub verified def abortIfNeg(x: Int): Int =
    if (x < 0) panic("must-trigger-panic") else x

def opaque(x: Int): Int = {
    let c = cell x;
    @c
}

def main(): Void = {
    let _unused = abortIfNeg(opaque(-1));
    printLn("should-not-reach")
}
EOF
expect_nonzero_stderr "l3_dead_panic" "$TMP_DIR/l3_dead_panic.sdr" "erase" "must-trigger-panic"

# Verify dead calls to unary/tuple/cond-wrapped unproven div/rem are NEVER DCE'd or marked willreturn
for case_spec in \
    "bitnot_div:Int:~(x / d)" \
    "bitnot_rem:Int:~(x % d)" \
    "boolnot_div:Bool:!(x / d == 0)" \
    "tuple_div:(Int, Int):(x / d, 1)"; do
    cname="$(printf '%s' "$case_spec" | cut -d: -f1)"
    cretty="$(printf '%s' "$case_spec" | cut -d: -f2)"
    cexpr="$(printf '%s' "$case_spec" | cut -d: -f3-)"
    cfile="$TMP_DIR/l3_dead_${cname}.sdr"
    cll="$TMP_DIR/l3_dead_${cname}.ll"
    ccore="$TMP_DIR/l3_dead_${cname}.core"
    cat > "$cfile" << EOF
pub verified def wrappedDiv(x: Int, d: Int): $cretty = $cexpr

def opaque(x: Int): Int = {
    let c = cell x;
    @c
}

def main(): Void = {
    let _unused = wrappedDiv(opaque(10), opaque(0));
    printLn("should-not-reach")
}
EOF
    "$SIDRA_BIN" -O2 -e --dump-core "$ccore" -o "$cll" "$cfile"
    "$PYTHON" - "$cll" "$ccore" "$cname" << 'PY'
import re, sys
ir = open(sys.argv[1]).read()
core = open(sys.argv[2]).read()
cname = sys.argv[3]
m = re.search(r'^define [^\n]*@(?:__sdr_fn_)?wrappedDiv\([^\n]*\{', ir, re.M)
assert m, f"[{cname}] Missing define @wrappedDiv"
assert "willreturn" not in m.group(0) and "memory(none)" not in m.group(0), (
    f"[{cname}] wrappedDiv must NOT carry willreturn/memory(none): {m.group(0)}"
)
m_main = re.search(r'\(fun "main" .*?(?=\n\s*\(fun |\Z)', core, re.S)
assert m_main and (
    '(apply-dir "wrappedDiv"' in m_main.group(0)
    or '(bin div ' in m_main.group(0)
    or '(bin rem ' in m_main.group(0)
), (
    f"[{cname}] Core IR must retain dead wrappedDiv call or inlined div/rem:\n{core}"
)
PY
    expect_nonzero_stderr "l3_dead_${cname}_erase" "$cfile" "erase" "by zero"
    expect_nonzero_stderr "l3_dead_${cname}_check" "$cfile" "check" "by zero"
done
echo "PASS [l3_fail_closed_dce_and_check]"

# ---------------------------------------------------------------------------
# 2. Layer 4 Core IR Verified Partial Evaluation & Strict Isolation
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/pco_l4_pe.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.{intToStr, boolToStr}

def opaqueInt(x: Int): Int = {
    let c = cell x;
    for (i = 0) {
        if (i < 1) { c <- @c + 0; continue(i + 1) }
    };
    @c
}

def opaqueFloat(x: Float): Float = {
    let c = cell x;
    for (i = 0) {
        if (i < 1) { c <- @c + 0.0; continue(i + 1) }
    };
    @c
}

pub verified def clampRange(x: Int, lo: Int, hi: Int): Int
    requires lo <= hi
    ensures r -> r >= lo && r <= hi
= if (x < lo) lo else if (x > hi) hi else x

pub verified def normDivPe(x: Int, y: Int): Int = {
    let d = if (y <= 0) 1 else y;
    let a = if (x < 0) 0 else x;
    a / d + a % d
}

pub verified def condDivPe(x: Int, d: Int): Int
    requires x >= 0 && d >= 1
= x / d + x % d

pub verified def addWrap32(a: Int32, b: Int32): Int32 = a + b

pub verified def shiftMask64(a: Int, amt: Int): Int = a << amt

pub verified def boolXorPe(a: Bool, b: Bool): Bool =
    (a && !b) || (!a && b)

pub verified def makeOptPe(x: Int): Option Int =
    if (x > 0) Some(x * 2) else None

pub verified def unwrapOptPe(o: Option Int, fallback: Int): Int =
    match o {
        Some(v) -> v + 1,
        None -> fallback,
    }

// IEEE-754 Float isolation: MUST NOT be folded by Layer 4 PE
pub verified def floatSelfEq(x: Float): Bool = x == x
pub verified def floatNeg(x: Float): Float = -x
pub verified def floatAdd(x: Float, y: Float): Float = x + y

// Recursive verified def: MUST NOT be folded by Layer 4 PE
pub verified def recSumPe(n: Int): Int =
    if (n <= 0) 0 else n + recSumPe(n - 1)

// Lexical shadowing test: outer `k = 10` must NOT leak into inner `k = opaqueInt(99)`
def shadowCaller(): Int = {
    let k = 10;
    let a = normDivPe(k, 3);
    let b = {
        let k = opaqueInt(99);
        normDivPe(k, 3)
    };
    let c = normDivPe(k, 3);
    a * 1000 + b * 10 + c
}

def peFoldShowcase(): Int = {
    let v1 = clampRange(-5, 0, 10);
    let v2 = clampRange(42, 0, 10);
    let v3 = normDivPe(100, 7);
    let v4 = condDivPe(100, 7);
    let v5 = i32ToInt(addWrap32(2147483647i32, 1i32));
    let v6 = shiftMask64(1, 65);
    let v7 = if (boolXorPe(true, false)) 1 else 0;
    let opt = makeOptPe(20);
    let v8 = unwrapOptPe(opt, 0);
    let v9 = unwrapOptPe(None, 7);
    v1 + v2 + v3 + v4 + (if (v5 == -2147483648) 1 else 0) + v6 + v7 + v8 + v9
}

def main(): Void = {
    let s1 = peFoldShowcase();
    let s2 = shadowCaller();
    let nanVal = opaqueFloat(0.0) / opaqueFloat(0.0);
    let f1 = floatSelfEq(nanVal);
    let nz = floatNeg(opaqueFloat(0.0));
    let nzBits = floatToBits64(nz);
    let f2 = floatAdd(1.5, 2.5);
    let rRec = recSumPe(5);
    printLn(
        intToStr(s1) + "," + intToStr(s2) + "," + boolToStr(f1)
        + "," + intToStr(nzBits) + "," + boolToStr(f2 == 4.0) + "," + intToStr(rRec)
    )
}
EOF

L4_LL="$TMP_DIR/pco_l4_pe.ll"
L4_CORE="$TMP_DIR/pco_l4_pe.core"
L4_STATS="$TMP_DIR/pco_l4_stats.txt"
SIDRA_PCO_STATS=1 "$SIDRA_BIN" -O2 -e --dump-core "$L4_CORE" -o "$L4_LL" "$TMP_DIR/pco_l4_pe.sdr" 2> "$L4_STATS"

"$PYTHON" - "$L4_LL" "$L4_CORE" "$L4_STATS" << 'PY'
import re, sys

ir = open(sys.argv[1]).read()
core = open(sys.argv[2]).read()
stats = open(sys.argv[3]).read()

m_pe = re.search(r'pe_folded=(\d+)', stats)
assert m_pe and int(m_pe.group(1)) >= 8, f"Expected pe_folded >= 8, got: {stats}"

# In peFoldShowcase, all verified constant calls must be completely folded in Core IR
m_show = re.search(r'\(fun "peFoldShowcase" .*?(?=\n\s*\(fun |\Z)', core, re.S)
assert m_show, "Missing peFoldShowcase in Core IR dump"
show_core = m_show.group(0)
for folded_fn in ["clampRange", "normDivPe", "condDivPe", "addWrap32", "shiftMask64", "boolXorPe", "makeOptPe", "unwrapOptPe"]:
    assert f'(apply-dir "{folded_fn}"' not in show_core, (
        f"Expected {folded_fn} to be folded away in peFoldShowcase Core IR:\n{show_core}"
    )
# Even addWrap32(2147483647i32, 1i32) must fold directly without leftover inlined `$co$` bin add
assert "(bin add" not in show_core or "-2147483648" in show_core, show_core

# Recursive recSumPe must NOT be folded away in Core IR
assert '(apply-dir "recSumPe"' in core, "Expected recursive recSumPe to remain unfolded in Core IR"
# IEEE-754 Float ops (divFloat/eqFloat/negFloat/addFloat) must NOT be folded away by PCO PE
assert "divFloat" in core and "eqFloat" in core and "negFloat" in core and "addFloat" in core, (
    "Expected IEEE-754 float ops to remain unfolded by PCO PE"
)

print(f"PASS [l4_pe_folding_and_isolation]: {stats.strip()}")
PY

L4_O0="$TMP_DIR/l4_o0$EXE_EXT"
L4_O2="$TMP_DIR/l4_o2$EXE_EXT"
L4_CHK="$TMP_DIR/l4_chk$EXE_EXT"
"$SIDRA_BIN" build --no-project --no-cache -O0 --runtime "$SIDRA_RUNTIME" -o "$L4_O0" "$TMP_DIR/pco_l4_pe.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$L4_O2" "$TMP_DIR/pco_l4_pe.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --contracts=check --runtime "$SIDRA_RUNTIME" -o "$L4_CHK" "$TMP_DIR/pco_l4_pe.sdr"
L4_OUT_O0="$(strip_cr "$("$L4_O0")")"
L4_OUT_O2="$(strip_cr "$("$L4_O2")")"
L4_OUT_CHK="$(strip_cr "$("$L4_CHK")")"
if [ "$L4_OUT_O0" != "$L4_OUT_O2" ] || [ "$L4_OUT_O0" != "$L4_OUT_CHK" ]; then
    echo "FAIL [l4_parity]: O0='$L4_OUT_O0' O2='$L4_OUT_O2' CHK='$L4_OUT_CHK'" >&2
    exit 1
fi
# Expected: s1=0+10+16+16+1+2+1+41+7=94, s2=4*1000+33*10+4=4334, f1=false, nzBits=-9223372036854775808, f2==4.0=true, rRec=15
EXPECTED_L4="94,4334,false,-9223372036854775808,true,15"
if [ "$L4_OUT_O2" != "$EXPECTED_L4" ]; then
    echo "FAIL [l4_value]: expected '$EXPECTED_L4', got '$L4_OUT_O2'" >&2
    exit 1
fi
echo "PASS [l4_runtime_parity]: $L4_OUT_O2"

# Layer 4 fail-closed div-by-zero & wMin/-1 must NEVER fold
cat > "$TMP_DIR/l4_div_zero_fail.sdr" << 'EOF'
use std.str.intToStr

pub verified def condDivZero(x: Int, d: Int): Int
    requires d >= 1
= x / d

def main(): Void = {
    let r = condDivZero(100, 0);
    printLn(intToStr(r))
}
EOF
expect_nonzero_stderr "l4_div_zero_erase" "$TMP_DIR/l4_div_zero_fail.sdr" "erase" "by zero"
expect_nonzero_stderr "l4_div_zero_check" "$TMP_DIR/l4_div_zero_fail.sdr" "check" "requires"

cat > "$TMP_DIR/l4_intmin_div_neg1.sdr" << 'EOF'
use std.str.intToStr

pub verified def divPair(x: Int, y: Int): Int = x / y

def main(): Void = {
    let mn: Int = (-9223372036854775807) - 1;
    let r = divPair(mn, -1);
    printLn(intToStr(r))
}
EOF
L4_MIN_O0="$TMP_DIR/l4_min_o0$EXE_EXT"
L4_MIN_O2="$TMP_DIR/l4_min_o2$EXE_EXT"
"$SIDRA_BIN" build --no-project --no-cache -O0 --runtime "$SIDRA_RUNTIME" -o "$L4_MIN_O0" "$TMP_DIR/l4_intmin_div_neg1.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$L4_MIN_O2" "$TMP_DIR/l4_intmin_div_neg1.sdr"
L4_MIN_OUT0="$(strip_cr "$("$L4_MIN_O0")")"
L4_MIN_OUT2="$(strip_cr "$("$L4_MIN_O2")")"
if [ "$L4_MIN_OUT0" != "$L4_MIN_OUT2" ]; then
    echo "FAIL [l4_intmin_div_neg1]: O0='$L4_MIN_OUT0' O2='$L4_MIN_OUT2'" >&2
    exit 1
fi
echo "PASS [l4_fail_closed_div_and_overflow]: $L4_MIN_OUT2"

# ---------------------------------------------------------------------------
# 3. Multi-CGU Incremental Cache Invalidation & SIDRA_JOBS=1 vs SIDRA_JOBS=4
# ---------------------------------------------------------------------------
PROJ_DIR="$TMP_DIR/cgu_proj"
mkdir -p "$PROJ_DIR/src"
cat > "$PROJ_DIR/sidra.toml" << 'EOF'
[package]
name = "pco_l34_cgu"
version = "0.1.0"
entry = "src/main.sdr"
EOF

cat > "$PROJ_DIR/src/helper.sdr" << 'EOF'
pub verified def safeOp(x: Int, y: Int): Int = {
    let d = if (y <= 0) 1 else y;
    let a = if (x < 0) 0 else x;
    a / d + a % d
}
EOF

cat > "$PROJ_DIR/src/main.sdr" << 'EOF'
use helper.safeOp
use std.str.intToStr

def opaque(x: Int): Int = {
    let c = cell x;
    @c
}

def main(): Void = {
    let r1 = safeOp(100, 7);
    let r2 = safeOp(opaque(50), opaque(6));
    printLn(intToStr(r1) + "," + intToStr(r2))
}
EOF

CACHE_DIR="$TMP_DIR/cgu_cache"
BIN_J1="$TMP_DIR/cgu_j1$EXE_EXT"
BIN_J4="$TMP_DIR/cgu_j4$EXE_EXT"
(cd "$PROJ_DIR" && SIDRA_CACHE_DIR="$CACHE_DIR" SIDRA_JOBS=1 "$SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$BIN_J1")
(cd "$PROJ_DIR" && SIDRA_CACHE_DIR="$CACHE_DIR" SIDRA_JOBS=4 "$SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$BIN_J4")
CGU_OUT1="$(strip_cr "$("$BIN_J1")")"
CGU_OUT4="$(strip_cr "$("$BIN_J4")")"
if [ "$CGU_OUT1" != "16,10" ] || [ "$CGU_OUT4" != "16,10" ]; then
    echo "FAIL [cgu_initial]: J1='$CGU_OUT1' J4='$CGU_OUT4'" >&2
    exit 1
fi

# Mutate helper.sdr from total-pure to impure/different result; incremental cache MUST invalidate
cat > "$PROJ_DIR/src/helper.sdr" << 'EOF'
pub verified def safeOp(x: Int, y: Int): Int = {
    let c = cell x;
    c <- @c + y;
    @c
}
EOF
(cd "$PROJ_DIR" && SIDRA_CACHE_DIR="$CACHE_DIR" SIDRA_JOBS=4 "$SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$BIN_J4")
CGU_OUT_MUT="$(strip_cr "$("$BIN_J4")")"
if [ "$CGU_OUT_MUT" != "107,56" ]; then
    echo "FAIL [cgu_invalidation]: expected '107,56', got '$CGU_OUT_MUT'" >&2
    exit 1
fi
echo "PASS [l34_cgu_cache_and_jobs_parity]"

# ---------------------------------------------------------------------------
# 4. Cold Z3 (--no-cache), `--equiv`, & Body-Only Negative Mutants
# ---------------------------------------------------------------------------
if [ "$SIDRA_SKIP_VERIFY" = "1" ]; then
    echo "SKIP [l34_verify]: SIDRA_SKIP_VERIFY=1"
    exit 0
fi

"$SIDRA_BIN" verify --no-cache --json "$REPO_ROOT/src/core/pco/kernel.sdr" > "$TMP_DIR/kernel_verify.json"
"$SIDRA_BIN" verify --no-cache --json --src-root "$REPO_ROOT/src" "$REPO_ROOT/verify/pco_soundness_theorems.sdr" > "$TMP_DIR/theorems_verify.json"
"$SIDRA_BIN" verify --no-cache --json --src-root "$REPO_ROOT/src" \
    --equiv peEvalDivSafeImpl=peEvalDivSafeSpec \
    --equiv peEvalRemSafeImpl=peEvalRemSafeSpec \
    --equiv peEvalShiftMaskImpl=peEvalShiftMaskSpec \
    --equiv clampRangeFast0_100=clampRangeSpec0_100 \
    --equiv safeDivPairConstFoldFast=safeDivPairConstFoldSpec \
    --equiv optScoreConstFast=optScoreConstSpec \
    "$REPO_ROOT/verify/pco_l34_equiv.sdr" > "$TMP_DIR/equiv_verify.json"

"$PYTHON" - "$TMP_DIR/kernel_verify.json" "$TMP_DIR/theorems_verify.json" "$TMP_DIR/equiv_verify.json" << 'PY'
import json, sys

kj = json.load(open(sys.argv[1]))
assert kj["ok"] is True and kj["failed"] == 0 and kj["unknown"] == 0 and kj["proved"] >= 33, kj

tj = json.load(open(sys.argv[2]))
assert tj["ok"] is True and tj["failed"] == 0 and tj["unknown"] == 0 and tj["proved"] >= 22, tj

ej = json.load(open(sys.argv[3]))
assert ej["ok"] is True and ej["failed"] == 0 and ej["unknown"] == 0 and ej["proved"] >= 6, ej

print(f"PASS [l34_cold_z3_and_equiv]: kernel={kj['proved']}, theorems={tj['proved']}, equiv={ej['proved']}")
PY

# Body-only negative mutants for EVERY new Layer 3-4 kernel (keep requires/ensures unchanged!)
"$PYTHON" - "$SIDRA_BIN" "$REPO_ROOT/src/core/pco/kernel.sdr" "$TMP_DIR" << 'PY'
import json, pathlib, re, subprocess, sys

sidra = sys.argv[1]
src_path = pathlib.Path(sys.argv[2])
tmp_dir = pathlib.Path(sys.argv[3])
orig = src_path.read_text()

# Extract each function's body block (from its `= ` body separator to the next top-level decl)
# so mutations are scoped strictly to the target function body and tolerate formatting indentation.
def mutate_fn_body(src: str, fn_name: str, pattern: str, replacement: str) -> str:
    m_fn = re.search(rf'^pub verified def {re.escape(fn_name)}\b', src, re.M)
    assert m_fn, f"Function {fn_name} not found in {src_path}"
    start = m_fn.start()
    m_next = re.search(r'^\s*(?:pub (?:verified )?def |pub data |// ====)', src[m_fn.end():], re.M)
    end = m_fn.end() + m_next.start() if m_next else len(src)
    fn_text = src[start:end]
    # Find the body `=` (last top-level `=` at line start or `) =\n` after `ensures`)
    m_body = re.search(r'\n=\s|\n\s+=\s', fn_text)
    assert m_body, f"Body separator not found in {fn_name}:\n{fn_text}"
    body_start = start + m_body.start()
    body_text = src[body_start:end]
    new_body, count = re.subn(pattern, replacement, body_text, count=1, flags=re.M)
    assert count == 1, f"Body pattern not matched in {fn_name}: {pattern!r}\n--- body ---\n{body_text}"
    return src[:body_start] + new_body + src[end:]

mutants = [
    (
        "pcoTotalPureDecision",
        r'allReachableChecked;',
        'true;',
    ),
    (
        "pcoCorePurityUpgrade",
        r'basePurityRank == 1 && vrsSound',
        'basePurityRank >= 1 && vrsSound',
    ),
    (
        "pcoDceAllowsElim",
        r'isTotalPure && \(!isUsed \|\| isVoidDiscard\)',
        '(!isUsed || isVoidDiscard)',
    ),
    (
        "pcoLlvmBodyAttrPlan",
        r'vrsSound && !hasActiveCheckContracts && fnCanHaveAttrs;',
        'vrsSound && fnCanHaveAttrs;',
    ),
    (
        "pcoLlvmCallSiteAttrPlan",
        r'\(condPostRcRank == 0 \|\| condPostRcRank == 1\)',
        '(condPostRcRank >= 0 && condPostRcRank <= 4)',
    ),
    (
        "pcoPeTypeAllowed",
        r'PtkFloat64 -> false,',
        'PtkFloat64 -> true,',
    ),
    (
        "pcoPeDivRemSafe",
        r'rhs != 0 && !\(lhs == wMin && rhs == -1\)',
        'rhs != 0',
    ),
    (
        "pcoPeShiftAmount",
        r'if \(is32\) rawAmt & 31 else rawAmt & 63',
        'if (is32) rawAmt & 63 else rawAmt & 63',
    ),
    (
        "pcoPeCallBudgetOk",
        r'!hasActiveCheckContracts\s+&& \(vrsTotalPure',
        '(vrsTotalPure',
    ),
    (
        "pcoPeStepTransition",
        r'\(true, stepsLeft - 1\)',
        '(true, stepsLeft)',
    ),
    (
        "pcoPeOutNodeBudget",
        r'needed >= 1 && needed <= outNodesLeft',
        'needed >= 0 && needed <= outNodesLeft',
    ),
    (
        "pcoPeSpecializationAllowed",
        r'argsConstAllowed && retTypeAllowed',
        'argsConstAllowed',
    ),
    (
        "pcoPeEvalInt64DivRem",
        r'if \(pcoPeDivRemSafe\(false, a, b\)\)',
        'if (b != 0)',
    ),
    (
        "pcoPeEvalInt64Shift",
        r'PskUshr -> a >>> cnt,',
        'PskUshr -> a >> cnt,',
    ),
]

for fn_name, pattern, repl in mutants:
    mutated = mutate_fn_body(orig, fn_name, pattern, repl)
    mfile = tmp_dir / f"mut_{fn_name}.sdr"
    mfile.write_text(mutated)
    r = subprocess.run(
        [sidra, "verify", "--no-cache", "--json", "--fn", fn_name, str(mfile)],
        capture_output=True, text=True,
    )
    assert r.returncode != 0, f"Mutant for {fn_name} unexpectedly passed!\n{r.stdout}\n{r.stderr}"
    res = json.loads(r.stdout)
    assert res["failed"] >= 1, f"Mutant for {fn_name} did not report failed>=1: {res}"

print(f"PASS [l34_negative_mutants]: all {len(mutants)}/{len(mutants)} body-only mutants refuted by cold Z3")
PY

echo "ALL PCO LAYER 3-4 SOUNDNESS & OPTIMIZATION CHECKS PASSED"

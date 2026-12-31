#!/bin/sh
# End-to-end soundness, IR optimization, backend parity, incremental CGU cache,
# and cold Z3 negative-mutant regression suite for Proof-Carrying Optimization (PCO) Layer 1-2:
#   1. Layer 1-2 positive IR checks (!range, @llvm.assume, udiv/urem, zero arr.oob_trap,
#      zero unreachable Option::None panic branch, Layer 2 $pco_fast routing in --contracts=check)
#      and fail-closed negative controls (unproved ensures, assume-guarded, extern-backed,
#      unproven precondition call sites) with erase/check/eval/native parity.
#   2. Formal parameter shadowing via unique SSA FactId attribution (let/match/rebind)
#      under both --contracts=erase and --contracts=check.
#   3. Strict FQN + builtin-stdlib origin whitelist (user-defined isSome/vecLen vs std.option.isSome).
#   4. IEEE-754 Float/Float32 NaN and signed-zero isolation (no reflexivity/trichotomy rewrites).
#   5. Cell / mutable container side-effect & left-to-right evaluation-order probes
#      (args, erase, branch, letwrite, guard, guard+literal, short-circuit, loops, Vec alias).
#   6. Layer 2 $pco_fast preservation of ensures, nested patterns, decreases, assert, and eligibility gates.
#   7. Multi-CGU incremental cache invalidation & SIDRA_JOBS=1 vs SIDRA_JOBS=4 consistency.
#   8. Compound arithmetic / if / match merge call-outcome isolation, short-circuit RHS panic
#      reachability, null-pointer-niche ADT tag-check preservation, and user `let __sdr_res`
#      / shadowed contract-marker isolation (R1 + R2 + CI regressions).
#   9. Cold Z3 (--no-cache) proofs + body-only negative mutants for all core.pco.kernel
#      verified defs, universal bitvector theorems, and 3-induction arg-eval protocol.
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

CC="${CC:-clang}"
UNAME_S="$(uname -s)"
UNAME_M="$(uname -m)"
HOST_CC_TARGET=""
HOST_CC_LIBS=""
HOST_CC_PTHREAD="-pthread"
EXE_EXT=""
if [ "${OS:-}" = "Windows_NT" ] || case "$UNAME_S" in MINGW*|MSYS*|CYGWIN*) true ;; *) false ;; esac; then
    HOST_CC_LIBS="-lws2_32 -lbcrypt -Wl,/STACK:16777216"
    HOST_CC_PTHREAD=""
    EXE_EXT=".exe"
elif [ "$UNAME_S" = "Darwin" ]; then
    export MACOSX_DEPLOYMENT_TARGET=14.0
    case "$UNAME_M" in
        arm64|aarch64) HOST_CC_TARGET="-target arm64-apple-macosx14.0" ;;
        x86_64|amd64)  HOST_CC_TARGET="-target x86_64-apple-macosx14.0" ;;
    esac
else
    HOST_CC_LIBS="-lm"
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_pco_l12.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

strip_cr() {
    printf '%s' "$1" | tr -d '\r'
}

expect_contract_fail() {
    name="$1"
    src="$2"
    want_substr="$3"
    bin="$TMP_DIR/${name}_check$EXE_EXT"
    "$SIDRA_BIN" build --no-project --no-cache -O2 --contracts=check --runtime "$SIDRA_RUNTIME" -o "$bin" "$src"
    set +e
    out="$("$bin" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [$name]: expected non-zero contract check exit under --contracts=check, got rc=0 out='$out'" >&2
        exit 1
    fi
    if ! printf '%s' "$out" | grep -q "$want_substr"; then
        echo "FAIL [$name]: expected '$want_substr' in stderr, got rc=$rc out='$out'" >&2
        exit 1
    fi
}

# ---------------------------------------------------------------------------
# 1. Layer 1-2 End-to-End IR & Multi-Mode/Backend Parity
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/pco_e2e.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr

extern "labs" def extAbs(x: Int): Int

def opaqueInt(x: Int): Int = {
    let acc = cell x;
    for (i = 0) {
        if (i < 1) { acc <- @acc + 0; continue(i + 1) }
    };
    @acc
}

pub verified def clampNonNeg(x: Int): Int
    ensures r -> r >= 0
= {
    let a = if (x < 0) 0 else x;
    let b = if (a > 1000000) 1000000 else a;
    let c = if (b < 0) 0 else b;
    let d = if (c > 500000) 500000 else c;
    if (d < 0) 0 else d
}

pub verified def clampIdx(x: Int, n: Int): Int
    requires n > 0
    ensures r -> r >= 0 && r < n
= {
    let a = if (x < 0) 0 else x;
    let b = if (a >= n) n - 1 else a;
    let c = if (b < 0) 0 else b;
    if (c >= n) n - 1 else c
}

pub verified def clampPosSafe(x: Int): Int
    requires x >= 0 && x <= 1000000
    ensures r -> r >= 1
= {
    let a = if (x < 0) 0 else x;
    let b = if (a > 1000000) 1000000 else a;
    let c = if (b < 0) 0 else b;
    let d = if (c > 1000000) 1000000 else c;
    d + 1
}

pub verified def alwaysSome(x: Int): Option Int
    ensures r -> match r { Some(_) -> true, None -> false }
= {
    let a = if (x < 0) 0 else x;
    let b = if (a > 1000000) 1000000 else a;
    let c = if (b < 0) 0 else b;
    let d = if (c > 500000) 500000 else c;
    Some(d + 1)
}

pub verified def unprovedEnsures(x: Int): Int
    ensures r -> r >= 0
= {
    let a = if (x == 999999) x else x;
    let b = if (a == 888888) a else a;
    let c = if (b == 777777) b else b;
    let d = if (c == 666666) c else c;
    d
}

pub verified def assumeGuarded(x: Int): Int
    ensures r -> r >= 0
= {
    assume(x >= 0);
    let a = if (x < 0) 0 else x;
    let b = if (a > 1000000) 1000000 else a;
    let c = if (b < 0) 0 else b;
    let d = if (c > 500000) 500000 else c;
    d
}

pub verified def externBacked(x: Int): Int
    ensures r -> r >= 0
= {
    let a = extAbs(x);
    let b = if (a < 0) 0 else a;
    let c = if (b > 1000000) 1000000 else b;
    let d = if (c < 0) 0 else c;
    d
}

def main(): Void = {
    let arr = arrayNewZeroed(4);
    arraySet(arr, 0, 10);
    arraySet(arr, 1, 20);
    arraySet(arr, 2, 30);
    arraySet(arr, 3, 40);

    let a = opaqueInt(17);
    let b = opaqueInt(4);
    let x = clampNonNeg(a);
    let b0 = clampIdx(b, 100);
    let y = clampPosSafe(b0);
    let q = x / y + x % y;

    let n = arrayLen(arr);
    let elem = if (n > 0) {
        let idx = clampIdx(opaqueInt(2), n);
        arrayGet(arr, idx)
    } else 0;

    let ov = match alwaysSome(opaqueInt(5)) {
        Some(v) -> v,
        None -> panic("unreachable_none_marker"),
    };

    let ux = unprovedEnsures(opaqueInt(10));
    let uy = unprovedEnsures(opaqueInt(3));
    let uq = if (uy > 0) ux / uy else 0;

    let ax = assumeGuarded(opaqueInt(10));
    let ay = assumeGuarded(opaqueInt(3));
    let aq = if (ay > 0) ax / ay else 0;

    let ex = externBacked(opaqueInt(-10));
    let ey = externBacked(opaqueInt(3));
    let eq = if (ey > 0) ex / ey else 0;

    let unp = clampPosSafe(opaqueInt(7));
    let unpDiv = x / unp;

    printLn(intToStr(q + elem + ov + uq + aq + eq + unp + unpDiv))
}
EOF

"$SIDRA_BIN" build --no-project --no-cache -O2 --emit-llvm -o "$TMP_DIR/pco_erase.ll" "$TMP_DIR/pco_e2e.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --contracts=check --emit-llvm -o "$TMP_DIR/pco_check.ll" "$TMP_DIR/pco_e2e.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/pco_erase$EXE_EXT" "$TMP_DIR/pco_e2e.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/pco_check$EXE_EXT" "$TMP_DIR/pco_e2e.sdr"

ERASE_OUT="$(strip_cr "$("$TMP_DIR/pco_erase$EXE_EXT")")"
CHECK_OUT="$(strip_cr "$("$TMP_DIR/pco_check$EXE_EXT")")"
if [ "$ERASE_OUT" != "60" ] || [ "$CHECK_OUT" != "60" ]; then
    echo "FAIL [pco_e2e_parity]: erase='$ERASE_OUT' check='$CHECK_OUT' expected='60'" >&2
    exit 1
fi

if [ "$UNAME_S" = "Darwin" ] && [ "$UNAME_M" = "arm64" ]; then
    "$SIDRA_BIN" build --no-project --no-cache -O2 --backend=native --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/pco_native$EXE_EXT" "$TMP_DIR/pco_e2e.sdr"
    "$SIDRA_BIN" build --no-project --no-cache -O2 --contracts=check --backend=native --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/pco_native_chk$EXE_EXT" "$TMP_DIR/pco_e2e.sdr"
    NAT_OUT="$(strip_cr "$("$TMP_DIR/pco_native$EXE_EXT")")"
    NAT_CHK_OUT="$(strip_cr "$("$TMP_DIR/pco_native_chk$EXE_EXT")")"
    if [ "$NAT_OUT" != "60" ] || [ "$NAT_CHK_OUT" != "60" ]; then
        echo "FAIL [pco_e2e_native_parity]: native='$NAT_OUT' native_check='$NAT_CHK_OUT' expected='60'" >&2
        exit 1
    fi
fi

"$PYTHON" - "$TMP_DIR/pco_erase.ll" "$TMP_DIR/pco_check.ll" << 'PY'
import re, sys, pathlib

erase_ir = pathlib.Path(sys.argv[1]).read_text()
check_ir = pathlib.Path(sys.argv[2]).read_text()

def get_fn(ir, pat):
    m = re.search(r"^define [^\n]*" + pat + r"[^\n]*\n(.*?^\})", ir, re.M | re.S)
    assert m, f"Missing function matching {pat}"
    return m.group(0)

for mode, ir in [("erase", erase_ir), ("check", check_ir)]:
    main_fn = get_fn(ir, r"@__sidra_main\(\)")
    assert re.search(r"call fastcc i64 @__sdr_fn_clampNonNeg\([^\n]+, !range !", main_fn), f"[{mode}] missing !range on clampNonNeg"
    assert "call void @llvm.assume(" in main_fn, f"[{mode}] missing @llvm.assume from relational summary"
    assert "udiv i64 " in main_fn, f"[{mode}] expected sdiv -> udiv lowering"
    assert "urem i64 " in main_fn, f"[{mode}] expected srem -> urem lowering"
    assert "arr.oob_trap" not in main_fn, f"[{mode}] expected arr.oob_trap eliminated by cross-function clampIdx"
    assert "unreachable_none_marker" not in ir, f"[{mode}] expected Option::None panic branch pruned"
    for bad in ["unprovedEnsures", "assumeGuarded", "externBacked"]:
        assert not re.search(r"call [^\n]*@__sdr_fn_" + bad + r"\([^\n]+!range", main_fn), f"[{mode}] unexpected !range on {bad}"
    # Unproven clampPosSafe(opaqueInt(7)) must never receive !range;
    # in erase mode there are 2 direct calls (proven b0 gets !range, unproven gets none);
    # in check mode the proven call routes to $pco_fast leaving 1 checked call without !range.
    unp_calls = re.findall(r"call fastcc i64 @__sdr_fn_clampPosSafe\([^\n]+", main_fn)
    if mode == "erase":
        assert len(unp_calls) == 2, f"[{mode}] expected 2 direct calls to clampPosSafe, got {unp_calls}"
        assert "!range !" in unp_calls[0], f"[{mode}] proven clampPosSafe(b0) missing !range: {unp_calls[0]}"
        assert "!range" not in unp_calls[1], f"[{mode}] unproven clampPosSafe call received !range: {unp_calls[1]}"
    else:
        assert len(unp_calls) == 1, f"[{mode}] expected 1 direct call to checked clampPosSafe, got {unp_calls}"
        assert "!range" not in unp_calls[0], f"[{mode}] unproven clampPosSafe call received !range: {unp_calls[0]}"

# Layer 2 check-mode assertions: proven calls route to $pco_fast, unproven stays on checked entry
check_main = get_fn(check_ir, r"@__sidra_main\(\)")
assert 'clampIdx$pco_fast' in check_main, "check mode missing clampIdx$pco_fast routing"
assert 'clampPosSafe$pco_fast' in check_main, "check mode missing clampPosSafe$pco_fast routing"
assert '@__sdr_fn_clampPosSafe(' in check_main, "check mode missing checked clampPosSafe call for unproven site"
# Erase mode must never generate $pco_fast clones
assert "$pco_fast" not in erase_ir, "erase mode should not emit $pco_fast functions"
print("PCO_L12_E2E_IR_OK")
PY

# ---------------------------------------------------------------------------
# 2. Formal Parameter Shadowing (let / match / rebind) in erase & check
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/shadow_rebind.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr

pub verified def shadowLet(x: Int): Int
    ensures r -> r < 0
= {
    let a = if (x < 0) 1 else 2;
    let b = if (a < 2) 3 else 4;
    let c = if (b < 4) 5 else 6;
    let d = if (c < 6) 7 else 8;
    let x = 0 - d;
    x
}

pub verified def shadowMatch(x: Int, o: Option Int): Int =
    match o {
        Some(x) -> 0 - x,
        None -> x,
    }

pub verified def shadowInc(x: Int): Int
    requires x >= 0 && x <= 100
= {
    let x = x + 1;
    x
}

def main(): Void = {
    let r1 = shadowLet(2);
    let r2 = shadowMatch(10, Some(3));
    let r3 = shadowInc(5);
    printLn(intToStr(r1) + ":" + intToStr(r2) + ":" + intToStr(r3))
}
EOF

"$SIDRA_BIN" build --no-project --no-cache -O2 --emit-llvm -o "$TMP_DIR/shadow_erase.ll" "$TMP_DIR/shadow_rebind.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/shadow_erase$EXE_EXT" "$TMP_DIR/shadow_rebind.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/shadow_check$EXE_EXT" "$TMP_DIR/shadow_rebind.sdr"
SH_E="$(strip_cr "$("$TMP_DIR/shadow_erase$EXE_EXT")")"
SH_C="$(strip_cr "$("$TMP_DIR/shadow_check$EXE_EXT")")"
SH_I="$(strip_cr "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/shadow_rebind.sdr")")"
if [ "$SH_E" != "-8:-3:6" ] || [ "$SH_C" != "-8:-3:6" ] || [ "$SH_I" != "-8:-3:6" ]; then
    echo "FAIL [shadow_rebind]: erase='$SH_E' check='$SH_C' eval='$SH_I' expected='-8:-3:6'" >&2
    exit 1
fi
if [ "$UNAME_S" = "Darwin" ] && [ "$UNAME_M" = "arm64" ]; then
    "$SIDRA_BIN" build --no-project --no-cache -O2 --backend=native --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/shadow_native$EXE_EXT" "$TMP_DIR/shadow_rebind.sdr"
    SH_N="$(strip_cr "$("$TMP_DIR/shadow_native$EXE_EXT")")"
    if [ "$SH_N" != "-8:-3:6" ]; then
        echo "FAIL [shadow_rebind_native]: got='$SH_N' expected='-8:-3:6'" >&2
        exit 1
    fi
fi
"$PYTHON" - "$TMP_DIR/shadow_erase.ll" << 'PY'
import re, sys, pathlib
ir = pathlib.Path(sys.argv[1]).read_text()
m = re.search(r"^define [^\n]*@__sidra_main\(\)[^\n]*\n(.*?^\})", ir, re.M | re.S)
assert m, "missing __sidra_main"
body = m.group(0)
assert "call void @llvm.assume(" not in body, f"shadowLet/shadowMatch/shadowInc emitted spurious @llvm.assume:\n{body}"
print("SHADOW_REBIND_IR_OK")
PY

# ---------------------------------------------------------------------------
# 3. Strict FQN Whitelist vs User-Defined Same-Name Functions
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/shadow_issome_fail.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.option.isSome as stdIsSome
use std.str.intToStr

def isSome(o: Option Int): Bool = true

pub verified def needSome(o: Option Int): Int
    requires stdIsSome(o)
= match o {
    Some(v) -> v,
    None -> 0,
}

def main(): Void = {
    let o: Option Int = None;
    if (isSome(o)) {
        printLn(intToStr(needSome(o)))
    }
}
EOF
expect_contract_fail "shadow_issome_fail" "$TMP_DIR/shadow_issome_fail.sdr" "requires violated"

cat > "$TMP_DIR/genuine_issome_fast.sdr" << 'EOF'
use std.option.{Option, Some, None, isSome}
use std.str.intToStr

def opaqueOpt(flag: Int): Option Int = {
    let c = cell flag;
    for (i = 0) { if (i < 1) { c <- @c + 0; continue(i + 1) } };
    if (@c > 0) Some(@c) else None
}

pub verified def needSome(o: Option Int): Int
    requires isSome(o)
= match o {
    Some(v) -> v + 1,
    None -> 0,
}

def main(): Void = {
    let o = opaqueOpt(41);
    if (isSome(o)) {
        printLn(intToStr(needSome(o)))
    }
}
EOF
"$SIDRA_BIN" build --no-project --no-cache -O2 --contracts=check --emit-llvm -o "$TMP_DIR/genuine_issome.ll" "$TMP_DIR/genuine_issome_fast.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/genuine_issome$EXE_EXT" "$TMP_DIR/genuine_issome_fast.sdr"
GI_OUT="$(strip_cr "$("$TMP_DIR/genuine_issome$EXE_EXT")")"
if [ "$GI_OUT" != "42" ]; then
    echo "FAIL [genuine_issome]: got='$GI_OUT' expected='42'" >&2
    exit 1
fi
if ! grep -q 'needSome\$pco_fast' "$TMP_DIR/genuine_issome.ll"; then
    echo "FAIL [genuine_issome]: expected needSome\$pco_fast routing for genuine std.option.isSome" >&2
    exit 1
fi

cat > "$TMP_DIR/shadow_veclen_fail.sdr" << 'EOF'
use std.vec.{Vec, vecNew}
use std.vec.vecLen as stdVecLen
use std.str.intToStr

def vecLen(v: Vec Int): Int = 99

pub verified def needNonEmpty(v: Vec Int): Int
    requires stdVecLen(v) > 0
= 1

def main(): Void = {
    let v: Vec Int = vecNew();
    if (vecLen(v) > 0) {
        printLn(intToStr(needNonEmpty(v)))
    }
}
EOF
expect_contract_fail "shadow_veclen_fail" "$TMP_DIR/shadow_veclen_fail.sdr" "requires violated"

# ---------------------------------------------------------------------------
# 4. IEEE-754 Float / Float32 NaN and Signed-Zero Isolation
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/float_nan_refl.sdr" << 'EOF'
use std.str.intToStr

pub verified def requireEqSelf(x: Float): Int
    requires x == x
= 1

def opaqueZero(): Float = {
    let c = cell 0.0;
    for (i = 0) { if (i < 1) { c <- @c + 0.0; continue(i + 1) } };
    @c
}

def main(): Void = {
    let nan = opaqueZero() / opaqueZero();
    printLn(intToStr(requireEqSelf(nan)))
}
EOF
expect_contract_fail "float_nan_refl" "$TMP_DIR/float_nan_refl.sdr" "requires violated"

cat > "$TMP_DIR/float_nan_trichotomy.sdr" << 'EOF'
use std.str.intToStr

pub verified def requireNonNegF(x: Float): Int
    requires x >= 0.0
= 1

def opaqueZero(): Float = {
    let c = cell 0.0;
    for (i = 0) { if (i < 1) { c <- @c + 0.0; continue(i + 1) } };
    @c
}

def main(): Void = {
    let nan = opaqueZero() / opaqueZero();
    if (!(nan < 0.0)) {
        printLn(intToStr(requireNonNegF(nan)))
    }
}
EOF
expect_contract_fail "float_nan_trichotomy" "$TMP_DIR/float_nan_trichotomy.sdr" "requires violated"

cat > "$TMP_DIR/float_signed_zero.sdr" << 'EOF'
use std.str.intToStr

def opaqueNegZero(): Float = {
    let c = cell 0.0;
    for (i = 0) { if (i < 1) { c <- @c + 0.0; continue(i + 1) } };
    (-1.0) * @c
}

pub verified def checkZeroSign(x: Float): Int =
    if (x == 0.0) {
        if ((1.0 / x) < 0.0) -1 else 1
    } else 0

def main(): Void = {
    let nz = opaqueNegZero();
    printLn(intToStr(checkZeroSign(nz)))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/fsz_e$EXE_EXT" "$TMP_DIR/float_signed_zero.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/fsz_c$EXE_EXT" "$TMP_DIR/float_signed_zero.sdr"
FSZ_E="$(strip_cr "$("$TMP_DIR/fsz_e$EXE_EXT")")"
FSZ_C="$(strip_cr "$("$TMP_DIR/fsz_c$EXE_EXT")")"
if [ "$FSZ_E" != "-1" ] || [ "$FSZ_C" != "-1" ]; then
    echo "FAIL [float_signed_zero]: erase='$FSZ_E' check='$FSZ_C' expected='-1'" >&2
    exit 1
fi

# ---------------------------------------------------------------------------
# 5. Cell / Mutable Container Side Effects & Evaluation-Order Probes
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/probe_args.sdr" << 'EOF'
use std.str.intToStr
pub verified def accept(x: Int, y: Int): Int
    requires x >= 0
    ensures r -> r == x
= x
def main(): Void = {
    let c = cell (-7);
    printLn(intToStr(accept(@c, { c <- 4; 0 })))
}
EOF
expect_contract_fail "probe_args" "$TMP_DIR/probe_args.sdr" "requires violated"

cat > "$TMP_DIR/probe_erase.sdr" << 'EOF'
use std.str.intToStr
pub verified def lower(x: Int, y: Int): Int
    requires x >= 0
    ensures r -> r >= 0
= {
    let a = if (x >= 5) 5 else x;
    let b = if (a >= 4) 4 else a;
    let d = if (b >= 3) 3 else b;
    let e = if (d >= 2) 2 else d;
    if (e >= 1) 1 else e
}
def main(): Void = {
    let c = cell (-7);
    let v = lower(@c, { c <- 4; 0 });
    printLn(intToStr(v) + ":" + intToStr(v / 2))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/probe_erase$EXE_EXT" "$TMP_DIR/probe_erase.sdr"
PE_OUT="$(strip_cr "$("$TMP_DIR/probe_erase$EXE_EXT")")"
if [ "$PE_OUT" != "-7:-3" ]; then
    echo "FAIL [probe_erase]: got='$PE_OUT' expected='-7:-3'" >&2
    exit 1
fi

cat > "$TMP_DIR/probe_branch.sdr" << 'EOF'
use std.str.intToStr
pub verified def accept(x: Int, y: Int): Int
    requires x >= 0
    ensures r -> r == x
= x
def main(): Void = {
    let c = cell 4;
    if (@c > 0) { c <- -7 };
    printLn(intToStr(accept(@c, 0)))
}
EOF
expect_contract_fail "probe_branch" "$TMP_DIR/probe_branch.sdr" "requires violated"

cat > "$TMP_DIR/probe_letwrite.sdr" << 'EOF'
use std.str.intToStr
pub verified def accept(x: Int, y: Int): Int
    requires x >= 0
    ensures r -> r == x
= x
def main(): Void = {
    let c = cell 4;
    { let k = @c; c <- 0 - k };
    printLn(intToStr(accept(@c, 0)))
}
EOF
expect_contract_fail "probe_letwrite" "$TMP_DIR/probe_letwrite.sdr" "requires violated"

cat > "$TMP_DIR/probe_guard.sdr" << 'EOF'
use std.str.intToStr
pub verified def accept(x: Int, y: Int): Int
    requires x >= 0
    ensures r -> r == x
= x
def main(): Void = {
    let c = cell 4;
    match 1 {
        a if ({ c <- -7; false }) -> (),
        _ -> printLn(intToStr(accept(@c, 0))),
    }
}
EOF
expect_contract_fail "probe_guard" "$TMP_DIR/probe_guard.sdr" "requires violated"

cat > "$TMP_DIR/probe_guard_lit.sdr" << 'EOF'
use std.str.intToStr
pub verified def accept(x: Int, y: Int): Int
    requires x >= 0
    ensures r -> r == x
= x
def main(): Void = {
    let c = cell 4;
    match @c {
        a if ({ c <- -7; false }) -> (),
        4 -> printLn(intToStr(accept(@c, 0))),
        _ -> (),
    }
}
EOF
expect_contract_fail "probe_guard_lit" "$TMP_DIR/probe_guard_lit.sdr" "requires violated"

cat > "$TMP_DIR/probe_short.sdr" << 'EOF'
use std.str.intToStr
pub verified def accept(x: Int, y: Int): Int
    requires x >= 0
    ensures r -> r == x
= x
def main(): Void = {
    let c = cell (-7);
    let _b = @c >= 0 && { c <- 4; true };
    printLn(intToStr(accept(@c, 0)))
}
EOF
expect_contract_fail "probe_short" "$TMP_DIR/probe_short.sdr" "requires violated"

cat > "$TMP_DIR/probe_loops.sdr" << 'EOF'
use std.str.intToStr
pub verified def accept(x: Int): Int
    requires x >= 0
    ensures r -> r == x
= x
def main(): Void = {
    let c = cell 5;
    for (i = 0) {
        if (i < 2) {
            printLn(intToStr(accept(@c)));
            c <- -7;
            continue(i + 1)
        }
    }
}
EOF
expect_contract_fail "probe_loops" "$TMP_DIR/probe_loops.sdr" "requires violated"

cat > "$TMP_DIR/probe_alias.sdr" << 'EOF'
use std.vec.{Vec, vecNew, vecLen, vecClear, vecPush}
use std.str.intToStr
pub verified def need(v: Vec Int): Int
    requires vecLen(v) > 0
= 1
def main(): Void = {
    let v: Vec Int = vecNew();
    vecPush(v, 7);
    let u = v;
    if (vecLen(v) > 0) {
        vecClear(u);
        printLn(intToStr(need(v)))
    }
}
EOF
expect_contract_fail "probe_alias" "$TMP_DIR/probe_alias.sdr" "requires violated"

cat > "$TMP_DIR/probe_alias_arg.sdr" << 'EOF'
use std.vec.{Vec, vecNew, vecLen, vecClear, vecPush}
use std.str.intToStr
pub verified def need2(v: Vec Int, k: Int): Int
    requires vecLen(v) > 0
= k
def main(): Void = {
    let v: Vec Int = vecNew();
    vecPush(v, 7);
    let u = v;
    if (vecLen(v) > 0) {
        printLn(intToStr(need2(v, { vecClear(u); 1 })))
    }
}
EOF
expect_contract_fail "probe_alias_arg" "$TMP_DIR/probe_alias_arg.sdr" "requires violated"

# ---------------------------------------------------------------------------
# 6. Layer 2 $pco_fast Preservation of ensures / nested / decreases / assert / eligibility gates
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/probe_nested_ensures.sdr" << 'EOF'
use std.option.{Option, Some, None}
pub verified def wrap(x: Int): Option Int
    requires x >= 0
    ensures r -> match r { Some(0) -> true, _ -> false }
= Some(x)
def main(): Void = { let _ = wrap(4); printLn("returned") }
EOF
expect_contract_fail "probe_nested_ensures" "$TMP_DIR/probe_nested_ensures.sdr" "ensures violated"

cat > "$TMP_DIR/probe_decreases.sdr" << 'EOF'
use std.str.intToStr
pub verified def accept(x: Int, y: Int): Int
    requires x >= 0
    decreases x - 10
    ensures r -> r == x
= x
def main(): Void = printLn(intToStr(accept(4, 0)))
EOF
expect_contract_fail "probe_decreases" "$TMP_DIR/probe_decreases.sdr" "decreases"

cat > "$TMP_DIR/probe_assert.sdr" << 'EOF'
use std.str.intToStr
pub verified def accept(x: Int, y: Int): Int
    requires x >= 0
    ensures r -> r == x
= { assert(x != 4); x }
def main(): Void = printLn(intToStr(accept(4, 0)))
EOF
expect_contract_fail "probe_assert" "$TMP_DIR/probe_assert.sdr" "assert violated"

cat > "$TMP_DIR/probe_public.sdr" << 'EOF'
use std.str.intToStr
pub verified def accept(x: Int, y: Int): Int
    requires x >= 0
    ensures r -> r == x
= x
def main(): Void = printLn(intToStr(accept(-7, 0)))
EOF
expect_contract_fail "probe_public" "$TMP_DIR/probe_public.sdr" "requires violated"

cat > "$TMP_DIR/probe_ineligible.sdr" << 'EOF'
use std.str.intToStr
def plain(x: Int): Int = if (x < 0) 0 else x
pub verified def assumeFn(x: Int): Int
    requires x >= 0
= { assume(x != 77); x }
pub verified def wrapper(x: Int): Int
    requires x >= 0
= plain(x)
pub verified def indirect(x: Int, f: Int -> Int): Int
    requires x >= 0
= f(x)
pub verified def rec(x: Int): Int
    requires x >= 0
= if (x == 0) 0 else rec(x - 1)
pub verified def even(x: Int): Int
    requires x >= 0
= if (x == 0) 1 else odd(x - 1)
pub verified def odd(x: Int): Int
    requires x >= 0
= if (x == 0) 0 else even(x - 1)
def main(): Void = printLn(intToStr(assumeFn(4) + wrapper(4) + indirect(4, plain) + rec(4) + even(4)))
EOF
"$SIDRA_BIN" build --no-project --no-cache -O2 --contracts=check --emit-llvm -o "$TMP_DIR/ineligible.ll" "$TMP_DIR/probe_ineligible.sdr"
if grep -q '\$pco_fast' "$TMP_DIR/ineligible.ll"; then
    echo "FAIL [probe_ineligible]: ineligible/cyclic/wrapper/indirect functions must never emit \$pco_fast" >&2
    exit 1
fi

# ---------------------------------------------------------------------------
# 7. Multi-CGU Incremental Cache Invalidation + SIDRA_JOBS=1 vs SIDRA_JOBS=4
# ---------------------------------------------------------------------------
CGU_PROJ="$TMP_DIR/cgu_proj"
mkdir -p "$CGU_PROJ/src" "$TMP_DIR/cgu_cache"
cat > "$CGU_PROJ/sidra.toml" << 'EOF'
[package]
name = "pco_cgu_test"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$CGU_PROJ/src/main.sdr" << 'EOF'
use caller.sign
use std.str.intToStr
def main(): Void = printLn(intToStr(sign(3)))
EOF
cat > "$CGU_PROJ/src/caller.sdr" << 'EOF'
use supplier.value
pub def sign(x: Int): Int = {
    let a = value(x);
    let b = value(x + 1);
    let c = value(x + 2);
    let d = value(x + 3);
    if (a < 0 && b < 0 && c < 0 && d < 0) 111 else 222
}
EOF
cat > "$CGU_PROJ/src/supplier.sdr" << 'EOF'
pub verified def value(x: Int): Int = {
    let a = if (x >= 0) x else 0;
    let b = if (a >= 5) 5 else a;
    let c = if (b >= 3) 3 else b;
    let d = if (c >= 2) 2 else c;
    if (d >= 1) -1 else -3
}
EOF

(cd "$CGU_PROJ" && SIDRA_CACHE_DIR="$TMP_DIR/cgu_cache" SIDRA_JOBS=1 "$SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/cgu_1$EXE_EXT")
C1="$(strip_cr "$("$TMP_DIR/cgu_1$EXE_EXT")")"
if [ "$C1" != "111" ]; then
    echo "FAIL [cgu_cache_seed]: got='$C1' expected='111'" >&2
    exit 1
fi

# Modify only supplier.sdr so its PCO return summary flips from [-3, -1] to [1, 3]
cat > "$CGU_PROJ/src/supplier.sdr" << 'EOF'
pub verified def value(x: Int): Int = {
    let a = if (x >= 0) x else 0;
    let b = if (a >= 5) 5 else a;
    let c = if (b >= 3) 3 else b;
    let d = if (c >= 2) 2 else c;
    if (d >= 1) 1 else 3
}
EOF

(cd "$CGU_PROJ" && SIDRA_CACHE_DIR="$TMP_DIR/cgu_cache" SIDRA_JOBS=4 "$SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/cgu_2$EXE_EXT")
C2="$(strip_cr "$("$TMP_DIR/cgu_2$EXE_EXT")")"
(cd "$CGU_PROJ" && SIDRA_CACHE_DIR="$TMP_DIR/cgu_cache" SIDRA_JOBS=1 "$SIDRA_BIN" build --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/cgu_clean$EXE_EXT")
CC_OUT="$(strip_cr "$("$TMP_DIR/cgu_clean$EXE_EXT")")"
if [ "$C2" != "222" ] || [ "$CC_OUT" != "222" ]; then
    echo "FAIL [cgu_cache_invalidation]: incremental='$C2' clean='$CC_OUT' expected='222'" >&2
    exit 1
fi

# ---------------------------------------------------------------------------
# 8. R1 & CI Regressions: Compound / Merge Outcome Isolation, Short-Circuit
#    RHS Panic Reachability, and Null-Pointer-Niche ADT Parity
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/compound_merge_outcome.sdr" << 'EOF'
use std.str.intToStr
def opaqueInt(x: Int): Int = {
    let acc = cell x;
    for (i = 0) {
        if (i < 1) { acc <- @acc + 0; continue(i + 1) }
    };
    @acc
}
pub verified def clip(x: Int): Int = {
    let a = if (x < 0) 0 else x;
    let b = if (a > 99) 99 else a;
    let c = if (b < 0) 0 else b;
    let d = if (c > 90) 90 else c;
    if (d > 80) 80 else d
}
def main(): Void = {
    let v1 = -10 + clip(opaqueInt(3));
    let v2 = if (opaqueInt(1) > 0) -7 else clip(opaqueInt(3));
    let v3 = match opaqueInt(1) { 1 -> -7, _ -> clip(opaqueInt(3)) };
    printLn(intToStr(v1) + ":" + intToStr(v1 / 2) + "|" + intToStr(v2) + ":" + intToStr(v2 / 2) + "|" + intToStr(v3) + ":" + intToStr(v3 / 2))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/cmo_e$EXE_EXT" "$TMP_DIR/compound_merge_outcome.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/cmo_c$EXE_EXT" "$TMP_DIR/compound_merge_outcome.sdr"
CMO_E="$(strip_cr "$("$TMP_DIR/cmo_e$EXE_EXT")")"
CMO_C="$(strip_cr "$("$TMP_DIR/cmo_c$EXE_EXT")")"
CMO_I="$(strip_cr "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/compound_merge_outcome.sdr")")"
if [ "$CMO_E" != "-7:-3|-7:-3|-7:-3" ] || [ "$CMO_C" != "-7:-3|-7:-3|-7:-3" ] || [ "$CMO_I" != "-7:-3|-7:-3|-7:-3" ]; then
    echo "FAIL [compound_merge_outcome]: erase='$CMO_E' check='$CMO_C' eval='$CMO_I' expected='-7:-3|-7:-3|-7:-3'" >&2
    exit 1
fi

cat > "$TMP_DIR/compound_fast_entry_fail.sdr" << 'EOF'
use std.str.intToStr
def opaqueInt(x: Int): Int = {
    let acc = cell x;
    for (i = 0) {
        if (i < 1) { acc <- @acc + 0; continue(i + 1) }
    };
    @acc
}
pub verified def clip(x: Int): Int = {
    let a = if (x < 0) 0 else x;
    let b = if (a > 99) 99 else a;
    let c = if (b < 0) 0 else b;
    let d = if (c > 90) 90 else c;
    if (d > 80) 80 else d
}
pub verified def accept(x: Int): Int
    requires x >= 0
= x
def main(): Void = {
    let v = -10 + clip(opaqueInt(3));
    printLn(intToStr(accept(v)))
}
EOF
expect_contract_fail "compound_fast_entry_fail" "$TMP_DIR/compound_fast_entry_fail.sdr" "requires violated"

cat > "$TMP_DIR/short_circuit_rhs_panic.sdr" << 'EOF'
use std.str.intToStr
def opaqueInt(x: Int): Int = {
    let acc = cell x;
    for (i = 0) {
        if (i < 1) { acc <- @acc + 0; continue(i + 1) }
    };
    @acc
}
pub verified def selectAnd(x: Int, b: Bool): Int = {
    if (x >= 0) { let a = if (x > 10) 10 else x; let c = if (a < 0) 0 else a; if (c > 5) 5 else c } else {
        let ok = b && panic("rhs");
        if (ok) 0 else -7
    }
}
pub verified def selectOr(x: Int, b: Bool): Int = {
    if (x >= 0) { let a = if (x > 10) 10 else x; let c = if (a < 0) 0 else a; if (c > 5) 5 else c } else {
        let ok = b || panic("rhs");
        if (ok) -7 else 0
    }
}
def main(): Void = {
    let v1 = selectAnd(opaqueInt(-1), opaqueInt(0) > 0);
    let v2 = selectOr(opaqueInt(-1), opaqueInt(1) > 0);
    printLn(intToStr(v1) + ":" + intToStr(v1 / 2) + "|" + intToStr(v2) + ":" + intToStr(v2 / 2))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/scrp_e$EXE_EXT" "$TMP_DIR/short_circuit_rhs_panic.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/scrp_c$EXE_EXT" "$TMP_DIR/short_circuit_rhs_panic.sdr"
SCRP_E="$(strip_cr "$("$TMP_DIR/scrp_e$EXE_EXT")")"
SCRP_C="$(strip_cr "$("$TMP_DIR/scrp_c$EXE_EXT")")"
SCRP_I="$(strip_cr "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/short_circuit_rhs_panic.sdr")")"
if [ "$SCRP_E" != "-7:-3|-7:-3" ] || [ "$SCRP_C" != "-7:-3|-7:-3" ] || [ "$SCRP_I" != "-7:-3|-7:-3" ]; then
    echo "FAIL [short_circuit_rhs_panic]: erase='$SCRP_E' check='$SCRP_C' eval='$SCRP_I' expected='-7:-3|-7:-3'" >&2
    exit 1
fi

cat > "$TMP_DIR/null_niche_shim.c" << 'EOF'
void *sdr_pco_test_null_ptr(void) { return 0; }
EOF
cat > "$TMP_DIR/null_niche_erase.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
data PtrRef { Empty, Full { raw: Ptr } }
extern "sdr_pco_test_null_ptr" def getNull(): Ptr
def wrap(x: a): Option a = Some(x)
def main(): Void = {
    let a = match wrap(getNull()) { Some(_) -> 1, None -> 0 };
    let b = match Full { raw: getNull() } { Full { raw: _ } -> 1, Empty -> 0 };
    printLn(intToStr(a) + "|" + intToStr(b))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache -O2 --contracts=erase --emit-llvm -o "$TMP_DIR/null_niche.ll" "$TMP_DIR/null_niche_erase.sdr"
$CC $HOST_CC_TARGET -O2 -Wno-override-module -x ir "$TMP_DIR/null_niche.ll" -x c "$TMP_DIR/null_niche_shim.c" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/null_niche$EXE_EXT"
NN_OUT="$(strip_cr "$("$TMP_DIR/null_niche$EXE_EXT")")"
if [ "$NN_OUT" != "0|0" ]; then
    echo "FAIL [null_niche_erase]: got='$NN_OUT' expected='0|0'" >&2
    exit 1
fi

# R2 regression: user-written `let __sdr_res = ...` must never be mistaken for a
# compiler-synthesized ensures wrapper under either --contracts=erase or --contracts=check.
cat > "$TMP_DIR/user_sdr_res_match.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
def opaque(x: Int): Int = {
    let c = cell x;
    for (i = 0) { if (i < 1) { c <- @c + 0; continue(i + 1) } };
    @c
}
pub verified def chooseMatch(x: Int): Int = {
    let __sdr_res = if (x > 1) 1 else 2;
    match x { 1 -> -1, 2 -> -2, 3 -> -3, 4 -> -4, 5 -> -5, 6 -> -6, 7 -> -7, _ -> -__sdr_res }
}
pub verified def chooseIf(x: Int): Int = {
    let __sdr_res = if (x > 1) 1 else 2;
    if (x == 11) -22 else if (x == 15) -32 else if (x == 3) -1 else if (x == 9) -7 else if (x == 5) -8 else if (x == 6) -9 else -__sdr_res
}
pub verified def chooseTag(x: Int): Option Int = {
    let __sdr_res: Option Int = None;
    match x { 1 -> Some(1), 2 -> Some(2), 3 -> Some(3), 4 -> Some(4), 5 -> Some(5), 6 -> Some(6), 7 -> Some(7), _ -> __sdr_res }
}
pub verified def chooseWithEns(x: Int): Int
    ensures r -> r < 0
= {
    let __sdr_res = if (x > 1) 1 else 2;
    match x { 1 -> -1, 2 -> -2, 3 -> -3, 4 -> -4, 5 -> -5, 6 -> -6, 7 -> -7, _ -> -__sdr_res }
}
def main(): Void = {
    let v1 = chooseMatch(opaque(7));
    let v2 = chooseIf(opaque(9));
    let v3 = match chooseTag(opaque(7)) { None -> 0, Some(v) -> v };
    let v4 = chooseWithEns(opaque(7));
    printLn(intToStr(v1) + ":" + intToStr(v1 / 2) + "|" + intToStr(v2) + ":" + intToStr(v2 / 2) + "|" + intToStr(v3) + "|" + intToStr(v4) + ":" + intToStr(v4 / 2))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/usr_res_e$EXE_EXT" "$TMP_DIR/user_sdr_res_match.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/usr_res_c$EXE_EXT" "$TMP_DIR/user_sdr_res_match.sdr"
UR_E="$(strip_cr "$("$TMP_DIR/usr_res_e$EXE_EXT")")"
UR_C="$(strip_cr "$("$TMP_DIR/usr_res_c$EXE_EXT")")"
UR_I="$(strip_cr "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/user_sdr_res_match.sdr")")"
if [ "$UR_E" != "-7:-3|-7:-3|7|-7:-3" ] || [ "$UR_C" != "-7:-3|-7:-3|7|-7:-3" ] || [ "$UR_I" != "-7:-3|-7:-3|7|-7:-3" ]; then
    echo "FAIL [user_sdr_res_match]: erase='$UR_E' check='$UR_C' eval='$UR_I' expected='-7:-3|-7:-3|7|-7:-3'" >&2
    exit 1
fi
if [ "$UNAME_S" = "Darwin" ] && [ "$UNAME_M" = "arm64" ]; then
    "$SIDRA_BIN" build --no-project --no-cache -O2 --backend=native --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/usr_res_n$EXE_EXT" "$TMP_DIR/user_sdr_res_match.sdr"
    UR_N="$(strip_cr "$("$TMP_DIR/usr_res_n$EXE_EXT")")"
    if [ "$UR_N" != "-7:-3|-7:-3|7|-7:-3" ]; then
        echo "FAIL [user_sdr_res_native]: got='$UR_N' expected='-7:-3|-7:-3|7|-7:-3'" >&2
        exit 1
    fi
fi

cat > "$TMP_DIR/user_sdr_res_check_fail.sdr" << 'EOF'
use std.str.intToStr
pub verified def choose(x: Int): Int = {
    let __sdr_res = if (x > 1) 1 else 2;
    match x { 1 -> -1, 2 -> -2, 3 -> -3, 4 -> -4, 5 -> -5, 6 -> -6, 7 -> -7, _ -> -__sdr_res }
}
pub verified def accept(x: Int): Int
    requires x > 0
= 42
def main(): Void = {
    let v = choose(7);
    printLn(intToStr(accept(v)))
}
EOF
expect_contract_fail "user_sdr_res_check_fail" "$TMP_DIR/user_sdr_res_check_fail.sdr" "requires violated"

# ---------------------------------------------------------------------------
# 9. Cold Z3 Proofs + Body-Only Negative Mutants for core.pco.kernel
# ---------------------------------------------------------------------------
VERIFY_STATUS="SKIPPED"
if [ "$SIDRA_SKIP_VERIFY" != "1" ] && command -v z3 >/dev/null 2>&1; then
    "$SIDRA_BIN" verify --no-cache src/core/pco/kernel.sdr
    "$SIDRA_BIN" verify --no-cache --src-root . verify/pco_soundness_theorems.sdr
    "$SIDRA_BIN" verify --no-cache --no-project --src-root src --protocol --steps 3 --induction verify/pco_arg_eval_protocol.sdr

    "$PYTHON" - "$SIDRA_BIN" "$TMP_DIR" << 'PY'
import json, pathlib, re, subprocess, sys

sidra_bin, tmp_dir = sys.argv[1], pathlib.Path(sys.argv[2])
kernel_src = pathlib.Path("src/core/pco/kernel.sdr").read_text()

mutants = [
    ("float64_order_allowed", "pcoTypeAllowsOrderFacts", "PtkFloat64 -> false,", "PtkFloat64 -> true,"),
    ("float32_refl_allowed", "pcoTypeAllowsEqRefl", "PtkFloat32 -> false,", "PtkFloat32 -> true,"),
    ("param_id_off_by_one", "pcoParamIndexOfId",
        "if (valId >= 1 && valId <= paramCount) Some(valId - 1) else None",
        "if (valId >= 1 && valId <= paramCount + 1) Some(valId - 1) else None"),
    ("sub_const_missing_min_guard", "pcoSubConstStrictlyLt",
        "aMin >= wMin + k && aMin <= wMax", "aMin >= wMin && aMin <= wMax"),
    ("div_unsigned_allows_zero_rhs", "pcoDivLoweringDecision",
        "Some(m) -> m >= 1 && m <= wMax", "Some(m) -> m >= 0 && m <= wMax"),
    ("range_meta_allows_full_set", "pcoIntervalRangeMetaBounds",
        "|| (lo == wMin && hi == wMax)) None", ") None"),
    ("call_plan_applies_unsound", "pcoCallApplyPlan",
        "let applySummary = calleeSound && reqsSatisfied;", "let applySummary = reqsSatisfied;"),
    ("erase_strip_ignores_verified", "pcoEraseLeadingRequiresStrip",
        "!isCheckMode && isVerifiedFn && hasLeadingRequires && !markerShadowed",
        "!isCheckMode && hasLeadingRequires && !markerShadowed"),
    ("unwrap_ens_allows_erase_mode", "pcoCanUnwrapEnsuresWrapper",
        "isCheckMode && hasCompilerEnsShape && ensClauseCount >= 1 && !ensMarkerShadowed",
        "hasCompilerEnsShape && ensClauseCount >= 1 && !ensMarkerShadowed"),
    ("unwrap_ens_ignores_shape", "pcoCanUnwrapEnsuresWrapper",
        "isCheckMode && hasCompilerEnsShape && ensClauseCount >= 1 && !ensMarkerShadowed",
        "isCheckMode && ensClauseCount >= 1 && !ensMarkerShadowed"),
    ("expr_outcome_allows_compound", "pcoExprPreservesCallOutcome",
        "PeokCompoundOrMerge -> false,", "PeokCompoundOrMerge -> true,"),
    ("short_circuit_unknown_lhs_diverges", "pcoShortCircuitDiverges",
        "None -> false,", "None -> rhsDiv,"),
    ("fast_entry_allows_hidden_reqs", "pcoFastEntryPlan",
        "&& !hasHiddenBodyRequires;", ";"),
    ("match_arm_skips_nested_check", "pcoMatchArmDecision",
        "else if (armHasSubPatCheck || armHasGuard) PmaKeepChecked",
        "else if (armHasGuard) PmaKeepChecked"),
    ("match_arm_ignores_null_niche", "pcoMatchArmDecision",
        "if (scrutDirty || !hasProvenTag || adtUsesNullNiche) PmaKeepChecked",
        "if (scrutDirty || !hasProvenTag) PmaKeepChecked"),
    ("arg_snap_ignores_mut_epoch", "pcoArgSnapUsableForContainer",
        "(!pcoContainerIsMutable(ck) || snap.pasEndMutEpoch == finalMutEpoch)",
        "(!pcoContainerIsMutable(ck) || snap.pasEndMutEpoch <= finalMutEpoch)"),
]

for name, fn_name, old, new in mutants:
    marker = f"pub verified def {fn_name}("
    f_start = kernel_src.find(marker)
    assert f_start >= 0, f"Function {fn_name} not found for mutant {name}"
    f_end = kernel_src.find("\npub ", f_start + len(marker))
    if f_end < 0:
        f_end = len(kernel_src)
    fn_block = kernel_src[f_start:f_end]
    m_body = re.search(r"\n[ \t]*= ", fn_block)
    assert m_body is not None, f"Body '= ' not found in {fn_name} for mutant {name}"
    body_sep = m_body.start()
    fn_spec = fn_block[:body_sep]
    fn_body = fn_block[body_sep:]
    assert old in fn_body, f"Body target not found in {fn_name} for {name}: {old!r}"
    mutated = kernel_src[:f_start] + fn_spec + fn_body.replace(old, new, 1) + kernel_src[f_end:] + "\ndef main(): Void = ()\n"
    mfile = tmp_dir / f"mut_{name}.sdr"
    mfile.write_text(mutated)
    r = subprocess.run(
        [sidra_bin, "verify", "--no-project", "--no-cache", "--json", str(mfile)],
        capture_output=True, text=True,
    )
    assert r.returncode != 0, f"Mutant {name} unexpectedly verified!\n{r.stdout}\n{r.stderr}"
    data = json.loads(r.stdout)
    assert data["failed"] >= 1 and data["unknown"] == 0, f"Mutant {name} expected failed>=1, unknown==0, got {data}"

print(f"PCO_Z3_MUTANTS_REFUTED={len(mutants)}/{len(mutants)}")
PY
    VERIFY_STATUS="PASS"
fi

echo "PASS [pco_l12_soundness]: e2e_ir=PASS shadow=PASS fqn=PASS float_nan=PASS cell_eval_order=PASS fast_entry=PASS cgu_cache=PASS verify=$VERIFY_STATUS"

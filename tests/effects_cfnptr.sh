#!/bin/sh
# Algebraic Effects x C FFI (`cFnPtrTyped` / `sys.ffi.fnPtrTyped` / `extern` / `extern ptr`) regression suite:
# - Positive: omitted-effect `GCHandle (() -> Void)` trampolines (objc / juxu pattern) in both pure
#   programs and effectful programs (`keepEffs == true`), explicit `KEff`-polymorphic trampolines
#   (including dual specialization: pure C ABI symbol + evidence-passing Sidra call), pure functions
#   that handle effects internally, calls from inside effectful functions, globals, and poly wrappers.
# - Negative: concrete L1/L2 effects, open effect rows with concrete effects, attempting to annotate
#   or pass effectful closures through `CFnPtr`, rigid enclosing `KEff` variables, genuine `KStar`
#   value-type polymorphism (standalone, mixed with `KEff`, and parameterized effects), and `extern`
#   / `extern init` / `extern ptr` effect boundaries.
# - Compiler invariants: declaration order independence, `SIDRA_JOBS=1` vs `4`, and multi-module `.sdri` cache.
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
UNAME_S="$(uname -s)"
IS_WIN=0
if [ "${OS:-}" = "Windows_NT" ] || case "$UNAME_S" in MINGW*|MSYS*|CYGWIN*) true ;; *) false ;; esac; then
    IS_WIN=1
fi
EXE_EXT="${EXE_EXT:-}"
if [ "$IS_WIN" = "1" ] && [ -z "$EXE_EXT" ]; then
    EXE_EXT=".exe"
fi
ABS_SIDRA_BIN="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RUNTIME="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_effects_cfnptr.XXXXXX")"
if [ "$IS_WIN" = "1" ] && command -v cygpath >/dev/null 2>&1; then
    TMP_DIR="$(cygpath -m "$TMP_DIR")"
    ABS_SIDRA_BIN="$(cygpath -m "$ABS_SIDRA_BIN")"
    ABS_RUNTIME="$(cygpath -m "$ABS_RUNTIME")"
fi
trap 'rm -rf "$TMP_DIR"' EXIT

PASS=0

assert_eq() {
    name="$1"
    expected="$(printf '%s' "$2" | tr -d '\r')"
    actual="$(printf '%s' "$3" | tr -d '\r')"
    if [ "$expected" != "$actual" ]; then
        echo "FAIL [$name]:" >&2
        echo "  expected: $expected" >&2
        echo "  actual:   $actual" >&2
        exit 1
    fi
    echo "PASS [$name]"
    PASS=$((PASS + 1))
}

expect_check_err() {
    name="$1"
    file="$2"
    pattern="$3"
    set +e
    out="$("$ABS_SIDRA_BIN" check --no-project --no-cache "$file" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [$name]: expected error matching '$pattern', but succeeded" >&2
        exit 1
    fi
    if ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
        echo "FAIL [$name]: error did not match '$pattern': $out" >&2
        exit 1
    fi
    echo "PASS [$name]"
    PASS=$((PASS + 1))
}

run_native() {
    name="$1"
    file="$2"
    expected="$3"
    bin="$TMP_DIR/$name$EXE_EXT"
    "$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$file" -o "$bin"
    out="$("$bin")"
    assert_eq "$name" "$expected" "$out"
}

# ============================================================================
# 1. Positive: Pure program with `GCHandle (() -> Void)` trampolines (objc/juxu pattern)
# ============================================================================
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (p01_pure_tramp)

# ============================================================================
# 2. Positive: Effectful program (`keepEffs == true`) with omitted-effect & explicit KEff
#    trampolines, dual specialization, handled-internal callback, call inside effectful fn,
#    global init, and polymorphic wrapper
# ============================================================================
cat > "$TMP_DIR/p02_effects_tramp.sdr" <<'EOF'
use sys.ffi.{fnPtrTyped, fnPtrRaw}
use sys.gc.{pin, deref, unpin, raw}
use std.str.intToStr

effect Ask {
    def ask(): Int
}

effect Fail {
    def fail(code: Int): Never
}

extern ptr def invoke_tramp0_typed(fp: CFnPtr (GCHandle (() -> Void) -> Void), h: GCHandle (() -> Void)): Void
extern ptr def invoke_expl_typed(fp: CFnPtr (GCHandle (() -> Int) -> Int), h: GCHandle (() -> Int)): Int
extern ptr def invoke_direct_typed(fp: CFnPtr ((() -> Int) -> Int), f: () -> Int): Int
extern ptr def invoke_int_cb(fp: CFnPtr (Int -> Int), x: Int): Int
extern ptr def invoke_raw0(fp: Ptr, h: Int64): Void

def __tramp0(h: GCHandle (() -> Void)): Void = {
    let f = deref(h);
    f()
}

def explTramp(h: GCHandle (() -> Int / e)): Int / e = {
    let f = deref(h);
    f()
}

def explDirect(f: () -> Int / e): Int / e = f()

def handledCb(x: Int): Int =
    match (Ask.ask() + x) {
        effect Ask.ask() -> resume(40),
    }

def handledAbortCb(x: Int): Int =
    match (if (x < 0) Fail.fail(99) else x * 2) {
        effect Fail.fail(code) -> code,
    }

// Calling fnPtrTyped from inside an effectful function must still produce a pure CFnPtr
def getTrampInsideEffect(): CFnPtr (GCHandle (() -> Void) -> Void) / Ask = {
    let _ = Ask.ask();
    fnPtrTyped(__tramp0)
}

// Global initializer & polymorphic wrapper referencing an effect-polymorphic trampoline
def gTrampRaw: Ptr = fnPtrRaw(fnPtrTyped(__tramp0))

def wrapPoly(x: a): (a, Ptr) = (x, fnPtrRaw(fnPtrTyped(__tramp0)))

def main(): Void = {
    let acc = cell 0;
    // 1) Pure C callback via omitted-effect trampoline (specialized to pure / {})
    let h0 = pin(() -> acc <- @acc + 10);
    invoke_tramp0_typed(fnPtrTyped(__tramp0), h0);
    unpin(h0);

    // 2) Global & polymorphic wrapper raw C callback
    let h1 = pin(() -> acc <- @acc + 5);
    invoke_raw0(gTrampRaw, raw(h1));
    let (_, wp) = wrapPoly(1);
    invoke_raw0(wp, raw(h1));
    unpin(h1);

    // 3) Explicit KEff trampoline & dual specialization: pure C ABI call + effectful Sidra direct call in same program!
    let hp = pin(() -> 7);
    let pureRes = invoke_expl_typed(fnPtrTyped(explTramp), hp);
    unpin(hp);

    let directPure = invoke_direct_typed(fnPtrTyped(explDirect), () -> 11);
    let effRes = match explDirect(() -> Ask.ask() + 3) {
        effect Ask.ask() -> resume(100),
    };

    // 4) Pure callbacks that handle L1/L2 effects internally
    let hAsk = invoke_int_cb(fnPtrTyped(handledCb), 2);
    let hFail = invoke_int_cb(fnPtrTyped(handledAbortCb), 0 - 1);

    // 5) CFnPtr obtained inside an effectful function
    let fpInEff = match getTrampInsideEffect() {
        effect Ask.ask() -> resume(1),
    };
    let h2 = pin(() -> acc <- @acc + 1);
    invoke_tramp0_typed(fpInEff, h2);
    unpin(h2);

    // acc = 10 + 5 + 5 + 1 = 21; pureRes = 7; directPure = 11; effRes = 103; hAsk = 42; hFail = 99 => sum = 283
    printLn(intToStr(@acc + pureRes + directPure + effRes + hAsk + hFail))
}
EOF
run_native "p02_effects_tramp" "$TMP_DIR/p02_effects_tramp.sdr" "283"

# Also verify emitted LLVM IR has zero evidence parameters on the C callback trampolines
"$ABS_SIDRA_BIN" build --no-project --no-cache -e "$TMP_DIR/p02_effects_tramp.sdr" -o "$TMP_DIR/p02_effects_tramp.ll"
CC="${CC:-clang}" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/p02_effects_tramp.ll"
tramp_def="$(grep -E 'define .*@"?__sdr_cb_.*__tramp0' "$TMP_DIR/p02_effects_tramp.ll" || true)"
if [ -z "$tramp_def" ]; then
    echo "FAIL [p02_ir_zero_evidence]: expected C callback trampoline for __tramp0 in LLVM IR" >&2
    exit 1
fi
if ! printf '%s\n' "$tramp_def" | grep -Eq '\(i64 [^,)]+\)'; then
    echo "FAIL [p02_ir_zero_evidence]: expected single i64 param on __tramp0 C callback, got: $tramp_def" >&2
    exit 1
fi
echo "PASS [p02_ir_zero_evidence]"
PASS=$((PASS + 1))

# ============================================================================
# 3. Positive: Order independence (swapped trampoline order & unordered effect row in extern ptr)
# ============================================================================
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (p03_order_indep)

# ============================================================================
# 3b. Astra R1 P1 Regressions:
#     - P1 #1: unordered effect row equivalence in invariant CFnPtr (all 4 orderings + open row {Ask | e} == Ask)
#     - P1 #2a: parameterized effect carrying inner KEff arrow (`Emit (() -> Int / e)`)
#     - P1 #2b: ADT with KEff param (`data Box e`) without any `effect` decl in file (and parity with unused effect)
#     - P1 #3: caller local type var with same name `e` must not capture declared scheme's quantified `e`
# ============================================================================

# P1 #1a: all 4 combinations of {Ask, Log} vs {Log, Ask} across target and CFnPtr parameter
# Migrated 4 case(s) to tests/cases/migrated/effects_cfnptr/ (p04a_al_la, p04b_al_al, p04c_la_la, p04d_la_al)

# P1 #1b: open effect row `{Ask | e}` instantiated with `e = {}` must match single closed `Ask`
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (p05_open_row_inst_single)

# P1 #2a: parameterized effect carrying higher-order KEff arrow (`Emit (() -> Int / e)`)
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (p06_param_eff_inner_keff)

# P1 #2b: ADT with KEff parameter (`data Box e`) in a program with ZERO `effect` declarations
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (p07a_box_keff_pure_prog)

# Same `Box e` program WITH an unused `effect Tag` must behave identically
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (p07b_box_keff_with_tag)

# P1 #3: caller local type variable with the same name `e` must not capture `t`'s bound `KEff` var `e`
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (p08_no_scheme_var_capture)

# Common parameterized effect label unification (closed row order-independence + single open row)
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (p09a_common_param_eff_closed)

# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (p09b_common_param_eff_single_open)

# R2 P1-2 control: when `e = f = {Ask, Log}` are bound before `{Ask | e} ~ {Log | f}`, both collapse to closed `{Ask, Log}`
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (p09c_r2_p1_2_closed_tails_first)

# ============================================================================
# 4. Negative checks: effects, rigid KEff, type smuggling, KStar polymorphism, extern boundaries
# ============================================================================

# 4a. Concrete Layer 1 effect function passed to fnPtrTyped
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n01_concrete_l1)

# 4b. Concrete Layer 2 abortive (`Never`) effect function passed to fnPtrTyped
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n02_concrete_l2)

# 4c. Open effect row containing a concrete effect
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n03_open_concrete)

# 4d. Attempting to type-annotate fnPtrTyped(tramp) with an effectful CFnPtr signature
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n04_smuggle_cfnptr)

# 4e. Attempting to type-annotate fnPtrTyped(tramp) with an effectful outer arrow
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n05_smuggle_outer)

# 4f. Attempting to return CFnPtr carrying a rigid enclosing KEff variable (or instantiate it at Ask)
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n06a_rigid_eff)

# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n06b_inst_eff)

# 4g. Attempting to pass an effectful closure into a typed CFnPtr trampoline call
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n07_pass_eff_closure)

# 4h. True KStar value-type polymorphism must still be rejected
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n08_value_poly)

# 4i. Mixed KStar + KEff polymorphism must still be rejected
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n09_mixed_poly)

# 4j. Parameterized effect with KStar type parameter must be rejected
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n10_param_eff_kstar)

# 4k. `extern` export performing an unhandled effect must be rejected
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n11_extern_export_eff)

# 4l. `extern init` performing an unhandled effect or declaring an explicit effect must be rejected
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n12_extern_init_eff)

# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n12b_extern_init_explicit_eff)

# 4m. `extern` import with effect row must be rejected
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n13_extern_import_eff)

# 4n. `extern ptr` with effectful CFnPtr must be rejected
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n14_extern_ptr_eff)

# 4o. `extern ptr` CFnPtr inner arrow effect mismatch must be rejected
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n15_extern_ptr_inner_mismatch)

# 4p. CFnPtr invariance must NOT be weakened: `{Ask, Log}` must not unify with `Ask`
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n16_cfnptr_invariant_row_mismatch)

# 4q. Parameterized effect with KStar type var (`Emit a`) must still be rejected as value-polymorphic
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n17_param_eff_val_var)

# 4r. Value-polymorphic `def poly(x: e): e` with same-named caller local `let v: e = true` must still be rejected
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n18_value_poly_same_name_local)

# 4s. R2 P1-1 regressions: `{Emit Int | e} ~ {Log | f}` + `e ~ {Log, Emit Bool}` must be rejected in BOTH tuple orders
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n19a_r2_p1_1_param_conflict_orig)

# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n19b_r2_p1_1_param_conflict_swapped)

# Common parameterized effect label with conflicting type arguments (`Emit Int` vs `Emit Bool`) must be rejected
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n19c_common_param_eff_arg_mismatch)

# 4t. R2 P1-2 & Scope Fence: generic dual open row unification (`{Ask | e} ~ {Log | f}`) is explicitly rejected (no eager common tail)
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n20a_r2_p1_2_open_first_rejected)

# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n20b_dual_open_same_tail)

# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n20c_dual_open_distinct_tails)

# 4u. Multiple row tail variables are rejected at parse time (at most one row tail variable)
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n21_multi_tail_row)

# 4v. Cross-kind isolation: `Void` (`KStar`) and `{}` / `$EffEmpty` (`KEff`) must never unify
# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n22_cross_kind_void_in_eff_row)

# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n23_cross_kind_void_in_keff)

# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n24_cross_kind_effempty_alias)

# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n25_cross_kind_void_vs_effempty_hkt)

# Migrated 1 case(s) to tests/cases/migrated/effects_cfnptr/ (n26_cross_kind_shared_tyvar)

# ============================================================================
# 5. Compiler Invariant: Multi-module `.sdri` cache & `SIDRA_JOBS=1` vs `SIDRA_JOBS=4`
# ============================================================================
PKG_DIR="$TMP_DIR/multi_mod_pkg"
mkdir -p "$PKG_DIR/src"
cat > "$PKG_DIR/sidra.toml" <<'EOF'
[package]
name = "eff_cfnptr_pkg"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$PKG_DIR/src/tramp.sdr" <<'EOF'
use sys.ffi.{fnPtrTyped, fnPtrRaw}
use sys.gc.{pin, deref, unpin, raw}
use std.str.intToStr

extern ptr def invoke_raw0(fp: Ptr, h: Int64): Void

pub def __pkgTramp0(h: GCHandle (() -> Void)): Void = {
    let f = deref(h);
    f()
}

pub def callViaTramp(cb: () -> Void): Void = {
    let h = pin(cb);
    invoke_raw0(fnPtrRaw(fnPtrTyped(__pkgTramp0)), raw(h));
    unpin(h)
}
EOF
cat > "$PKG_DIR/src/main.sdr" <<'EOF'
use tramp.{__pkgTramp0, callViaTramp}
use sys.ffi.fnPtrTyped
use sys.gc.{pin, unpin}
use std.str.intToStr

effect Ask { def ask(): Int }

extern ptr def invoke_typed0(fp: CFnPtr (GCHandle (() -> Void) -> Void), h: GCHandle (() -> Void)): Void

def main(): Void = {
    let acc = cell 0;
    callViaTramp(() -> acc <- @acc + 20);
    let h = pin(() -> acc <- @acc + 22);
    invoke_typed0(fnPtrTyped(__pkgTramp0), h);
    unpin(h);
    let k = match Ask.ask() { effect Ask.ask() -> resume(0) };
    printLn(intToStr(@acc + k))
}
EOF

PKG_CACHE="$TMP_DIR/pkg_cache"
(cd "$PKG_DIR" && SIDRA_CACHE_DIR="$PKG_CACHE" SIDRA_JOBS=1 "$ABS_SIDRA_BIN" check >/dev/null)
# Modify caller constant to exercise incremental `.sdri` cache reuse (`sdri_hit`) across modules
cat > "$PKG_DIR/src/main.sdr" <<'EOF'
use tramp.{__pkgTramp0, callViaTramp}
use sys.ffi.fnPtrTyped
use sys.gc.{pin, unpin}
use std.str.intToStr

effect Ask { def ask(): Int }

extern ptr def invoke_typed0(fp: CFnPtr (GCHandle (() -> Void) -> Void), h: GCHandle (() -> Void)): Void

def main(): Void = {
    let acc = cell 0;
    callViaTramp(() -> acc <- @acc + 21);
    let h = pin(() -> acc <- @acc + 22);
    invoke_typed0(fnPtrTyped(__pkgTramp0), h);
    unpin(h);
    let k = match Ask.ask() { effect Ask.ask() -> resume(0) };
    printLn(intToStr(@acc + k))
}
EOF
SDRI_STATS="$(cd "$PKG_DIR" && SIDRA_CACHE_DIR="$PKG_CACHE" SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$ABS_SIDRA_BIN" check 2>&1 >/dev/null)"
if ! printf '%s\n' "$SDRI_STATS" | grep -q "check=sdri_hit"; then
    echo "FAIL [inv_pkg_sdri_hit]: expected check=sdri_hit, got: $SDRI_STATS" >&2
    exit 1
fi
PASS=$((PASS + 1))
echo "PASS [inv_pkg_sdri_hit]"
(cd "$PKG_DIR" && SIDRA_JOBS=1 "$ABS_SIDRA_BIN" build --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/pkg_j1$EXE_EXT")
(cd "$PKG_DIR" && SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/pkg_j4$EXE_EXT")
assert_eq "inv_pkg_jobs1" "43" "$("$TMP_DIR/pkg_j1$EXE_EXT")"
assert_eq "inv_pkg_jobs4" "43" "$("$TMP_DIR/pkg_j4$EXE_EXT")"

echo "PASS [effects_cfnptr]: all $PASS algebraic effects x cFnPtrTyped checks passed!"

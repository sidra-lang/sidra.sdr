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
cat > "$TMP_DIR/p01_pure_tramp.sdr" <<'EOF'
use sys.ffi.{fnPtrTyped, fnPtrRaw}
use sys.gc.{pin, deref, unpin, raw}
use std.str.intToStr

extern ptr def invoke_tramp0_typed(fp: CFnPtr (GCHandle (() -> Void) -> Void), h: GCHandle (() -> Void)): Void
extern ptr def invoke_tramp1_raw(fp: Ptr, h: Int64, x: Int64): Void

def __tramp0(h: GCHandle (() -> Void)): Void = {
    let f = deref(h);
    f()
}

def __tramp1I64(h: GCHandle (Int64 -> Void), a0: Int64): Void = {
    let f = deref(h);
    f(a0)
}

def main(): Void = {
    let acc = cell 0;
    let h0 = pin(() -> acc <- @acc + 10);
    invoke_tramp0_typed(fnPtrTyped(__tramp0), h0);
    unpin(h0);
    let h1 = pin((x: Int64) -> acc <- @acc + x);
    invoke_tramp1_raw(fnPtrRaw(fnPtrTyped(__tramp1I64)), raw(h1), 32);
    unpin(h1);
    printLn(intToStr(@acc))
}
EOF
run_native "p01_pure_tramp" "$TMP_DIR/p01_pure_tramp.sdr" "42"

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
cat > "$TMP_DIR/p03_order_indep.sdr" <<'EOF'
use sys.ffi.fnPtrTyped
use sys.gc.{pin, deref, unpin}
use std.str.intToStr

effect Log { def log(n: Int): Void }
effect Ask { def ask(): Int }

extern ptr def invoke_tramp_b(fp: CFnPtr (GCHandle (() -> Void) -> Void), h: GCHandle (() -> Void)): Void
extern ptr def invoke_tramp_a(fp: CFnPtr (GCHandle (() -> Void) -> Void), h: GCHandle (() -> Void)): Void
extern ptr def invoke_handled_pair(fp: CFnPtr ((() -> Int / {Ask, Log}) -> Int), f: () -> Int / {Log, Ask}): Int

def __trampB(h: GCHandle (() -> Void)): Void = {
    let f = deref(h);
    f()
}

def __trampA(h: GCHandle (() -> Void)): Void = {
    let f = deref(h);
    f()
}

def handlePair(f: () -> Int / {Ask, Log}): Int =
    match f() {
        effect Ask.ask() -> resume(12),
        effect Log.log(_) -> resume(()),
    }

def main(): Void = {
    let c = cell 0;
    let hb = pin(() -> c <- @c + 10);
    let ha = pin(() -> c <- @c + 20);
    invoke_tramp_b(fnPtrTyped(__trampB), hb);
    invoke_tramp_a(fnPtrTyped(__trampA), ha);
    unpin(hb);
    unpin(ha);
    let p = invoke_handled_pair(fnPtrTyped(handlePair), () -> { Log.log(1); Ask.ask() });
    printLn(intToStr(@c + p))
}
EOF
run_native "p03_order_indep" "$TMP_DIR/p03_order_indep.sdr" "42"

# ============================================================================
# 3b. Astra R1 P1 Regressions:
#     - P1 #1: unordered effect row equivalence in invariant CFnPtr (all 4 orderings + open row {Ask | e} == Ask)
#     - P1 #2a: parameterized effect carrying inner KEff arrow (`Emit (() -> Int / e)`)
#     - P1 #2b: ADT with KEff param (`data Box e`) without any `effect` decl in file (and parity with unused effect)
#     - P1 #3: caller local type var with same name `e` must not capture declared scheme's quantified `e`
# ============================================================================

# P1 #1a: all 4 combinations of {Ask, Log} vs {Log, Ask} across target and CFnPtr parameter
for pair in "Ask, Log|Log, Ask|p04a_al_la" "Ask, Log|Ask, Log|p04b_al_al" "Log, Ask|Log, Ask|p04c_la_la" "Log, Ask|Ask, Log|p04d_la_al"; do
    t_row="$(printf '%s' "$pair" | cut -d'|' -f1)"
    fp_row="$(printf '%s' "$pair" | cut -d'|' -f2)"
    cname="$(printf '%s' "$pair" | cut -d'|' -f3)"
    cat > "$TMP_DIR/$cname.sdr" <<EOF
use std.str.intToStr
use sys.ffi.fnPtrTyped
effect Ask { def ask(): Int }
effect Log { def log(): Int }
extern ptr def invoke(fp: CFnPtr ((() -> Int / {$fp_row}) -> Int), f: () -> Int / {Ask, Log}): Int
def handled(f: () -> Int / {$t_row}): Int =
    match f() {
        effect Ask.ask() -> resume(12),
        effect Log.log() -> resume(30),
    }
def main(): Void = {
    let p = invoke(fnPtrTyped(handled), () -> Ask.ask() + Log.log());
    printLn(intToStr(p))
}
EOF
    run_native "$cname" "$TMP_DIR/$cname.sdr" "42"
done

# P1 #1b: open effect row `{Ask | e}` instantiated with `e = {}` must match single closed `Ask`
cat > "$TMP_DIR/p05_open_row_inst_single.sdr" <<'EOF'
use std.str.intToStr
use sys.ffi.fnPtrTyped
effect Ask { def ask(): Int }
extern ptr def invoke(fp: CFnPtr ((() -> Int / Ask) -> Int), f: () -> Int / Ask): Int
def t(f: () -> Int / {Ask | e}): Int / e = match f() { effect Ask.ask() -> resume(42) }
def main(): Void = printLn(intToStr(invoke(fnPtrTyped(t), () -> Ask.ask())))
EOF
run_native "p05_open_row_inst_single" "$TMP_DIR/p05_open_row_inst_single.sdr" "42"

# P1 #2a: parameterized effect carrying higher-order KEff arrow (`Emit (() -> Int / e)`)
cat > "$TMP_DIR/p06_param_eff_inner_keff.sdr" <<'EOF'
use std.str.intToStr
use sys.ffi.fnPtrTyped
effect Emit a { def emit(x: a): Void }
extern ptr def invoke_emit(fp: CFnPtr ((() -> Void / Emit (() -> Int)) -> Int), f: () -> Void / Emit (() -> Int)): Int
def t(f: () -> Void / Emit (() -> Int / e)): Int / {} = {
    let out = cell 0;
    match f() {
        effect Emit.emit(g) -> { out <- @out + 42; let _ = g; resume(()) },
    };
    @out
}
def main(): Void = {
    let r = invoke_emit(fnPtrTyped(t), () -> Emit.emit(() -> 1));
    printLn(intToStr(r))
}
EOF
run_native "p06_param_eff_inner_keff" "$TMP_DIR/p06_param_eff_inner_keff.sdr" "42"

# P1 #2b: ADT with KEff parameter (`data Box e`) in a program with ZERO `effect` declarations
cat > "$TMP_DIR/p07a_box_keff_pure_prog.sdr" <<'EOF'
use sys.ffi.{fnPtrTyped, fnPtrRaw}
use sys.gc.{pin, deref, unpin, raw}
use std.str.intToStr
data Box e { f: () -> Int / e, x: Int }
extern ptr def go(fp: Ptr, h: Int64): Int
def t(h: GCHandle (Box e)): Int / {} = deref(h).x
def main(): Void = {
    let b: Box {} = Box { f: () -> 7, x: 42 };
    let h = pin(b);
    printLn(intToStr(go(fnPtrRaw(fnPtrTyped(t)), raw(h))));
    unpin(h)
}
EOF
run_native "p07a_box_keff_pure_prog" "$TMP_DIR/p07a_box_keff_pure_prog.sdr" "42"

# Same `Box e` program WITH an unused `effect Tag` must behave identically
cat > "$TMP_DIR/p07b_box_keff_with_tag.sdr" <<'EOF'
use sys.ffi.{fnPtrTyped, fnPtrRaw}
use sys.gc.{pin, deref, unpin, raw}
use std.str.intToStr
effect Tag { def ping(): Void }
data Box e { f: () -> Int / e, x: Int }
extern ptr def go(fp: Ptr, h: Int64): Int
def t(h: GCHandle (Box e)): Int / {} = deref(h).x
def main(): Void = {
    let b: Box {} = Box { f: () -> 7, x: 42 };
    let h = pin(b);
    printLn(intToStr(go(fnPtrRaw(fnPtrTyped(t)), raw(h))));
    unpin(h)
}
EOF
run_native "p07b_box_keff_with_tag" "$TMP_DIR/p07b_box_keff_with_tag.sdr" "42"

# P1 #3: caller local type variable with the same name `e` must not capture `t`'s bound `KEff` var `e`
cat > "$TMP_DIR/p08_no_scheme_var_capture.sdr" <<'EOF'
use sys.ffi.fnPtrTyped
use std.str.intToStr
extern ptr def invoke(fp: CFnPtr ((() -> Int) -> Int), f: () -> Int): Int
def t(f: () -> Int / e): Int / e = f()
def main(): Void = {
    let v: e = true;
    let fp = fnPtrTyped(t);
    let r = invoke(fp, () -> if (v) 42 else 0);
    printLn(intToStr(r))
}
EOF
run_native "p08_no_scheme_var_capture" "$TMP_DIR/p08_no_scheme_var_capture.sdr" "42"

# Common parameterized effect label unification (closed row order-independence + single open row)
cat > "$TMP_DIR/p09a_common_param_eff_closed.sdr" <<'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
effect Emit a { def emit(x: a): Void }
def pairSame(a: x, b: x): (x, x) = (a, b)
def mkLeft(): Cell (() -> Int / {Emit a, Ask}) = cell (() -> Ask.ask())
def mkRight(): Cell (() -> Int / {Ask, Emit Int}) = cell (() -> { Emit.emit(12); 30 })
def runBoth(): Int / {Ask, Emit Int} = {
    let (c1, c2) = pairSame(mkLeft(), mkRight());
    (@c1)() + (@c2)()
}
def main(): Void = {
    let acc = cell 0;
    let res = match runBoth() {
        effect Ask.ask() -> resume(0),
        effect Emit.emit(v) -> { acc <- @acc + v; resume(()) },
    };
    printLn(intToStr(res + @acc))
}
EOF
run_native "p09a_common_param_eff_closed" "$TMP_DIR/p09a_common_param_eff_closed.sdr" "42"

cat > "$TMP_DIR/p09b_common_param_eff_single_open.sdr" <<'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
effect Emit a { def emit(x: a): Void }
def pairSame(a: x, b: x): (x, x) = (a, b)
def mkOpen(): Cell (() -> Int / {Emit a | e}) = cell (() -> 10)
def mkClosed(): Cell (() -> Int / {Ask, Emit Int}) = cell (() -> { Emit.emit(12); Ask.ask() })
def runBoth(): Int / {Ask, Emit Int} = {
    let (c1, c2) = pairSame(mkOpen(), mkClosed());
    let (c3, c4) = pairSame(mkClosed(), mkOpen());
    (@c1)() + (@c2)() + (@c3)() + (@c4)()
}
def main(): Void = {
    let acc = cell 0;
    let res = match runBoth() {
        effect Ask.ask() -> resume(1),
        effect Emit.emit(v) -> { acc <- @acc + v; resume(()) },
    };
    printLn(intToStr(res + @acc))
}
EOF
run_native "p09b_common_param_eff_single_open" "$TMP_DIR/p09b_common_param_eff_single_open.sdr" "46"

# R2 P1-2 control: when `e = f = {Ask, Log}` are bound before `{Ask | e} ~ {Log | f}`, both collapse to closed `{Ask, Log}`
cat > "$TMP_DIR/p09c_r2_p1_2_closed_tails_first.sdr" <<'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
effect Log { def log(): Int }
def pairSame(a: x, b: x): (x, x) = (a, b)
def mka(): (Option (CFnPtr ((() -> Int / {Ask, Log}) -> Int)), Option (CFnPtr ((() -> Int / e) -> Int)), Option (CFnPtr ((() -> Int / {Ask | e}) -> Int))) = (None, None, None)
def mkb(): (Option (CFnPtr ((() -> Int / f) -> Int)), Option (CFnPtr ((() -> Int / {Ask, Log}) -> Int)), Option (CFnPtr ((() -> Int / {Log | f}) -> Int))) = (None, None, None)
def main(): Void = {
    let _ = pairSame(mka(), mkb());
    printLn(intToStr(42))
}
EOF
run_native "p09c_r2_p1_2_closed_tails_first" "$TMP_DIR/p09c_r2_p1_2_closed_tails_first.sdr" "42"

# ============================================================================
# 4. Negative checks: effects, rigid KEff, type smuggling, KStar polymorphism, extern boundaries
# ============================================================================

# 4a. Concrete Layer 1 effect function passed to fnPtrTyped
cat > "$TMP_DIR/n01_concrete_l1.sdr" <<'EOF'
use sys.ffi.fnPtrTyped
effect Ask { def ask(): Int }
def effFn(): Void / Ask = { let _ = Ask.ask(); () }
def main(): Void = { let _ = fnPtrTyped(effFn); () }
EOF
expect_check_err "n01_concrete_l1" "$TMP_DIR/n01_concrete_l1.sdr" "error\[effect\].*cFnPtrTyped requires a pure function"

# 4b. Concrete Layer 2 abortive (`Never`) effect function passed to fnPtrTyped
cat > "$TMP_DIR/n02_concrete_l2.sdr" <<'EOF'
use sys.ffi.fnPtrTyped
effect Fail { def fail(code: Int): Never }
def abortFn(): Void / Fail = Fail.fail(1)
def main(): Void = { let _ = fnPtrTyped(abortFn); () }
EOF
expect_check_err "n02_concrete_l2" "$TMP_DIR/n02_concrete_l2.sdr" "error\[effect\].*cFnPtrTyped requires a pure function"

# 4c. Open effect row containing a concrete effect
cat > "$TMP_DIR/n03_open_concrete.sdr" <<'EOF'
use sys.ffi.fnPtrTyped
effect Ask { def ask(): Int }
def openBad(f: () -> Void / e): Void / {Ask | e} = { let _ = Ask.ask(); f() }
def main(): Void = { let _ = fnPtrTyped(openBad); () }
EOF
expect_check_err "n03_open_concrete" "$TMP_DIR/n03_open_concrete.sdr" "error\[effect\].*cFnPtrTyped requires a pure function"

# 4d. Attempting to type-annotate fnPtrTyped(tramp) with an effectful CFnPtr signature
cat > "$TMP_DIR/n04_smuggle_cfnptr.sdr" <<'EOF'
use sys.ffi.fnPtrTyped
use sys.gc.deref
effect Ask { def ask(): Int }
def __tramp(h: GCHandle (() -> Void)): Void = { let f = deref(h); f() }
def main(): Void = {
    let _fp: CFnPtr (GCHandle (() -> Void / Ask) -> Void / Ask) = fnPtrTyped(__tramp);
    ()
}
EOF
expect_check_err "n04_smuggle_cfnptr" "$TMP_DIR/n04_smuggle_cfnptr.sdr" "error\[(type|effect)\]"

# 4e. Attempting to type-annotate fnPtrTyped(tramp) with an effectful outer arrow
cat > "$TMP_DIR/n05_smuggle_outer.sdr" <<'EOF'
use sys.ffi.fnPtrTyped
use sys.gc.deref
effect Ask { def ask(): Int }
def __tramp(h: GCHandle (() -> Void)): Void = { let f = deref(h); f() }
def main(): Void = {
    let _fp: CFnPtr (GCHandle (() -> Void) -> Void / Ask) = fnPtrTyped(__tramp);
    ()
}
EOF
expect_check_err "n05_smuggle_outer" "$TMP_DIR/n05_smuggle_outer.sdr" "error\[(type|effect)\]"

# 4f. Attempting to return CFnPtr carrying a rigid enclosing KEff variable (or instantiate it at Ask)
cat > "$TMP_DIR/n06a_rigid_eff.sdr" <<'EOF'
use sys.ffi.fnPtrTyped
use sys.gc.deref
def __tramp(h: GCHandle (() -> Void)): Void = { let f = deref(h); f() }
def (Eq a) => badCaller(x: a): CFnPtr (GCHandle (() -> Void / e) -> Void / e) / e = {
    let _ = x == x;
    fnPtrTyped(__tramp)
}
def main(): Void = ()
EOF
expect_check_err "n06a_rigid_eff" "$TMP_DIR/n06a_rigid_eff.sdr" "error\[(type|effect)\]"

cat > "$TMP_DIR/n06b_inst_eff.sdr" <<'EOF'
use sys.ffi.fnPtrTyped
use sys.gc.deref
effect Ask { def ask(): Int }
def __tramp(h: GCHandle (() -> Void)): Void = { let f = deref(h); f() }
def badCaller(): CFnPtr (GCHandle (() -> Void / e) -> Void / e) / e = fnPtrTyped(__tramp)
def main(): Void = {
    let _fp: CFnPtr (GCHandle (() -> Void / Ask) -> Void / Ask) = match badCaller() { effect Ask.ask() -> resume(1) };
    ()
}
EOF
expect_check_err "n06b_inst_eff" "$TMP_DIR/n06b_inst_eff.sdr" "error\[(type|effect)\]"

# 4g. Attempting to pass an effectful closure into a typed CFnPtr trampoline call
cat > "$TMP_DIR/n07_pass_eff_closure.sdr" <<'EOF'
use sys.ffi.fnPtrTyped
use sys.gc.{pin, deref}
effect Ask { def ask(): Int }
extern ptr def call_t(fp: CFnPtr (GCHandle (() -> Void) -> Void), h: GCHandle (() -> Void)): Void
def __tramp(h: GCHandle (() -> Void)): Void = { let f = deref(h); f() }
def bad(): Void / Ask = call_t(fnPtrTyped(__tramp), pin(() -> { let _ = Ask.ask(); () }))
def main(): Void = ()
EOF
expect_check_err "n07_pass_eff_closure" "$TMP_DIR/n07_pass_eff_closure.sdr" "error\[(type|effect)\]"

# 4h. True KStar value-type polymorphism must still be rejected
cat > "$TMP_DIR/n08_value_poly.sdr" <<'EOF'
use sys.ffi.fnPtrTyped
def polyId(x: a): a = x
def main(): Void = { let _ = fnPtrTyped(polyId); () }
EOF
expect_check_err "n08_value_poly" "$TMP_DIR/n08_value_poly.sdr" "error\[type\].*monomorphic"

# 4i. Mixed KStar + KEff polymorphism must still be rejected
cat > "$TMP_DIR/n09_mixed_poly.sdr" <<'EOF'
use sys.ffi.fnPtrTyped
use sys.gc.deref
def polyTramp(h: GCHandle (a -> Void), x: a): Void = { let f = deref(h); f(x) }
def main(): Void = { let _ = fnPtrTyped(polyTramp); () }
EOF
expect_check_err "n09_mixed_poly" "$TMP_DIR/n09_mixed_poly.sdr" "error\[type\].*monomorphic"

# 4j. Parameterized effect with KStar type parameter must be rejected
cat > "$TMP_DIR/n10_param_eff_kstar.sdr" <<'EOF'
use sys.ffi.fnPtrTyped
effect ParamEff a { def emit(x: a): Void }
def polyParamEff(f: () -> Void / ParamEff a): Void / ParamEff a = f()
def main(): Void = { let _ = fnPtrTyped(polyParamEff); () }
EOF
expect_check_err "n10_param_eff_kstar" "$TMP_DIR/n10_param_eff_kstar.sdr" "error\[(type|effect)\]"

# 4k. `extern` export performing an unhandled effect must be rejected
cat > "$TMP_DIR/n11_extern_export_eff.sdr" <<'EOF'
effect Ask { def ask(): Int }
extern def bad_exp(): Void = { let _ = Ask.ask(); () }
def main(): Void = ()
EOF
expect_check_err "n11_extern_export_eff" "$TMP_DIR/n11_extern_export_eff.sdr" "error\[effect\]"

# 4l. `extern init` performing an unhandled effect or declaring an explicit effect must be rejected
cat > "$TMP_DIR/n12_extern_init_eff.sdr" <<'EOF'
effect Ask { def ask(): Int }
extern init def bad_init(): Void = { let _ = Ask.ask(); () }
def main(): Void = ()
EOF
expect_check_err "n12_extern_init_eff" "$TMP_DIR/n12_extern_init_eff.sdr" "error\[effect\]"

cat > "$TMP_DIR/n12b_extern_init_explicit_eff.sdr" <<'EOF'
effect Ask { def ask(): Int }
extern init def bad_init(): Void / Ask = { let _ = Ask.ask(); () }
def main(): Void = ()
EOF
expect_check_err "n12b_extern_init_explicit_eff" "$TMP_DIR/n12b_extern_init_explicit_eff.sdr" "error\[effect\].*'extern' export/init function"

# 4m. `extern` import with effect row must be rejected
cat > "$TMP_DIR/n13_extern_import_eff.sdr" <<'EOF'
effect Ask { def ask(): Int }
extern "c_bad" def c_bad(): Void / Ask
def main(): Void = ()
EOF
expect_check_err "n13_extern_import_eff" "$TMP_DIR/n13_extern_import_eff.sdr" "error\[(syntax|effect)\]"

# 4n. `extern ptr` with effectful CFnPtr must be rejected
cat > "$TMP_DIR/n14_extern_ptr_eff.sdr" <<'EOF'
effect Ask { def ask(): Int }
extern ptr def bad_ep(fp: CFnPtr (() -> Void / Ask)): Void
def main(): Void = ()
EOF
expect_check_err "n14_extern_ptr_eff" "$TMP_DIR/n14_extern_ptr_eff.sdr" "error\[effect\].*'extern ptr' declaration"

# 4o. `extern ptr` CFnPtr inner arrow effect mismatch must be rejected
cat > "$TMP_DIR/n15_extern_ptr_inner_mismatch.sdr" <<'EOF'
effect Ask { def ask(): Int }
extern ptr def bad_ep2(fp: CFnPtr ((() -> Void / Ask) -> Void), f: () -> Void): Void
def main(): Void = ()
EOF
expect_check_err "n15_extern_ptr_inner_mismatch" "$TMP_DIR/n15_extern_ptr_inner_mismatch.sdr" "error\[type\].*does not match"

# 4p. CFnPtr invariance must NOT be weakened: `{Ask, Log}` must not unify with `Ask`
cat > "$TMP_DIR/n16_cfnptr_invariant_row_mismatch.sdr" <<'EOF'
use sys.ffi.fnPtrTyped
effect Ask { def ask(): Int }
effect Log { def log(): Int }
extern ptr def invoke(fp: CFnPtr ((() -> Int / Ask) -> Int), f: () -> Int / Ask): Int
def handled(f: () -> Int / {Ask, Log}): Int =
    match f() {
        effect Ask.ask() -> resume(12),
        effect Log.log() -> resume(30),
    }
def main(): Void = { let _ = invoke(fnPtrTyped(handled), () -> Ask.ask()); () }
EOF
expect_check_err "n16_cfnptr_invariant_row_mismatch" "$TMP_DIR/n16_cfnptr_invariant_row_mismatch.sdr" "error\[type\]"

# 4q. Parameterized effect with KStar type var (`Emit a`) must still be rejected as value-polymorphic
cat > "$TMP_DIR/n17_param_eff_val_var.sdr" <<'EOF'
use sys.ffi.fnPtrTyped
effect Emit a { def emit(x: a): Void }
def t(f: () -> Void / Emit a): Void / {} = match f() { effect Emit.emit(_) -> resume(()) }
def main(): Void = { let _ = fnPtrTyped(t); () }
EOF
expect_check_err "n17_param_eff_val_var" "$TMP_DIR/n17_param_eff_val_var.sdr" "error\[type\].*monomorphic"

# 4r. Value-polymorphic `def poly(x: e): e` with same-named caller local `let v: e = true` must still be rejected
cat > "$TMP_DIR/n18_value_poly_same_name_local.sdr" <<'EOF'
use sys.ffi.fnPtrTyped
def poly(x: e): e = x
def main(): Void = { let v: e = true; let _ = (v, fnPtrTyped(poly)); () }
EOF
expect_check_err "n18_value_poly_same_name_local" "$TMP_DIR/n18_value_poly_same_name_local.sdr" "error\[type\].*monomorphic"

# 4s. R2 P1-1 regressions: `{Emit Int | e} ~ {Log | f}` + `e ~ {Log, Emit Bool}` must be rejected in BOTH tuple orders
cat > "$TMP_DIR/n19a_r2_p1_1_param_conflict_orig.sdr" <<'EOF'
effect Log { def log(): Int }
effect Emit a { def emit(x: a): Void }
def pairSame(a: x, b: x): (x, x) = (a, b)
def mka(): (Option (CFnPtr ((() -> Int / {Emit Int | e}) -> Int)), Option (CFnPtr ((() -> Int / e) -> Int))) = (None, None)
def mkb(): (Option (CFnPtr ((() -> Int / {Log | f}) -> Int)), Option (CFnPtr ((() -> Int / {Log, Emit Bool}) -> Int))) = (None, None)
def main(): Void = { let _ = pairSame(mka(), mkb()); () }
EOF
expect_check_err "n19a_r2_p1_1_param_conflict_orig" "$TMP_DIR/n19a_r2_p1_1_param_conflict_orig.sdr" "error\[type\]"

cat > "$TMP_DIR/n19b_r2_p1_1_param_conflict_swapped.sdr" <<'EOF'
effect Log { def log(): Int }
effect Emit a { def emit(x: a): Void }
def pairSame(a: x, b: x): (x, x) = (a, b)
def mka(): (Option (CFnPtr ((() -> Int / e) -> Int)), Option (CFnPtr ((() -> Int / {Emit Int | e}) -> Int))) = (None, None)
def mkb(): (Option (CFnPtr ((() -> Int / {Log, Emit Bool}) -> Int)), Option (CFnPtr ((() -> Int / {Log | f}) -> Int))) = (None, None)
def main(): Void = { let _ = pairSame(mka(), mkb()); () }
EOF
expect_check_err "n19b_r2_p1_1_param_conflict_swapped" "$TMP_DIR/n19b_r2_p1_1_param_conflict_swapped.sdr" "error\[type\]"

# Common parameterized effect label with conflicting type arguments (`Emit Int` vs `Emit Bool`) must be rejected
cat > "$TMP_DIR/n19c_common_param_eff_arg_mismatch.sdr" <<'EOF'
effect Ask { def ask(): Int }
effect Emit a { def emit(x: a): Void }
def pairSame(a: x, b: x): (x, x) = (a, b)
def bad(c1: Cell (() -> Int / {Emit Int, Ask}), c2: Cell (() -> Int / {Ask, Emit Bool})): Void = {
    let _ = pairSame(c1, c2);
    ()
}
def main(): Void = ()
EOF
expect_check_err "n19c_common_param_eff_arg_mismatch" "$TMP_DIR/n19c_common_param_eff_arg_mismatch.sdr" "error\[type\]"

# 4t. R2 P1-2 & Scope Fence: generic dual open row unification (`{Ask | e} ~ {Log | f}`) is explicitly rejected (no eager common tail)
cat > "$TMP_DIR/n20a_r2_p1_2_open_first_rejected.sdr" <<'EOF'
effect Ask { def ask(): Int }
effect Log { def log(): Int }
def pairSame(a: x, b: x): (x, x) = (a, b)
def mka(): (Option (CFnPtr ((() -> Int / {Ask | e}) -> Int)), Option (CFnPtr ((() -> Int / e) -> Int)), Option (CFnPtr ((() -> Int / {Ask, Log}) -> Int))) = (None, None, None)
def mkb(): (Option (CFnPtr ((() -> Int / {Log | f}) -> Int)), Option (CFnPtr ((() -> Int / {Ask, Log}) -> Int)), Option (CFnPtr ((() -> Int / f) -> Int))) = (None, None, None)
def main(): Void = { let _ = pairSame(mka(), mkb()); () }
EOF
expect_check_err "n20a_r2_p1_2_open_first_rejected" "$TMP_DIR/n20a_r2_p1_2_open_first_rejected.sdr" "error\[type\]"

cat > "$TMP_DIR/n20b_dual_open_same_tail.sdr" <<'EOF'
effect Ask { def ask(): Int }
effect Log { def log(n: Int): Void }
def pairSame(a: x, b: x): (x, x) = (a, b)
def badSameTail(c1: Cell (() -> Int / {Ask | e}), c2: Cell (() -> Int / {Log | e})): Int = {
    let _ = pairSame(c1, c2);
    0
}
def main(): Void = ()
EOF
expect_check_err "n20b_dual_open_same_tail" "$TMP_DIR/n20b_dual_open_same_tail.sdr" "error\[type\]"

cat > "$TMP_DIR/n20c_dual_open_distinct_tails.sdr" <<'EOF'
effect Ask { def ask(): Int }
effect Log { def log(n: Int): Void }
def pairSame(a: x, b: x): (x, x) = (a, b)
def mkAskCell(): Cell (() -> Int / {Ask | e}) = cell (() -> Ask.ask())
def mkLogCell(): Cell (() -> Int / {Log | e}) = cell (() -> { Log.log(1); 2 })
def bad(): Int / {Ask, Log} = {
    let (c1, c2) = pairSame(mkAskCell(), mkLogCell());
    (@c1)() + (@c2)()
}
def main(): Void = ()
EOF
expect_check_err "n20c_dual_open_distinct_tails" "$TMP_DIR/n20c_dual_open_distinct_tails.sdr" "error\[type\]"

# 4u. Multiple row tail variables are rejected at parse time (at most one row tail variable)
cat > "$TMP_DIR/n21_multi_tail_row.sdr" <<'EOF'
effect Ask { def ask(): Int }
def badMultiTail(f: () -> Int / {Ask, e1 | e2}): Int / {Ask | e2} = f()
def main(): Void = ()
EOF
expect_check_err "n21_multi_tail_row" "$TMP_DIR/n21_multi_tail_row.sdr" "error\[syntax\]"

# 4v. Cross-kind isolation: `Void` (`KStar`) and `{}` / `$EffEmpty` (`KEff`) must never unify
cat > "$TMP_DIR/n22_cross_kind_void_in_eff_row.sdr" <<'EOF'
def bad(): Int / Void = 1
def main(): Void = ()
EOF
expect_check_err "n22_cross_kind_void_in_eff_row" "$TMP_DIR/n22_cross_kind_void_in_eff_row.sdr" "error\[(syntax|type)\]"

cat > "$TMP_DIR/n23_cross_kind_void_in_keff.sdr" <<'EOF'
data EffBox e { f: () -> Int / e }
def bad(b: EffBox Void): Void = ()
def main(): Void = ()
EOF
expect_check_err "n23_cross_kind_void_in_keff" "$TMP_DIR/n23_cross_kind_void_in_keff.sdr" "error\[type\].*[Kk]ind"

cat > "$TMP_DIR/n24_cross_kind_effempty_alias.sdr" <<'EOF'
type PureRow = {}
def bad(x: PureRow): Void = x
def main(): Void = ()
EOF
expect_check_err "n24_cross_kind_effempty_alias" "$TMP_DIR/n24_cross_kind_effempty_alias.sdr" "error\[(syntax|type)\]"

cat > "$TMP_DIR/n25_cross_kind_void_vs_effempty_hkt.sdr" <<'EOF'
data EffBox e { f: () -> Int / e }
def pairSame(a: x, b: x): (x, x) = (a, b)
def bad(a: EffBox {}, b: EffBox Void): Void = { let _ = pairSame(a, b); () }
def main(): Void = ()
EOF
expect_check_err "n25_cross_kind_void_vs_effempty_hkt" "$TMP_DIR/n25_cross_kind_void_vs_effempty_hkt.sdr" "error\[type\]"

cat > "$TMP_DIR/n26_cross_kind_shared_tyvar.sdr" <<'EOF'
def bad(x: a, f: () -> Int / a): Void = ()
def main(): Void = ()
EOF
expect_check_err "n26_cross_kind_shared_tyvar" "$TMP_DIR/n26_cross_kind_shared_tyvar.sdr" "error\[type\].*[Kk]ind"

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

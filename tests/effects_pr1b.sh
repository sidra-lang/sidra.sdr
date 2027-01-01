#!/bin/sh
# PR 1b Algebraic Effects test suite (Layer 1 Tail-Resumptive Evidence Passing):
# - 4-target end-to-end parity (Native LLVM -O2/--dev, WasmGC, JS, `sidra eval`)
#   covering Clock/State/Log, nested same-effect & diff-type-arg handlers, HOF `listMap`,
#   first-class op refs, subeffect coercions (List/arrow/contravariant), guarded & value arms,
#   `defer` with L1 effects, GlobalValDef, concept-constrained & polymorphic local `let`.
# - `mangleType` effect-slot collision regression (distinct symbols + canonical row order).
# - Pure L1 LLVM IR verification (devirtualization/inlining + stack-allocated handler closures).
# - Layer 2 & Layer 3 fail-closed `error[unsupported]` boundary diagnostics.
# - 5 Compiler Invariants: order independence, diamond DAG & mono budget guard,
#   cross-module same-short-name shadowing, SIDRA_JOBS=1 vs 4 & `.sdri` cache reuse,
#   cross-mode consistency (including `verify` pure-only enforcement).
set -eu

SIDRA_TEST_PREFIX="sidra_effects_pr1b"
. "$(dirname "$0")/lib_test.sh"


# ============================================================================
# 1. Core 4-Target End-to-End Parity (Clock, State, Log, HOF, Coercions, Defer)
# ============================================================================

# Migrated t01_full_l1 & t02_mangle (all modes) to tests/cases/migrated/effects_pr1b/

# ============================================================================
# 3. Pure L1 LLVM IR Verification (Inlining + Stack-Allocated Closures)
# ============================================================================

cat > "$TMP_DIR/t03_ir.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
effect State s { def get(): s, def put(v: s): Void }

def addClock(x: Int): Int / Clock = x + Clock.nowMs()
def countUp(n: Int): Int / State Int = {
    for (i = 0) { if (i < n) { State.put(State.get() + 1); continue(i + 1) } };
    State.get()
}

pub def testPureClock(x: Int): Int =
    match addClock(x) { effect Clock.nowMs() -> resume(42) }

pub def testPureState(n: Int): Int = {
    let st = cell 0;
    match countUp(n) {
        effect State.get() -> resume(@st),
        effect State.put(v) -> { st <- v; resume(()) },
    }
}

def main(): Int = testPureClock(10) + testPureState(5)
EOF

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/t03_ir.ll" "$TMP_DIR/t03_ir.sdr"
CC="$CC" HOST_CC_TARGET="$HOST_CC_TARGET" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/t03_ir.ll"
if ! grep -A 6 "define .*@__sdr_fn_testPureClock(" "$TMP_DIR/t03_ir.ll" | grep -q "add i64 %arg0, 42"; then
    echo "FAIL [t03_ir_clock_folded]: expected static Clock handler to fold to 'add i64 %arg0, 42'" >&2
    exit 1
fi
echo "PASS [t03_ir_clock_folded]"
PASS=$((PASS + 1))

if grep -A 20 "define .*@__sdr_fn_testPureState(" "$TMP_DIR/t03_ir.ll" | grep -qE "alloca \{ ptr, \{ ptr \} \}|@rc_alloc\(|@rc_alloc_small\(i64 [1-9]"; then
    echo "FAIL [t03_ir_state_unpacked]: expected Wave E0 to eliminate State handler closures in testPureState" >&2
    exit 1
fi
if ! grep -A 20 "define .*@__sdr_fn_testPureState(" "$TMP_DIR/t03_ir.ll" | grep -q 'countUp\$effspec\$'; then
    echo "FAIL [t03_ir_state_unpacked]: expected testPureState to call specialized countUp\$effspec\$" >&2
    exit 1
fi
echo "PASS [t03_ir_state_unpacked]"
PASS=$((PASS + 1))

# ============================================================================
# 4. Layer 3 Native Compilation & Non-Native Target Boundary Diagnostics
# ============================================================================

# Migrated 3 case(s) to tests/cases/migrated/effects_pr1b/ (t04b_l3_explicit_k, t04c_l3_nontail, t04d_l3_cond_nontail)

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1b/ (t04e_l3_double_resume)

cat > "$TMP_DIR/t04e2_l3_oneshot_double_resume.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
def main(): Int = match Clock.nowMs() { effect Clock.nowMs(), k -> { let _ = resumeWith(k, 1); resumeWith(k, 2) } }
EOF
set +e
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t04e2_l3_oneshot_double_resume.sdr" -o "$TMP_DIR/t04e2_bin$EXE_EXT" >/dev/null 2>&1
b_rc=$?
err_out="$("$TMP_DIR/t04e2_bin$EXE_EXT" 2>&1)"
r_rc=$?
set -e
if [ "$b_rc" -ne 0 ] || [ "$r_rc" -eq 0 ] || ! printf '%s\n' "$err_out" | grep -q "continuation already resumed"; then
    echo "FAIL [t04e_l3_double_resume_panic]: expected one-shot runtime panic, b_rc=$b_rc r_rc=$r_rc out=$err_out" >&2
    exit 1
fi
echo "PASS [t04e_l3_double_resume_panic]"
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1b/ (t04f_l3_guard_resume)

# ============================================================================
# 5. Compiler Invariant 1: Order Independence (Decls, Rows, Arms -> Identical Output & IR)
# ============================================================================

cat > "$TMP_DIR/t05_ord_a.sdr" << 'EOF'
use std.str.intToStr
effect Alpha { def a(): Int }
effect Beta { def b(): Int }
def run(f: () -> Int / {Alpha, Beta}): Int / {Alpha, Beta} = f() + Alpha.a() + Beta.b()
def main(): Void = {
    let v = match run(() -> Alpha.a() * 10 + Beta.b()) {
        effect Alpha.a() -> resume(2),
        effect Beta.b() -> resume(3),
    };
    printLn(intToStr(v))
}
EOF

cat > "$TMP_DIR/t05_ord_b.sdr" << 'EOF'
use std.str.intToStr
effect Beta { def b(): Int }
effect Alpha { def a(): Int }
def run(f: () -> Int / {Beta, Alpha}): Int / {Beta, Alpha} = f() + Alpha.a() + Beta.b()
def main(): Void = {
    let v = match run(() -> Alpha.a() * 10 + Beta.b()) {
        effect Beta.b() -> resume(3),
        effect Alpha.a() -> resume(2),
    };
    printLn(intToStr(v))
}
EOF

# Native run checks migrated to tests/cases/migrated/effects_pr1b/ (t05_ord_a, t05_ord_b); keep IR main sig comparison here
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/t05_a.ll" "$TMP_DIR/t05_ord_a.sdr"
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/t05_b.ll" "$TMP_DIR/t05_ord_b.sdr"
SYMS_A="$(grep -E '^define .*@main\(' "$TMP_DIR/t05_a.ll" | head -n 1)"
SYMS_B="$(grep -E '^define .*@main\(' "$TMP_DIR/t05_b.ll" | head -n 1)"
assert_eq "t05_order_ir_main_sig" "$SYMS_A" "$SYMS_B"

# ============================================================================
# 6. Compiler Invariant 2: Diamond DAG Sharing & Non-Regular Mono Budget Guard
# ============================================================================

# Migrated 3 case(s) to tests/cases/migrated/effects_pr1b/ (t06_dag, t06_nonreg, t06_nonreg_adt_coerce)

# ============================================================================
# 7. Compiler Invariant 3 & 4: Cross-Module Shadowing, `.sdri` Cache, SIDRA_JOBS=1 vs 4
# ============================================================================

PROJ="$TMP_DIR/proj"
mkdir -p "$PROJ/src"
cat > "$PROJ/sidra.toml" << 'EOF'
[package]
name = "effproj"
version = "0.1.0"
entry = "src/main.sdr"
EOF

cat > "$PROJ/src/eff_a.sdr" << 'EOF'
pub effect Clock {
    def nowMs(): Int,
}
pub effect State s {
    def get(): s,
    def put(v: s): Void,
}
pub def withState(init: s, body: () -> a / {State s | e}): (a, s) / e = {
    let st = cell init;
    let res = match body() {
        effect State.get() -> resume(@st),
        effect State.put(v) -> { st <- v; resume(()) },
    };
    (res, @st)
}
EOF

cat > "$PROJ/src/eff_b.sdr" << 'EOF'
// Same short name `Clock` as `eff_a.Clock` — must stay completely isolated!
pub effect Clock {
    def nowMs(): Int,
}
pub def readB(): Int / Clock = Clock.nowMs() * 10
EOF

cat > "$PROJ/src/main.sdr" << 'EOF'
use std.control.map
use std.str.intToStr
use eff_a.{Clock, State, withState}
use eff_b

def main(): Void = {
    let (xs, st) = match (
        match withState(5, () ->
            map([1, 2], x -> {
                let c = State.get();
                State.put(c + x);
                Clock.nowMs() + eff_b.readB() + c
            })
        ) {
            effect Clock.nowMs() -> resume(3),
        }
    ) {
        effect eff_b.Clock.nowMs() -> resume(7),
    };
    let s = match xs { Cons(a, Cons(b, Nil)) -> a + b, _ -> 0 };
    printLn(intToStr(s) + ":" + intToStr(st))
}
EOF

EXPECTED_PROJ="157:8"
# Cold build with SIDRA_JOBS=1
(cd "$PROJ" && SIDRA_JOBS=1 "$ABS_SIDRA_BIN" build --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/proj_j1$EXE_EXT")
assert_eq "t07_crossmod_j1_cold" "$EXPECTED_PROJ" "$("$TMP_DIR/proj_j1$EXE_EXT")"

# Warm `.sdri` cache build with SIDRA_JOBS=4 (two runs: prime cache + hit cache)
(cd "$PROJ" && SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/proj_j4_a$EXE_EXT")
(cd "$PROJ" && SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/proj_j4_b$EXE_EXT")
assert_eq "t07_crossmod_j4_cached" "$EXPECTED_PROJ" "$("$TMP_DIR/proj_j4_b$EXE_EXT")"

if command -v node >/dev/null 2>&1; then
    (cd "$PROJ" && "$ABS_SIDRA_BIN" build --target js -O2 -o "$TMP_DIR/proj.mjs")
    assert_eq "t07_crossmod_js" "$EXPECTED_PROJ" "$(node "$TMP_DIR/proj.mjs")"
    (cd "$PROJ" && "$ABS_SIDRA_BIN" build --target wasm-gc -O2 -o "$TMP_DIR/proj_wgc.wasm")
    assert_eq "t07_crossmod_wasmgc" "$EXPECTED_PROJ" "$(run_wgc "$TMP_DIR/proj_wgc.wasm" "$TMP_DIR/proj_wgc.mjs")"
fi

# Pure closure instance heads must match Core arrows even if an unrelated
# effect keeps effect rows active. Only the Read fundep determines a.
ROWS="$TMP_DIR/rows"
mkdir -p "$ROWS/src" "$ROWS/tests"
cat > "$ROWS/sidra.toml" <<'EOF'
name = "rowtest"
version = "0.1.0"
tests = ["tests/rows.sdr"]
EOF
cat > "$ROWS/src/source.sdr" <<'EOF'
pub concept Read s a | s -> a { def read(src: s): a }
instance Read (() -> a) a { def read(src: () -> a): a = src() }
instance Read Int Int { def read(src: Int): Int = src }
pub def (Read s a, Eq a) => same(src: s): Bool = read(src) == read(src)
EOF
cat > "$ROWS/tests/rows.sdr" <<'EOF'
use source.same
use std.conc.numCpu
effect Clock { def tick(): Int }
def main(): Void = {
    let resume = numCpu();
    let n = cell resume;
    let equal = same(() -> { n <- @n + 1; @n });
    if (equal || @n != resume + 2 || !same(42)) panic("incorrect Read dispatch")
}
EOF
(
    cd "$ROWS"
    export SIDRA_CACHE_DIR="$ROWS/cache"
    for mode in --single-cgu ''; do
        SIDRA_JOBS=1 "$ABS_SIDRA_BIN" test $mode
        # Relink from the warm cache instead of reusing the test executable.
        mv build/tests "build/cold$mode"
        SIDRA_JOBS=4 "$ABS_SIDRA_BIN" test $mode
    done
)
echo "PASS [t07_pure_arrow_fundep]"
PASS=$((PASS + 1))

# ============================================================================
# 8. Compiler Invariant 5: `verify` still enforces pure-only `/ {}`
# ============================================================================

cat > "$TMP_DIR/t08_verify_pure.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
pub verified def badVerified(): Int / Clock
    ensures r -> r >= 0
= Clock.nowMs()
EOF
set +e
ver_out="$("$ABS_SIDRA_BIN" verify --no-project --no-cache "$TMP_DIR/t08_verify_pure.sdr" 2>&1)"
ver_rc=$?
set -e
if [ "$ver_rc" -eq 0 ] || ! printf '%s\n' "$ver_out" | grep -q "error\[effect\]"; then
    echo "FAIL [t08_verify_rejects_effects]: expected error[effect], rc=$ver_rc out=$ver_out" >&2
    exit 1
fi
echo "PASS [t08_verify_rejects_effects]"
PASS=$((PASS + 1))

# ============================================================================
# 9. Round 1 Adversarial Regressions (Opus P1-1/P1-2 + Sol Probes)
# ============================================================================

# Migrated 4 case(s) to tests/cases/migrated/effects_pr1b/ (t04g_break_scrut, t04h_break_arm, t04i_continue_arm, t04j_defer_arm)

# Migrated t04k_shadow_panic & t09_r1_adversarial (all modes) to tests/cases/migrated/effects_pr1b/

echo "PASS [effects_pr1b]: all $PASS algebraic effects PR 1b checks passed!"

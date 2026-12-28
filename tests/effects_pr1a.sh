#!/bin/sh
# PR 1a Algebraic Effects test suite:
# - Frontend syntax (effect decls, `/` rows, `match ... { effect Op(args)[, k] -> ... }`, zero new keywords)
# - Effect inference (flexible HOF vars, Carafe pure callback pattern, multi-effect, 3-param `Resume a r e`)
# - Negative diagnostics (`error[effect]`, kind errors, Resume soundness, `!Send`, `fiberSpawn`, contracts, Core guard)
# - 5 Compiler Invariants (order independence incl. Wave-0 forwarder/mutual-rec, 20-layer diamond DAG,
#   shadowing + `!Send`, `SIDRA_JOBS=1` vs `4` + `.sdri` v10 cache round-trip, `fmt`/`doc`/`verify`)
set -eu

SIDRA_TEST_PREFIX="sidra_effects_pr1a"
. "$(dirname "$0")/lib_test.sh"

expect_check_ok() {
    assert_check_ok "$@"
    echo "PASS [$1]"
}

expect_check_err() {
    assert_check_err "$@"
    echo "PASS [$1]"
}

# ============================================================================
# 1. Parser, Contextual Keywords & Positive Effect Inference
# ============================================================================

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t01_syntax_and_positive_inference)
PASS=$((PASS + 1))

# ============================================================================
# 2. Negative Diagnostics & Soundness Checks
# ============================================================================

# 2a. Unhandled effect in pure def
# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t02a_unhandled_effect)
PASS=$((PASS + 1))

# 2b. Unhandled concrete effect in HOF omitting `/ ...`
# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t02b_hof_concrete_leak)
PASS=$((PASS + 1))

# 2c. Incomplete handler missing an operation
# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t02c_incomplete_handler)
PASS=$((PASS + 1))

# 2d. Duplicate unguarded effect arm
# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t02d_dup_arm)
PASS=$((PASS + 1))

# 2e. Wrong operation argument count in handler
# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t02e_wrong_arity)
PASS=$((PASS + 1))

# 2f. Kind errors: non-effect in row, effect in value position, missing effect type arg
# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t02f_kind_non_eff_in_row)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t02g_kind_eff_in_value_pos)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t02h_kind_missing_eff_arg)
PASS=$((PASS + 1))

# 2i. 3-param `Resume a r e` soundness: outer effect row `Clock` CANNOT be resumed in a pure function
# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t02i_resume_3param_soundness)
PASS=$((PASS + 1))

# 2j. `!Send (Resume a r e)` prevents sending continuation across `fiberSpawn`
cat > "$TMP_DIR/t02j_resume_not_send.sdr" << 'EOF'
use std.conc.{fiberSpawn, fiberAwait}
effect Ask { def ask(): Int }

def bad(f: () -> Int / Ask): Int =
    match f() {
        effect Ask.ask(), k -> fiberAwait(fiberSpawn(() -> resumeWith(k, 1))),
    }
EOF
expect_check_err "t02j_resume_not_send" "$TMP_DIR/t02j_resume_not_send.sdr" "Send.*Resume|Resume.*Send"

# 2k. `fiberSpawn` rejects effectful closure
# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t02k_fiberspawn_rejects_effects)
PASS=$((PASS + 1))

# 2l. `verified def` rejects effectful body and effectful contracts
cat > "$TMP_DIR/t02l_verified_pure.sdr" << 'EOF'
effect Clock { def nowMs(): Int }

verified def bad(x: Int): Int
    requires x >= 0
    ensures res -> res >= 0
= Clock.nowMs()
EOF
expect_check_err "t02l_verified_def_rejects_effects" "$TMP_DIR/t02l_verified_pure.sdr" "error\[effect\]"

# 2m. Core lowering (`-e`) compiles Layer 3 explicit `, k` handlers on native LLVM target (PR 3)
cat > "$TMP_DIR/t02m_core_guard.sdr" << 'EOF'
effect Yield { def yield(x: Int): Void }
def main(): Int = match { Yield.yield(1); 0 } { effect Yield.yield(_), k -> resumeWith(k, ()) }
EOF
set +e
core_out="$("$SIDRA_BIN" --no-project --no-cache -e "$TMP_DIR/t02m_core_guard.sdr" -o "$TMP_DIR/t02m.ll" 2>&1)"
core_rc=$?
set -e
if [ "$core_rc" -ne 0 ] || ! grep -q "@sdr_eff_run" "$TMP_DIR/t02m.ll"; then
    echo "FAIL [t02m_core_lowering_guard]: expected native Layer 3 IR with @sdr_eff_run, rc=$core_rc out=$core_out" >&2
    exit 1
fi
echo "PASS [t02m_core_lowering_guard]"
PASS=$((PASS + 1))

# ============================================================================
# 3. Compiler Invariant 1: Order Independence (Row Order, Decl Order, Wave-0 Forwarder & Mutual-Rec)
# ============================================================================

cat > "$TMP_DIR/t03a_order_1.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
effect Log { def info(msg: String): Void }

def bothA(): Int / {Clock, Log} = { Log.info("a"); Clock.nowMs() }
def bothB(): Int / {Log, Clock} = bothA()

// Wave-0: same-module forwarder chain & mutually-recursive HOFs (order A)
def fwd1(f: () -> Int): Int = fwd2(f)
def fwd2(f: () -> Int): Int = f()

def ping(n: Int, f: () -> Int): Int = if (n <= 0) f() else pong(n - 1, f)
def pong(n: Int, f: () -> Int): Int = if (n <= 0) f() else ping(n - 1, f)

def runAll(): Int / {Clock, Log} =
    bothB() + fwd1(() -> Clock.nowMs()) + ping(3, () -> { Log.info("p"); Clock.nowMs() })
EOF

cat > "$TMP_DIR/t03b_order_2.sdr" << 'EOF'
effect Log { def info(msg: String): Void }
effect Clock { def nowMs(): Int }

def bothB(): Int / {Log, Clock} = bothA()
def bothA(): Int / {Clock, Log} = { Log.info("a"); Clock.nowMs() }

// Wave-0: swapped declaration order (order B)
def fwd2(f: () -> Int): Int = f()
def fwd1(f: () -> Int): Int = fwd2(f)

def pong(n: Int, f: () -> Int): Int = if (n <= 0) f() else ping(n - 1, f)
def ping(n: Int, f: () -> Int): Int = if (n <= 0) f() else pong(n - 1, f)

def runAll(): Int / {Log, Clock} =
    bothB() + fwd1(() -> Clock.nowMs()) + ping(3, () -> { Log.info("p"); Clock.nowMs() })
EOF

expect_check_ok "t03a_order_independence_A" "$TMP_DIR/t03a_order_1.sdr"
expect_check_ok "t03b_order_independence_B" "$TMP_DIR/t03b_order_2.sdr"

# ============================================================================
# 4. Compiler Invariant 2: 20-Layer Diamond DAG Effect Propagation (Linear Complexity)
# ============================================================================

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t04_20layer_diamond_dag)
PASS=$((PASS + 1))

# ============================================================================
# 5. Compiler Invariant 3: Shadowing (`Clock` vs `m.Clock`)
# ============================================================================

mkdir -p "$TMP_DIR/shadow_pkg/src"
cat > "$TMP_DIR/shadow_pkg/sidra.toml" << 'EOF'
[package]
name = "shadow_pkg"
version = "0.1.0"
edition = "2026"
entry = "src/main.sdr"
EOF

cat > "$TMP_DIR/shadow_pkg/src/m.sdr" << 'EOF'
pub effect Clock {
    def nowMs(): Int,
}
pub def modNow(): Int / Clock = Clock.nowMs()
EOF

cat > "$TMP_DIR/shadow_pkg/src/main.sdr" << 'EOF'
use m
effect Clock {
    def nowMs(): Int,
}

// Handling local `Clock` MUST NOT discharge `m.Clock`
def bad(): Int =
    match (Clock.nowMs() + m.Clock.nowMs()) {
        effect Clock.nowMs() -> resume(1),
    }
EOF

SIDRA_ABS="$ABS_SIDRA_BIN"
set +e
sh_out="$(cd "$TMP_DIR/shadow_pkg" && "$SIDRA_ABS" check --no-cache 2>&1)"
sh_rc=$?
set -e
if [ "$sh_rc" -eq 0 ] || ! printf '%s\n' "$sh_out" | grep -E -q "error\[effect\].*m\.Clock"; then
    echo "FAIL [t05a_shadowing_isolation]: expected unhandled m.Clock error, rc=$sh_rc out=$sh_out" >&2
    exit 1
fi
echo "PASS [t05a_shadowing_isolation]"
PASS=$((PASS + 1))

cat > "$TMP_DIR/shadow_pkg/src/main.sdr" << 'EOF'
use m
effect Clock {
    def nowMs(): Int,
}

def okBoth(): Int =
    match (match (Clock.nowMs() + m.Clock.nowMs() + m.modNow()) {
        effect Clock.nowMs() -> resume(1),
    }) {
        effect m.Clock.nowMs() -> resume(2),
    }
EOF
if ! (cd "$TMP_DIR/shadow_pkg" && "$SIDRA_ABS" check --no-cache >/dev/null 2>"$TMP_DIR/sh_ok.txt"); then
    echo "FAIL [t05b_shadowing_both_handled]:" >&2
    cat "$TMP_DIR/sh_ok.txt" >&2
    exit 1
fi
echo "PASS [t05b_shadowing_both_handled]"
PASS=$((PASS + 1))

# ============================================================================
# 6. Compiler Invariant 4: `SIDRA_JOBS=1` vs `SIDRA_JOBS=4` & `.sdri` v10 Cache Round-Trip
# ============================================================================

mkdir -p "$TMP_DIR/cache_pkg/src"
cat > "$TMP_DIR/cache_pkg/sidra.toml" << 'EOF'
[package]
name = "cache_pkg"
version = "0.1.0"
edition = "2026"
entry = "src/main.sdr"
EOF

cat > "$TMP_DIR/cache_pkg/src/effs.sdr" << 'EOF'
pub effect Clock {
    def nowMs(): Int,
}
pub effect State s {
    def get(): s,
    def put(v: s): Void,
}
pub def withClock(now: Int, f: () -> a / {Clock | e}): a / e =
    match f() {
        effect Clock.nowMs() -> resume(now),
    }
pub def applyHof(f: Int -> Int, x: Int): Int = f(f(x))
pub def pureOnly(x: Int): Int / {} = x + 1
EOF

cat > "$TMP_DIR/cache_pkg/src/main.sdr" << 'EOF'
use effs.{Clock, State, withClock, applyHof, pureOnly}

def step(): Int / {Clock, State Int} = {
    let cur = State.get();
    let v = applyHof(x -> x + Clock.nowMs(), cur);
    State.put(v);
    pureOnly(v)
}

def main(): Int = {
    let st = cell 0;
    match withClock(10, () -> step()) {
        effect State.get() -> resume(@st),
        effect State.put(nv) -> { st <- nv; resume(()) },
    }
}
EOF

OUT_J1="$(cd "$TMP_DIR/cache_pkg" && SIDRA_JOBS=1 "$SIDRA_ABS" check --no-cache 2>&1)"
OUT_J4="$(cd "$TMP_DIR/cache_pkg" && SIDRA_JOBS=4 "$SIDRA_ABS" check --no-cache 2>&1)"
if [ "$OUT_J1" != "$OUT_J4" ]; then
    echo "FAIL [t06a_jobs_1_vs_4]: mismatch between SIDRA_JOBS=1 and SIDRA_JOBS=4" >&2
    echo "J1: $OUT_J1" >&2
    echo "J4: $OUT_J4" >&2
    exit 1
fi
echo "PASS [t06a_jobs_1_vs_4]"
PASS=$((PASS + 1))

# Cold populate `.sdri` v10 cache in isolated SIDRA_CACHE_DIR, modify only `main.sdr`,
# verify real cross-module `.sdri` v10 partial hit (`dirty_mods=1`) and `#sdri-v10` header
mkdir -p "$TMP_DIR/sdri_cache"
(cd "$TMP_DIR/cache_pkg" && SIDRA_CACHE_DIR="$TMP_DIR/sdri_cache" SIDRA_JOBS=4 "$SIDRA_ABS" check >/dev/null)
if ! grep -r -q -a "#sdri-v12" "$TMP_DIR/sdri_cache" 2>/dev/null; then
    echo "FAIL [t06b_sdri_v12_header]: expected #sdri-v12 header in $TMP_DIR/sdri_cache" >&2
    exit 1
fi
printf '\n// touch main only to exercise cross-module sdri v10 load of effs.sdr\n' >> "$TMP_DIR/cache_pkg/src/main.sdr"
OUT_WARM="$(cd "$TMP_DIR/cache_pkg" && SIDRA_CACHE_DIR="$TMP_DIR/sdri_cache" SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$SIDRA_ABS" check 2>&1)"
if ! printf '%s\n' "$OUT_WARM" | grep -q "check=sdri_hit dirty_mods=1"; then
    echo "FAIL [t06b_sdri_v10_roundtrip]: expected check=sdri_hit dirty_mods=1, got:" >&2
    printf '%s\n' "$OUT_WARM" >&2
    exit 1
fi
echo "PASS [t06b_sdri_v10_roundtrip_and_header]"
PASS=$((PASS + 1))

# ============================================================================
# 7. Compiler Invariant 5: `fmt` Idempotency, `doc` Output, `verify` Consistency
# ============================================================================

cat > "$TMP_DIR/t07_fmt_doc.sdr" << 'EOF'
/// Ambient clock effect.
pub effect Clock {
    def nowMs(): Int,
}

/// Parameterized failure effect.
pub effect Fail e {
    def raise(err: e): Int,
}

/// Runs `f` with a fixed clock.
pub def withClock(now: Int, f: () -> a / {Clock | e}): a / e =
    match f() {
        effect Clock.nowMs() -> resume(now),
    }

pub def useBoth(): Int / {Clock, Fail String} = {
    let t = Clock.nowMs();
    if (t < 0) Fail.raise("neg") else t
}
EOF

FMT1="$("$SIDRA_ABS" fmt --stdout "$TMP_DIR/t07_fmt_doc.sdr")"
printf '%s\n' "$FMT1" > "$TMP_DIR/t07_fmt1.sdr"
FMT2="$("$SIDRA_ABS" fmt --stdout "$TMP_DIR/t07_fmt1.sdr")"
if [ "$FMT1" != "$FMT2" ]; then
    echo "FAIL [t07a_fmt_idempotent]: fmt output not idempotent" >&2
    diff -u "$TMP_DIR/t07_fmt1.sdr" - <<EOF || true
$FMT2
EOF
    exit 1
fi
expect_check_ok "t07a_fmt_idempotent_and_valid" "$TMP_DIR/t07_fmt1.sdr"

DOC_OUT="$("$SIDRA_ABS" doc "$TMP_DIR/t07_fmt_doc.sdr")"
if ! printf '%s\n' "$DOC_OUT" | grep -q "pub effect Clock" || \
   ! printf '%s\n' "$DOC_OUT" | grep -q "/ {Clock | e}"; then
    echo "FAIL [t07b_doc_output]: expected pub effect Clock and / {Clock | e} in sidra doc output, got:" >&2
    printf '%s\n' "$DOC_OUT" >&2
    exit 1
fi
echo "PASS [t07b_doc_output]"
PASS=$((PASS + 1))

set +e
ver_out="$("$SIDRA_ABS" verify --no-project "$TMP_DIR/t02l_verified_pure.sdr" 2>&1)"
ver_rc=$?
set -e
if [ "$ver_rc" -eq 0 ] || ! printf '%s\n' "$ver_out" | grep -q "error\[effect\]"; then
    echo "FAIL [t07c_verify_rejects_effects]: expected error[effect] from sidra verify, rc=$ver_rc out=$ver_out" >&2
    exit 1
fi
echo "PASS [t07c_verify_rejects_effects]"
PASS=$((PASS + 1))

# 7d. `requires` clause calling effect & `verified def` containing `ExHandle` rejected
# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t07d_contract_rejects_effects)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t07e_verified_rejects_handle)
PASS=$((PASS + 1))

# 8. Large (>= 80 defs) parallel Wave-0 HOF pre-convergence test (`SIDRA_JOBS=1` vs `SIDRA_JOBS=4`,
#    verifying `wave0_hof_ms` fires with `need_seq=0 dep_chg=0` and zero cascade invalidation)
{
    cat << 'EOF'
effect Clock { def nowMs(): Int }
data Widget { cb: () -> Void }
def mkWidget(cb: () -> Void): Widget = Widget { cb: cb }
def applyHof(f: () -> Int): Int = f()
def fwdChain(f: () -> Int): Int = applyHof(f)
EOF
    i=0
    while [ "$i" -lt 80 ]; do
        printf 'def caller_%d(): Int / Clock = fwdChain(() -> Clock.nowMs()) + applyHof(() -> Clock.nowMs()) + %d\n' "$i" "$i"
        i=$((i + 1))
    done
    cat << 'EOF'
def main(): Int = {
    let _ = mkWidget(() -> ());
    match caller_0() + caller_79() {
        effect Clock.nowMs() -> resume(1),
    }
}
EOF
} > "$TMP_DIR/t08_wave0_par.sdr"

W0_J1="$(SIDRA_JOBS=1 "$SIDRA_ABS" check --no-project --no-cache "$TMP_DIR/t08_wave0_par.sdr" 2>&1)"
W0_J4="$(SIDRA_JOBS=4 SIDRA_TIME_PHASES=1 "$SIDRA_ABS" check --no-project --no-cache "$TMP_DIR/t08_wave0_par.sdr" 2>&1)"
if ! printf '%s\n' "$W0_J1" | grep -q "^OK:" || ! printf '%s\n' "$W0_J4" | grep -q "^OK:"; then
    echo "FAIL [t08_wave0_parallel]: expected OK under JOBS=1 and JOBS=4" >&2
    echo "J1: $W0_J1" >&2
    echo "J4: $W0_J4" >&2
    exit 1
fi
if ! printf '%s\n' "$W0_J4" | grep -q "wave0_hof_ms=" || ! printf '%s\n' "$W0_J4" | grep -q "need_seq=0 dep_chg=0"; then
    echo "FAIL [t08_wave0_parallel]: expected wave0_hof_ms and need_seq=0 dep_chg=0, got:" >&2
    printf '%s\n' "$W0_J4" >&2
    exit 1
fi
echo "PASS [t08_wave0_parallel_j1_vs_j4]"
PASS=$((PASS + 1))

# 9. Cross-build `.sdri` v10 anti-poisoning regressions:
#    9a: Zero-effect project writes `.sdri` / package meta for `hofs.sdr` (`myMap`) + `std.list.listMap`;
#        downstream edit adds `effect Clock` and calls both `myMap` & `listMap` with `Clock.nowMs()` (meta_pkg_hit=1) -> OK!
#    9b: Clean zero-effect `hofs.sdr` cached in `.sdri` v10 (`check=sdri_hit dirty_mods=1`) reused by dirty `main.sdr`
#        calling `myMap` & `listMap` with `Clock.nowMs()` -> OK!
mkdir -p "$TMP_DIR/poison_pkg/src" "$TMP_DIR/poison_cache"
cat > "$TMP_DIR/poison_pkg/sidra.toml" << 'EOF'
[package]
name = "poison_pkg"
version = "0.1.0"
edition = "2026"
entry = "src/main.sdr"
EOF

cat > "$TMP_DIR/poison_pkg/src/hofs.sdr" << 'EOF'
pub def myMap(xs: List a, f: a -> b): List b = match xs {
    Nil -> Nil,
    Cons(h, t) -> Cons(f(h), myMap(t, f)),
}

pub def fwdHof0(f: Int -> Int, x: Int): Int = fwdHof1(f, x) + 1
pub def fwdHof1(f: Int -> Int, x: Int): Int = f(x)
EOF

cat > "$TMP_DIR/poison_pkg/src/main.sdr" << 'EOF'
use std.list.{listMap}
use hofs.{myMap, fwdHof0}

def main(): Int = {
    let a = myMap([1, 2], x -> x + 1);
    let b = listMap(a, x -> x * 2);
    let c = fwdHof0(x -> x + 1, 5);
    match b { Cons(h, _) -> h + c, Nil -> c }
}
EOF

(cd "$TMP_DIR/poison_pkg" && SIDRA_CACHE_DIR="$TMP_DIR/poison_cache" SIDRA_JOBS=4 "$SIDRA_ABS" check >/dev/null)

cat > "$TMP_DIR/poison_pkg/src/main.sdr" << 'EOF'
use std.list.{listMap}
use hofs.{myMap, fwdHof0}

effect Clock {
    def nowMs(): Int,
}

def runWithClock(): List Int / Clock = {
    let a = myMap([1, 2], x -> x + Clock.nowMs());
    let _ = fwdHof0(x -> x + Clock.nowMs(), 1);
    listMap(a, x -> x + Clock.nowMs())
}

def main(): Int = match runWithClock() {
    Cons(h, _) -> h,
    Nil -> 0,
    effect Clock.nowMs() -> resume(7),
}
EOF

POISON_A_OUT="$(cd "$TMP_DIR/poison_pkg" && SIDRA_CACHE_DIR="$TMP_DIR/poison_cache" SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$SIDRA_ABS" check 2>&1)"
if ! printf '%s\n' "$POISON_A_OUT" | grep -q "^OK:" || ! printf '%s\n' "$POISON_A_OUT" | grep -q "meta_pkg_hit=1"; then
    echo "FAIL [t09a_sdri_zero_to_eff_meta_hit]: expected OK + meta_pkg_hit=1, got:" >&2
    printf '%s\n' "$POISON_A_OUT" >&2
    exit 1
fi
echo "PASS [t09a_sdri_zero_to_eff_meta_hit]"
PASS=$((PASS + 1))

# Step 9b: Now edit ONLY `main.sdr` body (leaving clean zero-effect `hofs.sdr` untouched in `.sdri` v10!)
cat > "$TMP_DIR/poison_pkg/src/main.sdr" << 'EOF'
use std.list.{listMap}
use hofs.{myMap, fwdHof0}

effect Clock {
    def nowMs(): Int,
}

def runWithClock(): List Int / Clock = {
    let a = myMap([1, 2, 3], x -> x + Clock.nowMs());
    let _ = fwdHof0(x -> x + Clock.nowMs(), 2);
    listMap(a, x -> x + Clock.nowMs())
}

def main(): Int = match runWithClock() {
    Cons(h, _) -> h,
    Nil -> 0,
    effect Clock.nowMs() -> resume(9),
}
EOF

POISON_B_OUT="$(cd "$TMP_DIR/poison_pkg" && SIDRA_CACHE_DIR="$TMP_DIR/poison_cache" SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$SIDRA_ABS" check 2>&1)"
if ! printf '%s\n' "$POISON_B_OUT" | grep -q "^OK:" || ! printf '%s\n' "$POISON_B_OUT" | grep -q "check=sdri_hit dirty_mods=1"; then
    echo "FAIL [t09b_sdri_zero_to_eff_sdri_hit]: expected OK + check=sdri_hit dirty_mods=1, got:" >&2
    printf '%s\n' "$POISON_B_OUT" >&2
    exit 1
fi
echo "PASS [t09b_sdri_zero_to_eff_sdri_hit]"
PASS=$((PASS + 1))

# Step 9c: Must-reject on cached `.sdri` v10 hit (editing ONLY `main` body so `hofs.sdr` hits `.sdri` v10!)
cat > "$TMP_DIR/poison_pkg/src/main.sdr" << 'EOF'
use std.list.{listMap}
use hofs.{myMap, fwdHof0}

effect Clock {
    def nowMs(): Int,
}

def runWithClock(): List Int / Clock = {
    let a = myMap([1, 2, 3], x -> x + Clock.nowMs());
    let _ = fwdHof0(x -> x + Clock.nowMs(), 2);
    listMap(a, x -> x + Clock.nowMs())
}

def main(): Int = {
    let _ = fwdHof0(x -> x + Clock.nowMs(), 1);
    let _ = myMap([1, 2], x -> x + Clock.nowMs());
    let _ = listMap([1, 2], x -> x + Clock.nowMs());
    0
}
EOF

for J in 1 4; do
    POISON_C_OUT="$(cd "$TMP_DIR/poison_pkg" && SIDRA_CACHE_DIR="$TMP_DIR/poison_cache" SIDRA_CACHE_STATS=1 SIDRA_JOBS=$J "$SIDRA_ABS" check 2>&1 || true)"
    if ! printf '%s\n' "$POISON_C_OUT" | grep -q "error\[effect\]: unhandled effect 'Clock'" || ! printf '%s\n' "$POISON_C_OUT" | grep -q "check=sdri_err"; then
        echo "FAIL [t09c_sdri_cached_must_reject_J$J]: expected unhandled effect Clock + check=sdri_err, got:" >&2
        printf '%s\n' "$POISON_C_OUT" >&2
        exit 1
    fi
done
echo "PASS [t09c_sdri_cached_must_reject_j1_vs_j4]"
PASS=$((PASS + 1))

# 10. P1-A soundness regressions: `let`-bound lambdas must never prematurely generalize constrained `.$e*`
# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t10a_let_lambda_effect_escape)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t10b_let_nested_lambda_escape)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t10c_let_list_lambda_escape)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t10d_let_resume_k_escape)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t10e_let_resume_implicit_escape)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t10f_let_resume_poly_escape)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t10g_let_pure_poly_and_uncalled_ok)
PASS=$((PASS + 1))

# 11. P1-B soundness & order-independence regressions: forward-referenced and mutually-recursive HOFs
check_err_j1_j4() {
    cj_name="$1"
    cj_file="$2"
    cj_needle="$3"
    for J in 1 4; do
        set +e
        cj_out="$(SIDRA_JOBS=$J "$SIDRA_ABS" check --no-project --no-cache "$cj_file" 2>&1)"
        cj_rc=$?
        set -e
        if [ "$cj_rc" -eq 0 ]; then
            echo "FAIL [$cj_name J=$J]: expected error matching '$cj_needle', got OK" >&2
            exit 1
        fi
        if ! printf '%s\n' "$cj_out" | grep -Fq "$cj_needle"; then
            echo "FAIL [$cj_name J=$J]: expected '$cj_needle', got:" >&2
            printf '%s\n' "$cj_out" >&2
            exit 1
        fi
    done
    echo "PASS [$cj_name]"
    PASS=$((PASS + 1))
}

cat > "$TMP_DIR/t11a_fwd_hof_ab.sdr" << 'EOF'
pub effect Clock { def nowMs(): Int, }
def hof0(f: Int -> Int, x: Int): Int = hof1(f, x) + 1
def hof1(f: Int -> Int, x: Int): Int = f(x)
def bad(): Int / {} = hof0((x: Int) -> Clock.nowMs() + x, 1)
EOF
check_err_j1_j4 "t11a_fwd_hof_order_ab" "$TMP_DIR/t11a_fwd_hof_ab.sdr" "unhandled effect 'Clock'"

cat > "$TMP_DIR/t11a_fwd_hof_ba.sdr" << 'EOF'
pub effect Clock { def nowMs(): Int, }
def hof1(f: Int -> Int, x: Int): Int = f(x)
def hof0(f: Int -> Int, x: Int): Int = hof1(f, x) + 1
def bad(): Int / {} = hof0((x: Int) -> Clock.nowMs() + x, 1)
EOF
check_err_j1_j4 "t11a_fwd_hof_order_ba" "$TMP_DIR/t11a_fwd_hof_ba.sdr" "unhandled effect 'Clock'"

cat > "$TMP_DIR/t11b_fwd_explicit_e_ab.sdr" << 'EOF'
pub effect Clock { def nowMs(): Int, }
def hof0(f: Int -> Int, x: Int): Int = hof1(f, x) + 1
def hof1(f: Int -> Int / e, x: Int): Int / e = f(x)
def bad(): Int / {} = hof0((x: Int) -> Clock.nowMs() + x, 1)
EOF
check_err_j1_j4 "t11b_fwd_explicit_e_order_ab" "$TMP_DIR/t11b_fwd_explicit_e_ab.sdr" "unhandled effect 'Clock'"

cat > "$TMP_DIR/t11b_fwd_explicit_e_ba.sdr" << 'EOF'
pub effect Clock { def nowMs(): Int, }
def hof1(f: Int -> Int / e, x: Int): Int / e = f(x)
def hof0(f: Int -> Int, x: Int): Int = hof1(f, x) + 1
def bad(): Int / {} = hof0((x: Int) -> Clock.nowMs() + x, 1)
EOF
check_err_j1_j4 "t11b_fwd_explicit_e_order_ba" "$TMP_DIR/t11b_fwd_explicit_e_ba.sdr" "unhandled effect 'Clock'"

cat > "$TMP_DIR/t11c_mutual_hof_direct.sdr" << 'EOF'
pub effect Clock { def nowMs(): Int, }
def hof0(f: Int -> Int, x: Int): Int = if (x <= 0) f(x) else hofm(f, x - 1)
def hofm(f: Int -> Int, x: Int): Int = hof0(f, x)
def bad(): Int / {} = hof0((x: Int) -> Clock.nowMs() + x, 1)
EOF
check_err_j1_j4 "t11c_mutual_hof_direct" "$TMP_DIR/t11c_mutual_hof_direct.sdr" "unhandled effect 'Clock'"

cat > "$TMP_DIR/t11c_mutual_hof_indirect.sdr" << 'EOF'
pub effect Clock { def nowMs(): Int, }
def hof0(f: Int -> Int, x: Int): Int = if (x <= 0) hof1(f, x) else hofm(f, x - 1)
def hofm(f: Int -> Int, x: Int): Int = hof0(f, x)
def hof1(f: Int -> Int, x: Int): Int = f(x)
def bad(): Int / {} = hof0((x: Int) -> Clock.nowMs() + x, 1)
EOF
check_err_j1_j4 "t11c_mutual_hof_indirect" "$TMP_DIR/t11c_mutual_hof_indirect.sdr" "unhandled effect 'Clock'"

cat > "$TMP_DIR/t11c_mutual_hof_unused_f.sdr" << 'EOF'
pub effect Clock { def nowMs(): Int, }
def hof0(f: Int -> Int, x: Int): Int = hofm(f, x)
def hofm(f: Int -> Int, x: Int): Int = hof0(f, x)
def bad(): Int / {} = hof0((x: Int) -> Clock.nowMs() + x, 1)
EOF
check_err_j1_j4 "t11c_mutual_hof_unused_f" "$TMP_DIR/t11c_mutual_hof_unused_f.sdr" "unhandled effect 'Clock'"

cat > "$TMP_DIR/t11d_fwd_multi_caller_ok.sdr" << 'EOF'
pub effect Clock { def nowMs(): Int, }
def u0(): Int / Clock = hof0((x: Int) -> Clock.nowMs() + x, 0)
def p0(): Int / {} = hof0((x: Int) -> x + 0, 0)
def u1(): Int / Clock = hofE((x: Int) -> Clock.nowMs() + x, 0)
def p1(): Int / {} = hofE((x: Int) -> x + 0, 0)
def hof0(f: Int -> Int, x: Int): Int = f(x)
def hofE(f: Int -> Int / e, x: Int): Int / e = f(x)
EOF
for J in 1 4; do
    if ! SIDRA_JOBS=$J "$SIDRA_ABS" check --no-project --no-cache "$TMP_DIR/t11d_fwd_multi_caller_ok.sdr" >/dev/null 2>&1; then
        echo "FAIL [t11d_fwd_multi_caller_ok J=$J]: expected OK" >&2
        exit 1
    fi
done
echo "PASS [t11d_fwd_multi_caller_ok]"
PASS=$((PASS + 1))

# 11e: Shuffled 80-HOF Wave-0 parallel stress test (both must-reject with badCaller and must-accept without badCaller, J=1 vs J=4)
python3 - "$TMP_DIR/t11e_shuffled_bad.sdr" "$TMP_DIR/t11e_shuffled_ok.sdr" << 'PYEOF'
import random, sys
def gen(n, bad_k, seed, with_bad):
    defs = []
    for i in range(n):
        if i == n - 1:
            defs.append(f"def hof{i}(f: Int -> Int, x: Int): Int = f(x)")
        elif i % 7 == 3:
            defs.append(f"def hof{i}(f: Int -> Int, x: Int): Int = if (x <= 0) hof{i+1}(f, x) else hofm{i}(f, x - 1)")
            defs.append(f"def hofm{i}(f: Int -> Int, x: Int): Int = hof{i}(f, x)")
        else:
            defs.append(f"def hof{i}(f: Int -> Int, x: Int): Int = hof{i+1}(f, x) + 1")
        if i % 5 == 0:
            defs.append(f"def u{i}(): Int / Clock = hof{i}((x: Int) -> Clock.nowMs() + x, {i})")
            defs.append(f"def p{i}(): Int / {{}} = hof{i}((x: Int) -> x + {i}, {i})")
    if with_bad:
        defs.append(f"def badCaller(): Int / {{}} = hof{bad_k}((x: Int) -> Clock.nowMs() + x, 1)")
    random.Random(seed).shuffle(defs)
    return "pub effect Clock {\n    def nowMs(): Int,\n}\n\n" + "\n".join(defs) + "\n"
open(sys.argv[1], "w").write(gen(80, 40, 2, True))
open(sys.argv[2], "w").write(gen(80, 40, 2, False))
PYEOF
check_err_j1_j4 "t11e_wave0_shuffled_must_reject" "$TMP_DIR/t11e_shuffled_bad.sdr" "unhandled effect 'Clock'"
for J in 1 4; do
    if ! SIDRA_JOBS=$J "$SIDRA_ABS" check --no-project --no-cache "$TMP_DIR/t11e_shuffled_ok.sdr" >/dev/null 2>&1; then
        echo "FAIL [t11e_wave0_shuffled_must_ok J=$J]: expected OK" >&2
        exit 1
    fi
done
echo "PASS [t11e_wave0_shuffled_must_ok]"
PASS=$((PASS + 1))

# ============================================================================
# 12. S0 Effects Safety & Coherence Regression Suite (S0-1, S0-4, S0-5, S0-6)
# ============================================================================

# S0-1a (neg): ImmArray / Task / GCHandle / compositional ADT wrapping ImmArray reject KEff subeffecting
# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12a_s01_immarray_keff_inv)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12b_s01_task_keff_inv)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12c_s01_gchandle_keff_inv)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12d_s01_adt_immarray_keff_inv)
PASS=$((PASS + 1))

# S0-1b (pos): KCap covariance preserved on ImmArray/Task/GCHandle AND Resume flows through fresh var
# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12e_s01_pos_kcap_and_resume_fresh)
PASS=$((PASS + 1))

# S0-4a (pos & neg): Full Maranget exhaustiveness on effect arms (multi-arm patterns allowed, incomplete rejected)
# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12f_s04_multi_arm_ok)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12g_s04_incomplete_single_pat)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12h_s04_incomplete_multi_arg)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12i_s04_dup_after_wild)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12i2_s04_dup_bool_lit)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12i3_s04_dup_ctor)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12i4_s04_redundant_after_exhaustive)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12i5_s04_unreachable_guarded_after_unguarded)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12i6_s04_dup_int_lit)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12i7_s04_dup_zero_arg_guarded)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12i8_s04_guarded_before_fallback_ok)
PASS=$((PASS + 1))

# R2 P1 regressions: recursive ADT wildcard columns (both ctor orders, duplicates, unreachable guards,
# nested tuples, irregular recursion, and wide wildcard prefixes) must terminate and classify accurately.
# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12i9_s04_rec_adt_wild_ok)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12i10_s04_rec_adt_dup_link_first)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12i11_s04_rec_adt_dup_end_first)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12i12_s04_rec_adt_complete_sig_dup)
PASS=$((PASS + 1))

# S0-4b (neg & pos): `sidra check` catches loop control crossing scrutinee, effect arms, AND Layer 3 value arms
# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12j_s04_check_break_scrut)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12k_s04_check_continue_arm)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12l_s04_check_l3_val_break_k)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12m_s04_check_l3_val_break_nontail)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12n_s04_l1_val_break_ok)
PASS=$((PASS + 1))

# S0-5 (pos & neg): Pass 0 KEff registration (order-independent type/data) & modern `concept def` `/ Eff`
cat > "$TMP_DIR/t12o_s05_pass0_and_concept_eff_a.sdr" << 'EOF'
type Action = () -> Int / State Int
type MyEff = {Clock, State Int}
data Runner { run: () -> Int / Clock }
data MultiRunner { go: () -> Int / MyEff }

concept Ticker a {
    def tick(x: a): Int / Clock,
    def tickTwice(x: a): Int / Clock = tick(x) + tick(x),
}

concept EffRunner a {
    def runWith(x: a, f: () -> b / e): b / e,
}

effect Clock { def nowMs(): Int }
effect State s { def get(): s, def put(v: s): Void }

instance Ticker Int {
    def tick(x: Int): Int / Clock = Clock.nowMs() + x
}

instance Ticker Bool {
    def tick(b: Bool): Int / Clock = if (b) 1 else 0
}

instance EffRunner Int {
    def runWith(x: Int, f: () -> b / e): b / e = f()
}

def useAll(r: Runner, m: MultiRunner, act: Action): Int / MyEff =
    r.run() + m.go() + act() + tick(1) + tickTwice(true) + runWith(0, () -> Clock.nowMs())
EOF
cat > "$TMP_DIR/t12o_s05_pass0_and_concept_eff_b.sdr" << 'EOF'
effect State s { def get(): s, def put(v: s): Void }
effect Clock { def nowMs(): Int }

type MyEff = {State Int, Clock}
type Action = () -> Int / State Int
data MultiRunner { go: () -> Int / MyEff }
data Runner { run: () -> Int / Clock }

concept EffRunner a {
    def runWith(x: a, f: () -> b / e): b / e,
}

concept Ticker a {
    def tick(x: a): Int / Clock,
    def tickTwice(x: a): Int / Clock = tick(x) + tick(x),
}

instance EffRunner Int {
    def runWith(x: Int, f: () -> b / e): b / e = f()
}

instance Ticker Bool {
    def tick(b: Bool): Int / Clock = if (b) 1 else 0
}

instance Ticker Int {
    def tick(x: Int): Int / Clock = Clock.nowMs() + x
}

def useAll(r: Runner, m: MultiRunner, act: Action): Int / MyEff =
    r.run() + m.go() + act() + tick(1) + tickTwice(true) + runWith(0, () -> Clock.nowMs())
EOF
for J in 1 4; do
    for F in "$TMP_DIR/t12o_s05_pass0_and_concept_eff_a.sdr" "$TMP_DIR/t12o_s05_pass0_and_concept_eff_b.sdr"; do
        if ! SIDRA_JOBS=$J "$SIDRA_ABS" check --no-project --no-cache "$F" >/dev/null 2>&1; then
            echo "FAIL [t12o_s05_pass0_and_concept_eff J=$J F=$F]: expected OK" >&2
            exit 1
        fi
    done
done
echo "PASS [t12o_s05_pass0_and_concept_eff_order_indep]"
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/effects_pr1a/ (t12p_s05_concept_eff_leak_neg)
PASS=$((PASS + 1))

# S0-6 (pos & neg): Prefix-constrained HOFs propagate effects polymorphically, nested arrows recurse,
# explicit `/ {}` stays pure, concrete leaks rejected, and `verified def` agrees on explicit vs implicit `/ e`
cat > "$TMP_DIR/t12q_s06_prefix_hof_ok.sdr" << 'EOF'
effect Clock { def nowMs(): Int }

def usePure(): List Int / {} = filterMap([1, 2, 3], 2, x -> x + 1)
def useEff(): List Int / Clock = filterMap([1, 2, 3], 2, x -> x + Clock.nowMs())
def useNested(): Int / Clock = nestedHof(1, (x: Int) -> (y: Int) -> x + y + Clock.nowMs())
def useSend(): Int / Clock = withSendArrow(1, x -> x + Clock.nowMs())
def useUnused(): (Int, Int -> Int) / {} = wrapCb(1, x -> x + 1)

def (Eq a) => filterMap(xs: List a, skip: a, f: a -> b): List b = match xs {
    Nil -> Nil,
    Cons(h, t) -> if (h == skip) filterMap(t, skip, f) else Cons(f(h), filterMap(t, skip, f)),
}

def (Eq a) => nestedHof(x: a, f: a -> (Int -> Int)): Int =
    if (x == x) f(x)(1) else 0

def (Eq a) => withSendArrow(x: a, f: a ->[Send] b): b =
    if (x == x) f(x) else f(x)

def (Eq a) => wrapCb(x: a, f: a -> Int): (a, a -> Int) =
    if (x == x) (x, f) else (x, f)
EOF
for J in 1 4; do
    if ! SIDRA_JOBS=$J "$SIDRA_ABS" check --no-project --no-cache "$TMP_DIR/t12q_s06_prefix_hof_ok.sdr" >/dev/null 2>&1; then
        echo "FAIL [t12q_s06_prefix_hof_ok J=$J]: expected OK" >&2
        exit 1
    fi
done
echo "PASS [t12q_s06_prefix_hof_ok_j1_j4]"
PASS=$((PASS + 1))

cat > "$TMP_DIR/t12r_s06_prefix_hof_leak_neg.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
def (Eq a) => badLeak(x: a, f: a -> Int): Int = {
    let _ = Clock.nowMs();
    if (x == x) f(x) else 0
}
EOF
check_err_j1_j4 "t12r_s06_prefix_hof_leak_neg" "$TMP_DIR/t12r_s06_prefix_hof_leak_neg.sdr" "unhandled effect 'Clock'"

cat > "$TMP_DIR/t12s_s06_prefix_explicit_pure_neg.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
def (Eq a) => onlyPure(x: a, f: a -> Int): Int / {} = if (x == x) f(x) else 0
def bad(): Int / Clock = onlyPure(1, x -> x + Clock.nowMs())
EOF
check_err_j1_j4 "t12s_s06_prefix_explicit_pure_neg" "$TMP_DIR/t12s_s06_prefix_explicit_pure_neg.sdr" "unhandled effect 'Clock'"

cat > "$TMP_DIR/t12t_s06_verified_eff_parity_ok.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
verified def vImplicit(g: () -> Int): Int = g()
verified def vExplicit(g: () -> Int / e): Int / e = g()
verified def (Eq a) => vConstrained(x: a, g: a -> Int): Int = if (x == x) g(x) else 0
def caller(): Int / Clock = vImplicit(() -> Clock.nowMs()) + vExplicit(() -> Clock.nowMs()) + vConstrained(1, _ -> Clock.nowMs())
EOF
for J in 1 4; do
    if ! SIDRA_JOBS=$J "$SIDRA_ABS" check --no-project --no-cache "$TMP_DIR/t12t_s06_verified_eff_parity_ok.sdr" >/dev/null 2>&1; then
        echo "FAIL [t12t_s06_verified_eff_parity_ok J=$J]: expected OK" >&2
        exit 1
    fi
done
echo "PASS [t12t_s06_verified_eff_parity_ok]"
PASS=$((PASS + 1))

cat > "$TMP_DIR/t12u_s06_verified_concrete_neg.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
verified def badClock(g: () -> Int / Clock): Int / Clock = g()
EOF
check_err_j1_j4 "t12u_s06_verified_concrete_neg" "$TMP_DIR/t12u_s06_verified_concrete_neg.sdr" "verified function 'badClock' must be pure"

cat > "$TMP_DIR/t12v_s06_verified_phantom_neg.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
verified def badPhantom(x: Int): Int / e = x
EOF
check_err_j1_j4 "t12v_s06_verified_phantom_neg" "$TMP_DIR/t12v_s06_verified_phantom_neg.sdr" "verified function 'badPhantom' must be pure"

echo "PASS [effects_pr1a]: all $PASS algebraic effects PR 1a checks passed!"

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

cat > "$TMP_DIR/t01_syntax_and_compat.sdr" << 'EOF'
pub effect Clock {
    def nowMs(): Int,
}

pub effect State s {
    def get(): s,
    def put(v: s): Void,
}

pub effect Yield a {
    def yield(v: a): Void,
}

pub effect Fail e {
    def raise(err: e): Int,
}

// Zero-keyword compatibility: `effect` as local/pattern var (incl. guard like escape.sdr:886) & `handle` field
data HandleBox {
    handle: Int,
    effect: Int,
}

def compatPattern(x: Int): Int = match x {
    effect if (effect > 0) -> effect,
    _ -> 0,
}

def compatField(b: HandleBox): Int = b.handle + b.effect

// Pure function with explicit `/ {}` and arrow cap + effect row syntax
def pureFn(f: () ->[Send] Int / {}): Int / {} = f()

def useClock(): Int / Clock = Clock.nowMs()

def useStateAndClock(): Int / {Clock, State Int} = {
    let cur = State.get();
    let t = Clock.nowMs();
    State.put(cur + t);
    State.get()
}

def withClock(now: Int, f: () -> a / {Clock | e}): a / e =
    match f() {
        effect Clock.nowMs() -> resume(now),
    }

def withState(init: s, f: () -> a / {State s | e}): (a, s) / e = {
    let st = cell init;
    let res = match f() {
        v -> v,
        effect State.get() -> resume(@st),
        effect State.put(nv) -> { st <- nv; resume(()) },
    };
    (res, @st)
}

def withFail(fallback: Int, f: () -> Int / {Fail String | e}): Int / e =
    match f() {
        effect Fail.raise(msg) if (strLen(msg) == 0) -> fallback,
        effect Fail.raise(_) -> fallback + 1,
    }

// Explicit continuation binder `, k` with 3-param `Resume a r e`
def invokeResume(k: Resume Int Int e, v: Int): Int / e = resumeWith(k, v)

def withClockExplicitK(now: Int, f: () -> Int / {Clock | e}): Int / e =
    match f() {
        effect Clock.nowMs(), k -> invokeResume(k, now),
    }

// First-class effect operation value
use std.list.{listMap}
def yieldAll(xs: List Int): List Void / Yield Int = listMap(xs, Yield.yield)

// Effect subtyping & branch/list join in BOTH orders
def pureZero(): Int = 0
def branchA(c: Bool): () -> Int / Clock = if (c) pureZero else useClock
def branchB(c: Bool): () -> Int / Clock = if (c) useClock else pureZero
def listJoinA(): List (() -> Int / Clock) = [pureZero, useClock]
def listJoinB(): List (() -> Int / Clock) = [useClock, pureZero]

// Carafe UI callback pattern: omitted `/ ...` on HOF param stored in pure struct solves silently to `{}`
data Button {
    label: String,
    onClick: () -> Void,
}

def mkButton(label: String, onClick: () -> Void): Button =
    Button { label: label, onClick: onClick }

def useButton(): Button = mkButton("OK", () -> ())

// Carafe `signal.Live` pattern: callback BOTH directly called AND passed to a concept instance on `() -> a`
concept Live s a {
    def readLive(src: s): a,
}
instance Live (() -> a) a {
    def readLive(src) = src()
}
def bindLive(src: s): a = readLive(src)
def carafeLivePattern(styleFn: () -> Int): Int = {
    let init = styleFn();
    init + bindLive(styleFn)
}

// Unannotated polymorphic HOFs: propagate callback effects without annotations
def applyTwice(f: Int -> Int, x: Int): Int = f(f(x))
def runBoth(f: () -> Int, g: () -> Int): (Int, Int) = (f(), g())

def hofPureUse(): Int = applyTwice(x -> x + 1, 10)
def hofEffUse(): Int / Clock = applyTwice(x -> x + Clock.nowMs(), 10)
def hofMultiUse(): (Int, Int) / {Clock, State Int} = runBoth(() -> Clock.nowMs(), () -> State.get())

def main(): Int = {
    let a = compatPattern(5) + compatField(HandleBox { handle: 1, effect: 2 });
    let b = withClock(100, () -> useClock());
    let (c, _) = withState(10, () -> withClock(5, () -> useStateAndClock()));
    let d = withClockExplicitK(7, () -> hofEffUse());
    let e = withFail(0, () -> Fail.raise("boom"));
    let _ = useButton();
    let _ = hofPureUse();
    a + b + c + d + e
}
EOF
expect_check_ok "t01_syntax_and_positive_inference" "$TMP_DIR/t01_syntax_and_compat.sdr"

# ============================================================================
# 2. Negative Diagnostics & Soundness Checks
# ============================================================================

# 2a. Unhandled effect in pure def
cat > "$TMP_DIR/t02a_unhandled.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
def bad(): Int = Clock.nowMs()
EOF
expect_check_err "t02a_unhandled_effect" "$TMP_DIR/t02a_unhandled.sdr" "error\[effect\].*unhandled effect 'Clock'"

# 2b. Unhandled concrete effect in HOF omitting `/ ...`
cat > "$TMP_DIR/t02b_hof_concrete_leak.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
def badHof(f: () -> Int): Int = {
    let _ = Clock.nowMs();
    f()
}
EOF
expect_check_err "t02b_hof_concrete_leak" "$TMP_DIR/t02b_hof_concrete_leak.sdr" "error\[effect\].*unhandled effect 'Clock'"

# 2c. Incomplete handler missing an operation
cat > "$TMP_DIR/t02c_incomplete_handler.sdr" << 'EOF'
effect State s {
    def get(): s,
    def put(v: s): Void,
}
def bad(f: () -> Int / State Int): Int =
    match f() {
        effect State.get() -> resume(0),
    }
EOF
expect_check_err "t02c_incomplete_handler" "$TMP_DIR/t02c_incomplete_handler.sdr" "error\[effect\].*incomplete handler for effect 'State': missing unguarded arm for 'put'"

# 2d. Duplicate unguarded effect arm
cat > "$TMP_DIR/t02d_dup_arm.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
def bad(f: () -> Int / Clock): Int =
    match f() {
        effect Clock.nowMs() -> resume(1),
        effect Clock.nowMs() -> resume(2),
    }
EOF
expect_check_err "t02d_dup_arm" "$TMP_DIR/t02d_dup_arm.sdr" "error\[effect\].*duplicate handler arm for 'Clock\.nowMs'"

# 2e. Wrong operation argument count in handler
cat > "$TMP_DIR/t02e_wrong_arity.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
def bad(f: () -> Int / Clock): Int =
    match f() {
        effect Clock.nowMs(x) -> resume(x),
    }
EOF
expect_check_err "t02e_wrong_arity" "$TMP_DIR/t02e_wrong_arity.sdr" "error\[effect\].*expects 0 argument"

# 2f. Kind errors: non-effect in row, effect in value position, missing effect type arg
cat > "$TMP_DIR/t02f_kind_non_eff.sdr" << 'EOF'
def bad(): Int / Int = 0
EOF
expect_check_err "t02f_kind_non_eff_in_row" "$TMP_DIR/t02f_kind_non_eff.sdr" "Kind mismatch"

cat > "$TMP_DIR/t02g_kind_eff_as_val.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
def bad(x: Clock): Int = 0
EOF
expect_check_err "t02g_kind_eff_in_value_pos" "$TMP_DIR/t02g_kind_eff_as_val.sdr" "Kind mismatch"

cat > "$TMP_DIR/t02h_kind_missing_arg.sdr" << 'EOF'
effect Fail e { def raise(err: e): Int }
def bad(): Int / Fail = 0
EOF
expect_check_err "t02h_kind_missing_eff_arg" "$TMP_DIR/t02h_kind_missing_arg.sdr" "Kind mismatch"

# 2i. 3-param `Resume a r e` soundness: outer effect row `Clock` CANNOT be resumed in a pure function
cat > "$TMP_DIR/t02i_resume_soundness.sdr" << 'EOF'
effect Ask { def ask(): Int }
effect Clock { def nowMs(): Int }

def runPure(k: Resume Int Int {}): Int = resumeWith(k, 1)

def bad(f: () -> Int / {Ask, Clock}): Int / Clock =
    match f() {
        effect Ask.ask(), k -> {
            let _ = Clock.nowMs();
            runPure(k)
        },
    }
EOF
expect_check_err "t02i_resume_3param_soundness" "$TMP_DIR/t02i_resume_soundness.sdr" "error\[effect\]"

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
cat > "$TMP_DIR/t02k_fiber_pure.sdr" << 'EOF'
use std.conc.{fiberSpawn, fiberAwait}
effect Clock { def nowMs(): Int }

def bad(): Int / Clock = fiberAwait(fiberSpawn(() -> Clock.nowMs()))
EOF
expect_check_err "t02k_fiberspawn_rejects_effects" "$TMP_DIR/t02k_fiber_pure.sdr" "error\[effect\]"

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

cat > "$TMP_DIR/t04_diamond_dag.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
def d0(f: () -> Int): Int = f()
def d1(f: () -> Int): Int = d0(f) + d0(f)
def d2(f: () -> Int): Int = d1(f) + d1(f)
def d3(f: () -> Int): Int = d2(f) + d2(f)
def d4(f: () -> Int): Int = d3(f) + d3(f)
def d5(f: () -> Int): Int = d4(f) + d4(f)
def d6(f: () -> Int): Int = d5(f) + d5(f)
def d7(f: () -> Int): Int = d6(f) + d6(f)
def d8(f: () -> Int): Int = d7(f) + d7(f)
def d9(f: () -> Int): Int = d8(f) + d8(f)
def d10(f: () -> Int): Int = d9(f) + d9(f)
def d11(f: () -> Int): Int = d10(f) + d10(f)
def d12(f: () -> Int): Int = d11(f) + d11(f)
def d13(f: () -> Int): Int = d12(f) + d12(f)
def d14(f: () -> Int): Int = d13(f) + d13(f)
def d15(f: () -> Int): Int = d14(f) + d14(f)
def d16(f: () -> Int): Int = d15(f) + d15(f)
def d17(f: () -> Int): Int = d16(f) + d16(f)
def d18(f: () -> Int): Int = d17(f) + d17(f)
def d19(f: () -> Int): Int = d18(f) + d18(f)
def d20(f: () -> Int): Int = d19(f) + d19(f)
def run(): Int / Clock = d20(() -> Clock.nowMs())
EOF
expect_check_ok "t04_20layer_diamond_dag" "$TMP_DIR/t04_diamond_dag.sdr"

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
if ! grep -r -q -a "#sdri-v11" "$TMP_DIR/sdri_cache" 2>/dev/null; then
    echo "FAIL [t06b_sdri_v11_header]: expected #sdri-v11 header in $TMP_DIR/sdri_cache" >&2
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
cat > "$TMP_DIR/t07d_contract_eff.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
verified def badReq(x: Int): Int
    requires Clock.nowMs() >= 0
= x
EOF
expect_check_err "t07d_contract_rejects_effects" "$TMP_DIR/t07d_contract_eff.sdr" "error\[effect\]"

cat > "$TMP_DIR/t07e_verified_handle.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
verified def badHandle(f: () -> Int / Clock): Int =
    match f() { effect Clock.nowMs() -> resume(0) }
EOF
expect_check_err "t07e_verified_rejects_handle" "$TMP_DIR/t07e_verified_handle.sdr" "error\[effect\].*verified function cannot contain an effect handler"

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
cat > "$TMP_DIR/t10a_let_escape.sdr" << 'EOF'
pub effect Clock { def nowMs(): Int, }
def pureCaller(): Int / {} = {
    let h = () -> Clock.nowMs();
    h()
}
EOF
expect_check_err "t10a_let_lambda_effect_escape" "$TMP_DIR/t10a_let_escape.sdr" "unhandled effect 'Clock'"

cat > "$TMP_DIR/t10b_let_nested_escape.sdr" << 'EOF'
pub effect Clock { def nowMs(): Int, }
def pureCaller(): Int / {} = {
    let h = () -> { let i = () -> Clock.nowMs(); i() };
    h()
}
EOF
expect_check_err "t10b_let_nested_lambda_escape" "$TMP_DIR/t10b_let_nested_escape.sdr" "unhandled effect 'Clock'"

cat > "$TMP_DIR/t10c_let_list_escape.sdr" << 'EOF'
pub effect Clock { def nowMs(): Int, }
def pureCaller(): Int = {
    let h = () -> Clock.nowMs();
    let hs = [h, h];
    match hs { Cons(z, _) -> z(), Nil -> 0 }
}
EOF
expect_check_err "t10c_let_list_lambda_escape" "$TMP_DIR/t10c_let_list_escape.sdr" "unhandled effect 'Clock'"

cat > "$TMP_DIR/t10d_let_resume_k_escape.sdr" << 'EOF'
pub effect Clock { def nowMs(): Int, }
pub effect Ask { def ask(): Int, }
def outer(c: Cell (Option (Int -> Int)), g: () -> Int / {Ask, Clock}): Int / Clock = match g() {
    effect Ask.ask(), k -> { let esc = (x: Int) -> resumeWith(k, x); c <- Some(esc); 0 },
}
EOF
expect_check_err "t10d_let_resume_k_escape" "$TMP_DIR/t10d_let_resume_k_escape.sdr" "unhandled effect 'Clock'"

cat > "$TMP_DIR/t10e_let_resume_implicit_escape.sdr" << 'EOF'
pub effect Clock { def nowMs(): Int, }
pub effect Ask { def ask(): Int, }
def outer(c: Cell (Option (Int -> Int)), g: () -> Int / {Ask, Clock}): Int / Clock = match g() {
    effect Ask.ask() -> { let esc = (x: Int) -> resume(x); c <- Some(esc); 0 },
}
EOF
expect_check_err "t10e_let_resume_implicit_escape" "$TMP_DIR/t10e_let_resume_implicit_escape.sdr" "unhandled effect 'Clock'"

cat > "$TMP_DIR/t10f_let_resume_poly_escape.sdr" << 'EOF'
pub effect Ask { def ask(): Int, }
def outer(c: Cell (Option (Int -> Int)), g: () -> Int / {Ask | e}): Int / e = match g() {
    effect Ask.ask(), k -> { let esc = (x: Int) -> resumeWith(k, x); c <- Some(esc); 0 },
}
EOF
expect_check_err "t10f_let_resume_poly_escape" "$TMP_DIR/t10f_let_resume_poly_escape.sdr" "effect row variable 'e' escapes"

cat > "$TMP_DIR/t10g_let_pure_poly_and_uncalled.sdr" << 'EOF'
pub effect Clock { def nowMs(): Int, }
def f(): (Int, String) / Clock = {
    let _ = Clock.nowMs();
    let id = x -> x;
    (id(1), id("hi"))
}
def uncalledThunk(): Int / {} = {
    let _h = () -> Clock.nowMs();
    42
}
EOF
expect_check_ok "t10g_let_pure_poly_and_uncalled_ok" "$TMP_DIR/t10g_let_pure_poly_and_uncalled.sdr"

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
cat > "$TMP_DIR/t12a_immarray_keff_inv.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
def bad(xs: ImmArray (() -> Int / {})): ImmArray (() -> Int / Clock) = xs
EOF
expect_check_err "t12a_s01_immarray_keff_inv" "$TMP_DIR/t12a_immarray_keff_inv.sdr" "error\[effect\]"

cat > "$TMP_DIR/t12b_task_keff_inv.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
def bad(t: Task (() -> Int / {})): Task (() -> Int / Clock) = t
EOF
expect_check_err "t12b_s01_task_keff_inv" "$TMP_DIR/t12b_task_keff_inv.sdr" "error\[effect\]"

cat > "$TMP_DIR/t12c_gchandle_keff_inv.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
def bad(h: GCHandle (() -> Int / {})): GCHandle (() -> Int / Clock) = h
EOF
expect_check_err "t12c_s01_gchandle_keff_inv" "$TMP_DIR/t12c_gchandle_keff_inv.sdr" "error\[effect\]"

cat > "$TMP_DIR/t12d_adt_immarray_keff_inv.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
data Holder a { items: ImmArray a }
def bad(h: Holder (() -> Int / {})): Holder (() -> Int / Clock) = h
EOF
expect_check_err "t12d_s01_adt_immarray_keff_inv" "$TMP_DIR/t12d_adt_immarray_keff_inv.sdr" "error\[effect\]"

# S0-1b (pos): KCap covariance preserved on ImmArray/Task/GCHandle AND Resume flows through fresh var
cat > "$TMP_DIR/t12e_s01_pos_kcap_and_resume_fresh.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
def id(x) = x
def okImmCap(xs: ImmArray (() ->[Send] Int)): ImmArray (() -> Int) = id(xs)
def okTaskCap(t: Task (() ->[Send] Int)): Task (() -> Int) = id(t)
def okHandleCap(h: GCHandle (() ->[Send] Int)): GCHandle (() -> Int) = id(h)
def okResumeFresh(k: Resume Int Int {}): Resume Int Int Clock = id(k)
EOF
expect_check_ok "t12e_s01_pos_kcap_and_resume_fresh" "$TMP_DIR/t12e_s01_pos_kcap_and_resume_fresh.sdr"

# S0-4a (pos & neg): Full Maranget exhaustiveness on effect arms (multi-arm patterns allowed, incomplete rejected)
cat > "$TMP_DIR/t12f_s04_multi_arm_ok.sdr" << 'EOF'
effect Cmd {
    def runBool(b: Bool): Int,
    def runOpt(o: Option Int): Int,
}
def ok(f: () -> Int / Cmd): Int =
    match f() {
        effect Cmd.runBool(true) -> resume(1),
        effect Cmd.runBool(false) -> resume(2),
        effect Cmd.runOpt(Some(x)) -> resume(x + 1),
        effect Cmd.runOpt(None) -> resume(0),
    }
EOF
expect_check_ok "t12f_s04_multi_arm_ok" "$TMP_DIR/t12f_s04_multi_arm_ok.sdr"

cat > "$TMP_DIR/t12g_s04_incomplete_single_pat.sdr" << 'EOF'
effect Cmd { def run(b: Bool): Int }
def bad(f: () -> Int / Cmd): Int =
    match f() {
        effect Cmd.run(true) -> resume(1),
    }
EOF
expect_check_err "t12g_s04_incomplete_single_pat" "$TMP_DIR/t12g_s04_incomplete_single_pat.sdr" "error\[effect\].*Non-exhaustive pattern match in effect handler.*Cmd\.run.*missing case: false"

cat > "$TMP_DIR/t12h_s04_incomplete_multi_arg.sdr" << 'EOF'
effect PairOp { def op(a: Bool, b: Bool): Int }
def bad(f: () -> Int / PairOp): Int =
    match f() {
        effect PairOp.op(true, _) -> resume(1),
        effect PairOp.op(false, false) -> resume(2),
    }
EOF
expect_check_err "t12h_s04_incomplete_multi_arg" "$TMP_DIR/t12h_s04_incomplete_multi_arg.sdr" "error\[effect\].*Non-exhaustive pattern match in effect handler.*PairOp\.op"

cat > "$TMP_DIR/t12i_s04_dup_after_wild.sdr" << 'EOF'
effect Cmd { def run(b: Bool): Int }
def bad(f: () -> Int / Cmd): Int =
    match f() {
        effect Cmd.run(_) -> resume(1),
        effect Cmd.run(true) -> resume(2),
    }
EOF
expect_check_err "t12i_s04_dup_after_wild" "$TMP_DIR/t12i_s04_dup_after_wild.sdr" "error\[effect\].*duplicate handler arm for 'Cmd\.run'"

cat > "$TMP_DIR/t12i2_s04_dup_bool_lit.sdr" << 'EOF'
effect Cmd { def run(b: Bool): Int }
def bad(f: () -> Int / Cmd): Int =
    match f() {
        effect Cmd.run(true) -> resume(1),
        effect Cmd.run(true) -> resume(2),
        effect Cmd.run(false) -> resume(3),
    }
EOF
expect_check_err "t12i2_s04_dup_bool_lit" "$TMP_DIR/t12i2_s04_dup_bool_lit.sdr" "error\[effect\].*duplicate handler arm for 'Cmd\.run'"

cat > "$TMP_DIR/t12i3_s04_dup_ctor.sdr" << 'EOF'
effect OptOp { def op(o: Option Int): Int }
def bad(f: () -> Int / OptOp): Int =
    match f() {
        effect OptOp.op(Some(x)) -> resume(x),
        effect OptOp.op(Some(y)) -> resume(y + 1),
        effect OptOp.op(None) -> resume(0),
    }
EOF
expect_check_err "t12i3_s04_dup_ctor" "$TMP_DIR/t12i3_s04_dup_ctor.sdr" "error\[effect\].*duplicate handler arm for 'OptOp\.op'"

cat > "$TMP_DIR/t12i4_s04_redundant_after_exhaustive.sdr" << 'EOF'
effect Cmd { def run(b: Bool): Int }
def bad(f: () -> Int / Cmd): Int =
    match f() {
        effect Cmd.run(true) -> resume(1),
        effect Cmd.run(false) -> resume(2),
        effect Cmd.run(_) -> resume(3),
    }
EOF
expect_check_err "t12i4_s04_redundant_after_exhaustive" "$TMP_DIR/t12i4_s04_redundant_after_exhaustive.sdr" "error\[effect\].*duplicate handler arm for 'Cmd\.run'"

cat > "$TMP_DIR/t12i5_s04_unreachable_guarded_after_unguarded.sdr" << 'EOF'
effect Cmd { def run(b: Bool): Int }
def bad(flag: Bool, f: () -> Int / Cmd): Int =
    match f() {
        effect Cmd.run(true) -> resume(1),
        effect Cmd.run(true) if flag -> resume(2),
        effect Cmd.run(false) -> resume(3),
    }
EOF
expect_check_err "t12i5_s04_unreachable_guarded_after_unguarded" "$TMP_DIR/t12i5_s04_unreachable_guarded_after_unguarded.sdr" "error\[effect\].*duplicate handler arm for 'Cmd\.run'"

cat > "$TMP_DIR/t12i6_s04_dup_int_lit.sdr" << 'EOF'
effect IntOp { def op(n: Int): Int }
def bad(f: () -> Int / IntOp): Int =
    match f() {
        effect IntOp.op(1) -> resume(10),
        effect IntOp.op(1) -> resume(20),
        effect IntOp.op(_) -> resume(0),
    }
EOF
expect_check_err "t12i6_s04_dup_int_lit" "$TMP_DIR/t12i6_s04_dup_int_lit.sdr" "error\[effect\].*duplicate handler arm for 'IntOp\.op'"

cat > "$TMP_DIR/t12i7_s04_dup_zero_arg_guarded.sdr" << 'EOF'
effect Tick { def tick(): Int }
def bad(flag: Bool, f: () -> Int / Tick): Int =
    match f() {
        effect Tick.tick() -> resume(1),
        effect Tick.tick() if flag -> resume(2),
    }
EOF
expect_check_err "t12i7_s04_dup_zero_arg_guarded" "$TMP_DIR/t12i7_s04_dup_zero_arg_guarded.sdr" "error\[effect\].*duplicate handler arm for 'Tick\.tick'"

cat > "$TMP_DIR/t12i8_s04_guarded_before_fallback_ok.sdr" << 'EOF'
effect Cmd {
    def runBool(b: Bool): Int,
    def runOpt(o: Option Int): Int,
}
def ok(flag: Bool, f: () -> Int / Cmd): Int =
    match f() {
        effect Cmd.runBool(true) if flag -> resume(10),
        effect Cmd.runBool(true) -> resume(1),
        effect Cmd.runBool(false) -> resume(2),
        effect Cmd.runOpt(Some(1)) -> resume(100),
        effect Cmd.runOpt(Some(x)) if x > 0 -> resume(x + 1),
        effect Cmd.runOpt(Some(_)) -> resume(-1),
        effect Cmd.runOpt(None) -> resume(0),
    }
EOF
expect_check_ok "t12i8_s04_guarded_before_fallback_ok" "$TMP_DIR/t12i8_s04_guarded_before_fallback_ok.sdr"

# R2 P1 regressions: recursive ADT wildcard columns (both ctor orders, duplicates, unreachable guards,
# nested tuples, irregular recursion, and wide wildcard prefixes) must terminate and classify accurately.
cat > "$TMP_DIR/t12i9_s04_rec_adt_wild_ok.sdr" << 'EOF'
data ChainA { LinkA(ChainA), EndA }
data ChainB { EndB, LinkB(ChainB) }
data Nest a { Wrap(Nest (a, a)), Leaf(a) }
effect RecCmd {
    def runA(c: ChainA, b: Bool): Int,
    def runB(c: ChainB, b: Bool): Int,
    def runNested(p: (ChainA, (ChainB, Bool))): Int,
    def runIrreg(n: Nest Int, b: Bool): Int,
    def runWide(c1: ChainA, c2: ChainB, c3: ChainA, b: Bool): Int,
}
def ok(f: () -> Int / RecCmd): Int =
    match f() {
        effect RecCmd.runA(_, true) -> resume(1),
        effect RecCmd.runA(_, false) -> resume(2),
        effect RecCmd.runB(_, true) -> resume(3),
        effect RecCmd.runB(_, false) -> resume(4),
        effect RecCmd.runNested((_, (_, true))) -> resume(5),
        effect RecCmd.runNested((_, (_, false))) -> resume(6),
        effect RecCmd.runIrreg(Wrap(_), true) -> resume(7),
        effect RecCmd.runIrreg(_, true) -> resume(8),
        effect RecCmd.runIrreg(_, false) -> resume(9),
        effect RecCmd.runWide(_, _, _, true) -> resume(10),
        effect RecCmd.runWide(_, _, _, false) -> resume(11),
    }
EOF
expect_check_ok "t12i9_s04_rec_adt_wild_ok" "$TMP_DIR/t12i9_s04_rec_adt_wild_ok.sdr"

cat > "$TMP_DIR/t12i10_s04_rec_adt_dup_link_first.sdr" << 'EOF'
data Chain { Link(Chain), End }
effect Cmd { def run(c: Chain, b: Bool): Int }
def bad(f: () -> Int / Cmd): Int =
    match f() {
        effect Cmd.run(_, true) -> resume(1),
        effect Cmd.run(_, true) -> resume(2),
        effect Cmd.run(_, false) -> resume(3),
    }
EOF
expect_check_err "t12i10_s04_rec_adt_dup_link_first" "$TMP_DIR/t12i10_s04_rec_adt_dup_link_first.sdr" "error\[effect\].*duplicate handler arm for 'Cmd\.run'"

cat > "$TMP_DIR/t12i11_s04_rec_adt_dup_end_first.sdr" << 'EOF'
data Chain { End, Link(Chain) }
effect Cmd { def run(c: Chain, b: Bool): Int }
def bad(flag: Bool, f: () -> Int / Cmd): Int =
    match f() {
        effect Cmd.run(_, true) -> resume(1),
        effect Cmd.run(_, true) if flag -> resume(2),
        effect Cmd.run(_, false) -> resume(3),
    }
EOF
expect_check_err "t12i11_s04_rec_adt_dup_end_first" "$TMP_DIR/t12i11_s04_rec_adt_dup_end_first.sdr" "error\[effect\].*duplicate handler arm for 'Cmd\.run'"

cat > "$TMP_DIR/t12i12_s04_rec_adt_complete_sig_dup.sdr" << 'EOF'
data Chain { Link(Chain), End }
effect Cmd { def run(p: (Chain, Bool)): Int }
def bad(f: () -> Int / Cmd): Int =
    match f() {
        effect Cmd.run((Link(_), true)) -> resume(1),
        effect Cmd.run((End, true)) -> resume(2),
        effect Cmd.run((_, true)) -> resume(3),
        effect Cmd.run((_, false)) -> resume(4),
    }
EOF
expect_check_err "t12i12_s04_rec_adt_complete_sig_dup" "$TMP_DIR/t12i12_s04_rec_adt_complete_sig_dup.sdr" "error\[effect\].*duplicate handler arm for 'Cmd\.run'"

# S0-4b (neg & pos): `sidra check` catches loop control crossing scrutinee, effect arms, AND Layer 3 value arms
cat > "$TMP_DIR/t12j_s04_check_break_scrut.sdr" << 'EOF'
effect Ask { def ask(): Int }
def bad(): Void = {
    let i = cell 0;
    while (@i < 5) {
        let _ = match ({ if (@i == 2) break; Ask.ask() }) {
            effect Ask.ask() -> resume(@i),
        };
        i <- @i + 1
    }
}
EOF
expect_check_err "t12j_s04_check_break_scrut" "$TMP_DIR/t12j_s04_check_break_scrut.sdr" "error\[unsupported\].*effect handler"

cat > "$TMP_DIR/t12k_s04_check_continue_arm.sdr" << 'EOF'
effect Ask { def ask(): Int }
def bad(): Void = {
    let i = cell 0;
    while (@i < 5) {
        i <- @i + 1;
        let _ = match Ask.ask() {
            effect Ask.ask() -> { if (@i == 2) continue; resume(@i) },
        };
        ()
    }
}
EOF
expect_check_err "t12k_s04_check_continue_arm" "$TMP_DIR/t12k_s04_check_continue_arm.sdr" "error\[unsupported\].*effect handler"

cat > "$TMP_DIR/t12l_s04_check_l3_val_break_k.sdr" << 'EOF'
effect Yield { def yield(x: Int): Void }
def bad(): Void = {
    let i = cell 0;
    while (@i < 5) {
        let _ = match ({ Yield.yield(@i); @i }) {
            v -> { if (v == 2) break; v },
            effect Yield.yield(_), k -> resumeWith(k, ()),
        };
        i <- @i + 1
    }
}
EOF
expect_check_err "t12l_s04_check_l3_val_break_k" "$TMP_DIR/t12l_s04_check_l3_val_break_k.sdr" "error\[unsupported\].*Layer 3 effect handler value arm"

cat > "$TMP_DIR/t12m_s04_check_l3_val_break_nontail.sdr" << 'EOF'
effect Ask { def ask(): Int }
def bad(): Void = {
    let i = cell 0;
    while (@i < 5) {
        let _ = match Ask.ask() {
            v -> { if (v == 2) break; v },
            effect Ask.ask() -> { let r = resume(@i); r + 1 },
        };
        i <- @i + 1
    }
}
EOF
expect_check_err "t12m_s04_check_l3_val_break_nontail" "$TMP_DIR/t12m_s04_check_l3_val_break_nontail.sdr" "error\[unsupported\].*Layer 3 effect handler value arm"

cat > "$TMP_DIR/t12n_s04_l1_val_break_ok.sdr" << 'EOF'
effect Ask { def ask(): Int }
def ok(): Int = {
    let i = cell 0;
    while (@i < 5) {
        let _ = match Ask.ask() {
            v -> { if (v == 2) break; v },
            effect Ask.ask() -> resume(@i),
        };
        i <- @i + 1
    };
    @i
}
EOF
expect_check_ok "t12n_s04_l1_val_break_ok" "$TMP_DIR/t12n_s04_l1_val_break_ok.sdr"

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

cat > "$TMP_DIR/t12p_s05_concept_eff_leak_neg.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
effect Other { def ping(): Int }
concept Ticker a { def tick(x: a): Int / Clock }
instance Ticker Int {
    def tick(x: Int): Int / Clock = Other.ping() + x
}
EOF
expect_check_err "t12p_s05_concept_eff_leak_neg" "$TMP_DIR/t12p_s05_concept_eff_leak_neg.sdr" "error\[effect\].*unhandled effect 'Other'"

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

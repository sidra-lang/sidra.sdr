#!/bin/sh
# PR 1a Algebraic Effects test suite:
# - Frontend syntax (effect decls, `/` rows, `match ... { effect Op(args)[, k] -> ... }`, zero new keywords)
# - Effect inference (flexible HOF vars, Carafe pure callback pattern, multi-effect, 3-param `Resume a r e`)
# - Negative diagnostics (`error[effect]`, kind errors, Resume soundness, `!Send`, `fiberSpawn`, contracts, Core guard)
# - 5 Compiler Invariants (order independence incl. Wave-0 forwarder/mutual-rec, 20-layer diamond DAG,
#   shadowing + `!Send`, `SIDRA_JOBS=1` vs `4` + `.sdri` v10 cache round-trip, `fmt`/`doc`/`verify`)
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_effects_pr1a.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

PASS=0

expect_check_ok() {
    name="$1"
    file="$2"
    shift 2
    if ! "$SIDRA_BIN" check --no-project --no-cache "$@" "$file" >/dev/null 2>"$TMP_DIR/err.txt"; then
        echo "FAIL [$name]: expected sidra check to succeed, got:" >&2
        cat "$TMP_DIR/err.txt" >&2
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
    out="$("$SIDRA_BIN" check --no-project --no-cache "$file" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [$name]: expected sidra check to fail matching '$pattern', but it succeeded" >&2
        exit 1
    fi
    if ! printf '%s\n' "$out" | grep -E -q "$pattern"; then
        echo "FAIL [$name]: expected error matching '$pattern', got:" >&2
        printf '%s\n' "$out" >&2
        exit 1
    fi
    echo "PASS [$name]"
    PASS=$((PASS + 1))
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
def invokeResume(k: Resume Int Int e, v: Int): Int / e = resume(k, v)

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

def runPure(k: Resume Int Int {}): Int = resume(k, 1)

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
        effect Ask.ask(), k -> fiberAwait(fiberSpawn(() -> resume(k, 1))),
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

# 2m. Core lowering (`-e`) reports clean `error[unsupported]` instead of crashing
cat > "$TMP_DIR/t02m_core_guard.sdr" << 'EOF'
effect Clock { def nowMs(): Int }
def main(): Int = match Clock.nowMs() { effect Clock.nowMs() -> resume(1) }
EOF
set +e
core_out="$("$SIDRA_BIN" --no-project --no-cache -e "$TMP_DIR/t02m_core_guard.sdr" -o "$TMP_DIR/t02m.ll" 2>&1)"
core_rc=$?
set -e
if [ "$core_rc" -eq 0 ] || ! printf '%s\n' "$core_out" | grep -q "error\[unsupported\]"; then
    echo "FAIL [t02m_core_lowering_guard]: expected error[unsupported], rc=$core_rc out=$core_out" >&2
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

SIDRA_ABS="$SIDRA_BIN"
case "$SIDRA_ABS" in
    /*) ;;
    *) SIDRA_ABS="$(pwd)/$SIDRA_BIN" ;;
esac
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
if ! grep -r -q -a "#sdri-v10" "$TMP_DIR/sdri_cache/proj/sdri" 2>/dev/null; then
    echo "FAIL [t06b_sdri_v10_header]: expected #sdri-v10 header in $TMP_DIR/sdri_cache/proj/sdri" >&2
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
EOF

cat > "$TMP_DIR/poison_pkg/src/main.sdr" << 'EOF'
use std.list.{listMap}
use hofs.{myMap}

def main(): Int = {
    let a = myMap([1, 2], x -> x + 1);
    let b = listMap(a, x -> x * 2);
    match b { Cons(h, _) -> h, Nil -> 0 }
}
EOF

(cd "$TMP_DIR/poison_pkg" && SIDRA_CACHE_DIR="$TMP_DIR/poison_cache" SIDRA_JOBS=4 "$SIDRA_ABS" check >/dev/null)

cat > "$TMP_DIR/poison_pkg/src/main.sdr" << 'EOF'
use std.list.{listMap}
use hofs.{myMap}

effect Clock {
    def nowMs(): Int,
}

def runWithClock(): List Int / Clock = {
    let a = myMap([1, 2], x -> x + Clock.nowMs());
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
use hofs.{myMap}

effect Clock {
    def nowMs(): Int,
}

def runWithClock(): List Int / Clock = {
    let a = myMap([1, 2, 3], x -> x + Clock.nowMs());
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

echo "PASS [effects_pr1a]: all $PASS algebraic effects PR 1a checks passed!"

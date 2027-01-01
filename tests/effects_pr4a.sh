#!/bin/sh
# PR 4a Algebraic Effects test suite:
# - Non-native Selective CPS Layer 3 (WasmGC -O2/-O0, JS -O2/-O0, `sidra eval`, REPL) parity with Native (-O2/--dev):
#   explicit `, k`, `resume`/`discontinue`/`tryDiscontinue`, deep multi-yield, implicit non-tail/cond/guard/defer,
#   first-class `Resume` scheduler, polymorphic `applyK`, first-class prim refs, nested 2- & 3-level L3 prompts,
#   L3-in-arm, outer/inner L2 Fail + defer during discontinue, mixed L1+L2+L3 handler, CPS guard in `match`,
#   O(1)-stack CPS `while` + tail-`resume` trampoline (3,000 yields/loop across single, outer-L2, and nested-L3),
#   escaped `Resume` lexical capture, transitive `Resume`-in-`Resume`, lexical shadowing (same-type, type-changing,
#   defer, closure, pattern), single-eval CPS match scrutinees, and implicit-arm outer-abort `defer` cleanup.
# - Fail-closed runtime panic contracts + same-instance/REPL recovery across ALL 4 backends (Native, WasmGC, JS, Interp):
#   double resume, double discontinue, resume-after-discontinue, discontinue-after-resume,
#   exited L2 prompt, exited outer L3 prompt, suspend-during-unwind + post-panic same-instance/REPL recovery.
# - Zero-overhead guarantee with positive control: pure/L1/L2 Core IR emits zero `$EffCpsStep` / `$eff$cps$` symbols.
# - 5 Compiler Invariants across Selective CPS (including dirty-module `.sdri` cache hit & `verify` pure `ensures`).
set -eu

SIDRA_TEST_PREFIX="sidra_effects_pr4"
. "$(dirname "$0")/lib_test.sh"

expect_panic_all_targets() {
    name="$1"
    src="$2"
    pattern="$3"

    # 1. Interp (`sidra eval`)
    set +e
    out="$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$src" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
        echo "FAIL [${name}_eval]: expected panic matching '$pattern' (rc=$rc, out=$out)" >&2
        exit 1
    fi
    echo "PASS [${name}_eval]"
    PASS=$((PASS + 1))

    # 2. Native -O2
    "$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$src" -o "$TMP_DIR/${name}_nat$EXE_EXT"
    set +e
    out="$("$TMP_DIR/${name}_nat$EXE_EXT" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
        echo "FAIL [${name}_native]: expected panic matching '$pattern' (rc=$rc, out=$out)" >&2
        exit 1
    fi
    echo "PASS [${name}_native]"
    PASS=$((PASS + 1))

    if command -v node >/dev/null 2>&1; then
        # 3. JS -O2
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O2 "$src" -o "$TMP_DIR/${name}_js.mjs"
        set +e
        out="$(node "$TMP_DIR/${name}_js.mjs" 2>&1)"
        rc=$?
        set -e
        if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
            echo "FAIL [${name}_js]: expected panic matching '$pattern' (rc=$rc, out=$out)" >&2
            exit 1
        fi
        echo "PASS [${name}_js]"
        PASS=$((PASS + 1))

        # 4. WasmGC -O2
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 "$src" -o "$TMP_DIR/${name}_wgc.wasm"
        set +e
        out="$(run_wgc "$TMP_DIR/${name}_wgc.wasm" "$TMP_DIR/${name}_wgc.mjs" 2>&1)"
        rc=$?
        set -e
        if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
            echo "FAIL [${name}_wgc]: expected panic matching '$pattern' (rc=$rc, out=$out)" >&2
            exit 1
        fi
        echo "PASS [${name}_wgc]"
        PASS=$((PASS + 1))
    fi
}

# ============================================================================
# 1. Core Layer 3 Selective CPS Parity Across All 5 Modes
# ============================================================================

# Migrated t01_core_l3_cps (all 7 modes) to tests/cases/migrated/effects_pr4a/

# ============================================================================
# 2. Nested 2-/3-Level L3 + L2 + L1, Escaped Resume, CPS Match Guard & Implicit Abort Defer
# ============================================================================

# Migrated t02_nested_escape_cps (all 7 modes) to tests/cases/migrated/effects_pr4a/

# ============================================================================
# 3. Fail-Closed Runtime Panic Contracts Across All 4 Backends
# ============================================================================

cat > "$TMP_DIR/t03a_double_resume.sdr" << 'EOF'
effect Ask { def ask(): Int }
def main(): Int = match Ask.ask() {
    effect Ask.ask(), k -> { let _ = resumeWith(k, 1); resumeWith(k, 2) },
}
EOF
expect_panic_all_targets "t03a_double_resume" "$TMP_DIR/t03a_double_resume.sdr" "continuation already resumed"

cat > "$TMP_DIR/t03b_double_discontinue.sdr" << 'EOF'
effect Ask { def ask(): Int }
def main(): Int = match Ask.ask() {
    effect Ask.ask(), k -> { discontinue(k); discontinue(k); 0 },
}
EOF
expect_panic_all_targets "t03b_double_discontinue" "$TMP_DIR/t03b_double_discontinue.sdr" "continuation already resumed"

cat > "$TMP_DIR/t03c_resume_after_discontinue.sdr" << 'EOF'
effect Ask { def ask(): Int }
def main(): Int = match Ask.ask() {
    effect Ask.ask(), k -> { discontinue(k); resumeWith(k, 1) },
}
EOF
expect_panic_all_targets "t03c_resume_after_discontinue" "$TMP_DIR/t03c_resume_after_discontinue.sdr" "continuation already resumed"

cat > "$TMP_DIR/t03d_exited_l2_prompt.sdr" << 'EOF'
use std.option.{Option, Some, None}
effect Fail { def fail(): Never }
effect Yield { def yield(): Void }
def main(): Int = {
    let saved: Cell (Option (Resume Void Int Fail)) = cell None;
    let _ = match {
        match { Yield.yield(); Fail.fail() } {
            effect Yield.yield(), k -> { saved <- Some(k); 0 },
        }
    } {
        effect Fail.fail() -> 1,
    };
    match @saved {
        Some(k) -> match resumeWith(k, ()) {
            effect Fail.fail() -> 2,
        },
        None -> 0,
    }
}
EOF
expect_panic_all_targets "t03d_exited_l2_prompt" "$TMP_DIR/t03d_exited_l2_prompt.sdr" "already exited"

cat > "$TMP_DIR/t03e_exited_outer_l3_prompt.sdr" << 'EOF'
use std.option.{Option, Some, None}
effect Outer { def out(): Int }
effect Inner { def inn(): Int }
def main(): Int = {
    let saved: Cell (Option (Resume Int Int Outer)) = cell None;
    let _ = match {
        match {
            let a = Inner.inn();
            let b = Outer.out();
            a + b
        } {
            effect Inner.inn(), k -> { saved <- Some(k); 0 },
        }
    } {
        effect Outer.out(), k -> resumeWith(k, 10),
    };
    match @saved {
        Some(k) -> match resumeWith(k, 1) {
            effect Outer.out(), k2 -> resumeWith(k2, 2),
        },
        None -> 0,
    }
}
EOF
expect_panic_all_targets "t03e_exited_outer_l3_prompt" "$TMP_DIR/t03e_exited_outer_l3_prompt.sdr" "already exited"

cat > "$TMP_DIR/t03f_suspend_during_unwind.sdr" << 'EOF'
effect Ask { def ask(): Int }
def main(): Int = match {
    defer { let _ = Ask.ask(); () };
    Ask.ask()
} {
    effect Ask.ask(), k -> { discontinue(k); 0 },
}
EOF
expect_panic_all_targets "t03f_suspend_during_unwind" "$TMP_DIR/t03f_suspend_during_unwind.sdr" "suspend|unwind|discontinue"

# ============================================================================

# ============================================================================
# 4. Zero-Overhead Guarantee for Pure / Layer 1 / Layer 2 Programs
# ============================================================================

# Migrated t04_pure_l1_l2 (all 7 modes) to tests/cases/migrated/effects_pr4a/
# Positive control + negative assertion on Core IR (both JS and WasmGC targets)
for tgt in js wasm-gc; do
    ext="mjs"
    if [ "$tgt" = "wasm-gc" ]; then ext="wasm"; fi
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target "$tgt" -O2 --dump-core "$TMP_DIR/t04_pos_${tgt}.core" "$(dirname "$0")/cases/migrated/effects_pr4a/t01_core_l3_cps_o2.sdr" -o "$TMP_DIR/t04_pos_${tgt}.${ext}"
    if ! grep -Fq '$EffCpsStep' "$TMP_DIR/t04_pos_${tgt}.core" || ! grep -Fq '$eff$cps$' "$TMP_DIR/t04_pos_${tgt}.core"; then
        echo "FAIL [t04_zero_cps_pos_control_${tgt}]: positive control L3 Core IR must contain CPS symbols" >&2
        exit 1
    fi
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target "$tgt" -O2 --dump-core "$TMP_DIR/t04_neg_${tgt}.core" "$(dirname "$0")/cases/migrated/effects_pr4a/t04_pure_l1_l2_o2.sdr" -o "$TMP_DIR/t04_neg_${tgt}.${ext}"
    if grep -Fq '$EffCpsStep' "$TMP_DIR/t04_neg_${tgt}.core" || grep -Fq '$eff$cps$' "$TMP_DIR/t04_neg_${tgt}.core" || grep -Fq '$CpsSuspend' "$TMP_DIR/t04_neg_${tgt}.core"; then
        echo "FAIL [t04_zero_cps_overhead_${tgt}]: unexpected CPS symbols in pure L1/L2 Core IR" >&2
        exit 1
    fi
done
echo "PASS [t04_zero_cps_overhead_core]"
PASS=$((PASS + 1))

# ============================================================================
# 4b. Round-1 Review Regressions (P1-1 Shadowing, P1-2 Single-Eval Match Guard,
#     P1-3 O(1)-Stack 3000-Yield Tail-Resume, P1-4 Post-Unwind-Panic Recovery)
# ============================================================================

# P1-1: Lexical shadowing (same-type let, different-type let, defer cleanup, closure, pattern)
# Migrated t04b_p1_1_shadowing (all 7 modes) to tests/cases/migrated/effects_pr4a/

# P1-2: Single-evaluation match scrutinee across failing CPS guards, pattern mismatches & cell mutation
# Migrated t04b_p1_2_guard_single_eval (all 7 modes) to tests/cases/migrated/effects_pr4a/

# P1-3: O(1)-stack 3,000-yield tail-resume (single L3 + outer-L2 + L3 across all 7 modes; nested 2-level L3 across CPS & native -O2)
# Migrated t04b_p1_3_trampoline_3000 (all 7 modes) to tests/cases/migrated/effects_pr4a/

# P1-3 (Round 2 unified CPS calling convention): O(1)-stack 3,000-yield tail-resume across
# L2-guarded `match` (true / false / abort), `let f = resumeWith` alias, generic `applyK`,
# ADT-wrapped `Resume`, and non-tail `resume` + LIFO `defer` cleanup — zero syntax whitelisting.
# Migrated t04b_p1_3_unified_tail_cps (all 7 modes) to tests/cases/migrated/effects_pr4a/

repl_tail_out="$(printf ':load %s\nmain()\n:quit\n' "$(dirname "$0")/cases/migrated/effects_pr4a/t04b_p1_3_unified_tail_cps_o2.sdr" | "$ABS_SIDRA_BIN" repl --no-project 2>&1)"
if ! printf '%s\n' "$repl_tail_out" | grep -Fq "3000:-7:-1:3000:3000:3000:93|D2:D1:H2:H1:"; then
    echo "FAIL [t04b_p1_3_unified_tail_cps_repl]: unexpected REPL output: $repl_tail_out" >&2
    exit 1
fi
echo "PASS [t04b_p1_3_unified_tail_cps_repl]"
PASS=$((PASS + 1))

cat > "$TMP_DIR/t04b_p1_3_nested_3000.sdr" << 'EOF'
use std.str.intToStr
effect Yield { def send(x: Int): Void }
effect Tick { def tick(): Void }
def main(): Void = {
    let n3 = cell 0;
    let r3 = match (match {
        for () {
            if (@n3 < 1500) {
                Yield.send(@n3);
                Tick.tick();
                n3 <- @n3 + 1;
                continue()
            }
        };
        @n3
    } {
        v -> v,
        effect Yield.send(_), k -> resumeWith(k, ()),
    }) {
        v -> v,
        effect Tick.tick(), k -> resumeWith(k, ()),
    };
    printLn(intToStr(r3))
}
EOF
assert_eq "t04b_p1_3_nested_eval" "1500" "$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/t04b_p1_3_nested_3000.sdr")"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t04b_p1_3_nested_3000.sdr" -o "$TMP_DIR/p1_3_nest_o2$EXE_EXT"
set +e
P1_3_NEST_OUT="$("$TMP_DIR/p1_3_nest_o2$EXE_EXT" 2>"$TMP_DIR/p1_3_nest_o2.err")"
P1_3_NEST_RC=$?
set -e
if [ "$P1_3_NEST_RC" -ne 0 ] || [ "$P1_3_NEST_OUT" != "1500" ]; then
    echo "FAIL [t04b_p1_3_nested_native_o2]: rc=$P1_3_NEST_RC out='$P1_3_NEST_OUT' stderr='$(cat "$TMP_DIR/p1_3_nest_o2.err")'" >&2
    exit 1
fi
echo "PASS [t04b_p1_3_nested_native_o2]: $P1_3_NEST_OUT"
PASS=$((PASS + 1))
if command -v node >/dev/null 2>&1; then
    for opt in 2 0; do
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js "-O${opt}" "$TMP_DIR/t04b_p1_3_nested_3000.sdr" -o "$TMP_DIR/p1_3_nest_js${opt}.mjs"
        assert_eq "t04b_p1_3_nested_js_o${opt}" "1500" "$(node "$TMP_DIR/p1_3_nest_js${opt}.mjs")"
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc "-O${opt}" "$TMP_DIR/t04b_p1_3_nested_3000.sdr" -o "$TMP_DIR/p1_3_nest_wgc${opt}.wasm"
        assert_eq "t04b_p1_3_nested_wgc_o${opt}" "1500" "$(run_wgc "$TMP_DIR/p1_3_nest_wgc${opt}.wasm" "$TMP_DIR/p1_3_nest_wgc${opt}.mjs")"
    done
fi

# P1-4: Post-unwind-panic recovery in the SAME JS / WasmGC module instance & REPL session
cat > "$TMP_DIR/t04b_p1_4_recover.sdr" << 'EOF'
effect Ask { def ask(n: Int): Int }
effect Inner { def ping(): Int }

pub def good(): Int = match Ask.ask(2) { effect Ask.ask(n), k -> resumeWith(k, n) }
pub def bad(): Int = match { defer { let _ = Ask.ask(3); () }; Ask.ask(1) } {
    effect Ask.ask(_), k -> { discontinue(k); 0 },
}
pub def badNested(): Int = match (match {
    defer { let _ = Inner.ping(); () };
    Ask.ask(1)
} {
    v -> v,
    effect Inner.ping(), k -> resumeWith(k, 7),
}) {
    v -> v,
    effect Ask.ask(_), k -> { discontinue(k); 0 },
}
def main(): Void = ()
EOF
if command -v node >/dev/null 2>&1; then
    cat > "$TMP_DIR/t04b_p1_4_run.mjs" << 'EOF'
const api = await import('./' + process.argv[2] + '.mjs');
const out = [];
for (const fn of ['good', 'bad', 'good', 'badNested', 'good']) {
    try { out.push(fn + ':' + String(api[fn]())); }
    catch (e) { out.push(fn + ':caught:' + (String(e.message || e).includes('discontinue/unwind') ? 'unwind' : String(e.message || e))); }
}
console.log(out.join('|'));
EOF
    for opt in 0 2; do
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js "-O${opt}" --export good --export bad --export badNested "$TMP_DIR/t04b_p1_4_recover.sdr" -o "$TMP_DIR/p1_4_js${opt}.mjs"
        rec_js="$(cd "$TMP_DIR" && node t04b_p1_4_run.mjs "p1_4_js${opt}")"
        assert_eq "t04b_p1_4_recover_js_o${opt}" "good:2|bad:caught:unwind|good:2|badNested:caught:unwind|good:2" "$rec_js"

        "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc "-O${opt}" --export good --export bad --export badNested "$TMP_DIR/t04b_p1_4_recover.sdr" -o "$TMP_DIR/p1_4_wgc${opt}.wasm"
        rec_wgc="$(cd "$TMP_DIR" && node t04b_p1_4_run.mjs "p1_4_wgc${opt}" 2>/dev/null)"
        assert_eq "t04b_p1_4_recover_wgc_o${opt}" "good:2|bad:caught:unwind|good:2|badNested:caught:unwind|good:2" "$rec_wgc"
    done
fi
cat > "$TMP_DIR/t04b_p1_4_ask.sdr" << 'EOF'
effect Ask { def ask(n: Int): Int }
EOF
cat > "$TMP_DIR/t04b_p1_4.repl" << EOF
:load $TMP_DIR/t04b_p1_4_ask.sdr
match Ask.ask(2) { effect Ask.ask(n), k -> resumeWith(k, n) }
match { defer { let _ = Ask.ask(3); () }; Ask.ask(1) } { effect Ask.ask(n), k -> { discontinue(k); 0 } }
match Ask.ask(5) { effect Ask.ask(n), k -> resumeWith(k, n) }
:quit
EOF
repl_rec_out="$("$ABS_SIDRA_BIN" repl --no-project < "$TMP_DIR/t04b_p1_4.repl" 2>&1)"
if ! printf '%s\n' "$repl_rec_out" | grep -Fq "=> 2 : () -> Int" || ! printf '%s\n' "$repl_rec_out" | grep -Fq "discontinue/unwind" || ! printf '%s\n' "$repl_rec_out" | grep -Fq "=> 5 : () -> Int"; then
    echo "FAIL [t04b_p1_4_recover_repl]: unexpected REPL output: $repl_rec_out" >&2
    exit 1
fi
echo "PASS [t04b_p1_4_recover_repl]"
PASS=$((PASS + 1))

# ============================================================================
# 5. Pre-Round-1 Compiler Invariant Checklist (All 5 Invariants)
# ============================================================================

# Invariant 1: Order independence (effect row & arm order swapped yields identical semantics)
# Migrated t08a_ord1 & t08a_ord2 (all 7 modes each) to tests/cases/migrated/effects_pr4a/

# Invariant 2: Diamond DAG + Resume subeffect coercion (pure -> L1 & pure -> L3 CPS) across all 5 modes
# Migrated t08b_dag_coerce (all 7 modes) to tests/cases/migrated/effects_pr4a/

# Invariant 3: Shadowing (`resume` shadowing), HOF `listMap` in CPS, & `!Send (Resume)`
# Migrated t08c_shadow (all 7 modes) to tests/cases/migrated/effects_pr4a/

# Migrated t08c_hof_cps (all 7 modes) to tests/cases/migrated/effects_pr4a/

# Migrated 1 case(s) to tests/cases/migrated/effects_pr4a/ (t08c_not_send_resume)

# Invariant 4: Multi-module SIDRA_JOBS=1 vs 4 + `.sdri` cache consistency across Native/JS/WasmGC
mkdir -p "$TMP_DIR/inv4/src"
cat > "$TMP_DIR/inv4/sidra.toml" << 'EOF'
name = "inv4_pr4a"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TMP_DIR/inv4/src/worker.sdr" << 'EOF'
pub effect State { def get(): Int, def put(v: Int): Void }
pub effect Yield { def yield(x: Int): Void }
pub def genAndTick(): Void / {State, Yield} = {
    State.put(State.get() + 1);
    Yield.yield(State.get() + 10);
    State.put(State.get() + 2);
    Yield.yield(State.get() + 10)
}
EOF
cat > "$TMP_DIR/inv4/src/main.sdr" << 'EOF'
use std.str.{intToStr, strJoin}
use std.control.map
use std.list.listRev
use worker.{State, Yield, genAndTick}
def main(): Void = {
    let st = cell 5;
    let ys: Cell (List Int) = cell Nil;
    let _ = match (match genAndTick() {
        () -> (),
        effect Yield.yield(x), k -> { ys <- Cons(x, @ys); resumeWith(k, ()) },
    }) {
        effect State.get() -> resume(@st),
        effect State.put(v) -> { st <- v; resume(()) },
    };
    printLn(strJoin(map(listRev(@ys), intToStr), ",") + "|" + intToStr(@st))
}
EOF
(cd "$TMP_DIR/inv4" && SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" SIDRA_JOBS=1 "$ABS_SIDRA_BIN" check --no-cache >/dev/null)
(cd "$TMP_DIR/inv4" && SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" SIDRA_JOBS=4 "$ABS_SIDRA_BIN" check --no-cache >/dev/null)
inv4_miss="$(cd "$TMP_DIR/inv4" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" SIDRA_JOBS=4 "$ABS_SIDRA_BIN" check 2>&1)"
inv4_hit="$(cd "$TMP_DIR/inv4" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" SIDRA_JOBS=4 "$ABS_SIDRA_BIN" check 2>&1)"
if ! printf '%s\n' "$inv4_miss" | grep -Fq "check=miss" || ! printf '%s\n' "$inv4_hit" | grep -Fq "check=hit"; then
    echo "FAIL [t08d_inv4_cache_stats_warm]: expected check=miss then check=hit (miss=$inv4_miss, hit=$inv4_hit)" >&2
    exit 1
fi
(cd "$TMP_DIR/inv4" && SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/inv4_nat$EXE_EXT")
assert_eq "t08d_inv4_native" "16,18|8" "$("$TMP_DIR/inv4_nat$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    (cd "$TMP_DIR/inv4" && SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" "$ABS_SIDRA_BIN" build --target js -O2 -o "$TMP_DIR/inv4_js.mjs")
    assert_eq "t08d_inv4_js" "16,18|8" "$(node "$TMP_DIR/inv4_js.mjs")"
    (cd "$TMP_DIR/inv4" && SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" "$ABS_SIDRA_BIN" build --target wasm-gc -O2 -o "$TMP_DIR/inv4_wgc.wasm")
    assert_eq "t08d_inv4_wgc" "16,18|8" "$(run_wgc "$TMP_DIR/inv4_wgc.wasm" "$TMP_DIR/inv4_wgc.mjs")"
fi
# Dirty entry module after warm `.sdri` cache (worker stays cached via `.sdri`)
cat > "$TMP_DIR/inv4/src/main.sdr" << 'EOF'
use std.str.{intToStr, strJoin}
use std.control.map
use std.list.listRev
use worker.{State, Yield, genAndTick}
def main(): Void = {
    let st = cell 7;
    let ys: Cell (List Int) = cell Nil;
    let _ = match (match genAndTick() {
        () -> (),
        effect Yield.yield(x), k -> { ys <- Cons(x, @ys); resumeWith(k, ()) },
    }) {
        effect State.get() -> resume(@st),
        effect State.put(v) -> { st <- v; resume(()) },
    };
    printLn(strJoin(map(listRev(@ys), intToStr), ",") + "|" + intToStr(@st))
}
EOF
inv4_sdri="$(cd "$TMP_DIR/inv4" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" SIDRA_JOBS=4 "$ABS_SIDRA_BIN" check 2>&1)"
if ! printf '%s\n' "$inv4_sdri" | grep -Fq "check=sdri_hit"; then
    echo "FAIL [t08d_inv4_cache_stats_sdri]: expected check=sdri_hit on dirty entry module (out=$inv4_sdri)" >&2
    exit 1
fi
echo "PASS [t08d_inv4_cache_stats]"
PASS=$((PASS + 1))
(cd "$TMP_DIR/inv4" && SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/inv4_nat2$EXE_EXT")
assert_eq "t08d_inv4_dirty_native" "18,20|10" "$("$TMP_DIR/inv4_nat2$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    (cd "$TMP_DIR/inv4" && SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" "$ABS_SIDRA_BIN" build --target js -O2 -o "$TMP_DIR/inv4_js2.mjs")
    assert_eq "t08d_inv4_dirty_js" "18,20|10" "$(node "$TMP_DIR/inv4_js2.mjs")"
    (cd "$TMP_DIR/inv4" && SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" "$ABS_SIDRA_BIN" build --target wasm-gc -O2 -o "$TMP_DIR/inv4_wgc2.wasm")
    assert_eq "t08d_inv4_dirty_wgc" "18,20|10" "$(run_wgc "$TMP_DIR/inv4_wgc2.wasm" "$TMP_DIR/inv4_wgc2.mjs")"
fi

# Invariant 5: `verify` rejects effectful calls in `verified def` & preserves `ensures` on pure functions
cat > "$TMP_DIR/t08e_verify_reject.sdr" << 'EOF'
effect State { def get(): Int }
verified def bad(x: Int): Int
    requires x >= 0
= x + State.get()
EOF
set +e
ver_out="$("$ABS_SIDRA_BIN" verify --no-project --no-cache "$TMP_DIR/t08e_verify_reject.sdr" 2>&1)"
ver_rc=$?
set -e
if [ "$ver_rc" -eq 0 ] || ! printf '%s\n' "$ver_out" | grep -Eq "error\[effect\]"; then
    echo "FAIL [t08e_verify_reject]: expected error[effect] (rc=$ver_rc, out=$ver_out)" >&2
    exit 1
fi
echo "PASS [t08e_verify_reject]"
PASS=$((PASS + 1))

# Normally covered by compiletest (@expect-verify-proved: 1); keep guarded fallback so SIDRA_SKIP_VERIFY=1 still runs it when Z3 is installed
if [ "${SIDRA_SKIP_VERIFY:-0}" = "1" ] && command -v z3 >/dev/null 2>&1; then
    _PR4A_MIG="$(cd "$(dirname "$0")" && pwd)/cases/migrated/effects_pr4a"
    ver_ok_out="$("$ABS_SIDRA_BIN" verify --no-project --no-cache --json "$_PR4A_MIG/t08e_verify_pure_ensures.sdr" 2>&1)"
    if ! printf '%s\n' "$ver_ok_out" | grep -Fq '"proved":1' || ! printf '%s\n' "$ver_ok_out" | grep -Fq '"failed":0'; then
        echo "FAIL [t08e_verify_pure_ensures]: expected pure ensures proved in effectful module (out=$ver_ok_out)" >&2
        exit 1
    fi
    echo "PASS [t08e_verify_pure_ensures]"
    PASS=$((PASS + 1))
fi

# ============================================================================
# 6. S0 Runtime Parity Tests (S0-4 multi-arm patterns + `, _k` auto-discontinue,
#    S0-5 Pass 0 data/concept `/ Eff`, S0-6 prefix-constrained HOFs)
# ============================================================================
# Migrated t09_s0_runtime_parity (all 7 modes) to tests/cases/migrated/effects_pr4a/

echo "PASS [effects_pr4a]: all $PASS algebraic effects PR 4a checks passed!"

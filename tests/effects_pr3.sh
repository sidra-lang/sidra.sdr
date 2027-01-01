#!/bin/sh
# PR 3 Algebraic Effects test suite (Layer 3 Native Fiber `Resume a r e` + `discontinue` + `$ev$heap$`):
# - Native 3-mode parity (`sidra eval`, Native LLVM `-O2`, Native `--dev`) + evacuating GC stress:
#   explicit `, k`, `resume`, `discontinue`, `tryDiscontinue` idempotency, deep handler multi-yield,
#   non-tail / conditional / guard / `defer`-spanning implicit `resume`, first-class `Resume` scheduler,
#   polymorphic `applyK`, first-class primitive refs, LIFO `defer` unwinding.
# - Nested Layer 3 + Layer 2 + Layer 1 composition (nested L3, L3-in-arm, outer/inner L2 Fail,
#   mixed L1+L2+L3 handler, value arm transformation).
# - Option A `$ev$heap$` escaping `Resume` from outer L1 `State` & outer L2 `Fail`, transitive
#   `Resume`-in-`Resume` Major GC survival, and 300+ forgotten `Resume` Phase 2 GC stack reclamation.
# - M:N `fiberSpawn` + `fiberYield` interop with Layer 3 under `SIDRA_FIBER_THREADS=4`.
# - Fail-closed runtime panic contracts (one-shot CAS, exited prompt, suspend-during-unwind).
# - LLVM IR contracts: pure L1/L2 zero `@sdr_eff_` pollution + Layer 3 `notail call` enforcement.
# - Target boundary diagnostics: `--target wasm-gc`, `--target js`, `--freestanding`, `verify`.
# - 5 Compiler Invariants: order independence, `Resume` subeffect coercion & diamond DAG,
#   user shadowing (`resume`/`discontinue`/`tryDiscontinue`) & `!Send (Resume)`,
#   multi-module `SIDRA_JOBS=1` vs `4` + `.sdri` cache reuse, and cross-mode consistency.
set -eu

SIDRA_TEST_PREFIX="sidra_effects_pr3"
. "$(dirname "$0")/lib_test.sh"

expect_runtime_panic() {
    name="$1"
    src="$2"
    pattern="$3"
    "$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$src" -o "$TMP_DIR/${name}$EXE_EXT"
    set +e
    out="$("$TMP_DIR/${name}$EXE_EXT" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [$name]: expected non-zero panic exit matching '$pattern', got exit 0 (out=$out)" >&2
        exit 1
    fi
    if ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
        echo "FAIL [$name]: panic output did not match '$pattern': $out" >&2
        exit 1
    fi
    echo "PASS [$name]"
    PASS=$((PASS + 1))
}

expect_cmd_err() {
    name="$1"
    pattern="$2"
    shift 2
    set +e
    out="$("$@" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [$name]: expected error matching '$pattern', got exit 0" >&2
        exit 1
    fi
    if ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
        echo "FAIL [$name]: error did not match '$pattern': $out" >&2
        exit 1
    fi
    if printf '%s\n' "$out" | grep -q "at byte "; then
        echo "FAIL [$name]: raw 'at byte N' leaked in diagnostic: $out" >&2
        exit 1
    fi
    echo "PASS [$name]"
    PASS=$((PASS + 1))
}

# ============================================================================
# 1. Core Layer 3 Semantics: `, k`, `resume`, `discontinue`, `tryDiscontinue`,
#    Deep Multi-Yield, Implicit Non-Tail / Cond / Guard / Defer, First-Class
#    `Resume` Scheduler, Polymorphic `applyK`, First-Class Prim Refs
# ============================================================================

# Migrated t01_core_l3 (eval, -O2, --dev, evac GC) to tests/cases/migrated/effects_pr3/

# ============================================================================
# 2. Nested Layer 3 + Layer 2 + Layer 1 Composition
# ============================================================================

# Migrated t02_nested_mixed (eval, -O2, --dev, evac GC) to tests/cases/migrated/effects_pr3/

# ============================================================================
# 3. Option A `$ev$heap$` Escape, Transitive `Resume`-in-`Resume` Major GC,
#    and 300+ Forgotten `Resume` Phase 2 Stack Reclamation
# ============================================================================

# Migrated t03_heap_ev_and_gc (evac GC) to tests/cases/migrated/effects_pr3/

# ============================================================================
# 4. M:N `fiberSpawn` + `fiberYield` Interop with Layer 3
# ============================================================================

# Migrated t04_l3_in_mn_fiber (evac GC + 4 fiber threads) to tests/cases/migrated/effects_pr3/

# ============================================================================
# 5. Fail-Closed Runtime Panic Contracts
# ============================================================================

cat > "$TMP_DIR/t05a_double_resume.sdr" << 'EOF'
effect Ask { def ask(): Int }
def main(): Int = match Ask.ask() {
    effect Ask.ask(), k -> { let _ = resumeWith(k, 1); resumeWith(k, 2) },
}
EOF
expect_runtime_panic "t05a_double_resume" "$TMP_DIR/t05a_double_resume.sdr" "continuation already resumed"

cat > "$TMP_DIR/t05b_double_discontinue.sdr" << 'EOF'
effect Ask { def ask(): Int }
def main(): Int = match Ask.ask() {
    effect Ask.ask(), k -> { discontinue(k); discontinue(k); 0 },
}
EOF
expect_runtime_panic "t05b_double_discontinue" "$TMP_DIR/t05b_double_discontinue.sdr" "continuation already resumed"

cat > "$TMP_DIR/t05c_resume_after_discontinue.sdr" << 'EOF'
effect Ask { def ask(): Int }
def main(): Int = match Ask.ask() {
    effect Ask.ask(), k -> { discontinue(k); resumeWith(k, 1) },
}
EOF
expect_runtime_panic "t05c_resume_after_discontinue" "$TMP_DIR/t05c_resume_after_discontinue.sdr" "continuation already resumed"

cat > "$TMP_DIR/t05d_discontinue_after_resume.sdr" << 'EOF'
effect Ask { def ask(): Int }
def main(): Int = match Ask.ask() {
    effect Ask.ask(), k -> { let v = resumeWith(k, 1); discontinue(k); v },
}
EOF
expect_runtime_panic "t05d_discontinue_after_resume" "$TMP_DIR/t05d_discontinue_after_resume.sdr" "continuation already resumed"

cat > "$TMP_DIR/t05e1_exited_l2_prompt.sdr" << 'EOF'
use std.option.{Option, Some, None}
effect Fail { def fail(): Never }
effect Yield { def yield(): Void }
def main(): Int = {
    let saved: Cell (Option (Resume Void Int Fail)) = cell None;
    let _ = match {
        match {
            Yield.yield();
            Fail.fail()
        } {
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
expect_runtime_panic "t05e1_exited_l2_prompt" "$TMP_DIR/t05e1_exited_l2_prompt.sdr" "already exited|exited|unhandled"

cat > "$TMP_DIR/t05e2_exited_outer_l3_prompt.sdr" << 'EOF'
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
    // Outer handler already returned; invoking Outer.out() on the old handler prompt fails closed
    match @saved {
        Some(k) -> match resumeWith(k, 1) {
            effect Outer.out(), k2 -> resumeWith(k2, 2),
        },
        None -> 0,
    }
}
EOF
expect_runtime_panic "t05e2_exited_outer_l3_prompt" "$TMP_DIR/t05e2_exited_outer_l3_prompt.sdr" "already exited"

cat > "$TMP_DIR/t05f_suspend_during_unwind.sdr" << 'EOF'
effect Ask { def ask(): Int }
def main(): Int = match {
    defer { let _ = Ask.ask(); () };
    Ask.ask()
} {
    effect Ask.ask(), k -> { discontinue(k); 0 },
}
EOF
expect_runtime_panic "t05f_suspend_during_unwind" "$TMP_DIR/t05f_suspend_during_unwind.sdr" "suspend|unwind|discontinue"

# ============================================================================
# 6. LLVM IR Contracts: Zero `@sdr_eff_` Pollution for Pure/L1/L2 + `notail` Guard
# ============================================================================

cat > "$TMP_DIR/t06a_pure_l1_l2.sdr" << 'EOF'
effect State { def get(): Int }
effect Fail { def fail(): Never }
def main(): Int = match {
    match (State.get() + 1) {
        effect State.get() -> resume(41),
    }
} {
    effect Fail.fail() -> 0,
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache -e -O2 "$TMP_DIR/t06a_pure_l1_l2.sdr" -o "$TMP_DIR/t06a.ll"
CC="$CC" HOST_CC_TARGET="$HOST_CC_TARGET" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/t06a.ll"
if grep -Eq "call .*@sdr_eff_" "$TMP_DIR/t06a.ll"; then
    echo "FAIL [t06a_pure_l1_l2_zero_sdr_eff]: unexpected call to @sdr_eff_* in pure L1/L2 IR" >&2
    exit 1
fi
if grep -q 'ev\$heap' "$TMP_DIR/t06a.ll"; then
    echo "FAIL [t06a_pure_l1_l2_zero_ev_heap]: unexpected \$ev\$heap\$ in pure L1/L2 IR" >&2
    exit 1
fi
echo "PASS [t06a_pure_l1_l2_zero_sdr_eff]"
PASS=$((PASS + 1))

"$ABS_SIDRA_BIN" build --no-project --no-cache -e -O2 "$(dirname "$0")/cases/migrated/effects_pr3/t01_core_l3_o2.sdr" -o "$TMP_DIR/t06b.ll"
CC="$CC" HOST_CC_TARGET="$HOST_CC_TARGET" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/t06b.ll"
if ! grep -q "notail call .*@sdr_eff_run" "$TMP_DIR/t06b.ll" || \
   ! grep -q "notail call .*@sdr_eff_suspend" "$TMP_DIR/t06b.ll" || \
   ! grep -q "notail call .*@sdr_eff_resume" "$TMP_DIR/t06b.ll" || \
   ! grep -q "notail call .*@sdr_eff_try_discontinue" "$TMP_DIR/t06b.ll"; then
    echo "FAIL [t06b_l3_notail_ir]: expected notail call for all 4 @sdr_eff_* ops" >&2
    exit 1
fi
if grep -Eq "(^|[[:space:]])(must)?tail call .*@sdr_eff_(run|suspend|resume|try_discontinue)" "$TMP_DIR/t06b.ll"; then
    echo "FAIL [t06b_l3_no_tailcall_ir]: found forbidden tail/musttail call to @sdr_eff_*" >&2
    exit 1
fi
echo "PASS [t06b_l3_notail_ir]"
PASS=$((PASS + 1))

# ============================================================================
# 7. Target Boundary Diagnostics (`--freestanding`, `verify`; wasm-gc & js covered in PR 4)
# ============================================================================

# Migrated 1 case(s) to tests/cases/migrated/effects_pr3/ (t07c_freestanding_rejects_l3)

cat > "$TMP_DIR/t07d_verify_l3.sdr" << 'EOF'
effect Yield { def yield(x: Int): Void }
verified def bad(x: Int): Int
    requires x >= 0
= match { Yield.yield(x); x } {
    effect Yield.yield(_), k -> resumeWith(k, ()),
}
EOF
expect_cmd_err "t07d_verify_rejects_l3" "error\[effect\]" \
    "$ABS_SIDRA_BIN" verify --no-project --no-cache "$TMP_DIR/t07d_verify_l3.sdr"

# ============================================================================
# 8. 5 Pre-Round-1 Compiler Invariants
# ============================================================================

# Invariant 1: Order independence (swapped effect decls, rows, arms)
# Migrated t08a_ord1 & t08a_ord2 (run -O2) to tests/cases/migrated/effects_pr3/

# Invariant 2: `Resume` subeffect coercion & 15-layer diamond DAG sharing
# Migrated t08b_coerce_and_dag (eval, -O2, --dev) to tests/cases/migrated/effects_pr3/

# Invariant 3: User shadowing (`resume`, `discontinue`, `tryDiscontinue`) & `!Send (Resume)`
# Migrated t08c_shadowing (eval, -O2, --dev) to tests/cases/migrated/effects_pr3/

# Migrated 1 case(s) to tests/cases/migrated/effects_pr3/ (t08c_resume_not_send_fiberspawn)

# Invariant 4: Multi-module `SIDRA_JOBS=1` (cold) vs `SIDRA_JOBS=4` (cached `.sdri` hit)
MOD_DIR="$TMP_DIR/mod_l3"
mkdir -p "$MOD_DIR/src"
cat > "$MOD_DIR/sidra.toml" << 'EOF'
[package]
name = "l3mod"
version = "0.1.0"
EOF
cat > "$MOD_DIR/src/effs.sdr" << 'EOF'
pub effect Gen {
    def emit(x: Int): Int,
}

pub def runTwice(k: Resume Int Int {}): Int = resumeWith(k, 7)

pub def genProg(): Int / Gen = {
    let a = Gen.emit(3);
    let b = Gen.emit(4);
    a + b
}
EOF
cat > "$MOD_DIR/src/main.sdr" << 'EOF'
use std.str.intToStr
use effs.{Gen, runTwice, genProg}

def main(): Void = {
    let r = match genProg() {
        v -> v,
        effect Gen.emit(x), k -> if (x == 3) runTwice(k) else { discontinue(k); x * 10 },
    };
    printLn(intToStr(r))
}
EOF
SIDRA_JOBS=1 "$ABS_SIDRA_BIN" build --no-cache --runtime "$ABS_RUNTIME" -O2 "$MOD_DIR/src/main.sdr" -o "$TMP_DIR/t08d_j1$EXE_EXT"
out_j1="$("$TMP_DIR/t08d_j1$EXE_EXT")"
assert_eq "t08d_multimod_j1_cold" "40" "$out_j1"

# Warm `.sdri` cache run with SIDRA_JOBS=4
SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 "$MOD_DIR/src/main.sdr" -o "$TMP_DIR/t08d_j4_a$EXE_EXT"
SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 "$MOD_DIR/src/main.sdr" -o "$TMP_DIR/t08d_j4_b$EXE_EXT"
out_j4="$("$TMP_DIR/t08d_j4_b$EXE_EXT")"
assert_eq "t08d_multimod_j4_cached" "$out_j1" "$out_j4"

# Invariant 5: `sidra check` agrees cleanly with native execution
_PR3_MIG="$(dirname "$0")/cases/migrated/effects_pr3"
assert_check_ok "t08e_check_core_l3" "$_PR3_MIG/t01_core_l3_o2.sdr"
assert_check_ok "t08e_check_nested_mixed" "$_PR3_MIG/t02_nested_mixed_o2.sdr"
assert_check_ok "t08e_check_heap_ev_gc" "$_PR3_MIG/t03_heap_ev_and_gc.sdr"
assert_check_ok "t08e_check_mn_fiber" "$_PR3_MIG/t04_l3_in_mn_fiber.sdr"

# ============================================================================
# 9. R1 Regression Suite: ScopedPtrArray Migration, Lazy Stack-Size Race,
#    Dropped ScopedPtrArray Cleanup, Implicit AcL1/Guard Abort Defer, and
#    Option A `$ev$heap$` Inside Direct-Call Arguments
# ============================================================================

# 9a. Cross-worker ScopedPtrArray migration across sdr_eff_suspend / resume
# Migrated t09a_scoped_ptr_migration (evac GC + 4 fiber threads) to tests/cases/migrated/effects_pr3/

# 9b. Concurrent OS threads entering Layer 3 without prior fiberSpawn
# Migrated t09b_os_thread_lazy_stack (evac GC) to tests/cases/migrated/effects_pr3/

# 9c. Dropped continuations holding 1 MiB ScopedPtrArray free slabs without leaking
cat > "$TMP_DIR/t09c_dropped_scoped_no_leak.sdr" << 'EOF'
use std.str.intToStr
extern "rc_trim" def gcCollectMajor(): Void
effect Yield { def yield(x: Int): Int }

def allocBigScopedAndSuspend(id: Int): Int / Yield = {
    let arr = arrayNew(131072, "s");
    let y = Yield.yield(id);
    y + strLen(arrayGet(arr, 0))
}

def main(): Void = {
    let sum = for (sum = 0, i = 0) {
        if (i < 200) {
            let cur = i;
            let v = match {
                allocBigScopedAndSuspend(cur)
            } {
                v -> v,
                effect Yield.yield(n), _k -> n,
            };
            let sum = sum + v;
            if (cur % 10 == 9) gcCollectMajor();
            continue(sum, cur + 1)
        } else sum
    };
    gcCollectMajor();
    printLn("LEAK_TEST_SUM=" + intToStr(sum))
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t09c_dropped_scoped_no_leak.sdr" -o "$TMP_DIR/t09c$EXE_EXT"
t09c_out="$("$PYTHON" - "$TMP_DIR/t09c$EXE_EXT" << 'PYEOF'
import subprocess, sys
p = subprocess.run([sys.argv[1]], capture_output=True, text=True, check=True)
if sys.platform != "win32":
    import resource
    ru = resource.getrusage(resource.RUSAGE_CHILDREN)
    # Darwin reports ru_maxrss in bytes, Linux reports KiB
    rss_bytes = ru.ru_maxrss if sys.platform == "darwin" else ru.ru_maxrss * 1024
    if rss_bytes > 100 * 1024 * 1024:
        raise SystemExit(f"RSS too high (ScopedPtrArray leaked): {rss_bytes} bytes")
print(p.stdout.strip())
PYEOF
)"
assert_eq "t09c_dropped_scoped_no_leak" "LEAK_TEST_SUM=19900" "$t09c_out"

# 9d. Implicit AcL1 arm & implicit arm guard aborting to outer Fail still unwind scrutinee defers
# Migrated t09d_implicit_abort_defer (eval, -O2, --dev) to tests/cases/migrated/effects_pr3/

# 9e. Option A `$ev$heap$` promoted even when Layer 3 handler is nested inside TmApplyDir arguments
# Runtime evac GC case migrated to tests/cases/migrated/effects_pr3/t09e_ev_heap_dir_arg.sdr; keep -O0 IR assertion here
"$ABS_SIDRA_BIN" build --no-project --no-cache -e -O0 "$_PR3_MIG/t09e_ev_heap_dir_arg.sdr" -o "$TMP_DIR/t09e.ll"
"$PYTHON" - "$TMP_DIR/t09e.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
m = re.search(r"define internal .*@__sdr_fn_captureWith2OpReader\(.*?\n(.*?\n)\}", ir, re.S)
assert m, "missing captureWith2OpReader in IR"
body = m.group(1)
assert "alloca { ptr," not in body, "Reader handler closures were stack-allocated instead of $ev$heap$!"
assert body.count("@rc_alloc_small") >= 2, "expected heap-allocated $ev$heap$ handler closures"
PYEOF
echo "PASS [t09e_ev_heap_dir_arg_ir]"
PASS=$((PASS + 1))

echo "PASS [effects_pr3]: all $PASS algebraic effects PR 3 checks passed!"

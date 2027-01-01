#!/bin/sh
# PR 2 Algebraic Effects test suite (Layer 2 Abortive / `Never` + `defer` LIFO):
# - 5-mode end-to-end parity (sidra eval, Native LLVM -O2, Native --dev, JS, WasmGC):
#   Fail/Never, non-Never abort, conditional resume-or-abort, guarded resume+abort,
#   multi-op & multi-effect handlers, outer Fail A bubbling through inner Fail B by promptId,
#   re-entrant recursive same-handler dynamic promptDepth, higher-order callback to outer handler,
#   strict LIFO `defer` across stack frames / while / for / break / continue / non-Void defer /
#   L1-in-defer / defer-in-abort-arm, short-circuit &&/||, guard abort trap, left-to-right args,
#   value-arm break/continue, GlobalValDef, first-class Fail.fail & subeffect coercions,
#   nested ExHandle inside effect arm, and user-shadowed `panic`.
# - Pure L1 LLVM IR verification: zero `$EffRes` / `$EffSlot` pollution.
# - Fail-closed diagnostics: Never+resume, Never+,k, Layer 3, escaping break/continue,
#   and PR 1b P2 fix (non-regular ADT coercion reports outer `'Nest'`).
# - 5 Compiler Invariants: order independence, diamond DAG, cross-module shadowing (Fail + Never),
#   SIDRA_JOBS=1 vs 4 & `.sdri` cache reuse, and `verify` pure-only enforcement.
set -eu

SIDRA_TEST_PREFIX="sidra_effects_pr2"
. "$(dirname "$0")/lib_test.sh"

expect_err_cmd() {
    name="$1"
    mode="$2"
    file="$3"
    pattern="$4"
    set +e
    if [ "$mode" = "check" ]; then
        out="$("$ABS_SIDRA_BIN" check --no-project --no-cache "$file" 2>&1)"
    elif [ "$mode" = "verify" ]; then
        out="$("$ABS_SIDRA_BIN" verify --no-project --no-cache "$file" 2>&1)"
    else
        out="$("$ABS_SIDRA_BIN" build --no-project --no-cache -e "$file" -o "$TMP_DIR/$name.ll" 2>&1)"
    fi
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

# ============================================================================
# 1. Core Layer 2 Parity: Fail/Never, Conditional Resume/Abort, Nested Bubbling,
#    Re-Entrant PromptDepth, HOF Callback, Defer LIFO & Loops
# ============================================================================

# Migrated t01_core_l2 & t02_edge_l2 (all 5 modes) to tests/cases/migrated/effects_pr2/

# Deep tail-rec abortive test (50,000 frames on Native -O2 verifies tail-call-to-loop preservation)
# Migrated 1 case(s) to tests/cases/migrated/effects_pr2/ (t02g_deep_tailrec)

# ============================================================================
# 3. Pure Layer 1 Fast Path: Zero `$EffRes` / `$EffSlot` Pollution in LLVM IR
# ============================================================================

cat > "$TMP_DIR/t03_pure_l1_ir.sdr" << 'EOF'
use std.str.intToStr
effect Clock { def nowMs(): Int }
effect State s { def get(): s, def put(v: s): Void }
def runPureL1(): Int = {
    let st = cell 0;
    match (match { State.put(Clock.nowMs() + 5); State.get() } {
        effect Clock.nowMs() -> resume(37),
    }) {
        effect State.get() -> resume(@st),
        effect State.put(v) -> { st <- v; resume(()) },
    }
}
def main(): Void = printLn(intToStr(runPureL1()))
EOF

# IR EffRes/EffSlot/$eff$ absence migrated to tests/cases/migrated/effects_pr2/t03_pure_l1_zero_effres.sdr; keep verify_ir.sh here
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/t03_pure_l1_ir.sdr" -o "$TMP_DIR/t03_pure_l1.ll"
CC="$CC" HOST_CC_TARGET="$HOST_CC_TARGET" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/t03_pure_l1.ll"
echo "PASS [t03_pure_l1_verify_ir]"
PASS=$((PASS + 1))

# ============================================================================
# 4. Fail-Closed Diagnostics (Never+resume, Never+,k, Layer 3, Escaping Loop Ctrl, P2 Nest)
# ============================================================================

# Migrated 2 case(s) to tests/cases/migrated/effects_pr2/ (t04a_never_resume, t04b_never_k)

# Migrated t04c, t04e, t04f (native -O2/--dev) to tests/cases/migrated/effects_pr2/

# Migrated 2 case(s) to tests/cases/migrated/effects_pr2/ (t04g_escape_break, t04h_p2_nest_name)

# ============================================================================
# 5. Compiler Invariant 1: Order Independence (Decls, Rows, Arms)
# ============================================================================

cat > "$TMP_DIR/t05_ord_a.sdr" << 'EOF'
use std.str.intToStr
effect Clock { def now(): Int }
effect Fail e { def fail(err: e): Never }
def work(flag: Bool): Int / {Clock, Fail String} =
    if (flag) Fail.fail("err") else Clock.now() + 1
def main(): Void = {
    let r = match work(true) {
        v -> v,
        effect Clock.now() -> resume(10),
        effect Fail.fail(_) -> 42,
    };
    printLn(intToStr(r))
}
EOF

cat > "$TMP_DIR/t05_ord_b.sdr" << 'EOF'
use std.str.intToStr
effect Fail e { def fail(err: e): Never }
effect Clock { def now(): Int }
def work(flag: Bool): Int / {Fail String, Clock} =
    if (flag) Fail.fail("err") else Clock.now() + 1
def main(): Void = {
    let r = match work(true) {
        v -> v,
        effect Fail.fail(_) -> 42,
        effect Clock.now() -> resume(10),
    };
    printLn(intToStr(r))
}
EOF

"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t05_ord_a.sdr" -o "$TMP_DIR/t05_ord_a$EXE_EXT"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t05_ord_b.sdr" -o "$TMP_DIR/t05_ord_b$EXE_EXT"
out_a="$("$TMP_DIR/t05_ord_a$EXE_EXT")"
out_b="$("$TMP_DIR/t05_ord_b$EXE_EXT")"
assert_eq "t05_order_indep_out" "$out_a" "$out_b"
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/t05_ord_a.sdr" -o "$TMP_DIR/t05_ord_a.ll"
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/t05_ord_b.sdr" -o "$TMP_DIR/t05_ord_b.ll"
# Strip source filename lines before comparing IR
sed -e '/^source_filename/d' -e '/^; ModuleID/d' "$TMP_DIR/t05_ord_a.ll" > "$TMP_DIR/t05_ord_a.norm.ll"
sed -e '/^source_filename/d' -e '/^; ModuleID/d' "$TMP_DIR/t05_ord_b.ll" > "$TMP_DIR/t05_ord_b.norm.ll"
if ! diff -u "$TMP_DIR/t05_ord_a.norm.ll" "$TMP_DIR/t05_ord_b.norm.ll" >/dev/null 2>&1; then
    echo "FAIL [t05_order_indep_ir]: swapped decl/row/arm order produced different LLVM IR" >&2
    exit 1
fi
echo "PASS [t05_order_indep_ir]"
PASS=$((PASS + 1))

# ============================================================================
# 6. Compiler Invariant 2: 20-Layer Diamond DAG (Linear Convergence)
# ============================================================================

# Migrated 1 case(s) to tests/cases/migrated/effects_pr2/ (t06_diamond_dag_20)

# ============================================================================
# 7. Compiler Invariants 3 & 4: Cross-Module Shadowing (Fail + Never),
#    SIDRA_JOBS=1 vs 4 & `.sdri` Cache Consistency
# ============================================================================

PROJ="$TMP_DIR/proj_l2"
mkdir -p "$PROJ/src"
cat > "$PROJ/sidra.toml" << 'EOF'
name = "proj_l2"
version = "0.1.0"
entry = "src/main.sdr"
EOF

cat > "$PROJ/src/mod_a.sdr" << 'EOF'
pub effect Fail { def fail(msg: String): Never }
pub def boomA(tr: Cell String): Int / Fail = {
    defer { tr <- @tr + "a_def;" };
    Fail.fail("from_a")
}
EOF

cat > "$PROJ/src/mod_b.sdr" << 'EOF'
pub effect Fail { def fail(code: Int): Never }
pub def boomB(tr: Cell String): Int / Fail = {
    defer { tr <- @tr + "b_def;" };
    Fail.fail(99)
}
EOF

cat > "$PROJ/src/mod_c.sdr" << 'EOF'
pub data Never { UserNever(Int) }
pub def wrapUserNever(n: Int): Never = UserNever(n)
pub def unwrapUserNever(u: Never): Int = match u { UserNever(n) -> n }
EOF

cat > "$PROJ/src/main.sdr" << 'EOF'
use std.str.intToStr
use mod_a
use mod_b
use mod_c

def main(): Void = {
    let tr = cell "";
    let ra = match {
        match {
            defer { tr <- @tr + "m_def;" };
            mod_a.boomA(tr)
        } {
            v -> v,
            effect mod_b.Fail.fail(c) -> c,
        }
    } {
        v -> "ok:" + intToStr(v),
        effect mod_a.Fail.fail(m) -> m,
    };
    let rb = match mod_b.boomB(tr) {
        v -> v,
        effect mod_b.Fail.fail(c) -> c,
    };
    let un = mod_c.unwrapUserNever(mod_c.wrapUserNever(7));
    printLn(ra + ":" + intToStr(rb) + ":" + intToStr(un) + ":" + @tr)
}
EOF

EXPECTED_PROJ="from_a:99:7:a_def;m_def;b_def;"
(cd "$PROJ" && SIDRA_JOBS=1 "$ABS_SIDRA_BIN" build --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/proj_j1$EXE_EXT")
out="$("$TMP_DIR/proj_j1$EXE_EXT")"
assert_eq "t07_crossmod_j1_cold" "$EXPECTED_PROJ" "$out"

(cd "$PROJ" && SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/proj_j4_a$EXE_EXT")
(cd "$PROJ" && SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/proj_j4_b$EXE_EXT")
out="$("$TMP_DIR/proj_j4_b$EXE_EXT")"
assert_eq "t07_crossmod_j4_cached" "$EXPECTED_PROJ" "$out"

if command -v node >/dev/null 2>&1; then
    (cd "$PROJ" && "$ABS_SIDRA_BIN" build --target js -O2 -o "$TMP_DIR/proj_l2.mjs")
    out="$(node "$TMP_DIR/proj_l2.mjs")"
    assert_eq "t07_crossmod_js" "$EXPECTED_PROJ" "$out"
    (cd "$PROJ" && "$ABS_SIDRA_BIN" build --target wasm-gc -O2 -o "$TMP_DIR/proj_l2_wgc.wasm")
    out="$(run_wgc "$TMP_DIR/proj_l2_wgc.wasm" "$TMP_DIR/proj_l2_wgc.mjs")"
    assert_eq "t07_crossmod_wasmgc" "$EXPECTED_PROJ" "$out"
fi

# ============================================================================
# 8. Compiler Invariant 5: `verify` Rejects Layer 2 Effects
# ============================================================================

cat > "$TMP_DIR/t08_verify_l2.sdr" << 'EOF'
effect Fail e { def fail(err: e): Never }
pub verified def badAbort(x: Int): Int / Fail String
    ensures r -> r >= 0
= if (x < 0) Fail.fail("neg") else x
EOF
expect_err_cmd "t08_verify_rejects_l2" "verify" "$TMP_DIR/t08_verify_l2.sdr" "error\[effect\]"

# ============================================================================
# 9. Round 1 Review Regressions (P1-1 resume shadow, P1-2 root Never, P1-3 nested mixed)
# ============================================================================

# Migrated t09_resume_shadow (all 5 modes) to tests/cases/migrated/effects_pr2/

# P1-1b: Parameter `resume: Int` shadowing implicit continuation must fail `check` cleanly
# Migrated 1 case(s) to tests/cases/migrated/effects_pr2/ (t09_resume_shadow_err)

# Migrated t10_root_never_{adt,single,effect}, t11_nested_mixed (all 5 modes) & t11_nested_inner_l3 (native -O2/--dev) to tests/cases/migrated/effects_pr2/

echo "All $PASS PR 2 Algebraic Effects tests passed!"

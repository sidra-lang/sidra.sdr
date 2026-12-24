#!/bin/sh
# Regression test suite for effect inference, effect-polymorphic HOF forwarding,
# and FunDep improvement on closure-bearing ADT capability variables:
#   1. Unannotated & annotated effectful lambdas in concept-constrained positions
#      (e.g. `instance Live (() -> a / ReadEnv) a` alongside `instance Live (() -> a) a`).
#   2. Effect-polymorphic HOF forwarding & evidence binding (`batchEff` pattern:
#      `def outer(body: () -> a / e): a / {Eff | e} = inner(body)` and multi-arg order).
#   3. FunDep improvement propagating capability variables on closure-bearing ADTs
#      (e.g. `Live s (List SelectionAction)` with `instance Live (List a) (List a)`).
#   4. Pre-Round-1 Invariant Checklist: declaration/field/instance/arg order independence,
#      diamond DAG & unbound-RHS-mode termination, negative instances & shadowing,
#      `SIDRA_JOBS=1` vs `4` + `.sdri` cache consistency, and 4-backend parity.
set -eu

SIDRA_TEST_PREFIX="sidra_infer_eff_fundep"
. "$(dirname "$0")/lib_test.sh"

expect_check_ok() {
    name="$1"
    file="$2"
    set +e
    out="$("$ABS_SIDRA_BIN" check --no-project --no-cache "$file" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -ne 0 ]; then
        echo "FAIL [$name]: expected sidra check to succeed, got rc=$rc: $out" >&2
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
        echo "FAIL [$name]: expected sidra check error matching '$pattern', but succeeded" >&2
        exit 1
    fi
    if ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
        echo "FAIL [$name]: error did not match '$pattern': $out" >&2
        exit 1
    fi
    echo "PASS [$name]"
    PASS=$((PASS + 1))
}

run_4backends() {
    name="$1"
    file="$2"
    expected="$3"

    # 1. Native LLVM -O2
    "$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$file" -o "$TMP_DIR/${name}_o2$EXE_EXT"
    out_nat="$("$TMP_DIR/${name}_o2$EXE_EXT")"
    assert_eq "${name}_native" "$expected" "$out_nat"

    # 2. Core IR interpreter (`sidra eval`)
    out_eval="$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$file")"
    assert_eq "${name}_eval" "$expected" "$out_eval"

    # 3. JavaScript & WasmGC (when node is available)
    if command -v node >/dev/null 2>&1; then
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O2 "$file" -o "$TMP_DIR/${name}.mjs"
        out_js="$(node "$TMP_DIR/${name}.mjs")"
        assert_eq "${name}_js" "$expected" "$out_js"

        "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 "$file" -o "$TMP_DIR/${name}_wgc.wasm"
        out_wasm="$(run_wgc "$TMP_DIR/${name}_wgc.wasm" "$TMP_DIR/${name}_wgc.mjs")"
        assert_eq "${name}_wasmgc" "$expected" "$out_wasm"
    fi
}

# ============================================================================
# 1. Concept-Constrained Lambda Effect Inference (Positive & Negative)
# ============================================================================

cat > "$TMP_DIR/t01_live_eff_lambda.sdr" << 'EOF'
effect ReadEnv {
    def theme(): String,
}

concept Live s a | s -> a {
    def liveRead(src: s): a / ReadEnv,
}

instance Live String String {
    def liveRead(s: String): String / ReadEnv = s
}

instance Live (() -> a) a {
    def liveRead(f: () -> a): a / ReadEnv = f()
}

instance Live (() -> a / ReadEnv) a {
    def liveRead(f: () -> a / ReadEnv): a / ReadEnv = f()
}

def (Live s String) => label(src: s): String / ReadEnv = liveRead(src)

def testPure(): String / ReadEnv = label(() -> "lit")
def testUnannEff(): String / ReadEnv = label(() -> ReadEnv.theme())
def testAnnEff(): String / ReadEnv = label((): String / ReadEnv -> ReadEnv.theme())
def testLetAnn(): String / ReadEnv = {
    let f: () -> String / ReadEnv = () -> ReadEnv.theme();
    label(f)
}
def testTransitive(): String / ReadEnv = {
    let f = () -> ReadEnv.theme();
    let g = () -> f();
    label(g)
}
def testLiteral(): String / ReadEnv = label("raw")

def main(): Void = {
    let out = match (testPure() + "|" + testUnannEff() + "|" + testAnnEff() + "|" + testLetAnn() + "|" + testTransitive() + "|" + testLiteral()) {
        v -> v,
        effect ReadEnv.theme() -> resume("dark"),
    };
    printLn(out)
}
EOF
expect_check_ok "t01_live_eff_lambda_check" "$TMP_DIR/t01_live_eff_lambda.sdr"
run_4backends "t01_live_eff_lambda" "$TMP_DIR/t01_live_eff_lambda.sdr" "lit|dark|dark|dark|dark|raw"

# Negative: explicit `/ {}` lambda must still fail with unhandled effect
cat > "$TMP_DIR/t01n_explicit_pure.sdr" << 'EOF'
effect ReadEnv { def theme(): String, }
concept Live s a | s -> a { def liveRead(src: s): a / ReadEnv, }
instance Live (() -> a / ReadEnv) a { def liveRead(f: () -> a / ReadEnv): a / ReadEnv = f() }
def (Live s String) => label(src: s): String / ReadEnv = liveRead(src)
def bad(): String / ReadEnv = label((): String / {} -> ReadEnv.theme())
def main(): Void = ()
EOF
expect_check_err "t01n_explicit_pure" "$TMP_DIR/t01n_explicit_pure.sdr" "unhandled effect 'ReadEnv'"

# Negative: pure function parameter must still fail with unhandled effect
cat > "$TMP_DIR/t01n_pure_param.sdr" << 'EOF'
effect ReadEnv { def theme(): String, }
def callPure(f: () -> String / {}): String = f()
def bad(): String / ReadEnv = callPure(() -> ReadEnv.theme())
def main(): Void = ()
EOF
expect_check_err "t01n_pure_param" "$TMP_DIR/t01n_pure_param.sdr" "unhandled effect 'ReadEnv'"

# Negative: missing ReadEnv instance reports clean No instance (not bogus unhandled effect)
cat > "$TMP_DIR/t01n_only_pure_inst.sdr" << 'EOF'
effect ReadEnv { def theme(): String, }
concept Live s a | s -> a { def liveRead(src: s): a / ReadEnv, }
instance Live (() -> a) a { def liveRead(f: () -> a): a / ReadEnv = f() }
def (Live s String) => label(src: s): String / ReadEnv = liveRead(src)
def bad(): String / ReadEnv = label(() -> ReadEnv.theme())
def main(): Void = ()
EOF
expect_check_err "t01n_only_pure_inst" "$TMP_DIR/t01n_only_pure_inst.sdr" "(No instance of 'Live'|Ambiguous constraint 'Live')"

# Negative: pure lambda when only ReadEnv instance exists reports No instance
cat > "$TMP_DIR/t01n_only_eff_inst.sdr" << 'EOF'
effect ReadEnv { def theme(): String, }
concept Live s a | s -> a { def liveRead(src: s): a / ReadEnv, }
instance Live (() -> a / ReadEnv) a { def liveRead(f: () -> a / ReadEnv): a / ReadEnv = f() }
def (Live s String) => label(src: s): String / ReadEnv = liveRead(src)
def bad(): String / ReadEnv = label(() -> "lit")
def main(): Void = ()
EOF
expect_check_err "t01n_only_eff_inst" "$TMP_DIR/t01n_only_eff_inst.sdr" "(No instance of 'Live'|Ambiguous constraint 'Live')"

# Negative: missing / ReadEnv on caller of effectful liveRead
cat > "$TMP_DIR/t01n_caller_missing_eff.sdr" << 'EOF'
effect ReadEnv { def theme(): String, }
concept Live s a | s -> a { def liveRead(src: s): a / ReadEnv, }
instance Live (() -> a / ReadEnv) a { def liveRead(f: () -> a / ReadEnv): a / ReadEnv = f() }
def (Live s String) => label(src: s): String / ReadEnv = liveRead(src)
def bad(): String = label(() -> ReadEnv.theme())
def main(): Void = ()
EOF
expect_check_err "t01n_caller_missing_eff" "$TMP_DIR/t01n_caller_missing_eff.sdr" "unhandled effect 'ReadEnv'"

# ============================================================================
# 2. Effect-Polymorphic HOF Forwarding (`batchEff` pattern)
# ============================================================================

cat > "$TMP_DIR/t02_batch_fwd.sdr" << 'EOF'
use std.str.intToStr

effect Reactive {
    def reactor(): Int,
}
effect Other {
    def ping(): Int,
}

def batchEff(body: () -> a / {Reactive | e}): a / {Reactive | e} = {
    let _ = Reactive.reactor();
    body()
}

def setEff(x: Int): Int / Reactive =
    Reactive.reactor() + x

def outerDirect(body: () -> a / e): a / {Reactive | e} = body()
def outerFwd(body: () -> a / e): a / {Reactive | e} = batchEff(body)
def outerLocal(body: () -> a / e): a / {Reactive | e} = {
    let f = () -> body();
    batchEff(f)
}
def outerLocal2(body: () -> a / e): a / {Reactive | e} = {
    let f = () -> {
        let _ = Reactive.reactor();
        body()
    };
    batchEff(f)
}
def outerPair(a: () -> Int / e, b: () -> Int / e): Int / {Reactive | e} =
    batchEff(() -> a() + b())

def runBoth(f: () -> Int / {Reactive, Other}): Int =
    match f() {
        v -> v,
        effect Reactive.reactor() -> resume(10),
        effect Other.ping() -> resume(5),
    }

def main(): Void = {
    let r1 = runBoth(() -> outerDirect(() -> setEff(1)));
    let r2 = runBoth(() -> outerFwd(() -> setEff(2)));
    let r3 = runBoth(() -> outerFwd(() -> { let _ = Other.ping(); setEff(3) }));
    let r4 = runBoth(() -> outerFwd(() -> Other.ping()));
    let r5 = runBoth(() -> outerFwd(() -> 4));
    let r6 = runBoth(() -> outerLocal(() -> setEff(5)));
    let r7 = runBoth(() -> outerLocal2(() -> setEff(6)));
    let r8 = runBoth(() -> outerPair(() -> 7, () -> setEff(8)));
    let r9 = runBoth(() -> outerPair(() -> setEff(8), () -> 7));
    let r10 = runBoth(() -> outerPair(() -> Other.ping(), () -> setEff(1)));
    let r11 = runBoth(() -> outerPair(() -> setEff(1), () -> Other.ping()));
    let r12 = runBoth(() -> {
        let f = () -> setEff(9);
        batchEff(f)
    });
    let res = r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9 + r10 + r11 + r12;
    printLn(intToStr(res))
}
EOF
expect_check_ok "t02_batch_fwd_check" "$TMP_DIR/t02_batch_fwd.sdr"
# 11 + 12 + 13 + 5 + 4 + 15 + 16 + 25 + 25 + 16 + 16 + 19 = 177
run_4backends "t02_batch_fwd" "$TMP_DIR/t02_batch_fwd.sdr" "177"

# Negative: forwarding to `batchEff` without `Reactive` on outer return row still fails
cat > "$TMP_DIR/t02n_missing_eff.sdr" << 'EOF'
effect Reactive { def reactor(): Int, }
def batchEff(body: () -> a / {Reactive | e}): a / {Reactive | e} = {
    let _ = Reactive.reactor();
    body()
}
def bad(body: () -> a / e): a / e = batchEff(body)
def main(): Void = ()
EOF
expect_check_err "t02n_missing_eff" "$TMP_DIR/t02n_missing_eff.sdr" "unhandled effect 'Reactive'"

# ============================================================================
# 3. FunDep Improvement on Closure-Bearing ADT Capability Variables
# ============================================================================

cat > "$TMP_DIR/t03_fundep_cap_adt.sdr" << 'EOF'
use std.str.intToStr

data SelectionAction {
    label: String,
    onTrigger: String -> Void,
}

data ActionItem a {
    val: a,
    onRun: a -> Int,
}

data Box a {
    inner: a,
}

concept Live s a | s -> a {
    def liveRead(src: s): a,
}

instance Live (List a) (List a) {
    def liveRead(xs: List a): List a = xs
}

instance Live (Box a) a {
    def liveRead(b: Box a): a = b.inner
}

def (Live s (List SelectionAction)) => selectionActions(src: s): Int =
    match liveRead(src) {
        Nil -> 0,
        Cons(act, rest) -> strLen(act.label) + (match rest { Nil -> 0, Cons(a2, _) -> strLen(a2.label) }),
    }

def (Live s (List SelectionAction)) => wrapSelectionActions(src: s): Int =
    selectionActions(src)

def (Live s (ActionItem Int)) => runItem(src: s): Int = {
    let it = liveRead(src);
    it.onRun(it.val)
}

def callerParam(acts: List SelectionAction): Int =
    selectionActions(acts)

def callerSend(f: String ->[Send] Void): Int =
    selectionActions([SelectionAction { label: "Copy", onTrigger: f }])

def callerMut(c: Cell Int): Int =
    selectionActions([SelectionAction { label: "Bump", onTrigger: _ -> { c <- @c + 1 } }])

def callerMixed(f: String ->[Send] Void, c: Cell Int): Int =
    selectionActions([
        SelectionAction { label: "A", onTrigger: f },
        SelectionAction { label: "BB", onTrigger: _ -> { c <- @c + 1 } },
    ])

def main(): Void = {
    let c = cell 0;
    let a = selectionActions([SelectionAction { label: "Hi", onTrigger: _ -> () }]);
    let b = callerParam([SelectionAction { label: "Hey", onTrigger: _ -> () }]);
    let d = callerSend(_ -> ());
    let e = callerMut(c);
    let g = callerMixed(_ -> (), c);
    let h = wrapSelectionActions([SelectionAction { label: "Ok", onTrigger: _ -> () }]);
    let k = runItem(Box { inner: ActionItem { val: 7, onRun: x -> x * 2 } });
    printLn(intToStr(a + b + d + e + g + h + k + @c))
}
EOF
expect_check_ok "t03_fundep_cap_adt_check" "$TMP_DIR/t03_fundep_cap_adt.sdr"
# 2 + 3 + 4 + 4 + 3 + 2 + 14 + 0 = 32
run_4backends "t03_fundep_cap_adt" "$TMP_DIR/t03_fundep_cap_adt.sdr" "32"

# Negative: `Send` capability soundness must remain strictly enforced across FunDep unification
cat > "$TMP_DIR/t03n_fundep_send_sound.sdr" << 'EOF'
data SelectionAction {
    label: String,
    onTrigger: String -> Void,
}

concept Live s a | s -> a {
    def liveRead(src: s): a,
}

instance Live (List a) (List a) {
    def liveRead(xs: List a): List a = xs
}

def needSend(xs: List (SelectionAction)): Int = {
    let _ = xs;
    1
}

def (Live s (List SelectionAction), Send s) => sendActions(src: s): Int = {
    let xs = liveRead(src);
    let f: () ->[Send] Int = () -> match xs { Nil -> 0, Cons(_, _) -> 1 };
    let _ = needSend(xs);
    f()
}

def bad(): Int = {
    let c = cell 0;
    sendActions([SelectionAction { label: "Bad", onTrigger: _ -> { c <- @c + 1 } }])
}

def main(): Void = { let _ = bad(); () }
EOF
expect_check_err "t03n_fundep_send_sound" "$TMP_DIR/t03n_fundep_send_sound.sdr" "No instance of 'Send' for non-thread-safe type"

# ============================================================================
# 4. Pre-Round-1 Invariants (Order, DAG/Budget, Neg/Shadow, Jobs/Cache)
# ============================================================================

# 4a. Declaration / instance / field order independence
cat > "$TMP_DIR/t04a_order_swapped.sdr" << 'EOF'
use std.str.intToStr

def (Live s (List SelectionAction)) => selectionActions(src: s): Int / ReadEnv =
    match liveRead(src) {
        Nil -> 0,
        Cons(act, _) -> strLen(act.label),
    }

def test(): String / ReadEnv = label(() -> ReadEnv.theme())
def (Live s String) => label(src: s): String / ReadEnv = liveRead(src)

instance Live (() -> a / ReadEnv) a {
    def liveRead(f: () -> a / ReadEnv): a / ReadEnv = f()
}

instance Live (List a) (List a) {
    def liveRead(xs: List a): List a = xs
}

instance Live (() -> a) a {
    def liveRead(f: () -> a): a / ReadEnv = f()
}

data SelectionAction {
    onTrigger: String -> Void,
    label: String,
}

concept Live s a | s -> a {
    def liveRead(src: s): a / ReadEnv,
}

effect ReadEnv {
    def theme(): String,
}

def main(): Void = {
    let t = match test() {
        v -> v,
        effect ReadEnv.theme() -> resume("light"),
    };
    let n = match selectionActions([SelectionAction { onTrigger: _ -> (), label: "Pin" }]) {
        v -> v,
        effect ReadEnv.theme() -> resume("light"),
    };
    printLn(t + ":" + intToStr(n))
}
EOF
expect_check_ok "t04a_order_swapped_check" "$TMP_DIR/t04a_order_swapped.sdr"
run_4backends "t04a_order_swapped" "$TMP_DIR/t04a_order_swapped.sdr" "light:3"

# 4b. Diamond DAG closure chain & unbound RHS mode var termination
cat > "$TMP_DIR/t04b_dag_and_unbound_mode.sdr" << 'EOF'
use std.str.intToStr

effect ReadEnv { def theme(): String, }
concept Live s a | s -> a { def liveRead(src: s): a / ReadEnv, }
instance Live (() -> a / ReadEnv) a { def liveRead(f: () -> a / ReadEnv): a / ReadEnv = f() }
def (Live s String) => label(src: s): String / ReadEnv = liveRead(src)

concept MkCb k v | k -> v {
    def mkCb(k: k): v,
}
instance MkCb Int (String -> Void) {
    def mkCb(_: Int): String -> Void = _ -> ()
}

def diamond(): String / ReadEnv = {
    let f0 = () -> ReadEnv.theme();
    let f1 = () -> f0() + f0();
    let f2 = () -> if (strLen(f1()) > 0) f1() else f0();
    let f3 = () -> f2();
    let f4 = () -> f3();
    label(f4)
}

def useMkCb(x: Int): Int = {
    let cb = mkCb(x);
    cb("ok");
    1
}

def main(): Void = {
    let s = match diamond() {
        v -> v,
        effect ReadEnv.theme() -> resume("d"),
    };
    printLn(s + ":" + intToStr(useMkCb(1)))
}
EOF
expect_check_ok "t04b_dag_and_unbound_mode_check" "$TMP_DIR/t04b_dag_and_unbound_mode.sdr"
run_4backends "t04b_dag_and_unbound_mode" "$TMP_DIR/t04b_dag_and_unbound_mode.sdr" "dd:1"

# 4c. Negative auto-concept instance `!Pod (Int -> Int)` still rejects pure & effectful lambdas
cat > "$TMP_DIR/t04c_neg_pod_eff.sdr" << 'EOF'
effect ReadEnv { def num(): Int, }
auto concept Pod a {}
instance !Pod (Int -> Int)
def (Pod a) => needPod(x: a): Int = 1
def bad(): Int / ReadEnv = needPod(x -> x + ReadEnv.num())
def main(): Void = ()
EOF
expect_check_err "t04c_neg_pod_eff" "$TMP_DIR/t04c_neg_pod_eff.sdr" "does not satisfy auto concept 'Pod'"

cat > "$TMP_DIR/t04c_neg_pod_eff_ann.sdr" << 'EOF'
effect ReadEnv { def num(): Int, }
auto concept Pod a {}
instance !Pod (Int -> Int)
def (Pod a) => needPod(x: a): Int = 1
def bad(): Int / ReadEnv = needPod((x: Int): Int / ReadEnv -> x + ReadEnv.num())
def main(): Void = ()
EOF
expect_check_err "t04c_neg_pod_eff_ann" "$TMP_DIR/t04c_neg_pod_eff_ann.sdr" "does not satisfy auto concept 'Pod'"

cat > "$TMP_DIR/t04c_neg_pod_pure.sdr" << 'EOF'
auto concept Pod a {}
instance !Pod (Int -> Int)
def (Pod a) => needPod(x: a): Int = 1
def bad(): Int = needPod(x -> x + 1)
def main(): Void = ()
EOF
expect_check_err "t04c_neg_pod_pure" "$TMP_DIR/t04c_neg_pod_pure.sdr" "does not satisfy auto concept 'Pod'"

# 4d. User-defined shadowing of local `liveRead` does not break outer constrained call
cat > "$TMP_DIR/t04d_shadowing.sdr" << 'EOF'
use std.str.intToStr
data Act { name: String, run: String -> Void, }
concept Live s a | s -> a { def liveRead(src: s): a, }
instance Live (List a) (List a) { def liveRead(xs: List a): List a = xs }
def (Live s (List Act)) => countActs(src: s): Int =
    match liveRead(src) { Nil -> 0, Cons(a, _) -> strLen(a.name) }
def main(): Void = {
    let liveRead = (n: Int) -> n + 10;
    let total = liveRead(5) + countActs([Act { name: "Copy", run: _ -> () }]);
    printLn(intToStr(total))
}
EOF
expect_check_ok "t04d_shadowing_check" "$TMP_DIR/t04d_shadowing.sdr"
run_4backends "t04d_shadowing" "$TMP_DIR/t04d_shadowing.sdr" "19"

# 4e. SIDRA_JOBS=1 vs SIDRA_JOBS=4 & cross-module .sdri cache consistency (cold -> hit -> edit caller -> sdri_hit -> --no-cache)
PROJ_DIR="$TMP_DIR/proj_cache"
mkdir -p "$PROJ_DIR/src"
cat > "$PROJ_DIR/sidra.toml" << 'EOF'
[package]
name = "eff_fundep_proj"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$PROJ_DIR/src/lib.sdr" << 'EOF'
pub effect ReadEnv { def theme(): String, }
pub effect Reactive { def reactor(): Int, }

pub data SelectionAction {
    label: String,
    onTrigger: String -> Void,
}

pub concept Live s a | s -> a {
    def liveRead(src: s): a / ReadEnv,
}

instance Live (() -> a) a {
    def liveRead(f: () -> a): a / ReadEnv = f()
}

instance Live (() -> a / ReadEnv) a {
    def liveRead(f: () -> a / ReadEnv): a / ReadEnv = f()
}

instance Live (List a) (List a) {
    def liveRead(xs: List a): List a / ReadEnv = xs
}

pub def (Live s String) => label(src: s): String / ReadEnv = liveRead(src)
pub def (Live s (List SelectionAction)) => selectionActions(src: s): Int / ReadEnv =
    match liveRead(src) {
        Nil -> 0,
        Cons(a, _) -> strLen(a.label),
    }

pub def batchEff(body: () -> a / {Reactive | e}): a / {Reactive | e} = {
    let _ = Reactive.reactor();
    body()
}

pub def outerFwd(body: () -> a / e): a / {Reactive | e} = batchEff(body)
EOF
cat > "$PROJ_DIR/src/main.sdr" << 'EOF'
use std.str.intToStr
use lib.{ReadEnv, Reactive, SelectionAction, label, selectionActions, outerFwd}

def main(): Void = {
    let s = match (label(() -> ReadEnv.theme())) {
        v -> v,
        effect ReadEnv.theme() -> resume("nord"),
    };
    let n = match (selectionActions([SelectionAction { label: "Quote", onTrigger: _ -> () }])) {
        v -> v,
        effect ReadEnv.theme() -> resume("nord"),
    };
    let k = match (outerFwd(() -> Reactive.reactor())) {
        v -> v,
        effect Reactive.reactor() -> resume(7),
    };
    printLn(s + ":" + intToStr(n + k))
}
EOF

for J in 1 4; do
    PJ="$TMP_DIR/proj_cache_j$J"
    CJ="$TMP_DIR/cache_j$J"
    cp -R "$PROJ_DIR" "$PJ"
    c_cold="$(cd "$PJ" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$CJ" SIDRA_JOBS="$J" "$ABS_SIDRA_BIN" check 2>&1)"
    if ! printf '%s\n' "$c_cold" | grep -Fq "check=miss"; then
        echo "FAIL [t04e_j${J}_cold]: expected check=miss, got: $c_cold" >&2
        exit 1
    fi
    c_hit="$(cd "$PJ" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$CJ" SIDRA_JOBS="$J" "$ABS_SIDRA_BIN" check 2>&1)"
    if ! printf '%s\n' "$c_hit" | grep -Fq "check=hit"; then
        echo "FAIL [t04e_j${J}_hit]: expected check=hit, got: $c_hit" >&2
        exit 1
    fi
    "$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("\"Quote\"", "\"Quotes\""))' "$PJ/src/main.sdr"
    c_sdri="$(cd "$PJ" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$CJ" SIDRA_JOBS="$J" "$ABS_SIDRA_BIN" check 2>&1)"
    if [ "$J" = "1" ]; then
        if ! printf '%s\n' "$c_sdri" | grep -Fq "check=sdri_hit dirty_mods=1"; then
            echo "FAIL [t04e_j${J}_sdri_hit]: expected check=sdri_hit dirty_mods=1, got: $c_sdri" >&2
            exit 1
        fi
        echo "PASS [t04e_j${J}_sdri_hit]"
    else
        if ! printf '%s\n' "$c_sdri" | grep -Eq "check=sdri_hit dirty_mods=1|check=miss meta_pkg_hit=1"; then
            echo "FAIL [t04e_j${J}_sdri_hit]: expected check=sdri_hit dirty_mods=1 or meta_pkg_hit=1, got: $c_sdri" >&2
            exit 1
        fi
        echo "PASS [t04e_j${J}_cache_recheck]"
    fi
    PASS=$((PASS + 1))
    c_nocache="$(cd "$PJ" && SIDRA_JOBS="$J" "$ABS_SIDRA_BIN" check --no-cache 2>&1)"
    if ! printf '%s\n' "$c_nocache" | grep -q "^OK: "; then
        echo "FAIL [t04e_j${J}_nocache_ok]: expected OK, got: $c_nocache" >&2
        exit 1
    fi
    echo "PASS [t04e_j${J}_nocache_ok]"
    PASS=$((PASS + 1))
    (cd "$PJ" && SIDRA_CACHE_DIR="$CJ" SIDRA_JOBS="$J" "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/proj_j${J}$EXE_EXT")
    (cd "$PJ" && SIDRA_JOBS="$J" "$ABS_SIDRA_BIN" build --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/proj_j${J}_nc$EXE_EXT")
    assert_eq "t04e_j${J}" "nord:13" "$("$TMP_DIR/proj_j${J}$EXE_EXT")"
    assert_eq "t04e_j${J}_nc" "nord:13" "$("$TMP_DIR/proj_j${J}_nc$EXE_EXT")"
done

# ============================================================================
# 5. Round 1 Review Regressions (Auto Conflict Coherence & Non-Destructive Match)
# ============================================================================

# 5a. Positive/negative auto instances differing only by arrow effect row conflict at declaration time
cat > "$TMP_DIR/t05a_auto_conflict_pos_first.sdr" << 'EOF'
effect ReadEnv { def read(): Int, }
auto concept Mark a {}
instance Mark (Int -> Int)
instance !Mark (Int -> Int / ReadEnv)
def (Mark a) => requireMark(x: a): Int = 1
def main(): Void = {
    let _ = requireMark((x: Int): Int / {} -> x + 1);
    ()
}
EOF
expect_check_err "t05a_auto_conflict_pos_first" "$TMP_DIR/t05a_auto_conflict_pos_first.sdr" "Conflicting positive and negative instance for auto concept 'Mark'"

cat > "$TMP_DIR/t05b_auto_conflict_neg_first.sdr" << 'EOF'
effect ReadEnv { def read(): Int, }
auto concept Mark a {}
instance !Mark (Int -> Int / ReadEnv)
instance Mark (Int -> Int)
def (Mark a) => requireMark(x: a): Int = 1
def main(): Void = {
    let _ = requireMark((x: Int): Int / {} -> x + 1);
    ()
}
EOF
expect_check_err "t05b_auto_conflict_neg_first" "$TMP_DIR/t05b_auto_conflict_neg_first.sdr" "Conflicting positive and negative instance for auto concept 'Mark'"

cat > "$TMP_DIR/t05c_auto_conflict_no_call.sdr" << 'EOF'
effect ReadEnv { def read(): Int, }
auto concept Mark a {}
instance Mark (Int -> Int)
instance !Mark (Int -> Int / ReadEnv)
def main(): Void = ()
EOF
expect_check_err "t05c_auto_conflict_no_call" "$TMP_DIR/t05c_auto_conflict_no_call.sdr" "Conflicting positive and negative instance for auto concept 'Mark'"

cat > "$TMP_DIR/t05d_auto_eff_only.sdr" << 'EOF'
effect ReadEnv { def read(): Int, }
auto concept Mark a {}
instance !Mark (Int -> Int / ReadEnv)
def (Mark a) => requireMark(x: a): Int = 1
def main(): Void = {
    let _ = requireMark((x: Int): Int / {} -> x + 1);
    ()
}
EOF
expect_check_err "t05d_auto_eff_only" "$TMP_DIR/t05d_auto_eff_only.sdr" "excluded by 'instance !Mark'"

# 5b. Auto instance matching must not leak stripped effect rows into ordinary concept premises
cat > "$TMP_DIR/t05e_auto_erases_ordinary.sdr" << 'EOF'
effect ReadEnv { def read(): Int, }
concept Witness a { def witness(x: a): Int, }
instance Witness (() -> Int) { def witness(f: () -> Int): Int = f() }
auto concept Mark a {}
instance (Witness a) => Mark ((a, Int -> Int))
def (Mark a) => requireMark(x: a): Int = 1
pub def accept(f: () -> Int / ReadEnv, g: Int -> Int / ReadEnv): Int / ReadEnv =
    requireMark((f, g))
def main(): Void = ()
EOF
expect_check_err "t05e_auto_erases_ordinary" "$TMP_DIR/t05e_auto_erases_ordinary.sdr" "(No instance of|Ambiguous constraint) 'Witness' for \(\(\) -> Int / ReadEnv\)"

cat > "$TMP_DIR/t05f_auto_erases_ordinary_ctrl.sdr" << 'EOF'
effect ReadEnv { def read(): Int, }
concept Witness a { def witness(x: a): Int, }
instance Witness (() -> Int) { def witness(f: () -> Int): Int = f() }
auto concept Mark a {}
instance (Witness a) => Mark ((a, Int -> Int / ReadEnv))
def (Mark a) => requireMark(x: a): Int = 1
pub def accept(f: () -> Int / ReadEnv, g: Int -> Int / ReadEnv): Int / ReadEnv =
    requireMark((f, g))
def main(): Void = ()
EOF
expect_check_err "t05f_auto_erases_ordinary_ctrl" "$TMP_DIR/t05f_auto_erases_ordinary_ctrl.sdr" "(No instance of|Ambiguous constraint) 'Witness' for \(\(\) -> Int / ReadEnv\)"

# 5c. Auto instance matching binds premise effect-row variables from unstripped target arrow
cat > "$TMP_DIR/t05g_auto_partial_subst.sdr" << 'EOF'
effect ReadEnv { def read(): Int, }
concept Witness e { def witness(f: () -> Int / e): Int, }
instance Witness ReadEnv { def witness(f: () -> Int / ReadEnv): Int = 1 }
auto concept Mark a {}
instance (Witness e) => Mark ((() -> Int / e, Int -> Int))
def (Mark a) => requireMark(x: a): Int = 1
def accept(f: () -> Int / ReadEnv, g: Int -> Int / ReadEnv): Int / ReadEnv =
    requireMark((f, g))
def main(): Void = ()
EOF
expect_check_ok "t05g_auto_partial_subst" "$TMP_DIR/t05g_auto_partial_subst.sdr"

cat > "$TMP_DIR/t05h_auto_partial_subst_ctrl.sdr" << 'EOF'
effect ReadEnv { def read(): Int, }
concept Witness e { def witness(f: () -> Int / e): Int, }
instance Witness ReadEnv { def witness(f: () -> Int / ReadEnv): Int = 1 }
auto concept Mark a {}
instance (Witness e) => Mark ((() -> Int / e, Int -> Int / ReadEnv))
def (Mark a) => requireMark(x: a): Int = 1
def accept(f: () -> Int / ReadEnv, g: Int -> Int / ReadEnv): Int / ReadEnv =
    requireMark((f, g))
def main(): Void = ()
EOF
expect_check_ok "t05h_auto_partial_subst_ctrl" "$TMP_DIR/t05h_auto_partial_subst_ctrl.sdr"

# ============================================================================
# 6. Round 2 Review Regressions (Unified SSOT Wildcard vs Variable Effect Rows)
# ============================================================================

expect_cross_mode_ok() {
    cm_name="$1"
    cm_file="$2"
    expect_check_ok "${cm_name}_check" "$cm_file"
    "$ABS_SIDRA_BIN" build --no-project --no-cache -e "$cm_file" -o "$TMP_DIR/${cm_name}.ll"
    echo "PASS [${cm_name}_build_e]"
    PASS=$((PASS + 1))
    "$ABS_SIDRA_BIN" verify --no-project --no-cache "$cm_file" >/dev/null
    echo "PASS [${cm_name}_verify]"
    PASS=$((PASS + 1))
}

# 6a/6b. Disjoint variable-bearing effect-row instances succeed in both declaration orders across check, build -e, and verify
cat > "$TMP_DIR/t06a_eff_param_pair_pos_first.sdr" << 'EOF'
effect Uses a { def useValue(x: a): Int, }
auto concept Mark a {}
instance Mark ((a, () -> Int / Uses a))
instance !Mark ((a, () -> Int / Uses (List a)))
def (Mark a) => requireMark(x: a): Int = 1
def okPos(f: () -> Int / Uses Int): Int / Uses Int = requireMark((1, f))
def main(): Void = ()
EOF
expect_cross_mode_ok "t06a_eff_param_pair_pos_first" "$TMP_DIR/t06a_eff_param_pair_pos_first.sdr"

cat > "$TMP_DIR/t06b_eff_param_pair_neg_first.sdr" << 'EOF'
effect Uses a { def useValue(x: a): Int, }
auto concept Mark a {}
instance !Mark ((a, () -> Int / Uses (List a)))
instance Mark ((a, () -> Int / Uses a))
def (Mark a) => requireMark(x: a): Int = 1
def okPos(f: () -> Int / Uses Int): Int / Uses Int = requireMark((1, f))
def main(): Void = ()
EOF
expect_cross_mode_ok "t06b_eff_param_pair_neg_first" "$TMP_DIR/t06b_eff_param_pair_neg_first.sdr"

# 6c. Exact exclusion of the negative variable-bearing instance (and acceptance of non-matching one)
cat > "$TMP_DIR/t06c_eff_param_pair_excl_neg.sdr" << 'EOF'
effect Uses a { def useValue(x: a): Int, }
auto concept Mark a {}
instance Mark ((a, () -> Int / Uses a))
instance !Mark ((a, () -> Int / Uses (List a)))
def (Mark a) => requireMark(x: a): Int = 1
def bad(f: () -> Int / Uses (List Int)): Int / Uses (List Int) = requireMark((1, f))
def main(): Void = ()
EOF
expect_check_err "t06c_eff_param_pair_excl_neg" "$TMP_DIR/t06c_eff_param_pair_excl_neg.sdr" "excluded by 'instance !Mark'"

cat > "$TMP_DIR/t06d_eff_param_pair_only_neg_pass.sdr" << 'EOF'
effect Uses a { def useValue(x: a): Int, }
auto concept Mark a {}
instance !Mark ((a, () -> Int / Uses (List a)))
def (Mark a) => requireMark(x: a): Int = 1
def ok(f: () -> Int / Uses Int): Int / Uses Int = requireMark((1, f))
def main(): Void = ()
EOF
expect_cross_mode_ok "t06d_eff_param_pair_only_neg_pass" "$TMP_DIR/t06d_eff_param_pair_only_neg_pass.sdr"

# 6e/6f. Ground arrow effect row vs variable-bearing effect row MUST conflict in both orders
cat > "$TMP_DIR/t06e_ground_vs_var_ground_first.sdr" << 'EOF'
effect ReadEnv { def read(): Int, }
effect Uses a { def useValue(x: a): Int, }
auto concept Mark a {}
instance Mark (() -> Int / ReadEnv)
instance !Mark (() -> Int / Uses a)
def main(): Void = ()
EOF
expect_check_err "t06e_ground_vs_var_ground_first" "$TMP_DIR/t06e_ground_vs_var_ground_first.sdr" "Conflicting positive and negative instance for auto concept 'Mark'"

cat > "$TMP_DIR/t06f_ground_vs_var_var_first.sdr" << 'EOF'
effect ReadEnv { def read(): Int, }
effect Uses a { def useValue(x: a): Int, }
auto concept Mark a {}
instance !Mark (() -> Int / Uses a)
instance Mark (() -> Int / ReadEnv)
def main(): Void = ()
EOF
expect_check_err "t06f_ground_vs_var_var_first" "$TMP_DIR/t06f_ground_vs_var_var_first.sdr" "Conflicting positive and negative instance for auto concept 'Mark'"

# 6g. Each ground arrow gets a fresh independent wildcard (tuple ground pair conflicts with `(Uses a, Uses (List a))`)
cat > "$TMP_DIR/t06g_ground_pair_vs_var_pair_conflict.sdr" << 'EOF'
effect ReadEnv { def read(): Int, }
effect Uses a { def useValue(x: a): Int, }
auto concept Mark a {}
instance Mark ((() -> Int / ReadEnv, () -> Int / ReadEnv))
instance !Mark ((() -> Int / Uses a, () -> Int / Uses (List a)))
def main(): Void = ()
EOF
expect_check_err "t06g_ground_pair_vs_var_pair_conflict" "$TMP_DIR/t06g_ground_pair_vs_var_pair_conflict.sdr" "Conflicting positive and negative instance for auto concept 'Mark'"

# 6h. Unifiable variable-bearing effect-row instances still conflict; disjoint paired variable rows stay accepted
cat > "$TMP_DIR/t06h_var_vs_var_unifiable_conflict.sdr" << 'EOF'
effect Uses a { def useValue(x: a): Int, }
auto concept Mark a {}
instance Mark ((a, () -> Int / Uses a))
instance !Mark ((b, () -> Int / Uses b))
def main(): Void = ()
EOF
expect_check_err "t06h_var_vs_var_unifiable_conflict" "$TMP_DIR/t06h_var_vs_var_unifiable_conflict.sdr" "Conflicting positive and negative instance for auto concept 'Mark'"

cat > "$TMP_DIR/t06i_var_pair_disjoint_ok.sdr" << 'EOF'
effect Uses a { def useValue(x: a): Int, }
auto concept Mark a {}
instance Mark ((() -> Int / Uses a, () -> Int / Uses a))
instance !Mark ((() -> Int / Uses b, () -> Int / Uses (List b)))
def main(): Void = ()
EOF
expect_cross_mode_ok "t06i_var_pair_disjoint_ok" "$TMP_DIR/t06i_var_pair_disjoint_ok.sdr"

# 6j. Ordinary (non-auto) concepts still distinguish pure vs effectful arrows strictly
cat > "$TMP_DIR/t06j_ordinary_concept_eff_distinct.sdr" << 'EOF'
use std.str.intToStr
effect ReadEnv { def read(): Int, }
concept Tag a { def tagOf(x: a): Int, }
instance Tag (() -> Int) { def tagOf(_: () -> Int): Int = 1 }
instance Tag (() -> Int / ReadEnv) { def tagOf(_: () -> Int / ReadEnv): Int = 2 }
def main(): Void = {
    let a = tagOf((): Int / {} -> 0);
    let b = tagOf((): Int / ReadEnv -> ReadEnv.read());
    printLn(intToStr(a) + ":" + intToStr(b))
}
EOF
expect_check_ok "t06j_ordinary_concept_eff_distinct_check" "$TMP_DIR/t06j_ordinary_concept_eff_distinct.sdr"
run_4backends "t06j_ordinary_concept_eff_distinct" "$TMP_DIR/t06j_ordinary_concept_eff_distinct.sdr" "1:2"

# 6k. Residual polymorphic target with concrete ReadEnv is NOT falsely held residual by `Uses a` instance
cat > "$TMP_DIR/t06k_non_matching_var_inst_not_residual.sdr" << 'EOF'
effect ReadEnv { def read(): Int, }
effect Uses a { def useValue(x: a): Int, }
auto concept Mark a {}
instance !Mark ((a, () -> Int / Uses a))
def (Mark x) => needMark(v: x): Int = 1
def (Mark a) => acceptPolymorphic(x: a, f: () -> Int / ReadEnv): Int = needMark((x, f))
def main(): Void = ()
EOF
expect_check_ok "t06k_non_matching_var_inst_not_residual" "$TMP_DIR/t06k_non_matching_var_inst_not_residual.sdr"

echo "PASS: all $PASS infer effect & fundep ergonomics tests passed"

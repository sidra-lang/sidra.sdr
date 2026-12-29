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

expect_build_err() {
    name="$1"
    file="$2"
    pattern="$3"
    set +e
    out="$("$ABS_SIDRA_BIN" build --no-project --no-cache -e "$file" -o "$TMP_DIR/$name.ll" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [$name]: expected build error matching '$pattern', but succeeded" >&2
        exit 1
    fi
    if ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
        echo "FAIL [$name]: error did not match '$pattern': $out" >&2
        exit 1
    fi
    echo "PASS [$name]"
    PASS=$((PASS + 1))
}

run_native_and_check() {
    name="$1"
    file="$2"
    expected="$3"
    "$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$file" -o "$TMP_DIR/${name}_o2$EXE_EXT"
    out="$("$TMP_DIR/${name}_o2$EXE_EXT")"
    assert_eq "$name" "$expected" "$out"
}

# ============================================================================
# 1. Core 4-Target End-to-End Parity (Clock, State, Log, HOF, Coercions, Defer)
# ============================================================================

cat > "$TMP_DIR/t01_full_l1.sdr" << 'EOF'
use std.list.{listMap, listLen}
use std.option.{Option, Some, None}
use std.str.{intToStr, strJoin}
use std.vec.{Vec, vecNew, vecPush, vecToList}

effect Clock {
    def nowMs(): Int,
}

effect State s {
    def get(): s,
    def put(v: s): Void,
}

effect Log {
    def log(msg: String): Void,
}

effect PairOp {
    def combine(a: Int, b: Int): Int,
}

def withState(init: s, body: () -> a / {State s | e}): (a, s) / e = {
    let st = cell init;
    let res = match body() {
        effect State.get() -> resume(@st),
        effect State.put(v) -> { st <- v; resume(()) },
    };
    (res, @st)
}

def withLog(body: () -> a / {Log | e}): (a, List String) / e = {
    let logs: Vec String = vecNew();
    let res = match body() {
        effect Log.log(m) if (m == "") -> resume(()),
        effect Log.log(m) -> { vecPush(logs, m); resume(()) },
    };
    (res, vecToList(logs))
}

def tickAndAdd(x: Int): Int / {Clock, State Int, Log} = {
    let t = Clock.nowMs();
    let cur = State.get();
    State.put(cur + x);
    Log.log("tick:" + intToStr(t) + ":" + intToStr(cur + x));
    t + cur + x
}

def gClockBox: Option (() -> Int / Clock) = Some(() -> Clock.nowMs() + 3)

def (Eq a) => logIfEq(x: a, y: a, tag: String): Bool / Log = {
    if (x == y) { Log.log(tag) };
    x == y
}

def polyLetEff(): Int / Clock = {
    let id = (x) -> { let _ = Clock.nowMs(); x };
    id(10) + (if (id(true)) 5 else 0)
}

def runWithPureConsumer(g: (() -> Int / {}) -> Int): Int = g(() -> 9)

def main(): Void = {
    // Clock + State + Log + listMap HOF + first-class Log.log + guarded Log.log("")
    let ((vals, finalSt), logs) = match withLog(() -> withState(10, () -> {
        Log.log("");
        let out = listMap([1, 2, 3], x -> tickAndAdd(x));
        let _ = listMap(["a", "b"], Log.log);
        out
    })) {
        effect Clock.nowMs() -> resume(100),
    };
    printLn("vals=" + strJoin(listMap(vals, intToStr), ",") + " st=" + intToStr(finalSt) + " logs=" + strJoin(logs, "|"));

    // Nested same-effect handler + outer Log called inside State arm
    let (nestedVal, nestedLogs) = withLog(() -> {
        let (r, outerEnd) = withState(30, () ->
            match {
                let a = State.get();
                State.put(a + 5);
                State.get()
            } {
                effect State.get() -> { Log.log("ig"); resume(State.get() + 2) },
                effect State.put(v) -> { Log.log("ip:" + intToStr(v)); State.put(v); resume(()) },
            }
        );
        r + outerEnd
    });
    printLn("nested=" + intToStr(nestedVal) + " nlogs=" + strJoin(nestedLogs, "|"));

    // Nested different type-arg State String inside State Int
    let (diffRes, outerSt) = withState(42, () -> {
        let sCell = cell "hi";
        match {
            let s0: String = State.get();
            State.put(s0 + "!");
            State.get()
        } {
            effect State.get() -> {
                let n: Int = State.get();
                resume(@sCell + ":" + intToStr(n))
            },
            effect State.put(v) -> { sCell <- v; resume(()) },
        }
    });
    printLn("diffState=" + diffRes + "/" + intToStr(outerSt));

    // Subeffect coercions: [pureFn, clockFn], recursive covariant List, contravariant arrow
    let pureFn: () -> Int / {} = () -> 7;
    let clockFn: () -> Int / Clock = () -> Clock.nowMs();
    let fns: List (() -> Int / Clock) = [pureFn, clockFn];
    let pureList: List (() -> Int / {}) = [() -> 1, () -> 2, () -> 3];
    let effList: List (() -> Int / Clock) = pureList;
    let picked: () -> Int / Clock = if (true) pureFn else clockFn;
    let coercedSum = match {
        let xs = listMap(fns, f -> f());
        let ys = listMap(effList, f -> f());
        let p = picked();
        let s1 = match xs { Cons(a, Cons(b, Nil)) -> a + b, _ -> 0 };
        let s2 = match ys { Cons(a, Cons(b, Cons(c, Nil))) -> a + b + c, _ -> 0 };
        s1 + s2 + p
    } {
        effect Clock.nowMs() -> resume(50),
    };
    let clockConsumer: (() -> Int / Clock) -> Int = (f: () -> Int / Clock) ->
        match f() { effect Clock.nowMs() -> resume(100) };
    let contraVal = runWithPureConsumer(clockConsumer);
    printLn("coerced=" + intToStr(coercedSum) + ":" + intToStr(contraVal));

    // Mixed value + effect arms, 2-arg guarded op, defer LIFO with L1 effect
    let optVal = match (Some(Clock.nowMs() + 5)) {
        Some(v) -> v * 2,
        None -> -1,
        effect Clock.nowMs() -> resume(20),
    };
    let pairRes = match (PairOp.combine(2, 3) + PairOp.combine(-1, 5)) {
        effect PairOp.combine(a, b) if (a < 0) -> resume(b - a),
        effect PairOp.combine(a, b) -> resume(a * b),
    };
    let (defVal, defLogs) = withLog(() -> {
        defer { Log.log("d1") };
        defer { Log.log("d2") };
        Log.log("body");
        7
    });
    let gv = match gClockBox {
        Some(f) -> match f() { effect Clock.nowMs() -> resume(10) },
        None -> 0,
    };
    let (eqOk, eqLogs) = withLog(() -> logIfEq(5, 5, "five") && !logIfEq(5, 6, "nope"));
    let pl = match polyLetEff() { effect Clock.nowMs() -> resume(1) };
    printLn("rest=" + intToStr(optVal) + ":" + intToStr(pairRes) + ":" + intToStr(defVal) + ":" + strJoin(defLogs, ",") + ":" + intToStr(gv) + ":" + (if (eqOk) "1" else "0") + ":" + strJoin(eqLogs, ",") + ":" + intToStr(pl))
}
EOF

EXPECTED_T01="$(printf '%s\n' \
    'vals=111,113,116 st=16 logs=tick:100:11|tick:100:13|tick:100:16|a|b' \
    'nested=76 nlogs=ig|ip:37|ig' \
    'diffState=hi:42!:42/42' \
    'coerced=70:9' \
    'rest=50:12:7:body,d2,d1:13:1:five:15')"

EVAL_OUT="$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/t01_full_l1.sdr")"
assert_eq "t01_interp_eval" "$EXPECTED_T01" "$EVAL_OUT"

"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/t01_opt$EXE_EXT" "$TMP_DIR/t01_full_l1.sdr"
OPT_OUT="$("$TMP_DIR/t01_opt$EXE_EXT")"
assert_eq "t01_native_O2" "$EXPECTED_T01" "$OPT_OUT"

"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" --dev -o "$TMP_DIR/t01_dev$EXE_EXT" "$TMP_DIR/t01_full_l1.sdr"
DEV_OUT="$("$TMP_DIR/t01_dev$EXE_EXT")"
assert_eq "t01_native_dev" "$EXPECTED_T01" "$DEV_OUT"

if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O2 -o "$TMP_DIR/t01.mjs" "$TMP_DIR/t01_full_l1.sdr"
    JS_OUT="$(node "$TMP_DIR/t01.mjs")"
    assert_eq "t01_js" "$EXPECTED_T01" "$JS_OUT"

    "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 -o "$TMP_DIR/t01_wgc.wasm" "$TMP_DIR/t01_full_l1.sdr"
    WGC_OUT="$(run_wgc "$TMP_DIR/t01_wgc.wasm" "$TMP_DIR/t01_wgc.mjs")"
    assert_eq "t01_wasmgc" "$EXPECTED_T01" "$WGC_OUT"
fi

# ============================================================================
# 2. `mangleType` Effect-Slot Collision Regression & Canonical Order
# ============================================================================

cat > "$TMP_DIR/t02_mangle.sdr" << 'EOF'
use std.str.intToStr

effect Clock { def nowMs(): Int }
effect Log { def add(n: Int): Void }

// Identical param/ret types (`Int -> Int`), distinct effect rows via polymorphic `e`
// AND via higher-order function type argument `a`!
def applyOnce(f: Int -> Int / e, x: Int): Int / e = f(x)
def wrapBox(v: a): a = v

def main(): Void = {
    let rPure = applyOnce(x -> x + 1, 10);
    let rClock = match applyOnce(x -> x + Clock.nowMs(), 10) {
        effect Clock.nowMs() -> resume(5),
    };
    let acc = cell 0;
    let rLog = match applyOnce(x -> { Log.add(x); x * 2 }, 10) {
        effect Log.add(n) -> { acc <- @acc + n; resume(()) },
    };
    let rBoth1 = match (match applyOnce(x -> { Log.add(x); x + Clock.nowMs() }, 10) {
        effect Clock.nowMs() -> resume(7),
    }) {
        effect Log.add(n) -> { acc <- @acc + n; resume(()) },
    };
    // Distinct specializations of `wrapBox` where `a` is `Int -> Int / {}` vs `Int -> Int / Clock`
    let fPure: Int -> Int / {} = wrapBox((x: Int) -> x + 2);
    let fClock: Int -> Int / Clock = wrapBox((x: Int) -> x + Clock.nowMs());
    let rBox = fPure(3) + (match fClock(3) { effect Clock.nowMs() -> resume(4) });
    printLn(intToStr(rPure) + "," + intToStr(rClock) + "," + intToStr(rLog) + "," + intToStr(rBoth1) + "," + intToStr(@acc) + "," + intToStr(rBox))
}
EOF

EXPECTED_T02="11,15,20,17,20,12"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/t02_mangle$EXE_EXT" "$TMP_DIR/t02_mangle.sdr"
assert_eq "t02_mangle_native" "$EXPECTED_T02" "$("$TMP_DIR/t02_mangle$EXE_EXT")"
assert_eq "t02_mangle_eval" "$EXPECTED_T02" "$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/t02_mangle.sdr")"
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 -o "$TMP_DIR/t02_mangle.wasm" "$TMP_DIR/t02_mangle.sdr"
    assert_eq "t02_mangle_wasmgc" "$EXPECTED_T02" "$(run_wgc "$TMP_DIR/t02_mangle.wasm" "$TMP_DIR/t02_mangle.mjs")"
fi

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

cat > "$TMP_DIR/t04b_l3_explicit_k.sdr" << 'EOF'
use std.str.intToStr
effect Yield { def yield(x: Int): Void }
def main(): Void = printLn(intToStr(match { Yield.yield(1); 42 } { effect Yield.yield(_), k -> resumeWith(k, ()) }))
EOF
run_native_and_check "t04b_l3_explicit_k_native" "$TMP_DIR/t04b_l3_explicit_k.sdr" "42"

cat > "$TMP_DIR/t04c_l3_nontail.sdr" << 'EOF'
use std.str.intToStr
effect Clock { def nowMs(): Int }
def main(): Void = printLn(intToStr(match Clock.nowMs() { effect Clock.nowMs() -> 1 + resume(10) }))
EOF
run_native_and_check "t04c_l3_nontail_native" "$TMP_DIR/t04c_l3_nontail.sdr" "11"

cat > "$TMP_DIR/t04d_l3_cond_nontail.sdr" << 'EOF'
use std.str.intToStr
effect Clock { def nowMs(): Int }
def main(): Void = printLn(intToStr(match Clock.nowMs() { effect Clock.nowMs() -> if (true) 1 + resume(10) else 0 }))
EOF
run_native_and_check "t04d_l3_cond_nontail_native" "$TMP_DIR/t04d_l3_cond_nontail.sdr" "11"

cat > "$TMP_DIR/t04e_l3_double_resume.sdr" << 'EOF'
use std.str.intToStr
effect Clock { def nowMs(): Int }
def main(): Void = printLn(intToStr(match Clock.nowMs() { effect Clock.nowMs() -> { let _ = resume(1); resume(2) } }))
EOF
set +e
dbl_err="$("$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t04e_l3_double_resume.sdr" -o "$TMP_DIR/t04e_bin$EXE_EXT" 2>&1)"
dbl_rc=$?
set -e
if [ "$dbl_rc" -eq 0 ] || ! printf '%s\n' "$dbl_err" | grep -q "multi-shot effect continuations are not supported"; then
    echo "FAIL [t04e_l3_implicit_multishot_rejected]: expected compile-time rejection, rc=$dbl_rc out=$dbl_err" >&2
    exit 1
fi
echo "PASS [t04e_l3_implicit_multishot_rejected]"
PASS=$((PASS + 1))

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

cat > "$TMP_DIR/t04f_l3_guard_resume.sdr" << 'EOF'
use std.str.intToStr
effect Clock { def nowMs(): Int }
def main(): Void = printLn(intToStr(match Clock.nowMs() {
    effect Clock.nowMs() if (resume(1) > 0) -> 77,
    effect Clock.nowMs() -> 0,
}))
EOF
run_native_and_check "t04f_l3_guard_resume_native" "$TMP_DIR/t04f_l3_guard_resume.sdr" "77"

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

"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/t05_a$EXE_EXT" "$TMP_DIR/t05_ord_a.sdr"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/t05_b$EXE_EXT" "$TMP_DIR/t05_ord_b.sdr"
assert_eq "t05_order_independence_out" "$("$TMP_DIR/t05_a$EXE_EXT")" "$("$TMP_DIR/t05_b$EXE_EXT")"
assert_eq "t05_order_independence_val" "28" "$("$TMP_DIR/t05_a$EXE_EXT")"

# Also verify identical mangled specialization symbols regardless of `{Alpha, Beta}` vs `{Beta, Alpha}`
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/t05_a.ll" "$TMP_DIR/t05_ord_a.sdr"
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/t05_b.ll" "$TMP_DIR/t05_ord_b.sdr"
SYMS_A="$(grep -E '^define .*@main\(' "$TMP_DIR/t05_a.ll" | head -n 1)"
SYMS_B="$(grep -E '^define .*@main\(' "$TMP_DIR/t05_b.ll" | head -n 1)"
assert_eq "t05_order_ir_main_sig" "$SYMS_A" "$SYMS_B"

# ============================================================================
# 6. Compiler Invariant 2: Diamond DAG Sharing & Non-Regular Mono Budget Guard
# ============================================================================

cat > "$TMP_DIR/t06_dag.sdr" << 'EOF'
use std.str.intToStr
effect Clock { def nowMs(): Int }
def d0(f: () -> Int / e): Int / e = f()
def d1(f: () -> Int / e): Int / e = d0(f) + d0(f)
def d2(f: () -> Int / e): Int / e = d1(f) + d1(f)
def d3(f: () -> Int / e): Int / e = d2(f) + d2(f)
def d4(f: () -> Int / e): Int / e = d3(f) + d3(f)
def d5(f: () -> Int / e): Int / e = d4(f) + d4(f)
def d6(f: () -> Int / e): Int / e = d5(f) + d5(f)
def d7(f: () -> Int / e): Int / e = d6(f) + d6(f)
def d8(f: () -> Int / e): Int / e = d7(f) + d7(f)
def main(): Void = {
    let v = match d8(() -> Clock.nowMs()) { effect Clock.nowMs() -> resume(1) };
    printLn(intToStr(v))
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/t06_dag$EXE_EXT" "$TMP_DIR/t06_dag.sdr"
assert_eq "t06_diamond_dag_exec" "256" "$("$TMP_DIR/t06_dag$EXE_EXT")"

cat > "$TMP_DIR/t06_nonreg.sdr" << 'EOF'
effect Box a { def ping(): a }
def (Eq a) => grow(n: Int, x: a): Int / Box a =
    if (n <= 0) 0
    else match grow(n - 1, Some(x)) {
        effect Box.ping() -> resume(Some(Box.ping())),
    }
def main(): Int = match grow(2, 1) { effect Box.ping() -> resume(1) }
EOF
expect_build_err "t06_nonreg_mono_budget" "$TMP_DIR/t06_nonreg.sdr" "error\[monomorphize\]"

# Non-regular recursive ADT subeffect coercion must hit specialization budget cleanly (not hang)
cat > "$TMP_DIR/t06_nonreg_adt_coerce.sdr" << 'EOF'
use std.str.intToStr
effect Clock { def now(): Int }
data Nest a { Leaf(a), Step(Nest (List a)) }
def source(): Nest (() -> Int / {}) = Leaf(() -> 8)
def consume(n: Nest (() -> Int / Clock)): Int = match n {
    Leaf(f) -> match f() { effect Clock.now() -> resume(99) },
    Step(_) -> 0,
}
def main(): Void = printLn(intToStr(consume(source())))
EOF
expect_build_err "t06_nonreg_adt_coerce_budget" "$TMP_DIR/t06_nonreg_adt_coerce.sdr" "error\[monomorphize\].*'Nest'"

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
use std.list.listMap
use std.str.intToStr
use eff_a.{Clock, State, withState}
use eff_b

def main(): Void = {
    let (xs, st) = match (
        match withState(5, () ->
            listMap([1, 2], x -> {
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

cat > "$TMP_DIR/t04g_break_scrut.sdr" << 'EOF'
effect Ask { def ask(): Int }
def main(): Void = {
    let i = cell 0;
    for _ in [0, 1, 2, 3, 4] {
        let _ = match ({ if (@i == 3) break; Ask.ask() }) {
            effect Ask.ask() -> resume(@i),
        };
        i <- @i + 1
    }
}
EOF
expect_build_err "t04g_break_scrut_diag" "$TMP_DIR/t04g_break_scrut.sdr" "error\[unsupported\].*effect handler"

cat > "$TMP_DIR/t04h_break_arm.sdr" << 'EOF'
effect Ask { def ask(): Int }
def main(): Void = {
    let i = cell 0;
    for _ in [0, 1, 2, 3, 4] {
        let _ = match Ask.ask() {
            effect Ask.ask() -> { if (@i == 3) break; resume(@i) },
        };
        i <- @i + 1
    }
}
EOF
expect_build_err "t04h_break_arm_diag" "$TMP_DIR/t04h_break_arm.sdr" "error\[unsupported\].*effect handler"

cat > "$TMP_DIR/t04i_continue_arm.sdr" << 'EOF'
effect Ask { def ask(): Int }
def main(): Void = {
    let i = cell 0;
    for _ in [0, 1, 2, 3, 4] {
        i <- @i + 1;
        let _ = match Ask.ask() {
            effect Ask.ask() -> { if (@i == 3) continue; resume(@i) },
        };
        ()
    }
}
EOF
expect_build_err "t04i_continue_arm_diag" "$TMP_DIR/t04i_continue_arm.sdr" "error\[unsupported\].*effect handler"

cat > "$TMP_DIR/t04j_defer_arm.sdr" << 'EOF'
effect Ask { def ask(): Int }
def main(): Void = {
    let _ = match ({ printLn("scrut"); Ask.ask() }) {
        effect Ask.ask() -> { defer { printLn("late") }; let v = resume(1); printLn("mid"); v },
    };
    ()
}
EOF
run_native_and_check "t04j_l3_defer_arm_native" "$TMP_DIR/t04j_defer_arm.sdr" "scrut
mid
late"

cat > "$TMP_DIR/t04k_shadow_panic.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
def main(): Void = {
    let panic = (n: Int) -> n + 100;
    let r = match (Ask.ask() + 1) {
        effect Ask.ask() -> panic(1),
    };
    printLn(intToStr(r))
}
EOF
assert_eq "t04k_shadow_panic_aborts_eval" "101" "$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/t04k_shadow_panic.sdr")"

cat > "$TMP_DIR/t09_r1_adversarial.sdr" << 'EOF'
use std.str.{intToStr, strJoin}
use std.vec.{vecNew, vecPush, vecToList}

effect Get { def get(): Int }

// Effect-subtyping join in polymorphic HOF (effect-var `e` AND value-var `a`)
def pickSecond(f: () -> Int / e, g: () -> Int / e): () -> Int / e = {
    let _ = f;
    g
}
def pickVal(x: a, y: a): a = {
    let _ = x;
    y
}

// Widened cell assignment (pure -> effectful closure)
def writeCell(c: Cell (() -> Int / Get), f: () -> Int / {}): Void = { c <- f }

def main(): Void = {
    // 1. HOF join (top-level & poly local let)
    let fp: () -> Int / {} = () -> 7;
    let fg: () -> Int / Get = () -> Get.get();
    let h1 = pickSecond(fp, fg);
    let r1 = match h1() { effect Get.get() -> resume(31) };
    let pickLocal = (a, b) -> { let _ = a; b };
    let h2 = pickLocal(fp, fg);
    let r2 = match h2() { effect Get.get() -> resume(31) };
    let h2b = pickVal(fp, fg);
    let r2b = match h2b() { effect Get.get() -> resume(31) };

    // 2. Widened cell
    let c: Cell (() -> Int / Get) = cell (() -> Get.get());
    writeCell(c, () -> 27);
    let r3 = match (@c)() { effect Get.get() -> resume(5) };

    // 3. `break` in value arm (not crossing handler thunk boundary)
    let i = cell 0;
    let tot = cell 0;
    for _ in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] {
        let v = match (Get.get() * 2) {
            x -> { if (@i == 3) break; x },
            effect Get.get() -> resume(@i),
        };
        tot <- @tot + v;
        i <- @i + 1
    };

    // 4. `break` inside INNER loop within scrutinee & within effect arm
    let innerScrut = match ({
        let k = cell 0;
        for _ in [0, 1, 2, 3] {
            if (@k == 3) break;
            k <- @k + Get.get()
        };
        @k
    }) {
        effect Get.get() -> {
            let j = cell 0;
            for _ in [0, 1, 2, 3] {
                j <- @j + 1;
                if (@j == 1) break
            };
            resume(@j)
        },
    };

    // 5. Block-local `defer` finishing BEFORE `resume(v)` inside effect arm
    let tr = vecNew();
    let rDef = match ({
        let x = Get.get();
        vecPush(tr, "after");
        x
    }) {
        effect Get.get() -> {
            {
                defer { vecPush(tr, "local-defer") };
                vecPush(tr, "work")
            };
            resume(42)
        },
    };

    printLn(
        intToStr(r1) + ":" + intToStr(r2) + ":" + intToStr(r2b) + ":" + intToStr(r3)
        + ":" + intToStr(@tot) + "," + intToStr(@i)
        + ":" + intToStr(innerScrut)
        + ":" + strJoin(vecToList(tr), ",") + ":" + intToStr(rDef)
    )
}
EOF

EXPECTED_T09="31:31:31:27:6,3:3:work,local-defer,after:42"
assert_eq "t09_adv_eval" "$EXPECTED_T09" "$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/t09_r1_adversarial.sdr")"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/t09_o2$EXE_EXT" "$TMP_DIR/t09_r1_adversarial.sdr"
assert_eq "t09_adv_native_O2" "$EXPECTED_T09" "$("$TMP_DIR/t09_o2$EXE_EXT")"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" --dev -o "$TMP_DIR/t09_dev$EXE_EXT" "$TMP_DIR/t09_r1_adversarial.sdr"
assert_eq "t09_adv_native_dev" "$EXPECTED_T09" "$("$TMP_DIR/t09_dev$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O2 -o "$TMP_DIR/t09.mjs" "$TMP_DIR/t09_r1_adversarial.sdr"
    assert_eq "t09_adv_js" "$EXPECTED_T09" "$(node "$TMP_DIR/t09.mjs")"
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 -o "$TMP_DIR/t09_wgc.wasm" "$TMP_DIR/t09_r1_adversarial.sdr"
    assert_eq "t09_adv_wasmgc" "$EXPECTED_T09" "$(run_wgc "$TMP_DIR/t09_wgc.wasm" "$TMP_DIR/t09_wgc.mjs")"
fi

echo "PASS [effects_pr1b]: all $PASS algebraic effects PR 1b checks passed!"

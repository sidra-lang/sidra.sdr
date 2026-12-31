#!/bin/sh
# Wave E0 regression suite: L1 static handler specialization & `$EffRec$*` evidence unpacking
# Covers:
#   1. Deep multi-layer cross-function L1 State/Ask hot loop & inline closure loop (positive IR assertions:
#      zero indirect closure dispatch, zero `$EffRec$` param/alloc, zero handler closure alloc, zero loop poll)
#   2. Nested same-effect shadowing (static nested `runState` + recursive dynamic shadowing `nestedRec`)
#   3. Multi-effect combination (L1 `State` + `Ask` + `Emit` alongside L2 `Fail` with `defer`)
#   4. Pure L1 effect loop inside a real `std.conc` Fiber program (`fiberScope`/`fiberYield`)
#   5. Cross-module L1 effect calls (`--src-root`, `SIDRA_JOBS=1` vs `SIDRA_JOBS=4`, `.sdri` cache)
#   6. Recursive function with 12 distinct static handlers (bounded per-fn specialization budget <= 8)
#   7. Dynamic/unknown handler fallback + declaration order independence + 4-backend parity (Native/Eval/JS/WasmGC)
set -eu

SIDRA_TEST_PREFIX="sidra_wave_e0"
. "$(dirname "$0")/lib_test.sh"

# ============================================================================
# 1. Deep Cross-Function L1 Loop, Inline Closure Loop, Shadowing, Multi-Effect,
#    Dynamic Handler & 4-Backend Parity
# ============================================================================

cat > "$TMP_DIR/e0_core.sdr" << 'EOF'
use std.eff.{State, Ask, Fail, Emit, runState, runAsk, runFail, forEachEmit}
use std.result.{Result, Ok, Err}
use std.str.intToStr

effect Logger {
    def log(n: Int): Void,
}

// Multi-layer helpers intentionally padded with branches so they exceed general inline cost
// and exercise transitive L1 `$EffRec$` specialization across multiple call layers.
def layer3Loop(n: Int, bias: Int): Int / {State Int, Ask Int} = {
    for (i = 0) {
        if (i < n) {
            let cur = State.get();
            let mult = Ask.ask();
            let idx = i;
            let delta = if (idx % 3 == 0) idx * mult + bias
                        else if (idx % 3 == 1) idx * mult - bias
                        else (idx + 1) * mult;
            State.put(cur + delta);
            continue(idx + 1)
        }
    };
    State.get()
}

def layer2(n: Int, tag: Int): Int / {State Int, Ask Int} = {
    let b = match tag {
        0 -> 1,
        1 -> 2,
        2 -> 3,
        3 -> 5,
        4 -> 7,
        5 -> 11,
        6 -> 13,
        _ -> 17,
    };
    let pre = State.get() + Ask.ask();
    State.put(pre);
    let r = layer3Loop(n, b);
    State.put(r + b);
    State.get()
}

def layer1(n: Int, tag: Int): Int / {State Int, Ask Int} = {
    let t2 = match tag {
        0 -> 1,
        1 -> 2,
        2 -> 3,
        3 -> 4,
        4 -> 5,
        5 -> 6,
        6 -> 7,
        _ -> 0,
    };
    let a = layer2(n, tag);
    let b = layer2(n / 2, t2);
    a + b
}

// Self-recursive function with L1 State
def recSum(n: Int): Int / State Int =
    if (n <= 0) State.get()
    else {
        State.put(State.get() + n);
        recSum(n - 1)
    }

// Dynamic recursive shadowing of the SAME effect `State Int`
def nestedRec(depth: Int): Int / State Int =
    if (depth <= 0) State.get()
    else {
        let outerBefore = State.get();
        State.put(outerBefore + 1);
        let (innerRes, innerFinal) = runState(outerBefore * 10, () -> nestedRec(depth - 1));
        let outerAfter = State.get();
        innerRes + innerFinal + outerAfter
    }

// Static nested shadowing of the SAME effect `State Int` sharing `recSum`
def testNestedShadowing(): String = {
    let (r, outerFinal) = runState(10, () -> {
        let a = recSum(4); // outer: 10 + 10 = 20
        let (innerR, innerFinal) = runState(100, () -> {
            let b = recSum(5); // inner: 100 + 15 = 115
            b
        });
        let outerCheck = State.get(); // MUST still be 20!
        a + innerR + innerFinal + outerCheck
    });
    let (nr, nOuter) = runState(2, () -> nestedRec(3));
    intToStr(r) + ":" + intToStr(outerFinal) + ":" + intToStr(nr) + ":" + intToStr(nOuter)
}

// Multi-effect combination: L1 State + Ask + Emit alongside L2 Fail with LIFO defer
def multiEffWork(n: Int, limit: Int): Int / {State Int, Ask Int, Emit Int, Fail String} = {
    defer { Emit.emit(-99) };
    for (i = 0) {
        if (i < n) {
            let cur = State.get();
            let next = cur + i * Ask.ask();
            if (next > limit) {
                Emit.emit(next);
                Fail.fail("cap")
            };
            State.put(next);
            continue(i + 1)
        }
    };
    Emit.emit(State.get());
    State.get()
}

def testMultiEff(): String = {
    let logSum = cell 0;
    // Order A: L2 Fail outside pure L1 Emit/Ask/State — all 3 L1 effects unpack completely
    let rOk = runFail(() -> match runAsk(2, () -> runState(0, () -> multiEffWork(10, 1000))) {
        effect Emit.emit(x) -> { logSum <- @logSum + x; resume(()) },
    });
    // Order B: L1 Emit outside L2 Fail — verifies L1-outside-L2 + LIFO defer soundness
    let rErr = forEachEmit(
        () -> runFail(() -> runAsk(2, () -> runState(0, () -> multiEffWork(10, 20)))),
        x -> logSum <- @logSum + x
    );
    let s1 = match rOk { Ok((v, st)) -> intToStr(v) + "/" + intToStr(st), Err(e) -> "E:" + e };
    let s2 = match rErr { Ok((v, st)) -> intToStr(v) + "/" + intToStr(st), Err(e) -> "E:" + e };
    s1 + "|" + s2 + "|" + intToStr(@logSum)
}

// Dynamic / unknown handler selection via indirect callback (must remain 100% sound)
def runWithDynamicState(flag: Bool, n: Int): Int = {
    let stA = cell 100;
    let stB = cell 200;
    let runner: (() -> Int / State Int) -> Int =
        if (flag) (body) -> match body() {
            effect State.get() -> resume(@stA),
            effect State.put(v) -> { stA <- v + 1; resume(()) },
        } else (body) -> match body() {
            effect State.get() -> resume(@stB),
            effect State.put(v) -> { stB <- v + 2; resume(()) },
        };
    runner(() -> recSum(n))
}

// Zero-FV handler (ignore Logger) should eliminate all logging params & calls
def logLoop(n: Int): Int / Logger = {
    let acc = for (acc = 0, i = 0) {
        if (i < n) {
            Logger.log(i);
            let acc = acc + i;
            continue(acc, i + 1)
        } else acc
    };
    acc
}

pub def testDeepHot(n: Int): Int = {
    let (r, st) = runState(0, () -> runAsk(3, () -> layer1(n, 2)));
    r + st
}

pub def testInlineLoop(n: Int): Int = {
    let (r, st) = runState(0, () -> {
        for (i = 0) {
            if (i < n) {
                State.put(State.get() + i);
                continue(i + 1)
            }
        };
        State.get()
    });
    r + st
}

pub def testZeroFvLog(n: Int): Int =
    match logLoop(n) {
        effect Logger.log(_) -> resume(()),
    }

def main(): Void = {
    let d = testDeepHot(30);
    let il = testInlineLoop(100);
    let zl = testZeroFvLog(50);
    let ns = testNestedShadowing();
    let me = testMultiEff();
    let dyn1 = runWithDynamicState(true, 4);
    let dyn2 = runWithDynamicState(false, 4);
    printLn(
        intToStr(d) + "|" + intToStr(il) + "|" + intToStr(zl)
        + "|" + ns + "|" + me + "|" + intToStr(dyn1) + ":" + intToStr(dyn2)
    )
}
EOF

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/e0_core.ll" "$TMP_DIR/e0_core.sdr"
CC="$CC" HOST_CC_TARGET="$HOST_CC_TARGET" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/e0_core.ll"
"$PYTHON" - "$TMP_DIR/e0_core.ll" << 'PYEOF'
import re, sys

ir = open(sys.argv[1], encoding="utf-8").read()

def find_fns(pattern):
    return re.findall(r'^(define [^\n]*' + pattern + r'[^\n]*\{(?:.*?)^\})', ir, re.M | re.S)

# 1a. Deep cross-function `layer3Loop` specialized with zero `$EffRec$` params, zero indirect calls, zero loop poll
l3_fns = find_fns(r'@"?__sdr_fn_layer3Loop\$effspec\$[^"\s(]*"?\(')
assert l3_fns, f"expected Wave E0 specialization for layer3Loop:\n{ir[:2000]}"
for fn in l3_fns:
    sig = fn.splitlines()[0]
    assert "{ ptr, ptr }" not in sig, f"layer3Loop$effspec$ kept $EffRec$ struct param: {sig}"
    ind_calls = re.findall(r'call (?:i64|void) %[\w.]+\(', fn)
    assert not ind_calls, f"layer3Loop$effspec$ kept indirect closure calls: {ind_calls}\n{fn}"
    assert "@.poll()" not in fn, f"layer3Loop$effspec$ kept safepoint poll in pure L1 loop:\n{fn}"

# 1b. `testDeepHot` eliminates handler closure allocs & calls specialized `layer1$effspec$`
dh_fns = find_fns(r'@"?__sdr_fn_testDeepHot"?\(')
assert dh_fns, "missing testDeepHot"
dh = dh_fns[0]
assert "alloca { ptr," not in dh, f"testDeepHot kept stack closure alloc:\n{dh}"
# Allow only the single scalar State Cell Int (`rc_alloc_small(i64 0, i64 1)`); forbid any closure/boxed alloc
assert not re.search(r'@rc_alloc\(|@rc_alloc_small\(i64 [1-9]|@rc_alloc_small\(i64 0, i64 (?!1\))', dh), f"testDeepHot kept heap closure alloc:\n{dh}"
assert "layer1$effspec$" in dh, f"testDeepHot did not call specialized layer1$effspec$:\n{dh}"

# 1c. `testInlineLoop` specializes inline closure loop with zero indirect calls and zero loop poll
il_fns = find_fns(r'@"?__sdr_fn_testInlineLoop"?\(')
assert il_fns, "missing testInlineLoop"
il = il_fns[0]
assert "alloca { ptr," not in il, f"testInlineLoop kept handler closure alloc:\n{il}"
il_specs = find_fns(r'@"?__sdr_fn_testInlineLoop\.inner\.closure[^"\s(]*\$effspec\$[^"\s(]*"?\(')
assert il_specs, f"expected specialized inline loop closure for testInlineLoop:\n{il}"
for fn in il_specs:
    assert not re.findall(r'call (?:i64|void) %[\w.]+\(', fn), f"inline loop kept indirect calls:\n{fn}"
    assert "@.poll()" not in fn, f"inline loop kept safepoint poll:\n{fn}"

# 1d. `testZeroFvLog` unpacks 0-FV Logger into 1-arg `logLoop$effspec$(i64)` with zero indirect calls & zero poll
zl_specs = find_fns(r'@"?__sdr_fn_logLoop\$effspec\$[^"\s(]*"?\(')
assert zl_specs, "expected specialized logLoop$effspec$"
for fn in zl_specs:
    sig = fn.splitlines()[0]
    assert re.search(r'\(i64 noundef %arg0\)', sig), f"0-FV logLoop$effspec$ did not drop evidence param: {sig}"
    assert not re.findall(r'call (?:i64|void) %[\w.]+\(', fn), f"logLoop$effspec$ kept indirect call:\n{fn}"
    assert "@.poll()" not in fn, f"logLoop$effspec$ kept safepoint poll:\n{fn}"

# 1e. `multiEffWork` specializes L1 State+Ask+Emit while keeping L2 Fail intact
me_specs = find_fns(r'@"?__sdr_fn_multiEffWork\$effspec\$[^"\s(]*"?\(')
assert me_specs, "expected specialized multiEffWork$effspec$"
# Order A (L2 Fail outside L1 Emit/Ask/State) must unpack all 3 L1 effects (<=1 indirect call for L2 Fail)
fully_unpacked_me = [
    fn for fn in me_specs
    if "{ ptr, ptr }" not in fn.splitlines()[0]
    and len(re.findall(r'call [^\n]* %[\w.]+\(', fn)) <= 1
]
assert fully_unpacked_me, f"expected fully-unpacked L1 multiEffWork$effspec$ with <=1 indirect call (L2 Fail):\n{me_specs}"
PYEOF
echo "PASS [e0_ir_positive_assertions]"

"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e0_core_o2$EXE_EXT" "$TMP_DIR/e0_core.sdr"
EXPECTED_CORE="$("$TMP_DIR/e0_core_o2$EXE_EXT")"
# Verify exact expected arithmetic (computed independently)
assert_eq "e0_core_native_o2" "4699|9900|1225|270:20:4447:3|90/90|E:cap|-78|114:218" "$EXPECTED_CORE"

"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" --dev -o "$TMP_DIR/e0_core_dev$EXE_EXT" "$TMP_DIR/e0_core.sdr"
assert_eq "e0_core_native_dev" "$EXPECTED_CORE" "$("$TMP_DIR/e0_core_dev$EXE_EXT")"
assert_eq "e0_core_eval" "$EXPECTED_CORE" "$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/e0_core.sdr")"

if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O2 -o "$TMP_DIR/e0_core_o2.mjs" "$TMP_DIR/e0_core.sdr"
    assert_eq "e0_core_js_o2" "$EXPECTED_CORE" "$(node "$TMP_DIR/e0_core_o2.mjs")"
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 -o "$TMP_DIR/e0_core_o2.wasm" "$TMP_DIR/e0_core.sdr"
    assert_eq "e0_core_wasmgc_o2" "$EXPECTED_CORE" "$(run_wgc "$TMP_DIR/e0_core_o2.wasm" "$TMP_DIR/e0_core_o2.mjs")"
fi

# ============================================================================
# 2. Pure L1 Effect Loop Inside Real `std.conc` Fiber Program
# ============================================================================

cat > "$TMP_DIR/e0_fiber.sdr" << 'EOF'
use std.conc.{fiberScope, scopeSpawn, fiberAwait, fiberYield}
use std.eff.{State, Ask, runState, runAsk}
use std.str.intToStr

def fiberHotLoop(n: Int): Int / {State Int, Ask Int} = {
    for (i = 0) {
        if (i < n) {
            let cur = State.get();
            State.put(cur + i * Ask.ask());
            continue(i + 1)
        }
    };
    State.get()
}

def main(): Void = {
    let total = fiberScope(s -> {
        let f1 = scopeSpawn(s, () -> {
            fiberYield();
            let (r, st) = runState(0, () -> runAsk(3, () -> fiberHotLoop(200)));
            r + st
        });
        let f2 = scopeSpawn(s, () -> {
            fiberYield();
            let (r, st) = runState(10, () -> runAsk(5, () -> fiberHotLoop(100)));
            r + st
        });
        fiberAwait(f1) + fiberAwait(f2)
    });
    printLn(intToStr(total))
}
EOF

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/e0_fiber.ll" "$TMP_DIR/e0_fiber.sdr"
CC="$CC" HOST_CC_TARGET="$HOST_CC_TARGET" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/e0_fiber.ll"
"$PYTHON" - "$TMP_DIR/e0_fiber.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
fns = re.findall(r'^(define [^\n]*@"?__sdr_fn_fiberHotLoop\$effspec\$[^"\s(]*"?\([^\n]*\{(?:.*?)^\})', ir, re.M | re.S)
assert len(fns) == 1, f"expected exactly 1 shared fiberHotLoop$effspec$ for both fibers, found {len(fns)}"
fn = fns[0]
assert "{ ptr, ptr }" not in fn.splitlines()[0], f"fiberHotLoop$effspec$ kept $EffRec$: {fn.splitlines()[0]}"
assert not re.findall(r'call (?:i64|void) %[\w.]+\(', fn), f"fiberHotLoop$effspec$ kept indirect call:\n{fn}"
assert "@.poll()" not in fn, f"fiberHotLoop$effspec$ kept loop poll:\n{fn}"
PYEOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e0_fiber$EXE_EXT" "$TMP_DIR/e0_fiber.sdr"
assert_eq "e0_fiber_l1_loop" "168920" "$("$TMP_DIR/e0_fiber$EXE_EXT")"

# ============================================================================
# 3. Cross-Module L1 Effect Calls (`sidra.toml`, SIDRA_JOBS=1 vs 4, real `.sdri` cache hit)
# ============================================================================

mkdir -p "$TMP_DIR/xmod/src"
cat > "$TMP_DIR/xmod/sidra.toml" << 'EOF'
[package]
name = "xmod"
version = "0.1.0"
entry = "src/main.sdr"
EOF

cat > "$TMP_DIR/xmod/src/effs.sdr" << 'EOF'
pub effect Counter {
    def cur(): Int,
    def add(d: Int): Void,
}

pub def runCounter(init: Int, body: () -> a / {Counter | e}): (a, Int) / e = {
    let c = cell init;
    let r = match body() {
        effect Counter.cur() -> resume(@c),
        effect Counter.add(d) -> { c <- @c + d; resume(()) },
    };
    (r, @c)
}
EOF

cat > "$TMP_DIR/xmod/src/work.sdr" << 'EOF'
use effs.Counter

pub def workLoop(n: Int): Int / Counter = {
    for (i = 0) {
        if (i < n) {
            Counter.add(i + 1);
            continue(i + 1)
        }
    };
    Counter.cur()
}
EOF

cat > "$TMP_DIR/xmod/src/main.sdr" << 'EOF'
use std.str.intToStr
use effs.runCounter
use work.workLoop

def main(): Void = {
    let (r, st) = runCounter(5, () -> workLoop(100));
    printLn(intToStr(r) + ":" + intToStr(st))
}
EOF

XMOD_CACHE="$TMP_DIR/xmod_cache"
(cd "$TMP_DIR/xmod" && SIDRA_CACHE_DIR="$XMOD_CACHE" SIDRA_JOBS=1 "$ABS_SIDRA_BIN" build --no-cache -O2 -e -o "$TMP_DIR/xmod_j1.ll")
(cd "$TMP_DIR/xmod" && SIDRA_CACHE_DIR="$XMOD_CACHE" SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --no-cache -O2 -e -o "$TMP_DIR/xmod_j4.ll")
diff -u "$TMP_DIR/xmod_j1.ll" "$TMP_DIR/xmod_j4.ll"
"$PYTHON" - "$TMP_DIR/xmod_j1.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
fns = re.findall(r'^(define [^\n]*@"?__sdr_fn_work\.workLoop\$effspec\$[^"\s(]*"?\([^\n]*\{(?:.*?)^\})', ir, re.M | re.S)
assert fns, "expected cross-module work.workLoop$effspec$ specialization"
assert not re.findall(r'call (?:i64|void) %[\w.]+\(', fns[0]), f"cross-module workLoop$effspec$ kept indirect call:\n{fns[0]}"
assert "@.poll()" not in fns[0], f"cross-module workLoop$effspec$ kept loop poll:\n{fns[0]}"
PYEOF

# Cold check populates cache; second check hits cache; modifying main.sdr hits `.sdri` for effs/work
xmod_miss="$(cd "$TMP_DIR/xmod" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$XMOD_CACHE" SIDRA_JOBS=4 "$ABS_SIDRA_BIN" check 2>&1)"
xmod_hit="$(cd "$TMP_DIR/xmod" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$XMOD_CACHE" SIDRA_JOBS=4 "$ABS_SIDRA_BIN" check 2>&1)"
if ! printf '%s\n' "$xmod_miss" | grep -Fq "check=miss" || ! printf '%s\n' "$xmod_hit" | grep -Fq "check=hit"; then
    echo "FAIL [e0_xmod_cache_warm]: expected check=miss then check=hit (miss=$xmod_miss, hit=$xmod_hit)" >&2
    exit 1
fi
(cd "$TMP_DIR/xmod" && SIDRA_CACHE_DIR="$XMOD_CACHE" "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/xmod_bin$EXE_EXT")
assert_eq "e0_cross_module_cold" "5055:5055" "$("$TMP_DIR/xmod_bin$EXE_EXT")"

# Dirty only entry module so `effs` and `work` load via warm `.sdri` cache
cat > "$TMP_DIR/xmod/src/main.sdr" << 'EOF'
use std.str.intToStr
use effs.runCounter
use work.workLoop

def main(): Void = {
    let (r, st) = runCounter(7, () -> workLoop(100));
    printLn(intToStr(r) + ":" + intToStr(st))
}
EOF
xmod_sdri="$(cd "$TMP_DIR/xmod" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$XMOD_CACHE" SIDRA_JOBS=4 "$ABS_SIDRA_BIN" check 2>&1)"
if ! printf '%s\n' "$xmod_sdri" | grep -Fq "check=sdri_hit"; then
    echo "FAIL [e0_xmod_sdri_hit]: expected check=sdri_hit on dirty entry module (out=$xmod_sdri)" >&2
    exit 1
fi
(cd "$TMP_DIR/xmod" && SIDRA_CACHE_DIR="$XMOD_CACHE" "$ABS_SIDRA_BIN" build -O2 -e -o "$TMP_DIR/xmod_warm.ll")
(cd "$TMP_DIR/xmod" && SIDRA_CACHE_DIR="$XMOD_CACHE" "$ABS_SIDRA_BIN" build --no-cache -O2 -e -o "$TMP_DIR/xmod_cold2.ll")
diff -u "$TMP_DIR/xmod_cold2.ll" "$TMP_DIR/xmod_warm.ll"
(cd "$TMP_DIR/xmod" && SIDRA_CACHE_DIR="$XMOD_CACHE" "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/xmod_bin2$EXE_EXT")
assert_eq "e0_cross_module_sdri_hit" "5057:5057" "$("$TMP_DIR/xmod_bin2$EXE_EXT")"

# ============================================================================
# 4. Bounded Specialization Budget Stress Test (12 Distinct Handlers on 1 Rec Fn)
#    + Declaration Order Independence
# ============================================================================

cat > "$TMP_DIR/e0_budget_a.sdr" << 'EOF'
use std.str.intToStr

effect Step {
    def step(x: Int): Int,
}

def recApply(n: Int, acc: Int): Int / Step =
    if (n <= 0) acc
    else recApply(n - 1, acc + Step.step(n))

def h1(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 1) }
def h2(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 2) }
def h3(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 3) }
def h4(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 4) }
def h5(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 5) }
def h6(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 6) }
def h7(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 7) }
def h8(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 8) }
def h9(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 9) }
def h10(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 10) }
def h11(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 11) }
def h12(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 12) }

def main(): Void = {
    let s = h1(4) + h2(4) + h3(4) + h4(4) + h5(4) + h6(4)
          + h7(4) + h8(4) + h9(4) + h10(4) + h11(4) + h12(4);
    printLn(intToStr(s))
}
EOF

cat > "$TMP_DIR/e0_budget_b.sdr" << 'EOF'
use std.str.intToStr

effect Step {
    def step(x: Int): Int,
}

def h12(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 12) }
def h11(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 11) }
def h10(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 10) }
def h9(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 9) }
def h8(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 8) }
def h7(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 7) }
def h6(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 6) }
def h5(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 5) }
def h4(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 4) }
def h3(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 3) }
def h2(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 2) }
def h1(n: Int): Int = match recApply(n, 0) { effect Step.step(x) -> resume(x + 1) }

def recApply(n: Int, acc: Int): Int / Step =
    if (n <= 0) acc
    else recApply(n - 1, acc + Step.step(n))

def main(): Void = {
    let s = h1(4) + h2(4) + h3(4) + h4(4) + h5(4) + h6(4)
          + h7(4) + h8(4) + h9(4) + h10(4) + h11(4) + h12(4);
    printLn(intToStr(s))
}
EOF

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/e0_budget_a.ll" "$TMP_DIR/e0_budget_a.sdr"
"$PYTHON" - "$TMP_DIR/e0_budget_a.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
specs = re.findall(r'^define [^\n]*@"?__sdr_fn_recApply\$effspec\$[^"\s(]*"?\(', ir, re.M)
assert 1 <= len(specs) <= 8, f"expected bounded per-fn specializations in [1, 8], got {len(specs)}: {specs}"
orig = re.findall(r'^define [^\n]*@"?__sdr_fn_recApply"?\(', ir, re.M)
assert len(orig) == 1, f"expected original recApply fallback for remaining handlers beyond budget cap"
PYEOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e0_budget_a$EXE_EXT" "$TMP_DIR/e0_budget_a.sdr"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e0_budget_b$EXE_EXT" "$TMP_DIR/e0_budget_b.sdr"
assert_eq "e0_budget_a" "432" "$("$TMP_DIR/e0_budget_a$EXE_EXT")"
assert_eq "e0_budget_b_order_indep" "432" "$("$TMP_DIR/e0_budget_b$EXE_EXT")"

# ============================================================================
# 5. Hybrid L1/L3 `$ev$heap$` Preservation Across Specialization & Suspension
#    (reconstructed `$ev$heap$` evidence survives inside `$effspec$` across L3 Resume)
# ============================================================================

cat > "$TMP_DIR/e0_ev_heap.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.eff.Yield
use std.str.intToStr

effect Reader {
    def ask1(): Int,
    def ask2(): Int,
}

def runReaderHO(baseVal: Int, body: () -> Int / Reader): Int = {
    let c1 = cell baseVal;
    let c2 = cell (baseVal + 10);
    match body() {
        effect Reader.ask1() -> resume(@c1),
        effect Reader.ask2() -> resume(@c2),
    }
}

// Reconstructed `$ev$heap$` Reader evidence MUST survive inside `hybridWorker$effspec$`
// because `@cbCell` is an opaque dynamic closure invoked after L3 `Yield.yield` resumes,
// while `Reader.ask1()` before `Yield.yield` still devirtualizes directly.
def hybridWorker(
    saved: Cell (Option (Resume Void Int Reader)),
    cbCell: Cell (() -> Int / Reader),
    tag: Int
): Int / Reader = {
    let extra = match tag {
        0 -> 1, 1 -> 2, 2 -> 3, 3 -> 4, 4 -> 5, 5 -> 6, 6 -> 7, _ -> 8,
    };
    match {
        let a = Reader.ask1();
        Yield.yield(a);
        let f = @cbCell;
        a + extra + f()
    } {
        v -> v,
        effect Yield.yield(_), k -> { saved <- Some(k); 0 },
    }
}

pub def captureSpecHeap(
    saved: Cell (Option (Resume Void Int Reader)),
    cbCell: Cell (() -> Int / Reader),
    baseVal: Int
): Int =
    runReaderHO(baseVal, () -> hybridWorker(saved, cbCell, 2))

def clobberStack(n: Int): Int =
    if (n <= 0) 0
    else {
        let a = n * 3 + 1;
        let b = a ^ 0x5555;
        clobberStack(n - 1) + (b & 1)
    }

def main(): Void = {
    let saved: Cell (Option (Resume Void Int Reader)) = cell None;
    let cbCell: Cell (() -> Int / Reader) = cell (() -> Reader.ask1() + Reader.ask2());
    let _ = captureSpecHeap(saved, cbCell, 40);
    let _ = clobberStack(200);
    let res = match @saved {
        Some(k) -> match resumeWith(k, ()) {
            effect Reader.ask1() -> resume(999),
            effect Reader.ask2() -> resume(999),
        },
        None -> -1,
    };
    // a=40, extra=3, f()=40+50=90 -> 133 (NOT 999+999 and NOT stack-clobbered)
    printLn(intToStr(res))
}
EOF

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/e0_ev_heap.ll" "$TMP_DIR/e0_ev_heap.sdr"
"$PYTHON" - "$TMP_DIR/e0_ev_heap.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
fns = re.findall(r'^(define [^\n]*@"?__sdr_fn_hybridWorker\$effspec\$[^"\s(]*"?\([^\n]*\{(?:.*?)^\})', ir, re.M | re.S)
assert fns, f"expected Wave E0 specialization hybridWorker$effspec$:\n{ir[:2000]}"
fn = fns[0]
assert "alloca { ptr," not in fn, f"hybridWorker$effspec$ stack-allocated surviving $ev$heap$ closure:\n{fn}"
assert fn.count("@rc_alloc_small") >= 2, f"hybridWorker$effspec$ must heap-allocate surviving $ev$heap$ closures:\n{fn}"
PYEOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e0_ev_heap$EXE_EXT" "$TMP_DIR/e0_ev_heap.sdr"
assert_eq "e0_hybrid_ev_heap_gc_verify" "133" "$(SIDRA_GC_STRESS=1 "$TMP_DIR/e0_ev_heap$EXE_EXT")"

# ============================================================================
# 6. Recursive L1 Handler Specialization & Closure Unpacking (PR #385 patterns):
#    - 18-arm AST walker (`DiagSink` + `Cell (Option String)` + `forEach` +
#      mutual recursion `lintTerm18` <-> `lintBlock18` <-> `checkJumpArgs`)
#    - 17-arm HOF-mediated walker (`CalleeWriteCheck` collect + query via
#      `anyCTermChild` / `any`)
#    - Pure mutual recursion (`mutA` <-> `mutB`) with zero duplicate `$effspec$`
#      and nested same-effect `DiagSink` shadowing
#    - 4-backend parity (Native/Eval/JS/WasmGC)
# ============================================================================

cat > "$TMP_DIR/e0_rec_l1.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.control.{forEach, foldl, any, len}
use std.list.listRev
use std.map.{Map, mapNew, mapGet, mapInsert, mapContains}
use std.str.intToStr

effect DiagSink {
    def emitDiag(sp: Int, msg: String): Void,
    def hasDiag(): Bool,
}

effect CalleeWriteCheck {
    def onDirectFnCall(fnName: String): Bool,
}

data CTerm {
    CLit(Int),
    CGlobal(String),
    CVar(String),
    CTuple(List CTerm),
    CBlock(List CTerm),
    CMakeCls(String, List String, CTerm),
    CApplyCls(CTerm, List CTerm),
    CApplyDir(String, List CTerm),
    CBin(String, CTerm, CTerm),
    CUn(CTerm),
    CGetTag(CTerm),
    CLet(String, CTerm, CTerm),
    CIf(CTerm, CTerm, CTerm),
    CWhile(CTerm, CTerm),
    CMatch(CTerm, List (String, Option CTerm, CTerm)),
    CMakeData(String, List CTerm),
    CJump(String, List CTerm),
    CJoin(String, List String, Bool, Option CTerm, CTerm, CTerm),
}

data JoinEnvEntry {
    jeName: String,
    jeParamCount: Int,
    jeIsRec: Bool,
}

def lookupJoin(jenv: List JoinEnvEntry, name: String): Option JoinEnvEntry = match jenv {
    Nil -> None,
    Cons(e, rest) -> if (e.jeName == name) Some(e) else lookupJoin(rest, name),
}

def hasJoinName(jenv: List JoinEnvEntry, name: String): Bool = match lookupJoin(jenv, name) {
    Some(_) -> true,
    None -> false,
}

def isValBound(venv: List String, name: String): Bool = match venv {
    Nil -> false,
    Cons(n, rest) -> if (n == name) true else isValBound(rest, name),
}

def bindValNames(venv: List String, names: List String): List String =
    foldl(names, venv, (acc, n) -> Cons(n, acc))

def eachOptTerm(opt: Option CTerm, f: CTerm -> Void / e): Void / e = match opt {
    Some(c) -> f(c),
    None -> (),
}

def checkJumpArgs(sp: Int, label: String, args: List CTerm, idx: Int, venv: List String): Void / DiagSink = match args {
    Nil -> (),
    Cons(a, rest) -> {
        if (!DiagSink.hasDiag()) {
            lintTerm18(Nil, venv, a, false, None)
        };
        checkJumpArgs(sp, label, rest, idx + 1, venv)
    },
}

def lintBlock18(jenv: List JoinEnvEntry, venv: List String, es: List CTerm, inTail: Bool, exp: Option Int): Void / DiagSink = match es {
    Nil -> (),
    Cons(last, Nil) -> lintTerm18(jenv, venv, last, inTail, exp),
    Cons(h, rest) -> {
        lintTerm18(Nil, venv, h, false, None);
        if (!DiagSink.hasDiag()) lintBlock18(jenv, venv, rest, inTail, exp)
    },
}

def checkExpected18(sp: Int, actual: Int, exp: Option Int, what: String): Void / DiagSink = match exp {
    Some(e) -> if (actual != e) DiagSink.emitDiag(sp, what + " type mismatch"),
    None -> (),
}

def lintTerm18(jenv: List JoinEnvEntry, venv: List String, tm: CTerm, inTail: Bool, exp: Option Int): Void / DiagSink =
    if (!DiagSink.hasDiag()) {
        match tm {
            CLit(x) -> checkExpected18(x, 0, exp, "literal"),
            CGlobal(_) -> checkExpected18(0, 1, exp, "global"),
            CVar(nm) -> {
                if (hasJoinName(jenv, nm) && !isValBound(venv, nm)) {
                    DiagSink.emitDiag(0, "join label '" + nm + "' cannot be used as a first-class value")
                };
                checkExpected18(0, 2, exp, "variable")
            },
            CTuple(es) -> {
                forEach(es, e -> lintTerm18(Nil, venv, e, false, None));
                checkExpected18(0, 3, exp, "tuple")
            },
            CBlock(es) -> match es {
                Nil -> checkExpected18(0, 4, exp, "block"),
                _ -> lintBlock18(jenv, venv, es, inTail, exp),
            },
            CMakeCls(vd, fvs, body) -> {
                forEach(fvs, fv -> {
                    if (hasJoinName(jenv, fv) && !isValBound(venv, fv)) {
                        DiagSink.emitDiag(0, "join label '" + fv + "' cannot be captured")
                    }
                });
                lintTerm18(jenv, Cons(vd, venv), body, inTail, exp)
            },
            CApplyCls(c, args) -> {
                lintTerm18(Nil, venv, c, false, None);
                forEach(args, a -> lintTerm18(Nil, venv, a, false, None));
                checkExpected18(0, 5, exp, "closure call")
            },
            CApplyDir(_, args) -> {
                forEach(args, a -> lintTerm18(Nil, venv, a, false, None));
                checkExpected18(0, 6, exp, "call")
            },
            CBin(_, l, r) -> {
                lintTerm18(Nil, venv, l, false, None);
                lintTerm18(Nil, venv, r, false, None);
                checkExpected18(0, 7, exp, "binary op")
            },
            CUn(e) -> {
                lintTerm18(Nil, venv, e, false, None);
                checkExpected18(0, 8, exp, "unary op")
            },
            CGetTag(e) -> {
                lintTerm18(Nil, venv, e, false, None);
                checkExpected18(0, 9, exp, "get-tag")
            },
            CLet(vd, v, b) -> {
                lintTerm18(Nil, venv, v, false, None);
                lintTerm18(jenv, Cons(vd, venv), b, inTail, exp)
            },
            CIf(c, t, e) -> {
                lintTerm18(Nil, venv, c, false, None);
                lintTerm18(jenv, venv, t, inTail, exp);
                lintTerm18(jenv, venv, e, inTail, exp)
            },
            CWhile(c, b) -> {
                lintTerm18(Nil, venv, c, false, None);
                lintTerm18(Nil, venv, b, false, None);
                checkExpected18(0, 10, exp, "while")
            },
            CMatch(s, arms) -> {
                lintTerm18(Nil, venv, s, false, None);
                forEach(arms, arm -> match arm {
                    (pv, gOpt, body) -> {
                        let av = Cons(pv, venv);
                        forEach(gOpt, g -> lintTerm18(Nil, av, g, false, None));
                        lintTerm18(jenv, av, body, inTail, exp)
                    },
                })
            },
            CMakeData(_, fs) -> {
                forEach(fs, f -> lintTerm18(Nil, venv, f, false, None));
                checkExpected18(0, 11, exp, "constructor")
            },
            CJump(lbl, args) -> {
                if (!inTail) DiagSink.emitDiag(0, "jump to '" + lbl + "' must be in strict tail position")
                else match lookupJoin(jenv, lbl) {
                    None -> DiagSink.emitDiag(0, "jump to out-of-scope join '" + lbl + "'"),
                    Some(e) -> {
                        if (len(args) != e.jeParamCount)
                            DiagSink.emitDiag(0, "jump to '" + lbl + "' arity mismatch: expected " + intToStr(e.jeParamCount) + ", got " + intToStr(len(args)))
                        else checkJumpArgs(0, lbl, args, 0, venv)
                    },
                }
            },
            CJoin(jnm, params, isRec, cOpt, rhs, entry) -> {
                if (jnm == "") DiagSink.emitDiag(0, "join label name cannot be empty");
                if (!isRec) match cOpt {
                    Some(_) -> DiagSink.emitDiag(0, "non-recursive join cannot carry contracts"),
                    None -> (),
                };
                checkExpected18(0, 12, exp, "join '" + jnm + "'");
                let rhsVenv = bindValNames(venv, params);
                let e = JoinEnvEntry { jeName: jnm, jeParamCount: len(params), jeIsRec: isRec };
                let ext = Cons(e, jenv);
                let rhsJenv = if (isRec) ext else jenv;
                eachOptTerm(cOpt, c -> lintTerm18(Nil, rhsVenv, c, false, None));
                lintTerm18(rhsJenv, rhsVenv, rhs, true, exp);
                lintTerm18(ext, venv, entry, true, exp)
            },
        }
    }

pub def lintRoot18(fnName: String, body: CTerm): Result Void String = {
    let err: Cell (Option String) = cell None;
    match lintTerm18(Nil, Nil, body, true, None) {
        _ -> (),
        effect DiagSink.emitDiag(sp, msg) -> {
            match @err {
                Some(_) -> (),
                None -> err <- Some("join-lint:" + intToStr(sp) + ":" + fnName + ": " + msg),
            };
            resume(())
        },
        effect DiagSink.hasDiag() -> resume(match @err { Some(_) -> true, None -> false }),
    };
    match @err {
        Some(msg) -> Err(msg),
        None -> Ok(()),
    }
}

def anyCTermChild(tm: CTerm, f: CTerm -> Bool): Bool = match tm {
    CTuple(es) -> any(es, f),
    CBlock(es) -> any(es, f),
    CMakeCls(_, _, b) -> f(b),
    CApplyCls(c, args) -> f(c) || any(args, f),
    CApplyDir(_, args) -> any(args, f),
    CBin(_, l, r) -> f(l) || f(r),
    CUn(e) -> f(e),
    CGetTag(e) -> f(e),
    CLet(_, v, b) -> f(v) || f(b),
    CIf(c, t, e) -> f(c) || f(t) || f(e),
    CWhile(c, b) -> f(c) || f(b),
    CMatch(s, arms) -> f(s) || any(arms, a -> match a { (_, gOpt, b) -> (match gOpt { Some(g) -> f(g), None -> false }) || f(b) }),
    CMakeData(_, fs) -> any(fs, f),
    CJump(_, args) -> any(args, f),
    CJoin(_, _, _, cOpt, rhs, entry) -> (match cOpt { Some(c) -> f(c), None -> false }) || f(rhs) || f(entry),
    _ -> false,
}

def checkWritesCTerm(tm: CTerm, safe: Map String Bool): Bool / CalleeWriteCheck = match tm {
    CApplyCls(_, _) -> true,
    CApplyDir(nm, args) -> CalleeWriteCheck.onDirectFnCall(nm) || any(args, a -> checkWritesCTerm(a, safe)),
    CVar(v) -> mapContains(safe, v),
    _ -> anyCTermChild(tm, c -> checkWritesCTerm(c, safe)),
}

pub def collectWrites(tm: CTerm, safe: Map String Bool): (Bool, List String) = {
    let callees: Cell (List String) = cell Nil;
    let w = match checkWritesCTerm(tm, safe) {
        x -> x,
        effect CalleeWriteCheck.onDirectFnCall(cnm) -> {
            callees <- Cons(cnm, @callees);
            resume(false)
        },
    };
    (w, listRev(@callees))
}

pub def queryWrites(tm: CTerm, safe: Map String Bool, fnMayWrite: Map String Bool): Bool =
    match checkWritesCTerm(tm, safe) {
        x -> x,
        effect CalleeWriteCheck.onDirectFnCall(cnm) -> resume(mapGet(fnMayWrite, cnm) ?? true),
    }

// Mutual recursion with DiagSink + nested shadowing
def mutA(tm: CTerm, d: Int): Int / DiagSink =
    if (DiagSink.hasDiag()) 0
    else match tm {
        CLit(x) -> { if (x < 0) DiagSink.emitDiag(d, "neg"); x },
        CBin(_, l, r) -> mutB(l, d + 1) + mutB(r, d + 1),
        CIf(c, t, e) -> mutB(c, d + 1) + mutA(t, d + 1) + mutB(e, d + 1),
        CJoin(_, _, _, _, rhs, entry) -> mutB(rhs, d + 1) + mutA(entry, d + 1),
        _ -> 1,
    }

def mutB(tm: CTerm, d: Int): Int / DiagSink =
    if (DiagSink.hasDiag()) 0
    else match tm {
        CLit(x) -> { if (x > 100) DiagSink.emitDiag(d, "big"); x },
        CBin(_, l, r) -> mutA(l, d + 1) + mutA(r, d + 1),
        CIf(c, t, e) -> mutA(c, d + 1) + mutB(t, d + 1) + mutA(e, d + 1),
        CJoin(_, _, _, _, rhs, entry) -> mutA(rhs, d + 1) + mutB(entry, d + 1),
        _ -> 2,
    }

pub def runMutual(prefix: String, tm: CTerm): (Int, Option String) = {
    let err: Cell (Option String) = cell None;
    let r = match mutA(tm, 0) {
        v -> v,
        effect DiagSink.emitDiag(sp, msg) -> {
            match @err {
                Some(_) -> (),
                None -> err <- Some(prefix + ":" + intToStr(sp) + ":" + msg),
            };
            resume(())
        },
        effect DiagSink.hasDiag() -> resume(match @err { Some(_) -> true, None -> false }),
    };
    (r, @err)
}

def runNestedDiag(tm: CTerm): String = {
    let outerErr: Cell (Option String) = cell None;
    let innerOut: Cell String = cell "";
    let r = match {
        let a = mutA(tm, 0);
        let (ir, ie) = runMutual("inner", CBin("+", CLit(200), CLit(5)));
        innerOut <- intToStr(ir) + ":" + (match ie { Some(s) -> s, None -> "ok" });
        a
    } {
        v -> v,
        effect DiagSink.emitDiag(sp, msg) -> {
            match @outerErr {
                Some(_) -> (),
                None -> outerErr <- Some("outer:" + intToStr(sp) + ":" + msg),
            };
            resume(())
        },
        effect DiagSink.hasDiag() -> resume(match @outerErr { Some(_) -> true, None -> false }),
    };
    intToStr(r) + ":" + (match @outerErr { Some(s) -> s, None -> "ok" }) + ":" + @innerOut
}

def main(): Void = {
    let okJoin = CJoin("lp", ["x"], true, Some(CLit(1)), CMatch(CVar("x"), [("a", Some(CLit(2)), CJump("lp", [CVar("x")]))]), CJump("lp", [CLit(0)]));
    let badJoin = CJoin("lp", ["x"], true, None, CMakeData("Ok", [CJump("lp", [CLit(0)])]), CJump("lp", [CLit(1)]));
    let s1 = match lintRoot18("okfn", okJoin) { Ok(_) -> "ok", Err(e) -> "err:" + e };
    let s2 = match lintRoot18("badfn", badJoin) { Ok(_) -> "ok", Err(_) -> "err" };
    let wTree = CJoin("lp", ["x"], true, Some(CLit(1)), CApplyDir("helper", [CVar("x")]), CJump("lp", [CLit(0)]));
    let safe: Map String Bool = mapNew();
    let table: Map String Bool = mapNew();
    mapInsert(table, "helper", false);
    let (w1, cs) = collectWrites(wTree, safe);
    let w2 = queryWrites(wTree, safe, table);
    let mTree = CIf(CBin("+", CLit(1), CLit(2)), CIf(CLit(3), CLit(-1), CLit(4)), CLit(5));
    let (mr, me) = runMutual("m", mTree);
    let nd = runNestedDiag(CBin("+", CLit(4), CLit(5)));
    printLn(
        s1 + "|" + s2
        + "|" + (if (w1) "T" else "F") + ":" + intToStr(len(cs)) + ":" + (if (w2) "T" else "F")
        + "|" + intToStr(mr) + ":" + (match me { Some(s) -> s, None -> "ok" })
        + "|" + nd
    )
}
EOF

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/e0_rec_l1.ll" "$TMP_DIR/e0_rec_l1.sdr"
CC="$CC" HOST_CC_TARGET="$HOST_CC_TARGET" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/e0_rec_l1.ll"
"$PYTHON" - "$TMP_DIR/e0_rec_l1.ll" << 'PYEOF'
import re, sys

ir = open(sys.argv[1], encoding="utf-8").read()

def find_fns(pattern):
    return re.findall(r'^(define [^\n]*' + pattern + r'[^\n]*\{(?:.*?)^\})', ir, re.M | re.S)

def check_zero_cls_and_ind(fn, label, allow_cell_alloc=False, check_no_effrec_param=True, allowed_tlab_sigs=None):
    hdr = fn.splitlines()[0]
    if check_no_effrec_param:
        assert "{ ptr, ptr }" not in hdr, f"{label} kept $EffRec$ param: {hdr}"
    assert "alloca { ptr," not in fn, f"{label} kept stack closure alloc:\n{fn}"
    # Reject storing any compiled function pointer into a heap/stack closure object
    assert not re.findall(r'store ptr @"?__sdr_fn_', fn), f"{label} stored closure fn pointer:\n{fn}"
    # Exclude dynamic noscan String concats (`@rc_alloc(dyn_len, i64 1)`), matching legacy GC's
    # `@__sdr_tlab_alloc_small` filter (all closures, $EffRec$, boxed ADTs, and Cells use `@rc_alloc_small` or scanned allocs).
    rc_allocs = [
        a for a in re.findall(r'call ptr @rc_alloc(?:_small|_large)?\([^\n]*', fn)
        if not re.search(r'@rc_alloc\([^,]+,\s*i64 1\)', a)
    ]
    if allowed_tlab_sigs is not None:
        for a in rc_allocs:
            assert any(sig in a for sig in allowed_tlab_sigs), f"{label} kept unexpected heap alloc: {a}"
    elif allow_cell_alloc:
        for a in rc_allocs:
            assert "@rc_alloc_small(i64 0," in a, f"{label} kept non-Cell heap alloc (expected only class-0 16B Cell): {a}"
    else:
        assert not rc_allocs, f"{label} kept heap allocs: {rc_allocs}"
    ind = re.findall(r'call [^\n]*%[\w.]+\(', fn)
    assert not ind, f"{label} kept indirect calls: {ind}\n{fn}"

# 6a. lintRoot18 + lintTerm18 / lintBlock18 / checkJumpArgs / listForEachLoop
lr_fns = find_fns(r'@"?__sdr_fn_lintRoot18"?\(')
assert lr_fns, "missing lintRoot18"
check_zero_cls_and_ind(lr_fns[0], "lintRoot18", allow_cell_alloc=True)

for name in ["lintTerm18", "lintBlock18", "checkJumpArgs", r"std\.control\.listForEachLoop_(?:DiagSink_[^$\s\"(]+|[^$\s\"(]+_DiagSink)[^\s\"(]*"]:
    specs = find_fns(r'@"?__sdr_fn_' + name + r'\$effspec\$[^"\s(]*"?\(')
    assert specs, f"expected Wave E0 specialization for {name}"
    allowed = (
        ["@rc_alloc_small(i64 1,", "@rc_alloc_small(i64 3,"]
        if name == "lintTerm18"
        else None
    )
    for fn in specs:
        check_zero_cls_and_ind(fn, f"{name}$effspec$", allowed_tlab_sigs=allowed)

# 6b. collectWrites / queryWrites / checkWritesCTerm / anyCTermChild
# Note: `{ ptr, ptr }` in collectWrites/queryWrites/checkWritesCTerm is `Map String Bool`, NOT `$EffRec$`.
cw_fns = find_fns(r'@"?__sdr_fn_collectWrites"?\(')
assert cw_fns, "missing collectWrites"
check_zero_cls_and_ind(cw_fns[0], "collectWrites", allow_cell_alloc=True, check_no_effrec_param=False)
assert "checkWritesCTerm$effspec$" in cw_fns[0], f"collectWrites did not call specialized checkWritesCTerm:\n{cw_fns[0]}"

qw_fns = find_fns(r'@"?__sdr_fn_queryWrites"?\(')
assert qw_fns, "missing queryWrites"
check_zero_cls_and_ind(qw_fns[0], "queryWrites", allow_cell_alloc=False, check_no_effrec_param=False)
assert "checkWritesCTerm$effspec$" in qw_fns[0], f"queryWrites did not call specialized checkWritesCTerm:\n{qw_fns[0]}"

for name in ["checkWritesCTerm", r"anyCTermChild_CalleeWriteCheck\$spec\$[^\s\"(]+"]:
    specs = find_fns(r'@"?__sdr_fn_' + name + r'\$effspec\$[^"\s(]*"?\(')
    assert specs, f"expected Wave E0 specialization for {name}"
    # collectWrites appends Cons(cnm, @callees) (class 1 = 24B list node) inside checkWritesCTerm$effspec$
    allowed = (
        ["@rc_alloc_small(i64 1,"]
        if name == "checkWritesCTerm"
        else None
    )
    for fn in specs:
        check_zero_cls_and_ind(fn, f"{name}$effspec$", check_no_effrec_param=False, allowed_tlab_sigs=allowed)

# 6c. Mutual recursion (mutA <-> mutB): zero closure allocs, zero indirect calls, zero duplicate $effspec$
rm_fns = find_fns(r'@"?__sdr_fn_runMutual"?\(')
assert rm_fns, "missing runMutual"
check_zero_cls_and_ind(rm_fns[0], "runMutual", allow_cell_alloc=True)

mut_a_specs = find_fns(r'@"?__sdr_fn_mutA\$effspec\$[^"\s(]*"?\(')
mut_b_specs = find_fns(r'@"?__sdr_fn_mutB\$effspec\$[^"\s(]*"?\(')
assert mut_a_specs and mut_b_specs, "expected mutA/mutB specializations"
for fn in mut_a_specs + mut_b_specs:
    check_zero_cls_and_ind(fn, "mutSpec", allow_cell_alloc=False)
# runMutual + runNestedDiag share 2 distinct handlers -> at most 2 specializations each (no $icls$ duplicates)
assert len(mut_a_specs) <= 2, f"expected <= 2 mutA$effspec$ (no $icls$ dupes), got {len(mut_a_specs)}"
assert len(mut_b_specs) <= 2, f"expected <= 2 mutB$effspec$ (no $icls$ dupes), got {len(mut_b_specs)}"
PYEOF
echo "PASS [e0_rec_l1_ir_zero_alloc_zero_indirect]"

"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e0_rec_l1_o2$EXE_EXT" "$TMP_DIR/e0_rec_l1.sdr"
EXPECTED_REC="$("$TMP_DIR/e0_rec_l1_o2$EXE_EXT")"
assert_eq "e0_rec_l1_native_o2" "ok|err|F:1:F|5:m:2:neg|9:ok:200:inner:1:big" "$EXPECTED_REC"

"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" --dev -o "$TMP_DIR/e0_rec_l1_dev$EXE_EXT" "$TMP_DIR/e0_rec_l1.sdr"
assert_eq "e0_rec_l1_native_dev" "$EXPECTED_REC" "$("$TMP_DIR/e0_rec_l1_dev$EXE_EXT")"
assert_eq "e0_rec_l1_eval" "$EXPECTED_REC" "$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/e0_rec_l1.sdr")"

if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O2 -o "$TMP_DIR/e0_rec_l1_o2.mjs" "$TMP_DIR/e0_rec_l1.sdr"
    assert_eq "e0_rec_l1_js_o2" "$EXPECTED_REC" "$(node "$TMP_DIR/e0_rec_l1_o2.mjs")"
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 -o "$TMP_DIR/e0_rec_l1_o2.wasm" "$TMP_DIR/e0_rec_l1.sdr"
    assert_eq "e0_rec_l1_wasmgc_o2" "$EXPECTED_REC" "$(run_wgc "$TMP_DIR/e0_rec_l1_o2.wasm" "$TMP_DIR/e0_rec_l1_o2.mjs")"
fi

# ============================================================================
# 7. Round 1 Review Regressions:
#    7a. Local L2 handler inside large (>400 node) L1-propagating recursive fn
#        must NOT consume the relaxed pure-L1 budget; pure L1 control stays
#        specialized with zero closure allocs & zero indirect calls.
#    7b. User outer function name containing `eff_op_l3` must NOT be mistaken
#        for a compiler-generated L3 op closure entry.
# ============================================================================

"$PYTHON" - "$TMP_DIR/e0_l2_budget_guard.sdr" << 'PYEOF'
import sys
arms48 = "\n".join(f"        {i} -> (tag + {i}) * (tag + {i + 3})," for i in range(48))
arms16 = "\n".join(f"        {i} -> (tag + {i}) * (tag + {i + 3})," for i in range(16))
src = f"""use std.str.intToStr
effect Step {{ def step(x: Int): Int }}
effect Stop {{ def stop(): Never }}
def localStop(n: Int): Int / Stop = if (n % 2 == 0) Stop.stop() else n
def aMixed(n: Int, tag: Int, acc: Int): Int / Step = {{
    let bias = match tag {{
{arms48}
        _ -> tag,
    }};
    if (n <= 0) acc + bias
    else aMixed(n - 1, tag + 1, acc + bias + (match localStop(n) {{
        v -> v,
        effect Stop.stop() -> 7,
    }}) + Step.step(n))
}}
def zPure(n: Int, tag: Int, acc: Int): Int / Step = {{
    let bias = match tag {{
{arms16}
        _ -> tag,
    }};
    if (n <= 0) acc + bias
    else zPure(n - 1, tag + 1, acc + bias + Step.step(n))
}}
pub def runMixed(n: Int, t: Int): Int = match aMixed(n, t, 0) {{ effect Step.step(x) -> resume(x + 1) }}
pub def runPure(n: Int, t: Int): Int = match zPure(n, t, 0) {{ effect Step.step(x) -> resume(x + 7) }}
def main(): Void = printLn(intToStr(runMixed(4, 1)) + ":" + intToStr(runPure(4, 1)))
"""
open(sys.argv[1], "w", encoding="utf-8").write(src)
PYEOF

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/e0_l2_budget_guard.ll" "$TMP_DIR/e0_l2_budget_guard.sdr"
"$PYTHON" - "$TMP_DIR/e0_l2_budget_guard.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
mixed_specs = re.findall(r'^define [^\n]*@"?__sdr_fn_aMixed\$effspec\$[^"\s(]*"?\(', ir, re.M)
assert not mixed_specs, f"local-L2 mixed large fn must NOT trigger relaxed pure-L1 budget: {mixed_specs}"
pure_specs = re.findall(r'^(define [^\n]*@"?__sdr_fn_zPure\$effspec\$[^"\s(]*"?\([^\n]*\{(?:.*?)^\})', ir, re.M | re.S)
assert len(pure_specs) == 1, f"expected 1 pure L1 control zPure$effspec$, found {len(pure_specs)}"
fn = pure_specs[0]
assert "{ ptr, ptr }" not in fn.splitlines()[0], f"zPure$effspec$ kept $EffRec$: {fn.splitlines()[0]}"
assert "alloca { ptr," not in fn and "@rc_alloc" not in fn, f"zPure$effspec$ kept alloc:\n{fn}"
assert not re.findall(r'call [^\n]*%[\w.]+\(', fn), f"zPure$effspec$ kept indirect call:\n{fn}"
PYEOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e0_l2_budget_guard$EXE_EXT" "$TMP_DIR/e0_l2_budget_guard.sdr"
assert_eq "e0_l2_budget_guard" "342:348" "$("$TMP_DIR/e0_l2_budget_guard$EXE_EXT")"

cat > "$TMP_DIR/e0_ns_marker.sdr" << 'EOF'
use std.str.intToStr
effect Step { def step(x: Int): Int }
def recApply(n: Int, acc: Int): Int / Step =
    if (n <= 0) acc
    else recApply(n - 1, acc + Step.step(n))
pub def run_eff_op_l3_probe(n: Int, bias: Int): Int =
    match recApply(n, 0) { effect Step.step(x) -> resume(x + bias) }
def main(): Void = printLn(intToStr(run_eff_op_l3_probe(4, 3)))
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/e0_ns_marker.ll" "$TMP_DIR/e0_ns_marker.sdr"
"$PYTHON" - "$TMP_DIR/e0_ns_marker.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
specs = re.findall(r'^(define [^\n]*@"?__sdr_fn_recApply\$effspec\$[^"\s(]*"?\([^\n]*\{(?:.*?)^\})', ir, re.M | re.S)
assert len(specs) == 1, f"outer fn name containing eff_op_l3 must still specialize recApply, got {len(specs)}"
fn = specs[0]
assert "{ ptr, ptr }" not in fn.splitlines()[0], f"recApply$effspec$ kept $EffRec$: {fn.splitlines()[0]}"
assert "alloca { ptr," not in fn and "@rc_alloc" not in fn, f"recApply$effspec$ kept alloc:\n{fn}"
assert not re.findall(r'call [^\n]*%[\w.]+\(', fn), f"recApply$effspec$ kept indirect call:\n{fn}"
PYEOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e0_ns_marker$EXE_EXT" "$TMP_DIR/e0_ns_marker.sdr"
assert_eq "e0_ns_marker" "22" "$("$TMP_DIR/e0_ns_marker$EXE_EXT")"

# ============================================================================
# 8. Round 2 Circuit-Breaker Architecture Regressions:
#    8a. Captured closure containing a local L2 handler inside a large walker
#        must fail closed on the relaxed pure-L1 budget (0 mixed specs, while
#        pure L1 control `zPure` stays specialized).
#    8b. Legal module path `review.inner.closure.eff_op_l31` must NOT be
#        misclassified as a compiler-generated L3 op closure (structured
#        `kEffOpKinds` metadata), and must match under SIDRA_JOBS=1 and 4.
# ============================================================================

"$PYTHON" - "$TMP_DIR/e0_r2_lifted.sdr" << 'PYEOF'
import sys
arms48 = "\n".join(f"        {i} -> (tag + {i}) * (tag + {i + 3})," for i in range(48))
arms16 = "\n".join(f"        {i} -> (tag + {i}) * (tag + {i + 3})," for i in range(16))
src = f"""use std.str.intToStr
effect Step {{ def step(x: Int): Int }}
effect Stop {{ def stop(): Never }}
def localStop(n: Int): Int / Stop = if (n % 2 == 0) Stop.stop() else n
def aMixed000(n: Int, tag: Int, acc: Int): (Int -> Int) / Step = {{
    let bias = match tag {{
{arms48}
        _ -> tag + 1,
    }};
    if (n <= 0) (x: Int) -> acc + bias + (match localStop(x) {{
        v -> v,
        effect Stop.stop() -> 7,
    }})
    else aMixed000(n - 1, tag + 1, acc + bias + Step.step(n))
}}
def zPure(n: Int, tag: Int, acc: Int): Int / Step = {{
    let bias = match tag {{
{arms16}
        _ -> tag + 1,
    }};
    if (n <= 0) acc + bias
    else zPure(n - 1, tag + 1, acc + bias + Step.step(n))
}}
pub def wrapMixed(n: Int, t: Int): Int = {{
    let finish = match aMixed000(n, t, 0) {{ effect Step.step(x) -> resume(x + 1) }};
    finish(n)
}}
pub def zPureRun(n: Int, t: Int): Int = match zPure(n, t, 0) {{ effect Step.step(x) -> resume(x + 7) }}
def main(): Void = printLn(intToStr(wrapMixed(4, 1)) + ":" + intToStr(zPureRun(4, 1)))
"""
open(sys.argv[1], "w", encoding="utf-8").write(src)
PYEOF

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/e0_r2_lifted.ll" "$TMP_DIR/e0_r2_lifted.sdr"
"$PYTHON" - "$TMP_DIR/e0_r2_lifted.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
mixed_specs = re.findall(r'^define [^\n]*@"?__sdr_fn_aMixed000\$effspec\$[^"\s(]*"?\(', ir, re.M)
assert not mixed_specs, f"captured-closure local-L2 fn must NOT trigger relaxed pure-L1 budget: {mixed_specs}"
pure_specs = re.findall(r'^(define [^\n]*@"?__sdr_fn_zPure\$effspec\$[^"\s(]*"?\([^\n]*\{(?:.*?)^\})', ir, re.M | re.S)
assert len(pure_specs) == 1, f"expected 1 pure L1 control zPure$effspec$, found {len(pure_specs)}"
fn = pure_specs[0]
assert "{ ptr, ptr }" not in fn.splitlines()[0], f"zPure$effspec$ kept $EffRec$: {fn.splitlines()[0]}"
assert "alloca { ptr," not in fn and "@rc_alloc" not in fn, f"zPure$effspec$ kept alloc:\n{fn}"
assert not re.findall(r'call [^\n]*%[\w.]+\(', fn), f"zPure$effspec$ kept indirect call:\n{fn}"
PYEOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e0_r2_lifted$EXE_EXT" "$TMP_DIR/e0_r2_lifted.sdr"
assert_eq "e0_r2_lifted" "331:348" "$("$TMP_DIR/e0_r2_lifted$EXE_EXT")"

mkdir -p "$TMP_DIR/r2mod/review/inner/closure"
cat > "$TMP_DIR/r2mod/review/inner/closure/eff_op_l31.sdr" << 'EOF'
effect Step { def step(x: Int): Int }

def recApply(n: Int, acc: Int): Int / Step =
    if (n <= 0) acc
    else recApply(n - 1, acc + Step.step(n))

pub def runProbe(n: Int, bias: Int): Int =
    match recApply(n, 0) { effect Step.step(x) -> resume(x + bias) }
EOF

cat > "$TMP_DIR/r2mod/main.sdr" << 'EOF'
use std.str.intToStr
use review.inner.closure.eff_op_l31.runProbe

def main(): Void = printLn(intToStr(runProbe(4, 3)))
EOF

SIDRA_JOBS=1 "$ABS_SIDRA_BIN" build --no-project --no-cache --src-root "$TMP_DIR/r2mod" -O2 -e -o "$TMP_DIR/r2mod_j1.ll" "$TMP_DIR/r2mod/main.sdr"
SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --no-project --no-cache --src-root "$TMP_DIR/r2mod" -O2 -e -o "$TMP_DIR/r2mod_j4.ll" "$TMP_DIR/r2mod/main.sdr"
diff -u "$TMP_DIR/r2mod_j1.ll" "$TMP_DIR/r2mod_j4.ll"
"$PYTHON" - "$TMP_DIR/r2mod_j1.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
specs = re.findall(r'^(define [^\n]*@"?__sdr_fn_review\.inner\.closure\.eff_op_l31\.recApply\$effspec\$[^"\s(]*"?\([^\n]*\{(?:.*?)^\})', ir, re.M | re.S)
assert len(specs) == 1, f"legal module path with eff_op_l31 must still specialize recApply, got {len(specs)}"
fn = specs[0]
assert "{ ptr, ptr }" not in fn.splitlines()[0], f"module-marker recApply$effspec$ kept $EffRec$: {fn.splitlines()[0]}"
assert "alloca { ptr," not in fn and "@rc_alloc" not in fn, f"module-marker recApply$effspec$ kept alloc:\n{fn}"
assert not re.findall(r'call [^\n]*%[\w.]+\(', fn), f"module-marker recApply$effspec$ kept indirect call:\n{fn}"
PYEOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --src-root "$TMP_DIR/r2mod" --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/r2mod_bin$EXE_EXT" "$TMP_DIR/r2mod/main.sdr"
assert_eq "e0_r2_module_marker" "22" "$("$TMP_DIR/r2mod_bin$EXE_EXT")"

# ============================================================================
# 9. PR #397 Round 1 Fix Regressions:
#    9a. Direct `eff_bind` adapter (inner L1 op calling outer L1 evidence)
#        preserves `recStep$effspec$` with zero indirect calls; CPS adapter
#        (inner L1 op calling outer L3/CPS effect) stays on generic/CPS path.
#    9b. Relaxed pure-L1 budget positive proof rejects:
#        - unresolved `TmApplyCls` callback (`indirect.sdr`),
#        - `TmApplyDir` to a callee containing local L2 (`direct.sdr`),
#        - chosen `CoEffRecSpec` op closure containing local L2 (`chosen.sdr`),
#        while still specializing a genuine >400-node pure L1 walker and `zPure`.
#    9c. Ordinary module path (no `.inner.closure.`) with >=64 top-level defs
#        exercises parallel worker `pldEffOpKinds` merge (`SIDRA_JOBS=1` vs `4`).
# ============================================================================

cat > "$TMP_DIR/e0_r1_adapter.sdr" << 'EOF'
use std.str.intToStr

effect Step { def step(n: Int): Int }
effect Boost { def boost(n: Int): Int }

def recStep(n: Int, acc: Int): Int / Step =
    if (n <= 0) acc else recStep(n - 1, acc + Step.step(n))

pub def runStep(n: Int, bias: Int): Int / Boost =
    match recStep(n, 0) { effect Step.step(x) -> resume(Boost.boost(x) + bias) }

pub def runBoth(n: Int, bias: Int): Int =
    match runStep(n, bias) { effect Boost.boost(x) -> resume(x * 2) }

def main(): Void = printLn(intToStr(runBoth(4, 3)))
EOF

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/e0_r1_adapter.ll" "$TMP_DIR/e0_r1_adapter.sdr"
"$PYTHON" - "$TMP_DIR/e0_r1_adapter.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
specs = re.findall(r'^(define [^\n]*@"?__sdr_fn_recStep\$effspec\$[^"\s(]*"?\([^\n]*\{(?:.*?)^\})', ir, re.M | re.S)
assert specs, "expected recStep$effspec$ for direct L1-over-L1 eff_bind adapter"
fully_scalar = [fn for fn in specs if "{ ptr, ptr }" not in fn.splitlines()[0] and not re.findall(r'call [^\n]*%[\w.]+\(', fn)]
assert fully_scalar, f"expected at least one fully scalarized direct recStep$effspec$, got:\n" + "\n".join(s.splitlines()[0] for s in specs)
PYEOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e0_r1_adapter$EXE_EXT" "$TMP_DIR/e0_r1_adapter.sdr"
assert_eq "e0_r1_adapter" "32" "$("$TMP_DIR/e0_r1_adapter$EXE_EXT")"

cat > "$TMP_DIR/e0_r1_cps_adapter.sdr" << 'EOF'
use std.str.intToStr

effect Step { def step(n: Int): Int }
effect Fork { def fork(n: Int): Int }

def recStep(n: Int, acc: Int): Int / Step =
    if (n <= 0) acc else recStep(n - 1, acc + Step.step(n))

pub def runStepCps(n: Int): Int / Fork =
    match recStep(n, 0) { effect Step.step(x) -> resume(Fork.fork(x)) }

pub def runFork(n: Int): Int =
    match runStepCps(n) { effect Fork.fork(x), k -> resumeWith(k, x) + 1 }

def main(): Void = printLn(intToStr(runFork(2)))
EOF

# (`multi k` CPS removed in Wave C1a; one-shot non-tail `resumeWith` compiles and executes cleanly)
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e0_r1_cps_adapter$EXE_EXT" "$TMP_DIR/e0_r1_cps_adapter.sdr"
assert_eq "e0_r1_cps_adapter" "5" "$("$TMP_DIR/e0_r1_cps_adapter$EXE_EXT")"

"$PYTHON" - "$TMP_DIR" << 'PYEOF'
import os, sys
tmp = sys.argv[1]
arms48 = "\n".join(f"        {i} -> (tag + {i}) * (tag + {i + 3})," for i in range(48))
arms16 = "\n".join(f"        {i} -> (tag + {i}) * (tag + {i + 3})," for i in range(16))

header = """use std.str.intToStr

effect Step { def step(x: Int): Int }
effect Stop { def stop(): Never }

def localStop(n: Int): Int / Stop = if (n % 2 == 0) Stop.stop() else n

pub def finishL2(n: Int): Int = match localStop(n) {
    v -> v,
    effect Stop.stop() -> 7,
}
"""

zpure = f"""
def zPure(n: Int, tag: Int, acc: Int): Int / Step = {{
    let bias = match tag {{
{arms16}
        _ -> tag + 1,
    }};
    if (n <= 0) acc + bias
    else zPure(n - 1, tag + 1, acc + bias + Step.step(n))
}}
pub def runPure(n: Int, t: Int): Int =
    match zPure(n, t, 0) {{ effect Step.step(x) -> resume(x + 7) }}
"""

# 9b-1: indirect.sdr (unresolved TmApplyCls callback)
open(os.path.join(tmp, "e0_r1_indirect.sdr"), "w", encoding="utf-8").write(header + f"""
def aMixed(n: Int, tag: Int, acc: Int, f: Int -> Int): Int / Step = {{
    let bias = match tag {{
{arms48}
        _ -> tag + 1,
    }};
    if (n <= 0) acc + bias
    else aMixed(n - 1, tag + 1, acc + bias + f(n) + Step.step(n), f)
}}
""" + zpure + """
pub def runMixed(n: Int, t: Int, f: Int -> Int): Int =
    match aMixed(n, t, 0, f) { effect Step.step(x) -> resume(x + 1) }
def main(): Void =
    printLn(intToStr(runMixed(4, 1, finishL2)) + ":" + intToStr(runPure(4, 1)))
""")

# 9b-2: direct.sdr (TmApplyDir to callee containing local L2)
open(os.path.join(tmp, "e0_r1_direct.sdr"), "w", encoding="utf-8").write(header + f"""
def aMixed(n: Int, tag: Int, acc: Int): Int / Step = {{
    let bias = match tag {{
{arms48}
        _ -> tag + 1,
    }};
    if (n <= 0) acc + bias
    else aMixed(n - 1, tag + 1, acc + bias + finishL2(n) + Step.step(n))
}}
""" + zpure + """
pub def runMixed(n: Int, t: Int): Int =
    match aMixed(n, t, 0) { effect Step.step(x) -> resume(x + 1) }
def main(): Void =
    printLn(intToStr(runMixed(4, 1)) + ":" + intToStr(runPure(4, 1)))
""")

# 9b-3: chosen.sdr (chosen CoEffRecSpec op closure containing local L2)
open(os.path.join(tmp, "e0_r1_chosen.sdr"), "w", encoding="utf-8").write(header + f"""
def aMixed(n: Int, tag: Int, acc: Int): Int / Step = {{
    let bias = match tag {{
{arms48}
        _ -> tag + 1,
    }};
    if (n <= 0) acc + bias
    else aMixed(n - 1, tag + 1, acc + bias + Step.step(n))
}}
""" + zpure + """
pub def runMixed(n: Int, t: Int): Int =
    match aMixed(n, t, 0) {
        effect Step.step(x) -> resume(x + t + (match localStop(x) {
            v -> v,
            effect Stop.stop() -> 7,
        })),
    }
def main(): Void =
    printLn(intToStr(runMixed(4, 1)) + ":" + intToStr(runPure(4, 1)))
""")

# 9b-4: positive control (genuine >400-node pure L1 walker MUST still specialize)
open(os.path.join(tmp, "e0_r1_big_pure.sdr"), "w", encoding="utf-8").write(f"""use std.str.intToStr
effect Step {{ def step(x: Int): Int }}
def bigPure(n: Int, tag: Int, acc: Int): Int / Step = {{
    let bias = match tag {{
{arms48}
        _ -> tag + 1,
    }};
    if (n <= 0) acc + bias
    else bigPure(n - 1, tag + 1, acc + bias + Step.step(n))
}}
pub def runBigPure(n: Int, t: Int): Int =
    match bigPure(n, t, 0) {{ effect Step.step(x) -> resume(x + 7) }}
def main(): Void = printLn(intToStr(runBigPure(4, 1)))
""")
PYEOF

for probe in indirect direct chosen; do
    "$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/e0_r1_${probe}.ll" "$TMP_DIR/e0_r1_${probe}.sdr"
    "$PYTHON" - "$TMP_DIR/e0_r1_${probe}.ll" "$probe" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
probe = sys.argv[2]
mixed_specs = re.findall(r'^define [^\n]*@"?__sdr_fn_aMixed\$effspec\$[^"\s(]*"?\(', ir, re.M)
assert not mixed_specs, f"{probe}: aMixed must NOT trigger relaxed pure-L1 budget: {mixed_specs}"
pure_specs = re.findall(r'^(define [^\n]*@"?__sdr_fn_zPure\$effspec\$[^"\s(]*"?\([^\n]*\{(?:.*?)^\})', ir, re.M | re.S)
assert len(pure_specs) == 1, f"{probe}: expected 1 zPure$effspec$, found {len(pure_specs)}"
fn = pure_specs[0]
assert "{ ptr, ptr }" not in fn.splitlines()[0], f"{probe}: zPure$effspec$ kept $EffRec$: {fn.splitlines()[0]}"
assert "alloca { ptr," not in fn and "@rc_alloc" not in fn, f"{probe}: zPure$effspec$ kept alloc:\n{fn}"
assert not re.findall(r'call [^\n]*%[\w.]+\(', fn), f"{probe}: zPure$effspec$ kept indirect call:\n{fn}"
PYEOF
    "$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e0_r1_${probe}$EXE_EXT" "$TMP_DIR/e0_r1_${probe}.sdr"
    assert_eq "e0_r1_${probe}" "342:348" "$("$TMP_DIR/e0_r1_${probe}$EXE_EXT")"
done

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/e0_r1_big_pure.ll" "$TMP_DIR/e0_r1_big_pure.sdr"
"$PYTHON" - "$TMP_DIR/e0_r1_big_pure.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
specs = re.findall(r'^(define [^\n]*@"?__sdr_fn_bigPure\$effspec\$[^"\s(]*"?\([^\n]*\{(?:.*?)^\})', ir, re.M | re.S)
assert len(specs) == 1, f"expected 1 bigPure$effspec$ for genuine >400-node pure L1 walker, got {len(specs)}"
fn = specs[0]
assert "{ ptr, ptr }" not in fn.splitlines()[0], f"bigPure$effspec$ kept $EffRec$: {fn.splitlines()[0]}"
assert "alloca { ptr," not in fn and "@rc_alloc" not in fn, f"bigPure$effspec$ kept alloc:\n{fn}"
assert not re.findall(r'call [^\n]*%[\w.]+\(', fn), f"bigPure$effspec$ kept indirect call:\n{fn}"
PYEOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e0_r1_big_pure$EXE_EXT" "$TMP_DIR/e0_r1_big_pure.sdr"
assert_eq "e0_r1_big_pure" "348" "$("$TMP_DIR/e0_r1_big_pure$EXE_EXT")"

# 9c. Real parallel worker lowering (>=64 top-level defs, ordinary module name)
mkdir -p "$TMP_DIR/parmerge"
"$PYTHON" - "$TMP_DIR/parmerge/worker_ops.sdr" << 'PYEOF'
import sys
pads = "\n".join(f"pub def pad{i:02d}(x: Int): Int = x + {i}" for i in range(66))
src = f"""effect Step {{ def step(x: Int): Int }}
effect Fork {{ def fork(x: Int): Int }}

def recApply(n: Int, acc: Int): Int / Step =
    if (n <= 0) acc
    else recApply(n - 1, acc + Step.step(n))

def recFork(n: Int, acc: Int): Int / Fork =
    if (n <= 0) acc
    else recFork(n - 1, acc + Fork.fork(n))

pub def runL1(n: Int, bias: Int): Int =
    match recApply(n, 0) {{ effect Step.step(x) -> resume(x + bias) }}

pub def runL3(n: Int): Int =
    match recFork(n, 0) {{ effect Fork.fork(x), k -> resumeWith(k, x) + 1 }}

{pads}
"""
open(sys.argv[1], "w", encoding="utf-8").write(src)
PYEOF

cat > "$TMP_DIR/parmerge/main.sdr" << 'EOF'
use std.str.intToStr
use worker_ops.{runL1, runL3, pad65}

def main(): Void = printLn(intToStr(runL1(4, 3)) + ":" + intToStr(runL3(2)) + ":" + intToStr(pad65(1)))
EOF

SIDRA_JOBS=1 "$ABS_SIDRA_BIN" build --no-project --no-cache --src-root "$TMP_DIR/parmerge" -O2 -e -o "$TMP_DIR/parmerge_j1.ll" "$TMP_DIR/parmerge/main.sdr"
SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --no-project --no-cache --src-root "$TMP_DIR/parmerge" -O2 -e -o "$TMP_DIR/parmerge_j4.ll" "$TMP_DIR/parmerge/main.sdr"
diff -u "$TMP_DIR/parmerge_j1.ll" "$TMP_DIR/parmerge_j4.ll"
"$PYTHON" - "$TMP_DIR/parmerge_j1.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
l1_specs = re.findall(r'^(define [^\n]*@"?__sdr_fn_worker_ops\.recApply\$effspec\$[^"\s(]*"?\([^\n]*\{(?:.*?)^\})', ir, re.M | re.S)
assert len(l1_specs) == 1, f"parmerge: expected 1 worker_ops.recApply$effspec$, got {len(l1_specs)}"
fn = l1_specs[0]
assert "{ ptr, ptr }" not in fn.splitlines()[0], f"parmerge: recApply$effspec$ kept $EffRec$: {fn.splitlines()[0]}"
assert "alloca { ptr," not in fn and "@rc_alloc" not in fn, f"parmerge: recApply$effspec$ kept alloc:\n{fn}"
assert not re.findall(r'call [^\n]*%[\w.]+\(', fn), f"parmerge: recApply$effspec$ kept indirect call:\n{fn}"
l3_specs = re.findall(r'^define [^\n]*@"?__sdr_fn_worker_ops\.recFork\$effspec\$[^"\s(]*"?\(', ir, re.M)
assert not l3_specs, f"parmerge: L3 recFork must NOT be specialized as direct L1: {l3_specs}"
PYEOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --src-root "$TMP_DIR/parmerge" --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/parmerge_bin$EXE_EXT" "$TMP_DIR/parmerge/main.sdr"
assert_eq "e0_r1_parmerge" "22:5:66" "$("$TMP_DIR/parmerge_bin$EXE_EXT")"

# 9d. Round 2 regression: opaque C FFI extern calling back into an exported
#     Sidra L2 function must NOT be treated as a proven pure-L1 leaf.
mkdir -p "$TMP_DIR/opaque_helper"
cat > "$TMP_DIR/opaque_helper/sidra.toml" << 'EOF'
name = "opaque_helper"
version = "0.1.0"
entry = "main.sdr"
[target.native]
c_sources = ["shim.c"]
EOF
cat > "$TMP_DIR/opaque_helper/shim.c" << 'EOF'
#include <stdint.h>

extern int64_t r2_finish_l2(int64_t n);

int64_t r2_opaque(int64_t n) {
    return r2_finish_l2(n);
}
EOF
"$PYTHON" - "$TMP_DIR/opaque_helper/main.sdr" << 'PYEOF'
import sys
arms48 = "\n".join(f"        {i} -> (tag + {i}) * (tag + {i + 3})," for i in range(48))
arms16 = "\n".join(f"        {i} -> (tag + {i}) * (tag + {i + 3})," for i in range(16))
src = f"""use std.str.intToStr

effect Step {{ def step(x: Int): Int }}
effect Stop {{ def stop(): Never }}

def localStop(n: Int): Int / Stop = if (n % 2 == 0) Stop.stop() else n

pub extern "r2_finish_l2" def finishL2(n: Int): Int = match localStop(n) {{
    v -> v,
    effect Stop.stop() -> 7,
}}

extern "r2_opaque" def opaqueHelper(n: Int): Int

def aMixed(n: Int, tag: Int, acc: Int): Int / Step = {{
    let bias = match tag {{
{arms48}
        _ -> tag + 1,
    }};
    if (n <= 0) acc + bias
    else aMixed(n - 1, tag + 1, acc + bias + opaqueHelper(n) + Step.step(n))
}}

def zPure(n: Int, tag: Int, acc: Int): Int / Step = {{
    let bias = match tag {{
{arms16}
        _ -> tag + 1,
    }};
    if (n <= 0) acc + bias
    else zPure(n - 1, tag + 1, acc + bias + Step.step(n))
}}

pub def runPure(n: Int, t: Int): Int =
    match zPure(n, t, 0) {{ effect Step.step(x) -> resume(x + 7) }}
pub def runMixed(n: Int, t: Int): Int =
    match aMixed(n, t, 0) {{ effect Step.step(x) -> resume(x + 1) }}
def main(): Void =
    printLn(intToStr(runMixed(4, 1)) + ":" + intToStr(runPure(4, 1)))
"""
open(sys.argv[1], "w", encoding="utf-8").write(src)
PYEOF

(cd "$TMP_DIR/opaque_helper" && "$ABS_SIDRA_BIN" build --no-cache -O2 -e -o "$TMP_DIR/e0_r2_opaque.ll")
"$PYTHON" - "$TMP_DIR/e0_r2_opaque.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
mixed_specs = re.findall(r'^define [^\n]*@"?__sdr_fn_aMixed\$effspec\$[^"\s(]*"?\(', ir, re.M)
assert not mixed_specs, f"opaque C FFI callee must NOT trigger relaxed pure-L1 budget: {mixed_specs}"
pure_specs = re.findall(r'^(define [^\n]*@"?__sdr_fn_zPure\$effspec\$[^"\s(]*"?\([^\n]*\{(?:.*?)^\})', ir, re.M | re.S)
assert len(pure_specs) == 1, f"opaque: expected 1 zPure$effspec$, found {len(pure_specs)}"
fn = pure_specs[0]
assert "{ ptr, ptr }" not in fn.splitlines()[0], f"opaque: zPure$effspec$ kept $EffRec$: {fn.splitlines()[0]}"
assert "alloca { ptr," not in fn and "@rc_alloc" not in fn, f"opaque: zPure$effspec$ kept alloc:\n{fn}"
assert not re.findall(r'call [^\n]*%[\w.]+\(', fn), f"opaque: zPure$effspec$ kept indirect call:\n{fn}"
PYEOF
(cd "$TMP_DIR/opaque_helper" && "$ABS_SIDRA_BIN" build --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e0_r2_opaque$EXE_EXT")
assert_eq "e0_r2_opaque_ffi" "342:348" "$("$TMP_DIR/e0_r2_opaque$EXE_EXT")"

# ============================================================================
# 10. L1 Context-Effect Codegen Regressions:
#    10a. Polymorphic Reader handler (`withMod`/`withFn`/`withCtx`) instantiated
#         at multiple return types deduplicates to 1 `$effspec$` per callee via
#         structural op canonicalization (`coEffOpCanonKey`), with 0 indirect
#         calls, 0 closure allocs, and identical `SIDRA_JOBS=1` vs `4` IR.
#    10b. Wide-record (>32 fields) field projection inside an L1-effectful fn
#         specializes cleanly without `PatWild` inflation.
#    10c. Large (>400-node) pure-L1 fn using nested pure-L1 handler combinator
#         with sub-effect coercion (`EmitFn` -> `{EmitMod, EmitFn}`) and
#         `withForeignPtr` specializes cleanly, while `withForeignPtr` with an
#         unknown callback potentially invoking L2 stays rejected.
# ============================================================================

"$PYTHON" - "$TMP_DIR/e0_ctx_reader.sdr" << 'PYEOF'
import sys
wide_fields = "\n".join(f"    w{i}: Int," for i in range(40))
wide_init = ", ".join(f"w{i}: base + {i}" for i in range(40))
arms44 = "\n".join(f"        {i} -> (tag + {i}) * (tag + {i + 2})," for i in range(44))
src = f"""use std.str.intToStr
use std.bytes.{{Bytes, bytesNew, bytesPushStr, bytesLen}}

data WideCtx {{
{wide_fields}
    wBuf: Bytes,
}}

data FnCtx {{
    fScale: Int,
}}

effect EmitMod {{ def modCtx(): WideCtx }}
effect EmitFn {{ def fnCtx(): FnCtx }}

def withMod(m: WideCtx, body: () -> a / {{EmitMod | e}}): a / e =
    match body() {{ effect EmitMod.modCtx() -> resume(m) }}

def withFn(f: FnCtx, body: () -> a / {{EmitFn | e}}): a / e =
    match body() {{ effect EmitFn.fnCtx() -> resume(f) }}

def withCtx(m: WideCtx, f: FnCtx, body: () -> a / {{EmitMod, EmitFn | e}}): a / e =
    withMod(m, () -> withFn(f, body))

def readWideSum(n: Int, acc: Int): Int / {{EmitMod, EmitFn}} =
    if (n <= 0) acc
    else {{
        let m = EmitMod.modCtx();
        let f = EmitFn.fnCtx();
        let s = m.w0 + m.w17 + m.w39 + f.fScale;
        readWideSum(n - 1, acc + s)
    }}

def emitFnOnlyHelper(n: Int): Int / EmitFn =
    if (n <= 0) 0 else EmitFn.fnCtx().fScale + emitFnOnlyHelper(n - 1)

def largePureL1Ctx(n: Int, tag: Int, acc: Int): Int / {{EmitMod, EmitFn}} = {{
    let bias = match tag {{
{arms44}
        _ -> tag + 1,
    }};
    if (n <= 0) {{
        let m = EmitMod.modCtx();
        bytesPushStr(m.wBuf, "ok");
        acc + bias + bytesLen(m.wBuf)
    }} else {{
        let m = EmitMod.modCtx();
        let f = EmitFn.fnCtx();
        // Nested pure-L1 handler combinator with sub-effect coercion (EmitFn -> {{EmitMod, EmitFn}})
        let sub = withCtx(m, f, () -> emitFnOnlyHelper(2));
        largePureL1Ctx(n - 1, tag + 1, acc + bias + sub + m.w20)
    }}
}}

pub def runInt(base: Int, scale: Int): Int = {{
    let m = WideCtx {{ {wide_init}, wBuf: bytesNew() }};
    let f = FnCtx {{ fScale: scale }};
    withCtx(m, f, () -> readWideSum(3, 0) + largePureL1Ctx(3, 1, 0))
}}

pub def runStr(base: Int, scale: Int): String = {{
    let m = WideCtx {{ {wide_init}, wBuf: bytesNew() }};
    let f = FnCtx {{ fScale: scale }};
    withCtx(m, f, () -> intToStr(readWideSum(2, 0)))
}}

def main(): Void = printLn(intToStr(runInt(1, 5)) + ":" + runStr(2, 3))
"""
open(sys.argv[1], "w", encoding="utf-8").write(src)
PYEOF

SIDRA_JOBS=1 "$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/e0_ctx_reader_j1.ll" "$TMP_DIR/e0_ctx_reader.sdr"
SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/e0_ctx_reader_j4.ll" "$TMP_DIR/e0_ctx_reader.sdr"
diff -u "$TMP_DIR/e0_ctx_reader_j1.ll" "$TMP_DIR/e0_ctx_reader_j4.ll"
"$PYTHON" - "$TMP_DIR/e0_ctx_reader_j1.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
read_specs = re.findall(r'^(define [^\n]*@"?__sdr_fn_readWideSum\$effspec\$[^"\s(]*"?\([^\n]*\{(?:.*?)^\})', ir, re.M | re.S)
assert len(read_specs) == 1, f"polymorphic withCtx should canonicalize readWideSum to 1 $effspec$, got {len(read_specs)}"
fn = read_specs[0]
assert "{ ptr, ptr }" not in fn.splitlines()[0], f"readWideSum$effspec$ kept $EffRec$: {fn.splitlines()[0]}"
assert "@rc_alloc" not in fn, f"readWideSum$effspec$ kept @rc_alloc:\n{fn}"
assert not re.findall(r'call [^\n]*%[\w.]+\(', fn), f"readWideSum$effspec$ kept indirect call:\n{fn}"

large_specs = re.findall(r'^(define [^\n]*@"?__sdr_fn_largePureL1Ctx\$effspec\$[^"\s(]*"?\([^\n]*\{(?:.*?)^\})', ir, re.M | re.S)
assert len(large_specs) == 1, f"expected 1 largePureL1Ctx$effspec$, got {len(large_specs)}"
lfn = large_specs[0]
assert "{ ptr, ptr }" not in lfn.splitlines()[0], f"largePureL1Ctx$effspec$ kept $EffRec$: {lfn.splitlines()[0]}"
assert not re.findall(r'call [^\n]*%[\w.]+\(', lfn), f"largePureL1Ctx$effspec$ kept indirect call:\n{lfn}"
PYEOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e0_ctx_reader$EXE_EXT" "$TMP_DIR/e0_ctx_reader.sdr"
assert_eq "e0_ctx_reader_o2" "447:130" "$("$TMP_DIR/e0_ctx_reader$EXE_EXT")"

# 10c negative soundness guard: `withForeignPtr` with unknown callback `cb` must NOT pass pure-L1
"$PYTHON" - "$TMP_DIR/e0_withfp_guard.sdr" << 'PYEOF'
import sys
arms48 = "\n".join(f"        {i} -> (tag + {i}) * (tag + {i + 3})," for i in range(48))
arms16 = "\n".join(f"        {i} -> (tag + {i}) * (tag + {i + 3})," for i in range(16))
src = f"""use std.str.intToStr
use sys.ffi.{{foreignAlloc, withForeign}}

effect Step {{ def step(x: Int): Int }}
effect Stop {{ def stop(): Never }}

def localStop(n: Int): Int / Stop = if (n % 2 == 0) Stop.stop() else n

def callFpCb(fp: ForeignPtr, cb: (local Ptr) ->[local] Int): Int = withForeign(fp, cb)

def aMixedFp(n: Int, tag: Int, acc: Int, fp: ForeignPtr, cb: (local Ptr) ->[local] Int): Int / Step = {{
    let bias = match tag {{
{arms48}
        _ -> tag + 1,
    }};
    if (n <= 0) acc + bias
    else aMixedFp(n - 1, tag + 1, acc + bias + callFpCb(fp, cb) + Step.step(n), fp, cb)
}}

def zPure(n: Int, tag: Int, acc: Int): Int / Step = {{
    let bias = match tag {{
{arms16}
        _ -> tag + 1,
    }};
    if (n <= 0) acc + bias
    else zPure(n - 1, tag + 1, acc + bias + Step.step(n))
}}

pub def runMixed(n: Int, t: Int): Int = {{
    let fp = foreignAlloc(8);
    let cb = (_p: local Ptr) -> match localStop(n) {{
        v -> v,
        effect Stop.stop() -> 7,
    }};
    match aMixedFp(n, t, 0, fp, cb) {{ effect Step.step(x) -> resume(x + 1) }}
}}

pub def runPure(n: Int, t: Int): Int =
    match zPure(n, t, 0) {{ effect Step.step(x) -> resume(x + 7) }}

def main(): Void = printLn(intToStr(runMixed(4, 1)) + ":" + intToStr(runPure(4, 1)))
"""
open(sys.argv[1], "w", encoding="utf-8").write(src)
PYEOF

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/e0_withfp_guard.ll" "$TMP_DIR/e0_withfp_guard.sdr"
"$PYTHON" - "$TMP_DIR/e0_withfp_guard.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
mixed_specs = re.findall(r'^define [^\n]*@"?__sdr_fn_aMixedFp\$effspec\$[^"\s(]*"?\(', ir, re.M)
assert not mixed_specs, f"withForeignPtr with unknown callback must NOT trigger relaxed pure-L1 budget: {mixed_specs}"
pure_specs = re.findall(r'^(define [^\n]*@"?__sdr_fn_zPure\$effspec\$[^"\s(]*"?\([^\n]*\{(?:.*?)^\})', ir, re.M | re.S)
assert len(pure_specs) == 1, f"withfp_guard: expected 1 zPure$effspec$, found {len(pure_specs)}"
PYEOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e0_withfp_guard$EXE_EXT" "$TMP_DIR/e0_withfp_guard.sdr"
assert_eq "e0_withfp_guard" "352:348" "$("$TMP_DIR/e0_withfp_guard$EXE_EXT")"

# 10d. P1-1 regression: deferred closure visited-key must distinguish capture
#      environments across A/B call order, `invoke` forwarding, and `withForeign`.
"$PYTHON" - "$TMP_DIR/e0_defcls_env_dir" "$ABS_SIDRA_BIN" "$ABS_RUNTIME" "$EXE_EXT" << 'PYEOF'
import os, re, subprocess, sys
from pathlib import Path

out_dir, sidra_bin, runtime_lib, exe_ext = Path(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4]
out_dir.mkdir(parents=True, exist_ok=True)
arms = "\n".join(f"        {i} -> (tag + {i}) * (tag + {i + 3})," for i in range(48))

def run_case(tag, extra_defs, wrapper_body, a_call, b_call, exp_specs, exp_vals):
    tmpl = f"""use std.str.intToStr
use sys.ffi.{{foreignAlloc, withForeign}}
effect Step {{ def step(x: Int): Int }}
effect Stop {{ def stop(): Never }}
def localStop(n: Int): Int / Stop = if (n < 0) localStop(n + 1) else if (n % 2 == 0) Stop.stop() else n
pub def finishL2(n: Int): Int = match localStop(n) {{
    v -> v,
    effect Stop.stop() -> 7,
}}
{extra_defs}
def wrapper(n: Int, cb: Int -> Int): Int / Step = {{
{wrapper_body}
}}
def aMixed(n: Int, tag: Int, acc: Int, f: Int -> Int): Int / Step = {{
    let bias = match tag {{
{arms}
        _ -> tag + 1,
    }};
    if (n <= 0) acc + bias
    else aMixed(n - 1, tag + 1, acc + bias + PAIR + Step.step(n), f)
}}
pub def runMixed(n: Int, t: Int, f: Int -> Int): Int =
    match aMixed(n, t, 0, f) {{ effect Step.step(x) -> resume(x + 1) }}
def main(): Void = printLn(intToStr(runMixed(4, 1, finishL2)))
"""
    for label, calls in [("A", a_call), ("B", b_call), ("AB", a_call + " + " + b_call), ("BA", b_call + " + " + a_call)]:
        sdr = out_dir / f"{tag}_{label}.sdr"
        ll = out_dir / f"{tag}_{label}.ll"
        exe = out_dir / f"{tag}_{label}{exe_ext}"
        sdr.write_text(tmpl.replace("PAIR", calls), encoding="utf-8")
        subprocess.run([sidra_bin, "build", "--no-project", "--no-cache", "-O2", "-e", "-o", str(ll), str(sdr)], check=True)
        n_specs = len(re.findall(r'^define [^\n]*@"?__sdr_fn_aMixed\$effspec\$[^"\s(]*"?\(', ll.read_text(encoding="utf-8"), re.M))
        assert n_specs == exp_specs[label], f"{tag}/{label}: expected {exp_specs[label]} aMixed$effspec$, got {n_specs}"
        subprocess.run([sidra_bin, "build", "--no-project", "--no-cache", "--runtime", runtime_lib, "-O2", "-o", str(exe), str(sdr)], check=True)
        got = subprocess.check_output([str(exe)], text=True).strip()
        assert got == exp_vals[label], f"{tag}/{label}: expected output {exp_vals[label]}, got {got}"
    print(f"PASS [e0_defcls_env_{tag}]")

a, b = "wrapper(n, x -> x + n)", "wrapper(n, f)"
run_case(
    "direct",
    "",
    "    let a = match n { 0 -> (n + 0) * (n + 3), _ -> 7 };\n    let g = () -> cb(Step.step(n));\n    g() + g() + a",
    a, b,
    {"A": 1, "B": 0, "AB": 0, "BA": 0},
    {"A": "400", "B": "396", "AB": "472", "BA": "472"},
)
run_case(
    "invoke_fwd",
    "def invoke(n: Int, body: () -> Int / Step): Int / Step = if (n > 0) body() + body() else body()",
    "    let a = match n { 0 -> (n + 0) * (n + 3), _ -> 7 };\n    let g = () -> cb(Step.step(n));\n    invoke(n, g) + a",
    a, b,
    {"A": 1, "B": 0, "AB": 0, "BA": 0},
    {"A": "400", "B": "396", "AB": "472", "BA": "472"},
)
run_case(
    "with_foreign",
    "",
    "    let fp = foreignAlloc(8);\n    let a = match n { 0 -> (n + 0) * (n + 3), _ -> 7 };\n    let g = () -> withForeign(fp, _p -> cb(n)) + Step.step(n);\n    g() + g() + a",
    a, b,
    {"A": 1, "B": 0, "AB": 0, "BA": 0},
    {"A": "420", "B": "416", "AB": "512", "BA": "512"},
)
PYEOF

# 10e. R2 P1 regression: mutually recursive closed helpers with L2 on one branch
#      must NOT poison `coPureL1ClosedCache` across A/B or B/A specialization queries;
#      pure control without L2 still specializes both `bigA` and `bigB`.
"$PYTHON" - "$TMP_DIR/e0_scc_l2_dir" "$ABS_SIDRA_BIN" "$ABS_RUNTIME" "$EXE_EXT" << 'PYEOF'
import re, subprocess, sys
from pathlib import Path

out_dir, sidra_bin, runtime_lib, exe_ext = Path(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4]
out_dir.mkdir(parents=True, exist_ok=True)
arms46 = "\n".join(f"        {i} -> (tag + {i}) * (tag + {i + 3})," for i in range(46))

def run_scc(tag, leaf_expr, body_expr, exp_a, exp_b, exp_out):
    src = f"""use std.str.intToStr
effect Step {{ def step(x: Int): Int }}
effect Stop {{ def stop(): Never }}
def localStop(n: Int): Int / Stop = if (n < 0) localStop(n + 1) else if (n % 2 == 0) Stop.stop() else n
pub def finishL2(n: Int): Int = match localStop(n) {{
    v -> v,
    effect Stop.stop() -> 7,
}}
def cycleA(n: Int): Int = if (n > 0) cycleB(n - 1) else {leaf_expr}
def cycleB(n: Int): Int = if (n > 0) cycleA(n - 1) else 0
def bigA(n: Int, tag: Int, acc: Int): Int / Step = {{
    let bias = match tag {{
{arms46}
        _ -> tag + 1,
    }};
    if (n <= 0) acc + bias
    else bigA(n - 1, tag + 1, acc + bias + cycleA(2) + Step.step(n))
}}
def bigB(n: Int, tag: Int, acc: Int): Int / Step = {{
    let bias = match tag {{
{arms46}
        _ -> tag + 1,
    }};
    if (n <= 0) acc + bias
    else bigB(n - 1, tag + 1, acc + bias + cycleB(3) + Step.step(n))
}}
pub def runEntry(n: Int, t: Int): Int =
    match ({body_expr}) {{ effect Step.step(x) -> resume(x + 1) }}
def main(): Void = printLn(intToStr(runEntry(4, 1)))
"""
    sdr = out_dir / f"{tag}.sdr"
    ll = out_dir / f"{tag}.ll"
    exe = out_dir / f"{tag}{exe_ext}"
    sdr.write_text(src, encoding="utf-8")
    subprocess.run([sidra_bin, "build", "--no-project", "--no-cache", "-O2", "-e", "-o", str(ll), str(sdr)], check=True)
    ir = ll.read_text(encoding="utf-8")
    na = len(re.findall(r'^define [^\n]*@"?__sdr_fn_bigA\$effspec\$[^"\s(]*"?\(', ir, re.M))
    nb = len(re.findall(r'^define [^\n]*@"?__sdr_fn_bigB\$effspec\$[^"\s(]*"?\(', ir, re.M))
    assert na == exp_a and nb == exp_b, f"scc/{tag}: expected bigA={exp_a}, bigB={exp_b}, got bigA={na}, bigB={nb}"
    subprocess.run([sidra_bin, "build", "--no-project", "--no-cache", "--runtime", runtime_lib, "-O2", "-o", str(exe), str(sdr)], check=True)
    got = subprocess.check_output([str(exe)], text=True).strip()
    assert got == exp_out, f"scc/{tag}: expected output {exp_out}, got {got}"

run_scc("l2_A",    "finishL2(n)", "bigA(n, t, 0)",                  0, 0, "352")
run_scc("l2_B",    "finishL2(n)", "bigB(n, t, 0)",                  0, 0, "352")
run_scc("l2_AB",   "finishL2(n)", "bigA(n, t, 0) + bigB(n, t, 0)",  0, 0, "704")
run_scc("l2_BA",   "finishL2(n)", "bigB(n, t, 0) + bigA(n, t, 0)",  0, 0, "704")
run_scc("pure_AB", "7",           "bigA(n, t, 0) + bigB(n, t, 0)",  1, 1, "704")
print("PASS [e0_scc_l2_closed_cache_guard]")
PYEOF

echo "PASS [wave_e0_l1_spec]: all L1 static handler specialization & evidence unpacking checks passed!"

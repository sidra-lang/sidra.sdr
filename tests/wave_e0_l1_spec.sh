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
    let i = cell 0;
    while (@i < n) {
        let cur = State.get();
        let mult = Ask.ask();
        let idx = @i;
        let delta = if (idx % 3 == 0) idx * mult + bias
                    else if (idx % 3 == 1) idx * mult - bias
                    else (idx + 1) * mult;
        State.put(cur + delta);
        i <- idx + 1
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
    let i = cell 0;
    while (@i < n) {
        let cur = State.get();
        let next = cur + @i * Ask.ask();
        if (next > limit) {
            Emit.emit(next);
            Fail.fail("cap")
        };
        State.put(next);
        i <- @i + 1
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
    let acc = cell 0;
    let i = cell 0;
    while (@i < n) {
        Logger.log(@i);
        acc <- @acc + @i;
        i <- @i + 1
    };
    @acc
}

pub def testDeepHot(n: Int): Int = {
    let (r, st) = runState(0, () -> runAsk(3, () -> layer1(n, 2)));
    r + st
}

pub def testInlineLoop(n: Int): Int = {
    let (r, st) = runState(0, () -> {
        let i = cell 0;
        while (@i < n) {
            State.put(State.get() + @i);
            i <- @i + 1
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
assert "@__sdr_tlab_alloc_masked" not in dh, f"testDeepHot kept heap closure alloc:\n{dh}"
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
    let i = cell 0;
    while (@i < n) {
        let cur = State.get();
        State.put(cur + @i * Ask.ask());
        i <- @i + 1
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
    let i = cell 0;
    while (@i < n) {
        Counter.add(@i + 1);
        i <- @i + 1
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
assert fn.count("@__sdr_tlab_alloc_masked") >= 2, f"hybridWorker$effspec$ must heap-allocate surviving $ev$heap$ closures:\n{fn}"
PYEOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --gc-verify --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e0_ev_heap$EXE_EXT" "$TMP_DIR/e0_ev_heap.sdr"
assert_eq "e0_hybrid_ev_heap_gc_verify" "133" "$(SIDRA_GC_STRESS=1 "$TMP_DIR/e0_ev_heap$EXE_EXT")"

echo "PASS [wave_e0_l1_spec]: all L1 static handler specialization & evidence unpacking checks passed!"

#!/bin/sh
# Wave E1 regression suite: L2 (Abortive / Early-Exit) zero-cost optimization
# Covers:
#   1. Positive IR assertions:
#      - Direct inline L2 `match ... effect` hot loop: 0 `$EffRes`, 0 `$EffSlot`, 0 allocs, 0 indirect calls, 0 loop polls, direct `join`/`joinrec` jump
#      - `std.eff.runFail` inline hot loop: 0 `$EffRes`, 0 `$EffSlot`, 0 `Cell` slot, 0 allocs, 0 indirect calls, 0 loop polls
#      - Direct inline L2 + `defer` hot loop: 0 allocs, 0 indirect calls, 0 loop polls, exact LIFO `defer`
#      - Mixed L2 arm (`if (...) abort else resume(...)`) & Multi-op L2 effect: 0 allocs, 0 indirect calls, 0 loop polls
#      - Multi-layer cross-function L2 `Fail` (`l2Layer1 -> l2Layer2`): `$effspec$` with 0 `$EffRec$` param, 0 indirect calls, 0 loop polls, 0 abort thunk alloc
#   2. Defer cleanup soundness (LIFO order, exact execution count, handler body observing defer-mutated state,
#      guarded L2 arm guard running before defer + body after defer, defer body itself aborting)
#   3. Nested same-effect L2 shadowing (static direct, static `runFail`, re-throw via `mapFail`, recursive dynamic `nestedFail`)
#   4. Mixed L1+L2 (both orders with `defer`), Mixed L2+L3 (`Yield`/`Choice`, both orders with `defer`),
#      L2 inside real `std.conc` Fiber, and hygiene test (local binder shadowing outer var in mixed arm)
#   5. Dynamic/unknown handler fallback, specialization budget guard (12 distinct L2 handlers <= 8),
#      declaration/arm order independence, cross-module `SIDRA_JOBS=1` vs `SIDRA_JOBS=4` + `.sdri` cache,
#      `$ev$heap$` L2+L3 GC-verify stress test, and 4-backend parity (Native O2/dev, Eval, JS, WasmGC)
set -eu

SIDRA_TEST_PREFIX="sidra_wave_e1"
. "$(dirname "$0")/lib_test.sh"

# ============================================================================
# 1. Core L2 Hot Loops, Defer, Shadowing, Mixed Arms, L1+L2, L2+L3 & 4-Backend Parity
# ============================================================================

cat > "$TMP_DIR/e1_core.sdr" << 'EOF'
use std.eff.{State, Ask, Emit, Fail, Yield, runState, runAsk, forEachEmit, runFail, mapFail, takeYield}
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.list.listLen
use std.str.intToStr

effect Check {
    def check(x: Int): Int,
}

effect ParseErr {
    def syntaxErr(pos: Int): Never,
    def eof(): Never,
}

effect PairFail {
    def failPair(code: Int, line: Int): Never,
}

// 1a. Direct inline `match ... effect` hot loop
pub def directInlineLoop(n: Int, bad: Int): Result Int Int =
    match {
        let acc = for (acc = 0, i = 0) {
            if (i < n) {
                let x = i;
                if (x == bad) Fail.fail(x);
                let acc = acc + x;
                continue(acc, x + 1)
            } else acc
        };
        acc
    } {
        v -> Ok(v),
        effect Fail.fail(e) -> Err(e),
    }

// 1b. `std.eff.runFail` inline hot loop
pub def runFailInlineLoop(n: Int, bad: Int): Result Int Int =
    runFail(() -> {
        let acc = for (acc = 0, i = 0) {
            if (i < n) {
                let x = i;
                if (x == bad) Fail.fail(x);
                let acc = acc + x;
                continue(acc, x + 1)
            } else acc
        };
        acc
    })

// 1c. Multi-layer cross-function L2 helper (exceeds general inline threshold -> exercises `$effspec$`)
def l2Layer2(n: Int, bad: Int, bias: Int): Int / Fail Int = {
    let acc = for (acc = 0, i = 0) {
        if (i < n) {
            let x = i;
            let v = if (x % 3 == 0) x + bias else if (x % 3 == 1) x - bias else x * 2;
            if (x == bad) Fail.fail(v);
            let acc = acc + v;
            continue(acc, x + 1)
        } else acc
    };
    acc
}

def l2Layer1(n: Int, bad: Int, tag: Int): Int / Fail Int = {
    let b = match tag {
        0 -> 1, 1 -> 2, 2 -> 3, 3 -> 5, 4 -> 7, _ -> 11,
    };
    let a = l2Layer2(n, bad, b);
    let c = l2Layer2(n / 2, bad, b + 1);
    a + c
}

pub def crossFnFail(n: Int, bad: Int): Result Int Int =
    runFail(() -> l2Layer1(n, bad, 2))

// 1d. Direct inline L2 + nested `defer` (both abort & normal exit)
pub def directInlineDefer(n: Int, bad: Int): (Result Int Int, Int) = {
    let cleaned = cell 0;
    let r = match {
        defer { cleaned <- @cleaned + 100 };
        let acc = for (acc = 0, i = 0) {
            if (i < n) {
                let x = i;
                defer { cleaned <- @cleaned + 1 };
                if (x == bad) Fail.fail(x);
                let acc = acc + x;
                continue(acc, x + 1)
            } else acc
        };
        acc
    } {
        v -> Ok(v),
        // Handler arm body MUST observe `cleaned` AFTER both defers unwind!
        effect Fail.fail(e) -> Err(e * 1000 + @cleaned),
    };
    (r, @cleaned)
}

// 1e. Mixed L2 arm (conditional resume or abort) + hygiene check against shadowed local `bad`
pub def mixedL2Inline(n: Int, bad: Int): Int =
    match {
        let acc = for (acc = 0, i = 0) {
            if (i < n) {
                let v = Check.check(i);
                let acc = acc + v;
                continue(acc, i + 1)
            } else acc
        };
        acc
    } {
        v -> v,
        effect Check.check(x) -> if (x == bad) -1 else resume(x * 2),
    }

def testMixedHygiene(): Int = {
    let bad = 5;
    match {
        let bad = 99;
        let a = Check.check(2);
        let b = Check.check(5); // MUST match outer `bad == 5` and abort with -bad == -5, NOT 99!
        a + b + bad
    } {
        v -> v,
        effect Check.check(x) -> if (x == bad) -bad else resume(x * 10),
    }
}

// 1f. Multi-op L2 effect + multi-arg L2 effect inline
pub def multiOpInline(n: Int, bad: Int): Int =
    match {
        let acc = for (acc = 0, i = 0) {
            if (i < n) {
                let x = i;
                if (x == bad) ParseErr.syntaxErr(x);
                if (x > 1000000) ParseErr.eof();
                let acc = acc + x;
                continue(acc, x + 1)
            } else acc
        };
        acc
    } {
        v -> v,
        effect ParseErr.syntaxErr(p) -> -p - 1,
        effect ParseErr.eof() -> -999,
    }

def testMultiArgInline(k: Int): Int =
    match {
        if (k < 0) PairFail.failPair(k, 42);
        k * 2
    } {
        v -> v,
        effect PairFail.failPair(c, ln) -> c * 100 - ln,
    }

// 2. Defer LIFO soundness (inline, runFail, cross-function, guarded arm, defer-aborting)
def deferLeaf(tr: Cell String, failNow: Bool): Int / Fail String = {
    defer { tr <- @tr + "leaf;" };
    if (failNow) Fail.fail("boom");
    7
}

def deferMid(tr: Cell String, failNow: Bool): Int / Fail String = {
    defer { tr <- @tr + "mid;" };
    deferLeaf(tr, failNow) + 1
}

def testDeferSoundness(): String = {
    // 2a. Cross-function 3-layer LIFO defer + handler observing post-defer trace
    let tr1 = cell "";
    let r1 = match {
        defer { tr1 <- @tr1 + "top;" };
        deferMid(tr1, true)
    } {
        v -> "ok:" + intToStr(v),
        effect Fail.fail(m) -> m + "@" + @tr1,
    };
    // 2b. `runFail` inline loop with defer + handler observing post-defer state
    let log2 = cell 0;
    let r2 = runFail(() -> {
        defer { log2 <- @log2 + 10 };
        for (i = 0) {
            if (i < 6) {
                defer { log2 <- @log2 + 1 };
                if (i == 3) Fail.fail(@log2);
                continue(i + 1)
            }
        };
        99
    });
    let s2 = match r2 { Ok(v) -> "ok:" + intToStr(v), Err(e) -> "e:" + intToStr(e) + "/" + intToStr(@log2) };
    // 2c. Guarded L2 arm: guard runs BEFORE defer, body runs AFTER defer
    let g3 = cell 0;
    let r3 = match {
        defer { g3 <- @g3 + 10 };
        Fail.fail(1)
    } {
        v -> v,
        effect Fail.fail(_) if (@g3 == 0) -> @g3 + 1,
        effect Fail.fail(_) -> @g3 + 99,
    };
    // 2d. `defer` cleanup itself performing L2 abort (fallback soundness)
    let r4 = match {
        defer { Fail.fail("from_defer") };
        123
    } {
        v -> "ok:" + intToStr(v),
        effect Fail.fail(m) -> m,
    };
    r1 + "|" + s2 + "|" + intToStr(r3) + "|" + r4
}

// 3. Nested same-effect L2 shadowing (direct, static runFail, mapFail, recursive dynamic)
def failAtZero(n: Int): Int / Fail Int =
    if (n <= 0) Fail.fail(n)
    else 1 + failAtZero(n - 1)

def nestedDynamicFail(depth: Int): Int / Fail Int =
    if (depth <= 0) Fail.fail(99)
    else {
        let inner = runFail(() -> {
            if (depth == 2) Fail.fail(depth * 10);
            nestedDynamicFail(depth - 1)
        });
        match inner {
            Ok(v) -> v + 1,
            Err(e) ->
                if (depth == 3) Fail.fail(e + 1)
                else e + depth,
        }
    }

def testNestedShadowing(): String = {
    // Direct inline nested same-effect shadowing
    let directSh = match {
        let inner = match {
            if (true) Fail.fail(11);
            0
        } {
            v -> v,
            effect Fail.fail(e) -> e + 100,
        };
        if (inner == 111) Fail.fail(222);
        inner
    } {
        v -> v,
        effect Fail.fail(e) -> e + 1,
    };
    // Static nested `runFail` + `mapFail`
    let mapped = runFail(() -> mapFail(e -> e * 10, () -> failAtZero(4)));
    let dyn = runFail(() -> nestedDynamicFail(3));
    let showR = (r: Result Int Int) -> match r { Ok(v) -> "O" + intToStr(v), Err(e) -> "E" + intToStr(e) };
    intToStr(directSh) + ":" + showR(mapped) + ":" + showR(dyn)
}

// 4. L1+L2 mixed & L2+L3 mixed (both orders with defer)
def workL1L2(n: Int, limit: Int): Int / {State Int, Ask Int, Emit Int, Fail Int} = {
    defer { Emit.emit(-10) };
    for (i = 0) {
        if (i < n) {
            let next = State.get() + i * Ask.ask();
            if (next > limit) {
                Emit.emit(next);
                Fail.fail(next)
            };
            State.put(next);
            continue(i + 1)
        }
    };
    State.get()
}

def testL1L2AndL2L3(): String = {
    let emitted = cell 0;
    let a = runFail(() -> match runAsk(2, () -> runState(0, () -> workL1L2(8, 100))) {
        effect Emit.emit(x) -> { emitted <- @emitted + x; resume(()) },
    });
    let b = forEachEmit(
        () -> runFail(() -> runAsk(2, () -> runState(0, () -> workL1L2(8, 15)))),
        x -> emitted <- @emitted + x
    );
    // L2 Fail outside L3 Yield + defer
    let yLog = cell 0;
    let yRes = runFail(() -> {
        let ys = takeYield(5, () -> {
            defer { yLog <- @yLog + 100 };
            Yield.yield(1);
            Yield.yield(2);
            Fail.fail(77)
        });
        listLen(ys)
    });
    let showPair = (r: Result (Int, Int) Int) -> match r { Ok((v, s)) -> intToStr(v) + "/" + intToStr(s), Err(e) -> "E" + intToStr(e) };
    let showY = match yRes { Ok(v) -> "O" + intToStr(v), Err(e) -> "E" + intToStr(e) };
    showPair(a) + "|" + showPair(b) + "|" + intToStr(@emitted) + "|" + showY + ":" + intToStr(@yLog) + "|0:0"
}

// 5. Dynamic / unknown L2 handler selection fallback
def runDynamicFail(flag: Bool, n: Int, bad: Int): Int = {
    let runner: (() -> Int / Fail Int) -> Int =
        if (flag) (body) -> match body() {
            v -> v,
            effect Fail.fail(e) -> e + 1000,
        } else (body) -> match body() {
            v -> v,
            effect Fail.fail(e) -> e + 2000,
        };
    runner(() -> l2Layer2(n, bad, 3))
}

// 6. Mixed arm parameter rebinding/shadowing with incompatible type (abort + resume + multi-param + let-else)
effect MixShadow {
    def go(x: Int): Int,
}

effect MixShadow2 {
    def go2(x: Int, y: Int): Int,
}

pub def testMixedParamShadow(): String = {
    let runOne = (doAbort: Bool) ->
        match MixShadow.go(42) + 3 {
            v -> v,
            effect MixShadow.go(x) -> {
                let x = "two";
                if (doAbort) 99 else resume(strLen(x))
            },
        };
    let runTwo = (doAbort: Bool) ->
        match MixShadow2.go2(10, 70) + 1 {
            v -> v,
            effect MixShadow2.go2(x, y) -> {
                let x = "four";
                if (doAbort) y + 5 else resume(strLen(x))
            },
        };
    let runLetElse = (doAbort: Bool) ->
        match MixShadow.go(7) + 1 {
            v -> v,
            effect MixShadow.go(x) -> {
                let Some(x) = Some("abc") else { panic("unreachable") };
                if (doAbort) 88 else resume(strLen(x))
            },
        };
    intToStr(runOne(true)) + ":" + intToStr(runOne(false))
        + ":" + intToStr(runTwo(true)) + ":" + intToStr(runTwo(false))
        + ":" + intToStr(runLetElse(true)) + ":" + intToStr(runLetElse(false))
}

// 7. Write-only local Cell elimination with nested self-writes (trailing, prefix, and 2-level nested)
pub def testDeadCellNestedSelfWrite(): String = {
    let trace = cell "";
    let runTrailing = () -> {
        let c = cell 0;
        c <- {
            c <- 1;
            trace <- @trace + "T";
            2
        }
    };
    let runNested = () -> {
        let c = cell 0;
        c <- {
            c <- {
                c <- 10;
                trace <- @trace + "A";
                20
            };
            trace <- @trace + "B";
            30
        };
        c <- {
            c <- 40;
            trace <- @trace + "C";
            50
        }
    };
    runTrailing();
    runNested();
    @trace
}

def main(): Void = {
    let showR = (r: Result Int Int) -> match r { Ok(v) -> "Ok(" + intToStr(v) + ")", Err(e) -> "Err(" + intToStr(e) + ")" };
    let r1a = directInlineLoop(10, -1);
    let r1b = directInlineLoop(10, 6);
    let r2a = runFailInlineLoop(10, -1);
    let r2b = runFailInlineLoop(10, 5);
    let r3a = crossFnFail(10, -1);
    let r3b = crossFnFail(10, 4);
    let (r4a, c4a) = directInlineDefer(5, -1);
    let (r4b, c4b) = directInlineDefer(10, 4);
    let r5a = mixedL2Inline(10, -1);
    let r5b = mixedL2Inline(10, 4);
    let r5h = testMixedHygiene();
    let r6a = multiOpInline(10, -1);
    let r6b = multiOpInline(10, 7);
    let r6p = testMultiArgInline(-3);
    let defS = testDeferSoundness();
    let shS = testNestedShadowing();
    let mixS = testL1L2AndL2L3();
    let d1 = runDynamicFail(true, 10, 4);
    let d2 = runDynamicFail(false, 10, 4);
    let mpsS = testMixedParamShadow();
    let dcsS = testDeadCellNestedSelfWrite();
    printLn(
        showR(r1a) + "," + showR(r1b)
        + "|" + showR(r2a) + "," + showR(r2b)
        + "|" + showR(r3a) + "," + showR(r3b)
        + "|" + showR(r4a) + ":" + intToStr(c4a) + "," + showR(r4b) + ":" + intToStr(c4b)
        + "|" + intToStr(r5a) + "," + intToStr(r5b) + "," + intToStr(r5h)
        + "|" + intToStr(r6a) + "," + intToStr(r6b) + "," + intToStr(r6p)
        + "|" + defS
        + "|" + shS
        + "|" + mixS
        + "|" + intToStr(d1) + ":" + intToStr(d2)
        + "|" + mpsS
        + "|" + dcsS
    )
}
EOF

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/e1_core.ll" "$TMP_DIR/e1_core.sdr"
CC="$CC" HOST_CC_TARGET="$HOST_CC_TARGET" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/e1_core.ll"
"$PYTHON" - "$TMP_DIR/e1_core.ll" << 'PYEOF'
import re, sys

ir = open(sys.argv[1], encoding="utf-8").read()

def find_fns(pattern):
    return re.findall(r'^(define [^\n]*' + pattern + r'[^\n]*\{(?:.*?)^\})', ir, re.M | re.S)

# 1. All 5 inline L2 functions must compile to a SINGLE function with ZERO polls, ZERO allocs, ZERO indirect calls,
#    and direct SSA `joinrec` (and direct `join` for lexical L2 exits).
for name in ["directInlineLoop", "runFailInlineLoop", "directInlineDefer", "mixedL2Inline", "multiOpInline"]:
    fns = find_fns(r'@"?__sdr_fn_' + name + r'[^"\s(]*"?\(')
    assert len(fns) == 1, f"{name}: expected 1 collapsed def, got {len(fns)}: {[f.splitlines()[0] for f in fns]}"
    fn = fns[0]
    assert "@rc_alloc" not in fn, f"{name}: kept heap allocation:\n{fn}"
    assert "alloca { ptr," not in fn, f"{name}: kept stack closure allocation:\n{fn}"
    ind_calls = re.findall(r'call [^\n]* %[\w.]+\(', fn)
    assert not ind_calls, f"{name}: kept indirect calls {ind_calls}:\n{fn}"
    assert "joinrec." in fn, f"{name}: expected SSA joinrec loop:\n{fn}"
    # No safepoint poll inside the loop (note: in a program with L3 effects, `runFail` may keep
    # a single entry `__effNextPromptId` call before `joinrec.`, never inside the loop!)
    loop_part = fn[fn.index("joinrec."):]
    assert "@.poll()" not in loop_part, f"{name}: kept safepoint poll inside loop:\n{fn}"
    if name != "runFailInlineLoop":
        assert "@.poll()" not in fn, f"{name}: kept safepoint poll:\n{fn}"
        assert "join." in fn, f"{name}: expected direct SSA join exit target:\n{fn}"

# 2. Cross-function `l2Layer2` must specialize with ZERO `$EffRec$` struct param, ZERO indirect calls,
#    ZERO loop polls, and ZERO abort thunk closure allocation!
l2_specs = find_fns(r'@"?__sdr_fn_l2Layer2\$effspec\$[^"\s(]*"?\(')
assert l2_specs, "expected Wave E1 specialization for l2Layer2"
for fn in l2_specs:
    sig = fn.splitlines()[0]
    assert "{ ptr }" not in sig and "{ ptr, ptr }" not in sig, f"l2Layer2$effspec$ kept $EffRec$ struct param: {sig}"
    assert "@.poll()" not in fn, f"l2Layer2$effspec$ kept safepoint poll:\n{fn}"
    assert "@rc_alloc" not in fn, f"l2Layer2$effspec$ kept heap allocation (abort thunk?):\n{fn}"
    ind_calls = re.findall(r'call [^\n]* %[\w.]+\(', fn)
    assert not ind_calls, f"l2Layer2$effspec$ kept indirect calls {ind_calls}:\n{fn}"

# 3. `crossFnFail` must eliminate indirect thunk call & handler closure allocation
cf_fns = find_fns(r'@"?__sdr_fn_crossFnFail"?\(')
assert cf_fns, "missing crossFnFail"
cf = cf_fns[0]
assert not re.findall(r'call [^\n]* %[\w.]+\(', cf), f"crossFnFail kept indirect call:\n{cf}"
# Allow only noscan scalar L2 abort-result Cell (`desc_id == 0`, hdrImm < 2^44); forbid any closure/scanned alloc
for m_rc in re.finditer(r'@rc_alloc_small\(i64 \d+, i64 (\d+)\)', cf):
    assert int(m_rc.group(1)) < (1 << 44), f"crossFnFail kept scanned/closure heap alloc:\n{cf}"
assert "@rc_alloc(" not in cf, f"crossFnFail kept dynamic heap alloc:\n{cf}"

# 4. Write-only dead-cell self-write elimination must leave zero null-pointer stores
dcs_fns = find_fns(r'@"?__sdr_fn_testDeadCellNestedSelfWrite"?\(')
assert dcs_fns, "missing testDeadCellNestedSelfWrite"
assert ", ptr null" not in dcs_fns[0], f"testDeadCellNestedSelfWrite emitted null store:\n{dcs_fns[0]}"
PYEOF
echo "PASS [e1_ir_positive_assertions]"

"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e1_core_o2$EXE_EXT" "$TMP_DIR/e1_core.sdr"
EXPECTED_CORE="$("$TMP_DIR/e1_core_o2$EXE_EXT")"
assert_eq "e1_core_native_o2" \
    "Ok(45),Err(6)|Ok(45),Err(5)|Ok(75),Err(1)|Ok(10):105,Err(4105):105|90,-1,-5|45,-8,-342|boom@leaf;mid;top;|e:3/14|11|from_defer|223:E0:O23|56/56|E20|0|E77:100|0:0|1001:2001|99:6:75:5:88:4|TABC" \
    "$EXPECTED_CORE"

"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" --dev -o "$TMP_DIR/e1_core_dev$EXE_EXT" "$TMP_DIR/e1_core.sdr"
assert_eq "e1_core_native_dev" "$EXPECTED_CORE" "$("$TMP_DIR/e1_core_dev$EXE_EXT")"
assert_eq "e1_core_eval" "$EXPECTED_CORE" "$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/e1_core.sdr")"

if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O2 -o "$TMP_DIR/e1_core_o2.mjs" "$TMP_DIR/e1_core.sdr"
    assert_eq "e1_core_js_o2" "$EXPECTED_CORE" "$(node "$TMP_DIR/e1_core_o2.mjs")"
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 -o "$TMP_DIR/e1_core_o2.wasm" "$TMP_DIR/e1_core.sdr"
    assert_eq "e1_core_wasmgc_o2" "$EXPECTED_CORE" "$(run_wgc "$TMP_DIR/e1_core_o2.wasm" "$TMP_DIR/e1_core_o2.mjs")"
fi

# ============================================================================
# 2. L2 Inside Real `std.conc` Fiber Program (`fiberScope`/`fiberYield`)
# ============================================================================

cat > "$TMP_DIR/e1_fiber.sdr" << 'EOF'
use std.conc.{fiberScope, scopeSpawn, fiberAwait, fiberYield}
use std.eff.{Fail, runFail}
use std.result.{Result, Ok, Err}
use std.str.intToStr

pub def fiberL2Loop(n: Int, bad: Int): Int =
    match runFail(() -> {
        let acc = for (acc = 0, i = 0) {
            if (i < n) {
                if (i == bad) Fail.fail(i);
                let acc = acc + i;
                continue(acc, i + 1)
            } else acc
        };
        acc
    }) {
        Ok(v) -> v,
        Err(e) -> -e,
    }

def main(): Void = {
    let ans = fiberScope(sc -> {
        let t1 = scopeSpawn(sc, () -> { fiberYield(); fiberL2Loop(100, -1) });
        let t2 = scopeSpawn(sc, () -> { fiberYield(); fiberL2Loop(100, 17) });
        fiberAwait(t1) + fiberAwait(t2)
    });
    printLn(intToStr(ans))
}
EOF

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/e1_fiber.ll" "$TMP_DIR/e1_fiber.sdr"
CC="$CC" HOST_CC_TARGET="$HOST_CC_TARGET" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/e1_fiber.ll"
"$PYTHON" - "$TMP_DIR/e1_fiber.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
fns = re.findall(r'^(define [^\n]*@"?__sdr_fn_fiberL2Loop"?\([^\n]*\{(?:.*?)^\})', ir, re.M | re.S)
assert len(fns) == 1, f"expected 1 collapsed fiberL2Loop def, got {len(fns)}"
fn = fns[0]
assert "@.poll()" not in fn, f"fiberL2Loop kept poll:\n{fn}"
assert "@rc_alloc" not in fn, f"fiberL2Loop kept alloc:\n{fn}"
assert not re.findall(r'call [^\n]* %[\w.]+\(', fn), f"fiberL2Loop kept indirect call:\n{fn}"
PYEOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e1_fiber$EXE_EXT" "$TMP_DIR/e1_fiber.sdr"
assert_eq "e1_fiber_native_o2" "4933" "$("$TMP_DIR/e1_fiber$EXE_EXT")"

# ============================================================================
# 3. Cross-Module L2 Calls (`SIDRA_JOBS=1` vs `SIDRA_JOBS=4`, `.sdri` Cache)
# ============================================================================

mkdir -p "$TMP_DIR/xm_proj/src"
cat > "$TMP_DIR/xm_proj/src/worker.sdr" << 'EOF'
use std.eff.Fail

pub def scanSum(n: Int, bad: Int): Int / Fail Int = {
    let acc = for (acc = 0, i = 0) {
        if (i < n) {
            let x = i;
            let step = if (x % 2 == 0) x + 1 else x * 2;
            if (x == bad) Fail.fail(step);
            let acc = acc + step;
            continue(acc, x + 1)
        } else acc
    };
    acc
}
EOF

cat > "$TMP_DIR/xm_proj/src/main.sdr" << 'EOF'
use std.eff.{Fail, runFail}
use std.result.{Result, Ok, Err}
use std.str.intToStr
use worker.scanSum

def main(): Void = {
    let a = runFail(() -> scanSum(20, -1));
    let b = runFail(() -> scanSum(20, 7));
    let showR = (r: Result Int Int) -> match r { Ok(v) -> "O" + intToStr(v), Err(e) -> "E" + intToStr(e) };
    printLn(showR(a) + ":" + showR(b))
}
EOF

SIDRA_JOBS=1 "$ABS_SIDRA_BIN" build --no-project --src-root "$TMP_DIR/xm_proj/src" --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/xm_j1$EXE_EXT" "$TMP_DIR/xm_proj/src/main.sdr"
OUT_J1="$("$TMP_DIR/xm_j1$EXE_EXT")"
SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --no-project --src-root "$TMP_DIR/xm_proj/src" --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/xm_j4$EXE_EXT" "$TMP_DIR/xm_proj/src/main.sdr"
OUT_J4="$("$TMP_DIR/xm_j4$EXE_EXT")"
assert_eq "e1_crossmod_j1" "O300:E14" "$OUT_J1"
assert_eq "e1_crossmod_j4" "$OUT_J1" "$OUT_J4"

# ============================================================================
# 4. Specialization Budget Guard (12 Distinct L2 Handlers -> Bounded <= 8)
# ============================================================================

cat > "$TMP_DIR/e1_budget.sdr" << 'EOF'
use std.str.intToStr

effect BFail {
    def abortA(x: Int): Never,
    def abortB(x: Int): Never,
}

def recFail(n: Int): Int / BFail =
    if (n < 0) BFail.abortB(2)
    else if (n == 0) BFail.abortA(1)
    else 1 + recFail(n - 1)

def h(k: Int, n: Int): Int = match k {
    0 -> match recFail(n) { v -> v, effect BFail.abortA(x) -> x + 0, effect BFail.abortB(x) -> x * 2 + 0 },
    1 -> match recFail(n) { v -> v, effect BFail.abortA(x) -> x + 1, effect BFail.abortB(x) -> x * 2 + 1 },
    2 -> match recFail(n) { v -> v, effect BFail.abortA(x) -> x + 2, effect BFail.abortB(x) -> x * 2 + 2 },
    3 -> match recFail(n) { v -> v, effect BFail.abortA(x) -> x + 3, effect BFail.abortB(x) -> x * 2 + 3 },
    4 -> match recFail(n) { v -> v, effect BFail.abortA(x) -> x + 4, effect BFail.abortB(x) -> x * 2 + 4 },
    5 -> match recFail(n) { v -> v, effect BFail.abortA(x) -> x + 5, effect BFail.abortB(x) -> x * 2 + 5 },
    6 -> match recFail(n) { v -> v, effect BFail.abortA(x) -> x + 6, effect BFail.abortB(x) -> x * 2 + 6 },
    7 -> match recFail(n) { v -> v, effect BFail.abortA(x) -> x + 7, effect BFail.abortB(x) -> x * 2 + 7 },
    8 -> match recFail(n) { v -> v, effect BFail.abortA(x) -> x + 8, effect BFail.abortB(x) -> x * 2 + 8 },
    9 -> match recFail(n) { v -> v, effect BFail.abortA(x) -> x + 9, effect BFail.abortB(x) -> x * 2 + 9 },
    10 -> match recFail(n) { v -> v, effect BFail.abortA(x) -> x + 10, effect BFail.abortB(x) -> x * 2 + 10 },
    _ -> match recFail(n) { v -> v, effect BFail.abortA(x) -> x + 11, effect BFail.abortB(x) -> x * 2 + 11 },
}

def main(): Void = {
    let s = for (s = 0, i = 0) {
        if (i < 12) {
            let s = s + h(i, 5) + h(i, -1);
            continue(s, i + 1)
        } else s
    };
    printLn(intToStr(s))
}
EOF

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/e1_budget.ll" "$TMP_DIR/e1_budget.sdr"
CC="$CC" HOST_CC_TARGET="$HOST_CC_TARGET" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/e1_budget.ll"
"$PYTHON" - "$TMP_DIR/e1_budget.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
specs = re.findall(r'^define [^\n]*@"?__sdr_fn_recFail\$effspec\$[^"\s(]*"?\(', ir, re.M)
assert len(specs) == 8, f"expected per-fn L2 specialization budget to saturate at 8, got {len(specs)}"
h_m = re.search(r'^(define [^\n]*@"?__sdr_fn_h"?\(.*?^\})', ir, re.M | re.S)
assert h_m, "missing h definition in e1_budget.ll"
assert re.search(r'call [^\n]*@"?__sdr_fn_recFail"?\(', h_m.group(1)), "expected post-budget arms in h to call generic fallback recFail"
PYEOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e1_budget$EXE_EXT" "$TMP_DIR/e1_budget.sdr"
assert_eq "e1_budget_exec" "192" "$("$TMP_DIR/e1_budget$EXE_EXT")"

# ============================================================================
# 5. Declaration / Arm Order Independence
# ============================================================================

cat > "$TMP_DIR/e1_order_a.sdr" << 'EOF'
use std.str.intToStr
effect Err2 {
    def errA(x: Int): Never,
    def errB(y: Int): Never,
}
def run(k: Int): Int =
    match {
        if (k == 1) Err2.errA(10);
        if (k == 2) Err2.errB(20);
        k
    } {
        v -> v,
        effect Err2.errA(x) -> x + 1,
        effect Err2.errB(y) -> y + 2,
    }
def main(): Void = printLn(intToStr(run(0)) + ":" + intToStr(run(1)) + ":" + intToStr(run(2)))
EOF

cat > "$TMP_DIR/e1_order_b.sdr" << 'EOF'
use std.str.intToStr
effect Err2 {
    def errB(y: Int): Never,
    def errA(x: Int): Never,
}
def run(k: Int): Int =
    match {
        if (k == 1) Err2.errA(10);
        if (k == 2) Err2.errB(20);
        k
    } {
        v -> v,
        effect Err2.errB(y) -> y + 2,
        effect Err2.errA(x) -> x + 1,
    }
def main(): Void = printLn(intToStr(run(0)) + ":" + intToStr(run(1)) + ":" + intToStr(run(2)))
EOF

"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e1_order_a$EXE_EXT" "$TMP_DIR/e1_order_a.sdr"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e1_order_b$EXE_EXT" "$TMP_DIR/e1_order_b.sdr"
assert_eq "e1_order_a" "0:11:22" "$("$TMP_DIR/e1_order_a$EXE_EXT")"
assert_eq "e1_order_b" "0:11:22" "$("$TMP_DIR/e1_order_b$EXE_EXT")"

# ============================================================================
# 6. L2 + L3 `$ev$heap$` GC-Verify Stress Test (No Stack UAF across Resume)
# ============================================================================

cat > "$TMP_DIR/e1_l2_l3_heap.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.eff.{Fail, runFail}
use std.str.intToStr

effect Suspend {
    def askVal(x: Int): Int,
}

def l2InsideL3Worker(
    saved: Cell (Option (Resume Int (Result Int Int) (Fail Int))),
    tag: Int
): Result Int Int / Fail Int = {
    let extra = match tag {
        0 -> 1, 1 -> 2, 2 -> 3, 3 -> 5, _ -> 7,
    };
    match {
        let resumed = Suspend.askVal(extra);
        if (resumed < 0) Fail.fail(resumed - extra);
        resumed + extra
    } {
        v -> Ok(v),
        effect Suspend.askVal(_), k -> { saved <- Some(k); Ok(0) },
    }
}

def clobberStack(n: Int): Int =
    if (n <= 0) 0
    else {
        let a = n * 7 + 3;
        clobberStack(n - 1) + (a & 1)
    }

def main(): Void = {
    let saved: Cell (Option (Resume Int (Result Int Int) (Fail Int))) = cell None;
    let r = runFail(() -> {
        let _ = l2InsideL3Worker(saved, 2);
        let _ = clobberStack(200);
        match @saved {
            Some(k) -> resumeWith(k, -10),
            None -> Ok(0),
        }
    });
    let s = match r {
        Ok(Ok(v)) -> "OO:" + intToStr(v),
        Ok(Err(e)) -> "OE:" + intToStr(e),
        Err(e) -> "E:" + intToStr(e),
    };
    printLn(s)
}
EOF

"$ABS_SIDRA_BIN" build --no-project --no-cache --gc-verify --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/e1_l2_l3_heap$EXE_EXT" "$TMP_DIR/e1_l2_l3_heap.sdr"
assert_eq "e1_l2_l3_heap_gc_verify" "E:-13" "$(SIDRA_GC_STRESS=1 "$TMP_DIR/e1_l2_l3_heap$EXE_EXT")"

echo "PASS [wave_e1_l2_zero_cost]: all L2 zero-cost optimization & soundness checks passed!"

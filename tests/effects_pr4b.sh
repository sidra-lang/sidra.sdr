#!/bin/sh
# PR 4b Algebraic Effects test suite:
# - `std.eff` standard effect library (`State`, `Ask`, `Fail`, `Emit`, `Yield`, `Clock`) across all 7 modes + `sidra doc`.
# - `effect Conc` (`std.conc`): deterministic `runConcSim` (all 7 modes, virtual clock, seeded PRNG, cancellation,
#   parked-child LIFO `defer` cleanup on early abort), production Layer 1 `runConc` (Native -O2/--dev + zero `@sdr_eff_*` IR),
#   `Conc.spawn` `->[Send]` capability enforcement (rejects `!Send` `Cell` and `Resume`), and demand-driven zero-overhead
#   effect gating when importing `std.conc` without using effects.
# - `sidra lsp` support for `effect` declarations, `match ... effect` arms, `Resume`, hover, definition, references,
#   document symbols, dot-completion, and unhandled-effect diagnostics.
# - 5 Compiler Invariants across `std.eff` + `std.conc` (order independence, DAG sharing, shadowing & `!Send`,
#   `SIDRA_JOBS=1` vs `4` + `SIDRA_CACHE_STATS=1` `.sdri` hit consistency, and `sidra verify` parity).
set -eu

SIDRA_TEST_PREFIX="sidra_effects_pr4b"
. "$(dirname "$0")/lib_test.sh"

run_all_5_modes() {
    prefix="$1"
    src="$2"
    expected="$3"

    out="$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$src")"
    assert_eq "${prefix}_eval" "$expected" "$out"

    "$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$src" -o "$TMP_DIR/${prefix}_o2$EXE_EXT"
    out="$("$TMP_DIR/${prefix}_o2$EXE_EXT")"
    assert_eq "${prefix}_native_o2" "$expected" "$out"

    "$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" --dev "$src" -o "$TMP_DIR/${prefix}_dev$EXE_EXT"
    out="$("$TMP_DIR/${prefix}_dev$EXE_EXT")"
    assert_eq "${prefix}_native_dev" "$expected" "$out"

    if command -v node >/dev/null 2>&1; then
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O2 "$src" -o "$TMP_DIR/${prefix}_js_o2.mjs"
        out="$(node "$TMP_DIR/${prefix}_js_o2.mjs")"
        assert_eq "${prefix}_js_o2" "$expected" "$out"

        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O0 "$src" -o "$TMP_DIR/${prefix}_js_o0.mjs"
        out="$(node "$TMP_DIR/${prefix}_js_o0.mjs")"
        assert_eq "${prefix}_js_o0" "$expected" "$out"

        "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 "$src" -o "$TMP_DIR/${prefix}_wgc_o2.wasm"
        out="$(run_wgc "$TMP_DIR/${prefix}_wgc_o2.wasm" "$TMP_DIR/${prefix}_wgc_o2.mjs")"
        assert_eq "${prefix}_wgc_o2" "$expected" "$out"

        "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O0 "$src" -o "$TMP_DIR/${prefix}_wgc_o0.wasm"
        out="$(run_wgc "$TMP_DIR/${prefix}_wgc_o0.wasm" "$TMP_DIR/${prefix}_wgc_o0.mjs")"
        assert_eq "${prefix}_wgc_o0" "$expected" "$out"
    fi
}

# ============================================================================
# 1. `std.eff` Standard Library Suite Across All 5 Modes + `sidra doc`
# ============================================================================

cat > "$TMP_DIR/t01_std_eff.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.list.{listMap}
use std.str.{intToStr, strJoin}
use std.vec.{Vec, vecNew, vecPush, vecToList}
use std.eff.{
    State, modifyState, runState, evalState, execState,
    Ask, runAsk, localAsk,
    Fail, runFail, failFromResult, failFromOption, mapFail,
    Emit, collectEmit, forEachEmit, ignoreEmit,
    Yield, takeYield, collectYield, foldYield, findYield,
    Clock, runClockVirtual, runClockFixed
}

def main(): Void = {
    let logs: Vec String = vecNew();
    // State + Ask + localAsk
    let (stRes, stFin) = runState(10, () ->
        runAsk(3, () -> {
            modifyState(x -> x + Ask.ask());
            localAsk(r -> r * 2, () -> modifyState(x -> x + Ask.ask()));
            State.get()
        })
    );
    let ev = evalState(4, () -> { State.put(9); State.get() });
    let ex = execState(4, () -> State.put(12));

    // Fail + failFromResult + failFromOption + mapFail
    let f1 = runFail(() -> failFromResult(Ok(7)) + failFromOption(Some(8), "missing"));
    let f2 = runFail(() -> mapFail(e -> "wrapped:" + e, () -> failFromOption(None, "empty")));
    let f1s = match f1 { Ok(v) -> intToStr(v), Err(e) -> e };
    let f2s = match f2 { Ok(v) -> intToStr(v), Err(e) -> e };

    // Emit
    let (eRes, eList) = collectEmit(() -> { Emit.emit("a"); Emit.emit("b"); 42 });
    let feAcc = cell 0;
    let feRes = forEachEmit(() -> { Emit.emit(3); Emit.emit(4); 99 }, x -> feAcc <- @feAcc + x);
    let igRes = ignoreEmit(() -> { Emit.emit(1); 7 });

    // Yield (takeYield + early discontinue defer, collectYield, foldYield, findYield)
    let taken = takeYield(2, () -> {
        defer { vecPush(logs, "take_d") };
        Yield.yield(10);
        Yield.yield(20);
        Yield.yield(30)
    });
    let allY = collectYield(() -> { Yield.yield(1); Yield.yield(2); Yield.yield(3) });
    let folded = foldYield(0, () -> { Yield.yield(4); Yield.yield(5); Yield.yield(6) }, (a, x) -> a + x);
    let found = findYield(() -> {
        defer { vecPush(logs, "find_d") };
        Yield.yield(3);
        Yield.yield(8);
        Yield.yield(11)
    }, x -> x > 5);
    let foundS = match found { Some(v) -> intToStr(v), None -> "none" };

    // Clock
    let (cRes, cEnd) = runClockVirtual(1000, () -> {
        let t0 = Clock.nowMs();
        Clock.sleepMs(250);
        let t1 = Clock.nowMs();
        t1 - t0
    });
    let cFix = runClockFixed(555, () -> { Clock.sleepMs(9999); Clock.nowMs() });

    printLn(
        intToStr(stRes) + ":" + intToStr(stFin) + ":" + intToStr(ev) + ":" + intToStr(ex) + "|" +
        f1s + ":" + f2s + "|" +
        intToStr(eRes) + ":" + strJoin(eList, ",") + ":" + intToStr(feRes) + ":" + intToStr(@feAcc) + ":" + intToStr(igRes) + "|" +
        strJoin(listMap(taken, intToStr), ",") + ":" + strJoin(listMap(allY, intToStr), ",") + ":" + intToStr(folded) + ":" + foundS + "|" +
        intToStr(cRes) + ":" + intToStr(cEnd) + ":" + intToStr(cFix) + "|" +
        strJoin(vecToList(logs), ",")
    )
}
EOF

EXPECTED_T01="19:19:9:12|15:wrapped:empty|42:a,b:99:7:7|10,20:1,2,3:15:8|250:1250:555|take_d,find_d"
run_all_5_modes "t01_std_eff" "$TMP_DIR/t01_std_eff.sdr" "$EXPECTED_T01"

# O(1)-stack 3,000-yield stress test for `foldYield` / `findYield` + abort-during-step `defer` cleanup
cat > "$TMP_DIR/t01b_yield_3000_and_abort.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.str.{intToStr}
use std.eff.{Yield, Fail, foldYield, findYield, runFail}

def main(): Void = {
    let sum = foldYield(0, () -> {
        let i = cell 0;
        while (@i < 3000) {
            Yield.yield(@i);
            i <- @i + 1
        }
    }, (a, x) -> a + x);
    let found = findYield(() -> {
        let i = cell 0;
        while (@i < 3000) {
            Yield.yield(@i);
            i <- @i + 1
        }
    }, x -> x == 2999);
    let foundV = match found { Some(v) -> v, None -> -1 };
    let cleaned = cell 0;
    let ab = runFail(() -> foldYield(0, () -> {
        defer { cleaned <- @cleaned + 1 };
        Yield.yield(1);
        Yield.yield(2)
    }, (a, x) -> if (x == 2) Fail.fail("stop") else a + x));
    let abS = match ab { Ok(v) -> intToStr(v), Err(e) -> e };
    printLn(intToStr(sum) + ":" + intToStr(foundV) + ":" + abS + ":" + intToStr(@cleaned))
}
EOF
run_all_5_modes "t01b_yield_3000_and_abort" "$TMP_DIR/t01b_yield_3000_and_abort.sdr" "4498500:2999:stop:1"

doc_eff="$("$ABS_SIDRA_BIN" doc std.eff)"
for sym in "pub effect State" "pub effect Ask" "pub effect Fail" "pub effect Emit" "pub effect Yield" "pub effect Clock" "runState" "takeYield"; do
    if ! printf '%s\n' "$doc_eff" | grep -q "$sym"; then
        echo "FAIL [t01_doc_std_eff]: missing '$sym' in sidra doc std.eff" >&2
        exit 1
    fi
done
echo "PASS [t01_doc_std_eff]"
PASS=$((PASS + 1))

doc_conc="$("$ABS_SIDRA_BIN" doc std.conc)"
for sym in "pub effect Conc" "runConc" "runConcSim"; do
    if printf '%s\n' "$doc_conc" | grep -q "$sym"; then
        echo "FAIL [t01_doc_std_conc]: unexpected sim symbol '$sym' in sidra doc std.conc" >&2
        exit 1
    fi
done
doc_conc_sim="$("$ABS_SIDRA_BIN" doc std.conc.sim)"
for sym in "pub effect Conc" "runConc" "runConcSim"; do
    if ! printf '%s\n' "$doc_conc_sim" | grep -q "$sym"; then
        echo "FAIL [t01_doc_std_conc_sim]: missing '$sym' in sidra doc std.conc.sim" >&2
        exit 1
    fi
done
echo "PASS [t01_doc_std_conc_sim]"
PASS=$((PASS + 1))

# ============================================================================
# 2. `effect Conc`: Deterministic `runConcSim`, Production `runConc`, `->[Send]`, & Zero-Overhead Gating
# ============================================================================

cat > "$TMP_DIR/t02a_conc_sim.sdr" << 'EOF'
use std.result.{Result, Ok, Err}
use std.str.{intToStr, strJoin}
use std.vec.{Vec, vecNew, vecPush, vecToList}
use std.conc.{atomicNew, atomicAdd, atomicLoad}
use std.conc.sim.{Conc, runConcSim}
use std.eff.{Fail, runFail}

def runWorkflow(seed: Int): String = {
    let counter = atomicNew(0);
    let res = runConcSim(seed, () -> {
        let t0 = Conc.nowMs();
        Conc.spawn(() -> {
            Conc.sleepMs(500);
            let _ = atomicAdd(counter, 10);
            Conc.yield();
            let _ = atomicAdd(counter, 1);
            ()
        });
        Conc.spawn(() -> {
            Conc.sleepMs(3600000);
            let _ = atomicAdd(counter, 100);
            ()
        });
        Conc.yield();
        Conc.sleepMs(1000);
        let t1 = Conc.nowMs();
        t1 - t0
    });
    intToStr(res) + ":" + intToStr(atomicLoad(counter))
}

def testCancelAndAbort(): String = {
    let logs: Vec String = vecNew();
    let childCleanup = atomicNew(0);
    // Cancellation wakes sleeping timers immediately without advancing to 999999ms
    let cRes = runConcSim(7, () -> {
        Conc.spawn(() -> {
            Conc.sleepMs(999999);
            if (Conc.isCancelled()) ()
        });
        Conc.sleepMs(10);
        Conc.cancel();
        let flag = Conc.isCancelled();
        let now = Conc.nowMs();
        (if (flag) "cancelled" else "active") + "@" + intToStr(now)
    });
    // Outer Fail abort inside runConcSim runs defer -> tryDiscontinue on parked child & root tasks
    let abRes = runFail(() ->
        runConcSim(1, () -> {
            defer { vecPush(logs, "root_d") };
            Conc.spawn(() -> {
                defer { let _ = atomicAdd(childCleanup, 1); () };
                Conc.sleepMs(999999)
            });
            Conc.yield();
            Fail.fail("boom")
        })
    );
    let abS = match abRes { Ok(_) -> "ok", Err(e) -> "err:" + e };
    cRes + "|" + abS + "|" + strJoin(vecToList(logs), ",") + "|child=" + intToStr(atomicLoad(childCleanup))
}

def main(): Void = {
    let a1 = runWorkflow(42);
    let a2 = runWorkflow(42);
    let b1 = runWorkflow(99);
    printLn(a1 + "|" + (if (a1 == a2) "det" else "nondet") + "|" + b1 + "|" + testCancelAndAbort())
}
EOF

EXPECTED_T02A="1000:111|det|1000:111|cancelled@10|err:boom|root_d|child=1"
run_all_5_modes "t02a_conc_sim" "$TMP_DIR/t02a_conc_sim.sdr" "$EXPECTED_T02A"

cat > "$TMP_DIR/t02b_conc_prod.sdr" << 'EOF'
use std.str.{intToStr}
use std.conc.{atomicNew, atomicAdd, atomicLoad}
use std.conc.sim.{Conc, runConc}

def main(): Void = {
    let counter = atomicNew(0);
    let res = runConc(() -> {
        let t0 = Conc.nowMs();
        Conc.spawn(() -> {
            Conc.yield();
            let _ = atomicAdd(counter, 10);
            ()
        });
        Conc.spawn(() -> {
            Conc.sleepMs(1);
            let _ = atomicAdd(counter, 20);
            ()
        });
        Conc.yield();
        let c0 = Conc.isCancelled();
        Conc.cancel();
        let c1 = Conc.isCancelled();
        let t1 = Conc.nowMs();
        (if (!c0 && c1 && t1 >= t0) 1 else 0)
    });
    printLn(intToStr(res) + ":" + intToStr(atomicLoad(counter)))
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache -e -O2 "$TMP_DIR/t02b_conc_prod.sdr" -o "$TMP_DIR/t02b.ll"
if grep -Eq "call .*@sdr_eff_" "$TMP_DIR/t02b.ll"; then
    echo "FAIL [t02b_runConc_layer1_ir]: runConc should be pure Layer 1 (zero @sdr_eff_* calls)" >&2
    exit 1
fi
echo "PASS [t02b_runConc_layer1_ir]"
PASS=$((PASS + 1))

"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t02b_conc_prod.sdr" -o "$TMP_DIR/t02b_o2$EXE_EXT"
assert_eq "t02b_conc_prod_o2" "1:30" "$("$TMP_DIR/t02b_o2$EXE_EXT")"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" --dev "$TMP_DIR/t02b_conc_prod.sdr" -o "$TMP_DIR/t02b_dev$EXE_EXT"
assert_eq "t02b_conc_prod_dev" "1:30" "$("$TMP_DIR/t02b_dev$EXE_EXT")"

# P1-1 regression: `runConc` and `runConcSim` share identical structured child cancellation scope rules
# (child cancel stays isolated to child + descendants; parent cancel propagates downward & wakes timers)
cat > "$TMP_DIR/t02d_conc_cancel_parity.sdr" << 'EOF'
use std.str.{intToStr}
use std.conc.{atomicNew, atomicStore, atomicLoad}
use std.conc.sim.{Conc, runConcSim}

def runChildCancelSim(): String = {
    let childDone = atomicNew(0);
    let childSaw = atomicNew(0);
    let gcStarted = atomicNew(0);
    let gcSaw = atomicNew(0);
    let sibSaw = atomicNew(0);
    let sibDone = atomicNew(0);

    let (parentMid, parentEnd, t) = runConcSim(42, () -> {
        Conc.spawn(() -> {
            Conc.spawn(() -> {
                atomicStore(gcStarted, 1);
                Conc.sleepMs(5000);
                atomicStore(gcSaw, if (Conc.isCancelled()) 1 else 0)
            });
            while (atomicLoad(gcStarted) == 0) { Conc.yield() };
            Conc.cancel();
            atomicStore(childSaw, if (Conc.isCancelled()) 1 else 0);
            atomicStore(childDone, 1)
        });

        Conc.spawn(() -> {
            Conc.sleepMs(15);
            atomicStore(sibSaw, if (Conc.isCancelled()) 1 else 0);
            atomicStore(sibDone, 1)
        });

        while (atomicLoad(childDone) == 0) { Conc.yield() };
        let pm = if (Conc.isCancelled()) 1 else 0;
        Conc.sleepMs(15);
        while (atomicLoad(sibDone) == 0) { Conc.yield() };
        let pe = if (Conc.isCancelled()) 1 else 0;
        (pm, pe, Conc.nowMs())
    });
    "c=" + intToStr(atomicLoad(childSaw))
        + ",gc=" + intToStr(atomicLoad(gcSaw))
        + ",sib=" + intToStr(atomicLoad(sibSaw))
        + ",pm=" + intToStr(parentMid)
        + ",pe=" + intToStr(parentEnd)
        + "@" + (if (t >= 15) "t>=15" else "early")
}

def runParentCancelSim(): String = {
    let cStarted = atomicNew(0);
    let gcStarted = atomicNew(0);
    let cSaw = atomicNew(0);
    let gcSaw = atomicNew(0);

    let (pSaw, t) = runConcSim(42, () -> {
        Conc.spawn(() -> {
            Conc.spawn(() -> {
                atomicStore(gcStarted, 1);
                Conc.sleepMs(5000);
                atomicStore(gcSaw, if (Conc.isCancelled()) 1 else 0)
            });
            atomicStore(cStarted, 1);
            Conc.sleepMs(5000);
            atomicStore(cSaw, if (Conc.isCancelled()) 1 else 0)
        });

        while (atomicLoad(cStarted) == 0 || atomicLoad(gcStarted) == 0) { Conc.yield() };
        Conc.cancel();
        (if (Conc.isCancelled()) 1 else 0, Conc.nowMs())
    });
    "p=" + intToStr(pSaw) + ",c=" + intToStr(atomicLoad(cSaw)) + ",gc=" + intToStr(atomicLoad(gcSaw)) + "@" + intToStr(t)
}

def main(): Void =
    printLn(runChildCancelSim() + "|" + runParentCancelSim())
EOF
EXPECTED_T02D="c=1,gc=1,sib=0,pm=0,pe=0@t>=15|p=1,c=1,gc=1@0"
run_all_5_modes "t02d_conc_cancel_sim" "$TMP_DIR/t02d_conc_cancel_parity.sdr" "$EXPECTED_T02D"

cat > "$TMP_DIR/t02d_conc_cancel_prod.sdr" << 'EOF'
use std.str.{intToStr}
use std.conc.{atomicNew, atomicStore, atomicLoad}
use std.conc.sim.{Conc, runConc, runConcSim}

def runChildCancelWith(useProd: Bool): String = {
    let childDone = atomicNew(0);
    let childSaw = atomicNew(0);
    let gcStarted = atomicNew(0);
    let gcSaw = atomicNew(0);
    let sibSaw = atomicNew(0);
    let sibDone = atomicNew(0);
    let flow = () -> {
        Conc.spawn(() -> {
            Conc.spawn(() -> {
                atomicStore(gcStarted, 1);
                Conc.sleepMs(5000);
                atomicStore(gcSaw, if (Conc.isCancelled()) 1 else 0)
            });
            while (atomicLoad(gcStarted) == 0) { Conc.yield() };
            Conc.cancel();
            atomicStore(childSaw, if (Conc.isCancelled()) 1 else 0);
            atomicStore(childDone, 1)
        });
        Conc.spawn(() -> {
            Conc.sleepMs(10);
            atomicStore(sibSaw, if (Conc.isCancelled()) 1 else 0);
            atomicStore(sibDone, 1)
        });
        while (atomicLoad(childDone) == 0) { Conc.yield() };
        let pm = if (Conc.isCancelled()) 1 else 0;
        Conc.sleepMs(15);
        let pe = if (Conc.isCancelled()) 1 else 0;
        (pm, pe)
    };
    let (parentMid, parentEnd) = if (useProd) runConc(flow) else runConcSim(42, flow);
    "c=" + intToStr(atomicLoad(childSaw))
        + ",gc=" + intToStr(atomicLoad(gcSaw))
        + ",sib=" + intToStr(atomicLoad(sibSaw))
        + ",pm=" + intToStr(parentMid)
        + ",pe=" + intToStr(parentEnd)
}

def runParentCancelWith(useProd: Bool): String = {
    let cStarted = atomicNew(0);
    let gcStarted = atomicNew(0);
    let cSaw = atomicNew(0);
    let gcSaw = atomicNew(0);
    let flow = () -> {
        Conc.spawn(() -> {
            Conc.spawn(() -> {
                atomicStore(gcStarted, 1);
                Conc.sleepMs(5000);
                atomicStore(gcSaw, if (Conc.isCancelled()) 1 else 0)
            });
            atomicStore(cStarted, 1);
            Conc.sleepMs(5000);
            atomicStore(cSaw, if (Conc.isCancelled()) 1 else 0)
        });
        while (atomicLoad(cStarted) == 0 || atomicLoad(gcStarted) == 0) { Conc.yield() };
        Conc.cancel();
        if (Conc.isCancelled()) 1 else 0
    };
    let pSaw = if (useProd) runConc(flow) else runConcSim(42, flow);
    "p=" + intToStr(pSaw) + ",c=" + intToStr(atomicLoad(cSaw)) + ",gc=" + intToStr(atomicLoad(gcSaw))
}

def main(): Void = {
    let prodC = runChildCancelWith(true);
    let simC = runChildCancelWith(false);
    let prodP = runParentCancelWith(true);
    let simP = runParentCancelWith(false);
    printLn(prodC + "==" + simC + "|" + prodP + "==" + simP)
}
EOF
EXPECTED_T02D_PROD="c=1,gc=1,sib=0,pm=0,pe=0==c=1,gc=1,sib=0,pm=0,pe=0|p=1,c=1,gc=1==p=1,c=1,gc=1"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t02d_conc_cancel_prod.sdr" -o "$TMP_DIR/t02d_prod_o2$EXE_EXT"
assert_eq "t02d_conc_cancel_parity_o2" "$EXPECTED_T02D_PROD" "$("$TMP_DIR/t02d_prod_o2$EXE_EXT")"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" --dev "$TMP_DIR/t02d_conc_cancel_prod.sdr" -o "$TMP_DIR/t02d_prod_dev$EXE_EXT"
assert_eq "t02d_conc_cancel_parity_dev" "$EXPECTED_T02D_PROD" "$("$TMP_DIR/t02d_prod_dev$EXE_EXT")"

# Deterministic scheduling order probe across seeds and all 7 modes
cat > "$TMP_DIR/t02e_conc_sim_order.sdr" << 'EOF'
use std.str.{intToStr}
use std.conc.{atomicNew, atomicAdd, atomicLoad}
use std.conc.sim.{Conc, runConcSim}

def exactOrder(seed: Int): String = {
    let s1 = atomicNew(0);
    let s2 = atomicNew(0);
    let s3 = atomicNew(0);
    let s4 = atomicNew(0);
    let tick = atomicNew(0);
    runConcSim(seed, () -> {
        Conc.spawn(() -> { Conc.yield(); let _ = atomicAdd(s1, atomicAdd(tick, 1) + 1); () });
        Conc.spawn(() -> { Conc.yield(); let _ = atomicAdd(s2, atomicAdd(tick, 1) + 1); () });
        Conc.spawn(() -> { Conc.yield(); let _ = atomicAdd(s3, atomicAdd(tick, 1) + 1); () });
        Conc.spawn(() -> { Conc.yield(); let _ = atomicAdd(s4, atomicAdd(tick, 1) + 1); () });
        ()
    });
    intToStr(atomicLoad(s1)) + intToStr(atomicLoad(s2)) + intToStr(atomicLoad(s3)) + intToStr(atomicLoad(s4))
}

def main(): Void = {
    let o42a = exactOrder(42);
    let o42b = exactOrder(42);
    let o99 = exactOrder(99);
    let om1 = exactOrder(-1);
    printLn(o42a + ":" + (if (o42a == o42b) "same" else "diff") + ":" + o99 + ":" + (if (o42a != o99) "varied" else "same") + ":" + om1)
}
EOF
EXPECTED_T02E="$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/t02e_conc_sim_order.sdr")"
case "$EXPECTED_T02E" in
    *:same:*:varied:*) ;;
    *)
        echo "FAIL [t02e_conc_sim_order_check]: unexpected order output '$EXPECTED_T02E'" >&2
        exit 1
        ;;
esac
run_all_5_modes "t02e_conc_sim_order" "$TMP_DIR/t02e_conc_sim_order.sdr" "$EXPECTED_T02E"

# `Conc.spawn` must statically reject `!Send` closures (capturing `Cell` or `Resume`)
cat > "$TMP_DIR/t02c_conc_spawn_cell_reject.sdr" << 'EOF'
use std.conc.sim.{Conc, runConcSim}
def main(): Void = {
    let localCell = cell 0;
    runConcSim(1, () -> Conc.spawn(() -> { localCell <- @localCell + 1 }))
}
EOF
set +e
cell_out="$("$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/t02c_conc_spawn_cell_reject.sdr" 2>&1)"
cell_rc=$?
set -e
if [ "$cell_rc" -eq 0 ] || ! printf '%s\n' "$cell_out" | grep -Eq "Send|!Send|Cell"; then
    echo "FAIL [t02c_conc_spawn_cell_reject]: expected !Send rejection for Cell in Conc.spawn (rc=$cell_rc, out=$cell_out)" >&2
    exit 1
fi
echo "PASS [t02c_conc_spawn_cell_reject]"
PASS=$((PASS + 1))

# Demand-driven effect gating: pure program importing `std.conc` without using `Conc` emits ZERO effect IR
cat > "$TMP_DIR/t02d_pure_conc_zero_eff.sdr" << 'EOF'
use std.str.{intToStr}
use std.conc.{atomicNew, atomicAdd, atomicLoad}
def main(): Void = {
    let a = atomicNew(40);
    let _ = atomicAdd(a, 2);
    printLn(intToStr(atomicLoad(a)))
}
EOF
run_all_5_modes "t02d_pure_conc_zero_eff" "$TMP_DIR/t02d_pure_conc_zero_eff.sdr" "42"
for tgt in js wasm-gc; do
    ext="mjs"
    if [ "$tgt" = "wasm-gc" ]; then ext="wasm"; fi
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target "$tgt" -O2 --dump-core "$TMP_DIR/t02d_${tgt}.core" "$TMP_DIR/t02d_pure_conc_zero_eff.sdr" -o "$TMP_DIR/t02d_${tgt}.${ext}"
    if grep -Fq '$EffCpsStep' "$TMP_DIR/t02d_${tgt}.core" || grep -Fq '$EffRes' "$TMP_DIR/t02d_${tgt}.core" || grep -Fq '$EffRec$' "$TMP_DIR/t02d_${tgt}.core"; then
        echo "FAIL [t02d_pure_conc_zero_eff_${tgt}]: unexpected effect symbols when importing std.conc purely" >&2
        exit 1
    fi
done
echo "PASS [t02d_pure_conc_zero_eff_core]"
PASS=$((PASS + 1))

# ============================================================================
# 3. LSP Support for Algebraic Effects (`sidra lsp`)
# ============================================================================

"$PYTHON" - "$ABS_SIDRA_BIN" "$TMP_DIR" << 'PYEOF'
import json, os, subprocess, sys, threading

sidra_bin, tmp_dir = sys.argv[1], sys.argv[2]
proj_dir = os.path.join(tmp_dir, "lsp_eff_proj")
os.makedirs(proj_dir, exist_ok=True)
src_path = os.path.join(proj_dir, "main.sdr")
src_text = """/// Counter state effect.
pub effect Counter {
    /// Get current value.
    def get(): Int,
    /// Set current value.
    def put(v: Int): Void,
}

pub def bump(): Int / Counter = {
    let x = Counter.get();
    Counter.put(x + 1);
    x
}

pub def runAll(): Int =
    match bump() {
        v -> v,
        effect Counter.get(), k -> resumeWith(k, 41),
        effect Counter.put(_), k -> resumeWith(k, ()),
    }

pub def compProbe(): Int / Counter = Counter.
"""
valid_text = src_text.replace("pub def compProbe(): Int / Counter = Counter.\n", "")
bad_eff_text = valid_text + "\npub def badUnhandled(): Int = Counter.get()\n"
with open(src_path, "w", encoding="utf-8") as f:
    f.write(valid_text)

uri = "file://" + os.path.abspath(src_path)
proc = subprocess.Popen(
    [sidra_bin, "lsp"],
    stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    cwd=proj_dir,
)
stderr_buf = []
def drain():
    while True:
        b = proc.stderr.read(4096)
        if not b:
            break
        stderr_buf.append(b)
t = threading.Thread(target=drain, daemon=True)
t.start()

req_id = 0
last_diags = []

def send(obj):
    data = json.dumps(obj).encode("utf-8")
    proc.stdin.write(f"Content-Length: {len(data)}\r\n\r\n".encode("ascii") + data)
    proc.stdin.flush()

def read_msg():
    clen = None
    while True:
        line = proc.stdout.readline()
        if not line:
            raise RuntimeError(f"LSP EOF: {b''.join(stderr_buf)!r}")
        s = line.decode("ascii").strip()
        if s == "":
            if clen is not None:
                break
            continue
        if ":" in s:
            k, v = s.split(":", 1)
            if k.strip().lower() == "content-length":
                clen = int(v.strip())
    return json.loads(proc.stdout.read(clen).decode("utf-8"))

def request(method, params=None):
    global req_id, last_diags
    req_id += 1
    msg = {"jsonrpc": "2.0", "id": req_id, "method": method}
    if params is not None:
        msg["params"] = params
    send(msg)
    while True:
        r = read_msg()
        if r.get("method") == "textDocument/publishDiagnostics":
            last_diags = r.get("params", {}).get("diagnostics", [])
        if r.get("id") == req_id:
            return r

def pos_of(text, needle, col_offset=0):
    idx = text.index(needle) + col_offset
    line = text[:idx].count("\n")
    last_nl = text.rfind("\n", 0, idx)
    col = idx if last_nl < 0 else idx - last_nl - 1
    return {"line": line, "character": col}

try:
    request("initialize", {"processId": None, "rootUri": "file://" + os.path.abspath(proj_dir), "capabilities": {}})
    send({"jsonrpc": "2.0", "method": "initialized", "params": {}})
    send({
        "jsonrpc": "2.0", "method": "textDocument/didOpen",
        "params": {"textDocument": {"uri": uri, "languageId": "sidra", "version": 1, "text": valid_text}},
    })

    # 1. documentSymbol: Counter has children [get, put]
    sym_resp = request("textDocument/documentSymbol", {"textDocument": {"uri": uri}})
    syms = sym_resp.get("result") or []
    counter_syms = [s for s in syms if s.get("name") == "Counter"]
    assert counter_syms, f"Counter missing from documentSymbol: {syms}"
    child_names = [c.get("name") for c in counter_syms[0].get("children", [])]
    assert "get" in child_names and "put" in child_names, f"Counter op children missing: {child_names}"

    # 2. hover on bump() call site inside `match bump()` shows effect row `/ Counter`
    hov_bump = request("textDocument/hover", {"textDocument": {"uri": uri}, "position": pos_of(valid_text, "match bump()", len("match "))})
    hov_bump_val = (hov_bump.get("result") or {}).get("contents", {}).get("value", "")
    assert "Counter" in hov_bump_val, f"Expected Counter in bump hover: {hov_bump_val!r}"

    # 3. hover on `k` inside `resumeWith(k, 41)` shows `Resume`
    hov_k = request("textDocument/hover", {"textDocument": {"uri": uri}, "position": pos_of(valid_text, "resumeWith(k, 41)", 11)})
    hov_k_val = (hov_k.get("result") or {}).get("contents", {}).get("value", "")
    assert "Resume" in hov_k_val, f"Expected Resume in k hover: {hov_k_val!r}"

    # 4. hover on `get` in `effect Counter.get(), k ->`
    hov_arm_op = request("textDocument/hover", {"textDocument": {"uri": uri}, "position": pos_of(valid_text, "effect Counter.get()", 16)})
    hov_arm_val = (hov_arm_op.get("result") or {}).get("contents", {}).get("value", "")
    assert "def get" in hov_arm_val, f"Expected 'def get' in arm op hover: {hov_arm_val!r}"

    # 5. definition on `Counter.get()` jumps to `def get(): Int`
    def_call = request("textDocument/definition", {"textDocument": {"uri": uri}, "position": pos_of(valid_text, "Counter.get()", 9)})
    def_line = (def_call.get("result") or {}).get("range", {}).get("start", {}).get("line", -1)
    expected_get_line = valid_text[:valid_text.index("def get(): Int")].count("\n")
    assert def_line == expected_get_line, f"Expected def line {expected_get_line}, got {def_call}"

    # 6. references on `, k` finds both decl and use in `resumeWith(k, 41)`
    refs_k = request("textDocument/references", {
        "textDocument": {"uri": uri},
        "position": pos_of(valid_text, "resumeWith(k, 41)", 11),
        "context": {"includeDeclaration": True},
    })
    ref_list = refs_k.get("result") or []
    assert len(ref_list) >= 2, f"Expected >=2 references for k, got {ref_list}"

    # 7. dot-completion after `Counter.` returns `get` and `put`
    send({
        "jsonrpc": "2.0", "method": "textDocument/didChange",
        "params": {
            "textDocument": {"uri": uri, "version": 2},
            "contentChanges": [{"text": src_text}],
        },
    })
    comp_resp = request("textDocument/completion", {"textDocument": {"uri": uri}, "position": pos_of(src_text, "Counter.\n", len("Counter."))})
    comp_items = (comp_resp.get("result") or {}).get("items", [])
    comp_labels = [it.get("label") for it in comp_items]
    assert "get" in comp_labels and "put" in comp_labels, f"Expected get & put in Counter. completion: {comp_labels}"

    # 8. publishDiagnostics reports unhandled effect diagnostic cleanly
    last_diags = []
    send({
        "jsonrpc": "2.0", "method": "textDocument/didChange",
        "params": {
            "textDocument": {"uri": uri, "version": 3},
            "contentChanges": [{"text": bad_eff_text}],
        },
    })
    request("textDocument/documentSymbol", {"textDocument": {"uri": uri}})
    assert any("Counter" in d.get("message", "") or "effect" in d.get("message", "").lower() for d in last_diags), f"Expected unhandled effect diagnostic, got {last_diags}"

    def loc_key(loc):
        r = loc["range"]
        return (r["start"]["line"], r["start"]["character"], r["end"]["character"])

    def edit_keys(ren_res):
        changes = (ren_res or {}).get("changes") or {}
        edits = changes.get(uri) or []
        return sorted((e["range"]["start"]["line"], e["range"]["start"]["character"], e["range"]["end"]["character"]) for e in edits)

    def tok_key(txt, needle, sub_offset, sub_len):
        p = pos_of(txt, needle, sub_offset)
        return (p["line"], p["character"], p["character"] + sub_len)

    # 9. P1-2 regression: bare `def get()` vs `Counter.get` in BOTH declaration orders
    bare_part = "\ndef get(): Int = 5\ndef pure(): Int = get()\n"
    order_a = valid_text + bare_part
    order_b = bare_part.lstrip("\n") + "\n" + valid_text
    for idx, txt in enumerate([order_a, order_b]):
        send({
            "jsonrpc": "2.0", "method": "textDocument/didChange",
            "params": {"textDocument": {"uri": uri, "version": 10 + idx}, "contentChanges": [{"text": txt}]},
        })
        p_bare = pos_of(txt, "= get()", 3)
        p_eff = pos_of(txt, "Counter.get()", 9)
        bare_def_line = txt[:txt.index("def get(): Int = 5")].count("\n")
        eff_def_line = txt[:txt.index("def get(): Int,")].count("\n")

        # Bare `get()` definition, hover, references, rename must target ONLY plain `def get()`
        r_def = request("textDocument/definition", {"textDocument": {"uri": uri}, "position": p_bare}).get("result") or {}
        assert r_def.get("range", {}).get("start", {}).get("line") == bare_def_line, f"order={idx} bare def: {r_def}"

        r_hov = (request("textDocument/hover", {"textDocument": {"uri": uri}, "position": p_bare}).get("result") or {}).get("contents", {}).get("value", "")
        assert "get: () -> Int" in r_hov and "Counter state effect." not in r_hov, f"order={idx} bare hover: {r_hov!r}"

        expected_bare_locs = sorted([
            tok_key(txt, "def get(): Int = 5", 4, 3),
            tok_key(txt, "= get()", 2, 3),
        ])
        r_refs = request("textDocument/references", {"textDocument": {"uri": uri}, "position": p_bare, "context": {"includeDeclaration": True}}).get("result") or []
        assert sorted(loc_key(x) for x in r_refs) == expected_bare_locs, f"order={idx} bare refs: {r_refs} vs {expected_bare_locs}"
        r_ren = request("textDocument/rename", {"textDocument": {"uri": uri}, "position": p_bare, "newName": "plainGet"}).get("result")
        assert edit_keys(r_ren) == expected_bare_locs, f"order={idx} bare rename: {r_ren} vs {expected_bare_locs}"

        # Qualified `Counter.get()` must target ONLY `Counter.get` (never bare `get()`)
        e_def = request("textDocument/definition", {"textDocument": {"uri": uri}, "position": p_eff}).get("result") or {}
        assert e_def.get("range", {}).get("start", {}).get("line") == eff_def_line, f"order={idx} eff def: {e_def}"
        expected_eff_locs = sorted([
            tok_key(txt, "def get(): Int,", 4, 3),
            tok_key(txt, "Counter.get()", 8, 3),
            tok_key(txt, "effect Counter.get()", 15, 3),
        ])
        e_refs = request("textDocument/references", {"textDocument": {"uri": uri}, "position": p_eff, "context": {"includeDeclaration": True}}).get("result") or []
        assert sorted(loc_key(x) for x in e_refs) == expected_eff_locs, f"order={idx} eff refs: {e_refs} vs {expected_eff_locs}"
        e_ren = request("textDocument/rename", {"textDocument": {"uri": uri}, "position": p_eff, "newName": "readValue"}).get("result")
        assert edit_keys(e_ren) == expected_eff_locs, f"order={idx} eff rename: {e_ren} vs {expected_eff_locs}"

    # 10. P1-3 regression: `effect A.read()` and `effect B.read()` in the same `match`, BOTH arm orders
    same_op_ab = """effect A { def read(): Int }
effect B { def read(): Int }
def f(): Int / {A, B} = A.read() + B.read()
def g(): Int = match f() {
    effect A.read() -> resume(1),
    effect B.read() -> resume(2),
}
"""
    same_op_ba = """effect A { def read(): Int }
effect B { def read(): Int }
def f(): Int / {A, B} = A.read() + B.read()
def g(): Int = match f() {
    effect B.read() -> resume(2),
    effect A.read() -> resume(1),
}
"""
    for idx, txt in enumerate([same_op_ab, same_op_ba]):
        send({
            "jsonrpc": "2.0", "method": "textDocument/didChange",
            "params": {"textDocument": {"uri": uri, "version": 20 + idx}, "contentChanges": [{"text": txt}]},
        })
        expected_a = sorted([
            tok_key(txt, "effect A { def read(): Int }", len("effect A { def "), 4),
            tok_key(txt, "A.read()", 2, 4),
            tok_key(txt, "effect A.read()", len("effect A."), 4),
        ])
        expected_b = sorted([
            tok_key(txt, "effect B { def read(): Int }", len("effect B { def "), 4),
            tok_key(txt, "B.read()", 2, 4),
            tok_key(txt, "effect B.read()", len("effect B."), 4),
        ])
        for label, needle, offset, exp_line, exp_locs in [
            ("arm_B", "effect B.read()", len("effect B.") + 1, 1, expected_b),
            ("arm_A", "effect A.read()", len("effect A.") + 1, 0, expected_a),
            ("call_B", "B.read()", 3, 1, expected_b),
            ("call_A", "A.read()", 3, 0, expected_a),
        ]:
            p = pos_of(txt, needle, offset)
            d_res = request("textDocument/definition", {"textDocument": {"uri": uri}, "position": p}).get("result") or {}
            assert d_res.get("range", {}).get("start", {}).get("line") == exp_line, f"order={idx} {label} def: {d_res}"
            rf_res = request("textDocument/references", {"textDocument": {"uri": uri}, "position": p, "context": {"includeDeclaration": True}}).get("result") or []
            assert sorted(loc_key(x) for x in rf_res) == exp_locs, f"order={idx} {label} refs: {rf_res} vs {exp_locs}"
            rn_res = request("textDocument/rename", {"textDocument": {"uri": uri}, "position": p, "newName": "readVal"}).get("result")
            assert edit_keys(rn_res) == exp_locs, f"order={idx} {label} rename: {rn_res} vs {exp_locs}"

    # 11. P1-3 R2 regression: continuation binder shares the exact same name as effect op (`effect B.read(), read -> resumeWith(read, 2)`)
    cont_same_txt = """effect A { def read(): Int }
effect B { def read(): Int }
def f(): Int / {A, B} = A.read() + B.read()
def g(): Int = match f() {
    effect A.read() -> resume(1),
    effect B.read(), read -> resumeWith(read, 2),
}
"""
    send({
        "jsonrpc": "2.0", "method": "textDocument/didChange",
        "params": {"textDocument": {"uri": uri, "version": 30}, "contentChanges": [{"text": cont_same_txt}]},
    })
    exp_op_b = sorted([
        tok_key(cont_same_txt, "effect B { def read(): Int }", len("effect B { def "), 4),
        tok_key(cont_same_txt, "B.read()", 2, 4),
        tok_key(cont_same_txt, "effect B.read(),", len("effect B."), 4),
    ])
    exp_cont = sorted([
        tok_key(cont_same_txt, ", read ->", 2, 4),
        tok_key(cont_same_txt, "resumeWith(read, 2)", len("resumeWith("), 4),
    ])
    cont_decl_line = cont_same_txt[:cont_same_txt.index(", read ->")].count("\n")
    cont_decl_col = tok_key(cont_same_txt, ", read ->", 2, 4)[1]

    def apply_edits(txt, ren_res):
        lines = txt.splitlines(keepends=True)
        offsets = [0]
        for ln in lines:
            offsets.append(offsets[-1] + len(ln))
        edits = sorted(
            ((ren_res or {}).get("changes") or {}).get(uri) or [],
            key=lambda e: (e["range"]["start"]["line"], e["range"]["start"]["character"]),
            reverse=True,
        )
        out = txt
        for e in edits:
            s = offsets[e["range"]["start"]["line"]] + e["range"]["start"]["character"]
            t = offsets[e["range"]["end"]["line"]] + e["range"]["end"]["character"]
            out = out[:s] + e["newText"] + out[t:]
        return out

    for label, needle, offset, exp_line, exp_col, exp_locs, new_nm in [
        ("call_B", "B.read()", 3, 1, None, exp_op_b, "readVal"),
        ("arm_B", "effect B.read(),", len("effect B.") + 1, 1, None, exp_op_b, "readVal"),
        ("cont_decl", ", read ->", 3, cont_decl_line, cont_decl_col, exp_cont, "kCont"),
        ("cont_use", "resumeWith(read, 2)", len("resumeWith(") + 1, cont_decl_line, cont_decl_col, exp_cont, "kCont"),
    ]:
        p = pos_of(cont_same_txt, needle, offset)
        d_res = request("textDocument/definition", {"textDocument": {"uri": uri}, "position": p}).get("result") or {}
        if label != "cont_decl":
            assert d_res.get("range", {}).get("start", {}).get("line") == exp_line, f"{label} def: {d_res}"
            if exp_col is not None:
                assert d_res.get("range", {}).get("start", {}).get("character") == exp_col, f"{label} def col: {d_res}"
        rf_res = request("textDocument/references", {"textDocument": {"uri": uri}, "position": p, "context": {"includeDeclaration": True}}).get("result") or []
        assert sorted(loc_key(x) for x in rf_res) == exp_locs, f"{label} refs: {rf_res} vs {exp_locs}"
        rn_res = request("textDocument/rename", {"textDocument": {"uri": uri}, "position": p, "newName": new_nm}).get("result")
        assert edit_keys(rn_res) == exp_locs, f"{label} rename: {rn_res} vs {exp_locs}"
        renamed_path = os.path.join(proj_dir, f"renamed_{label}.sdr")
        with open(renamed_path, "w", encoding="utf-8") as rf:
            rf.write(apply_edits(cont_same_txt, rn_res))
        chk = subprocess.run([sidra_bin, "check", "--no-project", "--no-cache", renamed_path], capture_output=True, text=True)
        assert chk.returncode == 0, f"{label} renamed file failed sidra check: {chk.stdout}{chk.stderr}"

    # 12. P1-3 R3 regression: comments containing parens/apostrophes/dots inside effect arm headers
    # (must reuse compiler lexer `tokenize`, never confuse comments with code)
    note_txt = """effect A { def read(): Int }
effect B { def read(): Int }
def f(): Int / {A, B} = A.read() + B.read()
def g(): Int = match f() {
    effect A.read() -> resume(1),
    effect /* fallback for read() */ B.read(), k -> resumeWith(k, 2),
}
"""
    send({
        "jsonrpc": "2.0", "method": "textDocument/didChange",
        "params": {"textDocument": {"uri": uri, "version": 31}, "contentChanges": [{"text": note_txt}]},
    })
    exp_note_b = sorted([
        tok_key(note_txt, "effect B { def read(): Int }", len("effect B { def "), 4),
        tok_key(note_txt, "B.read()", 2, 4),
        tok_key(note_txt, "*/ B.read(),", len("*/ B."), 4),
    ])
    for label, needle, offset in [
        ("note_call_B", "B.read()", 3),
        ("note_arm_B", "*/ B.read(),", len("*/ B.") + 1),
    ]:
        p = pos_of(note_txt, needle, offset)
        rn_res = request("textDocument/rename", {"textDocument": {"uri": uri}, "position": p, "newName": "readVal"}).get("result")
        assert edit_keys(rn_res) == exp_note_b, f"{label} rename: {rn_res} vs {exp_note_b}"
        rpath = os.path.join(proj_dir, f"renamed_{label}.sdr")
        with open(rpath, "w", encoding="utf-8") as rf:
            rf.write(apply_edits(note_txt, rn_res))
        chk = subprocess.run([sidra_bin, "check", "--no-project", "--no-cache", rpath], capture_output=True, text=True)
        assert chk.returncode == 0, f"{label} renamed file failed sidra check: {chk.stdout}{chk.stderr}"

    cmt_txt = """effect A { def read(): Int }
effect B { def read(): Int }
def f(): Int / {A, B} = A.read() + B.read()
def g(): Int = match f() {
    effect A.read() -> resume(1),
    effect B./* dot */read(/* don't block */) /* read */, read -> resumeWith(read, 2),
}
"""
    send({
        "jsonrpc": "2.0", "method": "textDocument/didChange",
        "params": {"textDocument": {"uri": uri, "version": 32}, "contentChanges": [{"text": cmt_txt}]},
    })
    exp_cmt_b = sorted([
        tok_key(cmt_txt, "effect B { def read(): Int }", len("effect B { def "), 4),
        tok_key(cmt_txt, "B.read()", 2, 4),
        tok_key(cmt_txt, "/* dot */read(", len("/* dot */"), 4),
    ])
    exp_cmt_cont = sorted([
        tok_key(cmt_txt, ", read ->", 2, 4),
        tok_key(cmt_txt, "resumeWith(read, 2)", len("resumeWith("), 4),
    ])
    for label, needle, offset, exp_locs, new_nm in [
        ("cmt_call_B", "B.read()", 3, exp_cmt_b, "readVal"),
        ("cmt_arm_B", "/* dot */read(", len("/* dot */") + 1, exp_cmt_b, "readVal"),
        ("cmt_cont_decl", ", read ->", 3, exp_cmt_cont, "kCont"),
        ("cmt_cont_use", "resumeWith(read, 2)", len("resumeWith(") + 1, exp_cmt_cont, "kCont"),
    ]:
        p = pos_of(cmt_txt, needle, offset)
        rf_res = request("textDocument/references", {"textDocument": {"uri": uri}, "position": p, "context": {"includeDeclaration": True}}).get("result") or []
        assert sorted(loc_key(x) for x in rf_res) == exp_locs, f"{label} refs: {rf_res} vs {exp_locs}"
        rn_res = request("textDocument/rename", {"textDocument": {"uri": uri}, "position": p, "newName": new_nm}).get("result")
        assert edit_keys(rn_res) == exp_locs, f"{label} rename: {rn_res} vs {exp_locs}"
        rpath = os.path.join(proj_dir, f"renamed_{label}.sdr")
        with open(rpath, "w", encoding="utf-8") as rf:
            rf.write(apply_edits(cmt_txt, rn_res))
        chk = subprocess.run([sidra_bin, "check", "--no-project", "--no-cache", rpath], capture_output=True, text=True)
        assert chk.returncode == 0, f"{label} renamed file failed sidra check: {chk.stdout}{chk.stderr}"

    # 13. Cursor boundary regression: first char `r` (offset 0) vs second char `e` (offset 1) of `B.read`
    # with an ordinary top-level `def read()` in scope must both resolve strictly to `B.read` (never `def read()`)
    edge_txt = """effect A { def read(): Int }
effect B { def read(): Int }
def f(): Int / {A, B} = A.read() + B.read()
def g(): Int = match f() {
    effect A.read() -> resume(1),
    effect B.read(), k -> resumeWith(k, 2),
}
def read(): Int = 9
def callPlain(): Int = read()
"""
    send({
        "jsonrpc": "2.0", "method": "textDocument/didChange",
        "params": {"textDocument": {"uri": uri, "version": 33}, "contentChanges": [{"text": edge_txt}]},
    })
    exp_edge_b = sorted([
        tok_key(edge_txt, "effect B { def read(): Int }", len("effect B { def "), 4),
        tok_key(edge_txt, "B.read()", 2, 4),
        tok_key(edge_txt, "effect B.read(),", len("effect B."), 4),
    ])
    exp_edge_plain = sorted([
        tok_key(edge_txt, "def read(): Int = 9", 4, 4),
        tok_key(edge_txt, "= read()", 2, 4),
    ])
    for label, needle, offset, exp_line, exp_locs in [
        ("arm_B_first_char_r", "effect B.read(),", len("effect B."), 1, exp_edge_b),
        ("arm_B_second_char_e", "effect B.read(),", len("effect B.") + 1, 1, exp_edge_b),
        ("arm_B_eff_first_char_B", "effect B.read(),", len("effect "), 1, None),
        ("plain_read_first_char_r", "= read()", 2, 7, exp_edge_plain),
    ]:
        p = pos_of(edge_txt, needle, offset)
        d_res = request("textDocument/definition", {"textDocument": {"uri": uri}, "position": p}).get("result") or {}
        assert d_res.get("range", {}).get("start", {}).get("line") == exp_line, f"{label} def: {d_res}"
        if exp_locs is not None:
            rf_res = request("textDocument/references", {"textDocument": {"uri": uri}, "position": p, "context": {"includeDeclaration": True}}).get("result") or []
            assert sorted(loc_key(x) for x in rf_res) == exp_locs, f"{label} refs: {rf_res} vs {exp_locs}"
            rn_res = request("textDocument/rename", {"textDocument": {"uri": uri}, "position": p, "newName": "readVal"}).get("result")
            assert edit_keys(rn_res) == exp_locs, f"{label} rename: {rn_res} vs {exp_locs}"

    request("shutdown")
    send({"jsonrpc": "2.0", "method": "exit"})
    proc.wait(timeout=10)
finally:
    if proc.poll() is None:
        proc.kill()
print("LSP_EFF_OK")
PYEOF
echo "PASS [t03_lsp_effects]"
PASS=$((PASS + 1))

# ============================================================================
# 4. 5 Pre-Round-1 Compiler Invariants (`std.eff` + `std.conc`)
# ============================================================================

# Invariant 1: Order independence (swapped effect rows & arms with `std.eff`)
cat > "$TMP_DIR/t04a_ord1.sdr" << 'EOF'
use std.str.{intToStr, strJoin}
use std.list.{listMap}
use std.eff.{State, Yield, runState, takeYield, modifyState}
def work(): Void / {State Int, Yield Int} = {
    let a = State.get();
    Yield.yield(a);
    modifyState(n -> n + 5);
    Yield.yield(State.get())
}
def main(): Void = {
    let (ys, st) = runState(10, () -> takeYield(2, () -> work()));
    printLn(strJoin(listMap(ys, intToStr), ",") + "|" + intToStr(st))
}
EOF
cat > "$TMP_DIR/t04a_ord2.sdr" << 'EOF'
use std.str.{intToStr, strJoin}
use std.list.{listMap}
use std.eff.{State, Yield, runState, takeYield, modifyState}
def work(): Void / {Yield Int, State Int} = {
    let a = State.get();
    Yield.yield(a);
    modifyState(n -> n + 5);
    Yield.yield(State.get())
}
def main(): Void = {
    let (ys, st) = runState(10, () -> takeYield(2, () -> work()));
    printLn(strJoin(listMap(ys, intToStr), ",") + "|" + intToStr(st))
}
EOF
run_all_5_modes "t04a_ord1" "$TMP_DIR/t04a_ord1.sdr" "10,15|15"
run_all_5_modes "t04a_ord2" "$TMP_DIR/t04a_ord2.sdr" "10,15|15"

# Invariant 2: Deep diamond DAG sharing across `std.eff` combinators
cat > "$TMP_DIR/t04b_dag.sdr" << 'EOF'
use std.str.{intToStr}
use std.eff.{State, Ask, runState, runAsk, modifyState}
def s0(x: Int): Int / {State Int, Ask Int} = { modifyState(v -> v + x); State.get() + Ask.ask() }
def s1(x: Int): Int / {State Int, Ask Int} = s0(x) + s0(x)
def s2(x: Int): Int / {State Int, Ask Int} = s1(x) + s1(x)
def s3(x: Int): Int / {State Int, Ask Int} = s2(x) + s2(x)
def main(): Void = {
    let (res, fin) = runAsk(2, () -> runState(0, () -> s3(1)));
    printLn(intToStr(res) + ":" + intToStr(fin))
}
EOF
run_all_5_modes "t04b_dag" "$TMP_DIR/t04b_dag.sdr" "52:8"

# Invariant 3: User shadowing of `std.eff.State` / `resume` + `!Send (Resume)` in `Conc.spawn`
cat > "$TMP_DIR/t04c_shadow.sdr" << 'EOF'
use std.str.{intToStr}
effect State { def get(): Int }
def resumeWith(x: Int, y: Int): Int = x * 100 + y
def main(): Void = {
    let a = resumeWith(6, 7);
    let b = match State.get() {
        effect State.get() -> 42,
    };
    printLn(intToStr(a) + ":" + intToStr(b))
}
EOF
run_all_5_modes "t04c_shadow" "$TMP_DIR/t04c_shadow.sdr" "607:42"

cat > "$TMP_DIR/t04c_not_send_resume.sdr" << 'EOF'
use std.conc.sim.{Conc, runConcSim}
effect Yield { def y(): Void }
def main(): Void = {
    runConcSim(1, () ->
        match Yield.y() {
            () -> (),
            effect Yield.y(), k -> Conc.spawn(() -> resumeWith(k, ())),
        }
    )
}
EOF
set +e
ns_out="$("$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/t04c_not_send_resume.sdr" 2>&1)"
ns_rc=$?
set -e
if [ "$ns_rc" -eq 0 ] || ! printf '%s\n' "$ns_out" | grep -Eq "Send|!Send|Resume"; then
    echo "FAIL [t04c_not_send_resume]: expected !Send rejection for Resume in Conc.spawn (rc=$ns_rc, out=$ns_out)" >&2
    exit 1
fi
echo "PASS [t04c_not_send_resume]"
PASS=$((PASS + 1))

# Invariant 4: Multi-module `SIDRA_JOBS=1` vs `4` + `SIDRA_CACHE_STATS=1` `.sdri` hit with `std.eff` + `std.conc`
mkdir -p "$TMP_DIR/inv4/src"
cat > "$TMP_DIR/inv4/sidra.toml" << 'EOF'
name = "inv4_pr4b"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TMP_DIR/inv4/src/worker.sdr" << 'EOF'
use std.eff.{State, Yield, modifyState}
use std.conc.sim.{Conc}
pub def genAndTick(): Void / {State Int, Yield Int, Conc} = {
    Conc.sleepMs(10);
    modifyState(n -> n + 1);
    Yield.yield(State.get() + Conc.nowMs());
    Conc.yield();
    modifyState(n -> n + 2);
    Yield.yield(State.get() + Conc.nowMs())
}
EOF
cat > "$TMP_DIR/inv4/src/main.sdr" << 'EOF'
use std.str.{intToStr, strJoin}
use std.list.{listMap}
use std.eff.{runState, takeYield}
use std.conc.sim.{runConcSim}
use worker.genAndTick
def main(): Void = {
    let (ys, st) = runConcSim(13, () -> runState(5, () -> takeYield(2, () -> genAndTick())));
    printLn(strJoin(listMap(ys, intToStr), ",") + "|" + intToStr(st))
}
EOF
(cd "$TMP_DIR/inv4" && SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" SIDRA_JOBS=1 "$ABS_SIDRA_BIN" check --no-cache >/dev/null)
(cd "$TMP_DIR/inv4" && SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" SIDRA_JOBS=4 "$ABS_SIDRA_BIN" check --no-cache >/dev/null)
inv4_miss="$(cd "$TMP_DIR/inv4" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" SIDRA_JOBS=4 "$ABS_SIDRA_BIN" check 2>&1)"
inv4_hit="$(cd "$TMP_DIR/inv4" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" SIDRA_JOBS=4 "$ABS_SIDRA_BIN" check 2>&1)"
if ! printf '%s\n' "$inv4_miss" | grep -Fq "check=miss" || ! printf '%s\n' "$inv4_hit" | grep -Fq "check=hit"; then
    echo "FAIL [t04d_inv4_cache_stats_warm]: expected check=miss then check=hit (miss=$inv4_miss, hit=$inv4_hit)" >&2
    exit 1
fi
(cd "$TMP_DIR/inv4" && SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/inv4_nat$EXE_EXT")
assert_eq "t04d_inv4_native" "16,18|8" "$("$TMP_DIR/inv4_nat$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    (cd "$TMP_DIR/inv4" && SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" "$ABS_SIDRA_BIN" build --target js -O2 -o "$TMP_DIR/inv4_js.mjs")
    assert_eq "t04d_inv4_js" "16,18|8" "$(node "$TMP_DIR/inv4_js.mjs")"
    (cd "$TMP_DIR/inv4" && SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" "$ABS_SIDRA_BIN" build --target wasm-gc -O2 -o "$TMP_DIR/inv4_wgc.wasm")
    assert_eq "t04d_inv4_wgc" "16,18|8" "$(run_wgc "$TMP_DIR/inv4_wgc.wasm" "$TMP_DIR/inv4_wgc.mjs")"
fi
# Dirty entry module after warm `.sdri` cache (worker stays cached via `.sdri`)
cat > "$TMP_DIR/inv4/src/main.sdr" << 'EOF'
use std.str.{intToStr, strJoin}
use std.list.{listMap}
use std.eff.{runState, takeYield}
use std.conc.sim.{runConcSim}
use worker.genAndTick
def main(): Void = {
    let (ys, st) = runConcSim(13, () -> runState(7, () -> takeYield(2, () -> genAndTick())));
    printLn(strJoin(listMap(ys, intToStr), ",") + "|" + intToStr(st))
}
EOF
inv4_sdri="$(cd "$TMP_DIR/inv4" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" SIDRA_JOBS=4 "$ABS_SIDRA_BIN" check 2>&1)"
if ! printf '%s\n' "$inv4_sdri" | grep -Fq "check=sdri_hit"; then
    echo "FAIL [t04d_inv4_cache_stats_sdri]: expected check=sdri_hit on dirty entry module (out=$inv4_sdri)" >&2
    exit 1
fi
echo "PASS [t04d_inv4_cache_stats]"
PASS=$((PASS + 1))
(cd "$TMP_DIR/inv4" && SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/inv4_nat2$EXE_EXT")
assert_eq "t04d_inv4_dirty_native" "18,20|10" "$("$TMP_DIR/inv4_nat2$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    (cd "$TMP_DIR/inv4" && SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" "$ABS_SIDRA_BIN" build --target js -O2 -o "$TMP_DIR/inv4_js2.mjs")
    assert_eq "t04d_inv4_dirty_js" "18,20|10" "$(node "$TMP_DIR/inv4_js2.mjs")"
    (cd "$TMP_DIR/inv4" && SIDRA_CACHE_DIR="$TMP_DIR/inv4_cache" "$ABS_SIDRA_BIN" build --target wasm-gc -O2 -o "$TMP_DIR/inv4_wgc2.wasm")
    assert_eq "t04d_inv4_dirty_wgc" "18,20|10" "$(run_wgc "$TMP_DIR/inv4_wgc2.wasm" "$TMP_DIR/inv4_wgc2.mjs")"
fi

# Invariant 5: `verify` rejects `std.eff` / `effect Conc` calls in `verified def` & proves pure `ensures`
cat > "$TMP_DIR/t04e_verify_reject.sdr" << 'EOF'
use std.eff.{State}
verified def bad(x: Int): Int
    requires x >= 0
= x + State.get()
EOF
set +e
ver_out="$("$ABS_SIDRA_BIN" verify --no-project --no-cache "$TMP_DIR/t04e_verify_reject.sdr" 2>&1)"
ver_rc=$?
set -e
if [ "$ver_rc" -eq 0 ] || ! printf '%s\n' "$ver_out" | grep -Eq "error\[effect\]"; then
    echo "FAIL [t04e_verify_reject]: expected error[effect] (rc=$ver_rc, out=$ver_out)" >&2
    exit 1
fi
echo "PASS [t04e_verify_reject]"
PASS=$((PASS + 1))

if command -v z3 >/dev/null 2>&1; then
    cat > "$TMP_DIR/t04e_verify_pure_ensures.sdr" << 'EOF'
use std.eff.{State, runState}
use std.conc.sim.{Conc, runConcSim}
def clampNonNeg(x: Int): Int
    ensures r -> r >= 0
= if (x >= 0) x else 0
def useEff(): Int = runConcSim(1, () -> { let (v, _) = runState(3, () -> { Conc.yield(); State.get() }); v })
EOF
    ver_ok_out="$("$ABS_SIDRA_BIN" verify --no-project --no-cache --json "$TMP_DIR/t04e_verify_pure_ensures.sdr" 2>&1)"
    if ! printf '%s\n' "$ver_ok_out" | grep -Fq '"proved":1' || ! printf '%s\n' "$ver_ok_out" | grep -Fq '"failed":0'; then
        echo "FAIL [t04e_verify_pure_ensures]: expected pure ensures proved in std.eff/Conc module (out=$ver_ok_out)" >&2
        exit 1
    fi
    echo "PASS [t04e_verify_pure_ensures]"
    PASS=$((PASS + 1))
fi

# ============================================================================
# 5. S0-3 Resource & Cancellation Safety (`withCancel`, `fiberScope`, `runConc`, `withMmap`)
# ============================================================================
cat > "$TMP_DIR/t05_s03_defer_safety.sdr" << 'EOF'
use std.str.{intToStr}
use std.eff.{Fail, runFail, Yield}
use std.conc.{
    fiberSpawn, fiberAwait, fiberYield,
    CancelSource, CancelToken, cancelSourceNew, cancelToken, cancel, cancelClose, isCancelled,
    withCancel, currentCancelToken, isCurrentCancelled,
    fiberScope, scopeSpawn, scopeToken, sleepMsCancel, WaitResult, Completed, Cancelled,
    atomicNew, atomicStore, atomicLoad
}
use std.conc.sim.{Conc, runConc, runConcSim}
use sys.fs.{writeFile, withMmap, mmapLen, mmapByteAt}

extern "gc_collect_major" def gcCollectMajor(): Void

effect InnerYield {
    def step(n: Int): Void,
}

def makeEphemeralCancelledTok(): CancelToken = {
    let s = cancelSourceNew();
    cancel(s);
    cancelToken(s)
}

def suspendUnderEphemeralCancelledTok(): Bool / Yield Int =
    withCancel(makeEphemeralCancelledTok(), () -> {
        Yield.yield(2);
        isCurrentCancelled()
    })

def testWithCancelCrossCont(): String = {
    let f = fiberSpawn(() -> {
        // 1) Discontinuing a suspended `withCancel(b)` inside an active `withCancel(c)` must
        //    keep `c` intact after `tryDiscontinue(k)`, never leak `b` into the handler arm,
        //    and restore `None` after exiting `withCancel(c)`.
        let bSrc = cancelSourceNew();
        let cSrc = cancelSourceNew();
        cancel(cSrc);
        let bTok = cancelToken(bSrc);
        let cTok = cancelToken(cSrc);
        let r1 = match withCancel(bTok, () -> { Yield.yield(1); false }) {
            v -> v,
            effect Yield.yield(_), k -> {
                let noLeak = match currentCancelToken() { None -> true, Some(_) -> false };
                withCancel(cTok, () -> {
                    let before = isCurrentCancelled();
                    let _ = tryDiscontinue(k);
                    let after = isCurrentCancelled();
                    noLeak && before && after
                })
            },
        };
        let out1 = match currentCancelToken() { None -> true, Some(_) -> false };
        cancelClose(bSrc);
        cancelClose(cSrc);

        // 2) Sole GC root & exact token restoration test:
        //    - The suspended continuation's cancelled token has NO CancelSource or CancelToken
        //      live on the outer stack (`SdrEffSeg.cancel_tok` is its sole GC root across two
        //      Major GC cycles while suspended).
        //    - After `resumeWith(k, ())` returns inside `withCancel(c2Tok)`, cancelling `c2Src`
        //      verifies `c2Tok` (not `outer2Tok`) is active; after exiting `withCancel(c2Tok)`,
        //      `!isCurrentCancelled()` followed by cancelling `outer2Src` verifies `outer2Tok`
        //      specifically was restored.
        let outer2Src = cancelSourceNew();
        let c2Src = cancelSourceNew();
        let outer2Tok = cancelToken(outer2Src);
        let c2Tok = cancelToken(c2Src);
        let r2 = withCancel(outer2Tok, () -> {
            let innerOk = match suspendUnderEphemeralCancelledTok() {
                v -> v,
                effect Yield.yield(_), k -> {
                    gcCollectMajor();
                    gcCollectMajor();
                    let outerActive = !isCurrentCancelled();
                    let resumedOk = withCancel(c2Tok, () -> {
                        let kSawEphemeralCancelled = resumeWith(k, ());
                        let c2ActiveBefore = !isCurrentCancelled();
                        cancel(c2Src);
                        let c2CancelledAfter = isCurrentCancelled();
                        kSawEphemeralCancelled && c2ActiveBefore && c2CancelledAfter
                    });
                    outerActive && resumedOk
                },
            };
            let outerStillActiveAfterC2Cancel = !isCurrentCancelled();
            cancel(outer2Src);
            let outerCancelledAfter = isCurrentCancelled();
            innerOk && outerStillActiveAfterC2Cancel && outerCancelledAfter
        });
        let out2 = match currentCancelToken() { None -> true, Some(_) -> false };
        cancelClose(outer2Src);
        cancelClose(c2Src);

        // 3) Nested multi-segment L3 suspension across two distinct `withCancel` scopes:
        //    discontinuing inside `withCancel(d3)` (cancelled) preserves `d3` and restores `None`.
        let b3Src = cancelSourceNew();
        let c3Src = cancelSourceNew();
        let d3Src = cancelSourceNew();
        cancel(d3Src);
        let b3Tok = cancelToken(b3Src);
        let c3Tok = cancelToken(c3Src);
        let d3Tok = cancelToken(d3Src);
        let r3 = match withCancel(b3Tok, () ->
            match withCancel(c3Tok, () -> { Yield.yield(3); false }) {
                v -> v,
                effect InnerYield.step(_), k2 -> resumeWith(k2, ()),
            }
        ) {
            v -> v,
            effect Yield.yield(_), k -> withCancel(d3Tok, () -> {
                let before = isCurrentCancelled();
                let _ = tryDiscontinue(k);
                let after = isCurrentCancelled();
                before && after
            }),
        };
        let out3 = match currentCancelToken() { None -> true, Some(_) -> false };
        cancelClose(b3Src);
        cancelClose(c3Src);
        cancelClose(d3Src);

        (if (r1 && out1) "1" else "0")
            + ":" + (if (r2 && out2) "1" else "0")
            + ":" + (if (r3 && out3) "1" else "0")
    });
    fiberAwait(f)
}

def testWithCancelAbort(): String = {
    let f = fiberSpawn(() -> {
        let outerSrc = cancelSourceNew();
        let innerSrc = cancelSourceNew();
        let outerTok = cancelToken(outerSrc);
        let innerTok = cancelToken(innerSrc);
        cancel(innerSrc);
        let res = withCancel(outerTok, () -> {
            // L2 Fail abort inside inner withCancel must restore outerTok
            let rFail: Result Int String = runFail(() ->
                withCancel(innerTok, () -> Fail.fail("boom"))
            );
            let afterFailCancelled = isCurrentCancelled();
            // L3 discontinue inside inner withCancel must also restore outerTok
            let rDisc: Int = match withCancel(innerTok, () -> { Yield.yield(1); 0 }) {
                v -> v,
                effect Yield.yield(_), _k -> 9,
            };
            let afterDiscCancelled = isCurrentCancelled();
            let hasOuter = match currentCancelToken() { Some(_) -> 1, None -> 0 };
            let fTag = match rFail { Err("boom") -> 1, _ -> 0 };
            intToStr(fTag) + ":" + (if (afterFailCancelled) "1" else "0")
                + ":" + intToStr(rDisc) + ":" + (if (afterDiscCancelled) "1" else "0")
                + ":" + intToStr(hasOuter)
        });
        let outsideHasTok = match currentCancelToken() { Some(_) -> 1, None -> 0 };
        cancelClose(innerSrc);
        cancelClose(outerSrc);
        res + ":" + intToStr(outsideHasTok)
    });
    fiberAwait(f)
}

def testFiberScopeAbort(): String = {
    let f = fiberSpawn(() -> {
        let childStarted = atomicNew(0);
        let childCancelled = atomicNew(0);
        let childDone = atomicNew(0);
        let res: Result Int String = runFail(() ->
            fiberScope(scope -> {
                let tok = scopeToken(scope);
                let _ = scopeSpawn(scope, () -> {
                    atomicStore(childStarted, 1);
                    match sleepMsCancel(60000, tok) {
                        Cancelled -> atomicStore(childCancelled, 1),
                        Completed(_) -> (),
                    };
                    atomicStore(childDone, 1)
                });
                while (atomicLoad(childStarted) == 0) { fiberYield() };
                Fail.fail("scope_abort")
            })
        );
        let errOk = match res { Err("scope_abort") -> 1, _ -> 0 };
        intToStr(errOk) + ":" + intToStr(atomicLoad(childCancelled)) + ":" + intToStr(atomicLoad(childDone))
    });
    fiberAwait(f)
}

def testRunConcAbortParity(useProd: Bool): String = {
    let childStarted = atomicNew(0);
    let childDone = atomicNew(0);
    let flow = () -> {
        Conc.spawn(() -> {
            defer { atomicStore(childDone, 1) };
            atomicStore(childStarted, 1);
            Conc.sleepMs(60000)
        });
        while (atomicLoad(childStarted) == 0) { Conc.yield() };
        Fail.fail("conc_abort")
    };
    let res: Result Int String =
        if (useProd) runFail(() -> runConc(flow))
        else runFail(() -> runConcSim(42, flow));
    let errOk = match res { Err("conc_abort") -> 1, _ -> 0 };
    intToStr(errOk) + ":" + intToStr(atomicLoad(childDone))
}

def testWithMmapAbort(path: String): String = {
    let _ = writeFile(path, "hello-mmap");
    let okLen = match withMmap(path, m -> mmapLen(m) * 1000 + mmapByteAt(m, 0)) {
        Ok(v) -> v,
        Err(_) -> -1,
    };
    let aborts = cell 0;
    let i = cell 0;
    while (@i < 32) {
        let r: Result (Result Int String) String = runFail(() ->
            withMmap(path, m ->
                if (mmapLen(m) > 0) Fail.fail("mmap_fail") else 0
            )
        );
        match r {
            Err("mmap_fail") -> aborts <- @aborts + 1,
            _ -> (),
        };
        i <- @i + 1
    };
    intToStr(okLen) + ":" + intToStr(@aborts)
}

def main(): Void = {
    let p = "__MMAP_TEST_PATH__";
    printLn(
        testWithCancelAbort()
        + "|" + testWithCancelCrossCont()
        + "|" + testFiberScopeAbort()
        + "|" + testRunConcAbortParity(true) + "==" + testRunConcAbortParity(false)
        + "|" + testWithMmapAbort(p)
    )
}
EOF
"$PYTHON" - "$TMP_DIR/t05_s03_defer_safety.sdr" "$TMP_DIR/t05_mmap.bin" << 'PYEOF'
import sys
p, mp = sys.argv[1], sys.argv[2]
s = open(p).read().replace("__MMAP_TEST_PATH__", mp.replace("\\", "\\\\"))
open(p, "w").write(s)
PYEOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t05_s03_defer_safety.sdr" -o "$TMP_DIR/t05_s03_o2$EXE_EXT"
assert_eq "t05_s03_defer_safety_o2" "1:0:9:0:1:0|1:1:1|1:1:1|1:1==1:1|10104:32" "$("$TMP_DIR/t05_s03_o2$EXE_EXT")"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" --dev "$TMP_DIR/t05_s03_defer_safety.sdr" -o "$TMP_DIR/t05_s03_dev$EXE_EXT"
assert_eq "t05_s03_defer_safety_dev" "1:0:9:0:1:0|1:1:1|1:1:1|1:1==1:1|10104:32" "$("$TMP_DIR/t05_s03_dev$EXE_EXT")"

# ============================================================================
# 6. S1-1 Regression: Handler-Scoped Layer Isolation & Zero `$ev$heap$` Degradation
# ============================================================================

# 6a. Same-compilation-unit L1/L2/L3 isolation + LLVM IR zero-`$EffRes` & zero-`$ev$heap$` assertions
cat > "$TMP_DIR/t06a_layer_isolation_ir.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.eff.{State, Ask, Fail, Emit, Yield, runState, runAsk, runFail, forEachEmit, takeYield}
use std.conc.sim.{Conc, runConc, runConcSim}
use std.list.listLen
use std.str.intToStr

effect Reader {
    def ask1(): Int,
    def ask2(): Int,
}

def readTwice(): Int / Reader = Reader.ask1() + Reader.ask2()

def runReaderHO(baseVal: Int, body: () -> Int / Reader): Int = {
    let c1 = cell baseVal;
    let c2 = cell (baseVal + 1);
    match body() {
        effect Reader.ask1() -> resume(@c1),
        effect Reader.ask2() -> resume(@c2),
    }
}

// Positive `$ev$heap$` control: higher-order L1 handler whose body runs inner L3 `Yield` and escapes `Resume`
pub def captureHO(saved: Cell (Option (Resume Void Int Reader)), baseVal: Int): Int =
    runReaderHO(baseVal, () -> match {
        Yield.yield(10);
        5 + readTwice()
    } {
        v -> v,
        effect Yield.yield(_), k -> { saved <- Some(k); 0 },
    })

// Negative `$ev$heap$` control: recursive HOF with pure closure inside L1 `State` handler alongside L3 handlers
def countRecWith(n: Int, f: Int -> Int): Int / State Int =
    if (n <= 0) State.get()
    else {
        State.put(f(State.get()));
        countRecWith(n - 1, f)
    }

pub def testRecStateWithHO(n: Int): Int = {
    let st = cell 0;
    match countRecWith(n, x -> x + 1) {
        effect State.get() -> resume(@st),
        effect State.put(v) -> { st <- v; resume(()) },
    }
}

pub def testHoAsk(x: Int): Int = runAsk(x, () -> Ask.ask() + 42)

// Same effect `State Int` at L1, L2, and L3 sharing `stepState`
def stepState(n: Int): Int / State Int = {
    let cur = State.get();
    State.put(cur + n);
    State.get()
}

pub def testStateL1(n: Int): Int = {
    let (v, _) = runState(10, () -> stepState(n));
    v
}

pub def testStateL2(n: Int): Int = {
    let log = cell 0;
    let st = cell 10;
    let r = match {
        defer { log <- @log + 100 };
        stepState(n)
    } {
        v -> v,
        effect State.get() -> resume(@st),
        effect State.put(v) -> if (v < 0) -99 else { st <- v; resume(()) },
    };
    r + @log
}

pub def testStateL3(n: Int): Int = {
    let st = cell 10;
    match stepState(n) {
        v -> v,
        effect State.get(), k -> resumeWith(k, @st) + 1,
        effect State.put(v), k -> { st <- v; resumeWith(k, ()) + 2 },
    }
}

// Distinct type args: `State String` L2 alongside `State Int` L1
pub def testStateStrL2(): String = {
    let st = cell "init";
    match {
        State.put("bad");
        State.get()
    } {
        v -> v,
        effect State.get() -> resume(@st),
        effect State.put(s) -> if (s == "bad") "aborted" else { st <- s; resume(()) },
    }
}

// Multi-effect L3 handler: `{Yield Int (L3), Ask Int (L1)}`
def yieldWithAsk(): Void / {Yield Int, Ask Int} = {
    let base = Ask.ask();
    Yield.yield(base + 1);
    Yield.yield(base + 2);
    Yield.yield(base + 3)
}

pub def testMultiL3AndL1(): Int = {
    let acc = cell 0;
    match yieldWithAsk() {
        () -> (),
        effect Ask.ask() -> resume(100),
        effect Yield.yield(x), k -> {
            acc <- @acc + x;
            if (x >= 102) discontinue(k) else resumeWith(k, ())
        },
    };
    @acc
}

// Nested same-effect shadowing: L1 `State Int` inside L3 `State Int`
pub def testNestedSameEff(): Int = {
    let outerSt = cell 100;
    match {
        let a = State.get();
        let b = match {
            let x = State.get();
            State.put(x + 5);
            State.get()
        } {
            effect State.get() -> resume(20),
            effect State.put(_) -> resume(()),
        };
        a + b
    } {
        v -> v,
        effect State.get(), k -> resumeWith(k, @outerSt) + 1,
        effect State.put(v), k -> { outerSt <- v; resumeWith(k, ()) },
    }
}

// Production L1 `runConc` alongside L3 `runConcSim`, plus shared closure and `forEachEmit`
def prodOnlyConc(n: Int): Int / Conc = {
    let i = cell 0;
    while (@i < n) { Conc.yield(); i <- @i + 1 };
    @i * 10
}

def emitUnderConc(n: Int): Int / Conc = {
    let sum = cell 0;
    forEachEmit(
        () -> {
            let i = cell 0;
            while (@i < n) { Emit.emit(@i + 1); i <- @i + 1 }
        },
        x -> { Conc.yield(); sum <- @sum + x }
    );
    @sum
}

pub def testProdOnlyConc(): Int = runConc(() -> prodOnlyConc(3))
pub def testSharedFlow(useProd: Bool): Int = {
    let flow = () -> emitUnderConc(4);
    if (useProd) runConc(flow) else runConcSim(7, flow)
}
pub def testEmitProd(): Int = runConc(() -> emitUnderConc(4))
pub def testEmitSim(): Int = runConcSim(7, () -> emitUnderConc(4))

// `runState` inside `runFail` (L2) and `takeYield` (L3)
pub def testStateInFail(): Int =
    match runFail(() -> runState(5, () -> {
        State.put(State.get() + 7);
        if (State.get() == 12) Fail.fail("ok") else State.get()
    })) {
        Ok((v, _)) -> v,
        Err(_) -> 77,
    }

pub def testStateInYield(): Int =
    listLen(takeYield(2, () -> {
        let _ = runState(1, () -> {
            Yield.yield(State.get());
            State.put(State.get() + 1);
            Yield.yield(State.get());
            Yield.yield(99)
        });
        ()
    }))

def main(): Void = {
    let saved: Cell (Option (Resume Void Int Reader)) = cell None;
    let _ = captureHO(saved, 40);
    let escRes = match @saved {
        Some(k) -> match resumeWith(k, ()) {
            effect Reader.ask1() -> resume(999),
            effect Reader.ask2() -> resume(999),
        },
        None -> -1,
    };
    printLn(
        intToStr(escRes) + ":" + intToStr(testRecStateWithHO(10)) + ":" + intToStr(testHoAsk(8))
        + ":" + intToStr(testStateL1(5)) + ":" + intToStr(testStateL2(-20)) + ":" + intToStr(testStateL3(5))
        + ":" + testStateStrL2() + ":" + intToStr(testMultiL3AndL1()) + ":" + intToStr(testNestedSameEff())
        + ":" + intToStr(testProdOnlyConc()) + ":" + intToStr(testEmitProd()) + ":" + intToStr(testEmitSim())
        + ":" + intToStr(testSharedFlow(true)) + ":" + intToStr(testSharedFlow(false))
        + ":" + intToStr(testStateInFail()) + ":" + intToStr(testStateInYield())
    )
}
EOF

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/t06a_layer_isolation_ir.sdr" -o "$TMP_DIR/t06a_o2.ll"
CC="$CC" HOST_CC_TARGET="$HOST_CC_TARGET" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/t06a_o2.ll"
"$PYTHON" - "$TMP_DIR/t06a_o2.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()

# 1. L1 `prodOnlyConc` (or its Wave E0 `$effspec$`) must keep bare i64 return (zero `$EffRes` / `depth`)
m_conc = re.search(r'define internal [^\n]*@"?__sdr_fn_prodOnlyConc(?:\$effspec\$\d+)*"?\([^\n]*', ir)
assert m_conc, "missing prodOnlyConc in IR"
assert "noundef i64 @" in m_conc.group(0), f"prodOnlyConc degraded to $EffRes: {m_conc.group(0)}"
assert "{ i32," not in m_conc.group(0), f"prodOnlyConc returned tagged union: {m_conc.group(0)}"

# 2. L1 `stepState` must stay pure L1 alongside L2/L3 `stepState$eff$*`:
#    either uninlined `stepState` has bare `i64` return, or inlined into `testStateL1` with zero `stepState$eff$`/`$EffRes`
m_st_direct = re.search(r'define internal [^\n]*@"?__sdr_fn_stepState(?:\$effspec\$\d+)*"?\([^\n]*', ir)
if m_st_direct:
    assert "noundef i64 @" in m_st_direct.group(0) and "{ i32," not in m_st_direct.group(0), f"L1 stepState degraded: {m_st_direct.group(0)}"
else:
    m_st_body = re.search(r"define internal [^\n]*@__sdr_fn_testStateL1\([^\n]*\n(.*?\n)\}", ir, re.S)
    assert m_st_body, "missing both stepState and testStateL1 in IR"
    st_body = m_st_body.group(1)
    assert "stepState$eff$" not in st_body, f"testStateL1 called degraded L2/L3 stepState$eff$:\n{st_body}"
    assert "{ i8, i64 }" not in st_body and "{ i32," not in st_body, f"testStateL1 contained $EffRes tagged-union handling:\n{st_body}"
    assert "@__sdr_tlab_alloc_masked" not in st_body and "alloca { ptr," not in st_body, f"testStateL1 kept handler closures:\n{st_body}"

# 3. Negative `$ev$heap$` control: `testRecStateWithHO` must not heap-allocate handler closures
#    (Wave E0 unpacks `countRecWith` into `countRecWith$spec$*$effspec$*` with zero closure allocs/calls)
m_rec = re.search(r"define internal [^\n]*@__sdr_fn_testRecStateWithHO\([^\n]*\n(.*?\n)\}", ir, re.S)
assert m_rec, "missing testRecStateWithHO in IR"
rec_body = m_rec.group(1)
assert "@__sdr_tlab_alloc_masked" not in rec_body, f"unexpected heap-allocated $ev$heap$ closure in pure L1 handler:\n{rec_body}"
assert "alloca { ptr, { ptr } }" not in rec_body, f"unexpected leftover stack closures in Wave E0 testRecStateWithHO:\n{rec_body}"
m_crw = re.search(r'define internal [^\n]*@"?__sdr_fn_countRecWith[^"\s(]*\$effspec\$[^"\s(]*"?\([^\n]*\n(.*?\n)\}', ir, re.S)
assert m_crw, f"expected specialized countRecWith$effspec$ called from testRecStateWithHO:\n{rec_body}"
assert not re.findall(r'call (?:i64|void) %[\w.]+\(', m_crw.group(1)), f"countRecWith$effspec$ kept indirect closure call:\n{m_crw.group(1)}"

# 4. Pure L1 higher-order `testHoAsk` must fold to zero allocations (`add i64 %arg0, 42`)
m_ask = re.search(r"define internal [^\n]*@__sdr_fn_testHoAsk\([^\n]*\n(.*?\n)\}", ir, re.S)
assert m_ask, "missing testHoAsk in IR"
assert "add i64 %arg0, 42" in m_ask.group(1), f"testHoAsk failed to fold:\n{m_ask.group(1)}"
assert "@__sdr_tlab_alloc" not in m_ask.group(1), f"unexpected heap alloc in testHoAsk:\n{m_ask.group(1)}"

# 5. Positive `$ev$heap$` control: `captureHO` must heap-allocate Reader handler closures (zero stack closure `alloca { ptr,`)
m_cap = re.search(r"define internal [^\n]*@__sdr_fn_captureHO\([^\n]*\n(.*?\n)\}", ir, re.S)
assert m_cap, "missing captureHO in IR"
cap_body = m_cap.group(1)
assert "alloca { ptr," not in cap_body, f"captureHO stack-allocated escaping Reader closures:\n{cap_body}"
assert cap_body.count("@__sdr_tlab_alloc_masked") >= 2, f"expected heap-allocated $ev$heap$ closures in captureHO:\n{cap_body}"
PYEOF
echo "PASS [t06a_layer_isolation_ir]"
PASS=$((PASS + 1))

EXPECTED_T06A="86:10:50:15:1:19:aborted:203:121:30:10:10:10:10:77:2"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t06a_layer_isolation_ir.sdr" -o "$TMP_DIR/t06a_o2$EXE_EXT"
assert_eq "t06a_layer_isolation_o2" "$EXPECTED_T06A" "$(SIDRA_GC_STRESS=1 "$TMP_DIR/t06a_o2$EXE_EXT")"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" --dev "$TMP_DIR/t06a_layer_isolation_ir.sdr" -o "$TMP_DIR/t06a_dev$EXE_EXT"
assert_eq "t06a_layer_isolation_dev" "$EXPECTED_T06A" "$("$TMP_DIR/t06a_dev$EXE_EXT")"

# 6b. Cross-target CPS layer isolation (all 7 modes + JS direct-L1 vs CPS-L3 check)
cat > "$TMP_DIR/t06b_layer_isolation_cps.sdr" << 'EOF'
use std.result.{Result, Ok, Err}
use std.eff.{State, Ask, Fail, Emit, Yield, runState, runFail, forEachEmit, takeYield}
use std.conc.sim.{Conc, runConcSim}
use std.list.listLen
use std.str.intToStr

effect Tick { def tick(): Void }

def stepState(n: Int): Int / State Int = {
    let cur = State.get();
    State.put(cur + n);
    State.get()
}

def testStateL1(n: Int): Int = { let (v, _) = runState(10, () -> stepState(n)); v }

def testStateL2(n: Int): Int = {
    let log = cell 0;
    let st = cell 10;
    let r = match {
        defer { log <- @log + 100 };
        stepState(n)
    } {
        v -> v,
        effect State.get() -> resume(@st),
        effect State.put(v) -> if (v < 0) -99 else { st <- v; resume(()) },
    };
    r + @log
}

def testStateL3(n: Int): Int = {
    let st = cell 10;
    match stepState(n) {
        v -> v,
        effect State.get(), k -> resumeWith(k, @st) + 1,
        effect State.put(v), k -> { st <- v; resumeWith(k, ()) + 2 },
    }
}

def emitUnderTick(n: Int): Int / Tick = {
    let sum = cell 0;
    forEachEmit(
        () -> {
            let i = cell 0;
            while (@i < n) { Emit.emit(@i + 1); i <- @i + 1 }
        },
        x -> { Tick.tick(); sum <- @sum + x }
    );
    @sum
}

def runTickL1(body: () -> a / Tick): a = match body() { effect Tick.tick() -> resume(()) }
def runTickL3(body: () -> a / Tick): a = match body() { v -> v, effect Tick.tick(), k -> resumeWith(k, ()) }

def main(): Void = {
    let flow = () -> emitUnderTick(4);
    let r1 = testStateL1(5);
    let r2 = testStateL2(-20);
    let r3 = testStateL3(5);
    let r4 = runTickL1(() -> emitUnderTick(4));
    let r5 = runTickL3(() -> emitUnderTick(4));
    let r6 = if (true) runTickL1(flow) else runTickL3(flow);
    let r7 = if (false) runTickL1(flow) else runTickL3(flow);
    let r8 = match runFail(() -> runState(5, () -> { State.put(12); Fail.fail("e") })) { Ok((v, _)) -> v, Err(_) -> 77 };
    let r9 = listLen(takeYield(2, () -> { let _ = runState(1, () -> { Yield.yield(State.get()); Yield.yield(2); Yield.yield(3) }); () }));
    let r10 = runConcSim(7, () -> { Conc.yield(); 42 });
    printLn(
        intToStr(r1) + ":" + intToStr(r2) + ":" + intToStr(r3) + ":" + intToStr(r4)
        + ":" + intToStr(r5) + ":" + intToStr(r6) + ":" + intToStr(r7)
        + ":" + intToStr(r8) + ":" + intToStr(r9) + ":" + intToStr(r10)
    )
}
EOF
run_all_5_modes "t06b_layer_isolation_cps" "$TMP_DIR/t06b_layer_isolation_cps.sdr" "15:1:19:10:10:10:10:77:2:42"

"$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O0 "$TMP_DIR/t06b_layer_isolation_cps.sdr" -o "$TMP_DIR/t06b_js_o0.mjs"
"$PYTHON" - "$TMP_DIR/t06b_js_o0.mjs" << 'PYEOF'
import re, sys
js = open(sys.argv[1], encoding="utf-8").read()
m_st = re.search(r"function \$f_stepState\(([^)]*)\)", js)
assert m_st, "missing direct L1 $f_stepState in JS output"
assert "$eff_$fk$" not in m_st.group(1) and "$eff_$d$" not in m_st.group(1), f"L1 stepState degraded to CPS/L2 in JS: {m_st.group(0)}"
m_tk = re.search(r"function \$f_emitUnderTick\(([^)]*)\)", js)
assert m_tk, "missing direct L1 $f_emitUnderTick in JS output"
assert "$eff_$fk$" not in m_tk.group(1) and "$eff_$d$" not in m_tk.group(1), f"L1 emitUnderTick degraded to CPS/L2 in JS: {m_tk.group(0)}"
PYEOF
echo "PASS [t06b_js_direct_l1_vs_cps_l3]"
PASS=$((PASS + 1))

# 6c. Declaration order independence & SIDRA_JOBS=1 vs SIDRA_JOBS=4 consistency for layer specialization
cat > "$TMP_DIR/t06c_order_l3_first.sdr" << 'EOF'
use std.eff.{State, runState}
use std.str.intToStr

def stepState(n: Int): Int / State Int = {
    State.put(State.get() + n);
    State.get()
}

pub def hL3First(n: Int): Int = {
    let st = cell 10;
    match stepState(n) {
        v -> v,
        effect State.get(), k -> resumeWith(k, @st) + 1,
        effect State.put(v), k -> { st <- v; resumeWith(k, ()) + 2 },
    }
}

pub def hL1Second(n: Int): Int = {
    let (v, _) = runState(10, () -> stepState(n));
    v
}

def main(): Void = printLn(intToStr(hL1Second(5)) + ":" + intToStr(hL3First(5)))
EOF
SIDRA_JOBS=1 "$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/t06c_order_l3_first.sdr" -o "$TMP_DIR/t06c_j1.ll"
SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/t06c_order_l3_first.sdr" -o "$TMP_DIR/t06c_j4.ll"
diff -u "$TMP_DIR/t06c_j1.ll" "$TMP_DIR/t06c_j4.ll"
"$PYTHON" - "$TMP_DIR/t06c_j1.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
m = re.search(r'define internal [^\n]*@"?__sdr_fn_stepState(?:\$effspec\$\d+)*"?\([^\n]*', ir)
if m:
    assert "noundef i64 @" in m.group(0) and "{ i32," not in m.group(0), f"L1 stepState degraded when L3 handler declared first: {m.group(0)}"
else:
    m_h1 = re.search(r"define internal [^\n]*@__sdr_fn_hL1Second\([^\n]*\n(.*?\n)\}", ir, re.S)
    assert m_h1, "missing both stepState and hL1Second in IR"
    h1_body = m_h1.group(1)
    assert "stepState$eff$" not in h1_body and "{ i8, i64 }" not in h1_body and "{ i32," not in h1_body, (
        f"hL1Second degraded to L2/L3 when L3 handler declared first:\n{h1_body}"
    )
PYEOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t06c_order_l3_first.sdr" -o "$TMP_DIR/t06c_bin$EXE_EXT"
assert_eq "t06c_order_indep_and_jobs" "15:19" "$("$TMP_DIR/t06c_bin$EXE_EXT")"

# 6d. ADT-involved effect conservative unification & R2 regressions:
#     - Generic ADT effectful fields (`Job a`, recursive `Chain a`), `KEff` ADTs (`Runner e`,
#       `widenRunnerToTick`, multi-effect `Runner {Tick, Ask Int}`),
#     - Non-regular polymorphic recursion (`Nest a`, `NestE e a`) verifying immediate O(N) termination,
#     - Nested composition (`Job (Runner Tick)` with `Probe String`/`Probe Int`/`Tick` L1+L3),
#     - Unrelated non-ADT `State Int` preserving pure L1 LLVM IR (`noundef i64`, zero `$EffRes`).
cat > "$TMP_DIR/t06d_adt_effects_and_r2_regressions.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.eff.{State, runState, Ask, runAsk}
use std.str.intToStr

effect Probe a { def probe(): a }
effect Tick { def tick(): Int }

data Job a {
    Job { run: () -> a / Probe a },
}

data Chain a {
    ChainEnd(a),
    ChainStep(() -> a / Probe a, Chain a),
}

data Runner e {
    Runner { tag: Int, run: () -> Int / e },
}

// R2 Counterexample 1: non-regular polymorphic recursion (concrete field effect & KEff param)
data Nest a {
    Leaf(a),
    Step(Nest (List a)),
    Run(() -> Int / Tick),
}

data NestE e a {
    LeafE(a),
    StepE(NestE e (List a)),
    RunE(() -> Int / e),
}

def makeIntJob(): Job Int = Job { run: () -> Probe.probe() }
def makePureIntJob(): Job Int = Job { run: () -> 42 }
def makeStrJob(): Job String = Job { run: () -> Probe.probe() }
def runJobInt(j: Job Int): Int / Probe Int = match j { Job { run: f } -> f() }
def runJobStr(j: Job String): String / Probe String = match j { Job { run: f } -> f() }

def makeChain(): Chain Int = ChainStep(() -> Probe.probe(), ChainStep(() -> 7, ChainEnd(3)))
def evalChain(c: Chain Int): Int / Probe Int = match c {
    ChainEnd(v) -> v,
    ChainStep(f, rest) -> f() + evalChain(rest),
}

def valueNest(n: Nest Int): Int = match n {
    Leaf(x) -> x,
    _ -> 0,
}

def runNest(n: Nest Int): Int / Tick = match n {
    Leaf(x) -> x,
    Run(f) -> f(),
    Step(_) -> 0,
}

def valueNestE(n: NestE Tick Int): Int = match n {
    LeafE(x) -> x,
    _ -> 0,
}

def runNestE(n: NestE Tick Int): Int / Tick = match n {
    LeafE(x) -> x,
    RunE(f) -> f(),
    StepE(_) -> 0,
}

def fastStr(): String = match runJobStr(makeStrJob()) {
    effect Probe.probe() -> resume("ok"),
    v -> v,
}

def fastInt(): Int = match runJobInt(makeIntJob()) {
    effect Probe.probe() -> resume(11),
    v -> v,
}

def slowInt(): Int = match (runJobInt(makePureIntJob()) + runJobInt(makeIntJob()) + evalChain(makeChain())) {
    effect Probe.probe() -> {
        let a = resume(10);
        a + 1
    },
    v -> v,
}

def makePureRunner(t: Int): Runner {} = Runner { tag: t, run: () -> t * 2 }
def widenRunnerToTick(r: Runner {}): Runner Tick = r
def makeRunner(t: Int): Runner Tick = Runner { tag: t, run: () -> Tick.tick() + t }
def callRunner(r: Runner Tick): Int / Tick = match r { Runner { tag: _, run: f } -> f() }
def callOptRunner(o: Option (Runner Tick)): Int / Tick = match o {
    Some(Runner { tag: t, run: f }) -> t + f(),
    None -> 0,
}

def makeMultiRunner(): Runner {Tick, Ask Int} = Runner { tag: 1, run: () -> Tick.tick() + Ask.ask() }
def callMultiRunner(r: Runner {Tick, Ask Int}): Int / {Tick, Ask Int} = match r { Runner { tag: _, run: f } -> f() }

// R2 Counterexample 2: nested `Job (Runner Tick)`
def makeNested(): Job (Runner Tick) = Job { run: () -> Probe.probe() }
def getNested(j: Job (Runner Tick), r: Runner Tick): Runner Tick =
    match j {
        Job { run: f } -> match f() {
            v -> v,
            effect Probe.probe(), k -> resumeWith(k, r),
        },
    }

def tickL1(): Int = runAsk(5, () ->
    match (
        callRunner(makeRunner(3))
        + callOptRunner(Some(makeRunner(4)))
        + callRunner(widenRunnerToTick(makePureRunner(4)))
        + callMultiRunner(makeMultiRunner())
        + runNest(Run(() -> Tick.tick() + 1))
        + runNestE(RunE(() -> Tick.tick() + 2))
        + callRunner(getNested(makeNested(), makeRunner(3)))
    ) {
        effect Tick.tick() -> resume(10),
        v -> v,
    }
)

def tickL3(): Int = runAsk(5, () ->
    match (
        callRunner(makeRunner(3))
        + callOptRunner(Some(makeRunner(4)))
        + callRunner(widenRunnerToTick(makePureRunner(4)))
        + callMultiRunner(makeMultiRunner())
        + runNest(Run(() -> Tick.tick() + 1))
        + runNestE(RunE(() -> Tick.tick() + 2))
        + callRunner(getNested(makeNested(), makeRunner(3)))
    ) {
        effect Tick.tick() -> {
            let x = resume(20);
            x + 1
        },
        v -> v,
    }
)

// Non-ADT effect `State Int` must keep full L1 vs L3 layer isolation
pub def stepState(n: Int): Int / State Int = {
    State.put(State.get() + n);
    State.get()
}

def stateL1(): Int = { let (v, _) = runState(10, () -> stepState(5)); v }
def stateL3(): Int = {
    let st = cell 10;
    match stepState(5) {
        v -> v,
        effect State.get(), k -> resumeWith(k, @st) + 1,
        effect State.put(v), k -> { st <- v; resumeWith(k, ()) + 2 },
    }
}

def main(): Void =
    printLn(
        fastStr() + ":" + intToStr(fastInt()) + ":" + intToStr(slowInt())
        + ":" + intToStr(valueNest(Leaf(7))) + ":" + intToStr(valueNestE(LeafE(9)))
        + ":" + intToStr(tickL1()) + ":" + intToStr(tickL3())
        + ":" + intToStr(stateL1()) + ":" + intToStr(stateL3())
    )
EOF
EXPECTED_T06D="ok:11:74:7:9:90:156:15:19"
assert_eq "t06d_adt_effects_eval" "$EXPECTED_T06D" "$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/t06d_adt_effects_and_r2_regressions.sdr")"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t06d_adt_effects_and_r2_regressions.sdr" -o "$TMP_DIR/t06d_o2$EXE_EXT"
assert_eq "t06d_adt_effects_native_o2" "$EXPECTED_T06D" "$("$TMP_DIR/t06d_o2$EXE_EXT")"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" --dev "$TMP_DIR/t06d_adt_effects_and_r2_regressions.sdr" -o "$TMP_DIR/t06d_dev$EXE_EXT"
assert_eq "t06d_adt_effects_native_dev" "$EXPECTED_T06D" "$("$TMP_DIR/t06d_dev$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O2 "$TMP_DIR/t06d_adt_effects_and_r2_regressions.sdr" -o "$TMP_DIR/t06d_js_o2.mjs"
    assert_eq "t06d_adt_effects_js_o2" "$EXPECTED_T06D" "$(node "$TMP_DIR/t06d_js_o2.mjs")"
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O0 "$TMP_DIR/t06d_adt_effects_and_r2_regressions.sdr" -o "$TMP_DIR/t06d_js_o0.mjs"
    assert_eq "t06d_adt_effects_js_o0" "$EXPECTED_T06D" "$(node "$TMP_DIR/t06d_js_o0.mjs")"
fi

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/t06d_adt_effects_and_r2_regressions.sdr" -o "$TMP_DIR/t06d_o2.ll"
CC="$CC" HOST_CC_TARGET="$HOST_CC_TARGET" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/t06d_o2.ll"
"$PYTHON" - "$TMP_DIR/t06d_o2.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
m_st = re.search(r'define internal [^\n]*@"?__sdr_fn_stepState(?:\$effspec\$\d+)*"?\([^\n]*', ir)
if m_st:
    assert "noundef i64 @" in m_st.group(0) and "{ i32," not in m_st.group(0), f"Non-ADT L1 stepState degraded: {m_st.group(0)}"
else:
    m_tl = re.search(r"define internal [^\n]*@__sdr_fn_testStateL1\([^\n]*\n(.*?\n)\}", ir, re.S)
    assert m_tl, "missing both stepState and testStateL1 in IR"
    tl_body = m_tl.group(1)
    assert "stepState$eff$" not in tl_body and "{ i8, i64 }" not in tl_body and "{ i32," not in tl_body, (
        f"Non-ADT L1 testStateL1 degraded to L2/L3:\n{tl_body}"
    )
PYEOF
echo "PASS [t06d_adt_effects_non_adt_l1_ir]"
PASS=$((PASS + 1))

# 6e. P1-2 regression: cross-effect callbacks (param, return, subeffect coercion, Resume, L1+L2, polymorphic)
cat > "$TMP_DIR/t06e_p1_2_cross_effect_callbacks.sdr" << 'EOF'
use std.str.intToStr

effect Tick { def tick(): Int }

effect Relay {
    def pass(f: () -> Int / Tick): Int,
    def make(): () -> Int / Tick,
}

effect Step { def step(): Int }
effect StepTick { def stick(): Int }

data StepRes {
    StepDone(Int),
    StepSuspended(Resume Int StepRes StepTick),
}

effect RelayStep {
    def passK(k: Resume Int StepRes StepTick): StepRes,
}

effect AbortTick { def atick(): Int }

effect RelayL2 {
    def runL2(f: () -> Int / AbortTick): Int,
}

effect Probe a { def probe(): a }

effect PolyRelay a {
    def passPoly(f: () -> a / Probe a): a,
}

def useRelay(): Int / {Tick, Relay} = {
    let a = Relay.pass(() -> Tick.tick());
    let b = Relay.pass(() -> 40);
    let g = Relay.make();
    a + b + g()
}

def runRelayTickL1(): Int = match {
    match useRelay() {
        effect Relay.pass(f) -> resume(f()),
        effect Relay.make() -> resume(() -> Tick.tick() + 2),
        v -> v,
    }
} {
    effect Tick.tick() -> resume(5),
    v -> v,
}

def runRelayTickL3(): Int = match {
    match useRelay() {
        effect Relay.pass(f) -> resume(f()),
        effect Relay.make() -> resume(() -> Tick.tick() + 2),
        v -> v,
    }
} {
    effect Tick.tick() -> {
        let v = resume(10);
        v + 1
    },
    v -> v,
}

def runRelayPureL1WithTickL3(): Int = match {
    match {
        let x = Relay.pass(() -> Tick.tick());
        let y = Relay.pass(() -> 99);
        let g = Relay.make();
        x + y + g()
    } {
        effect Relay.pass(_) -> resume(7),
        effect Relay.make() -> resume(() -> Tick.tick() + 3),
        v -> v,
    }
} {
    effect Tick.tick() -> {
        let v = resume(10);
        v + 1
    },
    v -> v,
}

def captureStep(): StepRes / StepTick = match (Step.step() + StepTick.stick()) {
    effect Step.step(), k -> StepSuspended(k),
    v -> StepDone(v),
}

def runPassK(): Int = match {
    match {
        match captureStep() {
            StepDone(n) -> n,
            StepSuspended(k) -> match RelayStep.passK(k) {
                StepDone(n) -> n,
                StepSuspended(k2) -> { let _ = tryDiscontinue(k2); -1 },
            },
        }
    } {
        effect RelayStep.passK(k), r -> resumeWith(r, resumeWith(k, 100)),
        v -> v,
    }
} {
    effect StepTick.stick() -> {
        let v = resume(20);
        v + 1
    },
    v -> v,
}

def runAbortRelay(): Int = {
    let a = match {
        match RelayL2.runL2(() -> AbortTick.atick() + 1) {
            effect RelayL2.runL2(f) -> resume(f()),
            v -> v,
        }
    } {
        effect AbortTick.atick() -> resume(6),
        v -> v,
    };
    let b = match {
        match RelayL2.runL2(() -> AbortTick.atick() + 1) {
            effect RelayL2.runL2(f) -> resume(f()),
            v -> v,
        }
    } {
        effect AbortTick.atick() -> 99,
        v -> v,
    };
    a + b
}

def runPolyRelayStr(): String = match {
    match PolyRelay.passPoly(() -> Probe.probe()) {
        effect PolyRelay.passPoly(f) -> resume(f()),
        v -> v,
    }
} {
    effect Probe.probe() -> resume("hi"),
    v -> v,
}

def runPolyRelayInt(): Int = match {
    match PolyRelay.passPoly(() -> Probe.probe()) {
        effect PolyRelay.passPoly(f) -> resume(f()),
        v -> v,
    }
} {
    effect Probe.probe() -> {
        let v = resume(30);
        v + 2
    },
    v -> v,
}

def main(): Void =
    printLn(
        intToStr(runRelayTickL1()) + ":"
        + intToStr(runRelayTickL3()) + ":"
        + intToStr(runRelayPureL1WithTickL3()) + ":"
        + intToStr(runPassK()) + ":"
        + intToStr(runAbortRelay()) + ":"
        + runPolyRelayStr() + ":"
        + intToStr(runPolyRelayInt())
    )
EOF
run_all_5_modes "t06e_p1_2_cross_effect_callbacks" "$TMP_DIR/t06e_p1_2_cross_effect_callbacks.sdr" "52:64:28:121:106:hi:32"

"$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O0 "$TMP_DIR/t06e_p1_2_cross_effect_callbacks.sdr" -o "$TMP_DIR/t06e_js_o0.mjs"
"$PYTHON" - "$TMP_DIR/t06e_js_o0.mjs" << 'PYEOF'
import re, sys
js = open(sys.argv[1], encoding="utf-8").read()
m = re.search(r"function \$f_runPolyRelayStr\(([^)]*)\)\s*\{(.*?)\n\}", js, re.S)
assert m, "missing $f_runPolyRelayStr in JS output"
assert "$eff_$fk$" not in m.group(2) and "$Cps" not in m.group(2), f"L1 PolyRelay String degraded to CPS in JS:\n{m.group(0)}"
PYEOF
echo "PASS [t06e_p1_2_cross_effect_js_l1]"
PASS=$((PASS + 1))

# 6f. P2 regressions: (1) closure threaded via param -> generic record -> Option/List -> widened call
#     (positive $ev$heap$ + negative stack-alloc control), and (2) true swapped declaration order
#     + mutually recursive L1/L3 callbacks
cat > "$TMP_DIR/t06f_ho_container_widen.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr

effect Susp { def susp(): Void }
effect Reader { def ask(): Int }
effect ReaderInd { def askInd(): Int }
effect PureReader { def askPure(): Int }

data BoxFn a {
    BoxFn { unbox: a },
}

def wrapThroughContainers(f: a): List (Option (BoxFn a)) =
    Cons(Some(BoxFn { unbox: f }), Nil)

def invokeWidened(xs: List (Option (BoxFn (() -> Int / {Susp, Reader})))): Int / {Susp, Reader} =
    match xs {
        Cons(Some(BoxFn { unbox: f }), _) -> f(),
        _ -> 0,
    }

def invokePureReader(xs: List (Option (BoxFn (() -> Int / PureReader)))): Int / PureReader =
    match xs {
        Cons(Some(BoxFn { unbox: f }), _) -> f(),
        _ -> 0,
    }

def invokeIndirectReader(xs: List (Option (BoxFn (() -> Int / ReaderInd)))): Int / ReaderInd =
    match xs {
        Cons(Some(BoxFn { unbox: f }), _) -> f(),
        _ -> 0,
    }

// Positive `$ev$heap$` control 1: closure threaded through ordinary param -> BoxFn -> Option -> List -> widened call
pub def captureViaContainers(saved: Cell (Option (Resume Void Int Reader)), seed: Int): Int = {
    let base = cell seed;
    let leaf: () -> Int / Susp = () -> { Susp.susp(); 5 };
    let xs: List (Option (BoxFn (() -> Int / {Susp, Reader}))) = wrapThroughContainers(leaf);
    match {
        match {
            let v = invokeWidened(xs);
            v + Reader.ask()
        } {
            v -> v,
            effect Susp.susp(), k -> { saved <- Some(k); 0 },
        }
    } {
        effect Reader.ask() -> { base <- @base + 1; resume(@base) },
    }
}

// Positive `$ev$heap$` control 2 (l3ClsSigs isolation): outer handler ONLY sees `ReaderInd` (no `Susp` in row or body);
// an indirect closure passed through BoxFn -> Option -> List internally handles `Susp` and captures `Resume Void Int ReaderInd`.
pub def captureIndirectViaContainers(xs: List (Option (BoxFn (() -> Int / ReaderInd))), seed: Int): Int = {
    let base = cell seed;
    match invokeIndirectReader(xs) {
        effect ReaderInd.askInd() -> { base <- @base + 3; resume(@base) },
    }
}

def makeIndirectSuspender(saved: Cell (Option (Resume Void Int ReaderInd))): List (Option (BoxFn (() -> Int / ReaderInd))) = {
    let cb: () -> Int / ReaderInd = () -> match {
        Susp.susp();
        ReaderInd.askInd() + 4
    } {
        v -> v,
        effect Susp.susp(), k -> { saved <- Some(k); 0 },
    };
    wrapThroughContainers(cb)
}

// Negative `$ev$heap$` control: pure L1 closure threaded through identical param -> BoxFn -> Option -> List pipeline
pub def pureL1ViaContainers(seed: Int): Int = {
    let base = cell seed;
    let leaf: () -> Int / PureReader = () -> PureReader.askPure() + 10;
    let xs = wrapThroughContainers(leaf);
    match invokePureReader(xs) {
        effect PureReader.askPure() -> { base <- @base + 2; resume(@base) },
    }
}

def main(): Void = {
    let saved: Cell (Option (Resume Void Int Reader)) = cell None;
    let _ = captureViaContainers(saved, 30);
    let esc = match @saved {
        Some(k) -> match resumeWith(k, ()) {
            effect Reader.ask() -> resume(999),
        },
        None -> -1,
    };
    let savedInd: Cell (Option (Resume Void Int ReaderInd)) = cell None;
    let _ = captureIndirectViaContainers(makeIndirectSuspender(savedInd), 50);
    let escInd = match @savedInd {
        Some(k) -> match resumeWith(k, ()) {
            effect ReaderInd.askInd() -> resume(999),
        },
        None -> -1,
    };
    let pure = pureL1ViaContainers(20);
    printLn(intToStr(esc) + ":" + intToStr(escInd) + ":" + intToStr(pure))
}
EOF
run_all_5_modes "t06f_ho_container_widen" "$TMP_DIR/t06f_ho_container_widen.sdr" "36:57:32"

"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t06f_ho_container_widen.sdr" -o "$TMP_DIR/t06f_ho_o2$EXE_EXT"
assert_eq "t06f_ho_container_widen_gc_stress" "36:57:32" "$(SIDRA_GC_STRESS=1 "$TMP_DIR/t06f_ho_o2$EXE_EXT")"

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/t06f_ho_container_widen.sdr" -o "$TMP_DIR/t06f_ho_o2.ll"
"$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O0 "$TMP_DIR/t06f_ho_container_widen.sdr" -o "$TMP_DIR/t06f_ho_js_o0.mjs"
"$PYTHON" - "$TMP_DIR/t06f_ho_o2.ll" "$TMP_DIR/t06f_ho_js_o0.mjs" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
js = open(sys.argv[2], encoding="utf-8").read()
for fn in ["captureViaContainers", "captureIndirectViaContainers"]:
    m_pos = re.search(rf"define internal [^\n]*@__sdr_fn_{fn}\([^\n]*\n(.*?\n)\}}", ir, re.S)
    assert m_pos, f"missing {fn} in IR"
    assert "alloca { ptr," not in m_pos.group(1), f"{fn} stack-allocated escaping Reader closure:\n{m_pos.group(1)}"
    assert "@__sdr_tlab_alloc_masked" in m_pos.group(1), f"expected $ev$heap$ allocation in {fn}:\n{m_pos.group(1)}"
    m_js = re.search(rf"function \$f_{fn}\([^)]*\)\s*\{{(.*?)\n\}}", js, re.S)
    assert m_js and "$ev_$heap_$" in m_js.group(1) and "$ev_$h_$" not in m_js.group(1), f"expected $ev$heap$ prefix in {fn} JS:\n{m_js.group(0) if m_js else 'MISSING'}"
m_neg = re.search(r"define internal [^\n]*@__sdr_fn_pureL1ViaContainers\([^\n]*\n(.*?\n)\}", ir, re.S)
assert m_neg, "missing pureL1ViaContainers in IR"
assert "@__sdr_tlab_alloc_masked" not in m_neg.group(1), f"unexpected $ev$heap$ allocation in pureL1ViaContainers:\n{m_neg.group(1)}"
m_neg_js = re.search(r"function \$f_pureL1ViaContainers\([^)]*\)\s*\{(.*?)\n\}", js, re.S)
assert m_neg_js and "$ev_$h_$" in m_neg_js.group(1) and "$ev_$heap_$" not in m_neg_js.group(1), f"expected $ev$h$ prefix in pureL1ViaContainers JS:\n{m_neg_js.group(0) if m_neg_js else 'MISSING'}"
PYEOF
echo "PASS [t06f_ho_container_widen_ir]"
PASS=$((PASS + 1))

# R3 P1 regression: indirect callback returning `Runner {}` widened via container to `Runner Tick`
# must still match `l3ClsSigs` and emit `$ev$heap$` on `captureIndirectKeffWidened`, while pure L1
# `pureL1KeffViaContainers` stays `$ev$h$` with zero heap allocation.
cat > "$TMP_DIR/t06f_ho_keff_widen.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr

effect Susp { def susp(): Void }
effect Tick { def tick(): Int }
effect ReaderInd { def askInd(): Int }
effect PureReader { def askPure(): Int }

data Runner e {
    Runner { tag: Int, run: () -> Int / e },
}

data BoxFn a {
    BoxFn { unbox: a },
}

def invokeKeffWidened(xs: List (BoxFn (Int -> Runner Tick / ReaderInd))): Int / ReaderInd =
    match xs {
        Cons(BoxFn { unbox: f }, _) -> match f(4) { Runner { tag: t, run: _ } -> t },
        Nil -> 0,
    }

def invokePureKeff(xs: List (BoxFn (Int -> Runner Tick / PureReader))): Int / PureReader =
    match xs {
        Cons(BoxFn { unbox: f }, _) -> match f(10) { Runner { tag: t, run: _ } -> t },
        Nil -> 0,
    }

pub def captureIndirectKeffWidened(xs: List (BoxFn (Int -> Runner Tick / ReaderInd)), seed: Int): Int = {
    let base = cell seed;
    match invokeKeffWidened(xs) {
        effect ReaderInd.askInd() -> { base <- @base + 3; resume(@base) },
    }
}

def makeKeffSuspender(saved: Cell (Option (Resume Void (Runner {}) ReaderInd))): List (BoxFn (Int -> Runner {} / ReaderInd)) = {
    let cb: Int -> Runner {} / ReaderInd = (n: Int) -> match {
        Susp.susp();
        let v = ReaderInd.askInd() + n;
        Runner { tag: v, run: () -> v }
    } {
        v -> v,
        effect Susp.susp(), k -> { saved <- Some(k); Runner { tag: 0, run: () -> 0 } },
    };
    Cons(BoxFn { unbox: cb }, Nil)
}

def invokePureKeffDirect(xs: List (BoxFn (Int -> Runner {} / PureReader))): Int / PureReader =
    match xs {
        Cons(BoxFn { unbox: f }, _) -> match f(10) { Runner { tag: t, run: _ } -> t },
        Nil -> 0,
    }

pub def pureL1KeffViaContainers(seed: Int): Int = {
    let base = cell seed;
    let cb: Int -> Runner {} / PureReader = (n: Int) -> {
        let v = PureReader.askPure() + n;
        Runner { tag: v, run: () -> v }
    };
    let ys: List (BoxFn (Int -> Runner {} / PureReader)) = Cons(BoxFn { unbox: cb }, Nil);
    let wide: List (BoxFn (Int -> Runner Tick / PureReader)) = ys;
    match invokePureKeff(wide) {
        effect PureReader.askPure() -> { base <- @base + 2; resume(@base) },
    }
}

pub def pureL1KeffDirect(seed: Int): Int = {
    let base = cell seed;
    let cb: Int -> Runner {} / PureReader = (n: Int) -> {
        let v = PureReader.askPure() + n;
        Runner { tag: v, run: () -> v }
    };
    let ys: List (BoxFn (Int -> Runner {} / PureReader)) = Cons(BoxFn { unbox: cb }, Nil);
    match invokePureKeffDirect(ys) {
        effect PureReader.askPure() -> { base <- @base + 2; resume(@base) },
    }
}

def main(): Void = {
    let saved: Cell (Option (Resume Void (Runner {}) ReaderInd)) = cell None;
    let ys: List (BoxFn (Int -> Runner {} / ReaderInd)) = makeKeffSuspender(saved);
    let wide: List (BoxFn (Int -> Runner Tick / ReaderInd)) = ys;
    let _ = captureIndirectKeffWidened(wide, 50);
    let esc = match @saved {
        Some(k) -> match resumeWith(k, ()) {
            effect ReaderInd.askInd() -> resume(999),
            Runner { tag: t, run: _ } -> t,
        },
        None -> -1,
    };
    let pureW = pureL1KeffViaContainers(20);
    let pureD = pureL1KeffDirect(20);
    printLn(intToStr(esc) + ":" + intToStr(pureW) + ":" + intToStr(pureD))
}
EOF
EXPECTED_T06F_KEFF="57:32:32"
assert_eq "t06f_ho_keff_widen_eval" "$EXPECTED_T06F_KEFF" "$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/t06f_ho_keff_widen.sdr")"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t06f_ho_keff_widen.sdr" -o "$TMP_DIR/t06f_keff_o2$EXE_EXT"
assert_eq "t06f_ho_keff_widen_o2" "$EXPECTED_T06F_KEFF" "$(SIDRA_GC_STRESS=1 "$TMP_DIR/t06f_keff_o2$EXE_EXT")"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" --dev "$TMP_DIR/t06f_ho_keff_widen.sdr" -o "$TMP_DIR/t06f_keff_dev$EXE_EXT"
assert_eq "t06f_ho_keff_widen_dev" "$EXPECTED_T06F_KEFF" "$("$TMP_DIR/t06f_keff_dev$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O2 "$TMP_DIR/t06f_ho_keff_widen.sdr" -o "$TMP_DIR/t06f_keff_js_o2.mjs"
    assert_eq "t06f_ho_keff_widen_js_o2" "$EXPECTED_T06F_KEFF" "$(node "$TMP_DIR/t06f_keff_js_o2.mjs")"
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O0 "$TMP_DIR/t06f_ho_keff_widen.sdr" -o "$TMP_DIR/t06f_keff_js_o0.mjs"
    assert_eq "t06f_ho_keff_widen_js_o0" "$EXPECTED_T06F_KEFF" "$(node "$TMP_DIR/t06f_keff_js_o0.mjs")"
fi
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/t06f_ho_keff_widen.sdr" -o "$TMP_DIR/t06f_keff_o2.ll"
"$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O0 "$TMP_DIR/t06f_ho_keff_widen.sdr" -o "$TMP_DIR/t06f_keff_prefix_o0.mjs"
"$PYTHON" - "$TMP_DIR/t06f_keff_o2.ll" "$TMP_DIR/t06f_keff_prefix_o0.mjs" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
js = open(sys.argv[2], encoding="utf-8").read()
m_pos_js = re.search(r"function \$f_captureIndirectKeffWidened\([^)]*\)\s*\{(.*?)\n\}", js, re.S)
assert m_pos_js and "$ev_$heap_$" in m_pos_js.group(1) and "$ev_$h_$" not in m_pos_js.group(1), f"expected $ev$heap$ prefix on KEff-widened captureIndirectKeffWidened:\n{m_pos_js.group(0) if m_pos_js else 'MISSING'}"
m_pos_ir = re.search(r"define internal [^\n]*@__sdr_fn_captureIndirectKeffWidened\([^\n]*\n(.*?\n)\}", ir, re.S)
assert m_pos_ir and "alloca { ptr," not in m_pos_ir.group(1) and "@__sdr_tlab_alloc_masked" in m_pos_ir.group(1), f"expected heap-allocated $ev$heap$ in captureIndirectKeffWidened IR:\n{m_pos_ir.group(0) if m_pos_ir else 'MISSING'}"
for neg_fn in ["pureL1KeffViaContainers", "pureL1KeffDirect"]:
    m_neg_js = re.search(rf"function \$f_{neg_fn}\([^)]*\)\s*\{{(.*?)\n\}}", js, re.S)
    assert m_neg_js and "$ev_$h_$" in m_neg_js.group(1) and "$ev_$heap_$" not in m_neg_js.group(1), f"expected $ev$h$ prefix on {neg_fn}:\n{m_neg_js.group(0) if m_neg_js else 'MISSING'}"
m_neg_ir = re.search(r"define internal [^\n]*@__sdr_fn_pureL1KeffDirect\([^\n]*\n(.*?\n)\}", ir, re.S)
assert m_neg_ir and "@__sdr_tlab_alloc_masked" not in m_neg_ir.group(1), f"unexpected heap alloc in pureL1KeffDirect IR:\n{m_neg_ir.group(0) if m_neg_ir else 'MISSING'}"
PYEOF
echo "PASS [t06f_ho_keff_widen_prefix_and_ir]"
PASS=$((PASS + 1))

# True swapped declaration order + mutually recursive callbacks across L1 and L3 handlers
cat > "$TMP_DIR/t06f_order_a.sdr" << 'EOF'
use std.eff.{State, runState}
use std.str.intToStr

def applyStep(f: Int -> Int / State Int, n: Int): Int / State Int = f(n)

pub def ping(n: Int): Int / State Int =
    if (n <= 0) State.get()
    else {
        State.put(State.get() + 1);
        applyStep(k -> pong(k), n - 1)
    }

pub def pong(n: Int): Int / State Int =
    if (n <= 0) State.get()
    else {
        State.put(State.get() + 2);
        applyStep(k -> ping(k), n - 1)
    }

pub def runL1First(n: Int): Int = { let (v, _) = runState(0, () -> ping(n)); v }

pub def runL3Second(n: Int): Int = {
    let st = cell 0;
    match ping(n) {
        v -> v,
        effect State.get(), k -> resumeWith(k, @st) + 1,
        effect State.put(v), k -> { st <- v; resumeWith(k, ()) + 1 },
    }
}

def main(): Void = printLn(intToStr(runL1First(4)) + ":" + intToStr(runL3Second(4)))
EOF

cat > "$TMP_DIR/t06f_order_b.sdr" << 'EOF'
use std.eff.{State, runState}
use std.str.intToStr

pub def runL3Second(n: Int): Int = {
    let st = cell 0;
    match ping(n) {
        v -> v,
        effect State.get(), k -> resumeWith(k, @st) + 1,
        effect State.put(v), k -> { st <- v; resumeWith(k, ()) + 1 },
    }
}

pub def runL1First(n: Int): Int = { let (v, _) = runState(0, () -> ping(n)); v }

pub def pong(n: Int): Int / State Int =
    if (n <= 0) State.get()
    else {
        State.put(State.get() + 2);
        applyStep(k -> ping(k), n - 1)
    }

pub def ping(n: Int): Int / State Int =
    if (n <= 0) State.get()
    else {
        State.put(State.get() + 1);
        applyStep(k -> pong(k), n - 1)
    }

def applyStep(f: Int -> Int / State Int, n: Int): Int / State Int = f(n)

def main(): Void = printLn(intToStr(runL1First(4)) + ":" + intToStr(runL3Second(4)))
EOF

run_all_5_modes "t06f_order_a_mutrec" "$TMP_DIR/t06f_order_a.sdr" "6:15"
run_all_5_modes "t06f_order_b_mutrec" "$TMP_DIR/t06f_order_b.sdr" "6:15"

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/t06f_order_a.sdr" -o "$TMP_DIR/t06f_order_a.ll"
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/t06f_order_b.sdr" -o "$TMP_DIR/t06f_order_b.ll"
"$PYTHON" - "$TMP_DIR/t06f_order_a.ll" "$TMP_DIR/t06f_order_b.ll" << 'PYEOF'
import re, sys
for path in sys.argv[1:]:
    ir = open(path, encoding="utf-8").read()
    for fn in ["ping", "pong"]:
        m = re.search(rf"define internal [^\n]*@__sdr_fn_{fn}\([^\n]*", ir)
        assert m and f"noundef i64 @__sdr_fn_{fn}(" in m.group(0), f"{path}: L1 {fn} degraded: {m.group(0) if m else 'MISSING'}"
PYEOF
echo "PASS [t06f_swapped_order_mutrec_ir]"
PASS=$((PASS + 1))

echo "PASS [effects_pr4b]: all $PASS algebraic effects PR 4b checks passed!"

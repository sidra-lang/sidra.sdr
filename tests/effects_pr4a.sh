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

cat > "$TMP_DIR/t01_core_l3_cps.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.{intToStr, strJoin}
use std.vec.{Vec, vecNew, vecPush, vecLen, vecGet, vecToList}

effect Yield a { def yield(x: a): Void }
effect Ask { def ask(n: Int): Int }

def applyK(k: Resume a r e, v: a): r / e = resumeWith(k, v)

def runGen(maxN: Int, logs: Vec String): Int = {
    let vals: Vec String = vecNew();
    let res = match {
        defer { vecPush(logs, "d1") };
        Yield.yield(10);
        defer { vecPush(logs, "d2") };
        Yield.yield(20);
        defer { vecPush(logs, "d3") };
        Yield.yield(30);
        999
    } {
        v -> v,
        effect Yield.yield(x), k -> {
            vecPush(vals, intToStr(x));
            if (vecLen(vals) >= maxN) {
                let first = tryDiscontinue(k);
                let second = tryDiscontinue(k);
                vecPush(logs, (if (first) "t1" else "f1") + ":" + (if (second) "t2" else "f2"));
                vecLen(vals) * 100
            } else {
                let r = resumeWith(k, ());
                let after = tryDiscontinue(k);
                if (after) vecPush(logs, "bad_after");
                r
            }
        },
    };
    vecPush(logs, "vals=" + strJoin(vecToList(vals), ","));
    res
}

def runImplicitModes(): String = {
    let logs: Vec String = vecNew();
    let r1 = match (Ask.ask(2) + Ask.ask(3)) {
        v -> v * 10,
        effect Ask.ask(n) -> {
            vecPush(logs, "pre:" + intToStr(n));
            let out = 1 + resume(n * 2);
            vecPush(logs, "post:" + intToStr(n));
            out
        },
    };
    let r2 = match {
        defer { vecPush(logs, "auto_d") };
        let a = Ask.ask(5);
        let b = Ask.ask(-1);
        a + b
    } {
        v -> v,
        effect Ask.ask(n) if (n > 0) -> 10 + resume(n),
        effect Ask.ask(_) -> {
            vecPush(logs, "stop");
            77
        },
    };
    let r3 = match ({ vecPush(logs, "s3"); Ask.ask(4) }) {
        effect Ask.ask(n) -> {
            defer { vecPush(logs, "arm_d") };
            let v = resume(n + 1);
            vecPush(logs, "arm_after");
            v * 2
        },
    };
    intToStr(r1) + ":" + intToStr(r2) + ":" + intToStr(r3) + "|" + strJoin(vecToList(logs), ",")
}

def runSchedulerAndLoop(): String = {
    let out: Vec String = vecNew();
    let q: Vec (Resume Void Void {}) = vecNew();
    let spawn = (tag: String) -> {
        match {
            vecPush(out, tag + "1");
            Yield.yield(());
            vecPush(out, tag + "2");
            Yield.yield(());
            vecPush(out, tag + "3")
        } {
            v -> v,
            effect Yield.yield(_), k -> vecPush(q, k),
        }
    };
    spawn("A");
    spawn("B");
    let idx = cell 0;
    for () {
        if (@idx < vecLen(q)) {
            match vecGet(q, @idx) {
                Some(k) -> { idx <- @idx + 1; applyK(k, ()) },
                None -> idx <- @idx + 1,
            };
            continue()
        }
    };
    let resFn: (Resume Int Int {}, Int) -> Int = resumeWith;
    let discFn: (Resume Int Int {}) -> Void = discontinue;
    let tryFn: (Resume Int Int {}) -> Bool = tryDiscontinue;
    let fc1 = match (Ask.ask(1) + 5) {
        effect Ask.ask(n), k -> resFn(k, n * 10),
    };
    let fc2 = match { defer { vecPush(out, "fc_d") }; Ask.ask(1) } {
        effect Ask.ask(_), k -> {
            discFn(k);
            if (tryFn(k)) 1 else 2
        },
    };
    // CPS while loop trampoline (3,000 iterations — verifies O(1) stack on WasmGC/JS/Interp)
    let wCount = cell 0;
    let wYieldSum = cell 0;
    let wRes = match {
        for (i = 0) {
            if (i < 3000) {
                let cur = i;
                if (cur % 500 == 0) Yield.yield(cur);
                wCount <- @wCount + 1;
                continue(cur + 1)
            }
        };
        @wCount
    } {
        v -> v,
        effect Yield.yield(x), k -> { wYieldSum <- @wYieldSum + x; resumeWith(k, ()) },
    };
    strJoin(vecToList(out), ",") + "|" + intToStr(fc1) + ":" + intToStr(fc2) + "|" + intToStr(wRes) + ":" + intToStr(@wYieldSum)
}

def main(): Void = {
    let logs: Vec String = vecNew();
    let g = runGen(2, logs);
    printLn("G:" + intToStr(g) + "|" + strJoin(vecToList(logs), ","));
    printLn("I:" + runImplicitModes());
    printLn("S:" + runSchedulerAndLoop())
}
EOF

EXPECTED_T01="G:200|d2,d1,t1:f2,vals=10,20
I:102:87:10|pre:2,pre:3,post:3,post:2,auto_d,stop,s3,arm_after,arm_d
S:A1,B1,A2,B2,A3,B3,fc_d|15:2|3000:7500"
run_all_5_modes "t01_core_l3_cps" "$TMP_DIR/t01_core_l3_cps.sdr" "$EXPECTED_T01"

# ============================================================================
# 2. Nested 2-/3-Level L3 + L2 + L1, Escaped Resume, CPS Match Guard & Implicit Abort Defer
# ============================================================================

cat > "$TMP_DIR/t02_nested_escape_cps.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.{intToStr, strJoin}
use std.vec.{Vec, vecNew, vecPush, vecToList}

effect Top { def topOp(x: Int): Int }
effect Mid { def midOp(x: Int): Int }
effect Bot { def botOp(x: Int): Int }
effect Fail { def fail(msg: String): Never }
effect State s { def get(): s, def put(v: s): Void }
effect Yield a { def yield(x: a): Void }
effect Mixed { def peek(): Int, def stop(): Never, def step(x: Int): Int }

def captureEscapedResume(): (Option (Resume Void Int (State Int)), Cell Int) = {
    let st = cell 100;
    let saved: Cell (Option (Resume Void Int (State Int))) = cell None;
    let _ = match {
        match {
            let a = State.get();
            Yield.yield(a);
            let b = State.get();
            State.put(b + 23);
            State.get()
        } {
            v -> v,
            effect Yield.yield(_), k -> { saved <- Some(k); 0 },
        }
    } {
        effect State.get() -> resume(@st),
        effect State.put(v) -> { st <- v; resume(()) },
    };
    (@saved, st)
}

def main(): Void = {
    let logs: Vec String = vecNew();

    // 2a. 3-level nested L3 forwarding + resume + outer discontinue LIFO defer
    let r3res = match {
        match {
            match {
                let a = Bot.botOp(1);
                let b = Top.topOp(a);
                let c = Mid.midOp(b);
                let d = Bot.botOp(c);
                a + b + c + d
            } {
                v -> v + 1,
                effect Bot.botOp(x), k -> resumeWith(k, x * 2),
            }
        } {
            v -> v + 10,
            effect Mid.midOp(x), k -> resumeWith(k, x + 3),
        }
    } {
        v -> v + 100,
        effect Top.topOp(x), k -> resumeWith(k, x * 5),
    };
    // a=2, b=10, c=13, d=26 => sum=51 -> +1=52 -> +10=62 -> +100=162

    let r3disc = match {
        defer { vecPush(logs, "top_d") };
        match {
            defer { vecPush(logs, "mid_d") };
            match {
                defer { vecPush(logs, "bot_d") };
                let a = Bot.botOp(3);
                let b = Top.topOp(a);
                a + b
            } {
                v -> v,
                effect Bot.botOp(x), k -> resumeWith(k, x * 2),
            }
        } {
            v -> v,
            effect Mid.midOp(x), k -> resumeWith(k, x),
        }
    } {
        v -> v,
        effect Top.topOp(x), k -> {
            vecPush(logs, "top_got:" + intToStr(x));
            discontinue(k);
            700 + x
        },
    };

    // 2b. Outer L2 Fail raised inside defer during discontinue
    let rFailDefer = match {
        match {
            defer { vecPush(logs, "fd_d"); Fail.fail("from_defer") };
            let _ = Top.topOp(1);
            "never"
        } {
            v -> v,
            effect Top.topOp(_), k -> { discontinue(k); "after" },
        }
    } {
        v -> v,
        effect Fail.fail(m) -> "fail:" + m,
    };

    // 2c. Inner L2 Fail unwound cleanly by outer L3 discontinue
    let rInnerFail = match {
        match {
            defer { vecPush(logs, "if_d") };
            let x = Top.topOp(7);
            if (x < 0) Fail.fail("neg");
            x
        } {
            v -> v,
            effect Fail.fail(_) -> -1,
        }
    } {
        v -> v,
        effect Top.topOp(x), k -> { discontinue(k); x * 11 },
    };

    // 2d. Mixed L1+L2+L3 single handler
    let mst = cell 5;
    let runMixed = (doStop: Bool) -> match {
        defer { vecPush(logs, "mix_d") };
        let p = Mixed.peek();
        let s = Mixed.step(p);
        if (doStop) Mixed.stop() else s + Mixed.peek()
    } {
        v -> v * 2,
        effect Mixed.peek() -> resume(@mst),
        effect Mixed.stop() -> { vecPush(logs, "mix_stop"); -99 },
        effect Mixed.step(x), k -> { mst <- @mst + x; resumeWith(k, x + 1) },
    };
    let rm1 = runMixed(false);
    let rm2 = runMixed(true);

    // 2e. CPS match guard (guard invokes L3 op)
    let rGuard = match (match 5 {
        n if (Top.topOp(n) > 10) -> n * 10,
        n -> n,
    }) {
        v -> v,
        effect Top.topOp(x), k -> resumeWith(k, x * 3),
    };

    // 2f. Escaped Resume from outer L1 State (Option A lexical capture)
    let (kOpt, origSt) = captureEscapedResume();
    let otherSt = cell 500;
    let rEsc = match (match kOpt {
        Some(k) -> resumeWith(k, ()),
        None -> -1,
    }) {
        effect State.get() -> resume(@otherSt),
        effect State.put(v) -> { otherSt <- v; resume(()) },
    };

    // 2g. Implicit AcL1 arm & implicit arm guard aborting to outer Fail unwinds scrutinee defer
    let rImpAb = match {
        match {
            defer { vecPush(logs, "imp_d") };
            Top.topOp(5)
        } {
            v -> v,
            effect Top.topOp(x) if (if (x == 5) Fail.fail("g_boom") else false) -> resume(x) + 1,
            effect Top.topOp(x) -> resume(x) + 2,
        }
    } {
        v -> "ok:" + intToStr(v),
        effect Fail.fail(m) -> "fail:" + m,
    };

    // 2h. HOF `listMap` with L3 op, short-circuit &&/|| in CPS, and CPS closure capturing outer + CPS-bound locals
    let scCalls = cell 0;
    let rSc = match ({
        let b1 = (Top.topOp(0) > 0) && (Top.topOp(99) > 0);
        let b2 = (Top.topOp(1) > 0) || (Top.topOp(88) > 0);
        let outerY = 10;
        let cpsX = Top.topOp(2);
        let f = () -> outerY + cpsX + Top.topOp(3);
        let clsSum = f() + f();
        let mapped = match [1, 2, 3] {
            xs -> {
                let acc = cell 0;
                let cur = cell xs;
                for () {
                    if (match @cur { Nil -> false, _ -> true }) {
                        match @cur {
                            Cons(h, t) -> { acc <- @acc + Top.topOp(h); cur <- t },
                            Nil -> (),
                        };
                        continue()
                    }
                };
                @acc
            },
        };
        (if (!b1 && b2) 1 else 0) * 1000 + clsSum + mapped
    }) {
        v -> v,
        effect Top.topOp(x), k -> { scCalls <- @scCalls + 1; resumeWith(k, x * 2) },
    };
    // b1: topOp(0)=0 -> false (skips 99); b2: topOp(1)=2>0 -> true (skips 88)
    // cpsX=4; f()=10+4+6=20 -> clsSum=40; mapped=2+4+6=12; scCalls = 1+1+1+2+3 = 8; rSc=1052

    printLn(
        intToStr(r3res) + "|" + intToStr(r3disc) + "|" + rFailDefer + "|" + intToStr(rInnerFail) + "|" +
        intToStr(rm1) + ":" + intToStr(rm2) + "|" + intToStr(rGuard) + "|" +
        intToStr(rEsc) + ":" + intToStr(@origSt) + ":" + intToStr(@otherSt) + "|" + rImpAb + "|" +
        intToStr(rSc) + ":" + intToStr(@scCalls) + "|" +
        strJoin(vecToList(logs), ",")
    )
}
EOF

EXPECTED_T02="162|706|fail:from_defer|77|32:-99|50|123:123:500|fail:g_boom|1052:8|top_got:6,bot_d,mid_d,top_d,fd_d,if_d,mix_d,mix_d,mix_stop,imp_d"
run_all_5_modes "t02_nested_escape_cps" "$TMP_DIR/t02_nested_escape_cps.sdr" "$EXPECTED_T02"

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

cat > "$TMP_DIR/t04_pure_l1_l2.sdr" << 'EOF'
use std.result.{Result, Ok, Err}
use std.str.intToStr
effect State s { def get(): s, def put(v: s): Void }
effect Ask r { def ask(): r }
effect Fail e { def fail(err: e): Never }

def main(): Void = {
    let st = cell 10;
    let res = match (match (match {
        let x = State.get() + Ask.ask();
        State.put(x * 2);
        if (x < 0) Fail.fail("bad");
        Ok(x)
    } {
        v -> v,
        effect Fail.fail(e) -> Err(e),
    }) {
        effect Ask.ask() -> resume(5),
    }) {
        effect State.get() -> resume(@st),
        effect State.put(v) -> { st <- v; resume(()) },
    };
    let out = match res { Ok(v) -> v + @st, Err(_) -> 0 };
    printLn(intToStr(out))
}
EOF
run_all_5_modes "t04_pure_l1_l2" "$TMP_DIR/t04_pure_l1_l2.sdr" "45"
# Positive control + negative assertion on Core IR (both JS and WasmGC targets)
for tgt in js wasm-gc; do
    ext="mjs"
    if [ "$tgt" = "wasm-gc" ]; then ext="wasm"; fi
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target "$tgt" -O2 --dump-core "$TMP_DIR/t04_pos_${tgt}.core" "$TMP_DIR/t01_core_l3_cps.sdr" -o "$TMP_DIR/t04_pos_${tgt}.${ext}"
    if ! grep -Fq '$EffCpsStep' "$TMP_DIR/t04_pos_${tgt}.core" || ! grep -Fq '$eff$cps$' "$TMP_DIR/t04_pos_${tgt}.core"; then
        echo "FAIL [t04_zero_cps_pos_control_${tgt}]: positive control L3 Core IR must contain CPS symbols" >&2
        exit 1
    fi
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target "$tgt" -O2 --dump-core "$TMP_DIR/t04_neg_${tgt}.core" "$TMP_DIR/t04_pure_l1_l2.sdr" -o "$TMP_DIR/t04_neg_${tgt}.${ext}"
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
cat > "$TMP_DIR/t04b_p1_1_shadowing.sdr" << 'EOF'
use std.str.{intToStr}
effect Ask { def ask(n: Int): Int }

def main(): Void = {
    let rLex = match {
        let x = 1;
        let y = { let x = 9; Ask.ask(x) };
        100 * x + y
    } {
        v -> v,
        effect Ask.ask(n), k -> resumeWith(k, n),
    };
    let rType = match {
        let x = 1;
        let y = { let x = "abc"; Ask.ask(strLen(x)) };
        100 * x + y
    } {
        v -> v,
        effect Ask.ask(n), k -> resumeWith(k, n),
    };
    let log = cell 0;
    let rDefer = match {
        let x = 1;
        defer { log <- x };
        let x = 9;
        Ask.ask(x)
    } {
        v -> v,
        effect Ask.ask(n), k -> { discontinue(k); n },
    };
    let rCls = match {
        let x = 1;
        let y = { let x = 9; Ask.ask(x) };
        let f = () -> 100 * x + y;
        f()
    } {
        v -> v,
        effect Ask.ask(n), k -> resumeWith(k, n),
    };
    let rPat = match {
        let x = 1;
        let y = match 9 { x -> Ask.ask(x) };
        100 * x + y
    } {
        v -> v,
        effect Ask.ask(n), k -> resumeWith(k, n),
    };
    printLn(intToStr(rLex) + "|" + intToStr(rType) + "|" + intToStr(rDefer) + ":" + intToStr(@log) + "|" + intToStr(rCls) + "|" + intToStr(rPat))
}
EOF
run_all_5_modes "t04b_p1_1_shadowing" "$TMP_DIR/t04b_p1_1_shadowing.sdr" "109|103|9:1|109|109"

# P1-2: Single-evaluation match scrutinee across failing CPS guards, pattern mismatches & cell mutation
cat > "$TMP_DIR/t04b_p1_2_guard_single_eval.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ok(tag: Int): Bool }

def main(): Void = {
    let count1 = cell 0;
    let r1 = match (match { count1 <- @count1 + 1; @count1 } {
        0 if (Ask.ok(0)) -> 80,
        n if (Ask.ok(1)) -> 90,
        n if (Ask.ok(2)) -> 95,
        n -> n,
    }) {
        v -> v,
        effect Ask.ok(_), k -> resumeWith(k, false),
    };
    let n2 = cell 1;
    let r2 = match (match @n2 {
        v if (Ask.ok(10)) -> 90,
        v -> v,
    }) {
        v -> v,
        effect Ask.ok(_), k -> { n2 <- 2; resumeWith(k, false) },
    };
    printLn(intToStr(r1) + ":" + intToStr(@count1) + "|" + intToStr(r2) + ":" + intToStr(@n2))
}
EOF
run_all_5_modes "t04b_p1_2_guard_single_eval" "$TMP_DIR/t04b_p1_2_guard_single_eval.sdr" "1:1|1:2"

# P1-3: O(1)-stack 3,000-yield tail-resume (single L3 + outer-L2 + L3 across all 7 modes; nested 2-level L3 across CPS & native -O2)
cat > "$TMP_DIR/t04b_p1_3_trampoline_3000.sdr" << 'EOF'
use std.str.intToStr
effect Yield { def send(x: Int): Void }
effect Fail { def fail(msg: String): Never }

def main(): Void = {
    // 1. Direct outer (!outerCps, !outerAb): 3,000 tail-resumed yields
    let n1 = cell 0;
    let r1 = match {
        for () {
            if (@n1 < 3000) {
                Yield.send(@n1);
                n1 <- @n1 + 1;
                continue()
            }
        };
        @n1
    } {
        v -> v,
        effect Yield.send(_), k -> resumeWith(k, ()),
    };
    // 2. Outer L2 Fail + inner L3 Yield (!outerCps, outerAb): 3,000 tail-resumed yields
    let n2 = cell 0;
    let r2 = match (match {
        for () {
            if (@n2 < 3000) {
                Yield.send(@n2);
                n2 <- @n2 + 1;
                continue()
            }
        };
        @n2
    } {
        v -> v,
        effect Yield.send(x), k -> if (x < 0) Fail.fail("neg") else resumeWith(k, ()),
    }) {
        v -> v,
        effect Fail.fail(_) -> -1,
    };
    printLn(intToStr(r1) + ":" + intToStr(r2))
}
EOF
run_all_5_modes "t04b_p1_3_trampoline_3000" "$TMP_DIR/t04b_p1_3_trampoline_3000.sdr" "3000:3000"

# P1-3 (Round 2 unified CPS calling convention): O(1)-stack 3,000-yield tail-resume across
# L2-guarded `match` (true / false / abort), `let f = resumeWith` alias, generic `applyK`,
# ADT-wrapped `Resume`, and non-tail `resume` + LIFO `defer` cleanup — zero syntax whitelisting.
cat > "$TMP_DIR/t04b_p1_3_unified_tail_cps.sdr" << 'EOF'
use std.str.intToStr
effect Yield { def send(x: Int): Void }
effect YieldInt { def ask(x: Int): Int }
effect Fail { def fail(msg: String): Never }

data Job { Job(Resume Void Int {}) }

def positive(x: Int): Bool / Fail = if (x < 0) Fail.fail("neg") else x >= 0
def checkStop(x: Int): Bool / Fail = if (x == 3) false else x >= 0
def checkAbort(x: Int): Bool / Fail = if (x == 3) Fail.fail("boom") else x >= 0
def checkGuard(x: Int): Bool / Fail = if (x == 99) Fail.fail("boom") else x > 0

def applyK(k: Resume a r e, v: a): r / e = resumeWith(k, v)
def runJob(j: Job): Int = match j { Job(k) -> resumeWith(k, ()) }

def runYieldLoop(limit: Int): Int / Yield = {
    let n = for (n = 0) {
        if (n < limit) {
            Yield.send(n);
            continue(n + 1)
        } else n
    };
    n
}

def main(): Void = {
    // 1. L2 Fail-guarded `match` (true branch, 3,000 yields)
    let rGuardTrue = match (match runYieldLoop(3000) {
        v -> v,
        effect Yield.send(x), k -> match x {
            n if (positive(n)) -> resumeWith(k, ()),
            _ -> { discontinue(k); -7 },
        },
    }) {
        v -> v,
        effect Fail.fail(_) -> -1,
    };
    // 2. L2 Fail-guarded `match` (false branch at x == 3 -> -7)
    let rGuardFalse = match (match runYieldLoop(3000) {
        v -> v,
        effect Yield.send(x), k -> match x {
            n if (checkStop(n)) -> resumeWith(k, ()),
            _ -> { discontinue(k); -7 },
        },
    }) {
        v -> v,
        effect Fail.fail(_) -> -1,
    };
    // 3. L2 Fail-guarded `match` (guard aborts Fail at x == 3 -> -1)
    let rGuardAbort = match (match runYieldLoop(3000) {
        v -> v,
        effect Yield.send(x), k -> match x {
            n if (checkAbort(n)) -> resumeWith(k, ()),
            _ -> { discontinue(k); -7 },
        },
    }) {
        v -> v,
        effect Fail.fail(_) -> -1,
    };
    // 4. First-class `let f = resumeWith` alias (3,000 yields)
    let rAlias = match runYieldLoop(3000) {
        v -> v,
        effect Yield.send(_), k -> { let f = resumeWith; f(k, ()) },
    };
    // 5. Generic higher-order `applyK` forwarding (3,000 yields)
    let rHelper = match runYieldLoop(3000) {
        v -> v,
        effect Yield.send(_), k -> applyK(k, ()),
    };
    // 6. ADT-wrapped `Resume` forwarding (3,000 yields)
    let rAdt = match runYieldLoop(3000) {
        v -> v,
        effect Yield.send(_), k -> runJob(Job(k)),
    };
    // 7. Non-tail `resume` + LIFO `defer` cleanup inside L2-guarded `match`
    let log = cell "";
    let rNonTail = match (match {
        defer { log <- @log + "D1:" };
        let a = YieldInt.ask(1);
        defer { log <- @log + "D2:" };
        let b = YieldInt.ask(2);
        a + b
    } {
        v -> v * 10,
        effect YieldInt.ask(x), k -> match x {
            n if (checkGuard(n)) -> {
                defer { log <- @log + "H" + intToStr(n) + ":" };
                n + resumeWith(k, n * 3)
            },
            _ -> -7,
        },
    }) {
        v -> v,
        effect Fail.fail(_) -> -1,
    };
    printLn(
        intToStr(rGuardTrue) + ":" + intToStr(rGuardFalse) + ":" + intToStr(rGuardAbort)
        + ":" + intToStr(rAlias) + ":" + intToStr(rHelper) + ":" + intToStr(rAdt)
        + ":" + intToStr(rNonTail) + "|" + @log
    )
}
EOF
run_all_5_modes "t04b_p1_3_unified_tail_cps" "$TMP_DIR/t04b_p1_3_unified_tail_cps.sdr" "3000:-7:-1:3000:3000:3000:93|D2:D1:H2:H1:"

repl_tail_out="$(printf ':load %s\nmain()\n:quit\n' "$TMP_DIR/t04b_p1_3_unified_tail_cps.sdr" | "$ABS_SIDRA_BIN" repl --no-project 2>&1)"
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
cat > "$TMP_DIR/t08a_ord1.sdr" << 'EOF'
use std.str.intToStr
effect State s { def get(): s, def put(v: s): Void }
effect Yield a { def yield(x: a): Void }
def work(): Void / {State Int, Yield Int} = {
    let a = State.get();
    Yield.yield(a);
    State.put(a + 5);
    Yield.yield(State.get())
}
def main(): Void = {
    let st = cell 10;
    let acc = cell 0;
    let _ = match (match work() {
        () -> (),
        effect Yield.yield(x), k -> { acc <- @acc + x; resumeWith(k, ()) },
    }) {
        effect State.get() -> resume(@st),
        effect State.put(v) -> { st <- v; resume(()) },
    };
    printLn(intToStr(@acc) + ":" + intToStr(@st))
}
EOF
cat > "$TMP_DIR/t08a_ord2.sdr" << 'EOF'
use std.str.intToStr
effect Yield a { def yield(x: a): Void }
effect State s { def get(): s, def put(v: s): Void }
def work(): Void / {Yield Int, State Int} = {
    let a = State.get();
    Yield.yield(a);
    State.put(a + 5);
    Yield.yield(State.get())
}
def main(): Void = {
    let st = cell 10;
    let acc = cell 0;
    let _ = match (match work() {
        effect Yield.yield(x), k -> { acc <- @acc + x; resumeWith(k, ()) },
        () -> (),
    }) {
        effect State.put(v) -> { st <- v; resume(()) },
        effect State.get() -> resume(@st),
    };
    printLn(intToStr(@acc) + ":" + intToStr(@st))
}
EOF
run_all_5_modes "t08a_ord1" "$TMP_DIR/t08a_ord1.sdr" "25:15"
run_all_5_modes "t08a_ord2" "$TMP_DIR/t08a_ord2.sdr" "25:15"

# Invariant 2: Diamond DAG + Resume subeffect coercion (pure -> L1 & pure -> L3 CPS) across all 5 modes
cat > "$TMP_DIR/t08b_dag_coerce.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
effect Yield { def y(x: Int): Int }
effect Ask { def a(): Int }
effect OuterL3 { def o(x: Int): Int }

def widenToAsk(k: Resume Int Int {}): Resume Int Int Ask = k
def widenToL3(k: Resume Int Int {}): Resume Int Int OuterL3 = k
def l0(x: Int): Int / Yield = Yield.y(x)
def l1(x: Int): Int / Yield = l0(x) + l0(x + 1)
def l2(x: Int): Int / Yield = l1(x) + l1(x)
def l3(x: Int): Int / Yield = l2(x) + l2(x)
def l4(x: Int): Int / Yield = l3(x) + l3(x)

def main(): Void = {
    let saved1: Cell (Option (Resume Int Int {})) = cell None;
    let _ = match (Yield.y(3) + 2) {
        effect Yield.y(_), k -> { saved1 <- Some(k); 0 },
    };
    let r1 = match (match @saved1 {
        Some(k) -> resumeWith(widenToAsk(k), 3 + Ask.a()),
        None -> 0,
    }) {
        effect Ask.a() -> resume(10),
    };
    let saved2: Cell (Option (Resume Int Int {})) = cell None;
    let _ = match (Yield.y(4) + 1) {
        effect Yield.y(_), k -> { saved2 <- Some(k); 0 },
    };
    let r2 = match (match @saved2 {
        Some(k) -> resumeWith(widenToL3(k), OuterL3.o(5)),
        None -> 0,
    }) {
        effect OuterL3.o(x), k -> resumeWith(k, x * 2),
    };
    let r3 = match l4(1) {
        effect Yield.y(v), k -> resumeWith(k, v * 2),
    };
    printLn(intToStr(r1) + ":" + intToStr(r2) + ":" + intToStr(r3))
}
EOF
run_all_5_modes "t08b_dag_coerce" "$TMP_DIR/t08b_dag_coerce.sdr" "15:11:48"

# Invariant 3: Shadowing (`resume` shadowing), HOF `listMap` in CPS, & `!Send (Resume)`
cat > "$TMP_DIR/t08c_shadow.sdr" << 'EOF'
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
run_all_5_modes "t08c_shadow" "$TMP_DIR/t08c_shadow.sdr" "607:42"

cat > "$TMP_DIR/t08c_hof_cps.sdr" << 'EOF'
use std.list.{listMap}
use std.str.{intToStr, strJoin}
effect Yield { def y(x: Int): Int }
def main(): Void = {
    let ys = match listMap([1, 2, 3], x -> Yield.y(x)) {
        v -> v,
        effect Yield.y(n), k -> resumeWith(k, n * 10),
    };
    printLn(strJoin(listMap(ys, intToStr), ","))
}
EOF
run_all_5_modes "t08c_hof_cps" "$TMP_DIR/t08c_hof_cps.sdr" "10,20,30"

cat > "$TMP_DIR/t08c_not_send_resume.sdr" << 'EOF'
use std.conc.{spawn, await}
effect Yield { def y(): Void }
def main(): Void = {
    match Yield.y() {
        () -> (),
        effect Yield.y(), k -> {
            let t = spawn(() -> resumeWith(k, ()));
            await(t)
        },
    }
}
EOF
set +e
ns_out="$("$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/t08c_not_send_resume.sdr" 2>&1)"
ns_rc=$?
set -e
if [ "$ns_rc" -eq 0 ] || ! printf '%s\n' "$ns_out" | grep -Eq "Send|!Send|Resume"; then
    echo "FAIL [t08c_not_send_resume]: expected !Send rejection for Resume in spawn (rc=$ns_rc, out=$ns_out)" >&2
    exit 1
fi
echo "PASS [t08c_not_send_resume]"
PASS=$((PASS + 1))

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
use std.list.{listMap, listRev}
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
    printLn(strJoin(listMap(listRev(@ys), intToStr), ",") + "|" + intToStr(@st))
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
use std.list.{listMap, listRev}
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
    printLn(strJoin(listMap(listRev(@ys), intToStr), ",") + "|" + intToStr(@st))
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

if command -v z3 >/dev/null 2>&1; then
    cat > "$TMP_DIR/t08e_verify_pure_ensures.sdr" << 'EOF'
effect Ask { def ask(): Int }
def clampNonNeg(x: Int): Int
    ensures r -> r >= 0
= if (x >= 0) x else 0
def useEff(): Int = match Ask.ask() { effect Ask.ask(), k -> resumeWith(k, 7) }
EOF
    ver_ok_out="$("$ABS_SIDRA_BIN" verify --no-project --no-cache --json "$TMP_DIR/t08e_verify_pure_ensures.sdr" 2>&1)"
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
cat > "$TMP_DIR/t09_s0_runtime_parity.sdr" << 'EOF'
use std.str.{intToStr, strJoin}
use std.list.{listMap}
use std.vec.{Vec, vecNew, vecPush, vecPop, vecLen, vecToList}

type ClockFn = () -> Int / Clock
data Runner { run: ClockFn }

concept Ticker a {
    def tick(x: a): Int / Clock,
    def tickTwice(x: a): Int / Clock = tick(x) + tick(x),
}

concept EffRunner a {
    def runWith(x: a, f: () -> b / e): b / e,
}

effect Clock { def nowMs(): Int }
effect Cmd { def run(b: Bool): Int }
effect Yield a { def yield(x: a): Void }

instance Ticker Int {
    def tick(x: Int): Int / Clock = Clock.nowMs() + x
}

instance EffRunner Int {
    def runWith(x: Int, f: () -> b / e): b / e = f()
}

def (Eq a) => filterMap(xs: List a, skip: a, f: a -> b): List b = match xs {
    Nil -> Nil,
    Cons(h, t) -> if (h == skip) filterMap(t, skip, f) else Cons(f(h), filterMap(t, skip, f)),
}

def main(): Void = {
    // 1. S0-4 multi-arm pattern matching (L1 & L3)
    let rL1 = match (Cmd.run(true) + Cmd.run(false)) {
        effect Cmd.run(true) -> resume(10),
        effect Cmd.run(false) -> resume(25),
    };
    let rL3 = match (Cmd.run(true) + Cmd.run(false)) {
        effect Cmd.run(true), k -> resumeWith(k, 3) + 1,
        effect Cmd.run(false), k -> resumeWith(k, 4) + 2,
    };

    // 2. S0-4 explicit `, _k` and `, _` auto-tryDiscontinue unwinds scrutinee defers in LIFO order
    let logs: Vec String = vecNew();
    let rDisc1 = match {
        defer { vecPush(logs, "d1") };
        defer { vecPush(logs, "d2") };
        Yield.yield(77);
        0
    } {
        v -> v,
        effect Yield.yield(n), _k -> {
            vecPush(logs, "arm1");
            n
        },
    };
    let rDisc2 = match {
        defer { vecPush(logs, "d3") };
        Yield.yield(88);
        0
    } {
        v -> v,
        effect Yield.yield(n), unusedK -> {
            vecPush(logs, "arm2");
            n
        },
    };

    // 3. Escaping explicit `, k` stored in a Vec is NOT prematurely discontinued
    let q: Vec (Resume Void Int {}) = vecNew();
    let rEsc0 = match {
        defer { vecPush(logs, "esc_d") };
        Yield.yield(99);
        500
    } {
        v -> v,
        effect Yield.yield(_), k -> {
            vecPush(q, k);
            1
        },
    };
    let rEsc1 = match vecPop(q) {
        Some(k) -> resumeWith(k, ()),
        None -> -1,
    };

    // 4. S0-5 data Runner + concept Ticker + concept EffRunner + S0-6 prefix-constrained HOF
    let runner = Runner { run: () -> Clock.nowMs() };
    let rS05 = match (
        runner.run()
        + tick(5)
        + tickTwice(2)
        + runWith(0, () -> Clock.nowMs())
    ) {
        effect Clock.nowMs() -> resume(10),
    };
    let rS06 = match filterMap([1, 2, 3], 2, x -> x + Clock.nowMs()) {
        effect Clock.nowMs() -> resume(100),
    };

    printLn(
        intToStr(rL1) + ":" + intToStr(rL3)
        + "|" + intToStr(rDisc1) + ":" + intToStr(rDisc2)
        + "|" + intToStr(rEsc0) + ":" + intToStr(rEsc1)
        + "|" + strJoin(vecToList(logs), ",")
        + "|" + intToStr(rS05)
        + "|" + strJoin(listMap(rS06, intToStr), ",")
    )
}
EOF
run_all_5_modes "t09_s0_runtime_parity" "$TMP_DIR/t09_s0_runtime_parity.sdr" "35:10|77:88|1:500|d2,d1,arm1,d3,arm2,esc_d|59|101,103"

echo "PASS [effects_pr4a]: all $PASS algebraic effects PR 4a checks passed!"

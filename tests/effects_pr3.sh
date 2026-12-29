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

run_native_3_modes() {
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
}

run_native_evac_gc() {
    prefix="$1"
    src="$2"
    expected="$3"
    extra_env="${4:-}"

    "$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$src" -o "$TMP_DIR/${prefix}_gc$EXE_EXT"
    out="$(eval "$extra_env SIDRA_GC_EVAC_ALWAYS=1 SIDRA_GC_POISON=1 SIDRA_GC_HEAP_WORDS=4096 \"\$TMP_DIR/${prefix}_gc\$EXE_EXT\"")"
    assert_eq "${prefix}_evac_gc" "$expected" "$out"
}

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

cat > "$TMP_DIR/t01_core_l3.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.{intToStr, strJoin}
use std.vec.{Vec, vecNew, vecPush, vecLen, vecGet, vecToList}

effect Yield a {
    def yield(x: a): Void,
}

effect Ask {
    def ask(n: Int): Int,
}

effect Log {
    def log(msg: String): Void,
}

def applyK(k: Resume a r e, v: a): r / e = resumeWith(k, v)

def discardK(k: Resume a r e): Bool / e = tryDiscontinue(k)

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
    // Non-tail implicit resume across multiple asks
    let r1 = match (Ask.ask(2) + Ask.ask(3)) {
        v -> v * 10,
        effect Ask.ask(n) -> {
            vecPush(logs, "pre:" + intToStr(n));
            let out = 1 + resume(n * 2);
            vecPush(logs, "post:" + intToStr(n));
            out
        },
    };
    // Conditional implicit resume: when branch does not resume, auto-tryDiscontinue unwinds defer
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
    // Implicit resume inside defer-bearing arm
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

def runScheduler(): String = {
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
                Some(k) -> {
                    idx <- @idx + 1;
                    applyK(k, ())
                },
                None -> idx <- @idx + 1,
            };
            continue()
        }
    };
    // First-class primitive references (resume, discontinue, tryDiscontinue)
    let resFn: (Resume Int Int {}, Int) -> Int = resumeWith;
    let discFn: (Resume Int Int {}) -> Void = discontinue;
    let tryFn: (Resume Int Int {}) -> Bool = tryDiscontinue;
    let fc1 = match (Ask.ask(1) + 5) {
        effect Ask.ask(n), k -> resFn(k, n * 10),
    };
    let fc2 = match { defer { vecPush(out, "fc_d") }; Ask.ask(1) } {
        effect Ask.ask(_), k -> {
            discFn(k);
            let again = tryFn(k);
            if (again) 1 else 2
        },
    };
    strJoin(vecToList(out), ",") + "|" + intToStr(fc1) + ":" + intToStr(fc2)
}

def main(): Void = {
    let logs: Vec String = vecNew();
    let g = runGen(2, logs);
    printLn("G:" + intToStr(g) + "|" + strJoin(vecToList(logs), ","));
    printLn("I:" + runImplicitModes());
    printLn("S:" + runScheduler())
}
EOF

EXPECTED_T01="G:200|d2,d1,t1:f2,vals=10,20
I:102:87:10|pre:2,pre:3,post:3,post:2,auto_d,stop,s3,arm_after,arm_d
S:A1,B1,A2,B2,A3,B3,fc_d|15:2"
run_native_3_modes "t01_core_l3" "$TMP_DIR/t01_core_l3.sdr" "$EXPECTED_T01"
run_native_evac_gc "t01_core_l3" "$TMP_DIR/t01_core_l3.sdr" "$EXPECTED_T01"

# ============================================================================
# 2. Nested Layer 3 + Layer 2 + Layer 1 Composition
# ============================================================================

cat > "$TMP_DIR/t02_nested_mixed.sdr" << 'EOF'
use std.str.{intToStr, strJoin}
use std.vec.{Vec, vecNew, vecPush, vecToList}

effect Outer { def outOp(x: Int): Int }
effect Inner { def inOp(y: Int): Int }
effect Fail { def fail(msg: String): Never }
effect Mixed {
    def peek(): Int,
    def stop(): Never,
    def step(x: Int): Int,
}

def main(): Void = {
    let logs: Vec String = vecNew();

    // 2a. Nested L3 calling outer L3; outer discontinue unwinds inner defer
    let r2a = match {
        defer { vecPush(logs, "outer_d") };
        match {
            defer { vecPush(logs, "inner_d") };
            let a = Inner.inOp(10);
            let b = Outer.outOp(a);
            a + b
        } {
            v -> v + 1,
            effect Inner.inOp(y), k -> resumeWith(k, y * 2),
        }
    } {
        v -> v,
        effect Outer.outOp(x), k -> {
            vecPush(logs, "got_out:" + intToStr(x));
            discontinue(k);
            500 + x
        },
    };

    // 2b. Nested L3 inside L3 arm body
    let r2b = match (Outer.outOp(3) + 1) {
        effect Outer.outOp(x), k -> {
            let y = match (Inner.inOp(x) + 10) {
                effect Inner.inOp(z) -> 1 + resume(z * 4),
            };
            resumeWith(k, y)
        },
    };

    // 2c. Outer L2 Fail raised inside L3 scrutinee & inside defer during discontinue
    let r2c1 = match {
        match {
            defer { vecPush(logs, "c1_d") };
            let a = Outer.outOp(1);
            Fail.fail("from_scrut");
            a
        } {
            v -> "ok:" + intToStr(v),
            effect Outer.outOp(x), k -> resumeWith(k, x + 1),
        }
    } {
        v -> v,
        effect Fail.fail(m) -> "fail:" + m,
    };

    let r2c2 = match {
        match {
            defer {
                vecPush(logs, "c2_d");
                Fail.fail("from_defer")
            };
            let _ = Outer.outOp(2);
            "never"
        } {
            v -> v,
            effect Outer.outOp(_), k -> {
                discontinue(k);
                "after_disc"
            },
        }
    } {
        v -> v,
        effect Fail.fail(m) -> "fail:" + m,
    };

    // 2d. Inner L2 Fail inside L3 scrutinee unwound cleanly by outer discontinue
    let r2d = match {
        match {
            defer { vecPush(logs, "d_inner_l2") };
            let x = Outer.outOp(7);
            if (x < 0) Fail.fail("neg");
            x
        } {
            v -> v,
            effect Fail.fail(_) -> -1,
        }
    } {
        v -> v,
        effect Outer.outOp(x), k -> {
            discontinue(k);
            x * 11
        },
    };

    // 2e. Mixed L1 (peek) + L2 (Never stop) + L3 (step, k) in a single handler
    let st = cell 5;
    let runMixed = (doStop: Bool) -> match {
        defer { vecPush(logs, "mix_d") };
        let p = Mixed.peek();
        let s = Mixed.step(p);
        if (doStop) {
            Mixed.stop()
        } else {
            s + Mixed.peek()
        }
    } {
        v -> v * 2,
        effect Mixed.peek() -> resume(@st),
        effect Mixed.stop() -> {
            vecPush(logs, "mix_stop");
            -99
        },
        effect Mixed.step(x), k -> {
            st <- @st + x;
            resumeWith(k, x + 1)
        },
    };
    let r2e1 = runMixed(false);
    let r2e2 = runMixed(true);

    printLn(
        intToStr(r2a) + "|" + intToStr(r2b) + "|" + r2c1 + "|" + r2c2 + "|" +
        intToStr(r2d) + "|" + intToStr(r2e1) + "|" + intToStr(r2e2) + "|" +
        strJoin(vecToList(logs), ",")
    )
}
EOF

EXPECTED_T02="520|24|fail:from_scrut|fail:from_defer|77|32|-99|got_out:20,inner_d,outer_d,c1_d,c2_d,d_inner_l2,mix_d,mix_d,mix_stop"
run_native_3_modes "t02_nested_mixed" "$TMP_DIR/t02_nested_mixed.sdr" "$EXPECTED_T02"
run_native_evac_gc "t02_nested_mixed" "$TMP_DIR/t02_nested_mixed.sdr" "$EXPECTED_T02"

# ============================================================================
# 3. Option A `$ev$heap$` Escape, Transitive `Resume`-in-`Resume` Major GC,
#    and 300+ Forgotten `Resume` Phase 2 Stack Reclamation
# ============================================================================

cat > "$TMP_DIR/t03_heap_ev_and_gc.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.{intToStr}
use std.vec.{Vec, vecNew, vecPush}

extern "rc_trim" def gcCollectMajor(): Void

effect State s {
    def get(): s,
    def put(v: s): Void,
}

effect Yield a {
    def yield(x: a): Void,
}

effect Ask {
    def ask(s: String): String,
}

def captureEscapingResume(): (Option (Resume Void Int (State Int)), Cell Int) = {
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
            effect Yield.yield(_), k -> {
                saved <- Some(k);
                0
            },
        }
    } {
        effect State.get() -> resume(@st),
        effect State.put(v) -> { st <- v; resume(()) },
    };
    (@saved, st)
}

def testTransitiveLiveConts(): String = {
    let outerSaved: Cell (Option (Resume String String {})) = cell None;
    let _ = match {
        let prefix = "outer-" + intToStr(1);
        let innerSaved: Cell (Option (Resume String String Ask)) = cell None;
        let _ = match {
            let mid = "inner-" + Ask.ask("go");
            mid + "!"
        } {
            v -> v,
            effect Ask.ask(tag), kIn -> {
                innerSaved <- Some(kIn);
                tag
            },
        };
        let tok = Ask.ask(prefix);
        match @innerSaved {
            Some(kIn) -> prefix + ":" + resumeWith(kIn, tok),
            None -> "missing_inner",
        }
    } {
        v -> v,
        effect Ask.ask(_), kOut -> {
            outerSaved <- Some(kOut);
            "paused"
        },
    };
    // Force multiple Major GC cycles + heap churn while outerSaved holds innerSaved on its stack
    for (i = 0) {
        if (i < 50) {
            let _ = "churn-" + intToStr(i) + "-" + intToStr(i * 7);
            if (i % 10 == 0) gcCollectMajor();
            continue(i + 1)
        }
    };
    match @outerSaved {
        Some(kOut) -> resumeWith(kOut, "ok"),
        None -> "missing_outer",
    }
}

def testForgottenReclamation(): Int = {

    // 320 iterations > 256-slot stack pool: verifies Phase 2 GC reclamation reuses stacks
    let sum = for (sum = 0, i = 0) {
        if (i < 320) {
            let cur = i;
            let v = match {
                let s = "keep-" + intToStr(cur);
                Yield.yield(strLen(s));
                9999
            } {
                v -> v,
                effect Yield.yield(n), _k -> n,
            };
            let sum = sum + v;
            if (cur % 32 == 31) gcCollectMajor();
            continue(sum, cur + 1)
        } else sum
    };
    gcCollectMajor();
    sum
}

def main(): Void = {
    // 3a. Escaping Resume uses heap-promoted `$ev$heap$` after State handler returned
    let (kOpt, stCell) = captureEscapingResume();
    let beforeSt = @stCell;
    let junk: Vec String = vecNew();
    for (j = 0) {
        if (j < 60) {
            vecPush(junk, "junk-" + intToStr(j));
            continue(j + 1)
        }
    };
    gcCollectMajor();
    let resumedVal = match kOpt {
        Some(k) -> match resumeWith(k, ()) {
            effect State.get() -> resume(200),
            effect State.put(_) -> resume(()),
        },
        None -> -1,
    };
    let afterSt = @stCell;
    // 3b. Transitive live Resume-in-Resume across evacuating Major GC
    let trans = testTransitiveLiveConts();
    // 3c. 320 forgotten Resumes reclaimed via GC Phase 2 cleanup
    let forg = testForgottenReclamation();
    printLn(intToStr(beforeSt) + ":" + intToStr(resumedVal) + ":" + intToStr(afterSt) + "|" + trans + "|" + intToStr(forg))
}
EOF

# Expected sum of strLen("keep-" + intToStr(i)) for i in 0..319:
# 0..9: 10 * 6 = 60
# 10..99: 90 * 7 = 630
# 100..319: 220 * 8 = 1760
# total = 2450
EXPECTED_T03="100:123:123|outer-1:inner-ok!|2450"
run_native_evac_gc "t03_heap_ev_and_gc" "$TMP_DIR/t03_heap_ev_and_gc.sdr" "$EXPECTED_T03"

# ============================================================================
# 4. M:N `fiberSpawn` + `fiberYield` Interop with Layer 3
# ============================================================================

cat > "$TMP_DIR/t04_l3_in_mn_fiber.sdr" << 'EOF'
use std.conc.{Fiber, fiberSpawn, fiberAwait, fiberYield}
use std.option.{Option, Some, None}
use std.str.{intToStr}
use std.vec.{Vec, vecNew, vecPush, vecGet, vecLen}

effect Yield { def yield(x: Int): Int }

def workerTask(id: Int): Int = {
    let deferHit = cell 0;
    let total = match {
        defer { deferHit <- @deferHit + 1 };
        let a = Yield.yield(id * 10 + 1);
        fiberYield();
        let b = Yield.yield(id * 10 + 2);
        fiberYield();
        a + b
    } {
        v -> v,
        effect Yield.yield(x), k -> {
            fiberYield();
            if (id % 3 == 0 && x % 10 == 2) {
                discontinue(k);
                x * 2
            } else {
                resumeWith(k, x + 1)
            }
        },
    };
    if (@deferHit != 1) panic("defer missed in fiber worker " + intToStr(id));
    total
}

def main(): Void = {
    let handles: Vec (Fiber Int) = vecNew();
    for (i = 0) {
        if (i < 16) {
            let id = i;
            vecPush(handles, fiberSpawn(() -> workerTask(id)));
            continue(id + 1)
        }
    };
    let sum = cell 0;
    for (j = 0) {
        if (j < vecLen(handles)) {
            match vecGet(handles, j) {
                Some(h) -> sum <- @sum + fiberAwait(h),
                None -> (),
            };
            continue(j + 1)
        }
    };
    printLn(intToStr(@sum))
}
EOF

# Expected sum for id=0..15:
# if id%3 == 0 (id in 0,3,6,9,12,15): (id*10+2)*2 = 20*id + 4 -> sum = 20*45 + 24 = 924
# else (10 ids, sum of ids = 120 - 45 = 75): (id*10+2) + (id*10+3) = 20*id + 5 -> sum = 20*75 + 50 = 1550
# total = 924 + 1550 = 2474
run_native_evac_gc "t04_l3_in_mn_fiber" "$TMP_DIR/t04_l3_in_mn_fiber.sdr" "2474" "SIDRA_FIBER_THREADS=4"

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

"$ABS_SIDRA_BIN" build --no-project --no-cache -e -O2 "$TMP_DIR/t01_core_l3.sdr" -o "$TMP_DIR/t06b.ll"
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

cat > "$TMP_DIR/t07_target_l3.sdr" << 'EOF'
effect Yield { def yield(x: Int): Void }
def main(): Int = match { Yield.yield(1); 42 } {
    effect Yield.yield(_), k -> resumeWith(k, ()),
}
EOF

expect_cmd_err "t07c_freestanding_rejects_l3" "freestanding mode does not support runtime intrinsic '__eff" \
    "$ABS_SIDRA_BIN" build --no-project --no-cache --freestanding -e "$TMP_DIR/t07_target_l3.sdr" -o "$TMP_DIR/t07_fs.ll"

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
cat > "$TMP_DIR/t08a_ord1.sdr" << 'EOF'
use std.str.intToStr
effect E1 { def a(x: Int): Int }
effect E2 { def b(y: Int): Int }
def work(): Int / {E1, E2} = E1.a(3) + E2.b(4)
def main(): Void = {
    let r = match work() {
        v -> v,
        effect E1.a(x), k -> 1 + resumeWith(k, x * 2),
        effect E2.b(y), k -> 2 + resumeWith(k, y * 3),
    };
    printLn(intToStr(r))
}
EOF

cat > "$TMP_DIR/t08a_ord2.sdr" << 'EOF'
use std.str.intToStr
effect E2 { def b(y: Int): Int }
effect E1 { def a(x: Int): Int }
def work(): Int / {E2, E1} = E1.a(3) + E2.b(4)
def main(): Void = {
    let r = match work() {
        effect E2.b(y), k -> 2 + resumeWith(k, y * 3),
        effect E1.a(x), k -> 1 + resumeWith(k, x * 2),
        v -> v,
    };
    printLn(intToStr(r))
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t08a_ord1.sdr" -o "$TMP_DIR/t08a_ord1$EXE_EXT"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t08a_ord2.sdr" -o "$TMP_DIR/t08a_ord2$EXE_EXT"
out1="$("$TMP_DIR/t08a_ord1$EXE_EXT")"
out2="$("$TMP_DIR/t08a_ord2$EXE_EXT")"
assert_eq "t08a_order_indep_1" "21" "$out1"
assert_eq "t08a_order_indep_2" "$out1" "$out2"

# Invariant 2: `Resume` subeffect coercion & 15-layer diamond DAG sharing
cat > "$TMP_DIR/t08b_coerce_and_dag.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
effect Log { def log(s: String): Void }

def useWider(k: Resume Int Int Log): Int / Log = {
    Log.log("wide");
    resumeWith(k, 10)
}

def d0(x: Int): Int / Ask = x + Ask.ask()
def d1(x: Int): Int / Ask = d0(x) + d0(x)
def d2(x: Int): Int / Ask = d1(x) + d1(x)
def d3(x: Int): Int / Ask = d2(x) + d2(x)
def d4(x: Int): Int / Ask = d3(x) + d3(x)
def d5(x: Int): Int / Ask = d4(x) + d4(x)
def d6(x: Int): Int / Ask = d5(x) + d5(x)

def main(): Void = {
    let coerced = match {
        match (Ask.ask() + 5) {
            effect Ask.ask(), k -> useWider(k),
        }
    } {
        effect Log.log(_) -> resume(()),
    };
    // 6-layer binary diamond = 64 leaves, each yields once
    let dagVal = match d6(1) {
        effect Ask.ask(), k -> resumeWith(k, 2),
    };
    printLn(intToStr(coerced) + ":" + intToStr(dagVal))
}
EOF
run_native_3_modes "t08b_coerce_and_dag" "$TMP_DIR/t08b_coerce_and_dag.sdr" "15:192"

# Invariant 3: User shadowing (`resume`, `discontinue`, `tryDiscontinue`) & `!Send (Resume)`
cat > "$TMP_DIR/t08c_shadowing.sdr" << 'EOF'
use std.str.intToStr

effect Ask { def ask(x: Int): Int }

def resume(x: Int): Int = x + 100
def discontinue(x: Int): Int = x + 200
def tryDiscontinue(x: Int): Int = x + 300

def main(): Void = {
    let u = resume(1) + discontinue(2) + tryDiscontinue(3);
    // Handler arm still handles Layer 3 cleanly even when top-level names are shadowed
    let h = match {
        let a = Ask.ask(4);
        a + 1
    } {
        effect Ask.ask(x) -> 10 + (if (x > 0) x * 2 else 0),
    };
    printLn(intToStr(u) + ":" + intToStr(h))
}
EOF
run_native_3_modes "t08c_shadowing" "$TMP_DIR/t08c_shadowing.sdr" "606:18"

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
assert_check_ok "t08e_check_core_l3" "$TMP_DIR/t01_core_l3.sdr"
assert_check_ok "t08e_check_nested_mixed" "$TMP_DIR/t02_nested_mixed.sdr"
assert_check_ok "t08e_check_heap_ev_gc" "$TMP_DIR/t03_heap_ev_and_gc.sdr"
assert_check_ok "t08e_check_mn_fiber" "$TMP_DIR/t04_l3_in_mn_fiber.sdr"

# ============================================================================
# 9. R1 Regression Suite: ScopedPtrArray Migration, Lazy Stack-Size Race,
#    Dropped ScopedPtrArray Cleanup, Implicit AcL1/Guard Abort Defer, and
#    Option A `$ev$heap$` Inside Direct-Call Arguments
# ============================================================================

# 9a. Cross-worker ScopedPtrArray migration across sdr_eff_suspend / resume
cat > "$TMP_DIR/t09a_scoped_ptr_migration.sdr" << 'EOF'
use std.conc.{Fiber, fiberSpawn, fiberAwait, fiberYield}
use std.option.{Option, Some, None}
use std.str.intToStr
use std.vec.{Vec, vecNew, vecPush, vecGet, vecLen}

extern "rc_trim" def gcCollectMajor(): Void
extern "sdr_fiber_current_worker_id" def curWorkerId(): Int32

effect Yield { def yield(x: Int): Int }

def workScoped(id: Int): Int / Yield = {
    let arr = arrayNew(8, "init-" + intToStr(id));
    arraySet(arr, 0, "a-" + intToStr(id));
    arraySet(arr, 1, "b-" + intToStr(id));
    let y = Yield.yield(strLen(arrayGet(arr, 0)));
    y + strLen(arrayGet(arr, 1))
}

def runFiber(id: Int): Int = {
    let w0 = curWorkerId();
    match {
        let v = workScoped(id);
        gcCollectMajor();
        v
    } {
        v -> v,
        effect Yield.yield(n), k -> {
            for (tries = 0) {
                if (tries < 200 && curWorkerId() == w0) {
                    fiberYield();
                    continue(tries + 1)
                }
            };
            resumeWith(k, n + 10)
        },
    }
}

def main(): Void = {
    let hs: Vec (Fiber Int) = vecNew();
    for (i = 0) {
        if (i < 16) {
            let id = i;
            vecPush(hs, fiberSpawn(() -> runFiber(id)));
            continue(id + 1)
        }
    };
    let sum = cell 0;
    for (j = 0) {
        if (j < vecLen(hs)) {
            match vecGet(hs, j) {
                Some(h) -> sum <- @sum + fiberAwait(h),
                None -> (),
            };
            continue(j + 1)
        }
    };
    printLn("SUM=" + intToStr(@sum))
}
EOF
run_native_evac_gc "t09a_scoped_ptr_migration" "$TMP_DIR/t09a_scoped_ptr_migration.sdr" "SUM=268" "SIDRA_FIBER_THREADS=4"

# 9b. Concurrent OS threads entering Layer 3 without prior fiberSpawn
cat > "$TMP_DIR/t09b_os_thread_lazy_stack.sdr" << 'EOF'
use std.conc.{Task, spawn, await}
use std.option.{Some, None}
use std.str.intToStr
use std.vec.{Vec, vecNew, vecPush, vecGet, vecLen}

effect Step { def step(x: Int): Int }

def runOnOsThread(id: Int): Int =
    match {
        let a = Step.step(id);
        let b = Step.step(a + 1);
        a + b
    } {
        v -> v,
        effect Step.step(x), k -> resumeWith(k, x * 2),
    }

def main(): Void = {
    let ts: Vec (Task Int) = vecNew();
    for (i = 0) {
        if (i < 8) {
            let id = i + 1;
            vecPush(ts, spawn(() -> runOnOsThread(id)));
            continue(id)
        }
    };
    let sum = cell 0;
    for (j = 0) {
        if (j < vecLen(ts)) {
            match vecGet(ts, j) {
                Some(t) -> sum <- @sum + await(t),
                None -> (),
            };
            continue(j + 1)
        }
    };
    printLn("OS_SUM=" + intToStr(@sum))
}
EOF
run_native_evac_gc "t09b_os_thread_lazy_stack" "$TMP_DIR/t09b_os_thread_lazy_stack.sdr" "OS_SUM=232"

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
cat > "$TMP_DIR/t09d_implicit_abort_defer.sdr" << 'EOF'
use std.str.{intToStr, strJoin}
use std.vec.{Vec, vecNew, vecPush, vecToList}

effect Fail { def fail(msg: String): Never }
effect Op { def op(x: Int): Int }

def testAcL1ArmOuterAbort(): String = {
    let logs: Vec String = vecNew();
    let r = match {
        match {
            defer { vecPush(logs, "scrut_defer") };
            let v = Op.op(1);
            vecPush(logs, "after_op");
            v
        } {
            v -> v,
            effect Op.op(x), k if (x == 0) -> resumeWith(k, 100),
            effect Op.op(_) -> resume(Fail.fail("boom")),
        }
    } {
        v -> "ok:" + intToStr(v),
        effect Fail.fail(m) -> "fail:" + m,
    };
    r + "|" + strJoin(vecToList(logs), ",")
}

def testImplicitOnlyGuardAbort(): String = {
    let logs: Vec String = vecNew();
    let r = match {
        match {
            defer { vecPush(logs, "scrut_defer_guard") };
            Op.op(5)
        } {
            v -> v,
            effect Op.op(x) if (if (x == 5) Fail.fail("guard_boom") else false) -> resume(x) + 1,
            effect Op.op(x) -> resume(x) + 2,
        }
    } {
        v -> "ok:" + intToStr(v),
        effect Fail.fail(m) -> "fail:" + m,
    };
    r + "|" + strJoin(vecToList(logs), ",")
}

def testMixedExplicitKImplicitGuardAbort(): String = {
    let logs: Vec String = vecNew();
    let r = match {
        match {
            defer { vecPush(logs, "scrut_defer_mixed") };
            Op.op(5)
        } {
            v -> v,
            effect Op.op(x), k if (x == 0) -> resumeWith(k, 100),
            effect Op.op(x) if (if (x == 5) Fail.fail("mixed_guard_boom") else false) -> resume(x),
            effect Op.op(x) -> resume(x) + 2,
        }
    } {
        v -> "ok:" + intToStr(v),
        effect Fail.fail(m) -> "fail:" + m,
    };
    r + "|" + strJoin(vecToList(logs), ",")
}

def main(): Void = {
    printLn("T1=" + testAcL1ArmOuterAbort());
    printLn("T2=" + testImplicitOnlyGuardAbort());
    printLn("T3=" + testMixedExplicitKImplicitGuardAbort())
}
EOF
EXPECTED_T09D="T1=fail:boom|scrut_defer
T2=fail:guard_boom|scrut_defer_guard
T3=fail:mixed_guard_boom|scrut_defer_mixed"
run_native_3_modes "t09d_implicit_abort_defer" "$TMP_DIR/t09d_implicit_abort_defer.sdr" "$EXPECTED_T09D"

# 9e. Option A `$ev$heap$` promoted even when Layer 3 handler is nested inside TmApplyDir arguments
cat > "$TMP_DIR/t09e_ev_heap_dir_arg.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr

effect Reader {
    def ask(): Int,
    def ask2(): Int,
}
effect Yield { def yield(x: Int): Int }

def idInt(x: Int): Int = x
def readTwice(): Int / Reader = Reader.ask() + Reader.ask2()

def captureWith2OpReader(saved: Cell (Option (Resume Int Int Reader)), baseVal: Int): Int = {
    let c1 = cell baseVal;
    let c2 = cell (baseVal + 1);
    match {
        idInt(match {
            let y = Yield.yield(10);
            y + readTwice()
        } {
            v -> v,
            effect Yield.yield(_), k -> {
                saved <- Some(k);
                0
            },
        })
    } {
        effect Reader.ask() -> resume(@c1),
        effect Reader.ask2() -> resume(@c2),
    }
}

def main(): Void = {
    let saved: Cell (Option (Resume Int Int Reader)) = cell None;
    let _ = captureWith2OpReader(saved, 40);
    let res = match @saved {
        Some(k) -> match resumeWith(k, 5) {
            effect Reader.ask() -> resume(999),
            effect Reader.ask2() -> resume(999),
        },
        None -> -1,
    };
    printLn("RES=" + intToStr(res))
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache -e -O0 "$TMP_DIR/t09e_ev_heap_dir_arg.sdr" -o "$TMP_DIR/t09e.ll"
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
run_native_evac_gc "t09e_ev_heap_dir_arg" "$TMP_DIR/t09e_ev_heap_dir_arg.sdr" "RES=86"

echo "PASS [effects_pr3]: all $PASS algebraic effects PR 3 checks passed!"

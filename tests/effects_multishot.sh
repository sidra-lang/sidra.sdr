#!/bin/sh
# PR A Algebraic Effects Multi-Shot Selective CPS test suite:
# - Native on-demand hybrid Fiber + Multi-Shot Selective CPS across all 4 targets (`eval`, Native `-O2`/`--dev`, JS `-O2`/`-O0`, WasmGC `-O2`/`-O0`):
#   * `std.eff.Choice` (`flip`, `empty`, `choose`, `guardChoice`, `runChoice`): Pythagorean triples, heterogeneous `choose`, empty pruning.
#   * Automatic implicit multi-shot `resume` (sequential, `while`/`for` loop, closure capture via `listMap`).
#   * Explicit contextual `, multi k` (first-class stored in `Vec`/`Cell`, passed to helper `applyTwice`, 0/1/N resumes) + contextual `multi` binder name.
#   * Strict one-shot `, k` contract preserved (double resume panics across all 4 backends).
#   * 0-shot / 1-shot / N-shot LIFO `defer` guarantees (including `Choice.empty()` and implicit 0-shot arm auto-`tryDiscontinue`).
#   * Hybrid Fiber + CPS coexistence in the same Native binary (`takeYield` stays `@sdr_eff_run` Fiber while `runChoice` uses CPS).
#   * Nested composition: CPS wrapping Fiber (`runChoice` around `takeYield`), Fiber wrapping CPS (`takeYield` around `runChoice` + early `discontinue`),
#     `State` outside/inside `Choice`, `Fail` (L2) inside `Choice`, same effect split across `L3Fiber` and `L3Cps`, `Resume` subeffect coercion.
#   * Evacuating STW GC stress (`SIDRA_GC_EVAC_ALWAYS=1 SIDRA_GC_POISON=1`) & multicore `fiberSpawn` (`SIDRA_FIBER_THREADS=4`, atomic prompt IDs).
#   * 5 Compiler Invariants: arm order independence, deep branching DAG, shadowing / `!Send (Resume)` on `, multi k`,
#     `SIDRA_JOBS=1` vs `4` + `.sdri` cache consistency, and cross-mode parity.
set -eu

SIDRA_TEST_PREFIX="sidra_effects_multishot"
. "$(dirname "$0")/lib_test.sh"

run_all_modes() {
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

    set +e
    out="$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$src" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
        echo "FAIL [${name}_eval]: expected panic matching '$pattern', got rc=$rc out=$out" >&2
        exit 1
    fi

    "$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$src" -o "$TMP_DIR/${name}_o2$EXE_EXT"
    set +e
    out="$("$TMP_DIR/${name}_o2$EXE_EXT" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
        echo "FAIL [${name}_native_o2]: expected panic matching '$pattern', got rc=$rc out=$out" >&2
        exit 1
    fi

    "$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" --dev "$src" -o "$TMP_DIR/${name}_dev$EXE_EXT"
    set +e
    out="$("$TMP_DIR/${name}_dev$EXE_EXT" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
        echo "FAIL [${name}_native_dev]: expected panic matching '$pattern', got rc=$rc out=$out" >&2
        exit 1
    fi

    if command -v node >/dev/null 2>&1; then
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O2 "$src" -o "$TMP_DIR/${name}_js.mjs"
        set +e
        out="$(node "$TMP_DIR/${name}_js.mjs" 2>&1)"
        rc=$?
        set -e
        if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
            echo "FAIL [${name}_js]: expected panic matching '$pattern', got rc=$rc out=$out" >&2
            exit 1
        fi

        "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 "$src" -o "$TMP_DIR/${name}_wgc.wasm"
        set +e
        out="$(run_wgc "$TMP_DIR/${name}_wgc.wasm" "$TMP_DIR/${name}_wgc.mjs" 2>&1)"
        rc=$?
        set -e
        if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
            echo "FAIL [${name}_wgc]: expected panic matching '$pattern', got rc=$rc out=$out" >&2
            exit 1
        fi
    fi
    echo "PASS [${name}_all_targets]"
    PASS=$((PASS + 1))
}

# 1. std.eff.Choice: Pythagorean triples, heterogeneous choose, empty pruning, and arm order independence
cat > "$TMP_DIR/t01_choice_std.sdr" << 'EOF'
use std.eff.{Choice, choose, guardChoice, runChoice}
use std.list.{listLen, listFold}
use std.str.intToStr

def pyth(n: Int): List (Int, Int, Int) = runChoice(() -> {
    let xs = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13];
    let a = choose(xs);
    let b = choose(xs);
    guardChoice(a <= b);
    let c = choose(xs);
    guardChoice(b <= c && c <= n);
    guardChoice(a * a + b * b == c * c);
    (a, b, c)
})

def hetero(): List String = runChoice(() -> {
    let tag = choose(["x", "y"]);
    let num = choose([1, 2, 3]);
    tag + intToStr(num)
})

def emptyRes(): List Int = runChoice(() -> {
    let x: Int = choose(Nil);
    x + 1
})

def main(): Void = {
    let ps = pyth(13);
    let pStr = listFold(ps, "", (acc, t) -> {
        let (a, b, c) = t;
        acc + "(" + intToStr(a) + "," + intToStr(b) + "," + intToStr(c) + ")"
    });
    let hs = listFold(hetero(), "", (acc, s) -> acc + s + ",");
    printLn(pStr + "|" + hs + "|" + intToStr(listLen(emptyRes())))
}
EOF
run_all_modes "t01_choice_std" "$TMP_DIR/t01_choice_std.sdr" "(3,4,5)(5,12,13)(6,8,10)|x1,x2,x3,y1,y2,y3,|0"

# 2. Implicit multi-shot forms (loop, closure capture via listMap) + explicit `, multi k` (first-class Vec & helper) + contextual `multi` binder name
cat > "$TMP_DIR/t02_implicit_and_multi_k.sdr" << 'EOF'
use std.list.{listMap, listAppend, listFold}
use std.vec.{Vec, vecNew, vecPush, vecGet, vecLen}
use std.option.{Option, Some, None}
use std.str.intToStr

effect Pick { def pick(n: Int): Int }
effect Ask { def ask(): Int }

def applyTwice(k: Resume Int Int e): Int / e = resumeWith(k, 10) + resumeWith(k, 20)

def testLoopImplicit(): Int = match {
    let x = Pick.pick(3);
    x * x
} {
    v -> v,
    effect Pick.pick(n) -> {
        let i = cell 1;
        let acc = cell 0;
        while (@i <= n) {
            acc <- @acc + resume(@i);
            i <- @i + 1
        };
        @acc
    },
}

def testClosureImplicit(): List Int = match {
    let x = Pick.pick(3);
    x + 100
} {
    v -> [v],
    effect Pick.pick(_) -> {
        let branches = listMap([1, 2, 3], v -> resume(v));
        listFold(branches, Nil, (acc, xs) -> listAppend(acc, xs))
    },
}

def testExplicitMultiK(): Int = {
    let saved: Vec (Resume Int Int {}) = vecNew();
    let base = match {
        let a = Pick.pick(1);
        a + 5
    } {
        v -> v,
        effect Pick.pick(_), multi k -> {
            vecPush(saved, k);
            applyTwice(k)
        },
    };
    let extra = match vecGet(saved, 0) {
        Some(k) -> resumeWith(k, 100),
        None -> 0,
    };
    base + extra
}

// Contextual `multi` as a plain one-shot binder variable name must still parse and work
def testContextualMultiVarName(): Int = match Ask.ask() {
    effect Ask.ask(), multi -> resumeWith(multi, 42),
}

def main(): Void = {
    let s1 = testLoopImplicit();
    let s2 = listFold(testClosureImplicit(), 0, (a, x) -> a + x);
    let s3 = testExplicitMultiK();
    let s4 = testContextualMultiVarName();
    printLn(intToStr(s1) + "|" + intToStr(s2) + "|" + intToStr(s3) + "|" + intToStr(s4))
}
EOF
run_all_modes "t02_implicit_and_multi_k" "$TMP_DIR/t02_implicit_and_multi_k.sdr" "14|306|145|42"

# 3. 0-shot, 1-shot, and N-shot LIFO `defer` guarantees across all 4 targets
cat > "$TMP_DIR/t03_multishot_defer.sdr" << 'EOF'
use std.eff.{Choice, runChoice}
use std.list.listAppend
use std.str.intToStr

effect Branch { def branch(mode: Int): Int }

def main(): Void = {
    // N-shot (2 branches) + 0-shot prune via Choice.empty()
    let log1 = cell "";
    let rs = runChoice(() -> {
        defer log1 <- @log1 + "O";
        let b = Choice.flip();
        defer log1 <- @log1 + (if (b) "T" else "F");
        if (!b) Choice.empty();
        1
    });
    // Implicit multi-shot arm choosing 0-shot (must auto-run tryDiscontinue -> LIFO defer once!)
    let log2 = cell "";
    let r0 = match {
        defer log2 <- @log2 + "A";
        let x = Branch.branch(0);
        defer log2 <- @log2 + "B";
        x + 1
    } {
        v -> [v],
        effect Branch.branch(m) ->
            if (m == 0) Nil
            else if (m == 1) resume(10)
            else listAppend(resume(1), resume(2)),
    };
    // Same handler taking 2-shot path
    let log3 = cell "";
    let r2 = match {
        defer log3 <- @log3 + "A";
        let x = Branch.branch(2);
        defer log3 <- @log3 + "B";
        x + 1
    } {
        v -> [v],
        effect Branch.branch(m) ->
            if (m == 0) Nil
            else if (m == 1) resume(10)
            else listAppend(resume(1), resume(2)),
    };
    printLn(@log1 + "|" + @log2 + "|" + @log3 + "|" + intToStr(match rs { Cons(h, Nil) -> h, _ -> -1 }) + "|" + intToStr(match r0 { Nil -> 0, _ -> 1 }) + "|" + intToStr(match r2 { Cons(a, Cons(b, Nil)) -> a + b, _ -> -1 }))
}
EOF
run_all_modes "t03_multishot_defer" "$TMP_DIR/t03_multishot_defer.sdr" "TOFO|A|BABA|1|0|5"

# 4. Hybrid Native Fiber + CPS coexistence, nesting (CPS-in-Fiber + Fiber-in-CPS), State/Fail composition, and L3Fiber/L3Cps splitting
cat > "$TMP_DIR/t04_hybrid_nesting.sdr" << 'EOF'
use std.eff.{Choice, choose, runChoice, Yield, takeYield, collectYield, State, runState, Fail, runFail}
use std.list.{listAppend, listFold}
use std.result.{Result, Ok, Err}
use std.str.intToStr

effect Dual { def step(): Int }

def useDual(): Int / Dual = Dual.step() + 1

// Same effect `Dual` handled one-shot (Fiber on Native) vs multi-shot (CPS on Native)
def dualOneShot(): Int = match useDual() {
    v -> v,
    effect Dual.step(), k -> resumeWith(k, 10),
}

def dualMultiShot(): List Int = match useDual() {
    v -> [v],
    effect Dual.step() -> listAppend(resume(10), resume(20)),
}

// Pure functional Yield collector (immutable per-branch accumulation under multi-shot)
def collectYieldPure(body: () -> Void / {Yield a | e}): List a / e =
    match body() {
        () -> Nil,
        effect Yield.yield(x), k -> Cons(x, resumeWith(k, ())),
    }

// Pure functional State handler (isolated per-branch state under multi-shot)
def runStatePure(init: s, body: () -> a / {State s | e}): (a, s) / e = {
    let f = match body() {
        v -> (st: s) -> (v, st),
        effect State.get(), k -> (st: s) -> resumeWith(k, st)(st),
        effect State.put(nv), k -> (_: s) -> resumeWith(k, ())(nv),
    };
    f(init)
}

// Nested CPS (outer Choice) wrapping one-shot Yield (inner promoted to CPS)
def cpsOuterYieldInner(): List (List Int) = runChoice(() ->
    collectYieldPure(() -> {
        let a = choose([1, 2]);
        Yield.yield(a);
        let b = choose([10, 20]);
        Yield.yield(a + b)
    })
)

// Nested Fiber (outer takeYield with early discontinue!) wrapping inner CPS (runChoice)
def fiberOuterChoiceInner(): (List Int, String) = {
    let log = cell "";
    let ys = takeYield(2, () -> {
        let _ = runChoice(() -> {
            defer log <- @log + "D";
            let x = choose([1, 2, 3]);
            Yield.yield(x);
            x
        });
        ()
    });
    (ys, @log)
}

// State outside Choice (shared Cell) vs pure functional State inside Choice (isolated per-branch) + L2 Fail inside Choice
def stateAndFailWithChoice(): String = {
    let (rOut, sOut) = runState(0, () -> runChoice(() -> {
        let x = choose([1, 2, 3]);
        State.put(State.get() + x);
        State.get()
    }));
    let rIn = runChoice(() -> runStatePure(0, () -> {
        let x = choose([1, 2, 3]);
        State.put(State.get() + x);
        State.get()
    }));
    let rFail = runChoice(() -> runFail(() -> {
        let x = choose([1, 2, 3]);
        if (x == 2) Fail.fail("bad");
        x * 10
    }));
    let sumOut = listFold(rOut, 0, (a, x) -> a + x);
    let sumIn = listFold(rIn, 0, (a, p) -> { let (_, s) = p; a + s });
    let failStr = listFold(rFail, "", (a, r) -> match r { Ok(v) -> a + intToStr(v) + ",", Err(e) -> a + e + "," });
    intToStr(sumOut) + ":" + intToStr(sOut) + "|" + intToStr(sumIn) + "|" + failStr
}

def main(): Void = {
    // Independent Fiber takeYield in same binary
    let fiberYs = takeYield(2, () -> { Yield.yield(7); Yield.yield(8); Yield.yield(9) });
    let fSum = listFold(fiberYs, 0, (a, x) -> a + x);
    let d1 = dualOneShot();
    let d2 = listFold(dualMultiShot(), 0, (a, x) -> a + x);
    let nested1 = listFold(cpsOuterYieldInner(), "", (acc, xs) ->
        acc + "[" + listFold(xs, "", (a2, x) -> a2 + intToStr(x) + ",") + "]"
    );
    let (nested2Ys, nested2Log) = fiberOuterChoiceInner();
    let n2Sum = listFold(nested2Ys, 0, (a, x) -> a + x);
    printLn(intToStr(fSum) + "|" + intToStr(d1) + "|" + intToStr(d2) + "|" + nested1 + "|" + intToStr(n2Sum) + ":" + nested2Log + "|" + stateAndFailWithChoice())
}
EOF
run_all_modes "t04_hybrid_nesting" "$TMP_DIR/t04_hybrid_nesting.sdr" "15|11|32|[1,11,][1,21,][2,12,][2,22,]|3:DD|10:6|6|10,bad,30,"

# Verify Native hybrid IR: `t04_hybrid_nesting` has BOTH actual Fiber `call ... @sdr_eff_run` AND CPS `define ... eff_cps`!
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -e "$TMP_DIR/t04_hybrid_nesting.sdr" -o "$TMP_DIR/t04_hybrid.ll"
CC="$CC" HOST_CC_TARGET="$HOST_CC_TARGET" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/t04_hybrid.ll"
if ! grep -Eq "call [^@]*@sdr_eff_run\(" "$TMP_DIR/t04_hybrid.ll"; then
    echo "FAIL [t04_hybrid_ir_fiber]: expected actual call to @sdr_eff_run for one-shot takeYield/dualOneShot" >&2
    exit 1
fi
if ! grep -Eq "^define .*eff_cps" "$TMP_DIR/t04_hybrid.ll"; then
    echo "FAIL [t04_hybrid_ir_cps]: expected defined eff_cps functions for multi-shot Choice/dualMultiShot" >&2
    exit 1
fi
echo "PASS [t04_hybrid_ir_coexistence]"
PASS=$((PASS + 1))

# 5. Resume subeffect coercion on multi-shot Resume + resume-after-discontinue panic
cat > "$TMP_DIR/t05_subeffect_coerce.sdr" << 'EOF'
use std.eff.{Ask, runAsk}
use std.list.listAppend
use std.str.intToStr

effect Flip { def flip(): Bool }

def runCoerced(k: Resume Bool (List Int) {Ask Int}): List Int / {Ask Int} =
    listAppend(resumeWith(k, true), resumeWith(k, false))

def main(): Void = {
    let rs = runAsk(100, () ->
        match {
            let b = Flip.flip();
            if (b) 1 else 2
        } {
            v -> [v],
            effect Flip.flip(), multi k -> runCoerced(k),
        }
    );
    let sum = match rs { Cons(a, Cons(b, Nil)) -> a + b, _ -> -1 };
    printLn(intToStr(sum))
}
EOF
run_all_modes "t05_subeffect_coerce" "$TMP_DIR/t05_subeffect_coerce.sdr" "3"

cat > "$TMP_DIR/t05b_multi_resume_after_disc.sdr" << 'EOF'
effect Flip { def flip(): Bool }
def main(): Int = match Flip.flip() {
    v -> if (v) 1 else 0,
    effect Flip.flip(), multi k -> {
        discontinue(k);
        resumeWith(k, true)
    },
}
EOF
expect_panic_all_targets "t05b_multi_resume_after_disc" "$TMP_DIR/t05b_multi_resume_after_disc.sdr" "continuation already discontinued"

# 6. Evacuating STW GC stress + multicore fiberSpawn (atomic __effNextPromptId) on Native
cat > "$TMP_DIR/t06_gc_and_fibers.sdr" << 'EOF'
use std.eff.{Choice, choose, runChoice}
use std.conc.{Fiber, fiberSpawn, fiberAwait}
use std.list.{listLen, listFold}
use std.vec.{Vec, vecNew, vecPush, vecGet, vecLen}
use std.option.{Some, None}
use std.str.intToStr

def work(seed: Int): Int = {
    let xs = runChoice(() -> {
        let a = choose([1, 2, 3, 4]);
        let b = choose([10, 20, 30]);
        let s = "item-" + intToStr(seed + a + b);
        strLen(s) + a + b
    });
    listFold(xs, 0, (acc, x) -> acc + x)
}

def main(): Void = {
    let fs: Vec (Fiber Int) = vecNew();
    let i = cell 0;
    while (@i < 6) {
        let id = @i;
        vecPush(fs, fiberSpawn(() -> work(id)));
        i <- id + 1
    };
    let total = cell 0;
    let j = cell 0;
    while (@j < vecLen(fs)) {
        match vecGet(fs, @j) {
            Some(f) -> total <- @total + fiberAwait(f),
            None -> (),
        };
        j <- @j + 1
    };
    printLn(intToStr(@total))
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t06_gc_and_fibers.sdr" -o "$TMP_DIR/t06_gc$EXE_EXT"
out="$(SIDRA_FIBER_THREADS=4 SIDRA_GC_EVAC_ALWAYS=1 SIDRA_GC_POISON=1 SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/t06_gc$EXE_EXT")"
assert_eq "t06_gc_and_fibers" "2124" "$out"

# 7. Invariant: !Send (Resume) still enforced on `, multi k`
cat > "$TMP_DIR/t07_multi_not_send.sdr" << 'EOF'
use std.conc.{spawn, await}
effect Flip { def flip(): Bool }
def main(): Int = match Flip.flip() {
    v -> if (v) 1 else 0,
    effect Flip.flip(), multi k -> await(spawn(() -> resumeWith(k, true))),
}
EOF
set +e
err_out="$("$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/t07_multi_not_send.sdr" 2>&1)"
rc=$?
set -e
if [ "$rc" -eq 0 ] || ! printf '%s\n' "$err_out" | grep -Eq "Send|Resume"; then
    echo "FAIL [t07_multi_not_send]: expected !Send error for multi k, rc=$rc out=$err_out" >&2
    exit 1
fi
echo "PASS [t07_multi_not_send]"
PASS=$((PASS + 1))

# 8. Invariant: Arm order independence + SIDRA_JOBS=1 vs 4 consistency
cat > "$TMP_DIR/t08_order_a.sdr" << 'EOF'
use std.eff.{Choice, choose}
use std.list.{listAppend, listFold}
use std.str.intToStr
def main(): Void = {
    let rs = match { let x = choose([1, 2, 3]); if (x == 2) Choice.empty(); x } {
        v -> [v],
        effect Choice.flip() -> listAppend(resume(true), resume(false)),
        effect Choice.empty() -> Nil,
    };
    printLn(intToStr(listFold(rs, 0, (a, x) -> a + x)))
}
EOF
cat > "$TMP_DIR/t08_order_b.sdr" << 'EOF'
use std.eff.{Choice, choose}
use std.list.{listAppend, listFold}
use std.str.intToStr
def main(): Void = {
    let rs = match { let x = choose([1, 2, 3]); if (x == 2) Choice.empty(); x } {
        effect Choice.empty() -> Nil,
        effect Choice.flip() -> listAppend(resume(true), resume(false)),
        v -> [v],
    };
    printLn(intToStr(listFold(rs, 0, (a, x) -> a + x)))
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t08_order_a.sdr" -o "$TMP_DIR/t08_a$EXE_EXT"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t08_order_b.sdr" -o "$TMP_DIR/t08_b$EXE_EXT"
assert_eq "t08_order_indep" "$("$TMP_DIR/t08_a$EXE_EXT")" "$("$TMP_DIR/t08_b$EXE_EXT")"
out_j1="$(SIDRA_JOBS=1 "$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/t08_order_a.sdr")"
out_j4="$(SIDRA_JOBS=4 "$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/t08_order_a.sdr")"
assert_eq "t08_jobs_1_vs_4" "$out_j1" "$out_j4"

# 9. R1 Regressions (P1-1 per-arm one-shot enforcement inside mixed-shot op across all 4 targets)
cat > "$TMP_DIR/t09a_mixed_arm_oneshot.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(b: Bool): Int }
def main(): Void = printLn(intToStr(match Ask.ask(true) + 10 {
    effect Ask.ask(true), k -> resumeWith(k, 1) + resumeWith(k, 2),
    effect Ask.ask(false), multi u -> resumeWith(u, 3) + resumeWith(u, 4),
}))
EOF
expect_panic_all_targets "t09a_mixed_arm_oneshot" "$TMP_DIR/t09a_mixed_arm_oneshot.sdr" "continuation already resumed"

cat > "$TMP_DIR/t09b_mixed_arm_rev.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(b: Bool): Int }
def main(): Void = printLn(intToStr(match Ask.ask(true) + 10 {
    effect Ask.ask(false), multi u -> resumeWith(u, 3) + resumeWith(u, 4),
    effect Ask.ask(true), k -> resumeWith(k, 1) + resumeWith(k, 2),
}))
EOF
expect_panic_all_targets "t09b_mixed_arm_rev" "$TMP_DIR/t09b_mixed_arm_rev.sdr" "continuation already resumed"

cat > "$TMP_DIR/t09c_mixed_arm_guarded.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(b: Bool): Int }
def main(): Void = printLn(intToStr(match Ask.ask(true) + 10 {
    effect Ask.ask(b), k if (b) -> resumeWith(k, 1) + resumeWith(k, 2),
    effect Ask.ask(_), multi u -> resumeWith(u, 3) + resumeWith(u, 4),
}))
EOF
expect_panic_all_targets "t09c_mixed_arm_guarded" "$TMP_DIR/t09c_mixed_arm_guarded.sdr" "continuation already resumed"

cat > "$TMP_DIR/t09d_mixed_arm_autopromote.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(b: Bool): Int }
def main(): Void = printLn(intToStr(match Ask.ask(true) + 10 {
    effect Ask.ask(true), k -> resumeWith(k, 1) + resumeWith(k, 2),
    effect Ask.ask(false) -> resume(3) + resume(4),
}))
EOF
expect_panic_all_targets "t09d_mixed_arm_autopromote" "$TMP_DIR/t09d_mixed_arm_autopromote.sdr" "continuation already resumed"

cat > "$TMP_DIR/t09e_mixed_arm_multi_hit.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(b: Bool): Int }
def main(): Void = printLn(intToStr(match Ask.ask(false) + 10 {
    effect Ask.ask(true), k -> resumeWith(k, 1) + resumeWith(k, 2),
    effect Ask.ask(false), multi u -> resumeWith(u, 3) + resumeWith(u, 4),
}))
EOF
run_all_modes "t09e_mixed_arm_multi_hit" "$TMP_DIR/t09e_mixed_arm_multi_hit.sdr" "27"

# 10. R1 Regressions (P1-2 first-class/aliased implicit `resume` & P1-3 false-guard fallthrough + nested replay)
cat > "$TMP_DIR/t10_alias_hof_guard_nested.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
effect Flip { def flip(): Int }

def twice(f: Int -> Int): Int = f(1) + f(2)

def runAlias(): Int = match Ask.ask() + 10 {
    effect Ask.ask() -> { let r = resume; r(1) + r(2) },
}

def runAliasLoop(): Int = match Ask.ask() + 10 {
    effect Ask.ask() -> {
        let r = resume;
        let i = cell 0;
        while (@i < 2) { let _ = r(@i); i <- @i + 1 };
        @i
    },
}

def runHof(): Int = match Ask.ask() + 10 {
    effect Ask.ask() -> twice(resume),
}

def runGuardFallthrough(): Int = match Ask.ask() + 10 {
    effect Ask.ask() -> match 1 { v if (resume(v) == 0) -> 0, _ -> resume(2) },
}

def runSiblingGuardFallthrough(): Int = match Ask.ask() + 10 {
    effect Ask.ask() if (resume(1) == 0) -> 0,
    effect Ask.ask() -> resume(2),
}

def runNestedReplay(): Int = match Ask.ask() + 10 {
    effect Ask.ask() -> match Flip.flip() {
        v -> resume(v),
        effect Flip.flip(), multi k -> resumeWith(k, 1) + resumeWith(k, 2),
    },
}

def main(): Void = printLn(
    intToStr(runAlias()) + "|" + intToStr(runAliasLoop()) + "|" + intToStr(runHof())
    + "|" + intToStr(runGuardFallthrough()) + "|" + intToStr(runSiblingGuardFallthrough())
    + "|" + intToStr(runNestedReplay())
)
EOF
run_all_modes "t10_alias_hof_guard_nested" "$TMP_DIR/t10_alias_hof_guard_nested.sdr" "23|2|23|12|12|23"

# Mutually exclusive `if` with single implicit `resume` per branch stays Native Fiber (zero eff_cps)
cat > "$TMP_DIR/t10b_ifonce_fiber.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }
def main(): Void = printLn(intToStr(match Ask.ask() + 10 {
    effect Ask.ask() -> if (true) 1 + resume(1) else 2 + resume(2),
}))
EOF
run_all_modes "t10b_ifonce_fiber" "$TMP_DIR/t10b_ifonce_fiber.sdr" "12"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -e "$TMP_DIR/t10b_ifonce_fiber.sdr" -o "$TMP_DIR/t10b_ifonce.ll"
CC="$CC" HOST_CC_TARGET="$HOST_CC_TARGET" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/t10b_ifonce.ll"
if grep -Eq "^define .*eff_cps" "$TMP_DIR/t10b_ifonce.ll"; then
    echo "FAIL [t10b_ifonce_fiber_ir]: expected mutually exclusive if-resume to remain Native Fiber with zero eff_cps" >&2
    exit 1
fi
if ! grep -Eq "call [^@]*@sdr_eff_run\(" "$TMP_DIR/t10b_ifonce.ll"; then
    echo "FAIL [t10b_ifonce_fiber_ir]: expected non-tail mutually exclusive if-resume to call @sdr_eff_run" >&2
    exit 1
fi
echo "PASS [t10b_ifonce_fiber_ir]"
PASS=$((PASS + 1))

# 10c. R2 Regression: false guard after 0-shot / 1-shot / multi-shot resume falling back to AcL2 abort arm
cat > "$TMP_DIR/t10c_guard_fallback_abort.sdr" << 'EOF'
use std.str.intToStr
effect Ask { def ask(): Int }

def runDoubleAbort(): Int = match Ask.ask() + 10 {
    effect Ask.ask() if (resume(1) + resume(2) == 0) -> 0,
    effect Ask.ask() -> 42,
}

def runDoubleUnused(): Int = match Ask.ask() + 10 {
    effect Ask.ask() if (resume(1) + resume(2) == 0) -> 0,
    effect Ask.ask(), _k -> 42,
}

def runSeqAbort(): Int = match Ask.ask() + 10 {
    effect Ask.ask() if (resume(1) == 0) -> 0,
    effect Ask.ask() if (resume(2) == 0) -> 1,
    effect Ask.ask() -> 42,
}

def runSeqUnused(): Int = match Ask.ask() + 10 {
    effect Ask.ask() if (resume(1) == 0) -> 0,
    effect Ask.ask() if (resume(2) == 0) -> 1,
    effect Ask.ask(), _k -> 42,
}

def runZeroShotDefer(): String = {
    let log = cell "";
    let r = match {
        defer log <- @log + "A";
        let x = Ask.ask();
        defer log <- @log + intToStr(x);
        x + 10
    } {
        effect Ask.ask(), multi k if (false) -> 0,
        effect Ask.ask() -> 42,
    };
    intToStr(r) + "|" + @log
}

def runOneShotDefer(): String = {
    let log = cell "";
    let r = match {
        defer log <- @log + "A";
        let x = Ask.ask();
        defer log <- @log + intToStr(x);
        x + 10
    } {
        effect Ask.ask(), k if (resumeWith(k, 1) == 0) -> 0,
        effect Ask.ask() -> 42,
    };
    intToStr(r) + "|" + @log
}

def runMultiShotDefer(): String = {
    let log = cell "";
    let r = match {
        defer log <- @log + "A";
        let x = Ask.ask();
        defer log <- @log + intToStr(x);
        x + 10
    } {
        effect Ask.ask(), multi k if (resumeWith(k, 1) + resumeWith(k, 2) == 0) -> 0,
        effect Ask.ask() -> 42,
    };
    intToStr(r) + "|" + @log
}

def runMultiShotDeferCtrl(): String = {
    let log = cell "";
    let r = match {
        defer log <- @log + "A";
        let x = Ask.ask();
        defer log <- @log + intToStr(x);
        x + 10
    } {
        effect Ask.ask(), multi k if (resumeWith(k, 1) + resumeWith(k, 2) == 0) -> 0,
        effect Ask.ask(), _k -> 42,
    };
    intToStr(r) + "|" + @log
}

def main(): Void = printLn(
    intToStr(runDoubleAbort()) + "," + intToStr(runDoubleUnused()) + ","
    + intToStr(runSeqAbort()) + "," + intToStr(runSeqUnused()) + ";"
    + runZeroShotDefer() + ";" + runOneShotDefer() + ";"
    + runMultiShotDefer() + ";" + runMultiShotDeferCtrl()
)
EOF
run_all_modes "t10c_guard_fallback_abort" "$TMP_DIR/t10c_guard_fallback_abort.sdr" "42,42,42,42;42|A;42|1A;42|1A2A;42|1A2A"

# 11. Multi-module cross-file `.sdri` partial cache reuse (one-shot <-> multi toggle) & SIDRA_JOBS=1 vs 4
for jobs in 1 4; do
    MM_DIR="$TMP_DIR/mm_proj_j${jobs}"
    MM_CACHE="$TMP_DIR/mm_cache_j${jobs}"
    mkdir -p "$MM_DIR/src" "$MM_CACHE"
    cat > "$MM_DIR/sidra.toml" << 'EOF'
name = "mm_proj"
version = "0.1.0"
entry = "src/main.sdr"
EOF
    cat > "$MM_DIR/src/helper.sdr" << 'EOF'
pub def once(f: Int -> Int): Int = f(1)
pub def twice(f: Int -> Int): Int = f(1) + f(2)
EOF
    cat > "$MM_DIR/src/main.sdr" << 'EOF'
use helper.once
use std.str.intToStr
effect Ask { def ask(): Int }
def main(): Void = {
    let a = match Ask.ask() + 10 { effect Ask.ask(), k -> once(x -> resumeWith(k, x)) };
    printLn(intToStr(a))
}
EOF
    out_miss=$(cd "$MM_DIR" && SIDRA_CACHE_DIR="$MM_CACHE" SIDRA_JOBS=$jobs SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" check 2>&1)
    echo "$out_miss" | grep -q "check=miss" || { echo "FAIL [t11_j${jobs}_miss]: $out_miss" >&2; exit 1; }
    (cd "$MM_DIR" && SIDRA_CACHE_DIR="$MM_CACHE" SIDRA_JOBS=$jobs "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/mm_one_j${jobs}$EXE_EXT")
    assert_eq "t11_j${jobs}_oneshot" "11" "$("$TMP_DIR/mm_one_j${jobs}$EXE_EXT")"

    cat > "$MM_DIR/src/main.sdr" << 'EOF'
use helper.twice
use std.str.intToStr
effect Ask { def ask(): Int }
def main(): Void = {
    let a = match Ask.ask() + 10 { effect Ask.ask() -> twice(resume) };
    let b = match Ask.ask() + 10 { effect Ask.ask(), multi k -> resumeWith(k, 1) + resumeWith(k, 2) };
    printLn(intToStr(a) + "|" + intToStr(b))
}
EOF
    out_sdri1=$(cd "$MM_DIR" && SIDRA_CACHE_DIR="$MM_CACHE" SIDRA_JOBS=$jobs SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" check 2>&1)
    echo "$out_sdri1" | grep -q "check=sdri_hit" || { echo "FAIL [t11_j${jobs}_sdri_multi]: $out_sdri1" >&2; exit 1; }
    (cd "$MM_DIR" && SIDRA_CACHE_DIR="$MM_CACHE" SIDRA_JOBS=$jobs "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/mm_multi_j${jobs}$EXE_EXT")
    assert_eq "t11_j${jobs}_multi" "23|23" "$("$TMP_DIR/mm_multi_j${jobs}$EXE_EXT")"

    cat > "$MM_DIR/src/main.sdr" << 'EOF'
use helper.once
use std.str.intToStr
effect Ask { def ask(): Int }
def main(): Void = {
    let a = match Ask.ask() + 10 { effect Ask.ask(), k -> once(x -> resumeWith(k, x)) };
    printLn(intToStr(a))
}
EOF
    out_sdri2=$(cd "$MM_DIR" && SIDRA_CACHE_DIR="$MM_CACHE" SIDRA_JOBS=$jobs SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" check 2>&1)
    echo "$out_sdri2" | grep -q "check=sdri_hit" || { echo "FAIL [t11_j${jobs}_sdri_back]: $out_sdri2" >&2; exit 1; }
    echo "PASS [t11_j${jobs}_sdri_toggle]"
    PASS=$((PASS + 1))
done

echo "All $PASS effects_multishot tests passed!"

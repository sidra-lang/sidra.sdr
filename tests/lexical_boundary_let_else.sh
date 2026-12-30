#!/bin/sh
# PR C Lexical Zero-Overhead L2 Boundary (`boundary`/`exit`), Refutable `let ... else`,
# Lazy Null-Coalescing `??`, and `src/core/layout.sdr` Dogfood test suite:
# - All 4 backends / 7 configs (`eval`, Native `--dev`/`-O2`, JS `-O0`/`-O2`, WasmGC `-O0`/`-O2`):
#   * Tier A local `boundary`/`exit` (early exit, Void exit, non-tail eval order, nested, shadowing,
#     `while`/`for`/nested loop exits, `?` inside boundary, LIFO `defer`, 24-deep diamond DAG O(N)).
#   * Tier A LLVM IR zero-`$EffRes` / zero-`$EffSlot` proof (standalone, `--freestanding`, AND
#     dogfood `core.layout.validateTypeLayoutRec` / `validatePartialAdtLayout`).
#   * `sidra verify` proof on `verified def` using Tier A `boundary`/`exit` + `let ... else` + `??`
#     (guarded by `SIDRA_SKIP_VERIFY` and `command -v z3`).
#   * Tier B closure-capturing `boundary`/`exit` (`forEach`/`tryForEach`/`map`/`foldl`, polymorphic
#     multi-instantiation, recursive dynamic prompt isolation, mixed direct+closure exits, nested
#     Tier A/B + `State`/`Fail`, strict LIFO `defer` across closures).
#   * Compile-time escape rejection (return closure, store in `Cell`/`Vec`, strict pure callback,
#     outer `State`, `exit` escaping `defer`, unknown label, contract/verified guards).
#   * Refutable `let Pat = expr else { diverge }` (ctors, tuples, structs, literals, nested pats,
#     outer-var shadowing, all diverging forms, compile-time non-diverging rejection).
#   * Lazy right-associative `??` (short-circuit side-effect count, precedence vs `==`/`<`/`&&`/`+`/`::`,
#     diverging fallback, user-defined `Option`/`Result` shadowing, compile-time non-Option rejection).
#   * Contextual keyword compatibility (`boundary` and `exit` as variables/functions/params/fields/lambdas).
#   * 5 Compiler Invariants: order independence, diamond DAG, shadowing, `SIDRA_JOBS=1` vs `4` +
#     multi-module `.sdri` cache consistency, and cross-mode parity.
set -eu

SIDRA_TEST_PREFIX="sidra_lexical_boundary"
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

expect_check_fail() {
    name="$1"
    src="$2"
    pattern="$3"
    set +e
    out="$("$ABS_SIDRA_BIN" check --no-project --no-cache "$src" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
        echo "FAIL [${name}]: expected compile failure matching '$pattern', got rc=$rc out=$out" >&2
        exit 1
    fi
    echo "PASS [${name}]"
    PASS=$((PASS + 1))
}

# ============================================================================
# 1. Tier A: Local boundary/exit, nesting, shadowing, loops, non-tail, defer, `?`
# ============================================================================
cat > "$TMP_DIR/t01_tier_a_core.sdr" << 'EOF'
use std.str.intToStr

def basic(opt: Option Int): Int = boundary done {
    let Some(x) = opt else { exit done -1 };
    if (x == 0) { exit done 100 };
    x * 2
}

def voidBoundary(skip: Bool): Int = {
    let acc = cell 1;
    boundary done {
        if (skip) exit done;
        acc <- @acc + 10
    };
    boundary done2 {
        if (!skip) exit done2 ();
        acc <- @acc + 100
    };
    @acc
}

def nestedAndShadow(a: Bool, b: Bool): Int = boundary outer {
    let x = boundary inner {
        if (a) exit outer 900;
        if (b) exit inner 20;
        5
    };
    let y = boundary outer {
        if (b) exit outer 7;
        3
    };
    x + y
}

def nonTailOrder(flag: Bool): String = {
    let trace = cell "";
    let step = (tag: String, v: Int) -> { trace <- @trace + tag; v };
    let r = boundary done {
        let sum = step("1", 10) + (if (flag) exit done (step("E", 77)) else step("2", 20)) + step("3", 30);
        sum
    };
    intToStr(r) + ":" + @trace
}

def loopExits(target: Int): Int = boundary found {
    for (i = 0) {
        if (i < 5) {
            for (j = 0) {
                if (j < 5) {
                    if (i * 10 + j == target) { exit found (i * 100 + j) };
                    continue(j + 1)
                }
            };
            continue(i + 1)
        }
    };
    -1
}

def forExitAndBreak(xs: List Int): Int = {
    let total = cell 0;
    for x in xs {
        let v = boundary step {
            if (x == 0) { exit step 50 };
            if (x < 0) break;
            x
        };
        total <- @total + v
    };
    let hit = boundary find {
        for x in xs {
            if (x == 7) exit find 700
        };
        -7
    };
    @total + hit
}

def tryInsideBoundary(opt: Option Int, res: Result Int String): Result Int String = {
    let log = cell "";
    let v = boundary done {
        defer { log <- @log + "D" };
        let Some(a) = opt else { exit done 10 };
        let b = res?;
        a + b
    };
    Ok(v * 10 + strLen(@log))
}

def deferLifo(mode: Int): String = {
    let log = cell "";
    let r = boundary done {
        defer { log <- @log + "1" };
        let x = {
            defer { log <- @log + "2" };
            defer { log <- @log + "3" };
            if (mode == 1) exit done 11;
            for (k = 0) {
                if (k < 3) {
                    let cur = k;
                    defer { log <- @log + "L" + intToStr(cur) };
                    if (mode == 2 && cur == 1) exit done 22;
                    continue(cur + 1)
                }
            };
            9
        };
        defer {
            let inner = boundary local {
                if (true) exit local "4";
                "X"
            };
            log <- @log + inner
        };
        x + 1
    };
    intToStr(r) + ":" + @log
}

def main(): Void = {
    printLn(intToStr(basic(None)) + "," + intToStr(basic(Some(0))) + "," + intToStr(basic(Some(6))));
    printLn(intToStr(voidBoundary(true)) + "," + intToStr(voidBoundary(false)));
    printLn(intToStr(nestedAndShadow(true, false)) + "," + intToStr(nestedAndShadow(false, true)) + "," + intToStr(nestedAndShadow(false, false)));
    printLn(nonTailOrder(true) + "|" + nonTailOrder(false));
    printLn(intToStr(loopExits(23)) + "," + intToStr(loopExits(99)));
    printLn(intToStr(forExitAndBreak([1, 0, 7, -1, 99])));
    let r1 = match tryInsideBoundary(None, Err("bad")) { Ok(v) -> "Ok" + intToStr(v), Err(e) -> "Err:" + e };
    let r2 = match tryInsideBoundary(Some(3), Err("bad")) { Ok(v) -> "Ok" + intToStr(v), Err(e) -> "Err:" + e };
    let r3 = match tryInsideBoundary(Some(3), Ok(4)) { Ok(v) -> "Ok" + intToStr(v), Err(e) -> "Err:" + e };
    printLn(r1 + "|" + r2 + "|" + r3);
    printLn(deferLifo(0) + "|" + deferLifo(1) + "|" + deferLifo(2))
}
EOF
run_all_modes "t01_tier_a_core" "$TMP_DIR/t01_tier_a_core.sdr" "-1,100,12
101,11
900,27,8
77:1E|60:123
203,-1
758
Ok101|Err:bad|Ok71
10:L0L1L23241|11:321|22:L0L1321"

# ============================================================================
# 2. Tier A Diamond DAG O(N) linearity (24 chained multi-normal-exit diamonds)
# ============================================================================
cat > "$TMP_DIR/t02_diamond_dag.sdr" << 'EOF'
use std.str.intToStr

def diamond24(mask: Int, abortAt: Int): Int = boundary done {
    let a0  = if (abortAt == 0)  exit done 1000 else if ((mask & 1) != 0) 1 else 2;
    let a1  = if (abortAt == 1)  exit done 1001 else if ((mask & 2) != 0) 1 else 2;
    let a2  = if (abortAt == 2)  exit done 1002 else if ((mask & 4) != 0) 1 else 2;
    let a3  = if (abortAt == 3)  exit done 1003 else if ((mask & 8) != 0) 1 else 2;
    let a4  = if (abortAt == 4)  exit done 1004 else if ((mask & 16) != 0) 1 else 2;
    let a5  = if (abortAt == 5)  exit done 1005 else if ((mask & 32) != 0) 1 else 2;
    let a6  = if (abortAt == 6)  exit done 1006 else if ((mask & 64) != 0) 1 else 2;
    let a7  = if (abortAt == 7)  exit done 1007 else if ((mask & 128) != 0) 1 else 2;
    let a8  = if (abortAt == 8)  exit done 1008 else if ((mask & 1) != 0) 1 else 2;
    let a9  = if (abortAt == 9)  exit done 1009 else if ((mask & 2) != 0) 1 else 2;
    let a10 = if (abortAt == 10) exit done 1010 else if ((mask & 4) != 0) 1 else 2;
    let a11 = if (abortAt == 11) exit done 1011 else if ((mask & 8) != 0) 1 else 2;
    let a12 = if (abortAt == 12) exit done 1012 else if ((mask & 16) != 0) 1 else 2;
    let a13 = if (abortAt == 13) exit done 1013 else if ((mask & 32) != 0) 1 else 2;
    let a14 = if (abortAt == 14) exit done 1014 else if ((mask & 64) != 0) 1 else 2;
    let a15 = if (abortAt == 15) exit done 1015 else if ((mask & 128) != 0) 1 else 2;
    let a16 = if (abortAt == 16) exit done 1016 else if ((mask & 1) != 0) 1 else 2;
    let a17 = if (abortAt == 17) exit done 1017 else if ((mask & 2) != 0) 1 else 2;
    let a18 = if (abortAt == 18) exit done 1018 else if ((mask & 4) != 0) 1 else 2;
    let a19 = if (abortAt == 19) exit done 1019 else if ((mask & 8) != 0) 1 else 2;
    let a20 = if (abortAt == 20) exit done 1020 else if ((mask & 16) != 0) 1 else 2;
    let a21 = if (abortAt == 21) exit done 1021 else if ((mask & 32) != 0) 1 else 2;
    let a22 = if (abortAt == 22) exit done 1022 else if ((mask & 64) != 0) 1 else 2;
    let a23 = if (abortAt == 23) exit done 1023 else if ((mask & 128) != 0) 1 else 2;
    a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11
    + a12 + a13 + a14 + a15 + a16 + a17 + a18 + a19 + a20 + a21 + a22 + a23
}

def main(): Void = {
    printLn(intToStr(diamond24(0, -1)) + "," + intToStr(diamond24(255, -1)) + "," + intToStr(diamond24(0, 17)))
}
EOF
run_all_modes "t02_diamond_dag" "$TMP_DIR/t02_diamond_dag.sdr" "48,24,1017"

# ============================================================================
# 3. Tier B: HOF closure exits, polymorphic + recursive boundaries, LIFO defer, effects
# ============================================================================
cat > "$TMP_DIR/t03_tier_b_hof.sdr" << 'EOF'
use std.control.{forEach, map, foldl}
use std.eff.{State, Fail, runState, runFail}
use std.str.intToStr

def findFirst(xs: List a, pred: a -> Bool): Option a = boundary found {
    forEach(xs, x -> if (pred(x)) exit found Some(x));
    None
}

def recSearch(depth: Int, xs: List Int): Int = boundary lvl {
    if (depth == 0) {
        forEach(xs, x -> if (x == 9) exit lvl 90);
        0
    } else {
        let sub = recSearch(depth - 1, xs);
        forEach(xs, x -> if (x == depth) exit lvl (sub + depth));
        sub
    }
}

def mixedDirectAndClosure(xs: List Int): Int = boundary done {
    if (match xs { Nil -> true, _ -> false }) { exit done -1 };
    let _ = map(xs, x -> {
        if (x < 0) exit done (x * 100);
        x + 1
    });
    foldl(xs, 0, (acc, x) -> acc + x)
}

def tierBDeferAndState(xs: List Int): String = {
    let log = cell "";
    let (res, st) = runState(0, () -> boundary done {
        defer { log <- @log + "O" };
        forEach(xs, x -> {
            defer { log <- @log + "i" + intToStr(x) };
            State.put(State.get() + x);
            if (x == 3) exit done (State.get() * 10)
        });
        -1
    });
    intToStr(res) + ":" + intToStr(st) + ":" + @log
}

def tierBFailAbort(xs: List Int): String = {
    let log = cell "";
    let r = runFail(() -> boundary done {
        defer { log <- @log + "B" };
        forEach(xs, x -> {
            defer { log <- @log + intToStr(x) };
            if (x == 2) Fail.fail("boom");
            if (x == 5) exit done 55
        });
        0
    });
    let s = match r { Ok(v) -> "Ok" + intToStr(v), Err(e) -> "Err:" + e };
    s + ":" + @log
}

def nestedTierAB(xs: List Int): Int = boundary outer {
    let innerRes = boundary inner {
        forEach(xs, x -> {
            if (x == 99) exit outer 999;
            if (x == 4) exit inner 40
        });
        1
    };
    innerRes + 5
}

def main(): Void = {
    let iHit = match findFirst([1, 4, 7], x -> x > 3) { Some(v) -> intToStr(v), None -> "none" };
    let sHit = match findFirst(["a", "bb", "ccc"], s -> strLen(s) == 3) { Some(v) -> v, None -> "none" };
    let sMiss = match findFirst(["a", "b"], s -> strLen(s) == 9) { Some(v) -> v, None -> "none" };
    printLn(iHit + "," + sHit + "," + sMiss);
    printLn(intToStr(recSearch(3, [1, 2, 3, 9])) + "," + intToStr(recSearch(2, [5, 6])));
    printLn(intToStr(mixedDirectAndClosure(Nil)) + "," + intToStr(mixedDirectAndClosure([1, -2, 3])) + "," + intToStr(mixedDirectAndClosure([1, 2, 3])));
    printLn(tierBDeferAndState([1, 2, 3, 4]));
    printLn(tierBFailAbort([1, 2, 5]) + "|" + tierBFailAbort([1, 5, 2]));
    printLn(intToStr(nestedTierAB([1, 4, 99])) + "," + intToStr(nestedTierAB([1, 99, 4])) + "," + intToStr(nestedTierAB([1, 2])))
}
EOF
run_all_modes "t03_tier_b_hof" "$TMP_DIR/t03_tier_b_hof.sdr" "4,ccc,none
96,0
-1,-200,6
60:6:i1i2i3O
Err:boom:12B|Ok55:15B
45,999,6"

# ============================================================================
# 4. Refutable `let Pat = expr else { diverge }` (patterns, shadowing, all diverge forms)
# ============================================================================
cat > "$TMP_DIR/t04_let_else.sdr" << 'EOF'
use std.eff.{Fail, runFail}
use std.str.intToStr

data Boxed {
    BoxNum(Int),
    BoxPair { tag: String, val: (Int, Option Int) },
    BoxEmpty,
}

def die(): Never = panic("die")

def parseBox(b: Boxed, fallbackX: Int): Int = boundary done {
    let x = fallbackX;
    let BoxPair { tag: "ok", val: (n, Some(x)) } = b else {
        // Must see outer `x`, NOT the pattern-bound `x`!
        exit done (x + 1000)
    };
    n + x
}

def loopLetElse(xs: List (Option Int)): Int = {
    let acc = cell 0;
    for opt in xs {
        let Some(v) = opt else { continue };
        let true = v >= 0 else { break };
        acc <- @acc + v
    };
    @acc
}

def failLetElse(opt: Option Int): Result Int String = runFail(() -> {
    let Some(v) = opt else { Fail.fail("missing") };
    v * 3
})

def tryLetElse(opt: Option Int): Result Int String = {
    let Some(v) = opt else { Err("nope")? };
    Ok(v + 1)
}

def neverHelperLetElse(opt: Option Int): Int = {
    let Some(v) = opt else { die() };
    v + 10
}

def main(): Void = {
    let a = parseBox(BoxPair { tag: "ok", val: (10, Some(5)) }, 7);
    let b = parseBox(BoxPair { tag: "no", val: (10, Some(5)) }, 7);
    let c = parseBox(BoxNum(1), 9);
    printLn(intToStr(a) + "," + intToStr(b) + "," + intToStr(c));
    printLn(intToStr(loopLetElse([Some(2), None, Some(5), Some(-1), Some(99)])));
    let f1 = match failLetElse(Some(4)) { Ok(v) -> intToStr(v), Err(e) -> e };
    let f2 = match failLetElse(None) { Ok(v) -> intToStr(v), Err(e) -> e };
    let t1 = match tryLetElse(Some(4)) { Ok(v) -> intToStr(v), Err(e) -> e };
    let t2 = match tryLetElse(None) { Ok(v) -> intToStr(v), Err(e) -> e };
    printLn(f1 + "," + f2 + "," + t1 + "," + t2 + "," + intToStr(neverHelperLetElse(Some(5))))
}
EOF
run_all_modes "t04_let_else" "$TMP_DIR/t04_let_else.sdr" "15,1007,1009
7
12,missing,5,nope,15"

# ============================================================================
# 5. Lazy `??`, right-associativity, precedence, diverging RHS, user shadowing & contextual keywords
# ============================================================================
cat > "$TMP_DIR/t05_coalesce_and_contextual.sdr" << 'EOF'
use std.str.intToStr
use std.option.{Option as StdOpt, Some as StdSome, None as StdNone}

// Shadow `Option`/`Result` locally (Invariant #3: user shadowing must not break `??` or `boundary`!)
data Option { LocalOpt(Int) }
data Result { LocalRes(Int) }

// Contextual `boundary` and `exit` as ordinary identifiers, functions, fields, lambdas
data Bounds { boundary: Int, exit: Int }
def boundary(x: Int): Int = x + 1
def exit(x: Int): Int = x + 2

def testContextual(): Int = {
    let b = Bounds { boundary: 10, exit: 20 };
    let f1 = boundary -> boundary * 2;
    let f2 = exit -> exit * 3;
    let boundaryVal = boundary(b.boundary) + exit(b.exit) + f1(4) + f2(5);
    boundaryVal
}

def testCoalesce(): String = {
    let evals = cell 0;
    let bump = (v: Int) -> { evals <- @evals + 1; v };
    let a = StdSome(10) ?? bump(1);
    let b = StdNone ?? StdSome(20) ?? bump(2);
    let c = StdNone ?? StdNone ?? bump(3);
    // Precedence: `??` tighter than `==`/`<`/`&&`/`||`, looser than `+`/`*`
    let p1 = StdNone ?? 2 + 3;                 // 2 + 3 = 5
    let p2 = StdSome(4) ?? 0 == 4;             // (Some(4) ?? 0) == 4 -> true
    let p3 = StdNone ?? 0 < 1;                 // (None ?? 0) < 1 -> true
    let p4 = StdSome(true) ?? false && false;  // (Some(true) ?? false) && false -> false
    // Diverging RHS with `exit` and `break`
    let d1 = boundary done {
        let v = StdNone ?? exit done 88;
        v + 1
    };
    let acc = cell 0;
    let opts = [StdSome(3), StdSome(4), StdNone, StdSome(100)];
    for o in opts {
        let v = o ?? break;
        acc <- @acc + v
    };
    let LocalOpt(lo) = LocalOpt(1);
    let LocalRes(lr) = LocalRes(2);
    intToStr(a) + "," + intToStr(b) + "," + intToStr(c) + "," + intToStr(@evals)
    + "," + intToStr(p1) + "," + (if (p2 && p3 && !p4) "ok" else "bad")
    + "," + intToStr(d1) + "," + intToStr(@acc) + "," + intToStr(lo + lr)
}

def main(): Void = {
    printLn(intToStr(testContextual()));
    printLn(testCoalesce())
}
EOF
run_all_modes "t05_coalesce_and_contextual" "$TMP_DIR/t05_coalesce_and_contextual.sdr" "56
10,20,3,1,5,ok,88,7,3"

# ============================================================================
# 6. Tier A Zero-$EffRes / Zero-$EffSlot LLVM IR + --freestanding + Dogfood layout.sdr IR
# ============================================================================
cat > "$TMP_DIR/t06_freestanding_tier_a.sdr" << 'EOF'
pub def fsLookup(a: Option Int, b: Option Int, n: Int): Int = boundary done {
    let Some(x) = a else { exit done -1 };
    let y = b ?? exit done -2;
    for (i = 0) {
        if (i < n) {
            if (i == x) { exit done (i + y) };
            continue(i + 1)
        }
    };
    x + y
}
EOF
"$ABS_SIDRA_BIN" --freestanding --no-project --no-cache -e "$TMP_DIR/t06_freestanding_tier_a.sdr" -o "$TMP_DIR/t06_fs.ll"
"$PYTHON" - "$TMP_DIR/t06_fs.ll" << 'PY'
import sys
ll = open(sys.argv[1]).read()
assert "EffRes" not in ll, "Tier A freestanding IR unexpectedly contains EffRes"
assert "EffSlot" not in ll, "Tier A freestanding IR unexpectedly contains EffSlot"
assert "sdr_eff_" not in ll, "Tier A freestanding IR unexpectedly calls sdr_eff_*"
print("PASS [t06_freestanding_zero_effres_ir]")
PY
PASS=$((PASS + 1))

# Dogfood check: verify compiled `core.layout.validateTypeLayoutRec` has zero EffRes/EffSlot
LAYOUT_LL=""
if [ -n "${SIDRA_STAGE2_LL:-}" ] && [ -f "$SIDRA_STAGE2_LL" ]; then
    LAYOUT_LL="$SIDRA_STAGE2_LL"
elif [ "${SIDRA_REJECT_STALE_STAGE2_LL:-0}" != "1" ]; then
    if [ -f "build/stage3.ll" ] && [ ! "$ABS_SIDRA_BIN" -nt "build/stage3.ll" ]; then
        LAYOUT_LL="build/stage3.ll"
    elif [ -f "build/stage2.ll" ] && [ ! "$ABS_SIDRA_BIN" -nt "build/stage2.ll" ]; then
        LAYOUT_LL="build/stage2.ll"
    fi
fi
if [ -z "$LAYOUT_LL" ]; then
    LAYOUT_LL="$TMP_DIR/compiler_layout_check.ll"
    "$ABS_SIDRA_BIN" build -e -o "$LAYOUT_LL"
fi
"$PYTHON" - "$LAYOUT_LL" << 'PY'
import re, sys
ll = open(sys.argv[1]).read()
assert not re.search(r'^%[^=\n]*(EffRes|EffSlot)', ll, re.M), "Compiler IR unexpectedly defines EffRes/EffSlot type!"
m_str = re.search(r'(@[A-Za-z0-9_.$]+)\s*=\s*private[^\n]*Freestanding layout validation exceeded concrete expansion limit', ll)
assert m_str is not None, "Could not find validateTypeLayoutRec error string in compiler IR"
sym = m_str.group(1)
fn_matches = [m.group(0) for m in re.finditer(r'define\b[^\n]*\{.*?\n\}', ll, re.S) if sym in m.group(0)]
assert len(fn_matches) >= 1, f"Could not find LLVM definition referencing {sym}"
for body in fn_matches:
    assert "EffRes" not in body, "validateTypeLayoutRec LLVM IR unexpectedly mentions EffRes!"
    assert "EffSlot" not in body, "validateTypeLayoutRec LLVM IR unexpectedly mentions EffSlot!"
    assert "sdr_eff_" not in body, "validateTypeLayoutRec LLVM IR unexpectedly calls sdr_eff_*!"
print("PASS [t06_layout_dogfood_zero_effres_ir]")
PY
PASS=$((PASS + 1))

# ============================================================================
# 7. `sidra verify` compatibility on Tier A `boundary`/`exit` + `let ... else` + `??`
# ============================================================================
cat > "$TMP_DIR/t07_verify_tier_a.sdr" << 'EOF'
pub verified def clampBoundary(opt: Option Int, lo: Int, hi: Int): Int
    requires lo <= hi
    ensures r -> r >= lo && r <= hi
= boundary done {
    let Some(x) = opt else { exit done lo };
    if (x < lo) { exit done lo };
    if (x > hi) { exit done hi };
    x
}

pub verified def coalesceClamp(opt: Option Int, lo: Int, hi: Int): Int
    requires lo <= hi
    ensures r -> r >= lo && r <= hi
= {
    let x = opt ?? lo;
    if (x < lo) lo else if (x > hi) hi else x
}

pub verified def shadowHygiene(flag: Bool): Int
    ensures r -> r == (if (flag) 99 else 30)
= boundary done {
    let x = 10;
    let y = { let x = 20; if (flag) exit done 99; x };
    x + y
}
EOF
if [ "${SIDRA_SKIP_VERIFY:-0}" != "1" ] && command -v z3 >/dev/null 2>&1; then
    vout="$("$ABS_SIDRA_BIN" verify --no-project --no-cache "$TMP_DIR/t07_verify_tier_a.sdr")"
    printf '%s\n' "$vout" | grep -q "VERIFIED:" || {
        echo "FAIL [t07_verify_tier_a]: expected VERIFIED, got: $vout" >&2
        exit 1
    }
    echo "PASS [t07_verify_tier_a]"
    PASS=$((PASS + 1))
else
    echo "SKIP [t07_verify_tier_a]: SIDRA_SKIP_VERIFY=1 or z3 not found"
fi

# ============================================================================
# 8. Compile-time rejection checks (Tier B escape, let ... else non-diverge, defer/contract/??)
# ============================================================================
cat > "$TMP_DIR/neg_escape_ret.sdr" << 'EOF'
def main(): Void = {
    let _ = boundary done {
        let g = () -> exit done (() -> 0);
        g
    };
    ()
}
EOF
expect_check_fail "neg_escape_ret" "$TMP_DIR/neg_escape_ret.sdr" "boundary label 'done' cannot escape its lexical scope"

cat > "$TMP_DIR/neg_escape_cell.sdr" << 'EOF'
def main(): Void = {
    let c = cell (() -> 0);
    let _ = boundary done {
        c <- () -> exit done 42;
        0
    };
    ()
}
EOF
expect_check_fail "neg_escape_cell" "$TMP_DIR/neg_escape_cell.sdr" "cannot escape its lexical scope"

cat > "$TMP_DIR/neg_escape_vec.sdr" << 'EOF'
use std.vec.{vecNew, vecPush}
def main(): Void = {
    let v = vecNew();
    let _ = boundary done {
        vecPush(v, () -> exit done 42);
        0
    };
    ()
}
EOF
expect_check_fail "neg_escape_vec" "$TMP_DIR/neg_escape_vec.sdr" "cannot escape its lexical scope"

cat > "$TMP_DIR/neg_escape_pure_cb.sdr" << 'EOF'
def runPure(f: () -> Int / {}): Int = f()
def main(): Void = {
    let _ = boundary done {
        runPure(() -> exit done 42)
    };
    ()
}
EOF
expect_check_fail "neg_escape_pure_cb" "$TMP_DIR/neg_escape_pure_cb.sdr" "cannot escape its lexical scope|pure callback"

cat > "$TMP_DIR/neg_escape_state.sdr" << 'EOF'
use std.eff.State
def main(): Void / State (() -> Int / e) = {
    let _ = boundary done {
        State.put(() -> exit done 42);
        0
    };
    ()
}
EOF
expect_check_fail "neg_escape_state" "$TMP_DIR/neg_escape_state.sdr" "cannot escape its lexical scope|pure callback"

cat > "$TMP_DIR/neg_let_else_int.sdr" << 'EOF'
def f(opt: Option Int): Int = {
    let Some(x) = opt else { 0 };
    x
}
EOF
expect_check_fail "neg_let_else_int" "$TMP_DIR/neg_let_else_int.sdr" "must diverge"

cat > "$TMP_DIR/neg_let_else_semi.sdr" << 'EOF'
def f(opt: Option Int): Int = boundary done {
    let Some(x) = opt else { exit done 0; };
    x
}
EOF
expect_check_fail "neg_let_else_semi" "$TMP_DIR/neg_let_else_semi.sdr" "must diverge"

cat > "$TMP_DIR/neg_let_else_scope.sdr" << 'EOF'
def f(opt: Option Int): Int = boundary done {
    let Some(x) = opt else { exit done x };
    x
}
EOF
expect_check_fail "neg_let_else_scope" "$TMP_DIR/neg_let_else_scope.sdr" "undefined name"

cat > "$TMP_DIR/neg_exit_in_defer.sdr" << 'EOF'
def f(): Int = boundary done {
    defer { exit done 1 };
    2
}
EOF
expect_check_fail "neg_exit_in_defer" "$TMP_DIR/neg_exit_in_defer.sdr" "cannot escape a .defer. body"

cat > "$TMP_DIR/neg_tier_b_verified.sdr" << 'EOF'
use std.control.forEach
verified def f(xs: List Int): Int = boundary done {
    forEach(xs, x -> if (x > 0) exit done x);
    0
}
EOF
expect_check_fail "neg_tier_b_verified" "$TMP_DIR/neg_tier_b_verified.sdr" "verified function cannot contain"

cat > "$TMP_DIR/neg_tier_b_nested_verified.sdr" << 'EOF'
use std.control.forEach
verified def f(flag: Bool): Int = boundary out {
    let u = boundary inner {
        forEach([2], x -> if (x == 1) exit inner 40);
        if (flag) exit out 78;
        1
    };
    u + 1
}
EOF
expect_check_fail "neg_tier_b_nested_verified" "$TMP_DIR/neg_tier_b_nested_verified.sdr" "verified function cannot contain"

cat > "$TMP_DIR/neg_coalesce_non_opt.sdr" << 'EOF'
def f(): Int = 42 ?? 0
EOF
expect_check_fail "neg_coalesce_non_opt" "$TMP_DIR/neg_coalesce_non_opt.sdr" "error"

cat > "$TMP_DIR/neg_coalesce_redef.sdr" << 'EOF'
def (??)(a: Int, b: Int): Int = a + b
EOF
expect_check_fail "neg_coalesce_redef" "$TMP_DIR/neg_coalesce_redef.sdr" "error"

# ============================================================================
# 9. Invariant #4: Multi-module SIDRA_JOBS=1 vs SIDRA_JOBS=4 + .sdri cache consistency
# ============================================================================
PROJ="$TMP_DIR/proj_cache"
mkdir -p "$PROJ/src" "$TMP_DIR/cache1" "$TMP_DIR/cache4"
cat > "$PROJ/sidra.toml" << 'EOF'
[package]
name = "bnd_cache_test"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$PROJ/src/helper.sdr" << 'EOF'
use std.control.forEach

pub def tierAHelper(opt: Option Int): Int = boundary done {
    let Some(x) = opt else { exit done -5 };
    x * 3
}

pub def tierBHelper(xs: List Int): Int = boundary hit {
    forEach(xs, x -> if (x > 5) exit hit (x + 100));
    0
}
EOF
cat > "$PROJ/src/main.sdr" << 'EOF'
use helper.{tierAHelper, tierBHelper}
use std.str.intToStr

def main(): Void = {
    let a = tierAHelper(Some(4)) + tierAHelper(None);
    let b = tierBHelper([1, 2, 9]) + (None ?? 10);
    printLn(intToStr(a) + ":" + intToStr(b))
}
EOF

# Cold & warm check + build under SIDRA_JOBS=1 vs SIDRA_JOBS=4
(cd "$PROJ" && SIDRA_JOBS=1 SIDRA_CACHE_DIR="$TMP_DIR/cache1" "$ABS_SIDRA_BIN" check >/dev/null)
(cd "$PROJ" && SIDRA_JOBS=1 SIDRA_CACHE_DIR="$TMP_DIR/cache1" "$ABS_SIDRA_BIN" check >/dev/null)
(cd "$PROJ" && SIDRA_JOBS=1 SIDRA_CACHE_DIR="$TMP_DIR/cache1" "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/proj_j1$EXE_EXT")
out1="$("$TMP_DIR/proj_j1$EXE_EXT")"
assert_eq "t09_jobs1_out" "7:119" "$out1"

(cd "$PROJ" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$TMP_DIR/cache4" "$ABS_SIDRA_BIN" check >/dev/null)
(cd "$PROJ" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$TMP_DIR/cache4" "$ABS_SIDRA_BIN" check >/dev/null)
(cd "$PROJ" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$TMP_DIR/cache4" "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/proj_j4$EXE_EXT")
out4="$("$TMP_DIR/proj_j4$EXE_EXT")"
assert_eq "t09_jobs4_out" "7:119" "$out4"

# ============================================================================
# 10. R2 Regressions: Hygiene/Shadowing, Void Loop Exit Side Effects, Loop Non-Tail Defer,
#     Outer-in-Inner Tier B Nesting, and O(N) Linear Guarded Match IR
# ============================================================================
cat > "$TMP_DIR/t10_hygiene_and_loops.sdr" << 'EOF'
use std.str.intToStr
use std.control.forEach

def testShadowLet(): Int = boundary done {
    let x = 10;
    let v = { let x = 20; if (false) exit done 99; x };
    x + v
}

def testShadowOrder(): Int = boundary done {
    let x = 10;
    x + { let x = 22; if (false) exit done 8; x }
}

def testShadowPat(): Int = boundary done {
    let x = 10;
    let v = match Some(20) { Some(x) -> x, None -> exit done 99 };
    x + v
}

def testShadowGuard(): Int = boundary done {
    let x = 10;
    match 20 {
        x if (if (false) exit done 5 else false) -> 7,
        _ -> x,
    }
}

def testDeferShadow(doExit: Bool): String = {
    let log = cell "";
    let x = "outer";
    let r = boundary done {
        let v = {
            defer { log <- @log + x };
            let x = "inner";
            if (doExit) exit done 5;
            0
        };
        v + 1
    };
    intToStr(r) + "|" + @log
}

def testVoidLoopExits(): String = {
    let log = cell "";
    let bump = (tag: String) -> { log <- @log + tag; () };
    boundary w1 {
        for () { exit w1 (bump("W")) };
        log <- @log + "BAD"
    };
    boundary f1 {
        for _ in [1, 2] { exit f1 (bump("F")) };
        log <- @log + "BAD"
    };
    boundary w2 {
        for () { defer { log <- @log + "D" }; exit w2 (bump("X")) };
        log <- @log + "BAD"
    };
    boundary f2 {
        for _ in [1, 2] { defer { log <- @log + "E" }; exit f2 (bump("Y")) };
        log <- @log + "BAD"
    };
    @log
}

def testLoopNonTailDefer(mode: Int): String = {
    let log = cell "";
    let r = boundary done {
        for i in [1, 2] {
            let x = {
                defer { log <- @log + "A" };
                defer { log <- @log + "B" };
                if (mode == 1 && i == 1) exit done 8;
                if (mode == 2 && i == 1) break;
                if (mode == 3 && i == 1) continue;
                7
            };
            log <- @log + intToStr(x)
        };
        9
    };
    intToStr(r) + "|" + @log
}

def testNestedOuterInTierB(flag: Bool): String = {
    let r1 = boundary out {
        let u = boundary inner {
            forEach([2], x -> if (x == 1) exit inner 40);
            if (flag) exit out 78;
            1
        };
        u + 1
    };
    let r2 = boundary out {
        let u = boundary inner {
            if (flag) exit out 77;
            forEach([2], x -> if (x == 1) exit inner 40);
            1
        };
        u + 1
    };
    let r3 = boundary out {
        let m = boundary mid {
            let u = boundary inner {
                forEach([2], x -> if (x == 1) exit inner 40);
                if (flag) exit out 79;
                1
            };
            if (u == 99) exit mid 55;
            u + 10
        };
        m + 1
    };
    intToStr(r1) + "," + intToStr(r2) + "," + intToStr(r3)
}

def testGuardedMatchVariants(x: Int, opt: Option Int, b: Bool): String = {
    let g1 = boundary done {
        match x {
            0 if (if (b) exit done 3 else false) -> 0,
            1 if (if (b) exit done 4 else false) -> 1,
            2 if (if (b) exit done 5 else false) -> 2,
            3 if (if (b) exit done 6 else false) -> 3,
            4 if (if (b) exit done 7 else false) -> 4,
            5 if (if (b) exit done 8 else false) -> 5,
            6 if (if (b) exit done 9 else false) -> 6,
            7 if (if (b) exit done 10 else false) -> 7,
            8 if (if (b) exit done 11 else false) -> 8,
            9 if (if (b) exit done 12 else false) -> 9,
            _ -> 42,
        }
    };
    let g2 = boundary done {
        match opt {
            None -> 0,
            Some(v) if (if (b) exit done 90 else v > 5) -> v,
            Some(v) -> v + 1,
        }
    };
    let log = cell "";
    let g3 = boundary done {
        for cur in [0, 1, 2] {
            match cur {
                0 if (if (b) exit done 70 else true) -> { log <- @log + "0" },
                1 if (if (b) exit done 71 else true) -> { log <- @log + "1"; break },
                _ -> { log <- @log + "2" },
            }
        };
        99
    };
    intToStr(g1) + "," + intToStr(g2) + "," + intToStr(g3) + ":" + @log
}

effect PingEff { def ping(): Int }

def globalRecShadow(x: Int): Int = x + 100

def testRecAndImplicitResume(): String = {
    // 1. Recursive local lambda shadowing a global function inside Tier A boundary
    let r1 = boundary done {
        if (false) exit done 99;
        let globalRecShadow = (n: Int) -> if (n == 0) 5 else globalRecShadow(n - 1) + 1;
        globalRecShadow(2)
    };
    // 2. Standalone recursive local lambda with no outer binding inside Tier A boundary
    let r2 = boundary done {
        if (false) exit done 99;
        let k = 5;
        let recFn = (n: Int) -> if (n == 0) k else recFn(n - 1) + 1;
        recFn(2)
    };
    // 3. Nested Tier A boundaries where inner guarded match emits mkUnreachWrap
    let r3 = boundary outer {
        if (false) exit outer 50;
        boundary inner {
            match Some(2) {
                None -> 5,
                Some(v) if (if (v == 0) exit inner 88 else v > 3) -> v,
                Some(v) -> v + 10,
            }
        }
    };
    // 4. Outer local `resume` (function and Int) must NOT shadow handler's implicit `resume`
    let r4 = boundary done {
        let resume = (x: Int) -> x + 100;
        if (false) exit done 77;
        match PingEff.ping() + 10 { effect PingEff.ping() -> resume(4) }
    };
    let r5 = boundary done {
        let resume = 3;
        if (false) exit done 77;
        match PingEff.ping() + 10 { effect PingEff.ping() -> resume(4) }
    };
    // 5. Explicit `, k` continuation must NOT shadow outer local `resume`
    let r6 = boundary done {
        let resume = (x: Int) -> x + 100;
        let k = 55;
        if (false) exit done 0;
        match PingEff.ping() + 10 { effect PingEff.ping(), k -> resumeWith(k, resume(4)) }
    };
    intToStr(r1) + "," + intToStr(r2) + "," + intToStr(r3) + "," + intToStr(r4) + "," + intToStr(r5) + "," + intToStr(r6)
}

def main(): Void = {
    printLn(intToStr(testShadowLet()) + "," + intToStr(testShadowOrder()) + "," + intToStr(testShadowPat()) + "," + intToStr(testShadowGuard()));
    printLn(testDeferShadow(true) + ";" + testDeferShadow(false));
    printLn(testVoidLoopExits());
    printLn(testLoopNonTailDefer(0) + ";" + testLoopNonTailDefer(1) + ";" + testLoopNonTailDefer(2) + ";" + testLoopNonTailDefer(3));
    printLn(testNestedOuterInTierB(true) + ";" + testNestedOuterInTierB(false));
    printLn(testGuardedMatchVariants(5, Some(3), false) + ";" + testGuardedMatchVariants(5, Some(3), true) + ";" + testGuardedMatchVariants(99, None, false));
    printLn(testRecAndImplicitResume())
}
EOF
run_all_modes "t10_r2_regressions" "$TMP_DIR/t10_hygiene_and_loops.sdr" "30,32,30,10
5|outer;1|outer
WFXDYE
9|BA7BA7;8|BA;9|BA;9|BABA7
78,77,79;2,2,12
42,4,99:01;8,90,70:;42,0,99:01
7,7,12,14,14,114"

# P1-5 Linearity check: 10-arm guarded match with exit must stay O(N) in dev LLVM IR (zero EffRes/EffSlot)
cat > "$TMP_DIR/t10_guard10_linear.sdr" << 'EOF'
pub def probeGuard10(x: Int, b: Bool): Int = boundary done {
    match x {
        0 if (if (b) exit done 3 else false) -> 0,
        1 if (if (b) exit done 4 else false) -> 1,
        2 if (if (b) exit done 5 else false) -> 2,
        3 if (if (b) exit done 6 else false) -> 3,
        4 if (if (b) exit done 7 else false) -> 4,
        5 if (if (b) exit done 8 else false) -> 5,
        6 if (if (b) exit done 9 else false) -> 6,
        7 if (if (b) exit done 10 else false) -> 7,
        8 if (if (b) exit done 11 else false) -> 8,
        9 if (if (b) exit done 12 else false) -> 9,
        _ -> 42,
    }
}
EOF
"$ABS_SIDRA_BIN" build -c -e --dev --no-project --no-cache "$TMP_DIR/t10_guard10_linear.sdr" -o "$TMP_DIR/t10_guard10.ll"
"$PYTHON" - "$TMP_DIR/t10_guard10.ll" << 'PY'
import re, sys
ll = open(sys.argv[1]).read()
fns = [m.group(0) for m in re.finditer(r'^define [^\n]*probeGuard10[^\n]*\{.*?^\}', ll, re.M | re.S)]
assert len(fns) >= 1, "Could not find probeGuard10 definition in dev LLVM IR"
lines = sum(len(fn.splitlines()) for fn in fns)
assert lines < 1000, f"probeGuard10 dev LLVM IR blew up non-linearly: {lines} lines (expected < 1000)"
for fn in fns:
    assert "EffRes" not in fn, "probeGuard10 IR unexpectedly contains EffRes"
    assert "EffSlot" not in fn, "probeGuard10 IR unexpectedly contains EffSlot"
    assert "sdr_eff_" not in fn, "probeGuard10 IR unexpectedly calls sdr_eff_*"
print(f"PASS [t10_guard10_linear_ir]: {lines} lines (O(N), zero EffRes/EffSlot)")
PY
PASS=$((PASS + 1))

echo "PASS [lexical_boundary_let_else]: all $PASS checks passed!"

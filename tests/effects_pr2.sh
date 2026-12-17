#!/bin/sh
# PR 2 Algebraic Effects test suite (Layer 2 Abortive / `Never` + `defer` LIFO):
# - 5-mode end-to-end parity (sidra eval, Native LLVM -O2, Native --dev, JS, WasmGC):
#   Fail/Never, non-Never abort, conditional resume-or-abort, guarded resume+abort,
#   multi-op & multi-effect handlers, outer Fail A bubbling through inner Fail B by promptId,
#   re-entrant recursive same-handler dynamic promptDepth, higher-order callback to outer handler,
#   strict LIFO `defer` across stack frames / while / for / break / continue / non-Void defer /
#   L1-in-defer / defer-in-abort-arm, short-circuit &&/||, guard abort trap, left-to-right args,
#   value-arm break/continue, GlobalValDef, first-class Fail.fail & subeffect coercions,
#   nested ExHandle inside effect arm, and user-shadowed `panic`.
# - Pure L1 LLVM IR verification: zero `$EffRes` / `$EffSlot` pollution.
# - Fail-closed diagnostics: Never+resume, Never+,k, Layer 3, escaping break/continue,
#   and PR 1b P2 fix (non-regular ADT coercion reports outer `'Nest'`).
# - 5 Compiler Invariants: order independence, diamond DAG, cross-module shadowing (Fail + Never),
#   SIDRA_JOBS=1 vs 4 & `.sdri` cache reuse, and `verify` pure-only enforcement.
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
UNAME_S="$(uname -s)"
IS_WIN=0
if [ "${OS:-}" = "Windows_NT" ] || case "$UNAME_S" in MINGW*|MSYS*|CYGWIN*) true ;; *) false ;; esac; then
    IS_WIN=1
fi
EXE_EXT="${EXE_EXT:-}"
if [ "$IS_WIN" = "1" ] && [ -z "$EXE_EXT" ]; then
    EXE_EXT=".exe"
fi
ABS_SIDRA_BIN="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RUNTIME="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_effects_pr2.XXXXXX")"
if [ "$IS_WIN" = "1" ] && command -v cygpath >/dev/null 2>&1; then
    TMP_DIR="$(cygpath -m "$TMP_DIR")"
    ABS_SIDRA_BIN="$(cygpath -m "$ABS_SIDRA_BIN")"
    ABS_RUNTIME="$(cygpath -m "$ABS_RUNTIME")"
fi
trap 'rm -rf "$TMP_DIR"' EXIT

PASS=0

assert_eq() {
    name="$1"
    expected="$(printf '%s' "$2" | tr -d '\r')"
    actual="$(printf '%s' "$3" | tr -d '\r')"
    if [ "$expected" != "$actual" ]; then
        echo "FAIL [$name]:" >&2
        echo "  expected: $expected" >&2
        echo "  actual:   $actual" >&2
        exit 1
    fi
    echo "PASS [$name]"
    PASS=$((PASS + 1))
}

expect_err_cmd() {
    name="$1"
    mode="$2"
    file="$3"
    pattern="$4"
    set +e
    if [ "$mode" = "check" ]; then
        out="$("$ABS_SIDRA_BIN" check --no-project --no-cache "$file" 2>&1)"
    elif [ "$mode" = "verify" ]; then
        out="$("$ABS_SIDRA_BIN" verify --no-project --no-cache "$file" 2>&1)"
    else
        out="$("$ABS_SIDRA_BIN" build --no-project --no-cache -e "$file" -o "$TMP_DIR/$name.ll" 2>&1)"
    fi
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [$name]: expected error matching '$pattern', but succeeded" >&2
        exit 1
    fi
    if ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
        echo "FAIL [$name]: error did not match '$pattern': $out" >&2
        exit 1
    fi
    echo "PASS [$name]"
    PASS=$((PASS + 1))
}

run_wgc() {
    wasm_path="$1"
    mjs_path="$2"
    wgc_dir="$(dirname "$mjs_path")"
    wasm_base="$(basename "$wasm_path")"
    mjs_base="$(basename "$mjs_path")"
    runner="$wgc_dir/run_wgc_$$.mjs"
    cat > "$runner" << EOF
import { readFileSync } from "node:fs";
import { instantiate } from "./$mjs_base";
const wasmBytes = readFileSync(new URL("./$wasm_base", import.meta.url));
await instantiate(wasmBytes);
EOF
    rc=0
    node "$runner" || rc=$?
    rm -f "$runner"
    return "$rc"
}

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
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O2 "$src" -o "$TMP_DIR/${prefix}_js.mjs"
        out="$(node "$TMP_DIR/${prefix}_js.mjs")"
        assert_eq "${prefix}_js" "$expected" "$out"

        "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 "$src" -o "$TMP_DIR/${prefix}_wgc.wasm"
        out="$(run_wgc "$TMP_DIR/${prefix}_wgc.wasm" "$TMP_DIR/${prefix}_wgc.mjs")"
        assert_eq "${prefix}_wasmgc" "$expected" "$out"
    fi
}

# ============================================================================
# 1. Core Layer 2 Parity: Fail/Never, Conditional Resume/Abort, Nested Bubbling,
#    Re-Entrant PromptDepth, HOF Callback, Defer LIFO & Loops
# ============================================================================

cat > "$TMP_DIR/t01_core_l2.sdr" << 'EOF'
use std.list.{listMap, listLen}
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.str.{intToStr}

effect FailA e {
    def failA(err: e): Never,
}

effect FailB e {
    def failB(err: e): Never,
}

effect Abort {
    def stop(code: Int): Int,
}

effect Check {
    def verify(n: Int): Int,
    def tag(): String,
}

effect State s {
    def get(): s,
    def put(v: s): Void,
}

effect Log {
    def log(msg: String): Void,
}

effect Higher {
    def runCb(cb: () -> Int / FailB String): Int,
}

def catchFailA(body: () -> a / {FailA e | eff}): Result a e / eff =
    match body() {
        v -> Ok(v),
        effect FailA.failA(err) -> Err(err),
    }

def deepHelper(x: Int, trace: Cell String): Int / {FailA String, FailB Int, Log} = {
    defer { trace <- @trace + "d_helper;" };
    Log.log("h");
    if (x < 0) FailA.failA("neg:" + intToStr(x))
    else if (x == 0) FailB.failB(77)
    else x * 10
}

// Re-entrant recursive same-handler dynamic promptDepth test:
// Frame 1 (depth=1) installs FailA + Log whose arm calls FailA on Frame 1;
// Frame 2 (depth=2) installs another FailA, then triggers Log -> Frame 1's FailA!
// Frame 2 MUST NOT catch Frame 1's abort; its defers MUST run in LIFO order.
def reentrant(n: Int, tr: Cell String): String / Log =
    match {
        defer { tr <- @tr + "rd" + intToStr(n) + ";" };
        if (n == 1) {
            match reentrant(0, tr) {
                effect Log.log(m) -> FailA.failA("via_log:" + m),
            }
        } else {
            Log.log("ping");
            "unreachable"
        }
    } {
        v -> v,
        effect FailA.failA(msg) -> {
            tr <- @tr + "catch" + intToStr(n) + ";";
            "caught(" + intToStr(n) + "):" + msg
        },
    }

// GlobalValDef using Layer 2 handler
def gHandled: Int = match (if (true) FailA.failA("g") else 1) {
    v -> v + 1,
    effect FailA.failA(_) -> 88,
}

def main(): Void = {
    // 1a. Outer FailA bubbles past inner FailB + Log with strict LIFO defer, and abort arm runs AFTER all defers
    let tr1 = cell "";
    let r1 = match {
        defer { tr1 <- @tr1 + "d_outer;" };
        let mid = match {
            defer { tr1 <- @tr1 + "d_inner;" };
            let r = match {
                defer { tr1 <- @tr1 + "d_log;" };
                deepHelper(-3, tr1)
            } {
                effect Log.log(m) -> { tr1 <- @tr1 + "L:" + m + ";"; resume(()) },
            };
            r + 1
        } {
            v -> v,
            effect FailB.failB(code) -> { tr1 <- @tr1 + "wrong_b;"; code },
        };
        mid + 100
    } {
        v -> Ok(v),
        effect FailA.failA(e) -> { tr1 <- @tr1 + "arm_a;"; Err(e) },
    };
    let s1 = match r1 { Ok(v) -> "Ok:" + intToStr(v), Err(e) -> "Err:" + e } + "/" + @tr1;

    // 1b. Non-Never abort + mixed value pattern matching
    let r2 = match (Some(Abort.stop(9) + 100)) {
        Some(v) -> v,
        None -> -1,
        effect Abort.stop(c) -> c * 3,
    };

    // 1c. Conditional tail-resume-or-abort + multi-op effect (tag resumes, verify conditionally aborts)
    let r3 = match {
        let t = Check.tag();
        let a = Check.verify(5);
        let b = Check.verify(-4);
        t + ":" + intToStr(a + b)
    } {
        v -> "ok:" + v,
        effect Check.tag() -> resume("T"),
        effect Check.verify(n) if (n == 0) -> "zero",
        effect Check.verify(n) -> if (n < 0) "bad:" + intToStr(n) else resume(n * 2),
    };

    // 1d. Re-entrant dynamic promptDepth disambiguation
    let tr4 = cell "";
    let r4 = match reentrant(1, tr4) { effect Log.log(_) -> resume(()) };
    let s4 = r4 + "/" + @tr4;

    // 1e. Higher-order callback invoked inside outer handler's fresh nested handler bubbles FailB cleanly
    let r5 = match {
        match {
            Higher.runCb(() -> FailB.failB("from_cb"))
        } {
            v -> "ok:" + intToStr(v),
            effect Higher.runCb(cb) -> {
                // Fresh inner FailA inside Higher's arm must NOT collide with outer FailB!
                let x = match cb() {
                    v -> v + 1,
                    effect FailA.failA(_) -> -999,
                };
                resume(x)
            },
        }
    } {
        v -> v,
        effect FailB.failB(m) -> "outer_b:" + m,
    };

    // 1f. Multi-effect handler {State Int, FailA String} + defer with L1 effect during L2 unwind + defer inside abort arm
    let tr6 = cell "";
    let st = cell 10;
    let r6 = match {
        defer { State.put(@st + 1); tr6 <- @tr6 + "d_scrut:" + intToStr(State.get()) + ";" };
        State.put(State.get() + 5);
        FailA.failA("boom")
    } {
        v -> v,
        effect State.get() -> resume(@st),
        effect State.put(nv) -> { st <- nv; resume(()) },
        effect FailA.failA(m) -> {
            defer { tr6 <- @tr6 + "d_arm;" };
            tr6 <- @tr6 + "arm:" + m + ";";
            @st
        },
    };
    let s6 = intToStr(r6) + "/" + @tr6;

    // 1g. while + for + break + continue + non-Void defer + value-arm break + Layer 2 abort
    let tr7 = cell "";
    let r7 = catchFailA(() -> {
        let i = cell 0;
        while (@i < 5) {
            let cur = @i;
            i <- cur + 1;
            defer { tr7 <- @tr7 + "wd" + intToStr(cur) + ";" };
            let v: Int = {
                defer { tr7 <- @tr7 + "nd" + intToStr(cur) + ";" };
                if (cur == 1) { continue; 0 }
                else if (cur == 2) FailA.failA("w2")
                else cur * 10
            };
            tr7 <- @tr7 + "v" + intToStr(v) + ";"
        };
        0
    });
    let tr8 = cell "";
    let r8 = catchFailA(() -> {
        for x in [10, 20, 30] {
            defer { tr8 <- @tr8 + "fd" + intToStr(x) + ";" };
            if (x == 20) FailA.failA("f20")
        };
        1
    });
    // Value-arm break in loop wrapping a Layer 2 handler
    let sum9 = cell 0;
    let k = cell 0;
    while (@k < 5) {
        let cur = @k;
        k <- cur + 1;
        match (if (cur == 1) FailA.failA("skip1") else cur) {
            3 -> break,
            v -> { sum9 <- @sum9 + v },
            effect FailA.failA(_) -> { sum9 <- @sum9 + 100 },
        }
    };
    let s789 = (match r7 { Ok(_) -> "ok", Err(e) -> e }) + "/" + @tr7 + "|"
             + (match r8 { Ok(_) -> "ok", Err(e) -> e }) + "/" + @tr8 + "|"
             + intToStr(@sum9);

    printLn(s1 + " || " + intToStr(r2) + " || " + r3 + " || " + s4 + " || " + r5 + " || " + s6 + " || " + s789 + " || " + intToStr(gHandled))
}
EOF

EXPECTED_T01="Err:neg:-3/L:h;d_helper;d_log;d_inner;d_outer;arm_a; || 27 || bad:-4 || caught(1):via_log:ping/rd0;rd1;catch1; || outer_b:from_cb || 16/d_scrut:16;arm:boom;d_arm; || w2/nd0;v0;wd0;nd1;wd1;nd2;wd2;|f20/fd10;fd20;|102 || 88"
run_all_5_modes "t01_core_l2" "$TMP_DIR/t01_core_l2.sdr" "$EXPECTED_T01"

# ============================================================================
# 2. Control-Flow Precision, Coercions, First-Class Ops & Nested Handle in Arm
# ============================================================================

cat > "$TMP_DIR/t02_edge_l2.sdr" << 'EOF'
use std.list.{listMap, listLen}
use std.str.{intToStr}

effect Fail e { def fail(err: e): Never }
effect Clock { def now(): Int }
effect Inner { def check(x: Int): Int }

def bump(c: Cell String, tag: String): Int = { c <- @c + tag; 1 }
def sum3(a: Int, b: Int, c: Int): Int = a + b + c

def countdown(n: Int): Int / Fail String =
    if (n <= 0) Fail.fail("done500")
    else countdown(n - 1)

def main(): Void = {
    // 2a. Short-circuit && and || must NOT evaluate RHS Fail.fail
    let sc1 = match (false && (if (true) Fail.fail("and_rhs") else true)) {
        v -> if (v) "T" else "F",
        effect Fail.fail(m) -> "E:" + m,
    };
    let sc2 = match (true || (if (true) Fail.fail("or_rhs") else false)) {
        v -> if (v) "T" else "F",
        effect Fail.fail(m) -> "E:" + m,
    };

    // 2b. Match guard abort trap: later arms MUST NOT run when an earlier guard aborts
    let gtr = cell "";
    let mg = match (match 5 {
        x if ({ gtr <- @gtr + "g1;"; if (x == 5) Fail.fail("guard_boom") else false }) -> { gtr <- @gtr + "b1;"; 1 },
        _ if ({ gtr <- @gtr + "g2;"; true }) -> { gtr <- @gtr + "b2;"; 2 },
        _ -> { gtr <- @gtr + "b3;"; 3 },
    }) {
        v -> "ok:" + intToStr(v),
        effect Fail.fail(m) -> m + "/" + @gtr,
    };

    // 2c. Left-to-right argument evaluation before abort (both tuple and direct 3-arg call + defer)
    let ltr = cell "";
    let lr = match ((bump(ltr, "a;"), (if (true) Fail.fail("mid") else 0), bump(ltr, "c;"))) {
        _ -> "ok",
        effect Fail.fail(m) -> m + "/" + @ltr,
    };
    let ltrCall = cell "";
    let lrCall = match ({
        defer { ltrCall <- @ltrCall + "D" };
        sum3(bump(ltrCall, "a"), (if (true) Fail.fail("!") else 0), bump(ltrCall, "c"))
    }) {
        _ -> "ok",
        effect Fail.fail(m) -> @ltrCall + m,
    };

    // 2d. First-class `Fail.fail` via HOF `listMap` + subeffect coercions
    let fPure: () -> Int / {} = () -> 11;
    let fFail: () -> Int / Fail String = () -> Fail.fail("ff");
    let fns: List (() -> Int / Fail String) = [fPure, fFail];
    let sumCoerce = match {
        let acc = cell 0;
        for f in fns { acc <- @acc + f() };
        @acc
    } {
        v -> "ok:" + intToStr(v),
        effect Fail.fail(m) -> "co:" + m,
    };
    let fcRes = match listMap(["e1", "e2"], Fail.fail) {
        xs -> "ok:" + intToStr(listLen(xs)),
        effect Fail.fail(m) -> "fc:" + m,
    };
    let widened: () -> Int / {Clock, Fail String} = fFail;
    let wRes = match widened() {
        v -> "ok:" + intToStr(v),
        effect Clock.now() -> resume(1),
        effect Fail.fail(m) -> "w:" + m,
    };

    // 2e. Nested ExHandle inside an effect arm whose value arm calls outer resume
    let nestedArm = match (Inner.check(2) + Inner.check(-1)) {
        v -> "ok:" + intToStr(v),
        effect Inner.check(x) -> match (if (x < 0) Fail.fail("neg_in_arm") else x * 10) {
            r -> resume(r),
            effect Fail.fail(m) -> "na:" + m,
        },
    };

    // 2f. Tail-recursive abortive function (500 frames across all 5 modes)
    let recRes = match countdown(500) {
        v -> "ok:" + intToStr(v),
        effect Fail.fail(m) -> m,
    };

    printLn(sc1 + sc2 + "|" + mg + "|" + lr + "|" + lrCall + "|" + sumCoerce + "|" + fcRes + "|" + wRes + "|" + nestedArm + "|" + recRes)
}
EOF

EXPECTED_T02="FT|guard_boom/g1;|mid/a;|aD!|co:ff|fc:e1|w:ff|na:neg_in_arm|done500"
run_all_5_modes "t02_edge_l2" "$TMP_DIR/t02_edge_l2.sdr" "$EXPECTED_T02"

# Deep tail-rec abortive test (50,000 frames on Native -O2 verifies tail-call-to-loop preservation)
cat > "$TMP_DIR/t02g_deep_tailrec.sdr" << 'EOF'
use std.str.intToStr
effect Fail e { def fail(err: e): Never }
def countdown(n: Int): Int / Fail String =
    if (n <= 0) Fail.fail("done50000")
    else countdown(n - 1)
def main(): Void = {
    let r = match countdown(50000) { v -> "ok:" + intToStr(v), effect Fail.fail(m) -> m };
    printLn(r)
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t02g_deep_tailrec.sdr" -o "$TMP_DIR/t02g_deep_tailrec$EXE_EXT"
out="$("$TMP_DIR/t02g_deep_tailrec$EXE_EXT")"
assert_eq "t02g_deep_tailrec_o2" "done50000" "$out"

# ============================================================================
# 3. Pure Layer 1 Fast Path: Zero `$EffRes` / `$EffSlot` Pollution in LLVM IR
# ============================================================================

cat > "$TMP_DIR/t03_pure_l1_ir.sdr" << 'EOF'
use std.str.intToStr
effect Clock { def nowMs(): Int }
effect State s { def get(): s, def put(v: s): Void }
def runPureL1(): Int = {
    let st = cell 0;
    match (match { State.put(Clock.nowMs() + 5); State.get() } {
        effect Clock.nowMs() -> resume(37),
    }) {
        effect State.get() -> resume(@st),
        effect State.put(v) -> { st <- v; resume(()) },
    }
}
def main(): Void = printLn(intToStr(runPureL1()))
EOF

"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/t03_pure_l1_ir.sdr" -o "$TMP_DIR/t03_pure_l1.ll"
if grep -Eq 'EffRes|EffSlot|\$eff\$' "$TMP_DIR/t03_pure_l1.ll"; then
    echo "FAIL [t03_pure_l1_zero_effres]: found EffRes/EffSlot in pure L1 LLVM IR!" >&2
    grep -En 'EffRes|EffSlot|\$eff\$' "$TMP_DIR/t03_pure_l1.ll" | head -n 10 >&2
    exit 1
fi
echo "PASS [t03_pure_l1_zero_effres]"
PASS=$((PASS + 1))

# ============================================================================
# 4. Fail-Closed Diagnostics (Never+resume, Never+,k, Layer 3, Escaping Loop Ctrl, P2 Nest)
# ============================================================================

cat > "$TMP_DIR/t04a_never_resume.sdr" << 'EOF'
effect Fail e { def fail(err: e): Never }
def main(): Int = match Fail.fail("x") {
    v -> v,
    effect Fail.fail(_) -> resume(0),
}
EOF
expect_err_cmd "t04a_never_resume" "check" "$TMP_DIR/t04a_never_resume.sdr" "error\[effect\].*Never.*resume"

cat > "$TMP_DIR/t04b_never_k.sdr" << 'EOF'
effect Fail e { def fail(err: e): Never }
def main(): Int = match Fail.fail("x") {
    v -> v,
    effect Fail.fail(_), k -> resume(k, 0),
}
EOF
expect_err_cmd "t04b_never_k" "check" "$TMP_DIR/t04b_never_k.sdr" "error\[effect\].*Never.*, k"

cat > "$TMP_DIR/t04c_l3_nontail.sdr" << 'EOF'
effect Ask { def ask(): Int }
def main(): Int = match Ask.ask() { effect Ask.ask() -> 1 + resume(2) }
EOF
expect_err_cmd "t04c_l3_nontail" "build" "$TMP_DIR/t04c_l3_nontail.sdr" "error\[unsupported\].*Layer 3"

cat > "$TMP_DIR/t04d_l3_multi_resume.sdr" << 'EOF'
effect Ask { def ask(): Int }
def main(): Int = match Ask.ask() { effect Ask.ask() -> { let _ = resume(1); resume(2) } }
EOF
expect_err_cmd "t04d_l3_multi_resume" "build" "$TMP_DIR/t04d_l3_multi_resume.sdr" "error\[unsupported\].*Layer 3"

cat > "$TMP_DIR/t04e_l3_defer_resume.sdr" << 'EOF'
effect Ask { def ask(): Int }
def main(): Int = match Ask.ask() { effect Ask.ask() -> { defer { () }; resume(1) } }
EOF
expect_err_cmd "t04e_l3_defer_resume" "build" "$TMP_DIR/t04e_l3_defer_resume.sdr" "error\[unsupported\].*Layer 3"

cat > "$TMP_DIR/t04f_l3_explicit_k.sdr" << 'EOF'
effect Yield { def yield(x: Int): Void }
def main(): Int = match { Yield.yield(1); 0 } { effect Yield.yield(_), k -> resume(k, ()) }
EOF
expect_err_cmd "t04f_l3_explicit_k" "build" "$TMP_DIR/t04f_l3_explicit_k.sdr" "error\[unsupported\].*Layer 3"

cat > "$TMP_DIR/t04g_escape_break.sdr" << 'EOF'
effect Fail { def fail(): Never }
def main(): Void = {
    let i = cell 0;
    while (@i < 3) {
        let _ = match ({ if (@i == 1) break; Fail.fail() }) {
            v -> v,
            effect Fail.fail() -> 0,
        };
        i <- @i + 1
    }
}
EOF
expect_err_cmd "t04g_escape_break" "build" "$TMP_DIR/t04g_escape_break.sdr" "error\[unsupported\].*effect handler"

cat > "$TMP_DIR/t04h_p2_nest_name.sdr" << 'EOF'
effect Fail { def fail(): Never }
data Nest a { Leaf(a), Step(Nest (List a)) }
def src(): Nest (() -> Int / {}) = Leaf(() -> 1)
def dst(n: Nest (() -> Int / Fail)): Int = match n { Leaf(f) -> match f() { v -> v, effect Fail.fail() -> 0 }, Step(_) -> 0 }
def main(): Int = dst(src())
EOF
expect_err_cmd "t04h_p2_nonreg_outer_name" "build" "$TMP_DIR/t04h_p2_nest_name.sdr" "error\[monomorphize\].*'Nest'"

# ============================================================================
# 5. Compiler Invariant 1: Order Independence (Decls, Rows, Arms)
# ============================================================================

cat > "$TMP_DIR/t05_ord_a.sdr" << 'EOF'
use std.str.intToStr
effect Clock { def now(): Int }
effect Fail e { def fail(err: e): Never }
def work(flag: Bool): Int / {Clock, Fail String} =
    if (flag) Fail.fail("err") else Clock.now() + 1
def main(): Void = {
    let r = match work(true) {
        v -> v,
        effect Clock.now() -> resume(10),
        effect Fail.fail(_) -> 42,
    };
    printLn(intToStr(r))
}
EOF

cat > "$TMP_DIR/t05_ord_b.sdr" << 'EOF'
use std.str.intToStr
effect Fail e { def fail(err: e): Never }
effect Clock { def now(): Int }
def work(flag: Bool): Int / {Fail String, Clock} =
    if (flag) Fail.fail("err") else Clock.now() + 1
def main(): Void = {
    let r = match work(true) {
        v -> v,
        effect Fail.fail(_) -> 42,
        effect Clock.now() -> resume(10),
    };
    printLn(intToStr(r))
}
EOF

"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t05_ord_a.sdr" -o "$TMP_DIR/t05_ord_a$EXE_EXT"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t05_ord_b.sdr" -o "$TMP_DIR/t05_ord_b$EXE_EXT"
out_a="$("$TMP_DIR/t05_ord_a$EXE_EXT")"
out_b="$("$TMP_DIR/t05_ord_b$EXE_EXT")"
assert_eq "t05_order_indep_out" "$out_a" "$out_b"
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/t05_ord_a.sdr" -o "$TMP_DIR/t05_ord_a.ll"
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/t05_ord_b.sdr" -o "$TMP_DIR/t05_ord_b.ll"
# Strip source filename lines before comparing IR
sed -e '/^source_filename/d' -e '/^; ModuleID/d' "$TMP_DIR/t05_ord_a.ll" > "$TMP_DIR/t05_ord_a.norm.ll"
sed -e '/^source_filename/d' -e '/^; ModuleID/d' "$TMP_DIR/t05_ord_b.ll" > "$TMP_DIR/t05_ord_b.norm.ll"
if ! diff -u "$TMP_DIR/t05_ord_a.norm.ll" "$TMP_DIR/t05_ord_b.norm.ll" >/dev/null 2>&1; then
    echo "FAIL [t05_order_indep_ir]: swapped decl/row/arm order produced different LLVM IR" >&2
    exit 1
fi
echo "PASS [t05_order_indep_ir]"
PASS=$((PASS + 1))

# ============================================================================
# 6. Compiler Invariant 2: 20-Layer Diamond DAG (Linear Convergence)
# ============================================================================

cat > "$TMP_DIR/t06_dag.sdr" << 'EOF'
use std.str.intToStr
effect Fail { def fail(n: Int): Never }
def d0(x: Int): Int / Fail = if (x < 0) Fail.fail(x) else x + 1
EOF
i=1
while [ "$i" -le 20 ]; do
    prev=$((i - 1))
    printf 'def d%d(x: Int): Int / Fail = if (x == %d) d%d(x) else d%d(x) + 0\n' "$i" "$i" "$prev" "$prev" >> "$TMP_DIR/t06_dag.sdr"
    i=$((i + 1))
done
cat >> "$TMP_DIR/t06_dag.sdr" << 'EOF'
def main(): Void = {
    let a = match d20(5) { v -> v, effect Fail.fail(n) -> n };
    let b = match d20(-7) { v -> v, effect Fail.fail(n) -> n };
    printLn(intToStr(a) + ":" + intToStr(b))
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t06_dag.sdr" -o "$TMP_DIR/t06_dag$EXE_EXT"
out="$("$TMP_DIR/t06_dag$EXE_EXT")"
assert_eq "t06_diamond_dag_20" "6:-7" "$out"

# ============================================================================
# 7. Compiler Invariants 3 & 4: Cross-Module Shadowing (Fail + Never),
#    SIDRA_JOBS=1 vs 4 & `.sdri` Cache Consistency
# ============================================================================

PROJ="$TMP_DIR/proj_l2"
mkdir -p "$PROJ/src"
cat > "$PROJ/sidra.toml" << 'EOF'
name = "proj_l2"
version = "0.1.0"
entry = "src/main.sdr"
EOF

cat > "$PROJ/src/mod_a.sdr" << 'EOF'
pub effect Fail { def fail(msg: String): Never }
pub def boomA(tr: Cell String): Int / Fail = {
    defer { tr <- @tr + "a_def;" };
    Fail.fail("from_a")
}
EOF

cat > "$PROJ/src/mod_b.sdr" << 'EOF'
pub effect Fail { def fail(code: Int): Never }
pub def boomB(tr: Cell String): Int / Fail = {
    defer { tr <- @tr + "b_def;" };
    Fail.fail(99)
}
EOF

cat > "$PROJ/src/mod_c.sdr" << 'EOF'
pub data Never { UserNever(Int) }
pub def wrapUserNever(n: Int): Never = UserNever(n)
pub def unwrapUserNever(u: Never): Int = match u { UserNever(n) -> n }
EOF

cat > "$PROJ/src/main.sdr" << 'EOF'
use std.str.intToStr
use mod_a
use mod_b
use mod_c

def main(): Void = {
    let tr = cell "";
    let ra = match {
        match {
            defer { tr <- @tr + "m_def;" };
            mod_a.boomA(tr)
        } {
            v -> v,
            effect mod_b.Fail.fail(c) -> c,
        }
    } {
        v -> "ok:" + intToStr(v),
        effect mod_a.Fail.fail(m) -> m,
    };
    let rb = match mod_b.boomB(tr) {
        v -> v,
        effect mod_b.Fail.fail(c) -> c,
    };
    let un = mod_c.unwrapUserNever(mod_c.wrapUserNever(7));
    printLn(ra + ":" + intToStr(rb) + ":" + intToStr(un) + ":" + @tr)
}
EOF

EXPECTED_PROJ="from_a:99:7:a_def;m_def;b_def;"
(cd "$PROJ" && SIDRA_JOBS=1 "$ABS_SIDRA_BIN" build --no-cache --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/proj_j1$EXE_EXT")
out="$("$TMP_DIR/proj_j1$EXE_EXT")"
assert_eq "t07_crossmod_j1_cold" "$EXPECTED_PROJ" "$out"

(cd "$PROJ" && SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/proj_j4_a$EXE_EXT")
(cd "$PROJ" && SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/proj_j4_b$EXE_EXT")
out="$("$TMP_DIR/proj_j4_b$EXE_EXT")"
assert_eq "t07_crossmod_j4_cached" "$EXPECTED_PROJ" "$out"

if command -v node >/dev/null 2>&1; then
    (cd "$PROJ" && "$ABS_SIDRA_BIN" build --target js -O2 -o "$TMP_DIR/proj_l2.mjs")
    out="$(node "$TMP_DIR/proj_l2.mjs")"
    assert_eq "t07_crossmod_js" "$EXPECTED_PROJ" "$out"
    (cd "$PROJ" && "$ABS_SIDRA_BIN" build --target wasm-gc -O2 -o "$TMP_DIR/proj_l2_wgc.wasm")
    out="$(run_wgc "$TMP_DIR/proj_l2_wgc.wasm" "$TMP_DIR/proj_l2_wgc.mjs")"
    assert_eq "t07_crossmod_wasmgc" "$EXPECTED_PROJ" "$out"
fi

# ============================================================================
# 8. Compiler Invariant 5: `verify` Rejects Layer 2 Effects
# ============================================================================

cat > "$TMP_DIR/t08_verify_l2.sdr" << 'EOF'
effect Fail e { def fail(err: e): Never }
pub verified def badAbort(x: Int): Int / Fail String
    ensures r -> r >= 0
= if (x < 0) Fail.fail("neg") else x
EOF
expect_err_cmd "t08_verify_rejects_l2" "verify" "$TMP_DIR/t08_verify_l2.sdr" "error\[effect\]"

# ============================================================================
# 9. Round 1 Review Regressions (P1-1 resume shadow, P1-2 root Never, P1-3 nested mixed)
# ============================================================================

# P1-1a: Parameter/guard/let named `resume` shadows implicit continuation consistently in infer & core
cat > "$TMP_DIR/t09_resume_shadow.sdr" << 'EOF'
use std.str.{intToStr}

effect AskFn { def ask(f: Int -> Int): Int }
effect AskInt { def ask(x: Int): Int }

def main(): Void = {
    let r1 = match (AskFn.ask((x: Int) -> x + 1) + 100) {
        v -> v,
        effect AskFn.ask(resume) -> resume(9),
    };
    let r2 = match (AskInt.ask(5) + 100) {
        v -> v,
        effect AskInt.ask(resume) if (resume > 0) -> resume * 2,
        effect AskInt.ask(x) -> resume(x + 1),
    };
    let r3 = match (AskInt.ask(5) + 100) {
        v -> v,
        effect AskInt.ask(x) -> {
            let resume = (n: Int) -> n + 1;
            resume(x)
        },
    };
    printLn(intToStr(r1) + "|" + intToStr(r2) + "|" + intToStr(r3))
}
EOF
run_all_5_modes "t09_resume_shadow" "$TMP_DIR/t09_resume_shadow.sdr" "10|10|6"

# P1-1b: Parameter `resume: Int` shadowing implicit continuation must fail `check` cleanly
cat > "$TMP_DIR/t09_resume_shadow_err.sdr" << 'EOF'
effect Ask { def ask(x: Int): Int }
def main(): Void = {
    let r = match (Ask.ask(5) + 100) {
        v -> v,
        effect Ask.ask(resume) -> resume(9),
    };
    let _ = r;
    ()
}
EOF
expect_err_cmd "t09_resume_shadow_type_err" "check" "$TMP_DIR/t09_resume_shadow_err.sdr" "error\[type\]"

# P1-2: Root-module user-defined `data Never`, single-ctor `data Never(Int)`, `type Never`, `effect Never`
cat > "$TMP_DIR/t10_root_never_adt.sdr" << 'EOF'
use std.str.{intToStr}

data Never { N(Int) }
effect A { def ask(): Never }
effect B { def ping(): Int }

def un(n: Never): Int = match n { N(x) -> x }

def main(): Void = {
    let r1 = match un(A.ask()) {
        v -> v,
        effect A.ask() -> resume(N(3)),
    };
    let r2 = match (B.ping() + un(N(3))) {
        v -> v,
        effect B.ping() -> resume(0),
    };
    printLn(intToStr(r1) + "|" + intToStr(r2))
}
EOF
run_all_5_modes "t10_root_never_adt" "$TMP_DIR/t10_root_never_adt.sdr" "3|3"

cat > "$TMP_DIR/t10_root_never_single.sdr" << 'EOF'
use std.str.{intToStr}

data Never(Int)
effect A { def ask(): Never }
def un(n: Never): Int = match n { Never(x) -> x }
def main(): Void = {
    let r = match un(A.ask()) {
        v -> v,
        effect A.ask() -> resume(Never(42)),
    };
    printLn(intToStr(r))
}
EOF
run_all_5_modes "t10_root_never_single" "$TMP_DIR/t10_root_never_single.sdr" "42"

cat > "$TMP_DIR/t10_root_never_effect.sdr" << 'EOF'
use std.str.{intToStr}

effect Never { def ask(): Int }
def main(): Void = {
    let r = match (Never.ask() + 1) {
        v -> v,
        effect Never.ask() -> resume(41),
    };
    printLn(intToStr(r))
}
EOF
run_all_5_modes "t10_root_never_effect" "$TMP_DIR/t10_root_never_effect.sdr" "42"

# P1-3: Nested handler inside effect arm with mixed if/match/guarded branches + mismatched outer return type + LIFO defer
cat > "$TMP_DIR/t11_nested_mixed.sdr" << 'EOF'
use std.str.{intToStr}

effect Outer { def ask(x: Int): Int }
effect Inner { def get(y: Int): Int }

def runIf(n: Int): Int =
    match (Outer.ask(n) + 100) {
        v -> v,
        effect Outer.ask(x) -> match (Inner.get(x) + 10) {
            z -> resume(z),
            effect Inner.get(y) -> if (y < 0) 7 else resume(y),
        },
    }

def runMatch(n: Int): Int =
    match (Outer.ask(n) + 100) {
        v -> v,
        effect Outer.ask(x) -> match (Inner.get(x) + 10) {
            z -> resume(z),
            effect Inner.get(y) -> match y {
                -1 -> 7,
                _ -> resume(y),
            },
        },
    }

def runDefer(n: Int): String = {
    let log = cell "";
    let res = match ({
        defer { log <- @log + "O;" };
        let v = Outer.ask(n);
        v + 100
    }) {
        v -> "ok:" + intToStr(v),
        effect Outer.ask(x) -> match ({
            defer { log <- @log + "I;" };
            Inner.get(x) + 10
        }) {
            z -> resume(z),
            effect Inner.get(y) -> if (y < 0) {
                log <- @log + "A;";
                "aborted"
            } else {
                resume(y)
            },
        },
    };
    res + "|" + @log
}

def main(): Void = {
    printLn(
        intToStr(runIf(1)) + "/" + intToStr(runIf(-1))
        + "||" + intToStr(runMatch(1)) + "/" + intToStr(runMatch(-1))
        + "||" + runDefer(1) + "/" + runDefer(-1)
    )
}
EOF
run_all_5_modes "t11_nested_mixed" "$TMP_DIR/t11_nested_mixed.sdr" "111/7||111/7||ok:111|I;O;/aborted|I;O;A;"

# P1-3 negative: nested handler with inner Layer 3 non-tail resume must still be rejected
cat > "$TMP_DIR/t11_nested_inner_l3.sdr" << 'EOF'
effect Outer { def ask(x: Int): Int }
effect Inner { def get(y: Int): Int }
def main(): Void = {
    let r = match (Outer.ask(1) + 100) {
        v -> v,
        effect Outer.ask(x) -> match (Inner.get(x) + 10) {
            z -> resume(z),
            effect Inner.get(y) -> if (y < 0) 7 else 1 + resume(y),
        },
    };
    let _ = r;
    ()
}
EOF
expect_err_cmd "t11_nested_inner_l3_rejected" "build" "$TMP_DIR/t11_nested_inner_l3.sdr" "error\[unsupported\]"

echo "All $PASS PR 2 Algebraic Effects tests passed!"

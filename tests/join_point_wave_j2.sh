#!/bin/sh
set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
CC="${CC:-clang}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_jp_j2.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

case "$(uname -s)" in
    Darwin)
        export MACOSX_DEPLOYMENT_TARGET=14.0
        ;;
esac

cmp_out() {
    expected_file="$1"
    actual_file="$2"
    tr -d '\r' < "$actual_file" > "$actual_file.lf"
    diff -u "$expected_file" "$actual_file.lf"
}

cat > "$TMP_DIR/j2_multishot.sdr" << 'EOF'
use std.iter.range
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.list.{listAppend}
use std.str.{intToStr, strJoin, strStartsWith}
use std.vec.{Vec, vecNew, vecPush, vecToList}

effect Choice {
    def pick(): Bool,
}

def branchResult(stopAt: Int, useErr: Bool, log: Vec String): Result Int String / Choice = {
    defer { vecPush(log, "outer") };
    let choice = Choice.pick();
    let tag = if (choice) "T" else "F";
    vecPush(log, "enter_" + tag);
    let acc = cell 0;
    let r = boundary done {
        defer { vecPush(log, "bnd_" + tag) };
        for cur in range(0, 5) {
            defer { vecPush(log, "iter_" + tag + intToStr(cur)) };
            if (cur == 1) continue;
            if (choice && cur == stopAt) {
                vecPush(log, "brk_" + tag);
                break
            };
            if (!choice && useErr && cur == 2) {
                Err("e_" + tag)?
            };
            if (!choice && !useErr && cur == 3) {
                exit done Ok(@acc + 100)
            };
            acc <- @acc + cur
        };
        Ok(@acc)
    };
    r
}

def fmtRes(r: Result Int String): String = match r {
    Ok(v) -> "Ok(" + intToStr(v) + ")",
    Err(e) -> "Err(" + e + ")",
}

def runChoiceOne(stopAt: Int, useErr: Bool, pickVal: Bool): String = {
    let log: Vec String = vecNew();
    let out = match branchResult(stopAt, useErr, log) {
        v -> fmtRes(v),
        effect Choice.pick(), k -> resumeWith(k, pickVal),
    };
    out + "|" + strJoin(vecToList(log), ",")
}

def runChoiceBoth(stopAt: Int, useErr: Bool): String =
    runChoiceOne(stopAt, useErr, true) + " ; " + runChoiceOne(stopAt, useErr, false)

// Nested defer LIFO + break/continue + guarded match with ?
def condCtrlAndGuard(limit: Int, opt: Option Int, log: Vec String): Option Int = {
    let outer = "OUT";
    let res = {
        defer { vecPush(log, outer) };
        let outer = "IN";
        let i = cell 0;
        let s = cell 0;
        for _ in range(0, limit + 1) {
            let cur = @i;
            i <- cur + 1;
            if (cur == 2) continue;
            if (cur >= limit) break;
            defer { vecPush(log, "w" + intToStr(@i)) };
            let v = match opt {
                Some(x) if (x == 99) -> opt?,
                Some(x) -> x,
                None -> -1,
            };
            s <- @s + v + @i
        };
        let _ = outer;
        Some(@s)
    };
    res
}

def inLoopAskWork(log: Vec String): Int / Choice = {
    let s = cell 0;
    for cur in range(0, 4) {
        defer { vecPush(log, "d" + intToStr(cur)) };
        let a = if (cur == 0) {
            if (Choice.pick()) -1 else 1
        } else if (cur == 1) {
            if (Choice.pick()) 500 else 1
        } else cur;
        vecPush(log, "a" + intToStr(a));
        if (a < 0) break;
        if (a > 100) continue;
        s <- @s + a
    };
    @s
}

def runInLoopOneShot(pickVal: Bool): String = {
    let log: Vec String = vecNew();
    let out = match inLoopAskWork(log) {
        v -> intToStr(v),
        effect Choice.pick(), k -> resumeWith(k, pickVal),
    };
    out + "|" + strJoin(vecToList(log), ",")
}

def addOkDefer(rl: Cell String): Result Int String = {
    defer { rl <- @rl + "A" };
    let x = Ok(5)?;
    defer { rl <- @rl + "B" };
    Ok(x + 2)
}

def main(): Void = {
    // 1. L3 one-shot break vs exit
    let m1 = runChoiceBoth(3, false);
    // 2. L3 one-shot break vs ? early Err
    let m2 = runChoiceBoth(2, true);
    // 3. Control in cond + defer hygiene + guarded match ?
    let lg: Vec String = vecNew();
    let c1 = match condCtrlAndGuard(5, Some(10), lg) { Some(v) -> intToStr(v), None -> "None" };
    // 4. Lexical Result ? with nested defer
    let rl = cell "";
    let rr = addOkDefer(rl);
    let rrs = match rr { Ok(v) -> intToStr(v), Err(_) -> "E" };
    // 5. L3 one-shot inside a loop (effect resumes into break vs continue/normal)
    let m3 = runInLoopOneShot(true) + " ; " + runInLoopOneShot(false);
    printLn(m1);
    printLn(m2);
    printLn(c1 + "|" + strJoin(vecToList(lg), ","));
    printLn(rrs + ":" + @rl);
    printLn(m3)
}
EOF

cat > "$TMP_DIR/expected.txt" << 'EOF'
Ok(2)|enter_T,iter_T0,iter_T1,iter_T2,brk_T,iter_T3,bnd_T,outer ; Ok(102)|enter_F,iter_F0,iter_F1,iter_F2,iter_F3,bnd_F,outer
Ok(0)|enter_T,iter_T0,iter_T1,brk_T,iter_T2,bnd_T,outer ; Err(e_F)|enter_F,iter_F0,iter_F1,iter_F2,bnd_F,outer
52|w1,w2,w4,w5,OUT
7:BA
0|a-1,d0 ; 7|a1,d0,a1,d1,a2,d2,a3,d3
EOF

echo "[1/5] Running Wave J2 L3 multi-shot & control-flow tests on Native (-O2 & --dev) and Eval..."
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/j2_o2" "$TMP_DIR/j2_multishot.sdr"
"$TMP_DIR/j2_o2" > "$TMP_DIR/out_o2.txt"
cmp_out "$TMP_DIR/expected.txt" "$TMP_DIR/out_o2.txt"

"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" --dev -o "$TMP_DIR/j2_dev" "$TMP_DIR/j2_multishot.sdr"
"$TMP_DIR/j2_dev" > "$TMP_DIR/out_dev.txt"
cmp_out "$TMP_DIR/expected.txt" "$TMP_DIR/out_dev.txt"

"$SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/j2_multishot.sdr" > "$TMP_DIR/out_eval.txt"
cmp_out "$TMP_DIR/expected.txt" "$TMP_DIR/out_eval.txt"
echo "PASS [j2_native_and_eval]"

echo "[2/5] Checking LLVM IR has zero legacy synthetic control cells..."
"$SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/j2.ll" "$TMP_DIR/j2_multishot.sdr"
CC="$CC" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/j2.ll"
python3 - "$TMP_DIR/j2.ll" <<'PY'
import sys
ir = open(sys.argv[1], encoding="utf-8").read()
for banned in (
    ".try_ret_", ".bnd_ret_", ".bnd_dran_",
    ".loop_brk_", ".cond_brk_", ".loop_cont_",
    ".for_brk_", ".for_cont_", ".defer_ran_",
    "$gs$loop_break", "$gs$loop_continue", "$gs$defer",
):
    assert banned not in ir, f"found legacy control marker {banned!r} in j2.ll"
assert "joinrec" in ir, "expected joinrec in j2.ll"
print("PASS [j2_ir_no_legacy_ctrl_cells]")
PY

if command -v node >/dev/null 2>&1; then
    echo "[3/5] Running Wave J2 tests on WasmGC & JS..."
    "$SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 -o "$TMP_DIR/j2.wasm" "$TMP_DIR/j2_multishot.sdr"
    (cd "$TMP_DIR" && node j2.mjs > out_wgc.txt)
    cmp_out "$TMP_DIR/expected.txt" "$TMP_DIR/out_wgc.txt"

    "$SIDRA_BIN" build --no-project --no-cache --target js -O2 -o "$TMP_DIR/j2_es.mjs" "$TMP_DIR/j2_multishot.sdr"
    (cd "$TMP_DIR" && node j2_es.mjs > out_js.txt)
    cmp_out "$TMP_DIR/expected.txt" "$TMP_DIR/out_js.txt"
    echo "PASS [j2_wasmgc_and_js]"
else
    echo "SKIP [node not found]"
fi

if command -v z3 >/dev/null 2>&1; then
    echo "[4/5] Running Wave J2 sidra verify tests (for + invariant + decreases + ?/break/continue)..."
    cat > "$TMP_DIR/j2_verify.sdr" << 'EOF'
use std.result.{Result, Ok, Err}
use std.iter.range
use std.option.{Option, Some, None}

pub verified def addRes(a: Result Int Int, b: Result Int Int): Result Int Int
    ensures r -> match (a, b, r) {
        (Ok(x), Ok(y), Ok(z)) -> z == x + y,
        (Err(e1), _, Err(e2)) -> e1 == e2,
        (Ok(_), Err(e1), Err(e2)) -> e1 == e2,
        _ -> false,
    }
= {
    let x = a?;
    let y = b?;
    Ok(x + y)
}

pub verified def loopBreakExact(n: Int): Int
    requires n >= 0
    ensures r -> r >= 0 && r <= 10
= for (i = 0)
    invariant i >= 0 && i <= 10
    decreases n - i
{
    if (i < n && i < 10) continue(i + 1) else i
}

pub verified def loopTryWithInv(xs: Result Int Int, n: Int): Result Int Int
    requires n >= 0
    ensures r -> match r { Ok(v) -> v >= 0, Err(_) -> true }
= {
    let i = for (i = 0)
        invariant i >= 0
        decreases n - i
    {
        if (i < n) {
            let _ = xs?;
            continue(i + 1)
        } else i
    };
    Ok(i)
}

def main(): Void = ()
EOF
    "$SIDRA_BIN" verify --no-project --no-cache "$TMP_DIR/j2_verify.sdr"
    echo "PASS [j2_verify_positive]"

    cat > "$TMP_DIR/j2_verify_neg.sdr" << 'EOF'
use std.result.{Result, Ok, Err}
pub verified def unannotatedTryWhile(xs: Result Int Int, n: Int): Result Int Int = {
    let i = for (i = 0) {
        if (i < n) {
            let _ = xs?;
            continue(i + 1)
        } else i
    };
    Ok(i)
}
def main(): Void = ()
EOF
    NEG_JSON="$("$SIDRA_BIN" verify --no-project --no-cache --json "$TMP_DIR/j2_verify_neg.sdr" || true)"
    python3 - "$NEG_JSON" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert not d["ok"], d
assert any(o.get("reason") == "missing_loop_invariant" for o in d["obligations"]), d
print("PASS [j2_verify_missing_loop_invariant]")
PY

    # P1-1 regression: join param shadowing an outer Cell must still havoc mutated targets
    cat > "$TMP_DIR/j2_verify_shadow.sdr" << 'EOF'
use std.iter.{Iterable, Cursor}
instance Iterable Bool Bool Void { def iterInit(b) = b }
instance Cursor Bool Void {
    def iterHasNext(b) = b
    def iterElem(_) = ()
    def iterAdvance(_) = ()
}
pub verified def f(n: Int): Int
    requires n >= 0 && n < 50
    ensures r -> r == 0
= {
    let c = cell 0;
    let d = cell 0;
    let i = cell 0;
    for _ in true
        invariant @i >= 0 && @i <= n
        decreases n - @i
    {
        if (@i >= n) break;
        i <- @i + 1;
        let c = if (@i > 5) { if (@i > 100) break; d } else { d };
        c <- 1
    };
    let _ = @c;
    @d
}
def main(): Void = ()
EOF
    SHADOW_JSON="$("$SIDRA_BIN" verify --no-project --no-cache --json "$TMP_DIR/j2_verify_shadow.sdr" || true)"
    python3 - "$SHADOW_JSON" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert not d["ok"], d
obs = d["obligations"]
ens_failed = [o for o in obs if o.get("kind") == "ensures" and o.get("status") == "failed"]
other_failed = [o for o in obs if o.get("kind") != "ensures" and o.get("status") != "proved"]
assert ens_failed and not other_failed, obs
print("PASS [j2_verify_shadow_alias]")
PY

    # P1-2 regression: unmodeled loop condition must never silently drop `decreases`
    for vcase in \
        "unmod_with_inv:invariant true" \
        "unmod_no_inv:"; do
        cname="${vcase%%:*}"
        invline="${vcase#*:}"
        cat > "$TMP_DIR/j2_verify_${cname}.sdr" << EOF
pub verified def h(f: Int -> Bool, n: Int): Int
    requires n >= 0
= {
    for (i = 0)
        $invline
        decreases n - i
    {
        if (f(0)) continue(i - 1) else i
    }
}
def main(): Void = ()
EOF
        if "$SIDRA_BIN" verify --no-project --no-cache "$TMP_DIR/j2_verify_${cname}.sdr" >/dev/null 2>&1; then
            echo "FAIL [j2_verify_${cname}]: sidra verify silently skipped decreases under unmodeled condition!" >&2
            exit 1
        fi
    done
    echo "PASS [j2_verify_dec_unmodeled_cond]"

    # P2-3 regression (aligned with CoreSidra.VCG `sampleLoopHeaderDec`):
    # `continue(...)` inside loop must enforce header-sampled `decreases`.
    cat > "$TMP_DIR/j2_verify_condcont.sdr" << 'EOF'
pub verified def g(n: Int): Int
    requires n >= 0
= {
    let i = cell 0;
    for ()
        invariant @i >= 0
        decreases n - @i
    {
        if (@i < n) continue()
    };
    @i
}
def main(): Void = ()
EOF
    if "$SIDRA_BIN" verify --no-project --no-cache "$TMP_DIR/j2_verify_condcont.sdr" >/dev/null 2>&1; then
        echo "FAIL [j2_verify_dec_condcont]: sidra verify accepted non-decreasing continue!" >&2
        exit 1
    fi
    echo "PASS [j2_verify_dec_condcont]"

    # Cross-mode parity: `sidra verify` and `--contracts=check` must agree on header-sampled `decreases`
    cat > "$TMP_DIR/j2_parity_gate.sdr" << 'EOF'
pub verified def run(): Void = {
    let i = cell 4;
    for ()
        invariant (@i >= 0 && @i <= 4)
        decreases (@i)
    {
        if (@i < 0) continue()
        else if (@i > 1) {
            i <- @i - 2;
            i <- @i + 1;
            continue()
        }
    }
}
def main(): Void = { run(); printLn("ok") }
EOF
    "$SIDRA_BIN" verify --no-project --no-cache "$TMP_DIR/j2_parity_gate.sdr" >/dev/null
    "$SIDRA_BIN" build --no-project --no-cache --dev --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/j2_parity_gate" "$TMP_DIR/j2_parity_gate.sdr"
    test "$("$TMP_DIR/j2_parity_gate")" = "ok"

    cat > "$TMP_DIR/j2_parity_negbrk.sdr" << 'EOF'
pub verified def run(): Int = {
    let i = cell 0;
    for () decreases (0 - 1) { i <- 1 };
    @i
}
def main(): Void = { let _ = run(); printLn("ok") }
EOF
    "$SIDRA_BIN" verify --no-project --no-cache "$TMP_DIR/j2_parity_negbrk.sdr" >/dev/null
    "$SIDRA_BIN" build --no-project --no-cache --dev --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/j2_parity_negbrk" "$TMP_DIR/j2_parity_negbrk.sdr"
    test "$("$TMP_DIR/j2_parity_negbrk")" = "ok"

    cat > "$TMP_DIR/j2_parity_condcont_ok.sdr" << 'EOF'
use std.str.intToStr
pub verified def run(): Int = {
    let i = cell 0;
    for () invariant (@i >= 0 && @i <= 2) decreases (2 - @i) {
        if (@i < 2) { i <- @i + 1; continue() }
    };
    @i
}
def main(): Void = printLn(intToStr(run()))
EOF
    "$SIDRA_BIN" verify --no-project --no-cache "$TMP_DIR/j2_parity_condcont_ok.sdr" >/dev/null
    "$SIDRA_BIN" build --no-project --no-cache --dev --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/j2_parity_condcont_ok" "$TMP_DIR/j2_parity_condcont_ok.sdr"
    test "$("$TMP_DIR/j2_parity_condcont_ok")" = "2"

    cat > "$TMP_DIR/j2_parity_condcont_bad.sdr" << 'EOF'
use std.str.intToStr
pub verified def run(): Int = {
    let i = cell 0;
    for () invariant (@i >= 0 && @i <= 2) decreases (0) {
        if (@i < 2) { i <- @i + 1; continue() }
    };
    @i
}
def main(): Void = printLn(intToStr(run()))
EOF
    if "$SIDRA_BIN" verify --no-project --no-cache "$TMP_DIR/j2_parity_condcont_bad.sdr" >/dev/null 2>&1; then
        echo "FAIL [j2_parity_condcont_bad]: sidra verify accepted constant decreases on cond-continue!" >&2
        exit 1
    fi
    "$SIDRA_BIN" build --no-project --no-cache --dev --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/j2_parity_condcont_bad" "$TMP_DIR/j2_parity_condcont_bad.sdr"
    if "$TMP_DIR/j2_parity_condcont_bad" >"$TMP_DIR/j2_parity_condcont_bad.out" 2>&1; then
        echo "FAIL [j2_parity_condcont_bad]: --contracts=check accepted constant decreases on cond-continue!" >&2
        exit 1
    fi
    grep -q 'decreases violated' "$TMP_DIR/j2_parity_condcont_bad.out"
    echo "PASS [j2_verify_check_decreases_parity]"
else
    echo "SKIP [z3 not found]"
fi

echo "[5/6] Checking join_lint (--contracts=check) on j2_multishot.sdr..."
"$SIDRA_BIN" build --no-project --no-cache --contracts=check -e -o "$TMP_DIR/j2_chk.ll" "$TMP_DIR/j2_multishot.sdr"
CC="$CC" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/j2_chk.ll"
echo "PASS [j2_join_lint]"

echo "[6/6] Checking floatJumps linear scaling on 800 sequential break/continue statements..."
python3 - "$TMP_DIR/j2_stress800.sdr" <<'PY'
import sys
with open(sys.argv[1], "w", encoding="utf-8") as f:
    f.write("use std.iter.range\ndef f(n: Int): Int = {\n    let s = cell 0;\n    for i in range(1, n + 1) {\n")
    for k in range(800):
        f.write(f"        if (i == {k+3}) {{ if (@s > {k}) break; s <- @s + 1 }} else {{ if (@s == {k}) continue; s <- @s + 2 }};\n")
    f.write("    };\n    @s\n}\ndef main(): Void = ()\n")
PY
python3 - "$SIDRA_BIN" "$TMP_DIR/j2_stress800.sdr" "$TMP_DIR/j2_stress800.ll" <<'PY'
import subprocess, sys, time
t0 = time.monotonic()
r = subprocess.run([sys.argv[1], "build", "--no-project", "--no-cache", "-O2", "-e", "-o", sys.argv[3], sys.argv[2]], capture_output=True, text=True)
dt = time.monotonic() - t0
assert r.returncode == 0, r.stderr
assert dt < 5.0, f"floatJumps 800-stmt regression: took {dt:.2f}s (limit 5.0s)"
print(f"PASS [j2_floatjumps_stress800]: {dt:.2f}s")
PY
echo "All Wave J2 join-point tests passed!"

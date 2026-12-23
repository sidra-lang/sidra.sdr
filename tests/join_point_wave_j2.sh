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
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.list.{listAppend}
use std.str.{intToStr, strJoin}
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
    let i = cell 0;
    let r = boundary done {
        defer { vecPush(log, "bnd_" + tag) };
        while (@i < 5) {
            let cur = @i;
            i <- cur + 1;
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

def runChoiceBoth(stopAt: Int, useErr: Bool): String = {
    let log: Vec String = vecNew();
    let outs = match branchResult(stopAt, useErr, log) {
        v -> [fmtRes(v)],
        effect Choice.pick(), multi k -> {
            let a = resumeWith(k, true);
            let b = resumeWith(k, false);
            listAppend(a, b)
        },
    };
    strJoin(outs, ",") + "|" + strJoin(vecToList(log), ",")
}

// Nested defer LIFO + break/continue in cond + guarded match with ?
def condCtrlAndGuard(limit: Int, opt: Option Int, log: Vec String): Option Int = {
    let outer = "OUT";
    let res = {
        defer { vecPush(log, outer) };
        let outer = "IN";
        let i = cell 0;
        let s = cell 0;
        while ({
            let cur = @i;
            i <- cur + 1;
            if (cur == 2) continue;
            if (cur >= limit) break;
            true
        }) {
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

def main(): Void = {
    // 1. P0 L3 multi-shot isolation: break vs exit
    let m1 = runChoiceBoth(3, false);
    // 2. P0 L3 multi-shot isolation: break vs ? early Err
    let m2 = runChoiceBoth(2, true);
    // 3. Control in cond + defer hygiene + guarded match ?
    let lg: Vec String = vecNew();
    let c1 = match condCtrlAndGuard(5, Some(10), lg) { Some(v) -> intToStr(v), None -> "None" };
    // 4. Lexical reify Result + Option with nested defer
    let rl = cell "";
    let rr = reify {
        defer { rl <- @rl + "A" };
        let x = Ok(5)?;
        defer { rl <- @rl + "B" };
        x + 2
    };
    let rrs = match rr { Ok(v) -> intToStr(v), Err(_) -> "E" };
    printLn(m1);
    printLn(m2);
    printLn(c1 + "|" + strJoin(vecToList(lg), ","));
    printLn(rrs + ":" + @rl)
}
EOF

cat > "$TMP_DIR/expected.txt" << 'EOF'
Ok(2),Ok(102)|enter_T,iter_T0,iter_T1,iter_T2,brk_T,iter_T3,bnd_T,outer,enter_F,iter_F0,iter_F1,iter_F2,iter_F3,bnd_F,outer
Ok(0),Err(e_F)|enter_T,iter_T0,iter_T1,brk_T,iter_T2,bnd_T,outer,enter_F,iter_F0,iter_F1,iter_F2,bnd_F,outer
52|w1,w2,w4,w5,OUT
7:BA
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
    echo "[4/5] Running Wave J2 sidra verify tests (while + invariant + decreases + ?/break/continue + reify)..."
    cat > "$TMP_DIR/j2_verify.sdr" << 'EOF'
use std.result.{Result, Ok, Err}
use std.option.{Option, Some, None}

pub verified def addReifiedRes(a: Result Int Int, b: Result Int Int): Result Int Int
    ensures r -> match (a, b, r) {
        (Ok(x), Ok(y), Ok(z)) -> z == x + y,
        (Err(e1), _, Err(e2)) -> e1 == e2,
        (Ok(_), Err(e1), Err(e2)) -> e1 == e2,
        _ -> false,
    }
= reify {
    let x = a?;
    let y = b?;
    x + y
}

pub verified def loopBreakExact(n: Int): Int
    requires n >= 0
    ensures r -> r >= 0 && r <= 10
= {
    let i = cell 0;
    while (@i < n)
        invariant @i >= 0 && @i <= 10
        decreases n - @i
    {
        if (@i == 10) break;
        i <- @i + 1
    };
    @i
}

pub verified def loopTryWithInv(xs: Result Int Int, n: Int): Result Int Int
    requires n >= 0
    ensures r -> match r { Ok(v) -> v >= 0, Err(_) -> true }
= {
    let i = cell 0;
    while (@i < n)
        invariant @i >= 0
        decreases n - @i
    {
        let _ = xs?;
        i <- @i + 1
    };
    Ok(@i)
}

def main(): Void = ()
EOF
    "$SIDRA_BIN" verify --no-project --no-cache "$TMP_DIR/j2_verify.sdr"
    echo "PASS [j2_verify_positive]"

    cat > "$TMP_DIR/j2_verify_neg.sdr" << 'EOF'
use std.result.{Result, Ok, Err}
pub verified def unannotatedTryWhile(xs: Result Int Int, n: Int): Result Int Int = {
    let i = cell 0;
    while (@i < n) {
        let _ = xs?;
        i <- @i + 1
    };
    Ok(@i)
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
else
    echo "SKIP [z3 not found]"
fi

echo "[5/5] Checking join_lint (--contracts=check) on j2_multishot.sdr..."
"$SIDRA_BIN" build --no-project --no-cache --contracts=check -e -o "$TMP_DIR/j2_chk.ll" "$TMP_DIR/j2_multishot.sdr"
echo "PASS [j2_join_lint]"
echo "All Wave J2 join-point tests passed!"

#!/bin/sh
# PR 4b Algebraic Effects (core preserved subset; `std.conc.sim` removed in Wave C1a):
# - `std.eff` standard effect library (`State`, `Ask`, `Fail`, `Emit`, `Yield`, `Clock`) across all 5 modes + `sidra doc`.
# - Demand-driven zero-overhead effect gating when importing `std.conc` without using effects.
# - `sidra lsp` support for `effect` declarations, `match ... effect` arms, `Resume`, hover, definition, references,
#   document symbols, dot-completion, and unhandled-effect diagnostics.
# - Compiler invariants (order independence, DAG sharing, user shadowing).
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
use std.control.map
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
        strJoin(map(taken, intToStr), ",") + ":" + strJoin(map(allY, intToStr), ",") + ":" + intToStr(folded) + ":" + foundS + "|" +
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
        for (i = 0) {
            if (i < 3000) {
                Yield.yield(i);
                continue(i + 1)
            }
        }
    }, (a, x) -> a + x);
    let found = findYield(() -> {
        for (i = 0) {
            if (i < 3000) {
                Yield.yield(i);
                continue(i + 1)
            }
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
for sym in "pub effect State" "pub effect Ask" "pub effect Fail" "pub effect Emit" "pub effect Fresh" "pub effect Yield" "pub effect Clock" "runState" "collectVec" "collectList" "withFresh" "runFresh" "freshNextStep" "takeYield"; do
    if ! printf '%s\n' "$doc_eff" | grep -q "$sym"; then
        echo "FAIL [t01_doc_std_eff]: missing '$sym' in sidra doc std.eff" >&2
        exit 1
    fi
done
echo "PASS [t01_doc_std_eff]"
PASS=$((PASS + 1))

# `Fresh` upper-bound exhaustion must panic rather than silently wrap around at Int64 max.
cat > "$TMP_DIR/t01c_fresh_exhaust_direct.sdr" << 'EOF'
use std.eff.{Fresh, withFresh}
def main(): Void = {
    let _ = withFresh(9223372036854775807, () -> Fresh.fresh());
    ()
}
EOF
cat > "$TMP_DIR/t01c_fresh_exhaust_second.sdr" << 'EOF'
use std.eff.{Fresh, runFresh}
def main(): Void = {
    let _ = runFresh(9223372036854775806, () -> {
        let _ = Fresh.fresh();
        Fresh.fresh()
    });
    ()
}
EOF
for name in t01c_fresh_exhaust_direct t01c_fresh_exhaust_second; do
    src="$TMP_DIR/${name}.sdr"
    if err_eval="$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$src" 2>&1)"; then
        echo "FAIL [${name}_eval]: expected exhaustion panic, succeeded with: $err_eval" >&2
        exit 1
    fi
    if ! printf '%s\n' "$err_eval" | grep -Fq "std.eff.Fresh: counter exhausted at Int64 max"; then
        echo "FAIL [${name}_eval]: unexpected stderr: $err_eval" >&2
        exit 1
    fi
    "$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$src" -o "$TMP_DIR/${name}_o2$EXE_EXT"
    if err_nat="$("$TMP_DIR/${name}_o2$EXE_EXT" 2>&1)"; then
        echo "FAIL [${name}_native_o2]: expected exhaustion panic, succeeded with: $err_nat" >&2
        exit 1
    fi
    if ! printf '%s\n' "$err_nat" | grep -Fq "std.eff.Fresh: counter exhausted at Int64 max"; then
        echo "FAIL [${name}_native_o2]: unexpected stderr: $err_nat" >&2
        exit 1
    fi
done
echo "PASS [t01c_fresh_exhaust_panic]"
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
use std.control.map
use std.eff.{State, Yield, runState, takeYield, modifyState}
def work(): Void / {State Int, Yield Int} = {
    let a = State.get();
    Yield.yield(a);
    modifyState(n -> n + 5);
    Yield.yield(State.get())
}
def main(): Void = {
    let (ys, st) = runState(10, () -> takeYield(2, () -> work()));
    printLn(strJoin(map(ys, intToStr), ",") + "|" + intToStr(st))
}
EOF
cat > "$TMP_DIR/t04a_ord2.sdr" << 'EOF'
use std.str.{intToStr, strJoin}
use std.control.map
use std.eff.{State, Yield, runState, takeYield, modifyState}
def work(): Void / {Yield Int, State Int} = {
    let a = State.get();
    Yield.yield(a);
    modifyState(n -> n + 5);
    Yield.yield(State.get())
}
def main(): Void = {
    let (ys, st) = runState(10, () -> takeYield(2, () -> work()));
    printLn(strJoin(map(ys, intToStr), ",") + "|" + intToStr(st))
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

echo "PASS [effects_pr4b_core]: preserved std.eff, LSP, zero-eff & invariants passed!"

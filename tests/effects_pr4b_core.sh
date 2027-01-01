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

# ============================================================================
# 1. `std.eff` Standard Library Suite Across All 5 Modes + `sidra doc`
# ============================================================================

# Migrated t01_std_eff (all 7 modes) to tests/cases/migrated/effects_pr4b_core/

# O(1)-stack 3,000-yield stress test for `foldYield` / `findYield` + abort-during-step `defer` cleanup
# Migrated t01b_yield_3000_and_abort (all 7 modes) to tests/cases/migrated/effects_pr4b_core/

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
# Eval-fail checks migrated to tests/cases/migrated/effects_pr4b_core/
for name in t01c_fresh_exhaust_direct t01c_fresh_exhaust_second; do
    src="$TMP_DIR/${name}.sdr"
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
# Migrated t02d_pure_conc_zero_eff (all 7 modes) to tests/cases/migrated/effects_pr4b_core/
for tgt in js wasm-gc; do
    ext="mjs"
    if [ "$tgt" = "wasm-gc" ]; then ext="wasm"; fi
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target "$tgt" -O2 --dump-core "$TMP_DIR/t02d_${tgt}.core" "$(dirname "$0")/cases/migrated/effects_pr4b_core/t02d_pure_conc_zero_eff_o2.sdr" -o "$TMP_DIR/t02d_${tgt}.${ext}"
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
# Migrated t04a_ord1, t04a_ord2, t04b_dag, t04c_shadow (all 7 modes each) to tests/cases/migrated/effects_pr4b_core/

echo "PASS [effects_pr4b_core]: preserved std.eff, LSP, zero-eff & invariants passed!"

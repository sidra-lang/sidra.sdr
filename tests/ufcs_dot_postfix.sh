#!/bin/sh
# Regression suite for Point-Syntax UFCS (`recv.f(a1, ..., an)`):
#   - Numeric/float/negative literal receivers (`500.ms()`, `1.5.s()`, `-500.ms()`, `(-500).ms()`, `5.0`, `1e5`)
#   - Chained UFCS (`xs.map(f).filter(p).len()`), generics, concept methods, zero-import prelude (`42.toStr()`)
#   - Strict resolution priority: module-qualified & effect ops > visible record fields & field closures > UFCS
#   - Non-callable same-named bindings (`size: Int`, `let size = 2`) never block deferred field inference
#   - Higher-order receivers (direct lambda, `if`/`else`, `match`, block/`let` returning lambda) receive expected types
#   - Multi-module opaque struct UFCS & hot/cold cache consistency for global field ambiguity queries
#   - Declaration-order independence, `SIDRA_JOBS=1` vs `4`, `sidra verify` (when Z3 available), `sidra fmt` idempotency
#   - All 4 backends (`-e`, Native, JS, WasmGC when `node` is available)
#   - LSP hover, definition, references, rename on `500.tick()`/`y.tick()`, and rename field-shadowing conflict guards
set -eu

SIDRA_BIN="${1:-${SIDRA_BIN:-./build/sidra}}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
PYTHON="${PYTHON:-python3}"

case "$SIDRA_BIN" in
    /*) SIDRA_ABS="$SIDRA_BIN" ;;
    *)  SIDRA_ABS="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")" ;;
esac
case "$SIDRA_RUNTIME" in
    /*) RT_ABS="$SIDRA_RUNTIME" ;;
    *)  RT_ABS="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")" ;;
esac
SIDRA_RUNTIME="$RT_ABS"
export SIDRA_RUNTIME

TMP_DIR=$(mktemp -d "${TMPDIR:-/tmp}/sidra_ufcs_dot.XXXXXX")
trap 'rm -rf "$TMP_DIR"' EXIT

PASS=0

run_expect_ok() {
    name="$1"
    file="$2"
    expected="$3"
    out_bin="$TMP_DIR/$name.bin"
    if ! "$SIDRA_ABS" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$out_bin" "$file" > "$TMP_DIR/$name.compile.out" 2>&1; then
        echo "FAIL [$name]: expected compile success, got:" >&2
        cat "$TMP_DIR/$name.compile.out" >&2
        exit 1
    fi
    got_native=$("$out_bin")
    if [ "$got_native" != "$expected" ]; then
        echo "FAIL [$name native]: expected '$expected', got '$got_native'" >&2
        exit 1
    fi
    got_eval=$("$SIDRA_ABS" run -e --no-project --no-cache "$file" 2>&1)
    if [ "$got_eval" != "$expected" ]; then
        echo "FAIL [$name eval]: expected '$expected', got '$got_eval'" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
}

run_expect_all_backends() {
    name="$1"
    file="$2"
    expected="$3"
    run_expect_ok "$name" "$file" "$expected"
    if command -v node >/dev/null 2>&1; then
        js_out="$TMP_DIR/$name.mjs"
        "$SIDRA_ABS" --no-project --no-cache --target js -o "$js_out" "$file" >/dev/null
        got_js=$(node "$js_out")
        if [ "$got_js" != "$expected" ]; then
            echo "FAIL [$name js]: expected '$expected', got '$got_js'" >&2
            exit 1
        fi
        wasm_out="$TMP_DIR/${name}_wgc.wasm"
        "$SIDRA_ABS" --no-project --no-cache --target wasm-gc -o "$wasm_out" "$file" >/dev/null
        got_wasm=$(node "$TMP_DIR/${name}_wgc.mjs")
        if [ "$got_wasm" != "$expected" ]; then
            echo "FAIL [$name wasm-gc]: expected '$expected', got '$got_wasm'" >&2
            exit 1
        fi
    fi
    PASS=$((PASS + 1))
}

run_expect_err() {
    name="$1"
    file="$2"
    needle="$3"
    if "$SIDRA_ABS" check --no-project --no-cache "$file" > "$TMP_DIR/$name.out" 2>&1; then
        echo "FAIL [$name]: expected error containing '$needle', got OK" >&2
        exit 1
    fi
    if ! grep -Fq "$needle" "$TMP_DIR/$name.out"; then
        echo "FAIL [$name]: expected error containing '$needle', got:" >&2
        cat "$TMP_DIR/$name.out" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
}

# Sections 1–7 (t01..t07 incl. 4-backend parity, check-fail, order independence, verify-ok proved=1) migrated to tests/cases/migrated/ufcs_dot_postfix/

# 8. Multi-module: module priority, import aliases, and opaque struct public UFCS
mkdir -p "$TMP_DIR/pkg/src"
cat > "$TMP_DIR/pkg/sidra.toml" << 'EOF'
[package]
name = "ufcs_pkg"
version = "0.1.0"
EOF
cat > "$TMP_DIR/pkg/src/units.sdr" << 'EOF'
pub opaque data Boxed { tag: Int }
pub def mkBox(n: Int): Boxed = Boxed { tag: n }
pub def tag(b: Boxed): Int = b.tag + 100
pub def ms(n: Int): Int = n * 1000
EOF
cat > "$TMP_DIR/pkg/src/main.sdr" << 'EOF'
use units
use units.{mkBox, tag, ms as toMs}
def main(): Void = {
    let b = mkBox(7);
    let a = units.ms(2) + 3.toMs() + b.tag();
    printLn(a.toStr())
}
EOF
(cd "$TMP_DIR/pkg" && "$SIDRA_ABS" build --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/pkg_bin" >/dev/null)
PKG_OUT=$("$TMP_DIR/pkg_bin")
if [ "$PKG_OUT" != "5107" ]; then
    echo "FAIL [t08_multimod_opaque]: expected '5107', got '$PKG_OUT'" >&2
    exit 1
fi
PASS=$((PASS + 1))

# 9. R1 P1-6: Global field ambiguity query hot/cold cache consistency (check & build, adding & removing field)
"$PYTHON" - "$SIDRA_ABS" "$TMP_DIR" << 'PY'
import os, subprocess, sys
from pathlib import Path

sidra, tmp = sys.argv[1], Path(sys.argv[2])
proj = tmp / "amb_cache_proj"
cache_dir = tmp / "amb_cache_dir"
(proj / "src").mkdir(parents=True, exist_ok=True)
cache_dir.mkdir(parents=True, exist_ok=True)
(proj / "sidra.toml").write_text('[package]\nname = "amb_cache_proj"\nversion = "0.1.0"\n')
(proj / "src" / "mid.sdr").write_text(
    "def size(n: Int): Int = n + 1\n"
    "pub def wrap(n: Int): Int = { let f = x -> x.size(); f(n) }\n"
)
(proj / "src" / "main.sdr").write_text(
    "use mid.wrap\n"
    "use leaf.foo\n"
    "def main(): Void = printLn(wrap(foo(7)).toStr())\n"
)
leaf_ok = "pub data Box { field: Int }\npub def foo(n: Int): Int = n\n"
leaf_amb = "pub data Box { size: Int -> Int }\npub def foo(n: Int): Int = n\n"
env = dict(os.environ, SIDRA_CACHE_DIR=str(cache_dir))

(proj / "src" / "leaf.sdr").write_text(leaf_ok)
r1 = subprocess.run([sidra, "check"], cwd=proj, env=env, capture_output=True, text=True)
assert r1.returncode == 0, f"warm check failed:\n{r1.stdout}\n{r1.stderr}"
r1b = subprocess.run([sidra, "build", "--target", "js", "-o", str(proj / "o1.mjs")], cwd=proj, env=env, capture_output=True, text=True)
assert r1b.returncode == 0, f"warm js build failed:\n{r1b.stdout}\n{r1b.stderr}"

(proj / "src" / "leaf.sdr").write_text(leaf_amb)
r2 = subprocess.run([sidra, "check"], cwd=proj, env=env, capture_output=True, text=True)
assert r2.returncode != 0 and "ambiguous dot access '.size'" in (r2.stdout + r2.stderr), f"hot check missed ambiguity:\n{r2.stdout}\n{r2.stderr}"
r2b = subprocess.run([sidra, "build", "--target", "js", "-o", str(proj / "o2.mjs")], cwd=proj, env=env, capture_output=True, text=True)
assert r2b.returncode != 0 and "ambiguous dot access '.size'" in (r2b.stdout + r2b.stderr), f"hot js build missed ambiguity:\n{r2b.stdout}\n{r2b.stderr}"

(proj / "src" / "leaf.sdr").write_text(leaf_ok)
r3 = subprocess.run([sidra, "check"], cwd=proj, env=env, capture_output=True, text=True)
assert r3.returncode == 0, f"recovery check failed:\n{r3.stdout}\n{r3.stderr}"
r3b = subprocess.run([sidra, "build", "--target", "js", "-o", str(proj / "o3.mjs")], cwd=proj, env=env, capture_output=True, text=True)
assert r3b.returncode == 0, f"recovery js build failed:\n{r3b.stdout}\n{r3b.stderr}"
PY
PASS=$((PASS + 1))

# Section 10 (t10_fmt) migrated to tests/cases/migrated/ufcs_dot_postfix/

# 11. LSP hover, definition, references, rename on `500.tick()` & `y.tick()`, and R2 P1-7 rename conflict guards
"$PYTHON" - "$SIDRA_ABS" "$TMP_DIR" << 'PY'
import json, subprocess, sys
from pathlib import Path

sidra, tmp = sys.argv[1], Path(sys.argv[2])

def run_lsp(reqs_list):
    def rpc(msg):
        b = json.dumps(msg).encode("utf-8")
        return f"Content-Length: {len(b)}\r\n\r\n".encode("utf-8") + b
    payload = b"".join(rpc(m) for m in reqs_list)
    p = subprocess.run([sidra, "lsp"], input=payload, capture_output=True)
    out = p.stdout.decode("utf-8", errors="replace")
    resps = {}
    i = 0
    while i < len(out):
        idx = out.find("\r\n\r\n", i)
        if idx < 0:
            break
        cl = 0
        for ln in out[i:idx].split("\r\n"):
            if ln.lower().startswith("content-length:"):
                cl = int(ln.split(":")[1].strip())
        body = out[idx + 4 : idx + 4 + cl]
        i = idx + 4 + cl
        try:
            obj = json.loads(body)
            if "id" in obj:
                resps[obj["id"]] = obj
        except Exception:
            pass
    return resps

def apply_edits(code, edits):
    lines = code.splitlines(keepends=True)
    offsets = [0]
    for ln in lines:
        offsets.append(offsets[-1] + len(ln))
    def to_off(pos):
        return offsets[pos["line"]] + pos["character"]
    edited = code
    for ed in sorted(edits, key=lambda e: to_off(e["range"]["start"]), reverse=True):
        s = to_off(ed["range"]["start"])
        e = to_off(ed["range"]["end"])
        edited = edited[:s] + ed["newText"] + edited[e:]
    return edited

# 11a. Hover, definition, references & valid rename of `tick` -> `scaled` across `500.tick()` & `y.tick()`, leaving `a.tick` intact
src1 = tmp / "t11_lsp_ok.sdr"
code1 = (
    "/// Tick\n"
    "def tick(x: Int): Int = x + 1\n"
    "data A { tick: Int }\n"
    "def main(): Void = {\n"
    "    let a = A { tick: 99 };\n"
    "    let y = 500.tick();\n"
    "    let z = y.tick();\n"
    "    let w = a.tick;\n"
    "    printLn((w + z).toStr())\n"
    "}\n"
)
src1.write_text(code1)
uri1 = "file://" + str(src1)
resps1 = run_lsp([
    {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": "file://" + str(tmp), "capabilities": {}}},
    {"jsonrpc": "2.0", "method": "initialized", "params": {}},
    {"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": uri1, "languageId": "sidra", "version": 1, "text": code1}}},
    {"jsonrpc": "2.0", "id": 2, "method": "textDocument/hover", "params": {"textDocument": {"uri": uri1}, "position": {"line": 5, "character": 17}}},
    {"jsonrpc": "2.0", "id": 3, "method": "textDocument/definition", "params": {"textDocument": {"uri": uri1}, "position": {"line": 6, "character": 15}}},
    {"jsonrpc": "2.0", "id": 6, "method": "textDocument/references", "params": {"textDocument": {"uri": uri1}, "position": {"line": 6, "character": 15}, "context": {"includeDeclaration": True}}},
    {"jsonrpc": "2.0", "id": 4, "method": "textDocument/rename", "params": {"textDocument": {"uri": uri1}, "position": {"line": 6, "character": 15}, "newName": "scaled"}},
    {"jsonrpc": "2.0", "id": 5, "method": "shutdown", "params": None},
    {"jsonrpc": "2.0", "method": "exit", "params": None},
])
hov = (resps1.get(2) or {}).get("result")
dfn = (resps1.get(3) or {}).get("result")
refs = (resps1.get(6) or {}).get("result") or []
assert hov and "Tick" in hov["contents"]["value"] and "tick:" in hov["contents"]["value"], f"bad hover: {hov}"
assert dfn and dfn["range"]["start"]["line"] == 1, f"bad def: {dfn}"
ref_lines = sorted(r["range"]["start"]["line"] for r in refs)
assert ref_lines == [1, 5, 6], f"expected refs on lines [1, 5, 6], got {ref_lines}"
edits1 = ((resps1.get(4) or {}).get("result") or {}).get("changes", {}).get(uri1, [])
assert len(edits1) == 3, f"expected 3 rename edits, got {edits1}"
edited1 = apply_edits(code1, edits1)
assert "def scaled(" in edited1 and "500.scaled();" in edited1 and "y.scaled();" in edited1 and "a.tick;" in edited1, f"bad rename:\n{edited1}"
ren1 = tmp / "t11_lsp_ok_renamed.sdr"
ren1.write_text(edited1)
r_orig = subprocess.run([sidra, "run", "-e", "--no-project", "--no-cache", str(src1)], capture_output=True, text=True)
r_ren = subprocess.run([sidra, "run", "-e", "--no-project", "--no-cache", str(ren1)], capture_output=True, text=True)
assert r_orig.returncode == 0 and r_ren.returncode == 0 and r_orig.stdout == r_ren.stdout == "601\n", (r_orig.stdout, r_ren.stdout, r_ren.stderr)

# 11b. R2 P1-7: Renaming UFCS function `tick` -> `scaled` when receiver type `A` already has field `scaled` MUST be rejected
src2 = tmp / "t11_lsp_conflict_fn.sdr"
code2 = (
    "data A { scaled: () -> Int }\n"
    "def tick(x: A): Int = 100\n"
    "def main(): Void = {\n"
    "    let a = A { scaled: () -> 99 };\n"
    "    let z = a.tick();\n"
    "    printLn(z.toStr())\n"
    "}\n"
)
src2.write_text(code2)
uri2 = "file://" + str(src2)
resps2 = run_lsp([
    {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": "file://" + str(tmp), "capabilities": {}}},
    {"jsonrpc": "2.0", "method": "initialized", "params": {}},
    {"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": uri2, "languageId": "sidra", "version": 1, "text": code2}}},
    {"jsonrpc": "2.0", "id": 2, "method": "textDocument/rename", "params": {"textDocument": {"uri": uri2}, "position": {"line": 4, "character": 15}, "newName": "scaled"}},
    {"jsonrpc": "2.0", "id": 3, "method": "shutdown", "params": None},
    {"jsonrpc": "2.0", "method": "exit", "params": None},
])
err2 = (resps2.get(2) or {}).get("error")
assert err2 and "shadowed by field '.scaled'" in err2.get("message", ""), f"expected field-shadowing rename conflict, got: {resps2.get(2)}"

# 11c. R2 P1-7 symmetric: Renaming record field `A.field` -> `tick` when `a.tick()` calls UFCS function `tick` MUST be rejected
src3 = tmp / "t11_lsp_conflict_field.sdr"
code3 = (
    "data A { field: Int }\n"
    "def tick(x: A): Int = x.field + 1\n"
    "def main(): Void = {\n"
    "    let a = A { field: 99 };\n"
    "    let z = a.tick();\n"
    "    printLn(z.toStr())\n"
    "}\n"
)
src3.write_text(code3)
uri3 = "file://" + str(src3)
resps3 = run_lsp([
    {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": "file://" + str(tmp), "capabilities": {}}},
    {"jsonrpc": "2.0", "method": "initialized", "params": {}},
    {"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": uri3, "languageId": "sidra", "version": 1, "text": code3}}},
    {"jsonrpc": "2.0", "id": 2, "method": "textDocument/rename", "params": {"textDocument": {"uri": uri3}, "position": {"line": 0, "character": 10}, "newName": "tick"}},
    {"jsonrpc": "2.0", "id": 3, "method": "shutdown", "params": None},
    {"jsonrpc": "2.0", "method": "exit", "params": None},
])
err3 = (resps3.get(2) or {}).get("error")
assert err3 and "shadow UFCS call '.tick(...)'" in err3.get("message", ""), f"expected UFCS-shadowing rename conflict, got: {resps3.get(2)}"

# 11d. R3 P1-3: Unannotated receiver `read(x) = x.tick()` rejects BOTH `tick -> scaled` and `B.scaled -> tick`
src4 = tmp / "t11_lsp_unann_conflict.sdr"
code4 = (
    "data A { value: Int }\n"
    "data B { scaled: Int }\n"
    "def tick(x: A): Int = x.value\n"
    "def read(x): Int = x.tick()\n"
    "def main(): Void = printLn(toStr(read(A { value: 5 })))\n"
)
src4.write_text(code4)
uri4 = "file://" + str(src4)
resps4a = run_lsp([
    {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": "file://" + str(tmp), "capabilities": {}}},
    {"jsonrpc": "2.0", "method": "initialized", "params": {}},
    {"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": uri4, "languageId": "sidra", "version": 1, "text": code4}}},
    {"jsonrpc": "2.0", "id": 2, "method": "textDocument/rename", "params": {"textDocument": {"uri": uri4}, "position": {"line": 2, "character": 5}, "newName": "scaled"}},
    {"jsonrpc": "2.0", "id": 3, "method": "shutdown", "params": None},
    {"jsonrpc": "2.0", "method": "exit", "params": None},
])
err4a = (resps4a.get(2) or {}).get("error")
assert err4a and "ambiguous dot call '.scaled(...)'" in err4a.get("message", ""), f"expected unann fn->field conflict, got: {resps4a.get(2)}"

resps4b = run_lsp([
    {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": "file://" + str(tmp), "capabilities": {}}},
    {"jsonrpc": "2.0", "method": "initialized", "params": {}},
    {"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": uri4, "languageId": "sidra", "version": 1, "text": code4}}},
    {"jsonrpc": "2.0", "id": 2, "method": "textDocument/rename", "params": {"textDocument": {"uri": uri4}, "position": {"line": 1, "character": 10}, "newName": "tick"}},
    {"jsonrpc": "2.0", "id": 3, "method": "shutdown", "params": None},
    {"jsonrpc": "2.0", "method": "exit", "params": None},
])
err4b = (resps4b.get(2) or {}).get("error")
assert err4b and "ambiguous dot call '.tick(...)'" in err4b.get("message", ""), f"expected unann field->fn conflict, got: {resps4b.get(2)}"

# 11e. R3 P1-3 positive control: Annotated receiver `read(x: A) = x.tick()` ALLOWS both `tick -> scaled` and `B.scaled -> tick`
src5 = tmp / "t11_lsp_ann_ok.sdr"
code5 = (
    "data A { value: Int }\n"
    "data B { scaled: Int }\n"
    "def tick(x: A): Int = x.value\n"
    "def read(x: A): Int = x.tick()\n"
    "def main(): Void = printLn(toStr(read(A { value: 5 })))\n"
)
src5.write_text(code5)
uri5 = "file://" + str(src5)
for idx_c, (pos, new_nm) in enumerate([({"line": 2, "character": 5}, "scaled"), ({"line": 1, "character": 10}, "tick")]):
    resps5 = run_lsp([
        {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": "file://" + str(tmp), "capabilities": {}}},
        {"jsonrpc": "2.0", "method": "initialized", "params": {}},
        {"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": uri5, "languageId": "sidra", "version": 1, "text": code5}}},
        {"jsonrpc": "2.0", "id": 2, "method": "textDocument/rename", "params": {"textDocument": {"uri": uri5}, "position": pos, "newName": new_nm}},
        {"jsonrpc": "2.0", "id": 3, "method": "shutdown", "params": None},
        {"jsonrpc": "2.0", "method": "exit", "params": None},
    ])
    edits5 = ((resps5.get(2) or {}).get("result") or {}).get("changes", {}).get(uri5, [])
    assert len(edits5) >= 1, f"expected valid rename edits for annotated receiver case {idx_c}, got {resps5.get(2)}"
    out_p = tmp / f"t11_lsp_ann_ok_{idx_c}.sdr"
    out_p.write_text(apply_edits(code5, edits5))
    rr = subprocess.run([sidra, "run", "-e", "--no-project", "--no-cache", str(out_p)], capture_output=True, text=True)
    assert rr.returncode == 0 and rr.stdout == "5\n", (idx_c, rr.stdout, rr.stderr)
PY
PASS=$((PASS + 1))

# Sections 12 & 13 (t12_*, t13_*) migrated to tests/cases/migrated/ufcs_dot_postfix/

echo "PASS [ufcs_dot_postfix]: all $PASS dot-syntax UFCS regression checks passed!"

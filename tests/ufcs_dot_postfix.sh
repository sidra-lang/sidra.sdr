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

# 1. Core UFCS: numeric/float/negative receivers, chaining, concepts, generics, priority preservation (all 4 backends)
cat > "$TMP_DIR/t01_ufcs_core.sdr" << 'EOF'
use std.math.floor
use std.show.show

data Dur { rawMs: Int }
def ms(n: Int): Dur = Dur { rawMs: n + 1 }
def s(x: Float): Dur = Dur { rawMs: floatToInt(x * 1000.0) }
def addDur(a: Dur, b: Dur): Dur = Dur { rawMs: a.rawMs + b.rawMs }
def raw(d: Dur): Int = d.rawMs
def negDur(d: Dur): Int = 0 - d.rawMs

data Rec { val: Int, cb: Int -> Int }
def val(r: Rec): Int = 9999
def cb(r: Rec, x: Int): Int = 8888
def bump(r: Rec, d: Int): Int = r.val + d

concept Scale a {
    def scaleBy(x: a, k: Int): Int
}
instance Scale Int {
    def scaleBy(x, k) = x * k
}
def (Scale a) => triple(x: a): Int = x.scaleBy(3)

def main(): Void = {
    let timeout = 250;
    let d1 = 500.ms().addDur(1.5.s()).addDur(timeout.ms());
    let n1 = -500.ms().raw();
    let n2 = (-500).ms().raw();
    let f1 = floatToInt(3.7.floor()) + floatToInt(1.5e2);
    let r = Rec { val: 10, cb: x -> x * 2 };
    let rRes = r.val + r.cb(6) + r.bump(1);
    let chain = [1, 2, 3, 4].map(x -> x * 10).filter(x -> x >= 20).len();
    let sc = 7.triple();
    let (t0, t1) = (11, 22);
    let tSum = t0 + t1;
    let z = 42.toStr() + "|" + 1.5.toStr() + "|" + [1, 2].show();
    printLn(
        d1.raw().toStr() + "|" + n1.toStr() + "|" + n2.toStr() + "|" + f1.toStr()
        + "|" + rRes.toStr() + "|" + chain.toStr() + "|" + sc.toStr() + "|" + tSum.toStr()
        + "|" + z
    )
}
EOF
run_expect_all_backends "t01_ufcs_core" "$TMP_DIR/t01_ufcs_core.sdr" "2252|-501|-499|153|33|3|21|33|42|1.5|[1, 2]"

# 2. Zero-import prelude demand-loading via UFCS (`toStr()`, `map()`, `filter()`, `len()`)
cat > "$TMP_DIR/t02_zero_import_prelude.sdr" << 'EOF'
def main(): Void = {
    let n = [1, 2, 3, 4].map(x -> x * 10).filter(x -> x >= 20).len();
    printLn(42.toStr() + "|" + 1.5.toStr() + "|" + 'Z'.toStr() + "|" + n.toStr())
}
EOF
run_expect_all_backends "t02_zero_import_prelude" "$TMP_DIR/t02_zero_import_prelude.sdr" "42|1.5|Z|3"

# 3. Bare `recv.f` without `()` remains strictly record field access (non-struct errors cleanly)
cat > "$TMP_DIR/t03_bare_not_ufcs.sdr" << 'EOF'
def ms(n: Int): Int = n * 1000
def main(): Void = {
    let _ = 500.ms;
    ()
}
EOF
run_expect_err "t03_bare_not_ufcs" "$TMP_DIR/t03_bare_not_ufcs.sdr" "Cannot access field '.ms'"

# 4. Unknown UFCS function / wrong arity / direct numeric field error (R3 P1-4) / ambiguous unresolved receiver
cat > "$TMP_DIR/t04_unknown.sdr" << 'EOF'
def main(): Void = { let _ = 500.noSuchFn(); () }
EOF
run_expect_err "t04_unknown" "$TMP_DIR/t04_unknown.sdr" "Cannot access field '.noSuchFn'"

cat > "$TMP_DIR/t04_wrong_arity.sdr" << 'EOF'
def tick(x: Int): Int = x + 1
def main(): Void = { let _ = 2.tick(3); () }
EOF
run_expect_err "t04_wrong_arity" "$TMP_DIR/t04_wrong_arity.sdr" "expected 1 argument(s), found 2"

cat > "$TMP_DIR/t04_numlit_direct_field_err.sdr" << 'EOF'
data R { cb: Int -> Int }
def main(): Void = {
    let n = 1;
    let _ = n.cb(3);
    ()
}
EOF
run_expect_err "t04_numlit_direct_field_err" "$TMP_DIR/t04_numlit_direct_field_err.sdr" "Cannot access field '.cb' on non-struct numeric type"

cat > "$TMP_DIR/t04_ambiguous_unresolved.sdr" << 'EOF'
data Dur { ms: Int -> Int }
def ms(n: Int, k: Int): Int = n + k
def f(x) = x.ms(1)
def main(): Void = ()
EOF
run_expect_err "t04_ambiguous_unresolved" "$TMP_DIR/t04_ambiguous_unresolved.sdr" "ambiguous dot access '.ms'"

# 5. Non-callable same-named bindings (param `size: Int`, unsuffixed literal `let size = 2`, shadowed outer fn)
cat > "$TMP_DIR/t05_noncallable_bindings.sdr" << 'EOF'
data Row { size: Int }
data FnRow { cb: Int -> Int }
def size(n: Int): Int = 100
def cb(n: Int): Int = 200
def readParam(row, size: Int): Int = row.size + size
def readLocalLit(row) = { let size = 2; row.size + size }
def readFieldClos(r, cb: Int): Int = r.cb(cb)
def main(): Void = {
    let size = 2;
    let readVis = row -> row.size + size;
    let a = readParam(Row { size: 5 }, 2);
    let b = readLocalLit(Row { size: 5 });
    let c = readFieldClos(FnRow { cb: x -> x + 10 }, 3);
    let d = readVis(Row { size: 5 });
    printLn(a.toStr() + "|" + b.toStr() + "|" + c.toStr() + "|" + d.toStr())
}
EOF
run_expect_all_backends "t05_noncallable_bindings" "$TMP_DIR/t05_noncallable_bindings.sdr" "7|7|13|7"

# 6. R2 P1-6: Higher-order receivers (direct lambda, if/else, block/let, match returning lambda + polymorphic applyWith)
cat > "$TMP_DIR/t06_higher_order_receivers.sdr" << 'EOF'
data Row { size: Int }
def size(n: Int): Int = n + 100
def applyRow(f: Row -> Int): Int = f(Row { size: 5 })
def applyWith(f: a -> Int, v: a): Int = f(v)
def main(): Void = {
    let d0 = applyRow(x -> x.size);
    let u0 = (x -> x.size).applyRow();
    let d1 = applyRow(if (true) (x -> x.size) else (x -> x.size));
    let u1 = (if (true) (x -> x.size) else (x -> x.size)).applyRow();
    let d2 = applyRow({ let k = 10; x -> x.size + k });
    let u2 = ({ let k = 10; x -> x.size + k }).applyRow();
    let d3 = applyRow(match true { true -> (x -> x.size + 1), false -> (y -> y.size + 2) });
    let u3 = (match true { true -> (x -> x.size + 1), false -> (y -> y.size + 2) }).applyRow();
    let d4 = applyWith(if (true) (x -> x.size + 20) else (x -> x.size), Row { size: 5 });
    let u4 = (if (true) (x -> x.size + 20) else (x -> x.size)).applyWith(Row { size: 5 });
    printLn(
        d0.toStr() + "=" + u0.toStr() + "|"
        + d1.toStr() + "=" + u1.toStr() + "|"
        + d2.toStr() + "=" + u2.toStr() + "|"
        + d3.toStr() + "=" + u3.toStr() + "|"
        + d4.toStr() + "=" + u4.toStr()
    )
}
EOF
run_expect_all_backends "t06_higher_order_receivers" "$TMP_DIR/t06_higher_order_receivers.sdr" "5=5|5=5|15=15|6=6|25=25"

# 7. Declaration-order independence + SIDRA_JOBS=1 vs 4 parity + sidra verify (when Z3 available)
cat > "$TMP_DIR/t07_order_a.sdr" << 'EOF'
def ms(n: Int): Int = n * 1000
def addMs(a: Int, b: Int): Int = a + b
pub verified def calc(n: Int): Int
    requires n >= 0 && n <= 1000
    ensures r -> r == n * 1000 + 500
= n.ms().addMs(500)
def main(): Void = {
    assert(calc(2) == 2500);
    "ORD_OK".printLn()
}
EOF
cat > "$TMP_DIR/t07_order_b.sdr" << 'EOF'
def main(): Void = {
    assert(calc(2) == 2500);
    "ORD_OK".printLn()
}
pub verified def calc(n: Int): Int
    requires n >= 0 && n <= 1000
    ensures r -> r == n * 1000 + 500
= n.ms().addMs(500)
def addMs(a: Int, b: Int): Int = a + b
def ms(n: Int): Int = n * 1000
EOF
for f in "$TMP_DIR/t07_order_a.sdr" "$TMP_DIR/t07_order_b.sdr"; do
    SIDRA_JOBS=1 "$SIDRA_ABS" check "$f" >/dev/null
    SIDRA_JOBS=4 "$SIDRA_ABS" check "$f" >/dev/null
    run_expect_ok "t07_order_$(basename "$f")" "$f" "ORD_OK"
done
if [ "${SIDRA_SKIP_VERIFY:-0}" != "1" ] && command -v z3 >/dev/null 2>&1; then
    VER_OUT="$("$SIDRA_ABS" verify --no-cache "$TMP_DIR/t07_order_a.sdr" 2>&1)"
    if ! printf '%s\n' "$VER_OUT" | grep -q "VERIFIED:"; then
        echo "FAIL [t07_verify]: expected VERIFIED, got:" >&2
        printf '%s\n' "$VER_OUT" >&2
        exit 1
    fi
fi
PASS=$((PASS + 1))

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

# 10. sidra fmt round-trip idempotency on UFCS expressions
cat > "$TMP_DIR/t10_fmt.sdr" << 'EOF'
def ms(n: Int): Int = n * 1000
def main(): Void = {
    let a = 500.ms() + 1.5.toStr().len();
    let b = [1, 2, 3].map(x -> x + 1).filter(x -> x > 1).len();
    printLn((a + b).toStr())
}
EOF
cp "$TMP_DIR/t10_fmt.sdr" "$TMP_DIR/t10_fmt1.sdr"
"$SIDRA_ABS" fmt "$TMP_DIR/t10_fmt1.sdr" >/dev/null
cp "$TMP_DIR/t10_fmt1.sdr" "$TMP_DIR/t10_fmt2.sdr"
"$SIDRA_ABS" fmt "$TMP_DIR/t10_fmt2.sdr" >/dev/null
if ! diff -u "$TMP_DIR/t10_fmt1.sdr" "$TMP_DIR/t10_fmt2.sdr" >/dev/null; then
    echo "FAIL [t10_fmt_idempotent]: fmt not idempotent" >&2
    diff -u "$TMP_DIR/t10_fmt1.sdr" "$TMP_DIR/t10_fmt2.sdr" >&2
    exit 1
fi
run_expect_ok "t10_fmt_run" "$TMP_DIR/t10_fmt1.sdr" "500006"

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

# 12. R3 P1-1: Forward unannotated constant declaration order (literal, call expr, transitive chain, and callable ambiguity)
cat > "$TMP_DIR/t12_fwd_const_lit.sdr" << 'EOF'
data R { cb: Int -> Int }
def read(row): Int = row.cb(3)
def cb = 1
def main(): Void = printLn(toStr(read(R { cb: x -> x + 2 })))
EOF
run_expect_all_backends "t12_fwd_const_lit" "$TMP_DIR/t12_fwd_const_lit.sdr" "5"

cat > "$TMP_DIR/t12_fwd_const_call.sdr" << 'EOF'
data R { cb: Int -> Int }
def read(row): Int = row.cb(3)
def cb = makeVal()
def makeVal(): Int = 1
def main(): Void = printLn(toStr(read(R { cb: x -> x + 2 })))
EOF
run_expect_all_backends "t12_fwd_const_call" "$TMP_DIR/t12_fwd_const_call.sdr" "5"

cat > "$TMP_DIR/t12_fwd_const_chain.sdr" << 'EOF'
data R { cb: Int -> Int }
def read(row): Int = row.cb(3)
def cb = helper
def helper = 1
def main(): Void = printLn(toStr(read(R { cb: x -> x + 2 })))
EOF
run_expect_all_backends "t12_fwd_const_chain" "$TMP_DIR/t12_fwd_const_chain.sdr" "5"

cat > "$TMP_DIR/t12_fwd_callable_ambig.sdr" << 'EOF'
data R { cb: Int -> Int }
def read(row): Int = row.cb(3)
def cb = makeFn()
def makeFn(): (Int, Int) -> Int = (x, y) -> x + y
def main(): Void = printLn(toStr(read(R { cb: x -> x + 2 })))
EOF
run_expect_err "t12_fwd_callable_ambig" "$TMP_DIR/t12_fwd_callable_ambig.sdr" "ambiguous dot access '.cb'"

cat > "$TMP_DIR/t12_fwd_fn_ambig.sdr" << 'EOF'
data R { cb: Int -> Int }
def read(row): Int = row.cb(3)
def cb(x, y) = x + y
def main(): Void = printLn(toStr(read(R { cb: x -> x + 2 })))
EOF
run_expect_err "t12_fwd_fn_ambig" "$TMP_DIR/t12_fwd_fn_ambig.sdr" "ambiguous dot access '.cb'"

# 13. R3 P1-2: Higher-order call & chained dot call receivers + Priority 2 record-returning call preservation
cat > "$TMP_DIR/t13_ho_call_receivers.sdr" << 'EOF'
data R { cb: Int -> Int }
def cb(x: Int, y: Int): Int = x + y
def ident(f: a -> Int): a -> Int = f
def idPoly(x: a): a = x
def apply(f: R -> Int): Int = f(R { cb: n -> n * 2 })
def applyWith(f: a -> Int, v: a): Int = f(v)
def makeRecord(k: Int): R = R { cb: n -> n * k }
def main(): Void = {
    let r0 = apply(ident(x -> x.cb(3)));
    let r1 = ident(x -> x.cb(3)).apply();
    let r2 = (x -> x.cb(3)).ident().apply();
    let r3 = idPoly(x -> x.cb(3)).apply();
    let r4 = (x -> x.cb(3)).idPoly().apply();
    let r5 = ident(x -> x.cb(3)).applyWith(R { cb: n -> n * 2 });
    let r6 = makeRecord(2).cb(3);
    let r7 = idPoly(makeRecord(2)).cb(3);
    printLn(
        r0.toStr() + "|" + r1.toStr() + "|" + r2.toStr() + "|" + r3.toStr()
        + "|" + r4.toStr() + "|" + r5.toStr() + "|" + r6.toStr() + "|" + r7.toStr()
    )
}
EOF
run_expect_all_backends "t13_ho_call_receivers" "$TMP_DIR/t13_ho_call_receivers.sdr" "6|6|6|6|6|6|6|6"

echo "PASS [ufcs_dot_postfix]: all $PASS dot-syntax UFCS regression checks passed!"

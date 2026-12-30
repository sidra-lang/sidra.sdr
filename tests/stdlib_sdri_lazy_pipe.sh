#!/bin/sh
# End-to-end regression suite for pre-baked builtin stdlib `.sdri`, lazy body hydration,
# and `std.pipe` extraction (`(|>)` decoupled from `std.control`).
set -eu

CC="${CC:-clang}"
SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
case "$SIDRA_BIN" in
    /*) ;;
    *) SIDRA_BIN="$(pwd)/$SIDRA_BIN" ;;
esac
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
case "$SIDRA_RUNTIME" in
    /*) ;;
    *) SIDRA_RUNTIME="$(pwd)/$SIDRA_RUNTIME" ;;
esac
PYTHON="${PYTHON:-python3}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_stdlib_sdri_lazy_pipe.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

# 1. `std.pipe` isolation: using `|>` must load ONLY `std.pipe` (NOT `std.control`, `std.map`, `std.bytes`),
#    contrasted with explicit `use std.control` which DOES load `std.control` + `std.map` + `std.bytes`.
cat > "$TMP_DIR/pipe_only.sdr" << 'EOF'
def inc(x: Int): Int = x + 41
def main(): Void = printLn(if ((1 |> inc) == 42) "pipe_ok_42" else "bad")
EOF

"$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/pipe_only.sdr" >/dev/null
PREBAKED_PIPE="$(SIDRA_TRACE_PREBAKED_MODS=1 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/pipe_only.sdr" 2>&1)"
case "$PREBAKED_PIPE" in
    *"[loader-prebaked] mod=std.pipe"*) ;;
    *) echo "FAIL [pipe_only_manifest]: expected std.pipe prebaked load, got: $PREBAKED_PIPE" >&2; exit 1 ;;
esac
case "$PREBAKED_PIPE" in
    *"mod=std.control"*|*"mod=std.map"*|*"mod=std.bytes"*)
        echo "FAIL [pipe_only_isolation]: pipe-only program unexpectedly loaded heavy stdlib: $PREBAKED_PIPE" >&2
        exit 1 ;;
esac
cat > "$TMP_DIR/control_contrast.sdr" << 'EOF'
use std.control.{(|>)}
def main(): Void = printLn(if ((1 |> (x -> x + 41)) == 42) "ctrl_ok" else "bad")
EOF
PREBAKED_CTRL="$(SIDRA_TRACE_PREBAKED_MODS=1 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/control_contrast.sdr" 2>&1)"
case "$PREBAKED_CTRL" in
    *"[loader-prebaked] mod=std.control"*) ;;
    *) echo "FAIL [control_contrast_manifest]: expected std.control in contrast run, got: $PREBAKED_CTRL" >&2; exit 1 ;;
esac
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pipe_only.sdr" -o "$TMP_DIR/pipe_only"
OUT_PIPE="$("$TMP_DIR/pipe_only")"
if [ "$OUT_PIPE" != "pipe_ok_42" ]; then
    echo "FAIL [pipe_only_run]: expected pipe_ok_42, got '$OUT_PIPE'" >&2
    exit 1
fi

# 2. Backward compatibility: `use std.control.{(|>)}` & `use std.codec.{(|>)}` + `Foldable` default methods + fusion
cat > "$TMP_DIR/compat_fold_fusion.sdr" << 'EOF'
use std.control.{(|>), Foldable, Mappable, Filterable, foldl, forEach, any, all, map, filter}
use std.codec.{Value, VInt}

data Box a { Box(a) }
instance Foldable Box {
    def foldl(fa, init, step) = match fa { Box(x) -> step(init, x) }
}

def main(): Void = {
    let b = Box(10);
    let acc = cell 0;
    forEach(b, x -> acc <- @acc + x);
    let ok = all(b, x -> x > 5) && any(b, x -> x == 10);
    let fused = [1, 2, 3, 4] |> (xs -> map(xs, x -> x * 2)) |> (xs -> filter(xs, x -> x > 4)) |> (xs -> foldl(xs, 0, (a, x) -> a + x));
    let tag = match VInt(@acc + fused) { VInt(n) -> n, _ -> 0 };
    printLn(if (ok && tag == 24) "compat_ok_24" else "bad")
}
EOF

"$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/compat_fold_fusion.sdr" >/dev/null
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/compat_fold_fusion.sdr" -o "$TMP_DIR/compat_fold_fusion"
OUT_COMPAT="$("$TMP_DIR/compat_fold_fusion")"
if [ "$OUT_COMPAT" != "compat_ok_24" ]; then
    echo "FAIL [compat_fold_fusion]: expected compat_ok_24, got '$OUT_COMPAT'" >&2
    exit 1
fi
# JS & WasmGC targets parity (execute JS via node when available)
"$SIDRA_BIN" build --no-project --no-cache --target js "$TMP_DIR/compat_fold_fusion.sdr" -o "$TMP_DIR/compat_fold_fusion.mjs"
if command -v node >/dev/null 2>&1; then
    OUT_JS="$(node "$TMP_DIR/compat_fold_fusion.mjs")"
    if [ "$OUT_JS" != "compat_ok_24" ]; then
        echo "FAIL [compat_fold_fusion_js]: expected compat_ok_24, got '$OUT_JS'" >&2
        exit 1
    fi
fi
"$SIDRA_BIN" build --no-project --no-cache --target wasm-gc "$TMP_DIR/compat_fold_fusion.sdr" -o "$TMP_DIR/compat_fold_fusion.wasm"

# 2b. Explicit pipe imports from std.pipe / std.control / std.codec all fuse & eliminate (|>)
for src_mod in std.pipe std.control std.codec; do
    cat > "$TMP_DIR/pipe_fuse_${src_mod}.sdr" << EOF
use ${src_mod}.{(|>)}
pub def runPipe(xs: List Int): Int =
    xs |> (s -> map(s, x -> x * 2)) |> (s -> foldl(s, 0, (a, x) -> a + x))
def main(): Void = printLn(if (runPipe([1, 2, 3]) == 12) "fuse_ok" else "bad")
EOF
    "$SIDRA_BIN" -O2 --no-project --no-cache -e "$TMP_DIR/pipe_fuse_${src_mod}.sdr" -o "$TMP_DIR/pipe_fuse_${src_mod}.ll"
    "$SIDRA_BIN" -O2 --no-project --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pipe_fuse_${src_mod}.sdr" -o "$TMP_DIR/pipe_fuse_${src_mod}"
    if [ "$("$TMP_DIR/pipe_fuse_${src_mod}")" != "fuse_ok" ]; then
        echo "FAIL [pipe_fuse_${src_mod}]: unexpected runtime output" >&2
        exit 1
    fi
    if grep -q "bar_gt" "$TMP_DIR/pipe_fuse_${src_mod}.ll"; then
        echo "FAIL [pipe_fuse_${src_mod}_ir]: expected |> call eliminated in LLVM IR" >&2
        exit 1
    fi
done

# 3. `sidra doc std.pipe` & `sidra doc std.control`
DOC_PIPE="$("$SIDRA_BIN" doc std.pipe)"
case "$DOC_PIPE" in
    *"(|>)"*) ;;
    *) echo "FAIL [doc_std_pipe]: missing (|>) in sidra doc std.pipe: $DOC_PIPE" >&2; exit 1 ;;
esac

# 4. Prebaked `std.generic` deriving + explicit `instance !Send` + order independence & JOBS=1 vs 4
cat > "$TMP_DIR/derive_a.sdr" << 'EOF'
data Pair { Pair { x: Int, s: String } } : Eq, Ord
data LocalOnly { LocalOnly(Int) }
instance !Send LocalOnly {}

def makePair(n: Int): Pair = Pair { x: n, s: "ok" }
def main(): Void = {
    let p1 = makePair(7);
    let p2 = Pair { x: 7, s: "ok" };
    let _ = LocalOnly(1);
    printLn(if (p1 == p2 && p1 <= p2) "derive_ok" else "bad")
}
EOF

cat > "$TMP_DIR/derive_b.sdr" << 'EOF'
def main(): Void = {
    let p1 = makePair(7);
    let p2 = Pair { x: 7, s: "ok" };
    let _ = LocalOnly(1);
    printLn(if (p1 == p2 && p1 <= p2) "derive_ok" else "bad")
}
def makePair(n: Int): Pair = Pair { x: n, s: "ok" }
instance !Send LocalOnly {}
data LocalOnly { LocalOnly(Int) }
data Pair { Pair { x: Int, s: String } } : Eq, Ord
EOF

TRACE_DERIVE="$(SIDRA_TRACE_LOADER_REWRITE_COUNT=1 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/derive_a.sdr" 2>&1)"
case "$TRACE_DERIVE" in
    *"mod=std.generic"*)
        echo "FAIL [prebaked_std_generic]: check unexpectedly parsed std.generic from source: $TRACE_DERIVE" >&2
        exit 1 ;;
esac
SIDRA_JOBS=1 "$SIDRA_BIN" build --no-project --no-cache -e "$TMP_DIR/derive_a.sdr" -o "$TMP_DIR/derive_j1.ll"
SIDRA_JOBS=4 "$SIDRA_BIN" build --no-project --no-cache -e "$TMP_DIR/derive_a.sdr" -o "$TMP_DIR/derive_j4.ll"
diff -u "$TMP_DIR/derive_j1.ll" "$TMP_DIR/derive_j4.ll"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/derive_b.sdr" -o "$TMP_DIR/derive_b"
OUT_DERIVE="$("$TMP_DIR/derive_b")"
if [ "$OUT_DERIVE" != "derive_ok" ]; then
    echo "FAIL [derive_order_indep]: expected derive_ok, got '$OUT_DERIVE'" >&2
    exit 1
fi

# 5. Contract read-only stdlib trust (`std.vec.vecAt` / `std.map.mapContains`) under prebaked & `.sdri` cache
mkdir -p "$TMP_DIR/proj/src"
cat > "$TMP_DIR/proj/sidra.toml" << 'EOF'
name = "ro_purity_proj"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TMP_DIR/proj/src/helper.sdr" << 'EOF'
use std.vec.{Vec, vecLen, vecAt}
use std.map.{Map, mapContains}

pub verified def checkVec(v: Vec Int): Bool
    requires vecLen(v) > 0
    ensures _ -> vecAt(v, 0) == vecAt(v, 0)
= true

pub verified def checkMap(m: Map Int Int, k: Int): Bool
    ensures _ -> mapContains(m, k) == mapContains(m, k)
= true
EOF
cat > "$TMP_DIR/proj/src/main.sdr" << 'EOF'
use helper.{checkVec, checkMap}
use std.vec.{vecNew, vecPush}
use std.map.mapNew

def main(): Void = {
    let v = vecNew();
    vecPush(v, 1);
    let m: std.map.Map Int Int = mapNew();
    let _ = checkVec(v);
    let _ = checkMap(m, 1);
    printLn("ro_purity_ok")
}
EOF
(cd "$TMP_DIR/proj" && SIDRA_CACHE_DIR="$TMP_DIR/ro_cache" "$SIDRA_BIN" check --no-cache >/dev/null)
# Warm `.sdri` cache, edit only `src/main.sdr`, and verify `sdri_hit` + contract purity still passes.
(cd "$TMP_DIR/proj" && SIDRA_CACHE_DIR="$TMP_DIR/ro_cache" "$SIDRA_BIN" check >/dev/null)
printf '\n// touch main\n' >> "$TMP_DIR/proj/src/main.sdr"
CACHE_OUT="$(cd "$TMP_DIR/proj" && SIDRA_CACHE_DIR="$TMP_DIR/ro_cache" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" check 2>&1)"
case "$CACHE_OUT" in
    *"check=sdri_hit"*) ;;
    *) echo "FAIL [sdri_cache_ro_purity]: expected check=sdri_hit, got: $CACHE_OUT" >&2; exit 1 ;;
esac

# 6. User-defined `(|>)` shadowing must NOT be silently broken by `std.pipe` auto-import
cat > "$TMP_DIR/shadow_pipe.sdr" << 'EOF'
def (|>)(a: Int, b: Int): Int = a * 10 + b
def main(): Void = printLn(if ((4 |> 2) == 42) "shadow_ok_42" else "bad")
EOF
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/shadow_pipe.sdr" -o "$TMP_DIR/shadow_pipe"
OUT_SHADOW="$("$TMP_DIR/shadow_pipe")"
if [ "$OUT_SHADOW" != "shadow_ok_42" ]; then
    echo "FAIL [shadow_pipe]: expected shadow_ok_42, got '$OUT_SHADOW'" >&2
    exit 1
fi

# 7. Hydrating derived `Eq` instance from prebaked builtin stdlib (`sys.proc.Stdio`)
cat > "$TMP_DIR/stdlib_derived_eq.sdr" << 'EOF'
use sys.proc.{Stdio, Inherit, Piped}
def main(): Void = printLn(if (Inherit == Inherit && Inherit != Piped) "stdlib_derived_ok" else "bad")
EOF
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/stdlib_derived_eq.sdr" -o "$TMP_DIR/stdlib_derived_eq"
OUT_SD="$("$TMP_DIR/stdlib_derived_eq")"
if [ "$OUT_SD" != "stdlib_derived_ok" ]; then
    echo "FAIL [stdlib_derived_eq]: expected stdlib_derived_ok, got '$OUT_SD'" >&2
    exit 1
fi

# 8. Hydrating operator-dispatched SIMD/Mask instances (`BitNot ~` on `std.simd.Mask`)
cat > "$TMP_DIR/stdlib_simd_ops.sdr" << 'EOF'
use std.simd.{simdLoadStr, matchByteSet32, byteSetEmpty, byteSetAdd, maskRaw, reduceBitOr}
def main(): Void = {
    let s = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    let v = simdLoadStr(s, 0);
    let bs = byteSetAdd(byteSetEmpty(), 97);
    let m = matchByteSet32(bs, v);
    let inv = ~m;
    let r = reduceBitOr(maskRaw(inv));
    printLn(if (r == 0) "simd_ops_ok" else "bad")
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/stdlib_simd_ops.sdr" -o "$TMP_DIR/stdlib_simd_ops"
OUT_SIMD="$("$TMP_DIR/stdlib_simd_ops")"
if [ "$OUT_SIMD" != "simd_ops_ok" ]; then
    echo "FAIL [stdlib_simd_ops]: expected simd_ops_ok, got '$OUT_SIMD'" >&2
    exit 1
fi

# 9. Cached `-O2` followed by cached `--dev` CGU build with prebaked `std.bytes`
cat > "$TMP_DIR/cached_dev_bytes.sdr" << 'EOF'
use std.bytes.{bytesFromString, bytesLen}
def main(): Void = printLn(if (bytesLen(bytesFromString("hello")) == 5) "cached_dev_ok" else "bad")
EOF
"$SIDRA_BIN" -O2 --no-project --runtime "$SIDRA_RUNTIME" "$TMP_DIR/cached_dev_bytes.sdr" -o "$TMP_DIR/cached_dev_o2"
"$SIDRA_BIN" --dev --no-project --runtime "$SIDRA_RUNTIME" "$TMP_DIR/cached_dev_bytes.sdr" -o "$TMP_DIR/cached_dev_dev"
if [ "$("$TMP_DIR/cached_dev_o2")" != "cached_dev_ok" ] || [ "$("$TMP_DIR/cached_dev_dev")" != "cached_dev_ok" ]; then
    echo "FAIL [cached_dev_bytes]: cached -O2 / --dev mismatch" >&2
    exit 1
fi

# 10. `for` loop protocol over prebaked `List` / `Range` / `String` (fundep output cursor hydration)
cat > "$TMP_DIR/for_fundep_cursor.sdr" << 'EOF'
def main(): Void = {
    let s = cell 0;
    for x in [10, 20, 12] { s <- @s + x };
    for i in range(0, 3) { s <- @s + i };
    let n = cell 0;
    for _ in "ab" { n <- @n + 1 };
    printLn(if (@s == 45 && @n == 2) "for_cursor_ok" else "bad")
}
EOF
"$SIDRA_BIN" -O2 --no-project --runtime "$SIDRA_RUNTIME" "$TMP_DIR/for_fundep_cursor.sdr" -o "$TMP_DIR/for_fundep_cursor"
if [ "$("$TMP_DIR/for_fundep_cursor")" != "for_cursor_ok" ]; then
    echo "FAIL [for_fundep_cursor]: expected for_cursor_ok" >&2
    exit 1
fi

# 11. Minimal & mixed f-string interpolation (`ExInterpStr`) across Native, JS, WasmGC, and eval (R1 P1-1)
cat > "$TMP_DIR/interp_min.sdr" << 'EOF'
def main(): Void = printLn(f"{42}")
EOF
"$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/interp_min.sdr" >/dev/null
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/interp_min.sdr" -o "$TMP_DIR/interp_min"
if [ "$("$TMP_DIR/interp_min")" != "42" ]; then
    echo "FAIL [interp_min_native]: expected 42" >&2
    exit 1
fi
if [ "$("$SIDRA_BIN" eval --no-project 'f"{42}"')" != '"42"' ]; then
    echo "FAIL [interp_min_eval]: expected \"42\"" >&2
    exit 1
fi
"$SIDRA_BIN" build --no-project --no-cache --target js "$TMP_DIR/interp_min.sdr" -o "$TMP_DIR/interp_min.mjs"
if command -v node >/dev/null 2>&1 && [ "$(node "$TMP_DIR/interp_min.mjs")" != "42" ]; then
    echo "FAIL [interp_min_js]: expected 42" >&2
    exit 1
fi
"$SIDRA_BIN" build --no-project --no-cache --target wasm-gc "$TMP_DIR/interp_min.sdr" -o "$TMP_DIR/interp_min.wasm"

cat > "$TMP_DIR/interp_mixed.sdr" << 'EOF'
def main(): Void = {
    let s = "hi";
    let pure = f"lit";
    let fast = f"{s}";
    let mixed = f"{42:04x} {3.25:.2} {42:05} {42:>5} {true} {[1, 2]:?}";
    printLn(pure + "|" + fast + "|" + mixed)
}
EOF
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/interp_mixed.sdr" -o "$TMP_DIR/interp_mixed"
OUT_IMIX="$("$TMP_DIR/interp_mixed")"
if [ "$OUT_IMIX" != "lit|hi|002a 3.25 00042    42 true [1, 2]" ]; then
    echo "FAIL [interp_mixed]: unexpected output '$OUT_IMIX'" >&2
    exit 1
fi

# 12. Concept alias / re-export / shadowed concept default method hydration (R1 P1-2)
cat > "$TMP_DIR/alias_len.sdr" << 'EOF'
use std.control.{Len as Size, isEmpty}
data Box { Box(Int) }
instance Size Box { def len(b) = match b { Box(n) -> n } }
def main(): Void = printLn(if (isEmpty(Box(0)) && !isEmpty(Box(3))) "alias_len_ok" else "bad")
EOF
"$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/alias_len.sdr" >/dev/null
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/alias_len.sdr" -o "$TMP_DIR/alias_len"
if [ "$("$TMP_DIR/alias_len")" != "alias_len_ok" ]; then
    echo "FAIL [alias_len]: expected alias_len_ok" >&2
    exit 1
fi

cat > "$TMP_DIR/alias_foldable.sdr" << 'EOF'
use std.control.{Foldable as F, forEach, any, all, findMap, contains}
data One a { One(a) }
instance F One {
    def foldl(fa, init, step) = match fa { One(x) -> step(init, x) }
}
def main(): Void = {
    let c = cell 0;
    forEach(One(7), x -> c <- @c + x);
    let ok = all(One(7), x -> x == 7) && any(One(7), x -> x > 5) && contains(One(7), 7);
    let fm = match findMap(One(7), x -> if (x == 7) Some(10) else None) { Some(v) -> v, None -> 0 };
    printLn(if (ok && @c == 7 && fm == 10) "alias_fold_ok" else "bad")
}
EOF
"$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/alias_foldable.sdr" >/dev/null
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/alias_foldable.sdr" -o "$TMP_DIR/alias_foldable"
if [ "$("$TMP_DIR/alias_foldable")" != "alias_fold_ok" ]; then
    echo "FAIL [alias_foldable]: expected alias_fold_ok" >&2
    exit 1
fi

# 13. LSP hover on first didOpen preserves `///` doc comments & `ensures` contracts for builtin stdlib
# (covers ItForm `std.bytes.bytesIndexValid`, ItAlias `std.simd.I64` & `std.buf.StringBuf`, and ItEffect `std.eff.State`).
cat > "$TMP_DIR/lsp_hover.sdr" << 'EOF'
use std.bytes.bytesIndexValid
use std.simd.I64
use std.eff.State
use std.buf.StringBuf
def foo(x: I64, b: StringBuf): I64 / State Int = x
def main(): Void = printLn(if (bytesIndexValid(1, 0)) "ok" else "bad")
EOF
"$PYTHON" - "$SIDRA_BIN" "$TMP_DIR/lsp_hover.sdr" << 'PYEOF'
import json, subprocess, sys
sidra_bin, fpath = sys.argv[1], sys.argv[2]
text = open(fpath, encoding="utf-8").read()
uri = "file://" + fpath

def frame(obj):
    body = json.dumps(obj).encode("utf-8")
    return f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body

checks = [
    (2, 5, 34, ["ensures r -> r <==>", "single-byte index bounds"], "std.bytes.bytesIndexValid"),
    (3, 1, 14, ["Signed 64-bit integer lane alias"], "std.simd.I64"),
    (4, 2, 13, ["Mutable state effect holding a single value"], "std.eff.State"),
    (5, 3, 15, ["StringBuf", "std.bytes.Bytes"], "std.buf.StringBuf"),
]
req_list = [
    frame({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"processId": None, "rootUri": None, "capabilities": {}}}),
    frame({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
    frame({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": uri, "languageId": "sidra", "version": 1, "text": text}}}),
]
for req_id, ln, ch, _, _ in checks:
    req_list.append(frame({"jsonrpc": "2.0", "id": req_id, "method": "textDocument/hover", "params": {"textDocument": {"uri": uri}, "position": {"line": ln, "character": ch}}}))
req_list.extend([
    frame({"jsonrpc": "2.0", "id": 99, "method": "shutdown", "params": None}),
    frame({"jsonrpc": "2.0", "method": "exit", "params": None}),
])
proc = subprocess.run([sidra_bin, "lsp", "--stdio"], input=b"".join(req_list), stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30)
assert proc.returncode == 0, f"lsp exit {proc.returncode}: {proc.stderr.decode('utf-8', 'replace')}"
raw = proc.stdout
by_id = {}
pos = 0
while pos < len(raw):
    hdr_end = raw.find(b"\r\n\r\n", pos)
    if hdr_end < 0:
        break
    hdr = raw[pos:hdr_end].decode("ascii", "replace")
    clen = 0
    for line in hdr.split("\r\n"):
        if line.lower().startswith("content-length:"):
            clen = int(line.split(":", 1)[1].strip())
    body = raw[hdr_end + 4 : hdr_end + 4 + clen]
    pos = hdr_end + 4 + clen
    obj = json.loads(body.decode("utf-8"))
    if "id" in obj:
        by_id[obj["id"]] = obj.get("result")
for req_id, _, _, needles, label in checks:
    hover_val = by_id.get(req_id)
    assert hover_val and isinstance(hover_val, dict), f"missing hover result for {label}: {hover_val}"
    contents = hover_val.get("contents", {})
    val = contents.get("value", "") if isinstance(contents, dict) else str(contents)
    for nd in needles:
        assert nd in val, f"missing '{nd}' in builtin LSP hover for {label}:\n{val}"
PYEOF

# 14. Serial vs parallel Pass 6 parity for self-recursive `local Ptr` functions + negative region check
cat > "$TMP_DIR/local_ptr_rec.sdr" << 'EOF'
use std.str.intToStr
extern "get" def ptr(n: Int): Ptr
def probe(p: local Ptr, n: Int): Int =
    if (n <= 0) 0 else probe(ptr(n), n - 1)
def main(): Void = printLn(intToStr(1))
EOF
SIDRA_JOBS=1 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/local_ptr_rec.sdr" >/dev/null
SIDRA_JOBS=4 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/local_ptr_rec.sdr" >/dev/null

cat > "$TMP_DIR/local_ptr_global_mismatch.sdr" << 'EOF'
extern "get" def ptr(n: Int): Ptr
def takeGlobal(p: Ptr, n: Int): Int =
    if (n <= 0) 0 else takeGlobal(p, n - 1)
def badScope(p: local Ptr): Int = takeGlobal(p, 1)
def main(): Void = ()
EOF
if SIDRA_JOBS=1 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/local_ptr_global_mismatch.sdr" >/dev/null 2>&1; then
    echo "FAIL [local_ptr_global_mismatch]: expected local Ptr passed to global param to be rejected" >&2
    exit 1
fi

# 14b. Forward global-first + local-second argument order, declaration order, and 47/48 threshold parity
cat > "$TMP_DIR/fwd_before.sdr" << 'EOF'
use std.str.intToStr
def start(p: Ptr): Int = go(p, 3)
def go(q: local Ptr, n: Int): Int = if (n == 0) 7 else go(q, n - 1)
def main(): Void = printLn(intToStr(1))
EOF
cat > "$TMP_DIR/fwd_after.sdr" << 'EOF'
use std.str.intToStr
def go(q: local Ptr, n: Int): Int = if (n == 0) 7 else go(q, n - 1)
def start(p: Ptr): Int = go(p, 3)
def main(): Void = printLn(intToStr(1))
EOF
for npad in 0 45 46; do
    pf="$TMP_DIR/fwd_before_pad${npad}.sdr"
    cp "$TMP_DIR/fwd_before.sdr" "$pf"
    i=0
    while [ "$i" -lt "$npad" ]; do
        echo "def aux${i}(x: Int): Int = x + 1" >> "$pf"
        i=$((i + 1))
    done
    SIDRA_JOBS=1 "$SIDRA_BIN" check --no-project --no-cache "$pf" >/dev/null
    SIDRA_JOBS=4 "$SIDRA_BIN" check --no-project --no-cache "$pf" >/dev/null
    SIDRA_JOBS=1 "$SIDRA_BIN" build --no-project --no-cache -O2 -e "$pf" -o "$TMP_DIR/fwd_p${npad}_j1.ll"
    SIDRA_JOBS=4 "$SIDRA_BIN" build --no-project --no-cache -O2 -e "$pf" -o "$TMP_DIR/fwd_p${npad}_j4.ll"
    diff -u "$TMP_DIR/fwd_p${npad}_j1.ll" "$TMP_DIR/fwd_p${npad}_j4.ll" >/dev/null
done
SIDRA_JOBS=1 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/fwd_after.sdr" >/dev/null
SIDRA_JOBS=4 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/fwd_after.sdr" >/dev/null

cat > "$TMP_DIR/pair_pq.sdr" << 'EOF'
use std.str.intToStr
def pair(p: Ptr, q: local Ptr): Int = read(p) + read(q)
def read(p: local Ptr): Int = 7
def main(): Void = printLn(intToStr(1))
EOF
cat > "$TMP_DIR/pair_qp.sdr" << 'EOF'
use std.str.intToStr
def pair(p: Ptr, q: local Ptr): Int = read(q) + read(p)
def read(p: local Ptr): Int = 7
def main(): Void = printLn(intToStr(1))
EOF
cat > "$TMP_DIR/pair_rec_pq.sdr" << 'EOF'
data Rec { x: Int }
def pair(r1: Rec, r2: local Rec): Int = getX(r1) + getX(r2)
def getX(r: local Rec): Int = r.x
def main(): Void = ()
EOF
cat > "$TMP_DIR/pair_rec_qp.sdr" << 'EOF'
data Rec { x: Int }
def pair(r1: Rec, r2: local Rec): Int = getX(r2) + getX(r1)
def getX(r: local Rec): Int = r.x
def main(): Void = ()
EOF
cat > "$TMP_DIR/pair_mixed_ok.sdr" << 'EOF'
def pair(p: Ptr, q: local Ptr): Int = mixed(p, p) + mixed(p, q)
def mixed(a: Ptr, b: local Ptr): Int = 7
def main(): Void = ()
EOF
for pf in pair_pq pair_qp pair_rec_pq pair_rec_qp pair_mixed_ok; do
    SIDRA_JOBS=1 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/${pf}.sdr" >/dev/null
    SIDRA_JOBS=4 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/${pf}.sdr" >/dev/null
done

cat > "$TMP_DIR/pair_global_bad_pq.sdr" << 'EOF'
use std.str.intToStr
def pair(p: Ptr, q: local Ptr): Int = takeGlobal(p) + takeGlobal(q)
def takeGlobal(p: Ptr): Int = 7
def main(): Void = printLn(intToStr(1))
EOF
cat > "$TMP_DIR/pair_global_bad_qp.sdr" << 'EOF'
use std.str.intToStr
def pair(p: Ptr, q: local Ptr): Int = takeGlobal(q) + takeGlobal(p)
def takeGlobal(p: Ptr): Int = 7
def main(): Void = printLn(intToStr(1))
EOF
cat > "$TMP_DIR/pair_mixed_bad.sdr" << 'EOF'
def pair(p: Ptr, q: local Ptr): Int = mixed(q, p)
def mixed(a: Ptr, b: local Ptr): Int = 7
def main(): Void = ()
EOF
cat > "$TMP_DIR/pair_closure_bad.sdr" << 'EOF'
use sys.ffi.{withStack, readI64Le}
def main(): Void = { let _ = withStack(8, p -> weird(p, () -> readI64Le(p, 0))); () }
def weird(p: local Ptr, f: () -> Int): Void = { let c = cell f; () }
EOF
for bf in pair_global_bad_pq pair_global_bad_qp pair_mixed_bad pair_closure_bad; do
    for J in 1 4; do
        if SIDRA_JOBS=$J "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/${bf}.sdr" >/dev/null 2>&1; then
            echo "FAIL [${bf} J=${J}]: expected local Ptr passed to global Ptr param to be rejected" >&2
            exit 1
        fi
    done
done

# 15. Clean recheck fresh-slot counter isolation (no slot collision with live unbound top-level value vars)
cat > "$TMP_DIR/recheck_slot_isolation.sdr" << 'EOF'
data Opt a { OSome(a), ONone }
concept Conv a b { def conv(x: a): b }
instance Conv Int String { def conv(x: Int): String = "s" }
instance Conv Int Bool { def conv(x: Int): Bool = true }
extern "__repl_var_tv0" def mkTv0(): Opt w_0
def tv0 = mkTv0()
extern "__repl_var_c" def fetchC(p0: Opt w_0): Cell (Opt w_0)
def c = fetchC(tv0)
extern "__repl_var_ticks" def fetchTicks(): Cell Int
def ticks: Cell Int = fetchTicks()
def evalRec() = {
    let rec = (n: Int) -> if (n == 0) { ticks <- 1; c <- OSome(OSome(conv(1))); () } else rec(n - 1);
    rec
}
def main(): Void = ()
EOF
SIDRA_JOBS=1 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/recheck_slot_isolation.sdr" >/dev/null
SIDRA_JOBS=4 "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/recheck_slot_isolation.sdr" >/dev/null

# 16. Builtin stdlib baking JOBS=1 vs JOBS=4 effect-polymorphism parity (`sys.fs`/`sys.poll`/`sys.ffi`)
# Ensures Pass 6 placeholder seeding uses per-definition `ctxDefUsesEffects(ctx, d.ident)` so
# single-threaded baking preserves effect polymorphism on `withStack`/`withBytes`/`withForeign`/`mmapWithPtr`/`withMmap`.
SIDRA_JOBS=1 "$SIDRA_BIN" --emit-builtin-stdlib-sdri "$TMP_DIR/bake_j1.sdr" >/dev/null 2>&1
SIDRA_JOBS=4 "$SIDRA_BIN" --emit-builtin-stdlib-sdri "$TMP_DIR/bake_j4.sdr" >/dev/null 2>&1
python3 - "$TMP_DIR/bake_j1.sdr" "$TMP_DIR/bake_j4.sdr" << 'PY'
import re, sys

def extract(path):
    txt = open(path, encoding="utf-8").read()
    return dict(re.findall(r'key == "([^"]+)"\) Some\("([^"]+)"\)', txt))

m1 = extract(sys.argv[1])
m4 = extract(sys.argv[2])
assert set(m1.keys()) == set(m4.keys()), f"key mismatch: {set(m1) ^ set(m4)}"
for mod in ("sys.fs", "sys.poll", "sys.ffi"):
    assert mod in m1, f"missing baked module {mod}"
    assert m1[mod] == m4[mod], f"JOBS=1 vs JOBS=4 baked .sdri mismatch for {mod}"
# Also verify no other module besides std.codec (internal mode var numbering) differs
diff_mods = sorted(k for k in m1 if m1[k] != m4[k] and k != "std.codec")
assert not diff_mods, f"unexpected JOBS=1 vs JOBS=4 baked .sdri diffs: {diff_mods}"
PY
cat > "$TMP_DIR/sys_eff_poly.sdr" << 'EOF'
use sys.ffi.{withStack, withBytes, withForeign}
use sys.fs.{mmapWithPtr, withMmap}
effect Clock { def tick(): Int }
def runClock(): Int / Clock = withStack(8, p -> Clock.tick())
def runBytes(): Int / Clock = withBytes(8, p -> Clock.tick())
def runForeign(fp: ForeignPtr): Int / Clock = withForeign(fp, p -> Clock.tick())
def runMmapPtr(m: local sys.fs.Mmap): Int / Clock = mmapWithPtr(m, (p, n) -> Clock.tick())
def runWithMmap(path: String): Result Int String / Clock = withMmap(path, m -> Clock.tick())
def main(): Void = {
    let n = match runClock() { v -> v, effect Clock.tick() -> resume(42) };
    let b = match runBytes() { v -> v, effect Clock.tick() -> resume(7) };
    printLn(if (n == 42 && b == 7) "ok" else "bad")
}
EOF
for J in 1 4; do
    SIDRA_JOBS=$J "$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/sys_eff_poly.sdr" >/dev/null
done
SIDRA_JOBS=4 "$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/sys_eff_poly.sdr" -o "$TMP_DIR/sys_eff_poly_bin"
EFF_OUT="$("$TMP_DIR/sys_eff_poly_bin")"
if [ "$EFF_OUT" != "ok" ]; then
    echo "FAIL [sys_eff_poly]: expected 'ok', got '$EFF_OUT'" >&2
    exit 1
fi

# 17. Prebaked builtin `ItExtern` preserves `sfIsBuiltinStdlib` (`extIsStdlib == true`) on WasmGC
# without relaxing user-code `extern` validation (`extIsStdlib == false`).
cat > "$TMP_DIR/wgc_builtin_exit.sdr" << 'EOF'
use sys.proc.exit
def main(): Void = {
    let c = cell false;
    if (@c) exit(0) else ()
}
EOF
WGC_EXIT_TRACE="$(SIDRA_TRACE_PREBAKED_MODS=1 "$SIDRA_BIN" build --no-project --no-cache --target wasm-gc "$TMP_DIR/wgc_builtin_exit.sdr" -o "$TMP_DIR/wgc_builtin_exit.wasm" 2>&1)"
case "$WGC_EXIT_TRACE" in
    *"[loader-prebaked] mod=sys.proc"*) ;;
    *) echo "FAIL [wgc_builtin_exit_trace]: expected prebaked sys.proc, got: $WGC_EXIT_TRACE" >&2; exit 1 ;;
esac
if ! grep -q "exit(c)" "$TMP_DIR/wgc_builtin_exit.mjs" || grep -q "env:" "$TMP_DIR/wgc_builtin_exit.mjs"; then
    echo "FAIL [wgc_builtin_exit_glue]: expected builtin sidra.exit import without env host import, got:" >&2
    cat "$TMP_DIR/wgc_builtin_exit.mjs" >&2
    exit 1
fi
if command -v node >/dev/null 2>&1; then
    node "$TMP_DIR/wgc_builtin_exit.mjs"
fi

cat > "$TMP_DIR/wgc_builtin_rc_trim.sdr" << 'EOF'
use sys.rc.trim
def main(): Void = trim()
EOF
WGC_RC_OUT="$(SIDRA_TRACE_PREBAKED_MODS=1 "$SIDRA_BIN" build --no-project --no-cache --target wasm-gc "$TMP_DIR/wgc_builtin_rc_trim.sdr" -o "$TMP_DIR/wgc_builtin_rc_trim.wasm" 2>&1 || true)"
case "$WGC_RC_OUT" in
    *"[loader-prebaked] mod=sys.rc"*"WasmGC target does not support extern 'rc_trim' (declared as 'sys.rc.c_rc_trim')"*) ;;
    *) echo "FAIL [wgc_builtin_rc_trim]: expected prebaked sys.rc + stdlib extern classification, got: $WGC_RC_OUT" >&2; exit 1 ;;
esac

cat > "$TMP_DIR/wgc_user_bad_extern_rc.sdr" << 'EOF'
extern "rc_mark_immortal" def myMark(x: Option Int): Void
def main(): Void = myMark(None)
EOF
WGC_UBAD1="$( "$SIDRA_BIN" build --no-project --no-cache --target wasm-gc "$TMP_DIR/wgc_user_bad_extern_rc.sdr" -o "$TMP_DIR/wgc_user_bad_extern_rc.wasm" 2>&1 || true )"
case "$WGC_UBAD1" in
    *"unsupported parameter type in WasmGC host extern"*) ;;
    *) echo "FAIL [wgc_user_bad_extern_rc]: expected user extern with Option Int to be rejected, got: $WGC_UBAD1" >&2; exit 1 ;;
esac

cat > "$TMP_DIR/wgc_user_bad_extern_custom.sdr" << 'EOF'
extern "my_bad_host" def myBad(x: Option Int): Void
def main(): Void = myBad(None)
EOF
WGC_UBAD2="$( "$SIDRA_BIN" build --no-project --no-cache --target wasm-gc "$TMP_DIR/wgc_user_bad_extern_custom.sdr" -o "$TMP_DIR/wgc_user_bad_extern_custom.wasm" 2>&1 || true )"
case "$WGC_UBAD2" in
    *"unsupported parameter type in WasmGC host extern"*) ;;
    *) echo "FAIL [wgc_user_bad_extern_custom]: expected custom user extern with Option Int to be rejected, got: $WGC_UBAD2" >&2; exit 1 ;;
esac

cat > "$TMP_DIR/wgc_user_exit.sdr" << 'EOF'
extern "exit" def userExit(code: Int32): Void
def main(): Void = {
    let c = cell false;
    if (@c) userExit(0) else ()
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --target wasm-gc "$TMP_DIR/wgc_user_exit.sdr" -o "$TMP_DIR/wgc_user_exit.wasm" >/dev/null
if ! grep -q 'env:' "$TMP_DIR/wgc_user_exit.mjs" || grep -q 'exit(c)' "$TMP_DIR/wgc_user_exit.mjs"; then
    echo "FAIL [wgc_user_exit]: expected user extern \"exit\" to remain an env host import, not sidra.exit" >&2
    exit 1
fi

echo "PASS [stdlib_sdri_lazy_pipe]: pipe isolation/manifest, 3x pipe fusion, Foldable/Len aliases, f-string interp, LSP builtin docs+contracts, local Ptr rec parity, recheck slot isolation, sys bake JOBS=1/4 effect parity, prebaked ItExtern extIsStdlib, JS/WasmGC, prebaked std.generic, JOBS=1/4 determinism, ro-purity .sdri cache, and user shadowing verified"

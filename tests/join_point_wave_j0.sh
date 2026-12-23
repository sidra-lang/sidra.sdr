#!/bin/sh
set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
CC="${CC:-clang}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_jp_j0.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

# Locate parsec package matching sidra.lock (or explicit PARSEC_PKG_SRC / PARSEC_SRC)
PARSEC_PKG_SRC="${PARSEC_PKG_SRC:-}"
if [ -n "$PARSEC_PKG_SRC" ] && [ -d "$PARSEC_PKG_SRC" ]; then
    :
elif [ -n "${PARSEC_SRC:-}" ] && [ -d "$PARSEC_SRC" ]; then
    PARSEC_PKG_SRC="$PARSEC_SRC"
else
    HASH12="$(python3 - sidra.lock parsec <<'PY'
import sys
path, target = sys.argv[1], sys.argv[2]
cur_name = None
for line in open(path, encoding="utf-8"):
    s = line.strip()
    if s == "[[pkg]]":
        cur_name = None
    elif s.startswith("name = "):
        cur_name = s.split('"', 2)[1]
    elif s.startswith("sha256 = ") and cur_name == target:
        print(s.split('"', 2)[1][:12])
        break
PY
)"
    if [ -n "$HASH12" ]; then
        for cand in "${SIDRA_HOME:-$HOME/.sidra}"/cache/p/parsec-*"$HASH12"/src; do
            if [ -d "$cand" ]; then
                PARSEC_PKG_SRC="$cand"
                break
            fi
        done
    fi
fi

if [ -z "$PARSEC_PKG_SRC" ]; then
    echo "FAIL [join_point_wave_j0]: could not locate parsec package source" >&2
    exit 1
fi

HOST_FLAGS=""
case "$(uname -s)" in
    Darwin)
        export MACOSX_DEPLOYMENT_TARGET=14.0
        HOST_FLAGS="-target $(uname -m)-apple-macosx14.0"
        ;;
esac

TARGET_OS="linux"
TARGET_ARCH="x86_64"
case "$(uname -s)" in
    Darwin) TARGET_OS="darwin" ;;
    MINGW*|MSYS*|CYGWIN*|Windows_NT) TARGET_OS="windows" ;;
esac
case "$(uname -m)" in
    arm64|aarch64) TARGET_ARCH="arm64" ;;
esac

echo "[1/5] Building and running join_point_driver..."
cp tests/join_point_driver.sdr "$TMP_DIR/join_point_driver.sdr"
"$SIDRA_BIN" --dev --contracts=check --no-cache --src-root src --pkg "parsec=$PARSEC_PKG_SRC" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/jp_driver" "$TMP_DIR/join_point_driver.sdr"
"$TMP_DIR/jp_driver" "$TMP_DIR" "$TARGET_ARCH" "$TARGET_OS"

echo "[2/5] Checking LLVM IR verify + phi + 0-safepoint on pure numeric joinrec..."
OPT_BIN=""
for cand in opt /opt/homebrew/opt/llvm@20/bin/opt /opt/homebrew/opt/llvm/bin/opt /usr/lib/llvm-20/bin/opt; do
    if command -v "$cand" >/dev/null 2>&1; then
        OPT_BIN="$cand"
        break
    fi
done
if [ -n "$OPT_BIN" ]; then
    "$OPT_BIN" -passes=verify -disable-output "$TMP_DIR/out_debug.ll"
    "$OPT_BIN" -passes=verify -disable-output "$TMP_DIR/out_opt.ll"
    echo "PASS [llvm_opt_verify]"
fi
python3 - "$TMP_DIR/out_opt.ll" <<'PY'
import re, sys
ir = open(sys.argv[1]).read()
m = re.search(r'define\b[^{]*@"?[^"\s]*jp_sum_rec[^"\s]*"?[^{]*\{(.*?)\n\}', ir, re.S)
assert m, f"jp_sum_rec not found in out_opt.ll; defs={re.findall(r'define\\b[^{]*', ir)}"
body = m.group(1)
assert "phi " in body, f"expected explicit phi in jp_sum_rec:\n{body}"
assert "safepoint" not in body.lower() and "poll" not in body.lower(), f"unexpected safepoint poll in pure numeric joinrec:\n{body}"
print("PASS [llvm_phi_zero_safepoint]")
PY

cmp_out() {
    expected_file="$1"
    actual_file="$2"
    tr -d '\r' < "$actual_file" > "$actual_file.lf"
    diff -u "$expected_file" "$actual_file.lf"
}

echo "[3/5] Running LLVM -O0 (with ASan/UBSan if available) and -O2..."
$CC $HOST_FLAGS -O0 -Wno-override-module -pthread -x ir "$TMP_DIR/out_debug.ll" -x none "$SIDRA_RUNTIME" -o "$TMP_DIR/jp_o0"
"$TMP_DIR/jp_o0" > "$TMP_DIR/out_o0.txt"
cmp_out "$TMP_DIR/expected.txt" "$TMP_DIR/out_o0.txt"

$CC $HOST_FLAGS -O2 -Wno-override-module -pthread -x ir "$TMP_DIR/out_opt.ll" -x none "$SIDRA_RUNTIME" -o "$TMP_DIR/jp_o2"
"$TMP_DIR/jp_o2" > "$TMP_DIR/out_o2.txt"
cmp_out "$TMP_DIR/expected.txt" "$TMP_DIR/out_o2.txt"

case "$(uname -s)" in
    MINGW*|MSYS*|CYGWIN*|Windows_NT)
        echo "SKIP [llvm_asan_ubsan on Windows: clang_rt.asan_dynamic not on PATH]"
        ;;
    *)
        if $CC $HOST_FLAGS -O1 -fsanitize=address,undefined -fno-omit-frame-pointer -Wno-override-module -pthread -x ir "$TMP_DIR/out_debug.ll" -x none "$SIDRA_RUNTIME" -o "$TMP_DIR/jp_asan" 2>/dev/null; then
            ASAN_OPTIONS=detect_leaks=0 "$TMP_DIR/jp_asan" > "$TMP_DIR/out_asan.txt"
            cmp_out "$TMP_DIR/expected.txt" "$TMP_DIR/out_asan.txt"
            echo "PASS [llvm_asan_ubsan]"
        fi
        ;;
esac

if command -v node >/dev/null 2>&1; then
    echo "[4/5] Running WasmGC backend under Node..."
    node -e "
import('node:fs').then(async fs => {
  const bytes = fs.readFileSync('$TMP_DIR/out.wasm');
  const mod = await WebAssembly.compile(bytes);
  let out = '';
  const imports = {
    sidra: {
      put_i64: (v) => { out += String(v); },
      put_char: (c) => { out += String.fromCharCode(c); },
      put_str: (s) => { out += s; },
      put_f64: (v) => { out += String(v); },
      put_f32: (v) => { out += String(v); },
    }
  };
  const inst = await WebAssembly.instantiate(mod, imports);
  const fn = inst.exports.main || inst.exports._start;
  fn();
  fs.writeFileSync('$TMP_DIR/out_wgc.txt', out);
});
"
    cmp_out "$TMP_DIR/expected.txt" "$TMP_DIR/out_wgc.txt"
    echo "PASS [wasmgc_node]"

    echo "[5/5] Running JS ES Module backend under Node..."
    node "$TMP_DIR/out.mjs" > "$TMP_DIR/out_js.txt"
    cmp_out "$TMP_DIR/expected.txt" "$TMP_DIR/out_js.txt"
    echo "PASS [js_node]"
else
    echo "SKIP [node not found]"
fi

echo "PASS [join_point_wave_j0]"

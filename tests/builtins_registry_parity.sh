#!/bin/sh
# Regression tests for declarative builtin registry (`src/builtins.sdr`) and
# legacy `eval` fallback parity (prelude ceiling checks moved to test_agent_docs.py).
set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
PYTHON="${PYTHON:-python3}"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_builtins_parity.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

# 1. `eval` fallback parity: `ptrOffset64` falls back to Native (no auto-print),
#    while `ptrOffset` is interpreted (auto-prints 42), matching pre-PR-B3 baseline.
OUT_O64="$("$SIDRA_BIN" eval -Wno-deprecated --no-project --no-cache \
    'let p = ptrAllocBytes(2); let q = ptrOffset64(p, 1); ptrSetByte(q, 0, 42); ptrByteAt(p, 1)')"
if [ -n "$OUT_O64" ]; then
    echo "FAIL [builtins_eval_ptrOffset64]: expected empty stdout, got '$OUT_O64'" >&2
    exit 1
fi
OUT_O="$("$SIDRA_BIN" eval -Wno-deprecated --no-project --no-cache \
    'let p = ptrAllocBytes(2); let q = ptrOffset(p, 1); ptrSetByte(q, 0, 42); ptrByteAt(p, 1)')"
if [ "$OUT_O" != "42" ]; then
    echo "FAIL [builtins_eval_ptrOffset]: expected '42', got '$OUT_O'" >&2
    exit 1
fi
OUT_O64_NAT="$("$SIDRA_BIN" eval -Wno-deprecated --no-project --no-cache --native \
    'let p = ptrAllocBytes(2); let q = ptrOffset64(p, 1); ptrSetByte(q, 0, 42); ptrByteAt(p, 1)')"
if [ -n "$OUT_O64_NAT" ]; then
    echo "FAIL [builtins_eval_ptrOffset64_native]: expected empty stdout, got '$OUT_O64_NAT'" >&2
    exit 1
fi

# 2. Direct `builtins.sdr` query parity across default and freestanding modes:
#    qualified `sys.ffi.*` allocators and exact vs suffix-stripping `__rt*` checks.
mkdir -p "$TMP_DIR/reg/src"
cp src/builtins.sdr "$TMP_DIR/reg/src/builtins.sdr"
cat > "$TMP_DIR/reg/src/main.sdr" << 'EOF'
use builtins.{
    setFreestandingMode,
    isMutableAllocCallee, isInlineSafeIntrinsic, isKnownCoreIntrinsic
}

def checkMode(fs: Bool): Void = {
    setFreestandingMode(fs);
    let ok =
        isMutableAllocCallee("sys.ffi.allocBytes")
        && isMutableAllocCallee("sys.ffi.allocBytes64")
        && isMutableAllocCallee("sys.ffi.foreignAlloc")
        && isInlineSafeIntrinsic("__rtCellFieldPtr")
        && isInlineSafeIntrinsic("__rtIndex")
        && isInlineSafeIntrinsic("__rtArrayDecay")
        && isInlineSafeIntrinsic("__rtArrayElem")
        && isInlineSafeIntrinsic("__rtULt$Int")
        && !isInlineSafeIntrinsic("__rtCellFieldPtr$Int")
        && !isInlineSafeIntrinsic("__rtIndex$Int")
        && !isInlineSafeIntrinsic("__rtArrayDecay$Int")
        && !isInlineSafeIntrinsic("__rtArrayElem$Int")
        && isKnownCoreIntrinsic("__rtFnPtr")
        && isKnownCoreIntrinsic("__rtULt$Int")
        && !isKnownCoreIntrinsic("__rtFnPtr$Int");
    if (!ok) panic("builtins parity check failed")
}

def main(): Void = {
    checkMode(false);
    checkMode(true);
    printLn("ok")
}
EOF
REG_OUT="$("$SIDRA_BIN" run --dev --no-project --no-cache --src-root "$TMP_DIR/reg/src" --runtime "$SIDRA_RUNTIME" "$TMP_DIR/reg/src/main.sdr")"
if [ "$REG_OUT" != "ok" ]; then
    echo "FAIL [builtins_query_parity]: expected 'ok', got '$REG_OUT'" >&2
    exit 1
fi

# 3. Prelude ceiling check migrated to tests/test_agent_docs.py.

echo "PASS [builtins_registry_parity]: eval fallback and 24-query/suffix parity verified"

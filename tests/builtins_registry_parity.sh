#!/bin/sh
# Regression tests for declarative builtin registry (`src/builtins.sdr`),
# legacy `eval` fallback parity, and fail-closed prelude ceiling checks.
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

# 3. Fail-closed prelude ceiling check in `scripts/check_agent_docs.py`.
"$PYTHON" - << 'EOF'
import pathlib, sys, tempfile
sys.path.insert(0, "scripts")
import check_agent_docs as cad

def run_ceiling(builtins_text):
    with tempfile.TemporaryDirectory() as td:
        root = pathlib.Path(td)
        (root / "src" / "infer").mkdir(parents=True)
        (root / "src" / "builtins.sdr").write_text(builtins_text, encoding="utf-8")
        (root / "src" / "infer" / "unify.sdr").write_text(
            pathlib.Path("src/infer/unify.sdr").read_text(encoding="utf-8"),
            encoding="utf-8",
        )
        old_root = cad.ROOT
        cad.ROOT = root
        try:
            errs = []
            cad.check_prelude_ceiling(errs)
            return errs
        finally:
            cad.ROOT = old_root

cur_b = pathlib.Path("src/builtins.sdr").read_text(encoding="utf-8")
assert run_ceiling(cur_b) == [], run_ceiling(cur_b)

desc_anchor = "def builtinDescs(): List BuiltinDesc = [\n"
e_expr = run_ceiling(cur_b.replace(desc_anchor, desc_anchor + '    bd(BiProbe, "probe", "Int -> Int", 0, 1 + 32),\n', 1))
assert any("Unrecognized `builtinDescs()`" in e and "1 + 32" in e for e in e_expr), e_expr

e_lit = run_ceiling(cur_b.replace(desc_anchor, desc_anchor + '    bd(BiProbe, "probe", "Int -> Int", 0, 33),\n', 1))
assert any("251" in e for e in e_lit) and any("38" in e for e in e_lit), e_lit

alias_anchor = "def builtinAliases(): List (String, String) = [\n"
e_alias = run_ceiling(cur_b.replace(alias_anchor, alias_anchor + "    badAliasEntry(),\n", 1))
assert any("Unrecognized `builtinAliases()`" in e for e in e_alias), e_alias
EOF

echo "PASS [builtins_registry_parity]: eval fallback, 24-query/suffix parity, and fail-closed prelude ceiling verified"

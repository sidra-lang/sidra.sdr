#!/bin/sh
# Shared POSIX/macOS/Windows setup and assertion helpers for P7/P8 LLVM IR & codegen test suites.
# Callers may set `SIDRA_TEST_PREFIX` before sourcing this file (defaults to `sidra_llvm_tests`).

SIDRA_TEST_PREFIX="${SIDRA_TEST_PREFIX:-sidra_llvm_tests}"
SIDRA_TEST_STRIP_CRLF=1
. "$(dirname "$0")/lib_test.sh"

# Resolve `verify_ir.sh` to an absolute path at source time so callers that `cd`
# into temporary project directories still locate it reliably.
_llt_dir="$(cd "$(dirname "$0")" && pwd)"
if [ -n "${BASH_VERSION:-}" ]; then
    eval '_llt_bs="${BASH_SOURCE[0]:-}"'
    if [ -n "$_llt_bs" ]; then
        _llt_dir="$(cd "$(dirname "$_llt_bs")" && pwd)"
    fi
fi
VERIFY_IR_SCRIPT="$_llt_dir/verify_ir.sh"
if [ "${IS_WIN:-0}" = "1" ] && command -v cygpath >/dev/null 2>&1; then
    VERIFY_IR_SCRIPT="$(cygpath -m "$VERIFY_IR_SCRIPT")"
fi
if [ ! -f "$VERIFY_IR_SCRIPT" ]; then
    echo "FAIL [lib_llvm_test]: verify_ir.sh not found at '$VERIFY_IR_SCRIPT'" >&2
    exit 1
fi

OPT_BIN=""
for _cand in \
    opt \
    opt-20 \
    opt-19 \
    opt-18 \
    /opt/homebrew/opt/llvm@20/bin/opt \
    /opt/homebrew/opt/llvm/bin/opt \
    /usr/local/opt/llvm@20/bin/opt \
    /usr/local/opt/llvm/bin/opt \
    "/c/Program Files/LLVM/bin/opt.exe"; do
    if command -v "$_cand" >/dev/null 2>&1 || [ -x "$_cand" ]; then
        OPT_BIN="$_cand"
        break
    fi
done

verify_ir() {
    CC="$CC" HOST_CC_TARGET="${HOST_CC_TARGET:-}" OPT_BIN="$OPT_BIN" TMP_DIR="${TMP_DIR:-}" \
        sh "$VERIFY_IR_SCRIPT" "$@"
}

link_ir() {
    _ll_opt="$1"
    _ll_in="$2"
    _ll_out="$3"
    shift 3
    "$CC" $HOST_CC_TARGET $_ll_opt -Wno-override-module $HOST_CC_PTHREAD \
        -x ir "$_ll_in" -x none "$@" "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$_ll_out"
}

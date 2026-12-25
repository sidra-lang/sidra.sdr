#!/bin/sh
# Shared POSIX/macOS/Windows setup and assertion helpers for P7/P8 LLVM IR & codegen test suites.
# Callers may set `SIDRA_TEST_PREFIX` before sourcing this file (defaults to `sidra_llvm_tests`).

SIDRA_TEST_PREFIX="${SIDRA_TEST_PREFIX:-sidra_llvm_tests}"
SIDRA_TEST_STRIP_CRLF=1
. "$(dirname "$0")/lib_test.sh"

VERIFY_IR_SCRIPT="$(dirname "$0")/verify_ir.sh"

OPT_BIN=""
for _cand in \
    opt \
    /opt/homebrew/opt/llvm@20/bin/opt \
    /opt/homebrew/opt/llvm/bin/opt \
    /usr/local/opt/llvm@20/bin/opt \
    /usr/local/opt/llvm/bin/opt; do
    if command -v "$_cand" >/dev/null 2>&1; then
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

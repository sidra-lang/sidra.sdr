#!/bin/sh
# Shared POSIX/macOS/Windows setup and assertion helpers for P7/P8 LLVM IR & codegen test suites.
# Callers may set `SIDRA_TEST_PREFIX` before sourcing this file (defaults to `sidra_llvm_tests`).

SIDRA_TEST_PREFIX="${SIDRA_TEST_PREFIX:-sidra_llvm_tests}"
SIDRA_TEST_STRIP_CRLF=1
. "$(dirname "$0")/lib_test.sh"

OPT_BIN=""
if command -v opt >/dev/null 2>&1; then OPT_BIN="opt"
elif [ -x /opt/homebrew/opt/llvm@20/bin/opt ]; then OPT_BIN="/opt/homebrew/opt/llvm@20/bin/opt"
elif [ -x /usr/local/opt/llvm@20/bin/opt ]; then OPT_BIN="/usr/local/opt/llvm@20/bin/opt"
fi

verify_ir() {
    ll="$1"
    if [ -n "$OPT_BIN" ]; then
        "$OPT_BIN" -passes=verify -disable-output "$ll"
    fi
}

link_ir() {
    _ll_opt="$1"
    _ll_in="$2"
    _ll_out="$3"
    shift 3
    "$CC" $HOST_CC_TARGET $_ll_opt -Wno-override-module $HOST_CC_PTHREAD \
        -x ir "$_ll_in" -x none "$@" "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$_ll_out"
}

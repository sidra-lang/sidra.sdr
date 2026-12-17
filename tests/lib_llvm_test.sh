#!/bin/sh
# Shared POSIX/macOS/Windows setup and assertion helpers for P7/P8 LLVM IR & codegen test suites.
# Callers may set `SIDRA_TEST_PREFIX` before sourcing this file (defaults to `sidra_llvm_tests`).

SIDRA_TEST_PREFIX="${SIDRA_TEST_PREFIX:-sidra_llvm_tests}"
SIDRA_TEST_STRIP_CRLF="${SIDRA_TEST_STRIP_CRLF:-1}"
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

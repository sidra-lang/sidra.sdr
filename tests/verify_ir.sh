#!/bin/sh
# Verify LLVM textual IR (.ll) using `opt -passes=verify -disable-output`,
# falling back to `llvm-as` and then `clang -x ir -c` when `opt` is absent.
# Usage: sh tests/verify_ir.sh <file.ll> [file2.ll ...]
set -eu

if [ "$#" -lt 1 ]; then
    echo "usage: verify_ir.sh <file.ll> [...]" >&2
    exit 2
fi

CC="${CC:-clang}"
OPT_BIN="${OPT_BIN:-}"
if [ -z "$OPT_BIN" ]; then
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
fi

LLVM_AS_BIN="${LLVM_AS_BIN:-}"
if [ -z "$OPT_BIN" ] && [ -z "$LLVM_AS_BIN" ]; then
    for _cand in \
        llvm-as \
        /opt/homebrew/opt/llvm@20/bin/llvm-as \
        /opt/homebrew/opt/llvm/bin/llvm-as \
        /usr/local/opt/llvm@20/bin/llvm-as \
        /usr/local/opt/llvm/bin/llvm-as; do
        if command -v "$_cand" >/dev/null 2>&1; then
            LLVM_AS_BIN="$_cand"
            break
        fi
    done
fi

for _ll in "$@"; do
    if [ ! -f "$_ll" ]; then
        echo "FAIL [verify_ir]: missing IR file '$_ll'" >&2
        exit 1
    fi
    if [ -n "$OPT_BIN" ]; then
        "$OPT_BIN" -passes=verify -disable-output "$_ll"
    elif [ -n "$LLVM_AS_BIN" ]; then
        "$LLVM_AS_BIN" -o /dev/null "$_ll"
    else
        _vi_obj="${TMP_DIR:-${TMPDIR:-/tmp}}/_sidra_verify_ir_$$.o"
        "$CC" ${HOST_CC_TARGET:-} -x ir -c -O0 -Wno-override-module -o "$_vi_obj" "$_ll"
        rm -f "$_vi_obj"
    fi
done

#!/bin/sh
# Verify LLVM textual IR (.ll) using `opt -passes=verify -disable-output`,
# falling back to `llvm-as` and then a self-probed `clang -x ir -c` verifier.
# Fails closed if no available tool rejects an SSA dominance-violating probe IR.
# Usage: sh tests/verify_ir.sh <file.ll> [file2.ll ...]
set -eu

if [ "$#" -lt 1 ]; then
    echo "usage: verify_ir.sh <file.ll> [...]" >&2
    exit 2
fi

CC="${CC:-clang}"
_force_clang="${SIDRA_VERIFY_IR_FORCE_CLANG:-0}"

_pick_tool() {
    for _cand in "$@"; do
        if command -v "$_cand" >/dev/null 2>&1 || [ -x "$_cand" ]; then
            printf '%s\n' "$_cand"
            return 0
        fi
    done
    return 1
}

OPT_BIN="${OPT_BIN:-}"
if [ "$_force_clang" = "1" ]; then
    OPT_BIN=""
elif [ -z "$OPT_BIN" ]; then
    OPT_BIN="$(_pick_tool \
        opt opt-20 opt-19 opt-18 \
        /opt/homebrew/opt/llvm@20/bin/opt \
        /opt/homebrew/opt/llvm/bin/opt \
        /usr/local/opt/llvm@20/bin/opt \
        /usr/local/opt/llvm/bin/opt \
        "/c/Program Files/LLVM/bin/opt.exe" || true)"
fi

LLVM_AS_BIN="${LLVM_AS_BIN:-}"
if [ "$_force_clang" = "1" ]; then
    LLVM_AS_BIN=""
elif [ -z "$OPT_BIN" ] && [ -z "$LLVM_AS_BIN" ]; then
    LLVM_AS_BIN="$(_pick_tool \
        llvm-as llvm-as-20 llvm-as-19 llvm-as-18 \
        /opt/homebrew/opt/llvm@20/bin/llvm-as \
        /opt/homebrew/opt/llvm/bin/llvm-as \
        /usr/local/opt/llvm@20/bin/llvm-as \
        /usr/local/opt/llvm/bin/llvm-as \
        "/c/Program Files/LLVM/bin/llvm-as.exe" || true)"
fi

_first_ver() {
    "$1" --version 2>&1 | head -n 1 | tr '\r' ' '
}

_CLANG_VER_FLAGS=""
if [ -n "$OPT_BIN" ]; then
    _SELECTED="opt"
    if [ "${SIDRA_VERIFY_IR_QUIET:-0}" != "1" ]; then
        echo "[verify_ir] tool=opt path=$OPT_BIN version=$(_first_ver "$OPT_BIN")" >&2
    fi
elif [ -n "$LLVM_AS_BIN" ]; then
    _SELECTED="llvm-as"
    if [ "${SIDRA_VERIFY_IR_QUIET:-0}" != "1" ]; then
        echo "[verify_ir] tool=llvm-as path=$LLVM_AS_BIN version=$(_first_ver "$LLVM_AS_BIN")" >&2
    fi
else
    # Self-probe clang fallback against an SSA dominance-violating IR snippet.
    # Upstream LLVM clang passes `-disable-llvm-verifier` to cc1 by default, so we
    # try `-Xclang -llvm-verify-each` first and refuse to proceed if neither mode
    # rejects the invalid probe.
    _vi_tmp_dir="${TMP_DIR:-${TMPDIR:-/tmp}}"
    _vi_probe="$_vi_tmp_dir/_sidra_verify_ir_probe_$$.ll"
    _vi_obj="$_vi_tmp_dir/_sidra_verify_ir_probe_$$.o"
    cat > "$_vi_probe" <<'IR'
define i32 @__sidra_verifier_dominance_probe(i1 %flag) {
entry:
  br i1 %flag, label %a, label %b
a:
  %value = add i32 7, 8
  br label %b
b:
  ret i32 %value
}
IR
    _selected_flags=""
    for _mode in "verify-each" "default"; do
        if [ "$_mode" = "verify-each" ]; then
            _flags="-Xclang -llvm-verify-each"
        else
            _flags=""
        fi
        set +e
        _p_err="$("$CC" ${HOST_CC_TARGET:-} -x ir -c -O0 $_flags -Wno-override-module -o "$_vi_obj" "$_vi_probe" 2>&1)"
        _p_rc=$?
        set -e
        rm -f "$_vi_obj"
        if [ "$_p_rc" -ne 0 ] && printf '%s\n' "$_p_err" | grep -qiE "dominat|invalid LLVM IR"; then
            _selected_flags="$_flags"
            break
        fi
    done
    rm -f "$_vi_probe"
    if [ "$_p_rc" -eq 0 ] || ! printf '%s\n' "$_p_err" | grep -qiE "dominat|invalid LLVM IR"; then
        echo "FAIL [verify_ir]: no working LLVM IR verifier found (opt/llvm-as missing, and '$CC' fallback did not reject SSA dominance violation). Install LLVM opt or llvm-as." >&2
        exit 1
    fi
    _SELECTED="clang"
    _CLANG_VER_FLAGS="$_selected_flags"
    if [ "${SIDRA_VERIFY_IR_QUIET:-0}" != "1" ]; then
        echo "[verify_ir] tool=clang path=$CC flags='${_CLANG_VER_FLAGS:-none}' version=$(_first_ver "$CC") (dominance self-probe ok)" >&2
    fi
fi

for _ll in "$@"; do
    if [ ! -f "$_ll" ]; then
        echo "FAIL [verify_ir]: missing IR file '$_ll'" >&2
        exit 1
    fi
    if [ "$_SELECTED" = "opt" ]; then
        "$OPT_BIN" -passes=verify -disable-output "$_ll"
    elif [ "$_SELECTED" = "llvm-as" ]; then
        "$LLVM_AS_BIN" -o /dev/null "$_ll"
    else
        _vi_obj="${TMP_DIR:-${TMPDIR:-/tmp}}/_sidra_verify_ir_$$.o"
        "$CC" ${HOST_CC_TARGET:-} -x ir -c -O0 $_CLANG_VER_FLAGS -Wno-override-module -o "$_vi_obj" "$_ll"
        rm -f "$_vi_obj"
    fi
done

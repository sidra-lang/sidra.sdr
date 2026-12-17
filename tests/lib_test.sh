#!/bin/sh
# Shared POSIX/macOS/Windows setup and assertion helpers for Sidra shell test suites.
# Callers may set `SIDRA_TEST_PREFIX` (defaults to `sidra_tests`) and optional
# `SIDRA_TEST_CLEANUP` (extra shell command run before removing `TMP_DIR`) before sourcing.

CC="${CC:-clang}"
SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
ABS_SIDRA_BIN="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
if [ -f "$SIDRA_RUNTIME" ]; then
    SIDRA_RUNTIME="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
fi
ABS_SIDRA="$ABS_SIDRA_BIN"
ABS_RUNTIME="$SIDRA_RUNTIME"
ABS_RT="$SIDRA_RUNTIME"
EXE_EXT="${EXE_EXT:-}"
export SIDRA_RUNTIME

PYTHON="${PYTHON:-}"
if [ -z "$PYTHON" ]; then
    if command -v python3 >/dev/null 2>&1 && python3 --version >/dev/null 2>&1; then
        PYTHON="python3"
    else
        PYTHON="python"
    fi
fi

UNAME_S="$(uname -s 2>/dev/null || echo unknown)"
UNAME_M="$(uname -m 2>/dev/null || echo unknown)"
IS_WIN=0
HOST_CC_TARGET=""
HOST_CC_LIBS=""
HOST_CC_PTHREAD="-pthread"
if [ "${OS:-}" = "Windows_NT" ] || case "$UNAME_S" in MINGW*|MSYS*|CYGWIN*) true ;; *) false ;; esac; then
    IS_WIN=1
    HOST_CC_LIBS="-lws2_32 -lbcrypt -ladvapi32 -Wl,/STACK:16777216"
    HOST_CC_PTHREAD=""
    EXE_EXT="${EXE_EXT:-.exe}"
elif [ "$UNAME_S" = "Darwin" ]; then
    export MACOSX_DEPLOYMENT_TARGET=14.0
    case "$UNAME_M" in
        arm64|aarch64) HOST_CC_TARGET="-target arm64-apple-macosx14.0" ;;
        x86_64|amd64)  HOST_CC_TARGET="-target x86_64-apple-macosx14.0" ;;
    esac
else
    HOST_CC_LIBS="-lm -ldl"
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/${SIDRA_TEST_PREFIX:-sidra_tests}.XXXXXX")"
if [ "$IS_WIN" = "1" ] && command -v cygpath >/dev/null 2>&1; then
    TMP_DIR="$(cygpath -m "$TMP_DIR")"
    ABS_SIDRA_BIN="$(cygpath -m "$ABS_SIDRA_BIN")"
    ABS_SIDRA="$ABS_SIDRA_BIN"
    if [ -f "$SIDRA_RUNTIME" ]; then
        SIDRA_RUNTIME="$(cygpath -m "$SIDRA_RUNTIME")"
        ABS_RUNTIME="$SIDRA_RUNTIME"
        ABS_RT="$SIDRA_RUNTIME"
        export SIDRA_RUNTIME
    fi
fi
SIDRA_BIN="$ABS_SIDRA_BIN"
trap 'if [ -n "${SIDRA_TEST_CLEANUP:-}" ]; then eval "$SIDRA_TEST_CLEANUP"; fi; rm -rf "$TMP_DIR"' EXIT

PASS=0

# Optional shard selector for multi-part test suites (`--part N` or `--part=N`,
# or env `SIDRA_TEST_PART=N`). Defaults to `all` when omitted so standalone
# invocations run every part.
SIDRA_TEST_PART="${SIDRA_TEST_PART:-all}"
_lt_parse_part_args() {
    _lt_max_part="$1"
    shift
    while [ "$#" -gt 0 ]; do
        case "$1" in
            --part)
                if [ "$#" -lt 2 ]; then
                    echo "FAIL [lib_test]: --part requires an argument (1..$_lt_max_part or all)" >&2
                    exit 2
                fi
                SIDRA_TEST_PART="$2"
                shift 2
                ;;
            --part=*)
                SIDRA_TEST_PART="${1#--part=}"
                shift
                ;;
            *)
                echo "FAIL [lib_test]: unknown argument '$1'" >&2
                exit 2
                ;;
        esac
    done
    if [ "$SIDRA_TEST_PART" != "all" ]; then
        case "$SIDRA_TEST_PART" in
            ''|*[!0-9]*)
                echo "FAIL [lib_test]: invalid --part '$SIDRA_TEST_PART' (expected 1..$_lt_max_part or all)" >&2
                exit 2
                ;;
        esac
        if [ "$SIDRA_TEST_PART" -lt 1 ] || [ "$SIDRA_TEST_PART" -gt "$_lt_max_part" ]; then
            echo "FAIL [lib_test]: --part '$SIDRA_TEST_PART' out of range (1..$_lt_max_part)" >&2
            exit 2
        fi
    fi
}

_lt_want_part() {
    [ "$SIDRA_TEST_PART" = "all" ] || [ "$SIDRA_TEST_PART" = "$1" ]
}

_lt_strip_crlf() {
    _lt_cr="$(printf '\rx')"
    _lt_cr="${_lt_cr%x}"
    _lt_nl="$(printf '\nx')"
    _lt_nl="${_lt_nl%x}"
    _lt_rest="$1"
    _lt_norm=""
    while :; do
        case "$_lt_rest" in
            *"$_lt_nl"*)
                _lt_line="${_lt_rest%%"$_lt_nl"*}"
                _lt_norm="${_lt_norm}${_lt_line%"$_lt_cr"}${_lt_nl}"
                _lt_rest="${_lt_rest#*"$_lt_nl"}"
                ;;
            *)
                _lt_norm="${_lt_norm}${_lt_rest%"$_lt_cr"}"
                break
                ;;
        esac
    done
}

assert_eq() {
    _lt_name="$1"
    _lt_expected="$2"
    _lt_actual="$3"
    if [ "${IS_WIN:-0}" = "1" ] || [ "${SIDRA_TEST_STRIP_CRLF:-0}" = "1" ]; then
        _lt_strip_crlf "$_lt_expected"
        _lt_expected="$_lt_norm"
        _lt_strip_crlf "$_lt_actual"
        _lt_actual="$_lt_norm"
    fi
    if [ "$_lt_expected" != "$_lt_actual" ]; then
        echo "FAIL [$_lt_name]: expected '$_lt_expected', got '$_lt_actual'" >&2
        exit 1
    fi
    echo "PASS [$_lt_name]: $_lt_actual"
    PASS=$((PASS + 1))
}

assert_check_ok() {
    _lt_name="$1"
    _lt_file="$2"
    shift 2
    if ! "$ABS_SIDRA_BIN" check --no-project --no-cache "$@" "$_lt_file" >/dev/null 2>"$TMP_DIR/_lt_chk.err"; then
        echo "FAIL [$_lt_name]: expected check to succeed for $_lt_file" >&2
        cat "$TMP_DIR/_lt_chk.err" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
}

assert_check_err() {
    _lt_name="$1"
    _lt_file="$2"
    _lt_pat="$3"
    shift 3
    set +e
    _lt_out="$("$ABS_SIDRA_BIN" check --no-project --no-cache "$@" "$_lt_file" 2>&1)"
    _lt_rc=$?
    set -e
    if [ "$_lt_rc" -eq 0 ]; then
        echo "FAIL [$_lt_name]: expected check to fail matching '$_lt_pat', got OK" >&2
        exit 1
    fi
    if ! printf '%s\n' "$_lt_out" | grep -E -q -- "$_lt_pat"; then
        echo "FAIL [$_lt_name]: expected error matching '$_lt_pat', got:" >&2
        printf '%s\n' "$_lt_out" >&2
        exit 1
    fi
    if printf '%s\n' "$_lt_out" | grep -q "at byte "; then
        echo "FAIL [$_lt_name]: raw 'at byte N' leaked in diagnostic:" >&2
        printf '%s\n' "$_lt_out" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
}

assert_check_ok_jobs() {
    _lt_name="$1"
    _lt_file="$2"
    _lt_jobs="$3"
    if ! SIDRA_JOBS="$_lt_jobs" "$ABS_SIDRA_BIN" check --no-project --no-cache "$_lt_file" >/dev/null 2>"$TMP_DIR/_lt_chk.err"; then
        echo "FAIL [$_lt_name (SIDRA_JOBS=$_lt_jobs)]: expected check to succeed for $_lt_file" >&2
        cat "$TMP_DIR/_lt_chk.err" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
}

assert_check_err_jobs() {
    _lt_name="$1"
    _lt_file="$2"
    _lt_pat="$3"
    _lt_jobs="$4"
    set +e
    _lt_out="$(SIDRA_JOBS="$_lt_jobs" "$ABS_SIDRA_BIN" check --no-project --no-cache "$_lt_file" 2>&1)"
    _lt_rc=$?
    set -e
    if [ "$_lt_rc" -eq 0 ]; then
        echo "FAIL [$_lt_name (SIDRA_JOBS=$_lt_jobs)]: expected check to fail matching '$_lt_pat', got OK" >&2
        exit 1
    fi
    if ! printf '%s\n' "$_lt_out" | grep -E -q -- "$_lt_pat"; then
        echo "FAIL [$_lt_name (SIDRA_JOBS=$_lt_jobs)]: expected error matching '$_lt_pat', got:" >&2
        printf '%s\n' "$_lt_out" >&2
        exit 1
    fi
    if printf '%s\n' "$_lt_out" | grep -q "at byte "; then
        echo "FAIL [$_lt_name (SIDRA_JOBS=$_lt_jobs)]: raw 'at byte N' leaked in diagnostic:" >&2
        printf '%s\n' "$_lt_out" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
}

run_wgc() {
    _lt_wasm="$1"
    _lt_mjs="$2"
    _lt_dir="$(dirname "$_lt_mjs")"
    _lt_wbase="$(basename "$_lt_wasm")"
    _lt_mbase="$(basename "$_lt_mjs")"
    _lt_runner="$_lt_dir/run_wgc_$$.mjs"
    cat > "$_lt_runner" << EOF
import { readFileSync } from "node:fs";
import { instantiate } from "./$_lt_mbase";
const wasmBytes = readFileSync(new URL("./$_lt_wbase", import.meta.url));
await instantiate(wasmBytes);
EOF
    _lt_rc=0
    node "$_lt_runner" || _lt_rc=$?
    rm -f "$_lt_runner"
    return "$_lt_rc"
}

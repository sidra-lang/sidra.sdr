#!/bin/bash
set -euo pipefail
if [[ $# -ne 2 ]]; then
    echo "usage: measure.sh <built-checkout> <output-directory>" >&2
    exit 2
fi
benchmark="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$1" && pwd)"
mkdir -p "$2"
out="$(cd "$2" && pwd)"
cd "$repo"
export MACOSX_DEPLOYMENT_TARGET=14.0
CC="${CC:-clang}"
SIDRA_BIN="$repo/build/sidra2"
export SIDRA_RUNTIME="$repo/build/libsidra_runtime.a"
TIME_BIN="${TIME_BIN:-}"
if [[ -z "$TIME_BIN" ]] && [[ "$(uname -s)" == "Darwin" ]] && [[ -x /usr/bin/time ]]; then
    TIME_BIN="/usr/bin/time"
fi
run_timed() {
    local time_out="$1"
    shift
    if [[ -n "$TIME_BIN" ]]; then
        "$TIME_BIN" -lp "$@" 2> "$time_out"
    else
        "$@" 2> "$time_out"
    fi
}
{
    git rev-parse HEAD
    uname -a
    if [[ "$(uname -s)" == "Darwin" ]] && command -v sysctl >/dev/null 2>&1; then
        sysctl -n hw.model hw.memsize
    elif [[ -r /proc/meminfo ]]; then
        head -n 1 /proc/meminfo
    fi
    "$CC" --version
    if command -v shasum >/dev/null 2>&1; then
        shasum -a 256 build/sidra2 build/libsidra_runtime.a
    elif command -v sha256sum >/dev/null 2>&1; then
        sha256sum build/sidra2 build/libsidra_runtime.a
    fi
    git status --short
} > "$out/toolchain.txt"
"$SIDRA_BIN" -O2 --runtime "$SIDRA_RUNTIME" -o "$out/micro-normal" "$benchmark/workload.sdr"
for round in 1 2 3; do
    run_timed "$out/self-$round.time" "$SIDRA_BIN" build -e -o "$out/self-$round.ll" > "$out/self-$round.stdout"
    cmp "$out/self-$round.ll" build/stage3.ll
    rm "$out/self-$round.ll"
done
for scenario in 1 2 3 4 5; do
    for round in 1 2 3 4 5; do
        run_timed "$out/micro-$scenario-$round.time" "$out/micro-normal" "$scenario" 100000 > "$out/micro-$scenario-$round.stdout"
    done
done

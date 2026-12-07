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
export SIDRA_RUNTIME="$repo/build/libsidra_runtime.a"
{
    git rev-parse HEAD
    uname -a
    sysctl -n hw.model hw.memsize
    clang --version
    /opt/homebrew/opt/llvm@20/bin/clang --version
    shasum -a 256 build/sidra2 build/libsidra_runtime.a
    git status --short
} > "$out/toolchain.txt"
python3 "$benchmark/instrument.py" runtime/runtime/gc_bitmap.c "$out/gc_measure.c"
clang -target arm64-apple-macosx14.0 -O2 -Wall -Wextra -Iruntime/include -c "$out/gc_measure.c" -o "$out/gc_bitmap.o"
conc_obj=build/conc.o
if [[ ! -f "$conc_obj" ]]; then conc_obj=build/sdr_conc.o; fi
rt_objs=(build/base.o build/sdr_sys.o "$out/gc_bitmap.o" "$conc_obj")
if [[ -f build/gc_aux.o ]]; then rt_objs+=(build/gc_aux.o); fi
if [[ -f build/gc.o ]]; then rt_objs+=(build/gc.o); fi
rm -f "$out/libsidra_runtime.a"
ar rcs "$out/libsidra_runtime.a" "${rt_objs[@]}"
clang -target arm64-apple-macosx14.0 -O2 -Wno-override-module -pthread -x ir build/stage2.ll -x none "$out/libsidra_runtime.a" -o "$out/sidra2-measure"
build/sidra2 -e -o "$out/micro.ll" "$benchmark/workload.sdr"
for runtime in "$SIDRA_RUNTIME" "$out/libsidra_runtime.a"; do
    kind=normal
    if [[ "$runtime" == "$out/"* ]]; then kind=measure; fi
    clang -target arm64-apple-macosx14.0 -O2 -Wno-override-module -pthread -x ir "$out/micro.ll" -x none "$runtime" -o "$out/micro-$kind"
done
for round in 1 2 3; do
    /usr/bin/time -lp build/sidra2 build -e -o "$out/self-$round.ll" > "$out/self-$round.stdout" 2> "$out/self-$round.time"
    cmp "$out/self-$round.ll" build/stage3.ll
    rm "$out/self-$round.ll"
done
"$out/sidra2-measure" build -e -o "$out/self-measure.ll" > "$out/self-measure.stdout" 2> "$out/self-measure.gc"
cmp "$out/self-measure.ll" build/stage3.ll
rm "$out/self-measure.ll"
for scenario in 1 2 3 4 5; do
    for round in 1 2 3 4 5; do
        /usr/bin/time -lp "$out/micro-normal" "$scenario" 100000 > "$out/micro-$scenario-$round.stdout" 2> "$out/micro-$scenario-$round.time"
    done
    "$out/micro-measure" "$scenario" 100000 > "$out/micro-$scenario-measure.stdout" 2> "$out/micro-$scenario-measure.gc"
    cmp "$out/micro-$scenario-1.stdout" "$out/micro-$scenario-measure.stdout"
done

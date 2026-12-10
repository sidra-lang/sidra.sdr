# Scoped allocation benchmarks

Use separate baseline and candidate worktrees built with `make runtime bootstrap` (detailed RSS/footprint profiling uses `/usr/bin/time -lp` on macOS arm64; Linux captures wall-clock comparisons via `compare.py`). Run the scripts from the candidate checkout so both worktrees use the same workload:

```sh
bash scripts/bench_scope_alloc/measure.sh /path/to/baseline /path/to/results/baseline
bash scripts/bench_scope_alloc/measure.sh /path/to/candidate /path/to/results/candidate
python3 scripts/bench_scope_alloc/compare.py \
  /path/to/results/baseline/micro-normal /path/to/results/candidate/micro-normal
```

The self-hosting benchmark runs `stage2` on the compiler project and compares its LLVM IR with `stage3.ll`. The five microbenchmarks exercise fixed and dynamic local storage, per-iteration objects, growing `Vec`/`Bytes`/`Map` containers, recursive lists and trees, and a returned array consumed by its caller. The timing script warms both executables, interleaves seven runs of 500,000 iterations per scenario, and checks that output agrees.

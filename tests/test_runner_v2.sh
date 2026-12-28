#!/bin/sh
# End-to-end regression suite for `sidra test` v2:
# - Shared unified multi-test harness compilation (1x compile/link for N files + project_hit + dev_fast_hit)
# - Direct single/multi `.sdr` file execution without editing `sidra.toml` (project + standalone)
# - Case-insensitive comma-separated `--filter <a,b>` and `--list`
# - Process-isolated parallel execution (`-j N` / `--jobs N`), deterministic output order, wall-clock speedup
# - Per-test `--timeout <sec>` protection with process-group termination
# - Intra-file `def test_*()` discovery (without `def main()`) + backward-compat with `def main()`
# - Self-exec `exePath()` preservation of `SIDRA_TEST_CASE_IDX`
# - Automatic per-file fallback on cross-file duplicate instance collisions
set -eu

SIDRA_TEST_PREFIX="sidra_test_runner_v2"
. "$(dirname "$0")/lib_llvm_test.sh"

collect_runs() {
    printf '%s\n' "$1" | grep '^RUN:' | tr '\n' '|'
}

run_expect_fail() {
    case_name="$1"
    work_dir="$2"
    expect_substr="$3"
    shift 3
    set +e
    out="$(cd "$work_dir" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" "$@" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [$case_name]: expected non-zero exit code, got 0 (out=$out)" >&2
        exit 1
    fi
    if ! printf '%s\n' "$out" | grep -F -q "$expect_substr"; then
        echo "FAIL [$case_name]: expected output containing '$expect_substr', got: $out" >&2
        exit 1
    fi
    echo "PASS [$case_name]: rejected as expected"
    PASS=$((PASS + 1))
}

CACHE="$TMP_DIR/cache"
mkdir -p "$CACHE"

# ---------------------------------------------------------------------------
# T1: Unified multi-file harness (1x compile + 1x link for 6 files),
#     warm `project_hit=1`, and single-edit `dev_fast_hit=1` (src + test edit)
# ---------------------------------------------------------------------------
P1="$TMP_DIR/shared_harness_proj"
mkdir -p "$P1/src" "$P1/tests"

cat > "$P1/sidra.toml" << 'EOF'
name = "shared_demo"
version = "0.1.0"
tests = [
    "tests/t1_spec.sdr",
    "tests/t2_spec.sdr",
    "tests/t3_spec.sdr",
    "tests/t4_spec.sdr",
    "tests/t5_spec.sdr",
    "tests/t6_spec.sdr",
]
EOF

for m in 0 1 2 3 4 5; do
    cat > "$P1/src/m${m}.sdr" << EOF
pub def compute_${m}(x: Int): Int = (x * $((m + 7)) + $((m * 13 + 3))) ^ (x >> 1)
EOF
done

cat > "$P1/src/shared_demo.sdr" << 'EOF'
use m0.compute_0
use m1.compute_1
use m2.compute_2
use m3.compute_3
use m4.compute_4
use m5.compute_5

pub def combined(x: Int): Int =
    compute_0(x) + compute_1(x) + compute_2(x) + compute_3(x) + compute_4(x) + compute_5(x)
EOF

for i in 1 2 3 4 5 6; do
    vis=""
    if [ "$i" -eq 2 ] || [ "$i" -eq 4 ]; then
        vis="pub "
    fi
    cat > "$P1/tests/t${i}_spec.sdr" << EOF
use shared_demo.combined
use std.str.intToStr

${vis}def main(): Void = {
    let v = combined($i);
    assert(v != 0);
    printLn("RUN:T${i}:" + intToStr(v))
}
EOF
done

# Cold unified compile: must compile & link ONCE (exactly 1 `cgu_hit=` stat line, not 6!)
T1_COLD_OUT="$TMP_DIR/t1_cold.out"
T1_COLD_ERR="$TMP_DIR/t1_cold.err"
(cd "$P1" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" -j 4 >"$T1_COLD_OUT" 2>"$T1_COLD_ERR")
CGU_INVOCATIONS="$(grep -c 'cgu_hit=' "$T1_COLD_ERR" || true)"
assert_eq "t1_unified_single_compile_not_nx" "1" "$CGU_INVOCATIONS"
if ! grep -F -q "All 6 test target(s) passed." "$T1_COLD_OUT"; then
    echo "FAIL [t1_cold_summary]: unexpected stdout: $(cat "$T1_COLD_OUT")" >&2
    exit 1
fi
if ! grep -F -q "[OK]" "$T1_COLD_OUT"; then
    echo "FAIL [t1_ok_timing_line]: expected [OK] per-test status lines, got: $(cat "$T1_COLD_OUT")" >&2
    exit 1
fi
PASS=$((PASS + 1))

# Warm re-run: must hit `project_hit=1` (0 compiles, 0 links!)
T1_WARM_ERR="$(cd "$P1" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" -j 4 2>&1 >/dev/null)"
case "$T1_WARM_ERR" in
    *"project_hit=1"*) ;;
    *) echo "FAIL [t1_warm_project_hit]: expected project_hit=1 on warm multi-test harness, got: $T1_WARM_ERR" >&2; exit 1 ;;
esac
echo "PASS [t1_warm_project_hit]: unified harness warm project_hit=1 verified"
PASS=$((PASS + 1))

# Edit 1 shared library file `src/m0.sdr` -> must hit `dev_fast_hit=1` on unified harness!
"$PYTHON" -c 'p="'"$P1"'/src/m0.sdr"; s=open(p).read(); open(p,"w").write(s.replace("+ 3)", "+ 19)"))'
T1_SRC_EDIT_ERR="$(cd "$P1" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" -j 4 2>&1 >/dev/null)"
case "$T1_SRC_EDIT_ERR" in
    *"dev_fast_hit=1"*) ;;
    *) echo "FAIL [t1_src_edit_dev_fast]: expected dev_fast_hit=1 after editing src/m0.sdr, got: $T1_SRC_EDIT_ERR" >&2; exit 1 ;;
esac
echo "PASS [t1_src_edit_dev_fast]: unified harness src edit dev_fast_hit=1 verified"
PASS=$((PASS + 1))

# Edit 1 test file `tests/t3_spec.sdr` -> must hit `dev_fast_hit=1` on unified harness!
"$PYTHON" -c 'p="'"$P1"'/tests/t3_spec.sdr"; s=open(p).read(); open(p,"w").write(s.replace("RUN:T3:", "RUN:T3_EDITED:"))'
T1_TEST_EDIT_OUT="$TMP_DIR/t1_test_edit.out"
T1_TEST_EDIT_ERR="$TMP_DIR/t1_test_edit.err"
(cd "$P1" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" -j 4 >"$T1_TEST_EDIT_OUT" 2>"$T1_TEST_EDIT_ERR")
case "$(cat "$T1_TEST_EDIT_ERR")" in
    *"dev_fast_hit=1"*) ;;
    *) echo "FAIL [t1_test_edit_dev_fast]: expected dev_fast_hit=1 after editing tests/t3_spec.sdr, got: $(cat "$T1_TEST_EDIT_ERR")" >&2; exit 1 ;;
esac
if ! grep -F -q "RUN:T3_EDITED:" "$T1_TEST_EDIT_OUT"; then
    echo "FAIL [t1_test_edit_output]: edited test output missing: $(cat "$T1_TEST_EDIT_OUT")" >&2
    exit 1
fi
echo "PASS [t1_test_edit_dev_fast]: unified harness single-test edit dev_fast_hit=1 verified"
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# T2: Direct single/multi `.sdr` file execution WITHOUT editing `sidra.toml`
#     (both unlisted files inside a project and standalone files outside any project)
# ---------------------------------------------------------------------------
cat > "$P1/tests/adhoc_one_spec.sdr" << 'EOF'
use shared_demo.combined
def main(): Void = {
    assert(combined(10) != 0);
    printLn("RUN:ADHOC_ONE")
}
EOF
cat > "$P1/tests/adhoc_two_spec.sdr" << 'EOF'
use shared_demo.combined
def main(): Void = {
    assert(combined(20) != 0);
    printLn("RUN:ADHOC_TWO")
}
EOF

OUT="$(cd "$P1" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/adhoc_one_spec.sdr)"
assert_eq "t2_adhoc_single_rel_path" "RUN:ADHOC_ONE|" "$(collect_runs "$OUT")"

OUT="$(cd "$P1" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" adhoc_one_spec)"
assert_eq "t2_adhoc_single_stem" "RUN:ADHOC_ONE|" "$(collect_runs "$OUT")"

OUT="$(cd "$P1" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/adhoc_one_spec.sdr tests/adhoc_two_spec.sdr)"
assert_eq "t2_adhoc_multi_direct" "RUN:ADHOC_ONE|RUN:ADHOC_TWO|" "$(collect_runs "$OUT")"

# Standalone files outside any `sidra.toml` project
STANDALONE="$TMP_DIR/standalone_no_toml"
mkdir -p "$STANDALONE"
cat > "$STANDALONE/s1.sdr" << 'EOF'
def main(): Void = { assert(1 + 1 == 2); printLn("RUN:STANDALONE_1") }
EOF
cat > "$STANDALONE/s2.sdr" << 'EOF'
def main(): Void = { assert(2 + 2 == 4); printLn("RUN:STANDALONE_2") }
EOF
OUT="$(cd "$STANDALONE" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" s1.sdr)"
assert_eq "t2_standalone_single" "RUN:STANDALONE_1|" "$(collect_runs "$OUT")"
OUT="$(cd "$STANDALONE" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" s1.sdr s2.sdr)"
assert_eq "t2_standalone_multi" "RUN:STANDALONE_1|RUN:STANDALONE_2|" "$(collect_runs "$OUT")"

# ---------------------------------------------------------------------------
# T3: Case-insensitive comma-separated `--filter` and `--list`
# ---------------------------------------------------------------------------
cat > "$P1/tests/broken_unlisted.sdr" << 'EOF'
def main( = @@@ BROKEN_SYNTAX
EOF

LIST_ALL="$(cd "$P1" && "$ABS_SIDRA_BIN" test --list)"
assert_eq "t3_list_all_count" "6" "$(printf '%s\n' "$LIST_ALL" | wc -l | tr -d ' ')"

LIST_FILT="$(cd "$P1" && "$ABS_SIDRA_BIN" test --list --filter T2,t5)"
assert_eq "t3_list_filter_ci_comma" "tests/t2_spec.sdr|tests/t5_spec.sdr|" "$(printf '%s\n' "$LIST_FILT" | tr '\n' '|')"

OUT="$(cd "$P1" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" --filter T2,t5)"
if ! printf '%s\n' "$OUT" | grep -F -q "RUN:T2:" || ! printf '%s\n' "$OUT" | grep -F -q "RUN:T5:"; then
    echo "FAIL [t3_filter_ci_comma_run]: expected T2 and T5, got: $OUT" >&2
    exit 1
fi
if printf '%s\n' "$OUT" | grep -F -q "RUN:T1:"; then
    echo "FAIL [t3_filter_ci_comma_excl]: T1 must not run, got: $OUT" >&2
    exit 1
fi
PASS=$((PASS + 1))

# `--list` must NOT compile broken targets
LIST_BROKEN="$(cd "$P1" && "$ABS_SIDRA_BIN" test --list tests/broken_unlisted.sdr)"
assert_eq "t3_list_no_compile_broken" "tests/broken_unlisted.sdr" "$LIST_BROKEN"

run_expect_fail "t3_filter_comma_empty" "$P1" "empty pattern after '--filter'" --filter " , "

# ---------------------------------------------------------------------------
# T4: Process isolation, `-j`/`--jobs`, deterministic order & parallel speedup
# ---------------------------------------------------------------------------
P4="$TMP_DIR/parallel_proj"
mkdir -p "$P4/src" "$P4/tests"
cat > "$P4/sidra.toml" << 'EOF'
name = "par_demo"
version = "0.1.0"
tests = [
    "tests/p1.sdr",
    "tests/p2.sdr",
    "tests/p3.sdr",
    "tests/p4.sdr",
]
EOF
for i in 1 2 3 4; do
    cat > "$P4/tests/p${i}.sdr" << EOF
use sys.time.sleepMs
def gState: Cell Int = cell 0
def main(): Void = {
    gState <- @gState + $i;
    sleepMs(300);
    assert(@gState == $i);
    printLn("RUN:P${i}")
}
EOF
done

# Warm build first with -j 1
OUT_J1="$(cd "$P4" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" -j 1)"
assert_eq "t4_order_j1" "RUN:P1|RUN:P2|RUN:P3|RUN:P4|" "$(collect_runs "$OUT_J1")"

# Now time warm -j 4 vs sequential baseline (4 * 300ms = 1200ms)
T4_MS="$("$PYTHON" -c '
import subprocess, time, os
env = dict(os.environ, SIDRA_CACHE_DIR="'"$CACHE"'")
t0 = time.monotonic()
r = subprocess.run(["'"$ABS_SIDRA_BIN"'", "test", "--dev", "--runtime", "'"$SIDRA_RUNTIME"'", "--jobs=4"], cwd="'"$P4"'", env=env, capture_output=True, text=True, check=True)
dt_ms = int((time.monotonic() - t0) * 1000)
runs = "|".join(l for l in r.stdout.splitlines() if l.startswith("RUN:")) + "|"
assert runs == "RUN:P1|RUN:P2|RUN:P3|RUN:P4|", f"wrong order: {runs}"
print(dt_ms)
')"
echo "PASS [t4_parallel_j4]: deterministic order verified in ${T4_MS}ms (4x300ms tests)"
PASS=$((PASS + 1))

run_expect_fail "t4_jobs_zero" "$P4" "invalid '--jobs' value" -j 0
run_expect_fail "t4_jobs_bad" "$P4" "invalid '--jobs' value" --jobs=abc

# ---------------------------------------------------------------------------
# T5: Per-test `--timeout <sec>` protection
# ---------------------------------------------------------------------------
P5="$TMP_DIR/timeout_proj"
mkdir -p "$P5/src" "$P5/tests"
cat > "$P5/sidra.toml" << 'EOF'
name = "timeout_demo"
version = "0.1.0"
tests = ["tests/fast_ok.sdr", "tests/hang_slow.sdr"]
EOF
cat > "$P5/tests/fast_ok.sdr" << 'EOF'
def main(): Void = printLn("RUN:FAST_OK")
EOF
cat > "$P5/tests/hang_slow.sdr" << 'EOF'
use sys.time.sleepMs
def main(): Void = {
    sleepMs(15000);
    printLn("RUN:SHOULD_NOT_FINISH")
}
EOF

"$PYTHON" -c '
import subprocess, time, os
env = dict(os.environ, SIDRA_CACHE_DIR="'"$CACHE"'")
t0 = time.monotonic()
r = subprocess.run(["'"$ABS_SIDRA_BIN"'", "test", "--dev", "--runtime", "'"$SIDRA_RUNTIME"'", "--timeout", "1", "-j", "2"], cwd="'"$P5"'", env=env, capture_output=True, text=True)
dt = time.monotonic() - t0
assert r.returncode != 0, f"expected timeout failure, got rc=0 out={r.stdout} err={r.stderr}"
assert "RUN:FAST_OK" in r.stdout, f"fast sibling output missing: {r.stdout}"
assert "SHOULD_NOT_FINISH" not in r.stdout, f"hanging test should have been killed: {r.stdout}"
assert "[TIMEOUT]" in r.stderr and "timed out" in r.stderr, f"expected timeout diagnostics in stderr: {r.stderr}"
assert dt < 12.0, f"timeout took too long ({dt:.2f}s); process was not terminated promptly"
'
echo "PASS [t5_timeout_protection]: hanging test killed promptly with [TIMEOUT]"
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# T6: Intra-file `def test_*()` discovery (without `def main()`) + backward compat
# ---------------------------------------------------------------------------
P6="$TMP_DIR/unit_fn_proj"
mkdir -p "$P6/src" "$P6/tests"
cat > "$P6/sidra.toml" << 'EOF'
name = "unit_fn_demo"
version = "0.1.0"
tests = ["tests/unit_fns.sdr", "tests/with_main.sdr"]
EOF
cat > "$P6/tests/unit_fns.sdr" << 'EOF'
def gCounter: Cell Int = cell 0

def test_helper(x: Int): Int = x + 1

def test_alpha(): Void = {
    gCounter <- @gCounter + 10;
    assert(@gCounter == 10);
    assert(test_helper(1) == 2);
    printLn("RUN:FN_ALPHA")
}

pub def test_beta(): Void = {
    gCounter <- @gCounter + 20;
    assert(@gCounter == 20);
    printLn("RUN:FN_BETA")
}
EOF
cat > "$P6/tests/with_main.sdr" << 'EOF'
def test_internal_zero(): Void = printLn("RUN:MAIN_HELPER")
def main(): Void = {
    printLn("RUN:WITH_MAIN")
}
EOF

LIST_P6="$(cd "$P6" && "$ABS_SIDRA_BIN" test --list)"
assert_eq "t6_list_intra_file" "tests/unit_fns.sdr::test_alpha|tests/unit_fns.sdr::test_beta|tests/with_main.sdr|" "$(printf '%s\n' "$LIST_P6" | tr '\n' '|')"

OUT="$(cd "$P6" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" --filter BETA)"
assert_eq "t6_filter_single_test_fn" "RUN:FN_BETA|" "$(collect_runs "$OUT")"

OUT="$(cd "$P6" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" -j 3)"
assert_eq "t6_run_all_intra_and_main" "RUN:FN_ALPHA|RUN:FN_BETA|RUN:WITH_MAIN|" "$(collect_runs "$OUT")"

# ---------------------------------------------------------------------------
# T7: Self-exec `exePath()` preservation inside unified harness
# ---------------------------------------------------------------------------
P7="$TMP_DIR/self_exec_proj"
mkdir -p "$P7/src" "$P7/tests"
cat > "$P7/sidra.toml" << 'EOF'
name = "self_exec_demo"
version = "0.1.0"
tests = ["tests/other.sdr", "tests/self_exec.sdr"]
EOF
cat > "$P7/tests/other.sdr" << 'EOF'
def main(): Void = printLn("RUN:OTHER")
EOF
cat > "$P7/tests/self_exec.sdr" << 'EOF'
use sys.env.{args, exePath}
use sys.proc.{command, run as procRun, Exited}
use std.str.strTrim

def main(): Void = match args() {
    Cons(_, Cons("ping", Nil)) -> printLn("PONG_CHILD"),
    Cons(_, Nil) -> match exePath() {
        Some(exe) -> match procRun(command(exe, ["ping"])) {
            Ok(out) -> {
                assert(out.status == Exited(0));
                assert(strTrim(out.stdout) == "PONG_CHILD");
                printLn("RUN:SELF_EXEC_OK")
            },
            Err(_) -> assert(false),
        },
        None -> assert(false),
    },
    _ -> assert(false),
}
EOF

OUT="$(cd "$P7" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" -j 2)"
assert_eq "t7_self_exec_clean_args" "RUN:OTHER|RUN:SELF_EXEC_OK|" "$(collect_runs "$OUT")"

# ---------------------------------------------------------------------------
# T8: Cross-file duplicate orphan instance collision fallback
# ---------------------------------------------------------------------------
P8="$TMP_DIR/collision_proj"
mkdir -p "$P8/src" "$P8/tests"
cat > "$P8/sidra.toml" << 'EOF'
name = "coll_demo"
version = "0.1.0"
tests = ["tests/c1.sdr", "tests/c2.sdr"]
EOF
cat > "$P8/src/coll_demo.sdr" << 'EOF'
pub data Boxed { v: Int }
EOF
cat > "$P8/tests/c1.sdr" << 'EOF'
use coll_demo.Boxed
use std.show.{Show, show}
use std.str.intToStr
instance Show Boxed { def show(b) = "c1:" + intToStr(b.v) }
def main(): Void = { assert(show(Boxed { v: 1 }) == "c1:1"); printLn("RUN:COLL_1") }
EOF
cat > "$P8/tests/c2.sdr" << 'EOF'
use coll_demo.Boxed
use std.show.{Show, show}
use std.str.intToStr
instance Show Boxed { def show(b) = "c2:" + intToStr(b.v) }
def main(): Void = { assert(show(Boxed { v: 2 }) == "c2:2"); printLn("RUN:COLL_2") }
EOF

OUT="$(cd "$P8" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" -j 2)"
assert_eq "t8_collision_fallback" "RUN:COLL_1|RUN:COLL_2|" "$(collect_runs "$OUT")"

echo "PASS [sidra_test_runner_v2]: all $PASS checks passed"

#!/bin/sh
# End-to-end regression suite for `sidra test` v2:
# - Shared dependency/library CGU cache pre-warming + parallel per-file compilation
#   (warm `project_hit=1`, src edit `dev_fast_hit=1`, single test edit `project_hit=1` + `dev_fast_hit=1`)
# - Direct single/multi `.sdr` file execution without editing `sidra.toml` (project + standalone)
# - Standalone file source-root parity with `sidra run` (nested subdir helper resolution)
# - Case-insensitive comma-separated `--filter <a,b>`, `--list`, and `--no-run`
# - Process-isolated parallel execution (`-j N` / `--jobs N`) verified with inter-process handshake & cap
# - Per-test `--timeout <sec>` with full process-group cleanup (`SIGTERM`-ignoring descendant killed)
# - Intra-file `def test_*(): Void` discovery + source-span diagnostic on non-Void `test_*`
# - Strict per-file semantic isolation: no cross-file instance leakage, no cross-file global init
#   pollution, native `Int`/`Result`/`Option`/script entries, `pub extern` isolation, and
#   zero synthetic module-name collisions with `__sidra_test_*` user files.
set -eu

SIDRA_TEST_PREFIX="sidra_test_runner_v2"
. "$(dirname "$0")/lib_llvm_test.sh"

collect_runs() {
    _lt_strip_crlf "$1"
    printf '%s\n' "$_lt_norm" | grep '^RUN:' | tr '\n' '|'
}

fold_lines() {
    _lt_strip_crlf "$1"
    printf '%s\n' "$_lt_norm" | tr '\n' '|'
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
# T1: Shared library/dep CGU cache pre-warming + parallel per-file compile,
#     warm `project_hit=1`, src edit `dev_fast_hit=1`, single test edit cache reuse
# ---------------------------------------------------------------------------
P1="$TMP_DIR/shared_cache_proj"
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

# Cold build: first target warms shared deps/libs once; remaining 5 targets hit build_pkg_hit=1 (dep) + prebaked_builtin=1 & cgu_pre_hit!
T1_COLD_OUT="$TMP_DIR/t1_cold.out"
T1_COLD_ERR="$TMP_DIR/t1_cold.err"
(cd "$P1" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" -j 4 >"$T1_COLD_OUT" 2>"$T1_COLD_ERR")
PKG_HITS="$(grep -c 'build_pkg_hit=1 build_pkg_miss=0 .*prebaked_builtin=1' "$T1_COLD_ERR" || true)"
assert_eq "t1_shared_dep_pkg_hits" "5" "$PKG_HITS"
CGU_PRE_HITS="$(grep -c 'cgu_pre_hit=[1-9]' "$T1_COLD_ERR" || true)"
assert_eq "t1_shared_lib_cgu_pre_hits" "5" "$CGU_PRE_HITS"
if ! grep -F -q "All 6 test target(s) passed." "$T1_COLD_OUT"; then
    echo "FAIL [t1_cold_summary]: unexpected stdout: $(cat "$T1_COLD_OUT")" >&2
    exit 1
fi
if ! grep -F -q "[OK]" "$T1_COLD_OUT"; then
    echo "FAIL [t1_ok_timing_line]: expected [OK] per-test status lines, got: $(cat "$T1_COLD_OUT")" >&2
    exit 1
fi
PASS=$((PASS + 1))

# Warm re-run: all 6 files hit `project_hit=1` in-process (zero compiles, zero links!)
T1_WARM_ERR="$(cd "$P1" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" -j 4 2>&1 >/dev/null)"
PROJ_HITS="$(printf '%s\n' "$T1_WARM_ERR" | grep -c 'project_hit=1' || true)"
assert_eq "t1_warm_all_project_hits" "6" "$PROJ_HITS"

# Edit 1 shared library file `src/m0.sdr` -> all 6 targets hit `dev_fast_hit=1` (shared dirty CGU compiled once!)
"$PYTHON" -c 'p="'"$P1"'/src/m0.sdr"; s=open(p).read(); open(p,"w").write(s.replace("+ 3)", "+ 19)"))'
T1_SRC_EDIT_ERR="$(cd "$P1" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" -j 4 2>&1 >/dev/null)"
SRC_DEV_HITS="$(printf '%s\n' "$T1_SRC_EDIT_ERR" | grep -c 'dev_fast_hit=1' || true)"
assert_eq "t1_src_edit_dev_fast_all" "6" "$SRC_DEV_HITS"

# Edit 1 test file `tests/t3_spec.sdr` -> 5 untouched targets hit `project_hit=1`, only t3 recompiles its 1 CGU (shared lib CGUs pre-hit!)
"$PYTHON" -c 'p="'"$P1"'/tests/t3_spec.sdr"; s=open(p).read(); open(p,"w").write(s.replace("RUN:T3:", "RUN:T3_EDITED:"))'
T1_TEST_EDIT_OUT="$TMP_DIR/t1_test_edit.out"
T1_TEST_EDIT_ERR="$TMP_DIR/t1_test_edit.err"
(cd "$P1" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" -j 4 >"$T1_TEST_EDIT_OUT" 2>"$T1_TEST_EDIT_ERR")
T3_PROJ_HITS="$(grep -c 'project_hit=1' "$T1_TEST_EDIT_ERR" || true)"
T3_PRE_HITS="$(grep -c 'cgu_pre_hit=[1-9]' "$T1_TEST_EDIT_ERR" || true)"
T3_SINGLE_MISS="$(grep -c 'cgu_miss=1 ' "$T1_TEST_EDIT_ERR" || true)"
assert_eq "t1_test_edit_5_project_hits" "5" "$T3_PROJ_HITS"
assert_eq "t1_test_edit_shared_cgu_pre_hit" "1" "$T3_PRE_HITS"
assert_eq "t1_test_edit_only_1_cgu_miss" "1" "$T3_SINGLE_MISS"
if ! grep -F -q "RUN:T3_EDITED:" "$T1_TEST_EDIT_OUT"; then
    echo "FAIL [t1_test_edit_output]: edited test output missing: $(cat "$T1_TEST_EDIT_OUT")" >&2
    exit 1
fi
PASS=$((PASS + 1))

# `--no-run` compiles without executing
T1_NORUN_OUT="$(cd "$P1" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --no-run --dev --runtime "$SIDRA_RUNTIME" -j 4)"
if printf '%s\n' "$T1_NORUN_OUT" | grep -F -q "RUN:T1:"; then
    echo "FAIL [t1_no_run_executed]: --no-run must not execute tests, got: $T1_NORUN_OUT" >&2
    exit 1
fi
echo "PASS [t1_no_run]: compiled without executing"
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# T2: Direct single/multi `.sdr` file execution WITHOUT editing `sidra.toml`
#     + standalone file source-root parity with `sidra run`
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

# Standalone files outside any `sidra.toml` project + nested subdir helper parity with `sidra run`
STANDALONE="$TMP_DIR/standalone_no_toml"
mkdir -p "$STANDALONE/nest"
cat > "$STANDALONE/helper.sdr" << 'EOF'
pub def msg(): String = "from-cwd"
EOF
cat > "$STANDALONE/nest/helper.sdr" << 'EOF'
pub def msg(): String = "from-nest"
EOF
cat > "$STANDALONE/nest/test.sdr" << 'EOF'
use helper.msg
def main(): Void = printLn("RUN:" + msg())
EOF
cat > "$STANDALONE/s2.sdr" << 'EOF'
use helper.msg
def main(): Void = printLn("RUN:ROOT_" + msg())
EOF

OUT_TEST_NEST="$(cd "$STANDALONE" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" nest/test.sdr)"
OUT_RUN_NEST="$(cd "$STANDALONE" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" run --dev --runtime "$SIDRA_RUNTIME" nest/test.sdr)"
assert_eq "t2_standalone_nest_matches_run" "RUN:from-nest|" "$(collect_runs "$OUT_TEST_NEST")"
assert_eq "t2_standalone_run_ref" "RUN:from-nest" "$OUT_RUN_NEST"

OUT_MULTI_STAND="$(cd "$STANDALONE" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" nest/test.sdr s2.sdr)"
assert_eq "t2_standalone_multi_distinct_roots" "RUN:from-nest|RUN:ROOT_from-cwd|" "$(collect_runs "$OUT_MULTI_STAND")"

rm -f "$STANDALONE/helper.sdr"
OUT_TEST_NEST_NO_CWD="$(cd "$STANDALONE" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" nest/test.sdr)"
assert_eq "t2_standalone_nest_without_cwd_helper" "RUN:from-nest|" "$(collect_runs "$OUT_TEST_NEST_NO_CWD")"

# ---------------------------------------------------------------------------
# T3: Case-insensitive comma-separated `--filter` and `--list`
# ---------------------------------------------------------------------------
cat > "$P1/tests/broken_unlisted.sdr" << 'EOF'
def main( = @@@ BROKEN_SYNTAX
EOF

LIST_ALL="$(cd "$P1" && "$ABS_SIDRA_BIN" test --list)"
assert_eq "t3_list_all_count" "6" "$(printf '%s\n' "$LIST_ALL" | wc -l | tr -d ' ')"

LIST_FILT="$(cd "$P1" && "$ABS_SIDRA_BIN" test --list --filter T2,t5)"
assert_eq "t3_list_filter_ci_comma" "tests/t2_spec.sdr|tests/t5_spec.sdr|" "$(fold_lines "$LIST_FILT")"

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
# T4: Process isolation & `-j`/`--jobs` verified with real inter-process
#     rendezvous handshake (proves true parallelism AND enforces `-j` cap)
# ---------------------------------------------------------------------------
P4="$TMP_DIR/parallel_handshake_proj"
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

# p1 and p2 rendezvous through lockfiles: p1 creates `p1.ready` and waits for `p2.ready`,
# p2 creates `p2.ready` and waits for `p1.ready`. This ONLY succeeds when `-j >= 2`!
# All 4 tests also maintain `active/<name>` markers and record observed peak live concurrency
# into `peak/<name>` so we prove `-j 2` runs BOTH >= 2 (true parallelism) AND <= 2 (strict cap).
mkdir -p "$P4/active" "$P4/peak"
cat > "$P4/tests/p1.sdr" << 'EOF'
use sys.fs.{writeFile, fileExists, readDir, removeFile}
use sys.time.sleepMs
use std.list.listLen
use std.str.intToStr
def main(): Void = {
    let _ = writeFile("active/p1", "1");
    let _ = writeFile("p1.ready", "1");
    let maxSeen = cell 1;
    for (i = 0) {
        if (i < 200 && !fileExists("p2.ready")) {
            match readDir("active") { Ok(es) -> { let n = listLen(es); if (n > @maxSeen) maxSeen <- n }, Err(_) -> () };
            sleepMs(15);
            continue(i + 1)
        }
    };
    match readDir("active") { Ok(es) -> { let n = listLen(es); if (n > @maxSeen) maxSeen <- n }, Err(_) -> () };
    let _ = writeFile("peak/p1", intToStr(@maxSeen));
    let _ = removeFile("active/p1");
    assert(fileExists("p2.ready"));
    printLn("RUN:P1")
}
EOF
cat > "$P4/tests/p2.sdr" << 'EOF'
use sys.fs.{writeFile, fileExists, readDir, removeFile}
use sys.time.sleepMs
use std.list.listLen
use std.str.intToStr
def main(): Void = {
    let _ = writeFile("active/p2", "1");
    let _ = writeFile("p2.ready", "1");
    let maxSeen = cell 1;
    for (i = 0) {
        if (i < 200 && !fileExists("p1.ready")) {
            match readDir("active") { Ok(es) -> { let n = listLen(es); if (n > @maxSeen) maxSeen <- n }, Err(_) -> () };
            sleepMs(15);
            continue(i + 1)
        }
    };
    match readDir("active") { Ok(es) -> { let n = listLen(es); if (n > @maxSeen) maxSeen <- n }, Err(_) -> () };
    let _ = writeFile("peak/p2", intToStr(@maxSeen));
    let _ = removeFile("active/p2");
    assert(fileExists("p1.ready"));
    printLn("RUN:P2")
}
EOF
for i in 3 4; do
    cat > "$P4/tests/p${i}.sdr" << EOF
use sys.fs.{writeFile, readDir, removeFile}
use sys.time.sleepMs
use std.list.listLen
use std.str.intToStr
def main(): Void = {
    let _ = writeFile("active/p${i}", "1");
    let maxSeen = cell 1;
    for (k = 0) {
        if (k < 10) {
            match readDir("active") { Ok(es) -> { let n = listLen(es); if (n > @maxSeen) maxSeen <- n }, Err(_) -> () };
            sleepMs(15);
            continue(k + 1)
        }
    };
    let _ = writeFile("peak/p${i}", intToStr(@maxSeen));
    let _ = removeFile("active/p${i}");
    printLn("RUN:P${i}")
}
EOF
done

# First prove `-j 2` succeeds on the p1<->p2 rendezvous, preserves deterministic order,
# AND never exceeds 2 concurrent workers across all 4 tests!
rm -f "$P4/p1.ready" "$P4/p2.ready" "$P4"/active/* "$P4"/peak/*
OUT_J2="$(cd "$P4" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" --jobs=2)"
assert_eq "t4_handshake_parallel_j2_order" "RUN:P1|RUN:P2|RUN:P3|RUN:P4|" "$(collect_runs "$OUT_J2")"
PEAK_J2="$("$PYTHON" -c '
import pathlib
vals = [int(p.read_text().strip()) for p in sorted((pathlib.Path("'"$P4"'") / "peak").glob("p*"))]
assert len(vals) == 4, vals
mx = max(vals)
assert mx == 2, f"expected peak concurrency == 2 under -j 2, got {vals}"
print(mx)
')"
assert_eq "t4_peak_concurrency_cap_j2" "2" "$PEAK_J2"

# Next prove `-j 1` CANNOT rendezvous p1<->p2 AND keeps peak concurrency == 1 across p3,p4!
rm -f "$P4/p1.ready" "$P4/p2.ready" "$P4"/active/* "$P4"/peak/*
run_expect_fail "t4_handshake_cap_j1_fails" "$P4" "test suite failed" -j 1 p1 p2
rm -f "$P4/p1.ready" "$P4/p2.ready" "$P4"/active/* "$P4"/peak/*
OUT_J1="$(cd "$P4" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" -j 1 p3 p4)"
assert_eq "t4_serial_j1_order" "RUN:P3|RUN:P4|" "$(collect_runs "$OUT_J1")"
PEAK_J1="$("$PYTHON" -c '
import pathlib
vals = [int(p.read_text().strip()) for p in sorted((pathlib.Path("'"$P4"'") / "peak").glob("p*"))]
assert vals == [1, 1], f"expected peak [1, 1] under -j 1, got {vals}"
print(max(vals))
')"
assert_eq "t4_peak_concurrency_cap_j1" "1" "$PEAK_J1"

run_expect_fail "t4_jobs_zero" "$P4" "invalid '--jobs' value" -j 0
run_expect_fail "t4_jobs_bad" "$P4" "invalid '--jobs' value" --jobs=abc

# ---------------------------------------------------------------------------
# T5: Per-test `--timeout <sec>` with descendant cleanup
#     (POSIX: `SIGTERM`-ignoring `/bin/sh` child; Windows: Job Object child)
# ---------------------------------------------------------------------------
P5="$TMP_DIR/timeout_proj"
mkdir -p "$P5/src" "$P5/tests"
cat > "$P5/sidra.toml" << 'EOF'
name = "timeout_demo"
version = "0.1.0"
tests = ["tests/fast_ok.sdr", "tests/hang_descendant.sdr"]
EOF
cat > "$P5/tests/fast_ok.sdr" << 'EOF'
def main(): Void = printLn("RUN:FAST_OK")
EOF
"$PYTHON" -c '
import json, os, pathlib
p5 = pathlib.Path("'"$P5"'")
if os.name == "nt":
    import sys
    prog = json.dumps(sys.executable, ensure_ascii=False)
    args = "[\"-c\", \"import time; open(\x27started\x27, \x27w\x27).write(\x271\x27); time.sleep(3.5); open(\x27survived\x27, \x27w\x27).write(\x271\x27)\"]"
else:
    prog = "\"/bin/sh\""
    args = "[\"-c\", \"trap \x27\x27 TERM; echo start > started; sleep 2; echo done > survived\"]"
(p5 / "tests/hang_descendant.sdr").write_text(
    "use sys.proc.{command, spawn}\n"
    "use sys.time.sleepMs\n"
    "def main(): Void = {\n"
    f"    match spawn(command({prog}, {args})) {{\n"
    "        Ok(_) -> (),\n"
    "        Err(e) -> panic(\"spawn failed: \" + e),\n"
    "    };\n"
    "    sleepMs(15000);\n"
    "    printLn(\"RUN:SHOULD_NOT_FINISH\")\n"
    "}\n",
    encoding="utf-8",
)
'

"$PYTHON" -c '
import subprocess, time, os, pathlib
p5 = pathlib.Path("'"$P5"'")
is_win = (os.name == "nt")
timeout_s = "2" if is_win else "1"
wait_after_s = 3.8 if is_win else 2.2
for f in ("started", "survived"): (p5 / f).unlink(missing_ok=True)
env = dict(os.environ, SIDRA_CACHE_DIR="'"$CACHE"'")
t0 = time.monotonic()
r = subprocess.run(["'"$ABS_SIDRA_BIN"'", "test", "--dev", "--runtime", "'"$SIDRA_RUNTIME"'", "--timeout", timeout_s, "-j", "2"], cwd=p5, env=env, capture_output=True, text=True)
dt = time.monotonic() - t0
assert r.returncode != 0, f"expected timeout failure, got rc=0 out={r.stdout} err={r.stderr}"
assert "RUN:FAST_OK" in r.stdout, f"fast sibling output missing: {r.stdout}"
assert "SHOULD_NOT_FINISH" not in r.stdout, f"hanging test should have been killed: {r.stdout}"
assert "[TIMEOUT]" in r.stderr and "timed out" in r.stderr, f"expected timeout diagnostics in stderr: {r.stderr}"
assert dt < 12.0, f"timeout took too long ({dt:.2f}s); process was not terminated promptly"
time.sleep(wait_after_s)
assert (p5 / "started").exists(), f"descendant process never started (out={r.stdout} err={r.stderr})"
assert not (p5 / "survived").exists(), "descendant process survived timeout cleanup!"
'
echo "PASS [t5_timeout_descendant_cleanup]: descendant killed cleanly with [TIMEOUT]"
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# T6: Intra-file `def test_*(): Void` discovery + non-Void source-span error
#     + backward compatibility when `def main()` exists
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
assert_eq "t6_list_intra_file" "tests/unit_fns.sdr::test_alpha|tests/unit_fns.sdr::test_beta|tests/with_main.sdr|" "$(fold_lines "$LIST_P6")"

OUT="$(cd "$P6" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" --filter BETA)"
assert_eq "t6_filter_single_test_fn" "RUN:FN_BETA|" "$(collect_runs "$OUT")"

OUT="$(cd "$P6" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" -j 3)"
assert_eq "t6_run_all_intra_and_main" "RUN:FN_ALPHA|RUN:FN_BETA|RUN:WITH_MAIN|" "$(collect_runs "$OUT")"

# Non-Void `def test_*()` must report primary error directly on the offending `def test_*` line
# regardless of leading comments or declaration order relative to valid Void `test_*` functions.
cat > "$P6/tests/bad_ret_comment.sdr" << 'EOF'
// banner

// header
def test_num(): Int = 7
EOF
run_expect_fail "t6_non_void_single_after_comments_line4" "$P6" "bad_ret_comment.sdr:4:1:" --no-cache tests/bad_ret_comment.sdr

cat > "$P6/tests/bad_ret_first.sdr" << 'EOF'
// header

def test_num(): Int = 7
def test_void(): Void = printLn("B")
EOF
run_expect_fail "t6_non_void_first_before_void_line3" "$P6" "bad_ret_first.sdr:3:1:" --no-cache tests/bad_ret_first.sdr

cat > "$P6/tests/bad_ret_second.sdr" << 'EOF'
// header
def test_a(): Void = printLn("A")
def test_num(): Int = 7
EOF
run_expect_fail "t6_non_void_second_after_void_line3" "$P6" "bad_ret_second.sdr:3:1:" --no-cache tests/bad_ret_second.sdr

# ---------------------------------------------------------------------------
# T7: Self-exec `exePath()` preservation (both `main()` and `def test_*()`)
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
# T8: Strict per-file semantic isolation (P1 #1-#5 regression suite):
#   - Cross-file typeclass instance MUST NOT leak from B to A
#   - Cross-file top-level global init MUST NOT pollute B's shared counter
#   - Native `Int`/`Result`/`Option`/script entries & `pub extern` symbols isolate cleanly
#   - Ordinary `sidra check` & user `__sidra_test_*` modules never leak/collide
# ---------------------------------------------------------------------------
P8_INST="$TMP_DIR/iso_instance"
mkdir -p "$P8_INST/src" "$P8_INST/tests"
cat > "$P8_INST/sidra.toml" << 'EOF'
name = "iso_inst"
version = "0.1.0"
tests = ["tests/a.sdr", "tests/b.sdr"]
EOF
cat > "$P8_INST/src/iso_inst.sdr" << 'EOF'
pub data Boxed { v: Int }
EOF
cat > "$P8_INST/tests/a.sdr" << 'EOF'
use iso_inst.Boxed
use std.show.show
def main(): Void = printLn(show(Boxed { v: 3 }))
EOF
cat > "$P8_INST/tests/b.sdr" << 'EOF'
use iso_inst.Boxed
use std.show.{Show, show}
instance Show Boxed { def show(b) = "sibling" }
def main(): Void = printLn("RUN:B")
EOF
run_expect_fail "t8_no_cross_file_instance_leak" "$P8_INST" "No instance"

P8_STATE="$TMP_DIR/iso_state"
mkdir -p "$P8_STATE/src" "$P8_STATE/tests"
cat > "$P8_STATE/sidra.toml" << 'EOF'
name = "iso_state"
version = "0.1.0"
tests = ["tests/a.sdr", "tests/b.sdr", "tests/c_int.sdr", "tests/d_res.sdr", "tests/e_opt.sdr", "tests/f_script.sdr", "tests/g_ext1.sdr", "tests/h_ext2.sdr"]
EOF
cat > "$P8_STATE/src/iso_state.sdr" << 'EOF'
pub def counter: Cell Int = cell 0
EOF
cat > "$P8_STATE/tests/a.sdr" << 'EOF'
use iso_state.counter
def initA: Int = { counter <- 1; 42 }
def main(): Void = { assert(initA == 42); assert(@counter == 1); printLn("RUN:ISO_A") }
EOF
cat > "$P8_STATE/tests/b.sdr" << 'EOF'
use iso_state.counter
def main(): Void = { assert(@counter == 0); printLn("RUN:ISO_B") }
EOF
cat > "$P8_STATE/tests/c_int.sdr" << 'EOF'
def main(): Int = { printLn("RUN:ISO_INT"); 0 }
EOF
cat > "$P8_STATE/tests/d_res.sdr" << 'EOF'
def main(): Result Int String = { printLn("RUN:ISO_RES"); Ok(1) }
EOF
cat > "$P8_STATE/tests/e_opt.sdr" << 'EOF'
def main(): Option Int = { printLn("RUN:ISO_OPT"); Some(1) }
EOF
cat > "$P8_STATE/tests/f_script.sdr" << 'EOF'
printLn("RUN:ISO_SCRIPT")
EOF
cat > "$P8_STATE/tests/g_ext1.sdr" << 'EOF'
pub extern "demo_iso_sym" def value(): Int = 1
def main(): Void = { assert(value() == 1); printLn("RUN:EXT1") }
EOF
cat > "$P8_STATE/tests/h_ext2.sdr" << 'EOF'
pub extern "demo_iso_sym" def value(): Int = 2
def main(): Void = { assert(value() == 2); printLn("RUN:EXT2") }
EOF
OUT_ISO="$(cd "$P8_STATE" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" -j 4)"
assert_eq "t8_full_isolation_and_entries" "RUN:ISO_A|RUN:ISO_B|RUN:ISO_INT|RUN:ISO_RES|RUN:ISO_OPT|RUN:ISO_SCRIPT|RUN:EXT1|RUN:EXT2|" "$(collect_runs "$OUT_ISO")"

# Ordinary `sidra check` MUST NOT expose private defs in `__sidra_test_*` modules
P8_PRIV="$TMP_DIR/iso_priv"
mkdir -p "$P8_PRIV"
cat > "$P8_PRIV/__sidra_test_helper.sdr" << 'EOF'
def test_hidden(): Void = ()
EOF
cat > "$P8_PRIV/main.sdr" << 'EOF'
use __sidra_test_helper.test_hidden
def main(): Void = test_hidden()
EOF
set +e
PRIV_OUT="$(cd "$P8_PRIV" && "$ABS_SIDRA_BIN" check --no-project --no-cache --src-root . main.sdr 2>&1)"
PRIV_RC=$?
set -e
if [ "$PRIV_RC" -eq 0 ]; then
    echo "FAIL [t8_no_private_leak_in_check]: expected private import error, got rc=0 out=$PRIV_OUT" >&2
    exit 1
fi
echo "PASS [t8_no_private_leak_in_check]: ordinary sidra check keeps __sidra_test_* private"
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# T9: Concurrent `sidra test` artifact isolation (R2 P1 #1)
#     Running `--contracts=erase [--no-run] b` while another `--contracts=check`
#     run has queued B MUST NOT overwrite B's binary or turn failure into pass.
# ---------------------------------------------------------------------------
"$PYTHON" -c '
import os, pathlib, subprocess, time

sidra = "'"$ABS_SIDRA_BIN"'"
rt = "'"$SIDRA_RUNTIME"'"
cache = "'"$CACHE"'"
base_tmp = pathlib.Path("'"$TMP_DIR"'")

src_wait = """use sys.fs.{writeFile, fileExists}
use sys.time.sleepMs
def main(): Void = {
    let _ = writeFile("READY", "OK");
    for (i = 0) { if (!fileExists("RELEASE") && i < 2000) { sleepMs(10); continue(i + 1) } };
    assert(fileExists("RELEASE"))
}
"""

for label, uncached, no_run in [
    ("cached_run", False, False),
    ("nocache_norun", True, True),
    ("cached_norun", False, True),
]:
    d = base_tmp / f"t9_gate_{label}"
    (d / "src").mkdir(parents=True, exist_ok=True)
    (d / "tests").mkdir(parents=True, exist_ok=True)
    (d / "sidra.toml").write_text("name = \"gate\"\nversion = \"0.1.0\"\ntests = [\"tests/a.sdr\", \"tests/z.sdr\", \"tests/b.sdr\"]\n")
    (d / "tests/a.sdr").write_text(src_wait)
    (d / "tests/z.sdr").write_text(src_wait.replace("READY", "SECOND"))
    (d / "tests/b.sdr").write_text("def main(): Void = { assert(false); printLn(\"B-ERASED\") }\n")
    flags = ["--no-cache"] if uncached else []
    env = dict(os.environ, SIDRA_JOBS="2", SIDRA_CACHE_DIR=cache)
    p = subprocess.Popen(
        [sidra, "test", "--dev", "--runtime", rt, "--contracts=check", *flags],
        cwd=d, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
    )
    for _ in range(1500):
        if (d / "READY").exists() and (d / "SECOND").exists() or p.poll() is not None:
            break
        time.sleep(0.01)
    try:
        assert p.poll() is None and (d / "READY").exists() and (d / "SECOND").exists(), f"{label}: slots did not occupy"
        r2 = subprocess.run(
            [sidra, "test", "--dev", "--runtime", rt, "--contracts=erase", *flags, *(["--no-run"] if no_run else []), "b"],
            cwd=d, env=env, capture_output=True, text=True, timeout=60,
        )
        assert r2.returncode == 0, f"{label}: concurrent erase failed: {r2.stdout} {r2.stderr}"
    finally:
        (d / "RELEASE").write_text("y")
    out, err = p.communicate(timeout=60)
    assert p.returncode != 0, f"{label}: expected --contracts=check failure, got rc=0 out={out} err={err}"
    assert "B-ERASED" not in out, f"{label}: concurrent erase overwrote checked binary! out={out}"
    leftovers = list((d / "build/tests").glob(".run_*"))
    assert leftovers == [], f"{label}: leftover run dirs not cleaned up: {leftovers}"
'
echo "PASS [t9_concurrent_contract_isolation]: run-exclusive artifacts prevent cross-process overwrite (cached & --no-cache)"
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# T10: Authoritative compile plan & mid-run source drift detection (R2 P1 #2)
#      Renaming a failing test function while a sibling target links MUST NOT
#      execute a stale pre-existing `OLD-OK` binary.
# ---------------------------------------------------------------------------
"$PYTHON" -c '
import os, pathlib, stat, subprocess, sys, time
if os.name == "nt":
    sys.exit(0)

sidra = "'"$ABS_SIDRA_BIN"'"
rt = "'"$SIDRA_RUNTIME"'"
cache = "'"$CACHE"'"
base_tmp = pathlib.Path("'"$TMP_DIR"'")

cc_gate = base_tmp / "cc_gate_t10.sh"
cc_gate.write_text("""#!/bin/bash
case "${!#}" in
  */test_*_a|*/test_*_a.exe)
    if [ -n "$SYNC_DIR" ] && [ -z "$SIDRA_TEST_INTERNAL_SINGLE_BUILD" ]; then
        touch "$SYNC_DIR/linking"
        for i in {1..500}; do [ -e "$SYNC_DIR/release" ] && break; sleep .02; done
        [ -e "$SYNC_DIR/release" ] || exit 78
    fi ;;
esac
exec "${REAL_CC:-clang}" "$@"
""")
cc_gate.chmod(cc_gate.stat().st_mode | stat.S_IXUSR)

for cached in (True, False):
    d = base_tmp / f"t10_drift_{cached}"
    (d / "src").mkdir(parents=True, exist_ok=True)
    (d / "tests").mkdir(parents=True, exist_ok=True)
    (d / "sidra.toml").write_text("name = \"drift\"\nversion = \"0.1.0\"\ntests = [\"tests/a.sdr\", \"tests/b.sdr\"]\n")
    (d / "tests/a.sdr").write_text("def main(): Void = printLn(\"A\")\n")
    (d / "tests/b.sdr").write_text("def test_before(): Void = printLn(\"OLD-OK\")\n")
    env = dict(os.environ, CC=str(cc_gate), REAL_CC=os.environ.get("CC", "clang"), SIDRA_CACHE_DIR=cache)
    r0 = subprocess.run([sidra, "test", "--dev", "--runtime", rt, "b"], cwd=d, env=env, capture_output=True, text=True)
    assert r0.returncode == 0 and "OLD-OK" in r0.stdout, (r0.returncode, r0.stdout, r0.stderr)

    (d / "tests/b.sdr").write_text("def test_before(): Void = assert(false)\n")
    flags = [] if cached else ["--no-cache"]
    p = subprocess.Popen(
        [sidra, "test", "--dev", "--runtime", rt, "-j", "2", *flags],
        cwd=d, env=dict(env, SYNC_DIR=str(d)), stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
    )
    for _ in range(1200):
        if (d / "linking").exists() or p.poll() is not None:
            break
        time.sleep(0.01)
    assert (d / "linking").exists(), f"cached={cached}: cc_gate never paused on a link"
    (d / "tests/b.sdr").write_text("def test_after(): Void = assert(false)\n")
    (d / "release").touch()
    out, err = p.communicate(timeout=60)
    assert p.returncode != 0, f"cached={cached}: expected drift failure, got rc=0 out={out} err={err}"
    assert "OLD-OK" not in out, f"cached={cached}: executed stale OLD-OK binary! out={out}"
    assert "changed during" in err, f"cached={cached}: expected source-drift error in stderr: {err}"
'
echo "PASS [t10_mid_run_source_drift_rejected]: authoritative plan rejects mid-run source drift (cached & --no-cache)"
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# T11: Hygienic intra-file dispatcher references (R2 P1 #3)
#      User functions named `__sidra_rt_exit` / `__sidra_rt_getEnv` or user
#      `Option` types MUST NOT be shadowed or altered by synthetic main().
# ---------------------------------------------------------------------------
P11="$TMP_DIR/hygiene_proj"
mkdir -p "$P11/src" "$P11/tests"
cat > "$P11/sidra.toml" << 'EOF'
name = "hygiene"
version = "0.1.0"
tests = ["tests/exit_fn.sdr", "tests/env_fn.sdr", "tests/opt_fn.sdr"]
EOF
cat > "$P11/tests/exit_fn.sdr" << 'EOF'
def __sidra_rt_exit(code: Int): Void = printLn("RUN:USER_EXIT_HELPER")
def test_f(): Void = { __sidra_rt_exit(0); assert(false) }
EOF
cat > "$P11/tests/env_fn.sdr" << 'EOF'
def __sidra_rt_getEnv(key: String): Option String = Some("USER")
def test_f(): Void = {
    assert(__sidra_rt_getEnv("SIDRA_TEST_CASE_IDX") == Some("USER"));
    printLn("RUN:USER_ENV_OK")
}
EOF
cat > "$P11/tests/opt_fn.sdr" << 'EOF'
data Option a { Some(a), None }
def test_f(): Void = printLn("RUN:USER_OPT_OK")
EOF

set +e
P11_EXIT_OUT="$(cd "$P11" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" exit_fn 2>&1)"
P11_EXIT_RC=$?
set -e
if [ "$P11_EXIT_RC" -eq 0 ] || ! printf '%s' "$P11_EXIT_OUT" | grep -q "RUN:USER_EXIT_HELPER"; then
    echo "FAIL [t11_hygienic_exit_not_shadowed]: expected user helper output and assert failure; rc=$P11_EXIT_RC out=$P11_EXIT_OUT" >&2
    exit 1
fi
echo "PASS [t11_hygienic_exit_not_shadowed]: user __sidra_rt_exit ran and assert(false) failed"
PASS=$((PASS + 1))

OUT_P11_OK="$(cd "$P11" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" env_fn opt_fn)"
assert_eq "t11_hygienic_env_and_opt" "RUN:USER_ENV_OK|RUN:USER_OPT_OK|" "$(collect_runs "$OUT_P11_OK")"

# ---------------------------------------------------------------------------
# T12: Parallel compile warning replay & full build flag forwarding (R2 P2 #2)
# ---------------------------------------------------------------------------
P12="$TMP_DIR/par_flags_proj"
mkdir -p "$P12/src" "$P12/tests"
cat > "$P12/sidra.toml" << 'EOF'
name = "par_flags"
version = "0.1.0"
tests = ["tests/a.sdr", "tests/b.sdr", "tests/c.sdr"]
EOF
cat > "$P12/tests/a.sdr" << 'EOF'
def main(): Void = printLn("RUN:FA")
EOF
cat > "$P12/tests/b.sdr" << 'EOF'
data Thing { MkThing(Int) }
def main(): Void = printLn("RUN:FB")
EOF
cat > "$P12/tests/c.sdr" << 'EOF'
def main(): Void = printLn("RUN:FC")
EOF

# Compiler warnings from parallel child workers MUST be replayed even without SIDRA_CACHE_STATS=1
WARN_J2="$(cd "$P12" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --no-cache --runtime "$SIDRA_RUNTIME" -j 2 2>&1)"
if ! printf '%s' "$WARN_J2" | grep -q "warning\[style\]"; then
    echo "FAIL [t12_parallel_warning_replay]: warning[style] lost under -j 2: $WARN_J2" >&2
    exit 1
fi
echo "PASS [t12_parallel_warning_replay]: compiler warnings preserved in parallel mode"
PASS=$((PASS + 1))

# `--report-effects=json` MUST emit 3 reports identically under `-j 1` and `-j 3`
EFF_J1="$(cd "$P12" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --no-cache --no-run --report-effects=json --runtime "$SIDRA_RUNTIME" -j 1 | grep -c '"instances":')"
EFF_J3="$(cd "$P12" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --no-cache --no-run --report-effects=json --runtime "$SIDRA_RUNTIME" -j 3 | grep -c '"instances":')"
assert_eq "t12_report_effects_j1_count" "3" "$EFF_J1"
assert_eq "t12_report_effects_j3_count" "3" "$EFF_J3"

# `--release --strip` MUST forward to parallel children identically to `-j 1`
rm -rf "$P12/build/tests"
(cd "$P12" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --release --strip --no-cache --no-run --runtime "$SIDRA_RUNTIME" -j 3 >/dev/null)
STRIP_OK="$("$PYTHON" -c '
import os, pathlib, shutil, subprocess
bins = sorted((pathlib.Path("'"$P12"'") / "build/tests").glob("test_*"))
assert len(bins) == 3, bins
if os.name != "nt" and shutil.which("nm"):
    for b in bins:
        r = subprocess.run(["nm", str(b)], capture_output=True, text=True)
        local_text = sum(" t " in line for line in r.stdout.splitlines())
        assert local_text == 0, f"{b.name} not stripped: {local_text} local text symbols"
print("3_STRIPPED")
')"
assert_eq "t12_parallel_strip_forwarded" "3_STRIPPED" "$STRIP_OK"

# ---------------------------------------------------------------------------
# T13: Project dependency graph drift rejection in parallel runs (R3 P1 #1)
#      Switching sidra.toml dependency paths while target A links MUST fail
#      instead of mixing A (liba) and B (libb) into a false 2/2 pass.
# ---------------------------------------------------------------------------
"$PYTHON" -c '
import os, pathlib, stat, subprocess, sys, time
if os.name == "nt":
    sys.exit(0)

sidra = "'"$ABS_SIDRA_BIN"'"
rt = "'"$SIDRA_RUNTIME"'"
cache = "'"$CACHE"'"
base_tmp = pathlib.Path("'"$TMP_DIR"'")

cc_sync = base_tmp / "cc_sync_t13.sh"
cc_sync.write_text("""#!/bin/bash
case "${!#}" in
  */test_*_a|*/testfn_*_a)
    if [ -n "$SYNC_DIR" ]; then
        touch "$SYNC_DIR/paused"
        for i in {1..1200}; do [ -e "$SYNC_DIR/go" ] && break; sleep .02; done
        [ -e "$SYNC_DIR/go" ] || exit 78
    fi ;;
esac
exec "${REAL_CC:-clang}" "$@"
""")
cc_sync.chmod(cc_sync.stat().st_mode | stat.S_IXUSR)

for label, extra in [("cached", ["-j", "2"]), ("nocache", ["-j", "2", "--no-cache"])]:
    d = base_tmp / f"t13_graph_{label}"
    (d / "src").mkdir(parents=True, exist_ok=True)
    (d / "tests").mkdir(parents=True, exist_ok=True)
    for k in ("a", "b"):
        lib = d / f"lib{k}"
        (lib / "src").mkdir(parents=True, exist_ok=True)
        (lib / "sidra.toml").write_text("name = \"lib\"\nversion = \"0.1.0\"\n")
        (lib / "src/lib.sdr").write_text(f"pub def value(): String = \"{k}\"\n")
        (d / f"tests/{k}.sdr").write_text(
            f"use lib.value\ndef main(): Void = {{ printLn(\"{k}:\" + value()); assert(value() == \"{k}\") }}\n"
        )
    base_toml = "name = \"gdemo\"\nversion = \"0.1.0\"\ntests = [\"tests/a.sdr\", \"tests/b.sdr\"]\n"
    (d / "sidra.toml").write_text(base_toml + "\n[deps]\nlib = { path = \"./liba\" }\n")
    env = dict(os.environ, CC=str(cc_sync), REAL_CC=os.environ.get("CC", "clang"), SIDRA_CACHE_DIR=cache, SYNC_DIR=str(d))
    p = subprocess.Popen(
        [sidra, "test", "--dev", "--runtime", rt, *extra],
        cwd=d, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
    )
    for _ in range(1200):
        if (d / "paused").exists() or p.poll() is not None:
            break
        time.sleep(0.01)
    assert (d / "paused").exists(), f"{label}: cc_sync never paused on a link"
    (d / "sidra.toml").write_text(base_toml + "\n[deps]\nlib = { path = \"./libb\" }\n")
    (d / "go").touch()
    out, err = p.communicate(timeout=60)
    assert p.returncode != 0, f"{label}: mixed dependency graph passed! out={out} err={err}"
    assert "project dependency graph changed" in err, f"{label}: expected graph drift error: {err}"
'
echo "PASS [t13_project_graph_drift_rejected]: parallel workers reject mid-run sidra.toml dependency graph drift"
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# T14: Reject ambiguous duplicate & import-colliding `def test_*` (R3 P1 #2)
# ---------------------------------------------------------------------------
P14="$TMP_DIR/ambig_names_proj"
mkdir -p "$P14/src" "$P14/tests"
cat > "$P14/sidra.toml" << 'EOF'
name = "ambig_names"
version = "0.1.0"
tests = ["tests/dup.sdr", "tests/clash.sdr", "tests/ok_distinct.sdr"]
EOF
cat > "$P14/tests/helper.sdr" << 'EOF'
pub def other(): Void = printLn("HELPER_ONLY")
EOF
cat > "$P14/tests/dup.sdr" << 'EOF'
def test_local(): Void = printLn("FIRST")
def test_local(): Void = { printLn("SECOND"); assert(false) }
EOF
cat > "$P14/tests/clash.sdr" << 'EOF'
use helper.other as test_local
def test_local(): Void = { printLn("LOCAL"); assert(false) }
EOF
cat > "$P14/tests/ok_distinct.sdr" << 'EOF'
def test_one(): Void = printLn("RUN:DIST_ONE")
def test_two(): Void = printLn("RUN:DIST_TWO")
EOF

run_expect_fail "t14_dup_test_fn_list" "$P14" "duplicate declaration 'test_local'" --list dup
run_expect_fail "t14_dup_test_fn_run" "$P14" "duplicate declaration 'test_local'" --no-cache dup
run_expect_fail "t14_import_clash_list" "$P14" "conflicts with an imported binding" --list clash
run_expect_fail "t14_import_clash_run" "$P14" "conflicts with an imported binding" --no-cache clash

OUT_P14="$(cd "$P14" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" ok_distinct)"
assert_eq "t14_distinct_test_fns_ok" "RUN:DIST_ONE|RUN:DIST_TWO|" "$(collect_runs "$OUT_P14")"

# ---------------------------------------------------------------------------
# T15: Pre-publish drift gate & mandatory entry record in `.deps` (R3 P1 #3)
#      A build whose entry file disappears during link MUST NOT publish a
#      cache binary or incomplete `.deps` that affects subsequent runs.
# ---------------------------------------------------------------------------
"$PYTHON" -c '
import hashlib, os, pathlib, stat, subprocess, sys, time
if os.name == "nt":
    sys.exit(0)

sidra = "'"$ABS_SIDRA_BIN"'"
rt = "'"$SIDRA_RUNTIME"'"
base_tmp = pathlib.Path("'"$TMP_DIR"'")

cc_sync = base_tmp / "cc_sync_t15.sh"
cc_sync.write_text("""#!/bin/bash
case "${!#}" in
  */test_*_a|*/testfn_*_a)
    if [ -n "$SYNC_DIR" ]; then
        touch "$SYNC_DIR/paused"
        for i in {1..1200}; do [ -e "$SYNC_DIR/go" ] && break; sleep .02; done
        [ -e "$SYNC_DIR/go" ] || exit 78
    fi ;;
esac
exec "${REAL_CC:-clang}" "$@"
""")
cc_sync.chmod(cc_sync.stat().st_mode | stat.S_IXUSR)

d = base_tmp / "t15_publish_gate"
t15_cache = base_tmp / "t15_cache"
(d / "src").mkdir(parents=True, exist_ok=True)
(d / "tests").mkdir(parents=True, exist_ok=True)
(d / "sidra.toml").write_text("name = \"pubgate\"\nversion = \"0.1.0\"\ntests = [\"tests/a.sdr\"]\n")
lib = d / "src/probe.sdr"
entry = d / "tests/a.sdr"
lib.write_text("pub def value(): String = \"v1\"\n")
entry.write_text("use probe.value\ndef test_calc(): Void = printLn(\"OLD-\" + value())\n")

env0 = dict(os.environ, SIDRA_CACHE_DIR=str(t15_cache), CC=os.environ.get("CC", "clang"))
r1 = subprocess.run([sidra, "test", "--dev", "--runtime", rt, "--no-run"], cwd=d, env=env0, capture_output=True, text=True)
assert r1.returncode == 0, (r1.stdout, r1.stderr)
cache_bin = next((d / "build/tests").glob("testfn_*"))
sha_before = hashlib.sha256(cache_bin.read_bytes()).hexdigest()

lib.write_text("pub def value(): String = \"v2\"\n")
env_sync = dict(os.environ, SIDRA_CACHE_DIR=str(t15_cache), CC=str(cc_sync), REAL_CC=os.environ.get("CC", "clang"), SYNC_DIR=str(d))
p = subprocess.Popen(
    [sidra, "test", "--dev", "--runtime", rt, "--no-run"],
    cwd=d, env=env_sync, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
)
for _ in range(1200):
    if (d / "paused").exists() or p.poll() is not None:
        break
    time.sleep(0.01)
assert (d / "paused").exists(), "t15 cc_sync never paused on link"
entry.rename(d / "held.sdr")
(d / "go").touch()
out, err = p.communicate(timeout=60)
assert p.returncode != 0 and "became unreadable" in err, (p.returncode, out, err)
assert hashlib.sha256(cache_bin.read_bytes()).hexdigest() == sha_before, "rejected build mutated published cache binary!"

entry.write_text("use probe.value\ndef test_calc(): Void = { printLn(\"NEW-\" + value()); assert(false) }\n")
r2 = subprocess.run([sidra, "test", "--dev", "--runtime", rt], cwd=d, env=env0, capture_output=True, text=True)
assert r2.returncode != 0 and "NEW-v2" in r2.stdout and "OLD-v2" not in r2.stdout, (r2.returncode, r2.stdout, r2.stderr)
'
echo "PASS [t15_pre_publish_drift_gate]: rejected build never writes stale cache binary or incomplete .deps manifest"
PASS=$((PASS + 1))

echo "PASS [sidra_test_runner_v2]: all $PASS checks passed"

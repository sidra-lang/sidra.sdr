#!/bin/sh
# Regression suite for `sidra test [--filter <pat> | --filter=<pat>] [targets...]`.
# Verifies:
# - default no-arg full suite run (auto-discovered tests/*.sdr)
# - single & multi [targets...] matching (project-relative, ./, extensionless, basename, stem,
#   tests/-relative, directory, absolute path, subdirectory cwd, deduplication, manifest order)
# - unmatched targets are NEVER compiled or executed (proven with a syntax-broken sibling test)
# - --filter <pat> and --filter=<pat> substring matching on project-relative paths (not parent dirs)
# - combined [targets...] + --filter narrowing and `--` separator
# - explicit non-zero errors on missing targets, zero filter matches, empty patterns, and unknown flags
# - `--filter=<pat>` and `--` compatibility with `sidra test --doc`
set -eu

SIDRA_TEST_PREFIX="sidra_test_filter_args"
. "$(dirname "$0")/lib_llvm_test.sh"

run_test_expect_fail() {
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

# ---------------------------------------------------------------------------
# 1. Manifest project with explicit `tests = [...]`, nested duplicate basenames,
#    and a syntax-broken test target that MUST NOT be compiled when excluded
# ---------------------------------------------------------------------------
PROJ1="$TMP_DIR/proj_anc_sentinel"
mkdir -p "$PROJ1/src" "$PROJ1/tests/nested/a" "$PROJ1/tests/nested/b"

cat > "$PROJ1/sidra.toml" << 'EOF'
name = "filter_demo"
version = "0.1.0"
tests = [
    "tests/alpha_spec.sdr",
    "tests/alpha10_spec.sdr",
    "tests/beta_spec.sdr",
    "tests/nested/a/spec.sdr",
    "tests/nested/b/spec.sdr",
    "tests/broken_compile_fail.sdr",
]
EOF

cat > "$PROJ1/src/lib.sdr" << 'EOF'
/// Adds two integers.
/// ```sidra
/// use std.str.intToStr
/// use filter_demo.lib.add
/// def main(): Void = printLn(intToStr(add(2, 3))) // expect: 5
/// ```
pub def add(a: Int, b: Int): Int = a + b
EOF

cat > "$PROJ1/tests/alpha_spec.sdr" << 'EOF'
def main(): Void = printLn("RUN:ALPHA")
EOF

cat > "$PROJ1/tests/alpha10_spec.sdr" << 'EOF'
def main(): Void = printLn("RUN:ALPHA10")
EOF

cat > "$PROJ1/tests/beta_spec.sdr" << 'EOF'
def main(): Void = printLn("RUN:BETA")
EOF

cat > "$PROJ1/tests/nested/a/spec.sdr" << 'EOF'
def main(): Void = printLn("RUN:NESTED_A")
EOF

cat > "$PROJ1/tests/nested/b/spec.sdr" << 'EOF'
def main(): Void = printLn("RUN:NESTED_B")
EOF

cat > "$PROJ1/tests/broken_compile_fail.sdr" << 'EOF'
def main( = @@@ BROKEN_SYNTAX_MUST_NOT_COMPILE
EOF

collect_runs() {
    printf '%s\n' "$1" | grep '^RUN:' | tr '\n' '|'
}

# 1a. Exact single targets (project-relative, ./, extensionless, basename, stem)
OUT="$(cd "$PROJ1" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/alpha_spec.sdr)"
assert_eq "target_rel_path" "RUN:ALPHA|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ1" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" ./tests/beta_spec.sdr)"
assert_eq "target_dot_slash_path" "RUN:BETA|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ1" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/alpha_spec)"
assert_eq "target_rel_no_ext" "RUN:ALPHA|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ1" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" alpha_spec.sdr)"
assert_eq "target_basename_exact" "RUN:ALPHA|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ1" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" alpha_spec)"
assert_eq "target_stem_exact" "RUN:ALPHA|" "$(collect_runs "$OUT")"

# 1b. Multi-target selection: deduplicated and preserves manifest order
OUT="$(cd "$PROJ1" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" beta_spec alpha_spec tests/alpha_spec.sdr)"
assert_eq "target_multi_dedup_order" "RUN:ALPHA|RUN:BETA|" "$(collect_runs "$OUT")"
if ! printf '%s\n' "$OUT" | grep -F -q "All 2 test target(s) passed."; then
    echo "FAIL [target_multi_summary]: expected 'All 2 test target(s) passed.', got: $OUT" >&2
    exit 1
fi
PASS=$((PASS + 1))

# 1c. Nested directory target & tests/-relative target
OUT="$(cd "$PROJ1" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/nested/a)"
assert_eq "target_dir" "RUN:NESTED_A|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ1" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/nested/a/)"
assert_eq "target_dir_trailing_slash" "RUN:NESTED_A|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ1" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" nested/b/spec.sdr)"
assert_eq "target_tests_rel_path" "RUN:NESTED_B|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ1" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" nested/b/spec)"
assert_eq "target_tests_rel_no_ext" "RUN:NESTED_B|" "$(collect_runs "$OUT")"

# 1d. Absolute path & subdirectory CWD invocations
OUT="$(cd "$PROJ1" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" "$PROJ1/tests/beta_spec.sdr")"
assert_eq "target_abs_path" "RUN:BETA|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ1/src" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/alpha_spec.sdr)"
assert_eq "target_from_subdir_proj_rel" "RUN:ALPHA|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ1/src" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" ../tests/beta_spec.sdr)"
assert_eq "target_from_subdir_dotdot" "RUN:BETA|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ1/tests/nested/a" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" ./spec.sdr)"
assert_eq "target_from_nested_cwd_dot_slash" "RUN:NESTED_A|" "$(collect_runs "$OUT")"

# 1e. `--filter <pat>` & `--filter=<pat>` substring matching (SIDRA_JOBS=1 and SIDRA_JOBS=4)
OUT="$(cd "$PROJ1" && SIDRA_JOBS=1 "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" --filter alpha)"
assert_eq "filter_space_jobs1" "RUN:ALPHA|RUN:ALPHA10|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ1" && SIDRA_JOBS=4 "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" --filter=nested/)"
assert_eq "filter_eq_jobs4" "RUN:NESTED_A|RUN:NESTED_B|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ1" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" --filter=nested/b)"
assert_eq "filter_eq_single" "RUN:NESTED_B|" "$(collect_runs "$OUT")"

# 1f. Combined [targets...] + --filter and `--` end-of-options
OUT="$(cd "$PROJ1" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" spec --filter nested/b)"
assert_eq "combined_target_and_filter" "RUN:NESTED_B|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ1" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" --filter=beta -- tests/alpha_spec.sdr tests/beta_spec.sdr)"
assert_eq "combined_filter_eq_dashdash_targets" "RUN:BETA|" "$(collect_runs "$OUT")"

# 1g. Explicit non-zero errors on missing targets, zero matches, empty patterns, and invalid flags
run_test_expect_fail "err_missing_target" "$PROJ1" "test target not found" tests/does_not_exist.sdr
run_test_expect_fail "err_partial_missing_target" "$PROJ1" "test target not found" alpha_spec tests/does_not_exist.sdr
run_test_expect_fail "err_trailing_slash_on_file" "$PROJ1" "test target not found" tests/alpha_spec.sdr/
run_test_expect_fail "err_empty_target" "$PROJ1" "test target not found" ""
run_test_expect_fail "err_filter_zero_match" "$PROJ1" "no test targets matched filter" --filter nonexistent_pat
run_test_expect_fail "err_filter_eq_zero_match" "$PROJ1" "no test targets matched filter" --filter=nonexistent_pat
run_test_expect_fail "err_filter_parent_dir_not_matched" "$PROJ1" "no test targets matched filter" --filter proj_anc_sentinel
run_test_expect_fail "err_combined_zero_match" "$PROJ1" "no test targets matched filter" alpha_spec --filter beta
run_test_expect_fail "err_filter_missing_arg" "$PROJ1" "Missing pattern after '--filter'" --filter
run_test_expect_fail "err_filter_empty_arg" "$PROJ1" "Empty pattern after '--filter'" --filter ""
run_test_expect_fail "err_filter_eq_empty" "$PROJ1" "Empty pattern after '--filter='" --filter=
run_test_expect_fail "err_unknown_long_flag" "$PROJ1" "Unknown option" --bogus-flag
run_test_expect_fail "err_unknown_short_flag" "$PROJ1" "Unknown option" -z
run_test_expect_fail "err_timeout_without_doc" "$PROJ1" "'--timeout' is only supported with 'sidra test --doc'" --timeout 5000

# 1h. Doctest `--filter=<pat>` and `--` compatibility
DT_OUT="$(cd "$PROJ1" && "$ABS_SIDRA_BIN" test --doc --dev --runtime "$SIDRA_RUNTIME" --filter=add -- src/lib.sdr)"
if ! printf '%s\n' "$DT_OUT" | grep -F -q "1 passed, 0 failed"; then
    echo "FAIL [doctest_filter_eq_dashdash]: unexpected output: $DT_OUT" >&2
    exit 1
fi
echo "PASS [doctest_filter_eq_dashdash]: doctest --filter= and -- passed"
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# 2. Auto-discovered `tests/*.sdr` project (no `tests = [...]` in sidra.toml):
#    verify default no-arg full run AND filtered runs
# ---------------------------------------------------------------------------
PROJ2="$TMP_DIR/auto_disc_tests"
mkdir -p "$PROJ2/src" "$PROJ2/tests"

cat > "$PROJ2/sidra.toml" << 'EOF'
name = "auto_disc_tests"
version = "0.1.0"
EOF

cat > "$PROJ2/src/lib.sdr" << 'EOF'
pub def id(x: Int): Int = x
EOF

cat > "$PROJ2/tests/t1.sdr" << 'EOF'
def main(): Void = printLn("RUN:AUTO_T1")
EOF

cat > "$PROJ2/tests/t2.sdr" << 'EOF'
def main(): Void = printLn("RUN:AUTO_T2")
EOF

OUT="$(cd "$PROJ2" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME")"
assert_eq "auto_full_run" "RUN:AUTO_T1|RUN:AUTO_T2|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ2" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" t2)"
assert_eq "auto_target_stem" "RUN:AUTO_T2|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ2" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" --filter=t1)"
assert_eq "auto_filter_eq" "RUN:AUTO_T1|" "$(collect_runs "$OUT")"

echo "PASS [sidra_test_filter_args]: all $PASS test filter/target checks passed"

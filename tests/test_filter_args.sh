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
run_test_expect_fail "err_timeout_zero" "$PROJ1" "invalid '--timeout' value" --timeout 0
run_test_expect_fail "err_timeout_non_int" "$PROJ1" "invalid '--timeout' value" --timeout abc
OUT="$(cd "$PROJ1" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" --timeout 10 alpha_spec)"
assert_eq "timeout_sec_valid_single" "RUN:ALPHA|" "$(collect_runs "$OUT")"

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

# ---------------------------------------------------------------------------
# 3. P1-1: Strict priority resolution (no cross-basis union across CWD/proj/tests)
# ---------------------------------------------------------------------------
PROJ3="$TMP_DIR/p1_overlap"
mkdir -p "$PROJ3/src" "$PROJ3/tests/tests"
cat > "$PROJ3/sidra.toml" << 'EOF'
name = "p1_overlap"
version = "0.1.0"
tests = ["tests/alpha.sdr", "tests/tests/alpha.sdr"]
EOF
cat > "$PROJ3/tests/alpha.sdr" << 'EOF'
def main(): Void = printLn("RUN:OVERLAP_A")
EOF
cat > "$PROJ3/tests/tests/alpha.sdr" << 'EOF'
def main(): Void = printLn("RUN:OVERLAP_B")
EOF

OUT="$(cd "$PROJ3" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/alpha.sdr)"
assert_eq "p1_1_overlap_exact_only" "RUN:OVERLAP_A|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ3" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/tests/alpha.sdr)"
assert_eq "p1_1_overlap_nested_exact" "RUN:OVERLAP_B|" "$(collect_runs "$OUT")"

run_test_expect_fail "p1_1_overlap_filter_mismatch" "$PROJ3" "no test targets matched filter" tests/alpha.sdr --filter=tests/tests/

# Replace tests/tests/alpha.sdr with syntax error: tests/alpha.sdr must NOT compile it (SIDRA_JOBS=1 and 4)
cat > "$PROJ3/tests/tests/alpha.sdr" << 'EOF'
def main( = @@@ BROKEN_OVERLAP_B
EOF
OUT="$(cd "$PROJ3" && SIDRA_JOBS=1 "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/alpha.sdr)"
assert_eq "p1_1_overlap_broken_jobs1" "RUN:OVERLAP_A|" "$(collect_runs "$OUT")"
OUT="$(cd "$PROJ3" && SIDRA_JOBS=4 "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/alpha.sdr)"
assert_eq "p1_1_overlap_broken_jobs4" "RUN:OVERLAP_A|" "$(collect_runs "$OUT")"

# Twins across root/src/tests: CWD priority from src/ selects only src/cases/a.sdr, never unioning all 3
PROJ3B="$TMP_DIR/p1_twins"
mkdir -p "$PROJ3B/cases" "$PROJ3B/src/cases" "$PROJ3B/tests/cases"
cat > "$PROJ3B/sidra.toml" << 'EOF'
name = "p1_twins"
version = "0.1.0"
tests = ["cases/a.sdr", "src/cases/a.sdr", "tests/cases/a.sdr"]
EOF
cat > "$PROJ3B/cases/a.sdr" << 'EOF'
def main(): Void = printLn("RUN:TWIN_ROOT")
EOF
cat > "$PROJ3B/src/cases/a.sdr" << 'EOF'
def main(): Void = printLn("RUN:TWIN_SRC")
EOF
cat > "$PROJ3B/tests/cases/a.sdr" << 'EOF'
def main(): Void = printLn("RUN:TWIN_TESTS")
EOF

OUT="$(cd "$PROJ3B/src" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" cases/a.sdr)"
assert_eq "p1_1_twins_from_src_cwd_wins" "RUN:TWIN_SRC|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ3B" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" cases/a.sdr)"
assert_eq "p1_1_twins_from_root_proj_wins" "RUN:TWIN_ROOT|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ3B/src" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" ../cases/a.sdr)"
assert_eq "p1_1_twins_from_src_anchored" "RUN:TWIN_ROOT|" "$(collect_runs "$OUT")"

OUT="$(cd "$PROJ3B/src" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/cases/a.sdr)"
assert_eq "p1_1_twins_from_src_tests_path" "RUN:TWIN_TESTS|" "$(collect_runs "$OUT")"

# ---------------------------------------------------------------------------
# 4. P1-2: Consistent directory resolution from subdirs (with/without trailing slash)
#    and `tests/`-relative directory shorthand
# ---------------------------------------------------------------------------
PROJ4="$TMP_DIR/p1_dir_partial"
mkdir -p "$PROJ4/src" "$PROJ4/tests"
cat > "$PROJ4/sidra.toml" << 'EOF'
name = "p1_dir_partial"
version = "0.1.0"
tests = ["tests/tests.sdr", "tests/no.sdr"]
EOF
cat > "$PROJ4/tests/tests.sdr" << 'EOF'
def main(): Void = printLn("RUN:PARTIAL_TESTS")
EOF
cat > "$PROJ4/tests/no.sdr" << 'EOF'
def main( = @@@ BROKEN_PARTIAL_NO
EOF

# From src/, `sidra test tests` MUST select the `tests/` directory (including broken tests/no.sdr),
# matching `tests/` and `../tests` rather than silently running only stem `tests/tests.sdr`!
for dir_arg in "tests" "tests/" "../tests"; do
    for jobs in 1 4; do
        set +e
        P4_OUT="$(cd "$PROJ4/src" && SIDRA_JOBS=$jobs "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" "$dir_arg" 2>&1)"
        P4_RC=$?
        set -e
        if [ "$P4_RC" -eq 0 ]; then
            echo "FAIL [p1_2_partial_${dir_arg}_j${jobs}]: expected failure on broken tests/no.sdr, got rc=0 out=$P4_OUT" >&2
            exit 1
        fi
        PASS=$((PASS + 1))
    done
done
echo "PASS [p1_2_partial_dir_from_subdir]: tests, tests/, and ../tests from src/ all select full tests/ dir"

# Once tests/no.sdr is valid, all three invocations from src/ run both targets
cat > "$PROJ4/tests/no.sdr" << 'EOF'
def main(): Void = printLn("RUN:PARTIAL_NO")
EOF
OUT="$(cd "$PROJ4/src" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests)"
assert_eq "p1_2_flatdir_from_src_no_slash" "RUN:PARTIAL_TESTS|RUN:PARTIAL_NO|" "$(collect_runs "$OUT")"
OUT="$(cd "$PROJ4/src" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/)"
assert_eq "p1_2_flatdir_from_src_slash" "RUN:PARTIAL_TESTS|RUN:PARTIAL_NO|" "$(collect_runs "$OUT")"
OUT="$(cd "$PROJ4/src" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" ../tests)"
assert_eq "p1_2_flatdir_from_src_dotdot" "RUN:PARTIAL_TESTS|RUN:PARTIAL_NO|" "$(collect_runs "$OUT")"

# `tests/`-relative directory shorthand (`p/q`, `p/q/`, `p`) works consistently from root and src/
PROJ4B="$TMP_DIR/p1_testsrel"
mkdir -p "$PROJ4B/src" "$PROJ4B/tests/p/q"
cat > "$PROJ4B/sidra.toml" << 'EOF'
name = "p1_testsrel"
version = "0.1.0"
tests = ["tests/p/q/good.sdr", "tests/other_broken.sdr"]
EOF
cat > "$PROJ4B/tests/p/q/good.sdr" << 'EOF'
def main(): Void = printLn("RUN:PQ_GOOD")
EOF
cat > "$PROJ4B/tests/other_broken.sdr" << 'EOF'
def main( = @@@ BROKEN_OTHER
EOF

OUT="$(cd "$PROJ4B" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" p/q)"
assert_eq "p1_2_testsrel_dir_no_slash" "RUN:PQ_GOOD|" "$(collect_runs "$OUT")"
OUT="$(cd "$PROJ4B" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" p/q/)"
assert_eq "p1_2_testsrel_dir_slash" "RUN:PQ_GOOD|" "$(collect_runs "$OUT")"
OUT="$(cd "$PROJ4B" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" p)"
assert_eq "p1_2_testsrel_topdir" "RUN:PQ_GOOD|" "$(collect_runs "$OUT")"
OUT="$(cd "$PROJ4B/src" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" p/q)"
assert_eq "p1_2_testsrel_dir_from_src" "RUN:PQ_GOOD|" "$(collect_runs "$OUT")"
OUT="$(cd "$PROJ4B/src" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" p/q/)"
assert_eq "p1_2_testsrel_dir_slash_from_src" "RUN:PQ_GOOD|" "$(collect_runs "$OUT")"

# ---------------------------------------------------------------------------
# 5. P1-3: Lexical `..` normalization in manifest paths & common-ancestor
#    stripping for external test paths outside project root
# ---------------------------------------------------------------------------
PROJ5="$TMP_DIR/p1_dotdot"
mkdir -p "$PROJ5/tests/a" "$PROJ5/tests/b"
cat > "$PROJ5/sidra.toml" << 'EOF'
name = "p1_dotdot"
version = "0.1.0"
tests = ["tests/a/good.sdr", "tests/a/../b/bad.sdr"]
EOF
cat > "$PROJ5/tests/a/good.sdr" << 'EOF'
def main(): Void = printLn("RUN:DOTDOT_A")
EOF
cat > "$PROJ5/tests/b/bad.sdr" << 'EOF'
def main( = @@@ BROKEN_DOTDOT_B
EOF

OUT="$(cd "$PROJ5" && SIDRA_JOBS=1 "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/a/)"
assert_eq "p1_3_dotdot_dir_a_jobs1" "RUN:DOTDOT_A|" "$(collect_runs "$OUT")"
OUT="$(cd "$PROJ5" && SIDRA_JOBS=4 "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/a/)"
assert_eq "p1_3_dotdot_dir_a_jobs4" "RUN:DOTDOT_A|" "$(collect_runs "$OUT")"
OUT="$(cd "$PROJ5" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" --filter=tests/a/)"
assert_eq "p1_3_dotdot_filter_a" "RUN:DOTDOT_A|" "$(collect_runs "$OUT")"

# `tests/b/` and `--filter=tests/b/` MUST match the normalized `tests/a/../b/bad.sdr`
cat > "$PROJ5/tests/b/bad.sdr" << 'EOF'
def main(): Void = printLn("RUN:DOTDOT_B")
EOF
OUT="$(cd "$PROJ5" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/b/)"
assert_eq "p1_3_dotdot_dir_b" "RUN:DOTDOT_B|" "$(collect_runs "$OUT")"
OUT="$(cd "$PROJ5" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" --filter=tests/b/)"
assert_eq "p1_3_dotdot_filter_b" "RUN:DOTDOT_B|" "$(collect_runs "$OUT")"
OUT="$(cd "$PROJ5" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" --filter=tests/a/)"
assert_eq "p1_3_dotdot_filter_a_only" "RUN:DOTDOT_A|" "$(collect_runs "$OUT")"

# External manifest target outside project root: common ancestor (`under_sentinel`) must be stripped
PROJ5_EXT_BASE="$TMP_DIR/under_sentinel"
PROJ5_EXT="$PROJ5_EXT_BASE/ext_proj"
mkdir -p "$PROJ5_EXT" "$PROJ5_EXT_BASE/shared"
cat > "$PROJ5_EXT_BASE/shared/ext.sdr" << 'EOF'
def main(): Void = printLn("RUN:EXT_SHARED")
EOF
cat > "$PROJ5_EXT/sidra.toml" << EOF
name = "p1_ext"
version = "0.1.0"
tests = ["$PROJ5_EXT_BASE/shared/ext.sdr"]
EOF

run_test_expect_fail "p1_3_ext_ancestor_not_matched" "$PROJ5_EXT" "no test targets matched filter" --filter=under_sentinel
OUT="$(cd "$PROJ5_EXT" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" --filter=../shared/ext)"
assert_eq "p1_3_ext_rel_filter" "RUN:EXT_SHARED|" "$(collect_runs "$OUT")"
OUT="$(cd "$PROJ5_EXT" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" ../shared/ext.sdr)"
assert_eq "p1_3_ext_rel_target" "RUN:EXT_SHARED|" "$(collect_runs "$OUT")"
OUT="$(cd "$PROJ5_EXT" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" ../shared/)"
assert_eq "p1_3_ext_rel_dir" "RUN:EXT_SHARED|" "$(collect_runs "$OUT")"

# ---------------------------------------------------------------------------
# 6. R2 P1-1: Ancestor directory containment uses realpath absolute prefix
#    (`../` and parent abs path include in-project + sibling, exclude outside)
# ---------------------------------------------------------------------------
R2_ANC_ROOT="$TMP_DIR/r2_anc"
R2_TEAM="$R2_ANC_ROOT/team"
R2_PKG="$R2_TEAM/pkg"
mkdir -p "$R2_PKG/tests" "$R2_TEAM/shared" "$R2_ANC_ROOT/other"
cat > "$R2_PKG/sidra.toml" << 'EOF'
name = "r2_anc"
version = "0.1.0"
tests = ["tests/broken.sdr", "../shared/pass.sdr", "../../other/far.sdr"]
EOF
cat > "$R2_PKG/tests/broken.sdr" << 'EOF'
def main( = @@@ BROKEN_ANC_INNER
EOF
cat > "$R2_TEAM/shared/pass.sdr" << 'EOF'
def main(): Void = printLn("RUN:ANC_NEAR")
EOF
cat > "$R2_ANC_ROOT/other/far.sdr" << 'EOF'
def main(): Void = printLn("RUN:ANC_FAR")
EOF

for anc_arg in "../" ".." "$R2_TEAM"; do
    for jobs in 1 4; do
        set +e
        R2A_OUT="$(cd "$R2_PKG" && SIDRA_JOBS=$jobs "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" "$anc_arg" 2>&1)"
        R2A_RC=$?
        set -e
        if [ "$R2A_RC" -eq 0 ]; then
            echo "FAIL [r2_p1_1_anc_broken_${anc_arg}_j${jobs}]: expected failure on tests/broken.sdr, got rc=0 out=$R2A_OUT" >&2
            exit 1
        fi
        PASS=$((PASS + 1))
    done
done
echo "PASS [r2_p1_1_anc_detects_inner_broken]: ../, .., and parent abs path all catch tests/broken.sdr"

cat > "$R2_PKG/tests/broken.sdr" << 'EOF'
def main(): Void = printLn("RUN:ANC_INNER")
EOF
for jobs in 1 4; do
    OUT="$(cd "$R2_PKG" && SIDRA_JOBS=$jobs "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" ../)"
    assert_eq "r2_p1_1_anc_dotdot_slash_j${jobs}" "RUN:ANC_INNER|RUN:ANC_NEAR|" "$(collect_runs "$OUT")"
    OUT="$(cd "$R2_PKG" && SIDRA_JOBS=$jobs "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" "$R2_TEAM")"
    assert_eq "r2_p1_1_anc_abs_parent_j${jobs}" "RUN:ANC_INNER|RUN:ANC_NEAR|" "$(collect_runs "$OUT")"
done

# Single in-project test still matched by `sidra test ..`
R2_ONLY="$R2_TEAM/only_inner"
mkdir -p "$R2_ONLY/tests"
cat > "$R2_ONLY/sidra.toml" << 'EOF'
name = "r2_only_inner"
version = "0.1.0"
tests = ["tests/inner.sdr"]
EOF
cat > "$R2_ONLY/tests/inner.sdr" << 'EOF'
def main(): Void = printLn("RUN:ONLY_INNER")
EOF
OUT="$(cd "$R2_ONLY" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" ..)"
assert_eq "r2_p1_1_only_inner_dotdot" "RUN:ONLY_INNER|" "$(collect_runs "$OUT")"

# ---------------------------------------------------------------------------
# 7. R2 P1-2: OS realpath resolves symlinks before `..` and preserves CWD
#    priority for directory symlinks (POSIX)
# ---------------------------------------------------------------------------
if [ "$IS_WIN" != "1" ]; then
    R2_SYM="$TMP_DIR/r2_symlink"
    mkdir -p "$R2_SYM/src" "$R2_SYM/tests/a/deep" "$R2_SYM/tests/b"
    cat > "$R2_SYM/sidra.toml" << 'EOF'
name = "r2_symlink"
version = "0.1.0"
tests = ["tests/one.sdr", "tests/a/one.sdr", "tests/b/two.sdr"]
EOF
    cat > "$R2_SYM/tests/one.sdr" << 'EOF'
def main(): Void = printLn("RUN:SYM_ROOT_ONE")
EOF
    cat > "$R2_SYM/tests/a/one.sdr" << 'EOF'
def main( = @@@ BROKEN_SYM_A_ONE
EOF
    cat > "$R2_SYM/tests/b/two.sdr" << 'EOF'
def main(): Void = printLn("RUN:SYM_B_TWO")
EOF
    ln -s a/deep "$R2_SYM/tests/hop"
    ln -s ../tests/a "$R2_SYM/src/tests"

    for hop_arg in "./tests/hop/../one.sdr" "tests/hop/../one.sdr"; do
        for jobs in 1 4; do
            set +e
            R2S_OUT="$(cd "$R2_SYM" && SIDRA_JOBS=$jobs "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" "$hop_arg" 2>&1)"
            R2S_RC=$?
            set -e
            if [ "$R2S_RC" -eq 0 ]; then
                echo "FAIL [r2_p1_2_hop_broken_${hop_arg}_j${jobs}]: expected failure on tests/a/one.sdr, got rc=0 out=$R2S_OUT" >&2
                exit 1
            fi
            PASS=$((PASS + 1))
        done
    done
    echo "PASS [r2_p1_2_hop_detects_real_target]: tests/hop/../one.sdr resolves to tests/a/one.sdr"

    cat > "$R2_SYM/tests/a/one.sdr" << 'EOF'
def main(): Void = printLn("RUN:SYM_A_ONE")
EOF
    for jobs in 1 4; do
        OUT="$(cd "$R2_SYM" && SIDRA_JOBS=$jobs "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" ./tests/hop/../one.sdr)"
        assert_eq "r2_p1_2_hop_dot_slash_j${jobs}" "RUN:SYM_A_ONE|" "$(collect_runs "$OUT")"
        OUT="$(cd "$R2_SYM" && SIDRA_JOBS=$jobs "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/hop/../one.sdr)"
        assert_eq "r2_p1_2_hop_rel_j${jobs}" "RUN:SYM_A_ONE|" "$(collect_runs "$OUT")"
        OUT="$(cd "$R2_SYM/src" && SIDRA_JOBS=$jobs "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" ./tests/)"
        assert_eq "r2_p1_2_dir_sym_anchored_j${jobs}" "RUN:SYM_A_ONE|" "$(collect_runs "$OUT")"
        OUT="$(cd "$R2_SYM/src" && SIDRA_JOBS=$jobs "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/)"
        assert_eq "r2_p1_2_dir_sym_cwd_priority_j${jobs}" "RUN:SYM_A_ONE|" "$(collect_runs "$OUT")"
        OUT="$(cd "$R2_SYM/src" && SIDRA_JOBS=$jobs "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests)"
        assert_eq "r2_p1_2_dir_sym_cwd_no_slash_j${jobs}" "RUN:SYM_A_ONE|" "$(collect_runs "$OUT")"
    done
fi

# ---------------------------------------------------------------------------
# 8. R3 P1: Declared-but-missing manifest target must not silently fall back
#    to lower-priority `tests/` shorthand (both SIDRA_JOBS=1 and 4)
# ---------------------------------------------------------------------------
R3_MISS="$TMP_DIR/r3_missing_priority"
mkdir -p "$R3_MISS/tests/tests"
cat > "$R3_MISS/sidra.toml" << 'EOF'
name = "r3_missing_priority"
version = "0.1.0"
tests = ["tests/alpha.sdr", "tests/tests/alpha.sdr"]
EOF
cat > "$R3_MISS/tests/tests/alpha.sdr" << 'EOF'
def main(): Void = printLn("RUN:NESTED")
EOF

for jobs in 1 4; do
    # Missing high-priority target alone, omitted .sdr, anchored, and combined with existing target
    for label in "direct" "stem" "anchored" "multi"; do
        set +e
        case "$label" in
            direct)   R3_OUT="$(cd "$R3_MISS" && SIDRA_JOBS=$jobs "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/alpha.sdr 2>&1)" ;;
            stem)     R3_OUT="$(cd "$R3_MISS" && SIDRA_JOBS=$jobs "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/alpha 2>&1)" ;;
            anchored) R3_OUT="$(cd "$R3_MISS" && SIDRA_JOBS=$jobs "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" ./tests/alpha.sdr 2>&1)" ;;
            multi)    R3_OUT="$(cd "$R3_MISS" && SIDRA_JOBS=$jobs "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/alpha.sdr tests/tests/alpha.sdr 2>&1)" ;;
        esac
        R3_RC=$?
        set -e
        if [ "$R3_RC" -eq 0 ]; then
            echo "FAIL [r3_missing_${label}_j${jobs}]: expected non-zero exit for missing tests/alpha.sdr, got rc=0 out=$R3_OUT" >&2
            exit 1
        fi
        case "$R3_OUT" in
            *"alpha.sdr"*) ;;
            *)
                echo "FAIL [r3_missing_${label}_j${jobs}]: expected missing file diagnostic mentioning alpha.sdr, got: $R3_OUT" >&2
                exit 1
                ;;
        esac
        case "$R3_OUT" in
            *"RUN:NESTED"*)
                echo "FAIL [r3_missing_${label}_j${jobs}]: must not silently run tests/tests/alpha.sdr, got: $R3_OUT" >&2
                exit 1
                ;;
        esac
        PASS=$((PASS + 1))
    done

    # Missing high-priority target intersected with non-matching --filter must report zero filter matches
    set +e
    R3_OUT="$(cd "$R3_MISS" && SIDRA_JOBS=$jobs "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/alpha.sdr --filter=tests/tests/ 2>&1)"
    R3_RC=$?
    set -e
    if [ "$R3_RC" -eq 0 ]; then
        echo "FAIL [r3_missing_filter_j${jobs}]: expected non-zero exit, got rc=0 out=$R3_OUT" >&2
        exit 1
    fi
    case "$R3_OUT" in
        *"no test targets matched filter"*) ;;
        *)
            echo "FAIL [r3_missing_filter_j${jobs}]: expected filter mismatch diagnostic, got: $R3_OUT" >&2
            exit 1
            ;;
    esac
    PASS=$((PASS + 1))

    # Selecting the existing nested target directly still passes (no global rejection of unselected missing entries)
    OUT="$(cd "$R3_MISS" && SIDRA_JOBS=$jobs "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/tests/alpha.sdr)"
    assert_eq "r3_missing_select_existing_j${jobs}" "RUN:NESTED|" "$(collect_runs "$OUT")"
done

# Control: when tests/alpha.sdr is NOT declared in sidra.toml, `tests/` shorthand fallback still works
R3_FALLBACK="$TMP_DIR/r3_shorthand_fallback"
mkdir -p "$R3_FALLBACK/tests/tests"
cat > "$R3_FALLBACK/sidra.toml" << 'EOF'
name = "r3_shorthand_fallback"
version = "0.1.0"
tests = ["tests/tests/alpha.sdr"]
EOF
cat > "$R3_FALLBACK/tests/tests/alpha.sdr" << 'EOF'
def main(): Void = printLn("RUN:FALLBACK_NESTED")
EOF
OUT="$(cd "$R3_FALLBACK" && "$ABS_SIDRA_BIN" test --dev --runtime "$SIDRA_RUNTIME" tests/alpha.sdr)"
assert_eq "r3_undeclared_shorthand_fallback" "RUN:FALLBACK_NESTED|" "$(collect_runs "$OUT")"

echo "PASS [sidra_test_filter_args]: all $PASS test filter/target checks passed"

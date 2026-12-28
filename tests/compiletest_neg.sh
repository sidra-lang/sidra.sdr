#!/bin/sh
# Self-checks & regression suite for the pure Sidra `compiletest` driver:
#   1. CLI selection flags (--list, exact --filter subset, 0-based --shard partition, invalid --shard)
#   2. Determinism across -j 1 and -j 4
#   3. Concurrent per-test cwd isolation (same relative filename, no repo pollution)
#   4. Negative cases covering P1-1..P1-4, strict RFC 8259 JSON, path containment, and @flags escapes
set -eu

COMPILETEST_BIN="${COMPILETEST_BIN:-./build/compiletest}"
SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
CASES_DIR="${CASES_DIR:-tests/cases}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_ct_neg.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

# --- 1. --list / exact --filter / --shard partition checks ---
ALL_LIST="$TMP_DIR/all.list"
S0_LIST="$TMP_DIR/s0.list"
S1_LIST="$TMP_DIR/s1.list"
"$COMPILETEST_BIN" --dir "$CASES_DIR" --list > "$ALL_LIST"
"$COMPILETEST_BIN" --dir "$CASES_DIR" --list --shard 0/2 > "$S0_LIST"
"$COMPILETEST_BIN" --dir "$CASES_DIR" --list --shard 1/2 > "$S1_LIST"

cat "$S0_LIST" "$S1_LIST" | sort > "$TMP_DIR/merged.list"
sort "$ALL_LIST" > "$TMP_DIR/all.sorted"
if ! diff -u "$TMP_DIR/all.sorted" "$TMP_DIR/merged.list"; then
    echo "FAIL [compiletest_shard_partition]: shards 0/2 and 1/2 do not partition test list" >&2
    exit 1
fi
DUPES="$(cat "$S0_LIST" "$S1_LIST" | sort | uniq -d)"
if [ -n "$DUPES" ]; then
    echo "FAIL [compiletest_shard_disjoint]: duplicate entries across shards: $DUPES" >&2
    exit 1
fi

grep -F "verify/" "$ALL_LIST" | sort > "$TMP_DIR/filter.expected"
"$COMPILETEST_BIN" --dir "$CASES_DIR" --list --filter "verify/" | sort > "$TMP_DIR/filter.actual"
if ! diff -u "$TMP_DIR/filter.expected" "$TMP_DIR/filter.actual"; then
    echo "FAIL [compiletest_filter_exact]: --filter verify/ did not match exact subset" >&2
    exit 1
fi

if "$COMPILETEST_BIN" --dir "$CASES_DIR" --list --shard 2/2 >/dev/null 2>&1; then
    echo "FAIL [compiletest_shard_oob]: expected --shard 2/2 to fail" >&2
    exit 1
fi
if "$COMPILETEST_BIN" --dir "$CASES_DIR" --list --shard -1/2 >/dev/null 2>&1; then
    echo "FAIL [compiletest_shard_neg]: expected --shard -1/2 to fail" >&2
    exit 1
fi
if "$COMPILETEST_BIN" --dir "$CASES_DIR" --list --shard 0/0 >/dev/null 2>&1; then
    echo "FAIL [compiletest_shard_zero]: expected --shard 0/0 to fail" >&2
    exit 1
fi
echo "PASS [compiletest_cli_partition]: --list, exact --filter subset, --shard 0/2+1/2 partition, bounds checks"

# --- 2. -j 1 vs -j 4 deterministic verbose output ---
OUT_J1="$TMP_DIR/j1.out"
OUT_J4="$TMP_DIR/j4.out"
"$COMPILETEST_BIN" --dir "$CASES_DIR" --filter "check" -j 1 -v --compiler "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" > "$OUT_J1"
"$COMPILETEST_BIN" --dir "$CASES_DIR" --filter "check" -j 4 -v --compiler "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" > "$OUT_J4"
sed 's/ ([0-9]*ms.*//g' "$OUT_J1" > "$TMP_DIR/j1.norm"
sed 's/ ([0-9]*ms.*//g' "$OUT_J4" > "$TMP_DIR/j4.norm"
if ! diff -u "$TMP_DIR/j1.norm" "$TMP_DIR/j4.norm"; then
    echo "FAIL [compiletest_parallel_determinism]: -j 1 and -j 4 outputs diverged" >&2
    exit 1
fi
echo "PASS [compiletest_parallel_determinism]: -j 1 and -j 4 produce identical ordered results"

# --- 3. Concurrent per-test cwd isolation (P1-3) ---
mkdir -p "$TMP_DIR/cwd_iso"
cat > "$TMP_DIR/cwd_iso/a.sdr" <<'EOF'
// @mode: run
// @expect-stdout: from-a
use sys.fs.{writeFile, readFile}
def main(): Void = {
    let _ = writeFile("rel_iso.txt", "from-a");
    match readFile("rel_iso.txt") {
        Ok(s) -> printLn(s),
        Err(e) -> printLn(f"ERR:{e}"),
    }
}
EOF
cat > "$TMP_DIR/cwd_iso/b.sdr" <<'EOF'
// @mode: run
// @expect-stdout: from-b
use sys.fs.{writeFile, readFile}
def main(): Void = {
    let _ = writeFile("rel_iso.txt", "from-b");
    match readFile("rel_iso.txt") {
        Ok(s) -> printLn(s),
        Err(e) -> printLn(f"ERR:{e}"),
    }
}
EOF
"$COMPILETEST_BIN" --dir "$TMP_DIR/cwd_iso" -j 2 --compiler "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" > "$TMP_DIR/cwd_iso.out"
if [ -e "rel_iso.txt" ]; then
    echo "FAIL [cwd_isolation_pollution]: rel_iso.txt leaked into caller cwd" >&2
    rm -f "rel_iso.txt"
    exit 1
fi
echo "PASS [cwd_isolation]: concurrent relative file writes stay isolated inside temp cwds"

# --- 4. Helper for negative assertions ---
expect_fail_case() {
    _name="$1"
    _expected_substr="$2"
    _compiler="${3:-$SIDRA_BIN}"
    _out="$TMP_DIR/${_name}.out"
    if "$COMPILETEST_BIN" --dir "$TMP_DIR/$_name" --compiler "$_compiler" --runtime "$SIDRA_RUNTIME" > "$_out" 2>&1; then
        echo "FAIL [neg_$_name]: expected compiletest to fail, but it passed" >&2
        cat "$_out" >&2
        exit 1
    fi
    if ! grep -Fq "$_expected_substr" "$_out"; then
        echo "FAIL [neg_$_name]: expected '$_expected_substr' in output, got:" >&2
        cat "$_out" >&2
        exit 1
    fi
    echo "PASS [neg_$_name]: rejected with '$_expected_substr'"
}

mkdir -p "$TMP_DIR/stdout_mismatch"
cat > "$TMP_DIR/stdout_mismatch/bad.sdr" <<'EOF'
// @mode: run
// @expect-stdout: expected-line
def main(): Void = printLn("actual-line")
EOF
expect_fail_case stdout_mismatch "stdout-mismatch"
grep -Fq "  - line 1: expected-line" "$TMP_DIR/stdout_mismatch.out"
grep -Fq "  + line 1: actual-line" "$TMP_DIR/stdout_mismatch.out"

mkdir -p "$TMP_DIR/unexpected_ok"
cat > "$TMP_DIR/unexpected_ok/bad.sdr" <<'EOF'
// @mode: check-fail
def main(): Void = printLn("valid")
EOF
expect_fail_case unexpected_ok "unexpected-success"

mkdir -p "$TMP_DIR/ir_forbid"
cat > "$TMP_DIR/ir_forbid/bad.sdr" <<'EOF'
// @mode: ir
// @flags: --no-main
// @forbid-ir: add i64
pub def f(x: Int): Int = x + 1
EOF
expect_fail_case ir_forbid "forbidden-ir-present"

mkdir -p "$TMP_DIR/ir_missing"
cat > "$TMP_DIR/ir_missing/bad.sdr" <<'EOF'
// @mode: ir
// @flags: --no-main
// @expect-ir: nonexistent_opcode_xyz
pub def f(x: Int): Int = x + 1
EOF
expect_fail_case ir_missing "missing-expected-ir"

mkdir -p "$TMP_DIR/vfail_reason"
cat > "$TMP_DIR/vfail_reason/bad.sdr" <<'EOF'
// @mode: verify-fail
// @flags: --timeout 10000
// @expect-verify-fail: fn=badDec reason=wrong_reason_xyz
pub verified def badDec(x: Int): Int
    requires x >= 0
    ensures r -> r >= 0
= x - 1
EOF
expect_fail_case vfail_reason "missing-expected-verify-failure"

mkdir -p "$TMP_DIR/vok_fails"
cat > "$TMP_DIR/vok_fails/bad.sdr" <<'EOF'
// @mode: verify-ok
// @flags: --timeout 10000
pub verified def badDec(x: Int): Int
    requires x >= 0
    ensures r -> r >= 0
= x - 1
EOF
expect_fail_case vok_fails "verify-ok-false"

mkdir -p "$TMP_DIR/dup_mode"
cat > "$TMP_DIR/dup_mode/bad.sdr" <<'EOF'
// @mode: run
// @mode: check
def main(): Void = ()
EOF
expect_fail_case dup_mode "duplicate @mode directive"

mkdir -p "$TMP_DIR/conflict_stdout"
cat > "$TMP_DIR/conflict_stdout/bad.sdr" <<'EOF'
// @mode: run
// @expect-stdout: hi
// @expect-stdout-file: hi.txt
def main(): Void = ()
EOF
expect_fail_case conflict_stdout "@expect-stdout conflicts with @expect-stdout-file"

mkdir -p "$TMP_DIR/missing_vspec"
cat > "$TMP_DIR/missing_vspec/bad.sdr" <<'EOF'
// @mode: verify-fail
pub verified def f(x: Int): Int = x
EOF
expect_fail_case missing_vspec "@mode: verify-fail needs @expect-verify-fail"

# --- 5. P1-1 regressions: --help, --bad-option, exit 127, wrong check file ---
mkdir -p "$TMP_DIR/check_help"
cat > "$TMP_DIR/check_help/bad.sdr" <<'EOF'
// @mode: check
// @flags: --help
def main(): Void = { let x: Int = "oops"; printLn(f"{x}") }
EOF
expect_fail_case check_help "disallowed flag"

mkdir -p "$TMP_DIR/check_bad_flag"
cat > "$TMP_DIR/check_bad_flag/bad.sdr" <<'EOF'
// @mode: check-fail
// @flags: --bad-option
def main(): Void = printLn("valid")
EOF
expect_fail_case check_bad_flag "invalid-check-json"

cat > "$TMP_DIR/fake_127.sh" <<'EOF'
#!/bin/sh
exit 127
EOF
chmod +x "$TMP_DIR/fake_127.sh"
mkdir -p "$TMP_DIR/check_127"
cat > "$TMP_DIR/check_127/bad.sdr" <<'EOF'
// @mode: check-fail
def main(): Void = printLn("valid")
EOF
expect_fail_case check_127 "invalid-check-json" "$TMP_DIR/fake_127.sh"

cat > "$TMP_DIR/fake_wrong_file.sh" <<'EOF'
#!/bin/sh
echo '{"ok":true,"file":"/other/file.sdr","errors":[],"warnings":[]}'
exit 0
EOF
chmod +x "$TMP_DIR/fake_wrong_file.sh"
mkdir -p "$TMP_DIR/check_wrong_file"
cat > "$TMP_DIR/check_wrong_file/bad.sdr" <<'EOF'
// @mode: check
def main(): Void = printLn("valid")
EOF
expect_fail_case check_wrong_file "check-file-mismatch" "$TMP_DIR/fake_wrong_file.sh"

# --- 6. P1-2 regressions: strict JSON & verify schema v2 consistency ---
cat > "$TMP_DIR/fake_v_missing_obs.sh" <<'EOF'
#!/bin/sh
for last; do :; done
printf '{"schema_version":2,"ok":true,"file":"%s","proved":0,"failed":0,"unknown":0}\n' "$last"
exit 0
EOF
chmod +x "$TMP_DIR/fake_v_missing_obs.sh"
mkdir -p "$TMP_DIR/v_missing_obs"
cat > "$TMP_DIR/v_missing_obs/bad.sdr" <<'EOF'
// @mode: verify-ok
pub verified def f(x: Int): Int = x
EOF
expect_fail_case v_missing_obs "invalid-verify-schema" "$TMP_DIR/fake_v_missing_obs.sh"

cat > "$TMP_DIR/fake_v_leading_zero.sh" <<'EOF'
#!/bin/sh
for last; do :; done
printf '{"schema_version":02,"ok":true,"file":"%s","proved":0,"failed":0,"unknown":0,"obligations":[]}\n' "$last"
exit 0
EOF
chmod +x "$TMP_DIR/fake_v_leading_zero.sh"
mkdir -p "$TMP_DIR/v_leading_zero"
cat > "$TMP_DIR/v_leading_zero/bad.sdr" <<'EOF'
// @mode: verify-ok
pub verified def f(x: Int): Int = x
EOF
expect_fail_case v_leading_zero "invalid-verify-schema" "$TMP_DIR/fake_v_leading_zero.sh"

cat > "$TMP_DIR/fake_v_ok_mismatch.sh" <<'EOF'
#!/bin/sh
for last; do :; done
printf '{"schema_version":2,"ok":true,"file":"%s","proved":0,"failed":1,"unknown":0,"obligations":[{"fn":"f","status":"failed","reason":"counterexample_found"}]}\n' "$last"
exit 0
EOF
chmod +x "$TMP_DIR/fake_v_ok_mismatch.sh"
mkdir -p "$TMP_DIR/v_ok_mismatch"
cat > "$TMP_DIR/v_ok_mismatch/bad.sdr" <<'EOF'
// @mode: verify-ok
pub verified def f(x: Int): Int = x
EOF
expect_fail_case v_ok_mismatch "invalid-verify-schema" "$TMP_DIR/fake_v_ok_mismatch.sh"

cat > "$TMP_DIR/fake_v_dup_ok.sh" <<'EOF'
#!/bin/sh
for last; do :; done
printf '{"schema_version":2,"ok":false,"ok":true,"file":"%s","proved":0,"failed":0,"unknown":0,"obligations":[]}\n' "$last"
exit 0
EOF
chmod +x "$TMP_DIR/fake_v_dup_ok.sh"
mkdir -p "$TMP_DIR/v_dup_ok"
cat > "$TMP_DIR/v_dup_ok/bad.sdr" <<'EOF'
// @mode: verify-ok
pub verified def f(x: Int): Int = x
EOF
expect_fail_case v_dup_ok "invalid-verify-schema" "$TMP_DIR/fake_v_dup_ok.sh"

cat > "$TMP_DIR/fake_v_null_elem.sh" <<'EOF'
#!/bin/sh
for last; do :; done
printf '{"schema_version":2,"ok":false,"file":"%s","proved":0,"failed":1,"unknown":0,"obligations":[{"fn":"f","status":"failed","reason":"counterexample_found"},null]}\n' "$last"
exit 1
EOF
chmod +x "$TMP_DIR/fake_v_null_elem.sh"
mkdir -p "$TMP_DIR/v_null_elem"
cat > "$TMP_DIR/v_null_elem/bad.sdr" <<'EOF'
// @mode: verify-fail
// @expect-verify-fail: fn=f reason=counterexample_found
pub verified def f(x: Int): Int = x
EOF
expect_fail_case v_null_elem "invalid-verify-schema" "$TMP_DIR/fake_v_null_elem.sh"

# --- 7. P1-4 regressions: duplicate @expect-stdout-file in both orders ---
mkdir -p "$TMP_DIR/dup_sfile_ab"
echo "wrong" > "$TMP_DIR/dup_sfile_ab/a.expected"
echo "right" > "$TMP_DIR/dup_sfile_ab/b.expected"
cat > "$TMP_DIR/dup_sfile_ab/bad.sdr" <<'EOF'
// @mode: run
// @expect-stdout-file: a.expected
// @expect-stdout-file: b.expected
def main(): Void = printLn("right")
EOF
expect_fail_case dup_sfile_ab "duplicate @expect-stdout-file directive"

mkdir -p "$TMP_DIR/dup_sfile_ba"
echo "wrong" > "$TMP_DIR/dup_sfile_ba/a.expected"
echo "right" > "$TMP_DIR/dup_sfile_ba/b.expected"
cat > "$TMP_DIR/dup_sfile_ba/bad.sdr" <<'EOF'
// @mode: run
// @expect-stdout-file: b.expected
// @expect-stdout-file: a.expected
def main(): Void = printLn("right")
EOF
expect_fail_case dup_sfile_ba "duplicate @expect-stdout-file directive"

# --- 8. P2 regressions: path containment and @flags escape syntax ---
mkdir -p "$TMP_DIR/abs_sfile"
cat > "$TMP_DIR/abs_sfile/bad.sdr" <<'EOF'
// @mode: run
// @expect-stdout-file: /etc/hosts
def main(): Void = ()
EOF
expect_fail_case abs_sfile "relative path inside the test root"

mkdir -p "$TMP_DIR/escape_sfile/sub"
echo "out" > "$TMP_DIR/outside.expected"
cat > "$TMP_DIR/escape_sfile/sub/bad.sdr" <<'EOF'
// @mode: run
// @expect-stdout-file: ../../outside.expected
def main(): Void = ()
EOF
expect_fail_case escape_sfile "relative path inside the test root"

mkdir -p "$TMP_DIR/bad_dq_esc"
cat > "$TMP_DIR/bad_dq_esc/bad.sdr" <<'EOF'
// @mode: check
// @flags: "a\qb"
def main(): Void = ()
EOF
expect_fail_case bad_dq_esc "unsupported escape sequence"

mkdir -p "$TMP_DIR/trail_bs"
cat > "$TMP_DIR/trail_bs/bad.sdr" <<'EOF'
// @mode: check
// @flags: a\
def main(): Void = ()
EOF
expect_fail_case trail_bs "trailing backslash"

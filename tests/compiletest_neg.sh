#!/bin/sh
# Self-checks for the pure Sidra `compiletest` driver:
#   1. CLI selection flags (--list, --filter, 0-based --shard partition, invalid --shard)
#   2. Determinism across -j 1 and -j 4
#   3. Negative cases verifying every failure reason & directive parse error is caught
set -eu

COMPILETEST_BIN="${COMPILETEST_BIN:-./build/compiletest}"
SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
CASES_DIR="${CASES_DIR:-tests/cases}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_ct_neg.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

# --- 1. --list / --filter / --shard partition checks ---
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

FILTER_COUNT="$("$COMPILETEST_BIN" --dir "$CASES_DIR" --list --filter "verify/" | wc -l | tr -d ' ')"
if [ "$FILTER_COUNT" -lt 3 ]; then
    echo "FAIL [compiletest_filter]: expected >=3 verify/ tests, got $FILTER_COUNT" >&2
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
echo "PASS [compiletest_cli_partition]: --list, --filter, --shard 0/2+1/2 partition, and bounds checks"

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

# --- 3. Negative expectation & directive parse checks ---
expect_fail_case() {
    _name="$1"
    _expected_substr="$2"
    _rel="$3"
    _out="$TMP_DIR/${_name}.out"
    if "$COMPILETEST_BIN" --dir "$TMP_DIR/$_name" --compiler "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" > "$_out" 2>&1; then
        echo "FAIL [neg_$_name]: expected compiletest to fail on $_rel, but it passed" >&2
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
expect_fail_case stdout_mismatch "stdout-mismatch" "bad.sdr"
grep -Fq "  - line 1: expected-line" "$TMP_DIR/stdout_mismatch.out"
grep -Fq "  + line 1: actual-line" "$TMP_DIR/stdout_mismatch.out"

mkdir -p "$TMP_DIR/unexpected_ok"
cat > "$TMP_DIR/unexpected_ok/bad.sdr" <<'EOF'
// @mode: check-fail
def main(): Void = printLn("valid")
EOF
expect_fail_case unexpected_ok "unexpected-success" "bad.sdr"

mkdir -p "$TMP_DIR/ir_forbid"
cat > "$TMP_DIR/ir_forbid/bad.sdr" <<'EOF'
// @mode: ir
// @flags: --no-main
// @forbid-ir: add i64
pub def f(x: Int): Int = x + 1
EOF
expect_fail_case ir_forbid "forbidden-ir-present" "bad.sdr"

mkdir -p "$TMP_DIR/ir_missing"
cat > "$TMP_DIR/ir_missing/bad.sdr" <<'EOF'
// @mode: ir
// @flags: --no-main
// @expect-ir: nonexistent_opcode_xyz
pub def f(x: Int): Int = x + 1
EOF
expect_fail_case ir_missing "missing-expected-ir" "bad.sdr"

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
expect_fail_case vfail_reason "missing-expected-verify-failure" "bad.sdr"

mkdir -p "$TMP_DIR/vok_fails"
cat > "$TMP_DIR/vok_fails/bad.sdr" <<'EOF'
// @mode: verify-ok
// @flags: --timeout 10000
pub verified def badDec(x: Int): Int
    requires x >= 0
    ensures r -> r >= 0
= x - 1
EOF
expect_fail_case vok_fails "verify-ok-false" "bad.sdr"

mkdir -p "$TMP_DIR/dup_mode"
cat > "$TMP_DIR/dup_mode/bad.sdr" <<'EOF'
// @mode: run
// @mode: check
def main(): Void = ()
EOF
expect_fail_case dup_mode "duplicate @mode directive" "bad.sdr"

mkdir -p "$TMP_DIR/conflict_stdout"
cat > "$TMP_DIR/conflict_stdout/bad.sdr" <<'EOF'
// @mode: run
// @expect-stdout: hi
// @expect-stdout-file: hi.txt
def main(): Void = ()
EOF
expect_fail_case conflict_stdout "@expect-stdout conflicts with @expect-stdout-file" "bad.sdr"

mkdir -p "$TMP_DIR/missing_vspec"
cat > "$TMP_DIR/missing_vspec/bad.sdr" <<'EOF'
// @mode: verify-fail
pub verified def f(x: Int): Int = x
EOF
expect_fail_case missing_vspec "@mode: verify-fail needs @expect-verify-fail" "bad.sdr"

#!/bin/sh
# Self-checks & regression suite for the pure Sidra `compiletest` driver:
#   1. CLI selection flags (--list, exact --filter subset, 0-based --shard partition, invalid --shard)
#   2. Determinism across -j 1 and -j 4
#   3. Concurrent per-test cwd isolation inside private caller dir (never touches caller's files)
#   4. Real OS cwd ignoring stale PWD, relative TMPDIR, and @flags --src-root resolution
#   5. Negative cases covering P1/P2, strict RFC 8259 JSON, request-response binding, symlink escape, and @flags escapes
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
CASES_DIR="${CASES_DIR:-tests/cases}"

ABS_SIDRA="$(realpath "$SIDRA_BIN")"
ABS_RT="$(realpath "$SIDRA_RUNTIME")"

if [ "${COMPILETEST_SUBPROCESS:-0}" = "1" ]; then
    run_ct() { "$ABS_SIDRA" compiletest --subprocess "$@"; }
else
    run_ct() { "$ABS_SIDRA" compiletest "$@"; }
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_ct_neg.XXXXXX")"
TMP_DIR="$(realpath "$TMP_DIR")"
trap 'rm -rf "$TMP_DIR"' EXIT

# --- 1. --list / exact --filter / --shard partition checks ---
ALL_LIST="$TMP_DIR/all.list"
S0_LIST="$TMP_DIR/s0.list"
S1_LIST="$TMP_DIR/s1.list"
run_ct --dir "$CASES_DIR" --list > "$ALL_LIST"
run_ct --dir "$CASES_DIR" --list --shard 0/2 > "$S0_LIST"
run_ct --dir "$CASES_DIR" --list --shard 1/2 > "$S1_LIST"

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
run_ct --dir "$CASES_DIR" --list --filter "verify/" | sort > "$TMP_DIR/filter.actual"
if ! diff -u "$TMP_DIR/filter.expected" "$TMP_DIR/filter.actual"; then
    echo "FAIL [compiletest_filter_exact]: --filter verify/ did not match exact subset" >&2
    exit 1
fi

if run_ct --dir "$CASES_DIR" --list --shard 2/2 >/dev/null 2>&1; then
    echo "FAIL [compiletest_shard_oob]: expected --shard 2/2 to fail" >&2
    exit 1
fi
if run_ct --dir "$CASES_DIR" --list --shard -1/2 >/dev/null 2>&1; then
    echo "FAIL [compiletest_shard_neg]: expected --shard -1/2 to fail" >&2
    exit 1
fi
if run_ct --dir "$CASES_DIR" --list --shard 0/0 >/dev/null 2>&1; then
    echo "FAIL [compiletest_shard_zero]: expected --shard 0/0 to fail" >&2
    exit 1
fi
echo "PASS [compiletest_cli_partition]: --list, exact --filter subset, --shard 0/2+1/2 partition, bounds checks"

# --- 2. -j 1 vs -j 4 deterministic verbose output ---
OUT_J1="$TMP_DIR/j1.out"
OUT_J4="$TMP_DIR/j4.out"
DET_SKIP_NODE=""
if ! command -v node >/dev/null 2>&1; then
    DET_SKIP_NODE="--skip-node"
fi
run_ct --dir "$CASES_DIR" --filter "check" $DET_SKIP_NODE -j 1 -v --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$OUT_J1"
run_ct --dir "$CASES_DIR" --filter "check" $DET_SKIP_NODE -j 4 -v --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$OUT_J4"
sed 's/ ([0-9]*ms.*//g' "$OUT_J1" > "$TMP_DIR/j1.norm"
sed 's/ ([0-9]*ms.*//g' "$OUT_J4" > "$TMP_DIR/j4.norm"
if ! diff -u "$TMP_DIR/j1.norm" "$TMP_DIR/j4.norm"; then
    echo "FAIL [compiletest_parallel_determinism]: -j 1 and -j 4 outputs diverged" >&2
    exit 1
fi
echo "PASS [compiletest_parallel_determinism]: -j 1 and -j 4 produce identical ordered results"

# --- 3. Concurrent per-test cwd isolation inside private caller dir (P1-1 / P1-3) ---
mkdir -p "$TMP_DIR/cwd_caller" "$TMP_DIR/cwd_iso"
echo "preexisting-sentinel" > "$TMP_DIR/cwd_caller/rel_iso.txt"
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
(cd "$TMP_DIR/cwd_caller" && run_ct --dir "$TMP_DIR/cwd_iso" -j 2 --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/cwd_iso.out")
if [ "$(cat "$TMP_DIR/cwd_caller/rel_iso.txt")" != "preexisting-sentinel" ]; then
    echo "FAIL [cwd_isolation_sentinel]: preexisting rel_iso.txt in caller cwd was modified or removed" >&2
    exit 1
fi
echo "PASS [cwd_isolation]: concurrent relative file writes stay isolated and preserve caller rel_iso.txt"

# --- 4. Real OS cwd ignoring stale PWD + relative TMPDIR + @flags --src-root (R2 P1-2, P1-3, P2) ---
mkdir -p "$TMP_DIR/pwd_a/cases" "$TMP_DIR/pwd_b/cases"
cat > "$TMP_DIR/pwd_a/cases/should_fail.sdr" <<'EOF'
// @mode: check
def main(): Void = { let x: Int = "oops"; printLn(f"{x}") }
EOF
cat > "$TMP_DIR/pwd_b/cases/wrong_suite.sdr" <<'EOF'
// @mode: check
def main(): Void = printLn("ok")
EOF
if (cd "$TMP_DIR/pwd_a" && PWD="$TMP_DIR/pwd_b" run_ct --dir cases --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/pwd_stale.out" 2>&1); then
    echo "FAIL [stale_pwd]: compiletest followed stale PWD instead of real OS cwd" >&2
    cat "$TMP_DIR/pwd_stale.out" >&2
    exit 1
fi
grep -Fq "should_fail.sdr" "$TMP_DIR/pwd_stale.out"
echo "PASS [stale_pwd]: resolved --dir against real OS cwd ignoring stale PWD"

mkdir -p "$TMP_DIR/reltmp_caller/localtmp" "$TMP_DIR/reltmp_cases"
cat > "$TMP_DIR/reltmp_cases/ok.sdr" <<'EOF'
// @mode: run
// @expect-stdout: reltmp-ok
def main(): Void = printLn("reltmp-ok")
EOF
(cd "$TMP_DIR/reltmp_caller" && TMPDIR="localtmp" run_ct --dir "$TMP_DIR/reltmp_cases" --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/reltmp.out")
echo "PASS [relative_tmpdir]: relative TMPDIR=localtmp resolved cleanly"

mkdir -p "$TMP_DIR/srcroot_ok/lib"
cat > "$TMP_DIR/srcroot_ok/lib/helper.sdr" <<'EOF'
pub def helperVal(): Int = 42
EOF
cat > "$TMP_DIR/srcroot_ok/main.sdr" <<'EOF'
// @mode: check
// @flags: --src-root lib
use helper.helperVal
def main(): Void = printLn(f"{helperVal()}")
EOF
run_ct --dir "$TMP_DIR/srcroot_ok" --filter "main.sdr" --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/srcroot_ok.out"

mkdir -p "$TMP_DIR/srcroot_cfail/lib"
cat > "$TMP_DIR/srcroot_cfail/lib/helper.sdr" <<'EOF'
pub def helperVal(): Int = 42
EOF
cat > "$TMP_DIR/srcroot_cfail/main.sdr" <<'EOF'
// @mode: check-fail
// @flags: --src-root lib
use helper.helperVal
def main(): Void = printLn(f"{helperVal()}")
EOF
if run_ct --dir "$TMP_DIR/srcroot_cfail" --filter "main.sdr" --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/srcroot_cfail.out" 2>&1; then
    echo "FAIL [srcroot_cfail]: valid program with --src-root lib falsely passed check-fail" >&2
    cat "$TMP_DIR/srcroot_cfail.out" >&2
    exit 1
fi
grep -Fq "unexpected-success" "$TMP_DIR/srcroot_cfail.out"
echo "PASS [flag_src_root]: relative --src-root lib resolved against test dir in check and check-fail"

# --- 5. Helper for negative assertions ---
expect_fail_case() {
    _name="$1"
    _expected_substr="$2"
    _compiler="${3:-$ABS_SIDRA}"
    _out="$TMP_DIR/${_name}.out"
    if run_ct --dir "$TMP_DIR/$_name" --compiler "$_compiler" --runtime "$ABS_RT" > "$_out" 2>&1; then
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

if [ "${SIDRA_SKIP_VERIFY:-0}" != "1" ]; then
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
else
    echo "PASS [skip_verify_neg]: skipped real-Z3 vfail_reason/vok_fails under SIDRA_SKIP_VERIFY=1"
fi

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

# --- 6. check/check-fail evidence regressions ---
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

# --- 7. Strict JSON, schema v2, and VerifyRequest binding regressions (R2 P1-4) ---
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
printf '{"schema_version":2,"ok":true,"file":"%s","proved":0,"failed":1,"unknown":0,"obligations":[{"fn":"f","status":"failed","verdict":"refuted","reason":"counterexample_found"}]}\n' "$last"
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
printf '{"schema_version":2,"ok":false,"file":"%s","proved":0,"failed":1,"unknown":0,"obligations":[{"fn":"f","status":"failed","verdict":"refuted","reason":"counterexample_found"},null]}\n' "$last"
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

cat > "$TMP_DIR/fake_v_wrong_steps.sh" <<'EOF'
#!/bin/sh
for last; do :; done
printf '{"schema_version":2,"ok":true,"file":"%s","mode":"protocol","steps":1,"induction":false,"proved":1,"failed":0,"unknown":0,"obligations":[{"fn":"protocolInvariant","status":"proved","verdict":"proved","reason":"protocol_proved"}]}\n' "$last"
exit 0
EOF
chmod +x "$TMP_DIR/fake_v_wrong_steps.sh"
mkdir -p "$TMP_DIR/v_wrong_steps"
cat > "$TMP_DIR/v_wrong_steps/bad.sdr" <<'EOF'
// @mode: verify-ok
// @flags: --protocol --steps 3
pub verified def f(x: Int): Int = x
EOF
expect_fail_case v_wrong_steps "protocol steps/induction do not match" "$TMP_DIR/fake_v_wrong_steps.sh"

cat > "$TMP_DIR/fake_v_wrong_mode.sh" <<'EOF'
#!/bin/sh
for last; do :; done
printf '{"schema_version":2,"ok":true,"file":"%s","proved":1,"failed":0,"unknown":0,"obligations":[{"fn":"f","status":"proved","verdict":"proved","reason":"proved"}]}\n' "$last"
exit 0
EOF
chmod +x "$TMP_DIR/fake_v_wrong_mode.sh"
mkdir -p "$TMP_DIR/v_wrong_mode"
cat > "$TMP_DIR/v_wrong_mode/bad.sdr" <<'EOF'
// @mode: verify-ok
// @flags: --protocol --steps 3
pub verified def f(x: Int): Int = x
EOF
expect_fail_case v_wrong_mode "response mode does not match" "$TMP_DIR/fake_v_wrong_mode.sh"

cat > "$TMP_DIR/fake_v_bad_verdict.sh" <<'EOF'
#!/bin/sh
for last; do :; done
printf '{"schema_version":2,"ok":true,"file":"%s","proved":1,"failed":0,"unknown":0,"obligations":[{"fn":"f","status":"proved","verdict":"refuted","reason":"counterexample_found"}]}\n' "$last"
exit 0
EOF
chmod +x "$TMP_DIR/fake_v_bad_verdict.sh"
mkdir -p "$TMP_DIR/v_bad_verdict"
cat > "$TMP_DIR/v_bad_verdict/bad.sdr" <<'EOF'
// @mode: verify-ok
pub verified def f(x: Int): Int = x
EOF
expect_fail_case v_bad_verdict "disagrees with status" "$TMP_DIR/fake_v_bad_verdict.sh"

# --- 8. Duplicate @expect-stdout-file in both orders ---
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

# --- 9. Path containment (incl. symlink escape) and @flags escape syntax ---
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

mkdir -p "$TMP_DIR/symlink_sfile"
ln -s "$TMP_DIR/outside.expected" "$TMP_DIR/symlink_sfile/link.expected"
cat > "$TMP_DIR/symlink_sfile/bad.sdr" <<'EOF'
// @mode: run
// @expect-stdout-file: link.expected
def main(): Void = printLn("out")
EOF
expect_fail_case symlink_sfile "relative path inside the test root"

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

# --- 10. Final boundary regressions: --dump-core isolation, trailing-space cwd, --steps 0, empty protocol ---
mkdir -p "$TMP_DIR/dump_core_iso"
printf 'MARKER' > "$TMP_DIR/dump_core_iso/out.sdrcore"
cat > "$TMP_DIR/dump_core_iso/ok.sdr" <<'EOF'
// @mode: ir
// @flags: --no-main --dump-core out.sdrcore
// @expect-ir: define
pub def idVal(x: Int): Int = x
EOF
run_ct --dir "$TMP_DIR/dump_core_iso" --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/dump_core_iso.out"
if [ "$(cat "$TMP_DIR/dump_core_iso/out.sdrcore")" != "MARKER" ]; then
    echo "FAIL [dump_core_isolation]: --dump-core overwrote file in test source directory" >&2
    exit 1
fi
echo "PASS [dump_core_isolation]: --dump-core wrote into isolated temp dir and left source marker untouched"

mkdir -p "$TMP_DIR/dump_core_escape"
cat > "$TMP_DIR/dump_core_escape/bad.sdr" <<'EOF'
// @mode: ir
// @flags: --no-main --dump-core ../escape.sdrcore
pub def idVal(x: Int): Int = x
EOF
expect_fail_case dump_core_escape "escapes the test temp directory"

mkdir -p "$TMP_DIR/dump_core_abs"
cat > "$TMP_DIR/dump_core_abs/bad.sdr" <<'EOF'
// @mode: ir
// @flags: --no-main --dump-core /tmp/abs_escape.sdrcore
pub def idVal(x: Int): Int = x
EOF
expect_fail_case dump_core_abs "must be a relative path inside the test temp directory"

mkdir -p "$TMP_DIR/space/cases" "$TMP_DIR/space /cases"
cat > "$TMP_DIR/space/cases/ok.sdr" <<'EOF'
// @mode: check
def main(): Void = printLn("ok")
EOF
cat > "$TMP_DIR/space /cases/bad.sdr" <<'EOF'
// @mode: check
def main(): Void = { let x: Int = "oops"; printLn(f"{x}") }
EOF
if (cd "$TMP_DIR/space " && run_ct --dir cases --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/trailing_space.out" 2>&1); then
    echo "FAIL [trailing_space_cwd]: stripped trailing space from cwd and ran sibling suite" >&2
    cat "$TMP_DIR/trailing_space.out" >&2
    exit 1
fi
grep -Fq "bad.sdr" "$TMP_DIR/trailing_space.out"
echo "PASS [trailing_space_cwd]: preserved trailing space in cwd and selected the right suite"

SUITE_CR="$(printf '%s/suite\r' "$TMP_DIR")"
mkdir -p "$TMP_DIR/suite" "$SUITE_CR"
cat > "$TMP_DIR/suite/ok.sdr" <<'EOF'
// @mode: check
def main(): Void = printLn("ok")
EOF
cat > "$SUITE_CR/bad.sdr" <<'EOF'
// @mode: check
def main(): Void = { let x: Int = "oops"; printLn(f"{x}") }
EOF
(cd "$SUITE_CR" && run_ct --dir . --list) > "$TMP_DIR/cr_list_dot.out"
if [ "$(cat "$TMP_DIR/cr_list_dot.out")" != "bad.sdr" ]; then
    echo "FAIL [trailing_cr_list_dot]: expected 'bad.sdr', got '$(cat "$TMP_DIR/cr_list_dot.out")'" >&2
    exit 1
fi
run_ct --dir "$SUITE_CR" --list > "$TMP_DIR/cr_list_abs.out"
if [ "$(cat "$TMP_DIR/cr_list_abs.out")" != "bad.sdr" ]; then
    echo "FAIL [trailing_cr_list_abs]: expected 'bad.sdr', got '$(cat "$TMP_DIR/cr_list_abs.out")'" >&2
    exit 1
fi
if (cd "$SUITE_CR" && run_ct --dir . --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/trailing_cr.out" 2>&1); then
    echo "FAIL [trailing_cr_cwd]: stripped trailing CR from cwd and ran sibling suite" >&2
    cat "$TMP_DIR/trailing_cr.out" >&2
    exit 1
fi
grep -Fq "bad.sdr" "$TMP_DIR/trailing_cr.out"
echo "PASS [trailing_cr_cwd]: preserved trailing CR (0x0D) across --list and execution"

if [ "${SIDRA_SKIP_VERIFY:-0}" != "1" ]; then
    mkdir -p "$TMP_DIR/proto_zero_ok"
    cat > "$TMP_DIR/proto_zero_ok/ok.sdr" <<'EOF'
// @mode: verify-ok
// @flags: --protocol --steps 0 --timeout 10000
data CState { val: Int }
pub verified def protocolInit(): CState = CState { val: 0 }
pub verified def protocolStep_inc(s: CState): CState = CState { val: s.val + 1 }
pub verified def protocolInvariant(s: CState): Bool = s.val <= 1
EOF
    run_ct --dir "$TMP_DIR/proto_zero_ok" --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/proto_zero_ok.out"
    echo "PASS [proto_zero_ok]: non-inductive --protocol --steps 0 accepted"
else
    echo "PASS [skip_verify_proto_zero_ok]: skipped real-Z3 proto_zero_ok under SIDRA_SKIP_VERIFY=1"
fi

mkdir -p "$TMP_DIR/proto_ind_zero"
cat > "$TMP_DIR/proto_ind_zero/bad.sdr" <<'EOF'
// @mode: verify-ok
// @flags: --protocol --induction --steps 0
data CState { val: Int }
pub verified def protocolInit(): CState = CState { val: 0 }
pub verified def protocolStep_inc(s: CState): CState = CState { val: s.val + 1 }
pub verified def protocolInvariant(s: CState): Bool = s.val <= 1
EOF
expect_fail_case proto_ind_zero "invalid combination"

cat > "$TMP_DIR/fake_proto_empty.sh" <<'EOF'
#!/bin/sh
for last; do :; done
printf '{"schema_version":2,"ok":true,"file":"%s","mode":"protocol","steps":3,"induction":false,"proved":0,"failed":0,"unknown":0,"obligations":[]}\n' "$last"
exit 0
EOF
chmod +x "$TMP_DIR/fake_proto_empty.sh"
mkdir -p "$TMP_DIR/proto_empty"
cat > "$TMP_DIR/proto_empty/bad.sdr" <<'EOF'
// @mode: verify-ok
// @flags: --protocol --steps 3
data CState { val: Int }
pub verified def protocolInit(): CState = CState { val: 0 }
pub verified def protocolStep_inc(s: CState): CState = CState { val: s.val + 1 }
pub verified def protocolInvariant(s: CState): Bool = s.val <= 1
EOF
expect_fail_case proto_empty "exactly one non-bounded obligation" "$TMP_DIR/fake_proto_empty.sh"

# --- 11. Phase 2 directive regressions: build-fail, expect-stderr-any(-ci), forbid-stderr, env, --skip-verify ---
mkdir -p "$TMP_DIR/p2_pos"
cat > "$TMP_DIR/p2_pos/bfail.sdr" <<'EOF'
// @mode: build-fail
// @env: SIDRA_JOBS=1
// @expect-stderr: error[type]
// @expect-stderr-any: mismatch || expected `Int`
// @expect-stderr-any-ci: STRING || NONEXISTENT
// @forbid-stderr: ICE
def main(): Void = { let x: Int = "oops"; printLn(f"{x}") }
EOF
cat > "$TMP_DIR/p2_pos/vskip.sdr" <<'EOF'
// @mode: verify-ok
pub verified def badDec(x: Int): Int
    requires x >= 0
    ensures r -> r >= 0
= x - 1
EOF
run_ct --dir "$TMP_DIR/p2_pos" --skip-verify --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/p2_pos.out"
grep -Fq "1 skipped(verify)" "$TMP_DIR/p2_pos.out"
echo "PASS [p2_directives_and_skip_verify]: build-fail, @env, @expect-stderr-any(-ci), @forbid-stderr, --skip-verify"

mkdir -p "$TMP_DIR/p2_forbid_stderr"
cat > "$TMP_DIR/p2_forbid_stderr/bad.sdr" <<'EOF'
// @mode: check-fail
// @expect-stderr: error[type]
// @forbid-stderr: expected `Int`
def main(): Void = { let x: Int = "oops"; printLn(f"{x}") }
EOF
expect_fail_case p2_forbid_stderr "forbidden-stderr-present"

mkdir -p "$TMP_DIR/p2_bfail_ok"
cat > "$TMP_DIR/p2_bfail_ok/bad.sdr" <<'EOF'
// @mode: build-fail
def main(): Void = printLn("valid")
EOF
expect_fail_case p2_bfail_ok "unexpected-success"

mkdir -p "$TMP_DIR/p2_any_missing"
cat > "$TMP_DIR/p2_any_missing/bad.sdr" <<'EOF'
// @mode: check-fail
// @expect-stderr-any: alpha_missing_xyz || beta_missing_xyz
def main(): Void = { let x: Int = "oops"; printLn(f"{x}") }
EOF
expect_fail_case p2_any_missing "missing-expected-stderr"

mkdir -p "$TMP_DIR/p2_bad_env"
cat > "$TMP_DIR/p2_bad_env/bad.sdr" <<'EOF'
// @mode: check
// @env: BADENV_NO_EQUALS
def main(): Void = ()
EOF
expect_fail_case p2_bad_env "@env needs non-empty KEY=VALUE"

# --- 12. Round 1 parity regressions: quoted trailing space, path stripping, same-line order, @env value, --skip-verify ---
cat > "$TMP_DIR/fake_at_byte_hit.sh" <<'EOF'
#!/bin/sh
for last; do :; done
printf '{"ok":false,"file":"%s","errors":["Pod error at byte 42"],"warnings":[]}\n' "$last"
exit 1
EOF
chmod +x "$TMP_DIR/fake_at_byte_hit.sh"
mkdir -p "$TMP_DIR/p2_at_byte_hit"
cat > "$TMP_DIR/p2_at_byte_hit/bad.sdr" <<'EOF'
// @mode: check-fail
// @expect-stderr: Pod error
// @forbid-stderr: "at byte "
def main(): Void = ()
EOF
expect_fail_case p2_at_byte_hit "forbidden-stderr-present" "$TMP_DIR/fake_at_byte_hit.sh"

cat > "$TMP_DIR/fake_at_byte_clean.sh" <<'EOF'
#!/bin/sh
for last; do :; done
printf '{"ok":false,"file":"%s","errors":["Pod error at byte_ok"],"warnings":[]}\n' "$last"
exit 1
EOF
chmod +x "$TMP_DIR/fake_at_byte_clean.sh"
mkdir -p "$TMP_DIR/p2_at_byte_clean"
cat > "$TMP_DIR/p2_at_byte_clean/ok.sdr" <<'EOF'
// @mode: check-fail
// @expect-stderr: Pod error
// @forbid-stderr: "at byte "
def main(): Void = ()
EOF
run_ct --dir "$TMP_DIR/p2_at_byte_clean" --compiler "$TMP_DIR/fake_at_byte_clean.sh" --runtime "$ABS_RT" > "$TMP_DIR/p2_at_byte_clean.out"
echo "PASS [p2_forbid_trailing_space]: quoted \"at byte \" preserves trailing space"

cat > "$TMP_DIR/fake_path_only.sh" <<'EOF'
#!/bin/sh
for last; do :; done
printf '{"ok":false,"file":"%s","errors":["%s:1:1: error[type]: unrelated orphan"],"warnings":[]}\n' "$last" "$last"
exit 1
EOF
chmod +x "$TMP_DIR/fake_path_only.sh"
mkdir -p "$TMP_DIR/p2_strip_path"
cat > "$TMP_DIR/p2_strip_path/rawptr_fake.sdr" <<'EOF'
// @mode: check-fail
// @expect-stderr: rawptr
def main(): Void = ()
EOF
expect_fail_case p2_strip_path "missing-expected-stderr" "$TMP_DIR/fake_path_only.sh"

cat > "$TMP_DIR/fake_line_split.sh" <<'EOF'
#!/bin/sh
for last; do :; done
printf '{"ok":false,"file":"%s","errors":["first error here","second detail here"],"warnings":[]}\n' "$last"
exit 1
EOF
chmod +x "$TMP_DIR/fake_line_split.sh"
mkdir -p "$TMP_DIR/p2_line_split"
cat > "$TMP_DIR/p2_line_split/bad.sdr" <<'EOF'
// @mode: check-fail
// @expect-stderr-line: first ;; second
def main(): Void = ()
EOF
expect_fail_case p2_line_split "missing ordered same-line stderr segments" "$TMP_DIR/fake_line_split.sh"

cat > "$TMP_DIR/fake_line_rev.sh" <<'EOF'
#!/bin/sh
for last; do :; done
printf '{"ok":false,"file":"%s","errors":["second then first"],"warnings":[]}\n' "$last"
exit 1
EOF
chmod +x "$TMP_DIR/fake_line_rev.sh"
mkdir -p "$TMP_DIR/p2_line_rev"
cat > "$TMP_DIR/p2_line_rev/bad.sdr" <<'EOF'
// @mode: check-fail
// @expect-stderr-line: first ;; second
def main(): Void = ()
EOF
expect_fail_case p2_line_rev "missing ordered same-line stderr segments" "$TMP_DIR/fake_line_rev.sh"

cat > "$TMP_DIR/fake_line_ok.sh" <<'EOF'
#!/bin/sh
for last; do :; done
printf '{"ok":false,"file":"%s","errors":["unrelated line","prefix first mid second suffix"],"warnings":[]}\n' "$last"
exit 1
EOF
chmod +x "$TMP_DIR/fake_line_ok.sh"
mkdir -p "$TMP_DIR/p2_line_ok"
cat > "$TMP_DIR/p2_line_ok/ok.sdr" <<'EOF'
// @mode: check-fail
// @expect-stderr-line: first ;; second
def main(): Void = ()
EOF
run_ct --dir "$TMP_DIR/p2_line_ok" --compiler "$TMP_DIR/fake_line_ok.sh" --runtime "$ABS_RT" > "$TMP_DIR/p2_line_ok.out"
echo "PASS [p2_line_seq]: ordered same-line matching accepts in-order and rejects split/reversed"

mkdir -p "$TMP_DIR/p2_env_val"
cat > "$TMP_DIR/p2_env_val/ok.sdr" <<'EOF'
// @mode: run
// @env: CT_TEST_VAL=a=b c
// @env: CT_EMPTY=
// @expect-stdout: [a=b c]|[]
use sys.env.getEnv
def main(): Void = {
    let v1 = match getEnv("CT_TEST_VAL") { Some(s) -> s, None -> "NONE" };
    let v2 = match getEnv("CT_EMPTY") { Some(s) -> s, None -> "NONE" };
    printLn(f"[{v1}]|[{v2}]")
}
EOF
run_ct --dir "$TMP_DIR/p2_env_val" --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/p2_env_val.out"
echo "PASS [p2_env_val]: @env preserves spaces, second '=', and empty value"

cat > "$TMP_DIR/fake_bfail_stdout.sh" <<'EOF'
#!/bin/sh
printf 'onlystdout\n'
exit 1
EOF
chmod +x "$TMP_DIR/fake_bfail_stdout.sh"
mkdir -p "$TMP_DIR/p2_bfail_stdout"
cat > "$TMP_DIR/p2_bfail_stdout/ok.sdr" <<'EOF'
// @mode: build-fail
// @expect-stderr: onlystdout
def main(): Void = ()
EOF
run_ct --dir "$TMP_DIR/p2_bfail_stdout" --compiler "$TMP_DIR/fake_bfail_stdout.sh" --runtime "$ABS_RT" > "$TMP_DIR/p2_bfail_stdout.out"
echo "PASS [p2_bfail_combined]: build-fail matches combined stdout+stderr"

# Confirm --skip-verify makes zero real verify invocations on verify-ok / verify-fail
VERIFY_LOG="$TMP_DIR/verify_calls.log"
: > "$VERIFY_LOG"
cat > "$TMP_DIR/fake_verify_spy.sh" <<EOF
#!/bin/sh
if [ "\${1:-}" = "verify" ]; then
    echo "verify \$*" >> "$VERIFY_LOG"
fi
exec "$ABS_SIDRA" "\$@"
EOF
chmod +x "$TMP_DIR/fake_verify_spy.sh"
mkdir -p "$TMP_DIR/p2_skip_spy"
cat > "$TMP_DIR/p2_skip_spy/v1.sdr" <<'EOF'
// @mode: verify-ok
pub verified def id(x: Int): Int = x
EOF
cat > "$TMP_DIR/p2_skip_spy/v2.sdr" <<'EOF'
// @mode: verify-fail
// @expect-verify-fail: fn=badDec reason=counterexample_found
pub verified def badDec(x: Int): Int
    requires x >= 0
    ensures r -> r >= 0
= x - 1
EOF
cat > "$TMP_DIR/p2_skip_spy/c1.sdr" <<'EOF'
// @mode: check
def main(): Void = printLn("ok")
EOF
run_ct --dir "$TMP_DIR/p2_skip_spy" --skip-verify --compiler "$TMP_DIR/fake_verify_spy.sh" --runtime "$ABS_RT" > "$TMP_DIR/p2_skip_spy.out"
if [ -s "$VERIFY_LOG" ]; then
    echo "FAIL [p2_skip_verify_spy]: --skip-verify still invoked verify:" >&2
    cat "$VERIFY_LOG" >&2
    exit 1
fi
echo "PASS [p2_skip_verify_spy]: --skip-verify performed 0 verify invocations"

# --- 13. Round 2 structured location isolation regressions (real sidra2 + note suffix) ---
mkdir -p "$TMP_DIR/r2_demo_expect"
cat > "$TMP_DIR/r2_demo_expect/demo.sdr" <<'EOF'
// @mode: check-fail
// @expect-stderr: AlphaBeta
def main(): Void = { let x: Int = "Alphademo.sdrBeta"; printLn(f"{x}") }
EOF
expect_fail_case r2_demo_expect "missing-expected-stderr"

mkdir -p "$TMP_DIR/r2_demo_forbid"
cat > "$TMP_DIR/r2_demo_forbid/demo.sdr" <<'EOF'
// @mode: check-fail
// @forbid-stderr: Alphademo.sdrBeta
def main(): Void = { let x: Int = "Alphademo.sdrBeta"; printLn(f"{x}") }
EOF
expect_fail_case r2_demo_forbid "forbidden-stderr-present"

mkdir -p "$TMP_DIR/r2_demo_both"
cat > "$TMP_DIR/r2_demo_both/demo.sdr" <<'EOF'
// @mode: check-fail
// @expect-stderr: AlphaBeta
// @forbid-stderr: Alphademo.sdrBeta
def main(): Void = { let x: Int = "Alphademo.sdrBeta"; printLn(f"{x}") }
EOF
expect_fail_case r2_demo_both "missing-expected-stderr"

mkdir -p "$TMP_DIR/r2_demo_body_same"
cat > "$TMP_DIR/r2_demo_body_same/demo.sdr" <<'EOF'
// @mode: check-fail
// @expect-stderr: demo.sdr
def main(): Void = { let x: Int = "demo.sdr"; printLn(f"{x}") }
EOF
run_ct --dir "$TMP_DIR/r2_demo_body_same" --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/r2_demo_body_same.out"
echo "PASS [r2_demo_body_same]: filename literal inside diagnostic body preserved verbatim"

cat > "$TMP_DIR/fake_note_path_only.sh" <<'EOF'
#!/bin/sh
for last; do :; done
printf '{"ok":false,"file":"%s","errors":["%s:2:5: error[type]: unrelated mismatch\\n  note: see declaration (%s:1:1)"],"warnings":[]}\n' "$last" "$last" "$last"
exit 1
EOF
chmod +x "$TMP_DIR/fake_note_path_only.sh"
mkdir -p "$TMP_DIR/r2_note_path_only"
cat > "$TMP_DIR/r2_note_path_only/rawptr_note.sdr" <<'EOF'
// @mode: check-fail
// @expect-stderr: rawptr
def main(): Void = ()
EOF
expect_fail_case r2_note_path_only "missing-expected-stderr" "$TMP_DIR/fake_note_path_only.sh"

# --- 14. Built-in in-process `sidra compiletest` parity, positional targets, multi-error & lints ---
INPROC_J1="$TMP_DIR/inproc_j1.out"
INPROC_J4="$TMP_DIR/inproc_j4.out"
SUBPROC_OUT="$TMP_DIR/subproc_parity.out"
"$ABS_SIDRA" compiletest --dir "$CASES_DIR/check_fail" -j 1 -v --runtime "$ABS_RT" > "$INPROC_J1"
"$ABS_SIDRA" compiletest --dir "$CASES_DIR/check_fail" -j 4 -v --runtime "$ABS_RT" > "$INPROC_J4"
"$ABS_SIDRA" compiletest --dir "$CASES_DIR/check_fail" -j 4 -v --subprocess --runtime "$ABS_RT" > "$SUBPROC_OUT"
sed 's/ ([0-9]*ms.*//g' "$INPROC_J1" > "$TMP_DIR/inproc_j1.norm"
sed 's/ ([0-9]*ms.*//g' "$INPROC_J4" > "$TMP_DIR/inproc_j4.norm"
sed 's/ ([0-9]*ms.*//g' "$SUBPROC_OUT" > "$TMP_DIR/subproc_parity.norm"
if ! diff -u "$TMP_DIR/inproc_j1.norm" "$TMP_DIR/inproc_j4.norm"; then
    echo "FAIL [inproc_parallel_determinism]: in-process -j 1 and -j 4 outputs diverged" >&2
    exit 1
fi
if ! diff -u "$TMP_DIR/inproc_j4.norm" "$TMP_DIR/subproc_parity.norm"; then
    echo "FAIL [inproc_subproc_parity]: in-process and --subprocess outputs diverged on check_fail" >&2
    exit 1
fi
echo "PASS [inproc_compiletest_parity]: in-process -j 1/-j 4 and --subprocess outputs match identically"

# Positional <dir|files...> targets + multi-error + line-number + lint deny in-process
mkdir -p "$TMP_DIR/inproc_pos"
cat > "$TMP_DIR/inproc_pos/multi_err.sdr" <<'EOF'
// @mode: check-fail
// @expect-stderr-line: error[type] ;; expected `Int`
// @expect-stderr-line: error[type] ;; expected `Bool`
// @expect-stderr: line 6:
// @expect-stderr: line 7:
def bad1(): Int = "not_int"
def bad2(): Bool = 123
def main(): Void = ()
EOF
cat > "$TMP_DIR/inproc_pos/lint_warn.sdr" <<'EOF'
// @mode: check
def mkVal(): Result Int String = Ok(1)
def main(): Void = {
    let unused = mkVal();
    ()
}
EOF
cat > "$TMP_DIR/inproc_pos/lint_deny.sdr" <<'EOF'
// @mode: check-fail
// @flags: -Dunused-result
// @expect-stderr: error[unused-result]: unused 'Result' binding 'unused'
def mkVal(): Result Int String = Ok(1)
def main(): Void = {
    let unused = mkVal();
    ()
}
EOF
"$ABS_SIDRA" compiletest -j 2 --runtime "$ABS_RT" \
    "$TMP_DIR/inproc_pos/multi_err.sdr" \
    "$TMP_DIR/inproc_pos/lint_warn.sdr" \
    "$TMP_DIR/inproc_pos/lint_deny.sdr" > "$TMP_DIR/inproc_pos_files.out"
grep -Fq "3 passed, 0 failed" "$TMP_DIR/inproc_pos_files.out"
"$ABS_SIDRA" compiletest -j 2 --runtime "$ABS_RT" "$TMP_DIR/inproc_pos" > "$TMP_DIR/inproc_pos_dir.out"
grep -Fq "3 passed, 0 failed" "$TMP_DIR/inproc_pos_dir.out"
echo "PASS [inproc_positional_multi_err_lint]: positional file/dir targets, multi-error lines, and -D lint promotion work in-process"

# --- 15. R1 regressions: `=` option parity, `@env: SIDRA_JOBS=4`, and `-j 16` single stdlib decode ---
mkdir -p "$TMP_DIR/r1_ct_eq"
for pair in "src_root_eq:--src-root=." "pkg_eq:--pkg=p=." "dep_eq:--dep=foo=p"; do
    cname="${pair%%:*}"
    cflag="${pair#*:}"
    cat > "$TMP_DIR/r1_ct_eq/${cname}.sdr" <<EOF
// @mode: check
// @flags: $cflag
def main(): Void = ()
EOF
    if "$ABS_SIDRA" compiletest --runtime "$ABS_RT" "$TMP_DIR/r1_ct_eq/${cname}.sdr" > "$TMP_DIR/r1_${cname}_inproc.out" 2>&1; then
        echo "FAIL [r1_eq_flag_${cname}]: in-process compiletest unexpectedly accepted '$cflag'" >&2
        cat "$TMP_DIR/r1_${cname}_inproc.out" >&2
        exit 1
    fi
    if "$ABS_SIDRA" compiletest --subprocess --runtime "$ABS_RT" "$TMP_DIR/r1_ct_eq/${cname}.sdr" > "$TMP_DIR/r1_${cname}_sub.out" 2>&1; then
        echo "FAIL [r1_eq_flag_${cname}]: subprocess compiletest unexpectedly accepted '$cflag'" >&2
        cat "$TMP_DIR/r1_${cname}_sub.out" >&2
        exit 1
    fi
done
echo "PASS [r1_eq_option_parity]: '='-joined --src-root=/--pkg=/--dep= rejected identically in-process and subprocess"

mkdir -p "$TMP_DIR/r1_ct_env"
python3 - "$TMP_DIR/r1_ct_env/jobs4.sdr" <<'PY'
import sys
lines = [
    "// @mode: check",
    "// @flags: --no-cache",
    "// @env: SIDRA_JOBS=4",
    "// @expect-stderr: jobs=4",
]
for i in range(80):
    lines.append(f"def fn_{i}(x: Int): Int = x + {i}")
lines.append("def main(): Void = ()")
open(sys.argv[1], "w").write("\n".join(lines) + "\n")
PY
SIDRA_TIME_PHASES=1 "$ABS_SIDRA" compiletest --runtime "$ABS_RT" "$TMP_DIR/r1_ct_env/jobs4.sdr" > "$TMP_DIR/r1_jobs4_inproc.out" 2>&1
grep -Fq "1 passed, 0 failed" "$TMP_DIR/r1_jobs4_inproc.out"
SIDRA_TIME_PHASES=1 "$ABS_SIDRA" compiletest --subprocess --runtime "$ABS_RT" "$TMP_DIR/r1_ct_env/jobs4.sdr" > "$TMP_DIR/r1_jobs4_sub.out" 2>&1
grep -Fq "1 passed, 0 failed" "$TMP_DIR/r1_jobs4_sub.out"
echo "PASS [r1_env_sidra_jobs]: @env SIDRA_JOBS=4 and inherited SIDRA_TIME_PHASES=1 honored identically"

mkdir -p "$TMP_DIR/r1_j16_decode"
python3 - "$TMP_DIR/r1_j16_decode" <<'PY'
import os, sys
d = sys.argv[1]
for i in range(32):
    p = os.path.join(d, f"c_{i:02d}.sdr")
    open(p, "w").write(
        "// @mode: check\n"
        "use std.result.{Result, Ok, Err, mapResult}\n"
        "use std.convert.{From, from}\n"
        f"def f_{i}(x: Int): Result Int String = mapResult(Ok(from(x) + {i}), v -> v + 1)\n"
        "def main(): Void = ()\n"
    )
PY
SIDRA_TRACE_PREBAKED_DECODE=1 "$ABS_SIDRA" compiletest -j 16 --runtime "$ABS_RT" --dir "$TMP_DIR/r1_j16_decode" > "$TMP_DIR/r1_j16.out" 2> "$TMP_DIR/r1_j16.err"
grep -Fq "32 passed, 0 failed" "$TMP_DIR/r1_j16.out"
python3 - "$TMP_DIR/r1_j16.err" <<'PY'
import collections, sys
txt = open(sys.argv[1]).read()
counts = collections.Counter(line.strip() for line in txt.splitlines() if line.strip().startswith("prebaked_decode:"))
assert counts, f"expected prebaked_decode trace lines, got:\n{txt}"
dups = {k: v for k, v in counts.items() if v != 1}
assert not dups, f"duplicate concurrent prebaked stdlib decodes under -j 16: {dups}"
assert counts.get("prebaked_decode:std.result") == 1, f"expected std.result decoded once: {counts}"
assert counts.get("prebaked_decode:std.convert") == 1, f"expected std.convert decoded once: {counts}"
PY
echo "PASS [r1_j16_single_decode]: -j 16 cold start decoded & immortalized every builtin stdlib module strictly once"

# --- 16. Single-process `sidra verify --batch` (multi-file, overlays, R1 cache/freshness/lint regressions) ---
if [ "${SIDRA_SKIP_VERIFY:-0}" != "1" ]; then
    mkdir -p "$TMP_DIR/vbatch"
    cat > "$TMP_DIR/vbatch/k1.sdr" <<'EOF'
pub verified def clampNonNeg(x: Int): Int
    ensures r -> r >= 0 && (x >= 0 ==> r == x) && (x < 0 ==> r == 0)
= if (x < 0) 0 else x
EOF
    cat > "$TMP_DIR/vbatch/k2.sdr" <<'EOF'
pub verified def absDiff(a: Int, b: Int): Int
    requires a >= -1000 && a <= 1000 && b >= -1000 && b <= 1000
    ensures r -> r >= 0
= if (a >= b) a - b else b - a
EOF
    "$ABS_SIDRA" verify --batch --json --no-project --no-cache \
        "$TMP_DIR/vbatch/k1.sdr" "$TMP_DIR/vbatch/k2.sdr" > "$TMP_DIR/vbatch_files.json"
    python3 - "$TMP_DIR/vbatch_files.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
assert d["schema_version"] == 2 and d["batch"] is True and d["ok"] is True
assert d["total"] == 2 and d["passed"] == 2 and d["failed"] == 0
assert len(d["results"]) == 2
assert d["results"][0]["exit_code"] == 0 and d["results"][0]["result"]["ok"] is True
assert d["results"][1]["exit_code"] == 0 and d["results"][1]["result"]["ok"] is True
PY
    cat > "$TMP_DIR/vbatch/jobs.jsonl" <<EOF
{"id": "clean_1", "file": "$TMP_DIR/vbatch/k1.sdr"}
{"id": "mut_1", "file": "$TMP_DIR/vbatch/k1.sdr", "replacements": [{"path": "$TMP_DIR/vbatch/k1.sdr", "old": "if (x < 0) 0 else x", "new": "x"}]}
{"id": "clean_2", "file": "$TMP_DIR/vbatch/k1.sdr"}
EOF
    if "$ABS_SIDRA" verify --batch --json --no-project --no-cache "$TMP_DIR/vbatch/jobs.jsonl" > "$TMP_DIR/vbatch_mut.json"; then
        echo "FAIL [verify_batch_mutant]: expected exit code 1 when a batch job fails" >&2
        cat "$TMP_DIR/vbatch_mut.json" >&2
        exit 1
    fi
    python3 - "$TMP_DIR/vbatch_mut.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
assert d["schema_version"] == 2 and d["batch"] is True and d["ok"] is False
assert d["total"] == 3 and d["passed"] == 2 and d["failed"] == 1
assert d["results"][0]["id"] == "clean_1" and d["results"][0]["exit_code"] == 0 and d["results"][0]["result"]["ok"] is True
assert d["results"][1]["id"] == "mut_1" and d["results"][1]["exit_code"] == 1 and d["results"][1]["result"]["ok"] is False and d["results"][1]["result"]["failed"] >= 1
assert d["results"][2]["id"] == "clean_2" and d["results"][2]["exit_code"] == 0 and d["results"][2]["result"]["ok"] is True
PY
    echo "PASS [verify_batch]: multi-file CLI batch, JSONL replacement overlay refutation, and per-job isolation verified"

    # R1 P1 #1: Symlinked entry aliases resolving different sibling leaves (`A->B` and `B->A` + result.file)
    mkdir -p "$TMP_DIR/r1_alias/a" "$TMP_DIR/r1_alias/b"
    cat > "$TMP_DIR/r1_alias/shared.sdr" <<'EOF'
use leaf.leafValue
pub verified def root(x: Int): Int
    ensures r -> r == x
= leafValue(x)
EOF
    cat > "$TMP_DIR/r1_alias/a/leaf.sdr" <<'EOF'
pub def leafValue(x: Int): Int = x
EOF
    cat > "$TMP_DIR/r1_alias/b/leaf.sdr" <<'EOF'
pub def leafValue(x: Int): Int = 42
EOF
    ln -s ../shared.sdr "$TMP_DIR/r1_alias/a/main.sdr"
    ln -s ../shared.sdr "$TMP_DIR/r1_alias/b/main.sdr"
    cat > "$TMP_DIR/r1_alias/ab.jsonl" <<EOF
{"id": "a", "file": "$TMP_DIR/r1_alias/a/main.sdr", "src_root": "$TMP_DIR/r1_alias"}
{"id": "b", "file": "$TMP_DIR/r1_alias/b/main.sdr", "src_root": "$TMP_DIR/r1_alias"}
EOF
    cat > "$TMP_DIR/r1_alias/ba.jsonl" <<EOF
{"id": "b", "file": "$TMP_DIR/r1_alias/b/main.sdr", "src_root": "$TMP_DIR/r1_alias"}
{"id": "a", "file": "$TMP_DIR/r1_alias/a/main.sdr", "src_root": "$TMP_DIR/r1_alias"}
EOF
    if "$ABS_SIDRA" verify --batch --json --no-cache "$TMP_DIR/r1_alias/ab.jsonl" > "$TMP_DIR/r1_alias_ab.json"; then
        echo "FAIL [r1_alias_ab]: expected exit 1 for A->B" >&2; exit 1
    fi
    if "$ABS_SIDRA" verify --batch --json --no-cache "$TMP_DIR/r1_alias/ba.jsonl" > "$TMP_DIR/r1_alias_ba.json"; then
        echo "FAIL [r1_alias_ba]: expected exit 1 for B->A" >&2; exit 1
    fi
    python3 - "$TMP_DIR/r1_alias_ab.json" "$TMP_DIR/r1_alias_ba.json" "$TMP_DIR/r1_alias" <<'PY'
import json, sys
ab, ba, root = json.load(open(sys.argv[1])), json.load(open(sys.argv[2])), sys.argv[3]
assert [r["exit_code"] for r in ab["results"]] == [0, 1], ab
assert [r["result"]["file"] for r in ab["results"]] == [f"{root}/a/main.sdr", f"{root}/b/main.sdr"], ab
assert [r["exit_code"] for r in ba["results"]] == [1, 0], ba
assert [r["result"]["file"] for r in ba["results"]] == [f"{root}/b/main.sdr", f"{root}/a/main.sdr"], ba
PY
    echo "PASS [r1_symlink_alias_core_key]: symlinked entries keep distinct dependency graphs and exact result.file"

    # R1 P1 #2: Live transitive dependency modification invalidates CoreProgram cache and replacement base cache
    mkdir -p "$TMP_DIR/r1_fresh"
    cat > "$TMP_DIR/r1_fresh/main.sdr" <<'EOF'
use leaf.leafValue
pub verified def root(x: Int): Int
    ensures r -> r == x
= leafValue(x)
EOF
    cat > "$TMP_DIR/r1_fresh/leaf.sdr" <<'EOF'
pub def leafValue(x: Int): Int = x
EOF
    cat > "$TMP_DIR/r1_fresh/mut_z3.sh" <<EOF
#!/bin/sh
printf '%s\n' 'pub def leafValue(x: Int): Int = 42' > "$TMP_DIR/r1_fresh/leaf.sdr"
exec z3 "\$@"
EOF
    chmod +x "$TMP_DIR/r1_fresh/mut_z3.sh"
    cat > "$TMP_DIR/r1_fresh/core_fresh.jsonl" <<EOF
{"id": "j1", "file": "$TMP_DIR/r1_fresh/main.sdr", "src_root": "$TMP_DIR/r1_fresh", "solver": "$TMP_DIR/r1_fresh/mut_z3.sh"}
{"id": "j2", "file": "$TMP_DIR/r1_fresh/main.sdr", "src_root": "$TMP_DIR/r1_fresh"}
EOF
    if "$ABS_SIDRA" verify --batch --json --no-cache "$TMP_DIR/r1_fresh/core_fresh.jsonl" > "$TMP_DIR/r1_core_fresh.json"; then
        echo "FAIL [r1_core_fresh]: expected exit 1 after transitive leaf edit" >&2; exit 1
    fi
    cat > "$TMP_DIR/r1_fresh/leaf.sdr" <<'EOF'
pub def leafValue(x: Int): Int = x
EOF
    cat > "$TMP_DIR/r1_fresh/base_fresh.jsonl" <<EOF
{"id": "r1", "file": "$TMP_DIR/r1_fresh/main.sdr", "src_root": "$TMP_DIR/r1_fresh", "solver": "$TMP_DIR/r1_fresh/mut_z3.sh", "replacements": [{"path": "$TMP_DIR/r1_fresh/leaf.sdr", "old": "= x", "new": "= x + 0"}]}
{"id": "r2", "file": "$TMP_DIR/r1_fresh/main.sdr", "src_root": "$TMP_DIR/r1_fresh", "replacements": [{"path": "$TMP_DIR/r1_fresh/leaf.sdr", "old": "= x", "new": "= x - 0"}]}
EOF
    if "$ABS_SIDRA" verify --batch --json --no-cache "$TMP_DIR/r1_fresh/base_fresh.jsonl" > "$TMP_DIR/r1_base_fresh.json"; then
        echo "FAIL [r1_base_fresh]: expected exit 1 after replacement base file changed on disk" >&2; exit 1
    fi
    python3 - "$TMP_DIR/r1_core_fresh.json" "$TMP_DIR/r1_base_fresh.json" <<'PY'
import json, sys
cf, bf = json.load(open(sys.argv[1])), json.load(open(sys.argv[2]))
assert [r["exit_code"] for r in cf["results"]] == [0, 1], cf
assert [r["exit_code"] for r in bf["results"]] == [0, 1], bf
assert "anchor not found" in bf["results"][1]["result"].get("error", ""), bf
PY
    echo "PASS [r1_dep_and_base_freshness]: transitive dep edits invalidate Core cache and replacement base cache"

    # R1 P1 #3: Same-file overlay + replacement composes replacement on top of overlay
    mkdir -p "$TMP_DIR/r1_ovrep"
    cat > "$TMP_DIR/r1_ovrep/two.sdr" <<'EOF'
pub verified def f(x: Int): Int
    ensures r -> r == x
= x + 1 + 0
EOF
    cat > "$TMP_DIR/r1_ovrep/both.jsonl" <<EOF
{"id": "ov_plus_rep", "file": "$TMP_DIR/r1_ovrep/two.sdr", "overlays": [{"path": "$TMP_DIR/r1_ovrep/two.sdr", "content": "pub verified def f(x: Int): Int\n    ensures r -> r == x\n= x + 1 + 3\n"}], "replacements": [{"path": "$TMP_DIR/r1_ovrep/two.sdr", "old": "x + 1", "new": "x"}]}
{"id": "ov_anchor_only", "file": "$TMP_DIR/r1_ovrep/two.sdr", "overlays": [{"path": "$TMP_DIR/r1_ovrep/two.sdr", "content": "pub verified def f(x: Int): Int\n    ensures r -> r == x\n= x + 99\n"}], "replacements": [{"path": "$TMP_DIR/r1_ovrep/two.sdr", "old": "x + 99", "new": "x"}]}
EOF
    if "$ABS_SIDRA" verify --batch --json --no-project --no-cache "$TMP_DIR/r1_ovrep/both.jsonl" > "$TMP_DIR/r1_ovrep.json"; then
        echo "FAIL [r1_ovrep]: expected exit 1 when overlay+replacement yields x + 3" >&2; exit 1
    fi
    python3 - "$TMP_DIR/r1_ovrep.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
assert [r["exit_code"] for r in d["results"]] == [1, 0], d
assert d["results"][0]["result"]["failed"] >= 1, d
assert d["results"][1]["result"]["ok"] is True, d
PY
    echo "PASS [r1_overlay_plus_replacement]: same-file replacements compose on top of overlay text"

    # R1 P1 #4: Project manifest [lints] unused-result = "deny" stays isolated per batch item
    mkdir -p "$TMP_DIR/r1_lint/strict/src" "$TMP_DIR/r1_lint/free"
    cat > "$TMP_DIR/r1_lint/strict/sidra.toml" <<'EOF'
name = "strict_pkg"
version = "0.1.0"
entry = "src/main.sdr"

[lints]
unused-result = "deny"
EOF
    cat > "$TMP_DIR/r1_lint/strict/src/main.sdr" <<'EOF'
pub verified def okId(x: Int): Int
    ensures r -> r == x
= x
def main(): Void = ()
EOF
    cat > "$TMP_DIR/r1_lint/strict/src/bad_lint.sdr" <<'EOF'
def mkVal(): Result Int String = Ok(1)
pub verified def okId(x: Int): Int
    ensures r -> r == x
= x
def useBad(): Void = { let unused = mkVal(); () }
EOF
    cat > "$TMP_DIR/r1_lint/free/a.sdr" <<'EOF'
def mkVal(): Result Int String = Ok(1)
pub verified def okId(x: Int): Int
    ensures r -> r == x
= x
def useWarn(): Void = { let unused = mkVal(); () }
EOF
    cat > "$TMP_DIR/r1_lint/lint_order.jsonl" <<EOF
{"id": "strict_ok", "file": "$TMP_DIR/r1_lint/strict/src/main.sdr"}
{"id": "free_after_strict_ok", "file": "$TMP_DIR/r1_lint/free/a.sdr"}
{"id": "strict_deny", "file": "$TMP_DIR/r1_lint/strict/src/bad_lint.sdr"}
{"id": "free_after_strict_deny", "file": "$TMP_DIR/r1_lint/free/a.sdr"}
{"id": "strict_noproj_ok", "file": "$TMP_DIR/r1_lint/strict/src/bad_lint.sdr", "no_project": true}
EOF
    if "$ABS_SIDRA" verify --batch --json --no-cache "$TMP_DIR/r1_lint/lint_order.jsonl" > "$TMP_DIR/r1_lint.json"; then
        echo "FAIL [r1_lint_iso]: expected exit 1 due to strict_deny" >&2; exit 1
    fi
    python3 - "$TMP_DIR/r1_lint.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
assert [r["exit_code"] for r in d["results"]] == [0, 0, 1, 0, 0], d
assert "unused-result" in d["results"][2]["result"].get("error", ""), d
PY
    echo "PASS [r1_manifest_lint_isolation]: project manifest [lints] never leak across batch items"

    # R2 P1: Transitive symlink dependency retargeting + dual-alias separation
    mkdir -p "$TMP_DIR/r2_retarget/entry"
    cat > "$TMP_DIR/r2_retarget/entry/main.sdr" <<'EOF'
use leaf1.leafValue as v1
use leaf2.leafValue as v2
pub verified def root(x: Int): Int
    ensures r -> r == x
= if (v1(x) == v2(x)) v1(x) else 0
EOF
    printf '%s\n' 'pub def leafValue(x: Int): Int = x' > "$TMP_DIR/r2_retarget/a"
    printf '%s\n' 'pub def leafValue(x: Int): Int = 42' > "$TMP_DIR/r2_retarget/b"
    ln -s a "$TMP_DIR/r2_retarget/leaf1.sdr"
    ln -s a "$TMP_DIR/r2_retarget/leaf2.sdr"
    cat > "$TMP_DIR/r2_retarget/retarget_z3.sh" <<EOF
#!/bin/sh
ln -sf b "$TMP_DIR/r2_retarget/leaf2.sdr"
exec z3 "\$@"
EOF
    chmod +x "$TMP_DIR/r2_retarget/retarget_z3.sh"
    cat > "$TMP_DIR/r2_retarget/jobs.jsonl" <<EOF
{"id": "before_retarget", "file": "$TMP_DIR/r2_retarget/entry/main.sdr", "src_root": "$TMP_DIR/r2_retarget", "solver": "$TMP_DIR/r2_retarget/retarget_z3.sh"}
{"id": "after_retarget", "file": "$TMP_DIR/r2_retarget/entry/main.sdr", "src_root": "$TMP_DIR/r2_retarget"}
EOF
    if "$ABS_SIDRA" verify --batch --json --no-cache "$TMP_DIR/r2_retarget/jobs.jsonl" > "$TMP_DIR/r2_retarget.json"; then
        echo "FAIL [r2_symlink_retarget]: expected exit 1 after leaf2.sdr retargeted from a to b" >&2
        cat "$TMP_DIR/r2_retarget.json" >&2
        exit 1
    fi
    python3 - "$TMP_DIR/r2_retarget.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
assert [r["exit_code"] for r in d["results"]] == [0, 1], d
assert d["results"][0]["result"]["obligations"][0]["verdict"] == "proved", d
assert d["results"][1]["result"]["obligations"][0]["verdict"] == "refuted", d
PY
    echo "PASS [r2_symlink_dep_retarget]: retargeting one of two aliased transitive symlinks invalidates Core & parsed cache"
else
    echo "PASS [skip_verify_batch]: skipped real-Z3 verify --batch regression under SIDRA_SKIP_VERIFY=1"
fi

# --- 17. Wave 3 modes: run-js, run-wasmgc, --skip-node, eval, eval-fail, fmt, ir-line, expect-verify-proved ---
mkdir -p "$TMP_DIR/w3_eval"
cat > "$TMP_DIR/w3_eval/ok.sdr" <<'EOF'
// @mode: eval
// @expect-stdout: eval-42
use std.str.intToStr
def main(): Void = printLn("eval-" + intToStr(40 + 2))
EOF
cat > "$TMP_DIR/w3_eval/bad.sdr" <<'EOF'
// @mode: eval-fail
// @expect-stderr: error[type]
def main(): Void = { let x: Int = "oops"; printLn(f"{x}") }
EOF
run_ct --dir "$TMP_DIR/w3_eval" --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/w3_eval.out"
grep -Fq "2 passed, 0 failed" "$TMP_DIR/w3_eval.out"
echo "PASS [w3_eval_modes]: eval and eval-fail modes verified"

mkdir -p "$TMP_DIR/w3_eval_unexp"
cat > "$TMP_DIR/w3_eval_unexp/bad.sdr" <<'EOF'
// @mode: eval-fail
def main(): Void = printLn("ok")
EOF
expect_fail_case w3_eval_unexp "unexpected-success"

mkdir -p "$TMP_DIR/w3_fmt"
cat > "$TMP_DIR/w3_fmt/ok.expected" <<'EOF'
// @mode: fmt
// @expect-stdout-file: ok.expected
def f(x: Int): Int = {
  x + 1
}
EOF
cat > "$TMP_DIR/w3_fmt/ok.sdr" <<'EOF'
// @mode: fmt
// @expect-stdout-file: ok.expected
def f(x: Int): Int =
{
    x + 1
}
EOF
run_ct --dir "$TMP_DIR/w3_fmt" --filter "ok.sdr" --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/w3_fmt.out"
grep -Fq "1 passed, 0 failed" "$TMP_DIR/w3_fmt.out"
echo "PASS [w3_fmt_ok]: fmt mode verified exact output and idempotency"

cat > "$TMP_DIR/fake_fmt_nonidem.sh" <<'EOF'
#!/bin/sh
for last; do :; done
cat "$last"
echo "// extra"
exit 0
EOF
chmod +x "$TMP_DIR/fake_fmt_nonidem.sh"
mkdir -p "$TMP_DIR/w3_fmt_nonidem"
cat > "$TMP_DIR/w3_fmt_nonidem/bad.sdr" <<'EOF'
// @mode: fmt
def f(): Void = ()
EOF
expect_fail_case w3_fmt_nonidem "fmt-not-idempotent" "$TMP_DIR/fake_fmt_nonidem.sh"

mkdir -p "$TMP_DIR/w3_ir_line"
cat > "$TMP_DIR/w3_ir_line/ok.sdr" <<'EOF'
// @mode: ir
// @flags: --no-main
// @expect-ir-line: define ;; @__sdr_fn_addOne(
// @forbid-ir-line: call ;; @sdr_eff_
pub def addOne(x: Int): Int = x + 1
EOF
run_ct --dir "$TMP_DIR/w3_ir_line" --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/w3_ir_line.out"
grep -Fq "1 passed, 0 failed" "$TMP_DIR/w3_ir_line.out"

mkdir -p "$TMP_DIR/w3_ir_line_miss"
cat > "$TMP_DIR/w3_ir_line_miss/bad.sdr" <<'EOF'
// @mode: ir
// @flags: --no-main
// @expect-ir-line: @__sdr_fn_addOne ;; define
pub def addOne(x: Int): Int = x + 1
EOF
expect_fail_case w3_ir_line_miss "missing-expected-ir"

mkdir -p "$TMP_DIR/w3_ir_line_forb"
cat > "$TMP_DIR/w3_ir_line_forb/bad.sdr" <<'EOF'
// @mode: ir
// @flags: --no-main
// @forbid-ir-line: define ;; @__sdr_fn_addOne
pub def addOne(x: Int): Int = x + 1
EOF
expect_fail_case w3_ir_line_forb "forbidden-ir-present"
echo "PASS [w3_ir_line]: @expect-ir-line and @forbid-ir-line ordered matching verified"

mkdir -p "$TMP_DIR/w3_vproved_dup"
cat > "$TMP_DIR/w3_vproved_dup/bad.sdr" <<'EOF'
// @mode: verify-ok
// @expect-verify-proved: 1
// @expect-verify-proved: 2
pub verified def id(x: Int): Int = x
EOF
expect_fail_case w3_vproved_dup "duplicate @expect-verify-proved"

mkdir -p "$TMP_DIR/w3_vproved_neg"
cat > "$TMP_DIR/w3_vproved_neg/bad.sdr" <<'EOF'
// @mode: verify-ok
// @expect-verify-proved: -1
pub verified def id(x: Int): Int = x
EOF
expect_fail_case w3_vproved_neg "non-negative integer"

mkdir -p "$TMP_DIR/w3_vproved_mode"
cat > "$TMP_DIR/w3_vproved_mode/bad.sdr" <<'EOF'
// @mode: check
// @expect-verify-proved: 1
def main(): Void = ()
EOF
expect_fail_case w3_vproved_mode "requires @mode: verify-ok"

if [ "${SIDRA_SKIP_VERIFY:-0}" != "1" ]; then
    mkdir -p "$TMP_DIR/w3_vproved_ok"
    cat > "$TMP_DIR/w3_vproved_ok/ok.sdr" <<'EOF'
// @mode: verify-ok
// @expect-verify-proved: 1
pub verified def clampNonNeg(x: Int): Int
    ensures r -> r >= 0
= if (x < 0) 0 else x
EOF
    run_ct --dir "$TMP_DIR/w3_vproved_ok" --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/w3_vproved_ok.out"
    grep -Fq "1 passed, 0 failed" "$TMP_DIR/w3_vproved_ok.out"

    mkdir -p "$TMP_DIR/w3_vproved_bad"
    cat > "$TMP_DIR/w3_vproved_bad/bad.sdr" <<'EOF'
// @mode: verify-ok
// @expect-verify-proved: 2
pub verified def clampNonNeg(x: Int): Int
    ensures r -> r >= 0
= if (x < 0) 0 else x
EOF
    expect_fail_case w3_vproved_bad "verify-proved-mismatch"
    echo "PASS [w3_expect_verify_proved]: exact proved obligation count verified"
fi

mkdir -p "$TMP_DIR/w3_node"
cat > "$TMP_DIR/w3_node/js_ok.sdr" <<'EOF'
// @mode: run-js
// @expect-stdout: js-ok-7
def main(): Void = printLn(f"js-ok-{3 + 4}")
EOF
cat > "$TMP_DIR/w3_node/wgc_ok.sdr" <<'EOF'
// @mode: run-wasmgc
// @expect-stdout: wgc-ok-9
def main(): Void = printLn(f"wgc-ok-{4 + 5}")
EOF
cat > "$TMP_DIR/w3_node/chk.sdr" <<'EOF'
// @mode: check
def main(): Void = ()
EOF
run_ct --dir "$TMP_DIR/w3_node" --skip-node --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/w3_node_skip.out"
grep -Fq "2 skipped(node)" "$TMP_DIR/w3_node_skip.out"
if command -v node >/dev/null 2>&1; then
    run_ct --dir "$TMP_DIR/w3_node" --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/w3_node_run.out"
    grep -Fq "3 passed, 0 failed" "$TMP_DIR/w3_node_run.out"
    echo "PASS [w3_node_modes]: run-js, run-wasmgc, and --skip-node verified"
else
    echo "PASS [w3_node_skip_only]: --skip-node verified (node not installed)"
fi

# --- 18. R1 regressions: execWithStdin descendant-pipe timeout & stdin write error rejection ---
cat > "$TMP_DIR/fake_eval_hold_pipe.sh" <<'EOF'
#!/bin/sh
cat >/dev/null
sleep 30 &
exit 0
EOF
chmod +x "$TMP_DIR/fake_eval_hold_pipe.sh"
mkdir -p "$TMP_DIR/w3_stdin_timeout"
cat > "$TMP_DIR/w3_stdin_timeout/hang.sdr" <<'EOF'
// @mode: eval
// @expect-stdout: never
def main(): Void = ()
EOF
T_TIMEOUT_START="$(python3 -c 'import time; print(int(time.monotonic()*1000))')"
if run_ct --dir "$TMP_DIR/w3_stdin_timeout" --timeout 1 --compiler "$TMP_DIR/fake_eval_hold_pipe.sh" --runtime "$ABS_RT" > "$TMP_DIR/w3_stdin_timeout.out" 2>&1; then
    echo "FAIL [w3_stdin_timeout]: expected timeout when descendant holds stdout/stderr pipe open" >&2
    cat "$TMP_DIR/w3_stdin_timeout.out" >&2
    exit 1
fi
T_TIMEOUT_END="$(python3 -c 'import time; print(int(time.monotonic()*1000))')"
T_TIMEOUT_MS=$((T_TIMEOUT_END - T_TIMEOUT_START))
grep -Fq "FAIL [eval:timeout]" "$TMP_DIR/w3_stdin_timeout.out"
if [ "$T_TIMEOUT_MS" -ge 15000 ]; then
    echo "FAIL [w3_stdin_timeout]: took ${T_TIMEOUT_MS}ms (expected < 15000ms vs descendant sleep 30)" >&2
    exit 1
fi
echo "PASS [w3_stdin_timeout]: shared deadline killed descendant pipes in ${T_TIMEOUT_MS}ms with FAIL [eval:timeout]"

cat > "$TMP_DIR/fake_eval_close_stdin.sh" <<'EOF'
#!/bin/sh
exec 0<&-
echo "simulated early exit" >&2
exit 1
EOF
chmod +x "$TMP_DIR/fake_eval_close_stdin.sh"
mkdir -p "$TMP_DIR/w3_stdin_werr"
python3 - "$TMP_DIR/w3_stdin_werr/big.sdr" <<'PY'
import sys
# Write >128KB so non-blocking pipe write hits EPIPE when child closes stdin early.
with open(sys.argv[1], "w", encoding="utf-8") as f:
    f.write("// @mode: eval-fail\n// @expect-stderr: simulated early exit\n")
    for i in range(4000):
        f.write(f"// padding line {i:04d} xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx\n")
    f.write("def main(): Void = ()\n")
PY
expect_fail_case w3_stdin_werr "spawn-error" "$TMP_DIR/fake_eval_close_stdin.sh"

# --- 19. R2 regressions: eval @flags validation & eval-fail stderr-only matching ---
mkdir -p "$TMP_DIR/w3_eval_pos_flag"
cat > "$TMP_DIR/w3_eval_pos_flag/bad.sdr" <<'EOF'
// @mode: eval
// @flags: 42
def main(): Void = ()
EOF
expect_fail_case w3_eval_pos_flag "disallowed or positional argument"

mkdir -p "$TMP_DIR/w3_eval_bad_flag"
cat > "$TMP_DIR/w3_eval_bad_flag/bad.sdr" <<'EOF'
// @mode: eval-fail
// @flags: --bogus-flag
def main(): Void = ()
EOF
expect_fail_case w3_eval_bad_flag "disallowed or positional argument"

mkdir -p "$TMP_DIR/w3_eval_ddash_flag"
cat > "$TMP_DIR/w3_eval_ddash_flag/bad.sdr" <<'EOF'
// @mode: eval-fail
// @flags: --
def main(): Void = ()
EOF
expect_fail_case w3_eval_ddash_flag "disallowed or positional argument"

mkdir -p "$TMP_DIR/w3_eval_missing_arg"
cat > "$TMP_DIR/w3_eval_missing_arg/bad.sdr" <<'EOF'
// @mode: eval
// @flags: --runtime
def main(): Void = ()
EOF
expect_fail_case w3_eval_missing_arg "missing path argument for '--runtime'"

mkdir -p "$TMP_DIR/w3_eval_missing_opt"
cat > "$TMP_DIR/w3_eval_missing_opt/bad.sdr" <<'EOF'
// @mode: eval
// @flags: --opt
def main(): Void = ()
EOF
expect_fail_case w3_eval_missing_opt "missing argument for '--opt'"

cat > "$TMP_DIR/fake_eval_stdout_only.sh" <<'EOF'
#!/bin/sh
cat >/dev/null
echo "only_in_stdout_marker"
echo "unrelated_stderr" >&2
exit 1
EOF
chmod +x "$TMP_DIR/fake_eval_stdout_only.sh"
mkdir -p "$TMP_DIR/w3_eval_fail_stdout_only"
cat > "$TMP_DIR/w3_eval_fail_stdout_only/bad.sdr" <<'EOF'
// @mode: eval-fail
// @expect-stderr: only_in_stdout_marker
def main(): Void = ()
EOF
expect_fail_case w3_eval_fail_stdout_only "missing-expected-stderr" "$TMP_DIR/fake_eval_stdout_only.sh"

# --- 20. Wave 5A regressions: @file path safety, ir-run/@ir-fn-has/@ir-fn-not/@ir-verify, @expect-exact-stdout, cli-check-ok/fail, @expect-max-bytes, @expect-deterministic, run-fail ---
# 20a. @file multi-file fixture path traversal, invalid segments, duplicates, and unsupported modes
for bad_pair in \
    "file_dotdot:../outside.sdr" \
    "file_abs:/abs/outside.sdr" \
    "file_drive:C:win.sdr" \
    "file_backslash:src\\main.sdr" \
    "file_empty_seg:src//main.sdr" \
    "file_dot_seg:src/./main.sdr" \
    "file_trail_slash:src/"
do
    cname="${bad_pair%%:*}"
    cpath="${bad_pair#*:}"
    mkdir -p "$TMP_DIR/w5a_${cname}"
    printf '// @mode: check\n// @file: %s\ndef main(): Void = ()\n' "$cpath" > "$TMP_DIR/w5a_${cname}/bad.sdr"
    expect_fail_case "w5a_${cname}" "clean relative POSIX path"
done

mkdir -p "$TMP_DIR/w5a_file_dup"
cat > "$TMP_DIR/w5a_file_dup/bad.sdr" <<'EOF'
// @mode: check
// @file: src/main.sdr
def main(): Void = ()
// @file: src/main.sdr
def main(): Void = ()
EOF
expect_fail_case w5a_file_dup "duplicate @file fixture path"

mkdir -p "$TMP_DIR/w5a_file_eval_mode"
cat > "$TMP_DIR/w5a_file_eval_mode/bad.sdr" <<'EOF'
// @mode: eval
// @file: main.sdr
def main(): Void = ()
EOF
expect_fail_case w5a_file_eval_mode "not supported in eval/eval-fail/fmt modes"

# 20b. @mode: ir-run, @ir-fn-has, @ir-fn-not (fail-closed on 0 matched functions), regex validation, @ir-verify
mkdir -p "$TMP_DIR/w5a_ir_fn_missing_has"
cat > "$TMP_DIR/w5a_ir_fn_missing_has/bad.sdr" <<'EOF'
// @mode: ir-run
// @ir-fn-has: nonexistentFnXYZ add i64
// @expect-stdout: 1
def main(): Void = printLn("1")
EOF
expect_fail_case w5a_ir_fn_missing_has "ir-fn-missing"

mkdir -p "$TMP_DIR/w5a_ir_fn_missing_not"
cat > "$TMP_DIR/w5a_ir_fn_missing_not/bad.sdr" <<'EOF'
// @mode: ir-run
// @ir-fn-not: nonexistentFnXYZ sdr_div_zero_fail
// @expect-stdout: 1
def main(): Void = printLn("1")
EOF
expect_fail_case w5a_ir_fn_missing_not "ir-fn-missing"

mkdir -p "$TMP_DIR/w5a_ir_fn_has_miss"
cat > "$TMP_DIR/w5a_ir_fn_has_miss/bad.sdr" <<'EOF'
// @mode: ir-run
// @flags: -O2
// @ir-fn-has: addOne sdr_div_zero_fail
// @expect-stdout: 2
use std.str.intToStr
pub def addOne(x: Int): Int = x + 1
def main(): Void = printLn(intToStr(addOne(1)))
EOF
expect_fail_case w5a_ir_fn_has_miss "missing-expected-ir"

mkdir -p "$TMP_DIR/w5a_ir_fn_has_re_miss"
cat > "$TMP_DIR/w5a_ir_fn_has_re_miss/bad.sdr" <<'EOF'
// @mode: ir-run
// @flags: -O2
// @ir-fn-has: addOne /mul i64 .* 999/
// @expect-stdout: 2
use std.str.intToStr
pub def addOne(x: Int): Int = x + 1
def main(): Void = printLn(intToStr(addOne(1)))
EOF
expect_fail_case w5a_ir_fn_has_re_miss "missing-expected-ir"

mkdir -p "$TMP_DIR/w5a_ir_fn_not_hit"
cat > "$TMP_DIR/w5a_ir_fn_not_hit/bad.sdr" <<'EOF'
// @mode: ir-run
// @flags: -O2
// @ir-fn-not: addOne add i64
// @expect-stdout: 2
use std.str.intToStr
pub def addOne(x: Int): Int = x + 1
def main(): Void = printLn(intToStr(addOne(1)))
EOF
expect_fail_case w5a_ir_fn_not_hit "forbidden-ir-present"

mkdir -p "$TMP_DIR/w5a_ir_fn_not_re_hit"
cat > "$TMP_DIR/w5a_ir_fn_not_re_hit/bad.sdr" <<'EOF'
// @mode: ir-run
// @flags: -O2
// @ir-fn-not: addOne /add\s+(nsw\s+)?i64/
// @expect-stdout: 2
use std.str.intToStr
pub def addOne(x: Int): Int = x + 1
def main(): Void = printLn(intToStr(addOne(1)))
EOF
expect_fail_case w5a_ir_fn_not_re_hit "forbidden-ir-present"

mkdir -p "$TMP_DIR/w5a_ir_fn_bad_regex"
cat > "$TMP_DIR/w5a_ir_fn_bad_regex/bad.sdr" <<'EOF'
// @mode: ir-run
// @ir-fn-has: main /[unclosed/
def main(): Void = ()
EOF
expect_fail_case w5a_ir_fn_bad_regex "invalid regex pattern"

cat > "$TMP_DIR/fake_opt_fail.sh" <<'EOF'
#!/bin/sh
echo "simulated llvm opt verify error" >&2
exit 1
EOF
chmod +x "$TMP_DIR/fake_opt_fail.sh"
mkdir -p "$TMP_DIR/w5a_ir_verify_fail"
cat > "$TMP_DIR/w5a_ir_verify_fail/bad.sdr" <<'EOF'
// @mode: ir-run
// @ir-verify
// @expect-stdout: ok
def main(): Void = printLn("ok")
EOF
if OPT_BIN="$TMP_DIR/fake_opt_fail.sh" run_ct --dir "$TMP_DIR/w5a_ir_verify_fail" --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/w5a_ir_verify_fail.out" 2>&1; then
    echo "FAIL [neg_w5a_ir_verify_fail]: expected ir-verify-failed when OPT_BIN fails" >&2
    cat "$TMP_DIR/w5a_ir_verify_fail.out" >&2
    exit 1
fi
grep -Fq "ir-verify-failed" "$TMP_DIR/w5a_ir_verify_fail.out"
echo "PASS [neg_w5a_ir_verify_fail]: rejected with 'ir-verify-failed'"

mkdir -p "$TMP_DIR/w5a_ir_run_stdout_bad"
cat > "$TMP_DIR/w5a_ir_run_stdout_bad/bad.sdr" <<'EOF'
// @mode: ir-run
// @expect-stdout: wrong-output
def main(): Void = printLn("actual-output")
EOF
expect_fail_case w5a_ir_run_stdout_bad "stdout-mismatch"

# 20c. @expect-exact-stdout (trailing newline, CRLF vs LF, missing expect, duplicate)
mkdir -p "$TMP_DIR/w5a_exact_nl_mismatch"
cat > "$TMP_DIR/w5a_exact_nl_mismatch/bad.sdr" <<'EOF'
// @mode: run
// @expect-exact-stdout
// @expect-stdout: hi
def main(): Void = printLn("hi")
EOF
expect_fail_case w5a_exact_nl_mismatch "stdout-mismatch"

mkdir -p "$TMP_DIR/w5a_exact_crlf_mismatch"
printf 'a\r\nb\r\n' > "$TMP_DIR/w5a_exact_crlf_mismatch/crlf.expected"
cat > "$TMP_DIR/w5a_exact_crlf_mismatch/bad.sdr" <<'EOF'
// @mode: run
// @expect-exact-stdout
// @expect-stdout-file: crlf.expected
use sys.io.print
def main(): Void = print("a\nb\n")
EOF
expect_fail_case w5a_exact_crlf_mismatch "stdout-mismatch"

mkdir -p "$TMP_DIR/w5a_exact_no_expect"
cat > "$TMP_DIR/w5a_exact_no_expect/bad.sdr" <<'EOF'
// @mode: run
// @expect-exact-stdout
use sys.io.print
def main(): Void = print("hi")
EOF
expect_fail_case w5a_exact_no_expect "@expect-exact-stdout requires @expect-stdout or @expect-stdout-file"

mkdir -p "$TMP_DIR/w5a_exact_dup"
cat > "$TMP_DIR/w5a_exact_dup/bad.sdr" <<'EOF'
// @mode: run
// @expect-exact-stdout
// @expect-exact-stdout
// @expect-stdout: hi
use sys.io.print
def main(): Void = print("hi")
EOF
expect_fail_case w5a_exact_dup "duplicate @expect-exact-stdout directive"

# 20d. @mode: cli-check-ok / @mode: cli-check-fail
mkdir -p "$TMP_DIR/w5a_cli_cfail_ok"
cat > "$TMP_DIR/w5a_cli_cfail_ok/bad.sdr" <<'EOF'
// @mode: cli-check-fail
def main(): Void = ()
EOF
expect_fail_case w5a_cli_cfail_ok "unexpected-success"

mkdir -p "$TMP_DIR/w5a_cli_cfail_miss"
cat > "$TMP_DIR/w5a_cli_cfail_miss/bad.sdr" <<'EOF'
// @mode: cli-check-fail
// @expect-stderr: nonexistent_diag_xyz
def main(): Void = { let x: Int = "oops"; printLn(f"{x}") }
EOF
expect_fail_case w5a_cli_cfail_miss "missing-expected-stderr"

mkdir -p "$TMP_DIR/w5a_cli_cok_err"
cat > "$TMP_DIR/w5a_cli_cok_err/bad.sdr" <<'EOF'
// @mode: cli-check-ok
def main(): Void = { let x: Int = "oops"; printLn(f"{x}") }
EOF
expect_fail_case w5a_cli_cok_err "non-zero-exit"

mkdir -p "$TMP_DIR/w5a_cli_cok_stdout"
cat > "$TMP_DIR/w5a_cli_cok_stdout/bad.sdr" <<'EOF'
// @mode: cli-check-ok
// @expect-stdout: WRONG_CLI_OK_LINE
def main(): Void = ()
EOF
expect_fail_case w5a_cli_cok_stdout "stdout-mismatch"

# 20e. @expect-max-bytes
mkdir -p "$TMP_DIR/w5a_max_bytes_hit"
cat > "$TMP_DIR/w5a_max_bytes_hit/bad.sdr" <<'EOF'
// @mode: ir-run
// @expect-max-bytes: 1
// @expect-stdout: ok
def main(): Void = printLn("ok")
EOF
expect_fail_case w5a_max_bytes_hit "artifact-too-large"

mkdir -p "$TMP_DIR/w5a_max_bytes_neg"
cat > "$TMP_DIR/w5a_max_bytes_neg/bad.sdr" <<'EOF'
// @mode: ir
// @expect-max-bytes: -5
def main(): Void = ()
EOF
expect_fail_case w5a_max_bytes_neg "non-negative integer byte limit"

mkdir -p "$TMP_DIR/w5a_max_bytes_mode"
cat > "$TMP_DIR/w5a_max_bytes_mode/bad.sdr" <<'EOF'
// @mode: check
// @expect-max-bytes: 100
def main(): Void = ()
EOF
expect_fail_case w5a_max_bytes_mode "@expect-max-bytes requires @mode:"

# 20f. @expect-deterministic
mkdir -p "$TMP_DIR/w5a_det_eq"
cat > "$TMP_DIR/w5a_det_eq/bad.sdr" <<'EOF'
// @mode: ir
// @expect-deterministic: jobs=1,1
def main(): Void = ()
EOF
expect_fail_case w5a_det_eq "distinct integers in 1..64"

mkdir -p "$TMP_DIR/w5a_det_zero"
cat > "$TMP_DIR/w5a_det_zero/bad.sdr" <<'EOF'
// @mode: ir
// @expect-deterministic: jobs=0,4
def main(): Void = ()
EOF
expect_fail_case w5a_det_zero "distinct integers in 1..64"

cat > "$TMP_DIR/fake_nondet_ir.sh" <<'EOF'
#!/bin/sh
out=""
prev=""
for a in "$@"; do
    if [ "$prev" = "-o" ]; then out="$a"; fi
    prev="$a"
done
printf '; emitted with SIDRA_JOBS=%s\ndefine void @main() { ret void }\n' "${SIDRA_JOBS:-0}" > "$out"
exit 0
EOF
chmod +x "$TMP_DIR/fake_nondet_ir.sh"
mkdir -p "$TMP_DIR/w5a_det_nondet"
cat > "$TMP_DIR/w5a_det_nondet/bad.sdr" <<'EOF'
// @mode: ir
// @expect-deterministic: jobs=1,4
def main(): Void = ()
EOF
expect_fail_case w5a_det_nondet "non-deterministic" "$TMP_DIR/fake_nondet_ir.sh"

# 20g. @mode: run-fail
mkdir -p "$TMP_DIR/w5a_run_fail_ok"
cat > "$TMP_DIR/w5a_run_fail_ok/bad.sdr" <<'EOF'
// @mode: run-fail
// @expect-stderr: panic
def main(): Void = printLn("no-trap")
EOF
expect_fail_case w5a_run_fail_ok "unexpected-success"

mkdir -p "$TMP_DIR/w5a_run_fail_wrong_err"
cat > "$TMP_DIR/w5a_run_fail_wrong_err/bad.sdr" <<'EOF'
// @mode: run-fail
// @expect-stderr: wrong_trap_marker_xyz
def main(): Void = panic("actual_trap_marker")
EOF
expect_fail_case w5a_run_fail_wrong_err "missing-expected-stderr"

# 20h. Wave 5A R1 regressions: case-insensitive fixture collision, single-line & CRLF IR slicing,
#      strict stderr stream isolation, regex NFA budget cap, verify_ir fallback/missing fail-closed,
#      and WasmGC determinism missing companion .mjs glue rejection.
mkdir -p "$TMP_DIR/w5a_file_case_dup"
cat > "$TMP_DIR/w5a_file_case_dup/bad.sdr" <<'EOF'
// @mode: check
// @file: src/Main.sdr
def bad(): Int = "oops"
// @file: src/main.sdr
def main(): Void = ()
EOF
expect_fail_case w5a_file_case_dup "duplicate @file fixture path"

cat > "$TMP_DIR/fake_singleline_ir.sh" <<'EOF'
#!/bin/sh
out=""
prev=""
for a in "$@"; do
    if [ "$prev" = "-o" ]; then out="$a"; fi
    prev="$a"
done
printf 'define void @foo() { ret void }\n@another = global i64 0\ndefine void @bar() { ret void }\n' > "$out"
exit 0
EOF
chmod +x "$TMP_DIR/fake_singleline_ir.sh"
mkdir -p "$TMP_DIR/w5a_singleline_eof_ok"
cat > "$TMP_DIR/w5a_singleline_eof_ok/ok.sdr" <<'EOF'
// @mode: ir
// @ir-fn-has: foo ret void
// @ir-fn-has: bar ret void
def main(): Void = ()
EOF
run_ct --dir "$TMP_DIR/w5a_singleline_eof_ok" --compiler "$TMP_DIR/fake_singleline_ir.sh" --runtime "$ABS_RT" > "$TMP_DIR/w5a_singleline_eof_ok.out"
echo "PASS [w5a_singleline_ir_ok]: single-line define blocks extracted cleanly at middle and EOF"

mkdir -p "$TMP_DIR/w5a_singleline_no_bleed"
cat > "$TMP_DIR/w5a_singleline_no_bleed/bad.sdr" <<'EOF'
// @mode: ir
// @ir-fn-has: foo @another
def main(): Void = ()
EOF
expect_fail_case w5a_singleline_no_bleed "missing-expected-ir" "$TMP_DIR/fake_singleline_ir.sh"

cat > "$TMP_DIR/fake_crlf_ir.sh" <<'EOF'
#!/bin/sh
out=""
prev=""
for a in "$@"; do
    if [ "$prev" = "-o" ]; then out="$a"; fi
    prev="$a"
done
printf 'define void @crlfFn() {\r\nentry:\r\n  ret void\r\n}\r\n' > "$out"
exit 0
EOF
chmod +x "$TMP_DIR/fake_crlf_ir.sh"
mkdir -p "$TMP_DIR/w5a_crlf_ir_anchor"
cat > "$TMP_DIR/w5a_crlf_ir_anchor/ok.sdr" <<'EOF'
// @mode: ir
// @ir-fn-has: crlfFn /^  ret void$/
def main(): Void = ()
EOF
run_ct --dir "$TMP_DIR/w5a_crlf_ir_anchor" --compiler "$TMP_DIR/fake_crlf_ir.sh" --runtime "$ABS_RT" > "$TMP_DIR/w5a_crlf_ir_anchor.out"
echo "PASS [w5a_crlf_ir_anchor]: CRLF IR match view normalizes CR for /^  ret void$/"

mkdir -p "$TMP_DIR/w5a_run_fail_stdout_only"
cat > "$TMP_DIR/w5a_run_fail_stdout_only/bad.sdr" <<'EOF'
// @mode: run-fail
// @expect-stderr: ONLY_ON_STDOUT_MARKER
def main(): Void = {
    printLn("ONLY_ON_STDOUT_MARKER");
    panic("different_stderr_reason")
}
EOF
expect_fail_case w5a_run_fail_stdout_only "missing-expected-stderr"

cat > "$TMP_DIR/fake_cli_check_stdout_only.sh" <<'EOF'
#!/bin/sh
echo "ONLY_ON_STDOUT_DIAG"
echo "unrelated_stderr_diag" >&2
exit 1
EOF
chmod +x "$TMP_DIR/fake_cli_check_stdout_only.sh"
mkdir -p "$TMP_DIR/w5a_cli_cfail_stdout_only"
cat > "$TMP_DIR/w5a_cli_cfail_stdout_only/bad.sdr" <<'EOF'
// @mode: cli-check-fail
// @expect-stderr: ONLY_ON_STDOUT_DIAG
def main(): Void = ()
EOF
expect_fail_case w5a_cli_cfail_stdout_only "missing-expected-stderr" "$TMP_DIR/fake_cli_check_stdout_only.sh"

mkdir -p "$TMP_DIR/w5a_regex_budget"
cat > "$TMP_DIR/w5a_regex_budget/bad.sdr" <<'EOF'
// @mode: ir
// @ir-fn-has: main /((a{128}){128}){128}/
def main(): Void = ()
EOF
expect_fail_case w5a_regex_budget "invalid regex pattern"

cat > "$TMP_DIR/fake_cc_accept_all.sh" <<'EOF'
#!/bin/sh
exit 0
EOF
chmod +x "$TMP_DIR/fake_cc_accept_all.sh"
mkdir -p "$TMP_DIR/w5a_ir_verify_missing_tool"
cat > "$TMP_DIR/w5a_ir_verify_missing_tool/bad.sdr" <<'EOF'
// @mode: ir
// @ir-verify
def main(): Void = ()
EOF
if (SIDRA_VERIFY_IR_FORCE_CLANG=1 CC="$TMP_DIR/fake_cc_accept_all.sh" run_ct --dir "$TMP_DIR/w5a_ir_verify_missing_tool" --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/w5a_ir_verify_missing_tool.out" 2>&1); then
    echo "FAIL [neg_w5a_ir_verify_missing_tool]: expected ir-verify-failed when no verifier rejects dominance probe" >&2
    cat "$TMP_DIR/w5a_ir_verify_missing_tool.out" >&2
    exit 1
fi
grep -Fq "ir-verify-failed" "$TMP_DIR/w5a_ir_verify_missing_tool.out"
echo "PASS [neg_w5a_ir_verify_missing_tool]: failed closed with 'ir-verify-failed' when no IR verifier works"

(SIDRA_VERIFY_IR_FORCE_CLANG=1 run_ct --dir "$TMP_DIR/w5a_ir_verify_missing_tool" --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/w5a_ir_verify_clang_ok.out")
echo "PASS [w5a_ir_verify_clang_fallback]: self-probed clang fallback verified valid IR cleanly"

if command -v node >/dev/null 2>&1; then
    cat > "$TMP_DIR/fake_wgc_missing_second_mjs.sh" <<'EOF'
#!/bin/sh
out=""
prev=""
for a in "$@"; do
    if [ "$prev" = "-o" ]; then out="$a"; fi
    prev="$a"
done
printf '\000asm\001\000\000\000' > "$out"
if [ "${SIDRA_JOBS:-1}" = "1" ]; then
    mjs="${out%.wasm}.mjs"
    printf 'console.log("ok");\n' > "$mjs"
fi
exit 0
EOF
    chmod +x "$TMP_DIR/fake_wgc_missing_second_mjs.sh"
    mkdir -p "$TMP_DIR/w5a_wgc_missing_mjs2"
    cat > "$TMP_DIR/w5a_wgc_missing_mjs2/bad.sdr" <<'EOF'
// @mode: run-wasmgc
// @expect-deterministic: jobs=1,4
// @expect-stdout: ok
def main(): Void = ()
EOF
    expect_fail_case w5a_wgc_missing_mjs2 "missing expected artifact 'out.mjs'" "$TMP_DIR/fake_wgc_missing_second_mjs.sh"
fi

# 20i. Wave 5A R2 regressions: aggregate return type multi-line IR, CLI opt/debug link parity,
#      zero-cost nested repeat budget, and JS/WasmGC .d.ts determinism manifest + --no-dts.
cat > "$TMP_DIR/fake_agg_ret_ir.sh" <<'EOF'
#!/bin/sh
out=""
prev=""
for a in "$@"; do
    if [ "$prev" = "-o" ]; then out="$a"; fi
    prev="$a"
done
cat > "$out" <<'IR'
define { i64, i64 } @pair()
{
entry:
  ret { i64, i64 } zeroinitializer
}
IR
exit 0
EOF
chmod +x "$TMP_DIR/fake_agg_ret_ir.sh"
mkdir -p "$TMP_DIR/w5a_ir_agg_ret_ok"
cat > "$TMP_DIR/w5a_ir_agg_ret_ok/ok.sdr" <<'EOF'
// @mode: ir
// @ir-fn-has: pair ret
def main(): Void = ()
EOF
run_ct --dir "$TMP_DIR/w5a_ir_agg_ret_ok" --compiler "$TMP_DIR/fake_agg_ret_ir.sh" --runtime "$ABS_RT" > "$TMP_DIR/w5a_ir_agg_ret_ok.out"
echo "PASS [w5a_ir_agg_ret_ok]: aggregate return type { i64, i64 } with next-line body extracted cleanly"

mkdir -p "$TMP_DIR/w5a_ir_agg_ret_not"
cat > "$TMP_DIR/w5a_ir_agg_ret_not/bad.sdr" <<'EOF'
// @mode: ir
// @ir-fn-not: pair ret
def main(): Void = ()
EOF
expect_fail_case w5a_ir_agg_ret_not "forbidden-ir-present" "$TMP_DIR/fake_agg_ret_ir.sh"

mkdir -p "$TMP_DIR/w5a_regex_empty_repeat"
cat > "$TMP_DIR/w5a_regex_empty_repeat/bad.sdr" <<'EOF'
// @mode: ir
// @ir-fn-has: main /(((){128}){128}){128}/
def main(): Void = ()
EOF
expect_fail_case w5a_regex_empty_repeat "invalid regex pattern"

REAL_CC="${CC:-clang}"
cat > "$TMP_DIR/cc_record.sh" <<EOF
#!/bin/sh
printf '%s\n' "\$*" >> "$TMP_DIR/cc_args.log"
exec "$REAL_CC" "\$@"
EOF
chmod +x "$TMP_DIR/cc_record.sh"
check_ir_run_cc_flags() {
    _tag="$1"
    _flags="$2"
    _want_opt="$3"
    _want_dbg="$4"
    _dir="$TMP_DIR/w5a_cc_$_tag"
    mkdir -p "$_dir"
    rm -f "$TMP_DIR/cc_args.log"
    cat > "$_dir/ok.sdr" <<EOF
// @mode: ir-run
// @flags: $_flags
// @expect-stdout: ok
def main(): Void = printLn("ok")
EOF
    (CC="$TMP_DIR/cc_record.sh" run_ct --dir "$_dir" --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/w5a_cc_${_tag}.out")
    if ! grep -Fq -- "$_want_opt" "$TMP_DIR/cc_args.log"; then
        echo "FAIL [w5a_cc_$_tag]: expected '$_want_opt' in clang argv, got: $(cat "$TMP_DIR/cc_args.log")" >&2
        exit 1
    fi
    if [ "$_want_dbg" = "1" ] && ! grep -Eq '(^| )-g( |$)' "$TMP_DIR/cc_args.log"; then
        echo "FAIL [w5a_cc_$_tag]: expected '-g' in clang argv, got: $(cat "$TMP_DIR/cc_args.log")" >&2
        exit 1
    fi
}
check_ir_run_cc_flags opt_space_0 "--opt 0" "-O0" "0"
check_ir_run_cc_flags opt_eq_1 "--opt=1" "-O1" "0"
check_ir_run_cc_flags dbg_default "-g" "-O0" "1"
check_ir_run_cc_flags dbg_with_o2 "-g -O2" "-O2" "1"
check_ir_run_cc_flags opt_override "--opt 0 --release" "-O2" "0"
echo "PASS [w5a_link_opt_flags]: --opt 0, --opt=1, -g, -g -O2, and --opt 0 --release forward exact clang flags"

if command -v node >/dev/null 2>&1; then
    cat > "$TMP_DIR/fake_js_dts_diverge.sh" <<'EOF'
#!/bin/sh
out=""
prev=""
no_dts=0
for a in "$@"; do
    if [ "$prev" = "-o" ]; then out="$a"; fi
    if [ "$a" = "--no-dts" ]; then no_dts=1; fi
    prev="$a"
done
printf 'console.log("ok");\n' > "$out"
if [ "$no_dts" = "0" ]; then
    dts="${out%.mjs}.d.ts"
    printf 'export declare const j: %s;\n' "${SIDRA_JOBS:-1}" > "$dts"
fi
exit 0
EOF
    chmod +x "$TMP_DIR/fake_js_dts_diverge.sh"
    mkdir -p "$TMP_DIR/w5a_js_dts_diverge"
    cat > "$TMP_DIR/w5a_js_dts_diverge/bad.sdr" <<'EOF'
// @mode: run-js
// @expect-deterministic: jobs=1,4
// @expect-stdout: ok
def main(): Void = ()
EOF
    expect_fail_case w5a_js_dts_diverge "non-deterministic" "$TMP_DIR/fake_js_dts_diverge.sh"
    grep -Fq "out.d.ts" "$TMP_DIR/w5a_js_dts_diverge.out"

    mkdir -p "$TMP_DIR/w5a_js_nodts_ok"
    cat > "$TMP_DIR/w5a_js_nodts_ok/ok.sdr" <<'EOF'
// @mode: run-js
// @flags: --no-dts
// @expect-deterministic: jobs=1,4
// @expect-stdout: ok
def main(): Void = ()
EOF
    run_ct --dir "$TMP_DIR/w5a_js_nodts_ok" --compiler "$TMP_DIR/fake_js_dts_diverge.sh" --runtime "$ABS_RT" > "$TMP_DIR/w5a_js_nodts_ok.out"
    echo "PASS [w5a_js_dts_manifest]: JS determinism checks out.d.ts and respects --no-dts"

    cat > "$TMP_DIR/fake_wgc_dts_diverge.sh" <<'EOF'
#!/bin/sh
out=""
prev=""
no_dts=0
for a in "$@"; do
    if [ "$prev" = "-o" ]; then out="$a"; fi
    if [ "$a" = "--no-dts" ]; then no_dts=1; fi
    prev="$a"
done
printf '\000asm\001\000\000\000' > "$out"
printf 'console.log("ok");\n' > "${out%.wasm}.mjs"
if [ "$no_dts" = "0" ]; then
    printf 'export declare const j: %s;\n' "${SIDRA_JOBS:-1}" > "${out%.wasm}.d.ts"
    printf 'export declare const m: 1;\n' > "${out%.wasm}.d.mts"
fi
exit 0
EOF
    chmod +x "$TMP_DIR/fake_wgc_dts_diverge.sh"
    mkdir -p "$TMP_DIR/w5a_wgc_dts_diverge"
    cat > "$TMP_DIR/w5a_wgc_dts_diverge/bad.sdr" <<'EOF'
// @mode: run-wasmgc
// @expect-deterministic: jobs=1,4
// @expect-stdout: ok
def main(): Void = ()
EOF
    expect_fail_case w5a_wgc_dts_diverge "non-deterministic" "$TMP_DIR/fake_wgc_dts_diverge.sh"
    grep -Fq "out.d.ts" "$TMP_DIR/w5a_wgc_dts_diverge.out"

    mkdir -p "$TMP_DIR/w5a_wgc_nodts_ok"
    cat > "$TMP_DIR/w5a_wgc_nodts_ok/ok.sdr" <<'EOF'
// @mode: run-wasmgc
// @flags: --no-dts
// @expect-deterministic: jobs=1,4
// @expect-stdout: ok
def main(): Void = ()
EOF
    run_ct --dir "$TMP_DIR/w5a_wgc_nodts_ok" --compiler "$TMP_DIR/fake_wgc_dts_diverge.sh" --runtime "$ABS_RT" > "$TMP_DIR/w5a_wgc_nodts_ok.out"
    echo "PASS [w5a_wgc_dts_manifest]: WasmGC determinism checks out.d.ts/.d.mts and respects --no-dts"
fi

# 20j. Wave 5A R3 regressions: multi-line define header symbol capture & [target.native] opt priority
cat > "$TMP_DIR/fake_multiline_sym_ir.sh" <<'EOF'
#!/bin/sh
out=""
prev=""
for a in "$@"; do
    if [ "$prev" = "-o" ]; then out="$a"; fi
    prev="$a"
done
cat > "$out" <<'IR'
define { i64, i64 }
  @pair_multi() {
entry:
  ret { i64, i64 } zeroinitializer
}
IR
exit 0
EOF
chmod +x "$TMP_DIR/fake_multiline_sym_ir.sh"
mkdir -p "$TMP_DIR/w5a_multiline_sym_ok"
cat > "$TMP_DIR/w5a_multiline_sym_ok/ok.sdr" <<'EOF'
// @mode: ir
// @ir-fn-has: pair_multi zeroinitializer
def main(): Void = ()
EOF
run_ct --dir "$TMP_DIR/w5a_multiline_sym_ok" --compiler "$TMP_DIR/fake_multiline_sym_ir.sh" --runtime "$ABS_RT" > "$TMP_DIR/w5a_multiline_sym_ok.out"
echo "PASS [w5a_multiline_sym_ok]: multi-line define header symbol captured cleanly"

mkdir -p "$TMP_DIR/w5a_multiline_sym_not"
cat > "$TMP_DIR/w5a_multiline_sym_not/bad.sdr" <<'EOF'
// @mode: ir
// @ir-fn-not: pair* zeroinitializer
def main(): Void = ()
EOF
expect_fail_case w5a_multiline_sym_not "forbidden-ir-present" "$TMP_DIR/fake_multiline_sym_ir.sh"

mkdir -p "$TMP_DIR/w5a_manifest_opt0"
rm -f "$TMP_DIR/cc_args.log"
cat > "$TMP_DIR/w5a_manifest_opt0/ok.sdr" <<'EOF'
// @mode: ir-run
// @expect-stdout: manifest-opt0
// @file: sidra.toml
name = "mopt0"
version = "0.1.0"
[target.native]
opt = "0"
// @file: src/main.sdr
def main(): Void = printLn("manifest-opt0")
EOF
(CC="$TMP_DIR/cc_record.sh" run_ct --dir "$TMP_DIR/w5a_manifest_opt0" --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/w5a_manifest_opt0.out")
if ! grep -Fq -- "-O0" "$TMP_DIR/cc_args.log"; then
    echo "FAIL [w5a_manifest_opt0]: expected '-O0' from [target.native] opt = \"0\", got: $(cat "$TMP_DIR/cc_args.log")" >&2
    exit 1
fi
mkdir -p "$TMP_DIR/w5a_manifest_opt0_cli_override"
rm -f "$TMP_DIR/cc_args.log"
cat > "$TMP_DIR/w5a_manifest_opt0_cli_override/ok.sdr" <<'EOF'
// @mode: ir-run
// @flags: --release
// @expect-stdout: cli-wins
// @file: sidra.toml
name = "mopt0ovr"
version = "0.1.0"
[target.native]
opt = "0"
// @file: src/main.sdr
def main(): Void = printLn("cli-wins")
EOF
(CC="$TMP_DIR/cc_record.sh" run_ct --dir "$TMP_DIR/w5a_manifest_opt0_cli_override" --compiler "$ABS_SIDRA" --runtime "$ABS_RT" > "$TMP_DIR/w5a_manifest_opt0_cli_override.out")
if ! grep -Fq -- "-O2" "$TMP_DIR/cc_args.log"; then
    echo "FAIL [w5a_manifest_opt0_cli_override]: expected CLI '--release' ('-O2') to override manifest opt = \"0\", got: $(cat "$TMP_DIR/cc_args.log")" >&2
    exit 1
fi
echo "PASS [w5a_manifest_opt_priority]: [target.native] opt = \"0\" respected and CLI --release overrides it"

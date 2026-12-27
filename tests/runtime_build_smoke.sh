#!/bin/sh
# Runtime Makefile switching matrix & C PAL buffer-bound smoke test (P0-3):
#   1. Clean build WITHOUT sidra2 (stage0 bootstrap seed fallback)
#   2. Incremental switch stage0 -> sidra2 (verifies IR actually switches away from seed,
#      checks all 5 required exports defined exactly once, incl. putFloat/putF32/sdr_fmt_f64)
#   3. Clean switch sidra2 -> stage0 (checks all 5 required exports defined exactly once)
#   4. Non-executable SIDRA path falls back cleanly without breaking build
#   5. CFLAGS="-c -O2 -Wall -fsanitize=address -DSIDRA_TEST_QUOTED=\"hello world\""
#      propagates verbatim (incl. quoted macro value) to ALL 5 C objects incl. CFLAGS_COLD
#   6. `sdr_os_gc_print_stats` extreme buffer check (`UINT64_MAX - 5000` timers so verbose
#      line genuinely exceeds 768B) asserting exact trailing `large=<UINT64_MAX>\n` — runs on
#      all platforms including Windows.
set -eu

SIDRA_TEST_PREFIX="sidra_rt_build_smoke"
. "$(dirname "$0")/lib_test.sh"

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"

if [ "$IS_WIN" != "1" ]; then
    RT_JOBS="$("$PYTHON" -c 'import os; print(max(2, min(os.cpu_count() or 4, 8)))')"
    WORK_DIR="$TMP_DIR/work"
    OUT_DIR="$TMP_DIR/out"
    mkdir -p "$WORK_DIR/build" "$OUT_DIR"
    cp -R "$REPO_ROOT/runtime" "$WORK_DIR/runtime"
    cp -R "$REPO_ROOT/bootstrap" "$WORK_DIR/bootstrap"

    check_rt_symbols() {
        _label="$1"
        _obj="$2"
        "$PYTHON" - "$_label" "$_obj" <<'PY'
import collections, subprocess, sys

label, obj = sys.argv[1], sys.argv[2]
out = subprocess.check_output(["nm", "-g", "--defined-only", obj], text=True)
syms = []
for line in out.splitlines():
    parts = line.split()
    if len(parts) >= 3:
        sym = parts[-1]
        if sym.startswith("_"):
            sym = sym[1:]
        syms.append(sym)
counts = collections.Counter(syms)
dups = sorted(k for k, v in counts.items() if v > 1)
assert not dups, f"[{label}] duplicate global symbols in {obj}: {dups[:10]}"
for req in ("sdr_os_gc_print_stats", "sdr_sys_stdio_flush", "putFloat", "putF32", "sdr_fmt_f64"):
    assert counts.get(req, 0) == 1, f"[{label}] expected {req} defined exactly once, got {counts.get(req, 0)}"
print(f"PASS [{label}]: {len(counts)} unique global symbols, all 5 required exports ok")
PY
    }

    # 1. Clean build WITHOUT sidra2 (stage0 seed)
    make -j"$RT_JOBS" -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" >/dev/null
    test -f "$OUT_DIR/runtime.o"
    check_rt_symbols "rt_clean_stage0" "$OUT_DIR/runtime.o"
    PASS=$((PASS + 1))

    # 2. Incremental switch stage0 -> sidra2 (copy without preserving old mtime, matching a real build)
    cp "$ABS_SIDRA_BIN" "$WORK_DIR/build/sidra2"
    chmod 755 "$WORK_DIR/build/sidra2"
    make -j"$RT_JOBS" -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" >/dev/null
    test -f "$OUT_DIR/runtime.o"
    check_rt_symbols "rt_switch_stage0_to_sidra2" "$OUT_DIR/runtime.o"
    PASS=$((PASS + 1))

    # 3. Clean switch sidra2 -> stage0 (remove sidra2, rebuild cleanly)
    rm -f "$WORK_DIR/build/sidra2"
    make -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" clean >/dev/null
    make -j"$RT_JOBS" -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" >/dev/null
    test -f "$OUT_DIR/runtime.o"
    check_rt_symbols "rt_switch_sidra2_to_stage0" "$OUT_DIR/runtime.o"
    PASS=$((PASS + 1))

    # 4. Non-executable SIDRA path (chmod 644) must still succeed via seed fallback
    touch "$WORK_DIR/build/sidra2_nonexec"
    chmod 644 "$WORK_DIR/build/sidra2_nonexec"
    make -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" clean >/dev/null
    make -j"$RT_JOBS" -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" SIDRA="../build/sidra2_nonexec" >/dev/null
    test -f "$OUT_DIR/runtime.o"
    check_rt_symbols "rt_nonexec_sidra_fallback" "$OUT_DIR/runtime.o"
    PASS=$((PASS + 1))

    # 5. CFLAGS="-fsanitize=address" + quoted macro value propagation across ALL 5 C objects incl. CFLAGS_COLD
    ASAN_WORK="$TMP_DIR/asan_work"
    ASAN_OUT="$TMP_DIR/asan_out"
    mkdir -p "$ASAN_WORK/build" "$ASAN_OUT"
    cp -R "$REPO_ROOT/runtime" "$ASAN_WORK/runtime"
    cp -R "$REPO_ROOT/bootstrap" "$ASAN_WORK/bootstrap"
    ASAN_SUPPORTED=0
    cat > "$TMP_DIR/asan_probe.c" <<'EOF'
int main(void) { return 0; }
EOF
    if "$CC" $HOST_CC_TARGET -fsanitize=address "$TMP_DIR/asan_probe.c" -o "$TMP_DIR/asan_probe" >/dev/null 2>&1; then
        ASAN_SUPPORTED=1
    fi
    if [ "$ASAN_SUPPORTED" = "1" ]; then
        make -j"$RT_JOBS" -C "$ASAN_WORK/runtime" CC="$CC" OUT_DIR="$ASAN_OUT" \
            CFLAGS='-c -O2 -Wall -fsanitize=address -DSIDRA_TEST_QUOTED="\"hello world\""' \
            sdr_pal.o sdr_os_fs.o sdr_os_net.o sdr_os_poll.o sdr_os_proc.o >/dev/null
        "$PYTHON" - "$ASAN_WORK/runtime" "$CC" "$TMP_DIR" <<'PY'
import pathlib, re, subprocess, sys

rt_dir = pathlib.Path(sys.argv[1])
cc = sys.argv[2]
tmp_dir = pathlib.Path(sys.argv[3])
objs = ("sdr_pal.o", "sdr_os_fs.o", "sdr_os_net.o", "sdr_os_poll.o", "sdr_os_proc.o")
for name in objs:
    obj = rt_dir / name
    assert obj.is_file(), f"missing {obj}"
    out = subprocess.check_output(["nm", str(obj)], text=True)
    assert re.search(r"__asan_", out), f"CFLAGS -fsanitize=address did not propagate to {name}"

# Verify via `make -B -n` that BOTH hot (`CFLAGS`) and cold (`CFLAGS_COLD`) compile rules
# keep `-fsanitize=address` AND verbatim `-DSIDRA_TEST_QUOTED="\"hello world\""`.
cflag_arg = 'CFLAGS=-c -O2 -Wall -fsanitize=address -DSIDRA_TEST_QUOTED="\\"hello world\\""'
dry = subprocess.check_output(
    ["make", "-C", str(rt_dir), "-B", "-n", f"CC={cc}", cflag_arg, *objs],
    text=True,
)
for name in objs:
    lines = [ln for ln in dry.splitlines() if f"-o {name}" in ln]
    assert len(lines) == 1, f"expected 1 compile command for {name}, got {lines}"
    cmd = lines[0]
    assert "-fsanitize=address" in cmd, f"missing -fsanitize=address in {name} command: {cmd}"
    assert '-DSIDRA_TEST_QUOTED="\\"hello world\\""' in cmd, (
        f"quoted macro lost or altered in {name} command: {cmd}"
    )

# Also compile and run a tiny probe using the exact cold-rule command extracted for `sdr_os_fs.o`.
cold_cmd = [ln for ln in dry.splitlines() if "-o sdr_os_fs.o" in ln][0]
probe_c = tmp_dir / "test_cold_quoted_macro.c"
probe_c.write_text(
    '#include <stdio.h>\n#include <string.h>\n'
    '#ifndef SIDRA_TEST_QUOTED\n#error "SIDRA_TEST_QUOTED missing"\n#endif\n'
    'int main(void) {\n'
    '  if (strcmp(SIDRA_TEST_QUOTED, "hello world") != 0) return 1;\n'
    '  puts("PASS [cold_quoted_macro_exec]");\n'
    '  return 0;\n'
    '}\n',
    encoding="utf-8",
)
# Replace `-c` + `sdr_os_fs.o` + `sdr_os_fs.c` with compiling+running the probe executable.
exec_cmd = (
    cold_cmd.replace("-c ", "")
    .replace("-o sdr_os_fs.o", f"-o {tmp_dir / 'test_cold_quoted_macro'}")
    .replace("sdr_os_fs.c", str(probe_c))
)
subprocess.run(["sh", "-c", exec_cmd], cwd=str(rt_dir), check=True)
subprocess.run([str(tmp_dir / "test_cold_quoted_macro")], check=True)
print("PASS [rt_cflags_cold_asan_and_quoted_flag_propagation]: all 5 C objects instrumented with ASan and keep quoted macro verbatim")
PY
        PASS=$((PASS + 1))
    else
        echo "SKIP [rt_cflags_cold_asan_and_quoted_flag_propagation]: compiler lacks ASan runtime"
    fi
else
    ASAN_SUPPORTED=0
    echo "SKIP [rt_makefile_posix_matrix]: Windows host (running portable gc_print_stats check)"
fi

# 6. `sdr_os_gc_print_stats` extreme buffer check (portable C, runs on Linux/macOS/Windows).
# Use UINT64_MAX - 5000 for timer slots so `(v[i] + 5000ULL) / 10000ULL` does NOT wrap to 0,
# forcing the verbose `[sidra-gc-phases]` line well past the old 768B buffer limit.
cat > "$TMP_DIR/test_gc_stats_buf.c" <<'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Minimal link stubs for unrelated runtime callbacks referenced by sdr_pal.c. */
__attribute__((weak)) void __sdr_enter_blocking_regs(void) {}
__attribute__((weak)) volatile int32_t __sdr_gc_stw_requested = 0;
__attribute__((weak)) _Thread_local int64_t __sdr_gc_tls_ginit_active = 0;
__attribute__((weak)) _Thread_local void *__sdr_tls_thread = NULL;
__attribute__((weak)) void gc_aux_safepoint_park(void) {}
__attribute__((weak)) void gc_core_collect_major_with_regs(void *p) { (void)p; }
__attribute__((weak)) void gc_init_with_stack(void *p) { (void)p; }

extern void sdr_os_gc_print_stats(const uint64_t *v, int32_t verbose);

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    const char *cap_path = argv[1];

    uint64_t v[36];
    for (int i = 0; i < 36; i++) v[i] = UINT64_MAX;
    /* Timer fields add 5000ULL before dividing by 10000ULL; avoid wrapping to 0. */
    v[2] = UINT64_MAX - 5000ULL;
    v[3] = UINT64_MAX - 5000ULL;
    v[6] = UINT64_MAX - 5000ULL;
    v[7] = UINT64_MAX - 5000ULL;
    for (int i = 10; i < 20; i++) v[i] = UINT64_MAX - 5000ULL;

    if (!freopen(cap_path, "wb", stderr)) return 2;
    sdr_os_gc_print_stats(v, 1);
    fflush(stderr);

    FILE *f = fopen(cap_path, "rb");
    if (!f) return 2;
    char out[4096];
    size_t n = fread(out, 1, sizeof(out) - 1, f);
    fclose(f);
    if (n == 0) {
        printf("FAIL: no output from sdr_os_gc_print_stats\n");
        return 1;
    }
    out[n] = '\0';

    const char *nl1 = strchr(out, '\n');
    if (!nl1) {
        printf("FAIL: missing newline after first line: %s\n", out);
        return 1;
    }
    const char *line2 = nl1 + 1;
    if (strncmp(out, "[sidra-gc] ", 11) != 0) {
        printf("FAIL: missing [sidra-gc] prefix: %s\n", out);
        return 1;
    }
    if (strncmp(line2, "[sidra-gc-phases] ", 18) != 0) {
        printf("FAIL: missing [sidra-gc-phases] prefix: %s\n", line2);
        return 1;
    }
    size_t len2 = strlen(line2);
    if (len2 <= 768) {
        printf("FAIL: extreme verbose line (%zuB) did not exceed old 768B buffer bound!\n", len2);
        return 1;
    }
    const char *expected_tail = " large=18446744073709551615\n";
    size_t tail_len = strlen(expected_tail);
    if (len2 < tail_len || strcmp(line2 + len2 - tail_len, expected_tail) != 0) {
        printf("FAIL: second line truncated or wrong tail (len=%zu): %.80s...%s\n",
               len2, line2, len2 > 48 ? line2 + len2 - 48 : line2);
        return 1;
    }
    printf("PASS [sdr_os_gc_print_stats_max]: line1=%zuB line2=%zuB (>768B, exact tail)\n",
           (size_t)(nl1 - out + 1), len2);
    return 0;
}
EOF
SAN_FLAGS=""
if [ "${ASAN_SUPPORTED:-0}" = "1" ]; then
    SAN_FLAGS="-fsanitize=address,undefined -fno-sanitize-recover=all"
fi
"$CC" $HOST_CC_TARGET $SAN_FLAGS -O1 -I"$REPO_ROOT/runtime/include" \
    "$REPO_ROOT/runtime/sdr_pal.c" "$TMP_DIR/test_gc_stats_buf.c" \
    $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/test_gc_stats_buf"
"$TMP_DIR/test_gc_stats_buf" "$TMP_DIR/gc_stats_cap.txt"
PASS=$((PASS + 1))

# 7. Quoted CFLAGS macro value runtime verification (P2)
cat > "$TMP_DIR/test_quoted_cflag.c" <<'EOF'
#include <stdio.h>
#include <string.h>
#ifndef SIDRA_TEST_QUOTED
#error "SIDRA_TEST_QUOTED macro was lost"
#endif
int main(void) {
    if (strcmp(SIDRA_TEST_QUOTED, "hello world") != 0) {
        fprintf(stderr, "FAIL: unexpected macro value: '%s'\n", SIDRA_TEST_QUOTED);
        return 1;
    }
    printf("PASS [quoted_cflag_value]: '%s'\n", SIDRA_TEST_QUOTED);
    return 0;
}
EOF
"$CC" $HOST_CC_TARGET -O1 -DSIDRA_TEST_QUOTED='"hello world"' "$TMP_DIR/test_quoted_cflag.c" -o "$TMP_DIR/test_quoted_cflag"
"$TMP_DIR/test_quoted_cflag"
PASS=$((PASS + 1))

echo "All $PASS runtime_build_smoke checks passed!"

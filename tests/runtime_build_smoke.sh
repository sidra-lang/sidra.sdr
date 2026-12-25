#!/bin/sh
# Runtime Makefile switching matrix & C PAL buffer-bound smoke test (P0-3):
#   1. Clean build WITHOUT sidra2 (stage0 bootstrap seed fallback)
#   2. Incremental switch stage0 -> sidra2 -> stage0 (no duplicate/missing core symbols)
#   3. Non-executable SIDRA path falls back cleanly without breaking build
#   4. CFLAGS="-c -O2 -Wall -fsanitize=address" propagates to ALL C objects incl. CFLAGS_COLD
#   5. `sdr_os_gc_print_stats` extreme UINT64_MAX buffer check (no truncation, ends with '\n')
set -eu

SIDRA_TEST_PREFIX="sidra_rt_build_smoke"
. "$(dirname "$0")/lib_test.sh"

# Skip on Windows MSYS/MinGW where partial `ld -r` / POSIX `nm` semantics differ.
if [ "$IS_WIN" = "1" ]; then
    echo "SKIP [runtime_build_smoke]: Windows host"
    exit 0
fi

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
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
for req in ("sdr_os_gc_print_stats", "sdr_sys_stdio_flush"):
    assert counts.get(req, 0) == 1, f"[{label}] expected {req} defined exactly once, got {counts.get(req, 0)}"
print(f"PASS [{label}]: {len(counts)} unique global symbols, core exports ok")
PY
}

# 1. Clean build WITHOUT sidra2 (stage0 seed)
make -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" >/dev/null
test -f "$OUT_DIR/runtime.o"
check_rt_symbols "rt_clean_stage0" "$OUT_DIR/runtime.o"
PASS=$((PASS + 1))

# 2. Incremental switch stage0 -> sidra2 (rebuilds from source)
cp "$ABS_SIDRA_BIN" "$WORK_DIR/build/sidra2"
chmod 755 "$WORK_DIR/build/sidra2"
touch "$WORK_DIR/build/sidra2"
make -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" >/dev/null
test -f "$OUT_DIR/runtime.o"
check_rt_symbols "rt_switch_stage0_to_sidra2" "$OUT_DIR/runtime.o"
PASS=$((PASS + 1))

# 3. Incremental switch sidra2 -> stage0 (remove sidra2, rebuild cleanly without `make clean`)
rm -f "$WORK_DIR/build/sidra2"
touch "$WORK_DIR/bootstrap/stage0_runtime.ll.xz" "$WORK_DIR/bootstrap/stage0_conc.ll.xz" \
      "$WORK_DIR/bootstrap/stage0_gc_verify.ll.xz" "$WORK_DIR/bootstrap/stage0_sys_fs.ll.xz"
make -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" >/dev/null
test -f "$OUT_DIR/runtime.o"
check_rt_symbols "rt_switch_sidra2_to_stage0" "$OUT_DIR/runtime.o"
PASS=$((PASS + 1))

# 4. Non-executable SIDRA path (chmod 644) must still succeed via seed fallback
touch "$WORK_DIR/build/sidra2_nonexec"
chmod 644 "$WORK_DIR/build/sidra2_nonexec"
make -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" SIDRA="../build/sidra2_nonexec" >/dev/null
test -f "$OUT_DIR/runtime.o"
check_rt_symbols "rt_nonexec_sidra_fallback" "$OUT_DIR/runtime.o"
PASS=$((PASS + 1))

# 5. CFLAGS="-fsanitize=address" propagation check across all C objects incl. CFLAGS_COLD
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
    make -C "$ASAN_WORK/runtime" CC="$CC" OUT_DIR="$ASAN_OUT" \
        CFLAGS="-c -O2 -Wall -fsanitize=address" \
        sdr_pal.o sdr_os_fs.o sdr_os_net.o sdr_os_poll.o sdr_os_proc.o >/dev/null
    "$PYTHON" - "$ASAN_WORK/runtime" <<'PY'
import pathlib, re, subprocess, sys

rt_dir = pathlib.Path(sys.argv[1])
for name in ("sdr_pal.o", "sdr_os_fs.o", "sdr_os_net.o", "sdr_os_poll.o", "sdr_os_proc.o"):
    obj = rt_dir / name
    assert obj.is_file(), f"missing {obj}"
    out = subprocess.check_output(["nm", str(obj)], text=True)
    assert re.search(r"__asan_", out), f"CFLAGS -fsanitize=address did not propagate to {name}"
print("PASS [rt_cflags_cold_asan_propagation]: all 5 C objects instrumented with ASan")
PY
    PASS=$((PASS + 1))
else
    echo "SKIP [rt_cflags_cold_asan_propagation]: compiler lacks ASan runtime"
fi

# 6. `sdr_os_gc_print_stats` extreme UINT64_MAX buffer check (with ASan+UBSan when supported)
cat > "$TMP_DIR/test_gc_stats_buf.c" <<'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

/* Minimal link stubs for unrelated runtime callbacks referenced by sdr_pal.c. */
__attribute__((weak)) void __sdr_enter_blocking_regs(void) {}
__attribute__((weak)) volatile int32_t __sdr_gc_stw_requested = 0;
__attribute__((weak)) _Thread_local int64_t __sdr_gc_tls_ginit_active = 0;
__attribute__((weak)) _Thread_local void *__sdr_tls_thread = NULL;
__attribute__((weak)) void gc_aux_safepoint_park(void) {}
__attribute__((weak)) void gc_core_collect_major_with_regs(void *p) { (void)p; }
__attribute__((weak)) void gc_init_with_stack(void *p) { (void)p; }

extern void sdr_os_gc_print_stats(const uint64_t *v, int32_t verbose);

int main(void) {
    uint64_t v[36];
    for (int i = 0; i < 36; i++) v[i] = UINT64_MAX;

    int fds[2];
    if (pipe(fds) != 0) return 2;
    int saved_err = dup(2);
    if (saved_err < 0) return 2;
    if (dup2(fds[1], 2) < 0) return 2;
    close(fds[1]);

    sdr_os_gc_print_stats(v, 1);

    fflush(NULL);
    dup2(saved_err, 2);
    close(saved_err);

    char out[4096];
    ssize_t n = read(fds[0], out, sizeof(out) - 1);
    close(fds[0]);
    if (n <= 0) {
        fprintf(stderr, "FAIL: no output from sdr_os_gc_print_stats\n");
        return 1;
    }
    out[n] = '\0';

    const char *nl1 = strchr(out, '\n');
    if (!nl1) {
        fprintf(stderr, "FAIL: missing newline after first line: %s\n", out);
        return 1;
    }
    const char *line2 = nl1 + 1;
    if (strncmp(out, "[sidra-gc] ", 11) != 0) {
        fprintf(stderr, "FAIL: missing [sidra-gc] prefix: %s\n", out);
        return 1;
    }
    if (strncmp(line2, "[sidra-gc-phases] ", 18) != 0) {
        fprintf(stderr, "FAIL: missing [sidra-gc-phases] prefix: %s\n", line2);
        return 1;
    }
    size_t len2 = strlen(line2);
    if (len2 == 0 || line2[len2 - 1] != '\n') {
        fprintf(stderr, "FAIL: second line does not end with newline (len=%zu)\n", len2);
        return 1;
    }
    if (!strstr(line2, "large=")) {
        fprintf(stderr, "FAIL: second line truncated before 'large=' (len=%zu): %s\n", len2, line2);
        return 1;
    }
    printf("PASS [sdr_os_gc_print_stats_max]: line1=%zuB line2=%zuB (no truncation)\n",
           (size_t)(nl1 - out + 1), len2);
    return 0;
}
EOF
SAN_FLAGS=""
if [ "$ASAN_SUPPORTED" = "1" ]; then
    SAN_FLAGS="-fsanitize=address,undefined -fno-sanitize-recover=all"
fi
"$CC" $HOST_CC_TARGET $SAN_FLAGS -O1 -I"$REPO_ROOT/runtime/include" \
    "$REPO_ROOT/runtime/sdr_pal.c" "$TMP_DIR/test_gc_stats_buf.c" \
    $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/test_gc_stats_buf"
"$TMP_DIR/test_gc_stats_buf"
PASS=$((PASS + 1))

echo "All $PASS runtime_build_smoke checks passed!"

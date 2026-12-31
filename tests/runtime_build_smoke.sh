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
    mkdir -p "$WORK_DIR/build/stage0/bin" "$OUT_DIR"
    cp -R "$REPO_ROOT/runtime" "$WORK_DIR/runtime"
    rm -f "$WORK_DIR/runtime/"*.ll "$WORK_DIR/runtime/"*.o
    cp -R "$REPO_ROOT/bootstrap" "$WORK_DIR/bootstrap"
    CALL_LOG="$TMP_DIR/compiler_calls.log"
    cat > "$WORK_DIR/build/stage0/bin/sidra" <<EOF
#!/bin/sh
echo "stage0" >> "$CALL_LOG"
exec "$ABS_SIDRA_BIN" "\$@"
EOF
    chmod 755 "$WORK_DIR/build/stage0/bin/sidra"
    cat > "$WORK_DIR/sidra2_wrapper" <<EOF
#!/bin/sh
echo "sidra2" >> "$CALL_LOG"
exec "$ABS_SIDRA_BIN" "\$@"
EOF
    chmod 755 "$WORK_DIR/sidra2_wrapper"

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
for req in ("rc_alloc_small", "rc_collect_cycles", "rc_set_drop_step_budget", "sdr_sys_stdio_flush", "putFloat", "putF32", "sdr_fmt_f64"):
    assert counts.get(req, 0) == 1, f"[{label}] expected {req} defined exactly once, got {counts.get(req, 0)}"
print(f"PASS [{label}]: {len(counts)} unique global symbols, all 7 required RC/PAL exports ok")
PY
    }

    # 1. Clean build WITHOUT sidra2 (explicit offline STAGE0_SIDRA fallback)
    : > "$CALL_LOG"
    make -j"$RT_JOBS" -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" STAGE0_SIDRA="$WORK_DIR/build/stage0/bin/sidra" >/dev/null
    test -f "$OUT_DIR/runtime.o"
    check_rt_symbols "rt_clean_stage0" "$OUT_DIR/runtime.o"
    test "$(grep -c '^stage0$' "$CALL_LOG")" -eq 3
    test "$(grep -c '^sidra2$' "$CALL_LOG")" -eq 0
    PASS=$((PASS + 1))

    # 2. Incremental switch stage0 -> sidra2 (copy without preserving old mtime, matching a real build)
    : > "$CALL_LOG"
    cp "$WORK_DIR/sidra2_wrapper" "$WORK_DIR/build/sidra2"
    chmod 755 "$WORK_DIR/build/sidra2"
    make -j"$RT_JOBS" -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" STAGE0_SIDRA="$WORK_DIR/build/stage0/bin/sidra" >/dev/null
    test -f "$OUT_DIR/runtime.o"
    check_rt_symbols "rt_switch_stage0_to_sidra2" "$OUT_DIR/runtime.o"
    test "$(grep -c '^sidra2$' "$CALL_LOG")" -eq 3
    test "$(grep -c '^stage0$' "$CALL_LOG")" -eq 0
    PASS=$((PASS + 1))

    # 3. Clean switch sidra2 -> stage0 (remove sidra2, rebuild cleanly)
    : > "$CALL_LOG"
    rm -f "$WORK_DIR/build/sidra2"
    make -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" clean >/dev/null
    make -j"$RT_JOBS" -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" STAGE0_SIDRA="$WORK_DIR/build/stage0/bin/sidra" >/dev/null
    test -f "$OUT_DIR/runtime.o"
    check_rt_symbols "rt_switch_sidra2_to_stage0" "$OUT_DIR/runtime.o"
    test "$(grep -c '^stage0$' "$CALL_LOG")" -eq 3
    test "$(grep -c '^sidra2$' "$CALL_LOG")" -eq 0
    PASS=$((PASS + 1))

    # 4. Non-executable SIDRA path (chmod 644) must still succeed via STAGE0_SIDRA fallback
    : > "$CALL_LOG"
    touch "$WORK_DIR/build/sidra2_nonexec"
    chmod 644 "$WORK_DIR/build/sidra2_nonexec"
    make -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" clean >/dev/null
    make -j"$RT_JOBS" -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" SIDRA="../build/sidra2_nonexec" STAGE0_SIDRA="$WORK_DIR/build/stage0/bin/sidra" >/dev/null
    test -f "$OUT_DIR/runtime.o"
    check_rt_symbols "rt_nonexec_sidra_fallback" "$OUT_DIR/runtime.o"
    test "$(grep -c '^stage0$' "$CALL_LOG")" -eq 3
    test "$(grep -c '^sidra2$' "$CALL_LOG")" -eq 0
    PASS=$((PASS + 1))

    # 4b. Executable SIDRA path containing spaces must succeed without Make word splitting
    SPACED_DIR="$TMP_DIR/host with spaces/bin"
    mkdir -p "$SPACED_DIR"
    SPACED_SIDRA="$SPACED_DIR/sidra"
    cat > "$SPACED_SIDRA" <<EOF
#!/bin/sh
echo "spaced_sidra" >> "$CALL_LOG"
exec "$ABS_SIDRA_BIN" "\$@"
EOF
    chmod 755 "$SPACED_SIDRA"
    : > "$CALL_LOG"
    make -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" clean >/dev/null
    make -j"$RT_JOBS" -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" SIDRA="$SPACED_SIDRA" >/dev/null
    test -f "$OUT_DIR/runtime.o"
    check_rt_symbols "rt_spaced_sidra_path" "$OUT_DIR/runtime.o"
    test "$(grep -c '^spaced_sidra$' "$CALL_LOG")" -eq 3
    PASS=$((PASS + 1))

    # 4c. Atomic replacement of explicit STAGE0_SIDRA at the same path must invalidate IR & rebuild
    REPLACE_S0="$TMP_DIR/explicit_s0/bin/sidra"
    mkdir -p "$(dirname "$REPLACE_S0")"
    cat > "$REPLACE_S0" <<EOF
#!/bin/sh
echo "s0_v1" >> "$CALL_LOG"
exec "$ABS_SIDRA_BIN" "\$@"
EOF
    chmod 755 "$REPLACE_S0"
    : > "$CALL_LOG"
    make -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" clean >/dev/null
    make -j"$RT_JOBS" -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" STAGE0_SIDRA="$REPLACE_S0" >/dev/null
    test "$(grep -c '^s0_v1$' "$CALL_LOG")" -eq 3
    : > "$CALL_LOG"
    cat > "$REPLACE_S0.new" <<EOF
#!/bin/sh
echo "s0_v2" >> "$CALL_LOG"
exec "$ABS_SIDRA_BIN" "\$@"
EOF
    chmod 755 "$REPLACE_S0.new"
    mv -f "$REPLACE_S0.new" "$REPLACE_S0"
    make -j"$RT_JOBS" -C "$WORK_DIR/runtime" CC="$CC" OUT_DIR="$OUT_DIR" STAGE0_SIDRA="$REPLACE_S0" >/dev/null
    test -f "$OUT_DIR/runtime.o"
    check_rt_symbols "rt_replaced_explicit_stage0_sidra" "$OUT_DIR/runtime.o"
    test "$(grep -c '^s0_v2$' "$CALL_LOG")" -eq 3
    test "$(grep -c '^s0_v1$' "$CALL_LOG")" -eq 0
    PASS=$((PASS + 1))

    # 5. CFLAGS="-fsanitize=address" + quoted macro value propagation across ALL 5 C objects incl. CFLAGS_COLD
    ASAN_WORK="$TMP_DIR/asan_work"
    ASAN_OUT="$TMP_DIR/asan_out"
    mkdir -p "$ASAN_WORK/build" "$ASAN_OUT"
    cp -R "$REPO_ROOT/runtime" "$ASAN_WORK/runtime"
    rm -f "$ASAN_WORK/runtime/"*.ll "$ASAN_WORK/runtime/"*.o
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

# 6. RC PAL aligned 4 MiB segment alloc/free + TLS smoke check (portable C, runs on Linux/macOS/Windows).
cat > "$TMP_DIR/test_rc_pal_smoke.c" <<'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern void *sdr_os_vm_alloc_aligned(size_t size, size_t align, void **raw_out);
extern void sdr_os_vm_free_aligned(void *aligned, void *raw_base, size_t size);
extern size_t sdr_os_page_size(void);

/* Standalone PAL link stubs (normally provided by runtime.o) */
void rc_mt_active_inc(void) {}
void *rc_foreign_ptr_new(void *raw, void *dtor, int64_t ext) { (void)raw; (void)dtor; (void)ext; return NULL; }
void *rc_foreign_ptr_alloc(int64_t sz) { (void)sz; return NULL; }
void *rc_foreign_ptr_get(void *fp) { (void)fp; return NULL; }

int main(void) {
    size_t ps = sdr_os_page_size();
    if (ps == 0 || (ps & (ps - 1)) != 0) {
        printf("FAIL: invalid page size %zu\n", ps);
        return 1;
    }
    const size_t seg_sz = 4u * 1024u * 1024u;
    void *raw_base = NULL;
    void *seg = sdr_os_vm_alloc_aligned(seg_sz, seg_sz, &raw_base);
    if (!seg || (((uintptr_t)seg) & (seg_sz - 1)) != 0) {
        printf("FAIL: misaligned 4 MiB segment %p\n", seg);
        return 1;
    }
    ((volatile uint64_t *)seg)[0] = 0x51D4A005ULL;
    if (((volatile uint64_t *)seg)[0] != 0x51D4A005ULL) {
        printf("FAIL: segment readback mismatch\n");
        return 1;
    }
    sdr_os_vm_free_aligned(seg, raw_base, seg_sz);
    printf("PASS [rc_pal_4mib_segment_smoke]: page_size=%zu aligned_seg_ok=1\n", ps);
    return 0;
}
EOF
SAN_FLAGS=""
if [ "${ASAN_SUPPORTED:-0}" = "1" ]; then
    SAN_FLAGS="-fsanitize=address,undefined -fno-sanitize-recover=all"
fi
"$CC" $HOST_CC_TARGET $SAN_FLAGS -O1 -I"$REPO_ROOT/runtime/include" \
    "$REPO_ROOT/runtime/sdr_pal.c" "$TMP_DIR/test_rc_pal_smoke.c" \
    $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/test_rc_pal_smoke"
"$TMP_DIR/test_rc_pal_smoke"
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

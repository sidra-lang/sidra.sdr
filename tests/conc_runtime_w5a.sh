#!/bin/sh
# Wave 5A runtime boundary & regression tests for `runtime/src/conc.sdr`,
# `runtime/src/gc_alloc.sdr`, and `runtime/sdr_pal.c`:
#   1. `INT64_MIN` RNG masking / `stealWorkerIdx` non-negative & exact offset bounds
#   2. `ringSlotIdx` wraparound & overflow-free bounds
#   3. `deadlineAddMsSat` saturation at `INT64_MAX` and `deadlineRemMsClamped` overflow safety
#      (both direct kernel checks and end-to-end `sleepMsCancel(INT64_MAX)` / `cancelSourceWithTimeout(INT64_MAX)`)
#   4. Real `std.conc.{actorSpawn, actorCall, actorAsk, actorSend, actorStop, await, awaitCancel}`
#      lifecycle checks:
#        - Live actor call/ask/send/awaitCancel work end-to-end
#        - Post-stop `actorSend` is safely rejected (no deadlock, no leak)
#        - Post-stop `actorCall`/`actorAsk`/`awaitCancel(actorCall)` abort cleanly with
#          `"actorCall on stopped actor"` (NO `SIGSEGV` exit 139 on `Int`, NO silent fake on `Void`)
#   5. On POSIX hosts (macOS/Linux):
#        - `sdr_os_vm_alloc_aligned` rejects invalid args & `sdr_os_cond_timedwait_ms` clamps negative timeout to 0
#        - Concurrent `sdr_actor_send` x `sdr_actor_stop` race stress (4 threads x 32 rounds)
set -eu

CC="${CC:-clang}"
SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
EXE_EXT="${EXE_EXT:-}"
BUILD_DIR="${BUILD_DIR:-$(dirname "$SIDRA_RUNTIME")}"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_conc_w5a.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

IS_WINDOWS=0
case "${OS:-}:${MSYSTEM:-}:${EXE_EXT}" in
    Windows_NT:*|*MINGW*:*|*MSYS*:*|*CYGWIN*:*|*::.exe|*:*:.exe)
        IS_WINDOWS=1
        ;;
esac

# 1. Real `std.conc` Actor & saturated-deadline regression test
cat > "$TMP_DIR/w5a_conc_test.sdr" << 'EOF'
use std.conc.{
    spawn, await, awaitCancel,
    actorSpawn, actorCall, actorAsk, actorSend, actorStop,
    CancelSource, CancelToken, WaitResult, Completed, Cancelled,
    cancelSourceNew, cancelSourceWithTimeout, cancelToken, cancel, cancelClose,
    isCancelled, sleepMsCancel
}
use sys.time.sleepMs

def assertTrue(ok: Bool, msg: String): Void =
    if (!ok) {
        printLn("FAIL: " + msg);
        panic(msg)
    }

def main(): Void = {
    let maxI64 = 9223372036854775807;

    // A. Live actor via public `std.conc` API
    let a = actorSpawn(() -> 42);
    let r1 = actorAsk(a, s -> s + 1);
    assertTrue(r1 == 43, "live actorAsk failed");
    let r2 = await(actorCall(a, s -> s + 2));
    assertTrue(r2 == 44, "live actorCall+await failed");
    let srcLive = cancelSourceNew();
    let tokLive = cancelToken(srcLive);
    let r3 = awaitCancel(actorCall(a, s -> s + 3), tokLive);
    assertTrue(match r3 { Completed(45) -> true, _ -> false }, "live awaitCancel(actorCall) failed");
    cancelClose(srcLive);
    actorSend(a, s -> { let _ = s; () });
    actorStop(a);
    // Double stop must be idempotent
    actorStop(a);
    // Post-stop fire-and-forget send must return cleanly without deadlock
    let i = cell 0;
    while (@i < 64) {
        actorSend(a, s -> { let _ = s; () });
        i <- @i + 1
    };

    // B. Huge sleepMsCancel must saturate deadline to INT64_MAX (NOT wrap negative & wake immediately)
    let src = cancelSourceNew();
    let tok = cancelToken(src);
    let ok0 = sleepMsCancel(0, tok);
    assertTrue(match ok0 { Completed(()) -> true, Cancelled -> false }, "sleepMsCancel(0) should complete");

    let canceller = spawn(() -> {
        sleepMs(30);
        cancel(src)
    });
    let resHuge = sleepMsCancel(maxI64, tok);
    await(canceller);
    assertTrue(match resHuge { Cancelled -> true, Completed(()) -> false }, "sleepMsCancel(INT64_MAX) must wait until cancelled");
    cancelClose(src);

    // C. cancelSourceWithTimeout(INT64_MAX) must NOT overflow negative and fire immediately
    let tsrc = cancelSourceWithTimeout(maxI64);
    let ttok = cancelToken(tsrc);
    sleepMs(30);
    assertTrue(!isCancelled(ttok), "cancelSourceWithTimeout(INT64_MAX) must not fire immediately");
    cancelClose(tsrc);

    printLn("PASS [w5a_conc_actor_and_sleep]")
}
EOF

"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/w5a_conc_test$EXE_EXT" "$TMP_DIR/w5a_conc_test.sdr"
"$TMP_DIR/w5a_conc_test$EXE_EXT"

# 2. Stopped-actor `actorCall` / `actorAsk` / `awaitCancel(actorCall)` must abort cleanly (NO SIGSEGV, NO silent Void fake)
run_stopped_abort_case() {
    _name="$1"
    _body="$2"
    cat > "$TMP_DIR/${_name}.sdr" << EOF
use std.conc.{
    await, awaitCancel,
    actorSpawn, actorCall, actorAsk, actorStop,
    cancelSourceNew, cancelToken, cancelClose
}

def main(): Void = {
    let a = actorSpawn(() -> 42);
    let before = actorAsk(a, s -> s + 1);
    if (before != 43) { panic("unexpected pre-stop value") };
    actorStop(a);
    ${_body}
    printLn("UNEXPECTED_SUCCESS")
}
EOF
    "$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/${_name}$EXE_EXT" "$TMP_DIR/${_name}.sdr"
    set +e
    "$TMP_DIR/${_name}$EXE_EXT" > "$TMP_DIR/${_name}.out" 2> "$TMP_DIR/${_name}.err"
    _rc=$?
    set -e
    if [ "$_rc" -eq 0 ] || [ "$_rc" -eq 139 ] || [ "$_rc" -eq 11 ]; then
        echo "FAIL [$_name]: expected clean non-SIGSEGV abort, got exit=$_rc" >&2
        cat "$TMP_DIR/${_name}.out" "$TMP_DIR/${_name}.err" >&2
        exit 1
    fi
    if ! grep -q "actorCall on stopped actor" "$TMP_DIR/${_name}.err"; then
        echo "FAIL [$_name]: expected 'actorCall on stopped actor' diagnostic (exit=$_rc):" >&2
        cat "$TMP_DIR/${_name}.out" "$TMP_DIR/${_name}.err" >&2
        exit 1
    fi
    echo "PASS [$_name]: clean abort (exit=$_rc)"
}

run_stopped_abort_case "w5a_stopped_call_int" 'let v = await(actorCall(a, s -> s + 1)); let _ = v; ()'
run_stopped_abort_case "w5a_stopped_ask_void" 'actorAsk(a, s -> { let _ = s; () }); ()'
run_stopped_abort_case "w5a_stopped_await_cancel" 'let cs = cancelSourceNew(); let _ = awaitCancel(actorCall(a, s -> s + 1), cancelToken(cs)); cancelClose(cs); ()'

# 3. Direct kernel boundary test importing `runtime/src/conc.sdr` (POSIX link without duplicate conc.o)
if [ "$IS_WINDOWS" -eq 0 ] && [ -f "$BUILD_DIR/runtime.o" ] && [ -f "$BUILD_DIR/sdr_pal.o" ]; then
    cat > "$TMP_DIR/w5a_kernels.sdr" << 'EOF'
use conc.{rngToNonNeg, ringSlotIdx, stealStartIdx, stealWorkerIdx, deadlineAddMsSat, deadlineRemMsClamped}
use rt_externs.*

pub extern "main" def w5aKernelsMain(): Int32 = {
    let minI64 = -9223372036854775807 - 1;
    let maxI64 = 9223372036854775807;

    if (rngToNonNeg(minI64) != 0) { 1i32 }
    else if (rngToNonNeg(-1) != maxI64) { 2i32 }
    else if (rngToNonNeg(-2) != maxI64 - 1) { 3i32 }
    else if (rngToNonNeg(42) != 42) { 4i32 }
    else if (stealStartIdx(minI64, 12) != 0) { 5i32 }
    else if (stealWorkerIdx(minI64, 12, 0) != 0) { 6i32 }
    else if (stealWorkerIdx(minI64, 12, 11) != 11) { 7i32 }
    else if (stealWorkerIdx(maxI64, 12, 5) != ((maxI64 % 12) + 5) % 12) { 8i32 }
    else if (stealWorkerIdx(-1, 12, 5) != ((maxI64 % 12) + 5) % 12) { 9i32 }
    else if (ringSlotIdx(10, 5, 12) != 3) { 10i32 }
    else if (ringSlotIdx(0, 12, 12) != 0) { 11i32 }
    else if (ringSlotIdx(7, 0, 12) != 7) { 12i32 }
    else if (deadlineAddMsSat(1000, maxI64) != maxI64) { 13i32 }
    else if (deadlineAddMsSat(1000, 9223372036855) != maxI64) { 14i32 }
    else if (deadlineAddMsSat(maxI64 - 500, 1) != maxI64) { 15i32 }
    else if (deadlineAddMsSat(1000, 5) != 5001000) { 16i32 }
    else if (deadlineAddMsSat(1000, -10) != 1000) { 17i32 }
    else if (deadlineRemMsClamped(maxI64, 0) != 2147483647i32) { 18i32 }
    else if (deadlineRemMsClamped(maxI64, 1000) != 2147483647i32) { 19i32 }
    else if (deadlineRemMsClamped(1000, 1000) != 0i32) { 20i32 }
    else if (deadlineRemMsClamped(500, 1000) != 0i32) { 21i32 }
    else if (deadlineRemMsClamped(1001, 1000) != 1i32) { 22i32 }
    else if (deadlineRemMsClamped(2000000, 1000000) != 1i32) { 23i32 }
    else if (deadlineRemMsClamped(2000001, 1000000) != 2i32) { 24i32 }
    else 0i32
}
EOF

    "$SIDRA_BIN" --freestanding --no-project --src-root runtime/src -e "$TMP_DIR/w5a_kernels.sdr" -o "$TMP_DIR/w5a_kernels.ll"
    "$CC" -O2 -Wno-override-module -x ir "$TMP_DIR/w5a_kernels.ll" -x none \
        "$BUILD_DIR/runtime.o" "$BUILD_DIR/gc_verify.o" "$BUILD_DIR/sys_fs.o" \
        "$BUILD_DIR/sdr_pal.o" "$BUILD_DIR/sdr_os_fs.o" "$BUILD_DIR/sdr_os_net.o" \
        "$BUILD_DIR/sdr_os_poll.o" "$BUILD_DIR/sdr_os_proc.o" \
        -pthread -o "$TMP_DIR/w5a_kernels"
    "$TMP_DIR/w5a_kernels"
    echo "PASS [w5a_conc_kernels]"
fi

# 4. POSIX C tests: PAL bounds + concurrent actor_send x actor_stop stress
if [ "$IS_WINDOWS" -eq 0 ]; then
    cat > "$TMP_DIR/w5a_pal_test.c" << 'EOF'
#include <assert.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

void *sdr_os_vm_alloc_aligned(size_t size, size_t align, void **raw_out);
void sdr_os_vm_free_aligned(void *aligned, void *raw_base, size_t size);
void *sdr_os_mutex_new(void);
void sdr_os_mutex_free(void *m);
void sdr_os_mutex_lock(void *m);
void sdr_os_mutex_unlock(void *m);
void *sdr_os_cond_new(void);
void sdr_os_cond_free(void *c);
int32_t sdr_os_cond_timedwait_ms(void *c, void *m, int32_t ms);
void *sdr_os_mono_cond_new(void);
int32_t sdr_os_mono_cond_timedwait_ms(void *mc, void *m, int32_t ms);

int main(void) {
    void *raw = (void *)0xdeadbeef;
    assert(sdr_os_vm_alloc_aligned(4096, 4096, NULL) == NULL);
    assert(sdr_os_vm_alloc_aligned(0, 4096, &raw) == NULL);
    assert(sdr_os_vm_alloc_aligned(4096, 0, &raw) == NULL);
    assert(sdr_os_vm_alloc_aligned(4096, 3000, &raw) == NULL);      /* non-power-of-two */
    assert(sdr_os_vm_alloc_aligned(4096, 8192, &raw) == NULL);      /* align > size */
    assert(sdr_os_vm_alloc_aligned(SIZE_MAX, 4096, &raw) == NULL);  /* size * 2 overflow */
    assert(sdr_os_vm_alloc_aligned((SIZE_MAX / 2u) + 1u, 4096, &raw) == NULL);

    void *p = sdr_os_vm_alloc_aligned(65536, 16384, &raw);
    assert(p != NULL);
    assert(((uintptr_t)p & (16384u - 1u)) == 0u);
    sdr_os_vm_free_aligned(p, raw, 65536);

    void *mu = sdr_os_mutex_new();
    void *cv = sdr_os_cond_new();
    void *mc = sdr_os_mono_cond_new();
    assert(mu && cv && mc);
    sdr_os_mutex_lock(mu);
    assert(sdr_os_cond_timedwait_ms(cv, mu, -1) == 1);
    assert(sdr_os_cond_timedwait_ms(cv, mu, INT32_MIN) == 1);
    assert(sdr_os_mono_cond_timedwait_ms(mc, mu, -1) == 1);
    assert(sdr_os_mono_cond_timedwait_ms(mc, mu, INT32_MIN) == 1);
    sdr_os_mutex_unlock(mu);
    sdr_os_cond_free(cv);
    sdr_os_mutex_free(mu);

    printf("PASS [w5a_pal_bounds]\n");
    return 0;
}
EOF

    "$CC" -O2 -Wall -Wextra -Iruntime/include "$TMP_DIR/w5a_pal_test.c" "$SIDRA_RUNTIME" -pthread -o "$TMP_DIR/w5a_pal_test"
    "$TMP_DIR/w5a_pal_test"

    cat > "$TMP_DIR/w5a_actor_stress.c" << 'EOF'
#include <assert.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>

extern void sidra_rt_init(void);
extern void *sdr_actor_spawn(void *init_runner, void *init_cls);
extern void sdr_actor_send(void *actor, void *runner, void *cls);
extern void sdr_actor_stop(void *actor);
extern void gc_thread_attach(void *anchor);
extern void gc_thread_detach(void);

static void *g_actor = NULL;

static void *sender_thread(void *arg) {
    (void)arg;
    int anchor = 0;
    gc_thread_attach(&anchor);
    for (int i = 0; i < 400; i++) {
        sdr_actor_send(g_actor, NULL, NULL);
    }
    gc_thread_detach();
    return NULL;
}

int main(void) {
    sidra_rt_init();
    for (int round = 0; round < 32; round++) {
        g_actor = sdr_actor_spawn(NULL, NULL);
        pthread_t th[4];
        for (int i = 0; i < 4; i++) {
            assert(pthread_create(&th[i], NULL, sender_thread, NULL) == 0);
        }
        sdr_actor_stop(g_actor);
        for (int i = 0; i < 4; i++) {
            assert(pthread_join(th[i], NULL) == 0);
        }
        /* Post-stop sends must be safely rejected without deadlock/crash */
        for (int i = 0; i < 16; i++) {
            sdr_actor_send(g_actor, NULL, NULL);
        }
    }
    printf("PASS [w5a_actor_send_stop_race]\n");
    return 0;
}
EOF

    "$CC" -O2 -Wall -Wextra "$TMP_DIR/w5a_actor_stress.c" "$SIDRA_RUNTIME" -pthread -o "$TMP_DIR/w5a_actor_stress"
    "$TMP_DIR/w5a_actor_stress"
else
    echo "SKIP [w5a_posix_pthread_tests]: Windows host"
fi

echo "ALL Wave 5A runtime tests PASSED"

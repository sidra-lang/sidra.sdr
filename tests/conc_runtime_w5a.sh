#!/bin/sh
# Wave 5A runtime boundary & regression tests for `runtime/src/conc.sdr`,
# `runtime/src/gc_alloc.sdr`, and `runtime/sdr_pal.c`:
#   1. `INT64_MIN` RNG masking / `stealWorkerIdx` non-negative bounds for all `n`
#   2. `ringSlotIdx` wraparound & overflow-free bounds
#   3. `deadlineAddMsSat` saturation at `INT64_MAX` and `deadlineRemMsClamped` overflow safety
#      (both direct kernel checks and end-to-end `sleepMsCancel(INT64_MAX)` / `cancelSourceWithTimeout(INT64_MAX)`)
#   4. Stopped actor `sdr_actor_call` completes with `None` immediately (no deadlock/leak)
#      and `sdr_actor_send` is safely rejected; concurrent call x stop terminates cleanly
#   5. `sdr_os_vm_alloc_aligned` rejects invalid `align > size` / non-pow2 / `size == 0` / overflow
#      and `sdr_os_cond_timedwait_ms` clamps negative timeout to 0 (no 49.7-day wraparound)
set -eu

CC="${CC:-clang}"
SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
BUILD_DIR="${BUILD_DIR:-build}"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_conc_w5a.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

# 1. Pure Sidra runtime behavior test (stopped actor, saturated deadlines)
cat > "$TMP_DIR/w5a_conc_test.sdr" << 'EOF'
use std.conc.{
    spawn, await,
    CancelSource, CancelToken, WaitResult, Completed, Cancelled,
    cancelSourceNew, cancelSourceWithTimeout, cancelToken, cancel, cancelClose,
    isCancelled, sleepMsCancel
}
use sys.time.sleepMs

extern "sdr_actor_spawn" def c_actor_spawn(initRunner: Option Ptr, initCls: Option Ptr): Ptr
extern "sdr_actor_call" def c_actor_call(actor: Ptr, runner: Option Ptr, cls: Option Ptr): Ptr
extern "sdr_actor_send" def c_actor_send(actor: Ptr, runner: Option Ptr, cls: Option Ptr): Void
extern "sdr_actor_stop" def c_actor_stop(actor: Ptr): Void
extern "sdr_task_await" def c_task_await(task: Ptr): Option Ptr

def assertTrue(ok: Bool, msg: String): Void =
    if (!ok) {
        printLn("FAIL: " + msg);
        panic(msg)
    }

def main(): Void = {
    let maxI64 = 9223372036854775807;

    // A. Stopped actor call/send must NOT deadlock
    let act = c_actor_spawn(None, None);
    c_actor_stop(act);
    // Double stop must be idempotent
    c_actor_stop(act);
    // Send to stopped actor must return immediately
    let i = cell 0;
    while (@i < 64) {
        c_actor_send(act, None, None);
        i <- @i + 1
    };
    // Call to stopped actor must return a completed task with None immediately
    let j = cell 0;
    while (@j < 32) {
        let t = c_actor_call(act, None, None);
        let res = c_task_await(t);
        assertTrue(match res { None -> true, Some(_) -> false }, "stopped actor call should complete with None");
        j <- @j + 1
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

# 2. C driver validating PAL boundaries (aligned VM alloc + negative timedwait clamping)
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

# 3. Direct kernel boundary test importing `runtime/src/conc.sdr` (linked without duplicate conc.o)
cat > "$TMP_DIR/w5a_kernels.sdr" << 'EOF'
use conc.{rngToNonNeg, ringSlotIdx, stealStartIdx, stealWorkerIdx, deadlineAddMsSat, deadlineRemMsClamped}
use rt_externs.*

pub extern "main" def w5aKernelsMain(): Int32 = {
    let minI64 = -9223372036854775807 - 1;
    let maxI64 = 9223372036854775807;

    if (rngToNonNeg(minI64) != 0) { 1i32 }
    else if (rngToNonNeg(-1) != maxI64) { 2i32 }
    else if (rngToNonNeg(42) != 42) { 3i32 }
    else if (stealStartIdx(minI64, 12) != 0) { 4i32 }
    else if (stealWorkerIdx(minI64, 12, 0) != 0) { 5i32 }
    else if (stealWorkerIdx(minI64, 12, 11) != 11) { 6i32 }
    else if (stealWorkerIdx(maxI64, 12, 5) != ((maxI64 % 12) + 5) % 12) { 7i32 }
    else if (ringSlotIdx(10, 5, 12) != 3) { 8i32 }
    else if (ringSlotIdx(0, 12, 12) != 0) { 9i32 }
    else if (ringSlotIdx(7, 0, 12) != 7) { 10i32 }
    else if (deadlineAddMsSat(1000, maxI64) != maxI64) { 11i32 }
    else if (deadlineAddMsSat(1000, 9223372036855) != maxI64) { 12i32 }
    else if (deadlineAddMsSat(maxI64 - 500, 1) != maxI64) { 13i32 }
    else if (deadlineAddMsSat(1000, 5) != 5001000) { 14i32 }
    else if (deadlineAddMsSat(1000, -10) != 1000) { 15i32 }
    else if (deadlineRemMsClamped(maxI64, 0) != 2147483647i32) { 16i32 }
    else if (deadlineRemMsClamped(maxI64, 1000) != 2147483647i32) { 17i32 }
    else if (deadlineRemMsClamped(1000, 1000) != 0i32) { 18i32 }
    else if (deadlineRemMsClamped(500, 1000) != 0i32) { 19i32 }
    else if (deadlineRemMsClamped(1001, 1000) != 1i32) { 20i32 }
    else if (deadlineRemMsClamped(2000000, 1000000) != 1i32) { 21i32 }
    else if (deadlineRemMsClamped(2000001, 1000000) != 2i32) { 22i32 }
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

# 4. Run stopped-actor & saturated-deadline Sidra test
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/w5a_conc_test" "$TMP_DIR/w5a_conc_test.sdr"
"$TMP_DIR/w5a_conc_test"

# 5. Concurrent actor_call x actor_stop stress test
cat > "$TMP_DIR/w5a_actor_stress.c" << 'EOF'
#include <assert.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>

extern void sidra_rt_init(void);
extern void *sdr_actor_spawn(void *init_runner, void *init_cls);
extern void *sdr_actor_call(void *actor, void *runner, void *cls);
extern void sdr_actor_send(void *actor, void *runner, void *cls);
extern void sdr_actor_stop(void *actor);
extern void *sdr_task_await(void *task);
extern void gc_thread_attach(void *anchor);
extern void gc_thread_detach(void);

static void *g_actor = NULL;

static void *caller_thread(void *arg) {
    (void)arg;
    int anchor = 0;
    gc_thread_attach(&anchor);
    for (int i = 0; i < 200; i++) {
        void *t = sdr_actor_call(g_actor, NULL, NULL);
        void *r = sdr_task_await(t);
        assert(r == NULL);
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
            assert(pthread_create(&th[i], NULL, caller_thread, NULL) == 0);
        }
        sdr_actor_stop(g_actor);
        for (int i = 0; i < 4; i++) {
            assert(pthread_join(th[i], NULL) == 0);
        }
        void *t = sdr_actor_call(g_actor, NULL, NULL);
        assert(sdr_task_await(t) == NULL);
    }
    printf("PASS [w5a_actor_call_stop_race]\n");
    return 0;
}
EOF

"$CC" -O2 -Wall -Wextra "$TMP_DIR/w5a_actor_stress.c" "$SIDRA_RUNTIME" -pthread -o "$TMP_DIR/w5a_actor_stress"
"$TMP_DIR/w5a_actor_stress"
echo "ALL Wave 5A runtime tests PASSED"

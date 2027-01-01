#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

extern void *rc_alloc(int64_t payload_bytes, int64_t hdr_imm);
extern void rc_free_raw(void *payload);
extern void rc_drop(void *payload);
extern void rc_thread_detach(void);
extern int64_t rc_segment_count(void);
extern int64_t rc_global_remote_free_seq(void);
extern void *sdr_actor_spawn(void *(*init_fn)(void *), void *init_cls);
extern void *sdr_actor_call(void *actor, void *(*runner)(void *, void *), void *cls);
extern void *sdr_task_await(void *task);
extern void sdr_actor_stop(void *actor);
extern void pal_real_advise(void *addr, size_t len, int32_t aggressive);
extern int32_t pal_real_timedwait(void *cv, void *mu, int32_t ms);

enum { kObjs = 8192, kRes128 = 32768 };
static void *g_objs[kObjs];
static void *g_res128[kRes128];
static void *g_trigger_obj = NULL;
static atomic_int g_phase = 0;
static atomic_int g_page_advice = 0;
static atomic_int g_timed_waits = 0;
static atomic_long g_trim_visits = 0;
static atomic_long g_sweep_visits = 0;
static uintptr_t g_gate_page = 0;
static int g_rpc_reply_bytes = 24;
static int g_rpc_scratch_bytes = 0;

void on_trim_visit(int64_t cls) {
    (void)cls;
    atomic_fetch_add(&g_trim_visits, 1);
}

void on_sweep_visit(int64_t cls) {
    (void)cls;
    atomic_fetch_add(&g_sweep_visits, 1);
}

int32_t sdr_os_cond_timedwait_ms(void *cv, void *mu, int32_t ms) {
    atomic_fetch_add(&g_timed_waits, 1);
    return pal_real_timedwait(cv, mu, ms);
}

void sdr_os_vm_advise_release(void *addr, size_t len, int32_t aggressive) {
    if (len == 16384) {
        assert(((uintptr_t)addr & 16383u) == 0u);
        assert(((uintptr_t)addr & 4194303u) >= 32768u);
        atomic_fetch_add(&g_page_advice, 1);
        if (atomic_load(&g_phase) == 1 && (uintptr_t)addr == g_gate_page) {
            atomic_store(&g_phase, 2);
            while (atomic_load(&g_phase) == 2) usleep(100);
        }
    }
    pal_real_advise(addr, len, aggressive);
}

static void *actor_init_empty_direct_gate(void *unused) {
    (void)unused;
    for (int i = 0; i < kObjs; i++) {
        g_objs[i] = rc_alloc(2040, 1);
        assert(g_objs[i] != NULL);
    }
    void *p = rc_alloc(4088, 1);
    assert(p != NULL);
    g_gate_page = (uintptr_t)p & ~(uintptr_t)16383u;
    rc_free_raw(p);
    atomic_store(&g_phase, 1);
    return NULL;
}

static void *actor_init_sustained_gate(void *unused) {
    (void)unused;
    for (int i = 0; i < kObjs; i++) {
        g_objs[i] = rc_alloc(2040, 1);
        assert(g_objs[i] != NULL);
    }
    /* Allocate a single class-30 trigger object to be freed remotely (sustained-idle
       TsFullScan advises it after the first 250 ms idle wait). */
    void *p = rc_alloc(4088, 1);
    assert(p != NULL);
    g_trigger_obj = p;
    g_gate_page = (uintptr_t)p & ~(uintptr_t)16383u;
    atomic_store(&g_phase, 1);
    return NULL;
}

static void *actor_init_128m(void *unused) {
    (void)unused;
    for (int i = 0; i < kRes128; i++) {
        g_res128[i] = rc_alloc(4088, 1);
        assert(g_res128[i] != NULL);
        ((unsigned char *)g_res128[i])[0] = 1;
    }
    return NULL;
}

static void *actor_rpc_work(void *st, void *cls) {
    (void)st; (void)cls;
    if (g_rpc_scratch_bytes > 0) {
        void *tmp = rc_alloc(g_rpc_scratch_bytes, 1);
        assert(tmp != NULL);
        memset(tmp, 0x33, (size_t)g_rpc_scratch_bytes);
        rc_drop(tmp);
    }
    void *p = rc_alloc(g_rpc_reply_bytes, 1);
    assert(p != NULL);
    memset(p, 0x2a, (size_t)g_rpc_reply_bytes);
    return p;
}

static void *actor_rpc_cleanup(void *st, void *cls) {
    (void)st; (void)cls;
    for (int i = 0; i < kRes128; i++) {
        rc_free_raw(g_res128[i]);
        g_res128[i] = NULL;
    }
    return NULL;
}

static void run_rpc_call(void *actor, void *(*fn)(void *, void *)) {
    void *t = sdr_actor_call(actor, fn, NULL);
    void *p = sdr_task_await(t);
    if (fn == actor_rpc_work) {
        assert(p != NULL && *(unsigned char *)p == 0x2a);
    }
    rc_drop(t);
}

int main(void) {
    /* 1. Verify hot local alloc/free reuse under unrelated multi-segment residency invokes
          ZERO 16 KiB per-page OS advice calls (ProLocalEmpty contract). */
    void *res[3072];
    void *batch[64];
    for (int i = 0; i < 3072; i++) res[i] = rc_alloc(2040, 1);
    assert(rc_segment_count() >= 2);
    int adv_before_local = atomic_load(&g_page_advice);
    for (int r = 0; r < 200; r++) {
        for (int i = 0; i < 64; i++) batch[i] = rc_alloc(4088, 1);
        for (int i = 0; i < 64; i++) rc_free_raw(batch[i]);
    }
    assert(atomic_load(&g_page_advice) == adv_before_local);
    for (int i = 0; i < 3072; i++) rc_free_raw(res[i]);
    rc_thread_detach();

    /* 2. 128 MiB resident + 300 serial RPCs with:
          (a) 24 B reply, (b) 4088 B reply, and (c) 120 B local scratch + 24 B reply:
          Busy momentary empty queues MUST NEVER trigger full-heap scans (`full_trim_visits == 0`)
          AND MUST NEVER advise/return hot local direct pages (`page_advice_delta == 0`).
          After RPCs stop and sustained idle fires, empty direct & remote pages reclaim cleanly. */
    void *rpc_actor = sdr_actor_spawn(actor_init_128m, NULL);
    assert(rpc_actor != NULL);
    int reply_sizes[3] = { 24, 4088, 24 };
    int scratch_sizes[3] = { 0, 0, 120 };
    for (int s = 0; s < 3; s++) {
        g_rpc_reply_bytes = reply_sizes[s];
        g_rpc_scratch_bytes = scratch_sizes[s];
        for (int i = 0; i < 32; i++) run_rpc_call(rpc_actor, actor_rpc_work);
        atomic_store(&g_trim_visits, 0);
        atomic_store(&g_sweep_visits, 0);
        int adv_before_rpc = atomic_load(&g_page_advice);
        for (int i = 0; i < 300; i++) run_rpc_call(rpc_actor, actor_rpc_work);
        long tv = atomic_load(&g_trim_visits);
        long sv = atomic_load(&g_sweep_visits);
        int adv_delta = atomic_load(&g_page_advice) - adv_before_rpc;
        assert(tv == 0 && "busy actor RPC unexpectedly ran full-heap trim scan");
        assert(sv <= 300 * 32 && "busy actor RPC exceeded bounded sweep visit budget");
        assert(adv_delta == 0 && "busy actor RPC unexpectedly advised hot local direct page");
    }
    int adv_before_idle = atomic_load(&g_page_advice);
    int idle_reclaimed = 0;
    for (int i = 0; i < 100; i++) {
        if (atomic_load(&g_page_advice) > adv_before_idle) {
            idle_reclaimed = 1;
            break;
        }
        usleep(10000);
    }
    assert(idle_reclaimed && "sustained idle failed to reclaim empty direct & remote RPC pages");
    run_rpc_call(rpc_actor, actor_rpc_cleanup);
    sdr_actor_stop(rpc_actor);
    rc_drop(rpc_actor);
    rc_thread_detach();

    /* 3. Sustained-idle TsEmptyDirectOnly followed by mid-trim remote free:
          Sustained-idle releases the empty direct page after 250 ms, barrier frees 1024 class-26
          pages during that trim, and immediate retry MUST reclaim all 1024 pages with ZERO
          additional timed waits (`g_timed_waits == waits_at_gate`). */
    atomic_store(&g_phase, 0);
    atomic_store(&g_page_advice, 0);
    atomic_store(&g_timed_waits, 0);
    void *a1 = sdr_actor_spawn(actor_init_empty_direct_gate, NULL);
    assert(a1 != NULL);
    for (int i = 0; i < 50000 && atomic_load(&g_phase) != 2; i++) usleep(100);
    assert(atomic_load(&g_phase) == 2);
    int waits_at_gate1 = atomic_load(&g_timed_waits);
    for (int i = 0; i < kObjs; i++) rc_free_raw(g_objs[i]);
    atomic_store(&g_phase, 3);
    int ok1 = 0;
    for (int i = 0; i < 200; i++) {
        if (rc_segment_count() <= 1 && atomic_load(&g_page_advice) >= 1025) {
            ok1 = 1;
            break;
        }
        usleep(10000);
    }
    assert(ok1 && "actor failed to reclaim remote frees arriving during empty-direct trim");
    assert(atomic_load(&g_timed_waits) == waits_at_gate1);
    sdr_actor_stop(a1);
    rc_drop(a1);
    rc_thread_detach();

    /* 4. Sustained-idle full-scan mid-scan remote-free barrier:
          Trigger 1 remote free so sustained-idle TsFullScan fires vm_advise on gate_page,
          then release 1024 class-26 pages inside that sustained-idle scan. Pre-scan
          confirmation MUST re-run TsFullScan immediately with ZERO additional timed waits. */
    atomic_store(&g_phase, 0);
    atomic_store(&g_page_advice, 0);
    atomic_store(&g_timed_waits, 0);
    g_trigger_obj = NULL;
    void *a2 = sdr_actor_spawn(actor_init_sustained_gate, NULL);
    assert(a2 != NULL);
    for (int i = 0; i < 50000 && atomic_load(&g_phase) != 1; i++) usleep(100);
    assert(atomic_load(&g_phase) == 1 && g_trigger_obj != NULL);
    rc_free_raw(g_trigger_obj);
    for (int i = 0; i < 50000 && atomic_load(&g_phase) != 2; i++) usleep(100);
    assert(atomic_load(&g_phase) == 2);
    int waits_at_gate = atomic_load(&g_timed_waits);
    for (int i = 0; i < kObjs; i++) rc_free_raw(g_objs[i]);
    atomic_store(&g_phase, 3);
    int ok2 = 0;
    for (int i = 0; i < 200; i++) {
        if (rc_segment_count() <= 1 && atomic_load(&g_page_advice) >= 1025) {
            ok2 = 1;
            break;
        }
        usleep(10000);
    }
    assert(ok2 && "actor failed to reclaim remote frees arriving during sustained-idle full scan");
    assert(atomic_load(&g_timed_waits) == waits_at_gate);
    sdr_actor_stop(a2);
    rc_drop(a2);
    rc_thread_detach();
    printf("ACTOR_CONCURRENT_TRIM_OK\n");
    return 0;
}

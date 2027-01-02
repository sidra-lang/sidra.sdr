#include <assert.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdlib.h>

typedef struct RcTypeDesc {
    void (*drop_children)(void *payload, void *ctx);
    void (*visit_children)(void *payload, void (*cb)(void *child, void *ctx), void *ctx);
    int32_t flags;
    int32_t fixed_bytes;
} RcTypeDesc;

extern int32_t rc_register_desc(RcTypeDesc *desc);
extern RcTypeDesc *rc_get_desc(int32_t desc_id);
extern void *rc_alloc(int64_t payload_bytes, int64_t hdr_imm);
extern void rc_drop(void *payload);
extern void rc_mark_mt(void *payload);

static atomic_int g_host_drops = 0;
static atomic_int g_host_visits = 0;
static int32_t g_host_ids[5];

static void host_drop_fn(void *p, void *ctx) {
    (void)p; (void)ctx;
    atomic_fetch_add(&g_host_drops, 1);
}
static void host_visit_fn(void *p, void (*cb)(void *, void *), void *ctx) {
    (void)p; (void)cb; (void)ctx;
    atomic_fetch_add(&g_host_visits, 1);
}

static RcTypeDesc g_host_descs[5] = {
    { host_drop_fn, host_visit_fn, 0, 8 },
    { host_drop_fn, host_visit_fn, 0, 8 },
    { host_drop_fn, host_visit_fn, 0, 8 },
    { host_drop_fn, host_visit_fn, 0, 8 },
    { host_drop_fn, host_visit_fn, 0, 8 },
};

static void verify_host_cleanup(void) {
    /* Verify single-CGU program objects NEVER invoked any host dynamic callback */
    assert(atomic_load(&g_host_drops) == 2);
    assert(atomic_load(&g_host_visits) == 1);
    /* Verify static ID 16 and host dynamic IDs remain distinct */
    assert(rc_get_desc(16) != NULL && rc_get_desc(16) != &g_host_descs[0]);
    for (int i = 0; i < 5; i++) {
        assert(rc_get_desc(g_host_ids[i]) == &g_host_descs[i]);
    }
}

__attribute__((constructor)) static void host_register_after_static_ctor(void) {
#if !defined(_WIN32)
    assert(rc_get_desc(16) != NULL);
#endif
    for (int i = 0; i < 5; i++) {
        g_host_ids[i] = rc_register_desc(&g_host_descs[i]);
        assert(g_host_ids[i] >= 524288);
    }
    uint64_t hdr = (uint64_t)1u | (((uint64_t)(g_host_ids[0] & 0xFFFFF)) << 44);
    void *sm = rc_alloc(8, (int64_t)hdr);
    void *lg = rc_alloc(5000, (int64_t)hdr);
    rc_mark_mt(sm);
    rc_drop(sm);
    rc_drop(lg);
    atexit(verify_host_cleanup);
}

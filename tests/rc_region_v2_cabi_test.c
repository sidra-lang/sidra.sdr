/* Comprehensive C-ABI unit & concurrency stress suite for static No-Evacuation
 * `RcRegionV2` (64B stack frame, 16 KiB bump slab, multi-slab chaining, O(1) cursor
 * reset, fixpoint dtor/foreign drain, re-entrant reset/release teardown guard,
 * large >4088B allocations, bounded TLS slab cache, and OS thread detach cleanup).
 */
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int64_t cur;
    int64_t end;
    void   *head;
    void   *tail;
    int32_t slab_cnt;
    int32_t flags;
    void   *large;
    void   *foreign;
    void   *dtors;
} sdr_region_v2_t;

extern int64_t sdr_region_v2_sizeof(void);
extern void    sdr_region_v2_init(sdr_region_v2_t *reg);
extern void   *sdr_region_v2_grow(sdr_region_v2_t *reg, int64_t total_bytes, int64_t hdr_imm);
extern void   *sdr_region_v2_alloc(sdr_region_v2_t *reg, int64_t payload_bytes, int32_t desc_id, int32_t has_dtor);
extern void   *sdr_region_v2_alloc_hdr(sdr_region_v2_t *reg, int64_t payload_bytes, int64_t hdr_imm);
extern void   *sdr_region_v2_alloc_zeroed(sdr_region_v2_t *reg, int64_t payload_bytes, int64_t hdr_imm);
extern void   *sdr_region_v2_alloc_large(sdr_region_v2_t *reg, int64_t payload_bytes, int64_t hdr_imm);
extern void    sdr_region_v2_track_foreign(sdr_region_v2_t *reg, void *obj);
extern void    sdr_region_v2_track_dtor(sdr_region_v2_t *reg, void (*dtor_fn)(void *), void *arg);
extern void    sdr_region_v2_reset(sdr_region_v2_t *reg);
extern void    sdr_region_v2_reset_slow(sdr_region_v2_t *reg);
extern void    sdr_region_v2_release(sdr_region_v2_t *reg);
extern void    sdr_region_trim(void);

extern void   *rc_alloc(int64_t payload_bytes, int64_t hdr_imm);
extern void   *rc_foreign_ptr_new(void *raw, void (*dtor_fn)(void *), int64_t ext_bytes);
extern void    rc_dup(void *p);
extern void    rc_drop(void *p);
extern void    rc_free_raw(void *p);
extern void    rc_destroy_obj(void *p);
extern void    rc_mark_mt(void *p);
extern int32_t rc_load_count(void *p);
extern void    rc_set_drop_step_budget(int64_t steps);
extern int64_t rc_drop_step_budget(void);
extern int64_t rc_drain_drops(int64_t max_steps);
extern int64_t rc_pending_drop_count(void);
extern void    rc_trim(void);
extern int64_t rc_live_bytes(void);
extern int64_t rc_live_large_bytes(void);
extern int64_t __sdr_rc_region_pool_count;

extern void   *sdr_os_thread_spawn(void *(*fn)(void *), void *arg, int32_t detached);
extern void    sdr_os_thread_join(void *t);

static uint64_t read_hdr(void *payload) {
    uint64_t h = 0;
    memcpy(&h, (const uint8_t *)payload - 8, sizeof(h));
    return h;
}

static int32_t  hdr_rc(uint64_t h)       { return (int32_t)(h & 0xFFFFFFFFull); }
static uint32_t hdr_cls(uint64_t h)      { return (uint32_t)((h >> 32) & 63ull); }
static uint32_t hdr_mid4(uint64_t h)     { return (uint32_t)((h >> 38) & 15ull); }
static uint32_t hdr_has_dtor(uint64_t h) { return (uint32_t)((h >> 42) & 1ull); }
static uint32_t hdr_desc(uint64_t h)     { return (uint32_t)((h >> 44) & 0xFFFFFull); }

static int64_t pack_region_hdr(int32_t has_dtor, int32_t desc_id) {
    uint64_t h = (33ull << 32)
        | (has_dtor ? (1ull << 42) : 0ull)
        | (((uint64_t)(desc_id & 0xFFFFF)) << 44);
    return (int64_t)h;
}

/* Single-threaded LIFO & re-entrancy callback verification state */
static int g_dtor_order[160];
static int g_dtor_count = 0;
static void record_dtor(void *arg) {
    uint64_t *p = (uint64_t *)arg;
    assert(p != NULL);
    assert(g_dtor_count < 160);
    g_dtor_order[g_dtor_count++] = (int)(*p);
}

static int g_seq[16];
static int g_seq_len = 0;
static void cb_late_dtor(void *arg) {
    (void)arg;
    assert(g_seq_len < 16);
    g_seq[g_seq_len++] = 3;
}
static void cb_enqueue_late_dtor(void *arg) {
    sdr_region_v2_t *r = (sdr_region_v2_t *)arg;
    assert(g_seq_len < 16);
    g_seq[g_seq_len++] = 2;
    sdr_region_v2_track_dtor(r, cb_late_dtor, r);
}
static void cb_earlier_dtor(void *arg) {
    (void)arg;
    assert(g_seq_len < 16);
    g_seq[g_seq_len++] = 1;
}

static int g_reent_seen_intact = 0;
static int64_t g_reent_expected_cur = 0;
static void cb_reent_reset(void *arg) {
    sdr_region_v2_reset((sdr_region_v2_t *)arg);
}
static void cb_reent_release(void *arg) {
    sdr_region_v2_release((sdr_region_v2_t *)arg);
}
static void cb_check_intact_during_drain(void *arg) {
    sdr_region_v2_t *r = (sdr_region_v2_t *)arg;
    assert(r->cur == g_reent_expected_cur);
    assert(r->large != NULL);
    assert(r->slab_cnt >= 1);
    g_reent_seen_intact++;
}

/* Nested Perceus callback (`reentry.c`) regression state */
static int g_nest_mode = 0;
static int g_nest_finished = 0;
static int g_nest_ran = 0;
static int g_nest_late = 0;
static int g_nest_intact = 0;
static int g_nest_inside = 0;
static int g_nest_flags = 0;
static void cb_nest_after(void *arg) { (void)arg; g_nest_late++; }
static void cb_nest_last_owner(void *arg) {
    sdr_region_v2_t *r = (sdr_region_v2_t *)arg;
    g_nest_ran++;
    g_nest_inside = !g_nest_finished;
    g_nest_flags = r->flags;
    g_nest_intact = (r->large != NULL && r->cur != 0) ? 1 : 0;
    sdr_region_v2_track_dtor(r, cb_nest_after, r);
}
static void cb_nest_stop(void *arg) {
    if (g_nest_mode) sdr_region_v2_release((sdr_region_v2_t *)arg);
    else sdr_region_v2_reset((sdr_region_v2_t *)arg);
    g_nest_finished = 1;
}

static void *mt_worker_fn(void *arg) {
    int tid = (int)(intptr_t)arg;
    for (int round = 0; round < 80; round++) {
        sdr_region_v2_t reg;
        sdr_region_v2_init(&reg);

        /* Multi-slab overflow + large allocation + foreign drop -> slow reset */
        for (int k = 0; k < 24; k++) {
            uint64_t *blk = (uint64_t *)sdr_region_v2_alloc(&reg, 2048, 0, 0);
            blk[0] = (uint64_t)(tid * 1000 + round * 32 + k);
            blk[255] = blk[0] ^ 0xA5A5A5A5ull;
        }
        assert(reg.slab_cnt > 1);
        void *big = sdr_region_v2_alloc(&reg, 8192, 0, 0);
        memset(big, (tid + round) & 0xFF, 8192);
        void *fobj = rc_alloc(32, 1);
        sdr_region_v2_track_foreign(&reg, fobj);

        sdr_region_v2_reset(&reg);
        assert(reg.slab_cnt == 1);
        assert(reg.flags == 0);
        assert(reg.large == NULL && reg.foreign == NULL && reg.dtors == NULL);
        int64_t pinned_base = reg.cur;
        assert(pinned_base == reg.end - 16384);

        /* 100 O(1) fast resets hitting the exact same L1-hot slab */
        for (int iter = 0; iter < 100; iter++) {
            uint64_t *a = (uint64_t *)sdr_region_v2_alloc(&reg, 64, 0, 0);
            uint64_t *b = (uint64_t *)sdr_region_v2_alloc(&reg, 128, 0, 0);
            a[0] = (uint64_t)iter;
            b[0] = (uint64_t)(iter + 7);
            assert(a[0] + 7 == b[0]);
            sdr_region_v2_reset(&reg);
            assert(reg.slab_cnt == 1);
            assert(reg.cur == pinned_base);
        }

        /* Independent nested stack region (no evacuation needed) */
        sdr_region_v2_t inner;
        sdr_region_v2_init(&inner);
        uint64_t *in_leaf = (uint64_t *)sdr_region_v2_alloc(&inner, 64, 0, 0);
        in_leaf[0] = (uint64_t)(tid * 100 + round);
        assert(in_leaf[0] == (uint64_t)(tid * 100 + round));
        sdr_region_v2_release(&inner);

        sdr_region_v2_release(&reg);
        assert(reg.cur == 0 && reg.end == 0 && reg.slab_cnt == 0 && reg.flags == 0);
    }
    /* Exit thread without calling sdr_region_trim():
     * OS TLS detach hook returns all cached TLS slabs cleanly with zero leaks. */
    return NULL;
}

/* R3 regression state: outer sibling ForeignPtr callbacks isolating local region teardown
 * from pre-existing outer Perceus deferred-drop queues and single-step budgets. */
typedef struct {
    int64_t count;
    void   *children[];
} rc_ptr_array_t;

static int g_sib_calls = 0;
static int g_sib_owned = 0;
static int g_sib_late = 0;
static int g_sib_depth = 0;
static int g_sib_peak = 0;
static int g_sib_mode = 0;

static void cb_sib_late_dtor(void *arg) {
    sdr_region_v2_t *r = (sdr_region_v2_t *)arg;
    assert(r->flags == 3);
    g_sib_late++;
}

static void cb_sib_inner(void *arg) {
    sdr_region_v2_t *r = (sdr_region_v2_t *)arg;
    assert(r->flags == 3);
    g_sib_owned++;
    sdr_region_v2_track_dtor(r, cb_sib_late_dtor, r);
}

static void cb_sib_nested_inner(void *arg) {
    sdr_region_v2_t *r = (sdr_region_v2_t *)arg;
    assert(r->flags == 3);
    g_sib_owned++;
    /* Nested second region release inside a region foreign callback while outer siblings wait */
    sdr_region_v2_t sub;
    sdr_region_v2_init(&sub);
    (void)sdr_region_v2_alloc(&sub, 24, 0, 0);
    sdr_region_v2_track_dtor(&sub, cb_sib_late_dtor, &sub);
    sdr_region_v2_release(&sub);
    assert(sub.dtors == NULL && sub.foreign == NULL && sub.flags == 0);
}

static void cb_sib_outer(void *arg) {
    g_sib_calls++;
    g_sib_depth++;
    if (g_sib_depth > g_sib_peak) g_sib_peak = g_sib_depth;
    if (g_sib_mode >= 1) {
        sdr_region_v2_release((sdr_region_v2_t *)arg);
    }
    g_sib_depth--;
}

/* Deterministic thread-detach slab-return worker:
 * acquires 9 slabs (8 retained in TLS cache on release + 1 spilled to global pool),
 * then exits so `rcDetachThreadState` returns all 8 TLS slabs to the global pool (total 9). */
static void *detach_cache_worker(void *arg) {
    (void)arg;
    sdr_region_v2_t r;
    sdr_region_v2_init(&r);
    for (int i = 0; i < 9; i++) {
        void *p = sdr_region_v2_grow(&r, 16384, pack_region_hdr(0, 0));
        assert(p != NULL);
    }
    assert(r.slab_cnt == 9);
    sdr_region_v2_release(&r);
    assert(r.slab_cnt == 0);
    return NULL;
}

static int g_leaf_outer_calls = 0;
static int g_leaf_local_calls = 0;
static int g_leaf_use_reset = 0;

static void cb_leaf_local_fp(void *arg) {
    (void)arg;
    g_leaf_local_calls++;
}

static void cb_leaf_outer(void *arg) {
    g_leaf_outer_calls++;
    if (g_leaf_use_reset) {
        sdr_region_v2_reset((sdr_region_v2_t *)arg);
    } else {
        sdr_region_v2_release((sdr_region_v2_t *)arg);
    }
}

int main(void) {
    /* 1. Exact 64-byte C-ABI layout check */
    assert(sdr_region_v2_sizeof() == 64);
    assert(sizeof(sdr_region_v2_t) == 64);
    assert(offsetof(sdr_region_v2_t, cur) == 0);
    assert(offsetof(sdr_region_v2_t, end) == 8);
    assert(offsetof(sdr_region_v2_t, head) == 16);
    assert(offsetof(sdr_region_v2_t, tail) == 24);
    assert(offsetof(sdr_region_v2_t, slab_cnt) == 32);
    assert(offsetof(sdr_region_v2_t, flags) == 36);
    assert(offsetof(sdr_region_v2_t, large) == 40);
    assert(offsetof(sdr_region_v2_t, foreign) == 48);
    assert(offsetof(sdr_region_v2_t, dtors) == 56);

    /* 2. Empty region init -> reset -> release */
    sdr_region_v2_t empty;
    sdr_region_v2_init(&empty);
    assert(empty.cur == 0 && empty.end == 0 && empty.slab_cnt == 0 && empty.flags == 0);
    sdr_region_v2_reset(&empty);
    assert(empty.cur == 0 && empty.end == 0 && empty.slab_cnt == 0 && empty.flags == 0);
    sdr_region_v2_release(&empty);
    assert(empty.cur == 0 && empty.end == 0 && empty.slab_cnt == 0 && empty.flags == 0);

    /* 3. Small bump allocations, 8B RcHeader invariants (bits [41:38] == 0) & Perceus NO-OPs */
    sdr_region_v2_t r1;
    sdr_region_v2_init(&r1);
    void *p1 = sdr_region_v2_alloc(&r1, 1, 17, 0);
    void *p2 = sdr_region_v2_alloc(&r1, 24, 42, 1);
    void *p3 = sdr_region_v2_alloc(&r1, 4088, 1048575, 0);
    assert(((uintptr_t)p1 & 7u) == 0u);
    assert(((uintptr_t)p2 & 7u) == 0u);
    assert(((uintptr_t)p3 & 7u) == 0u);
    assert(r1.slab_cnt == 1);

    uint64_t h1 = read_hdr(p1);
    uint64_t h2 = read_hdr(p2);
    uint64_t h3 = read_hdr(p3);
    assert(hdr_rc(h1) == 0 && hdr_cls(h1) == 33 && hdr_mid4(h1) == 0 && hdr_has_dtor(h1) == 0 && hdr_desc(h1) == 17);
    assert(hdr_rc(h2) == 0 && hdr_cls(h2) == 33 && hdr_mid4(h2) == 0 && hdr_has_dtor(h2) == 1 && hdr_desc(h2) == 42);
    assert(hdr_rc(h3) == 0 && hdr_cls(h3) == 33 && hdr_mid4(h3) == 0 && hdr_has_dtor(h3) == 0 && hdr_desc(h3) == 1048575);

    rc_dup(p1);
    rc_drop(p1);
    rc_mark_mt(p1);
    rc_free_raw(p1);
    rc_destroy_obj(p1);
    assert(read_hdr(p1) == h1);

    /* 4. Zero-init across O(1) cursor rewind */
    memset(p1, 0xCC, 8);
    sdr_region_v2_reset(&r1);
    int64_t base1 = r1.cur;
    assert(r1.slab_cnt == 1 && base1 == r1.end - 16384);
    uint8_t *z1 = (uint8_t *)sdr_region_v2_alloc_zeroed(&r1, 64, pack_region_hdr(0, 0));
    for (int i = 0; i < 64; i++) assert(z1[i] == 0);
    assert(z1 == p1);

    /* 5. 10,000 O(1) loop resets stay strictly on 1 pinned slab with constant base */
    for (int iter = 0; iter < 10000; iter++) {
        sdr_region_v2_reset(&r1);
        assert(r1.slab_cnt == 1 && r1.cur == base1);
        for (int j = 0; j < 16; j++) {
            uint64_t *node = (uint64_t *)sdr_region_v2_alloc(&r1, 256, 0, 0);
            node[0] = (uint64_t)(iter + j);
            node[31] = (uint64_t)(iter * 7 + j);
        }
        assert(r1.slab_cnt == 1);
    }

    /* 6. Multi-slab overflow (>200 KiB across 13+ slabs) + slow reset pins 1 slab */
    for (int i = 0; i < 100; i++) {
        uint64_t *blk = (uint64_t *)sdr_region_v2_alloc(&r1, 2048, 0, 0);
        blk[0] = (uint64_t)i;
        blk[255] = (uint64_t)(i * 11);
    }
    assert(r1.slab_cnt >= 13);
    sdr_region_v2_reset(&r1);
    assert(r1.slab_cnt == 1 && r1.cur == r1.end - 16384 && r1.flags == 0);

    /* 7. Large region allocations (>4088 B): cls == 33, rc == 0, freed cleanly on reset */
    uint8_t *big1 = (uint8_t *)sdr_region_v2_alloc(&r1, 12000, 5, 0);
    uint8_t *big2 = (uint8_t *)sdr_region_v2_alloc_zeroed(&r1, 65536, pack_region_hdr(0, 0));
    assert(hdr_rc(read_hdr(big1)) == 0 && hdr_cls(read_hdr(big1)) == 33 && hdr_mid4(read_hdr(big1)) == 0 && hdr_desc(read_hdr(big1)) == 5);
    assert(hdr_rc(read_hdr(big2)) == 0 && hdr_cls(read_hdr(big2)) == 33 && hdr_mid4(read_hdr(big2)) == 0);
    for (int i = 0; i < 65536; i += 257) assert(big2[i] == 0);
    memset(big1, 0x3C, 12000);
    assert(rc_live_large_bytes() > 0);
    sdr_region_v2_reset(&r1);
    assert(r1.large == NULL && rc_live_large_bytes() == 0);

    /* 8. LIFO destructor tracking (>64 entries across multiple chunks; slab live during dtor) */
    g_dtor_count = 0;
    for (int i = 0; i < 140; i++) {
        uint64_t *slot = (uint64_t *)sdr_region_v2_alloc(&r1, 8, 0, 1);
        *slot = (uint64_t)i;
        sdr_region_v2_track_dtor(&r1, record_dtor, slot);
    }
    sdr_region_v2_reset(&r1);
    assert(g_dtor_count == 140);
    for (int i = 0; i < 140; i++) {
        assert(g_dtor_order[i] == 139 - i);
    }

    /* 9. Foreign RC tracking (>150 heap objects + region & NULL objects ignored) */
    void *reg_ignored = sdr_region_v2_alloc(&r1, 16, 0, 0);
    sdr_region_v2_track_foreign(&r1, reg_ignored);
    sdr_region_v2_track_foreign(&r1, NULL);
    assert(r1.foreign == NULL);
    for (int i = 0; i < 150; i++) {
        void *f = rc_alloc(48, 1);
        sdr_region_v2_track_foreign(&r1, f);
    }
    assert(rc_live_bytes() > 0);
    sdr_region_v2_release(&r1);
    rc_trim();
    assert(rc_live_bytes() == 0);

    /* 10. Fixpoint drain: dtor registering a new dtor, and foreign callback registering a
     * new dtor during BOTH `reset` and `release` (must return with dtors == NULL && foreign == NULL) */
    g_seq_len = 0;
    sdr_region_v2_init(&r1);
    sdr_region_v2_track_dtor(&r1, cb_earlier_dtor, &r1);
    sdr_region_v2_track_dtor(&r1, cb_enqueue_late_dtor, &r1);
    sdr_region_v2_reset(&r1);
    assert(g_seq_len == 3 && g_seq[0] == 2 && g_seq[1] == 1 && g_seq[2] == 3);
    assert(r1.dtors == NULL && r1.foreign == NULL && r1.flags == 0);

    for (int mode = 0; mode < 2; mode++) {
        g_seq_len = 0;
        sdr_region_v2_init(&r1);
        void *fp = rc_foreign_ptr_new(&r1, cb_enqueue_late_dtor, 0);
        sdr_region_v2_track_foreign(&r1, fp);
        if (mode == 0) {
            sdr_region_v2_reset(&r1);
        } else {
            sdr_region_v2_release(&r1);
        }
        assert(g_seq_len == 2 && g_seq[0] == 2 && g_seq[1] == 3);
        assert(r1.dtors == NULL && r1.foreign == NULL && r1.flags == 0);
        sdr_region_v2_release(&r1);
        assert(g_seq_len == 2);
    }

    /* 11. Re-entrancy guard:
     *   (a) dtor calling `sdr_region_v2_reset` during `release` must NOT rewind cursor or drain
     *       large allocations while remaining dtors are still running;
     *   (b) dtor calling `sdr_region_v2_release` during `reset` must preserve slab/large until
     *       remaining dtors finish, then upgrade teardown to full release (`slab_cnt == 0`). */
    g_reent_seen_intact = 0;
    sdr_region_v2_init(&r1);
    (void)sdr_region_v2_alloc(&r1, 64, 0, 0);
    (void)sdr_region_v2_alloc(&r1, 8192, 0, 0);
    g_reent_expected_cur = r1.cur;
    sdr_region_v2_track_dtor(&r1, cb_check_intact_during_drain, &r1);
    sdr_region_v2_track_dtor(&r1, cb_reent_reset, &r1);
    sdr_region_v2_release(&r1);
    assert(g_reent_seen_intact == 1);
    assert(r1.cur == 0 && r1.end == 0 && r1.slab_cnt == 0 && r1.large == NULL && r1.flags == 0);
    assert(rc_live_large_bytes() == 0);

    g_reent_seen_intact = 0;
    sdr_region_v2_init(&r1);
    (void)sdr_region_v2_alloc(&r1, 64, 0, 0);
    (void)sdr_region_v2_alloc(&r1, 8192, 0, 0);
    g_reent_expected_cur = r1.cur;
    sdr_region_v2_track_dtor(&r1, cb_check_intact_during_drain, &r1);
    sdr_region_v2_track_dtor(&r1, cb_reent_release, &r1);
    sdr_region_v2_reset(&r1);
    assert(g_reent_seen_intact == 1);
    /* Upgraded from reset to full release cleanly after callbacks finished */
    assert(r1.cur == 0 && r1.end == 0 && r1.slab_cnt == 0 && r1.large == NULL && r1.flags == 0);
    assert(rc_live_large_bytes() == 0);

    /* 12. Nested Perceus callback (`reentry.c` regression): calling `reset` / `release`
     * from inside an outer ForeignPtr destructor (`drop_draining != 0`) MUST flush the
     * region's foreign drops & late dtors synchronously BEFORE returning or freeing large/slabs! */
    for (int nested = 0; nested < 2; nested++) {
        for (g_nest_mode = 0; g_nest_mode < 2; g_nest_mode++) {
            sdr_region_v2_t rn;
            g_nest_finished = g_nest_ran = g_nest_late = g_nest_intact = g_nest_inside = g_nest_flags = 0;
            sdr_region_v2_init(&rn);
            (void)sdr_region_v2_alloc(&rn, 24, 0, 0);
            (void)sdr_region_v2_alloc(&rn, 4089, 0, 0);
            sdr_region_v2_track_foreign(&rn, rc_foreign_ptr_new(&rn, cb_nest_last_owner, 0));
            if (nested) {
                rc_drop(rc_foreign_ptr_new(&rn, cb_nest_stop, 0));
            } else {
                cb_nest_stop(&rn);
            }
            assert(g_nest_ran == 1);
            assert(g_nest_inside == 1);
            assert(g_nest_flags == (g_nest_mode ? 3 : 1));
            assert(g_nest_intact == 1);
            assert(g_nest_late == 1);
            assert(rn.dtors == NULL && rn.foreign == NULL && rn.large == NULL && rn.flags == 0);
            assert(rc_pending_drop_count() == 0);
            sdr_region_v2_release(&rn);
            assert(g_nest_late == 1);
        }
    }

    /* 13. Bounded Perceus step-budget (`budget.c` regression) + shared reference exactness:
     *   (a) PtrCell (desc 2) -> ForeignPtr under `budget == 1` must flush synchronously inside
     *       `release` so both the ForeignPtr callback and its newly registered dtor finish
     *       before `release` returns (`pending_drop_count == 0`, `dtors == NULL`).
     *   (b) A shared outer heap object (`rc == 2`) tracked in `region.foreign` is decremented
     *       exactly once (`rc == 1`, not finalized prematurely). */
    int64_t saved_budget = rc_drop_step_budget();
    for (int64_t b = 2; b >= 1; --b) {
        rc_set_drop_step_budget(b);
        sdr_region_v2_t rb;
        sdr_region_v2_init(&rb);
        g_seq_len = 0;
        void **box = (void **)rc_alloc(8, 1LL | (2LL << 44));
        *box = rc_foreign_ptr_new(&rb, cb_enqueue_late_dtor, 0);
        sdr_region_v2_track_foreign(&rb, box);
        /* Also track a shared RC=2 object to confirm exact single decrement */
        void *shared = rc_alloc(24, 1);
        rc_dup(shared);
        assert(rc_load_count(shared) == 2);
        sdr_region_v2_track_foreign(&rb, shared);

        sdr_region_v2_release(&rb);
        assert(g_seq_len == 2 && g_seq[0] == 2 && g_seq[1] == 3);
        assert(rc_pending_drop_count() == 0);
        assert(rb.dtors == NULL && rb.foreign == NULL && rb.flags == 0);
        assert(rc_load_count(shared) == 1);
        rc_drop(shared);
    }
    rc_set_drop_step_budget(saved_budget);
    rc_trim();
    assert(rc_live_bytes() == 0);

    /* 14. Scoped Perceus deferred-drop isolation (`siblings.c` & `scope.c` regressions):
     * With `budget == 1` and N in {2, 8, 32} sibling ForeignPtrs queued on the outer thread
     * deferred-drop queue, `rc_drain_drops(1)` MUST run strictly 1 outer callback (peak depth 1)
     * and leave `N - 1` outer items untouched — whether each callback releases an empty region,
     * a bump-allocated region, a region tracking its own ForeignPtr + late dtor, or a 2-level
     * nested region teardown. */
    rc_set_drop_step_budget(1);
    int sib_counts[3] = { 2, 8, 32 };
    for (int ci = 0; ci < 3; ci++) {
        int n = sib_counts[ci];
        for (g_sib_mode = 0; g_sib_mode <= 4; g_sib_mode++) {
            sdr_region_v2_t frames[32];
            rc_ptr_array_t *arr = (rc_ptr_array_t *)rc_alloc(
                (int64_t)(sizeof(rc_ptr_array_t) + (size_t)n * sizeof(void *)),
                1LL | (1LL << 44)
            );
            arr->count = n;
            for (int i = 0; i < n; i++) {
                sdr_region_v2_init(&frames[i]);
                if (g_sib_mode >= 2) {
                    (void)sdr_region_v2_alloc(&frames[i], 24, 0, 0);
                }
                if (g_sib_mode == 3) {
                    sdr_region_v2_track_foreign(&frames[i], rc_foreign_ptr_new(&frames[i], cb_sib_inner, 0));
                } else if (g_sib_mode == 4) {
                    sdr_region_v2_track_foreign(&frames[i], rc_foreign_ptr_new(&frames[i], cb_sib_nested_inner, 0));
                }
                arr->children[i] = rc_foreign_ptr_new(&frames[i], cb_sib_outer, 0);
            }
            g_sib_calls = g_sib_owned = g_sib_late = g_sib_depth = g_sib_peak = 0;
            rc_drop(arr);
            assert(rc_pending_drop_count() == n && g_sib_calls == 0 && g_sib_owned == 0 && g_sib_late == 0);

            int64_t reported = rc_drain_drops(1);
            assert(reported == 1);
            assert(g_sib_calls == 1);
            assert(g_sib_peak == 1);
            assert(g_sib_depth == 0);
            assert(rc_pending_drop_count() == n - 1);
            if (g_sib_mode >= 3) {
                assert(g_sib_owned == 1 && g_sib_late == 1);
            }

            (void)rc_drain_drops(0);
            assert(g_sib_calls == n && g_sib_peak == 1 && g_sib_depth == 0);
            assert(rc_pending_drop_count() == 0);
            if (g_sib_mode >= 3) {
                assert(g_sib_owned == n && g_sib_late == n);
            }
            rc_trim();
            assert(rc_live_bytes() == 0);
        }
    }
    /* 14b. Outer step-budget isolation across direct heap-leaf frees (`public.c` & `leaf.c`
     * regressions): under `rc_drain_drops(2)`, freeing exclusive 8B or 8192B `RC_DESC_NOSCAN`
     * heap leaves (or `ForeignPtr`s) tracked on a region during `reset` or `release` MUST NOT
     * charge the enclosing `rc_drain_drops` budget or `drop_nodes_done` — both when `n == 1`
     * (outer queue already empty at callback entry) and when `n == 2` (1 sibling waiting). */
    rc_set_drop_step_budget(1);
    for (g_leaf_use_reset = 0; g_leaf_use_reset <= 1; g_leaf_use_reset++) {
        for (int n = 1; n <= 2; n++) {
            /* mode 0: empty, 1: ForeignPtr, 2: 8B small leaf, 3: 8192B large leaf */
            for (int mode = 0; mode <= 3; mode++) {
                sdr_region_v2_t lframes[2];
                rc_ptr_array_t *arr = (rc_ptr_array_t *)rc_alloc(
                    (int64_t)(sizeof(rc_ptr_array_t) + (size_t)n * sizeof(void *)),
                    1LL | (1LL << 44)
                );
                arr->count = n;
                for (int i = 0; i < n; i++) {
                    sdr_region_v2_init(&lframes[i]);
                    if (mode == 1) {
                        sdr_region_v2_track_foreign(&lframes[i], rc_foreign_ptr_new(&lframes[i], cb_leaf_local_fp, 0));
                    } else if (mode == 2) {
                        sdr_region_v2_track_foreign(&lframes[i], rc_alloc(8, 1));
                    } else if (mode == 3) {
                        sdr_region_v2_track_foreign(&lframes[i], rc_alloc(8192, 1));
                    }
                    arr->children[i] = rc_foreign_ptr_new(&lframes[i], cb_leaf_outer, 0);
                }
                g_leaf_outer_calls = 0;
                g_leaf_local_calls = 0;
                rc_drop(arr);
                assert(g_leaf_outer_calls == 0 && rc_pending_drop_count() == n);

                int64_t reported = rc_drain_drops(2);
                assert(reported == n);
                assert(g_leaf_outer_calls == n);
                assert(rc_pending_drop_count() == 0);
                if (mode == 1) {
                    assert(g_leaf_local_calls == n);
                }
                for (int i = 0; i < n; i++) {
                    sdr_region_v2_release(&lframes[i]);
                }
                rc_trim();
                assert(rc_live_bytes() == 0);
            }
        }
    }
    rc_set_drop_step_budget(saved_budget);

    /* 15. Deterministic thread-detach TLS slab return assertion + 4-thread concurrent stress */
    rc_trim();
    assert(__sdr_rc_region_pool_count == 0);
    void *det_worker = sdr_os_thread_spawn(detach_cache_worker, NULL, 0);
    assert(det_worker != NULL);
    sdr_os_thread_join(det_worker);
    assert(__sdr_rc_region_pool_count == 9);
    rc_trim();
    assert(__sdr_rc_region_pool_count == 0);

    enum { N_WORKERS = 4 };
    void *threads[N_WORKERS];
    for (int i = 0; i < N_WORKERS; i++) {
        threads[i] = sdr_os_thread_spawn(mt_worker_fn, (void *)(intptr_t)(i + 1), 0);
        assert(threads[i] != NULL);
    }
    for (int i = 0; i < N_WORKERS; i++) {
        sdr_os_thread_join(threads[i]);
    }
    rc_trim();
    assert(__sdr_rc_region_pool_count == 0);
    assert(rc_live_bytes() == 0);

    puts("RC_REGION_V2_CABI_OK");
    return 0;
}

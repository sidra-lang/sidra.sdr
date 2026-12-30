/* Comprehensive C-ABI unit & concurrency stress suite for `RcRegionV2`
 * (16 KiB bump slab, multi-slab chaining, O(1) cursor reset, slow reset,
 * large/foreign/dtor tracking, nested evacuation, outer-slot write promotion,
 * TLS slab cache, and OS thread detach zero-leak verification).
 */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int64_t cur;
    int64_t end;
    void   *head;
    void   *tail;
    int32_t depth;
    int32_t slab_cnt;
    void   *large;
    void   *foreign;
    void   *dtors;
} sdr_region_v2_t;

extern int64_t sdr_region_v2_sizeof(void);
extern void    sdr_region_v2_init(sdr_region_v2_t *reg, int32_t depth);
extern int32_t sdr_region_v2_enter(sdr_region_v2_t *parent_opt, sdr_region_v2_t *child);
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
extern int32_t sdr_region_v2_evac_action(void *payload, int32_t exit_depth, int32_t target_is_outer);
extern void   *sdr_region_v2_evac_leaf(void *payload, int64_t payload_bytes, int32_t exit_depth, sdr_region_v2_t *target_reg);
extern void   *sdr_region_v2_evac_ptr_array(
    void *payload,
    int32_t exit_depth,
    sdr_region_v2_t *target_reg,
    void *(*elem_evac)(void *, int32_t, sdr_region_v2_t *)
);
extern void    sdr_region_v2_write_slot(
    void **slot,
    void *new_val,
    int32_t cur_depth,
    void *(*evac_fn)(void *, int32_t)
);
extern void    sdr_region_trim(void);

extern void   *rc_alloc(int64_t payload_bytes, int64_t hdr_imm);
extern void    rc_dup(void *p);
extern void    rc_drop(void *p);
extern void    rc_free_raw(void *p);
extern void    rc_destroy_obj(void *p);
extern void    rc_mark_mt(void *p);
extern int32_t rc_load_count(void *p);
extern void    rc_trim(void);
extern int64_t rc_live_bytes(void);
extern int64_t rc_live_large_bytes(void);

extern void   *sdr_os_thread_spawn(void *(*fn)(void *), void *arg, int32_t detached);
extern void    sdr_os_thread_join(void *t);

static uint64_t read_hdr(void *payload) {
    uint64_t h = 0;
    memcpy(&h, (const uint8_t *)payload - 8, sizeof(h));
    return h;
}

static int32_t hdr_rc(uint64_t h) { return (int32_t)(h & 0xFFFFFFFFull); }
static uint32_t hdr_cls(uint64_t h) { return (uint32_t)((h >> 32) & 63ull); }
static uint32_t hdr_depth(uint64_t h) { return (uint32_t)((h >> 38) & 15ull); }
static uint32_t hdr_has_dtor(uint64_t h) { return (uint32_t)((h >> 42) & 1ull); }
static uint32_t hdr_desc(uint64_t h) { return (uint32_t)((h >> 44) & 0xFFFFFull); }

static int64_t pack_region_hdr(int32_t depth, int32_t has_dtor, int32_t desc_id) {
    uint64_t h = (33ull << 32)
        | (((uint64_t)(depth & 15)) << 38)
        | (has_dtor ? (1ull << 42) : 0ull)
        | (((uint64_t)(desc_id & 0xFFFFF)) << 44);
    return (int64_t)h;
}

/* LIFO destructor verification state (single-threaded test section) */
static int g_dtor_order[160];
static int g_dtor_count = 0;
static void record_dtor(void *arg) {
    uint64_t *p = (uint64_t *)arg;
    /* Verify slab memory is still live & readable while dtor runs */
    assert(p != NULL);
    assert(g_dtor_count < 160);
    g_dtor_order[g_dtor_count++] = (int)(*p);
}

/* Element evacuator for 16-byte leaf objects inside pointer arrays */
static void *evac_leaf16_elem(void *elem, int32_t exit_depth, sdr_region_v2_t *target_reg) {
    return sdr_region_v2_evac_leaf(elem, 16, exit_depth, target_reg);
}

/* Write-slot evacuator for 24-byte leaf objects promoted to global heap */
static void *evac_leaf24_to_heap(void *val, int32_t cur_depth) {
    return sdr_region_v2_evac_leaf(val, 24, cur_depth, NULL);
}

static void *mt_worker_fn(void *arg) {
    int tid = (int)(intptr_t)arg;
    for (int round = 0; round < 80; round++) {
        sdr_region_v2_t outer;
        assert(sdr_region_v2_enter(NULL, &outer) == 1);
        assert(outer.depth == 1);

        /* Multi-slab overflow + slow reset */
        for (int k = 0; k < 24; k++) {
            uint64_t *blk = (uint64_t *)sdr_region_v2_alloc(&outer, 2048, 0, 0);
            blk[0] = (uint64_t)(tid * 1000 + round * 32 + k);
            blk[255] = blk[0] ^ 0xA5A5A5A5ull;
        }
        assert(outer.slab_cnt > 1);
        void *big = sdr_region_v2_alloc(&outer, 8192, 0, 0);
        memset(big, (tid + round) & 0xFF, 8192);
        void *fobj = rc_alloc(32, 1);
        sdr_region_v2_track_foreign(&outer, fobj);

        /* Slow reset drains foreign + large + excess slabs, keeping 1 slab pinned */
        sdr_region_v2_reset(&outer);
        assert(outer.slab_cnt == 1);
        assert(outer.large == NULL && outer.foreign == NULL && outer.dtors == NULL);
        int64_t pinned_base = outer.cur;
        assert(pinned_base == outer.end - 16384);

        /* 100 O(1) fast resets hitting the exact same L1-hot slab */
        for (int iter = 0; iter < 100; iter++) {
            uint64_t *a = (uint64_t *)sdr_region_v2_alloc(&outer, 64, 0, 0);
            uint64_t *b = (uint64_t *)sdr_region_v2_alloc(&outer, 128, 0, 0);
            a[0] = (uint64_t)iter;
            b[0] = (uint64_t)(iter + 7);
            assert(a[0] + 7 == b[0]);
            sdr_region_v2_reset(&outer);
            assert(outer.slab_cnt == 1);
            assert(outer.cur == pinned_base);
        }

        /* Nested inner region + evacuation to outer + evacuation to heap */
        sdr_region_v2_t inner;
        assert(sdr_region_v2_enter(&outer, &inner) == 1);
        assert(inner.depth == 2);
        uint64_t *in_leaf = (uint64_t *)sdr_region_v2_alloc(&inner, 16, 0, 0);
        in_leaf[0] = (uint64_t)(tid * 100 + round);
        in_leaf[1] = 0xDEADBEEFull;
        uint64_t *in_outer = (uint64_t *)sdr_region_v2_evac_leaf(in_leaf, 16, inner.depth, &outer);
        sdr_region_v2_release(&inner);
        assert(in_outer[0] == (uint64_t)(tid * 100 + round) && in_outer[1] == 0xDEADBEEFull);

        uint64_t *on_heap = (uint64_t *)sdr_region_v2_evac_leaf(in_outer, 16, outer.depth, NULL);
        sdr_region_v2_release(&outer);
        assert(on_heap[0] == (uint64_t)(tid * 100 + round) && on_heap[1] == 0xDEADBEEFull);
        assert(rc_load_count(on_heap) == 1);
        rc_drop(on_heap);
    }
    /* Intentionally exit thread WITHOUT calling sdr_region_trim():
     * OS TLS destructor must return all cached TLS slabs cleanly with zero leaks! */
    return NULL;
}

int main(void) {
    /* 1. Exact 64-byte C-ABI layout check */
    assert(sdr_region_v2_sizeof() == 64);
    assert(sizeof(sdr_region_v2_t) == 64);

    /* 2. Empty region init -> reset -> release */
    sdr_region_v2_t empty;
    sdr_region_v2_init(&empty, 1);
    assert(empty.cur == 0 && empty.end == 0 && empty.slab_cnt == 0 && empty.depth == 1);
    sdr_region_v2_reset(&empty);
    assert(empty.cur == 0 && empty.end == 0 && empty.slab_cnt == 0);
    sdr_region_v2_release(&empty);
    assert(empty.cur == 0 && empty.end == 0 && empty.slab_cnt == 0);

    /* 3. Small bump allocations, 8B RcHeader invariants & Perceus NO-OP compatibility */
    sdr_region_v2_t r1;
    assert(sdr_region_v2_enter(NULL, &r1) == 1);
    assert(r1.depth == 1);
    void *p1 = sdr_region_v2_alloc(&r1, 1, 17, 0);
    void *p2 = sdr_region_v2_alloc(&r1, 24, 42, 1);
    void *p3 = sdr_region_v2_alloc(&r1, 4088, 99, 0);
    assert(((uintptr_t)p1 & 7u) == 0u);
    assert(((uintptr_t)p2 & 7u) == 0u);
    assert(((uintptr_t)p3 & 7u) == 0u);
    assert(r1.slab_cnt == 1);

    uint64_t h1 = read_hdr(p1);
    uint64_t h2 = read_hdr(p2);
    uint64_t h3 = read_hdr(p3);
    assert(hdr_rc(h1) == 0 && hdr_cls(h1) == 33 && hdr_depth(h1) == 1 && hdr_has_dtor(h1) == 0 && hdr_desc(h1) == 17);
    assert(hdr_rc(h2) == 0 && hdr_cls(h2) == 33 && hdr_depth(h2) == 1 && hdr_has_dtor(h2) == 1 && hdr_desc(h2) == 42);
    assert(hdr_rc(h3) == 0 && hdr_cls(h3) == 33 && hdr_depth(h3) == 1 && hdr_has_dtor(h3) == 0 && hdr_desc(h3) == 99);

    /* Perceus rc_dup / rc_drop / rc_mark_mt / rc_free_raw / rc_destroy_obj must all be NO-OPs */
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
    uint8_t *z1 = (uint8_t *)sdr_region_v2_alloc_zeroed(&r1, 64, pack_region_hdr(1, 0, 0));
    for (int i = 0; i < 64; i++) assert(z1[i] == 0);
    /* Reused cursor returns the exact same payload address as p1! */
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
    assert(r1.slab_cnt == 1);
    assert(r1.cur == r1.end - 16384);

    /* 7. Large region allocations (>4088 B): cls == 33, depth == 1, freed cleanly on reset */
    uint8_t *big1 = (uint8_t *)sdr_region_v2_alloc(&r1, 12000, 5, 0);
    uint8_t *big2 = (uint8_t *)sdr_region_v2_alloc_zeroed(&r1, 65536, pack_region_hdr(1, 0, 0));
    assert(hdr_rc(read_hdr(big1)) == 0 && hdr_cls(read_hdr(big1)) == 33 && hdr_depth(read_hdr(big1)) == 1 && hdr_desc(read_hdr(big1)) == 5);
    assert(hdr_rc(read_hdr(big2)) == 0 && hdr_cls(read_hdr(big2)) == 33 && hdr_depth(read_hdr(big2)) == 1);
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

    /* 9. Foreign RC tracking (>70 heap objects + region & NULL objects ignored) */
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

    /* 10. Nested regions (depths 1..15 + depth-15 fail-closed ceiling) & evacuation matrix */
    sdr_region_v2_t chain[16];
    assert(sdr_region_v2_enter(NULL, &chain[0]) == 1 && chain[0].depth == 1);
    for (int d = 1; d < 15; d++) {
        assert(sdr_region_v2_enter(&chain[d - 1], &chain[d]) == 1);
        assert(chain[d].depth == d + 1);
    }
    /* Entering beyond depth 15 returns ownsFrame == 0 fail-closed */
    assert(sdr_region_v2_enter(&chain[14], &chain[15]) == 0 && chain[15].depth == 15);
    for (int d = 15; d >= 0; d--) sdr_region_v2_release(&chain[d]);

    /* 11. Nested evacuation: leaf, pointer array, and outer-heap RC exactness */
    uint64_t *heap_obj = (uint64_t *)rc_alloc(16, 1);
    heap_obj[0] = 0x1111222233334444ull;
    heap_obj[1] = 0x5555666677778888ull;
    assert(rc_load_count(heap_obj) == 1);

    sdr_region_v2_t outer, inner;
    assert(sdr_region_v2_enter(NULL, &outer) == 1);
    assert(sdr_region_v2_enter(&outer, &inner) == 1);

    uint64_t *outer_leaf = (uint64_t *)sdr_region_v2_alloc(&outer, 16, 0, 0);
    outer_leaf[0] = 101; outer_leaf[1] = 202;
    uint64_t *inner_leaf = (uint64_t *)sdr_region_v2_alloc(&inner, 16, 0, 0);
    inner_leaf[0] = 303; inner_leaf[1] = 404;

    /* Verify exact 4-way evacuation classifier */
    assert(sdr_region_v2_evac_action(inner_leaf, 2, 1) == 3); /* EvaCopyToOuterRegion */
    assert(sdr_region_v2_evac_action(inner_leaf, 2, 0) == 2); /* EvaCopyToHeap */
    assert(sdr_region_v2_evac_action(outer_leaf, 2, 1) == 0); /* EvaKeepNoOp */
    assert(sdr_region_v2_evac_action(outer_leaf, 2, 0) == 2); /* EvaCopyToHeap (nested->global!) */
    assert(sdr_region_v2_evac_action(heap_obj,   2, 1) == 0); /* EvaKeepNoOp (no premature dup!) */
    assert(sdr_region_v2_evac_action(heap_obj,   2, 0) == 1); /* EvaDupOuterHeap */

    /* Build pointer array inside inner region containing [inner_leaf, outer_leaf, heap_obj] */
    int64_t *in_arr = (int64_t *)sdr_region_v2_alloc(&inner, 8 + 3 * 8, 1 /* RC_DESC_PTR_ARRAY */, 0);
    in_arr[0] = 3;
    ((void **)(in_arr + 1))[0] = inner_leaf;
    ((void **)(in_arr + 1))[1] = outer_leaf;
    ((void **)(in_arr + 1))[2] = heap_obj;

    /* Evacuate array from inner (depth 2) -> outer (depth 1):
     *   - inner_leaf copied to outer (depth 1)
     *   - outer_leaf kept in place
     *   - heap_obj kept WITHOUT duping (rc stays 1!)
     */
    int64_t *mid_arr = (int64_t *)sdr_region_v2_evac_ptr_array(in_arr, inner.depth, &outer, evac_leaf16_elem);
    sdr_region_v2_release(&inner);
    assert(rc_load_count(heap_obj) == 1);
    assert(hdr_cls(read_hdr(mid_arr)) == 33 && hdr_depth(read_hdr(mid_arr)) == 1);
    assert(mid_arr[0] == 3);
    void **mid_elems = (void **)(mid_arr + 1);
    assert(hdr_cls(read_hdr(mid_elems[0])) == 33 && hdr_depth(read_hdr(mid_elems[0])) == 1);
    assert(((uint64_t *)mid_elems[0])[0] == 303 && ((uint64_t *)mid_elems[0])[1] == 404);
    assert(mid_elems[1] == outer_leaf);
    assert(mid_elems[2] == heap_obj);

    /* Evacuate array from outer (depth 1) -> global heap:
     *   - mid_arr copied to global heap (rc == 1)
     *   - mid_elems[0] & mid_elems[1] copied to global heap (rc == 1)
     *   - heap_obj duped (rc == 2)
     */
    int64_t *top_arr = (int64_t *)sdr_region_v2_evac_ptr_array(mid_arr, outer.depth, NULL, evac_leaf16_elem);
    /* Also test evacuating a >4088B large region leaf to global heap */
    uint8_t *big_ret_reg = (uint8_t *)sdr_region_v2_alloc(&outer, 8192, 0, 0);
    big_ret_reg[0] = 0xAB; big_ret_reg[8191] = 0xCD;
    uint8_t *big_ret_heap = (uint8_t *)sdr_region_v2_evac_leaf(big_ret_reg, 8192, outer.depth, NULL);
    sdr_region_v2_release(&outer);

    assert(rc_load_count(top_arr) == 1);
    assert(rc_load_count(heap_obj) == 2);
    void **top_elems = (void **)(top_arr + 1);
    assert(rc_load_count(top_elems[0]) == 1 && ((uint64_t *)top_elems[0])[0] == 303);
    assert(rc_load_count(top_elems[1]) == 1 && ((uint64_t *)top_elems[1])[0] == 101);
    assert(top_elems[2] == heap_obj);
    assert(rc_load_count(big_ret_heap) == 1 && big_ret_heap[0] == 0xAB && big_ret_heap[8191] == 0xCD);
    rc_drop(top_arr);
    assert(rc_load_count(heap_obj) == 1);
    rc_drop(big_ret_heap);

    /* 12. Tier-3B outer-slot write promotion (including nested depth 2 -> global heap + self-overwrite) */
    void *global_slot = NULL;
    assert(sdr_region_v2_enter(NULL, &outer) == 1);
    assert(sdr_region_v2_enter(&outer, &inner) == 1);

    uint64_t *o_val = (uint64_t *)sdr_region_v2_alloc(&outer, 24, 0, 0);
    o_val[0] = 777; o_val[1] = 888; o_val[2] = 999;
    /* Writing outer-region (depth 1) value from inner region (depth 2) into global slot MUST copy to heap */
    sdr_region_v2_write_slot(&global_slot, o_val, inner.depth, evac_leaf24_to_heap);
    assert(global_slot != NULL && global_slot != o_val);
    assert(rc_load_count(global_slot) == 1);

    /* Overwrite occupied slot with outer heap object: old dropped, heap_obj duped (rc -> 2) */
    sdr_region_v2_write_slot(&global_slot, heap_obj, inner.depth, evac_leaf24_to_heap);
    assert(global_slot == heap_obj && rc_load_count(heap_obj) == 2);

    /* Self-overwrite (`global_slot <- heap_obj` when already holding `heap_obj`): RC stays 2! */
    sdr_region_v2_write_slot(&global_slot, heap_obj, inner.depth, evac_leaf24_to_heap);
    assert(global_slot == heap_obj && rc_load_count(heap_obj) == 2);

    /* Overwrite back with inner-region value before releasing both regions */
    uint64_t *i_val = (uint64_t *)sdr_region_v2_alloc(&inner, 24, 0, 0);
    i_val[0] = 12345; i_val[1] = 67890; i_val[2] = 24680;
    sdr_region_v2_write_slot(&global_slot, i_val, inner.depth, evac_leaf24_to_heap);
    assert(rc_load_count(heap_obj) == 1);
    sdr_region_v2_release(&inner);
    sdr_region_v2_release(&outer);

    assert(rc_load_count(global_slot) == 1);
    assert(((uint64_t *)global_slot)[0] == 12345 && ((uint64_t *)global_slot)[2] == 24680);
    rc_drop(global_slot);
    rc_drop(heap_obj);
    rc_trim();
    assert(rc_live_bytes() == 0);

    /* 13. Multi-threaded stress across 4 worker threads (TLS slab cache + global pool + thread detach) */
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
    assert(rc_live_bytes() == 0);

    puts("RC_REGION_V2_CABI_OK");
    return 0;
}

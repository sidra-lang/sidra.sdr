#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE
#endif
#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE
#endif
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include "../include/gc_bitmap.h"
#include "../include/sdr_conc.h"
#include "../include/sdr_os_thread.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Portable OS VM / yield / monotonic clock / page-release wrappers (`runtime/sdr_sys.c`) */
extern void sdr_os_thread_yield(void);
extern int64_t sdr_sys_time_mono_ns(void);
extern void *sdr_os_vm_alloc_pages(size_t size);
extern void sdr_os_vm_free_pages(void *ptr, size_t size);
extern void *sdr_os_vm_alloc_aligned(size_t size, size_t align, void **raw_out);
extern void sdr_os_vm_free_aligned(void *aligned, void *raw_base, size_t size);
extern void sdr_os_vm_release_pages(void *addr, size_t len, int32_t aggressive);
extern uintptr_t sdr_os_current_stack_sp(void);

/* Auxiliary & thread/root GC subsystems implemented in pure Sidra (`runtime/gc_aux.sdr`) */
typedef void (*gc_aux_handle_visitor_fn)(size_t slot_idx, void *obj, void *ctx);
typedef void (*gc_aux_root_visitor_fn)(size_t idx, void **slot, void *ctx);
extern void gc_aux_for_each_handle_locked(gc_aux_handle_visitor_fn cb, void *ctx);
extern void gc_aux_for_each_global_root_locked(gc_aux_root_visitor_fn cb, void *ctx);
extern uint32_t gc_aux_ensure_type_desc_id(gc_type_desc_t *desc);
extern const gc_type_desc_t *gc_aux_get_type_desc(uint32_t id);
extern const gc_type_desc_t **gc_aux_snapshot_type_descs_locked(int32_t *out_count);
extern size_t gc_aux_external_live_bytes_locked(void);
extern int32_t gc_aux_has_active_cleanups_locked(void);
extern int32_t gc_aux_has_pending_cleanups(void);
extern void gc_aux_sweep_cleanups_locked(int32_t is_major);
extern void gc_aux_drain_cleanups_unlocked(void);
extern int32_t gc_aux_cleanup_cancel_i32(int64_t token);
extern void sdr_region_trim(void);
extern void sdr_scanned_region_trim(size_t keep);
extern void *gc_aux_threads_head(void);
extern void gc_aux_set_thread_state(void *thr, int32_t new_state, int32_t is_seq_cst);
extern int32_t gc_aux_all_threads_parked_locked(void);
extern void gc_aux_link_thread_locked(void *thr);
extern int32_t gc_aux_stw_is_in_progress_locked(void);
extern void gc_aux_stw_set_in_progress_locked(int32_t v);
extern void gc_aux_stw_bump_epoch_locked(void);
extern void gc_aux_safepoint_park(void *self, void *regs, uintptr_t sp_here);
extern int32_t gc_aux_thread_is_blocking_i32(void);
extern int32_t gc_aux_stw_is_requested_i32(void);

/* Core GC heap, tables, allocator, lazy sweep, write barrier & config (`runtime/gc.sdr`) */
struct gc_nursery_t;
struct gc_thread_t;
extern void gc_core_init_size_tables(void);
extern size_t gc_core_budget_add(size_t a, size_t b);
extern size_t gc_core_budget_mul_pct(size_t base, size_t pct);
extern size_t gc_core_compute_inc_slice_trigger_locked(size_t effective_live);
extern size_t gc_core_inc_cycle_max_budget_locked(void);
extern void gc_core_page_list_push(gc_page_t **head, gc_page_t *p, int32_t kind);
extern void gc_core_page_list_remove(gc_page_t **head, gc_page_t *p);
extern void gc_core_lazy_sweep_page(gc_page_t *p);
extern void gc_core_retire_thread_local_pages_locked(struct gc_thread_t *t);
extern void gc_core_reclaim_empty_chunks_locked(size_t keep_min_chunks);
extern void gc_core_nursery_table_remove_locked(struct gc_nursery_t *n);
extern int32_t gc_core_nursery_has_hole(const struct gc_nursery_t *n);
extern int32_t gc_core_nursery_advance_hole_local(struct gc_nursery_t *n, size_t min_bytes);
extern void gc_core_drain_free_nurseries_locked(size_t keep);
extern void gc_core_nursery_mark_dirty_locked(struct gc_nursery_t *n);
extern void gc_core_nursery_commit_clean_locked(struct gc_nursery_t *n);
extern void gc_core_nursery_sweep_unswept_locked(struct gc_nursery_t *n);
extern struct gc_nursery_t *gc_core_alloc_nursery_for_evac_locked(void);
extern void gc_core_drain_pending_unmap_sync_locked(void);
extern void gc_core_drain_cleanups_unlocked(void);
extern void gc_core_large_table_remove_locked(gc_large_t *obj);
extern void gc_core_drain_large_cache_locked(void);
extern gc_large_t *gc_core_find_large_obj_interior_locked(uintptr_t candidate);
extern int32_t gc_core_conc_mark_is_active_i32(void);

static inline void gc_thread_yield(void)
{
    sdr_os_thread_yield();
}

static inline uint64_t gc_monotonic_ns(void)
{
    return (uint64_t)sdr_sys_time_mono_ns();
}

static inline void gc_vm_free_pages(void *ptr, size_t size)
{
    sdr_os_vm_free_pages(ptr, size);
}

static inline void gc_vm_free_aligned(void *aligned, void *raw_base, size_t size)
{
    sdr_os_vm_free_aligned(aligned, raw_base, size);
}

#if defined(__clang__)
#define GC_NO_SANITIZE_STACK __attribute__((no_sanitize("address", "thread"), noinline))
#elif defined(__GNUC__)
#define GC_NO_SANITIZE_STACK __attribute__((no_sanitize_address, no_sanitize_thread, noinline))
#else
#define GC_NO_SANITIZE_STACK
#endif

static inline uintptr_t current_stack_sp(void)
{
    return sdr_os_current_stack_sp();
}

#define THR_RUNNING      0
#define THR_BLOCKED      1
#define THR_PARKED       2
#define THR_IDLE         3

_Static_assert(THR_RUNNING == GC_SCHED_STATE_RUNNING &&
               THR_BLOCKED == GC_SCHED_STATE_BLOCKED &&
               THR_PARKED  == GC_SCHED_STATE_PARKED  &&
               THR_IDLE    == GC_SCHED_STATE_IDLE,
               "GC_SCHED_STATE_* must match THR_*");

#if defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__)
_Static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__,
               "runtime/gc.sdr u16 byte-pair accessors require little-endian host");
#endif
_Static_assert(sizeof(bool) == 1, "runtime/gc.sdr assumes 1-byte C bool");

#define GC_NURSERY_SHIFT           18u
#define GC_NURSERY_SIZE            (256u * 1024u)
#define GC_NURSERY_DATA_OFF        (9u * 1024u) /* 9 KB: holds inline gc_nursery_t (~8.6 KB) cleanly */
#define GC_NURSERY_DATA_BYTES      (GC_NURSERY_SIZE - GC_NURSERY_DATA_OFF) /* 247 KB */
#define GC_NURSERY_SLOTS           (GC_NURSERY_SIZE >> 3)
#define GC_NURSERY_BMAP_WORDS      (GC_NURSERY_SLOTS >> 6)
#define GC_NURSERY_FIRST_BMAP_WORD ((GC_NURSERY_DATA_OFF >> 3) >> 6) /* 18 */
#define GC_NURSERY_MAX_BYTES       512u
#define GC_NURSERY_LINE_SHIFT      7u /* 128-byte Immix lines inside each 256 KB nursery */
#define GC_NURSERY_LINE_SIZE       ((size_t)1u << GC_NURSERY_LINE_SHIFT)
#define GC_NURSERY_LINES           (GC_NURSERY_SIZE >> GC_NURSERY_LINE_SHIFT) /* 2048 */
#define GC_NURSERY_FIRST_LINE      (GC_NURSERY_DATA_OFF >> GC_NURSERY_LINE_SHIFT) /* 72 */
#define GC_NURSERY_LINE_WORDS      (GC_NURSERY_LINES >> 6) /* 32 uint64_t words (256 B) */
#define GC_NURSERY_FIRST_LINE_WORD (GC_NURSERY_FIRST_LINE >> 6) /* 1 */
#define GC_NURSERY_MIN_HOLE_LINES  4u /* 512 B min reusable hole (= GC_NURSERY_MAX_BYTES) */

#define PAGE_LIST_NONE    0
#define PAGE_LIST_UNSWEPT 1
#define PAGE_LIST_FULL    2
#define PAGE_LIST_FREE    3

/* Hardware-aligned minimum collection floor (256 KB = 1 nursery) to prevent livelock */
#define GC_PACER_MIN_FLOOR_BYTES  GC_NURSERY_SIZE
#define GC_DEFAULT_PERCENT        100u
#define GC_SLAB_BUCKETS            (GC_NUM_CLASSES * 2u) /* [0..30]=ptr slabs, [31..61]=noscan slabs */
/* Max address span covered by chunk bitset (256 GB = 8 KB); nurseries use 2-level 256 TB radix */
#define GC_CHUNK_BITSET_MAX_BITS   65536u
#define GC_NURSERY_RADIX_L1_SHIFT  33u /* 8 GB per L2 leaf (32768 x 256 KB nurseries = 4 KB leaf) */
#define GC_NURSERY_RADIX_L1_SIZE   32768u /* covers 256 TB (full 48-bit user VA space) */
#define GC_NURSERY_RADIX_L2_WORDS  512u

#define GC_MIN_OS_PAGE_SIZE              4096u
#define GC_LARGE_HDR_OFFSET              ((sizeof(gc_large_t) + Header_size + 15u) & ~(size_t)15u)
#define LARGE_CACHE_MAX_BYTES            (1024u * 1024u)
#define LARGE_CACHE_BUCKETS              (LARGE_CACHE_MAX_BYTES / GC_PAGE_SIZE)
#define LARGE_CACHE_DEFAULT_TOTAL_BYTES  (16u * 1024u * 1024u)
#define LARGE_CACHE_MEM_LIMIT_MAX_BYTES  (8u * 1024u * 1024u)

/* Global safepoint flag (`__sdr_gc_stw_requested`) is defined in `runtime/gc_aux.sdr` and declared in `gc.h`. */

/* Fixed static backing arrays shared with `runtime/gc.sdr` through `__sdr_gc_core` */
static uint8_t _words_to_class[513];
static uint32_t _class_inv_mul[GC_NUM_CLASSES];
static gc_page_t *_unswept_pages[GC_SLAB_BUCKETS];
static gc_page_t *_full_pages[GC_SLAB_BUCKETS];
static void *_large_cache_buckets[LARGE_CACHE_BUCKETS];
static uint64_t *_nursery_radix[GC_NURSERY_RADIX_L1_SIZE];

typedef struct gc_nursery_t {
    uintptr_t cur;
    uintptr_t end;
    uintptr_t base;
    uint64_t alloc_bits[GC_NURSERY_BMAP_WORDS];
    uint64_t mark_bits[GC_NURSERY_BMAP_WORDS];
    uint32_t live_count;
    bool owned;
    struct gc_nursery_t *next;
    struct gc_nursery_t *prev;
    void *raw_base;
    /* Immix-style 128 B line reclamation state (strictly after ABI-pinned prefix) */
    uint64_t line_mark_bits[GC_NURSERY_LINE_WORDS];
    struct gc_nursery_t *recycle_next;
    struct gc_nursery_t *dirty_next;
    uint32_t live_bytes;
    uint16_t scan_line;
    uint8_t any_marked;
    bool is_noscan;
    bool recyclable;
    bool dirty_since_scan;
    bool needs_sweep;
    bool in_dirty_list;
    uint8_t pinned;
    uint8_t evacuating;
} gc_nursery_t;

_Static_assert(sizeof(gc_nursery_t) <= GC_NURSERY_DATA_OFF,
               "inline gc_nursery_t metadata must fit inside GC_NURSERY_DATA_OFF");

/* Heap headers can use high bits only with HAS_MASK set, including large
 * objects whose payload word count does not fit in the inline header. */
#define SCOPED_PTR_ARRAY_HEADER ((header_t)1u << HEADER_MASK_SHIFT)

typedef struct gc_scoped_ptr_array {
    struct gc_scoped_ptr_array *next;
    struct gc_scoped_ptr_array **link;
    const uint32_t *offsets;
    size_t slot_count;
    size_t stride;
    size_t alloc_bytes;
    header_t barrier_word;
    uint64_t payload[];
} gc_scoped_ptr_array;

_Static_assert(offsetof(gc_scoped_ptr_array, payload) -
               offsetof(gc_scoped_ptr_array, barrier_word) == Header_size,
               "scoped pointer arrays must expose the inline barrier word");

enum { SDR_REGION_WORDS = 2048, SDR_REGION_POOL_LIMIT = 64,
       SDR_REGION_NODE_WORDS = 40, SDR_REGION_MASK_SHIFT = 8 };

struct sdr_scanned_region_slab {
    sdr_scanned_region_slab *next;
    size_t used;
    size_t scanned_used;
    uint64_t words[SDR_REGION_WORDS];
};

_Static_assert(sizeof(sdr_scanned_region_t) == 5 * sizeof(uint64_t),
               "LLVM scanned-region frame layout");

#define GC_SAFEPOINT_REGS_BYTES 512u
#define GC_SAFEPOINT_REGS_WORDS (GC_SAFEPOINT_REGS_BYTES / sizeof(uint64_t))
_Static_assert(sizeof(jmp_buf) >= 6 * sizeof(uintptr_t) && sizeof(jmp_buf) <= GC_SAFEPOINT_REGS_BYTES,
               "platform jmp_buf must hold raw GPR snapshot and fit in portable 512-byte buffer");

typedef struct gc_host_saved_block_t {
    uintptr_t safepoint_sp;
    struct gc_host_saved_block_t *prev;
    _Alignas(16) uint64_t safepoint_regs[GC_SAFEPOINT_REGS_WORDS];
} gc_host_saved_block_t;

_Static_assert(offsetof(gc_host_saved_block_t, safepoint_sp) == 0, "HostSavedBlock.safepoint_sp");
_Static_assert(offsetof(gc_host_saved_block_t, prev) == 8, "HostSavedBlock.prev");
_Static_assert(offsetof(gc_host_saved_block_t, safepoint_regs) == 16, "HostSavedBlock.safepoint_regs");
_Static_assert(sizeof(gc_host_saved_block_t) == 528, "HostSavedBlock total size");

typedef struct gc_thread_t {
    /* ABI-pinned prefix (LP64/LLP64, identical across all 64-bit OSes & arches):
     *   offset 0: active 256 KB pointer-bearing nursery (also required by bootstrap/stage0.ll.xz)
     *   offset 8: active 16 KB slab page per (size class, noscan) bucket ([31..61] = noscan slabs) */
    gc_nursery_t *nursery;
    gc_page_t *local_pages[GC_SLAB_BUCKETS];

    /* Portable fixed-offset metadata shared with `runtime/gc_aux.sdr` and `runtime/gc.sdr` (`GcThreadMeta` at 504) */
    uintptr_t root_start;
    uintptr_t safepoint_sp;
    int32_t state; /* atomic: THR_RUNNING / THR_BLOCKED / THR_PARKED / THR_IDLE */
    int32_t _pad_state;
    /* Packed scheduler observation word: low 2 bits = THR_*, high 62 bits = monotonic transition epoch */
    uint64_t sched_word;
    gc_host_saved_block_t *saved_blocks;

    /* Thread-local remembered set for Old -> Young mutations (lock-free deduplicated via header bit) */
    uintptr_t *remset;
    size_t remset_len;
    size_t remset_cap;
    size_t local_alloc_bytes;

    /* Published by the same safepoint protocol as thread-local heap writes. */
    gc_scoped_ptr_array *scoped_ptr_arrays;
    size_t scoped_ptr_bytes;
    sdr_scanned_region_t *scanned_regions;
    size_t scanned_region_slabs;

    struct gc_thread_t *next;
    struct gc_thread_t *prev;

    /* Stress-mode private nursery (keep `nursery` / `local_pages` NULL so inline fast paths hit slow paths) */
    gc_nursery_t *stress_nursery;
    uint64_t _pad_regs_align;

    /* 16-byte aligned portable register snapshot buffer (offset 640..1152) */
    _Alignas(16) uint64_t safepoint_regs[GC_SAFEPOINT_REGS_WORDS];

    /* Stress-mode & spare per-thread slab caches (offsets 1152..2144) */
    gc_page_t *stress_pages[GC_SLAB_BUCKETS];
    gc_page_t *local_spare_pages[GC_SLAB_BUCKETS];
} gc_thread_t;

typedef struct {
    uintptr_t start;
    uintptr_t end;
    gc_large_t *obj;
} gc_large_range_t;

/* Cross-module fixed-offset core GC state shared with `runtime/gc.sdr` (`GcCoreState`, 768 bytes) */
typedef struct gc_core_state_t {
    /* Fixed static array base pointers (offsets 0..40) */
    uint8_t *words_to_class;
    uint32_t *class_inv_mul;
    gc_page_t **unswept_pages;
    gc_page_t **full_pages;
    void **large_cache_buckets;
    uint64_t **nursery_radix;

    /* Nurseries & Immix recycling state (offsets 48..216) */
    gc_nursery_t *nurseries_head;
    gc_nursery_t *dirty_nurseries;
    gc_nursery_t *recyclable_low_util;
    gc_nursery_t *recyclable_high_util;
    gc_nursery_t *unswept_nurseries_low;
    gc_nursery_t *unswept_nurseries_high;
    gc_nursery_t *pending_unmap_nurseries;
    gc_nursery_t *free_nurseries;
    size_t free_nursery_count;
    size_t free_nursery_limit;
    gc_nursery_t **nursery_table;
    size_t nursery_table_cap;
    size_t nursery_table_mask;
    size_t nursery_count;
    uintptr_t min_nursery_addr;
    uintptr_t max_nursery_addr;
    size_t ema_nursery_obj_bytes;
    size_t unswept_nursery_exact_bytes;
    size_t unswept_nursery_retired_bytes;
    size_t clean_nursery_live_bytes;
    size_t clean_nursery_scannable_bytes;
    size_t clean_nursery_retired_bytes;

    /* Chunks & slab page lists (offsets 224..312) */
    gc_chunk_t *chunks_head;
    gc_chunk_t **chunk_table;
    size_t chunk_table_cap;
    size_t chunk_table_mask;
    size_t chunk_count;
    uintptr_t min_chunk_addr;
    uintptr_t max_chunk_addr;
    uint64_t *chunk_bitset;
    uintptr_t chunk_bitset_base;
    size_t chunk_bitset_bits;
    gc_page_t *free_pages;
    size_t free_page_count;

    /* Large objects & span cache (offsets 320..424) */
    gc_large_t *large_head;
    gc_large_t **large_table;
    size_t large_table_cap;
    size_t large_table_mask;
    size_t large_count;
    size_t large_total_bytes;
    uintptr_t min_large_addr;
    uintptr_t max_large_addr;
    gc_large_range_t *large_ranges;
    size_t large_ranges_cap;
    size_t large_ranges_len;
    size_t large_cache_bytes;
    size_t large_cache_limit_bytes;
    size_t soft_mem_limit_bytes;

    /* Accounting, Pacer, Thresholds & Counters (offsets 432..680) */
    size_t minor_collections;
    size_t major_collections;
    size_t consecutive_minors;
    size_t bytes_alloc_since_gc;
    size_t gc_percent;
    size_t gc_threshold_bytes;
    size_t major_threshold_bytes;
    size_t init_threshold_bytes;
    size_t last_live_bytes;
    size_t last_scannable_live_bytes;
    size_t wb_verify_count;
    size_t gc_stress_interval;
    size_t gc_stress_major_every;
    size_t gc_stress_alloc_count;
    size_t pmark_configured_threads;
    size_t parallel_minor_mark_count;
    size_t parallel_minor_sweep_count;
    size_t inc_mark_min_bytes;
    uint64_t inc_slice_us;
    size_t inc_slice_objects;
    size_t inc_slice_count;
    size_t inc_cycle_start_live;
    size_t conc_mark_cycles;
    size_t conc_mark_aborted;
    size_t cmark_active_assisters;
    size_t cmark_assist_stw_yields;
    size_t cmark_assist_bytes_step;
    size_t cmark_next_assist_bytes;
    size_t evac_nurseries_reclaimed;
    size_t evac_objects_moved;
    size_t evac_parallel_fixups;
    size_t evac_async_unmaps;

    /* Int32 flags & atomic state (offsets 688..764, total 768 B) */
    uint32_t gc_epoch;
    int32_t generational_enabled;
    int32_t gc_heap_inited;
    int32_t thresholds_custom;
    int32_t large_ranges_ready;
    int32_t inc_mark_active;
    int32_t gc_mark_bits_dirty;
    int32_t conc_mark_running;
    int32_t conc_mark_done;
    int32_t gc_conc_mark_enabled;
    int32_t gc_conc_mark_disabled;
    int32_t gc_legacy_module_seen;
    int32_t gc_legacy_drained;
    int32_t gc_verify_wb;
    int32_t gc_poison_reclaimed;
    int32_t gc_stats_enabled;
    int32_t gc_stats_verbose;
    int32_t gc_stats_pauses;
    int32_t gc_evac_disabled;
    int32_t gc_evac_always;
} gc_core_state_t;

/* Compile-time ABI layout verification against `runtime/gc.sdr` and `runtime/gc_aux.sdr` */
_Static_assert(offsetof(gc_core_state_t, words_to_class) == 0, "GcCoreState.words_to_class");
_Static_assert(offsetof(gc_core_state_t, nurseries_head) == 48, "GcCoreState.nurseries_head");
_Static_assert(offsetof(gc_core_state_t, chunks_head) == 224, "GcCoreState.chunks_head");
_Static_assert(offsetof(gc_core_state_t, large_head) == 320, "GcCoreState.large_head");
_Static_assert(offsetof(gc_core_state_t, minor_collections) == 432, "GcCoreState.minor_collections");
_Static_assert(offsetof(gc_core_state_t, evac_async_unmaps) == 680, "GcCoreState.evac_async_unmaps");
_Static_assert(offsetof(gc_core_state_t, gc_epoch) == 688, "GcCoreState.gc_epoch");
_Static_assert(offsetof(gc_core_state_t, generational_enabled) == 692, "GcCoreState.generational_enabled");
_Static_assert(offsetof(gc_core_state_t, conc_mark_running) == 716, "GcCoreState.conc_mark_running");
_Static_assert(offsetof(gc_core_state_t, gc_evac_always) == 764, "GcCoreState.gc_evac_always");
_Static_assert(sizeof(gc_core_state_t) == 768, "GcCoreState total size");

_Static_assert(offsetof(gc_page_t, next) == 0 && offsetof(gc_page_t, prev) == 8, "GcPage links");
_Static_assert(offsetof(gc_page_t, free_cache) == 16, "inline noscan slab assumes free_cache at offset 16 of gc_page_t");
_Static_assert(offsetof(gc_page_t, base) == 24, "inline noscan slab assumes base at offset 24 of gc_page_t");
_Static_assert(offsetof(gc_page_t, sweep_gen) == 32, "GcPage.sweep_gen");
_Static_assert(offsetof(gc_page_t, slot_size) == 36, "inline noscan slab assumes slot_size at offset 36 of gc_page_t");
_Static_assert(offsetof(gc_page_t, num_slots) == 38, "GcPage.num_slots");
_Static_assert(offsetof(gc_page_t, free_word_idx) == 40, "inline noscan slab assumes free_word_idx at offset 40 of gc_page_t");
_Static_assert(offsetof(gc_page_t, live_count) == 42, "GcPage.live_count");
_Static_assert(offsetof(gc_page_t, state) == 44 && offsetof(gc_page_t, size_class) == 45 &&
               offsetof(gc_page_t, list_kind) == 46 && offsetof(gc_page_t, is_noscan) == 47, "GcPage flags");
_Static_assert(offsetof(gc_page_t, alloc_bits) == 48, "inline noscan slab assumes alloc_bits at offset 48 of gc_page_t");
_Static_assert(offsetof(gc_page_t, mark_bits) == 176, "GcPage.mark_bits");
_Static_assert(sizeof(gc_page_t) == 304, "GcPage total size");

_Static_assert(offsetof(gc_chunk_t, next) == 0 && offsetof(gc_chunk_t, base) == 8 &&
               offsetof(gc_chunk_t, raw_base) == 16 && offsetof(gc_chunk_t, first_data_page) == 24 &&
               offsetof(gc_chunk_t, pages) == 32, "GcChunk layout");
_Static_assert(((sizeof(gc_chunk_t) + GC_PAGE_SIZE - 1u) >> GC_PAGE_SHIFT) == 5u, "GcChunk first_data_page == 5");

_Static_assert(offsetof(gc_nursery_t, cur) == 0, "inline TLAB assumes cur at offset 0 of gc_nursery_t");
_Static_assert(offsetof(gc_nursery_t, end) == 8, "inline TLAB assumes end at offset 8 of gc_nursery_t");
_Static_assert(offsetof(gc_nursery_t, base) == 16, "GcNurseryHead.base");
_Static_assert(offsetof(gc_nursery_t, alloc_bits) == 24, "inline TLAB assumes alloc_bits at offset 24 of gc_nursery_t");
_Static_assert(offsetof(gc_nursery_t, mark_bits) == 4120, "GcNursery.mark_bits");
_Static_assert(offsetof(gc_nursery_t, live_count) == 8216, "GcNurseryMid.live_count");
_Static_assert(offsetof(gc_nursery_t, owned) == 8220, "GcNurseryMid.owned");
_Static_assert(offsetof(gc_nursery_t, next) == 8224 && offsetof(gc_nursery_t, prev) == 8232 &&
               offsetof(gc_nursery_t, raw_base) == 8240, "GcNurseryMid pointers");
_Static_assert(offsetof(gc_nursery_t, line_mark_bits) == 8248, "GcNursery.line_mark_bits");
_Static_assert(offsetof(gc_nursery_t, recycle_next) == 8504 && offsetof(gc_nursery_t, dirty_next) == 8512 &&
               offsetof(gc_nursery_t, live_bytes) == 8520 && offsetof(gc_nursery_t, scan_line) == 8524 &&
               offsetof(gc_nursery_t, any_marked) == 8526 && offsetof(gc_nursery_t, is_noscan) == 8527 &&
               offsetof(gc_nursery_t, recyclable) == 8528 && offsetof(gc_nursery_t, dirty_since_scan) == 8529 &&
               offsetof(gc_nursery_t, needs_sweep) == 8530 && offsetof(gc_nursery_t, in_dirty_list) == 8531 &&
               offsetof(gc_nursery_t, pinned) == 8532 && offsetof(gc_nursery_t, evacuating) == 8533, "GcNurseryTail layout");

_Static_assert(offsetof(gc_large_t, next) == 0 && offsetof(gc_large_t, prev) == 8 &&
               offsetof(gc_large_t, map_size) == 16 && offsetof(gc_large_t, payload_words) == 24 &&
               offsetof(gc_large_t, payload_ptr) == 32 && offsetof(gc_large_t, cards) == 40 &&
               offsetof(gc_large_t, card_count) == 48 && offsetof(gc_large_t, card_queued) == 56 &&
               offsetof(gc_large_t, card_all_dirty) == 57 && offsetof(gc_large_t, marked) == 58 &&
               sizeof(gc_large_t) == 64, "GcLarge layout");
_Static_assert(GC_LARGE_HDR_OFFSET == 80u && GC_LARGE_HDR_OFFSET < GC_MIN_OS_PAGE_SIZE,
               "large object header offset must equal 80 and fit within 4 KB OS page");
_Static_assert(sizeof(gc_large_range_t) == 24 && offsetof(gc_large_range_t, obj) == 16, "GcLargeRange layout");

_Static_assert(offsetof(gc_thread_t, nursery) == 0, "inline TLAB assumes nursery at offset 0 of gc_thread_t");
_Static_assert(offsetof(gc_thread_t, local_pages) == 8, "inline noscan slab assumes local_pages at offset 8 of gc_thread_t");
_Static_assert(offsetof(gc_thread_t, root_start) == 504, "GcThreadMeta.root_start");
_Static_assert(offsetof(gc_thread_t, safepoint_sp) == 512, "GcThreadMeta.safepoint_sp");
_Static_assert(offsetof(gc_thread_t, state) == 520, "GcThreadMeta.state");
_Static_assert(offsetof(gc_thread_t, sched_word) == 528, "GcThreadMeta.sched_word");
_Static_assert(offsetof(gc_thread_t, saved_blocks) == 536, "GcThreadMeta.saved_blocks");
_Static_assert(offsetof(gc_thread_t, remset) == 544, "GcThreadMeta.remset");
_Static_assert(offsetof(gc_thread_t, remset_len) == 552, "GcThreadMeta.remset_len");
_Static_assert(offsetof(gc_thread_t, remset_cap) == 560, "GcThreadMeta.remset_cap");
_Static_assert(offsetof(gc_thread_t, local_alloc_bytes) == 568, "GcThreadMeta.local_alloc_bytes");
_Static_assert(offsetof(gc_thread_t, scoped_ptr_arrays) == 576, "GcThreadMeta.scoped_ptr_arrays");
_Static_assert(offsetof(gc_thread_t, scoped_ptr_bytes) == 584, "GcThreadMeta.scoped_ptr_bytes");
_Static_assert(offsetof(gc_thread_t, scanned_regions) == 592, "GcThreadMeta.scanned_regions");
_Static_assert(offsetof(gc_thread_t, scanned_region_slabs) == 600, "GcThreadMeta.scanned_region_slabs");
_Static_assert(offsetof(gc_thread_t, next) == 608, "GcThreadMeta.next");
_Static_assert(offsetof(gc_thread_t, prev) == 616, "GcThreadMeta.prev");
_Static_assert(offsetof(gc_thread_t, stress_nursery) == 624, "GcThreadMeta.stress_nursery");
_Static_assert(offsetof(gc_thread_t, safepoint_regs) == 640, "gc_thread_t.safepoint_regs");
_Static_assert(offsetof(gc_thread_t, stress_pages) == 1152, "gc_thread_t.stress_pages");
_Static_assert(offsetof(gc_thread_t, local_spare_pages) == 1648, "gc_thread_t.local_spare_pages");
_Static_assert(sizeof(gc_thread_t) == 2144, "gc_thread_t total size");
_Static_assert(offsetof(gc_scoped_ptr_array, payload) == 56, "ScopedPtrArray prefix size");
_Static_assert(sizeof(struct sdr_scanned_region_slab) == 16408, "ScannedRegionSlab total size");
_Static_assert(GC_NUM_CLASSES == 31u, "inline noscan slab assumes noscan buckets start at index 31");
_Static_assert(GC_NURSERY_SIZE == 262144u, "inline TLAB assumes 256 KB nursery (mask 262143)");
_Static_assert(GC_NURSERY_MAX_BYTES == 512u, "emitInlineNurseryAlloc assumes 512-byte nursery cap");
_Static_assert(SDR_REGION_NODE_WORDS == 40 && SDR_REGION_MASK_SHIFT == 8,
               "regionNodeHeader in src/codegen/ir.sdr assumes 40-word cap and shift 8");

#ifndef SIDRA_GC_STRESS_DEFAULT
#define SIDRA_GC_STRESS_DEFAULT 0u
#endif
#ifndef SIDRA_GC_STRESS_MAJOR_DEFAULT
#define SIDRA_GC_STRESS_MAJOR_DEFAULT 5u
#endif
#ifndef SIDRA_GC_VERIFY_WB_DEFAULT
#define SIDRA_GC_VERIFY_WB_DEFAULT 0
#endif
#ifndef SIDRA_GC_POISON_DEFAULT
#define SIDRA_GC_POISON_DEFAULT 0
#endif
#define GC_POISON_BYTE 0xDE

#define INC_MARK_DEFAULT_MIN_BYTES (4u * 1024u * 1024u)
#define INC_MARK_DEFAULT_SLICE_US  4000u

static sdr_mutex_t _gc_mu = SDR_MUTEX_INIT;
static sdr_cond_t _stw_park_cv = SDR_COND_INIT;
static sdr_cond_t _stw_resume_cv = SDR_COND_INIT;

extern _Thread_local gc_thread_t *__sdr_tls_thread;
#define _tls_thread __sdr_tls_thread
#define _threads_head ((gc_thread_t *)gc_aux_threads_head())
#define _stw_in_progress (gc_aux_stw_is_in_progress_locked() != 0)

/* Statically initialized core GC state shared across C marking engine and `runtime/gc.sdr` */
static gc_core_state_t __sdr_gc_core = {
    .words_to_class = _words_to_class,
    .class_inv_mul = _class_inv_mul,
    .unswept_pages = _unswept_pages,
    .full_pages = _full_pages,
    .large_cache_buckets = _large_cache_buckets,
    .nursery_radix = _nursery_radix,
    .free_nursery_limit = 16u,
    .min_nursery_addr = UINTPTR_MAX,
    .ema_nursery_obj_bytes = 64u,
    .min_chunk_addr = UINTPTR_MAX,
    .min_large_addr = UINTPTR_MAX,
    .large_cache_limit_bytes = LARGE_CACHE_DEFAULT_TOTAL_BYTES,
    .gc_percent = GC_DEFAULT_PERCENT,
    .gc_threshold_bytes = 2u * 1024u * 1024u,
    .major_threshold_bytes = 8u * 1024u * 1024u,
    .init_threshold_bytes = 2u * 1024u * 1024u,
    .gc_stress_interval = SIDRA_GC_STRESS_DEFAULT,
    .gc_stress_major_every = SIDRA_GC_STRESS_MAJOR_DEFAULT,
    .inc_mark_min_bytes = INC_MARK_DEFAULT_MIN_BYTES,
    .inc_slice_us = INC_MARK_DEFAULT_SLICE_US,
    .cmark_assist_bytes_step = 2u * 1024u * 1024u,
    .gc_epoch = 1u,
    .gc_verify_wb = (SIDRA_GC_VERIFY_WB_DEFAULT != 0) ? 1 : 0,
    .gc_poison_reclaimed = (SIDRA_GC_POISON_DEFAULT != 0) ? 1 : 0,
};

/* Aliases mapping legacy global names onto `__sdr_gc_core` (zero overhead in marking engine) */
#define _nurseries_head (__sdr_gc_core.nurseries_head)
#define _dirty_nurseries (__sdr_gc_core.dirty_nurseries)
#define _recyclable_low_util (__sdr_gc_core.recyclable_low_util)
#define _recyclable_high_util (__sdr_gc_core.recyclable_high_util)
#define _unswept_nurseries_low (__sdr_gc_core.unswept_nurseries_low)
#define _unswept_nurseries_high (__sdr_gc_core.unswept_nurseries_high)
#define _pending_unmap_nurseries (__sdr_gc_core.pending_unmap_nurseries)
#define _free_nurseries (__sdr_gc_core.free_nurseries)
#define _free_nursery_count (__sdr_gc_core.free_nursery_count)
#define _free_nursery_limit (__sdr_gc_core.free_nursery_limit)
#define _nursery_table (__sdr_gc_core.nursery_table)
#define _nursery_table_cap (__sdr_gc_core.nursery_table_cap)
#define _nursery_table_mask (__sdr_gc_core.nursery_table_mask)
#define _nursery_count (__sdr_gc_core.nursery_count)
#define _min_nursery_addr (__sdr_gc_core.min_nursery_addr)
#define _max_nursery_addr (__sdr_gc_core.max_nursery_addr)
#define _ema_nursery_obj_bytes (__sdr_gc_core.ema_nursery_obj_bytes)
#define _unswept_nursery_exact_bytes (__sdr_gc_core.unswept_nursery_exact_bytes)
#define _unswept_nursery_retired_bytes (__sdr_gc_core.unswept_nursery_retired_bytes)
#define _clean_nursery_live_bytes (__sdr_gc_core.clean_nursery_live_bytes)
#define _clean_nursery_scannable_bytes (__sdr_gc_core.clean_nursery_scannable_bytes)
#define _clean_nursery_retired_bytes (__sdr_gc_core.clean_nursery_retired_bytes)

#define _chunks_head (__sdr_gc_core.chunks_head)
#define _chunk_table (__sdr_gc_core.chunk_table)
#define _chunk_table_cap (__sdr_gc_core.chunk_table_cap)
#define _chunk_table_mask (__sdr_gc_core.chunk_table_mask)
#define _chunk_count (__sdr_gc_core.chunk_count)
#define _min_chunk_addr (__sdr_gc_core.min_chunk_addr)
#define _max_chunk_addr (__sdr_gc_core.max_chunk_addr)
#define _chunk_bitset (__sdr_gc_core.chunk_bitset)
#define _chunk_bitset_base (__sdr_gc_core.chunk_bitset_base)
#define _chunk_bitset_bits (__sdr_gc_core.chunk_bitset_bits)
#define _free_pages (__sdr_gc_core.free_pages)
#define _free_page_count (__sdr_gc_core.free_page_count)

#define _large_head (__sdr_gc_core.large_head)
#define _large_table (__sdr_gc_core.large_table)
#define _large_table_cap (__sdr_gc_core.large_table_cap)
#define _large_table_mask (__sdr_gc_core.large_table_mask)
#define _large_count (__sdr_gc_core.large_count)
#define _large_total_bytes (__sdr_gc_core.large_total_bytes)
#define _min_large_addr (__sdr_gc_core.min_large_addr)
#define _max_large_addr (__sdr_gc_core.max_large_addr)
#define _large_ranges (__sdr_gc_core.large_ranges)
#define _large_ranges_cap (__sdr_gc_core.large_ranges_cap)
#define _large_ranges_len (__sdr_gc_core.large_ranges_len)
#define _large_ranges_ready (__sdr_gc_core.large_ranges_ready)
#define _large_cache_bytes (__sdr_gc_core.large_cache_bytes)
#define _large_cache_limit_bytes (__sdr_gc_core.large_cache_limit_bytes)
#define _soft_mem_limit_bytes (__sdr_gc_core.soft_mem_limit_bytes)

#define _minor_collections (__sdr_gc_core.minor_collections)
#define _major_collections (__sdr_gc_core.major_collections)
#define _consecutive_minors (__sdr_gc_core.consecutive_minors)
#define _bytes_alloc_since_gc (__sdr_gc_core.bytes_alloc_since_gc)
#define _gc_percent (__sdr_gc_core.gc_percent)
#define _gc_threshold_bytes (__sdr_gc_core.gc_threshold_bytes)
#define _major_threshold_bytes (__sdr_gc_core.major_threshold_bytes)
#define _init_threshold_bytes (__sdr_gc_core.init_threshold_bytes)
#define _last_live_bytes (__sdr_gc_core.last_live_bytes)
#define _last_scannable_live_bytes (__sdr_gc_core.last_scannable_live_bytes)
#define _wb_verify_count (__sdr_gc_core.wb_verify_count)
#define _gc_stress_interval (__sdr_gc_core.gc_stress_interval)
#define _gc_stress_major_every (__sdr_gc_core.gc_stress_major_every)
#define _gc_stress_alloc_count (__sdr_gc_core.gc_stress_alloc_count)
#define _pmark_configured_threads (__sdr_gc_core.pmark_configured_threads)
#define _parallel_minor_mark_count (__sdr_gc_core.parallel_minor_mark_count)
#define _parallel_minor_sweep_count (__sdr_gc_core.parallel_minor_sweep_count)
#define _inc_mark_min_bytes (__sdr_gc_core.inc_mark_min_bytes)
#define _inc_slice_us (__sdr_gc_core.inc_slice_us)
#define _inc_slice_objects (__sdr_gc_core.inc_slice_objects)
#define _inc_slice_count (__sdr_gc_core.inc_slice_count)
#define _inc_cycle_start_live (__sdr_gc_core.inc_cycle_start_live)
#define _conc_mark_cycles (__sdr_gc_core.conc_mark_cycles)
#define _conc_mark_aborted (__sdr_gc_core.conc_mark_aborted)
#define _cmark_active_assisters (__sdr_gc_core.cmark_active_assisters)
#define _cmark_assist_stw_yields (__sdr_gc_core.cmark_assist_stw_yields)
#define _cmark_assist_bytes_step (__sdr_gc_core.cmark_assist_bytes_step)
#define _cmark_next_assist_bytes (__sdr_gc_core.cmark_next_assist_bytes)
#define _evac_nurseries_reclaimed (__sdr_gc_core.evac_nurseries_reclaimed)
#define _evac_objects_moved (__sdr_gc_core.evac_objects_moved)
#define _evac_parallel_fixups (__sdr_gc_core.evac_parallel_fixups)
#define _evac_async_unmaps (__sdr_gc_core.evac_async_unmaps)

#define _gc_epoch (__sdr_gc_core.gc_epoch)
#define _generational_enabled (__sdr_gc_core.generational_enabled)
#define _gc_heap_inited (__sdr_gc_core.gc_heap_inited)
#define _thresholds_custom (__sdr_gc_core.thresholds_custom)
#define _inc_mark_active (__sdr_gc_core.inc_mark_active)
#define _gc_mark_bits_dirty (__sdr_gc_core.gc_mark_bits_dirty)
#define _conc_mark_running (__sdr_gc_core.conc_mark_running)
#define _conc_mark_done (__sdr_gc_core.conc_mark_done)
#define _gc_conc_mark_enabled (__sdr_gc_core.gc_conc_mark_enabled)
#define _gc_conc_mark_disabled (__sdr_gc_core.gc_conc_mark_disabled)
#define _gc_legacy_module_seen (__sdr_gc_core.gc_legacy_module_seen)
#define _gc_legacy_drained (__sdr_gc_core.gc_legacy_drained)
#define _gc_verify_wb (__sdr_gc_core.gc_verify_wb)
#define _gc_poison_reclaimed (__sdr_gc_core.gc_poison_reclaimed)
#define _gc_stats_enabled (__sdr_gc_core.gc_stats_enabled)
#define _gc_stats_verbose (__sdr_gc_core.gc_stats_verbose)
#define _gc_stats_pauses (__sdr_gc_core.gc_stats_pauses)
#define _gc_evac_disabled (__sdr_gc_core.gc_evac_disabled)
#define _gc_evac_always (__sdr_gc_core.gc_evac_always)

static inline size_t slab_bucket(size_t cls, bool noscan)
{
    return noscan ? (cls + GC_NUM_CLASSES) : cls;
}

static inline size_t gc_budget_add(size_t a, size_t b)
{
    return gc_core_budget_add(a, b);
}

static inline size_t gc_budget_mul_pct(size_t base, size_t pct)
{
    return gc_core_budget_mul_pct(base, pct);
}

static inline size_t compute_inc_slice_trigger_locked(size_t effective_live)
{
    return gc_core_compute_inc_slice_trigger_locked(effective_live);
}

static inline size_t inc_cycle_max_budget_locked(void)
{
    return gc_core_inc_cycle_max_budget_locked();
}

static inline const gc_type_desc_t *gc_get_type_desc(uint32_t did)
{
    return gc_aux_get_type_desc(did);
}

/* Marking, evacuation & STW-collection local state (migrating in Phase 3D) */
static size_t _major_marked_nursery_bytes = 0;
static size_t _major_marked_nursery_objs = 0;
static size_t _last_active_threads = 1;
static size_t _last_major_live_bytes = 0;
static size_t _last_major_retired_nursery_bytes = 0;
static size_t _old_bytes_grown_since_major = 0;
static size_t _alloc_bytes_since_major = 0;
static double _ema_minor_survival = 0.25;
static bool _gc_minor_in_progress = false;
static uint64_t _total_stw_ns = 0;
static uint64_t _max_stw_ns = 0;
static uint64_t _stw_park_ns = 0;
static uint64_t _stw_clear_ns = 0;
static uint64_t _stw_roots_ns = 0;
static uint64_t _stw_remset_ns = 0;
static uint64_t _stw_pmark_ns = 0;
static uint64_t _stw_conc_ns = 0;
static uint64_t _stw_slab_ns = 0;
static uint64_t _stw_nursery_ns = 0;
static uint64_t _stw_large_ns = 0;
static uint64_t _stw_minor_ns = 0;
static uint64_t _stw_major_ns = 0;
static uint64_t _stw_evac_ns = 0;
static size_t _evac_cycles = 0;
static size_t _evac_bytes_moved = 0;
static int32_t _major_saw_conservative = 0;
static bool _inc_cycle_was_incremental = false;

/* Orphaned remset entries from detached threads */
static uintptr_t *_orphan_remset = NULL;
static size_t _orphan_remset_len = 0;
static size_t _orphan_remset_cap = 0;

/* Mark stack (stores payload header address only — O(1) chunk lookup eliminates heap ptr) */
typedef struct {
    uintptr_t hdr_addr;
    size_t payload_words; /* non-zero only for large objects; 0 means read from header */
} gc_mark_item_t;

static gc_mark_item_t *_mark_stack = NULL;
static size_t _mark_stack_cap = 0;

/* ---- Parallel Work-Stealing Mark & Nursery Sweep Pool ---- */
#define PMARK_PACKET_CAP           256u
#define PMARK_FREE_POOL_LIMIT      64u
#define PMARK_MIN_SCANNABLE_BYTES  (8u * 1024u * 1024u)
#define PMARK_MINOR_MIN_ALLOC_BYTES (8u * 1024u * 1024u)
#define PMARK_MAX_WORKERS          4u

typedef enum {
    PWORK_MARK = 0,
    PWORK_MARK_MINOR = 1,
    PWORK_CONC_MARK = 2,
    PWORK_NURSERY_SWEEP = 3,
    PWORK_NURSERY_COUNT = 4,
    PWORK_NURSERY_MINOR_SWEEP = 5,
    PWORK_EVAC_FIXUP_NURSERIES = 6,
    PWORK_SHUTDOWN = 7,
} pwork_mode_t;

typedef struct pmark_packet_t {
    struct pmark_packet_t *next;
    size_t count;
    gc_mark_item_t items[PMARK_PACKET_CAP];
} pmark_packet_t;

static sdr_mutex_t _pmark_mu = SDR_MUTEX_INIT;
static sdr_cond_t _pmark_cv = SDR_COND_INIT;
static sdr_cond_t _pmark_start_cv = SDR_COND_INIT;
static sdr_cond_t _pmark_done_cv = SDR_COND_INIT;
static pmark_packet_t *_pmark_head = NULL;
static pmark_packet_t *_pmark_free = NULL;
static size_t _pmark_free_count = 0;
static bool _pmark_parallel_active = false;
static bool _pmark_pool_inited = false;
static size_t _pmark_worker_count = 0;       /* background helper threads (total - 1) */
static size_t _pmark_total_workers = 1;
static size_t _pmark_idle_workers = 0;
static size_t _pmark_workers_done = 0;
static uint64_t _pmark_epoch = 0;
static bool _pmark_finished = false;
static pwork_mode_t _pwork_mode = PWORK_MARK;
static gc_nursery_t **_pnurs_list = NULL;
static size_t _pnurs_cap = 0;
static size_t _pnurs_count = 0;
static size_t _pnurs_cursor = 0;
static bool _pnurs_do_madvise = false;
static uintptr_t _pevac_base = 0;
static uintptr_t _pevac_span = 0;
static const uint64_t *_pevac_bmap = NULL;

/* ---- Incremental STW-Sliced Tri-Color Major Mark ---- */
static bool _inc_use_workers = false;
static size_t _inc_cycle_slices = 0;
static size_t _inc_alloc_bytes_in_cycle = 0;
static size_t _inc_slice_trigger_bytes = 512u * 1024u;
static uint64_t _pmark_slice_deadline_ns = 0;
static size_t _pmark_slice_obj_limit = 0;
static size_t _pmark_slice_obj_done = 0;
static int32_t _pmark_slice_stop = 0;

/* ---- True Concurrent Tri-Color Major Mark (background workers concurrent with mutators) ---- */
typedef struct {
    uintptr_t base;
    gc_chunk_t *chunk;
    uint16_t first_data_page;
    uint64_t inuse_mask[(GC_PAGES_PER_CHUNK + 63u) / 64u]; /* snapshot of GC_PAGE_INUSE pages at STW Initial Mark */
} cmark_chunk_entry_t;

typedef struct {
    uintptr_t payload_ptr;
    gc_large_t *obj;
} cmark_large_entry_t;

_Static_assert(GC_PAGES_PER_CHUNK <= 256u, "cmark_chunk_entry_t.inuse_mask assumes <= 256 pages/chunk");

static bool _gc_shutting_down = false;

/* Immutable pre-Initial-Mark metadata snapshot (100% read-only while PWORK_CONC_MARK runs) */
static uintptr_t _cmark_nurs_base = 0;
static uintptr_t _cmark_nurs_span = 0;
static uint64_t *_cmark_nurs_bmap = NULL;
static uintptr_t *_cmark_nurs_sorted = NULL;
static size_t _cmark_nurs_count = 0;

static cmark_chunk_entry_t *_cmark_chunks = NULL;
static size_t _cmark_chunk_count = 0;
static uintptr_t _cmark_chunk_min = UINTPTR_MAX;
static uintptr_t _cmark_chunk_max = 0;

static cmark_large_entry_t *_cmark_larges = NULL;
static size_t _cmark_large_count = 0;
static uintptr_t _cmark_large_min = UINTPTR_MAX;
static uintptr_t _cmark_large_max = 0;

static const gc_type_desc_t **_cmark_type_descs = NULL;
static uint32_t _cmark_type_desc_count = 0;

/* Deferred pre-existing young (HEADER_OLD_BIT==0) & conservative heap objects traced at Final Remark */
static uintptr_t *_cmark_deferred = NULL;
static size_t _cmark_deferred_len = 0;
static size_t _cmark_deferred_cap = 0;

/* ---- Forward declarations ---- */
static void gc_collect_locked(gc_thread_t *collector, bool force_major);
static void cmark_stop_and_join_locked(void);
static void cmark_free_snapshot_locked(void);
static bool mark_candidate_ptr(uintptr_t payload_ptr);
static void nursery_scan_lines_and_sweep(gc_nursery_t *n, bool do_madvise);
static void cmark_assist_unlocked(bool until_done, size_t work_limit);
static void gc_atexit_shutdown(void);

static void gc_print_stats_atexit(void)
{
    sdr_mutex_lock(&_gc_mu);
    size_t minor_c = _minor_collections;
    size_t major_c = _major_collections;
    uint64_t total_stw = _total_stw_ns;
    uint64_t max_stw = _max_stw_ns;
    size_t last_live = _last_live_bytes;
    size_t ext_live = gc_aux_external_live_bytes_locked();
    bool verbose = _gc_stats_verbose;

    uint64_t stw_minor = _stw_minor_ns, stw_major = _stw_major_ns;
    size_t inc_slices = _inc_slice_count;
    size_t conc_cycles = _conc_mark_cycles;
    uint64_t stw_park = _stw_park_ns, stw_clear = _stw_clear_ns;
    uint64_t stw_roots = _stw_roots_ns, stw_remset = _stw_remset_ns;
    uint64_t stw_pmark = _stw_pmark_ns, stw_conc = _stw_conc_ns;
    uint64_t stw_slab = _stw_slab_ns, stw_nurs = _stw_nursery_ns, stw_large = _stw_large_ns;
    uint64_t stw_evac = _stw_evac_ns;
    size_t ev_cycles = _evac_cycles, ev_recl = _evac_nurseries_reclaimed;
    size_t ev_objs = _evac_objects_moved, ev_bytes = _evac_bytes_moved;
    size_t n_count = _nursery_count, c_count = _chunk_count, l_count = _large_count;
    size_t n_rec = 0, low_u = 0, mid_u = 0, hi_u = 0, n_live = 0;
    size_t ns_pages = 0, ns_live = 0, ptr_pages = 0, ptr_live = 0;

    if (verbose) {
        for (gc_nursery_t *n = _nurseries_head; n != NULL; n = n->next) {
            n_live += n->live_bytes;
            if (n->recyclable) n_rec++;
            if (n->live_bytes < GC_NURSERY_DATA_BYTES / 4u) low_u++;
            else if (n->live_bytes < (GC_NURSERY_DATA_BYTES * 3u) / 4u) mid_u++;
            else hi_u++;
        }
        for (gc_chunk_t *ch = _chunks_head; ch != NULL; ch = ch->next) {
            for (size_t i = ch->first_data_page; i < GC_PAGES_PER_CHUNK; i++) {
                gc_page_t *p = &ch->pages[i];
                if (p->state != GC_PAGE_INUSE) continue;
                size_t pb = (size_t)p->live_count * p->slot_size;
                if (p->is_noscan) { ns_pages++; ns_live += pb; }
                else { ptr_pages++; ptr_live += pb; }
            }
        }
    }
    sdr_mutex_unlock(&_gc_mu);

    fprintf(stderr,
            "[sidra-gc] minor=%zu major=%zu stw_ms=%.2f max_stw_ms=%.2f live_mb=%.2f ext_mb=%.2f\n",
            minor_c,
            major_c,
            (double)total_stw / 1000000.0,
            (double)max_stw / 1000000.0,
            (double)last_live / (1024.0 * 1024.0),
            (double)ext_live / (1024.0 * 1024.0));
    if (verbose) {
        fprintf(stderr,
                "[sidra-gc-phases] minor_ms=%.2f major_ms=%.2f inc_slices=%zu conc_cycles=%zu | park=%.2f clear=%.2f roots=%.2f remset=%.2f pmark=%.2f conc=%.2f slab=%.2f nurs=%.2f evac=%.2f large=%.2f | nurseries=%zu (%.1fMB rec=%zu util=<25%%:%zu,25-75%%:%zu,>75%%:%zu) evac(c=%zu recl=%zu obj=%zu %.1fMB) slabs(ns=%zu/%.1fMB ptr=%zu/%.1fMB chunks=%zu) large=%zu\n",
                (double)stw_minor / 1e6, (double)stw_major / 1e6, inc_slices, conc_cycles,
                (double)stw_park / 1e6, (double)stw_clear / 1e6,
                (double)stw_roots / 1e6, (double)stw_remset / 1e6,
                (double)stw_pmark / 1e6, (double)stw_conc / 1e6,
                (double)stw_slab / 1e6, (double)stw_nurs / 1e6,
                (double)stw_evac / 1e6, (double)stw_large / 1e6,
                n_count, (double)n_live / (1024.0 * 1024.0), n_rec,
                low_u, mid_u, hi_u,
                ev_cycles, ev_recl, ev_objs, (double)ev_bytes / (1024.0 * 1024.0),
                ns_pages, (double)ns_live / (1024.0 * 1024.0),
                ptr_pages, (double)ptr_live / (1024.0 * 1024.0),
                c_count, l_count);
    }
}

/* ---- Inline Hot-Path Lookups & Thin Forwarders to `runtime/gc.sdr` ---- */
static inline size_t fast_slot_index(size_t off, uint8_t cls)
{
    return (size_t)(((uint64_t)off * (uint64_t)_class_inv_mul[cls]) >> 32);
}

static inline void page_list_push(gc_page_t **head, gc_page_t *p, uint8_t kind)
{
    gc_core_page_list_push(head, p, (int32_t)kind);
}

static inline gc_page_t *page_list_pop(gc_page_t **head)
{
    gc_page_t *p = *head;
    if (p != NULL) {
        gc_core_page_list_remove(head, p);
    }
    return p;
}

static inline void lazy_sweep_page(gc_page_t *p)
{
    gc_core_lazy_sweep_page(p);
}

static inline void release_page_memory(void *addr, size_t len)
{
    sdr_os_vm_release_pages(addr, len, _soft_mem_limit_bytes > 0 ? 1 : 0);
}

static inline size_t gc_ptr_hash(uintptr_t key, unsigned shift, size_t mask)
{
    return (size_t)(((uint64_t)(key >> shift) * 11400714819323198485ULL) & (uint64_t)mask);
}

static inline void reclaim_empty_chunks_locked(size_t keep_min_chunks)
{
    gc_core_reclaim_empty_chunks_locked(keep_min_chunks);
}

static inline void nursery_table_remove_locked(gc_nursery_t *n)
{
    gc_core_nursery_table_remove_locked(n);
}

static inline gc_nursery_t *find_nursery(uintptr_t addr)
{
    if (_nursery_count == 0 || addr < _min_nursery_addr || addr >= _max_nursery_addr) {
        return NULL;
    }
    size_t l1 = (size_t)((uint64_t)addr >> GC_NURSERY_RADIX_L1_SHIFT);
    if (__builtin_expect(l1 < GC_NURSERY_RADIX_L1_SIZE, 1)) {
        const uint64_t *leaf = _nursery_radix[l1];
        if (leaf != NULL &&
            (leaf[(addr >> 24) & (GC_NURSERY_RADIX_L2_WORDS - 1u)] &
             (1ULL << ((addr >> GC_NURSERY_SHIFT) & 63u))) != 0) {
            return (gc_nursery_t *)(addr & ~(uintptr_t)(GC_NURSERY_SIZE - 1));
        }
        return NULL;
    }
    if (_nursery_table == NULL) {
        return NULL;
    }
    uintptr_t nbase = addr & ~(uintptr_t)(GC_NURSERY_SIZE - 1);
    size_t mask = _nursery_table_mask;
    size_t h = gc_ptr_hash(nbase, GC_NURSERY_SHIFT, mask);
    for (;;) {
        gc_nursery_t *n = _nursery_table[h];
        if ((uintptr_t)n == nbase) return n;
        if (n == NULL) return NULL;
        h = (h + 1) & mask;
    }
}

/* Pin the nursery containing `ptr` (conservative/non-fixup root or conservative heap edge)
 * so Pinned-Object Immix evacuation never relocates objects inside it. */
static inline void pin_nursery_for_ptr(uintptr_t ptr)
{
    if (ptr == 0) return;
    gc_nursery_t *n = find_nursery(ptr);
    if (n != NULL && ptr >= n->base + GC_NURSERY_DATA_OFF && ptr < n->base + GC_NURSERY_SIZE) {
        if (__builtin_expect(__atomic_load_n(&n->pinned, __ATOMIC_RELAXED) == 0, 0)) {
            __atomic_store_n(&n->pinned, 1, __ATOMIC_RELAXED);
        }
    }
}

static inline bool nursery_has_hole(const gc_nursery_t *n)
{
    return gc_core_nursery_has_hole(n) != 0;
}

static inline bool nursery_advance_hole_local(gc_nursery_t *n, size_t min_bytes)
{
    return gc_core_nursery_advance_hole_local(n, min_bytes) != 0;
}

static inline void drain_free_nurseries_locked(size_t keep)
{
    gc_core_drain_free_nurseries_locked(keep);
}

static inline void nursery_mark_dirty_locked(gc_nursery_t *n)
{
    gc_core_nursery_mark_dirty_locked(n);
}

static inline gc_nursery_t *alloc_nursery_for_evac_locked(void)
{
    return gc_core_alloc_nursery_for_evac_locked();
}

static inline void drain_pending_unmap_nurseries_sync_locked(void)
{
    gc_core_drain_pending_unmap_sync_locked();
}

static inline void gc_drain_cleanups_unlocked(void)
{
    gc_core_drain_cleanups_unlocked();
}

static inline gc_chunk_t *find_chunk(uintptr_t addr)
{
    if (addr < _min_chunk_addr || addr >= _max_chunk_addr) {
        return NULL;
    }
    uintptr_t cbase = addr & ~(uintptr_t)(GC_CHUNK_SIZE - 1);
    if (__builtin_expect(_chunk_bitset != NULL, 1)) {
        size_t idx = (size_t)((cbase - _chunk_bitset_base) >> GC_CHUNK_SHIFT);
        if (idx < _chunk_bitset_bits) {
            return ((_chunk_bitset[idx >> 6] & (1ULL << (idx & 63u))) != 0)
                 ? (gc_chunk_t *)cbase
                 : NULL;
        }
        return NULL;
    }
    if (_chunk_table == NULL) {
        return NULL;
    }
    size_t mask = _chunk_table_mask;
    size_t h = gc_ptr_hash(cbase, GC_CHUNK_SHIFT, mask);
    for (;;) {
        gc_chunk_t *c = _chunk_table[h];
        if ((uintptr_t)c == cbase) return c;
        if (c == NULL) return NULL;
        h = (h + 1) & mask;
    }
}

static inline void large_table_remove_locked(gc_large_t *obj)
{
    gc_core_large_table_remove_locked(obj);
}

static inline void drain_large_cache_locked(void)
{
    gc_core_drain_large_cache_locked();
}

static inline gc_large_t *find_large_obj_interior_locked(uintptr_t candidate)
{
    return gc_core_find_large_obj_interior_locked(candidate);
}

static inline gc_large_t *find_large_obj(uintptr_t payload_ptr)
{
    if (_large_count == 0
        || (payload_ptr & (uintptr_t)(GC_MIN_OS_PAGE_SIZE - 1u)) != GC_LARGE_HDR_OFFSET
        || payload_ptr < _min_large_addr
        || payload_ptr >= _max_large_addr) {
        return NULL;
    }
    size_t mask = _large_table_mask;
    size_t h = gc_ptr_hash(payload_ptr, 4, mask);
    for (;;) {
        gc_large_t *obj = _large_table[h];
        if (obj == NULL) return NULL;
        if (obj->payload_ptr == payload_ptr) return obj;
        h = (h + 1) & mask;
    }
}

/* ---- Thread Registry & Lock-Free Safepoint / Blocking Protocol (delegated to `runtime/gc_aux.sdr`) ---- */
static inline void gc_set_thread_state(gc_thread_t *t, int32_t new_state, int memorder)
{
    gc_aux_set_thread_state(t, new_state, memorder == __ATOMIC_SEQ_CST ? 1 : 0);
}

static inline bool all_threads_parked_locked(void)
{
    return gc_aux_all_threads_parked_locked() != 0;
}

static inline void retire_thread_local_pages_locked(gc_thread_t *t)
{
    gc_core_retire_thread_local_pages_locked(t);
}

bool gc_conc_mark_is_active(void)
{
    return gc_core_conc_mark_is_active_i32() != 0;
}

void gc_internal_retire_thread_on_detach_locked(gc_thread_t *thr)
{
    if (thr->nursery != NULL) {
        thr->nursery->owned = false;
        thr->nursery = NULL;
    }
    if (thr->stress_nursery != NULL) {
        thr->stress_nursery->owned = false;
        thr->stress_nursery = NULL;
    }
    retire_thread_local_pages_locked(thr);
    if (thr->local_alloc_bytes > 0) {
        _bytes_alloc_since_gc = gc_budget_add(_bytes_alloc_since_gc, thr->local_alloc_bytes);
        thr->local_alloc_bytes = 0;
    }
    if (thr->remset_len > 0) {
        size_t need = _orphan_remset_len + thr->remset_len;
        if (need > _orphan_remset_cap) {
            size_t ncap = (_orphan_remset_cap == 0) ? 256 : _orphan_remset_cap;
            while (ncap < need) ncap *= 2;
            uintptr_t *nb = (uintptr_t *)realloc(_orphan_remset, ncap * sizeof(uintptr_t));
            if (nb == NULL) abort();
            _orphan_remset = nb;
            _orphan_remset_cap = ncap;
        }
        memcpy(_orphan_remset + _orphan_remset_len, thr->remset, thr->remset_len * sizeof(uintptr_t));
        _orphan_remset_len = need;
    }
}

__attribute__((noinline)) void gc_safepoint_slow(void)
{
    gc_thread_t *self = _tls_thread;
    if (self == NULL) {
        return;
    }
    if (__atomic_load_n(&__sdr_gc_stw_requested, __ATOMIC_ACQUIRE) == 0) {
        return;
    }

    jmp_buf regs;
    SDR_SAVE_REGS(regs);
    uintptr_t sp_here = current_stack_sp();
    gc_aux_safepoint_park(self, &regs, sp_here);
}

extern void __sdr_enter_blocking_regs(uintptr_t caller_sp, const uintptr_t *regs, size_t nregs);

#if defined(__APPLE__)
#define SDR_ASM_SYM(name) "_" #name
#else
#define SDR_ASM_SYM(name) #name
#endif

/* Platform-agnostic zero-arg blocking-section entry: captures the caller's untouched
 * callee-saved GPRs and exact `SP_F` without clobbering registers or exposing a dead
 * callee frame to concurrent STW stack scanning. */
#if defined(__aarch64__)
__attribute__((naked, noinline)) void gc_enter_blocking_capture(void)
{
    __asm__ volatile(
        "mov x0, sp\n\t"
        "sub sp, sp, #112\n\t"
        "stp x19, x20, [sp, #0]\n\t"
        "stp x21, x22, [sp, #16]\n\t"
        "stp x23, x24, [sp, #32]\n\t"
        "stp x25, x26, [sp, #48]\n\t"
        "stp x27, x28, [sp, #64]\n\t"
        "str x29,      [sp, #80]\n\t"
        "str x30,      [sp, #96]\n\t"
        "mov x1, sp\n\t"
        "mov x2, #11\n\t"
        "bl " SDR_ASM_SYM(__sdr_enter_blocking_regs) "\n\t"
        "ldr x30,      [sp, #96]\n\t"
        "add sp, sp, #112\n\t"
        "ret\n\t"
    );
}
#elif defined(__x86_64__) && defined(_WIN32)
__asm__(
    ".text\n\t"
    ".globl gc_enter_blocking_capture\n\t"
    ".def gc_enter_blocking_capture; .scl 2; .type 32; .endef\n\t"
    ".p2align 4\n\t"
    "gc_enter_blocking_capture:\n\t"
    ".seh_proc gc_enter_blocking_capture\n\t"
    "subq $104, %rsp\n\t"
    ".seh_stackalloc 104\n\t"
    ".seh_endprologue\n\t"
    "leaq 112(%rsp), %rcx\n\t"
    "movq %rbx, 32(%rsp)\n\t"
    "movq %rbp, 40(%rsp)\n\t"
    "movq %rdi, 48(%rsp)\n\t"
    "movq %rsi, 56(%rsp)\n\t"
    "movq %r12, 64(%rsp)\n\t"
    "movq %r13, 72(%rsp)\n\t"
    "movq %r14, 80(%rsp)\n\t"
    "movq %r15, 88(%rsp)\n\t"
    "leaq 32(%rsp), %rdx\n\t"
    "movl $8, %r8d\n\t"
    "call " SDR_ASM_SYM(__sdr_enter_blocking_regs) "\n\t"
    "addq $104, %rsp\n\t"
    "ret\n\t"
    ".seh_endproc\n"
);
#elif defined(__x86_64__)
__attribute__((naked, noinline)) void gc_enter_blocking_capture(void)
{
    __asm__ volatile(
        "leaq 8(%rsp), %rdi\n\t"
        "subq $56, %rsp\n\t"
        "movq %rbx,  0(%rsp)\n\t"
        "movq %rbp,  8(%rsp)\n\t"
        "movq %r12, 16(%rsp)\n\t"
        "movq %r13, 24(%rsp)\n\t"
        "movq %r14, 32(%rsp)\n\t"
        "movq %r15, 40(%rsp)\n\t"
        "movq %rsp, %rsi\n\t"
        "movl $6, %edx\n\t"
        "call " SDR_ASM_SYM(__sdr_enter_blocking_regs) "\n\t"
        "addq $56, %rsp\n\t"
        "ret\n\t"
    );
}
#else
__attribute__((noinline)) void gc_enter_blocking_capture(void)
{
    jmp_buf regs;
    SDR_SAVE_REGS(regs);
    gc_enter_blocking(&regs);
}
#endif

bool gc_thread_is_blocking(void)
{
    return gc_aux_thread_is_blocking_i32() != 0;
}

bool gc_stw_is_requested(void)
{
    return gc_aux_stw_is_requested_i32() != 0;
}


/* Shared exact typedesc scanner covering both fixed-layout (>40w) descriptors and
 * repeating element-stride array descriptors (`GC_TDESC_ARRAY_FLAG`, elements start at word 1,
 * skipping word 0 = `i64` length) over an arbitrary payload word window `[wstart_, wend_)`. */
#define GC_FOR_EACH_TYPEDESC_RANGE(desc_, pwords_, wstart_, wend_, idx_, body_) \
    do { \
        const gc_type_desc_t *_td = (desc_); \
        size_t _ws = (wstart_); \
        size_t _we = (wend_); \
        if (_we > (pwords_)) _we = (pwords_); \
        if (_td != NULL && _ws < _we) { \
            if ((_td->bitmap_words & GC_TDESC_ARRAY_FLAG) == 0u) { \
                uint32_t _bw0 = (uint32_t)(_ws >> 6); \
                for (uint32_t _bw = _bw0; _bw < _td->bitmap_words; _bw++) { \
                    size_t _base = (size_t)_bw * 64u; \
                    if (_base >= _we) break; \
                    uint64_t _m = _td->bitmap[_bw]; \
                    while (_m != 0) { \
                        unsigned _b = (unsigned)__builtin_ctzll(_m); \
                        _m &= _m - 1; \
                        size_t idx_ = _base + _b; \
                        if (idx_ < _ws) continue; \
                        if (idx_ >= _we) break; \
                        body_ \
                    } \
                } \
            } else { \
                size_t _stride = (size_t)GC_TDESC_ARRAY_STRIDE(_td->bitmap_words); \
                if (_stride == 1u && _td->bitmap[0] == 1ULL) { \
                    size_t _start = (_ws == 0u) ? 1u : _ws; \
                    for (size_t idx_ = _start; idx_ < _we; idx_++) { \
                        body_ \
                    } \
                } else if (_stride > 0u && _stride <= 64u) { \
                    uint64_t _emask = _td->bitmap[0]; \
                    size_t _fe = (_ws > 1u) ? ((_ws - 1u) / _stride) : 0u; \
                    for (size_t _base = 1u + _fe * _stride; _base < _we; _base += _stride) { \
                        uint64_t _m = _emask; \
                        while (_m != 0) { \
                            unsigned _b = (unsigned)__builtin_ctzll(_m); \
                            _m &= _m - 1; \
                            size_t idx_ = _base + _b; \
                            if (idx_ < _ws) continue; \
                            if (idx_ >= _we) break; \
                            body_ \
                        } \
                    } \
                } else if (_stride > 64u) { \
                    uint32_t _ebw = (uint32_t)((_stride + 63u) / 64u); \
                    size_t _fe = (_ws > 1u) ? ((_ws - 1u) / _stride) : 0u; \
                    for (size_t _base = 1u + _fe * _stride; _base < _we; _base += _stride) { \
                        uint32_t _bw0 = (_ws > _base) ? (uint32_t)((_ws - _base) >> 6) : 0u; \
                        for (uint32_t _bw = _bw0; _bw < _ebw; _bw++) { \
                            size_t _bbase = _base + (size_t)_bw * 64u; \
                            if (_bbase >= _we) break; \
                            uint64_t _m = _td->bitmap[_bw]; \
                            while (_m != 0) { \
                                unsigned _b = (unsigned)__builtin_ctzll(_m); \
                                _m &= _m - 1; \
                                size_t idx_ = _bbase + _b; \
                                if (idx_ < _ws) continue; \
                                if (idx_ >= _we) break; \
                                body_ \
                            } \
                        } \
                    } \
                } \
            } \
        } \
    } while (0)

/* ---- Marking Engine (O(1) Lookup + Exact Pointer Mask + Prefetch) ---- */
static inline void mark_stack_push(uintptr_t hdr_addr, size_t large_words, size_t *sp)
{
    if (__builtin_expect(*sp >= _mark_stack_cap, 0)) {
        size_t next_cap = (_mark_stack_cap == 0) ? 4096 : (_mark_stack_cap * 2);
        gc_mark_item_t *grown = (gc_mark_item_t *)realloc(_mark_stack, next_cap * sizeof(gc_mark_item_t));
        if (grown == NULL) {
            fprintf(stderr, "GC mark stack allocation failed\n");
            abort();
        }
        _mark_stack = grown;
        _mark_stack_cap = next_cap;
    }
    _mark_stack[*sp].hdr_addr = hdr_addr;
    _mark_stack[*sp].payload_words = large_words;
    (*sp)++;
}

static inline void mark_header_and_push(uintptr_t hdr_addr, size_t large_words, bool prefetch, size_t *sp)
{
    header_t *hp = (header_t *)hdr_addr;
    header_t hdr = __atomic_load_n(hp, __ATOMIC_RELAXED);
    if (Is_noscan_hdr(hdr)) return;
    if ((hdr & HEADER_OLD_BIT) == 0) {
        hdr |= HEADER_OLD_BIT;
        __atomic_store_n(hp, hdr, __ATOMIC_RELAXED);
    }
    if (prefetch) __builtin_prefetch((const void *)(hdr_addr + Header_size), 0, 1);
    mark_stack_push(hdr_addr, large_words, sp);
}

static inline void nursery_record_minor_mark(gc_nursery_t *nurs, uintptr_t hdr_addr, header_t hdr)
{
    uintptr_t nlimit = nurs->base + GC_NURSERY_SIZE;
    size_t obj_bytes = (Get_payload_words_hdr(hdr) + 1u) * WORD_SIZE;
    if (hdr_addr + obj_bytes > nlimit) obj_bytes = nlimit - hdr_addr;
    nurs->live_count++;
    nurs->live_bytes += (uint32_t)obj_bytes;
    size_t l_lo = (size_t)((hdr_addr - nurs->base) >> GC_NURSERY_LINE_SHIFT);
    size_t l_hi = (size_t)(((hdr_addr + obj_bytes - 1u) - nurs->base) >> GC_NURSERY_LINE_SHIFT);
    if (l_hi >= GC_NURSERY_LINES) l_hi = GC_NURSERY_LINES - 1u;
    for (size_t ln = l_lo; ln <= l_hi; ln++) {
        nurs->line_mark_bits[ln >> 6] |= (1ULL << (ln & 63u));
    }
}

/* Mark a candidate pointer (returns true iff newly marked 0 -> 1) and push onto mark stack if scannable */
static inline bool try_mark_ptr_push(uintptr_t payload_ptr, size_t *sp)
{
    if (payload_ptr == 0 || (payload_ptr & (WORD_SIZE - 1)) != 0) {
        return false;
    }

    gc_nursery_t *nurs = find_nursery(payload_ptr);
    if (nurs != NULL) {
        if (__builtin_expect(_gc_minor_in_progress && nurs->needs_sweep, 0)) return false;
        uintptr_t hdr_addr = payload_ptr - Header_size;
        if (hdr_addr < nurs->base + GC_NURSERY_DATA_OFF || hdr_addr >= nurs->base + GC_NURSERY_SIZE) return false;
        size_t slot = (hdr_addr - nurs->base) >> 3;
        size_t widx = slot >> 6;
        uint64_t bit = 1ULL << (slot & 63u);
        if ((nurs->alloc_bits[widx] & bit) == 0) return false;
        if ((nurs->mark_bits[widx] & bit) != 0) return false;

        nurs->mark_bits[widx] |= bit;
        if (__builtin_expect(!nurs->any_marked, 0)) nurs->any_marked = 1;
        if (_gc_minor_in_progress) {
            header_t hdr = __atomic_load_n((const header_t *)hdr_addr, __ATOMIC_RELAXED);
            nursery_record_minor_mark(nurs, hdr_addr, hdr);
            if (__builtin_expect(!nurs->is_noscan && !Is_noscan_hdr(hdr), 1)) {
                if ((hdr & HEADER_OLD_BIT) == 0) {
                    __atomic_store_n((header_t *)hdr_addr, hdr | HEADER_OLD_BIT, __ATOMIC_RELAXED);
                }
                __builtin_prefetch((const void *)(hdr_addr + Header_size), 0, 1);
                mark_stack_push(hdr_addr, 0, sp);
            }
        } else {
            header_t *hp = (header_t *)hdr_addr;
            header_t hdr = __atomic_load_n(hp, __ATOMIC_RELAXED);
            uintptr_t nlimit = nurs->base + GC_NURSERY_SIZE;
            size_t obj_bytes = (Get_payload_words_hdr(hdr) + 1u) * WORD_SIZE;
            if (hdr_addr + obj_bytes > nlimit) obj_bytes = nlimit - hdr_addr;
            _major_marked_nursery_bytes += obj_bytes;
            _major_marked_nursery_objs++;
            if (__builtin_expect(!nurs->is_noscan && !Is_noscan_hdr(hdr), 1)) {
                if ((hdr & HEADER_OLD_BIT) == 0) {
                    __atomic_store_n(hp, hdr | HEADER_OLD_BIT, __ATOMIC_RELAXED);
                }
                __builtin_prefetch((const void *)(hdr_addr + Header_size), 0, 1);
                mark_stack_push(hdr_addr, 0, sp);
            }
        }
        return true;
    }

    gc_chunk_t *chunk = find_chunk(payload_ptr);
    if (__builtin_expect(chunk != NULL, 1)) {
        size_t pidx = (payload_ptr - chunk->base) >> GC_PAGE_SHIFT;
        if (pidx < chunk->first_data_page) return false;
        gc_page_t *page = &chunk->pages[pidx];
        if (page->state != GC_PAGE_INUSE) return false;
        uintptr_t hdr_addr = payload_ptr - Header_size;
        if (hdr_addr < page->base) return false;
        size_t off = hdr_addr - page->base;
        size_t slot_sz = page->slot_size;
        size_t slot_idx = fast_slot_index(off, page->size_class);
        if (slot_idx * slot_sz != off) return false;

        size_t widx = slot_idx >> 6;
        uint64_t bit = 1ULL << (slot_idx & 63u);
        if ((page->alloc_bits[widx] & bit) == 0) return false;
        if ((page->mark_bits[widx] & bit) != 0) return false;

        page->mark_bits[widx] |= bit;
        if (!page->is_noscan) {
            mark_header_and_push(hdr_addr, 0, true, sp);
        }
        return true;
    }

    gc_large_t *lo = find_large_obj(payload_ptr);
    if (lo != NULL && !lo->marked) {
        lo->marked = true;
        mark_header_and_push(payload_ptr - Header_size, lo->payload_words, false, sp);
        return true;
    }

    return false;
}

static inline pmark_packet_t *pmark_alloc_packet_locked(void)
{
    if (_pmark_free != NULL) {
        pmark_packet_t *p = _pmark_free;
        _pmark_free = p->next;
        if (_pmark_free_count > 0) _pmark_free_count--;
        p->next = NULL;
        p->count = 0;
        return p;
    }
    pmark_packet_t *p = (pmark_packet_t *)malloc(sizeof(pmark_packet_t));
    if (p == NULL) {
        fprintf(stderr, "GC parallel mark packet allocation failed\n");
        abort();
    }
    p->next = NULL;
    p->count = 0;
    return p;
}

static inline void pmark_release_packet_locked(pmark_packet_t *pkt)
{
    if (_pmark_free_count < PMARK_FREE_POOL_LIMIT) {
        pkt->next = _pmark_free;
        _pmark_free = pkt;
        _pmark_free_count++;
    } else {
        free(pkt);
    }
}

static void pmark_enqueue_items_locked(const gc_mark_item_t *items, size_t count)
{
    size_t off = 0;
    /* Pack small root batches into the existing head packet before allocating a new one */
    if (_pmark_head != NULL && _pmark_head->count < PMARK_PACKET_CAP && off < count) {
        size_t avail = PMARK_PACKET_CAP - _pmark_head->count;
        size_t take = (count - off < avail) ? (count - off) : avail;
        memcpy(_pmark_head->items + _pmark_head->count, items + off, take * sizeof(gc_mark_item_t));
        _pmark_head->count += take;
        off += take;
    }
    while (off < count) {
        size_t chunk = count - off;
        if (chunk > PMARK_PACKET_CAP) chunk = PMARK_PACKET_CAP;
        pmark_packet_t *pkt = pmark_alloc_packet_locked();
        memcpy(pkt->items, items + off, chunk * sizeof(gc_mark_item_t));
        pkt->count = chunk;
        pkt->next = _pmark_head;
        _pmark_head = pkt;
        off += chunk;
    }
}

static inline void pmark_local_push(gc_mark_item_t **stack, size_t *sp, size_t *cap,
                                    uintptr_t hdr_addr, size_t large_words)
{
    if (__builtin_expect(*sp >= *cap, 0)) {
        size_t ncap = (*cap == 0) ? 2048u : (*cap * 2u);
        gc_mark_item_t *grown = (gc_mark_item_t *)realloc(*stack, ncap * sizeof(gc_mark_item_t));
        if (grown == NULL) {
            fprintf(stderr, "GC parallel local mark stack allocation failed\n");
            abort();
        }
        *stack = grown;
        *cap = ncap;
    }
    (*stack)[*sp].hdr_addr = hdr_addr;
    (*stack)[*sp].payload_words = large_words;
    (*sp)++;
}

static inline bool try_mark_ptr_parallel(uintptr_t payload_ptr,
                                         gc_mark_item_t **stack, size_t *sp, size_t *cap,
                                         size_t *nurs_bytes, size_t *nurs_objs)
{
    if (payload_ptr == 0 || (payload_ptr & (WORD_SIZE - 1)) != 0) {
        return false;
    }

    gc_nursery_t *nurs = find_nursery(payload_ptr);
    if (nurs != NULL) {
        uintptr_t hdr_addr = payload_ptr - Header_size;
        if (hdr_addr < nurs->base + GC_NURSERY_DATA_OFF || hdr_addr >= nurs->base + GC_NURSERY_SIZE) return false;
        size_t slot = (hdr_addr - nurs->base) >> 3;
        size_t widx = slot >> 6;
        uint64_t bit = 1ULL << (slot & 63u);
        if ((nurs->alloc_bits[widx] & bit) == 0) return false;
        if ((__atomic_load_n(&nurs->mark_bits[widx], __ATOMIC_RELAXED) & bit) != 0) return false;
        if ((__atomic_fetch_or(&nurs->mark_bits[widx], bit, __ATOMIC_RELAXED) & bit) != 0) return false;

        if (__builtin_expect(__atomic_load_n(&nurs->any_marked, __ATOMIC_RELAXED) == 0, 0)) {
            __atomic_store_n(&nurs->any_marked, 1, __ATOMIC_RELAXED);
        }
        header_t *hp = (header_t *)hdr_addr;
        header_t hdr = __atomic_load_n(hp, __ATOMIC_RELAXED);
        uintptr_t nlimit = nurs->base + GC_NURSERY_SIZE;
        size_t obj_bytes = (Get_payload_words_hdr(hdr) + 1u) * WORD_SIZE;
        if (hdr_addr + obj_bytes > nlimit) obj_bytes = nlimit - hdr_addr;
        *nurs_bytes += obj_bytes;
        (*nurs_objs)++;
        if (__builtin_expect(nurs->is_noscan, 0) || Is_noscan_hdr(hdr)) return true;
        if ((hdr & HEADER_OLD_BIT) == 0) {
            __atomic_store_n(hp, hdr | HEADER_OLD_BIT, __ATOMIC_RELAXED);
        }
        __builtin_prefetch((const void *)payload_ptr, 0, 1);
        pmark_local_push(stack, sp, cap, hdr_addr, 0);
        return true;
    }

    gc_chunk_t *chunk = find_chunk(payload_ptr);
    if (__builtin_expect(chunk != NULL, 1)) {
        size_t pidx = (payload_ptr - chunk->base) >> GC_PAGE_SHIFT;
        if (pidx < chunk->first_data_page) return false;
        gc_page_t *page = &chunk->pages[pidx];
        if (page->state != GC_PAGE_INUSE) return false;
        uintptr_t hdr_addr = payload_ptr - Header_size;
        if (hdr_addr < page->base) return false;
        size_t off = hdr_addr - page->base;
        size_t slot_sz = page->slot_size;
        size_t slot_idx = fast_slot_index(off, page->size_class);
        if (slot_idx * slot_sz != off) return false;

        size_t widx = slot_idx >> 6;
        uint64_t bit = 1ULL << (slot_idx & 63u);
        if ((page->alloc_bits[widx] & bit) == 0) return false;
        if ((__atomic_load_n(&page->mark_bits[widx], __ATOMIC_RELAXED) & bit) != 0) return false;
        if ((__atomic_fetch_or(&page->mark_bits[widx], bit, __ATOMIC_RELAXED) & bit) != 0) return false;

        if (page->is_noscan) {
            return true;
        }
        header_t *hp = (header_t *)hdr_addr;
        header_t hdr = __atomic_load_n(hp, __ATOMIC_RELAXED);
        if (Is_noscan_hdr(hdr)) return true;
        if ((hdr & HEADER_OLD_BIT) == 0) {
            __atomic_store_n(hp, hdr | HEADER_OLD_BIT, __ATOMIC_RELAXED);
        }
        __builtin_prefetch((const void *)payload_ptr, 0, 1);
        pmark_local_push(stack, sp, cap, hdr_addr, 0);
        return true;
    }

    gc_large_t *lo = find_large_obj(payload_ptr);
    if (lo != NULL && __atomic_load_n(&lo->marked, __ATOMIC_RELAXED) == 0) {
        if (__atomic_exchange_n(&lo->marked, 1u, __ATOMIC_RELAXED) == 0) {
            uintptr_t hdr_addr = payload_ptr - Header_size;
            header_t *hp = (header_t *)hdr_addr;
            header_t hdr = __atomic_load_n(hp, __ATOMIC_RELAXED);
            if (Is_noscan_hdr(hdr)) return true;
            if ((hdr & HEADER_OLD_BIT) == 0) {
                __atomic_store_n(hp, hdr | HEADER_OLD_BIT, __ATOMIC_RELAXED);
            }
            pmark_local_push(stack, sp, cap, hdr_addr, lo->payload_words);
            return true;
        }
    }
    return false;
}

static void pmark_clear_queue_locked(void)
{
    sdr_mutex_lock(&_pmark_mu);
    while (_pmark_head != NULL) {
        pmark_packet_t *pkt = _pmark_head;
        _pmark_head = pkt->next;
        pmark_release_packet_locked(pkt);
    }
    sdr_mutex_unlock(&_pmark_mu);
}

static void pmark_drain_worker(gc_mark_item_t **stack, size_t *cap)
{
    size_t sp = 0;
    size_t local_popped = 0;
    size_t local_nurs_bytes = 0;
    size_t local_nurs_objs = 0;
    uint64_t deadline = _pmark_slice_deadline_ns;
    size_t obj_limit = _pmark_slice_obj_limit;
    bool sliced = (deadline != 0u || obj_limit != 0u);
    size_t check_mask = (obj_limit != 0u && obj_limit < 256u) ? 7u : 63u;

    for (;;) {
        while (sp > 0) {
            if (__builtin_expect(sliced && ((local_popped & check_mask) == 0u) && local_popped > 0u, 0)) {
                bool stop = (__atomic_load_n(&_pmark_slice_stop, __ATOMIC_RELAXED) != 0);
                if (!stop && obj_limit != 0u) {
                    size_t batch = check_mask + 1u;
                    size_t done = __atomic_fetch_add(&_pmark_slice_obj_done, batch, __ATOMIC_RELAXED) + batch;
                    if (done >= obj_limit) {
                        __atomic_store_n(&_pmark_slice_stop, 1, __ATOMIC_RELAXED);
                        stop = true;
                    }
                }
                if (!stop && deadline != 0u && gc_monotonic_ns() >= deadline) {
                    __atomic_store_n(&_pmark_slice_stop, 1, __ATOMIC_RELAXED);
                    stop = true;
                }
                if (stop) {
                    sdr_mutex_lock(&_pmark_mu);
                    if (sp > 0) {
                        pmark_enqueue_items_locked(*stack, sp);
                        sp = 0;
                    }
                    sdr_cond_broadcast(&_pmark_cv);
                    sdr_mutex_unlock(&_pmark_mu);
                    goto worker_exit;
                }
            }

            /* Share shallowest subtrees (bottom of DFS stack) whenever peers are idle */
            if (__builtin_expect(sp >= 16u &&
                                 __atomic_load_n(&_pmark_idle_workers, __ATOMIC_RELAXED) > 0, 0)) {
                sdr_mutex_lock(&_pmark_mu);
                if (_pmark_idle_workers > 0 && sp >= 16u) {
                    size_t share = sp >> 1;
                    if (share > PMARK_PACKET_CAP) share = PMARK_PACKET_CAP;
                    if (sp <= 64u) {
                        /* Bottom of DFS stack holds the shallowest (largest) subtrees */
                        pmark_enqueue_items_locked(*stack, share);
                        sp -= share;
                        memmove(*stack, *stack + share, sp * sizeof(gc_mark_item_t));
                    } else {
                        sp -= share;
                        pmark_enqueue_items_locked(*stack + sp, share);
                    }
                    sdr_cond_signal(&_pmark_cv);
                }
                sdr_mutex_unlock(&_pmark_mu);
            }

            sp--;
            local_popped++;
            uintptr_t hdr_addr = (*stack)[sp].hdr_addr;
            size_t large_words = (*stack)[sp].payload_words;
            header_t hdr_val = __atomic_load_n((const header_t *)hdr_addr, __ATOMIC_RELAXED);
            if (Is_noscan_hdr(hdr_val)) continue;

            const uintptr_t *fields = (const uintptr_t *)(hdr_addr + Header_size);
            if (Has_ptr_mask_hdr(hdr_val)) {
                uint64_t mask = Get_ptr_mask_hdr(hdr_val);
                while (mask != 0) {
                    unsigned i = (unsigned)__builtin_ctzll(mask);
                    mask &= mask - 1;
                    uintptr_t val = fields[i];
                    if (val != 0) {
                        try_mark_ptr_parallel(val, stack, &sp, cap, &local_nurs_bytes, &local_nurs_objs);
                    }
                }
            } else if (Is_typedesc_hdr(hdr_val)) {
                uint32_t did = Get_typedesc_id_hdr(hdr_val);
                const gc_type_desc_t *desc = gc_get_type_desc(did);
                if (desc != NULL) {
                    size_t payload_words = (large_words != 0) ? large_words : Get_payload_words_hdr(hdr_val);
                    GC_FOR_EACH_TYPEDESC_RANGE(desc, payload_words, 0u, payload_words, idx, {
                        uintptr_t val = fields[idx];
                        if (val != 0) {
                            try_mark_ptr_parallel(val, stack, &sp, cap, &local_nurs_bytes, &local_nurs_objs);
                        }
                    });
                }
            } else {
                __atomic_store_n(&_major_saw_conservative, 1, __ATOMIC_RELAXED);
                size_t payload_words = (large_words != 0) ? large_words : Get_payload_words_hdr(hdr_val);
                for (size_t i = 0; i < payload_words; i++) {
                    uintptr_t val = fields[i];
                    if (val != 0) {
                        pin_nursery_for_ptr(val);
                        try_mark_ptr_parallel(val, stack, &sp, cap, &local_nurs_bytes, &local_nurs_objs);
                    }
                }
            }
        }

        if (__builtin_expect(sliced, 0)) {
            if (deadline != 0u && gc_monotonic_ns() >= deadline) {
                __atomic_store_n(&_pmark_slice_stop, 1, __ATOMIC_RELAXED);
            }
            if (__atomic_load_n(&_pmark_slice_stop, __ATOMIC_RELAXED) != 0) {
                sdr_mutex_lock(&_pmark_mu);
                sdr_cond_broadcast(&_pmark_cv);
                sdr_mutex_unlock(&_pmark_mu);
                goto worker_exit;
            }
        }

        /* Local stack empty: steal a packet or participate in termination detection */
        sdr_mutex_lock(&_pmark_mu);
        while (_pmark_head == NULL && !_pmark_finished &&
               __atomic_load_n(&_pmark_slice_stop, __ATOMIC_RELAXED) == 0) {
            __atomic_fetch_add(&_pmark_idle_workers, 1u, __ATOMIC_RELAXED);
            if (_pmark_idle_workers == _pmark_total_workers) {
                _pmark_finished = true;
                sdr_cond_broadcast(&_pmark_cv);
                __atomic_fetch_sub(&_pmark_idle_workers, 1u, __ATOMIC_RELAXED);
                break;
            }
            sdr_cond_wait(&_pmark_cv, &_pmark_mu);
            __atomic_fetch_sub(&_pmark_idle_workers, 1u, __ATOMIC_RELAXED);
        }
        if ((_pmark_finished && _pmark_head == NULL) ||
            __atomic_load_n(&_pmark_slice_stop, __ATOMIC_RELAXED) != 0) {
            sdr_mutex_unlock(&_pmark_mu);
            goto worker_exit;
        }
        pmark_packet_t *pkt = _pmark_head;
        _pmark_head = pkt->next;
        if (*cap < pkt->count) {
            size_t ncap = (pkt->count > 2048u) ? pkt->count : 2048u;
            gc_mark_item_t *grown = (gc_mark_item_t *)realloc(*stack, ncap * sizeof(gc_mark_item_t));
            if (grown == NULL) abort();
            *stack = grown;
            *cap = ncap;
        }
        memcpy(*stack, pkt->items, pkt->count * sizeof(gc_mark_item_t));
        sp = pkt->count;
        pmark_release_packet_locked(pkt);
        sdr_mutex_unlock(&_pmark_mu);
    }

worker_exit:
    if (local_nurs_objs > 0u) {
        __atomic_fetch_add(&_major_marked_nursery_bytes, local_nurs_bytes, __ATOMIC_RELAXED);
        __atomic_fetch_add(&_major_marked_nursery_objs, local_nurs_objs, __ATOMIC_RELAXED);
    }
}

/* Parallel Minor GC marker: coalesces per-nursery live_count/live_bytes updates in a
 * 1-entry worker cache to eliminate atomic cache-line contention on hot young nurseries! */
typedef struct {
    gc_nursery_t *nurs;
    uint32_t count;
    uint32_t bytes;
} pmark_minor_nurs_cache_t;

static inline void pmark_minor_nurs_cache_flush(pmark_minor_nurs_cache_t *nc)
{
    if (nc->nurs != NULL) {
        __atomic_fetch_add(&nc->nurs->live_count, nc->count, __ATOMIC_RELAXED);
        __atomic_fetch_add(&nc->nurs->live_bytes, nc->bytes, __ATOMIC_RELAXED);
        nc->nurs = NULL;
        nc->count = 0;
        nc->bytes = 0;
    }
}

static inline bool try_mark_ptr_parallel_minor(uintptr_t payload_ptr,
                                               gc_mark_item_t **stack, size_t *sp, size_t *cap,
                                               pmark_minor_nurs_cache_t *nc)
{
    if (payload_ptr == 0 || (payload_ptr & (WORD_SIZE - 1)) != 0) {
        return false;
    }

    gc_nursery_t *nurs = find_nursery(payload_ptr);
    if (nurs != NULL) {
        if (__builtin_expect(nurs->needs_sweep, 0)) return false;
        uintptr_t hdr_addr = payload_ptr - Header_size;
        if (hdr_addr < nurs->base + GC_NURSERY_DATA_OFF || hdr_addr >= nurs->base + GC_NURSERY_SIZE) return false;
        size_t slot = (hdr_addr - nurs->base) >> 3;
        size_t widx = slot >> 6;
        uint64_t bit = 1ULL << (slot & 63u);
        if ((nurs->alloc_bits[widx] & bit) == 0) return false;
        if ((__atomic_load_n(&nurs->mark_bits[widx], __ATOMIC_RELAXED) & bit) != 0) return false;
        if ((__atomic_fetch_or(&nurs->mark_bits[widx], bit, __ATOMIC_RELAXED) & bit) != 0) return false;

        if (__builtin_expect(__atomic_load_n(&nurs->any_marked, __ATOMIC_RELAXED) == 0, 0)) {
            __atomic_store_n(&nurs->any_marked, 1, __ATOMIC_RELAXED);
        }
        header_t *hp = (header_t *)hdr_addr;
        header_t hdr = __atomic_load_n(hp, __ATOMIC_RELAXED);
        uintptr_t nlimit = nurs->base + GC_NURSERY_SIZE;
        size_t obj_bytes = (Get_payload_words_hdr(hdr) + 1u) * WORD_SIZE;
        if (hdr_addr + obj_bytes > nlimit) obj_bytes = nlimit - hdr_addr;
        if (__builtin_expect(nc->nurs == nurs, 1)) {
            nc->count++;
            nc->bytes += (uint32_t)obj_bytes;
        } else {
            pmark_minor_nurs_cache_flush(nc);
            nc->nurs = nurs;
            nc->count = 1u;
            nc->bytes = (uint32_t)obj_bytes;
        }
        size_t l_lo = (size_t)((hdr_addr - nurs->base) >> GC_NURSERY_LINE_SHIFT);
        size_t l_hi = (size_t)(((hdr_addr + obj_bytes - 1u) - nurs->base) >> GC_NURSERY_LINE_SHIFT);
        if (l_hi >= GC_NURSERY_LINES) l_hi = GC_NURSERY_LINES - 1u;
        for (size_t ln = l_lo; ln <= l_hi; ln++) {
            uint64_t lbit = 1ULL << (ln & 63u);
            if ((__atomic_load_n(&nurs->line_mark_bits[ln >> 6], __ATOMIC_RELAXED) & lbit) == 0) {
                __atomic_fetch_or(&nurs->line_mark_bits[ln >> 6], lbit, __ATOMIC_RELAXED);
            }
        }
        if (__builtin_expect(nurs->is_noscan, 0) || Is_noscan_hdr(hdr)) return true;
        if ((hdr & HEADER_OLD_BIT) == 0) {
            __atomic_store_n(hp, hdr | HEADER_OLD_BIT, __ATOMIC_RELAXED);
        }
        __builtin_prefetch((const void *)payload_ptr, 0, 1);
        pmark_local_push(stack, sp, cap, hdr_addr, 0);
        return true;
    }

    gc_chunk_t *chunk = find_chunk(payload_ptr);
    if (__builtin_expect(chunk != NULL, 1)) {
        size_t pidx = (payload_ptr - chunk->base) >> GC_PAGE_SHIFT;
        if (pidx < chunk->first_data_page) return false;
        gc_page_t *page = &chunk->pages[pidx];
        if (page->state != GC_PAGE_INUSE) return false;
        uintptr_t hdr_addr = payload_ptr - Header_size;
        if (hdr_addr < page->base) return false;
        size_t off = hdr_addr - page->base;
        size_t slot_sz = page->slot_size;
        size_t slot_idx = fast_slot_index(off, page->size_class);
        if (slot_idx * slot_sz != off) return false;

        size_t widx = slot_idx >> 6;
        uint64_t bit = 1ULL << (slot_idx & 63u);
        if ((page->alloc_bits[widx] & bit) == 0) return false;
        if ((__atomic_load_n(&page->mark_bits[widx], __ATOMIC_RELAXED) & bit) != 0) return false;
        if ((__atomic_fetch_or(&page->mark_bits[widx], bit, __ATOMIC_RELAXED) & bit) != 0) return false;

        if (page->is_noscan) {
            return true;
        }
        header_t *hp = (header_t *)hdr_addr;
        header_t hdr = __atomic_load_n(hp, __ATOMIC_RELAXED);
        if (Is_noscan_hdr(hdr)) return true;
        if ((hdr & HEADER_OLD_BIT) == 0) {
            __atomic_store_n(hp, hdr | HEADER_OLD_BIT, __ATOMIC_RELAXED);
        }
        __builtin_prefetch((const void *)payload_ptr, 0, 1);
        pmark_local_push(stack, sp, cap, hdr_addr, 0);
        return true;
    }

    gc_large_t *lo = find_large_obj(payload_ptr);
    if (lo != NULL && __atomic_load_n(&lo->marked, __ATOMIC_RELAXED) == 0) {
        if (__atomic_exchange_n(&lo->marked, 1u, __ATOMIC_RELAXED) == 0) {
            uintptr_t hdr_addr = payload_ptr - Header_size;
            header_t *hp = (header_t *)hdr_addr;
            header_t hdr = __atomic_load_n(hp, __ATOMIC_RELAXED);
            if (Is_noscan_hdr(hdr)) return true;
            if ((hdr & HEADER_OLD_BIT) == 0) {
                __atomic_store_n(hp, hdr | HEADER_OLD_BIT, __ATOMIC_RELAXED);
            }
            pmark_local_push(stack, sp, cap, hdr_addr, lo->payload_words);
            return true;
        }
    }
    return false;
}

static void pmark_drain_worker_minor(gc_mark_item_t **stack, size_t *cap)
{
    size_t sp = 0;
    pmark_minor_nurs_cache_t nc = { NULL, 0, 0 };

    for (;;) {
        while (sp > 0) {
            if (__builtin_expect(sp >= 16u &&
                                 __atomic_load_n(&_pmark_idle_workers, __ATOMIC_RELAXED) > 0, 0)) {
                sdr_mutex_lock(&_pmark_mu);
                if (_pmark_idle_workers > 0 && sp >= 16u) {
                    size_t share = sp >> 1;
                    if (share > PMARK_PACKET_CAP) share = PMARK_PACKET_CAP;
                    if (sp <= 64u) {
                        pmark_enqueue_items_locked(*stack, share);
                        sp -= share;
                        memmove(*stack, *stack + share, sp * sizeof(gc_mark_item_t));
                    } else {
                        sp -= share;
                        pmark_enqueue_items_locked(*stack + sp, share);
                    }
                    sdr_cond_signal(&_pmark_cv);
                }
                sdr_mutex_unlock(&_pmark_mu);
            }

            sp--;
            uintptr_t hdr_addr = (*stack)[sp].hdr_addr;
            size_t large_words = (*stack)[sp].payload_words;
            header_t hdr_val = __atomic_load_n((const header_t *)hdr_addr, __ATOMIC_RELAXED);
            if (Is_noscan_hdr(hdr_val)) continue;

            const uintptr_t *fields = (const uintptr_t *)(hdr_addr + Header_size);
            if (Has_ptr_mask_hdr(hdr_val)) {
                uint64_t mask = Get_ptr_mask_hdr(hdr_val);
                while (mask != 0) {
                    unsigned i = (unsigned)__builtin_ctzll(mask);
                    mask &= mask - 1;
                    uintptr_t val = fields[i];
                    if (val != 0) {
                        try_mark_ptr_parallel_minor(val, stack, &sp, cap, &nc);
                    }
                }
            } else if (Is_typedesc_hdr(hdr_val)) {
                uint32_t did = Get_typedesc_id_hdr(hdr_val);
                const gc_type_desc_t *desc = gc_get_type_desc(did);
                if (desc != NULL) {
                    size_t payload_words = (large_words != 0) ? large_words : Get_payload_words_hdr(hdr_val);
                    GC_FOR_EACH_TYPEDESC_RANGE(desc, payload_words, 0u, payload_words, idx, {
                        uintptr_t val = fields[idx];
                        if (val != 0) {
                            try_mark_ptr_parallel_minor(val, stack, &sp, cap, &nc);
                        }
                    });
                }
            } else {
                size_t payload_words = (large_words != 0) ? large_words : Get_payload_words_hdr(hdr_val);
                for (size_t i = 0; i < payload_words; i++) {
                    uintptr_t val = fields[i];
                    if (val != 0) {
                        try_mark_ptr_parallel_minor(val, stack, &sp, cap, &nc);
                    }
                }
            }
        }

        sdr_mutex_lock(&_pmark_mu);
        while (_pmark_head == NULL && !_pmark_finished) {
            __atomic_fetch_add(&_pmark_idle_workers, 1u, __ATOMIC_RELAXED);
            if (_pmark_idle_workers == _pmark_total_workers) {
                _pmark_finished = true;
                sdr_cond_broadcast(&_pmark_cv);
                __atomic_fetch_sub(&_pmark_idle_workers, 1u, __ATOMIC_RELAXED);
                break;
            }
            sdr_cond_wait(&_pmark_cv, &_pmark_mu);
            __atomic_fetch_sub(&_pmark_idle_workers, 1u, __ATOMIC_RELAXED);
        }
        if (_pmark_finished && _pmark_head == NULL) {
            sdr_mutex_unlock(&_pmark_mu);
            pmark_minor_nurs_cache_flush(&nc);
            return;
        }
        pmark_packet_t *pkt = _pmark_head;
        _pmark_head = pkt->next;
        if (*cap < pkt->count) {
            size_t ncap = (pkt->count > 2048u) ? pkt->count : 2048u;
            gc_mark_item_t *grown = (gc_mark_item_t *)realloc(*stack, ncap * sizeof(gc_mark_item_t));
            if (grown == NULL) abort();
            *stack = grown;
            *cap = ncap;
        }
        memcpy(*stack, pkt->items, pkt->count * sizeof(gc_mark_item_t));
        sp = pkt->count;
        pmark_release_packet_locked(pkt);
        sdr_mutex_unlock(&_pmark_mu);
    }
}

/* ---- True Concurrent Tri-Color Major Mark Engine ---- */
#define CMARK_NURS_BMAP_MAX_WORDS 1024u /* 8 KiB L1-resident bitset covering up to 16 GiB VA span */
#define CMARK_LOCAL_DEFER_CAP     256u
#define CMARK_DEDUP_SIZE          64u

static int cmp_uintptr_asc(const void *a, const void *b)
{
    uintptr_t ua = *(const uintptr_t *)a;
    uintptr_t ub = *(const uintptr_t *)b;
    return (ua < ub) ? -1 : (ua > ub ? 1 : 0);
}

static int cmp_cmark_chunk_asc(const void *a, const void *b)
{
    uintptr_t ua = ((const cmark_chunk_entry_t *)a)->base;
    uintptr_t ub = ((const cmark_chunk_entry_t *)b)->base;
    return (ua < ub) ? -1 : (ua > ub ? 1 : 0);
}

static int cmp_cmark_large_asc(const void *a, const void *b)
{
    uintptr_t ua = ((const cmark_large_entry_t *)a)->payload_ptr;
    uintptr_t ub = ((const cmark_large_entry_t *)b)->payload_ptr;
    return (ua < ub) ? -1 : (ua > ub ? 1 : 0);
}

static void cmark_free_snapshot_locked(void)
{
    free(_cmark_nurs_bmap);
    _cmark_nurs_bmap = NULL;
    free(_cmark_nurs_sorted);
    _cmark_nurs_sorted = NULL;
    _cmark_nurs_base = 0;
    _cmark_nurs_span = 0;
    _cmark_nurs_count = 0;

    free(_cmark_chunks);
    _cmark_chunks = NULL;
    _cmark_chunk_count = 0;
    _cmark_chunk_min = UINTPTR_MAX;
    _cmark_chunk_max = 0;

    free(_cmark_larges);
    _cmark_larges = NULL;
    _cmark_large_count = 0;
    _cmark_large_min = UINTPTR_MAX;
    _cmark_large_max = 0;

    free(_cmark_type_descs);
    _cmark_type_descs = NULL;
    _cmark_type_desc_count = 0;
}

static bool cmark_build_snapshot_locked(void)
{
    cmark_free_snapshot_locked();
    _cmark_deferred_len = 0;

    /* 1. Snapshot all pre-Initial-Mark nurseries */
    size_t ncnt = 0;
    uintptr_t nlo = UINTPTR_MAX, nhi = 0;
    for (gc_nursery_t *n = _nurseries_head; n != NULL; n = n->next) {
        ncnt++;
        if (n->base < nlo) nlo = n->base;
        if (n->base + GC_NURSERY_SIZE > nhi) nhi = n->base + GC_NURSERY_SIZE;
    }
    _cmark_nurs_count = ncnt;
    if (ncnt > 0) {
        _cmark_nurs_base = nlo;
        _cmark_nurs_span = nhi - nlo;
        size_t bmap_bits = (size_t)(_cmark_nurs_span >> GC_NURSERY_SHIFT);
        size_t bmap_words = (bmap_bits + 63u) >> 6;
        if (bmap_words > 0u && bmap_words <= CMARK_NURS_BMAP_MAX_WORDS) {
            _cmark_nurs_bmap = (uint64_t *)calloc(bmap_words, sizeof(uint64_t));
            if (_cmark_nurs_bmap == NULL) {
                cmark_free_snapshot_locked();
                return false;
            }
            for (gc_nursery_t *n = _nurseries_head; n != NULL; n = n->next) {
                size_t bi = (size_t)((n->base - _cmark_nurs_base) >> GC_NURSERY_SHIFT);
                _cmark_nurs_bmap[bi >> 6] |= (1ULL << (bi & 63u));
            }
        } else {
            _cmark_nurs_sorted = (uintptr_t *)malloc(ncnt * sizeof(uintptr_t));
            if (_cmark_nurs_sorted == NULL) {
                cmark_free_snapshot_locked();
                return false;
            }
            size_t idx = 0;
            for (gc_nursery_t *n = _nurseries_head; n != NULL; n = n->next) {
                _cmark_nurs_sorted[idx++] = n->base;
            }
            qsort(_cmark_nurs_sorted, ncnt, sizeof(uintptr_t), cmp_uintptr_asc);
        }
    }

    /* 2. Snapshot all pre-Initial-Mark chunks & their GC_PAGE_INUSE page masks */
    size_t ccnt = 0;
    for (gc_chunk_t *ch = _chunks_head; ch != NULL; ch = ch->next) ccnt++;
    if (ccnt > 0) {
        _cmark_chunks = (cmark_chunk_entry_t *)malloc(ccnt * sizeof(cmark_chunk_entry_t));
        if (_cmark_chunks == NULL) {
            cmark_free_snapshot_locked();
            return false;
        }
        size_t idx = 0;
        uintptr_t clo = UINTPTR_MAX, chi = 0;
        for (gc_chunk_t *ch = _chunks_head; ch != NULL; ch = ch->next) {
            uint64_t mask[(GC_PAGES_PER_CHUNK + 63u) / 64u];
            memset(mask, 0, sizeof(mask));
            bool any_inuse = false;
            for (size_t i = ch->first_data_page; i < GC_PAGES_PER_CHUNK; i++) {
                if (ch->pages[i].state == GC_PAGE_INUSE) {
                    mask[i >> 6] |= (1ULL << (i & 63u));
                    any_inuse = true;
                }
            }
            if (!any_inuse) continue;
            cmark_chunk_entry_t *e = &_cmark_chunks[idx++];
            e->base = ch->base;
            e->chunk = ch;
            e->first_data_page = (uint16_t)ch->first_data_page;
            memcpy(e->inuse_mask, mask, sizeof(mask));
            if (ch->base < clo) clo = ch->base;
            if (ch->base + GC_CHUNK_SIZE > chi) chi = ch->base + GC_CHUNK_SIZE;
        }
        if (idx > 0) {
            qsort(_cmark_chunks, idx, sizeof(cmark_chunk_entry_t), cmp_cmark_chunk_asc);
            _cmark_chunk_count = idx;
            _cmark_chunk_min = clo;
            _cmark_chunk_max = chi;
        } else {
            free(_cmark_chunks);
            _cmark_chunks = NULL;
        }
    }

    /* 3. Snapshot all pre-Initial-Mark large objects */
    size_t lcnt = 0;
    for (gc_large_t *lo = _large_head; lo != NULL; lo = lo->next) lcnt++;
    if (lcnt > 0) {
        _cmark_larges = (cmark_large_entry_t *)malloc(lcnt * sizeof(cmark_large_entry_t));
        if (_cmark_larges == NULL) {
            cmark_free_snapshot_locked();
            return false;
        }
        size_t idx = 0;
        uintptr_t llo = UINTPTR_MAX, lhi = 0;
        for (gc_large_t *lo = _large_head; lo != NULL; lo = lo->next) {
            _cmark_larges[idx].payload_ptr = lo->payload_ptr;
            _cmark_larges[idx].obj = lo;
            idx++;
            if (lo->payload_ptr < llo) llo = lo->payload_ptr;
            if (lo->payload_ptr > lhi) lhi = lo->payload_ptr;
        }
        qsort(_cmark_larges, lcnt, sizeof(cmark_large_entry_t), cmp_cmark_large_asc);
        _cmark_large_count = lcnt;
        _cmark_large_min = llo;
        _cmark_large_max = lhi;
    }

    /* 4. Snapshot registered type descriptors (immutable while mutators may realloc `_type_descs`) */
    {
        int32_t td_cnt = 0;
        const gc_type_desc_t **snap = gc_aux_snapshot_type_descs_locked(&td_cnt);
        if (td_cnt < 0) {
            cmark_free_snapshot_locked();
            return false;
        }
        _cmark_type_descs = snap;
        _cmark_type_desc_count = (uint32_t)td_cnt;
    }

    return true;
}

static inline gc_nursery_t *find_nursery_conc(uintptr_t addr)
{
    uintptr_t off = addr - _cmark_nurs_base;
    if (__builtin_expect(_cmark_nurs_count == 0 || off >= _cmark_nurs_span, 0)) {
        return NULL;
    }
    if (__builtin_expect(_cmark_nurs_bmap != NULL, 1)) {
        size_t bi = (size_t)(off >> GC_NURSERY_SHIFT);
        if ((_cmark_nurs_bmap[bi >> 6] & (1ULL << (bi & 63u))) == 0) {
            return NULL;
        }
        return (gc_nursery_t *)(addr & ~(uintptr_t)(GC_NURSERY_SIZE - 1u));
    }
    uintptr_t nbase = addr & ~(uintptr_t)(GC_NURSERY_SIZE - 1u);
    size_t lo = 0, hi = _cmark_nurs_count;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        uintptr_t mv = _cmark_nurs_sorted[mid];
        if (mv == nbase) return (gc_nursery_t *)nbase;
        if (mv < nbase) lo = mid + 1u;
        else hi = mid;
    }
    return NULL;
}

static inline const cmark_chunk_entry_t *find_chunk_conc(uintptr_t addr)
{
    if (_cmark_chunk_count == 0 || addr < _cmark_chunk_min || addr >= _cmark_chunk_max) {
        return NULL;
    }
    uintptr_t cbase = addr & ~(uintptr_t)(GC_CHUNK_SIZE - 1u);
    size_t lo = 0, hi = _cmark_chunk_count;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        uintptr_t mv = _cmark_chunks[mid].base;
        if (mv == cbase) return &_cmark_chunks[mid];
        if (mv < cbase) lo = mid + 1u;
        else hi = mid;
    }
    return NULL;
}

static inline gc_large_t *find_large_obj_conc(uintptr_t payload_ptr)
{
    if (_cmark_large_count == 0 || payload_ptr < _cmark_large_min || payload_ptr > _cmark_large_max) {
        return NULL;
    }
    size_t lo = 0, hi = _cmark_large_count;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        uintptr_t mv = _cmark_larges[mid].payload_ptr;
        if (mv == payload_ptr) return _cmark_larges[mid].obj;
        if (mv < payload_ptr) lo = mid + 1u;
        else hi = mid;
    }
    return NULL;
}

static void cmark_flush_deferred_locked(const uintptr_t *buf, size_t count)
{
    if (count == 0) return;
    size_t need = _cmark_deferred_len + count;
    if (need > _cmark_deferred_cap) {
        size_t ncap = (_cmark_deferred_cap == 0) ? 512u : _cmark_deferred_cap;
        while (ncap < need) ncap *= 2u;
        uintptr_t *nb = (uintptr_t *)realloc(_cmark_deferred, ncap * sizeof(uintptr_t));
        if (nb == NULL) abort();
        _cmark_deferred = nb;
        _cmark_deferred_cap = ncap;
    }
    memcpy(_cmark_deferred + _cmark_deferred_len, buf, count * sizeof(uintptr_t));
    _cmark_deferred_len = need;
}

static inline void cmark_local_defer(
    uintptr_t payload_ptr,
    uintptr_t *local_def, size_t *local_def_len,
    uintptr_t *dedup)
{
    size_t h = ((size_t)(payload_ptr >> 3) * 2654435761u) & (CMARK_DEDUP_SIZE - 1u);
    if (dedup[h] == payload_ptr) return;
    dedup[h] = payload_ptr;
    if (__builtin_expect(*local_def_len >= CMARK_LOCAL_DEFER_CAP, 0)) {
        sdr_mutex_lock(&_pmark_mu);
        cmark_flush_deferred_locked(local_def, *local_def_len);
        sdr_mutex_unlock(&_pmark_mu);
        *local_def_len = 0;
    }
    local_def[(*local_def_len)++] = payload_ptr;
}

/* Concurrent tri-color marker: ONLY blackens pre-Initial-Mark noscan objects or exact old
 * objects (`HEADER_OLD_BIT == 1` & exact ptr_mask/typedesc). Pre-existing young scannable
 * objects (`HEADER_OLD_BIT == 0`) and conservative objects are deferred to STW Final Remark
 * without modifying any object header word concurrently with mutators. */
static inline bool try_mark_ptr_conc(
    uintptr_t payload_ptr,
    gc_mark_item_t **stack, size_t *sp, size_t *cap,
    size_t *nurs_bytes, size_t *nurs_objs,
    uintptr_t *local_def, size_t *local_def_len, uintptr_t *dedup)
{
    if (payload_ptr == 0 || (payload_ptr & (WORD_SIZE - 1u)) != 0) {
        return false;
    }

    gc_nursery_t *nurs = find_nursery_conc(payload_ptr);
    if (nurs != NULL) {
        uintptr_t hdr_addr = payload_ptr - Header_size;
        if (hdr_addr < nurs->base + GC_NURSERY_DATA_OFF || hdr_addr >= nurs->base + GC_NURSERY_SIZE) return false;
        size_t slot = (hdr_addr - nurs->base) >> 3;
        size_t widx = slot >> 6;
        uint64_t bit = 1ULL << (slot & 63u);
        if ((nurs->alloc_bits[widx] & bit) == 0) return false;
        if ((__atomic_load_n(&nurs->mark_bits[widx], __ATOMIC_RELAXED) & bit) != 0) return false;

        header_t hdr = __atomic_load_n((const header_t *)hdr_addr, __ATOMIC_RELAXED);
        bool is_ns = (__builtin_expect(nurs->is_noscan, 0) || Is_noscan_hdr(hdr));
        if (!is_ns) {
            bool is_exact = Has_ptr_mask_hdr(hdr) || Is_typedesc_hdr(hdr);
            if ((hdr & HEADER_OLD_BIT) == 0 || !is_exact) {
                if (!is_exact) __atomic_store_n(&_major_saw_conservative, 1, __ATOMIC_RELAXED);
                cmark_local_defer(payload_ptr, local_def, local_def_len, dedup);
                return false;
            }
        }
        if ((__atomic_fetch_or(&nurs->mark_bits[widx], bit, __ATOMIC_RELAXED) & bit) != 0) return false;
        if (__builtin_expect(__atomic_load_n(&nurs->any_marked, __ATOMIC_RELAXED) == 0, 0)) {
            __atomic_store_n(&nurs->any_marked, 1, __ATOMIC_RELAXED);
        }
        uintptr_t nlimit = nurs->base + GC_NURSERY_SIZE;
        size_t obj_bytes = (Get_payload_words_hdr(hdr) + 1u) * WORD_SIZE;
        if (hdr_addr + obj_bytes > nlimit) obj_bytes = nlimit - hdr_addr;
        *nurs_bytes += obj_bytes;
        (*nurs_objs)++;
        if (is_ns) return true;
        __builtin_prefetch((const void *)payload_ptr, 0, 1);
        pmark_local_push(stack, sp, cap, hdr_addr, 0);
        return true;
    }

    const cmark_chunk_entry_t *ce = find_chunk_conc(payload_ptr);
    if (__builtin_expect(ce != NULL, 1)) {
        size_t pidx = (payload_ptr - ce->base) >> GC_PAGE_SHIFT;
        if (pidx < (size_t)ce->first_data_page) return false;
        if ((ce->inuse_mask[pidx >> 6] & (1ULL << (pidx & 63u))) == 0) return false;
        gc_page_t *page = &ce->chunk->pages[pidx];
        uintptr_t hdr_addr = payload_ptr - Header_size;
        if (hdr_addr < page->base) return false;
        size_t off = hdr_addr - page->base;
        size_t slot_sz = page->slot_size;
        size_t slot_idx = fast_slot_index(off, page->size_class);
        if (slot_idx * slot_sz != off) return false;

        size_t widx = slot_idx >> 6;
        uint64_t bit = 1ULL << (slot_idx & 63u);
        if ((page->alloc_bits[widx] & bit) == 0) return false;
        if ((__atomic_load_n(&page->mark_bits[widx], __ATOMIC_RELAXED) & bit) != 0) return false;

        header_t hdr = __atomic_load_n((const header_t *)hdr_addr, __ATOMIC_RELAXED);
        bool is_ns = (page->is_noscan != 0 || Is_noscan_hdr(hdr));
        if (!is_ns) {
            bool is_exact = Has_ptr_mask_hdr(hdr) || Is_typedesc_hdr(hdr);
            if ((hdr & HEADER_OLD_BIT) == 0 || !is_exact) {
                if (!is_exact) __atomic_store_n(&_major_saw_conservative, 1, __ATOMIC_RELAXED);
                cmark_local_defer(payload_ptr, local_def, local_def_len, dedup);
                return false;
            }
        }
        if ((__atomic_fetch_or(&page->mark_bits[widx], bit, __ATOMIC_RELAXED) & bit) != 0) return false;
        if (is_ns) return true;
        __builtin_prefetch((const void *)payload_ptr, 0, 1);
        pmark_local_push(stack, sp, cap, hdr_addr, 0);
        return true;
    }

    gc_large_t *lo = find_large_obj_conc(payload_ptr);
    if (lo != NULL && __atomic_load_n(&lo->marked, __ATOMIC_RELAXED) == 0) {
        uintptr_t hdr_addr = payload_ptr - Header_size;
        header_t hdr = __atomic_load_n((const header_t *)hdr_addr, __ATOMIC_RELAXED);
        bool is_ns = Is_noscan_hdr(hdr);
        if (!is_ns) {
            bool is_exact = Has_ptr_mask_hdr(hdr) || Is_typedesc_hdr(hdr);
            if ((hdr & HEADER_OLD_BIT) == 0 || !is_exact) {
                if (!is_exact) __atomic_store_n(&_major_saw_conservative, 1, __ATOMIC_RELAXED);
                cmark_local_defer(payload_ptr, local_def, local_def_len, dedup);
                return false;
            }
        }
        if (__atomic_exchange_n(&lo->marked, 1u, __ATOMIC_RELAXED) == 0) {
            if (is_ns) return true;
            pmark_local_push(stack, sp, cap, hdr_addr, lo->payload_words);
            return true;
        }
    }
    return false;
}

static void pmark_drain_worker_conc(gc_mark_item_t **stack, size_t *cap)
{
    size_t sp = 0;
    size_t local_nurs_bytes = 0;
    size_t local_nurs_objs = 0;
    size_t local_popped = 0;
    uintptr_t local_def[CMARK_LOCAL_DEFER_CAP];
    size_t local_def_len = 0;
    uintptr_t dedup[CMARK_DEDUP_SIZE];
    memset(dedup, 0, sizeof(dedup));

    for (;;) {
        while (sp > 0) {
            if (__builtin_expect((local_popped & 63u) == 0u, 0)) {
                if (__builtin_expect(__atomic_load_n(&_pmark_slice_stop, __ATOMIC_ACQUIRE) != 0, 0)) {
                    sdr_mutex_lock(&_pmark_mu);
                    if (sp > 0) {
                        pmark_enqueue_items_locked(*stack, sp);
                        sp = 0;
                    }
                    sdr_cond_broadcast(&_pmark_cv);
                    sdr_mutex_unlock(&_pmark_mu);
                    goto conc_worker_exit;
                }
            }

            if (__builtin_expect(sp >= 16u &&
                                 __atomic_load_n(&_pmark_idle_workers, __ATOMIC_RELAXED) > 0, 0)) {
                sdr_mutex_lock(&_pmark_mu);
                if (_pmark_idle_workers > 0 && sp >= 16u) {
                    size_t share = sp >> 1;
                    if (share > PMARK_PACKET_CAP) share = PMARK_PACKET_CAP;
                    if (sp <= 64u) {
                        pmark_enqueue_items_locked(*stack, share);
                        sp -= share;
                        memmove(*stack, *stack + share, sp * sizeof(gc_mark_item_t));
                    } else {
                        sp -= share;
                        pmark_enqueue_items_locked(*stack + sp, share);
                    }
                    sdr_cond_signal(&_pmark_cv);
                }
                sdr_mutex_unlock(&_pmark_mu);
            }

            sp--;
            local_popped++;
            uintptr_t hdr_addr = (*stack)[sp].hdr_addr;
            size_t large_words = (*stack)[sp].payload_words;
            header_t hdr_val = __atomic_load_n((const header_t *)hdr_addr, __ATOMIC_RELAXED);
            if (Is_noscan_hdr(hdr_val)) continue;

            const uintptr_t *fields = (const uintptr_t *)(hdr_addr + Header_size);
            if (Has_ptr_mask_hdr(hdr_val)) {
                uint64_t mask = Get_ptr_mask_hdr(hdr_val);
                while (mask != 0) {
                    unsigned i = (unsigned)__builtin_ctzll(mask);
                    mask &= mask - 1;
                    uintptr_t val = __atomic_load_n(&fields[i], __ATOMIC_RELAXED);
                    if (val != 0) {
                        try_mark_ptr_conc(val, stack, &sp, cap, &local_nurs_bytes, &local_nurs_objs,
                                          local_def, &local_def_len, dedup);
                    }
                }
            } else if (Is_typedesc_hdr(hdr_val)) {
                uint32_t did = Get_typedesc_id_hdr(hdr_val);
                const gc_type_desc_t *desc =
                    (did > 0 && did <= _cmark_type_desc_count && _cmark_type_descs != NULL)
                    ? _cmark_type_descs[did]
                    : NULL;
                if (desc != NULL) {
                    size_t payload_words = (large_words != 0) ? large_words : Get_payload_words_hdr(hdr_val);
                    GC_FOR_EACH_TYPEDESC_RANGE(desc, payload_words, 0u, payload_words, idx, {
                        uintptr_t val = __atomic_load_n(&fields[idx], __ATOMIC_RELAXED);
                        if (val != 0) {
                            try_mark_ptr_conc(val, stack, &sp, cap, &local_nurs_bytes, &local_nurs_objs,
                                              local_def, &local_def_len, dedup);
                        }
                    });
                }
            } else {
                /* Conservative root-direct object: defer scanning to STW Final Remark */
                __atomic_store_n(&_major_saw_conservative, 1, __ATOMIC_RELAXED);
                cmark_local_defer(hdr_addr + Header_size, local_def, &local_def_len, dedup);
            }
        }

        if (__builtin_expect(__atomic_load_n(&_pmark_slice_stop, __ATOMIC_ACQUIRE) != 0, 0)) {
            sdr_mutex_lock(&_pmark_mu);
            sdr_cond_broadcast(&_pmark_cv);
            sdr_mutex_unlock(&_pmark_mu);
            goto conc_worker_exit;
        }

        sdr_mutex_lock(&_pmark_mu);
        while (_pmark_head == NULL && !_pmark_finished &&
               __atomic_load_n(&_pmark_slice_stop, __ATOMIC_ACQUIRE) == 0) {
            __atomic_fetch_add(&_pmark_idle_workers, 1u, __ATOMIC_RELAXED);
            if (_pmark_idle_workers == _pmark_total_workers && _cmark_active_assisters == 0) {
                _pmark_finished = true;
                sdr_cond_broadcast(&_pmark_cv);
                __atomic_fetch_sub(&_pmark_idle_workers, 1u, __ATOMIC_RELAXED);
                break;
            }
            sdr_cond_wait(&_pmark_cv, &_pmark_mu);
            __atomic_fetch_sub(&_pmark_idle_workers, 1u, __ATOMIC_RELAXED);
        }
        if ((_pmark_finished && _pmark_head == NULL) ||
            __atomic_load_n(&_pmark_slice_stop, __ATOMIC_ACQUIRE) != 0) {
            sdr_mutex_unlock(&_pmark_mu);
            goto conc_worker_exit;
        }
        pmark_packet_t *pkt = _pmark_head;
        _pmark_head = pkt->next;
        if (*cap < pkt->count) {
            size_t ncap = (pkt->count > 2048u) ? pkt->count : 2048u;
            gc_mark_item_t *grown = (gc_mark_item_t *)realloc(*stack, ncap * sizeof(gc_mark_item_t));
            if (grown == NULL) abort();
            *stack = grown;
            *cap = ncap;
        }
        memcpy(*stack, pkt->items, pkt->count * sizeof(gc_mark_item_t));
        sp = pkt->count;
        pmark_release_packet_locked(pkt);
        sdr_mutex_unlock(&_pmark_mu);
    }

conc_worker_exit:
    if (local_def_len > 0) {
        sdr_mutex_lock(&_pmark_mu);
        cmark_flush_deferred_locked(local_def, local_def_len);
        sdr_mutex_unlock(&_pmark_mu);
    }
    if (local_nurs_objs > 0u) {
        __atomic_fetch_add(&_major_marked_nursery_bytes, local_nurs_bytes, __ATOMIC_RELAXED);
        __atomic_fetch_add(&_major_marked_nursery_objs, local_nurs_objs, __ATOMIC_RELAXED);
    }
}

/* Lock-free concurrent mark assist called by an allocating mutator OUTSIDE `_gc_mu` and
 * OUTSIDE STW so fast allocators pace smoothly with background mark workers. When `until_done`
 * is true (allocation budget reached), assists in parallel until concurrent marking finishes
 * (`_conc_mark_done != 0`) or another thread requests STW. */
static void cmark_assist_unlocked(bool until_done, size_t work_limit)
{
    size_t cap = 512u;
    gc_mark_item_t *stack = NULL;
    uintptr_t local_def[CMARK_LOCAL_DEFER_CAP];
    uintptr_t dedup[CMARK_DEDUP_SIZE];
    memset(dedup, 0, sizeof(dedup));
    size_t total_nurs_bytes = 0;
    size_t total_nurs_objs = 0;

    for (;;) {
        if (__atomic_load_n(&_conc_mark_done, __ATOMIC_ACQUIRE) != 0 ||
            __atomic_load_n(&__sdr_gc_stw_requested, __ATOMIC_ACQUIRE) != 0 ||
            __atomic_load_n(&_pmark_slice_stop, __ATOMIC_ACQUIRE) != 0) {
            break;
        }

        sdr_mutex_lock(&_pmark_mu);
        bool running = _conc_mark_running;
        if (!running) {
            sdr_mutex_unlock(&_pmark_mu);
            break;
        }
        if (_pmark_finished || _pmark_head == NULL) {
            sdr_mutex_unlock(&_pmark_mu);
            if (!until_done) break;
            gc_thread_yield();
            continue;
        }
        pmark_packet_t *pkt = _pmark_head;
        _pmark_head = pkt->next;
        _cmark_active_assisters++;
        sdr_mutex_unlock(&_pmark_mu);

        if (stack == NULL || cap < pkt->count) {
            size_t ncap = (pkt->count > cap) ? pkt->count : cap;
            gc_mark_item_t *nb = (gc_mark_item_t *)realloc(stack, ncap * sizeof(gc_mark_item_t));
            if (nb == NULL) {
                sdr_mutex_lock(&_pmark_mu);
                pkt->next = _pmark_head;
                _pmark_head = pkt;
                _cmark_active_assisters--;
                if (_cmark_active_assisters == 0 && !_conc_mark_running) {
                    sdr_cond_signal(&_pmark_done_cv);
                }
                sdr_cond_broadcast(&_pmark_cv);
                sdr_mutex_unlock(&_pmark_mu);
                break;
            }
            stack = nb;
            cap = ncap;
        }
        memcpy(stack, pkt->items, pkt->count * sizeof(gc_mark_item_t));
        size_t sp = pkt->count;
        sdr_mutex_lock(&_pmark_mu);
        pmark_release_packet_locked(pkt);
        sdr_mutex_unlock(&_pmark_mu);

        size_t work_done = 0;
        size_t local_def_len = 0;

        while (sp > 0 && work_done < work_limit) {
            if (__builtin_expect((work_done & 63u) == 0u, 0)) {
                if (__atomic_load_n(&_pmark_slice_stop, __ATOMIC_ACQUIRE) != 0 ||
                    __atomic_load_n(&__sdr_gc_stw_requested, __ATOMIC_ACQUIRE) != 0) {
                    __atomic_fetch_add(&_cmark_assist_stw_yields, 1u, __ATOMIC_RELAXED);
                    break;
                }
            }
            if (__builtin_expect(until_done && sp >= 16u &&
                                 __atomic_load_n(&_pmark_idle_workers, __ATOMIC_RELAXED) > 0, 0)) {
                sdr_mutex_lock(&_pmark_mu);
                if (_pmark_idle_workers > 0 && sp >= 16u) {
                    size_t share = sp >> 1;
                    if (share > PMARK_PACKET_CAP) share = PMARK_PACKET_CAP;
                    sp -= share;
                    pmark_enqueue_items_locked(stack + sp, share);
                    sdr_cond_signal(&_pmark_cv);
                }
                sdr_mutex_unlock(&_pmark_mu);
            }
            sp--;
            work_done++;
            uintptr_t hdr_addr = stack[sp].hdr_addr;
            size_t large_words = stack[sp].payload_words;
            header_t hdr_val = __atomic_load_n((const header_t *)hdr_addr, __ATOMIC_RELAXED);
            if (Is_noscan_hdr(hdr_val)) continue;

            const uintptr_t *fields = (const uintptr_t *)(hdr_addr + Header_size);
            if (Has_ptr_mask_hdr(hdr_val)) {
                uint64_t mask = Get_ptr_mask_hdr(hdr_val);
                while (mask != 0) {
                    unsigned i = (unsigned)__builtin_ctzll(mask);
                    mask &= mask - 1;
                    uintptr_t val = __atomic_load_n(&fields[i], __ATOMIC_RELAXED);
                    if (val != 0) {
                        try_mark_ptr_conc(val, &stack, &sp, &cap, &total_nurs_bytes, &total_nurs_objs,
                                          local_def, &local_def_len, dedup);
                    }
                }
            } else if (Is_typedesc_hdr(hdr_val)) {
                uint32_t did = Get_typedesc_id_hdr(hdr_val);
                const gc_type_desc_t *desc =
                    (did > 0 && did <= _cmark_type_desc_count && _cmark_type_descs != NULL)
                    ? _cmark_type_descs[did]
                    : NULL;
                if (desc != NULL) {
                    size_t payload_words = (large_words != 0) ? large_words : Get_payload_words_hdr(hdr_val);
                    GC_FOR_EACH_TYPEDESC_RANGE(desc, payload_words, 0u, payload_words, idx, {
                        uintptr_t val = __atomic_load_n(&fields[idx], __ATOMIC_RELAXED);
                        if (val != 0) {
                            try_mark_ptr_conc(val, &stack, &sp, &cap, &total_nurs_bytes, &total_nurs_objs,
                                              local_def, &local_def_len, dedup);
                        }
                    });
                }
            } else {
                __atomic_store_n(&_major_saw_conservative, 1, __ATOMIC_RELAXED);
                cmark_local_defer(hdr_addr + Header_size, local_def, &local_def_len, dedup);
            }
        }

        sdr_mutex_lock(&_pmark_mu);
        if (sp > 0) {
            pmark_enqueue_items_locked(stack, sp);
        }
        if (local_def_len > 0) {
            cmark_flush_deferred_locked(local_def, local_def_len);
        }
        _cmark_active_assisters--;
        if (_cmark_active_assisters == 0 && !_conc_mark_running) {
            sdr_cond_signal(&_pmark_done_cv);
        }
        if (_pmark_head != NULL) {
            sdr_cond_broadcast(&_pmark_cv);
        } else if (_pmark_idle_workers == _pmark_total_workers && _cmark_active_assisters == 0) {
            _pmark_finished = true;
            sdr_cond_broadcast(&_pmark_cv);
        }
        sdr_mutex_unlock(&_pmark_mu);

        if (!until_done) break;
    }

    if (total_nurs_objs > 0u) {
        __atomic_fetch_add(&_major_marked_nursery_bytes, total_nurs_bytes, __ATOMIC_RELAXED);
        __atomic_fetch_add(&_major_marked_nursery_objs, total_nurs_objs, __ATOMIC_RELAXED);
    }
    free(stack);
}

static void cmark_start_workers_locked(void)
{
    sdr_mutex_lock(&_pmark_mu);
    _pwork_mode = PWORK_CONC_MARK;
    _pmark_finished = false;
    _pmark_idle_workers = 0;
    _pmark_workers_done = 0;
    _cmark_active_assisters = 0;
    _pmark_total_workers = _pmark_worker_count;
    _pmark_slice_deadline_ns = 0;
    _pmark_slice_obj_limit = 0;
    _pmark_slice_obj_done = 0;
    __atomic_store_n(&_pmark_slice_stop, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&_conc_mark_done, 0, __ATOMIC_RELEASE);
    _conc_mark_running = true;
    _pmark_epoch++;
    sdr_cond_broadcast(&_pmark_start_cv);
    sdr_mutex_unlock(&_pmark_mu);
}

static void cmark_stop_and_join_locked(void)
{
    if (!_conc_mark_running) return;
    sdr_mutex_lock(&_pmark_mu);
    _conc_mark_running = false;
    __atomic_store_n(&_pmark_slice_stop, 1, __ATOMIC_RELEASE);
    sdr_cond_broadcast(&_pmark_cv);
    while (_pmark_workers_done < _pmark_worker_count || _cmark_active_assisters > 0) {
        sdr_cond_wait(&_pmark_done_cv, &_pmark_mu);
    }
    __atomic_store_n(&_pmark_slice_stop, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&_conc_mark_done, 0, __ATOMIC_RELEASE);
    sdr_mutex_unlock(&_pmark_mu);
}

static void gc_atexit_shutdown(void)
{
    sdr_conc_on_shutdown();
    sdr_mutex_lock(&_gc_mu);
    _gc_shutting_down = true;
    if (_conc_mark_running || _inc_mark_active) {
        if (_conc_mark_running) {
            cmark_stop_and_join_locked();
            cmark_free_snapshot_locked();
        }
        pmark_clear_queue_locked();
        _cmark_deferred_len = 0;
        /* Initial Mark cleared mark_bits across INUSE pages and retired nurseries.
         * Never expose incomplete mark_bits to lazy-sweep paths if later atexit
         * handlers or daemon threads allocate during process teardown. */
        for (size_t b = 0; b < GC_SLAB_BUCKETS; b++) {
            while (_unswept_pages[b] != NULL) {
                gc_page_t *p = page_list_pop(&_unswept_pages[b]);
                page_list_push(&_full_pages[b], p, PAGE_LIST_FULL);
            }
        }
        gc_nursery_t **unswept_lists[2] = {&_unswept_nurseries_low, &_unswept_nurseries_high};
        for (size_t li = 0; li < 2; li++) {
            while (*unswept_lists[li] != NULL) {
                gc_nursery_t *n = *unswept_lists[li];
                *unswept_lists[li] = n->recycle_next;
                n->recycle_next = NULL;
                n->needs_sweep = false;
                n->recyclable = false;
            }
        }
        _unswept_nursery_exact_bytes = 0;
        _unswept_nursery_retired_bytes = 0;
        /* Mark bits remain incomplete until a full synchronous Major GC rebuilds them:
         * keep write barriers using alloc_bits and force the next GC (if any) to be Major. */
        __atomic_store_n(&_gc_mark_bits_dirty, 1, __ATOMIC_RELEASE);
        _inc_mark_active = false;
        _inc_cycle_slices = 0;
        _inc_alloc_bytes_in_cycle = 0;
    }
    sdr_mutex_unlock(&_gc_mu);
}

static void pnurs_sweep_worker(void);
static void pnurs_count_worker(void);
static void pnurs_minor_sweep_worker(void);
static void pevac_fixup_nurseries_worker(void);

static void *pmark_worker_thread_main(void *arg)
{
    (void)arg;
    uint64_t seen_epoch = 0;
    size_t cap = 2048u;
    gc_mark_item_t *stack = (gc_mark_item_t *)malloc(cap * sizeof(gc_mark_item_t));
    if (stack == NULL) abort();

    for (;;) {
        sdr_mutex_lock(&_pmark_mu);
        while (_pmark_epoch == seen_epoch) {
            sdr_cond_wait(&_pmark_start_cv, &_pmark_mu);
        }
        seen_epoch = _pmark_epoch;
        pwork_mode_t mode = _pwork_mode;
        sdr_mutex_unlock(&_pmark_mu);

        if (mode == PWORK_MARK) {
            pmark_drain_worker(&stack, &cap);
        } else if (mode == PWORK_CONC_MARK) {
            pmark_drain_worker_conc(&stack, &cap);
        } else if (mode == PWORK_MARK_MINOR) {
            pmark_drain_worker_minor(&stack, &cap);
        } else if (mode == PWORK_NURSERY_COUNT) {
            pnurs_count_worker();
        } else if (mode == PWORK_NURSERY_MINOR_SWEEP) {
            pnurs_minor_sweep_worker();
        } else if (mode == PWORK_EVAC_FIXUP_NURSERIES) {
            pevac_fixup_nurseries_worker();
        } else {
            pnurs_sweep_worker();
        }

        sdr_mutex_lock(&_pmark_mu);
        _pmark_workers_done++;
        if (_pmark_workers_done == _pmark_worker_count) {
            if (mode == PWORK_CONC_MARK &&
                _pmark_finished &&
                _pmark_head == NULL &&
                _cmark_active_assisters == 0 &&
                __atomic_load_n(&_pmark_slice_stop, __ATOMIC_ACQUIRE) == 0) {
                __atomic_store_n(&_conc_mark_done, 1, __ATOMIC_RELEASE);
            }
            sdr_cond_signal(&_pmark_done_cv);
        }
        sdr_mutex_unlock(&_pmark_mu);
    }
    return NULL;
}

static void pmark_ensure_pool_locked(void)
{
    if (_pmark_pool_inited) return;
    _pmark_pool_inited = true;

    size_t want = _pmark_configured_threads;
    if (want == 0) {
        int32_t ncpu = sdr_conc_num_cpu();
        want = (ncpu > 1) ? (size_t)ncpu : 1u;
        if (want > PMARK_MAX_WORKERS) want = PMARK_MAX_WORKERS;
    }
    if (want <= 1u) {
        _pmark_worker_count = 0;
        _pmark_total_workers = 1u;
        return;
    }

    size_t spawned = 0;
    for (size_t i = 0; i < want - 1u; i++) {
        sdr_thread_t thr;
        if (sdr_thread_create(&thr, pmark_worker_thread_main, NULL, true) == 0) {
            spawned++;
        }
    }
    _pmark_worker_count = spawned;
    _pmark_total_workers = spawned + 1u;
}

static bool pmark_run_slice_locked(bool use_workers, uint64_t deadline_ns, size_t obj_limit)
{
    static gc_mark_item_t *collector_stack = NULL;
    static size_t collector_cap = 0;

    sdr_mutex_lock(&_pmark_mu);
    if (_pmark_head == NULL) {
        sdr_mutex_unlock(&_pmark_mu);
        return true;
    }
    bool spawn = (use_workers && _pmark_worker_count > 0);
    _pwork_mode = PWORK_MARK;
    _pmark_finished = false;
    _pmark_idle_workers = 0;
    _pmark_workers_done = 0;
    _pmark_total_workers = spawn ? (_pmark_worker_count + 1u) : 1u;
    _pmark_slice_deadline_ns = deadline_ns;
    _pmark_slice_obj_limit = obj_limit;
    _pmark_slice_obj_done = 0;
    __atomic_store_n(&_pmark_slice_stop, 0, __ATOMIC_RELAXED);
    if (spawn) {
        _pmark_epoch++;
        sdr_cond_broadcast(&_pmark_start_cv);
    }
    sdr_mutex_unlock(&_pmark_mu);

    pmark_drain_worker(&collector_stack, &collector_cap);

    sdr_mutex_lock(&_pmark_mu);
    if (spawn) {
        while (_pmark_workers_done < _pmark_worker_count) {
            sdr_cond_wait(&_pmark_done_cv, &_pmark_mu);
        }
    }
    _pmark_slice_deadline_ns = 0;
    _pmark_slice_obj_limit = 0;
    __atomic_store_n(&_pmark_slice_stop, 0, __ATOMIC_RELAXED);
    bool empty = (_pmark_head == NULL);
    sdr_mutex_unlock(&_pmark_mu);
    return empty;
}

static void pmark_run_parallel_drain_locked(void)
{
    (void)pmark_run_slice_locked(true, 0u, 0u);
}

static void pmark_run_parallel_minor_drain_locked(void)
{
    static gc_mark_item_t *minor_collector_stack = NULL;
    static size_t minor_collector_cap = 0;

    sdr_mutex_lock(&_pmark_mu);
    if (_pmark_head == NULL) {
        sdr_mutex_unlock(&_pmark_mu);
        return;
    }
    bool spawn = (_pmark_worker_count > 0);
    _pwork_mode = PWORK_MARK_MINOR;
    _pmark_finished = false;
    _pmark_idle_workers = 0;
    _pmark_workers_done = 0;
    _pmark_total_workers = spawn ? (_pmark_worker_count + 1u) : 1u;
    if (spawn) {
        _parallel_minor_mark_count++;
        _pmark_epoch++;
        sdr_cond_broadcast(&_pmark_start_cv);
    }
    sdr_mutex_unlock(&_pmark_mu);

    pmark_drain_worker_minor(&minor_collector_stack, &minor_collector_cap);

    if (spawn) {
        sdr_mutex_lock(&_pmark_mu);
        while (_pmark_workers_done < _pmark_worker_count) {
            sdr_cond_wait(&_pmark_done_cv, &_pmark_mu);
        }
        sdr_mutex_unlock(&_pmark_mu);
    }
}

static void pmark_run_parallel_nursery_work_locked(pwork_mode_t mode)
{
    if (mode == PWORK_NURSERY_MINOR_SWEEP) {
        _parallel_minor_sweep_count++;
    }
    sdr_mutex_lock(&_pmark_mu);
    _pwork_mode = mode;
    _pnurs_cursor = 0;
    _pmark_workers_done = 0;
    _pmark_epoch++;
    sdr_cond_broadcast(&_pmark_start_cv);
    sdr_mutex_unlock(&_pmark_mu);

    if (mode == PWORK_NURSERY_COUNT) {
        pnurs_count_worker();
    } else if (mode == PWORK_NURSERY_MINOR_SWEEP) {
        pnurs_minor_sweep_worker();
    } else if (mode == PWORK_EVAC_FIXUP_NURSERIES) {
        pevac_fixup_nurseries_worker();
    } else {
        pnurs_sweep_worker();
    }

    sdr_mutex_lock(&_pmark_mu);
    while (_pmark_workers_done < _pmark_worker_count) {
        sdr_cond_wait(&_pmark_done_cv, &_pmark_mu);
    }
    sdr_mutex_unlock(&_pmark_mu);
}

static void pmark_run_parallel_nursery_sweep_locked(void)
{
    pmark_run_parallel_nursery_work_locked(PWORK_NURSERY_SWEEP);
}

static void pmark_run_parallel_nursery_count_locked(void)
{
    pmark_run_parallel_nursery_work_locked(PWORK_NURSERY_COUNT);
}

static inline void scan_typedesc_push(
    const gc_type_desc_t *desc, const uintptr_t *fields, size_t payload_words, size_t *sp)
{
    GC_FOR_EACH_TYPEDESC_RANGE(desc, payload_words, 0u, payload_words, idx, {
        uintptr_t val = fields[idx];
        if (val != 0) {
            try_mark_ptr_push(val, sp);
        }
    });
}

static inline void scan_fields_push(
    header_t hdr_val, const uintptr_t *fields, size_t payload_words, size_t *sp)
{
    if (Has_ptr_mask_hdr(hdr_val)) {
        uint64_t mask = Get_ptr_mask_hdr(hdr_val);
        while (mask != 0) {
            unsigned i = (unsigned)__builtin_ctzll(mask);
            mask &= mask - 1;
            uintptr_t val = fields[i];
            if (val != 0) {
                try_mark_ptr_push(val, sp);
            }
        }
    } else if (Is_typedesc_hdr(hdr_val)) {
        uint32_t did = Get_typedesc_id_hdr(hdr_val);
        const gc_type_desc_t *desc = gc_get_type_desc(did);
        if (desc != NULL) {
            scan_typedesc_push(desc, fields, payload_words, sp);
        }
    } else {
        if (!_gc_minor_in_progress) {
            __atomic_store_n(&_major_saw_conservative, 1, __ATOMIC_RELAXED);
        }
        for (size_t i = 0; i < payload_words; i++) {
            uintptr_t val = fields[i];
            if (val != 0) {
                if (!_gc_minor_in_progress) pin_nursery_for_ptr(val);
                try_mark_ptr_push(val, sp);
            }
        }
    }
}

static void drain_mark_stack(size_t *sp)
{
    if (__builtin_expect(_pmark_parallel_active, 0)) {
        if (*sp > 0) {
            sdr_mutex_lock(&_pmark_mu);
            pmark_enqueue_items_locked(_mark_stack, *sp);
            sdr_mutex_unlock(&_pmark_mu);
            *sp = 0;
        }
        return;
    }
    while (*sp > 0) {
        (*sp)--;
        uintptr_t hdr_addr = _mark_stack[*sp].hdr_addr;
        size_t large_words = _mark_stack[*sp].payload_words;
        header_t hdr_val = *(const header_t *)hdr_addr;
        if (Is_noscan_hdr(hdr_val)) continue;

        const uintptr_t *fields = (const uintptr_t *)(hdr_addr + Header_size);
        size_t payload_words = (large_words != 0) ? large_words : Get_payload_words_hdr(hdr_val);
        scan_fields_push(hdr_val, fields, payload_words, sp);
    }
}

static bool mark_candidate_ptr(uintptr_t payload_ptr)
{
    size_t sp = 0;
    bool newly = try_mark_ptr_push(payload_ptr, &sp);
    if (sp > 0) {
        drain_mark_stack(&sp);
    }
    return newly;
}

static void scan_object_children_only(uintptr_t payload_ptr)
{
    uintptr_t hdr_addr = payload_ptr - Header_size;
    header_t hdr_val = *(const header_t *)hdr_addr;
    if (Is_noscan_hdr(hdr_val)) return;

    size_t sp = 0;
    const uintptr_t *fields = (const uintptr_t *)payload_ptr;
    if (Is_large_card_hdr(hdr_val)) {
        gc_large_t *lo = (gc_large_t *)(payload_ptr - GC_LARGE_HDR_OFFSET);
        size_t payload_words = lo->payload_words;
        const gc_type_desc_t *tdesc = NULL;
        if (Is_typedesc_hdr(hdr_val)) {
            uint32_t did = Get_typedesc_id_hdr(hdr_val);
            tdesc = gc_get_type_desc(did);
        }
        if (lo->card_all_dirty || lo->cards == NULL) {
            lo->card_all_dirty = 0;
            lo->card_queued = 0;
            if (lo->cards != NULL) memset(lo->cards, 0, lo->card_count);
            if (tdesc != NULL) {
                scan_typedesc_push(tdesc, fields, payload_words, &sp);
            } else {
                if (!_gc_minor_in_progress) {
                    __atomic_store_n(&_major_saw_conservative, 1, __ATOMIC_RELAXED);
                }
                for (size_t i = 0; i < payload_words; i++) {
                    uintptr_t val = fields[i];
                    if (val != 0) {
                        if (!_gc_minor_in_progress) pin_nursery_for_ptr(val);
                        try_mark_ptr_push(val, &sp);
                    }
                }
            }
        } else {
            lo->card_queued = 0;
            size_t ccnt = lo->card_count;
            uint8_t *cards = lo->cards;
            for (size_t c = 0; c < ccnt; c++) {
                if (cards[c] == 0) continue;
                cards[c] = 0;
                size_t wstart = c * GC_CARD_WORDS;
                if (wstart >= payload_words) break;
                if (tdesc != NULL) {
                    size_t wend = wstart + GC_CARD_WORDS;
                    GC_FOR_EACH_TYPEDESC_RANGE(tdesc, payload_words, wstart, wend, idx, {
                        uintptr_t val = fields[idx];
                        if (val != 0) try_mark_ptr_push(val, &sp);
                    });
                } else {
                    if (!_gc_minor_in_progress) {
                        __atomic_store_n(&_major_saw_conservative, 1, __ATOMIC_RELAXED);
                    }
                    size_t wend = wstart + GC_CARD_WORDS;
                    if (wend > payload_words) wend = payload_words;
                    for (size_t i = wstart; i < wend; i++) {
                        uintptr_t val = fields[i];
                        if (val != 0) {
                            if (!_gc_minor_in_progress) pin_nursery_for_ptr(val);
                            try_mark_ptr_push(val, &sp);
                        }
                    }
                }
            }
        }
    } else {
        size_t payload_words = 0;
        if (!Has_ptr_mask_hdr(hdr_val)) {
            gc_large_t *lo = find_large_obj(payload_ptr);
            payload_words = (lo != NULL) ? lo->payload_words : Get_payload_words_hdr(hdr_val);
        }
        scan_fields_push(hdr_val, fields, payload_words, &sp);
    }
    if (sp > 0) {
        drain_mark_stack(&sp);
    }
}

bool gc_is_obj_marked(const void *payload_ptr)
{
    uintptr_t addr = (uintptr_t)payload_ptr;
    if (addr == 0 || (addr & (WORD_SIZE - 1)) != 0) return false;

    gc_nursery_t *nurs = find_nursery(addr);
    if (nurs != NULL) {
        uintptr_t hdr_addr = addr - Header_size;
        if (hdr_addr < nurs->base + GC_NURSERY_DATA_OFF || hdr_addr >= nurs->base + GC_NURSERY_SIZE) return false;
        size_t slot = (hdr_addr - nurs->base) >> 3;
        return (nurs->mark_bits[slot >> 6] & (1ULL << (slot & 63u))) != 0;
    }

    gc_chunk_t *chunk = find_chunk(addr);
    if (chunk != NULL) {
        size_t pidx = (addr - chunk->base) >> GC_PAGE_SHIFT;
        if (pidx < chunk->first_data_page) return false;
        gc_page_t *page = &chunk->pages[pidx];
        if (page->state != GC_PAGE_INUSE) return false;
        uintptr_t hdr_addr = addr - Header_size;
        if (hdr_addr < page->base) return false;
        size_t off = hdr_addr - page->base;
        size_t slot_idx = off / page->slot_size;
        if (slot_idx * page->slot_size != off) return false;
        return (page->mark_bits[slot_idx >> 6] & (1ULL << (slot_idx & 63u))) != 0;
    }

    gc_large_t *lo = find_large_obj(addr);
    return (lo != NULL) ? lo->marked : false;
}

bool gc_mark_ptr(const void *payload_ptr)
{
    if (!_gc_minor_in_progress) {
        pin_nursery_for_ptr((uintptr_t)payload_ptr);
    }
    return mark_candidate_ptr((uintptr_t)payload_ptr);
}

GC_NO_SANITIZE_STACK static uintptr_t load_raw_stack_word(uintptr_t addr)
{
    return *(const uintptr_t *)addr;
}

/* Mark a conservative stack/register root candidate, recognizing both exact base pointers
 * and interior pointers (e.g. ARM64 post-indexed `ldr w1, [x20], #8` or byte-cursor GEPs
 * hoisted across a GC allocation safepoint by LLVM -O1/-O2). */
static bool try_mark_root_ptr_push(uintptr_t candidate, size_t *sp)
{
    if (candidate == 0) {
        return false;
    }

    gc_nursery_t *nurs = find_nursery(candidate);
    if (nurs != NULL) {
        if (__builtin_expect(_gc_minor_in_progress && nurs->needs_sweep, 0)) return false;
        if (candidate < nurs->base + GC_NURSERY_DATA_OFF || candidate >= nurs->base + GC_NURSERY_SIZE) return false;
        if (!_gc_minor_in_progress) {
            /* Conservative stack/register root (exact or interior): pin entire nursery before mark_bits check */
            nurs->pinned = 1;
        }
        uintptr_t hdr_addr = 0;
        size_t slot = 0;
        if ((candidate & (WORD_SIZE - 1)) == 0 && candidate >= nurs->base + GC_NURSERY_DATA_OFF + Header_size) {
            uintptr_t exact_hdr = candidate - Header_size;
            size_t exact_slot = (exact_hdr - nurs->base) >> 3;
            if ((nurs->alloc_bits[exact_slot >> 6] & (1ULL << (exact_slot & 63u))) != 0) {
                hdr_addr = exact_hdr;
                slot = exact_slot;
            }
        }
        if (hdr_addr == 0) {
            size_t cand_slot = (candidate - nurs->base) >> 3;
            size_t widx = cand_slot >> 6;
            unsigned bitpos = (unsigned)(cand_slot & 63u);
            uint64_t lo_mask = (bitpos == 63u) ? ~0ULL : ((1ULL << (bitpos + 1u)) - 1ULL);
            uint64_t m = nurs->alloc_bits[widx] & lo_mask;
            size_t prev_slot;
            if (m != 0) {
                prev_slot = (widx << 6) + (63u - (unsigned)__builtin_clzll(m));
            } else if (widx > GC_NURSERY_FIRST_BMAP_WORD && nurs->alloc_bits[widx - 1u] != 0) {
                prev_slot = ((widx - 1u) << 6) + (63u - (unsigned)__builtin_clzll(nurs->alloc_bits[widx - 1u]));
            } else {
                return false;
            }
            uintptr_t prev_hdr = nurs->base + (prev_slot << 3);
            header_t hdr = __atomic_load_n((const header_t *)prev_hdr, __ATOMIC_RELAXED);
            size_t obj_bytes = (Get_payload_words_hdr(hdr) + 1u) * WORD_SIZE;
            if (candidate >= prev_hdr + obj_bytes) return false;
            hdr_addr = prev_hdr;
            slot = prev_slot;
        }
        size_t widx = slot >> 6;
        uint64_t bit = 1ULL << (slot & 63u);
        if ((nurs->mark_bits[widx] & bit) != 0) return false;
        nurs->mark_bits[widx] |= bit;
        if (__builtin_expect(!nurs->any_marked, 0)) nurs->any_marked = 1;
        if (_gc_minor_in_progress) {
            header_t hdr = __atomic_load_n((const header_t *)hdr_addr, __ATOMIC_RELAXED);
            nursery_record_minor_mark(nurs, hdr_addr, hdr);
            if (__builtin_expect(!nurs->is_noscan && !Is_noscan_hdr(hdr), 1)) {
                if ((hdr & HEADER_OLD_BIT) == 0) {
                    __atomic_store_n((header_t *)hdr_addr, hdr | HEADER_OLD_BIT, __ATOMIC_RELAXED);
                }
                __builtin_prefetch((const void *)(hdr_addr + Header_size), 0, 1);
                mark_stack_push(hdr_addr, 0, sp);
            }
        } else {
            header_t *hp = (header_t *)hdr_addr;
            header_t hdr = __atomic_load_n(hp, __ATOMIC_RELAXED);
            uintptr_t nlimit = nurs->base + GC_NURSERY_SIZE;
            size_t obj_bytes = (Get_payload_words_hdr(hdr) + 1u) * WORD_SIZE;
            if (hdr_addr + obj_bytes > nlimit) obj_bytes = nlimit - hdr_addr;
            _major_marked_nursery_bytes += obj_bytes;
            _major_marked_nursery_objs++;
            if (__builtin_expect(!nurs->is_noscan && !Is_noscan_hdr(hdr), 1)) {
                if ((hdr & HEADER_OLD_BIT) == 0) {
                    __atomic_store_n(hp, hdr | HEADER_OLD_BIT, __ATOMIC_RELAXED);
                }
                __builtin_prefetch((const void *)(hdr_addr + Header_size), 0, 1);
                mark_stack_push(hdr_addr, 0, sp);
            }
        }
        return true;
    }

    gc_chunk_t *chunk = find_chunk(candidate);
    if (chunk != NULL) {
        size_t pidx = (candidate - chunk->base) >> GC_PAGE_SHIFT;
        if (pidx < chunk->first_data_page) return false;
        gc_page_t *page = &chunk->pages[pidx];
        if (page->state != GC_PAGE_INUSE || candidate < page->base) return false;
        size_t off = candidate - page->base;
        size_t slot_sz = page->slot_size;
        size_t slot_idx = fast_slot_index(off, page->size_class);
        if (slot_idx >= page->num_slots) return false;
        size_t widx = slot_idx >> 6;
        uint64_t bit = 1ULL << (slot_idx & 63u);
        if ((page->alloc_bits[widx] & bit) == 0) return false;
        if ((page->mark_bits[widx] & bit) != 0) return false;

        page->mark_bits[widx] |= bit;
        if (!page->is_noscan) {
            mark_header_and_push(page->base + slot_idx * slot_sz, 0, true, sp);
        }
        return true;
    }

    if (_large_count > 0 && candidate >= _min_large_addr && candidate < _max_large_addr) {
        gc_large_t *lo = ((candidate & (WORD_SIZE - 1)) == 0) ? find_large_obj(candidate) : NULL;
        if (lo == NULL) {
            lo = find_large_obj_interior_locked(candidate);
        }
        if (lo != NULL && !lo->marked) {
            lo->marked = true;
            mark_header_and_push(lo->payload_ptr - Header_size, lo->payload_words, false, sp);
            return true;
        }
    }

    return false;
}

static void mark_stack_range(uintptr_t sp_low, uintptr_t sp_high)
{
    size_t sp = 0;
    uintptr_t cur = sp_low & ~(uintptr_t)(WORD_SIZE - 1);
    for (; cur <= sp_high; cur += WORD_SIZE) {
        uintptr_t candidate = load_raw_stack_word(cur);
        if (candidate != 0) {
            try_mark_root_ptr_push(candidate, &sp);
        }
    }
    if (sp > 0) {
        drain_mark_stack(&sp);
    }
}

/* ---- Stop-The-World Collection (Sticky Minor GC or Full Major GC + Lazy Sweep) ---- */
static void mark_scoped_ptr_arrays(gc_scoped_ptr_array *array, bool is_major)
{
    for (; array != NULL; array = array->next) {
        header_t state = __atomic_load_n(&array->barrier_word, __ATOMIC_RELAXED);
        if (!is_major && (state & (HEADER_OLD_BIT | HEADER_REMEMBERED_BIT)) == HEADER_OLD_BIT) {
            continue;
        }
        size_t sp = 0;
        const size_t length = (size_t)array->payload[0];
        const size_t stride = array->stride;
        const unsigned char *element = (const unsigned char *)(array->payload + 1);
        if (array->offsets == NULL) {
            for (size_t i = 0; i < length; i++, element += stride) {
                uintptr_t value;
                memcpy(&value, element, sizeof(value));
                if (value != 0) try_mark_ptr_push(value, &sp);
            }
        } else {
            for (size_t i = 0; i < length; i++, element += stride) {
                for (size_t slot = 0; slot < array->slot_count; slot++) {
                    uintptr_t value;
                    memcpy(&value, element + array->offsets[slot], sizeof(value));
                    if (value != 0) try_mark_ptr_push(value, &sp);
                }
            }
        }
        drain_mark_stack(&sp);
        __atomic_store_n(&array->barrier_word, SCOPED_PTR_ARRAY_HEADER | HEADER_OLD_BIT, __ATOMIC_RELAXED);
    }
}

static void mark_scanned_regions(sdr_scanned_region_t *region, bool is_major)
{
    for (; region != NULL; region = region->next) {
        size_t sp = 0;
        for (sdr_scanned_region_slab *slab = region->head; slab != NULL; slab = slab->next) {
            size_t cursor = is_major ? 0 : slab->scanned_used;
            while (cursor < slab->used) {
                uint64_t header = slab->words[cursor++];
                size_t words = header & UINT64_C(255);
                uint64_t mask = header >> SDR_REGION_MASK_SHIFT;
                while (mask != 0) {
                    unsigned word = (unsigned)__builtin_ctzll(mask);
                    uintptr_t pointer = (uintptr_t)slab->words[cursor + word];
                    if (pointer != 0) try_mark_ptr_push(pointer, &sp);
                    mask &= mask - 1;
                }
                cursor += words;
            }
            slab->scanned_used = slab->used;
            /* Once a slab ceases to be the head, mutators never append to it. */
            if (!is_major && slab == region->minor_boundary) break;
        }
        region->minor_boundary = region->head;
        drain_mark_stack(&sp);
    }
}

/* `sdr_scanned_region_trim` is defined in `runtime/gc_aux.sdr`. */


/* ---- Write-Barrier Shadow Verifier (runs at STW before Minor GC when enabled) ---- */
static bool is_young_heap_obj_locked(uintptr_t candidate, const char **region_out)
{
    if (candidate == 0 || (candidate & (WORD_SIZE - 1)) != 0) {
        return false;
    }

    gc_nursery_t *nurs = find_nursery(candidate);
    if (nurs != NULL) {
        uintptr_t hdr_addr = candidate - Header_size;
        if (hdr_addr < nurs->base + GC_NURSERY_DATA_OFF || hdr_addr >= nurs->base + GC_NURSERY_SIZE) return false;
        size_t slot = (hdr_addr - nurs->base) >> 3;
        size_t widx = slot >> 6;
        uint64_t bit = 1ULL << (slot & 63u);
        if ((nurs->alloc_bits[widx] & bit) != 0 && (nurs->mark_bits[widx] & bit) == 0) {
            *region_out = "nursery";
            return true;
        }
        return false;
    }

    gc_chunk_t *chunk = find_chunk(candidate);
    if (chunk != NULL) {
        size_t pidx = (candidate - chunk->base) >> GC_PAGE_SHIFT;
        if (pidx < chunk->first_data_page) return false;
        gc_page_t *page = &chunk->pages[pidx];
        if (page->state != GC_PAGE_INUSE) return false;
        uintptr_t hdr_addr = candidate - Header_size;
        if (hdr_addr < page->base) return false;
        size_t off = hdr_addr - page->base;
        size_t slot_sz = page->slot_size;
        size_t slot_idx = fast_slot_index(off, page->size_class);
        if (slot_idx * slot_sz != off) return false;
        size_t widx = slot_idx >> 6;
        uint64_t bit = 1ULL << (slot_idx & 63u);
        if ((page->alloc_bits[widx] & bit) != 0 && (page->mark_bits[widx] & bit) == 0) {
            *region_out = "slab";
            return true;
        }
        return false;
    }

    gc_large_t *lo = find_large_obj(candidate);
    if (lo != NULL && !lo->marked) {
        *region_out = "large";
        return true;
    }

    return false;
}

static bool is_in_remsets_locked(uintptr_t payload_ptr)
{
    for (gc_thread_t *t = _threads_head; t != NULL; t = t->next) {
        for (size_t i = 0; i < t->remset_len; i++) {
            if (t->remset[i] == payload_ptr) return true;
        }
    }
    for (size_t i = 0; i < _orphan_remset_len; i++) {
        if (_orphan_remset[i] == payload_ptr) return true;
    }
    return false;
}

static void verify_old_object_locked(uintptr_t hdr_addr, size_t large_words, const char *obj_region)
{
    uintptr_t payload_ptr = hdr_addr + Header_size;
    header_t hdr = __atomic_load_n((const header_t *)hdr_addr, __ATOMIC_RELAXED);

    if (Is_remembered_hdr(hdr) && !is_in_remsets_locked(payload_ptr)) {
        fprintf(stderr,
                "GC WRITE-BARRIER VERIFIER ERROR (minor #%zu, major #%zu): old object has HEADER_REMEMBERED_BIT set but is missing from remsets\n"
                "  old object : %p (region=%s, hdr=0x%016llx, noscan=%d)\n",
                _minor_collections, _major_collections,
                (void *)payload_ptr, obj_region, (unsigned long long)hdr,
                Is_noscan_hdr(hdr) ? 1 : 0);
        abort();
    }

    /* Leaf/noscan objects hold no GC pointers and skip HEADER_OLD_BIT updates for zero-deref marking */
    if (Is_noscan_hdr(hdr)) return;

    if ((hdr & HEADER_OLD_BIT) == 0) {
        fprintf(stderr,
                "GC WRITE-BARRIER VERIFIER ERROR (minor #%zu, major #%zu): old object missing HEADER_OLD_BIT\n"
                "  old object : %p (region=%s, hdr=0x%016llx)\n",
                _minor_collections, _major_collections,
                (void *)payload_ptr, obj_region, (unsigned long long)hdr);
        abort();
    }

    const uintptr_t *fields = (const uintptr_t *)payload_ptr;
    const char *target_region = NULL;
    if (Has_ptr_mask_hdr(hdr)) {
        uint64_t full_mask = Get_ptr_mask_hdr(hdr);
        uint64_t mask = full_mask;
        size_t payload_words = Get_payload_words_hdr(hdr);
        while (mask != 0) {
            unsigned i = (unsigned)__builtin_ctzll(mask);
            mask &= mask - 1;
            uintptr_t val = fields[i];
            if (is_young_heap_obj_locked(val, &target_region)) {
                bool covered = false;
                if (Is_large_card_hdr(hdr)) {
                    gc_large_t *lo = (gc_large_t *)(payload_ptr - GC_LARGE_HDR_OFFSET);
                    size_t cidx = ((size_t)i * WORD_SIZE) >> GC_CARD_SHIFT;
                    bool card_dirty = (lo->card_all_dirty != 0)
                                   || (lo->cards != NULL && cidx < lo->card_count && lo->cards[cidx] != 0);
                    covered = (lo->card_queued != 0 && card_dirty && is_in_remsets_locked(payload_ptr));
                } else {
                    covered = (Is_remembered_hdr(hdr) && is_in_remsets_locked(payload_ptr));
                }
                if (!covered) {
                    fprintf(stderr,
                            "GC WRITE-BARRIER VIOLATION (shadow verifier, exact mask, minor #%zu, major #%zu):\n"
                            "  old object : %p (region=%s, hdr=0x%016llx, has_mask=1, large_card=%d, mask=0x%010llx, words=%zu)\n"
                            "  field slot : word %u (byte offset +%zu)\n"
                            "  young ptr  : %p (region=%s)\n"
                            "  wb state   : remembered_bit=%d, in_remset=%d\n",
                            _minor_collections, _major_collections,
                            (void *)payload_ptr, obj_region, (unsigned long long)hdr,
                            Is_large_card_hdr(hdr) ? 1 : 0,
                            (unsigned long long)full_mask, payload_words,
                            i, (size_t)i * WORD_SIZE,
                            (void *)val, target_region,
                            Is_remembered_hdr(hdr) ? 1 : 0, is_in_remsets_locked(payload_ptr) ? 1 : 0);
                    abort();
                }
            }
        }
    } else if (Is_typedesc_hdr(hdr)) {
        uint32_t did = Get_typedesc_id_hdr(hdr);
        const gc_type_desc_t *desc = gc_get_type_desc(did);
        if (desc != NULL) {
            size_t payload_words = (large_words != 0) ? large_words : Get_payload_words_hdr(hdr);
            GC_FOR_EACH_TYPEDESC_RANGE(desc, payload_words, 0u, payload_words, i, {
                uintptr_t val = fields[i];
                if (is_young_heap_obj_locked(val, &target_region)) {
                    bool covered = Is_remembered_hdr(hdr) && is_in_remsets_locked(payload_ptr);
                    if (!covered && Is_large_card_hdr(hdr)) {
                        gc_large_t *lo = (gc_large_t *)(payload_ptr - GC_LARGE_HDR_OFFSET);
                        size_t cidx = (i * WORD_SIZE) >> GC_CARD_SHIFT;
                        bool card_dirty = (lo->card_all_dirty != 0)
                                       || (lo->cards != NULL && cidx < lo->card_count && lo->cards[cidx] != 0);
                        covered = (lo->card_queued != 0 && card_dirty && is_in_remsets_locked(payload_ptr));
                    }
                    if (!covered) {
                        fprintf(stderr,
                                "GC WRITE-BARRIER VIOLATION (shadow verifier, typedesc=%u, minor #%zu, major #%zu):\n"
                                "  old object : %p (region=%s, hdr=0x%016llx)\n"
                                "  field slot : word %zu (byte offset +%zu)\n"
                                "  young ptr  : %p (region=%s)\n",
                                did, _minor_collections, _major_collections,
                                (void *)payload_ptr, obj_region, (unsigned long long)hdr,
                                i, i * WORD_SIZE, (void *)val, target_region);
                        abort();
                    }
                }
            });
        }
    } else {
        size_t payload_words = (large_words != 0) ? large_words : Get_payload_words_hdr(hdr);
        for (size_t i = 0; i < payload_words; i++) {
            uintptr_t val = fields[i];
            if (is_young_heap_obj_locked(val, &target_region)) {
                bool covered = false;
                if (Is_large_card_hdr(hdr)) {
                    gc_large_t *lo = (gc_large_t *)(payload_ptr - GC_LARGE_HDR_OFFSET);
                    size_t cidx = (i * WORD_SIZE) >> GC_CARD_SHIFT;
                    bool card_dirty = (lo->card_all_dirty != 0)
                                   || (lo->cards != NULL && cidx < lo->card_count && lo->cards[cidx] != 0);
                    covered = (lo->card_queued != 0 && card_dirty && is_in_remsets_locked(payload_ptr));
                } else {
                    covered = (Is_remembered_hdr(hdr) && is_in_remsets_locked(payload_ptr));
                }
                if (!covered) {
                    fprintf(stderr,
                            "GC WRITE-BARRIER VIOLATION (shadow verifier, conservative scan, minor #%zu, major #%zu):\n"
                            "  old object : %p (region=%s, hdr=0x%016llx, has_mask=0, large_card=%d, words=%zu)\n"
                            "  field slot : word %zu (byte offset +%zu)\n"
                            "  young ptr  : %p (region=%s)\n"
                            "  wb state   : remembered_bit=%d, in_remset=%d\n",
                            _minor_collections, _major_collections,
                            (void *)payload_ptr, obj_region, (unsigned long long)hdr,
                            Is_large_card_hdr(hdr) ? 1 : 0, payload_words,
                            i, i * WORD_SIZE,
                            (void *)val, target_region,
                            Is_remembered_hdr(hdr) ? 1 : 0, is_in_remsets_locked(payload_ptr) ? 1 : 0);
                    abort();
                }
            }
        }
    }
}

static void verify_scanned_region_slab_range_locked(
    const sdr_scanned_region_t *region, const sdr_scanned_region_slab *slab, size_t limit)
{
    size_t cursor = 0;
    const char *target_region = NULL;
    while (cursor < limit) {
        uint64_t header = slab->words[cursor++];
        size_t words = header & UINT64_C(255);
        uint64_t full_mask = header >> SDR_REGION_MASK_SHIFT;
        uint64_t mask = full_mask;
        while (mask != 0) {
            unsigned word = (unsigned)__builtin_ctzll(mask);
            uintptr_t pointer = (uintptr_t)slab->words[cursor + word];
            if (is_young_heap_obj_locked(pointer, &target_region)) {
                fprintf(stderr,
                        "GC WRITE-BARRIER VIOLATION (scanned_region, minor #%zu, major #%zu):\n"
                        "  region     : %p (slab=%p, node_cursor=%zu, mask=0x%llx, words=%zu)\n"
                        "  field slot : word %u (byte offset +%zu)\n"
                        "  young ptr  : %p (region=%s)\n",
                        _minor_collections, _major_collections,
                        (const void *)region, (const void *)slab, cursor - 1u,
                        (unsigned long long)full_mask, words,
                        word, (size_t)word * WORD_SIZE,
                        (void *)pointer, target_region);
                abort();
            }
            mask &= mask - 1;
        }
        cursor += words;
    }
}

static void verify_remset_entries_locked(const uintptr_t *entries, size_t len, const char *label)
{
    for (size_t i = 0; i < len; i++) {
        uintptr_t obj_ptr = entries[i];
        header_t hdr = __atomic_load_n((const header_t *)(obj_ptr - Header_size), __ATOMIC_RELAXED);
        bool ok = Is_remembered_hdr(hdr);
        if (!ok && Is_large_card_hdr(hdr)) {
            gc_large_t *lo = (gc_large_t *)(obj_ptr - GC_LARGE_HDR_OFFSET);
            ok = (lo->card_queued != 0);
        }
        if (!ok) {
            fprintf(stderr,
                    "GC WRITE-BARRIER VERIFIER ERROR (minor #%zu, major #%zu): %s %p missing remembered/card_queued flag (hdr=0x%016llx)\n",
                    _minor_collections, _major_collections, label, (void *)obj_ptr, (unsigned long long)hdr);
            abort();
        }
    }
}

static void verify_write_barriers_locked(void)
{
    /* 1. Verify all Old objects in nurseries */
    for (gc_nursery_t *n = _nurseries_head; n != NULL; n = n->next) {
        if (n->live_count == 0) continue;
        for (size_t w = GC_NURSERY_FIRST_BMAP_WORD; w < GC_NURSERY_BMAP_WORDS; w++) {
            uint64_t old = n->alloc_bits[w] & n->mark_bits[w];
            while (old != 0) {
                unsigned bit = (unsigned)__builtin_ctzll(old);
                old &= old - 1;
                size_t slot = (w << 6) + bit;
                uintptr_t hdr_addr = n->base + (slot << 3);
                verify_old_object_locked(hdr_addr, 0, "nursery");
            }
        }
    }

    /* 2. Verify all Old objects in 16 KB slab pages */
    for (gc_chunk_t *ch = _chunks_head; ch != NULL; ch = ch->next) {
        for (size_t i = ch->first_data_page; i < GC_PAGES_PER_CHUNK; i++) {
            gc_page_t *p = &ch->pages[i];
            if (p->state != GC_PAGE_INUSE || p->live_count == 0) continue;
            for (size_t w = 0; w < GC_BITMAP_WORDS; w++) {
                uint64_t old = p->alloc_bits[w] & p->mark_bits[w];
                while (old != 0) {
                    unsigned bit = (unsigned)__builtin_ctzll(old);
                    old &= old - 1;
                    size_t slot_idx = (w << 6) + bit;
                    uintptr_t hdr_addr = p->base + slot_idx * p->slot_size;
                    verify_old_object_locked(hdr_addr, 0, "slab");
                }
            }
        }
    }

    /* 3. Verify all Old large objects */
    for (gc_large_t *lo = _large_head; lo != NULL; lo = lo->next) {
        if (!lo->marked) continue;
        verify_old_object_locked(lo->payload_ptr - Header_size, lo->payload_words, "large");
    }

    /* 4. Verify clean Old scoped pointer arrays and already-scanned region prefixes */
    const char *target_region = NULL;
    for (gc_thread_t *t = _threads_head; t != NULL; t = t->next) {
        for (gc_scoped_ptr_array *array = t->scoped_ptr_arrays; array != NULL; array = array->next) {
            header_t state = __atomic_load_n(&array->barrier_word, __ATOMIC_RELAXED);
            if ((state & (HEADER_OLD_BIT | HEADER_REMEMBERED_BIT)) != HEADER_OLD_BIT) {
                continue;
            }
            const size_t length = (size_t)array->payload[0];
            const size_t stride = array->stride;
            const unsigned char *element = (const unsigned char *)(array->payload + 1);
            if (array->offsets == NULL) {
                for (size_t i = 0; i < length; i++, element += stride) {
                    uintptr_t value;
                    memcpy(&value, element, sizeof(value));
                    if (is_young_heap_obj_locked(value, &target_region)) {
                        fprintf(stderr,
                                "GC WRITE-BARRIER VIOLATION (scoped_ptr_array, minor #%zu, major #%zu):\n"
                                "  array      : %p (len=%zu, stride=%zu, barrier_word=0x%016llx)\n"
                                "  element    : idx %zu (byte offset +%zu)\n"
                                "  young ptr  : %p (region=%s)\n",
                                _minor_collections, _major_collections,
                                (void *)array->payload, length, stride, (unsigned long long)state,
                                i, sizeof(uint64_t) + i * stride,
                                (void *)value, target_region);
                        abort();
                    }
                }
            } else {
                for (size_t i = 0; i < length; i++, element += stride) {
                    for (size_t slot = 0; slot < array->slot_count; slot++) {
                        uintptr_t value;
                        memcpy(&value, element + array->offsets[slot], sizeof(value));
                        if (is_young_heap_obj_locked(value, &target_region)) {
                            fprintf(stderr,
                                    "GC WRITE-BARRIER VIOLATION (scoped_ptr_array, minor #%zu, major #%zu):\n"
                                    "  array      : %p (len=%zu, stride=%zu, barrier_word=0x%016llx)\n"
                                    "  element    : idx %zu, slot %zu (byte offset +%zu)\n"
                                    "  young ptr  : %p (region=%s)\n",
                                    _minor_collections, _major_collections,
                                    (void *)array->payload, length, stride, (unsigned long long)state,
                                    i, slot, sizeof(uint64_t) + i * stride + (size_t)array->offsets[slot],
                                    (void *)value, target_region);
                            abort();
                        }
                    }
                }
            }
        }

        for (sdr_scanned_region_t *region = t->scanned_regions; region != NULL; region = region->next) {
            bool past_boundary = false;
            for (sdr_scanned_region_slab *slab = region->head; slab != NULL; slab = slab->next) {
                size_t limit = past_boundary ? slab->used : slab->scanned_used;
                if (limit > 0) {
                    verify_scanned_region_slab_range_locked(region, slab, limit);
                }
                if (slab == region->minor_boundary) {
                    past_boundary = true;
                }
            }
        }

        /* 5. Verify remset entries carry HEADER_REMEMBERED_BIT or card_queued */
        verify_remset_entries_locked(t->remset, t->remset_len, "remset entry");
    }
    verify_remset_entries_locked(_orphan_remset, _orphan_remset_len, "orphan remset entry");

    _wb_verify_count++;
}

typedef struct {
    uintptr_t base;
    size_t bytes;
} gc_release_run_t;

static inline void release_run_flush(gc_release_run_t *run)
{
    if (run->bytes > 0) {
        release_page_memory((void *)run->base, run->bytes);
        run->bytes = 0;
    }
}

static inline void release_run_add(gc_release_run_t *run, uintptr_t page_base)
{
    if (run->bytes > 0 && run->base + run->bytes == page_base) {
        run->bytes += GC_PAGE_SIZE;
    } else {
        release_run_flush(run);
        run->base = page_base;
        run->bytes = GC_PAGE_SIZE;
    }
}

/* Recompute exact live_count/live_bytes, 128 B Immix line_mark_bits, clear dead alloc_bits,
 * detect reusable holes, and optionally release completely dead 16 KB OS pages.
 * Operates exclusively on `n`, safe to invoke in parallel across distinct nurseries during STW. */
static void nursery_scan_lines_and_sweep(gc_nursery_t *n, bool do_madvise)
{
    memset(n->line_mark_bits + GC_NURSERY_FIRST_LINE_WORD, 0,
           (GC_NURSERY_LINE_WORDS - GC_NURSERY_FIRST_LINE_WORD) * sizeof(uint64_t));
    size_t exact_live = 0;
    uint32_t live_cnt = 0;
    uintptr_t nlimit = n->base + GC_NURSERY_SIZE;
    bool poison = __builtin_expect(_gc_poison_reclaimed, 0);

    for (size_t w = GC_NURSERY_FIRST_BMAP_WORD; w < GC_NURSERY_BMAP_WORDS; w++) {
        uint64_t m = n->mark_bits[w];
        if (m != 0) {
            live_cnt += (uint32_t)__builtin_popcountll(m);
            uint64_t mm = m;
            while (mm != 0) {
                unsigned bit = (unsigned)__builtin_ctzll(mm);
                mm &= mm - 1;
                size_t slot = (w << 6) + bit;
                uintptr_t hdr_addr = n->base + (slot << 3);
                /* Relaxed atomic load: mutators may concurrently set HEADER_REMEMBERED_BIT
                 * on live objects during lazy nursery refill outside STW. */
                header_t hdr = __atomic_load_n((const header_t *)hdr_addr, __ATOMIC_RELAXED);
                size_t obj_bytes = (Get_payload_words_hdr(hdr) + 1u) * WORD_SIZE;
                if (hdr_addr + obj_bytes > nlimit) {
                    obj_bytes = nlimit - hdr_addr;
                }
                exact_live += obj_bytes;
                size_t l_lo = (size_t)((hdr_addr - n->base) >> GC_NURSERY_LINE_SHIFT);
                size_t l_hi = (size_t)(((hdr_addr + obj_bytes - 1u) - n->base) >> GC_NURSERY_LINE_SHIFT);
                if (l_hi >= GC_NURSERY_LINES) l_hi = GC_NURSERY_LINES - 1u;
                for (size_t ln = l_lo; ln <= l_hi; ln++) {
                    n->line_mark_bits[ln >> 6] |= (1ULL << (ln & 63u));
                }
            }
        }
        uint64_t a = n->alloc_bits[w];
        uint64_t dead = a & ~m;
        if (dead != 0) {
            if (poison) {
                uint64_t dm = dead;
                while (dm != 0) {
                    unsigned bit = (unsigned)__builtin_ctzll(dm);
                    dm &= dm - 1;
                    size_t slot = (w << 6) + bit;
                    uintptr_t hdr_addr = n->base + (slot << 3);
                    header_t hdr = __atomic_load_n((const header_t *)hdr_addr, __ATOMIC_RELAXED);
                    size_t obj_bytes = (Get_payload_words_hdr(hdr) + 1u) * WORD_SIZE;
                    if (hdr_addr + obj_bytes > nlimit) obj_bytes = nlimit - hdr_addr;
                    memset((void *)hdr_addr, GC_POISON_BYTE, obj_bytes);
                }
            }
            n->alloc_bits[w] = a & m;
        }
    }

    n->live_count = live_cnt;
    n->live_bytes = (uint32_t)exact_live;
    n->recyclable = nursery_has_hole(n);

    if (do_madvise && !n->owned) {
        /* Release completely dead 16 KB OS pages (pg=1..15; NEVER pg=0 which holds inline gc_nursery_t!).
         * Each 16 KB page = 128 x 128 B lines = 2 consecutive uint64_t words in line_mark_bits. */
        size_t pages = GC_NURSERY_SIZE / GC_PAGE_SIZE;
        gc_release_run_t nrel = {0, 0};
        for (size_t pg = 1; pg < pages; pg++) {
            if ((n->line_mark_bits[pg * 2u] | n->line_mark_bits[pg * 2u + 1u]) == 0) {
                release_run_add(&nrel, n->base + pg * GC_PAGE_SIZE);
            } else {
                release_run_flush(&nrel);
            }
        }
        release_run_flush(&nrel);
    }
}

/* Fast Minor GC sweep for dirty nurseries: live_count/live_bytes/line_mark_bits were
 * already updated incrementally on 0 -> 1 mark transitions, so we ONLY clear dead alloc_bits
 * and check hole availability (ZERO old-object header dereferences!). */
static void nursery_sweep_minor_dirty(gc_nursery_t *n, bool do_madvise)
{
    uintptr_t nlimit = n->base + GC_NURSERY_SIZE;
    if (__builtin_expect(_gc_poison_reclaimed, 0)) {
        for (size_t w = GC_NURSERY_FIRST_BMAP_WORD; w < GC_NURSERY_BMAP_WORDS; w++) {
            uint64_t a = n->alloc_bits[w];
            uint64_t m = n->mark_bits[w];
            uint64_t dead = a & ~m;
            if (dead != 0) {
                uint64_t dm = dead;
                while (dm != 0) {
                    unsigned bit = (unsigned)__builtin_ctzll(dm);
                    dm &= dm - 1;
                    size_t slot = (w << 6) + bit;
                    uintptr_t hdr_addr = n->base + (slot << 3);
                    header_t hdr = __atomic_load_n((const header_t *)hdr_addr, __ATOMIC_RELAXED);
                    size_t obj_bytes = (Get_payload_words_hdr(hdr) + 1u) * WORD_SIZE;
                    if (hdr_addr + obj_bytes > nlimit) obj_bytes = nlimit - hdr_addr;
                    memset((void *)hdr_addr, GC_POISON_BYTE, obj_bytes);
                }
                n->alloc_bits[w] = a & m;
            }
        }
    } else {
        for (size_t w = GC_NURSERY_FIRST_BMAP_WORD; w < GC_NURSERY_BMAP_WORDS; w++) {
            n->alloc_bits[w] &= n->mark_bits[w];
        }
    }

    n->recyclable = nursery_has_hole(n);

    if (do_madvise && !n->owned) {
        size_t pages = GC_NURSERY_SIZE / GC_PAGE_SIZE;
        gc_release_run_t nrel = {0, 0};
        for (size_t pg = 1; pg < pages; pg++) {
            if ((n->line_mark_bits[pg * 2u] | n->line_mark_bits[pg * 2u + 1u]) == 0) {
                release_run_add(&nrel, n->base + pg * GC_PAGE_SIZE);
            } else {
                release_run_flush(&nrel);
            }
        }
        release_run_flush(&nrel);
    }
}

static void nursery_count_live_fast(gc_nursery_t *n)
{
    uint32_t live_cnt = 0;
    for (size_t w = GC_NURSERY_FIRST_BMAP_WORD; w < GC_NURSERY_BMAP_WORDS; w++) {
        uint64_t m = n->mark_bits[w];
        if (m != 0) {
            live_cnt += (uint32_t)__builtin_popcountll(m);
        }
    }
    n->live_count = live_cnt;
    size_t est = (size_t)live_cnt * _ema_nursery_obj_bytes;
    if (est > GC_NURSERY_DATA_BYTES) est = GC_NURSERY_DATA_BYTES;
    if (live_cnt > 0 && est == 0) est = 16u;
    n->live_bytes = (uint32_t)est;
    n->needs_sweep = true;
    n->recyclable = false;
    n->dirty_since_scan = false;
    n->scan_line = GC_NURSERY_LINES;
}

static void pnurs_count_worker(void)
{
    size_t total = _pnurs_count;
    for (;;) {
        size_t start = __atomic_fetch_add(&_pnurs_cursor, 16u, __ATOMIC_RELAXED);
        if (start >= total) break;
        size_t end = start + 16u;
        if (end > total) end = total;
        for (size_t i = start; i < end; i++) {
            nursery_count_live_fast(_pnurs_list[i]);
        }
    }
}

static void pnurs_sweep_worker(void)
{
    size_t total = _pnurs_count;
    bool do_madvise = _pnurs_do_madvise;
    for (;;) {
        size_t start = __atomic_fetch_add(&_pnurs_cursor, 8u, __ATOMIC_RELAXED);
        if (start >= total) break;
        size_t end = start + 8u;
        if (end > total) end = total;
        for (size_t i = start; i < end; i++) {
            nursery_scan_lines_and_sweep(_pnurs_list[i], do_madvise);
        }
    }
}

static void pnurs_minor_sweep_worker(void)
{
    size_t total = _pnurs_count;
    bool do_madvise = _pnurs_do_madvise;
    for (;;) {
        size_t start = __atomic_fetch_add(&_pnurs_cursor, 8u, __ATOMIC_RELAXED);
        if (start >= total) break;
        size_t end = start + 8u;
        if (end > total) end = total;
        for (size_t i = start; i < end; i++) {
            nursery_sweep_minor_dirty(_pnurs_list[i], do_madvise);
        }
    }
}

/* ---- Pinned-Object Immix Opportunistic Evacuation (Major GC only) ---- */
#define GC_EVAC_BMAP_MAX_WORDS 1024u /* 8 KiB L1-resident bitset covering up to 16 GiB VA span */

static inline void evac_fixup_ptr_slot(
    uintptr_t *slot, uintptr_t evac_base, uintptr_t evac_span, const uint64_t *evac_bmap)
{
    uintptr_t val = *slot;
    uintptr_t off = val - evac_base;
    if (__builtin_expect(off < evac_span, 0)) {
        if ((val & (WORD_SIZE - 1u)) != 0) return;
        gc_nursery_t *n;
        if (__builtin_expect(evac_bmap != NULL, 1)) {
            size_t bi = (size_t)(off >> GC_NURSERY_SHIFT);
            if (__builtin_expect((evac_bmap[bi >> 6] & (1ULL << (bi & 63u))) == 0, 1)) return;
            n = (gc_nursery_t *)(val & ~(uintptr_t)(GC_NURSERY_SIZE - 1u));
        } else {
            n = find_nursery(val);
            if (n == NULL || !n->evacuating) return;
        }
        uintptr_t hdr_addr = val - Header_size;
        if (hdr_addr >= n->base + GC_NURSERY_DATA_OFF && hdr_addr < n->base + GC_NURSERY_SIZE) {
            size_t s = (hdr_addr - n->base) >> 3;
            uint64_t bit = 1ULL << (s & 63u);
            if ((n->mark_bits[s >> 6] & bit) != 0) {
                *slot = *(const uintptr_t *)val;
            }
        }
    }
}

static inline void evac_fixup_object_fields(
    uintptr_t hdr_addr, size_t large_words,
    uintptr_t evac_base, uintptr_t evac_span, const uint64_t *evac_bmap)
{
    header_t hdr = *(const header_t *)hdr_addr;
    if (Is_noscan_hdr(hdr)) return;
    uintptr_t *fields = (uintptr_t *)(hdr_addr + Header_size);
    if (Has_ptr_mask_hdr(hdr)) {
        uint64_t mask = Get_ptr_mask_hdr(hdr);
        while (mask != 0) {
            unsigned i = (unsigned)__builtin_ctzll(mask);
            mask &= mask - 1;
            evac_fixup_ptr_slot(&fields[i], evac_base, evac_span, evac_bmap);
        }
    } else if (Is_typedesc_hdr(hdr)) {
        uint32_t did = Get_typedesc_id_hdr(hdr);
        const gc_type_desc_t *desc = gc_get_type_desc(did);
        if (desc != NULL) {
            size_t payload_words = (large_words != 0) ? large_words : Get_payload_words_hdr(hdr);
            GC_FOR_EACH_TYPEDESC_RANGE(desc, payload_words, 0u, payload_words, idx, {
                evac_fixup_ptr_slot(&fields[idx], evac_base, evac_span, evac_bmap);
            });
        }
    } else if (__builtin_expect(_gc_verify_wb, 0)) {
        /* Conservative heap object: must never point into an evacuating nursery (already pinned). */
        size_t payload_words = (large_words != 0) ? large_words : Get_payload_words_hdr(hdr);
        for (size_t i = 0; i < payload_words; i++) {
            uintptr_t val = fields[i];
            if ((uintptr_t)(val - evac_base) < evac_span) {
                gc_nursery_t *en = find_nursery(val);
                if (en != NULL && en->evacuating) {
                    fprintf(stderr, "GC EVAC VERIFIER ERROR: conservative object %p points into evacuating nursery %p (val=%p)\n",
                            (void *)(hdr_addr + Header_size), (void *)en, (void *)val);
                    abort();
                }
            }
        }
    }
}

static void evac_fixup_nursery(
    gc_nursery_t *n, uintptr_t evac_base, uintptr_t evac_span, const uint64_t *evac_bmap)
{
    if (n->evacuating || n->any_marked == 0 || n->is_noscan) return;
    for (size_t w = GC_NURSERY_FIRST_BMAP_WORD; w < GC_NURSERY_BMAP_WORDS; w++) {
        uint64_t m = n->mark_bits[w];
        while (m != 0) {
            unsigned bit = (unsigned)__builtin_ctzll(m);
            m &= m - 1;
            size_t slot = (w << 6) + bit;
            uintptr_t hdr_addr = n->base + (slot << 3);
            evac_fixup_object_fields(hdr_addr, 0, evac_base, evac_span, evac_bmap);
        }
    }
}

static void pevac_fixup_nurseries_worker(void)
{
    size_t total = _pnurs_count;
    uintptr_t evac_base = _pevac_base;
    uintptr_t evac_span = _pevac_span;
    const uint64_t *evac_bmap = _pevac_bmap;
    for (;;) {
        size_t start = __atomic_fetch_add(&_pnurs_cursor, 8u, __ATOMIC_RELAXED);
        if (start >= total) break;
        size_t end = start + 8u;
        if (end > total) end = total;
        for (size_t i = start; i < end; i++) {
            evac_fixup_nursery(_pnurs_list[i], evac_base, evac_span, evac_bmap);
        }
    }
}

static void unlink_and_release_nursery_locked(gc_nursery_t *n, bool immediate_unmap)
{
    if (n->prev != NULL) n->prev->next = n->next;
    else _nurseries_head = n->next;
    if (n->next != NULL) n->next->prev = n->prev;
    n->prev = NULL;
    n->next = NULL;
    n->recycle_next = NULL;
    n->evacuating = 0;
    n->pinned = 0;
    nursery_table_remove_locked(n);

    if (__builtin_expect(_gc_poison_reclaimed, 0)) {
        memset((void *)(n->base + GC_NURSERY_DATA_OFF), GC_POISON_BYTE, GC_NURSERY_DATA_BYTES);
        gc_vm_free_aligned((void *)n->base, n->raw_base, GC_NURSERY_SIZE);
    } else if (!immediate_unmap && _soft_mem_limit_bytes == 0 && _free_nursery_count < _free_nursery_limit) {
        n->recycle_next = _free_nurseries;
        _free_nurseries = n;
        _free_nursery_count++;
    } else if (!immediate_unmap) {
        n->recycle_next = _pending_unmap_nurseries;
        __atomic_store_n(&_pending_unmap_nurseries, n, __ATOMIC_RELEASE);
    } else {
        gc_vm_free_aligned((void *)n->base, n->raw_base, GC_NURSERY_SIZE);
    }
}

typedef struct {
    uintptr_t evac_base;
    uintptr_t evac_span;
} gc_evac_verify_ctx_t;

static void gc_evac_verify_global_root_cb(size_t idx, void **slot, void *ctx_raw)
{
    gc_evac_verify_ctx_t *ctx = (gc_evac_verify_ctx_t *)ctx_raw;
    uintptr_t val = (uintptr_t)(*slot);
    if ((uintptr_t)(val - ctx->evac_base) < ctx->evac_span) {
        gc_nursery_t *en = find_nursery(val);
        if (en != NULL && en->evacuating) {
            fprintf(stderr, "GC EVAC VERIFIER ERROR: global root %zu (%p) points into evacuating nursery %p\n",
                    idx, (void *)val, (void *)en);
            abort();
        }
    }
}

static void gc_evac_verify_handle_cb(size_t slot_idx, void *obj, void *ctx_raw)
{
    gc_evac_verify_ctx_t *ctx = (gc_evac_verify_ctx_t *)ctx_raw;
    uintptr_t val = (uintptr_t)obj;
    if ((uintptr_t)(val - ctx->evac_base) < ctx->evac_span) {
        gc_nursery_t *en = find_nursery(val);
        if (en != NULL && en->evacuating) {
            fprintf(stderr, "GC EVAC VERIFIER ERROR: handle slot %zu (%p) points into evacuating nursery %p\n",
                    slot_idx, (void *)val, (void *)en);
            abort();
        }
    }
}

static void evacuate_sparse_nurseries_locked(bool force_major)
{
    if (__builtin_expect(_gc_evac_disabled, 0)) return;
    if (_inc_cycle_was_incremental && __atomic_load_n(&_major_saw_conservative, __ATOMIC_RELAXED) != 0) {
        return;
    }

    uint64_t t_evac_start = _gc_stats_verbose ? gc_monotonic_ns() : 0u;
    bool aggressive = _gc_evac_always || (_gc_stress_interval > 0) || force_major || (_soft_mem_limit_bytes > 0);
    /* Bucket sparse candidates by utilization so lowest-live (highest RAM-yield) nurseries
     * are ALWAYS evacuated first, keeping STW pause tightly bounded:
     *   b0: <= 16 KB (<6.5% util, >15x yield)
     *   b1: <= 32 KB (6.5-13% util, 8-15x yield)
     *   b2: <= 64 KB (13-26% util, 4-8x yield)
     *   b3: <= max_live (26-45% / 50% util, 2-4x yield) */
    size_t max_live = aggressive ? (GC_NURSERY_DATA_BYTES / 2u) : (112u * 1024u);
    size_t bcounts[4] = {0, 0, 0, 0};
    size_t cand_count = 0;
    size_t cand_live_bytes = 0;

    for (gc_nursery_t *n = _nurseries_head; n != NULL; n = n->next) {
        if (n->any_marked == 0 || n->owned || n->pinned || n->is_noscan) continue;
        size_t lb = n->live_bytes;
        if (lb == 0 || lb > max_live) continue;
        size_t bi = (lb <= 16u * 1024u) ? 0u
                  : (lb <= 32u * 1024u) ? 1u
                  : (lb <= 64u * 1024u) ? 2u : 3u;
        bcounts[bi]++;
        cand_count++;
        cand_live_bytes += lb;
    }
    if (cand_count < 2u) return;

    size_t usable_per_target = GC_NURSERY_DATA_BYTES - GC_NURSERY_MAX_BYTES;
    size_t target_est = (cand_live_bytes / usable_per_target) + 1u;
    if (cand_count <= target_est) return;
    if (!aggressive) {
        /* Require substantial net nursery waste (>= 16 MiB and < 45% avg utilization across >= 64 sparse nurseries) */
        size_t net_reclaim_bytes = (cand_count - target_est) * GC_NURSERY_SIZE;
        if (cand_count < 64u || net_reclaim_bytes < 16u * 1024u * 1024u) return;
        if (cand_live_bytes * 20u >= cand_count * GC_NURSERY_SIZE * 9u) return;
    }

    /* Compute bounded per-cycle copy budget so normal Major GC STW pauses stay compact while
     * force_major / gc_trim / stress / evac_always compact all eligible sparse nurseries. */
    size_t copy_budget = SIZE_MAX;
    if (!force_major && !_gc_evac_always && _gc_stress_interval == 0) {
        copy_budget = (_soft_mem_limit_bytes > 0) ? (24u * 1024u * 1024u) : (8u * 1024u * 1024u);
    }

    gc_nursery_t **cands = (gc_nursery_t **)malloc(cand_count * sizeof(gc_nursery_t *));
    if (cands == NULL) return;
    size_t boff[4];
    boff[0] = 0;
    boff[1] = bcounts[0];
    boff[2] = boff[1] + bcounts[1];
    boff[3] = boff[2] + bcounts[2];

    for (gc_nursery_t *n = _nurseries_head; n != NULL; n = n->next) {
        if (n->any_marked == 0 || n->owned || n->pinned || n->is_noscan) continue;
        size_t lb = n->live_bytes;
        if (lb == 0 || lb > max_live) continue;
        size_t bi = (lb <= 16u * 1024u) ? 0u
                  : (lb <= 32u * 1024u) ? 1u
                  : (lb <= 64u * 1024u) ? 2u : 3u;
        if (boff[bi] < cand_count) {
            cands[boff[bi]++] = n;
        }
    }

    /* Copy Phase: relocate live marked objects from sparse candidates into fresh dense target nurseries.
     * Keep one pre-allocated reserve nursery so copying a single source nursery (<= GC_NURSERY_DATA_BYTES)
     * can never fail mid-nursery on OOM. Measure exact source live bytes before committing each
     * candidate so lazy-Major estimates never violate `max_live` or `copy_budget`. */
    gc_nursery_t *dst = alloc_nursery_for_evac_locked();
    if (dst == NULL) {
        free(cands);
        return;
    }
    gc_nursery_t *reserve = alloc_nursery_for_evac_locked();
    size_t targets_used = 1u;
    size_t evac_count = 0;
    size_t objs_moved = 0;
    size_t exact_bytes_moved = 0;
    uintptr_t evac_min = UINTPTR_MAX;
    uintptr_t evac_max = 0;

    for (size_t i = 0; i < cand_count; i++) {
        gc_nursery_t *src = cands[i];
        uintptr_t nlimit = src->base + GC_NURSERY_SIZE;
        size_t src_exact_bytes = src->live_bytes;
        if (src->needs_sweep) {
            src_exact_bytes = 0;
            for (size_t w = GC_NURSERY_FIRST_BMAP_WORD; w < GC_NURSERY_BMAP_WORDS; w++) {
                uint64_t m = src->mark_bits[w];
                while (m != 0) {
                    unsigned bit = (unsigned)__builtin_ctzll(m);
                    m &= m - 1;
                    size_t old_slot = (w << 6) + bit;
                    uintptr_t old_hdr_addr = src->base + (old_slot << 3);
                    header_t hdr = *(const header_t *)old_hdr_addr;
                    size_t pwords = Get_payload_words_hdr(hdr);
                    size_t obj_bytes = (pwords + 1u) * WORD_SIZE;
                    if (old_hdr_addr + obj_bytes > nlimit) obj_bytes = nlimit - old_hdr_addr;
                    src_exact_bytes += obj_bytes;
                }
            }
            if (src_exact_bytes == 0 || src_exact_bytes > max_live) continue;
        }
        if (copy_budget != SIZE_MAX && exact_bytes_moved + src_exact_bytes > copy_budget) {
            break;
        }

        /* Ensure we have enough guaranteed target space for the entirety of `src` before modifying it */
        if ((size_t)(dst->end - dst->cur) < GC_NURSERY_DATA_BYTES && reserve == NULL) {
            reserve = alloc_nursery_for_evac_locked();
            if (reserve == NULL) break;
        }

        src->evacuating = 1;
        cands[evac_count++] = src;
        uintptr_t slo = src->base + GC_NURSERY_DATA_OFF;
        uintptr_t shi = src->base + GC_NURSERY_SIZE;
        if (slo < evac_min) evac_min = slo;
        if (shi > evac_max) evac_max = shi;

        for (size_t w = GC_NURSERY_FIRST_BMAP_WORD; w < GC_NURSERY_BMAP_WORDS; w++) {
            uint64_t m = src->mark_bits[w];
            while (m != 0) {
                unsigned bit = (unsigned)__builtin_ctzll(m);
                m &= m - 1;
                size_t old_slot = (w << 6) + bit;
                uintptr_t old_hdr_addr = src->base + (old_slot << 3);
                header_t hdr = *(const header_t *)old_hdr_addr;
                size_t pwords = Get_payload_words_hdr(hdr);
                size_t obj_bytes = (pwords + 1u) * WORD_SIZE;
                if (old_hdr_addr + obj_bytes > nlimit) obj_bytes = nlimit - old_hdr_addr;

                if (dst->cur + obj_bytes > dst->end) {
                    dst->recyclable = nursery_has_hole(dst);
                    dst->scan_line = dst->recyclable ? GC_NURSERY_FIRST_LINE : GC_NURSERY_LINES;
                    dst = reserve;
                    reserve = NULL;
                    targets_used++;
                }

                uintptr_t new_hdr_addr = dst->cur;
                dst->cur = new_hdr_addr + obj_bytes;
                memcpy((void *)new_hdr_addr, (const void *)old_hdr_addr, obj_bytes);

                header_t new_hdr = hdr & ~HEADER_REMEMBERED_BIT;
                if (!Is_noscan_hdr(new_hdr)) new_hdr |= HEADER_OLD_BIT;
                *(header_t *)new_hdr_addr = new_hdr;

                size_t new_slot = (new_hdr_addr - dst->base) >> 3;
                uint64_t nbit = 1ULL << (new_slot & 63u);
                dst->alloc_bits[new_slot >> 6] |= nbit;
                dst->mark_bits[new_slot >> 6] |= nbit;
                dst->live_count++;
                dst->live_bytes += (uint32_t)obj_bytes;

                size_t l_lo = (size_t)((new_hdr_addr - dst->base) >> GC_NURSERY_LINE_SHIFT);
                size_t l_hi = (size_t)(((new_hdr_addr + obj_bytes - 1u) - dst->base) >> GC_NURSERY_LINE_SHIFT);
                if (l_hi >= GC_NURSERY_LINES) l_hi = GC_NURSERY_LINES - 1u;
                for (size_t ln = l_lo; ln <= l_hi; ln++) {
                    dst->line_mark_bits[ln >> 6] |= (1ULL << (ln & 63u));
                }

                /* Write forwarding pointer into word 0 of old payload (every object has >= 8B payload) */
                *(uintptr_t *)(old_hdr_addr + Header_size) = new_hdr_addr + Header_size;
                objs_moved++;
                exact_bytes_moved += obj_bytes;
            }
        }
    }

    if (reserve != NULL) {
        unlink_and_release_nursery_locked(reserve, false);
        reserve = NULL;
    }
    if (dst->live_count == 0) {
        unlink_and_release_nursery_locked(dst, false);
        targets_used--;
    } else {
        dst->recyclable = nursery_has_hole(dst);
        dst->scan_line = dst->recyclable ? GC_NURSERY_FIRST_LINE : GC_NURSERY_LINES;
    }

    if (evac_count == 0 || objs_moved == 0) {
        free(cands);
        return;
    }

    /* Fixup Phase: rewrite all exact pointers targeting evacuated nurseries using an
     * L1-resident evacuating-nursery bitset to skip non-evacuated targets without L3 misses. */
    uintptr_t evac_base = evac_min & ~(uintptr_t)(GC_NURSERY_SIZE - 1u);
    uintptr_t evac_span = evac_max - evac_base;
    uint64_t evac_bmap_buf[GC_EVAC_BMAP_MAX_WORDS];
    const uint64_t *evac_bmap = NULL;
    size_t bmap_bits = (size_t)(evac_span >> GC_NURSERY_SHIFT);
    size_t bmap_words = (bmap_bits + 63u) >> 6;
    if (bmap_words > 0u && bmap_words <= GC_EVAC_BMAP_MAX_WORDS) {
        memset(evac_bmap_buf, 0, bmap_words * sizeof(uint64_t));
        for (size_t i = 0; i < evac_count; i++) {
            size_t bi = (size_t)((cands[i]->base - evac_base) >> GC_NURSERY_SHIFT);
            evac_bmap_buf[bi >> 6] |= (1ULL << (bi & 63u));
        }
        evac_bmap = evac_bmap_buf;
    }

    /* 1. All marked non-evacuating scannable nurseries (including fresh dense target nurseries) */
    size_t fix_nurs = 0;
    for (gc_nursery_t *n = _nurseries_head; n != NULL; n = n->next) {
        if (n->evacuating || n->any_marked == 0 || n->is_noscan) continue;
        if (fix_nurs >= _pnurs_cap) {
            size_t ncap = (_pnurs_cap == 0) ? 128u : (_pnurs_cap * 2u);
            gc_nursery_t **nl = (gc_nursery_t **)realloc(_pnurs_list, ncap * sizeof(gc_nursery_t *));
            if (nl == NULL) abort();
            _pnurs_list = nl;
            _pnurs_cap = ncap;
        }
        _pnurs_list[fix_nurs++] = n;
    }
    if (fix_nurs >= 16u) {
        pmark_ensure_pool_locked();
        if (_pmark_worker_count > 0) {
            _pnurs_count = fix_nurs;
            _pevac_base = evac_base;
            _pevac_span = evac_span;
            _pevac_bmap = evac_bmap;
            _evac_parallel_fixups++;
            pmark_run_parallel_nursery_work_locked(PWORK_EVAC_FIXUP_NURSERIES);
        } else {
            for (size_t i = 0; i < fix_nurs; i++) {
                evac_fixup_nursery(_pnurs_list[i], evac_base, evac_span, evac_bmap);
            }
        }
    } else {
        for (size_t i = 0; i < fix_nurs; i++) {
            evac_fixup_nursery(_pnurs_list[i], evac_base, evac_span, evac_bmap);
        }
    }

    /* 2. All marked non-noscan 16 KB slab pages */
    for (gc_chunk_t *ch = _chunks_head; ch != NULL; ch = ch->next) {
        for (size_t i = ch->first_data_page; i < GC_PAGES_PER_CHUNK; i++) {
            gc_page_t *p = &ch->pages[i];
            if (p->state != GC_PAGE_INUSE || p->is_noscan || p->live_count == 0) continue;
            for (size_t w = 0; w < GC_BITMAP_WORDS; w++) {
                uint64_t m = p->mark_bits[w];
                while (m != 0) {
                    unsigned bit = (unsigned)__builtin_ctzll(m);
                    m &= m - 1;
                    size_t slot_idx = (w << 6) + bit;
                    uintptr_t hdr_addr = p->base + slot_idx * p->slot_size;
                    evac_fixup_object_fields(hdr_addr, 0, evac_base, evac_span, evac_bmap);
                }
            }
        }
    }

    /* 3. All marked non-noscan large objects */
    for (gc_large_t *lo = _large_head; lo != NULL; lo = lo->next) {
        if (!lo->marked) continue;
        evac_fixup_object_fields(lo->payload_ptr - Header_size, lo->payload_words, evac_base, evac_span, evac_bmap);
    }

    /* 4. All threads' scoped pointer arrays & scanned regions */
    for (gc_thread_t *t = _threads_head; t != NULL; t = t->next) {
        for (gc_scoped_ptr_array *array = t->scoped_ptr_arrays; array != NULL; array = array->next) {
            const size_t length = (size_t)array->payload[0];
            const size_t stride = array->stride;
            unsigned char *element = (unsigned char *)(array->payload + 1);
            if (array->offsets == NULL) {
                for (size_t i = 0; i < length; i++, element += stride) {
                    uintptr_t val;
                    memcpy(&val, element, sizeof(val));
                    uintptr_t orig = val;
                    evac_fixup_ptr_slot(&val, evac_base, evac_span, evac_bmap);
                    if (val != orig) memcpy(element, &val, sizeof(val));
                }
            } else {
                for (size_t i = 0; i < length; i++, element += stride) {
                    for (size_t slot = 0; slot < array->slot_count; slot++) {
                        unsigned char *cell_ptr = element + array->offsets[slot];
                        uintptr_t val;
                        memcpy(&val, cell_ptr, sizeof(val));
                        uintptr_t orig = val;
                        evac_fixup_ptr_slot(&val, evac_base, evac_span, evac_bmap);
                        if (val != orig) memcpy(cell_ptr, &val, sizeof(val));
                    }
                }
            }
        }

        for (sdr_scanned_region_t *region = t->scanned_regions; region != NULL; region = region->next) {
            for (sdr_scanned_region_slab *slab = region->head; slab != NULL; slab = slab->next) {
                size_t cursor = 0;
                while (cursor < slab->used) {
                    uint64_t header = slab->words[cursor++];
                    size_t words = header & UINT64_C(255);
                    uint64_t mask = header >> SDR_REGION_MASK_SHIFT;
                    while (mask != 0) {
                        unsigned word = (unsigned)__builtin_ctzll(mask);
                        uintptr_t val = (uintptr_t)slab->words[cursor + word];
                        uintptr_t orig = val;
                        evac_fixup_ptr_slot(&val, evac_base, evac_span, evac_bmap);
                        if (val != orig) slab->words[cursor + word] = (uint64_t)val;
                        mask &= mask - 1;
                    }
                    cursor += words;
                }
            }
        }
    }

    /* Defensive check in verifier mode: pinned roots/handles must never reference evacuating nurseries */
    if (__builtin_expect(_gc_verify_wb, 0)) {
        gc_evac_verify_ctx_t evac_ctx = { evac_base, evac_span };
        gc_aux_for_each_global_root_locked(gc_evac_verify_global_root_cb, &evac_ctx);
        gc_aux_for_each_handle_locked(gc_evac_verify_handle_cb, &evac_ctx);
    }

    /* Reclaim Phase: adjust lazy Major exact-bytes counter & release evacuated source nurseries */
    if (_major_marked_nursery_bytes >= exact_bytes_moved) {
        _major_marked_nursery_bytes -= exact_bytes_moved;
    } else {
        _major_marked_nursery_bytes = 0;
    }

    for (size_t i = 0; i < evac_count; i++) {
        unlink_and_release_nursery_locked(cands[i], force_major);
    }
    free(cands);

    _evac_cycles++;
    if (evac_count > targets_used) {
        _evac_nurseries_reclaimed += (evac_count - targets_used);
    }
    _evac_objects_moved += objs_moved;
    _evac_bytes_moved += exact_bytes_moved;
    if (_gc_stats_verbose) {
        _stw_evac_ns += gc_monotonic_ns() - t_evac_start;
    }
}

typedef struct {
    bool is_major;
    size_t *sp;
} gc_mark_handle_ctx_t;

static void gc_mark_global_root_cb(size_t idx, void **slot, void *ctx_raw)
{
    (void)idx;
    gc_mark_handle_ctx_t *ctx = (gc_mark_handle_ctx_t *)ctx_raw;
    uintptr_t candidate = (uintptr_t)(*slot);
    if (candidate != 0) {
        if (ctx->is_major) pin_nursery_for_ptr(candidate);
        try_mark_ptr_push(candidate, ctx->sp);
    }
}

static void gc_mark_handle_root_cb(size_t slot_idx, void *obj, void *ctx_raw)
{
    (void)slot_idx;
    gc_mark_handle_ctx_t *ctx = (gc_mark_handle_ctx_t *)ctx_raw;
    uintptr_t candidate = (uintptr_t)obj;
    if (candidate != 0) {
        if (ctx->is_major) pin_nursery_for_ptr(candidate);
        try_mark_ptr_push(candidate, ctx->sp);
    }
}

static void unown_nursery_from_threads_locked(gc_nursery_t *n)
{
    for (gc_thread_t *t = _threads_head; t != NULL; t = t->next) {
        if (t->nursery == n) t->nursery = NULL;
        if (t->stress_nursery == n) t->stress_nursery = NULL;
    }
    n->owned = false;
}

static void drain_remset_buf_locked(uintptr_t *entries, size_t *len, bool scan_children)
{
    for (size_t i = 0; i < *len; i++) {
        uintptr_t obj_ptr = entries[i];
        header_t *hp = (header_t *)(obj_ptr - Header_size);
        __atomic_store_n(hp, __atomic_load_n(hp, __ATOMIC_RELAXED) & ~HEADER_REMEMBERED_BIT, __ATOMIC_RELAXED);
        if (scan_children) {
            scan_object_children_only(obj_ptr);
        }
    }
    *len = 0;
}

static void drain_all_remsets_locked(bool scan_children)
{
    for (gc_thread_t *t = _threads_head; t != NULL; t = t->next) {
        drain_remset_buf_locked(t->remset, &t->remset_len, scan_children);
    }
    drain_remset_buf_locked(_orphan_remset, &_orphan_remset_len, scan_children);
}

static void drain_remset_buf_inc_locked(uintptr_t *entries, size_t *len)
{
    for (size_t i = 0; i < *len; i++) {
        uintptr_t obj_ptr = entries[i];
        header_t *hp = (header_t *)(obj_ptr - Header_size);
        header_t hdr = __atomic_load_n(hp, __ATOMIC_RELAXED);
        if ((hdr & HEADER_REMEMBERED_BIT) != 0) {
            __atomic_store_n(hp, hdr & ~HEADER_REMEMBERED_BIT, __ATOMIC_RELAXED);
        }
        if (gc_is_obj_marked((const void *)obj_ptr)) {
            scan_object_children_only(obj_ptr);
        } else if (Is_large_card_hdr(hdr)) {
            gc_large_t *lo = (gc_large_t *)(obj_ptr - GC_LARGE_HDR_OFFSET);
            lo->card_queued = 0;
            lo->card_all_dirty = 0;
            if (lo->cards != NULL) {
                memset(lo->cards, 0, lo->card_count);
            }
        }
    }
    *len = 0;
}

static void drain_all_remsets_inc_locked(void)
{
    for (gc_thread_t *t = _threads_head; t != NULL; t = t->next) {
        drain_remset_buf_inc_locked(t->remset, &t->remset_len);
    }
    drain_remset_buf_inc_locked(_orphan_remset, &_orphan_remset_len);
}

static void mark_all_roots_locked(bool is_major)
{
    /* 1. Mark roots across all active registered threads (skip THR_IDLE foreign host threads) */
    for (gc_thread_t *t = _threads_head; t != NULL; t = t->next) {
        /* Mark registered roots even for an idle host thread. Minor GC can
         * skip clean old arrays because their targets have sticky marks. */
        mark_scoped_ptr_arrays(t->scoped_ptr_arrays, is_major);
        mark_scanned_regions(t->scanned_regions, is_major);
        if (__atomic_load_n(&t->state, __ATOMIC_ACQUIRE) == THR_IDLE) {
            continue;
        }
        uintptr_t reg_base = (uintptr_t)&t->safepoint_regs;
        size_t reg_count = sizeof(jmp_buf) / sizeof(uintptr_t);
        size_t sp = 0;
        for (size_t i = 0; i < reg_count; i++) {
            uintptr_t rw = load_raw_stack_word(reg_base + i * sizeof(uintptr_t));
            if (rw != 0) {
                try_mark_root_ptr_push(rw, &sp);
            }
        }
        for (gc_host_saved_block_t *sb = t->saved_blocks; sb != NULL; sb = sb->prev) {
            uintptr_t sb_reg_base = (uintptr_t)&sb->safepoint_regs;
            for (size_t i = 0; i < reg_count; i++) {
                uintptr_t rw = load_raw_stack_word(sb_reg_base + i * sizeof(uintptr_t));
                if (rw != 0) {
                    try_mark_root_ptr_push(rw, &sp);
                }
            }
        }
        if (sp > 0) drain_mark_stack(&sp);

        if (t->safepoint_sp != 0 && t->root_start != 0) {
            uintptr_t lo = (t->safepoint_sp < t->root_start) ? t->safepoint_sp : t->root_start;
            uintptr_t hi = (t->safepoint_sp < t->root_start) ? t->root_start : t->safepoint_sp;
            mark_stack_range(lo, hi);
        }
    }

    /* 2. Mark registered global value slots & pinned StableHandles */
    {
        size_t sp = 0;
        gc_mark_handle_ctx_t hctx = { is_major, &sp };
        gc_aux_for_each_global_root_locked(gc_mark_global_root_cb, &hctx);
        gc_aux_for_each_handle_locked(gc_mark_handle_root_cb, &hctx);
        if (sp > 0) drain_mark_stack(&sp);
    }
}


static inline void gc_resume_mutators_locked(gc_thread_t *collector, uint64_t stw_start_ns, bool is_major, const char *pause_kind)
{
    if (_gc_stats_enabled && stw_start_ns != 0u) {
        uint64_t dt = gc_monotonic_ns() - stw_start_ns;
        _total_stw_ns += dt;
        if (dt > _max_stw_ns) _max_stw_ns = dt;
        if (is_major) _stw_major_ns += dt;
        else _stw_minor_ns += dt;
        if (__builtin_expect(_gc_stats_pauses && dt >= 8000000ULL, 0)) {
            fprintf(stderr, "[sidra-gc-pause] kind=%s ms=%.2f live_mb=%.1f alloc_mb=%.1f inc_slices=%zu\n",
                    pause_kind, (double)dt / 1e6,
                    (double)_last_live_bytes / (1024.0 * 1024.0),
                    (double)_inc_alloc_bytes_in_cycle / (1024.0 * 1024.0),
                    _inc_cycle_slices);
        }
    }
    if (collector != NULL) {
        gc_set_thread_state(collector, THR_RUNNING, __ATOMIC_SEQ_CST);
    }
    gc_aux_stw_bump_epoch_locked();
    __atomic_store_n(&__sdr_gc_stw_requested, 0, __ATOMIC_SEQ_CST);
    gc_aux_stw_set_in_progress_locked(0);
    sdr_cond_broadcast(&_stw_resume_cv);
}

static inline bool is_valid_heap_obj_for_wb(uintptr_t payload_ptr)
{
    if (payload_ptr == 0 || (payload_ptr & (WORD_SIZE - 1u)) != 0) return false;
    gc_nursery_t *nurs = find_nursery(payload_ptr);
    if (nurs != NULL) {
        uintptr_t hdr_addr = payload_ptr - Header_size;
        if (hdr_addr < nurs->base + GC_NURSERY_DATA_OFF || hdr_addr >= nurs->base + GC_NURSERY_SIZE) return false;
        size_t slot = (hdr_addr - nurs->base) >> 3;
        return (nurs->alloc_bits[slot >> 6] & (1ULL << (slot & 63u))) != 0;
    }
    gc_chunk_t *chunk = find_chunk(payload_ptr);
    if (chunk != NULL) {
        size_t pidx = (payload_ptr - chunk->base) >> GC_PAGE_SHIFT;
        if (pidx < chunk->first_data_page) return false;
        gc_page_t *page = &chunk->pages[pidx];
        if (page->state != GC_PAGE_INUSE) return false;
        uintptr_t hdr_addr = payload_ptr - Header_size;
        if (hdr_addr < page->base) return false;
        size_t off = hdr_addr - page->base;
        size_t slot_idx = fast_slot_index(off, page->size_class);
        if (slot_idx * page->slot_size != off) return false;
        return (page->alloc_bits[slot_idx >> 6] & (1ULL << (slot_idx & 63u))) != 0;
    }
    return find_large_obj(payload_ptr) != NULL;
}

static void verify_major_mark_closure_locked(void)
{
    /* Verify strong tri-color closure after Final Remark: no marked scannable object may
     * point to an unmarked valid heap object. */
    for (gc_nursery_t *n = _nurseries_head; n != NULL; n = n->next) {
        if (n->any_marked == 0 || n->is_noscan) continue;
        for (size_t w = GC_NURSERY_FIRST_BMAP_WORD; w < GC_NURSERY_BMAP_WORDS; w++) {
            uint64_t m = n->mark_bits[w];
            while (m != 0) {
                unsigned bit = (unsigned)__builtin_ctzll(m);
                m &= m - 1;
                size_t slot = (w << 6) + bit;
                uintptr_t hdr_addr = n->base + (slot << 3);
                header_t hdr = *(const header_t *)hdr_addr;
                if (Is_noscan_hdr(hdr)) continue;
                const uintptr_t *fields = (const uintptr_t *)(hdr_addr + Header_size);
                if (Has_ptr_mask_hdr(hdr)) {
                    uint64_t mask = Get_ptr_mask_hdr(hdr);
                    while (mask != 0) {
                        unsigned i = (unsigned)__builtin_ctzll(mask);
                        mask &= mask - 1;
                        uintptr_t val = fields[i];
                        if (val != 0 && is_valid_heap_obj_for_wb(val) && !gc_is_obj_marked((const void *)val)) {
                            gc_nursery_t *cn = find_nursery(val);
                            fprintf(stderr, "GC MAJOR CLOSURE ERROR (nursery parent=%p(base=%p,ns=%d) hdr=0x%llx slot=%u -> unmarked child=%p(cn=%p,ns=%d,am=%u) child_hdr=0x%llx pmark_head=%p def_len=%zu)\n",
                                    (void *)(hdr_addr + Header_size), (void *)n->base, (int)n->is_noscan,
                                    (unsigned long long)hdr, i,
                                    (void *)val, (void *)cn, cn ? (int)cn->is_noscan : -1,
                                    cn ? (unsigned)cn->any_marked : 99u,
                                    (unsigned long long)(*(const header_t *)(val - Header_size)),
                                    (void *)_pmark_head, _cmark_deferred_len);
                            abort();
                        }
                    }
                } else if (Is_typedesc_hdr(hdr)) {
                    uint32_t did = Get_typedesc_id_hdr(hdr);
                    const gc_type_desc_t *desc = gc_get_type_desc(did);
                    if (desc != NULL) {
                        size_t pw = Get_payload_words_hdr(hdr);
                        GC_FOR_EACH_TYPEDESC_RANGE(desc, pw, 0u, pw, idx, {
                            uintptr_t val = fields[idx];
                            if (val != 0 && is_valid_heap_obj_for_wb(val) && !gc_is_obj_marked((const void *)val)) {
                                fprintf(stderr, "GC MAJOR CLOSURE ERROR (nursery tdesc parent=%p hdr=0x%llx idx=%zu -> unmarked child=%p child_hdr=0x%llx)\n",
                                        (void *)(hdr_addr + Header_size), (unsigned long long)hdr, idx,
                                        (void *)val, (unsigned long long)(*(const header_t *)(val - Header_size)));
                                abort();
                            }
                        });
                    }
                }
            }
        }
    }
    for (gc_chunk_t *ch = _chunks_head; ch != NULL; ch = ch->next) {
        for (size_t i = ch->first_data_page; i < GC_PAGES_PER_CHUNK; i++) {
            gc_page_t *p = &ch->pages[i];
            if (p->state != GC_PAGE_INUSE || p->is_noscan) continue;
            for (size_t w = 0; w < GC_BITMAP_WORDS; w++) {
                uint64_t m = p->mark_bits[w];
                while (m != 0) {
                    unsigned bit = (unsigned)__builtin_ctzll(m);
                    m &= m - 1;
                    size_t slot_idx = (w << 6) + bit;
                    uintptr_t hdr_addr = p->base + slot_idx * p->slot_size;
                    header_t hdr = *(const header_t *)hdr_addr;
                    if (Is_noscan_hdr(hdr)) continue;
                    const uintptr_t *fields = (const uintptr_t *)(hdr_addr + Header_size);
                    if (Has_ptr_mask_hdr(hdr)) {
                        uint64_t mask = Get_ptr_mask_hdr(hdr);
                        while (mask != 0) {
                            unsigned k = (unsigned)__builtin_ctzll(mask);
                            mask &= mask - 1;
                            uintptr_t val = fields[k];
                            if (val != 0 && is_valid_heap_obj_for_wb(val) && !gc_is_obj_marked((const void *)val)) {
                                fprintf(stderr, "GC MAJOR CLOSURE ERROR (slab parent=%p hdr=0x%llx slot=%u -> unmarked child=%p child_hdr=0x%llx)\n",
                                        (void *)(hdr_addr + Header_size), (unsigned long long)hdr, k,
                                        (void *)val, (unsigned long long)(*(const header_t *)(val - Header_size)));
                                abort();
                            }
                        }
                    } else if (Is_typedesc_hdr(hdr)) {
                        uint32_t did = Get_typedesc_id_hdr(hdr);
                        const gc_type_desc_t *desc = gc_get_type_desc(did);
                        if (desc != NULL) {
                            size_t pw = Get_payload_words_hdr(hdr);
                            GC_FOR_EACH_TYPEDESC_RANGE(desc, pw, 0u, pw, idx, {
                                uintptr_t val = fields[idx];
                                if (val != 0 && is_valid_heap_obj_for_wb(val) && !gc_is_obj_marked((const void *)val)) {
                                    fprintf(stderr, "GC MAJOR CLOSURE ERROR (slab tdesc parent=%p hdr=0x%llx idx=%zu -> unmarked child=%p child_hdr=0x%llx)\n",
                                            (void *)(hdr_addr + Header_size), (unsigned long long)hdr, idx,
                                            (void *)val, (unsigned long long)(*(const header_t *)(val - Header_size)));
                                    abort();
                                }
                            });
                        }
                    }
                }
            }
        }
    }
    for (gc_large_t *lo = _large_head; lo != NULL; lo = lo->next) {
        if (!lo->marked) continue;
        uintptr_t hdr_addr = lo->payload_ptr - Header_size;
        header_t hdr = *(const header_t *)hdr_addr;
        if (Is_noscan_hdr(hdr)) continue;
        const uintptr_t *fields = (const uintptr_t *)lo->payload_ptr;
        if (Has_ptr_mask_hdr(hdr)) {
            uint64_t mask = Get_ptr_mask_hdr(hdr);
            while (mask != 0) {
                unsigned bit = (unsigned)__builtin_ctzll(mask);
                mask &= mask - 1;
                uintptr_t val = fields[bit];
                if (val != 0 && is_valid_heap_obj_for_wb(val) && !gc_is_obj_marked((const void *)val)) {
                    fprintf(stderr, "GC MAJOR CLOSURE ERROR (large masked parent=%p hdr=0x%llx bit=%u -> unmarked child=%p child_hdr=0x%llx)\n",
                            (void *)lo->payload_ptr, (unsigned long long)hdr, bit,
                            (void *)val, (unsigned long long)(*(const header_t *)(val - Header_size)));
                    abort();
                }
            }
        } else if (Is_typedesc_hdr(hdr)) {
            uint32_t did = Get_typedesc_id_hdr(hdr);
            const gc_type_desc_t *desc = gc_get_type_desc(did);
            if (desc != NULL) {
                GC_FOR_EACH_TYPEDESC_RANGE(desc, lo->payload_words, 0u, lo->payload_words, idx, {
                    uintptr_t val = fields[idx];
                    if (val != 0 && is_valid_heap_obj_for_wb(val) && !gc_is_obj_marked((const void *)val)) {
                        fprintf(stderr, "GC MAJOR CLOSURE ERROR (large tdesc parent=%p hdr=0x%llx idx=%zu -> unmarked child=%p child_hdr=0x%llx)\n",
                                (void *)lo->payload_ptr, (unsigned long long)hdr, idx,
                                (void *)val, (unsigned long long)(*(const header_t *)(val - Header_size)));
                        abort();
                    }
                });
            }
        }
        /* Note: conservative (unmasked, non-typedesc) objects are deferred and conservatively
         * scanned word-by-word during STW Final Remark rather than exact-slot verified here. */
    }
}

static void cmark_drain_deferred_locked(void)
{
    if (_cmark_deferred_len == 0) return;
    size_t sp = 0;
    for (size_t i = 0; i < _cmark_deferred_len; i++) {
        uintptr_t p = _cmark_deferred[i];
        if (gc_is_obj_marked((const void *)p)) {
            /* Flush accumulated `_mark_stack` items before `scan_object_children_only` reuses `_mark_stack[0..]`! */
            if (sp > 0) drain_mark_stack(&sp);
            header_t hdr = *(const header_t *)(p - Header_size);
            if (Is_large_card_hdr(hdr)) {
                gc_large_t *lo = (gc_large_t *)(p - GC_LARGE_HDR_OFFSET);
                lo->card_all_dirty = 1;
            }
            scan_object_children_only(p);
        } else {
            try_mark_ptr_push(p, &sp);
        }
    }
    if (sp > 0) drain_mark_stack(&sp);
    _cmark_deferred_len = 0;
}

static void gc_collect_locked(gc_thread_t *collector, bool force_major)
{
    /* Capture STW start before parking whenever stats are enabled or a time-budgeted
     * incremental Major slice can start, while keeping non-inc small-heap Minors clock-free. */
    bool may_time_inc = (_inc_slice_us > 0u)
                     && !force_major
                     && (_inc_mark_active
                         || ((_major_collections > 0 || _minor_collections > 0)
                             && _last_scannable_live_bytes >= _inc_mark_min_bytes));
    uint64_t stw_start_ns = (_gc_stats_enabled || may_time_inc) ? gc_monotonic_ns() : 0u;
    size_t prev_live_before_gc = _last_live_bytes;

    gc_aux_stw_set_in_progress_locked(1);
    gc_aux_stw_bump_epoch_locked();
    _large_ranges_ready = false;
    __atomic_store_n(&__sdr_gc_stw_requested, 1, __ATOMIC_SEQ_CST);

    if (collector != NULL) {
        gc_set_thread_state(collector, THR_PARKED, __ATOMIC_SEQ_CST);
    }

    while (!all_threads_parked_locked()) {
        sdr_cond_wait(&_stw_park_cv, &_gc_mu);
    }
    uint64_t t_after_park = _gc_stats_verbose ? gc_monotonic_ns() : 0u;
    if (_gc_stats_verbose) _stw_park_ns += t_after_park - stw_start_ns;

    /* Snapshot allocation budget AFTER parking so threads detaching during the park wait
     * have already flushed their `local_alloc_bytes` into `_bytes_alloc_since_gc`. */
    size_t alloc_before_gc = _bytes_alloc_since_gc;
    size_t scoped_live_bytes = 0;
    for (gc_thread_t *t = _threads_head; t != NULL; t = t->next) {
        if (t->local_alloc_bytes > 0) {
            alloc_before_gc = gc_budget_add(alloc_before_gc, t->local_alloc_bytes);
            _bytes_alloc_since_gc = gc_budget_add(_bytes_alloc_since_gc, t->local_alloc_bytes);
            t->local_alloc_bytes = 0;
        }
        scoped_live_bytes = gc_budget_add(scoped_live_bytes, t->scoped_ptr_bytes);
        scoped_live_bytes = gc_budget_add(scoped_live_bytes,
                                         t->scanned_region_slabs * sizeof(sdr_scanned_region_slab));
    }

    _alloc_bytes_since_major = gc_budget_add(_alloc_bytes_since_major, alloc_before_gc);
    bool is_major = false;

    /* Handle an already-active incremental or concurrent Major Mark cycle */
    if (_inc_mark_active) {
        bool was_conc = _conc_mark_running;
        if (was_conc) {
            cmark_stop_and_join_locked();
            cmark_free_snapshot_locked();
        }

        if (force_major) {
            /* Explicit gc_collect_major / gc_trim / OOM: discard partial mark and run
             * a clean synchronous Major GC so zero floating garbage survives. */
            if (was_conc) _conc_mark_aborted++;
            pmark_clear_queue_locked();
            _cmark_deferred_len = 0;
            _inc_mark_active = false;
            _inc_cycle_slices = 0;
            _inc_alloc_bytes_in_cycle = 0;
        } else {
            _inc_alloc_bytes_in_cycle = gc_budget_add(_inc_alloc_bytes_in_cycle, alloc_before_gc);
            bool finish_now = was_conc || (_inc_alloc_bytes_in_cycle >= inc_cycle_max_budget_locked());

            _gc_minor_in_progress = false;
            if (!was_conc) {
                _pmark_parallel_active = true;
                drain_all_remsets_inc_locked();
                _pmark_parallel_active = false;
                uint64_t t_after_remset = _gc_stats_verbose ? gc_monotonic_ns() : 0u;
                if (_gc_stats_verbose) _stw_remset_ns += t_after_remset - t_after_park;

                bool queue_empty = false;
                if (!finish_now) {
                    uint64_t slice_ns = _inc_slice_us * 1000ULL;
                    if (slice_ns > 0u && _inc_slice_trigger_bytes > 0u &&
                        alloc_before_gc > _inc_slice_trigger_bytes * 2u) {
                        uint64_t mult = (uint64_t)(alloc_before_gc / _inc_slice_trigger_bytes);
                        if (mult > 4u) mult = 4u;
                        slice_ns *= mult;
                    }
                    uint64_t deadline = (slice_ns > 0u) ? (gc_monotonic_ns() + slice_ns) : 0u;
                    queue_empty = pmark_run_slice_locked(_inc_use_workers, deadline, _inc_slice_objects);
                    uint64_t t_after_pmark = _gc_stats_verbose ? gc_monotonic_ns() : 0u;
                    if (_gc_stats_verbose) _stw_pmark_ns += t_after_pmark - t_after_remset;

                    if (!queue_empty) {
                        _inc_cycle_slices++;
                        _inc_slice_count++;
                        _bytes_alloc_since_gc = 0;
                        _gc_threshold_bytes = _inc_slice_trigger_bytes;
                        gc_resume_mutators_locked(collector, stw_start_ns, true, "inc-slice");
                        return;
                    }
                }
            }

            /* Final Remark: retire thread-local slabs, clear stale pins, re-scan all roots,
             * mutated old remsets, deferred young/conservative objects, and residual grey work */
            for (gc_nursery_t *n = _nurseries_head; n != NULL; n = n->next) {
                n->pinned = 0;
                n->evacuating = 0;
            }
            for (gc_thread_t *t = _threads_head; t != NULL; t = t->next) {
                for (size_t c = 0; c < GC_SLAB_BUCKETS; c++) {
                    t->local_pages[c] = NULL;
                    t->local_spare_pages[c] = NULL;
                    t->stress_pages[c] = NULL;
                }
            }
            uint64_t t_before_remark_roots = _gc_stats_verbose ? gc_monotonic_ns() : 0u;
            _pmark_parallel_active = true;
            mark_all_roots_locked(true);
            drain_all_remsets_inc_locked();
            cmark_drain_deferred_locked();
            uint64_t t_after_remark_roots = _gc_stats_verbose ? gc_monotonic_ns() : 0u;
            if (_gc_stats_verbose) _stw_roots_ns += t_after_remark_roots - t_before_remark_roots;

            (void)pmark_run_slice_locked(_inc_use_workers, 0u, 0u);
            _pmark_parallel_active = false;
            _inc_mark_active = false;
            _inc_cycle_slices = 0;
            _inc_alloc_bytes_in_cycle = 0;
            if (was_conc) _conc_mark_cycles++;
            is_major = true;
            if (__builtin_expect(_gc_verify_wb, 0)) {
                verify_major_mark_closure_locked();
            }
            uint64_t t_after_remark_pmark = _gc_stats_verbose ? gc_monotonic_ns() : 0u;
            if (_gc_stats_verbose) _stw_pmark_ns += t_after_remark_pmark - t_after_remark_roots;
            if (__builtin_expect(_gc_stats_pauses, 0)) {
                fprintf(stderr, "[sidra-gc-remark] roots=%.2fms pmark=%.2fms finish_now=%d conc=%d\n",
                        (double)(t_after_remark_roots - t_before_remark_roots) / 1e6,
                        (double)(t_after_remark_pmark - t_after_remark_roots) / 1e6,
                        finish_now ? 1 : 0,
                        was_conc ? 1 : 0);
            }
            goto phase_conc_and_sweep;
        }
    }

    /* Decide Minor vs Major GC using principled old-gen growth, effective live budget,
     * and bounded Major cadence whenever external cleanups are registered. */
    bool gen_enabled = __atomic_load_n(&_generational_enabled, __ATOMIC_RELAXED);
    bool stress_major = (_gc_stress_interval > 0)
                     && (_gc_stress_major_every > 0)
                     && (_consecutive_minors >= _gc_stress_major_every - 1u);
    size_t eff_live_now = gc_budget_add(gc_budget_add(_last_live_bytes, scoped_live_bytes),
                                        gc_aux_external_live_bytes_locked());
    size_t projected_old = gc_budget_add(_last_major_live_bytes, _old_bytes_grown_since_major);
    bool cleanup_major_due = (gc_aux_has_active_cleanups_locked() != 0)
                          && (_alloc_bytes_since_major >= _major_threshold_bytes);
    is_major = force_major
            || !gen_enabled
            || (__atomic_load_n(&_gc_mark_bits_dirty, __ATOMIC_ACQUIRE) != 0)
            || (_major_collections == 0 && _minor_collections == 0)
            || stress_major
            || cleanup_major_due
            || (eff_live_now >= _major_threshold_bytes)
            || (projected_old >= _major_threshold_bytes)
            || (gc_budget_add(_large_total_bytes, scoped_live_bytes) >= _major_threshold_bytes);

    /* Retire all thread-local slab caches (pages are reclassified from `_chunks_head`) */
    size_t cur_active_threads = 0;
    for (gc_thread_t *t = _threads_head; t != NULL; t = t->next) {
        if (__atomic_load_n(&t->state, __ATOMIC_RELAXED) != THR_IDLE) {
            cur_active_threads++;
        }
        for (size_t c = 0; c < GC_SLAB_BUCKETS; c++) {
            t->local_pages[c] = NULL;
            t->local_spare_pages[c] = NULL;
            t->stress_pages[c] = NULL;
        }
    }
    if (cur_active_threads == 0) cur_active_threads = 1u;

    if (!is_major && __builtin_expect(_gc_verify_wb, 0)) {
        verify_write_barriers_locked();
    }

    bool inc_enabled = (_inc_slice_us > 0u || _inc_slice_objects > 0u);
    bool use_incremental = is_major
                        && !force_major
                        && !_gc_shutting_down
                        && gen_enabled
                        && inc_enabled
                        && (_major_collections > 0 || _minor_collections > 0)
                        && (_last_scannable_live_bytes >= _inc_mark_min_bytes);

    if (is_major) {
        if (use_incremental) {
            /* Unown all thread nurseries so post-Initial-Mark allocations use fresh nurseries */
            for (gc_thread_t *t = _threads_head; t != NULL; t = t->next) {
                if (t->nursery != NULL) {
                    t->nursery->owned = false;
                    t->nursery = NULL;
                }
                if (t->stress_nursery != NULL) {
                    t->stress_nursery->owned = false;
                    t->stress_nursery = NULL;
                }
            }
            bool want_conc = __atomic_load_n(&_gc_conc_mark_enabled, __ATOMIC_ACQUIRE)
                          && !__atomic_load_n(&_gc_legacy_module_seen, __ATOMIC_ACQUIRE)
                          && !_gc_conc_mark_disabled
                          && !_gc_shutting_down
                          && (_inc_slice_objects == 0u)
                          && (_inc_slice_us > 0u);
            if (want_conc || _last_scannable_live_bytes >= PMARK_MIN_SCANNABLE_BYTES) {
                pmark_ensure_pool_locked();
                _inc_use_workers = (_pmark_worker_count > 0);
            } else {
                _inc_use_workers = false;
            }
            _pmark_parallel_active = true;
        } else if (_last_scannable_live_bytes >= PMARK_MIN_SCANNABLE_BYTES) {
            /* Engage parallel work-stealing mark pool only for substantial scannable Major GCs (>= 8 MB) */
            pmark_ensure_pool_locked();
            _pmark_parallel_active = (_pmark_worker_count > 0);
        } else {
            _pmark_parallel_active = false;
        }

        /* Clear all mark_bits and reset live_count across all in-use pages & large objects */
        for (gc_chunk_t *ch = _chunks_head; ch != NULL; ch = ch->next) {
            for (size_t i = ch->first_data_page; i < GC_PAGES_PER_CHUNK; i++) {
                gc_page_t *p = &ch->pages[i];
                if (p->state == GC_PAGE_INUSE) {
                    memset(p->mark_bits, 0, sizeof(p->mark_bits));
                    p->live_count = 0;
                }
            }
        }
        _unswept_nurseries_low = NULL;
        _unswept_nurseries_high = NULL;
        _unswept_nursery_exact_bytes = 0;
        _unswept_nursery_retired_bytes = 0;
        _major_marked_nursery_bytes = 0;
        _major_marked_nursery_objs = 0;
        __atomic_store_n(&_major_saw_conservative, 0, __ATOMIC_RELAXED);
        _inc_cycle_was_incremental = false;
        for (gc_nursery_t *n = _nurseries_head; n != NULL; n = n->next) {
            if (n->needs_sweep) {
                for (size_t w = GC_NURSERY_FIRST_BMAP_WORD; w < GC_NURSERY_BMAP_WORDS; w++) {
                    n->alloc_bits[w] &= n->mark_bits[w];
                    n->mark_bits[w] = 0;
                }
                n->needs_sweep = false;
            } else {
                memset(n->mark_bits + GC_NURSERY_FIRST_BMAP_WORD, 0,
                       (GC_NURSERY_BMAP_WORDS - GC_NURSERY_FIRST_BMAP_WORD) * sizeof(uint64_t));
            }
            n->live_count = 0;
            n->live_bytes = 0;
            n->any_marked = 0;
            n->pinned = 0;
            n->evacuating = 0;
            if (use_incremental) n->owned = false;
        }
        for (gc_large_t *lo = _large_head; lo != NULL; lo = lo->next) {
            lo->marked = false;
            lo->card_queued = 0;
            lo->card_all_dirty = 0;
            if (lo->cards != NULL) {
                memset(lo->cards, 0, lo->card_count);
            }
        }
        /* Clear all remembered bits & thread/orphan remsets */
        drain_all_remsets_locked(false);
    } else {
        /* Engage parallel work-stealing Minor Mark on substantial young collections or multicore */
        bool use_parallel_minor =
            (alloc_before_gc >= PMARK_MINOR_MIN_ALLOC_BYTES) ||
            (cur_active_threads >= 2u && alloc_before_gc >= 2u * 1024u * 1024u);
        if (use_parallel_minor) {
            pmark_ensure_pool_locked();
            _pmark_parallel_active = (_pmark_worker_count > 0);
        } else {
            _pmark_parallel_active = false;
        }
    }
    uint64_t t_after_clear = _gc_stats_verbose ? gc_monotonic_ns() : 0u;
    if (_gc_stats_verbose) _stw_clear_ns += t_after_clear - t_after_park;

    _gc_minor_in_progress = !is_major;

    mark_all_roots_locked(is_major);
    uint64_t t_after_roots = _gc_stats_verbose ? gc_monotonic_ns() : 0u;
    if (_gc_stats_verbose) _stw_roots_ns += t_after_roots - t_after_clear;

    /* 3. For Minor GC: trace remembered Old -> Young mutated containers and clear remsets */
    if (!is_major) {
        drain_all_remsets_locked(true);
    }
    uint64_t t_after_remset = _gc_stats_verbose ? gc_monotonic_ns() : 0u;
    if (_gc_stats_verbose) _stw_remset_ns += t_after_remset - t_after_roots;

    /* 3b. True Concurrent Tri-Color Major Mark vs STW-Sliced Incremental vs Synchronous Mark */
    if (use_incremental) {
        /* Enqueue pinned/root-reachable concurrent containers into `_pmark_head` */
        sdr_conc_mark_roots();
        _pmark_parallel_active = false;

        bool done = false;
        sdr_mutex_lock(&_pmark_mu);
        done = (_pmark_head == NULL);
        sdr_mutex_unlock(&_pmark_mu);

        bool use_concurrent = !done
                           && __atomic_load_n(&_gc_conc_mark_enabled, __ATOMIC_ACQUIRE)
                           && !__atomic_load_n(&_gc_legacy_module_seen, __ATOMIC_ACQUIRE)
                           && !_gc_conc_mark_disabled
                           && !_gc_shutting_down
                           && (_inc_slice_objects == 0u)
                           && (_inc_slice_us > 0u)
                           && (_pmark_worker_count > 0u);

        if (use_concurrent && cmark_build_snapshot_locked()) {
            _inc_mark_active = true;
            _inc_cycle_was_incremental = true;
            _inc_cycle_slices = 0;
            _inc_alloc_bytes_in_cycle = 0;
            _inc_cycle_start_live = eff_live_now;
            _bytes_alloc_since_gc = 0;
            _gc_threshold_bytes = inc_cycle_max_budget_locked();
            _cmark_assist_bytes_step = (_soft_mem_limit_bytes > 0) ? (1u * 1024u * 1024u) : (2u * 1024u * 1024u);
            _cmark_next_assist_bytes = _cmark_assist_bytes_step;
            cmark_start_workers_locked();
            gc_resume_mutators_locked(collector, stw_start_ns, true, "conc-init");
            return;
        }

        if (!done) {
            uint64_t deadline = (_inc_slice_us > 0u) ? (stw_start_ns + _inc_slice_us * 1000ULL) : 0u;
            if (_inc_slice_objects > 0u || deadline == 0u || gc_monotonic_ns() < deadline) {
                done = pmark_run_slice_locked(_inc_use_workers, deadline, _inc_slice_objects);
            }
        }
        uint64_t t_after_pmark = _gc_stats_verbose ? gc_monotonic_ns() : 0u;
        if (_gc_stats_verbose) _stw_pmark_ns += t_after_pmark - t_after_remset;

        if (!done) {
            _inc_mark_active = true;
            _inc_cycle_was_incremental = true;
            _inc_cycle_slices = 1u;
            _inc_slice_count++;
            _inc_alloc_bytes_in_cycle = 0;
            _inc_cycle_start_live = eff_live_now;
            _inc_slice_trigger_bytes = compute_inc_slice_trigger_locked(eff_live_now);
            _bytes_alloc_since_gc = 0;
            _gc_threshold_bytes = _inc_slice_trigger_bytes;
            gc_resume_mutators_locked(collector, stw_start_ns, true, "inc-init");
            return;
        }
    } else if (_pmark_parallel_active) {
        if (is_major) {
            pmark_run_parallel_drain_locked();
        } else {
            pmark_run_parallel_minor_drain_locked();
        }
        _pmark_parallel_active = false;
        uint64_t t_after_pmark = _gc_stats_verbose ? gc_monotonic_ns() : 0u;
        if (_gc_stats_verbose) _stw_pmark_ns += t_after_pmark - t_after_remset;
    }

phase_conc_and_sweep:;
    uint64_t t_before_conc = _gc_stats_verbose ? gc_monotonic_ns() : 0u;

    /* 4. Trace values held inside active/reachable Tasks, Channels, MVars, and Actors */
    sdr_conc_mark_roots();
    _gc_minor_in_progress = false;

    /* 5. Reclaim unreachable synchronization handles */
    sdr_conc_sweep_unreachable();
    uint64_t t_after_conc = _gc_stats_verbose ? gc_monotonic_ns() : 0u;
    if (_gc_stats_verbose) _stw_conc_ns += t_after_conc - t_before_conc;

    /* 5b. Phase 1 Cleanup: detach unreachable cleanup entries (ZERO user calls during STW!) */
    gc_aux_sweep_cleanups_locked(is_major ? 1 : 0);

    /* 6. Reclassify slab pages (ZERO per-object sweep during STW!) & release empty pages to OS */
    size_t total_live_bytes = 0;
    size_t scannable_live_bytes = 0;
    for (size_t c = 0; c < GC_SLAB_BUCKETS; c++) {
        _unswept_pages[c] = NULL;
        _full_pages[c] = NULL;
    }

    for (gc_chunk_t *ch = _chunks_head; ch != NULL; ch = ch->next) {
        gc_release_run_t rel = {0, 0};
        for (size_t i = ch->first_data_page; i < GC_PAGES_PER_CHUNK; i++) {
            gc_page_t *p = &ch->pages[i];
            if (p->state != GC_PAGE_INUSE) {
                release_run_flush(&rel);
                continue;
            }

            uint32_t lc = 0;
            for (size_t w = 0; w < GC_BITMAP_WORDS; w++) {
                lc += (uint32_t)__builtin_popcountll(p->mark_bits[w]);
            }
            p->live_count = (uint16_t)lc;

            if (lc == 0) {
                /* Entire 16 KB page is dead: coalesce contiguous pages to return RAM to OS in bulk */
                p->state = GC_PAGE_FREE;
                p->is_noscan = 0;
                p->free_cache = 0;
                p->free_word_idx = 0;
                memset(p->alloc_bits, 0, sizeof(p->alloc_bits));
                memset(p->mark_bits, 0, sizeof(p->mark_bits));
                if (__builtin_expect(_gc_poison_reclaimed, 0)) {
                    release_run_flush(&rel);
                    memset((void *)p->base, GC_POISON_BYTE, GC_PAGE_SIZE);
                } else {
                    release_run_add(&rel, p->base);
                }
                page_list_push(&_free_pages, p, PAGE_LIST_FREE);
                _free_page_count++;
            } else {
                release_run_flush(&rel);
                size_t pbytes = (size_t)lc * p->slot_size;
                total_live_bytes += pbytes;
                if (!p->is_noscan) scannable_live_bytes += pbytes;
                size_t b = slab_bucket(p->size_class, p->is_noscan != 0);
                if (lc < p->num_slots) {
                    if (__builtin_expect(_gc_poison_reclaimed, 0)) {
                        lazy_sweep_page(p);
                    }
                    page_list_push(&_unswept_pages[b], p, PAGE_LIST_UNSWEPT);
                } else {
                    page_list_push(&_full_pages[b], p, PAGE_LIST_FULL);
                }
            }
        }
        release_run_flush(&rel);
    }
    uint64_t t_after_slab = _gc_stats_verbose ? gc_monotonic_ns() : 0u;
    if (_gc_stats_verbose) _stw_slab_ns += t_after_slab - t_after_conc;

    /* 6b. Immix-style 128 B line reclamation, lazy Major nursery sweep & O(dirty) Minor sweep */
    size_t retired_nursery_bytes = 0;
    {
        bool lazy_major_nursery = is_major
                               && !__builtin_expect(_gc_poison_reclaimed, 0)
                               && (_soft_mem_limit_bytes == 0);
        bool do_madvise = (is_major || _soft_mem_limit_bytes > 0);
        size_t scan_count = 0;

        if (!is_major) {
            /* O(dirty) Minor GC nursery sweep: ONLY visit owned/mutated nurseries in `_dirty_nurseries`
             * instead of chasing all N thousand retired nurseries across 256 KB TLB boundaries! */
            gc_nursery_t *dirty_head = _dirty_nurseries;
            _dirty_nurseries = NULL;

            for (gc_nursery_t *n = dirty_head; n != NULL; n = n->dirty_next) {
                if (n->any_marked == 0) continue;
                if (scan_count >= _pnurs_cap) {
                    size_t ncap = (_pnurs_cap == 0) ? 128u : (_pnurs_cap * 2u);
                    gc_nursery_t **nl = (gc_nursery_t **)realloc(_pnurs_list, ncap * sizeof(gc_nursery_t *));
                    if (nl == NULL) abort();
                    _pnurs_list = nl;
                    _pnurs_cap = ncap;
                }
                _pnurs_list[scan_count++] = n;
            }

            if (scan_count >= 16u) {
                pmark_ensure_pool_locked();
                if (_pmark_worker_count > 0) {
                    _pnurs_count = scan_count;
                    _pnurs_do_madvise = do_madvise;
                    pmark_run_parallel_nursery_work_locked(PWORK_NURSERY_MINOR_SWEEP);
                } else {
                    for (size_t i = 0; i < scan_count; i++) {
                        nursery_sweep_minor_dirty(_pnurs_list[i], do_madvise);
                    }
                }
            } else {
                for (size_t i = 0; i < scan_count; i++) {
                    nursery_sweep_minor_dirty(_pnurs_list[i], do_madvise);
                }
            }

            gc_nursery_t *n = dirty_head;
            while (n != NULL) {
                gc_nursery_t *dnext = n->dirty_next;
                n->dirty_next = NULL;
                n->in_dirty_list = false;
                n->recycle_next = NULL;

                if (n->any_marked == 0) {
                    if (n->owned) {
                        if (__builtin_expect(_gc_poison_reclaimed, 0)) {
                            memset((void *)(n->base + GC_NURSERY_DATA_OFF), GC_POISON_BYTE, GC_NURSERY_DATA_BYTES);
                        }
                        n->cur = n->base + GC_NURSERY_DATA_OFF;
                        n->end = n->base + GC_NURSERY_SIZE;
                        n->scan_line = GC_NURSERY_LINES;
                        n->live_count = 0;
                        n->live_bytes = 0;
                        n->recyclable = false;
                        n->dirty_since_scan = true;
                        n->needs_sweep = false;
                        memset(n->alloc_bits + GC_NURSERY_FIRST_BMAP_WORD, 0,
                               (GC_NURSERY_BMAP_WORDS - GC_NURSERY_FIRST_BMAP_WORD) * sizeof(uint64_t));
                        memset(n->mark_bits + GC_NURSERY_FIRST_BMAP_WORD, 0,
                               (GC_NURSERY_BMAP_WORDS - GC_NURSERY_FIRST_BMAP_WORD) * sizeof(uint64_t));
                        memset(n->line_mark_bits + GC_NURSERY_FIRST_LINE_WORD, 0,
                               (GC_NURSERY_LINE_WORDS - GC_NURSERY_FIRST_LINE_WORD) * sizeof(uint64_t));
                        nursery_mark_dirty_locked(n);
                    } else {
                        if (n->prev != NULL) n->prev->next = n->next;
                        else _nurseries_head = n->next;
                        if (n->next != NULL) n->next->prev = n->prev;
                        nursery_table_remove_locked(n);
                        if (!__builtin_expect(_gc_poison_reclaimed, 0) &&
                            _soft_mem_limit_bytes == 0 &&
                            _free_nursery_count < _free_nursery_limit) {
                            n->next = NULL;
                            n->prev = NULL;
                            n->recycle_next = _free_nurseries;
                            _free_nurseries = n;
                            _free_nursery_count++;
                        } else if (!__builtin_expect(_gc_poison_reclaimed, 0)) {
                            n->next = NULL;
                            n->prev = NULL;
                            n->recycle_next = _pending_unmap_nurseries;
                            __atomic_store_n(&_pending_unmap_nurseries, n, __ATOMIC_RELEASE);
                        } else {
                            void *base_ptr = (void *)n->base;
                            void *raw_ptr = n->raw_base;
                            gc_vm_free_aligned(base_ptr, raw_ptr, GC_NURSERY_SIZE);
                        }
                    }
                } else {
                    if (n->recyclable) {
                        n->scan_line = GC_NURSERY_FIRST_LINE;
                        if (n->owned) {
                            if (!nursery_advance_hole_local(n, GC_NURSERY_MIN_HOLE_LINES * GC_NURSERY_LINE_SIZE)) {
                                unown_nursery_from_threads_locked(n);
                                n->recyclable = false;
                                n->dirty_since_scan = false;
                                n->scan_line = GC_NURSERY_LINES;
                                _clean_nursery_live_bytes += n->live_bytes;
                                if (!n->is_noscan) _clean_nursery_scannable_bytes += n->live_bytes;
                                _clean_nursery_retired_bytes += GC_NURSERY_SIZE;
                            } else {
                                n->recyclable = false;
                                n->dirty_since_scan = true;
                                nursery_mark_dirty_locked(n);
                                total_live_bytes += n->live_bytes;
                                if (!n->is_noscan) scannable_live_bytes += n->live_bytes;
                            }
                        } else {
                            n->dirty_since_scan = false;
                            _clean_nursery_live_bytes += n->live_bytes;
                            if (!n->is_noscan) _clean_nursery_scannable_bytes += n->live_bytes;
                            gc_nursery_t **rhead = (n->live_bytes < GC_NURSERY_DATA_BYTES / 2u)
                                                 ? &_recyclable_low_util
                                                 : &_recyclable_high_util;
                            n->recycle_next = *rhead;
                            *rhead = n;
                        }
                    } else {
                        if (n->owned) {
                            unown_nursery_from_threads_locked(n);
                        }
                        n->dirty_since_scan = false;
                        n->scan_line = GC_NURSERY_LINES;
                        _clean_nursery_live_bytes += n->live_bytes;
                        if (!n->is_noscan) _clean_nursery_scannable_bytes += n->live_bytes;
                        _clean_nursery_retired_bytes += GC_NURSERY_SIZE;
                    }
                }
                n = dnext;
            }

            total_live_bytes += _clean_nursery_live_bytes + _unswept_nursery_exact_bytes;
            scannable_live_bytes += _clean_nursery_scannable_bytes + _unswept_nursery_exact_bytes;
            retired_nursery_bytes = _clean_nursery_retired_bytes + _unswept_nursery_retired_bytes;
        } else {
            /* Major GC: rebuild dirty/clean/recyclable/unswept nursery partitions from `_nurseries_head` */
            _dirty_nurseries = NULL;
            _recyclable_low_util = NULL;
            _recyclable_high_util = NULL;
            _unswept_nurseries_low = NULL;
            _unswept_nurseries_high = NULL;
            _unswept_nursery_exact_bytes = 0;
            _unswept_nursery_retired_bytes = 0;
            _clean_nursery_live_bytes = 0;
            _clean_nursery_scannable_bytes = 0;
            _clean_nursery_retired_bytes = 0;

            for (gc_nursery_t *n = _nurseries_head; n != NULL; n = n->next) {
                n->dirty_next = NULL;
                n->in_dirty_list = false;
                if (n->any_marked == 0) continue;
                if (scan_count >= _pnurs_cap) {
                    size_t ncap = (_pnurs_cap == 0) ? 128u : (_pnurs_cap * 2u);
                    gc_nursery_t **nl = (gc_nursery_t **)realloc(_pnurs_list, ncap * sizeof(gc_nursery_t *));
                    if (nl == NULL) abort();
                    _pnurs_list = nl;
                    _pnurs_cap = ncap;
                }
                _pnurs_list[scan_count++] = n;
            }

            if (lazy_major_nursery) {
                if (_major_marked_nursery_objs > 0u) {
                    size_t avg = _major_marked_nursery_bytes / _major_marked_nursery_objs;
                    if (avg < 16u) avg = 16u;
                    if (avg > 512u) avg = 512u;
                    _ema_nursery_obj_bytes = avg;
                }
                if (scan_count >= 32u) {
                    pmark_ensure_pool_locked();
                    if (_pmark_worker_count > 0) {
                        _pnurs_count = scan_count;
                        pmark_run_parallel_nursery_count_locked();
                    } else {
                        for (size_t i = 0; i < scan_count; i++) {
                            nursery_count_live_fast(_pnurs_list[i]);
                        }
                    }
                } else {
                    for (size_t i = 0; i < scan_count; i++) {
                        nursery_count_live_fast(_pnurs_list[i]);
                    }
                }
            } else {
                if (scan_count >= 32u) {
                    pmark_ensure_pool_locked();
                    if (_pmark_worker_count > 0) {
                        _pnurs_count = scan_count;
                        _pnurs_do_madvise = do_madvise;
                        pmark_run_parallel_nursery_sweep_locked();
                    } else {
                        for (size_t i = 0; i < scan_count; i++) {
                            nursery_scan_lines_and_sweep(_pnurs_list[i], do_madvise);
                        }
                    }
                } else {
                    for (size_t i = 0; i < scan_count; i++) {
                        nursery_scan_lines_and_sweep(_pnurs_list[i], do_madvise);
                    }
                }
            }

            /* Pinned-Object Immix Opportunistic Evacuation: compact sparse unpinned nurseries
             * into dense fresh target nurseries and return reclaimed 256 KB blocks to the OS. */
            evacuate_sparse_nurseries_locked(force_major);

            gc_nursery_t *n = _nurseries_head;
            while (n != NULL) {
                gc_nursery_t *next = n->next;
                n->recycle_next = NULL;
                if (n->any_marked == 0) {
                    if (n->owned) {
                        if (__builtin_expect(_gc_poison_reclaimed, 0)) {
                            memset((void *)(n->base + GC_NURSERY_DATA_OFF), GC_POISON_BYTE, GC_NURSERY_DATA_BYTES);
                        }
                        n->cur = n->base + GC_NURSERY_DATA_OFF;
                        n->end = n->base + GC_NURSERY_SIZE;
                        n->scan_line = GC_NURSERY_LINES;
                        n->live_count = 0;
                        n->live_bytes = 0;
                        n->recyclable = false;
                        n->dirty_since_scan = true;
                        n->needs_sweep = false;
                        memset(n->alloc_bits + GC_NURSERY_FIRST_BMAP_WORD, 0,
                               (GC_NURSERY_BMAP_WORDS - GC_NURSERY_FIRST_BMAP_WORD) * sizeof(uint64_t));
                        memset(n->mark_bits + GC_NURSERY_FIRST_BMAP_WORD, 0,
                               (GC_NURSERY_BMAP_WORDS - GC_NURSERY_FIRST_BMAP_WORD) * sizeof(uint64_t));
                        memset(n->line_mark_bits + GC_NURSERY_FIRST_LINE_WORD, 0,
                               (GC_NURSERY_LINE_WORDS - GC_NURSERY_FIRST_LINE_WORD) * sizeof(uint64_t));
                        nursery_mark_dirty_locked(n);
                    } else {
                        if (n->prev != NULL) n->prev->next = n->next;
                        else _nurseries_head = n->next;
                        if (n->next != NULL) n->next->prev = n->prev;
                        nursery_table_remove_locked(n);
                        if (!__builtin_expect(_gc_poison_reclaimed, 0) &&
                            !force_major &&
                            _soft_mem_limit_bytes == 0 &&
                            _free_nursery_count < _free_nursery_limit) {
                            n->next = NULL;
                            n->prev = NULL;
                            n->recycle_next = _free_nurseries;
                            _free_nurseries = n;
                            _free_nursery_count++;
                        } else if (!__builtin_expect(_gc_poison_reclaimed, 0) && !force_major) {
                            n->next = NULL;
                            n->prev = NULL;
                            n->recycle_next = _pending_unmap_nurseries;
                            __atomic_store_n(&_pending_unmap_nurseries, n, __ATOMIC_RELEASE);
                        } else {
                            void *base_ptr = (void *)n->base;
                            void *raw_ptr = n->raw_base;
                            gc_vm_free_aligned(base_ptr, raw_ptr, GC_NURSERY_SIZE);
                        }
                    }
                } else if (lazy_major_nursery && n->needs_sweep) {
                    if (n->owned) {
                        unown_nursery_from_threads_locked(n);
                    }
                    _unswept_nursery_retired_bytes += GC_NURSERY_SIZE;
                    gc_nursery_t **uhead = (n->live_bytes < GC_NURSERY_DATA_BYTES / 2u)
                                         ? &_unswept_nurseries_low
                                         : &_unswept_nurseries_high;
                    n->recycle_next = *uhead;
                    *uhead = n;
                } else {
                    if (n->recyclable) {
                        n->scan_line = GC_NURSERY_FIRST_LINE;
                        if (n->owned) {
                            if (!nursery_advance_hole_local(n, GC_NURSERY_MIN_HOLE_LINES * GC_NURSERY_LINE_SIZE)) {
                                unown_nursery_from_threads_locked(n);
                                n->recyclable = false;
                                n->dirty_since_scan = false;
                                n->scan_line = GC_NURSERY_LINES;
                                _clean_nursery_live_bytes += n->live_bytes;
                                if (!n->is_noscan) _clean_nursery_scannable_bytes += n->live_bytes;
                                _clean_nursery_retired_bytes += GC_NURSERY_SIZE;
                            } else {
                                n->recyclable = false;
                                n->dirty_since_scan = true;
                                nursery_mark_dirty_locked(n);
                                total_live_bytes += n->live_bytes;
                                if (!n->is_noscan) scannable_live_bytes += n->live_bytes;
                            }
                        } else {
                            n->dirty_since_scan = false;
                            _clean_nursery_live_bytes += n->live_bytes;
                            if (!n->is_noscan) _clean_nursery_scannable_bytes += n->live_bytes;
                            gc_nursery_t **rhead = (n->live_bytes < GC_NURSERY_DATA_BYTES / 2u)
                                                 ? &_recyclable_low_util
                                                 : &_recyclable_high_util;
                            n->recycle_next = *rhead;
                            *rhead = n;
                        }
                    } else {
                        if (n->owned) {
                            unown_nursery_from_threads_locked(n);
                        }
                        n->dirty_since_scan = false;
                        n->scan_line = GC_NURSERY_LINES;
                        _clean_nursery_live_bytes += n->live_bytes;
                        if (!n->is_noscan) _clean_nursery_scannable_bytes += n->live_bytes;
                        _clean_nursery_retired_bytes += GC_NURSERY_SIZE;
                    }
                }
                n = next;
            }

            if (lazy_major_nursery) {
                _unswept_nursery_exact_bytes = _major_marked_nursery_bytes;
            }
            total_live_bytes += _clean_nursery_live_bytes + _unswept_nursery_exact_bytes;
            scannable_live_bytes += _clean_nursery_scannable_bytes + _unswept_nursery_exact_bytes;
            retired_nursery_bytes = _clean_nursery_retired_bytes + _unswept_nursery_retired_bytes;

            if (force_major) {
                drain_pending_unmap_nurseries_sync_locked();
            }
        }
    }

    /* 6c. Pressure-aware empty chunk reclamation on major GC */
    if (is_major) {
        size_t keep_chunks = (_soft_mem_limit_bytes > 0 || _free_page_count > GC_PAGES_PER_CHUNK) ? 0u : 1u;
        reclaim_empty_chunks_locked(keep_chunks);
    }
    uint64_t t_after_nursery = _gc_stats_verbose ? gc_monotonic_ns() : 0u;
    if (_gc_stats_verbose) _stw_nursery_ns += t_after_nursery - t_after_slab;

    /* 7. Sweep large objects (reuse <=256 KB blocks in cache or munmap back to OS!) */
    gc_large_t *lo = _large_head;
    while (lo != NULL) {
        gc_large_t *next = lo->next;
        if (lo->marked) {
            total_live_bytes += lo->map_size;
            header_t lhdr = *(const header_t *)(lo->payload_ptr - Header_size);
            if (!Is_noscan_hdr(lhdr)) {
                scannable_live_bytes += lo->map_size;
            }
        } else {
            if (lo->prev != NULL) lo->prev->next = lo->next;
            else _large_head = lo->next;
            if (lo->next != NULL) lo->next->prev = lo->prev;
            large_table_remove_locked(lo);
            free(lo->cards);
            lo->cards = NULL;
            lo->card_count = 0;
            size_t msz = lo->map_size;
            if (_large_total_bytes >= msz) _large_total_bytes -= msz;
            else _large_total_bytes = 0;
            if (!__builtin_expect(_gc_poison_reclaimed, 0) &&
                msz >= GC_PAGE_SIZE && msz <= LARGE_CACHE_MAX_BYTES &&
                _large_cache_bytes + msz <= _large_cache_limit_bytes) {
                size_t b = (msz >> GC_PAGE_SHIFT) - 1u;
                *(void **)lo = _large_cache_buckets[b];
                _large_cache_buckets[b] = (void *)lo;
                _large_cache_bytes += msz;
            } else {
                gc_vm_free_pages(lo, msz);
            }
        }
        lo = next;
    }
    uint64_t t_after_large = _gc_stats_verbose ? gc_monotonic_ns() : 0u;
    if (_gc_stats_verbose) _stw_large_ns += t_after_large - t_after_nursery;
    if (__builtin_expect(_gc_stats_pauses && is_major && (t_after_large - t_before_conc) >= 8000000ULL, 0)) {
        fprintf(stderr, "[sidra-gc-sweep] slab=%.2fms nurs=%.2fms large=%.2fms\n",
                (double)(t_after_slab - t_after_conc) / 1e6,
                (double)(t_after_nursery - t_after_slab) / 1e6,
                (double)(t_after_large - t_after_nursery) / 1e6);
    }

    __atomic_store_n(&_gc_epoch, _gc_epoch + 1u, __ATOMIC_RELAXED);
    _bytes_alloc_since_gc = 0;
    _last_live_bytes = total_live_bytes;
    _last_scannable_live_bytes = scannable_live_bytes;

    size_t active_threads = 0;
    for (gc_thread_t *t = _threads_head; t != NULL; t = t->next) {
        if (__atomic_load_n(&t->state, __ATOMIC_RELAXED) != THR_IDLE) {
            active_threads++;
        }
    }
    if (active_threads == 0) active_threads = 1u;
    _last_active_threads = active_threads;
    size_t thr_scale = (active_threads > 8u) ? 8u : active_threads;

    /* Unified effective live set: heap + scoped ptr arrays/regions + external ForeignPtr bytes */
    size_t effective_live = gc_budget_add(gc_budget_add(total_live_bytes, scoped_live_bytes),
                                          gc_aux_external_live_bytes_locked());

    /* Update exact old-gen net growth & EMA minor survival rate */
    if (is_major) {
        __atomic_store_n(&_gc_mark_bits_dirty, 0, __ATOMIC_RELEASE);
        /* Pressure-aware unified Scavenger: scale large-block cache & region slab pool from live/limit */
        size_t dynamic_cache_cap;
        if (_soft_mem_limit_bytes > 0) {
            size_t rem = (_soft_mem_limit_bytes > effective_live)
                       ? (_soft_mem_limit_bytes - effective_live)
                       : 0u;
            dynamic_cache_cap = rem / 8u;
            if (dynamic_cache_cap > 1024u * 1024u) dynamic_cache_cap = 1024u * 1024u;
        } else {
            dynamic_cache_cap = effective_live / 4u;
            if (dynamic_cache_cap < 1024u * 1024u) dynamic_cache_cap = 1024u * 1024u;
            if (dynamic_cache_cap > 48u * 1024u * 1024u) dynamic_cache_cap = 48u * 1024u * 1024u;
        }
        _large_cache_limit_bytes = dynamic_cache_cap;
        if (_large_cache_bytes > _large_cache_limit_bytes) {
            drain_large_cache_locked();
        }
        /* Scale free nursery pool with live set (16..128 nurseries = 4..32 MB) when unconstrained
         * to avoid mmap/munmap churn across Major GCs; drop to 0 under soft memory limit. */
        size_t dynamic_free_nurs = effective_live / (4u * GC_NURSERY_SIZE);
        size_t min_free_nurs = thr_scale * 4u;
        if (min_free_nurs < 16u) min_free_nurs = 16u;
        if (dynamic_free_nurs < min_free_nurs) dynamic_free_nurs = min_free_nurs;
        if (dynamic_free_nurs > 128u) dynamic_free_nurs = 128u;
        _free_nursery_limit = (_soft_mem_limit_bytes > 0) ? 0u : dynamic_free_nurs;
        drain_free_nurseries_locked(_soft_mem_limit_bytes > 0 ? 0u : dynamic_free_nurs);
        size_t region_keep = dynamic_cache_cap / sizeof(sdr_scanned_region_slab);
        if (region_keep > SDR_REGION_POOL_LIMIT) region_keep = SDR_REGION_POOL_LIMIT;
        sdr_scanned_region_trim(region_keep);
        _major_collections++;
        _consecutive_minors = 0;
        _last_major_live_bytes = effective_live;
        _last_major_retired_nursery_bytes = retired_nursery_bytes;
        _old_bytes_grown_since_major = 0;
        _alloc_bytes_since_major = 0;

        /* Target next Major heap = effective_live * (100 + gc_percent) / 100
         * Scale floor gently with active threads when unconstrained; drop to 512 KB under mem_limit. */
        size_t min_major_floor = (_soft_mem_limit_bytes == 0 && !_thresholds_custom)
                               ? ((4u + (thr_scale - 1u) * 2u) * 1024u * 1024u)
                               : (GC_PACER_MIN_FLOOR_BYTES * 2u);
        size_t growth_budget = gc_budget_mul_pct(effective_live, _gc_percent);
        if (growth_budget < min_major_floor) {
            growth_budget = min_major_floor;
        }
        size_t next_major = gc_budget_add(effective_live, growth_budget);
        if (_thresholds_custom && next_major < _init_threshold_bytes * 4u) {
            next_major = _init_threshold_bytes * 4u;
        }
        if (_soft_mem_limit_bytes > 0) {
            size_t headroom = (_soft_mem_limit_bytes > effective_live)
                            ? (_soft_mem_limit_bytes - effective_live)
                            : 0u;
            size_t soft_target = gc_budget_add(effective_live,
                                               (headroom / 2u > GC_PACER_MIN_FLOOR_BYTES)
                                                   ? (headroom / 2u)
                                                   : GC_PACER_MIN_FLOOR_BYTES);
            if (soft_target < next_major) next_major = soft_target;
        }
        _major_threshold_bytes = next_major;
    } else {
        _minor_collections++;
        _consecutive_minors++;
        size_t delta_live = (total_live_bytes > prev_live_before_gc)
                          ? (total_live_bytes - prev_live_before_gc)
                          : 0u;
        _old_bytes_grown_since_major = gc_budget_add(_old_bytes_grown_since_major, delta_live);
        size_t new_retired = (retired_nursery_bytes > _last_major_retired_nursery_bytes)
                           ? (retired_nursery_bytes - _last_major_retired_nursery_bytes)
                           : 0u;
        if (new_retired > _old_bytes_grown_since_major) {
            _old_bytes_grown_since_major = new_retired;
        }
        if (alloc_before_gc > 0) {
            double surv = (double)delta_live / (double)alloc_before_gc;
            if (surv > 1.0) surv = 1.0;
            _ema_minor_survival = 0.7 * _ema_minor_survival + 0.3 * surv;
        }
    }

    /* Adaptive Minor Pacer driven by (gc_percent, mem_limit, survival rate):
     * Slice the total Major growth budget (not the shrinking residual headroom!) to avoid
     * Zeno's paradox micro-minors right before hitting the Major threshold. */
    size_t major_headroom = (_major_threshold_bytes > effective_live)
                          ? (_major_threshold_bytes - effective_live)
                          : GC_PACER_MIN_FLOOR_BYTES;
    size_t major_budget = (_major_threshold_bytes > _last_major_live_bytes)
                        ? (_major_threshold_bytes - _last_major_live_bytes)
                        : major_headroom;
    size_t next_thresh;
    if (_ema_minor_survival < 0.20) {
        next_thresh = major_budget / 2u;
    } else if (_ema_minor_survival < 0.50) {
        next_thresh = major_budget / 3u;
    } else {
        next_thresh = major_budget / 4u;
    }
    /* Avoid tiny leftover tail minors when remaining headroom is within one slice */
    if (next_thresh > major_headroom) {
        next_thresh = major_headroom;
    }
    size_t min_minor_floor = (_soft_mem_limit_bytes == 0 && !_thresholds_custom)
                           ? (2u * 1024u * 1024u + (thr_scale - 1u) * 1024u * 1024u)
                           : GC_PACER_MIN_FLOOR_BYTES;
    if (_thresholds_custom && next_thresh < _init_threshold_bytes) {
        next_thresh = _init_threshold_bytes;
    }
    if (next_thresh < min_minor_floor) {
        next_thresh = min_minor_floor;
    }
    if (_soft_mem_limit_bytes > 0) {
        size_t soft_headroom = (_soft_mem_limit_bytes > effective_live)
                             ? ((_soft_mem_limit_bytes - effective_live) / 2u)
                             : GC_PACER_MIN_FLOOR_BYTES;
        if (soft_headroom < GC_PACER_MIN_FLOOR_BYTES) soft_headroom = GC_PACER_MIN_FLOOR_BYTES;
        if (next_thresh > soft_headroom) next_thresh = soft_headroom;
    }
    _gc_threshold_bytes = next_thresh;

    gc_resume_mutators_locked(collector, stw_start_ns, is_major, is_major ? "major-end" : "minor");
}

void gc_collect_major(void)
{
    gc_thread_t *self = _tls_thread;
    jmp_buf regs;
    uintptr_t sp_here = current_stack_sp();
    SDR_SAVE_REGS(regs);

    sdr_mutex_lock(&_gc_mu);
    if (self != NULL) {
        memcpy(&self->safepoint_regs, &regs, sizeof(jmp_buf));
        self->safepoint_sp = sp_here;
    }
    /* An earlier collector releases the mutex while waiting for us to
     * park. Join its safepoint instead of starting a second STW epoch. */
    if (_stw_in_progress && self != NULL) {
        gc_set_thread_state(self, THR_PARKED, __ATOMIC_SEQ_CST);
        if (all_threads_parked_locked()) sdr_cond_signal(&_stw_park_cv);
    }
    while (_stw_in_progress) {
        sdr_cond_wait(&_stw_resume_cv, &_gc_mu);
    }
    gc_collect_locked(self, true);
    sdr_mutex_unlock(&_gc_mu);
    gc_drain_cleanups_unlocked();
}

#if defined(_WIN32)
#include <intrin.h>
#endif

/* Public C entry capturing the exact `gc_init` frame address even at `-O0` (no extra wrapper frame). */
void gc_init(size_t init_size_words)
{
#if defined(_WIN32)
    /* On Win64 SEH, __builtin_frame_address(0) lowers to the bottom of gc_init's frame
     * (excluding sibling callees' upper locals); _AddressOfReturnAddress() yields caller SP - 8. */
    void *frame = _AddressOfReturnAddress();
#else
    void *frame = __builtin_frame_address(0);
#endif
    gc_init_with_stack(init_size_words, frame);
}

/* Internal bridges for pure Sidra GC core (`runtime/gc.sdr`) & auxiliary (`runtime/gc_aux.sdr`) modules */
gc_core_state_t *gc_internal_core_state(void)
{
    return &__sdr_gc_core;
}

void gc_internal_lock(void)
{
    sdr_mutex_lock(&_gc_mu);
}

void gc_internal_unlock(void)
{
    sdr_mutex_unlock(&_gc_mu);
}

void gc_internal_pmark_lock(void)
{
    sdr_mutex_lock(&_pmark_mu);
}

void gc_internal_pmark_unlock(void)
{
    sdr_mutex_unlock(&_pmark_mu);
}

void gc_internal_stw_wait_resume_locked(void)
{
    sdr_cond_wait(&_stw_resume_cv, &_gc_mu);
}

void gc_internal_stw_signal_park_locked(void)
{
    sdr_cond_signal(&_stw_park_cv);
}

typedef void *(*gc_alloc_slow_cb_t)(gc_thread_t *self, void *regs, uintptr_t sp_here, void *ctx);

__attribute__((noinline)) void *gc_internal_with_saved_regs(gc_alloc_slow_cb_t cb, void *ctx)
{
    gc_thread_t *self = _tls_thread;
    jmp_buf regs;
    SDR_SAVE_REGS(regs);
    uintptr_t sp_here = current_stack_sp();
    void *res = cb(self, &regs, sp_here, ctx);
    __asm__ volatile("" : : "r"(&regs) : "memory");
    return res;
}

void gc_internal_collect_locked(gc_thread_t *collector, int32_t force_major)
{
    gc_collect_locked(collector, force_major != 0);
}

void gc_internal_nursery_scan_lines_and_sweep(gc_nursery_t *n, int32_t do_madvise)
{
    nursery_scan_lines_and_sweep(n, do_madvise != 0);
}

void gc_internal_cmark_assist_unlocked(int32_t until_done, size_t work_limit)
{
    cmark_assist_unlocked(until_done != 0, work_limit);
}

void gc_internal_register_atexit_hooks(int32_t stats_enabled)
{
    if (stats_enabled != 0) {
        atexit(gc_print_stats_atexit);
    }
    /* Registered after gc_print_stats_atexit so LIFO atexit joins concurrent workers before stats/teardown. */
    atexit(gc_atexit_shutdown);
}

int32_t gc_internal_add_external_alloc_locked(size_t external_bytes)
{
    _bytes_alloc_since_gc = gc_budget_add(_bytes_alloc_since_gc, external_bytes);
    return (_bytes_alloc_since_gc >= _gc_threshold_bytes && !_stw_in_progress) ? 1 : 0;
}

void gc_internal_pin_nursery_for_ptr(uintptr_t addr)
{
    pin_nursery_for_ptr(addr);
}

int32_t gc_internal_mark_ptr(const void *payload_ptr)
{
    return gc_mark_ptr(payload_ptr) ? 1 : 0;
}

int32_t gc_internal_is_obj_marked(const void *payload_ptr)
{
    return gc_is_obj_marked(payload_ptr) ? 1 : 0;
}

bool gc_cleanup_cancel(int64_t token)
{
    return gc_aux_cleanup_cancel_i32(token) != 0;
}

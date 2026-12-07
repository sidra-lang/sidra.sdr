#ifndef GC_H
#define GC_H

#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#include "sdrvalue.h"

/* Relaxed/seq_cst atomic flag polled by LLVM-generated loop backedges & function prologues */
extern int32_t __sdr_gc_stw_requested;

void gc_init(size_t init_size_words);
void gc_init_with_stack(size_t init_size_words, void *stack_anchor);
void gc_enable_generational(void);
void gc_enable_generational_atomic(void);
void gc_register_root(void **slot);
void gc_run_globals_init_once(int32_t *state, void (*init_fn)(void));

/* Multicore thread lifecycle & cooperative safepoint / lock-free blocking-section protocol */
void gc_thread_attach(void *stack_anchor);
void gc_thread_detach(void);
void gc_safepoint_slow(void);
void gc_enter_blocking(void *jmp_buf_on_stack);
void gc_enter_blocking_capture(void);
void gc_leave_blocking(void);
void gc_enter_idle(void);
void gc_leave_idle(void);

/* Internal scheduler observation hooks used by `sdr_conc.c` */
#define GC_SCHED_STATE_RUNNING 0u
#define GC_SCHED_STATE_BLOCKED 1u
#define GC_SCHED_STATE_PARKED  2u
#define GC_SCHED_STATE_IDLE    3u
const uint64_t *gc_thread_sched_word_ptr(void);
bool gc_thread_is_blocking(void);
uint64_t gc_stw_epoch(void);
bool gc_stw_is_requested(void);

/* Allocation APIs */
/* Exact pointer-bitmap descriptor for >40-word objects and pointer-bearing arrays.
 * Contract: `desc` must have static/process lifetime, be writable (for lazy atomic
 * registration of `desc_id`), and be zero-initialized (`desc_id == 0`).
 *
 * When `GC_TDESC_ARRAY_FLAG` (bit 31 of `bitmap_words`) is clear, `bitmap_words` is
 * the number of 64-bit words in `bitmap[]` describing a fixed-layout object from word 0.
 * When `GC_TDESC_ARRAY_FLAG` is set, bits [0..30] give the repeating element stride in
 * machine words (`stride >= 1`); word 0 of the payload is the non-pointer `i64` array
 * length, elements start at word 1, and `bitmap[]` holds `(stride + 63) / 64` 64-bit
 * words describing the pointer offsets within each element. */
#define GC_TDESC_ARRAY_FLAG       0x80000000u
#define GC_TDESC_ARRAY_STRIDE(bw) ((bw) & 0x7FFFFFFFu)

typedef struct gc_type_desc_t {
    uint32_t desc_id;
    uint32_t bitmap_words;
    uint64_t bitmap[];
} gc_type_desc_t;

void *gc_alloc(size_t size_bytes);
void *gc_alloc_atomic(size_t size_bytes);
void *gc_alloc_atomic_uninit(size_t size_bytes);
void *gc_alloc_atomic_uninit_slab_v1(size_t size_bytes);
void *gc_alloc_masked(size_t size_bytes, uint64_t ptr_mask);
void *gc_alloc_masked_uninit(size_t size_bytes, uint64_t ptr_mask);
void *gc_alloc_typed(size_t size_bytes, gc_type_desc_t *desc);
void *gc_alloc_typed_array(size_t size_bytes, gc_type_desc_t *desc);

/* Compiler-owned MutArray storage. Offsets are static byte offsets of GC
 * pointer slots within each element. A single pointer at offset zero may
 * use a NULL offsets table. The returned payload starts with the i64 length. */
void *sdr_scoped_ptr_alloc(int64_t length, int64_t stride,
                          const uint32_t *offsets, int64_t slot_count);
void sdr_scoped_ptr_free(void *array);

/* Sticky generational write barrier (called on pointer mutations to Cell / MutArray) */
void gc_write_barrier(void *container_ptr);
void gc_write_barrier_slot(void *container_ptr, void *slot_ptr, size_t elem_bytes);

/* Diagnostics & explicit collection */
void gc_collect_major(void);
void gc_trim(void);
void gc_set_thresholds(size_t minor_bytes, size_t major_bytes);
void gc_set_percent(size_t gc_percent);
void gc_set_mem_limit(size_t soft_limit_bytes);
size_t gc_collection_count(void);
size_t gc_minor_collection_count(void);
size_t gc_major_collection_count(void);
size_t gc_heap_live_bytes(void);
size_t gc_wb_verify_count(void);
size_t gc_inc_mark_slice_count(void);
void gc_enable_conc_mark(void);
size_t gc_conc_mark_cycle_count(void);
size_t gc_conc_mark_aborted_count(void);
bool gc_conc_mark_is_active(void);
size_t gc_conc_mark_active_assisters(void);
size_t gc_conc_mark_assist_stw_yields(void);
size_t gc_parallel_minor_mark_count(void);
size_t gc_parallel_minor_sweep_count(void);
size_t gc_evac_nurseries_reclaimed(void);
size_t gc_evac_objects_moved(void);
size_t gc_evac_parallel_fixups(void);
size_t gc_evac_async_unmaps(void);

/* Embedded C/Swift host lifecycle & StableHandle table (GC-rooted opaque handles) */
void sidra_rt_init(void);
int64_t gc_host_enter(void *stack_anchor);
int64_t gc_host_enter_atomic(void *stack_anchor);
void gc_host_leave(int64_t token);
int64_t gc_handle_new(void *obj);
void *gc_handle_get(int64_t handle);
void *gc_handle_try_get(int64_t handle);
int32_t gc_handle_is_valid(int64_t handle);
void gc_handle_free(int64_t handle);

/* STW hooks used by `sdr_conc.c` to trace in-flight concurrent containers & finalize dead handles */
bool gc_is_obj_marked(const void *payload_ptr);
bool gc_mark_ptr(const void *payload_ptr);

/* Two-phase GC Cleanup (non-resurrecting finalizer) + External Memory Pressure accounting */
typedef void (*gc_cleanup_fn)(void *arg);
int64_t gc_cleanup_register(void *owner, gc_cleanup_fn fn, void *arg, size_t external_bytes);
bool gc_cleanup_cancel(int64_t token);
size_t gc_external_live_bytes(void);

/* GC-managed ForeignPtr (binds external raw pointer + cleanup + external bytes to a GC object) */
void *gc_foreign_ptr_new(void *raw_ptr, gc_cleanup_fn fn, size_t external_bytes);
void *gc_foreign_ptr_alloc(int64_t size_bytes);
void *gc_foreign_ptr_get(void *fp);

/* Scoped bump-pointer Arena for NoScan raw byte buffers (destroyed deterministically on scope exit) */
/* Internal NoScan regions. The handle is a zero-initialized two-pointer frame. */
typedef struct sdr_region_slab sdr_region_slab;
typedef struct {
    sdr_region_slab *head;
    sdr_region_slab *tail;
} sdr_region_t;
void *sdr_region_alloc(sdr_region_t *region, int64_t bytes);
void sdr_region_release(sdr_region_t *region);

/* Stack-owned frame, in lexical LIFO order on the allocating thread.
 * Keep the LP64 layout in sync with enterRegion in src/codegen.sdr. */
typedef struct sdr_scanned_region_slab sdr_scanned_region_slab;
typedef struct sdr_scanned_region {
    sdr_scanned_region_slab *head;
    sdr_scanned_region_slab *tail;
    struct sdr_scanned_region *next;
    sdr_scanned_region_slab *minor_boundary;
    size_t slab_count;
} sdr_scanned_region_t;
void sdr_region_scanned_enter(sdr_scanned_region_t *region);
void *sdr_region_scanned_alloc(sdr_scanned_region_t *region, uint64_t header);
void sdr_region_scanned_release(sdr_scanned_region_t *region);


#ifdef __DEBUG
#ifndef __DEBUG_OUT
#define __DEBUG_OUT stderr
#endif
#endif

#endif

#ifndef SDR_CONC_H
#define SDR_CONC_H

#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

/* Traced & swept by `gc_bitmap.c` during stop-the-world collection */
void sdr_conc_mark_roots(void);
void sdr_conc_sweep_unreachable(void);
void sdr_conc_on_shutdown(void);

/* Type-specialized LLVM trampolines:
 * - `sdr_thunk_runner_fn(cls_ptr)` invokes `() -> T` and returns a GC-allocated box holding `T`
 * - `sdr_actor_runner_fn(state_box, cls_ptr)` invokes `S -> R` and returns a GC-allocated box holding `R`
 */
typedef void *(*sdr_thunk_runner_fn)(void *cls_ptr);
typedef void *(*sdr_actor_runner_fn)(void *state_box, void *cls_ptr);

/* AtomicInt (`std.sync`) */
void *sdr_atomic64_new(int64_t init);
int64_t sdr_atomic64_load(void *a);
void sdr_atomic64_store(void *a, int64_t val);
int64_t sdr_atomic64_add(void *a, int64_t delta);
int32_t sdr_atomic64_cas(void *a, int64_t expected, int64_t desired);

/* MVar (`std.sync`) */
void *sdr_mvar_new(void *init_box, int32_t is_full);
void *sdr_mvar_take(void *mvar_handle);
void sdr_mvar_put(void *mvar_handle, void *val_box);
void *sdr_mvar_read(void *mvar_handle);
void *sdr_mvar_try_take(void *mvar_handle);

/* Chan (`std.sync`) */
void *sdr_chan_new64(int64_t capacity);
int32_t sdr_chan_send(void *chan_handle, void *val_box);
void *sdr_chan_recv(void *chan_handle);
void *sdr_chan_try_recv(void *chan_handle);
void sdr_chan_close(void *chan_handle);
int32_t sdr_chan_is_closed(void *chan_handle);

/* Task & Parallelism (`std.task`) */
void *sdr_task_spawn(sdr_thunk_runner_fn runner, void *cls_ptr);
void *sdr_task_await(void *task_handle);
int32_t sdr_task_is_ready(void *task_handle);
void sdr_task_wait_any64(void *mut_arr_ptr, int64_t count, int64_t timeout_ms);
int32_t sdr_conc_num_cpu(void);
int32_t sdr_conc_pool_worker_count(void);
uint64_t sdr_conc_pool_cap_hits(void);
uint64_t sdr_conc_pool_spawn_failures(void);
uint64_t sdr_conc_pool_stall_rescues(void);
uint64_t sdr_conc_pool_retire_completed(void);
uint32_t sdr_conc_pool_active_waiters(void);
void sdr_conc_sleep_ms(int32_t ms);
void sdr_conc_sleep_ms64(int64_t ms);

/* Structured data-parallel array tabulation (disjoint chunk writes, GC-safe) */
typedef void (*sdr_tabulate_chunk_fn64)(void *arr_ptr, int64_t lo, int64_t hi, void *cls_ptr);
void sdr_conc_par_tabulate64(void *arr_ptr, int64_t n, sdr_tabulate_chunk_fn64 chunk_fn, void *cls_ptr);

/* Actor (`std.actor`) */
void *sdr_actor_spawn(sdr_thunk_runner_fn init_runner, void *init_cls);
void *sdr_actor_call(void *actor_handle, sdr_actor_runner_fn runner, void *handler_cls);
void sdr_actor_send(void *actor_handle, sdr_actor_runner_fn runner, void *handler_cls);
void sdr_actor_stop(void *actor_handle);

#endif

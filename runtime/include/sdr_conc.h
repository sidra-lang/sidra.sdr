#ifndef SDR_CONC_H
#define SDR_CONC_H

#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

/* Shutdown hook registered via atexit */
void sdr_conc_on_shutdown(void);

/* Type-specialized LLVM trampolines:
 * - `sdr_thunk_runner_fn(cls_ptr)` invokes `() -> T` and returns an RC-allocated box holding `T`
 * - `sdr_actor_runner_fn(state_box, cls_ptr)` invokes `S -> R` and returns an RC-allocated box holding `R`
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

/* Worker scheduler state encoding in `sched_word` (bits [1:0] = state, bits [63:2] = epoch) */
#define SDR_CONC_SCHED_RUNNING 0u
#define SDR_CONC_SCHED_BLOCKED 1u
#define SDR_CONC_SCHED_PARKED  2u

/* Elastic pool monitor slot & pure evaluation step (used by pool_monitor_main and deterministic tests) */
typedef struct {
    bool in_use;                /* reserved (starting or active); protected by _pool_mu */
    bool active;                /* attached and registered sched_word; protected by _pool_mu */
    bool idle;                  /* sleeping on _pool_work_cv; protected by _pool_mu */
    uint64_t generation;        /* incremented on each reservation; resets monitor history */
    const uint64_t *sched_word; /* points into worker's TLS sched word; cleared BEFORE detach */

    /* Monitor-private observation state (read/written only by monitor under _pool_mu) */
    uint64_t mon_gen;
    bool mon_has_sample;
    uint64_t mon_last_word;
    int64_t mon_blocked_since_ns;
    uint64_t mon_pop_seq_seen;
    uint64_t mon_epoch_at_pop;
    bool mon_saw_block_in_stall;
} sdr_conc_mon_slot_t;

typedef struct {
    int32_t to_spawn;
    int32_t confirmed_blocked;
    int32_t unconfirmed_blocked;
    bool any_block_activity_in_stall;
    bool stall_rescue;
    bool wake_idle;
} sdr_conc_mon_eval_t;

void sdr_conc_mon_eval_step(
    sdr_conc_mon_slot_t *slots,
    int32_t max_workers,
    int32_t core_workers,
    int32_t workers_total,
    int32_t workers_starting,
    int32_t idle_count,
    size_t q_len,
    uint64_t pop_seq,
    int64_t last_pop_ns,
    int64_t now_ns,
    sdr_conc_mon_eval_t *out);

/* Structured data-parallel array tabulation (disjoint chunk writes, Biased ST->MT RC safe) */
typedef void (*sdr_tabulate_chunk_fn64)(void *arr_ptr, int64_t lo, int64_t hi, void *cls_ptr);
void sdr_conc_par_tabulate64(void *arr_ptr, int64_t n, sdr_tabulate_chunk_fn64 chunk_fn, void *cls_ptr);

/* Actor (`std.actor`) */
void *sdr_actor_spawn(sdr_thunk_runner_fn init_runner, void *init_cls);
void *sdr_actor_call(void *actor_handle, sdr_actor_runner_fn runner, void *handler_cls);
void sdr_actor_send(void *actor_handle, sdr_actor_runner_fn runner, void *handler_cls);
void sdr_actor_stop(void *actor_handle);

#endif

#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE
#endif
#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE
#endif
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include "../include/sdr_conc.h"
#include "../include/gc.h"
#include "../include/sdr_os_thread.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if !defined(_WIN32)
#include <time.h>
#include <unistd.h>
#endif

extern int64_t sdr_sys_time_mono_ns(void);
extern void sdr_sys_sleep_ms(int64_t ms);

static inline void conc_keep_alive(void *p)
{
#if defined(__GNUC__) || defined(__clang__)
    __asm__ volatile("" : "+r"(p) : : "memory");
#else
    void *volatile sink = p;
    (void)sink;
#endif
}

/* ============================================================================
 * GC-Tracked Concurrent Object Registry
 * ============================================================================ */

typedef enum {
    CONC_KIND_MVAR = 1,
    CONC_KIND_CHAN = 2,
    CONC_KIND_TASK = 3,
    CONC_KIND_ACTOR = 4,
} sdr_conc_kind_t;

typedef struct sdr_conc_hdr_t {
    sdr_conc_kind_t kind;
    void *gc_handle;         /* Payload pointer on GC heap holding `sdr_conc_hdr_t *` */
    bool pinned_active;      /* True while a Task/Actor is actively executing */
    struct sdr_conc_hdr_t *next;
    struct sdr_conc_hdr_t *prev;
} sdr_conc_hdr_t;

static sdr_mutex_t _reg_mu = SDR_MUTEX_INIT;
static sdr_conc_hdr_t *_reg_head = NULL;

static void reg_insert(sdr_conc_hdr_t *node)
{
    sdr_mutex_lock(&_reg_mu);
    node->prev = NULL;
    node->next = _reg_head;
    if (_reg_head != NULL) {
        _reg_head->prev = node;
    }
    _reg_head = node;
    sdr_mutex_unlock(&_reg_mu);
}

static void *conc_obj_alloc(sdr_conc_kind_t kind, size_t obj_size, bool pinned_active, void **out_handle)
{
    void **handle = (void **)gc_alloc_atomic(sizeof(void *));
    sdr_conc_hdr_t *hdr = (sdr_conc_hdr_t *)calloc(1, obj_size);
    if (hdr == NULL) abort();
    hdr->kind = kind;
    hdr->gc_handle = (void *)handle;
    hdr->pinned_active = pinned_active;
    *handle = hdr;
    *out_handle = (void *)handle;
    return (void *)hdr;
}

/* Lock-order-safe condition wait:
 * Releases `mu` BEFORE `gc_leave_blocking()` so a waking thread NEVER holds an object mutex while waiting for STW!
 */
static void cond_wait_gc_safe(sdr_cond_t *cv, sdr_mutex_t *mu)
{
    jmp_buf jb;
    SDR_SAVE_REGS(jb);
    gc_enter_blocking(&jb);
    sdr_cond_wait(cv, mu);
    sdr_mutex_unlock(mu);
    gc_leave_blocking();
    sdr_mutex_lock(mu);
}

static bool cond_timedwait_ms_gc_safe(sdr_cond_t *cv, sdr_mutex_t *mu, uint32_t timeout_ms)
{
    jmp_buf jb;
    SDR_SAVE_REGS(jb);
    gc_enter_blocking(&jb);
    bool timed_out = sdr_cond_timedwait_ms(cv, mu, timeout_ms);
    sdr_mutex_unlock(mu);
    gc_leave_blocking();
    sdr_mutex_lock(mu);
    return timed_out;
}

/* ============================================================================
 * AtomicInt (`std.sync`)
 * ============================================================================ */

void *sdr_atomic64_new(int64_t init)
{
    int64_t *slot = (int64_t *)gc_alloc_atomic(sizeof(int64_t));
    __atomic_store_n(slot, init, __ATOMIC_SEQ_CST);
    return (void *)slot;
}

int64_t sdr_atomic64_load(void *a)
{
    return __atomic_load_n((int64_t *)a, __ATOMIC_SEQ_CST);
}

void sdr_atomic64_store(void *a, int64_t val)
{
    __atomic_store_n((int64_t *)a, val, __ATOMIC_SEQ_CST);
}

int64_t sdr_atomic64_add(void *a, int64_t delta)
{
    return __atomic_fetch_add((int64_t *)a, delta, __ATOMIC_SEQ_CST);
}

int32_t sdr_atomic64_cas(void *a, int64_t expected, int64_t desired)
{
    int64_t exp = expected;
    bool ok = __atomic_compare_exchange_n(
        (int64_t *)a, &exp, desired, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
    return ok ? 1 : 0;
}

/* ============================================================================
 * MVar (`std.sync`)
 * ============================================================================ */

typedef struct {
    sdr_conc_hdr_t hdr;
    sdr_mutex_t mu;
    sdr_cond_t full_cv;
    sdr_cond_t empty_cv;
    bool is_full;
    void *val_box;
} sdr_mvar_t;

void *sdr_mvar_new(void *init_box, int32_t is_full)
{
    volatile void *keep_box = init_box;
    void *handle = NULL;
    sdr_mvar_t *m = (sdr_mvar_t *)conc_obj_alloc(CONC_KIND_MVAR, sizeof(sdr_mvar_t), false, &handle);

    sdr_mutex_init(&m->mu);
    sdr_cond_init(&m->full_cv);
    sdr_cond_init(&m->empty_cv);
    m->is_full = (is_full != 0);
    m->val_box = (is_full != 0) ? (void *)keep_box : NULL;

    reg_insert(&m->hdr);
    return handle;
}

void *sdr_mvar_take(void *mvar_handle)
{
    sdr_mvar_t *m = *(sdr_mvar_t **)mvar_handle;
    sdr_mutex_lock(&m->mu);
    while (!m->is_full) {
        cond_wait_gc_safe(&m->full_cv, &m->mu);
    }
    void *out = m->val_box;
    m->val_box = NULL;
    m->is_full = false;
    sdr_cond_signal(&m->empty_cv);
    sdr_mutex_unlock(&m->mu);
    conc_keep_alive(mvar_handle);
    return out;
}

void sdr_mvar_put(void *mvar_handle, void *val_box)
{
    sdr_mvar_t *m = *(sdr_mvar_t **)mvar_handle;
    sdr_mutex_lock(&m->mu);
    while (m->is_full) {
        cond_wait_gc_safe(&m->empty_cv, &m->mu);
    }
    m->val_box = val_box;
    m->is_full = true;
    sdr_cond_broadcast(&m->full_cv);
    sdr_mutex_unlock(&m->mu);
    conc_keep_alive(mvar_handle);
}

void *sdr_mvar_read(void *mvar_handle)
{
    sdr_mvar_t *m = *(sdr_mvar_t **)mvar_handle;
    sdr_mutex_lock(&m->mu);
    while (!m->is_full) {
        cond_wait_gc_safe(&m->full_cv, &m->mu);
    }
    void *out = m->val_box;
    sdr_mutex_unlock(&m->mu);
    conc_keep_alive(mvar_handle);
    return out;
}

void *sdr_mvar_try_take(void *mvar_handle)
{
    sdr_mvar_t *m = *(sdr_mvar_t **)mvar_handle;
    sdr_mutex_lock(&m->mu);
    void *out = NULL;
    if (m->is_full) {
        out = m->val_box;
        m->val_box = NULL;
        m->is_full = false;
        sdr_cond_signal(&m->empty_cv);
    }
    sdr_mutex_unlock(&m->mu);
    return out;
}

/* ============================================================================
 * Chan (`std.sync`) — Bounded & Unbounded MPMC Ring Queue
 * ============================================================================ */

typedef struct {
    sdr_conc_hdr_t hdr;
    sdr_mutex_t mu;
    sdr_cond_t not_empty_cv;
    sdr_cond_t not_full_cv;
    bool bounded;
    bool closed;
    size_t max_cap;
    size_t buf_cap;
    size_t head;
    size_t len;
    void **buf;
} sdr_chan_t;

void *sdr_chan_new64(int64_t capacity)
{
    int32_t cap32 = capacity > INT32_MAX ? INT32_MAX : (capacity < 0 ? 0 : (int32_t)capacity);
    void *handle = NULL;
    sdr_chan_t *ch = (sdr_chan_t *)conc_obj_alloc(CONC_KIND_CHAN, sizeof(sdr_chan_t), false, &handle);

    sdr_mutex_init(&ch->mu);
    sdr_cond_init(&ch->not_empty_cv);
    sdr_cond_init(&ch->not_full_cv);

    if (cap32 > 0) {
        ch->bounded = true;
        ch->max_cap = (size_t)cap32;
        ch->buf_cap = (size_t)cap32;
    } else {
        ch->bounded = false;
        ch->max_cap = 0;
        ch->buf_cap = 16;
    }
    ch->buf = (void **)calloc(ch->buf_cap, sizeof(void *));
    if (ch->buf == NULL) abort();

    reg_insert(&ch->hdr);
    return handle;
}

static void chan_grow_locked(sdr_chan_t *ch)
{
    size_t new_cap = ch->buf_cap * 2;
    void **nb = (void **)calloc(new_cap, sizeof(void *));
    if (nb == NULL) abort();
    for (size_t i = 0; i < ch->len; i++) {
        nb[i] = ch->buf[(ch->head + i) % ch->buf_cap];
    }
    free(ch->buf);
    ch->buf = nb;
    ch->buf_cap = new_cap;
    ch->head = 0;
}

int32_t sdr_chan_send(void *chan_handle, void *val_box)
{
    sdr_chan_t *ch = *(sdr_chan_t **)chan_handle;
    sdr_mutex_lock(&ch->mu);
    while (!ch->closed && ch->bounded && ch->len >= ch->max_cap) {
        cond_wait_gc_safe(&ch->not_full_cv, &ch->mu);
    }
    if (ch->closed) {
        sdr_mutex_unlock(&ch->mu);
        conc_keep_alive(chan_handle);
        return 0;
    }
    if (!ch->bounded && ch->len >= ch->buf_cap) {
        chan_grow_locked(ch);
    }
    size_t tail = (ch->head + ch->len) % ch->buf_cap;
    ch->buf[tail] = val_box;
    ch->len++;
    sdr_cond_signal(&ch->not_empty_cv);
    sdr_mutex_unlock(&ch->mu);
    conc_keep_alive(chan_handle);
    return 1;
}

static void *chan_recv_impl(void *chan_handle, bool blocking)
{
    sdr_chan_t *ch = *(sdr_chan_t **)chan_handle;
    sdr_mutex_lock(&ch->mu);
    if (blocking) {
        while (ch->len == 0 && !ch->closed) {
            cond_wait_gc_safe(&ch->not_empty_cv, &ch->mu);
        }
    }
    if (ch->len == 0) {
        sdr_mutex_unlock(&ch->mu);
        conc_keep_alive(chan_handle);
        return NULL;
    }
    void *item = ch->buf[ch->head];
    ch->buf[ch->head] = NULL;
    ch->head = (ch->head + 1) % ch->buf_cap;
    ch->len--;
    if (ch->bounded) {
        sdr_cond_signal(&ch->not_full_cv);
    }
    sdr_mutex_unlock(&ch->mu);
    conc_keep_alive(chan_handle);
    return item;
}

void *sdr_chan_recv(void *chan_handle)
{
    return chan_recv_impl(chan_handle, true);
}

void *sdr_chan_try_recv(void *chan_handle)
{
    return chan_recv_impl(chan_handle, false);
}

void sdr_chan_close(void *chan_handle)
{
    sdr_chan_t *ch = *(sdr_chan_t **)chan_handle;
    sdr_mutex_lock(&ch->mu);
    ch->closed = true;
    sdr_cond_broadcast(&ch->not_empty_cv);
    sdr_cond_broadcast(&ch->not_full_cv);
    sdr_mutex_unlock(&ch->mu);
}

int32_t sdr_chan_is_closed(void *chan_handle)
{
    sdr_chan_t *ch = *(sdr_chan_t **)chan_handle;
    sdr_mutex_lock(&ch->mu);
    bool c = ch->closed;
    sdr_mutex_unlock(&ch->mu);
    return c ? 1 : 0;
}

/* ============================================================================
 * Blocking-Aware Elastic Thread Pool & Safe `Task a` (`std.conc`)
 * ============================================================================ */

typedef enum {
    TASK_EXTERNAL = 0, /* calloc default: actorCall or non-pool task; never in _pool_q */
    TASK_QUEUED   = 1, /* linked in _pool_q; eligible for worker pop or pool-worker self-help */
    TASK_RUNNING  = 2, /* claimed by a worker or self-helping pool worker */
    TASK_DONE     = 3, /* completed; res_box published */
} sdr_task_state_t;

typedef struct sdr_task_t {
    sdr_conc_hdr_t hdr;
    sdr_thunk_runner_fn runner;
    void *cls_ptr;
    void *res_box;
    int32_t done;              /* atomic: 0 = pending, 1 = completed */
    sdr_task_state_t state;    /* protected by _pool_mu */
    bool is_pool_task;         /* true for compute-pool tasks; false for dedicated-thread Actor calls */
    uint32_t active_refs;      /* protected by _pool_mu: keeps task pinned while awaited/self-helped */
    uint32_t waiting_readers;  /* protected by _pool_mu: count of waiters sleeping on _task_done_cv */
    struct sdr_task_t *q_prev; /* doubly-linked FIFO queue (protected by _pool_mu) */
    struct sdr_task_t *q_next;
} sdr_task_t;

#define SDR_POOL_MIN_MAX_WORKERS   128
#define SDR_POOL_DEFAULT_CAP       512
#define SDR_POOL_HARD_CAP          4096
#define SDR_MAX_SELF_HELP_DEPTH    32u
#define SDR_HARD_SELF_HELP_DEPTH   256u
#define SDR_MON_GRACE_NS           2000000LL      /* 2 ms persistent-block confirmation */
#define SDR_MON_STALL_NS           25000000LL     /* 25 ms fragmented short-wait rescue */
#define SDR_MON_MAX_BATCH          4
#define SDR_POOL_DEFAULT_IDLE_MS   30000LL        /* 30 s monotonic idle retirement */

typedef sdr_conc_mon_slot_t pool_worker_slot_t;

typedef enum {
    WAIT_KIND_NONE = 0,
    WAIT_KIND_AWAIT = 1,
    WAIT_KIND_WAIT_ANY_UNTIMED = 2
} pool_wait_kind_t;

typedef struct {
    pool_wait_kind_t kind;
    sdr_task_t *await_task;
    uint32_t self_help_depth;
    sdr_task_t **wait_any_tasks;
    int32_t wait_any_n;
    int32_t wait_any_target;
} pool_worker_wait_t;

typedef enum {
    EXHAUST_NO = 0,
    EXHAUST_WAKE_SOFT = 1,
    EXHAUST_CONFIRMED = 2
} pool_exhaust_t;

static sdr_once_t _pool_once = SDR_ONCE_INIT;
static sdr_mutex_t _pool_mu = SDR_MUTEX_INIT;
/* Initialized once dynamically via sdr_mono_cond_init() inside pool_init_once() (no POSIX double-init). */
static sdr_mono_cond_t _pool_work_cv;
static sdr_mono_cond_t _mon_cv;
/* Statically initialized so actorCall-only processes can await without pool_init_once(). */
static sdr_cond_t _task_done_cv = SDR_COND_INIT;
static sdr_cond_t _wait_any_cv = SDR_COND_INIT;

static sdr_task_t *_pool_q_head = NULL;
static sdr_task_t *_pool_q_tail = NULL;
static size_t _pool_q_len = 0;
static int64_t _pool_last_pop_ns = 0;
static uint64_t _pool_pop_seq = 0;
static uint32_t _wait_any_waiters = 0;
static uint32_t _pool_active_waiters = 0;
static uint32_t _pool_soft_depth_waiters = 0; /* pool workers >= soft cap waiting on a queued target (< hard cap) */
static uint32_t _pool_hard_depth_waiters = 0; /* pool workers >= hard cap waiting on a queued target */

static int32_t _pool_core_workers = 0;
static int32_t _pool_max_workers = 0;
static int32_t _pool_workers_total = 0;
static int32_t _pool_workers_starting = 0;
static int32_t _pool_idle_count = 0;
static int64_t _pool_idle_retire_ns = SDR_POOL_DEFAULT_IDLE_MS * 1000000LL;
static pool_worker_slot_t *_worker_slots = NULL;
static pool_worker_wait_t *_worker_waits = NULL;

static bool _mon_started = false;
static bool _mon_awake = false;
static int32_t _pool_shutting_down = 0; /* atomic: set by sdr_conc_on_shutdown() */
static uint64_t _pool_stat_cap_hits = 0;
static uint64_t _pool_stat_spawn_failures = 0;
static uint64_t _pool_stat_stall_rescues = 0;
static uint64_t _pool_stat_retire_completed = 0; /* atomic: incremented AFTER gc_thread_detach() */

static _Thread_local bool _tls_is_pool_worker = false;
static _Thread_local uint32_t _tls_self_help_depth = 0;
static _Thread_local pool_worker_wait_t *_tls_worker_wait = NULL;

static int32_t _cached_hw_cpus = 0;

void sdr_conc_on_shutdown(void)
{
    __atomic_store_n(&_pool_shutting_down, 1, __ATOMIC_RELEASE);
}

int32_t sdr_conc_pool_worker_count(void)
{
    sdr_mutex_lock(&_pool_mu);
    int32_t n = _pool_workers_total;
    sdr_mutex_unlock(&_pool_mu);
    return n;
}

uint64_t sdr_conc_pool_cap_hits(void)
{
    sdr_mutex_lock(&_pool_mu);
    uint64_t v = _pool_stat_cap_hits;
    sdr_mutex_unlock(&_pool_mu);
    return v;
}

uint64_t sdr_conc_pool_spawn_failures(void)
{
    sdr_mutex_lock(&_pool_mu);
    uint64_t v = _pool_stat_spawn_failures;
    sdr_mutex_unlock(&_pool_mu);
    return v;
}

uint64_t sdr_conc_pool_stall_rescues(void)
{
    sdr_mutex_lock(&_pool_mu);
    uint64_t v = _pool_stat_stall_rescues;
    sdr_mutex_unlock(&_pool_mu);
    return v;
}

uint64_t sdr_conc_pool_retire_completed(void)
{
    return __atomic_load_n(&_pool_stat_retire_completed, __ATOMIC_ACQUIRE);
}

uint32_t sdr_conc_pool_active_waiters(void)
{
    sdr_mutex_lock(&_pool_mu);
    uint32_t v = _pool_active_waiters;
    sdr_mutex_unlock(&_pool_mu);
    return v;
}

int32_t sdr_conc_num_cpu(void)
{
    const char *env_t = getenv("SIDRA_THREADS");
    if (env_t != NULL) {
        int n = atoi(env_t);
        if (n >= 1 && n <= 256) return n;
    }
    int32_t cached = __atomic_load_n(&_cached_hw_cpus, __ATOMIC_RELAXED);
    if (cached > 0) return cached;
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    long n = (long)si.dwNumberOfProcessors;
#else
    long n = sysconf(_SC_NPROCESSORS_ONLN);
#endif
    int32_t clamped = (n < 2) ? 2 : ((n > 64) ? 64 : (int32_t)n);
    __atomic_store_n(&_cached_hw_cpus, clamped, __ATOMIC_RELAXED);
    return clamped;
}

static inline void pool_wake_monitor_locked(void)
{
    if (_mon_started && !_mon_awake) {
        _mon_awake = true;
        sdr_mono_cond_signal(&_mon_cv);
    }
}

static void pool_push_locked(sdr_task_t *t)
{
    t->state = TASK_QUEUED;
    t->q_prev = _pool_q_tail;
    t->q_next = NULL;
    if (_pool_q_tail == NULL) {
        _pool_q_head = t;
        _pool_q_tail = t;
        _pool_last_pop_ns = sdr_sys_time_mono_ns();
    } else {
        _pool_q_tail->q_next = t;
        _pool_q_tail = t;
    }
    _pool_q_len++;
}

static void pool_unlink_locked(sdr_task_t *t)
{
    if (t->q_prev != NULL) {
        t->q_prev->q_next = t->q_next;
    } else {
        _pool_q_head = t->q_next;
    }
    if (t->q_next != NULL) {
        t->q_next->q_prev = t->q_prev;
    } else {
        _pool_q_tail = t->q_prev;
    }
    t->q_prev = NULL;
    t->q_next = NULL;
    if (_pool_q_len > 0) _pool_q_len--;
    _pool_last_pop_ns = sdr_sys_time_mono_ns();
    _pool_pop_seq++;
}

static sdr_task_t *pool_pop_locked(void)
{
    sdr_task_t *t = _pool_q_head;
    if (t != NULL) {
        pool_unlink_locked(t);
        t->state = TASK_RUNNING;
    }
    return t;
}

static pool_worker_slot_t *pool_reserve_slot_locked(void)
{
    if (_worker_slots == NULL || _pool_workers_total >= _pool_max_workers) {
        return NULL;
    }
    for (int32_t i = 0; i < _pool_max_workers; i++) {
        if (!_worker_slots[i].in_use) {
            pool_worker_slot_t *s = &_worker_slots[i];
            s->in_use = true;
            s->active = false;
            s->idle = false;
            s->generation++;
            s->gc_sched_word = NULL;
            if (_worker_waits != NULL) {
                memset(&_worker_waits[i], 0, sizeof(_worker_waits[i]));
            }
            _pool_workers_total++;
            _pool_workers_starting++;
            return s;
        }
    }
    return NULL;
}

static void pool_release_starting_slot_locked(pool_worker_slot_t *s)
{
    s->in_use = false;
    s->active = false;
    s->idle = false;
    s->gc_sched_word = NULL;
    if (_worker_waits != NULL && _worker_slots != NULL) {
        memset(&_worker_waits[s - _worker_slots], 0, sizeof(_worker_waits[0]));
    }
    if (_pool_workers_starting > 0) _pool_workers_starting--;
    if (_pool_workers_total > 0) _pool_workers_total--;
}

/* Called only on the rare hard-depth-256 path under _pool_mu.
 * Re-evaluates every worker's live wait predicate directly under _pool_mu so neither
 * already-woken workers nor mixed external/pool waitAny calls can be misclassified. */
static pool_exhaust_t pool_check_hard_depth_exhausted_locked(void)
{
    if (_pool_workers_total <= 0 ||
        _pool_workers_total < _pool_max_workers ||
        _pool_idle_count > 0 ||
        _pool_workers_starting > 0 ||
        _worker_slots == NULL ||
        _worker_waits == NULL) {
        return EXHAUST_NO;
    }

    int32_t active_seen = 0;
    bool any_hard_queued = false;
    bool any_soft_queued = false;

    for (int32_t i = 0; i < _pool_max_workers; i++) {
        if (!_worker_slots[i].in_use) continue;
        if (!_worker_slots[i].active || _worker_slots[i].idle) {
            return EXHAUST_NO;
        }
        active_seen++;
        pool_worker_wait_t *w = &_worker_waits[i];
        if (w->kind == WAIT_KIND_NONE) {
            return EXHAUST_NO;
        }
        if (w->kind == WAIT_KIND_AWAIT) {
            sdr_task_t *tw = w->await_task;
            if (tw == NULL ||
                __atomic_load_n(&tw->done, __ATOMIC_ACQUIRE) != 0 ||
                !tw->is_pool_task) {
                return EXHAUST_NO;
            }
            if (tw->state == TASK_QUEUED) {
                if (w->self_help_depth < SDR_HARD_SELF_HELP_DEPTH) {
                    any_soft_queued = true;
                } else {
                    any_hard_queued = true;
                }
            }
        } else if (w->kind == WAIT_KIND_WAIT_ANY_UNTIMED) {
            int32_t ready_cnt = 0;
            int32_t pending_external = 0;
            for (int32_t j = 0; j < w->wait_any_n; j++) {
                sdr_task_t *ti = w->wait_any_tasks[j];
                if (__atomic_load_n(&ti->done, __ATOMIC_ACQUIRE) != 0) {
                    ready_cnt++;
                } else if (!ti->is_pool_task) {
                    pending_external++;
                }
            }
            if (ready_cnt >= w->wait_any_target ||
                ready_cnt + pending_external >= w->wait_any_target) {
                return EXHAUST_NO;
            }
        }
    }

    if (active_seen < _pool_workers_total || !any_hard_queued) {
        return EXHAUST_NO;
    }
    return any_soft_queued ? EXHAUST_WAKE_SOFT : EXHAUST_CONFIRMED;
}

static void task_complete(sdr_task_t *t, void *res_box)
{
    sdr_mutex_lock(&_pool_mu);
    t->res_box = res_box;
    t->cls_ptr = NULL;
    t->state = TASK_DONE;
    __atomic_store_n(&t->done, 1, __ATOMIC_RELEASE);
    t->hdr.pinned_active = false;
    if (t->waiting_readers > 0) {
        sdr_cond_broadcast(&_task_done_cv);
    }
    if (_wait_any_waiters > 0) {
        sdr_cond_broadcast(&_wait_any_cv);
    }
    sdr_mutex_unlock(&_pool_mu);
}

static void execute_task(sdr_task_t *t)
{
    void *res_box = t->runner(t->cls_ptr);
    task_complete(t, res_box);
}

static void cond_wait_idle_slot_gc_safe(sdr_mono_cond_t *cv, sdr_mutex_t *mu, pool_worker_slot_t *slot)
{
    gc_enter_idle();
    sdr_mono_cond_wait(cv, mu);
    slot->idle = false;
    if (_pool_idle_count > 0) _pool_idle_count--;
    sdr_mutex_unlock(mu);
    gc_leave_idle();
    sdr_mutex_lock(mu);
}

static void cond_timedwait_idle_slot_gc_safe(
    sdr_mono_cond_t *cv, sdr_mutex_t *mu, pool_worker_slot_t *slot, uint32_t timeout_ms)
{
    gc_enter_idle();
    (void)sdr_mono_cond_timedwait_ms(cv, mu, timeout_ms);
    slot->idle = false;
    if (_pool_idle_count > 0) _pool_idle_count--;
    sdr_mutex_unlock(mu);
    gc_leave_idle();
    sdr_mutex_lock(mu);
}

static void *pool_worker_main(void *arg)
{
    pool_worker_slot_t *slot = (pool_worker_slot_t *)arg;
    gc_thread_attach(__builtin_frame_address(0));
    _tls_is_pool_worker = true;
    const uint64_t *sched_word = gc_thread_sched_word_ptr();

    sdr_mutex_lock(&_pool_mu);
    slot->gc_sched_word = sched_word;
    slot->active = true;
    _tls_worker_wait = &_worker_waits[slot - _worker_slots];
    memset(_tls_worker_wait, 0, sizeof(*_tls_worker_wait));
    if (_pool_workers_starting > 0) _pool_workers_starting--;

    int64_t idle_since_ns = 0;
    for (;;) {
        sdr_task_t *t = pool_pop_locked();
        if (t != NULL) {
            idle_since_ns = 0;
            if (_pool_q_head != NULL && _pool_idle_count == 0) {
                if (_pool_workers_total < _pool_max_workers) {
                    pool_wake_monitor_locked();
                } else if (_pool_workers_starting == 0 && _pool_soft_depth_waiters > 0) {
                    sdr_cond_broadcast(&_task_done_cv);
                }
            }
            sdr_mutex_unlock(&_pool_mu);
            execute_task(t);
            sdr_mutex_lock(&_pool_mu);
            continue;
        }

        int64_t now_ns = sdr_sys_time_mono_ns();
        if (_pool_workers_total > _pool_core_workers) {
            if (idle_since_ns == 0) {
                idle_since_ns = now_ns;
            } else if (now_ns - idle_since_ns >= _pool_idle_retire_ns) {
                slot->active = false;
                slot->in_use = false;
                slot->idle = false;
                slot->gc_sched_word = NULL;
                memset(_tls_worker_wait, 0, sizeof(*_tls_worker_wait));
                _tls_worker_wait = NULL;
                _pool_workers_total--;
                sdr_mutex_unlock(&_pool_mu);
                _tls_is_pool_worker = false;
                gc_thread_detach();
                __atomic_fetch_add(&_pool_stat_retire_completed, 1u, __ATOMIC_RELEASE);
                return NULL;
            }
        } else {
            idle_since_ns = 0;
        }

        slot->idle = true;
        _pool_idle_count++;
        if (_pool_workers_total > _pool_core_workers) {
            int64_t rem_ns = _pool_idle_retire_ns - (now_ns - idle_since_ns);
            uint32_t wait_ms = (rem_ns <= 0) ? 1u : (uint32_t)((rem_ns + 999999LL) / 1000000LL);
            if (wait_ms > 5000u) wait_ms = 5000u;
            cond_timedwait_idle_slot_gc_safe(&_pool_work_cv, &_pool_mu, slot, wait_ms);
        } else {
            cond_wait_idle_slot_gc_safe(&_pool_work_cv, &_pool_mu, slot);
        }
    }
    sdr_mutex_unlock(&_pool_mu);
    _tls_is_pool_worker = false;
    gc_thread_detach();
    return NULL;
}

static void pool_reset_monitor_samples_locked(int64_t now_ns)
{
    for (int32_t i = 0; i < _pool_max_workers; i++) {
        _worker_slots[i].mon_has_sample = false;
        _worker_slots[i].mon_pop_seq_seen = 0;
        _worker_slots[i].mon_saw_block_in_stall = false;
    }
    _pool_last_pop_ns = now_ns;
}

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
    sdr_conc_mon_eval_t *out)
{
    int32_t effective_active = workers_starting;
    int32_t confirmed_blocked = 0;
    int32_t unconfirmed_blocked = 0;
    bool any_block_activity_in_stall = false;

    for (int32_t i = 0; i < max_workers; i++) {
        sdr_conc_mon_slot_t *s = &slots[i];
        if (!s->active) continue;
        if (s->mon_gen != s->generation) {
            s->mon_gen = s->generation;
            s->mon_has_sample = false;
            s->mon_pop_seq_seen = 0;
            s->mon_saw_block_in_stall = false;
        }
        if (s->idle || s->gc_sched_word == NULL) {
            s->mon_has_sample = false;
            continue;
        }

        uint64_t sw = __atomic_load_n(s->gc_sched_word, __ATOMIC_ACQUIRE);
        uint32_t st = (uint32_t)(sw & 3u);
        uint64_t ep = sw >> 2;

        /* Discard recovering STW-PARKED samples so post-STW resume is never mistaken for I/O */
        if (st == GC_SCHED_STATE_PARKED) {
            s->mon_has_sample = false;
            s->mon_pop_seq_seen = 0;
            effective_active++;
            continue;
        }

        if (s->mon_pop_seq_seen != pop_seq) {
            s->mon_pop_seq_seen = pop_seq;
            s->mon_epoch_at_pop = ep;
            s->mon_saw_block_in_stall = (st == GC_SCHED_STATE_BLOCKED);
        } else if (st == GC_SCHED_STATE_BLOCKED || ep != s->mon_epoch_at_pop) {
            s->mon_saw_block_in_stall = true;
        }
        if (s->mon_saw_block_in_stall) {
            any_block_activity_in_stall = true;
        }

        if (st == GC_SCHED_STATE_BLOCKED) {
            if (s->mon_has_sample && s->mon_last_word == sw) {
                if (now_ns - s->mon_blocked_since_ns >= SDR_MON_GRACE_NS) {
                    confirmed_blocked++;
                } else {
                    unconfirmed_blocked++;
                    effective_active++;
                }
            } else {
                s->mon_has_sample = true;
                s->mon_last_word = sw;
                s->mon_blocked_since_ns = now_ns;
                unconfirmed_blocked++;
                effective_active++;
            }
        } else {
            s->mon_has_sample = false;
            effective_active++;
        }
    }

    effective_active += idle_count;

    int32_t to_spawn = 0;
    bool stall_rescue = false;
    bool wake_idle = false;
    if (idle_count > 0) {
        wake_idle = true;
    } else if (confirmed_blocked > 0 && effective_active < core_workers) {
        int32_t deficit = core_workers - effective_active;
        if ((size_t)deficit > q_len) deficit = (int32_t)q_len;
        int32_t headroom = max_workers - workers_total;
        if (deficit > headroom) deficit = headroom;
        if (deficit > SDR_MON_MAX_BATCH) deficit = SDR_MON_MAX_BATCH;
        to_spawn = deficit;
    } else if (any_block_activity_in_stall &&
               last_pop_ns > 0 &&
               now_ns - last_pop_ns >= SDR_MON_STALL_NS &&
               workers_total < max_workers &&
               q_len > 0) {
        /* Rescue fragmented short-wait loops (e.g. repeated 1ms waitAny/sleepMs) */
        to_spawn = 1;
        stall_rescue = true;
    }

    out->to_spawn = to_spawn;
    out->confirmed_blocked = confirmed_blocked;
    out->unconfirmed_blocked = unconfirmed_blocked;
    out->any_block_activity_in_stall = any_block_activity_in_stall;
    out->stall_rescue = stall_rescue;
    out->wake_idle = wake_idle;
}

/* Detached, non-GC-attached starvation monitor: never touches GC heap or task roots. */
static void *pool_monitor_main(void *arg)
{
    (void)arg;
    uint64_t prev_stw_epoch = gc_stw_epoch();
    uint32_t poll_ms = 2u;

    sdr_mutex_lock(&_pool_mu);
    for (;;) {
        if (__atomic_load_n(&_pool_shutting_down, __ATOMIC_ACQUIRE) != 0) {
            _mon_awake = false;
            break;
        }

        while (__atomic_load_n(&_pool_shutting_down, __ATOMIC_ACQUIRE) == 0 &&
               (_pool_q_head == NULL || _pool_workers_total >= _pool_max_workers)) {
            if (_pool_q_head != NULL && _pool_workers_total >= _pool_max_workers) {
                _pool_stat_cap_hits++;
                if (_pool_idle_count == 0 && _pool_workers_starting == 0 &&
                    _pool_soft_depth_waiters > 0) {
                    sdr_cond_broadcast(&_task_done_cv);
                }
            }
            _mon_awake = false;
            sdr_mono_cond_wait(&_mon_cv, &_pool_mu);
            _mon_awake = true;
            poll_ms = 2u;
            prev_stw_epoch = gc_stw_epoch();
            pool_reset_monitor_samples_locked(sdr_sys_time_mono_ns());
        }
        if (__atomic_load_n(&_pool_shutting_down, __ATOMIC_ACQUIRE) != 0) {
            _mon_awake = false;
            break;
        }

        uint64_t cur_stw_epoch = gc_stw_epoch();
        if (gc_stw_is_requested() || cur_stw_epoch != prev_stw_epoch) {
            prev_stw_epoch = cur_stw_epoch;
            pool_reset_monitor_samples_locked(sdr_sys_time_mono_ns());
            poll_ms = 2u;
            (void)sdr_mono_cond_timedwait_ms(&_mon_cv, &_pool_mu, poll_ms);
            continue;
        }

        int64_t now_ns = sdr_sys_time_mono_ns();
        sdr_conc_mon_eval_t eval;
        sdr_conc_mon_eval_step(
            _worker_slots, _pool_max_workers, _pool_core_workers,
            _pool_workers_total, _pool_workers_starting, _pool_idle_count,
            _pool_q_len, _pool_pop_seq, _pool_last_pop_ns, now_ns, &eval);

        /* Re-verify no STW started during the slot scan before acting on observed epochs */
        uint64_t post_stw_epoch = gc_stw_epoch();
        if (gc_stw_is_requested() || post_stw_epoch != cur_stw_epoch) {
            prev_stw_epoch = post_stw_epoch;
            pool_reset_monitor_samples_locked(sdr_sys_time_mono_ns());
            poll_ms = 2u;
            (void)sdr_mono_cond_timedwait_ms(&_mon_cv, &_pool_mu, poll_ms);
            continue;
        }

        if (eval.wake_idle) {
            sdr_mono_cond_broadcast(&_pool_work_cv);
        }
        if (eval.stall_rescue) {
            _pool_last_pop_ns = now_ns;
            _pool_stat_stall_rescues++;
        }

        int32_t to_spawn = eval.to_spawn;
        if (to_spawn > 0) {
            pool_worker_slot_t *reserved[SDR_MON_MAX_BATCH];
            int32_t nres = 0;
            for (int32_t k = 0; k < to_spawn; k++) {
                pool_worker_slot_t *slot = pool_reserve_slot_locked();
                if (slot == NULL) break;
                reserved[nres++] = slot;
            }
            sdr_mutex_unlock(&_pool_mu);

            bool any_failed = false;
            for (int32_t k = 0; k < nres; k++) {
                if (__atomic_load_n(&_pool_shutting_down, __ATOMIC_ACQUIRE) != 0 ||
                    sdr_thread_create(NULL, pool_worker_main, reserved[k], true) != 0) {
                    any_failed = true;
                    sdr_mutex_lock(&_pool_mu);
                    pool_release_starting_slot_locked(reserved[k]);
                    _pool_stat_spawn_failures++;
                    sdr_mutex_unlock(&_pool_mu);
                }
            }

            sdr_mutex_lock(&_pool_mu);
            poll_ms = any_failed ? 50u : 2u;
        } else if (eval.unconfirmed_blocked > 0 || eval.any_block_activity_in_stall || _pool_idle_count > 0) {
            poll_ms = 2u;
        } else if (poll_ms < 10u) {
            poll_ms = (poll_ms < 5u) ? 5u : 10u;
        }

        if (__atomic_load_n(&_pool_shutting_down, __ATOMIC_ACQUIRE) == 0 &&
            _pool_q_head != NULL &&
            _pool_workers_total < _pool_max_workers) {
            (void)sdr_mono_cond_timedwait_ms(&_mon_cv, &_pool_mu, poll_ms);
        }
    }
    sdr_mutex_unlock(&_pool_mu);
    return NULL;
}

static void pool_init_once(void)
{
    int32_t core = sdr_conc_num_cpu();
    int32_t max_w = core * 4;
    if (max_w < SDR_POOL_MIN_MAX_WORKERS) max_w = SDR_POOL_MIN_MAX_WORKERS;
    if (max_w > SDR_POOL_DEFAULT_CAP) max_w = SDR_POOL_DEFAULT_CAP;
    if (max_w < core) max_w = core;

    const char *env_max = getenv("SIDRA_MAX_THREADS");
    if (env_max != NULL && env_max[0] != '\0') {
        int v = atoi(env_max);
        if (v >= 1) {
            if (v < core) v = core;
            if (v > SDR_POOL_HARD_CAP) v = SDR_POOL_HARD_CAP;
            max_w = v;
        }
    }

    int64_t idle_ms = SDR_POOL_DEFAULT_IDLE_MS;
    const char *env_idle = getenv("SIDRA_POOL_IDLE_MS");
    if (env_idle != NULL && env_idle[0] != '\0') {
        long long v = atoll(env_idle);
        if (v >= 10 && v <= 600000) {
            idle_ms = (int64_t)v;
        }
    }

    pool_worker_slot_t *slots = (pool_worker_slot_t *)calloc((size_t)max_w, sizeof(pool_worker_slot_t));
    pool_worker_wait_t *waits = (pool_worker_wait_t *)calloc((size_t)max_w, sizeof(pool_worker_wait_t));
    if (slots == NULL || waits == NULL) {
        fprintf(stderr, "Failed to allocate Sidra worker pool slots\n");
        abort();
    }

    if (!sdr_mono_cond_init(&_pool_work_cv) || !sdr_mono_cond_init(&_mon_cv)) {
        fprintf(stderr, "Failed to initialize Sidra pool condition variables\n");
        abort();
    }

    sdr_mutex_lock(&_pool_mu);
    _pool_core_workers = core;
    _pool_max_workers = max_w;
    _pool_idle_retire_ns = idle_ms * 1000000LL;
    _worker_slots = slots;
    _worker_waits = waits;

    pool_worker_slot_t **core_slots = (pool_worker_slot_t **)calloc((size_t)core, sizeof(pool_worker_slot_t *));
    if (core_slots == NULL) {
        sdr_mutex_unlock(&_pool_mu);
        abort();
    }
    for (int32_t i = 0; i < core; i++) {
        core_slots[i] = pool_reserve_slot_locked();
    }
    sdr_mutex_unlock(&_pool_mu);

    for (int32_t i = 0; i < core; i++) {
        if (core_slots[i] == NULL ||
            sdr_thread_create(NULL, pool_worker_main, core_slots[i], true) != 0) {
            free(core_slots);
            fprintf(stderr, "Failed to spawn Sidra core worker thread\n");
            abort();
        }
    }
    free(core_slots);

    if (max_w > core) {
        sdr_mutex_lock(&_pool_mu);
        _mon_started = true;
        _mon_awake = true;
        sdr_mutex_unlock(&_pool_mu);
        if (sdr_thread_create(NULL, pool_monitor_main, NULL, true) != 0) {
            fprintf(stderr, "Failed to spawn Sidra pool monitor thread\n");
            abort();
        }
    }
}

static sdr_task_t *alloc_empty_task_with_handle(void **out_handle)
{
    sdr_task_t *t = (sdr_task_t *)conc_obj_alloc(CONC_KIND_TASK, sizeof(sdr_task_t), true, out_handle);
    t->done = 0;
    t->state = TASK_EXTERNAL;
    reg_insert(&t->hdr);
    return t;
}

void *sdr_task_spawn(sdr_thunk_runner_fn runner, void *cls_ptr)
{
    sdr_once_run(&_pool_once, pool_init_once);

    volatile void *keep_cls = cls_ptr;
    void *handle = NULL;
    sdr_task_t *t = alloc_empty_task_with_handle(&handle);
    t->runner = runner;
    t->cls_ptr = (void *)keep_cls;
    t->is_pool_task = true;

    sdr_mutex_lock(&_pool_mu);
    pool_push_locked(t);
    if (_pool_idle_count > 0) {
        sdr_mono_cond_signal(&_pool_work_cv);
    }
    if (_pool_q_len > (size_t)_pool_idle_count &&
        _pool_workers_total < _pool_max_workers) {
        pool_wake_monitor_locked();
    }
    sdr_mutex_unlock(&_pool_mu);

    return handle;
}

void *sdr_task_await(void *task_handle)
{
    void *keep_handle = task_handle;
    sdr_task_t *t = *(sdr_task_t **)keep_handle;
    if (__atomic_load_n(&t->done, __ATOMIC_ACQUIRE) != 0) {
        void *res = t->res_box;
        conc_keep_alive(keep_handle);
        return res;
    }

    sdr_mutex_lock(&_pool_mu);
    if (__atomic_load_n(&t->done, __ATOMIC_ACQUIRE) != 0) {
        void *res = t->res_box;
        sdr_mutex_unlock(&_pool_mu);
        conc_keep_alive(keep_handle);
        return res;
    }

    /* Policy I fast path: ONLY compute pool workers may self-help `t` itself if `t` is still
     * TASK_QUEUED and native stack self-help depth is below the soft cap (32). */
    if (_tls_is_pool_worker &&
        t->state == TASK_QUEUED &&
        _tls_self_help_depth < SDR_MAX_SELF_HELP_DEPTH) {
        pool_unlink_locked(t);
        t->state = TASK_RUNNING;
        t->active_refs++;
        sdr_mutex_unlock(&_pool_mu);

        _tls_self_help_depth++;
        execute_task(t);
        _tls_self_help_depth--;

        sdr_mutex_lock(&_pool_mu);
        void *res = t->res_box;
        t->active_refs--;
        sdr_mutex_unlock(&_pool_mu);
        conc_keep_alive(keep_handle);
        return res;
    }

    t->active_refs++;
    t->waiting_readers++;
    _pool_active_waiters++;
    if (_tls_worker_wait != NULL) {
        _tls_worker_wait->kind = WAIT_KIND_AWAIT;
        _tls_worker_wait->await_task = t;
        _tls_worker_wait->self_help_depth = _tls_self_help_depth;
    }
    bool counted_soft = false;
    bool counted_hard = false;

    while (__atomic_load_n(&t->done, __ATOMIC_ACQUIRE) == 0) {
        /* Re-evaluate on every wakeup: if this pool worker deferred self-help beyond the soft
         * cap (32) and the pool has now reached hard cap with no idle/starting worker available
         * to pick up `t`, claim `t` inline up to SDR_HARD_SELF_HELP_DEPTH (256). */
        bool at_cap_no_spare = (_pool_workers_total >= _pool_max_workers &&
                                _pool_idle_count == 0 &&
                                _pool_workers_starting == 0);
        if (_tls_is_pool_worker &&
            t->state == TASK_QUEUED &&
            at_cap_no_spare &&
            _tls_self_help_depth < SDR_HARD_SELF_HELP_DEPTH) {
            if (counted_soft) _pool_soft_depth_waiters--;
            if (counted_hard) _pool_hard_depth_waiters--;
            if (_tls_worker_wait != NULL) {
                _tls_worker_wait->kind = WAIT_KIND_NONE;
                _tls_worker_wait->await_task = NULL;
            }
            _pool_active_waiters--;
            t->waiting_readers--;
            pool_unlink_locked(t);
            t->state = TASK_RUNNING;
            sdr_mutex_unlock(&_pool_mu);

            _tls_self_help_depth++;
            execute_task(t);
            _tls_self_help_depth--;

            sdr_mutex_lock(&_pool_mu);
            void *res = t->res_box;
            t->active_refs--;
            sdr_mutex_unlock(&_pool_mu);
            conc_keep_alive(keep_handle);
            return res;
        }

        bool want_soft = (_tls_is_pool_worker &&
                          t->state == TASK_QUEUED &&
                          _tls_self_help_depth < SDR_HARD_SELF_HELP_DEPTH);
        bool want_hard = (_tls_is_pool_worker &&
                          t->state == TASK_QUEUED &&
                          _tls_self_help_depth >= SDR_HARD_SELF_HELP_DEPTH);
        if (want_soft != counted_soft) {
            if (want_soft) _pool_soft_depth_waiters++;
            else _pool_soft_depth_waiters--;
            counted_soft = want_soft;
        }
        if (want_hard != counted_hard) {
            if (want_hard) _pool_hard_depth_waiters++;
            else _pool_hard_depth_waiters--;
            counted_hard = want_hard;
        }

        /* Only abort for hard depth exhaustion after re-evaluating every pool worker's live
         * wait predicate directly under _pool_mu (no stale counts, no missed completions, and
         * exact handling of mixed external/pool untimed waitAny). */
        if (_pool_hard_depth_waiters > 0 && at_cap_no_spare) {
            pool_exhaust_t ex = pool_check_hard_depth_exhausted_locked();
            if (ex == EXHAUST_WAKE_SOFT) {
                sdr_cond_broadcast(&_task_done_cv);
            } else if (ex == EXHAUST_CONFIRMED) {
                int32_t cap = _pool_max_workers;
                if (counted_soft) _pool_soft_depth_waiters--;
                if (counted_hard) _pool_hard_depth_waiters--;
                if (_tls_worker_wait != NULL) {
                    _tls_worker_wait->kind = WAIT_KIND_NONE;
                    _tls_worker_wait->await_task = NULL;
                }
                _pool_active_waiters--;
                t->waiting_readers--;
                t->active_refs--;
                sdr_mutex_unlock(&_pool_mu);
                fprintf(stderr,
                        "Sidra runtime error: nested task self-help depth limit (%u) exceeded at max thread cap (%d) with all workers blocked\n",
                        SDR_HARD_SELF_HELP_DEPTH, cap);
                fflush(stderr);
                abort();
            }
        }

        if (t->state == TASK_QUEUED) {
            if (_pool_idle_count > 0) {
                sdr_mono_cond_signal(&_pool_work_cv);
            } else if (_pool_workers_total < _pool_max_workers) {
                pool_wake_monitor_locked();
            }
        }
        cond_wait_gc_safe(&_task_done_cv, &_pool_mu);
    }

    void *res = t->res_box;
    if (counted_soft) _pool_soft_depth_waiters--;
    if (counted_hard) _pool_hard_depth_waiters--;
    if (_tls_worker_wait != NULL) {
        _tls_worker_wait->kind = WAIT_KIND_NONE;
        _tls_worker_wait->await_task = NULL;
    }
    _pool_active_waiters--;
    t->waiting_readers--;
    t->active_refs--;
    sdr_mutex_unlock(&_pool_mu);
    conc_keep_alive(keep_handle);
    return res;
}

int32_t sdr_task_is_ready(void *task_handle)
{
    void *keep_handle = task_handle;
    sdr_task_t *t = *(sdr_task_t **)keep_handle;
    int32_t ready = __atomic_load_n(&t->done, __ATOMIC_ACQUIRE) != 0 ? 1 : 0;
    conc_keep_alive(keep_handle);
    return ready;
}

void sdr_task_wait_any64(void *mut_arr_ptr, int64_t count, int64_t timeout_ms)
{
    void *keep_arr = mut_arr_ptr;
    int32_t c32 = count > INT32_MAX ? INT32_MAX : (count < 0 ? 0 : (int32_t)count);
    int32_t t32 = timeout_ms > INT32_MAX ? INT32_MAX : (timeout_ms < -1 ? -1 : (int32_t)timeout_ms);
    int64_t len64 = *(int64_t *)keep_arr;
    void **handles = (void **)((uintptr_t)keep_arr + 8);
    int32_t n = (int32_t)len64;
    if (n <= 0 || c32 <= 0) {
        conc_keep_alive(keep_arr);
        return;
    }
    int32_t target = (c32 < n) ? c32 : n;

    bool has_deadline = (t32 >= 0);
    int64_t deadline_ns = has_deadline
        ? (sdr_sys_time_mono_ns() + (int64_t)t32 * 1000000LL)
        : 0;

    bool register_worker_wait = (_tls_worker_wait != NULL && !has_deadline);
    sdr_task_t *stack_tasks[16];
    sdr_task_t **heap_tasks = NULL;
    sdr_task_t **wait_tasks = NULL;
    if (register_worker_wait) {
        if (n <= 16) {
            wait_tasks = stack_tasks;
        } else {
            heap_tasks = (sdr_task_t **)malloc((size_t)n * sizeof(sdr_task_t *));
            if (heap_tasks == NULL) {
                fprintf(stderr, "Sidra runtime error: failed to allocate waitAny task snapshot\n");
                fflush(stderr);
                abort();
            }
            wait_tasks = heap_tasks;
        }
        for (int32_t i = 0; i < n; i++) {
            wait_tasks[i] = *(sdr_task_t **)(handles[i]);
        }
    }

    sdr_mutex_lock(&_pool_mu);
    _wait_any_waiters++;
    _pool_active_waiters++;
    if (register_worker_wait) {
        for (int32_t i = 0; i < n; i++) {
            wait_tasks[i]->active_refs++;
        }
        _tls_worker_wait->kind = WAIT_KIND_WAIT_ANY_UNTIMED;
        _tls_worker_wait->wait_any_tasks = wait_tasks;
        _tls_worker_wait->wait_any_n = n;
        _tls_worker_wait->wait_any_target = target;
    }
    for (;;) {
        int32_t ready_cnt = 0;
        for (int32_t i = 0; i < n; i++) {
            sdr_task_t *ti = register_worker_wait ? wait_tasks[i] : *(sdr_task_t **)(handles[i]);
            if (__atomic_load_n(&ti->done, __ATOMIC_ACQUIRE) != 0) {
                ready_cnt++;
            }
        }
        if (ready_cnt >= target || (has_deadline && t32 == 0)) {
            break;
        }
        if (!has_deadline) {
            if (register_worker_wait && _pool_hard_depth_waiters > 0) {
                pool_exhaust_t ex = pool_check_hard_depth_exhausted_locked();
                if (ex == EXHAUST_WAKE_SOFT) {
                    sdr_cond_broadcast(&_task_done_cv);
                } else if (ex == EXHAUST_CONFIRMED) {
                    int32_t cap = _pool_max_workers;
                    _tls_worker_wait->kind = WAIT_KIND_NONE;
                    _tls_worker_wait->wait_any_tasks = NULL;
                    _tls_worker_wait->wait_any_n = 0;
                    _tls_worker_wait->wait_any_target = 0;
                    for (int32_t i = 0; i < n; i++) {
                        wait_tasks[i]->active_refs--;
                    }
                    _pool_active_waiters--;
                    _wait_any_waiters--;
                    sdr_mutex_unlock(&_pool_mu);
                    free(heap_tasks);
                    fprintf(stderr,
                            "Sidra runtime error: nested task self-help depth limit (%u) exceeded at max thread cap (%d) with all workers blocked\n",
                            SDR_HARD_SELF_HELP_DEPTH, cap);
                    fflush(stderr);
                    abort();
                }
            }
            cond_wait_gc_safe(&_wait_any_cv, &_pool_mu);
        } else {
            int64_t rem_ns = deadline_ns - sdr_sys_time_mono_ns();
            if (rem_ns <= 0) {
                break;
            }
            uint32_t wait_ms = (uint32_t)((rem_ns + 999999LL) / 1000000LL);
            if (cond_timedwait_ms_gc_safe(&_wait_any_cv, &_pool_mu, wait_ms)) {
                break;
            }
        }
    }
    if (register_worker_wait) {
        _tls_worker_wait->kind = WAIT_KIND_NONE;
        _tls_worker_wait->wait_any_tasks = NULL;
        _tls_worker_wait->wait_any_n = 0;
        _tls_worker_wait->wait_any_target = 0;
        for (int32_t i = 0; i < n; i++) {
            wait_tasks[i]->active_refs--;
        }
    }
    _pool_active_waiters--;
    _wait_any_waiters--;
    sdr_mutex_unlock(&_pool_mu);
    free(heap_tasks);
    conc_keep_alive(keep_arr);
}

void sdr_conc_sleep_ms(int32_t ms)
{
    if (ms <= 0) return;
    if (gc_thread_is_blocking()) {
        sdr_sys_sleep_ms((int64_t)ms);
    } else {
        sdr_conc_sleep_ms64((int64_t)ms);
    }
}

/* ============================================================================
 * Stateful Thread-Pinned Actors (`std.actor`)
 * ============================================================================ */

typedef struct sdr_actor_msg_t {
    sdr_actor_runner_fn runner;
    void *handler_cls;
    sdr_task_t *reply_task; /* NULL for `actorSend` fire-and-forget */
    struct sdr_actor_msg_t *next;
} sdr_actor_msg_t;

typedef struct {
    sdr_conc_hdr_t hdr;
    sdr_thread_t tid;
    sdr_mutex_t mu;
    sdr_cond_t cv;
    sdr_thunk_runner_fn init_runner;
    void *init_cls;
    void *state_box;
    sdr_actor_msg_t *q_head;
    sdr_actor_msg_t *q_tail;
    bool stop_requested;
    bool joined;
} sdr_actor_t;

static void *actor_thread_main(void *arg)
{
    sdr_actor_t *a = (sdr_actor_t *)arg;
    gc_thread_attach(__builtin_frame_address(0));

    /* Initialize state `s` IN-PLACE on the actor's dedicated OS thread! */
    void *st_box = a->init_runner(a->init_cls);
    sdr_mutex_lock(&a->mu);
    a->state_box = st_box;
    a->init_cls = NULL;

    for (;;) {
        sdr_actor_msg_t *msg = a->q_head;
        if (msg != NULL) {
            a->q_head = msg->next;
            if (a->q_head == NULL) {
                a->q_tail = NULL;
            }
            sdr_mutex_unlock(&a->mu);

            void *res_box = msg->runner(a->state_box, msg->handler_cls);
            if (msg->reply_task != NULL) {
                task_complete(msg->reply_task, res_box);
            }
            free(msg);

            sdr_mutex_lock(&a->mu);
        } else if (a->stop_requested) {
            break;
        } else {
            cond_wait_gc_safe(&a->cv, &a->mu);
        }
    }

    a->hdr.pinned_active = false;
    sdr_mutex_unlock(&a->mu);
    gc_thread_detach();
    return NULL;
}

void *sdr_actor_spawn(sdr_thunk_runner_fn init_runner, void *init_cls)
{
    volatile void *keep_cls = init_cls;
    void *handle = NULL;
    sdr_actor_t *a = (sdr_actor_t *)conc_obj_alloc(CONC_KIND_ACTOR, sizeof(sdr_actor_t), true, &handle);

    sdr_mutex_init(&a->mu);
    sdr_cond_init(&a->cv);
    a->init_runner = init_runner;
    a->init_cls = (void *)keep_cls;

    reg_insert(&a->hdr);

    if (sdr_thread_create(&a->tid, actor_thread_main, a, false) != 0) {
        fprintf(stderr, "Failed to spawn Sidra actor thread\n");
        abort();
    }
    return handle;
}

static void actor_enqueue_msg(
    sdr_actor_t *a, sdr_actor_runner_fn runner, void *handler_cls, sdr_task_t *reply_task)
{
    sdr_actor_msg_t *msg = (sdr_actor_msg_t *)calloc(1, sizeof(sdr_actor_msg_t));
    if (msg == NULL) abort();
    msg->runner = runner;
    msg->handler_cls = handler_cls;
    msg->reply_task = reply_task;

    sdr_mutex_lock(&a->mu);
    if (a->q_tail == NULL) {
        a->q_head = msg;
        a->q_tail = msg;
    } else {
        a->q_tail->next = msg;
        a->q_tail = msg;
    }
    sdr_cond_signal(&a->cv);
    sdr_mutex_unlock(&a->mu);
}

void *sdr_actor_call(void *actor_handle, sdr_actor_runner_fn runner, void *handler_cls)
{
    volatile void *keep_actor = actor_handle;
    volatile void *keep_cls = handler_cls;

    void *task_handle = NULL;
    sdr_task_t *reply = alloc_empty_task_with_handle(&task_handle);
    actor_enqueue_msg(*(sdr_actor_t **)keep_actor, runner, (void *)keep_cls, reply);
    return task_handle;
}

void sdr_actor_send(void *actor_handle, sdr_actor_runner_fn runner, void *handler_cls)
{
    actor_enqueue_msg(*(sdr_actor_t **)actor_handle, runner, handler_cls, NULL);
}

void sdr_actor_stop(void *actor_handle)
{
    sdr_actor_t *a = *(sdr_actor_t **)actor_handle;
    sdr_mutex_lock(&a->mu);
    if (a->joined) {
        sdr_mutex_unlock(&a->mu);
        return;
    }
    a->stop_requested = true;
    a->joined = true;
    sdr_cond_broadcast(&a->cv);
    sdr_thread_t tid = a->tid;
    sdr_mutex_unlock(&a->mu);

    jmp_buf jb;
    SDR_SAVE_REGS(jb);
    gc_enter_blocking(&jb);
    sdr_thread_join(tid);
    gc_leave_blocking();
    conc_keep_alive(actor_handle);
}

/* ============================================================================
 * Stop-The-World GC Root Tracing & Unreachable Handle Cleanup
 * (Called exclusively during STW when all mutator threads are parked!)
 * ============================================================================ */

static inline bool conc_hdr_is_pinned(const sdr_conc_hdr_t *cur)
{
    if (cur->pinned_active) return true;
    if (cur->kind == CONC_KIND_TASK) {
        const sdr_task_t *t = (const sdr_task_t *)cur;
        if (t->active_refs > 0) return true;
    }
    return false;
}

void sdr_conc_mark_roots(void)
{
    bool progress = true;
    while (progress) {
        progress = false;
        for (sdr_conc_hdr_t *cur = _reg_head; cur != NULL; cur = cur->next) {
            bool pinned = conc_hdr_is_pinned(cur);
            if (pinned) {
                if (gc_mark_ptr(cur->gc_handle)) {
                    progress = true;
                }
            }
            if (!pinned && !gc_is_obj_marked(cur->gc_handle)) {
                continue;
            }

            switch (cur->kind) {
            case CONC_KIND_MVAR: {
                sdr_mvar_t *m = (sdr_mvar_t *)cur;
                if (m->is_full && m->val_box != NULL) {
                    if (gc_mark_ptr(m->val_box)) progress = true;
                }
                break;
            }
            case CONC_KIND_CHAN: {
                sdr_chan_t *ch = (sdr_chan_t *)cur;
                for (size_t i = 0; i < ch->len; i++) {
                    void *item = ch->buf[(ch->head + i) % ch->buf_cap];
                    if (item != NULL && gc_mark_ptr(item)) {
                        progress = true;
                    }
                }
                break;
            }
            case CONC_KIND_TASK: {
                sdr_task_t *t = (sdr_task_t *)cur;
                if (t->cls_ptr != NULL && gc_mark_ptr(t->cls_ptr)) progress = true;
                if (t->res_box != NULL && gc_mark_ptr(t->res_box)) progress = true;
                break;
            }
            case CONC_KIND_ACTOR: {
                sdr_actor_t *a = (sdr_actor_t *)cur;
                if (a->init_cls != NULL && gc_mark_ptr(a->init_cls)) progress = true;
                if (a->state_box != NULL && gc_mark_ptr(a->state_box)) progress = true;
                for (sdr_actor_msg_t *msg = a->q_head; msg != NULL; msg = msg->next) {
                    if (msg->handler_cls != NULL && gc_mark_ptr(msg->handler_cls)) {
                        progress = true;
                    }
                    if (msg->reply_task != NULL && gc_mark_ptr(msg->reply_task->hdr.gc_handle)) {
                        progress = true;
                    }
                }
                break;
            }
            }
        }
    }
}

void sdr_conc_sweep_unreachable(void)
{
    sdr_conc_hdr_t *cur = _reg_head;
    while (cur != NULL) {
        sdr_conc_hdr_t *next = cur->next;
        if (!conc_hdr_is_pinned(cur) && !gc_is_obj_marked(cur->gc_handle)) {
            if (cur->prev != NULL) {
                cur->prev->next = cur->next;
            } else {
                _reg_head = cur->next;
            }
            if (cur->next != NULL) {
                cur->next->prev = cur->prev;
            }

            switch (cur->kind) {
            case CONC_KIND_MVAR: {
                sdr_mvar_t *m = (sdr_mvar_t *)cur;
                sdr_mutex_destroy(&m->mu);
                sdr_cond_destroy(&m->full_cv);
                sdr_cond_destroy(&m->empty_cv);
                free(m);
                break;
            }
            case CONC_KIND_CHAN: {
                sdr_chan_t *ch = (sdr_chan_t *)cur;
                sdr_mutex_destroy(&ch->mu);
                sdr_cond_destroy(&ch->not_empty_cv);
                sdr_cond_destroy(&ch->not_full_cv);
                free(ch->buf);
                free(ch);
                break;
            }
            case CONC_KIND_TASK: {
                sdr_task_t *t = (sdr_task_t *)cur;
                free(t);
                break;
            }
            case CONC_KIND_ACTOR: {
                sdr_actor_t *a = (sdr_actor_t *)cur;
                if (!a->joined) {
                    sdr_thread_detach(a->tid);
                }
                sdr_mutex_destroy(&a->mu);
                sdr_cond_destroy(&a->cv);
                free(a);
                break;
            }
            }
        }
        cur = next;
    }
}

void sdr_conc_sleep_ms64(int64_t ms)
{
    if (ms <= 0) return;
    jmp_buf jb;
    SDR_SAVE_REGS(jb);
    gc_enter_blocking(&jb);
    sdr_sys_sleep_ms(ms);
    gc_leave_blocking();
}

typedef struct {
    void *arr_ptr;
    int64_t lo;
    int64_t hi;
    sdr_tabulate_chunk_fn64 chunk_fn;
    void *cls_ptr;
} sdr_tabulate_arg64_t;

static void *tabulate_worker_entry64(void *arg_void)
{
    sdr_tabulate_arg64_t *arg = (sdr_tabulate_arg64_t *)arg_void;
    gc_thread_attach(__builtin_frame_address(0));
    arg->chunk_fn(arg->arr_ptr, arg->lo, arg->hi, arg->cls_ptr);
    gc_thread_detach();
    return NULL;
}

void sdr_conc_par_tabulate64(void *arr_ptr, int64_t n, sdr_tabulate_chunk_fn64 chunk_fn, void *cls_ptr)
{
    if (n <= 0 || chunk_fn == NULL) return;
    if (n < 64) {
        chunk_fn(arr_ptr, 0, n, cls_ptr);
        return;
    }
    int32_t workers = sdr_conc_num_cpu();
    if (workers <= 1) {
        chunk_fn(arr_ptr, 0, n, cls_ptr);
        return;
    }
    if (workers > 32) workers = 32;
    if ((int64_t)workers > n) workers = (int32_t)n;

    volatile void *keep_arr = arr_ptr;
    volatile void *keep_cls = cls_ptr;

    int32_t spawned = workers - 1;
    sdr_thread_t tids[32];
    sdr_tabulate_arg64_t args[32];
    int64_t chunk = (n + workers - 1) / workers;
    int32_t launched = 0;

    for (int32_t w = 0; w < spawned; w++) {
        int64_t lo = (int64_t)w * chunk;
        int64_t hi = lo + chunk;
        if (lo >= n) break;
        if (hi > n) hi = n;
        args[launched].arr_ptr = arr_ptr;
        args[launched].lo = lo;
        args[launched].hi = hi;
        args[launched].chunk_fn = chunk_fn;
        args[launched].cls_ptr = cls_ptr;
        if (sdr_thread_create(&tids[launched], tabulate_worker_entry64, &args[launched], false) == 0) {
            launched++;
        } else {
            chunk_fn(arr_ptr, lo, hi, cls_ptr);
        }
    }

    int64_t tail_lo = (int64_t)spawned * chunk;
    if (tail_lo < n) {
        chunk_fn(arr_ptr, tail_lo, n, cls_ptr);
    }

    jmp_buf jb;
    SDR_SAVE_REGS(jb);
    gc_enter_blocking(&jb);
    for (int32_t i = 0; i < launched; i++) {
        sdr_thread_join(tids[i]);
    }
    gc_leave_blocking();

    (void)keep_arr;
    (void)keep_cls;
}

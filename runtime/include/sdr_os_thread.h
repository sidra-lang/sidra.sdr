#ifndef SDR_OS_THREAD_H
#define SDR_OS_THREAD_H

#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <setjmp.h>

/* The collector scans the full register snapshot. Clear bytes that setjmp
 * may leave untouched (e.g. the saved signal mask after glibc _setjmp). */
#define SDR_ZERO_JMPBUF(jbp) ((void)memset((void *)(jbp), 0, sizeof(jmp_buf)))
/* `SDR_SAVE_REGS(jb)` evaluates `jb` exactly once (via `&(jb)`); `jb` must be a `jmp_buf` lvalue. */

#if defined(_WIN32)

#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#include <process.h>

typedef SRWLOCK sdr_mutex_t;
#define SDR_MUTEX_INIT SRWLOCK_INIT

typedef CONDITION_VARIABLE sdr_cond_t;
#define SDR_COND_INIT CONDITION_VARIABLE_INIT

typedef INIT_ONCE sdr_once_t;
#define SDR_ONCE_INIT INIT_ONCE_STATIC_INIT

typedef HANDLE sdr_thread_t;
typedef DWORD sdr_thread_id_t;
typedef DWORD sdr_tls_key_t;

#define SDR_TLS_DTOR_CC WINAPI
#define SDR_SAVE_REGS(jb) do {                                            \
    jmp_buf *_sdr_jbp = &(jb);                                            \
    SDR_ZERO_JMPBUF(_sdr_jbp);                                            \
    (void)setjmp(*_sdr_jbp);                                              \
} while (0)

static inline void sdr_mutex_init(sdr_mutex_t *m) { InitializeSRWLock(m); }
static inline void sdr_mutex_destroy(sdr_mutex_t *m) { (void)m; }
static inline void sdr_mutex_lock(sdr_mutex_t *m) { AcquireSRWLockExclusive(m); }
static inline void sdr_mutex_unlock(sdr_mutex_t *m) { ReleaseSRWLockExclusive(m); }

typedef struct {
    sdr_cond_t cv;
    bool use_monotonic;
} sdr_mono_cond_t;

static inline void sdr_cond_init(sdr_cond_t *c) { InitializeConditionVariable(c); }
static inline bool sdr_mono_cond_init(sdr_mono_cond_t *mc)
{
    InitializeConditionVariable(&mc->cv);
    mc->use_monotonic = true;
    return true;
}
static inline void sdr_cond_destroy(sdr_cond_t *c) { (void)c; }
static inline void sdr_cond_wait(sdr_cond_t *c, sdr_mutex_t *m)
{
    SleepConditionVariableSRW(c, m, INFINITE, 0);
}
static inline void sdr_mono_cond_wait(sdr_mono_cond_t *mc, sdr_mutex_t *m)
{
    SleepConditionVariableSRW(&mc->cv, m, INFINITE, 0);
}
static inline bool sdr_cond_timedwait_ms(sdr_cond_t *c, sdr_mutex_t *m, uint32_t timeout_ms)
{
    BOOL ok = SleepConditionVariableSRW(c, m, (DWORD)timeout_ms, 0);
    return (!ok && GetLastError() == ERROR_TIMEOUT);
}
static inline bool sdr_mono_cond_timedwait_ms(sdr_mono_cond_t *mc, sdr_mutex_t *m, uint32_t timeout_ms)
{
    return sdr_cond_timedwait_ms(&mc->cv, m, timeout_ms);
}
static inline void sdr_cond_signal(sdr_cond_t *c) { WakeConditionVariable(c); }
static inline void sdr_cond_broadcast(sdr_cond_t *c) { WakeAllConditionVariable(c); }
static inline void sdr_mono_cond_signal(sdr_mono_cond_t *mc) { WakeConditionVariable(&mc->cv); }
static inline void sdr_mono_cond_broadcast(sdr_mono_cond_t *mc) { WakeAllConditionVariable(&mc->cv); }

typedef struct {
    void (*fn)(void);
} sdr_win_once_ctx_t;

static BOOL CALLBACK sdr_win_once_trampoline(PINIT_ONCE once, PVOID param, PVOID *ctx)
{
    (void)once;
    (void)ctx;
    sdr_win_once_ctx_t *c = (sdr_win_once_ctx_t *)param;
    if (c != NULL && c->fn != NULL) c->fn();
    return TRUE;
}

static inline void sdr_once_run(sdr_once_t *o, void (*fn)(void))
{
    sdr_win_once_ctx_t c = { fn };
    InitOnceExecuteOnce(o, sdr_win_once_trampoline, &c, NULL);
}

static inline sdr_thread_id_t sdr_thread_self_id(void) { return GetCurrentThreadId(); }
static inline bool sdr_thread_id_equal(sdr_thread_id_t a, sdr_thread_id_t b) { return a == b; }

typedef struct {
    void *(*fn)(void *);
    void *arg;
} sdr_win_thr_pack_t;

static unsigned __stdcall sdr_win_thr_entry(void *p)
{
    sdr_win_thr_pack_t *pack = (sdr_win_thr_pack_t *)p;
    void *(*fn)(void *) = pack->fn;
    void *arg = pack->arg;
    free(pack);
    (void)fn(arg);
    return 0;
}

#ifndef STACK_SIZE_PARAM_IS_A_RESERVATION
#define STACK_SIZE_PARAM_IS_A_RESERVATION 0x00010000u
#endif

static inline int sdr_thread_create(sdr_thread_t *out, void *(*fn)(void *), void *arg, bool detached)
{
    sdr_win_thr_pack_t *pack = (sdr_win_thr_pack_t *)malloc(sizeof(sdr_win_thr_pack_t));
    if (pack == NULL) return -1;
    pack->fn = fn;
    pack->arg = arg;
    uintptr_t h = _beginthreadex(
        NULL,
        8u * 1024u * 1024u,
        sdr_win_thr_entry,
        pack,
        STACK_SIZE_PARAM_IS_A_RESERVATION,
        NULL
    );
    if (h == 0) {
        free(pack);
        return -1;
    }
    if (detached) {
        CloseHandle((HANDLE)h);
        if (out != NULL) *out = NULL;
    } else if (out != NULL) {
        *out = (HANDLE)h;
    }
    return 0;
}

static inline void sdr_thread_join(sdr_thread_t t)
{
    if (t != NULL) {
        WaitForSingleObject(t, INFINITE);
        CloseHandle(t);
    }
}

static inline void sdr_thread_detach(sdr_thread_t t)
{
    if (t != NULL) {
        CloseHandle(t);
    }
}

static inline bool sdr_tls_key_create(sdr_tls_key_t *k, void (SDR_TLS_DTOR_CC *dtor)(void *))
{
    *k = FlsAlloc(dtor);
    return *k != FLS_OUT_OF_INDEXES;
}

static inline bool sdr_tls_set(sdr_tls_key_t k, void *val)
{
    if (k == FLS_OUT_OF_INDEXES) return false;
    return FlsSetValue(k, val) != 0;
}

#else

#include <errno.h>
#include <pthread.h>
#include <time.h>

typedef pthread_mutex_t sdr_mutex_t;
#define SDR_MUTEX_INIT PTHREAD_MUTEX_INITIALIZER

typedef pthread_cond_t sdr_cond_t;
#define SDR_COND_INIT PTHREAD_COND_INITIALIZER

typedef pthread_once_t sdr_once_t;
#define SDR_ONCE_INIT PTHREAD_ONCE_INIT

typedef pthread_t sdr_thread_t;
typedef pthread_t sdr_thread_id_t;
typedef pthread_key_t sdr_tls_key_t;

#define SDR_TLS_DTOR_CC
#if defined(__x86_64__)
/* On Linux x86_64 glibc, `_setjmp` applies `PTR_MANGLE` to `%rbp`, which hides a live
 * heap pointer in `%rbp` whenever a small safepoint wrapper omits a frame-pointer spill.
 * Keep `_setjmp` for its `returns_twice` register-spill barrier, then record the raw
 * unmangled SysV callee-saved GPRs in the first 6 words of `jb` (never `longjmp`'d). */
#define SDR_SAVE_REGS(jb) do {                                            \
    jmp_buf *_sdr_jbp = &(jb);                                            \
    void *_sdr_jb = (void *)_sdr_jbp;                                     \
    SDR_ZERO_JMPBUF(_sdr_jbp);                                            \
    (void)_setjmp(*_sdr_jbp);                                             \
    __asm__ volatile(                                                     \
        "movq %%rbx,  0(%0)\n\t"                                          \
        "movq %%rbp,  8(%0)\n\t"                                          \
        "movq %%r12, 16(%0)\n\t"                                          \
        "movq %%r13, 24(%0)\n\t"                                          \
        "movq %%r14, 32(%0)\n\t"                                          \
        "movq %%r15, 40(%0)\n\t"                                          \
        :                                                                 \
        : "r"(_sdr_jb)                                                    \
        : "memory");                                                      \
} while (0)
#else
#define SDR_SAVE_REGS(jb) do {                                            \
    jmp_buf *_sdr_jbp = &(jb);                                            \
    SDR_ZERO_JMPBUF(_sdr_jbp);                                            \
    (void)_setjmp(*_sdr_jbp);                                             \
} while (0)
#endif

static inline void sdr_mutex_init(sdr_mutex_t *m) { pthread_mutex_init(m, NULL); }
static inline void sdr_mutex_destroy(sdr_mutex_t *m) { pthread_mutex_destroy(m); }
static inline void sdr_mutex_lock(sdr_mutex_t *m) { pthread_mutex_lock(m); }
static inline void sdr_mutex_unlock(sdr_mutex_t *m) { pthread_mutex_unlock(m); }

typedef struct {
    sdr_cond_t cv;
    bool use_monotonic;
} sdr_mono_cond_t;

static inline void sdr_cond_init(sdr_cond_t *c) { pthread_cond_init(c, NULL); }
static inline bool sdr_mono_cond_init(sdr_mono_cond_t *mc)
{
#if defined(__APPLE__)
    mc->use_monotonic = true;
    return pthread_cond_init(&mc->cv, NULL) == 0;
#else
    pthread_condattr_t attr;
    if (pthread_condattr_init(&attr) == 0) {
        if (pthread_condattr_setclock(&attr, CLOCK_MONOTONIC) == 0 &&
            pthread_cond_init(&mc->cv, &attr) == 0) {
            pthread_condattr_destroy(&attr);
            mc->use_monotonic = true;
            return true;
        }
        pthread_condattr_destroy(&attr);
    }
    mc->use_monotonic = false;
    return pthread_cond_init(&mc->cv, NULL) == 0;
#endif
}
static inline void sdr_cond_destroy(sdr_cond_t *c) { pthread_cond_destroy(c); }
static inline void sdr_cond_wait(sdr_cond_t *c, sdr_mutex_t *m) { pthread_cond_wait(c, m); }
static inline void sdr_mono_cond_wait(sdr_mono_cond_t *mc, sdr_mutex_t *m) { pthread_cond_wait(&mc->cv, m); }
static inline bool sdr_cond_timedwait_ms(sdr_cond_t *c, sdr_mutex_t *m, uint32_t timeout_ms)
{
#if defined(__APPLE__)
    struct timespec rel;
    rel.tv_sec = (time_t)(timeout_ms / 1000u);
    rel.tv_nsec = (long)((timeout_ms % 1000u) * 1000000u);
    return pthread_cond_timedwait_relative_np(c, m, &rel) == ETIMEDOUT;
#else
    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    int64_t total_ns = (int64_t)ts.tv_nsec + (int64_t)timeout_ms * 1000000LL;
    ts.tv_sec += (time_t)(total_ns / 1000000000LL);
    ts.tv_nsec = (long)(total_ns % 1000000000LL);
    return pthread_cond_timedwait(c, m, &ts) == ETIMEDOUT;
#endif
}
static inline bool sdr_mono_cond_timedwait_ms(sdr_mono_cond_t *mc, sdr_mutex_t *m, uint32_t timeout_ms)
{
#if defined(__APPLE__)
    struct timespec rel;
    rel.tv_sec = (time_t)(timeout_ms / 1000u);
    rel.tv_nsec = (long)((timeout_ms % 1000u) * 1000000u);
    return pthread_cond_timedwait_relative_np(&mc->cv, m, &rel) == ETIMEDOUT;
#else
    struct timespec ts;
    clock_gettime(mc->use_monotonic ? CLOCK_MONOTONIC : CLOCK_REALTIME, &ts);
    int64_t total_ns = (int64_t)ts.tv_nsec + (int64_t)timeout_ms * 1000000LL;
    ts.tv_sec += (time_t)(total_ns / 1000000000LL);
    ts.tv_nsec = (long)(total_ns % 1000000000LL);
    return pthread_cond_timedwait(&mc->cv, m, &ts) == ETIMEDOUT;
#endif
}
static inline void sdr_cond_signal(sdr_cond_t *c) { pthread_cond_signal(c); }
static inline void sdr_cond_broadcast(sdr_cond_t *c) { pthread_cond_broadcast(c); }
static inline void sdr_mono_cond_signal(sdr_mono_cond_t *mc) { pthread_cond_signal(&mc->cv); }
static inline void sdr_mono_cond_broadcast(sdr_mono_cond_t *mc) { pthread_cond_broadcast(&mc->cv); }

static inline void sdr_once_run(sdr_once_t *o, void (*fn)(void)) { pthread_once(o, fn); }

static inline sdr_thread_id_t sdr_thread_self_id(void) { return pthread_self(); }
static inline bool sdr_thread_id_equal(sdr_thread_id_t a, sdr_thread_id_t b) { return pthread_equal(a, b) != 0; }

static inline int sdr_thread_create(sdr_thread_t *out, void *(*fn)(void *), void *arg, bool detached)
{
    pthread_t tid;
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    {
        /* Match Windows (8 MiB reservation) and Linux glibc main-thread default:
         * macOS/iOS default pthread stack is only 512 KiB (musl 128 KiB), which
         * causes SIGBUS on deep recursive AST lowering or user tasks in workers. */
        size_t cur_stack = 0;
        const size_t min_stack = (size_t)8u * 1024u * 1024u;
        if (pthread_attr_getstacksize(&attr, &cur_stack) != 0 || cur_stack < min_stack) {
            (void)pthread_attr_setstacksize(&attr, min_stack);
        }
    }
    if (detached) {
        pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);
    }
    int rc = pthread_create(&tid, &attr, fn, arg);
    pthread_attr_destroy(&attr);
    if (rc == 0 && out != NULL) {
        *out = tid;
    }
    return rc;
}

static inline void sdr_thread_join(sdr_thread_t t) { pthread_join(t, NULL); }
static inline void sdr_thread_detach(sdr_thread_t t) { pthread_detach(t); }

static inline bool sdr_tls_key_create(sdr_tls_key_t *k, void (*dtor)(void *))
{
    return pthread_key_create(k, dtor) == 0;
}

static inline bool sdr_tls_set(sdr_tls_key_t k, void *val)
{
    return pthread_setspecific(k, val) == 0;
}

#endif

#endif

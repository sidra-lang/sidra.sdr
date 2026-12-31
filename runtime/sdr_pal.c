/* Sidra Minimal Core Platform Abstraction Layer (`runtime/sdr_pal.c`)
 *
 * The sole C object required by the core Sidra freestanding runtime (`base`, `gc`,
 * `conc`, `sys_core`). Owns only OS/hardware/ABI primitives that cannot be expressed
 * in portable LLVM IR: threads/mutexes/condvars/once, virtual memory, monotonic clock,
 * entropy seed, stdio fd write/stdin raw read, UTF-8 Windows argv/getenv, and GC
 * callee-saved register/stack capture stubs.
 *
 * Filesystem (`sdr_os_fs.c`), TCP networking (`sdr_os_net.c`), and subprocess/pipe
 * (`sdr_os_proc.c`) live in independent `.o` archive members pulled in only on demand.
 */

#if defined(_WIN32)

#include "include/sdr_win32_internal.h"
#ifndef PSAPI_VERSION
#define PSAPI_VERSION 2
#endif
#include <psapi.h>
#include <bcrypt.h>
#include <fcntl.h>
#include <io.h>
#include <malloc.h>
#include <stdio.h>

#if defined(_MSC_VER) || defined(__clang__)
#pragma comment(lib, "bcrypt.lib")
#endif

int64_t sdr_sys_time_mono_ns(void);

/* ---- UTF-8 argv & getenv (`sys.env`) ---- */

/* Parse Windows UTF-16 command line using standard CommandLineToArgvW rules (no shell32 dependency) */
void sdr_sys_normalize_args(int32_t *argc_ptr, char ***argv_ptr)
{
    if (argc_ptr == NULL || argv_ptr == NULL) return;
    const wchar_t *cmd = GetCommandLineW();
    if (cmd == NULL || *cmd == L'\0') return;

    char **argv = NULL;
    int32_t argc = 0;
    int32_t cap = 0;

    const wchar_t *p = cmd;
    /* argv[0]: program name (quotes toggle without backslash escaping) */
    {
        sdr_wbuf_t cur = {NULL, 0, 0};
        int in_q = 0;
        while (*p == L' ' || *p == L'\t') p++;
        while (*p != L'\0' && (in_q || (*p != L' ' && *p != L'\t'))) {
            if (*p == L'"') {
                in_q = !in_q;
            } else if (sdr_wbuf_push(&cur, *p) != 0) {
                free(cur.buf);
                return;
            }
            p++;
        }
        char *u8 = sdr_wide_to_utf8_alloc(cur.buf ? cur.buf : L"");
        free(cur.buf);
        if (u8 == NULL) return;
        cap = 16;
        argv = (char **)malloc((size_t)(cap + 1) * sizeof(char *));
        if (argv == NULL) {
            free(u8);
            return;
        }
        argv[argc++] = u8;
    }

    while (*p != L'\0') {
        while (*p == L' ' || *p == L'\t') p++;
        if (*p == L'\0') break;
        sdr_wbuf_t cur = {NULL, 0, 0};
        int in_q = 0;
        while (*p != L'\0') {
            if (!in_q && (*p == L' ' || *p == L'\t')) break;
            if (*p == L'\\') {
                size_t bs = 0;
                while (*p == L'\\') { bs++; p++; }
                if (*p == L'"') {
                    for (size_t k = 0; k < bs / 2u; k++) {
                        if (sdr_wbuf_push(&cur, L'\\') != 0) { free(cur.buf); goto fail_argv; }
                    }
                    if ((bs & 1u) != 0) {
                        if (sdr_wbuf_push(&cur, L'"') != 0) { free(cur.buf); goto fail_argv; }
                        p++;
                    } else {
                        in_q = !in_q;
                        p++;
                    }
                } else {
                    for (size_t k = 0; k < bs; k++) {
                        if (sdr_wbuf_push(&cur, L'\\') != 0) { free(cur.buf); goto fail_argv; }
                    }
                }
            } else if (*p == L'"') {
                if (in_q && p[1] == L'"') {
                    if (sdr_wbuf_push(&cur, L'"') != 0) { free(cur.buf); goto fail_argv; }
                    p += 2;
                } else {
                    in_q = !in_q;
                    p++;
                }
            } else {
                if (sdr_wbuf_push(&cur, *p) != 0) { free(cur.buf); goto fail_argv; }
                p++;
            }
        }
        char *u8 = sdr_wide_to_utf8_alloc(cur.buf ? cur.buf : L"");
        free(cur.buf);
        if (u8 == NULL) goto fail_argv;
        if (argc >= cap) {
            int32_t ncap = cap * 2;
            char **na = (char **)realloc(argv, (size_t)(ncap + 1) * sizeof(char *));
            if (na == NULL) { free(u8); goto fail_argv; }
            argv = na;
            cap = ncap;
        }
        argv[argc++] = u8;
    }
    argv[argc] = NULL;
    *argc_ptr = argc;
    *argv_ptr = argv;
    return;

fail_argv:
    for (int32_t i = 0; i < argc; i++) free(argv[i]);
    free(argv);
}

static INIT_ONCE _getenv_fls_once = INIT_ONCE_STATIC_INIT;
static DWORD _getenv_fls_key = FLS_OUT_OF_INDEXES;

static void WINAPI sdr_getenv_fls_dtor(void *p)
{
    free(p);
}

static BOOL CALLBACK sdr_getenv_fls_init_cb(PINIT_ONCE once, PVOID param, PVOID *ctx)
{
    (void)once;
    (void)param;
    (void)ctx;
    _getenv_fls_key = FlsAlloc(sdr_getenv_fls_dtor);
    return TRUE;
}

const char *sdr_sys_getenv(const char *name)
{
    if (name == NULL || name[0] == '\0') return NULL;
    wchar_t *wname = sdr_utf8_to_wide(name);
    if (wname == NULL) return NULL;

    wchar_t *wval = NULL;
    DWORD cap = GetEnvironmentVariableW(wname, NULL, 0);
    if (cap == 0) {
        DWORD err = GetLastError();
        free(wname);
        if (err == ERROR_ENVVAR_NOT_FOUND) return NULL;
        return "";
    }

    int ok = 0;
    for (int attempt = 0; attempt < 16; attempt++) {
        wchar_t *buf = (wchar_t *)malloc((size_t)cap * sizeof(wchar_t));
        if (buf == NULL) {
            free(wname);
            return NULL;
        }
        DWORD got = GetEnvironmentVariableW(wname, buf, cap);
        if (got == 0) {
            DWORD err = GetLastError();
            free(buf);
            free(wname);
            if (err == ERROR_ENVVAR_NOT_FOUND) return NULL;
            return "";
        }
        if (got >= cap) {
            /* Variable grew concurrently between sizing and read: resize and retry */
            free(buf);
            cap = got;
            continue;
        }
        wval = buf;
        ok = 1;
        break;
    }
    free(wname);
    if (!ok || wval == NULL) return NULL;

    char *u8 = sdr_wide_to_utf8_alloc(wval);
    free(wval);
    if (u8 == NULL) return NULL;

    InitOnceExecuteOnce(&_getenv_fls_once, sdr_getenv_fls_init_cb, NULL, NULL);
    if (_getenv_fls_key == FLS_OUT_OF_INDEXES) {
        free(u8);
        return NULL;
    }
    void *prev = FlsGetValue(_getenv_fls_key);
    if (!FlsSetValue(_getenv_fls_key, u8)) {
        free(u8);
        return NULL;
    }
    free(prev);
    return u8;
}

/* ---- Host platform & executable path discovery (`sys.env`) ---- */

const char *sdr_sys_host_os(void)
{
    return "windows";
}


int64_t sdr_sys_fd_write(int32_t fd, const void *buf, int64_t len)
{
    if (fd < 0 || buf == NULL || len <= 0) return 0;
    HANDLE h = INVALID_HANDLE_VALUE;
    if (fd == 1) h = GetStdHandle(STD_OUTPUT_HANDLE);
    else if (fd == 2) h = GetStdHandle(STD_ERROR_HANDLE);
    else if (fd < 2048) {
        intptr_t osfh = _get_osfhandle(fd);
        if (osfh != -1 && osfh != -2) h = (HANDLE)osfh;
    }
    if (h == INVALID_HANDLE_VALUE || h == NULL) return -1;

    const unsigned char *p = (const unsigned char *)buf;
    int64_t rem = len;
    while (rem > 0) {
        DWORD chunk = (rem > (int64_t)0x40000000LL) ? (DWORD)0x40000000UL : (DWORD)rem;
        DWORD written = 0;
        if (!WriteFile(h, p, chunk, &written, NULL)) return -1;
        if (written == 0) return -1;
        p += written;
        rem -= (int64_t)written;
    }
    return len;
}

void sdr_sys_stdio_flush(int32_t fd)
{
    if (fd == 1) fflush(stdout);
    else if (fd == 2) fflush(stderr);
}


int32_t sdr_os_stdin_raw_read(void *buf, int32_t cap)
{
    if (buf == NULL || cap <= 0) return -1;
    static int stdin_bin = 0;
    if (!__atomic_load_n(&stdin_bin, __ATOMIC_ACQUIRE)) {
        int fno = _fileno(stdin);
        if (fno >= 0) (void)_setmode(fno, _O_BINARY);
        __atomic_store_n(&stdin_bin, 1, __ATOMIC_RELEASE);
    }
    HANDLE h = GetStdHandle(STD_INPUT_HANDLE);
    if (h == INVALID_HANDLE_VALUE || h == NULL) return -1;
    DWORD n = 0;
    if (ReadFile(h, buf, (DWORD)cap, &n, NULL)) {
        return (int32_t)n;
    }
    DWORD err = GetLastError();
    if (err == ERROR_BROKEN_PIPE || err == ERROR_HANDLE_EOF) return 0;
    return -1;
}

/* ---- Time helpers (`sys.time`) ---- */

int64_t sdr_sys_time_now_ms(void)
{
    FILETIME ft;
    GetSystemTimeAsFileTime(&ft);
    return sdr_filetime_to_unix_ms(ft);
}

static INIT_ONCE _qpc_once = INIT_ONCE_STATIC_INIT;
static LARGE_INTEGER _qpc_freq = {0};

static BOOL CALLBACK sdr_init_qpc_cb(PINIT_ONCE once, PVOID param, PVOID *ctx)
{
    (void)once;
    (void)param;
    (void)ctx;
    QueryPerformanceFrequency(&_qpc_freq);
    return TRUE;
}

int64_t sdr_sys_time_mono_ns(void)
{
    InitOnceExecuteOnce(&_qpc_once, sdr_init_qpc_cb, NULL, NULL);
    LARGE_INTEGER now;
    QueryPerformanceCounter(&now);
    int64_t f = _qpc_freq.QuadPart;
    if (f <= 0) return 0;
    int64_t sec = now.QuadPart / f;
    int64_t rem = now.QuadPart % f;
    return sec * 1000000000LL + (rem * 1000000000LL) / f;
}


void sdr_sys_sleep_ms(int64_t ms)
{
    if (ms <= 0) return;
    while (ms > 0x7FFFFFFFLL) {
        Sleep((DWORD)0x7FFFFFFFu);
        ms -= 0x7FFFFFFFLL;
    }
    Sleep((DWORD)ms);
}

/* ---- OS entropy seed (`std.rand`) ---- */

int64_t sdr_sys_rand_seed(void)
{
    uint64_t seed = 0;
    if (BCryptGenRandom(NULL, (PUCHAR)&seed, (ULONG)sizeof(seed), BCRYPT_USE_SYSTEM_PREFERRED_RNG) != 0) {
        seed = (uint64_t)sdr_sys_time_mono_ns() ^ ((uint64_t)GetCurrentProcessId() << 32);
    }
    return (int64_t)seed;
}


#else /* !defined(_WIN32) */

#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE
#endif
#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE
#endif
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#ifndef MAP_ANON
#define MAP_ANON MAP_ANONYMOUS
#endif
#include <time.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <TargetConditionals.h>
#include <mach/mach.h>
#include <mach/task_info.h>
#endif

const char *sdr_sys_host_os(void)
{
#if defined(__APPLE__)
#if defined(TARGET_OS_IPHONE) && TARGET_OS_IPHONE
    return "ios";
#else
    return "macos";
#endif
#elif defined(__linux__)
    return "linux";
#else
    return "posix";
#endif
}


int64_t sdr_sys_fd_write(int32_t fd, const void *buf, int64_t len)
{
    if (fd < 0 || buf == NULL || len <= 0) return 0;
    const unsigned char *p = (const unsigned char *)buf;
    int64_t rem = len;
    while (rem > 0) {
        size_t chunk = (rem > (int64_t)0x40000000LL) ? (size_t)0x40000000ULL : (size_t)rem;
        ssize_t n = write(fd, p, chunk);
        if (n > 0) {
            p += n;
            rem -= (int64_t)n;
        } else if (n < 0 && errno == EINTR) {
            continue;
        } else {
            return -1;
        }
    }
    return len;
}

void sdr_sys_stdio_flush(int32_t fd)
{
    if (fd == 1) fflush(stdout);
    else if (fd == 2) fflush(stderr);
}

/* ---- Filesystem & env helpers (`sys.fs`, `sys.env`) ---- */

void sdr_sys_normalize_args(int32_t *argc_ptr, char ***argv_ptr)
{
    (void)argc_ptr;
    (void)argv_ptr;
}

const char *sdr_sys_getenv(const char *name)
{
    if (name == NULL || name[0] == '\0') return NULL;
    return getenv(name);
}


int32_t sdr_os_stdin_raw_read(void *buf, int32_t cap)
{
    if (buf == NULL || cap <= 0) return -1;
    for (;;) {
        ssize_t n = read(0, buf, (size_t)cap);
        if (n >= 0) return (int32_t)n;
        if (errno == EINTR) continue;
        return -1;
    }
}

/* ---- Time helpers (`sys.time`) ---- */

int64_t sdr_sys_time_now_ms(void)
{
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) != 0) return 0;
    return (int64_t)ts.tv_sec * 1000LL + (int64_t)(ts.tv_nsec / 1000000L);
}


int64_t sdr_sys_time_mono_ns(void)
{
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

void sdr_sys_sleep_ms(int64_t ms)
{
    if (ms <= 0) return;
    while (ms > 0) {
        int64_t chunk_ms = (ms > 86400000LL) ? 86400000LL : ms;
        int64_t target_ns = sdr_sys_time_mono_ns() + chunk_ms * 1000000LL;
        for (;;) {
            int64_t rem_ns = target_ns - sdr_sys_time_mono_ns();
            if (rem_ns <= 0) break;
            struct timespec req;
            req.tv_sec = (time_t)(rem_ns / 1000000000LL);
            req.tv_nsec = (long)(rem_ns % 1000000000LL);
            if (nanosleep(&req, NULL) == 0) break;
            if (errno != EINTR) break;
        }
        ms -= chunk_ms;
    }
}

/* ---- OS entropy seed (`std.rand`) ---- */

int64_t sdr_sys_rand_seed(void)
{
    uint64_t seed = 0;
#if defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__)
    arc4random_buf(&seed, sizeof(seed));
#else
    int fd = open("/dev/urandom", O_RDONLY);
    if (fd >= 0) {
        ssize_t n = read(fd, &seed, sizeof(seed));
        close(fd);
        if (n != (ssize_t)sizeof(seed)) {
            seed = (uint64_t)sdr_sys_time_mono_ns() ^ ((uint64_t)getpid() << 32);
        }
    } else {
        seed = (uint64_t)sdr_sys_time_mono_ns() ^ ((uint64_t)getpid() << 32);
    }
#endif
    return (int64_t)seed;
}


#endif /* !defined(_WIN32) */

/* ---- Platform-independent Core PAL shared by POSIX and Win32 ---- */

#include "include/sdr_os_thread.h"

const char *sdr_sys_host_arch(void)
{
#if defined(__aarch64__) || defined(_M_ARM64)
    return "arm64";
#elif defined(__x86_64__) || defined(_M_X64)
    return "x86_64";
#else
    return "unknown";
#endif
}

void sdr_bench_black_box_mem(void *slot)
{
#if defined(__GNUC__) || defined(__clang__)
    __asm__ volatile("" : "+r"(slot) : : "memory");
#else
    void *volatile sink = slot;
    (void)sink;
#endif
}

void sdr_bench_black_box_void(void)
{
#if defined(__GNUC__) || defined(__clang__)
    __asm__ volatile("" : : : "memory");
#else
    volatile int32_t sink = 0;
    (void)sink;
#endif
}


/* ---- Portable OS Thread / Mutex / Cond / Once wrappers for freestanding runtime ---- */

static sdr_mutex_t _sdr_os_static_mu[16] = {
    SDR_MUTEX_INIT, SDR_MUTEX_INIT, SDR_MUTEX_INIT, SDR_MUTEX_INIT,
    SDR_MUTEX_INIT, SDR_MUTEX_INIT, SDR_MUTEX_INIT, SDR_MUTEX_INIT,
    SDR_MUTEX_INIT, SDR_MUTEX_INIT, SDR_MUTEX_INIT, SDR_MUTEX_INIT,
    SDR_MUTEX_INIT, SDR_MUTEX_INIT, SDR_MUTEX_INIT, SDR_MUTEX_INIT
};
static sdr_cond_t _sdr_os_static_cv[12] = {
    SDR_COND_INIT, SDR_COND_INIT, SDR_COND_INIT, SDR_COND_INIT,
    SDR_COND_INIT, SDR_COND_INIT, SDR_COND_INIT, SDR_COND_INIT,
    SDR_COND_INIT, SDR_COND_INIT, SDR_COND_INIT, SDR_COND_INIT
};
static sdr_once_t _sdr_os_static_once[8] = {
    SDR_ONCE_INIT, SDR_ONCE_INIT, SDR_ONCE_INIT, SDR_ONCE_INIT,
    SDR_ONCE_INIT, SDR_ONCE_INIT, SDR_ONCE_INIT, SDR_ONCE_INIT
};

void *sdr_os_static_mutex(int32_t id)
{
    return (id >= 0 && id < 16) ? (void *)&_sdr_os_static_mu[id] : NULL;
}

void *sdr_os_static_cond(int32_t id)
{
    return (id >= 0 && id < 12) ? (void *)&_sdr_os_static_cv[id] : NULL;
}

void sdr_os_static_once(int32_t id, void (*fn)(void))
{
    if (id >= 0 && id < 8 && fn != NULL) {
        sdr_once_run(&_sdr_os_static_once[id], fn);
    }
}

void *sdr_os_mutex_new(void)
{
    sdr_mutex_t *m = (sdr_mutex_t *)calloc(1, sizeof(sdr_mutex_t));
    if (m == NULL) abort();
    sdr_mutex_init(m);
    return (void *)m;
}

void sdr_os_mutex_free(void *m)
{
    if (m != NULL) {
        sdr_mutex_destroy((sdr_mutex_t *)m);
        free(m);
    }
}

void sdr_os_mutex_lock(void *m)
{
    sdr_mutex_lock((sdr_mutex_t *)m);
}

void sdr_os_mutex_unlock(void *m)
{
    sdr_mutex_unlock((sdr_mutex_t *)m);
}

void *sdr_os_cond_new(void)
{
    sdr_cond_t *c = (sdr_cond_t *)calloc(1, sizeof(sdr_cond_t));
    if (c == NULL) abort();
    sdr_cond_init(c);
    return (void *)c;
}

void sdr_os_cond_free(void *c)
{
    if (c != NULL) {
        sdr_cond_destroy((sdr_cond_t *)c);
        free(c);
    }
}

void sdr_os_cond_wait(void *c, void *m)
{
    sdr_cond_wait((sdr_cond_t *)c, (sdr_mutex_t *)m);
}

static inline uint32_t sdr_clamp_timedwait_ms(int32_t ms)
{
    return (ms <= 0) ? 0u : (uint32_t)ms;
}

int32_t sdr_os_cond_timedwait_ms(void *c, void *m, int32_t ms)
{
    return sdr_cond_timedwait_ms((sdr_cond_t *)c, (sdr_mutex_t *)m, sdr_clamp_timedwait_ms(ms)) ? 1 : 0;
}

void sdr_os_cond_signal(void *c)
{
    sdr_cond_signal((sdr_cond_t *)c);
}

void sdr_os_cond_broadcast(void *c)
{
    sdr_cond_broadcast((sdr_cond_t *)c);
}

void *sdr_os_mono_cond_new(void)
{
    sdr_mono_cond_t *mc = (sdr_mono_cond_t *)calloc(1, sizeof(sdr_mono_cond_t));
    if (mc == NULL) return NULL;
    if (!sdr_mono_cond_init(mc)) {
        free(mc);
        return NULL;
    }
    return (void *)mc;
}

void sdr_os_mono_cond_wait(void *mc, void *m)
{
    sdr_mono_cond_wait((sdr_mono_cond_t *)mc, (sdr_mutex_t *)m);
}

int32_t sdr_os_mono_cond_timedwait_ms(void *mc, void *m, int32_t ms)
{
    return sdr_mono_cond_timedwait_ms((sdr_mono_cond_t *)mc, (sdr_mutex_t *)m, sdr_clamp_timedwait_ms(ms)) ? 1 : 0;
}

void sdr_os_mono_cond_signal(void *mc)
{
    sdr_mono_cond_signal((sdr_mono_cond_t *)mc);
}

void sdr_os_mono_cond_broadcast(void *mc)
{
    sdr_mono_cond_broadcast((sdr_mono_cond_t *)mc);
}

void *sdr_os_thread_spawn(void *(*fn)(void *), void *arg, int32_t detached)
{
    if (detached != 0) {
        return sdr_thread_create(NULL, fn, arg, true) == 0 ? (void *)(uintptr_t)1 : NULL;
    }
    sdr_thread_t *t = (sdr_thread_t *)calloc(1, sizeof(sdr_thread_t));
    if (t == NULL) return NULL;
    if (sdr_thread_create(t, fn, arg, false) != 0) {
        free(t);
        return NULL;
    }
    return (void *)t;
}

void sdr_os_thread_join(void *t)
{
    if (t != NULL) {
        sdr_thread_join(*(sdr_thread_t *)t);
        free(t);
    }
}

void sdr_os_thread_detach(void *t)
{
    if (t != NULL) {
        sdr_thread_detach(*(sdr_thread_t *)t);
        free(t);
    }
}

int32_t sdr_os_hw_cpus(void)
{
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    return (int32_t)si.dwNumberOfProcessors;
#else
    return (int32_t)sysconf(_SC_NPROCESSORS_ONLN);
#endif
}

/* ---- Portable OS Virtual Memory, Aligned Alloc & Yield wrappers ---- */

void sdr_os_thread_yield(void)
{
#if defined(_WIN32)
    SwitchToThread();
#else
    sched_yield();
#endif
}

void *sdr_os_vm_alloc_pages(size_t size)
{
#if defined(_WIN32)
    return VirtualAlloc(NULL, size, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
#else
    void *p = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    return (p == MAP_FAILED) ? NULL : p;
#endif
}

void sdr_os_vm_free_pages(void *ptr, size_t size)
{
#if defined(_WIN32)
    (void)size;
    if (ptr != NULL) VirtualFree(ptr, 0, MEM_RELEASE);
#else
    if (ptr != NULL) munmap(ptr, size);
#endif
}

void *sdr_os_vm_alloc_aligned(size_t size, size_t align, void **raw_out)
{
    if (raw_out == NULL || size == 0u || align == 0u || (align & (align - 1u)) != 0u ||
        align > size || size > SIZE_MAX / 2u) {
        return NULL;
    }
#if defined(_WIN32)
    void *raw = VirtualAlloc(NULL, size * 2u, MEM_RESERVE, PAGE_NOACCESS);
    if (raw == NULL) return NULL;
    uintptr_t raw_addr = (uintptr_t)raw;
    uintptr_t aligned = (raw_addr + align - 1u) & ~(uintptr_t)(align - 1u);
    if (VirtualAlloc((void *)aligned, size, MEM_COMMIT, PAGE_READWRITE) == NULL) {
        VirtualFree(raw, 0, MEM_RELEASE);
        return NULL;
    }
    *raw_out = raw;
    return (void *)aligned;
#else
    void *raw = mmap(NULL, size * 2u, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (raw == MAP_FAILED) return NULL;
    uintptr_t raw_addr = (uintptr_t)raw;
    uintptr_t aligned = (raw_addr + align - 1u) & ~(uintptr_t)(align - 1u);
    size_t lead = aligned - raw_addr;
    size_t tail = (raw_addr + size * 2u) - (aligned + size);
    if (lead > 0) munmap(raw, lead);
    if (tail > 0) munmap((void *)(aligned + size), tail);
    *raw_out = (void *)aligned;
    return (void *)aligned;
#endif
}

void sdr_os_vm_free_aligned(void *aligned, void *raw_base, size_t size)
{
#if defined(_WIN32)
    (void)aligned;
    (void)size;
    if (raw_base != NULL) VirtualFree(raw_base, 0, MEM_RELEASE);
#else
    (void)raw_base;
    if (aligned != NULL) munmap(aligned, size);
#endif
}

void *sdr_os_aligned_alloc64(size_t n)
{
#if defined(_WIN32)
    return _aligned_malloc(n, 64u);
#else
    void *raw = NULL;
    if (posix_memalign(&raw, 64u, n) != 0) return NULL;
    return raw;
#endif
}

void *sdr_os_aligned_calloc64(size_t n)
{
#if defined(_WIN32)
    void *raw = _aligned_malloc(n, 64u);
    if (raw != NULL) memset(raw, 0, n);
    return raw;
#else
    /* For >= 16 KiB allocations, OS allocators typically satisfy `calloc` from
     * page-aligned zero-fill-on-demand anonymous mappings, avoiding an eager
     * user-space `memset` pass while still freeing cleanly via `free()`. */
    if (n >= 16384u) {
        void *p = calloc(1u, n);
        if (p != NULL) {
            if (((uintptr_t)p & 63u) == 0u) return p;
            free(p);
        }
    }
    void *raw = NULL;
    if (posix_memalign(&raw, 64u, n) != 0) return NULL;
    memset(raw, 0, n);
    return raw;
#endif
}

void sdr_os_aligned_free(void *p)
{
#if defined(_WIN32)
    _aligned_free(p);
#else
    free(p);
#endif
}

void (*sdr_os_aligned_free_fn(void))(void *)
{
    return sdr_os_aligned_free;
}

/* ---- Portable Stack Probe, jmp_buf Size & Host TLS Destructor wrappers ---- */

#if defined(__clang__)
#define SDR_NO_SANITIZE_STACK __attribute__((no_sanitize("address", "thread"), noinline))
#elif defined(__GNUC__)
#define SDR_NO_SANITIZE_STACK __attribute__((no_sanitize_address, no_sanitize_thread, noinline))
#else
#define SDR_NO_SANITIZE_STACK
#endif

SDR_NO_SANITIZE_STACK uintptr_t sdr_os_current_stack_sp(void)
{
    volatile uintptr_t sp_probe = 0;
    uintptr_t addr = (uintptr_t)&sp_probe;
    __asm__ volatile("" : "+r"(addr) :: "memory");
    return addr;
}

size_t sdr_os_jmp_buf_size(void)
{
    return sizeof(jmp_buf);
}

static sdr_tls_key_t _sdr_os_host_tls_key;
static int32_t _sdr_os_host_tls_inited = 0;
static int32_t _sdr_os_host_tls_valid = 0;
static void (*_sdr_os_host_tls_dtor)(void *) = NULL;

static void SDR_TLS_DTOR_CC _sdr_os_host_tls_trampoline(void *ptr)
{
    void (*fn)(void *) = __atomic_load_n(&_sdr_os_host_tls_dtor, __ATOMIC_ACQUIRE);
    if (fn != NULL) fn(ptr);
}

int32_t sdr_os_host_tls_set(void (*dtor)(void *), void *val)
{
    if (__atomic_load_n(&_sdr_os_host_tls_inited, __ATOMIC_ACQUIRE) == 0) {
        sdr_mutex_lock(&_sdr_os_static_mu[5]);
        if (_sdr_os_host_tls_inited == 0) {
            __atomic_store_n(&_sdr_os_host_tls_dtor, dtor, __ATOMIC_RELEASE);
            _sdr_os_host_tls_valid =
                sdr_tls_key_create(&_sdr_os_host_tls_key, _sdr_os_host_tls_trampoline) ? 1 : 0;
            __atomic_store_n(&_sdr_os_host_tls_inited, 1, __ATOMIC_RELEASE);
        }
        sdr_mutex_unlock(&_sdr_os_static_mu[5]);
    }
    if (!_sdr_os_host_tls_valid) return 0;
    return sdr_tls_set(_sdr_os_host_tls_key, val) ? 1 : 0;
}

void sdr_os_host_tls_clear(void)
{
    if (__atomic_load_n(&_sdr_os_host_tls_inited, __ATOMIC_ACQUIRE) != 0 && _sdr_os_host_tls_valid) {
        (void)sdr_tls_set(_sdr_os_host_tls_key, NULL);
    }
}

/* ---- Portable OS Page Size, Page Release, Env Int64 & Atexit wrappers ---- */

static size_t _sdr_os_cached_page_size = 0;

size_t sdr_os_page_size(void)
{
    size_t ps = __atomic_load_n(&_sdr_os_cached_page_size, __ATOMIC_RELAXED);
    if (__builtin_expect(ps != 0, 1)) return ps;
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    ps = (size_t)si.dwPageSize;
#else
    long v = sysconf(_SC_PAGESIZE);
    ps = (v > 0) ? (size_t)v : 4096u;
#endif
    if (ps < 4096u || (ps & (ps - 1u)) != 0u) ps = 4096u;
    __atomic_store_n(&_sdr_os_cached_page_size, ps, __ATOMIC_RELAXED);
    return ps;
}

/* ---- Runtime Command-Line Arguments (`sdr_set_args` / `sys.env.args`) ---- */

static int32_t g_sdr_argc = 0;
static char **g_sdr_argv = NULL;
#if defined(_WIN32)
static int32_t g_sdr_norm_argc = 0;
static char **g_sdr_norm_argv = NULL;
#endif

void sdr_set_args(int32_t argc, char **argv)
{
    int32_t n = 0;
    if (argc > 0 && argv != NULL) {
        while (n < argc && argv[n] != NULL) n++;
    }
    int32_t next_argc = n;
    char **next_argv = (n > 0) ? argv : NULL;
#if defined(_WIN32)
    int32_t prev_norm_argc = g_sdr_norm_argc;
    char **prev_norm_argv = g_sdr_norm_argv;
    char **before_norm = next_argv;
    sdr_sys_normalize_args(&next_argc, &next_argv);
    __atomic_store_n(&g_sdr_argv, next_argv, __ATOMIC_RELEASE);
    __atomic_store_n(&g_sdr_argc, next_argc, __ATOMIC_RELEASE);
    if (next_argv != before_norm && next_argv != NULL) {
        g_sdr_norm_argc = next_argc;
        g_sdr_norm_argv = next_argv;
    } else {
        g_sdr_norm_argc = 0;
        g_sdr_norm_argv = NULL;
    }
    if (prev_norm_argv != NULL && prev_norm_argv != next_argv) {
        for (int32_t i = 0; i < prev_norm_argc; i++) free(prev_norm_argv[i]);
        free(prev_norm_argv);
    }
#else
    __atomic_store_n(&g_sdr_argv, next_argv, __ATOMIC_RELEASE);
    __atomic_store_n(&g_sdr_argc, next_argc, __ATOMIC_RELEASE);
#endif
}

int32_t sdr_get_argc(void)
{
    return __atomic_load_n(&g_sdr_argc, __ATOMIC_ACQUIRE);
}

char **sdr_get_argv(void)
{
    return __atomic_load_n(&g_sdr_argv, __ATOMIC_ACQUIRE);
}

/* ---- Process Physical & Resident Memory Probes (`sys.mem`) ----
 *
 * Probe status codes returned by `sdr_os_process_phys_probe` and
 * `sdr_os_process_rss_probe`:
 *   0 = OS query succeeded and required metric field is present (*out_bytes >= 0)
 *   1 = OS query succeeded but required metric field is unavailable (e.g. Apple
 *       `TASK_VM_INFO` count < `TASK_VM_INFO_REV1_COUNT` or `MACH_TASK_BASIC_INFO`
 *       count < `MACH_TASK_BASIC_INFO_COUNT`)
 *  -1 = OS query failed or unsupported platform
 *
 * Apple `processPhysicalBytes` strictly reports `TASK_VM_INFO.phys_footprint`
 * and never substitutes `MACH_TASK_BASIC_INFO.resident_size` (RSS) on failure.
 */

#if defined(__linux__)
static int64_t sdr_linux_statm_rss_bytes(void)
{
    int fd = open("/proc/self/statm", O_RDONLY | O_CLOEXEC);
    if (fd < 0) return -1;
    char buf[256];
    size_t used = 0;
    while (used + 1u < sizeof(buf)) {
        ssize_t n = read(fd, buf + used, sizeof(buf) - 1u - used);
        if (n < 0) {
            if (errno == EINTR) continue;
            close(fd);
            return -1;
        }
        if (n == 0) break;
        used += (size_t)n;
    }
    close(fd);
    buf[used] = '\0';

    /* Format: "<size_pages> <resident_pages> ..." */
    const char *p = buf;
    while (*p == ' ' || *p == '\t') p++;
    if (*p < '0' || *p > '9') return -1;
    while (*p >= '0' && *p <= '9') p++;
    while (*p == ' ' || *p == '\t') p++;
    if (*p < '0' || *p > '9') return -1;

    uint64_t rss_pages = 0;
    while (*p >= '0' && *p <= '9') {
        uint64_t d = (uint64_t)(*p - '0');
        if (rss_pages > (UINT64_MAX - d) / 10u) return -1;
        rss_pages = rss_pages * 10u + d;
        p++;
    }
    uint64_t ps = (uint64_t)sdr_os_page_size();
    if (ps == 0u || rss_pages > (uint64_t)INT64_MAX / ps) return -1;
    return (int64_t)(rss_pages * ps);
}
#endif

int32_t sdr_os_process_rss_probe(int64_t *out_bytes)
{
    if (out_bytes != NULL) *out_bytes = -1;
#if defined(__APPLE__)
    mach_task_basic_info_data_t basic;
    memset(&basic, 0, sizeof(basic));
    mach_msg_type_number_t count = MACH_TASK_BASIC_INFO_COUNT;
    kern_return_t kr = task_info(mach_task_self(), MACH_TASK_BASIC_INFO, (task_info_t)&basic, &count);
    if (kr != KERN_SUCCESS) return -1;
    if (count < MACH_TASK_BASIC_INFO_COUNT) return 1;
    int64_t val = (basic.resident_size > (mach_vm_size_t)INT64_MAX)
        ? INT64_MAX
        : (int64_t)basic.resident_size;
    if (out_bytes != NULL) *out_bytes = val;
    return 0;
#elif defined(_WIN32)
    PROCESS_MEMORY_COUNTERS pmc;
    memset(&pmc, 0, sizeof(pmc));
    pmc.cb = (DWORD)sizeof(pmc);
    if (!K32GetProcessMemoryInfo(GetCurrentProcess(), &pmc, (DWORD)sizeof(pmc))) return -1;
    if (pmc.cb < (DWORD)sizeof(PROCESS_MEMORY_COUNTERS)) return 1;
    int64_t val = ((uint64_t)pmc.WorkingSetSize > (uint64_t)INT64_MAX)
        ? INT64_MAX
        : (int64_t)pmc.WorkingSetSize;
    if (out_bytes != NULL) *out_bytes = val;
    return 0;
#elif defined(__linux__)
    int64_t v = sdr_linux_statm_rss_bytes();
    if (v < 0) return -1;
    if (out_bytes != NULL) *out_bytes = v;
    return 0;
#else
    return -1;
#endif
}

int32_t sdr_os_process_phys_probe(int64_t *out_bytes)
{
    if (out_bytes != NULL) *out_bytes = -1;
#if defined(__APPLE__)
    task_vm_info_data_t vm_info;
    memset(&vm_info, 0, sizeof(vm_info));
    mach_msg_type_number_t count = TASK_VM_INFO_COUNT;
    kern_return_t kr = task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&vm_info, &count);
    if (kr != KERN_SUCCESS) return -1;
    if (count < TASK_VM_INFO_REV1_COUNT) return 1;
    int64_t val = (vm_info.phys_footprint > (mach_vm_size_t)INT64_MAX)
        ? INT64_MAX
        : (int64_t)vm_info.phys_footprint;
    if (out_bytes != NULL) *out_bytes = val;
    return 0;
#elif defined(_WIN32)
    return sdr_os_process_rss_probe(out_bytes);
#elif defined(__linux__)
    return sdr_os_process_rss_probe(out_bytes);
#else
    return -1;
#endif
}

int64_t sdr_os_process_rss_bytes(void)
{
    int64_t val = -1;
    return (sdr_os_process_rss_probe(&val) == 0) ? val : -1;
}

int64_t sdr_os_process_phys_bytes(void)
{
    int64_t val = -1;
    return (sdr_os_process_phys_probe(&val) == 0) ? val : -1;
}

void sdr_os_vm_advise_release(void *aligned_addr, size_t aligned_len, int32_t aggressive)
{
#if defined(_WIN32)
    (void)aggressive;
    VirtualAlloc(aligned_addr, aligned_len, MEM_RESET, PAGE_READWRITE);
#elif defined(__APPLE__) && defined(MADV_FREE_REUSABLE)
    madvise(aligned_addr, aligned_len, (aggressive != 0) ? MADV_DONTNEED : MADV_FREE_REUSABLE);
#elif defined(__APPLE__) && defined(MADV_FREE)
    madvise(aligned_addr, aligned_len, (aggressive != 0) ? MADV_DONTNEED : MADV_FREE);
#elif defined(MADV_DONTNEED)
    (void)aggressive;
    madvise(aligned_addr, aligned_len, MADV_DONTNEED);
#else
    (void)aggressive;
    (void)aligned_addr;
    (void)aligned_len;
#endif
}


/* ---- Minimal Hardware / ABI Assertions & Fiber PAL ---- */

#include <stddef.h>

#if defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__)
_Static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__,
               "runtime/src/sys_fs.sdr and rc_types.sdr assume little-endian host");
#endif
_Static_assert(sizeof(bool) == 1, "runtime/src/rc_types.sdr assumes 1-byte C bool");

#if defined(__APPLE__)
#define SDR_ASM_SYM(name) "_" #name
#else
#define SDR_ASM_SYM(name) #name
#endif

/* ---- Cross-Platform Stackful Fiber PAL (guard-paged stacks + asm context switch) ---- */

#if defined(__SANITIZE_ADDRESS__)
#define SDR_HAS_ASAN 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define SDR_HAS_ASAN 1
#else
#define SDR_HAS_ASAN 0
#endif
#else
#define SDR_HAS_ASAN 0
#endif

#if defined(__SANITIZE_THREAD__)
#define SDR_HAS_TSAN 1
#elif defined(__has_feature)
#if __has_feature(thread_sanitizer)
#define SDR_HAS_TSAN 1
#else
#define SDR_HAS_TSAN 0
#endif
#else
#define SDR_HAS_TSAN 0
#endif

#if SDR_HAS_ASAN
extern void __sanitizer_start_switch_fiber(void **fake_stack_save, const void *bottom, size_t size);
extern void __sanitizer_finish_switch_fiber(void *fake_stack_save, const void **bottom_old, size_t *size_old);
extern void __asan_unpoison_memory_region(void const volatile *addr, size_t size);
#endif

#if SDR_HAS_TSAN
extern void *__tsan_get_current_fiber(void);
extern void *__tsan_create_fiber(unsigned flags);
extern void __tsan_destroy_fiber(void *fiber);
extern void __tsan_switch_to_fiber(void *fiber, unsigned flags);
#endif

int32_t sdr_os_sanitizer_active(void)
{
    return (SDR_HAS_ASAN || SDR_HAS_TSAN) ? 1 : 0;
}

void *sdr_os_stack_alloc(size_t usable_bytes, size_t *out_total_bytes, void **out_usable_lo)
{
    size_t ps = sdr_os_page_size();
    size_t min_usable = (SDR_HAS_ASAN || SDR_HAS_TSAN) ? 131072u : 32768u;
    if (usable_bytes < min_usable) usable_bytes = min_usable;
    usable_bytes = (usable_bytes + ps - 1u) & ~(ps - 1u);
    size_t total = ps + usable_bytes;
#if defined(_WIN32)
    void *base = VirtualAlloc(NULL, total, MEM_RESERVE, PAGE_NOACCESS);
    if (base == NULL) return NULL;
    void *usable = (void *)((char *)base + ps);
    if (VirtualAlloc(usable, usable_bytes, MEM_COMMIT, PAGE_READWRITE) == NULL) {
        VirtualFree(base, 0, MEM_RELEASE);
        return NULL;
    }
    if (out_total_bytes != NULL) *out_total_bytes = total;
    if (out_usable_lo != NULL) *out_usable_lo = usable;
    return base;
#else
    void *base = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (base == MAP_FAILED) return NULL;
    if (mprotect(base, ps, PROT_NONE) != 0) {
        munmap(base, total);
        return NULL;
    }
    if (out_total_bytes != NULL) *out_total_bytes = total;
    if (out_usable_lo != NULL) *out_usable_lo = (void *)((char *)base + ps);
    return base;
#endif
}

void sdr_os_stack_free(void *base, size_t total_bytes)
{
    if (base == NULL) return;
#if defined(_WIN32)
    (void)total_bytes;
    VirtualFree(base, 0, MEM_RELEASE);
#else
    munmap(base, total_bytes);
#endif
}

void sdr_os_stack_unpoison(void *usable_lo, size_t usable_bytes)
{
#if SDR_HAS_ASAN
    if (usable_lo != NULL && usable_bytes > 0) {
        __asan_unpoison_memory_region(usable_lo, usable_bytes);
    }
#else
    (void)usable_lo;
    (void)usable_bytes;
#endif
}

typedef struct sdr_fiber_ctx {
    uint64_t sp;                 /* offset   0: saved hardware stack pointer */
    const void *stack_bottom;    /* offset   8: usable stack low bound */
    size_t stack_size;           /* offset  16: usable stack byte length */
    void *asan_fake_stack;       /* offset  24: ASan saved fake stack */
    void *tsan_fiber;            /* offset  32: TSan fiber handle */
    void (*entry_fn)(void *);    /* offset  40: fiber entry function */
    void *entry_arg;             /* offset  48: fiber entry argument */
    struct sdr_fiber_ctx *asan_from_ctx; /* offset  56: ASan switch-source handoff (replaces TLS) */
    uint64_t arch[40];           /* offset  64..383: arch callee-saved regs + FP/SIMD (+ Win64 TIB) */
} sdr_fiber_ctx_t;

_Static_assert(sizeof(sdr_fiber_ctx_t) == 384, "sdr_fiber_ctx_t must be 384 bytes (48 x i64)");
_Static_assert(offsetof(sdr_fiber_ctx_t, sp) == 0, "sdr_fiber_ctx_t.sp must be at offset 0");
_Static_assert(offsetof(sdr_fiber_ctx_t, arch) == 64, "sdr_fiber_ctx_t.arch must be at offset 64");

extern void sdr_fiber_switch_raw(sdr_fiber_ctx_t *from, const sdr_fiber_ctx_t *to);
extern void sdr_fiber_trampoline(void);

#if SDR_HAS_ASAN
static SDR_NO_SANITIZE_STACK void sdr_asan_finish_switch(sdr_fiber_ctx_t *cur)
{
    const void *old_bottom = NULL;
    size_t old_size = 0;
    __sanitizer_finish_switch_fiber(cur->asan_fake_stack, &old_bottom, &old_size);
    sdr_fiber_ctx_t *prev = cur->asan_from_ctx;
    cur->asan_from_ctx = NULL;
    if (prev != NULL && prev->stack_bottom == NULL && old_bottom != NULL) {
        prev->stack_bottom = old_bottom;
        prev->stack_size = old_size;
    }
}
#endif

static SDR_NO_SANITIZE_STACK void sdr_fiber_entry_c(sdr_fiber_ctx_t *ctx)
{
#if SDR_HAS_ASAN
    sdr_asan_finish_switch(ctx);
#endif
    void (*fn)(void *) = ctx->entry_fn;
    void *arg = ctx->entry_arg;
    fn(arg);
    abort();
}

#if defined(__aarch64__)

/* AArch64 AAPCS64 fiber context switch: saves/restores SP, callee-saved GPRs x19..x30,
 * and callee-saved SIMD/FP registers d8..d15. Fibers inherit the OS worker's default
 * IEEE-754 FPCR rounding/control environment (per-fiber FPCR mutation is not isolated). */
__asm__(
    ".text\n\t"
    ".globl " SDR_ASM_SYM(sdr_fiber_switch_raw) "\n\t"
    ".p2align 2\n\t"
    SDR_ASM_SYM(sdr_fiber_switch_raw) ":\n\t"
    "mov x9, sp\n\t"
    "str x9,       [x0, #0]\n\t"
    "stp x19, x20, [x0, #64]\n\t"
    "stp x21, x22, [x0, #80]\n\t"
    "stp x23, x24, [x0, #96]\n\t"
    "stp x25, x26, [x0, #112]\n\t"
    "stp x27, x28, [x0, #128]\n\t"
    "stp x29, x30, [x0, #144]\n\t"
    "stp d8,  d9,  [x0, #160]\n\t"
    "stp d10, d11, [x0, #176]\n\t"
    "stp d12, d13, [x0, #192]\n\t"
    "stp d14, d15, [x0, #208]\n\t"
    "ldr x9,       [x1, #0]\n\t"
    "mov sp, x9\n\t"
    "ldp x19, x20, [x1, #64]\n\t"
    "ldp x21, x22, [x1, #80]\n\t"
    "ldp x23, x24, [x1, #96]\n\t"
    "ldp x25, x26, [x1, #112]\n\t"
    "ldp x27, x28, [x1, #128]\n\t"
    "ldp x29, x30, [x1, #144]\n\t"
    "ldp d8,  d9,  [x1, #160]\n\t"
    "ldp d10, d11, [x1, #176]\n\t"
    "ldp d12, d13, [x1, #192]\n\t"
    "ldp d14, d15, [x1, #208]\n\t"
    "ret\n\t"
    ".globl " SDR_ASM_SYM(sdr_fiber_trampoline) "\n\t"
    ".p2align 2\n\t"
    SDR_ASM_SYM(sdr_fiber_trampoline) ":\n\t"
    "mov x0, x20\n\t"
    "blr x19\n\t"
    "brk #0\n"
#if defined(__linux__)
    ".section .note.GNU-stack,\"\",@progbits\n\t"
    ".previous\n"
#endif
);

#elif defined(__x86_64__) && defined(_WIN32)

__asm__(
    ".text\n\t"
    ".globl sdr_fiber_switch_raw\n\t"
    ".def sdr_fiber_switch_raw; .scl 2; .type 32; .endef\n\t"
    ".p2align 4\n\t"
    "sdr_fiber_switch_raw:\n\t"
    "movq %rsp, 0(%rcx)\n\t"
    "movq %rbx, 64(%rcx)\n\t"
    "movq %rbp, 72(%rcx)\n\t"
    "movq %rdi, 80(%rcx)\n\t"
    "movq %rsi, 88(%rcx)\n\t"
    "movq %r12, 96(%rcx)\n\t"
    "movq %r13, 104(%rcx)\n\t"
    "movq %r14, 112(%rcx)\n\t"
    "movq %r15, 120(%rcx)\n\t"
    "stmxcsr    128(%rcx)\n\t"
    "fnstcw     132(%rcx)\n\t"
    "movq %gs:0x08, %rax\n\t"
    "movq %rax, 136(%rcx)\n\t"
    "movq %gs:0x10, %rax\n\t"
    "movq %rax, 144(%rcx)\n\t"
    "movq %gs:0x1478, %rax\n\t"
    "movq %rax, 152(%rcx)\n\t"
    "movups %xmm6,  160(%rcx)\n\t"
    "movups %xmm7,  176(%rcx)\n\t"
    "movups %xmm8,  192(%rcx)\n\t"
    "movups %xmm9,  208(%rcx)\n\t"
    "movups %xmm10, 224(%rcx)\n\t"
    "movups %xmm11, 240(%rcx)\n\t"
    "movups %xmm12, 256(%rcx)\n\t"
    "movups %xmm13, 272(%rcx)\n\t"
    "movups %xmm14, 288(%rcx)\n\t"
    "movups %xmm15, 304(%rcx)\n\t"
    "movq 136(%rdx), %rax\n\t"
    "movq %rax, %gs:0x08\n\t"
    "movq 144(%rdx), %rax\n\t"
    "movq %rax, %gs:0x10\n\t"
    "movq 152(%rdx), %rax\n\t"
    "movq %rax, %gs:0x1478\n\t"
    "movups 160(%rdx), %xmm6\n\t"
    "movups 176(%rdx), %xmm7\n\t"
    "movups 192(%rdx), %xmm8\n\t"
    "movups 208(%rdx), %xmm9\n\t"
    "movups 224(%rdx), %xmm10\n\t"
    "movups 240(%rdx), %xmm11\n\t"
    "movups 256(%rdx), %xmm12\n\t"
    "movups 272(%rdx), %xmm13\n\t"
    "movups 288(%rdx), %xmm14\n\t"
    "movups 304(%rdx), %xmm15\n\t"
    "ldmxcsr    128(%rdx)\n\t"
    "fldcw      132(%rdx)\n\t"
    "movq 64(%rdx),  %rbx\n\t"
    "movq 72(%rdx),  %rbp\n\t"
    "movq 80(%rdx),  %rdi\n\t"
    "movq 88(%rdx),  %rsi\n\t"
    "movq 96(%rdx),  %r12\n\t"
    "movq 104(%rdx), %r13\n\t"
    "movq 112(%rdx), %r14\n\t"
    "movq 120(%rdx), %r15\n\t"
    "movq 0(%rdx),   %rsp\n\t"
    "ret\n\t"
    ".globl sdr_fiber_trampoline\n\t"
    ".def sdr_fiber_trampoline; .scl 2; .type 32; .endef\n\t"
    ".p2align 4\n\t"
    "sdr_fiber_trampoline:\n\t"
    "movq %r12, %rcx\n\t"
    "andq $-16, %rsp\n\t"
    "subq $32, %rsp\n\t"
    "call *%r13\n\t"
    "ud2\n"
);

#elif defined(__x86_64__)

__asm__(
    ".text\n\t"
    ".globl " SDR_ASM_SYM(sdr_fiber_switch_raw) "\n\t"
    ".p2align 4\n\t"
    SDR_ASM_SYM(sdr_fiber_switch_raw) ":\n\t"
    "movq %rsp, 0(%rdi)\n\t"
    "movq %rbx, 64(%rdi)\n\t"
    "movq %rbp, 72(%rdi)\n\t"
    "movq %r12, 80(%rdi)\n\t"
    "movq %r13, 88(%rdi)\n\t"
    "movq %r14, 96(%rdi)\n\t"
    "movq %r15, 104(%rdi)\n\t"
    "stmxcsr    112(%rdi)\n\t"
    "fnstcw     116(%rdi)\n\t"
    "movq 0(%rsi),   %rsp\n\t"
    "movq 64(%rsi),  %rbx\n\t"
    "movq 72(%rsi),  %rbp\n\t"
    "movq 80(%rsi),  %r12\n\t"
    "movq 88(%rsi),  %r13\n\t"
    "movq 96(%rsi),  %r14\n\t"
    "movq 104(%rsi), %r15\n\t"
    "ldmxcsr    112(%rsi)\n\t"
    "fldcw      116(%rsi)\n\t"
    "ret\n\t"
    ".globl " SDR_ASM_SYM(sdr_fiber_trampoline) "\n\t"
    ".p2align 4\n\t"
    SDR_ASM_SYM(sdr_fiber_trampoline) ":\n\t"
    "movq %r12, %rdi\n\t"
    "andq $-16, %rsp\n\t"
    "call *%r13\n\t"
    "ud2\n"
#if defined(__linux__)
    ".section .note.GNU-stack,\"\",@progbits\n\t"
    ".previous\n"
#endif
);

#else
#error "Unsupported architecture for Sidra fiber context switch"
#endif

void sdr_fiber_ctx_init_sched(void *ctx_raw)
{
    sdr_fiber_ctx_t *ctx = (sdr_fiber_ctx_t *)ctx_raw;
    memset(ctx, 0, sizeof(*ctx));
#if SDR_HAS_TSAN
    ctx->tsan_fiber = __tsan_get_current_fiber();
#endif
}

void sdr_fiber_ctx_init(
    void *ctx_raw,
    void *mapping_base,
    void *stack_bottom,
    size_t stack_size,
    void (*entry)(void *),
    void *arg)
{
    sdr_fiber_ctx_t *ctx = (sdr_fiber_ctx_t *)ctx_raw;
    memset(ctx, 0, sizeof(*ctx));
    ctx->stack_bottom = stack_bottom;
    ctx->stack_size = stack_size;
    ctx->entry_fn = entry;
    ctx->entry_arg = arg;
#if SDR_HAS_TSAN
    ctx->tsan_fiber = __tsan_create_fiber(0);
#endif
    uintptr_t top = ((uintptr_t)stack_bottom + stack_size) & ~(uintptr_t)15u;
#if defined(__aarch64__)
    (void)mapping_base;
    ctx->sp = (uint64_t)top;
    ctx->arch[0] = (uint64_t)(uintptr_t)sdr_fiber_entry_c;   /* x19 */
    ctx->arch[1] = (uint64_t)(uintptr_t)ctx;                 /* x20 */
    ctx->arch[10] = 0;                                       /* x29 (fp) */
    ctx->arch[11] = (uint64_t)(uintptr_t)sdr_fiber_trampoline; /* x30 (lr) */
#elif defined(__x86_64__) && defined(_WIN32)
    uint64_t *sp_slot = (uint64_t *)(top - 16u);
    sp_slot[0] = (uint64_t)(uintptr_t)sdr_fiber_trampoline;
    sp_slot[1] = 0; /* unwind terminator */
    ctx->sp = (uint64_t)(uintptr_t)sp_slot;
    ctx->arch[1] = 0;                                        /* rbp */
    ctx->arch[4] = (uint64_t)(uintptr_t)ctx;                 /* r12 */
    ctx->arch[5] = (uint64_t)(uintptr_t)sdr_fiber_entry_c;   /* r13 */
    ctx->arch[8] = ((uint64_t)0x037Fu << 32) | 0x1F80u;      /* fcw | mxcsr */
    ctx->arch[9] = (uint64_t)top;                            /* TIB StackBase */
    ctx->arch[10] = (uint64_t)(uintptr_t)stack_bottom;       /* TIB StackLimit */
    ctx->arch[11] = (uint64_t)(uintptr_t)mapping_base;       /* TIB DeallocationStack */
#elif defined(__x86_64__)
    (void)mapping_base;
    uint64_t *sp_slot = (uint64_t *)(top - 16u);
    sp_slot[0] = (uint64_t)(uintptr_t)sdr_fiber_trampoline;
    sp_slot[1] = 0; /* unwind terminator */
    ctx->sp = (uint64_t)(uintptr_t)sp_slot;
    ctx->arch[1] = 0;                                        /* rbp */
    ctx->arch[2] = (uint64_t)(uintptr_t)ctx;                 /* r12 */
    ctx->arch[3] = (uint64_t)(uintptr_t)sdr_fiber_entry_c;   /* r13 */
    ctx->arch[6] = ((uint64_t)0x037Fu << 32) | 0x1F80u;      /* fcw | mxcsr */
#endif
}

void sdr_fiber_ctx_destroy(void *ctx_raw)
{
    sdr_fiber_ctx_t *ctx = (sdr_fiber_ctx_t *)ctx_raw;
#if SDR_HAS_TSAN
    if (ctx != NULL && ctx->tsan_fiber != NULL) {
        __tsan_destroy_fiber(ctx->tsan_fiber);
        ctx->tsan_fiber = NULL;
    }
#else
    (void)ctx;
#endif
}

void sdr_fiber_ctx_copy_meta(void *dst_raw, const void *src_raw)
{
    sdr_fiber_ctx_t *dst = (sdr_fiber_ctx_t *)dst_raw;
    const sdr_fiber_ctx_t *src = (const sdr_fiber_ctx_t *)src_raw;
    dst->stack_bottom = src->stack_bottom;
    dst->stack_size = src->stack_size;
    dst->tsan_fiber = src->tsan_fiber;
}

SDR_NO_SANITIZE_STACK void sdr_fiber_switch(void *from_raw, void *to_raw, int32_t from_exiting)
{
    sdr_fiber_ctx_t *from = (sdr_fiber_ctx_t *)from_raw;
    sdr_fiber_ctx_t *to = (sdr_fiber_ctx_t *)to_raw;
#if SDR_HAS_ASAN
    /* Pass the switch-source context directly on `to` so migration across OS workers
     * never touches TLS or caches a stale worker TLS address across `sdr_fiber_switch_raw`. */
    to->asan_from_ctx = (from_exiting != 0) ? NULL : from;
    __sanitizer_start_switch_fiber(
        (from_exiting != 0) ? NULL : &from->asan_fake_stack,
        to->stack_bottom,
        to->stack_size);
#else
    (void)from_exiting;
#endif
#if SDR_HAS_TSAN
    if (to->tsan_fiber != NULL) {
        __tsan_switch_to_fiber(to->tsan_fiber, 0);
    }
#endif
    sdr_fiber_switch_raw(from, to);
#if SDR_HAS_ASAN
    __asm__ volatile("" : "+r"(from) : : "memory");
    sdr_asan_finish_switch(from);
#endif
}

uintptr_t sdr_fiber_ctx_sp(const void *ctx_raw)
{
    const sdr_fiber_ctx_t *ctx = (const sdr_fiber_ctx_t *)ctx_raw;
    return (uintptr_t)ctx->sp;
}

/* ---- Non-Inlinable TLS Accessors Across Fiber Migration Points ----
 * Kept in this separate C translation unit (compiled without LTO) with `noinline`
 * so LLVM optimizing `runtime.ll` cannot hoist `TPIDR_EL0` / `%fs:0` / `%gs:0` or
 * cached worker/thread TLS addresses across `sdr_fiber_switch` suspension loops. */
static _Thread_local void *_sdr_tls_ginit_active = NULL;
static _Thread_local void *_sdr_tls_fiber_worker = NULL;
static _Thread_local void *_sdr_tls_current_fiber = NULL;
static _Thread_local uint8_t _sdr_tls_is_pool_worker = 0;
static _Thread_local int32_t _sdr_tls_self_help_depth = 0;
static _Thread_local void *_sdr_tls_worker_wait = NULL;
static _Thread_local void *_sdr_tls_eff_seg_top = NULL;
static _Thread_local uint64_t _sdr_tls_sched_word = 0;
static _Thread_local int32_t _sdr_tls_ffi_pin_depth = 0;

__attribute__((noinline)) void *sdr_os_tls_get_fiber_worker(void)
{
    void *v = _sdr_tls_fiber_worker;
    __asm__ volatile("" : "+r"(v) : : "memory");
    return v;
}

__attribute__((noinline)) void sdr_os_tls_set_fiber_worker(void *w)
{
    _sdr_tls_fiber_worker = w;
    __asm__ volatile("" : : "r"(w) : "memory");
}

__attribute__((noinline)) void *sdr_os_tls_get_current_fiber(void)
{
    void *v = _sdr_tls_current_fiber;
    __asm__ volatile("" : "+r"(v) : : "memory");
    return v;
}

__attribute__((noinline)) void sdr_os_tls_set_current_fiber(void *f)
{
    _sdr_tls_current_fiber = f;
    __asm__ volatile("" : : "r"(f) : "memory");
}

__attribute__((noinline)) void *sdr_os_tls_pool_worker_ptr(void)
{
    void *p = (void *)&_sdr_tls_is_pool_worker;
    __asm__ volatile("" : "+r"(p) : : "memory");
    return p;
}

__attribute__((noinline)) void *sdr_os_tls_self_help_depth_ptr(void)
{
    void *p = (void *)&_sdr_tls_self_help_depth;
    __asm__ volatile("" : "+r"(p) : : "memory");
    return p;
}

__attribute__((noinline)) void *sdr_os_tls_worker_wait_ptr(void)
{
    void *p = (void *)&_sdr_tls_worker_wait;
    __asm__ volatile("" : "+r"(p) : : "memory");
    return p;
}

__attribute__((noinline)) void *sdr_os_tls_swap_ginit_active(void *next)
{
    void *prev = _sdr_tls_ginit_active;
    _sdr_tls_ginit_active = next;
    __asm__ volatile("" : "+r"(prev) : "r"(next) : "memory");
    return prev;
}

__attribute__((noinline)) void *sdr_os_tls_get_eff_seg_top(void)
{
    void *v = _sdr_tls_eff_seg_top;
    __asm__ volatile("" : "+r"(v) : : "memory");
    return v;
}

__attribute__((noinline)) void sdr_os_tls_set_eff_seg_top(void *seg)
{
    _sdr_tls_eff_seg_top = seg;
    __asm__ volatile("" : : "r"(seg) : "memory");
}

__attribute__((noinline)) void *sdr_os_tls_sched_word_ptr(void)
{
    void *p = (void *)&_sdr_tls_sched_word;
    __asm__ volatile("" : "+r"(p) : : "memory");
    return p;
}

__attribute__((noinline)) int32_t sdr_os_tls_swap_ffi_pin_depth(int32_t next)
{
    int32_t prev = _sdr_tls_ffi_pin_depth;
    _sdr_tls_ffi_pin_depth = next;
    __asm__ volatile("" : "+r"(prev) : "r"(next) : "memory");
    return prev;
}

extern void rc_mt_active_inc(void);
extern void *rc_foreign_ptr_new(void *raw, void *finalizer, int64_t ext_bytes);
extern void *rc_foreign_ptr_alloc(int64_t bytes);
extern void *rc_foreign_ptr_get(void *fp);

static int32_t _sdr_ffi_cb_mt_latched = 0;

/* Legacy C ABI compatibility forwarders for external packages (e.g. sqlite/tensor/kernel)
 * that still declare `extern "gc_foreign_ptr_*"`. Compiled with `rcExternIsForeignBoxLink`
 * so the ForeignPtr box pointer is passed directly without double unboxing. */
void *gc_foreign_ptr_new(void *raw, void *finalizer, int64_t ext_bytes)
{
    return rc_foreign_ptr_new(raw, finalizer, ext_bytes);
}

void *gc_foreign_ptr_alloc(int64_t bytes)
{
    return rc_foreign_ptr_alloc(bytes);
}

void *gc_foreign_ptr_get(void *fp)
{
    return rc_foreign_ptr_get(fp);
}

__attribute__((noinline)) int32_t sdr_ffi_cb_enter(void)
{
    /* 3-state synchronized latch (`0 = uninit`, `1 = initializing`, `2 = done`):
     * guarantees `rc_mt_active_inc()` has completed BEFORE any concurrent caller
     * returns and executes RC operations. */
    if (__atomic_load_n(&_sdr_ffi_cb_mt_latched, __ATOMIC_ACQUIRE) != 2) {
        int32_t expected = 0;
        if (__atomic_compare_exchange_n(&_sdr_ffi_cb_mt_latched, &expected, 1, 0,
                                        __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
            rc_mt_active_inc();
            __atomic_store_n(&_sdr_ffi_cb_mt_latched, 2, __ATOMIC_RELEASE);
        } else {
            while (__atomic_load_n(&_sdr_ffi_cb_mt_latched, __ATOMIC_ACQUIRE) != 2) {
                sdr_os_thread_yield();
            }
        }
    }
    if (_sdr_tls_current_fiber != NULL) {
        _sdr_tls_ffi_pin_depth++;
        __asm__ volatile("" : : : "memory");
        return 1;
    }
    return 0;
}

__attribute__((noinline)) void sdr_ffi_cb_leave(int32_t pinned)
{
    if (pinned != 0) {
        _sdr_tls_ffi_pin_depth--;
        __asm__ volatile("" : : : "memory");
    }
}

__attribute__((noinline)) uint64_t sdr_sched_enter_blocking(void)
{
    if (!_sdr_tls_is_pool_worker) {
        return 0ULL;
    }
    uint64_t prev = __atomic_load_n(&_sdr_tls_sched_word, __ATOMIC_RELAXED);
    uint64_t next_ep = (prev >> 2) + 1ULL;
    if (next_ep == 0ULL) next_ep = 1ULL;
    __atomic_store_n(&_sdr_tls_sched_word, (next_ep << 2) | 1ULL, __ATOMIC_RELEASE);
    return next_ep;
}

__attribute__((noinline)) void sdr_sched_leave_blocking(uint64_t ep)
{
    if (ep != 0ULL) {
        __atomic_store_n(&_sdr_tls_sched_word, ep << 2, __ATOMIC_RELEASE);
    }
}

/* ---- Hardware-accelerated SHA-256 multi-block compression (`std.sha256`) ---- */

static const uint32_t sdr_sha256_k[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

#if !((defined(__aarch64__) || defined(_M_ARM64)) && defined(__ARM_FEATURE_SHA2))
static inline uint32_t sdr_sha256_rotr32(uint32_t x, unsigned int n)
{
    return (x >> n) | (x << (32u - n));
}

static inline uint32_t sdr_sha256_load_be32(const uint8_t *p)
{
    return ((uint32_t)p[0] << 24)
         | ((uint32_t)p[1] << 16)
         | ((uint32_t)p[2] << 8)
         | (uint32_t)p[3];
}

static void sdr_sha256_compress_scalar(uint32_t state[8], const uint8_t *data, int64_t num_blocks)
{
    uint32_t w[64];
    for (int64_t blk = 0; blk < num_blocks; ++blk) {
        const uint8_t *p = data + (size_t)blk * 64u;
        for (int i = 0; i < 16; ++i) {
            w[i] = sdr_sha256_load_be32(p + (size_t)i * 4u);
        }
        for (int i = 16; i < 64; ++i) {
            uint32_t w15 = w[i - 15];
            uint32_t w2 = w[i - 2];
            uint32_t s0 = sdr_sha256_rotr32(w15, 7) ^ sdr_sha256_rotr32(w15, 18) ^ (w15 >> 3);
            uint32_t s1 = sdr_sha256_rotr32(w2, 17) ^ sdr_sha256_rotr32(w2, 19) ^ (w2 >> 10);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
        uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
        for (int r = 0; r < 64; ++r) {
            uint32_t s1 = sdr_sha256_rotr32(e, 6) ^ sdr_sha256_rotr32(e, 11) ^ sdr_sha256_rotr32(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = h + s1 + ch + sdr_sha256_k[r] + w[r];
            uint32_t s0 = sdr_sha256_rotr32(a, 2) ^ sdr_sha256_rotr32(a, 13) ^ sdr_sha256_rotr32(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = s0 + maj;
            h = g; g = f; f = e; e = d + t1;
            d = c; c = b; b = a; a = t1 + t2;
        }
        state[0] += a; state[1] += b; state[2] += c; state[3] += d;
        state[4] += e; state[5] += f; state[6] += g; state[7] += h;
    }
}
#endif

#if (defined(__aarch64__) || defined(_M_ARM64)) && (defined(__ARM_FEATURE_SHA2) || (defined(__linux__) && defined(__clang__)))
#include <arm_neon.h>
#if defined(__linux__) && !defined(__ARM_FEATURE_SHA2)
#include <sys/auxv.h>
#ifndef HWCAP_SHA2
#define HWCAP_SHA2 (1UL << 6)
#endif
#endif

#if !defined(__ARM_FEATURE_SHA2)
__attribute__((target("sha2,neon")))
#endif
static void sdr_sha256_compress_arm64(uint32_t state[8], const uint8_t *data, int64_t num_blocks)
{
    uint32x4_t abcd = vld1q_u32(state);
    uint32x4_t efgh = vld1q_u32(state + 4);

    for (int64_t blk = 0; blk < num_blocks; ++blk) {
        const uint8_t *p = data + (size_t)blk * 64u;
        uint32x4_t abcd_save = abcd;
        uint32x4_t efgh_save = efgh;

        uint32x4_t m0 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(p)));
        uint32x4_t m1 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(p + 16)));
        uint32x4_t m2 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(p + 32)));
        uint32x4_t m3 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(p + 48)));

        uint32x4_t tmp, abcd_prev;

#define SDR_SHA256_ARM_R4(M, KOFF)                                      \
        do {                                                            \
            tmp = vaddq_u32((M), vld1q_u32(sdr_sha256_k + (KOFF)));     \
            abcd_prev = abcd;                                           \
            abcd = vsha256hq_u32(abcd, efgh, tmp);                      \
            efgh = vsha256h2q_u32(efgh, abcd_prev, tmp);                \
        } while (0)

#define SDR_SHA256_ARM_R4_SCHED(MA, MB, MC, MD, KOFF)                   \
        do {                                                            \
            SDR_SHA256_ARM_R4((MA), (KOFF));                            \
            (MA) = vsha256su0q_u32((MA), (MB));                         \
            (MA) = vsha256su1q_u32((MA), (MC), (MD));                   \
        } while (0)

        SDR_SHA256_ARM_R4_SCHED(m0, m1, m2, m3,  0);
        SDR_SHA256_ARM_R4_SCHED(m1, m2, m3, m0,  4);
        SDR_SHA256_ARM_R4_SCHED(m2, m3, m0, m1,  8);
        SDR_SHA256_ARM_R4_SCHED(m3, m0, m1, m2, 12);

        SDR_SHA256_ARM_R4_SCHED(m0, m1, m2, m3, 16);
        SDR_SHA256_ARM_R4_SCHED(m1, m2, m3, m0, 20);
        SDR_SHA256_ARM_R4_SCHED(m2, m3, m0, m1, 24);
        SDR_SHA256_ARM_R4_SCHED(m3, m0, m1, m2, 28);

        SDR_SHA256_ARM_R4_SCHED(m0, m1, m2, m3, 32);
        SDR_SHA256_ARM_R4_SCHED(m1, m2, m3, m0, 36);
        SDR_SHA256_ARM_R4_SCHED(m2, m3, m0, m1, 40);
        SDR_SHA256_ARM_R4_SCHED(m3, m0, m1, m2, 44);

        SDR_SHA256_ARM_R4(m0, 48);
        SDR_SHA256_ARM_R4(m1, 52);
        SDR_SHA256_ARM_R4(m2, 56);
        SDR_SHA256_ARM_R4(m3, 60);

#undef SDR_SHA256_ARM_R4_SCHED
#undef SDR_SHA256_ARM_R4

        abcd = vaddq_u32(abcd, abcd_save);
        efgh = vaddq_u32(efgh, efgh_save);
    }

    vst1q_u32(state, abcd);
    vst1q_u32(state + 4, efgh);
}
#endif

#if (defined(__x86_64__) || defined(_M_X64)) && (defined(__clang__) || defined(__GNUC__))
#include <immintrin.h>
#if defined(_WIN32)
#include <intrin.h>
#else
#include <cpuid.h>
#endif

static int sdr_x86_has_shani(void)
{
    static int cached = -1;
    int v = __atomic_load_n(&cached, __ATOMIC_RELAXED);
    if (v >= 0) return v;
    unsigned int eax = 0, ebx = 0, ecx = 0, edx = 0;
    int ok = 0;
#if defined(_WIN32)
    int info1[4] = {0, 0, 0, 0};
    int info7[4] = {0, 0, 0, 0};
    __cpuid(info1, 0);
    if (info1[0] >= 7) {
        __cpuid(info1, 1);
        __cpuidex(info7, 7, 0);
        eax = (unsigned int)info1[0];
        ecx = (unsigned int)info1[2];
        ebx = (unsigned int)info7[1];
        edx = (unsigned int)info7[3];
        (void)eax; (void)edx;
        ok = ((ecx & (1u << 19)) != 0u) && ((ebx & (1u << 29)) != 0u);
    }
#else
    if (__get_cpuid_max(0, NULL) >= 7u) {
        unsigned int a1 = 0, b1 = 0, c1 = 0, d1 = 0;
        __cpuid(1, a1, b1, c1, d1);
        __cpuid_count(7, 0, eax, ebx, ecx, edx);
        (void)a1; (void)b1; (void)d1; (void)eax; (void)ecx; (void)edx;
        ok = ((c1 & (1u << 19)) != 0u) && ((ebx & (1u << 29)) != 0u);
    }
#endif
    __atomic_store_n(&cached, ok, __ATOMIC_RELAXED);
    return ok;
}

__attribute__((target("sha,sse4.1")))
static void sdr_sha256_compress_x86(uint32_t state[8], const uint8_t *data, int64_t num_blocks)
{
    const __m128i shuf_mask = _mm_set_epi64x(0x0c0d0e0f08090a0bLL, 0x0405060700010203LL);
    __m128i tmp = _mm_shuffle_epi32(_mm_loadu_si128((const __m128i *)state), 0xB1);
    __m128i state1 = _mm_shuffle_epi32(_mm_loadu_si128((const __m128i *)(state + 4)), 0x1B);
    __m128i state0 = _mm_alignr_epi8(tmp, state1, 8);
    state1 = _mm_blend_epi16(state1, tmp, 0xF0);

    for (int64_t blk = 0; blk < num_blocks; ++blk) {
        const uint8_t *p = data + (size_t)blk * 64u;
        __m128i abef_save = state0;
        __m128i cdgh_save = state1;

        __m128i m0 = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i *)(p +  0)), shuf_mask);
        __m128i m1 = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i *)(p + 16)), shuf_mask);
        __m128i m2 = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i *)(p + 32)), shuf_mask);
        __m128i m3 = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i *)(p + 48)), shuf_mask);
        __m128i msg;

#define SDR_SHA256_X86_R4(M, KOFF)                                      \
        do {                                                            \
            msg = _mm_add_epi32((M), _mm_loadu_si128((const __m128i *)(sdr_sha256_k + (KOFF)))); \
            state1 = _mm_sha256rnds2_epu32(state1, state0, msg);        \
            msg = _mm_shuffle_epi32(msg, 0x0E);                         \
            state0 = _mm_sha256rnds2_epu32(state0, state1, msg);        \
        } while (0)

#define SDR_SHA256_X86_SCHED(MA, MB, MC, MD)                            \
        do {                                                            \
            (MA) = _mm_sha256msg1_epu32((MA), (MB));                    \
            tmp = _mm_alignr_epi8((MD), (MC), 4);                       \
            (MA) = _mm_add_epi32((MA), tmp);                            \
            (MA) = _mm_sha256msg2_epu32((MA), (MD));                    \
        } while (0)

        SDR_SHA256_X86_R4(m0,  0); SDR_SHA256_X86_SCHED(m0, m1, m2, m3);
        SDR_SHA256_X86_R4(m1,  4); SDR_SHA256_X86_SCHED(m1, m2, m3, m0);
        SDR_SHA256_X86_R4(m2,  8); SDR_SHA256_X86_SCHED(m2, m3, m0, m1);
        SDR_SHA256_X86_R4(m3, 12); SDR_SHA256_X86_SCHED(m3, m0, m1, m2);

        SDR_SHA256_X86_R4(m0, 16); SDR_SHA256_X86_SCHED(m0, m1, m2, m3);
        SDR_SHA256_X86_R4(m1, 20); SDR_SHA256_X86_SCHED(m1, m2, m3, m0);
        SDR_SHA256_X86_R4(m2, 24); SDR_SHA256_X86_SCHED(m2, m3, m0, m1);
        SDR_SHA256_X86_R4(m3, 28); SDR_SHA256_X86_SCHED(m3, m0, m1, m2);

        SDR_SHA256_X86_R4(m0, 32); SDR_SHA256_X86_SCHED(m0, m1, m2, m3);
        SDR_SHA256_X86_R4(m1, 36); SDR_SHA256_X86_SCHED(m1, m2, m3, m0);
        SDR_SHA256_X86_R4(m2, 40); SDR_SHA256_X86_SCHED(m2, m3, m0, m1);
        SDR_SHA256_X86_R4(m3, 44); SDR_SHA256_X86_SCHED(m3, m0, m1, m2);

        SDR_SHA256_X86_R4(m0, 48);
        SDR_SHA256_X86_R4(m1, 52);
        SDR_SHA256_X86_R4(m2, 56);
        SDR_SHA256_X86_R4(m3, 60);

#undef SDR_SHA256_X86_SCHED
#undef SDR_SHA256_X86_R4

        state0 = _mm_add_epi32(state0, abef_save);
        state1 = _mm_add_epi32(state1, cdgh_save);
    }

    tmp = _mm_shuffle_epi32(state0, 0x1B);
    state1 = _mm_shuffle_epi32(state1, 0xB1);
    state0 = _mm_blend_epi16(tmp, state1, 0xF0);
    state1 = _mm_alignr_epi8(state1, tmp, 8);
    _mm_storeu_si128((__m128i *)state, state0);
    _mm_storeu_si128((__m128i *)(state + 4), state1);
}
#endif

void sdr_sha256_compress_blocks(int32_t *state_i32, const uint8_t *data, int64_t num_blocks)
{
    if (state_i32 == NULL || data == NULL || num_blocks <= 0) return;
    uint32_t *state = (uint32_t *)state_i32;
#if (defined(__aarch64__) || defined(_M_ARM64)) && defined(__ARM_FEATURE_SHA2)
    sdr_sha256_compress_arm64(state, data, num_blocks);
#elif defined(__linux__) && defined(__aarch64__) && defined(__clang__)
    static int has_sha2 = -1;
    int v = __atomic_load_n(&has_sha2, __ATOMIC_RELAXED);
    if (v < 0) {
        v = (getauxval(AT_HWCAP) & HWCAP_SHA2) != 0UL ? 1 : 0;
        __atomic_store_n(&has_sha2, v, __ATOMIC_RELAXED);
    }
    if (v) sdr_sha256_compress_arm64(state, data, num_blocks);
    else sdr_sha256_compress_scalar(state, data, num_blocks);
#elif (defined(__x86_64__) || defined(_M_X64)) && (defined(__clang__) || defined(__GNUC__))
    if (sdr_x86_has_shani()) sdr_sha256_compress_x86(state, data, num_blocks);
    else sdr_sha256_compress_scalar(state, data, num_blocks);
#else
    sdr_sha256_compress_scalar(state, data, num_blocks);
#endif
}

void sdr_sha256_oneshot(const uint8_t *data, int64_t len, uint8_t *out32)
{
    if (out32 == NULL) return;
    if (len < 0) len = 0;
    uint32_t state[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    int64_t full = len / 64;
    if (full > 0 && data != NULL) {
        sdr_sha256_compress_blocks((int32_t *)state, data, full);
    }
    int64_t rem = len - full * 64;
    uint8_t pad[128];
    memset(pad, 0, sizeof(pad));
    if (rem > 0 && data != NULL) {
        memcpy(pad, data + full * 64, (size_t)rem);
    }
    pad[rem] = 0x80u;
    int64_t pad_blocks = (rem >= 56) ? 2 : 1;
    uint64_t bit_len = (uint64_t)len * 8u;
    uint8_t *len_dst = pad + pad_blocks * 64 - 8;
    for (int i = 0; i < 8; i++) {
        len_dst[i] = (uint8_t)((bit_len >> (56 - i * 8)) & 0xffu);
    }
    sdr_sha256_compress_blocks((int32_t *)state, pad, pad_blocks);
    for (int i = 0; i < 8; i++) {
        uint32_t w = state[i];
        out32[i * 4 + 0] = (uint8_t)(w >> 24);
        out32[i * 4 + 1] = (uint8_t)(w >> 16);
        out32[i * 4 + 2] = (uint8_t)(w >> 8);
        out32[i * 4 + 3] = (uint8_t)(w & 0xffu);
    }
}

/* ============================================================================
 * Hardware-Accelerated Castagnoli CRC-32C (RFC 3720, poly 0x82F63B78)
 * 3-way parallel striping (3 x 1024 B) + GF(2) zero-shift combine across:
 *   - ARMv8 CRC32 (`__crc32cd`/`__crc32cw`/`__crc32cb`, Apple Silicon & Linux HWCAP_CRC32)
 *   - x86-64 SSE4.2 (`_mm_crc32_u64`/`_mm_crc32_u32`/`_mm_crc32_u8`, CPUID ECX bit 20)
 *   - Portable software Castagnoli table fallback
 * ============================================================================ */

#if ((defined(__aarch64__) || defined(_M_ARM64)) && (defined(__ARM_FEATURE_CRC32) || (defined(__linux__) && defined(__clang__)))) \
    || ((defined(__x86_64__) || defined(_M_X64)) && (defined(__clang__) || defined(__GNUC__)))
static const uint32_t sdr_crc32c_shift1024[32] = {
    0xfe314258u, 0xf98ef241u, 0xf6f19273u, 0xe80f5217u,
    0xd5f2d2dfu, 0xae09d34fu, 0x59ffd06fu, 0xb3ffa0deu,
    0x6213374du, 0xc4266e9au, 0x8da0abc5u, 0x1ead217bu,
    0x3d5a42f6u, 0x7ab485ecu, 0xf5690bd8u, 0xef3e6141u,
    0xdb90b473u, 0xb2cd1e17u, 0x60764adfu, 0xc0ec95beu,
    0x84355d8du, 0x0d86cdebu, 0x1b0d9bd6u, 0x361b37acu,
    0x6c366f58u, 0xd86cdeb0u, 0xb535cb91u, 0x6f87e1d3u,
    0xdf0fc3a6u, 0xbbf3f1bdu, 0x720b958bu, 0xe4172b16u,
};

static inline uint32_t sdr_crc32c_gf2_shift1024(uint32_t vec)
{
    uint32_t sum = 0u;
    for (int i = 0; i < 32; ++i) {
        if (vec & (1u << i)) sum ^= sdr_crc32c_shift1024[i];
    }
    return sum;
}
#endif

#if !((defined(__aarch64__) || defined(_M_ARM64)) && defined(__ARM_FEATURE_CRC32))
static const uint32_t sdr_crc32c_table[256] = {
    0x00000000u, 0xf26b8303u, 0xe13b70f7u, 0x1350f3f4u, 0xc79a971fu, 0x35f1141cu, 0x26a1e7e8u, 0xd4ca64ebu,
    0x8ad958cfu, 0x78b2dbccu, 0x6be22838u, 0x9989ab3bu, 0x4d43cfd0u, 0xbf284cd3u, 0xac78bf27u, 0x5e133c24u,
    0x105ec76fu, 0xe235446cu, 0xf165b798u, 0x030e349bu, 0xd7c45070u, 0x25afd373u, 0x36ff2087u, 0xc494a384u,
    0x9a879fa0u, 0x68ec1ca3u, 0x7bbcef57u, 0x89d76c54u, 0x5d1d08bfu, 0xaf768bbcu, 0xbc267848u, 0x4e4dfb4bu,
    0x20bd8edeu, 0xd2d60dddu, 0xc186fe29u, 0x33ed7d2au, 0xe72719c1u, 0x154c9ac2u, 0x061c6936u, 0xf477ea35u,
    0xaa64d611u, 0x580f5512u, 0x4b5fa6e6u, 0xb93425e5u, 0x6dfe410eu, 0x9f95c20du, 0x8cc531f9u, 0x7eaeb2fau,
    0x30e349b1u, 0xc288cab2u, 0xd1d83946u, 0x23b3ba45u, 0xf779deaeu, 0x05125dadu, 0x1642ae59u, 0xe4292d5au,
    0xba3a117eu, 0x4851927du, 0x5b016189u, 0xa96ae28au, 0x7da08661u, 0x8fcb0562u, 0x9c9bf696u, 0x6ef07595u,
    0x417b1dbcu, 0xb3109ebfu, 0xa0406d4bu, 0x522bee48u, 0x86e18aa3u, 0x748a09a0u, 0x67dafa54u, 0x95b17957u,
    0xcba24573u, 0x39c9c670u, 0x2a993584u, 0xd8f2b687u, 0x0c38d26cu, 0xfe53516fu, 0xed03a29bu, 0x1f682198u,
    0x5125dad3u, 0xa34e59d0u, 0xb01eaa24u, 0x42752927u, 0x96bf4dccu, 0x64d4cecfu, 0x77843d3bu, 0x85efbe38u,
    0xdbfc821cu, 0x2997011fu, 0x3ac7f2ebu, 0xc8ac71e8u, 0x1c661503u, 0xee0d9600u, 0xfd5d65f4u, 0x0f36e6f7u,
    0x61c69362u, 0x93ad1061u, 0x80fde395u, 0x72966096u, 0xa65c047du, 0x5437877eu, 0x4767748au, 0xb50cf789u,
    0xeb1fcbadu, 0x197448aeu, 0x0a24bb5au, 0xf84f3859u, 0x2c855cb2u, 0xdeeedfb1u, 0xcdbe2c45u, 0x3fd5af46u,
    0x7198540du, 0x83f3d70eu, 0x90a324fau, 0x62c8a7f9u, 0xb602c312u, 0x44694011u, 0x5739b3e5u, 0xa55230e6u,
    0xfb410cc2u, 0x092a8fc1u, 0x1a7a7c35u, 0xe811ff36u, 0x3cdb9bddu, 0xceb018deu, 0xdde0eb2au, 0x2f8b6829u,
    0x82f63b78u, 0x709db87bu, 0x63cd4b8fu, 0x91a6c88cu, 0x456cac67u, 0xb7072f64u, 0xa457dc90u, 0x563c5f93u,
    0x082f63b7u, 0xfa44e0b4u, 0xe9141340u, 0x1b7f9043u, 0xcfb5f4a8u, 0x3dde77abu, 0x2e8e845fu, 0xdce5075cu,
    0x92a8fc17u, 0x60c37f14u, 0x73938ce0u, 0x81f80fe3u, 0x55326b08u, 0xa759e80bu, 0xb4091bffu, 0x466298fcu,
    0x1871a4d8u, 0xea1a27dbu, 0xf94ad42fu, 0x0b21572cu, 0xdfeb33c7u, 0x2d80b0c4u, 0x3ed04330u, 0xccbbc033u,
    0xa24bb5a6u, 0x502036a5u, 0x4370c551u, 0xb11b4652u, 0x65d122b9u, 0x97baa1bau, 0x84ea524eu, 0x7681d14du,
    0x2892ed69u, 0xdaf96e6au, 0xc9a99d9eu, 0x3bc21e9du, 0xef087a76u, 0x1d63f975u, 0x0e330a81u, 0xfc588982u,
    0xb21572c9u, 0x407ef1cau, 0x532e023eu, 0xa145813du, 0x758fe5d6u, 0x87e466d5u, 0x94b49521u, 0x66df1622u,
    0x38cc2a06u, 0xcaa7a905u, 0xd9f75af1u, 0x2b9cd9f2u, 0xff56bd19u, 0x0d3d3e1au, 0x1e6dcdeeu, 0xec064eedu,
    0xc38d26c4u, 0x31e6a5c7u, 0x22b65633u, 0xd0ddd530u, 0x0417b1dbu, 0xf67c32d8u, 0xe52cc12cu, 0x1747422fu,
    0x49547e0bu, 0xbb3ffd08u, 0xa86f0efcu, 0x5a048dffu, 0x8ecee914u, 0x7ca56a17u, 0x6ff599e3u, 0x9d9e1ae0u,
    0xd3d3e1abu, 0x21b862a8u, 0x32e8915cu, 0xc083125fu, 0x144976b4u, 0xe622f5b7u, 0xf5720643u, 0x07198540u,
    0x590ab964u, 0xab613a67u, 0xb831c993u, 0x4a5a4a90u, 0x9e902e7bu, 0x6cfbad78u, 0x7fab5e8cu, 0x8dc0dd8fu,
    0xe330a81au, 0x115b2b19u, 0x020bd8edu, 0xf0605beeu, 0x24aa3f05u, 0xd6c1bc06u, 0xc5914ff2u, 0x37faccf1u,
    0x69e9f0d5u, 0x9b8273d6u, 0x88d28022u, 0x7ab90321u, 0xae7367cau, 0x5c18e4c9u, 0x4f48173du, 0xbd23943eu,
    0xf36e6f75u, 0x0105ec76u, 0x12551f82u, 0xe03e9c81u, 0x34f4f86au, 0xc69f7b69u, 0xd5cf889du, 0x27a40b9eu,
    0x79b737bau, 0x8bdcb4b9u, 0x988c474du, 0x6ae7c44eu, 0xbe2da0a5u, 0x4c4623a6u, 0x5f16d052u, 0xad7d5351u
};

static uint32_t sdr_crc32c_scalar(uint32_t crc, const uint8_t *p, size_t n)
{
    for (size_t i = 0; i < n; ++i) {
        crc = sdr_crc32c_table[(crc ^ p[i]) & 0xffu] ^ (crc >> 8);
    }
    return crc;
}
#endif

#if (defined(__aarch64__) || defined(_M_ARM64)) && (defined(__ARM_FEATURE_CRC32) || (defined(__linux__) && defined(__clang__)))
#include <arm_acle.h>
#if defined(__linux__) && !defined(__ARM_FEATURE_CRC32)
#include <sys/auxv.h>
#ifndef HWCAP_CRC32
#define HWCAP_CRC32 (1UL << 7)
#endif
#endif

#if !defined(__ARM_FEATURE_CRC32)
__attribute__((target("crc")))
#endif
static uint32_t sdr_crc32c_arm64(uint32_t crc, const uint8_t *p, size_t n)
{
    while (n >= 3072u) {
        uint32_t c0 = crc;
        uint32_t c1 = 0u;
        uint32_t c2 = 0u;
        const uint8_t *p0 = p;
        const uint8_t *p1 = p + 1024u;
        const uint8_t *p2 = p + 2048u;
        for (size_t k = 0; k < 1024u; k += 32u) {
            uint64_t a0, a1, a2, a3, b0, b1, b2, b3, d0, d1, d2, d3;
            memcpy(&a0, p0 + k,      8); memcpy(&b0, p1 + k,      8); memcpy(&d0, p2 + k,      8);
            c0 = __crc32cd(c0, a0);      c1 = __crc32cd(c1, b0);      c2 = __crc32cd(c2, d0);
            memcpy(&a1, p0 + k +  8, 8); memcpy(&b1, p1 + k +  8, 8); memcpy(&d1, p2 + k +  8, 8);
            c0 = __crc32cd(c0, a1);      c1 = __crc32cd(c1, b1);      c2 = __crc32cd(c2, d1);
            memcpy(&a2, p0 + k + 16, 8); memcpy(&b2, p1 + k + 16, 8); memcpy(&d2, p2 + k + 16, 8);
            c0 = __crc32cd(c0, a2);      c1 = __crc32cd(c1, b2);      c2 = __crc32cd(c2, d2);
            memcpy(&a3, p0 + k + 24, 8); memcpy(&b3, p1 + k + 24, 8); memcpy(&d3, p2 + k + 24, 8);
            c0 = __crc32cd(c0, a3);      c1 = __crc32cd(c1, b3);      c2 = __crc32cd(c2, d3);
        }
        crc = sdr_crc32c_gf2_shift1024(sdr_crc32c_gf2_shift1024(c0) ^ c1) ^ c2;
        p += 3072u;
        n -= 3072u;
    }
    while (n >= 8u) {
        uint64_t w;
        memcpy(&w, p, 8);
        crc = __crc32cd(crc, w);
        p += 8u;
        n -= 8u;
    }
    if (n >= 4u) {
        uint32_t w4;
        memcpy(&w4, p, 4);
        crc = __crc32cw(crc, w4);
        p += 4u;
        n -= 4u;
    }
    while (n > 0u) {
        crc = __crc32cb(crc, *p++);
        --n;
    }
    return crc;
}
#endif

#if (defined(__x86_64__) || defined(_M_X64)) && (defined(__clang__) || defined(__GNUC__))
static int sdr_x86_has_sse42(void)
{
    static int cached = -1;
    int v = __atomic_load_n(&cached, __ATOMIC_RELAXED);
    if (v >= 0) return v;
    int ok = 0;
#if defined(_WIN32)
    int info1[4] = {0, 0, 0, 0};
    __cpuid(info1, 1);
    ok = (((unsigned int)info1[2]) & (1u << 20)) != 0u;
#else
    if (__get_cpuid_max(0, NULL) >= 1u) {
        unsigned int a1 = 0, b1 = 0, c1 = 0, d1 = 0;
        __cpuid(1, a1, b1, c1, d1);
        (void)a1; (void)b1; (void)d1;
        ok = (c1 & (1u << 20)) != 0u;
    }
#endif
    __atomic_store_n(&cached, ok, __ATOMIC_RELAXED);
    return ok;
}

__attribute__((target("sse4.2")))
static uint32_t sdr_crc32c_x86(uint32_t crc, const uint8_t *p, size_t n)
{
    while (n >= 3072u) {
        uint64_t c0 = (uint64_t)crc;
        uint64_t c1 = 0u;
        uint64_t c2 = 0u;
        const uint8_t *p0 = p;
        const uint8_t *p1 = p + 1024u;
        const uint8_t *p2 = p + 2048u;
        for (size_t k = 0; k < 1024u; k += 32u) {
            uint64_t a0, a1, a2, a3, b0, b1, b2, b3, d0, d1, d2, d3;
            memcpy(&a0, p0 + k,      8); memcpy(&b0, p1 + k,      8); memcpy(&d0, p2 + k,      8);
            c0 = _mm_crc32_u64(c0, a0);  c1 = _mm_crc32_u64(c1, b0);  c2 = _mm_crc32_u64(c2, d0);
            memcpy(&a1, p0 + k +  8, 8); memcpy(&b1, p1 + k +  8, 8); memcpy(&d1, p2 + k +  8, 8);
            c0 = _mm_crc32_u64(c0, a1);  c1 = _mm_crc32_u64(c1, b1);  c2 = _mm_crc32_u64(c2, d1);
            memcpy(&a2, p0 + k + 16, 8); memcpy(&b2, p1 + k + 16, 8); memcpy(&d2, p2 + k + 16, 8);
            c0 = _mm_crc32_u64(c0, a2);  c1 = _mm_crc32_u64(c1, b2);  c2 = _mm_crc32_u64(c2, d2);
            memcpy(&a3, p0 + k + 24, 8); memcpy(&b3, p1 + k + 24, 8); memcpy(&d3, p2 + k + 24, 8);
            c0 = _mm_crc32_u64(c0, a3);  c1 = _mm_crc32_u64(c1, b3);  c2 = _mm_crc32_u64(c2, d3);
        }
        crc = sdr_crc32c_gf2_shift1024(sdr_crc32c_gf2_shift1024((uint32_t)c0) ^ (uint32_t)c1) ^ (uint32_t)c2;
        p += 3072u;
        n -= 3072u;
    }
    uint64_t c = (uint64_t)crc;
    while (n >= 8u) {
        uint64_t w;
        memcpy(&w, p, 8);
        c = _mm_crc32_u64(c, w);
        p += 8u;
        n -= 8u;
    }
    uint32_t c32 = (uint32_t)c;
    if (n >= 4u) {
        uint32_t w4;
        memcpy(&w4, p, 4);
        c32 = _mm_crc32_u32(c32, w4);
        p += 4u;
        n -= 4u;
    }
    while (n > 0u) {
        c32 = _mm_crc32_u8(c32, *p++);
        --n;
    }
    return c32;
}
#endif

int64_t sdr_crc32c_update(int64_t init_crc, const uint8_t *data, int64_t len)
{
    uint32_t crc = ~(uint32_t)(init_crc & 0xffffffffLL);
    if (data == NULL || len <= 0) return (int64_t)(~crc);
    size_t n = (size_t)len;
#if (defined(__aarch64__) || defined(_M_ARM64)) && defined(__ARM_FEATURE_CRC32)
    crc = sdr_crc32c_arm64(crc, data, n);
#elif defined(__linux__) && defined(__aarch64__) && defined(__clang__)
    static int has_crc = -1;
    int v = __atomic_load_n(&has_crc, __ATOMIC_RELAXED);
    if (v < 0) {
        v = (getauxval(AT_HWCAP) & HWCAP_CRC32) != 0UL ? 1 : 0;
        __atomic_store_n(&has_crc, v, __ATOMIC_RELAXED);
    }
    if (v) crc = sdr_crc32c_arm64(crc, data, n);
    else crc = sdr_crc32c_scalar(crc, data, n);
#elif (defined(__x86_64__) || defined(_M_X64)) && (defined(__clang__) || defined(__GNUC__))
    if (sdr_x86_has_sse42()) crc = sdr_crc32c_x86(crc, data, n);
    else crc = sdr_crc32c_scalar(crc, data, n);
#else
    crc = sdr_crc32c_scalar(crc, data, n);
#endif
    return (int64_t)(~crc);
}

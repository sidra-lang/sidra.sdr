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

const char *sdr_sys_host_os(void)
{
#if defined(__APPLE__)
    return "macos";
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

void sdr_os_gc_compile_defaults(
    size_t *stress_interval, size_t *stress_major,
    int32_t *verify_wb, int32_t *poison)
{
    if (stress_interval != NULL) *stress_interval = (size_t)(SIDRA_GC_STRESS_DEFAULT);
    if (stress_major != NULL)    *stress_major    = (size_t)(SIDRA_GC_STRESS_MAJOR_DEFAULT);
    if (verify_wb != NULL)       *verify_wb       = ((SIDRA_GC_VERIFY_WB_DEFAULT) != 0) ? 1 : 0;
    if (poison != NULL)          *poison          = ((SIDRA_GC_POISON_DEFAULT) != 0) ? 1 : 0;
}

/* ---- Minimal GC Hardware / ABI Stubs (stack/register capture & C bool ABI) ---- */

#include "include/gc_bitmap.h"
#if defined(_WIN32)
#include <intrin.h>
#endif

#if defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__)
_Static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__,
               "runtime/src/sys_fs.sdr and rt_core.sdr assume little-endian host");
#endif
_Static_assert(sizeof(bool) == 1, "runtime/src/rt_core.sdr assumes 1-byte C bool");
_Static_assert(sizeof(jmp_buf) >= 6u * sizeof(uintptr_t) && sizeof(jmp_buf) <= 512u,
               "jmp_buf must fit in gc_thread_t.safepoint_regs[512]");
_Static_assert(GC_SCHED_STATE_RUNNING == 0 && GC_SCHED_STATE_BLOCKED == 1 &&
               GC_SCHED_STATE_PARKED  == 2 && GC_SCHED_STATE_IDLE    == 3,
               "GC_SCHED_STATE_* must match runtime/src/rt_core.sdr");
_Static_assert(offsetof(gc_page_t, next) == 0 && offsetof(gc_page_t, prev) == 8 &&
               offsetof(gc_page_t, free_cache) == 16 && offsetof(gc_page_t, base) == 24 &&
               offsetof(gc_page_t, sweep_gen) == 32 && offsetof(gc_page_t, slot_size) == 36 &&
               offsetof(gc_page_t, num_slots) == 38 && offsetof(gc_page_t, free_word_idx) == 40 &&
               offsetof(gc_page_t, live_count) == 42 && offsetof(gc_page_t, state) == 44 &&
               offsetof(gc_page_t, size_class) == 45 && offsetof(gc_page_t, list_kind) == 46 &&
               offsetof(gc_page_t, is_noscan) == 47 && offsetof(gc_page_t, alloc_bits) == 48 &&
               offsetof(gc_page_t, mark_bits) == 176 && sizeof(gc_page_t) == 304,
               "gc_page_t layout must match runtime/src/rt_core.sdr");
_Static_assert(offsetof(gc_chunk_t, next) == 0 && offsetof(gc_chunk_t, base) == 8 &&
               offsetof(gc_chunk_t, raw_base) == 16 && offsetof(gc_chunk_t, first_data_page) == 24 &&
               offsetof(gc_chunk_t, pages) == 32 &&
               ((sizeof(gc_chunk_t) + GC_PAGE_SIZE - 1u) >> GC_PAGE_SHIFT) == 5u,
               "gc_chunk_t layout must match runtime/src/rt_core.sdr");
_Static_assert(offsetof(gc_large_t, next) == 0 && offsetof(gc_large_t, prev) == 8 &&
               offsetof(gc_large_t, map_size) == 16 && offsetof(gc_large_t, payload_words) == 24 &&
               offsetof(gc_large_t, payload_ptr) == 32 && offsetof(gc_large_t, cards) == 40 &&
               offsetof(gc_large_t, card_count) == 48 && offsetof(gc_large_t, card_queued) == 56 &&
               offsetof(gc_large_t, card_all_dirty) == 57 && offsetof(gc_large_t, marked) == 58 &&
               sizeof(gc_large_t) == 64,
               "gc_large_t layout must match runtime/src/rt_core.sdr");
_Static_assert(GC_NUM_CLASSES == 31u, "inline noscan slab assumes noscan buckets start at index 31");

extern _Thread_local void *__sdr_tls_thread;
extern int32_t __sdr_gc_stw_requested;
extern void gc_aux_safepoint_park(void *self, void *regs, uintptr_t sp_here);
extern void __sdr_enter_blocking_regs(uintptr_t caller_sp, const uintptr_t *regs, size_t nregs);
extern void gc_core_collect_major_with_regs(void *self, void *regs, uintptr_t sp_here);

SDR_NO_SANITIZE_STACK void sdr_os_scan_stack_words(
    uintptr_t sp_low, uintptr_t sp_high,
    void (*cb)(uintptr_t word, void *ctx), void *ctx)
{
    if (cb == NULL) return;
    uintptr_t cur = sp_low & ~(uintptr_t)(sizeof(uintptr_t) - 1u);
    for (; cur <= sp_high; cur += sizeof(uintptr_t)) {
        uintptr_t w = *(const uintptr_t *)cur;
        if (w != 0) cb(w, ctx);
        if (cur > UINTPTR_MAX - sizeof(uintptr_t)) break;
    }
}

__attribute__((noinline)) void gc_safepoint_slow(void)
{
    void *self = __sdr_tls_thread;
    if (self == NULL) return;
    if (__atomic_load_n(&__sdr_gc_stw_requested, __ATOMIC_ACQUIRE) == 0) return;

    jmp_buf regs;
    SDR_SAVE_REGS(regs);
    uintptr_t sp_here = sdr_os_current_stack_sp();
    gc_aux_safepoint_park(self, &regs, sp_here);
}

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
/* SysV zero-argument GC entries share one ABI boundary. The live stack starts
 * above the return address. A C wrapper's frame can contain stale heap words
 * even after zeroing its jmp_buf (e.g. alignment padding beyond the buffer). */
#define SDR_CAPTURE_SYSV(target) \
        "leaq 8(%rsp), %rdi\n\t" \
        "subq $56, %rsp\n\t" \
        "movq %rbx,  0(%rsp)\n\t" \
        "movq %rbp,  8(%rsp)\n\t" \
        "movq %r12, 16(%rsp)\n\t" \
        "movq %r13, 24(%rsp)\n\t" \
        "movq %r14, 32(%rsp)\n\t" \
        "movq %r15, 40(%rsp)\n\t" \
        "movq %rsp, %rsi\n\t" \
        "movl $6, %edx\n\t" \
        "call " SDR_ASM_SYM(target) "\n\t" \
        "addq $56, %rsp\n\t" \
        "ret\n\t"

__attribute__((naked, noinline)) void gc_enter_blocking_capture(void)
{
    __asm__ volatile(SDR_CAPTURE_SYSV(__sdr_enter_blocking_regs));
}

/* The core copies sizeof(jmp_buf) bytes, including the unused suffix. */
__attribute__((used, noinline)) static void sdr_collect_major_regs(
    uintptr_t caller_sp, const uintptr_t *regs, size_t nregs)
{
    _Static_assert(sizeof(jmp_buf) >= 6 * sizeof(uintptr_t), "SysV register snapshot must fit");
    jmp_buf snapshot;
    SDR_ZERO_JMPBUF(&snapshot);
    memcpy(&snapshot, regs, nregs * sizeof(*regs));
    gc_core_collect_major_with_regs(__sdr_tls_thread, &snapshot, caller_sp);
}

__attribute__((naked, noinline)) void gc_collect_major(void)
{
    __asm__ volatile(SDR_CAPTURE_SYSV(sdr_collect_major_regs));
}
#undef SDR_CAPTURE_SYSV
#else
__attribute__((noinline)) void gc_enter_blocking_capture(void)
{
    jmp_buf regs;
    SDR_SAVE_REGS(regs);
    gc_enter_blocking(&regs);
}
#endif

typedef void *(*gc_alloc_slow_cb_t)(void *self, void *regs, uintptr_t sp_here, void *ctx);

__attribute__((noinline)) void *gc_internal_with_saved_regs(gc_alloc_slow_cb_t cb, void *ctx)
{
    void *self = __sdr_tls_thread;
    jmp_buf regs;
    SDR_SAVE_REGS(regs);
    uintptr_t sp_here = sdr_os_current_stack_sp();
    void *res = cb(self, &regs, sp_here, ctx);
    __asm__ volatile("" : : "r"(&regs) : "memory");
    return res;
}

#if !defined(__x86_64__) || defined(_WIN32)
__attribute__((noinline)) void gc_collect_major(void)
{
    void *self = __sdr_tls_thread;
    jmp_buf regs;
    uintptr_t sp_here = sdr_os_current_stack_sp();
    SDR_SAVE_REGS(regs);
    gc_core_collect_major_with_regs(self, &regs, sp_here);
    __asm__ volatile("" : : "r"(&regs) : "memory");
}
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

int32_t sdr_fiber_ctx_gc_reg_offset(void)
{
    return (int32_t)offsetof(sdr_fiber_ctx_t, arch);
}

int32_t sdr_fiber_ctx_gc_reg_words(void)
{
#if defined(__aarch64__)
    return 11; /* x19..x29 */
#elif defined(__x86_64__) && defined(_WIN32)
    return 8;  /* rbx, rbp, rdi, rsi, r12..r15 */
#elif defined(__x86_64__)
    return 6;  /* rbx, rbp, r12..r15 */
#else
    return 0;
#endif
}

/* ---- Non-Inlinable TLS Accessors Across Fiber Migration Points ----
 * Kept in this separate C translation unit (compiled without LTO) with `noinline`
 * so LLVM optimizing `runtime.ll` cannot hoist `TPIDR_EL0` / `%fs:0` / `%gs:0` or
 * cached worker/thread TLS addresses across `sdr_fiber_switch` suspension loops. */
extern _Thread_local void *__sdr_gc_tls_ginit_active;
static _Thread_local void *_sdr_tls_fiber_worker = NULL;
static _Thread_local void *_sdr_tls_current_fiber = NULL;
static _Thread_local uint8_t _sdr_tls_is_pool_worker = 0;
static _Thread_local int32_t _sdr_tls_self_help_depth = 0;
static _Thread_local void *_sdr_tls_worker_wait = NULL;

__attribute__((noinline)) void *sdr_os_tls_get_thread(void)
{
    void *v = __sdr_tls_thread;
    __asm__ volatile("" : "+r"(v) : : "memory");
    return v;
}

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
    void *prev = __sdr_gc_tls_ginit_active;
    __sdr_gc_tls_ginit_active = next;
    __asm__ volatile("" : "+r"(prev) : "r"(next) : "memory");
    return prev;
}

#if defined(__clang__)
__attribute__((cold, noinline, minsize))
#else
__attribute__((cold, noinline))
#endif
void sdr_os_gc_print_stats(const uint64_t *v, int32_t verbose)
{
    char buf[1024];
    uint64_t stw_h = (v[2] + 5000ULL) / 10000ULL;
    uint64_t max_h = (v[3] + 5000ULL) / 10000ULL;
    uint64_t live_h = ((v[4] >> 20) * 100ULL) + (((v[4] & 1048575ULL) * 100ULL + 524288ULL) >> 20);
    uint64_t ext_h = ((v[5] >> 20) * 100ULL) + (((v[5] & 1048575ULL) * 100ULL + 524288ULL) >> 20);

    sdr_sys_stdio_flush(2);
    int n = snprintf(
        buf,
        sizeof(buf),
        "[sidra-gc] minor=%llu major=%llu stw_ms=%llu.%02llu max_stw_ms=%llu.%02llu live_mb=%llu.%02llu ext_mb=%llu.%02llu\n",
        (unsigned long long)v[0],
        (unsigned long long)v[1],
        (unsigned long long)(stw_h / 100ULL), (unsigned long long)(stw_h % 100ULL),
        (unsigned long long)(max_h / 100ULL), (unsigned long long)(max_h % 100ULL),
        (unsigned long long)(live_h / 100ULL), (unsigned long long)(live_h % 100ULL),
        (unsigned long long)(ext_h / 100ULL), (unsigned long long)(ext_h % 100ULL)
    );
    if (n > 0) {
        size_t len = (size_t)n < sizeof(buf) ? (size_t)n : sizeof(buf) - 1;
        if ((size_t)n >= sizeof(buf)) buf[sizeof(buf) - 2] = '\n';
        (void)sdr_sys_fd_write(2, buf, len);
    }
    if (!verbose) return;

    uint64_t ms[12];
    for (int i = 0; i < 2; i++) ms[i] = (v[6 + i] + 5000ULL) / 10000ULL;
    for (int i = 0; i < 10; i++) ms[2 + i] = (v[10 + i] + 5000ULL) / 10000ULL;
    uint64_t nlive_t = ((v[21] >> 20) * 10ULL) + (((v[21] & 1048575ULL) * 10ULL + 524288ULL) >> 20);
    uint64_t ev_t = ((v[29] >> 20) * 10ULL) + (((v[29] & 1048575ULL) * 10ULL + 524288ULL) >> 20);
    uint64_t nsl_t = ((v[31] >> 20) * 10ULL) + (((v[31] & 1048575ULL) * 10ULL + 524288ULL) >> 20);
    uint64_t ptrl_t = ((v[33] >> 20) * 10ULL) + (((v[33] & 1048575ULL) * 10ULL + 524288ULL) >> 20);

    n = snprintf(
        buf,
        sizeof(buf),
        "[sidra-gc-phases] minor_ms=%llu.%02llu major_ms=%llu.%02llu inc_slices=%llu conc_cycles=%llu"
        " | park=%llu.%02llu clear=%llu.%02llu roots=%llu.%02llu remset=%llu.%02llu"
        " pmark=%llu.%02llu conc=%llu.%02llu slab=%llu.%02llu nurs=%llu.%02llu"
        " evac=%llu.%02llu large=%llu.%02llu"
        " | nurseries=%llu (%llu.%lluMB rec=%llu util=<25%%:%llu,25-75%%:%llu,>75%%:%llu)"
        " evac(c=%llu recl=%llu obj=%llu %llu.%lluMB)"
        " slabs(ns=%llu/%llu.%lluMB ptr=%llu/%llu.%lluMB chunks=%llu) large=%llu\n",
        (unsigned long long)(ms[0] / 100ULL), (unsigned long long)(ms[0] % 100ULL),
        (unsigned long long)(ms[1] / 100ULL), (unsigned long long)(ms[1] % 100ULL),
        (unsigned long long)v[8],
        (unsigned long long)v[9],
        (unsigned long long)(ms[2] / 100ULL), (unsigned long long)(ms[2] % 100ULL),
        (unsigned long long)(ms[3] / 100ULL), (unsigned long long)(ms[3] % 100ULL),
        (unsigned long long)(ms[4] / 100ULL), (unsigned long long)(ms[4] % 100ULL),
        (unsigned long long)(ms[5] / 100ULL), (unsigned long long)(ms[5] % 100ULL),
        (unsigned long long)(ms[6] / 100ULL), (unsigned long long)(ms[6] % 100ULL),
        (unsigned long long)(ms[7] / 100ULL), (unsigned long long)(ms[7] % 100ULL),
        (unsigned long long)(ms[8] / 100ULL), (unsigned long long)(ms[8] % 100ULL),
        (unsigned long long)(ms[9] / 100ULL), (unsigned long long)(ms[9] % 100ULL),
        (unsigned long long)(ms[10] / 100ULL), (unsigned long long)(ms[10] % 100ULL),
        (unsigned long long)(ms[11] / 100ULL), (unsigned long long)(ms[11] % 100ULL),
        (unsigned long long)v[20],
        (unsigned long long)(nlive_t / 10ULL), (unsigned long long)(nlive_t % 10ULL),
        (unsigned long long)v[22],
        (unsigned long long)v[23],
        (unsigned long long)v[24],
        (unsigned long long)v[25],
        (unsigned long long)v[26],
        (unsigned long long)v[27],
        (unsigned long long)v[28],
        (unsigned long long)(ev_t / 10ULL), (unsigned long long)(ev_t % 10ULL),
        (unsigned long long)v[30],
        (unsigned long long)(nsl_t / 10ULL), (unsigned long long)(nsl_t % 10ULL),
        (unsigned long long)v[32],
        (unsigned long long)(ptrl_t / 10ULL), (unsigned long long)(ptrl_t % 10ULL),
        (unsigned long long)v[34],
        (unsigned long long)v[35]
    );
    if (n > 0) {
        size_t len = (size_t)n < sizeof(buf) ? (size_t)n : sizeof(buf) - 1;
        if ((size_t)n >= sizeof(buf)) buf[sizeof(buf) - 2] = '\n';
        (void)sdr_sys_fd_write(2, buf, len);
    }
}

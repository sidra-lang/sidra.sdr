/* Sidra Thin On-Demand Subprocess, Pipe & Watch Signal Syscalls (`runtime/sdr_os_proc.c`)
 *
 * Independent static-archive member pulled in only when a program uses `sys.proc`,
 * `sdr_sys_shell`, pipes, or watch-mode signal handling.
 */

#if !defined(_WIN32)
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
#endif

#include <stdint.h>

int64_t sdr_sys_time_mono_ns(void);
int64_t sdr_sys_fd_write(int32_t fd, const void *buf, int64_t len);
int32_t sdr_pipe_close(int32_t fd);

/* Authoritative close notification hook registered lazily by the Fiber netpoller
 * bridge (`stdlib/sys/proc.sdr`). Invoked inside `sdr_pipe_close` AFTER `closing`
 * is published and BEFORE the owner reference drops so the native pipe fd/HANDLE
 * stays pinned while the netpoller removes it and wakes parked fiber waiters. */
typedef void (*sdr_proc_fiber_close_fn)(int32_t src_kind, int64_t tok, int32_t action);
static sdr_proc_fiber_close_fn _sdr_proc_fiber_close_hook = 0;

void sdr_proc_set_fiber_close_hook(sdr_proc_fiber_close_fn fn)
{
    __atomic_store_n(&_sdr_proc_fiber_close_hook, fn, __ATOMIC_RELEASE);
}

#if defined(_WIN32)

#include "include/sdr_os_io.h"
#include "include/sdr_win32_internal.h"
#include <fcntl.h>
#include <io.h>
#include <stdio.h>

#ifndef FILE_SKIP_COMPLETION_PORT_ON_SUCCESS
#define FILE_SKIP_COMPLETION_PORT_ON_SUCCESS 0x01
#endif
#ifndef FILE_SKIP_SET_EVENT_ON_HANDLE
#define FILE_SKIP_SET_EVENT_ON_HANDLE 0x02
#endif

int32_t sdr_pipe_close(int32_t fd);

/* ---- Subprocess & Pipe Primitives (`sys.proc`) with generational refcounted tables ---- */

typedef struct {
    sdr_hslot_hdr_t hdr;
    HANDLE hProc;
    HANDLE hJob;
    int32_t term_sig;
    DWORD term_exit_code;
} sdr_win_proc_slot_t;

typedef struct sdr_win_pipe_op {
    OVERLAPPED ov; /* Must be first field for IOCP lpOverlapped cast */
    int32_t pipe_tok;
    int is_write;
    int from_try;    /* 1 if submitted by TryRead/WriteStart (owns one wb_seq increment), 0 if poll_prepare */
    int wb_recorded; /* 1 once this Try op's wb_seq increment has been recorded under _pipe_tab.mu (R3-6) */
    int refs;        /* Refcounted under _pipe_tab.mu across IOCP, submitter, caller, and cancel paths */
    int completed;
    int abandoned;
    int32_t res;
    int64_t poller_handle;
    int64_t poll_token;
    uint32_t buf_cap;
    unsigned char *buf;
} sdr_win_pipe_op_t;

typedef struct {
    sdr_hslot_hdr_t hdr;
    HANDLE hPipe;
    HANDLE close_ev;
    CONDITION_VARIABLE *rx_cv;   /* heap-allocated so address stays stable across _pipe_tab realloc */
    int is_write_end;
    int skip_iocp_on_success;
    HANDLE bound_iocp_handle;    /* immutable once associated with an IOCP (Windows OS invariant) */
    int64_t bound_poller_handle; /* immutable poller handle matching bound_iocp_handle */
    uint64_t iocp_reg_gen;       /* active Poller registration generation (0 when unbound) */
    int iocp_active;             /* 1 while registered in bound_poller_handle, 0 after pollRemove */
    int64_t poll_token;
    sdr_win_pipe_op_begin_fn op_begin_fn;
    sdr_win_pipe_op_end_fn op_end_fn;
    sdr_win_pipe_nudge_fn nudge_fn;
    sdr_win_pipe_pump_fn pump_fn; /* immutable once bound; used by sync read takeover to pump IOCP */
    int64_t read_wb_seq;
    int64_t write_wb_seq;
    unsigned char *rx_buf;
    uint32_t rx_pos;
    uint32_t rx_len;
    int rx_in_flight;
    int sync_rx_active;          /* 1 while sync sdr_pipe_read exclusively owns the read end (R3-4) */
    int rx_eof;
    int32_t rx_err;
    sdr_win_pipe_op_t *cur_rx_op;
    int tx_in_flight;
    int tx_waiters_hint;
    sdr_win_pipe_op_t *cur_tx_op;
} sdr_win_pipe_slot_t;

static volatile LONG g_win_pipe_test_alloc_fail = 0;
static volatile LONG g_win_pipe_test_submit_delay_ms = 0;
static volatile LONG g_win_pipe_test_pre_begin_delay_ms = 0;
static volatile LONG g_win_pipe_test_post_submit_delay_ms = 0;
static volatile LONG g_win_pipe_test_sync_read_delay_ms = 0;

void sdr_proc_test_set_pipe_alloc_fail(int32_t count)
{
    InterlockedExchange(&g_win_pipe_test_alloc_fail, (LONG)(count > 0 ? count : 0));
}

void sdr_proc_test_set_win_submit_delay_ms(int32_t ms)
{
    InterlockedExchange(&g_win_pipe_test_submit_delay_ms, (LONG)(ms > 0 ? ms : 0));
}

void sdr_proc_test_set_win_pre_begin_delay_ms(int32_t ms)
{
    InterlockedExchange(&g_win_pipe_test_pre_begin_delay_ms, (LONG)(ms > 0 ? ms : 0));
}

void sdr_proc_test_set_win_post_submit_delay_ms(int32_t ms)
{
    InterlockedExchange(&g_win_pipe_test_post_submit_delay_ms, (LONG)(ms > 0 ? ms : 0));
}

void sdr_proc_test_set_win_sync_read_delay_ms(int32_t ms)
{
    InterlockedExchange(&g_win_pipe_test_sync_read_delay_ms, (LONG)(ms > 0 ? ms : 0));
}

typedef LONG SDR_PROC_NTSTATUS;

typedef struct {
    union {
        SDR_PROC_NTSTATUS Status;
        PVOID Pointer;
    };
    ULONG_PTR Information;
} SDR_PROC_IO_STATUS_BLOCK;

typedef struct {
    ULONG NamedPipeType;
    ULONG NamedPipeConfiguration;
    ULONG MaximumInstances;
    ULONG CurrentInstances;
    ULONG InboundQuota;
    ULONG ReadDataAvailable;
    ULONG OutboundQuota;
    ULONG WriteQuotaAvailable;
    ULONG NamedPipeState;
    ULONG NamedPipeEnd;
} SDR_FILE_PIPE_LOCAL_INFORMATION;

typedef SDR_PROC_NTSTATUS (NTAPI *sdr_proc_nt_query_info_file_fn)(
    HANDLE FileHandle,
    SDR_PROC_IO_STATUS_BLOCK *IoStatusBlock,
    PVOID FileInformation,
    ULONG Length,
    ULONG FileInformationClass
);

static INIT_ONCE g_proc_nt_once = INIT_ONCE_STATIC_INIT;
static sdr_proc_nt_query_info_file_fn g_ProcNtQueryInformationFile = NULL;

static BOOL CALLBACK sdr_proc_nt_init_cb(PINIT_ONCE once, PVOID param, PVOID *ctx)
{
    (void)once;
    (void)param;
    (void)ctx;
    HMODULE ntdll = GetModuleHandleW(L"ntdll.dll");
    if (ntdll != NULL) {
        g_ProcNtQueryInformationFile = (sdr_proc_nt_query_info_file_fn)(void *)GetProcAddress(
            ntdll, "NtQueryInformationFile"
        );
    }
    return TRUE;
}

static uint32_t sdr_win_pipe_query_write_ready(HANDLE h, int *out_write_full)
{
    if (out_write_full != NULL) *out_write_full = 0;
    (void)InitOnceExecuteOnce(&g_proc_nt_once, sdr_proc_nt_init_cb, NULL, NULL);
    if (g_ProcNtQueryInformationFile == NULL) {
        return SDR_POLL_EVT_WRITABLE;
    }
    SDR_PROC_IO_STATUS_BLOCK iosb;
    SDR_FILE_PIPE_LOCAL_INFORMATION info;
    memset(&iosb, 0, sizeof(iosb));
    memset(&info, 0, sizeof(info));
    /* FilePipeLocalInformation == 24 */
    SDR_PROC_NTSTATUS st = g_ProcNtQueryInformationFile(
        h, &iosb, &info, (ULONG)sizeof(info), 24u
    );
    if (st == (SDR_PROC_NTSTATUS)0x00000000L) {
        /* FILE_PIPE_CLOSING_STATE == 4 */
        if (info.NamedPipeState == 4u) {
            return SDR_POLL_EVT_WRITABLE | SDR_POLL_EVT_WRITE_CLOSED;
        }
        if (info.WriteQuotaAvailable > 0u) {
            return SDR_POLL_EVT_WRITABLE;
        }
        if (out_write_full != NULL) *out_write_full = 1;
        return 0u;
    }
    if (st == (SDR_PROC_NTSTATUS)0xC000014BL       /* STATUS_PIPE_BROKEN */
        || st == (SDR_PROC_NTSTATUS)0xC00000B0L    /* STATUS_PIPE_DISCONNECTED */
        || st == (SDR_PROC_NTSTATUS)0xC00000B1L) { /* STATUS_PIPE_CLOSING */
        return SDR_POLL_EVT_WRITABLE | SDR_POLL_EVT_WRITE_CLOSED;
    }
    return SDR_POLL_EVT_WRITABLE;
}

static int sdr_win_pipe_consume_test_alloc_fail(void)
{
    LONG cur = InterlockedCompareExchange(&g_win_pipe_test_alloc_fail, 0, 0);
    while (cur > 0) {
        LONG prev = InterlockedCompareExchange(&g_win_pipe_test_alloc_fail, cur - 1, cur);
        if (prev == cur) return 1;
        cur = prev;
    }
    return 0;
}

static sdr_htab_t _proc_tab = { SRWLOCK_INIT, NULL, 0u, sizeof(sdr_win_proc_slot_t), 1u };
static sdr_htab_t _pipe_tab = { SRWLOCK_INIT, NULL, 0u, sizeof(sdr_win_pipe_slot_t), 3u };

/* Serialize CreatePipe + CreateProcessW so inheritable child handles never overlap across spawns */
static SRWLOCK _spawn_inherit_mu = SRWLOCK_INIT;

static int32_t sdr_proc_alloc_slot(HANDLE hProc, HANDLE hJob)
{
    void *raw = NULL;
    AcquireSRWLockExclusive(&_proc_tab.mu);
    int32_t tok = sdr_htab_alloc_locked(&_proc_tab, &raw);
    if (tok >= 0) {
        sdr_win_proc_slot_t *slot = (sdr_win_proc_slot_t *)raw;
        slot->hProc = hProc;
        slot->hJob = hJob;
        slot->term_sig = 0;
        slot->term_exit_code = 0;
    }
    ReleaseSRWLockExclusive(&_proc_tab.mu);
    return tok;
}

static void sdr_proc_discard_slot(int32_t tok)
{
    if (tok <= 0) return;
    AcquireSRWLockExclusive(&_proc_tab.mu);
    sdr_win_proc_slot_t *slot = (sdr_win_proc_slot_t *)sdr_htab_lookup_locked(&_proc_tab, tok, 0);
    if (slot != NULL) {
        slot->hProc = NULL;
        slot->hJob = NULL;
        slot->term_sig = 0;
        slot->term_exit_code = 0;
        sdr_htab_retire_locked(&slot->hdr);
    }
    ReleaseSRWLockExclusive(&_proc_tab.mu);
}

static int sdr_proc_acquire(int32_t tok, HANDLE *out_proc, HANDLE *out_job)
{
    if (tok <= 0) return 0;
    AcquireSRWLockExclusive(&_proc_tab.mu);
    int ok = 0;
    sdr_win_proc_slot_t *slot = (sdr_win_proc_slot_t *)sdr_htab_lookup_locked(&_proc_tab, tok, 1);
    if (slot != NULL) {
        slot->hdr.refs++;
        if (out_proc != NULL) *out_proc = slot->hProc;
        if (out_job != NULL) *out_job = slot->hJob;
        ok = 1;
    }
    ReleaseSRWLockExclusive(&_proc_tab.mu);
    return ok;
}

static void sdr_proc_release(int32_t tok, int mark_reaped, int32_t *out_term_sig, DWORD *out_term_exit_code)
{
    uint32_t idx = sdr_handle_idx(tok);
    HANDLE hProcClose = NULL;
    HANDLE hJobClose = NULL;
    AcquireSRWLockExclusive(&_proc_tab.mu);
    if (idx >= _proc_tab.min_idx && idx < _proc_tab.cap) {
        sdr_win_proc_slot_t *slot = (sdr_win_proc_slot_t *)sdr_htab_at(&_proc_tab, idx);
        if (slot->hdr.in_use) {
            if (out_term_sig != NULL) *out_term_sig = slot->term_sig;
            if (out_term_exit_code != NULL) *out_term_exit_code = slot->term_exit_code;
            if (mark_reaped && !slot->hdr.closing) {
                slot->hdr.closing = 1;
                if (slot->hdr.refs > 0u) slot->hdr.refs--; /* drop owner ref */
            }
            if (slot->hdr.refs > 0u) slot->hdr.refs--; /* drop caller ref */
            if (slot->hdr.refs == 0u && slot->hdr.closing) {
                hProcClose = slot->hProc;
                hJobClose = slot->hJob;
                slot->hProc = NULL;
                slot->hJob = NULL;
                slot->term_sig = 0;
                slot->term_exit_code = 0;
                sdr_htab_retire_locked(&slot->hdr);
            }
        }
    }
    ReleaseSRWLockExclusive(&_proc_tab.mu);
    if (hProcClose != NULL) CloseHandle(hProcClose);
    if (hJobClose != NULL) CloseHandle(hJobClose);
}

static volatile LONG64 g_win_pipe_seq = 0;

static int sdr_win_create_overlapped_pipe(
    HANDLE *out_parent,
    HANDLE *out_child,
    int parent_is_write,
    SECURITY_ATTRIBUTES *child_sa,
    int *out_skip_iocp
)
{
    *out_parent = INVALID_HANDLE_VALUE;
    *out_child = INVALID_HANDLE_VALUE;
    if (out_skip_iocp != NULL) *out_skip_iocp = 0;

    DWORD pid = GetCurrentProcessId();
    ULONGLONG tick = GetTickCount64();
    for (int attempt = 0; attempt < 32; attempt++) {
        LONG64 seq = InterlockedIncrement64(&g_win_pipe_seq);
        wchar_t name[128];
        _snwprintf(
            name,
            sizeof(name) / sizeof(name[0]),
            L"\\\\.\\pipe\\sidra-pipe-%lu-%llx-%llx",
            (unsigned long)pid,
            (unsigned long long)tick,
            (unsigned long long)seq
        );
        name[(sizeof(name) / sizeof(name[0])) - 1] = L'\0';

        DWORD open_mode = (parent_is_write ? PIPE_ACCESS_OUTBOUND : PIPE_ACCESS_INBOUND)
            | FILE_FLAG_OVERLAPPED
            | FILE_FLAG_FIRST_PIPE_INSTANCE;
        HANDLE parent = CreateNamedPipeW(
            name,
            open_mode,
            PIPE_TYPE_BYTE | PIPE_READMODE_BYTE | PIPE_WAIT,
            1,
            65536,
            65536,
            0,
            NULL
        );
        if (parent == INVALID_HANDLE_VALUE) {
            if (GetLastError() == ERROR_ACCESS_DENIED || GetLastError() == ERROR_PIPE_BUSY) {
                continue;
            }
            return 0;
        }
        HANDLE child = CreateFileW(
            name,
            parent_is_write ? GENERIC_READ : GENERIC_WRITE,
            0,
            child_sa,
            OPEN_EXISTING,
            FILE_ATTRIBUTE_NORMAL,
            NULL
        );
        if (child == INVALID_HANDLE_VALUE) {
            CloseHandle(parent);
            return 0;
        }
        int skip = SetFileCompletionNotificationModes(
            parent,
            FILE_SKIP_COMPLETION_PORT_ON_SUCCESS | FILE_SKIP_SET_EVENT_ON_HANDLE
        ) ? 1 : 0;
        if (out_skip_iocp != NULL) *out_skip_iocp = skip;
        *out_parent = parent;
        *out_child = child;
        return 1;
    }
    return 0;
}

/* Pipe slot indices start at 3 so 0/1/2 map directly to stdin/stdout/stderr (used by `sidra lsp`) */
static int32_t sdr_pipe_alloc_slot_ex(HANDLE h, int is_write_end, int skip_iocp)
{
    if (sdr_win_pipe_consume_test_alloc_fail()) return -1;
    HANDLE close_ev = CreateEventW(NULL, TRUE, FALSE, NULL);
    if (close_ev == NULL) return -1;
    CONDITION_VARIABLE *rx_cv = (CONDITION_VARIABLE *)malloc(sizeof(CONDITION_VARIABLE));
    if (rx_cv == NULL) {
        CloseHandle(close_ev);
        return -1;
    }
    InitializeConditionVariable(rx_cv);
    void *raw = NULL;
    AcquireSRWLockExclusive(&_pipe_tab.mu);
    int32_t tok = sdr_htab_alloc_locked(&_pipe_tab, &raw);
    if (tok >= 0) {
        sdr_win_pipe_slot_t *s = (sdr_win_pipe_slot_t *)raw;
        s->hPipe = h;
        s->close_ev = close_ev;
        s->rx_cv = rx_cv;
        s->is_write_end = is_write_end ? 1 : 0;
        s->skip_iocp_on_success = skip_iocp ? 1 : 0;
        s->bound_iocp_handle = NULL;
        s->bound_poller_handle = 0;
        s->iocp_reg_gen = 0;
        s->iocp_active = 0;
        s->poll_token = 0;
        s->op_begin_fn = NULL;
        s->op_end_fn = NULL;
        s->nudge_fn = NULL;
        s->pump_fn = NULL;
        s->read_wb_seq = 0;
        s->write_wb_seq = 0;
        s->rx_buf = NULL;
        s->rx_pos = 0;
        s->rx_len = 0;
        s->rx_in_flight = 0;
        s->sync_rx_active = 0;
        s->rx_eof = 0;
        s->rx_err = 0;
        s->cur_rx_op = NULL;
        s->tx_in_flight = 0;
        s->tx_waiters_hint = 0;
        s->cur_tx_op = NULL;
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);
    if (tok < 0) {
        free(rx_cv);
        CloseHandle(close_ev);
    }
    return tok;
}

static HANDLE sdr_pipe_acquire_ex(int32_t tok, int *is_stdio, HANDLE *out_close_ev)
{
    if (is_stdio != NULL) *is_stdio = 0;
    if (out_close_ev != NULL) *out_close_ev = NULL;
    if (tok == 0) {
        static int stdin_bin = 0;
        if (!__atomic_load_n(&stdin_bin, __ATOMIC_ACQUIRE)) {
            int fno = _fileno(stdin);
            if (fno >= 0) (void)_setmode(fno, _O_BINARY);
            __atomic_store_n(&stdin_bin, 1, __ATOMIC_RELEASE);
        }
        if (is_stdio != NULL) *is_stdio = 1;
        return GetStdHandle(STD_INPUT_HANDLE);
    }
    if (tok == 1) {
        static int stdout_bin = 0;
        if (!__atomic_load_n(&stdout_bin, __ATOMIC_ACQUIRE)) {
            int fno = _fileno(stdout);
            if (fno >= 0) (void)_setmode(fno, _O_BINARY);
            __atomic_store_n(&stdout_bin, 1, __ATOMIC_RELEASE);
        }
        if (is_stdio != NULL) *is_stdio = 1;
        return GetStdHandle(STD_OUTPUT_HANDLE);
    }
    if (tok == 2) {
        if (is_stdio != NULL) *is_stdio = 1;
        return GetStdHandle(STD_ERROR_HANDLE);
    }
    if (tok < 3) return INVALID_HANDLE_VALUE;
    AcquireSRWLockExclusive(&_pipe_tab.mu);
    HANDLE h = INVALID_HANDLE_VALUE;
    sdr_win_pipe_slot_t *slot = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, tok, 1);
    if (slot != NULL) {
        slot->hdr.refs++;
        h = slot->hPipe;
        if (out_close_ev != NULL) *out_close_ev = slot->close_ev;
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);
    return h;
}

static HANDLE sdr_pipe_acquire(int32_t tok, int *is_stdio)
{
    return sdr_pipe_acquire_ex(tok, is_stdio, NULL);
}

static void sdr_pipe_release(int32_t tok, int is_stdio)
{
    if (is_stdio) return;
    HANDLE to_close = INVALID_HANDLE_VALUE;
    HANDLE ev_close = NULL;
    CONDITION_VARIABLE *cv_free = NULL;
    unsigned char *rx_free = NULL;
    void *raw = NULL;
    AcquireSRWLockExclusive(&_pipe_tab.mu);
    if (sdr_htab_drop_ref_locked(&_pipe_tab, tok, &raw)) {
        sdr_win_pipe_slot_t *slot = (sdr_win_pipe_slot_t *)raw;
        to_close = slot->hPipe;
        ev_close = slot->close_ev;
        cv_free = slot->rx_cv;
        rx_free = slot->rx_buf;
        slot->hPipe = INVALID_HANDLE_VALUE;
        slot->close_ev = NULL;
        slot->rx_cv = NULL;
        slot->rx_buf = NULL;
        slot->rx_pos = 0;
        slot->rx_len = 0;
        slot->bound_iocp_handle = NULL;
        slot->bound_poller_handle = 0;
        slot->iocp_reg_gen = 0;
        slot->iocp_active = 0;
        slot->op_begin_fn = NULL;
        slot->op_end_fn = NULL;
        slot->nudge_fn = NULL;
        slot->pump_fn = NULL;
        slot->read_wb_seq = 0;
        slot->write_wb_seq = 0;
        slot->tx_waiters_hint = 0;
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);
    free(rx_free);
    free(cv_free);
    if (ev_close != NULL) CloseHandle(ev_close);
    if (to_close != INVALID_HANDLE_VALUE && to_close != NULL) {
        CloseHandle(to_close);
    }
}

static void sdr_win_pipe_op_drop_refs_locked(
    sdr_win_pipe_op_t *op,
    int count,
    unsigned char **out_buf_free,
    int *out_do_free
)
{
    *out_buf_free = NULL;
    *out_do_free = 0;
    op->completed = 1;
    *out_buf_free = op->buf;
    op->buf = NULL;
    op->refs -= count;
    if (op->refs <= 0) {
        *out_do_free = 1;
    }
}

static void sdr_win_pipe_op_unref(sdr_win_pipe_op_t *op)
{
    if (op == NULL) return;
    int do_free = 0;
    unsigned char *buf_free = NULL;
    AcquireSRWLockExclusive(&_pipe_tab.mu);
    op->refs--;
    if (op->refs <= 0) {
        buf_free = op->buf;
        op->buf = NULL;
        do_free = 1;
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);
    if (do_free) {
        free(buf_free);
        free(op);
    }
}

int64_t sdr_proc_win_ov_pipe_tok(const OVERLAPPED *ov)
{
    if (ov == NULL) return 0;
    const sdr_win_pipe_op_t *op = (const sdr_win_pipe_op_t *)(const void *)ov;
    return (int64_t)op->pipe_tok;
}

/* Windows CommandLineToArgvW quoting rules */
static int sdr_wbuf_append_arg(sdr_wbuf_t *b, const wchar_t *arg)
{
    int need_quote = (arg[0] == L'\0');
    for (const wchar_t *p = arg; *p != L'\0'; p++) {
        if (*p == L' ' || *p == L'\t' || *p == L'"' || *p == L'\n' || *p == L'\v') {
            need_quote = 1;
            break;
        }
    }
    if (!need_quote) {
        for (const wchar_t *p = arg; *p != L'\0'; p++) {
            if (sdr_wbuf_push(b, *p) != 0) return -1;
        }
        return 0;
    }
    if (sdr_wbuf_push(b, L'"') != 0) return -1;
    size_t bs = 0;
    for (const wchar_t *p = arg; *p != L'\0'; p++) {
        if (*p == L'\\') {
            bs++;
        } else if (*p == L'"') {
            for (size_t k = 0; k < bs * 2u + 1u; k++) {
                if (sdr_wbuf_push(b, L'\\') != 0) return -1;
            }
            if (sdr_wbuf_push(b, L'"') != 0) return -1;
            bs = 0;
        } else {
            for (size_t k = 0; k < bs; k++) {
                if (sdr_wbuf_push(b, L'\\') != 0) return -1;
            }
            bs = 0;
            if (sdr_wbuf_push(b, *p) != 0) return -1;
        }
    }
    for (size_t k = 0; k < bs * 2u; k++) {
        if (sdr_wbuf_push(b, L'\\') != 0) return -1;
    }
    return sdr_wbuf_push(b, L'"');
}

static int sdr_wenv_key_matches(const wchar_t *entry, const wchar_t *ov)
{
    const wchar_t *eq = wcschr(ov, L'=');
    if (eq == NULL) return 0;
    size_t klen = (size_t)(eq - ov);
    return _wcsnicmp(entry, ov, klen) == 0 && entry[klen] == L'=';
}

/* Returns 0 on success (*out_env == NULL means inherit host env), -1 on error (never silently inherit). */
static int sdr_build_win_env_block(int32_t env_mode, const void *env_blob, int32_t envc, wchar_t **out_env)
{
    *out_env = NULL;
    if (env_mode == 0 || (env_mode == 1 && envc <= 0)) return 0;

    wchar_t **ov_w = NULL;
    int32_t n_ov = (envc > 0) ? envc : 0;
    if (n_ov > 0) {
        if (env_blob == NULL) return -1;
        ov_w = (wchar_t **)calloc((size_t)n_ov, sizeof(wchar_t *));
        if (ov_w == NULL) return -1;
        const char *p = (const char *)env_blob;
        for (int32_t i = 0; i < n_ov; i++) {
            ov_w[i] = sdr_utf8_to_wide(p);
            p += strlen(p) + 1;
            if (ov_w[i] == NULL) {
                for (int32_t k = 0; k < i; k++) free(ov_w[k]);
                free(ov_w);
                return -1;
            }
        }
    }

    sdr_wbuf_t out = {NULL, 0, 0};
    if (env_mode == 1) {
        LPWCH cur_env = GetEnvironmentStringsW();
        if (cur_env == NULL) goto fail_env;
        for (const wchar_t *e = cur_env; *e != L'\0'; e += wcslen(e) + 1u) {
            int overridden = 0;
            for (int32_t i = 0; i < n_ov; i++) {
                if (sdr_wenv_key_matches(e, ov_w[i])) {
                    overridden = 1;
                    break;
                }
            }
            if (!overridden) {
                for (const wchar_t *q = e; *q != L'\0'; q++) {
                    if (sdr_wbuf_push(&out, *q) != 0) {
                        FreeEnvironmentStringsW(cur_env);
                        goto fail_env;
                    }
                }
                if (sdr_wbuf_push(&out, L'\0') != 0) {
                    FreeEnvironmentStringsW(cur_env);
                    goto fail_env;
                }
            }
        }
        FreeEnvironmentStringsW(cur_env);
    }

    for (int32_t i = 0; i < n_ov; i++) {
        int shadowed = 0;
        for (int32_t j = i + 1; j < n_ov; j++) {
            if (sdr_wenv_key_matches(ov_w[i], ov_w[j])) {
                shadowed = 1;
                break;
            }
        }
        if (!shadowed) {
            for (const wchar_t *q = ov_w[i]; *q != L'\0'; q++) {
                if (sdr_wbuf_push(&out, *q) != 0) goto fail_env;
            }
            if (sdr_wbuf_push(&out, L'\0') != 0) goto fail_env;
        }
    }
    if (sdr_wbuf_push(&out, L'\0') != 0) goto fail_env;
    if (out.len == 1 && sdr_wbuf_push(&out, L'\0') != 0) goto fail_env;

    for (int32_t i = 0; i < n_ov; i++) free(ov_w[i]);
    free(ov_w);
    *out_env = out.buf;
    return 0;

fail_env:
    free(out.buf);
    for (int32_t i = 0; i < n_ov; i++) free(ov_w[i]);
    free(ov_w);
    return -1;
}

/* Prepare a child stdio handle for PROC_THREAD_ATTRIBUTE_HANDLE_LIST.
 * If a valid host handle is not marked inheritable, create a temporary inheritable duplicate
 * (stored in *dup_out for closing after CreateProcessW) so redirected host streams are never dropped.
 */
static int sdr_prepare_inherit_handle(HANDLE *h_inout, HANDLE *dup_out, HANDLE *list, DWORD *count)
{
    *dup_out = INVALID_HANDLE_VALUE;
    HANDLE h = *h_inout;
    if (h == NULL || h == INVALID_HANDLE_VALUE) return 0;
    DWORD flags = 0;
    if (!GetHandleInformation(h, &flags)) return -1;
    if (!(flags & HANDLE_FLAG_INHERIT)) {
        HANDLE dup = INVALID_HANDLE_VALUE;
        if (!DuplicateHandle(
                GetCurrentProcess(), h, GetCurrentProcess(), &dup,
                0, TRUE, DUPLICATE_SAME_ACCESS)) {
            return -1;
        }
        *dup_out = dup;
        *h_inout = dup;
        h = dup;
    }
    for (DWORD i = 0; i < *count; i++) {
        if (list[i] == h) return 0;
    }
    if (*count < 3u) {
        list[(*count)++] = h;
    }
    return 0;
}

int32_t sdr_proc_spawn(
    const char *program,
    const void *arg_blob,
    int32_t argc,
    const char *cwd,
    int32_t env_mode,
    const void *env_blob,
    int32_t envc,
    int32_t stdio_packed,
    int32_t own_group,
    void *out_ints
)
{
    if (program == NULL || program[0] == '\0' || argc < 1 || arg_blob == NULL || out_ints == NULL) {
        return -1;
    }

    int stdin_mode = stdio_packed & 3;
    int stdout_mode = (stdio_packed >> 2) & 3;
    int stderr_mode = (stdio_packed >> 4) & 3;

    /* Build Win32 command line from arg_blob (argv[0] = program) */
    sdr_wbuf_t cmdline = {NULL, 0, 0};
    {
        const char *p = (const char *)arg_blob;
        for (int32_t i = 0; i < argc; i++) {
            if (i > 0 && sdr_wbuf_push(&cmdline, L' ') != 0) {
                free(cmdline.buf);
                return -1;
            }
            wchar_t *warg = sdr_utf8_to_wide(p);
            p += strlen(p) + 1;
            if (warg == NULL || sdr_wbuf_append_arg(&cmdline, warg) != 0) {
                free(warg);
                free(cmdline.buf);
                return -1;
            }
            free(warg);
        }
    }

    wchar_t *wcwd = NULL;
    if (cwd != NULL && cwd[0] != '\0') {
        wcwd = sdr_utf8_to_wide(cwd);
        if (wcwd == NULL) {
            free(cmdline.buf);
            return -1;
        }
    }

    wchar_t *wenv = NULL;
    if (sdr_build_win_env_block(env_mode, env_blob, envc, &wenv) != 0) {
        free(cmdline.buf);
        free(wcwd);
        return -1;
    }

    HANDLE in_r = INVALID_HANDLE_VALUE, in_w = INVALID_HANDLE_VALUE;
    HANDLE out_r = INVALID_HANDLE_VALUE, out_w = INVALID_HANDLE_VALUE;
    HANDLE err_r = INVALID_HANDLE_VALUE, err_w = INVALID_HANDLE_VALUE;
    int in_skip = 0, out_skip = 0, err_skip = 0;
    HANDLE nul_r = INVALID_HANDLE_VALUE, nul_w = INVALID_HANDLE_VALUE;
    HANDLE dup_std[3] = { INVALID_HANDLE_VALUE, INVALID_HANDLE_VALUE, INVALID_HANDLE_VALUE };
    LPPROC_THREAD_ATTRIBUTE_LIST attr_list = NULL;
    int attr_inited = 0;

    SECURITY_ATTRIBUTES sa;
    sa.nLength = sizeof(sa);
    sa.lpSecurityDescriptor = NULL;
    sa.bInheritHandle = TRUE;

    AcquireSRWLockExclusive(&_spawn_inherit_mu);

    if (stdin_mode == 2) {
        if (!sdr_win_create_overlapped_pipe(&in_w, &in_r, 1, &sa, &in_skip)) goto fail_spawn;
    } else if (stdin_mode == 1) {
        nul_r = CreateFileW(L"NUL", GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE, &sa, OPEN_EXISTING, 0, NULL);
        if (nul_r == INVALID_HANDLE_VALUE) goto fail_spawn;
    }

    if (stdout_mode == 2) {
        if (!sdr_win_create_overlapped_pipe(&out_r, &out_w, 0, &sa, &out_skip)) goto fail_spawn;
    }
    if (stderr_mode == 2) {
        if (!sdr_win_create_overlapped_pipe(&err_r, &err_w, 0, &sa, &err_skip)) goto fail_spawn;
    }
    if (stdout_mode == 1 || stderr_mode == 1) {
        nul_w = CreateFileW(L"NUL", GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE, &sa, OPEN_EXISTING, 0, NULL);
        if (nul_w == INVALID_HANDLE_VALUE) goto fail_spawn;
    }

    STARTUPINFOEXW siex;
    memset(&siex, 0, sizeof(siex));
    siex.StartupInfo.cb = sizeof(siex);
    siex.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
    siex.StartupInfo.hStdInput  = (stdin_mode == 2) ? in_r : (stdin_mode == 1 ? nul_r : GetStdHandle(STD_INPUT_HANDLE));
    siex.StartupInfo.hStdOutput = (stdout_mode == 2) ? out_w : (stdout_mode == 1 ? nul_w : GetStdHandle(STD_OUTPUT_HANDLE));
    siex.StartupInfo.hStdError  = (stderr_mode == 2) ? err_w : (stderr_mode == 1 ? nul_w : GetStdHandle(STD_ERROR_HANDLE));

    /* Restrict inheritance strictly to the child's stdio handles via PROC_THREAD_ATTRIBUTE_HANDLE_LIST */
    HANDLE inherit_list[3];
    DWORD inherit_count = 0;
    if (sdr_prepare_inherit_handle(&siex.StartupInfo.hStdInput,  &dup_std[0], inherit_list, &inherit_count) != 0) goto fail_spawn;
    if (sdr_prepare_inherit_handle(&siex.StartupInfo.hStdOutput, &dup_std[1], inherit_list, &inherit_count) != 0) goto fail_spawn;
    if (sdr_prepare_inherit_handle(&siex.StartupInfo.hStdError,  &dup_std[2], inherit_list, &inherit_count) != 0) goto fail_spawn;

    BOOL inherit_flag = FALSE;
    DWORD flags = CREATE_UNICODE_ENVIRONMENT | CREATE_SUSPENDED;
    if (own_group != 0) flags |= CREATE_NEW_PROCESS_GROUP;

    if (inherit_count > 0) {
        SIZE_T attr_sz = 0;
        (void)InitializeProcThreadAttributeList(NULL, 1, 0, &attr_sz);
        if (attr_sz == 0) goto fail_spawn;
        attr_list = (LPPROC_THREAD_ATTRIBUTE_LIST)malloc(attr_sz);
        if (attr_list == NULL) goto fail_spawn;
        if (!InitializeProcThreadAttributeList(attr_list, 1, 0, &attr_sz)) goto fail_spawn;
        attr_inited = 1;
        if (!UpdateProcThreadAttribute(
                attr_list, 0, PROC_THREAD_ATTRIBUTE_HANDLE_LIST,
                inherit_list, (SIZE_T)inherit_count * sizeof(HANDLE), NULL, NULL)) {
            goto fail_spawn;
        }
        siex.lpAttributeList = attr_list;
        inherit_flag = TRUE;
        flags |= EXTENDED_STARTUPINFO_PRESENT;
    }

    PROCESS_INFORMATION pi;
    memset(&pi, 0, sizeof(pi));
    BOOL ok = CreateProcessW(
        NULL, cmdline.buf, NULL, NULL, inherit_flag, flags,
        (LPVOID)wenv, wcwd, &siex.StartupInfo, &pi);

    /* Close child-side handles & attribute list immediately before releasing spawn lock */
    if (attr_inited) DeleteProcThreadAttributeList(attr_list);
    free(attr_list);
    attr_list = NULL;
    attr_inited = 0;
    if (in_r != INVALID_HANDLE_VALUE) { CloseHandle(in_r); in_r = INVALID_HANDLE_VALUE; }
    if (out_w != INVALID_HANDLE_VALUE) { CloseHandle(out_w); out_w = INVALID_HANDLE_VALUE; }
    if (err_w != INVALID_HANDLE_VALUE) { CloseHandle(err_w); err_w = INVALID_HANDLE_VALUE; }
    if (nul_r != INVALID_HANDLE_VALUE) { CloseHandle(nul_r); nul_r = INVALID_HANDLE_VALUE; }
    if (nul_w != INVALID_HANDLE_VALUE) { CloseHandle(nul_w); nul_w = INVALID_HANDLE_VALUE; }
    for (int k = 0; k < 3; k++) {
        if (dup_std[k] != INVALID_HANDLE_VALUE) { CloseHandle(dup_std[k]); dup_std[k] = INVALID_HANDLE_VALUE; }
    }

    ReleaseSRWLockExclusive(&_spawn_inherit_mu);

    free(cmdline.buf);
    free(wcwd);
    free(wenv);

    if (!ok) {
        if (in_w != INVALID_HANDLE_VALUE) CloseHandle(in_w);
        if (out_r != INVALID_HANDLE_VALUE) CloseHandle(out_r);
        if (err_r != INVALID_HANDLE_VALUE) CloseHandle(err_r);
        return -1;
    }

    /* Set up Job Object (for own_group) and allocate all table slots BEFORE resuming child */
    HANDLE hJob = NULL;
    int32_t proc_id = -1;
    int32_t in_fd = -1, out_fd = -1, err_fd = -1;

    if (own_group != 0) {
        hJob = CreateJobObjectW(NULL, NULL);
        if (hJob == NULL) goto fail_after_create;
        JOBOBJECT_EXTENDED_LIMIT_INFORMATION jeli;
        memset(&jeli, 0, sizeof(jeli));
        jeli.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
        if (!SetInformationJobObject(hJob, JobObjectExtendedLimitInformation, &jeli, sizeof(jeli))) {
            goto fail_after_create;
        }
        if (!AssignProcessToJobObject(hJob, pi.hProcess)) {
            goto fail_after_create;
        }
    }

    proc_id = sdr_proc_alloc_slot(pi.hProcess, hJob);
    if (proc_id < 0) goto fail_after_create;

    if (in_w != INVALID_HANDLE_VALUE) {
        in_fd = sdr_pipe_alloc_slot_ex(in_w, 1, in_skip);
        if (in_fd < 0) goto fail_after_create;
        in_w = INVALID_HANDLE_VALUE; /* owned by pipe table */
    }
    if (out_r != INVALID_HANDLE_VALUE) {
        out_fd = sdr_pipe_alloc_slot_ex(out_r, 0, out_skip);
        if (out_fd < 0) goto fail_after_create;
        out_r = INVALID_HANDLE_VALUE;
    }
    if (err_r != INVALID_HANDLE_VALUE) {
        err_fd = sdr_pipe_alloc_slot_ex(err_r, 0, err_skip);
        if (err_fd < 0) goto fail_after_create;
        err_r = INVALID_HANDLE_VALUE;
    }

    if (ResumeThread(pi.hThread) == (DWORD)-1) {
        goto fail_after_create;
    }
    CloseHandle(pi.hThread);

    int32_t *out = (int32_t *)out_ints;
    out[0] = proc_id;
    out[1] = in_fd;
    out[2] = out_fd;
    out[3] = err_fd;
    return 0;

fail_after_create:
    if (in_fd >= 0) (void)sdr_pipe_close(in_fd);
    if (out_fd >= 0) (void)sdr_pipe_close(out_fd);
    if (err_fd >= 0) (void)sdr_pipe_close(err_fd);
    if (in_w != INVALID_HANDLE_VALUE) CloseHandle(in_w);
    if (out_r != INVALID_HANDLE_VALUE) CloseHandle(out_r);
    if (err_r != INVALID_HANDLE_VALUE) CloseHandle(err_r);
    if (proc_id > 0) sdr_proc_discard_slot(proc_id);
    if (hJob != NULL) {
        (void)TerminateJobObject(hJob, 1u);
        CloseHandle(hJob);
    }
    (void)TerminateProcess(pi.hProcess, 1u);
    (void)WaitForSingleObject(pi.hProcess, 5000u);
    CloseHandle(pi.hThread);
    CloseHandle(pi.hProcess);
    return -1;

fail_spawn:
    if (attr_inited) DeleteProcThreadAttributeList(attr_list);
    free(attr_list);
    if (in_r != INVALID_HANDLE_VALUE) CloseHandle(in_r);
    if (in_w != INVALID_HANDLE_VALUE) CloseHandle(in_w);
    if (out_r != INVALID_HANDLE_VALUE) CloseHandle(out_r);
    if (out_w != INVALID_HANDLE_VALUE) CloseHandle(out_w);
    if (err_r != INVALID_HANDLE_VALUE) CloseHandle(err_r);
    if (err_w != INVALID_HANDLE_VALUE) CloseHandle(err_w);
    if (nul_r != INVALID_HANDLE_VALUE) CloseHandle(nul_r);
    if (nul_w != INVALID_HANDLE_VALUE) CloseHandle(nul_w);
    for (int k = 0; k < 3; k++) {
        if (dup_std[k] != INVALID_HANDLE_VALUE) CloseHandle(dup_std[k]);
    }
    ReleaseSRWLockExclusive(&_spawn_inherit_mu);
    free(cmdline.buf);
    free(wcwd);
    free(wenv);
    return -1;
}

static int64_t sdr_proc_wait_ms_impl(int32_t pid, DWORD timeout_ms)
{
    HANDLE hProc = NULL;
    if (!sdr_proc_acquire(pid, &hProc, NULL) || hProc == NULL) return -1;

    DWORD w = WaitForSingleObject(hProc, timeout_ms);
    if (w == WAIT_TIMEOUT) {
        sdr_proc_release(pid, 0, NULL, NULL);
        return 0;
    }
    if (w != WAIT_OBJECT_0) {
        sdr_proc_release(pid, 0, NULL, NULL);
        return -1;
    }

    DWORD code = 0;
    (void)GetExitCodeProcess(hProc, &code);
    int32_t term_sig = 0;
    DWORD term_exit_code = 0;
    sdr_proc_release(pid, 1, &term_sig, &term_exit_code);
    /* Only report Signaled if the process actually terminated with our sentinel exit code */
    if (term_sig != 0 && code == term_exit_code) {
        return (2LL << 32) | (int64_t)(uint32_t)term_sig;
    }
    return (1LL << 32) | (int64_t)(uint32_t)code;
}

int64_t sdr_proc_wait(int32_t pid, int32_t nohang)
{
    return sdr_proc_wait_ms_impl(pid, nohang != 0 ? 0 : INFINITE);
}

int64_t sdr_proc_wait_timeout(int32_t pid, int32_t timeout_ms)
{
    DWORD ms = (timeout_ms <= 0) ? 0 : (DWORD)timeout_ms;
    return sdr_proc_wait_ms_impl(pid, ms);
}

int32_t sdr_proc_signal(int32_t pid, int32_t sig_kind, int32_t own_group)
{
    if (pid <= 0) return 0;

    int32_t sig_num = (sig_kind == 1) ? 9 : ((sig_kind == 2) ? 2 : 15);
    /* Distinct sentinel exit code so natural exits (e.g. Exited(7)) are never misclassified as Signaled */
    UINT exit_code = 0x80000000u | (UINT)sig_num;

    int32_t rc = 0;
    AcquireSRWLockExclusive(&_proc_tab.mu);
    sdr_win_proc_slot_t *slot = (sdr_win_proc_slot_t *)sdr_htab_lookup_locked(&_proc_tab, pid, 1);
    if (slot != NULL) {
        HANDLE hProc = slot->hProc;
        HANDLE hJob = slot->hJob;
        if (hProc != NULL) {
            if (own_group != 0 && hJob != NULL) {
                /* Group mode: always terminate the Job Object; failure must return -1 even if leader exited */
                if (TerminateJobObject(hJob, exit_code)) {
                    if (slot->term_sig == 0) {
                        slot->term_sig = sig_num;
                        slot->term_exit_code = (DWORD)exit_code;
                    }
                    rc = 0;
                } else {
                    rc = -1;
                }
            } else if (WaitForSingleObject(hProc, 0) == WAIT_OBJECT_0) {
                /* Non-group mode: process already exited naturally; preserve its Exited(code) status */
                rc = 0;
            } else if (TerminateProcess(hProc, exit_code)) {
                if (slot->term_sig == 0) {
                    slot->term_sig = sig_num;
                    slot->term_exit_code = (DWORD)exit_code;
                }
                rc = 0;
            } else {
                DWORD exit_cur = 0;
                rc = (GetExitCodeProcess(hProc, &exit_cur) && exit_cur != STILL_ACTIVE) ? 0 : -1;
            }
        }
    }
    ReleaseSRWLockExclusive(&_proc_tab.mu);
    return rc;
}

static int32_t sdr_win_overlapped_read_sync(HANDLE h, HANDLE close_ev, void *buf, int32_t cap)
{
    HANDLE ev = CreateEventW(NULL, TRUE, FALSE, NULL);
    if (ev == NULL) return -1;
    OVERLAPPED ov;
    memset(&ov, 0, sizeof(ov));
    /* Setting LSB of hEvent suppresses IOCP completion posting for this synchronous call */
    ov.hEvent = (HANDLE)((uintptr_t)ev | (uintptr_t)1u);
    DWORD n = 0;
    int32_t rc = -1;
    if (ReadFile(h, buf, (DWORD)cap, &n, &ov)) {
        rc = (int32_t)n;
    } else {
        DWORD err = GetLastError();
        if (err == ERROR_IO_PENDING) {
            HANDLE hs[2] = { ev, close_ev };
            DWORD nh = (close_ev != NULL) ? 2u : 1u;
            DWORD w = WaitForMultipleObjects(nh, hs, FALSE, INFINITE);
            if (w == WAIT_OBJECT_0) {
                if (GetOverlappedResult(h, &ov, &n, TRUE)) {
                    rc = (int32_t)n;
                } else {
                    DWORD oerr = GetLastError();
                    if (oerr == ERROR_BROKEN_PIPE || oerr == ERROR_HANDLE_EOF) rc = 0;
                }
            } else {
                (void)CancelIoEx(h, &ov);
                (void)GetOverlappedResult(h, &ov, &n, TRUE);
                rc = -1;
            }
        } else if (err == ERROR_BROKEN_PIPE || err == ERROR_HANDLE_EOF) {
            rc = 0;
        }
    }
    CloseHandle(ev);
    return rc;
}

static int32_t sdr_win_overlapped_write_sync(HANDLE h, HANDLE close_ev, const void *buf, int32_t len)
{
    HANDLE ev = CreateEventW(NULL, TRUE, FALSE, NULL);
    if (ev == NULL) return -1;
    const unsigned char *p = (const unsigned char *)buf;
    int32_t rem = len;
    int32_t rc = len;
    while (rem > 0) {
        ResetEvent(ev);
        OVERLAPPED ov;
        memset(&ov, 0, sizeof(ov));
        ov.hEvent = (HANDLE)((uintptr_t)ev | (uintptr_t)1u);
        DWORD written = 0;
        if (!WriteFile(h, p, (DWORD)rem, &written, &ov)) {
            DWORD err = GetLastError();
            if (err == ERROR_IO_PENDING) {
                HANDLE hs[2] = { ev, close_ev };
                DWORD nh = (close_ev != NULL) ? 2u : 1u;
                DWORD w = WaitForMultipleObjects(nh, hs, FALSE, INFINITE);
                if (w != WAIT_OBJECT_0 || !GetOverlappedResult(h, &ov, &written, TRUE)) {
                    if (w != WAIT_OBJECT_0) {
                        (void)CancelIoEx(h, &ov);
                        (void)GetOverlappedResult(h, &ov, &written, TRUE);
                    }
                    rc = -1;
                    break;
                }
            } else {
                rc = -1;
                break;
            }
        }
        if (written == 0) {
            rc = -1;
            break;
        }
        p += written;
        rem -= (int32_t)written;
    }
    CloseHandle(ev);
    return rc;
}

int32_t sdr_pipe_read(int32_t fd, void *buf, int32_t cap)
{
    if (fd < 0 || buf == NULL || cap <= 0) return -1;
    int is_stdio = 0;
    HANDLE close_ev = NULL;
    HANDLE h = sdr_pipe_acquire_ex(fd, &is_stdio, &close_ev);
    if (h == INVALID_HANDLE_VALUE || h == NULL) return -1;
    int32_t rc = -1;
    if (is_stdio) {
        DWORD n = 0;
        if (ReadFile(h, buf, (DWORD)cap, &n, NULL)) {
            rc = (int32_t)n;
        } else {
            DWORD err = GetLastError();
            if (err == ERROR_BROKEN_PIPE || err == ERROR_HANDLE_EOF) rc = 0;
        }
    } else {
        /* Drain staged bytes / EOF / error; mutually exclude Poller pre-reads and other
         * sync readers via `sync_rx_active` (fixes R3-4). If an IOCP async read is in flight,
         * cancel it (refcounted), pump ONLY this pipe's completion from its bound IOCP
         * (saving unrelated packets in the Poller's deferred queue, fixes R3-5), wait on
         * the stable heap `rx_cv`, and nudge any active Poller after consuming/releasing. */
        int done = 0;
        int claimed_sync = 0;
        int saw_async_cancel = 0;
        int64_t nudge_poller = 0;
        sdr_win_pipe_nudge_fn nudge_fn = NULL;
        unsigned char *to_free = NULL;
        for (;;) {
            sdr_win_pipe_op_t *cancel_op = NULL;
            int64_t bound_poller = 0;
            sdr_win_pipe_pump_fn pump_fn = NULL;
            CONDITION_VARIABLE *wait_cv = NULL;
            int need_wait = 0;
            AcquireSRWLockExclusive(&_pipe_tab.mu);
            sdr_win_pipe_slot_t *slot = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, fd, 1);
            if (slot == NULL) {
                rc = -1;
                done = 1;
            } else if (slot->rx_pos < slot->rx_len) {
                uint32_t avail = slot->rx_len - slot->rx_pos;
                uint32_t take = ((uint32_t)cap < avail) ? (uint32_t)cap : avail;
                memcpy(buf, slot->rx_buf + slot->rx_pos, take);
                slot->rx_pos += take;
                if (slot->rx_pos >= slot->rx_len) {
                    to_free = slot->rx_buf;
                    slot->rx_buf = NULL;
                    slot->rx_pos = 0;
                    slot->rx_len = 0;
                }
                if (slot->iocp_active && !slot->hdr.closing) {
                    nudge_poller = slot->bound_poller_handle;
                    nudge_fn = slot->nudge_fn;
                }
                rc = (int32_t)take;
                done = 1;
            } else if (slot->rx_eof) {
                if (slot->iocp_active && !slot->hdr.closing && saw_async_cancel) {
                    nudge_poller = slot->bound_poller_handle;
                    nudge_fn = slot->nudge_fn;
                }
                rc = 0;
                done = 1;
            } else if (slot->rx_err != 0) {
                rc = -1;
                slot->rx_err = 0;
                if (slot->iocp_active && !slot->hdr.closing && saw_async_cancel) {
                    nudge_poller = slot->bound_poller_handle;
                    nudge_fn = slot->nudge_fn;
                }
                done = 1;
            } else if (slot->rx_in_flight) {
                bound_poller = slot->bound_poller_handle;
                pump_fn = slot->pump_fn;
                wait_cv = slot->rx_cv;
                if (slot->cur_rx_op != NULL) {
                    cancel_op = slot->cur_rx_op;
                    cancel_op->refs++;
                }
                saw_async_cancel = 1;
                need_wait = 1;
            } else if (slot->sync_rx_active) {
                wait_cv = slot->rx_cv;
                need_wait = 1;
            } else {
                /* Atomically claim read-end ownership BEFORE releasing _pipe_tab.mu (fixes R3-4) */
                slot->sync_rx_active = 1;
                claimed_sync = 1;
            }
            ReleaseSRWLockExclusive(&_pipe_tab.mu);
            if (done || !need_wait) break;

            if (cancel_op != NULL) {
                (void)CancelIoEx(h, &cancel_op->ov);
                sdr_win_pipe_op_unref(cancel_op);
            }
            int pumped = 0;
            if (pump_fn != NULL && bound_poller > 0) {
                pumped = pump_fn(bound_poller, (int64_t)fd, 5u);
            }
            if (pumped <= 0 && wait_cv != NULL) {
                AcquireSRWLockExclusive(&_pipe_tab.mu);
                sdr_win_pipe_slot_t *s2 = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, fd, 1);
                if (s2 != NULL && (s2->rx_in_flight || s2->sync_rx_active)
                    && s2->rx_pos >= s2->rx_len && !s2->rx_eof && s2->rx_err == 0) {
                    (void)SleepConditionVariableSRW(wait_cv, &_pipe_tab.mu, 10u, 0);
                }
                ReleaseSRWLockExclusive(&_pipe_tab.mu);
            }
        }
        free(to_free);
        if (claimed_sync) {
            LONG sync_delay = InterlockedCompareExchange(&g_win_pipe_test_sync_read_delay_ms, 0, 0);
            if (sync_delay > 0) Sleep((DWORD)sync_delay);
            rc = sdr_win_overlapped_read_sync(h, close_ev, buf, cap);
            AcquireSRWLockExclusive(&_pipe_tab.mu);
            sdr_win_pipe_slot_t *s3 = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, fd, 0);
            if (s3 != NULL) {
                s3->sync_rx_active = 0;
                if (s3->rx_cv != NULL) WakeAllConditionVariable(s3->rx_cv);
                if (s3->iocp_active && !s3->hdr.closing) {
                    nudge_poller = s3->bound_poller_handle;
                    nudge_fn = s3->nudge_fn;
                }
            }
            ReleaseSRWLockExclusive(&_pipe_tab.mu);
        }
        if (nudge_fn != NULL && nudge_poller > 0) {
            nudge_fn(nudge_poller);
        }
    }
    sdr_pipe_release(fd, is_stdio);
    return rc;
}

int32_t sdr_pipe_write(int32_t fd, const void *buf, int32_t len)
{
    if (fd < 0) return -1;
    if (buf == NULL || len <= 0) return 0;
    int is_stdio = 0;
    HANDLE close_ev = NULL;
    HANDLE h = sdr_pipe_acquire_ex(fd, &is_stdio, &close_ev);
    if (h == INVALID_HANDLE_VALUE || h == NULL) return -1;
    int32_t rc = -1;
    if (is_stdio) {
        const unsigned char *p = (const unsigned char *)buf;
        int32_t rem = len;
        rc = len;
        while (rem > 0) {
            DWORD written = 0;
            if (!WriteFile(h, p, (DWORD)rem, &written, NULL) || written == 0) {
                rc = -1;
                break;
            }
            p += written;
            rem -= (int32_t)written;
        }
    } else {
        rc = sdr_win_overlapped_write_sync(h, close_ev, buf, len);
    }
    sdr_pipe_release(fd, is_stdio);
    return rc;
}

/* Non-blocking read attempt using an overlapped event with LSB=1 (suppresses IOCP).
 * If a concurrent reader races after PeekNamedPipe and ReadFile returns ERROR_IO_PENDING,
 * cancels the IRP immediately and waits via GetOverlappedResult(..., TRUE) for the
 * cancelled IRP to complete so the stack OVERLAPPED is safe to release. */
static int32_t sdr_win_overlapped_read_nonblock(HANDLE h, void *buf, int32_t want)
{
    HANDLE ev = CreateEventW(NULL, TRUE, FALSE, NULL);
    if (ev == NULL) return SDR_IO_ERR_GENERIC;
    OVERLAPPED ov;
    memset(&ov, 0, sizeof(ov));
    ov.hEvent = (HANDLE)((uintptr_t)ev | (uintptr_t)1u);
    DWORD n = 0;
    int32_t rc = SDR_IO_ERR_GENERIC;
    if (ReadFile(h, buf, (DWORD)want, &n, &ov)) {
        rc = (int32_t)n;
    } else {
        DWORD err = GetLastError();
        if (err == ERROR_IO_PENDING) {
            (void)CancelIoEx(h, &ov);
            if (GetOverlappedResult(h, &ov, &n, TRUE)) {
                rc = (int32_t)n;
            } else {
                DWORD oerr = GetLastError();
                if (oerr == ERROR_OPERATION_ABORTED) rc = SDR_IO_WOULDBLOCK;
                else if (oerr == ERROR_BROKEN_PIPE || oerr == ERROR_HANDLE_EOF) rc = 0;
                else rc = sdr_io_err_from_win32(oerr);
            }
        } else if (err == ERROR_BROKEN_PIPE || err == ERROR_HANDLE_EOF) {
            rc = 0;
        } else {
            rc = sdr_io_err_from_win32(err);
        }
    }
    CloseHandle(ev);
    return rc;
}

static void sdr_win_pipe_notify_write_ready(int32_t fd, int64_t poller_handle, sdr_win_pipe_nudge_fn nudge_fn)
{
    sdr_proc_fiber_close_fn hook = __atomic_load_n(&_sdr_proc_fiber_close_hook, __ATOMIC_ACQUIRE);
    if (hook != NULL) {
        hook(SDR_POLL_SRC_PIPE_HANDLE, (int64_t)fd, 1);
    }
    if (nudge_fn != NULL && poller_handle > 0) {
        nudge_fn(poller_handle);
    }
}

int32_t sdr_pipe_try_read(int32_t fd, void *buf, int32_t cap)
{
    if (buf == NULL || cap < 0) return SDR_IO_INVALID_ARG;
    if (cap == 0) return 0;
    if (fd < 3) return SDR_IO_INVALID_ARG;

    HANDLE h = INVALID_HANDLE_VALUE;
    int iocp_active = 0;
    int skip_iocp = 0;
    int64_t poller_handle = 0;
    int64_t poll_token = 0;
    uint64_t reg_gen = 0;
    sdr_win_pipe_op_begin_fn begin_fn = NULL;
    sdr_win_pipe_op_end_fn end_fn = NULL;
    sdr_win_pipe_nudge_fn nudge_fn = NULL;
    unsigned char *to_free = NULL;

    AcquireSRWLockExclusive(&_pipe_tab.mu);
    sdr_win_pipe_slot_t *slot = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, fd, 1);
    if (slot == NULL) {
        ReleaseSRWLockExclusive(&_pipe_tab.mu);
        return SDR_IO_CLOSED;
    }
    if (slot->rx_pos < slot->rx_len) {
        uint32_t avail = slot->rx_len - slot->rx_pos;
        uint32_t take = ((uint32_t)cap < avail) ? (uint32_t)cap : avail;
        memcpy(buf, slot->rx_buf + slot->rx_pos, take);
        slot->rx_pos += take;
        if (slot->rx_pos >= slot->rx_len) {
            to_free = slot->rx_buf;
            slot->rx_buf = NULL;
            slot->rx_pos = 0;
            slot->rx_len = 0;
        }
        ReleaseSRWLockExclusive(&_pipe_tab.mu);
        free(to_free);
        return (int32_t)take;
    }
    if (slot->rx_eof) {
        ReleaseSRWLockExclusive(&_pipe_tab.mu);
        return 0;
    }
    if (slot->rx_err != 0) {
        int32_t err = slot->rx_err;
        slot->rx_err = 0;
        ReleaseSRWLockExclusive(&_pipe_tab.mu);
        return err;
    }
    if (slot->rx_in_flight || slot->sync_rx_active) {
        slot->read_wb_seq++;
        poller_handle = slot->bound_poller_handle;
        nudge_fn = slot->nudge_fn;
        ReleaseSRWLockExclusive(&_pipe_tab.mu);
        if (nudge_fn != NULL && poller_handle > 0) nudge_fn(poller_handle);
        return SDR_IO_WOULDBLOCK;
    }
    slot->hdr.refs++;
    h = slot->hPipe;
    iocp_active = slot->iocp_active;
    skip_iocp = slot->skip_iocp_on_success;
    poller_handle = slot->bound_poller_handle;
    poll_token = slot->poll_token;
    reg_gen = slot->iocp_reg_gen;
    begin_fn = slot->op_begin_fn;
    end_fn = slot->op_end_fn;
    nudge_fn = slot->nudge_fn;
    if (!iocp_active) {
        ReleaseSRWLockExclusive(&_pipe_tab.mu);
        DWORD avail = 0;
        if (!PeekNamedPipe(h, NULL, 0, NULL, &avail, NULL)) {
            DWORD err = GetLastError();
            sdr_pipe_release(fd, 0);
            if (err == ERROR_BROKEN_PIPE || err == ERROR_HANDLE_EOF) return 0;
            return sdr_io_err_from_win32(err);
        }
        if (avail == 0) {
            sdr_pipe_release(fd, 0);
            return SDR_IO_WOULDBLOCK;
        }
        int32_t want = ((DWORD)cap < avail) ? cap : (int32_t)avail;
        int32_t n = sdr_win_overlapped_read_nonblock(h, buf, want);
        sdr_pipe_release(fd, 0);
        return n;
    }
    /* Reserve async read slot before releasing lock */
    sdr_win_pipe_op_t *op = (sdr_win_pipe_op_t *)calloc(1, sizeof(*op));
    unsigned char *rx_mem = (op != NULL) ? (unsigned char *)malloc(16384u) : NULL;
    if (op == NULL || rx_mem == NULL) {
        ReleaseSRWLockExclusive(&_pipe_tab.mu);
        free(rx_mem);
        free(op);
        sdr_pipe_release(fd, 0);
        return SDR_IO_ERR_GENERIC;
    }
    op->pipe_tok = fd;
    op->is_write = 0;
    op->from_try = 1;
    op->wb_recorded = 0;
    op->refs = 2; /* 1 for IOCP completion + 1 for submitter temp ref across end_fn/CancelIoEx */
    op->completed = 0;
    op->abandoned = 0;
    op->res = 0;
    op->poller_handle = poller_handle;
    op->poll_token = poll_token;
    op->buf_cap = 16384u;
    op->buf = rx_mem;
    slot->rx_in_flight = 1;
    slot->cur_rx_op = op;
    slot->hdr.refs++; /* ref owned by IOCP op */
    ReleaseSRWLockExclusive(&_pipe_tab.mu);

    LONG pre_begin_delay = InterlockedCompareExchange(&g_win_pipe_test_pre_begin_delay_ms, 0, 0);
    if (pre_begin_delay > 0) Sleep((DWORD)pre_begin_delay);

    /* Hold Poller registration-generation-checked pin across ReadFile so sdr_poll_close
     * and sdr_poll_remove cannot miss or wait forever on an unsubmitted IRP (fixes B8 & R2-7). */
    sdr_win_pipe_pin_t pin;
    memset(&pin, 0, sizeof(pin));
    int pin_ok = (begin_fn != NULL) ? begin_fn(poller_handle, (int64_t)fd, reg_gen, &pin) : 0;
    if (!pin_ok) {
        int still_open = 0;
        int64_t cur_poller = 0;
        sdr_win_pipe_nudge_fn cur_nudge = NULL;
        unsigned char *buf_free = NULL;
        int do_free_op = 0;
        AcquireSRWLockExclusive(&_pipe_tab.mu);
        sdr_win_pipe_slot_t *s2 = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, fd, 0);
        if (s2 != NULL) {
            still_open = !s2->hdr.closing;
            if (s2->cur_rx_op == op) {
                s2->rx_in_flight = 0;
                s2->cur_rx_op = NULL;
                if (s2->rx_cv != NULL) WakeAllConditionVariable(s2->rx_cv);
            }
            if (s2->iocp_active && !s2->hdr.closing) {
                cur_poller = s2->bound_poller_handle;
                cur_nudge = s2->nudge_fn;
            }
        }
        /* Unified refcounted release: never direct-free a published op (fixes R3-1) */
        sdr_win_pipe_op_drop_refs_locked(op, 2, &buf_free, &do_free_op);
        ReleaseSRWLockExclusive(&_pipe_tab.mu);
        free(buf_free);
        if (do_free_op) free(op);
        /* Nudge any currently active (e.g. re-registered) Poller to re-arm pre-read (fixes R3-7) */
        if (cur_nudge != NULL && cur_poller > 0) cur_nudge(cur_poller);
        sdr_pipe_release(fd, 0);
        sdr_pipe_release(fd, 0);
        return still_open ? SDR_IO_WOULDBLOCK : SDR_IO_CLOSED;
    }

    LONG test_delay = InterlockedCompareExchange(&g_win_pipe_test_submit_delay_ms, 0, 0);
    if (test_delay > 0) Sleep((DWORD)test_delay);

    DWORD sync_n = 0;
    BOOL ok = ReadFile(h, op->buf, op->buf_cap, &sync_n, &op->ov);
    if (ok && skip_iocp) {
        end_fn(&pin, 0, h, NULL);
        int32_t ret = 0;
        int64_t cur_poller = 0;
        sdr_win_pipe_nudge_fn cur_nudge = NULL;
        unsigned char *buf_free = NULL;
        int do_free_op = 0;
        AcquireSRWLockExclusive(&_pipe_tab.mu);
        sdr_win_pipe_slot_t *s2 = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, fd, 0);
        if (s2 != NULL && s2->cur_rx_op == op) {
            s2->rx_in_flight = 0;
            s2->cur_rx_op = NULL;
            if (sync_n == 0) {
                s2->rx_eof = 1;
                ret = 0;
            } else {
                uint32_t take = ((uint32_t)cap < sync_n) ? (uint32_t)cap : sync_n;
                memcpy(buf, op->buf, take);
                if (take < sync_n && !s2->hdr.closing) {
                    free(s2->rx_buf);
                    s2->rx_buf = op->buf;
                    s2->rx_pos = take;
                    s2->rx_len = sync_n;
                    op->buf = NULL;
                }
                ret = (int32_t)take;
            }
            if (s2->rx_cv != NULL) WakeAllConditionVariable(s2->rx_cv);
            if (s2->iocp_active && !s2->hdr.closing) {
                cur_poller = s2->bound_poller_handle;
                cur_nudge = s2->nudge_fn;
            }
        }
        sdr_win_pipe_op_drop_refs_locked(op, 2, &buf_free, &do_free_op);
        ReleaseSRWLockExclusive(&_pipe_tab.mu);
        free(buf_free);
        if (do_free_op) free(op);
        if (cur_nudge != NULL && cur_poller > 0) cur_nudge(cur_poller);
        sdr_pipe_release(fd, 0);
        sdr_pipe_release(fd, 0);
        return ret;
    }
    if (!ok) {
        DWORD err = GetLastError();
        if (err != ERROR_IO_PENDING) {
            end_fn(&pin, 0, h, NULL);
            int32_t ret = (err == ERROR_BROKEN_PIPE || err == ERROR_HANDLE_EOF)
                ? 0
                : sdr_io_err_from_win32(err);
            int64_t cur_poller = 0;
            sdr_win_pipe_nudge_fn cur_nudge = NULL;
            unsigned char *buf_free = NULL;
            int do_free_op = 0;
            AcquireSRWLockExclusive(&_pipe_tab.mu);
            sdr_win_pipe_slot_t *s2 = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, fd, 0);
            if (s2 != NULL && s2->cur_rx_op == op) {
                s2->rx_in_flight = 0;
                s2->cur_rx_op = NULL;
                if (ret == 0) s2->rx_eof = 1;
                if (s2->rx_cv != NULL) WakeAllConditionVariable(s2->rx_cv);
                if (s2->iocp_active && !s2->hdr.closing) {
                    cur_poller = s2->bound_poller_handle;
                    cur_nudge = s2->nudge_fn;
                }
            }
            sdr_win_pipe_op_drop_refs_locked(op, 2, &buf_free, &do_free_op);
            ReleaseSRWLockExclusive(&_pipe_tab.mu);
            free(buf_free);
            if (do_free_op) free(op);
            if (cur_nudge != NULL && cur_poller > 0) cur_nudge(cur_poller);
            sdr_pipe_release(fd, 0);
            sdr_pipe_release(fd, 0);
            return ret;
        }
    }
    /* Async IRP handed off to IOCP; submitter still holds its temp ref on `op` so `end_fn`,
     * the post-submit close check, and atomic `wb_recorded` check can never UAF (fixes R2-4, R2-7, R3-6). */
    end_fn(&pin, 1, h, &op->ov);
    if (!sdr_proc_win_is_open((int64_t)fd)) {
        (void)CancelIoEx(h, &op->ov);
    }
    LONG post_delay = InterlockedCompareExchange(&g_win_pipe_test_post_submit_delay_ms, 0, 0);
    if (post_delay > 0) Sleep((DWORD)post_delay);

    int need_nudge = 0;
    int do_free_op = 0;
    unsigned char *buf_free = NULL;
    AcquireSRWLockExclusive(&_pipe_tab.mu);
    if (!op->wb_recorded) {
        sdr_win_pipe_slot_t *s3 = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, fd, 1);
        if (s3 != NULL) {
            s3->read_wb_seq++;
            need_nudge = 1;
        }
        op->wb_recorded = 1;
    }
    op->refs--;
    if (op->refs <= 0) {
        buf_free = op->buf;
        op->buf = NULL;
        do_free_op = 1;
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);
    if (do_free_op) {
        free(buf_free);
        free(op);
    }
    if (need_nudge && nudge_fn != NULL && poller_handle > 0) nudge_fn(poller_handle);
    sdr_pipe_release(fd, 0);
    return SDR_IO_WOULDBLOCK;
}

/* Public non-blocking TryWrite (`pipeTryWriteBytes`):
 * Uses an overlapped event with LSB=1 (bypassing IOCP) and cancels immediately if the pipe
 * buffer is full (`ERROR_IO_PENDING`), awaiting completion of the just-cancelled IRP via
 * GetOverlappedResult(..., TRUE) so returning `WouldBlock` leaves zero anonymous background writes. */
int32_t sdr_pipe_try_write(int32_t fd, const void *buf, int32_t len)
{
    if (buf == NULL || len < 0) return SDR_IO_INVALID_ARG;
    if (len == 0) return 0;
    if (fd < 3) return SDR_IO_INVALID_ARG;

    HANDLE h = INVALID_HANDLE_VALUE;
    int64_t poller_handle = 0;
    sdr_win_pipe_nudge_fn nudge_fn = NULL;
    AcquireSRWLockExclusive(&_pipe_tab.mu);
    sdr_win_pipe_slot_t *slot = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, fd, 1);
    if (slot == NULL) {
        ReleaseSRWLockExclusive(&_pipe_tab.mu);
        return SDR_IO_CLOSED;
    }
    if (slot->tx_in_flight) {
        slot->write_wb_seq++;
        poller_handle = slot->bound_poller_handle;
        nudge_fn = slot->nudge_fn;
        ReleaseSRWLockExclusive(&_pipe_tab.mu);
        if (nudge_fn != NULL && poller_handle > 0) nudge_fn(poller_handle);
        return SDR_IO_WOULDBLOCK;
    }
    slot->hdr.refs++;
    h = slot->hPipe;
    poller_handle = slot->bound_poller_handle;
    nudge_fn = slot->nudge_fn;
    ReleaseSRWLockExclusive(&_pipe_tab.mu);

    HANDLE ev = CreateEventW(NULL, TRUE, FALSE, NULL);
    if (ev == NULL) {
        sdr_pipe_release(fd, 0);
        return SDR_IO_ERR_GENERIC;
    }
    uint32_t chunk = (len > 65536) ? 65536u : (uint32_t)len;
    OVERLAPPED ov;
    memset(&ov, 0, sizeof(ov));
    ov.hEvent = (HANDLE)((uintptr_t)ev | (uintptr_t)1u);
    DWORD sync_n = 0;
    int32_t rc = SDR_IO_ERR_GENERIC;
    if (WriteFile(h, buf, chunk, &sync_n, &ov)) {
        rc = (int32_t)sync_n;
    } else {
        DWORD err = GetLastError();
        if (err == ERROR_IO_PENDING) {
            (void)CancelIoEx(h, &ov);
            if (GetOverlappedResult(h, &ov, &sync_n, TRUE)) {
                rc = (int32_t)sync_n;
            } else {
                DWORD oerr = GetLastError();
                if (oerr == ERROR_OPERATION_ABORTED) {
                    rc = SDR_IO_WOULDBLOCK;
                    AcquireSRWLockExclusive(&_pipe_tab.mu);
                    sdr_win_pipe_slot_t *s2 = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, fd, 1);
                    if (s2 != NULL) s2->write_wb_seq++;
                    ReleaseSRWLockExclusive(&_pipe_tab.mu);
                    if (nudge_fn != NULL && poller_handle > 0) nudge_fn(poller_handle);
                } else {
                    rc = sdr_io_err_from_win32(oerr);
                }
            }
        } else {
            rc = sdr_io_err_from_win32(err);
        }
    }
    CloseHandle(ev);
    sdr_pipe_release(fd, 0);
    return rc;
}

/* Per-write-operation Fiber async write protocol (fixes B6):
 * - `sdr_pipe_write_start`: returns >0 on immediate completion (`*out_op == 0`),
 *   `SDR_IO_WOULDBLOCK` with `*out_op == 0` when waiting for write eligibility (another writer
 *   owns the pipe's write slot or pipe not yet IOCP-bound), or `SDR_IO_WOULDBLOCK` with
 *   `*out_op != 0` when THIS caller owns the submitted IOCP write operation.
 * - `sdr_pipe_write_poll`: checks ONLY THIS caller's `op_raw` handle and reaps its result.
 * - `sdr_pipe_write_cancel`: cancels ONLY THIS caller's `op_raw` handle (no-op if `op_raw == 0`). */
int32_t sdr_pipe_write_start(int32_t fd, const void *buf, int32_t len, int64_t *out_op)
{
    if (out_op == NULL) return SDR_IO_INVALID_ARG;
    *out_op = 0;
    if (buf == NULL || len < 0) return SDR_IO_INVALID_ARG;
    if (len == 0) return 0;
    if (fd < 3) return SDR_IO_INVALID_ARG;

    HANDLE h = INVALID_HANDLE_VALUE;
    int skip_iocp = 0;
    int64_t poller_handle = 0;
    int64_t poll_token = 0;
    uint64_t reg_gen = 0;
    sdr_win_pipe_op_begin_fn begin_fn = NULL;
    sdr_win_pipe_op_end_fn end_fn = NULL;
    sdr_win_pipe_nudge_fn nudge_fn = NULL;

    AcquireSRWLockExclusive(&_pipe_tab.mu);
    sdr_win_pipe_slot_t *slot = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, fd, 1);
    if (slot == NULL) {
        ReleaseSRWLockExclusive(&_pipe_tab.mu);
        return SDR_IO_CLOSED;
    }
    if (!slot->iocp_active) {
        ReleaseSRWLockExclusive(&_pipe_tab.mu);
        return SDR_IO_WOULDBLOCK;
    }
    if (slot->tx_in_flight) {
        slot->tx_waiters_hint = 1;
        slot->write_wb_seq++;
        poller_handle = slot->bound_poller_handle;
        nudge_fn = slot->nudge_fn;
        ReleaseSRWLockExclusive(&_pipe_tab.mu);
        if (nudge_fn != NULL && poller_handle > 0) nudge_fn(poller_handle);
        return SDR_IO_WOULDBLOCK;
    }
    uint32_t chunk = (len > 65536) ? 65536u : (uint32_t)len;
    sdr_win_pipe_op_t *op = (sdr_win_pipe_op_t *)calloc(1, sizeof(*op));
    unsigned char *tx_mem = (op != NULL) ? (unsigned char *)malloc(chunk) : NULL;
    if (op == NULL || tx_mem == NULL) {
        ReleaseSRWLockExclusive(&_pipe_tab.mu);
        free(tx_mem);
        free(op);
        return SDR_IO_ERR_GENERIC;
    }
    memcpy(tx_mem, buf, chunk);
    op->pipe_tok = fd;
    op->is_write = 1;
    op->from_try = 1;
    op->wb_recorded = 0;
    op->refs = 3; /* 1 IOCP + 1 caller (*out_op) + 1 submitter temp ref across end_fn/CancelIoEx */
    op->completed = 0;
    op->abandoned = 0;
    op->res = 0;
    op->poller_handle = slot->bound_poller_handle;
    op->poll_token = slot->poll_token;
    op->buf_cap = chunk;
    op->buf = tx_mem;

    slot->tx_in_flight = 1;
    slot->cur_tx_op = op;
    slot->hdr.refs += 2u; /* caller temp ref + IOCP op ref */
    h = slot->hPipe;
    skip_iocp = slot->skip_iocp_on_success;
    poller_handle = slot->bound_poller_handle;
    poll_token = slot->poll_token;
    reg_gen = slot->iocp_reg_gen;
    begin_fn = slot->op_begin_fn;
    end_fn = slot->op_end_fn;
    nudge_fn = slot->nudge_fn;
    (void)poll_token;
    ReleaseSRWLockExclusive(&_pipe_tab.mu);

    sdr_win_pipe_pin_t pin;
    memset(&pin, 0, sizeof(pin));
    int pin_ok = (begin_fn != NULL) ? begin_fn(poller_handle, (int64_t)fd, reg_gen, &pin) : 0;
    if (!pin_ok) {
        int wake_next = 0;
        int still_open = 0;
        int64_t cur_poller = 0;
        sdr_win_pipe_nudge_fn cur_nudge = NULL;
        unsigned char *buf_free = NULL;
        int do_free_op = 0;
        AcquireSRWLockExclusive(&_pipe_tab.mu);
        sdr_win_pipe_slot_t *s2 = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, fd, 0);
        if (s2 != NULL) {
            still_open = !s2->hdr.closing;
            if (s2->cur_tx_op == op) {
                s2->tx_in_flight = 0;
                s2->cur_tx_op = NULL;
                wake_next = s2->tx_waiters_hint;
                s2->tx_waiters_hint = 0;
            }
            if (s2->iocp_active && !s2->hdr.closing) {
                cur_poller = s2->bound_poller_handle;
                cur_nudge = s2->nudge_fn;
            }
        }
        sdr_win_pipe_op_drop_refs_locked(op, 3, &buf_free, &do_free_op);
        ReleaseSRWLockExclusive(&_pipe_tab.mu);
        free(buf_free);
        if (do_free_op) free(op);
        if (wake_next) sdr_win_pipe_notify_write_ready(fd, cur_poller, cur_nudge);
        else if (cur_nudge != NULL && cur_poller > 0) cur_nudge(cur_poller);
        sdr_pipe_release(fd, 0);
        sdr_pipe_release(fd, 0);
        return still_open ? SDR_IO_WOULDBLOCK : SDR_IO_CLOSED;
    }

    LONG test_delay = InterlockedCompareExchange(&g_win_pipe_test_submit_delay_ms, 0, 0);
    if (test_delay > 0) Sleep((DWORD)test_delay);

    DWORD sync_n = 0;
    BOOL ok = WriteFile(h, op->buf, chunk, &sync_n, &op->ov);
    if (ok && skip_iocp) {
        end_fn(&pin, 0, h, NULL);
        int wake_next = 0;
        int64_t cur_poller = 0;
        sdr_win_pipe_nudge_fn cur_nudge = NULL;
        unsigned char *buf_free = NULL;
        int do_free_op = 0;
        AcquireSRWLockExclusive(&_pipe_tab.mu);
        sdr_win_pipe_slot_t *s2 = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, fd, 0);
        if (s2 != NULL && s2->cur_tx_op == op) {
            s2->tx_in_flight = 0;
            s2->cur_tx_op = NULL;
            wake_next = s2->tx_waiters_hint;
            s2->tx_waiters_hint = 0;
            if (s2->iocp_active && !s2->hdr.closing) {
                cur_poller = s2->bound_poller_handle;
                cur_nudge = s2->nudge_fn;
            }
        }
        sdr_win_pipe_op_drop_refs_locked(op, 3, &buf_free, &do_free_op);
        ReleaseSRWLockExclusive(&_pipe_tab.mu);
        free(buf_free);
        if (do_free_op) free(op);
        if (wake_next) sdr_win_pipe_notify_write_ready(fd, cur_poller, cur_nudge);
        sdr_pipe_release(fd, 0);
        sdr_pipe_release(fd, 0);
        return (int32_t)sync_n;
    }
    if (!ok) {
        DWORD err = GetLastError();
        if (err != ERROR_IO_PENDING) {
            end_fn(&pin, 0, h, NULL);
            int wake_next = 0;
            int64_t cur_poller = 0;
            sdr_win_pipe_nudge_fn cur_nudge = NULL;
            unsigned char *buf_free = NULL;
            int do_free_op = 0;
            AcquireSRWLockExclusive(&_pipe_tab.mu);
            sdr_win_pipe_slot_t *s2 = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, fd, 0);
            if (s2 != NULL && s2->cur_tx_op == op) {
                s2->tx_in_flight = 0;
                s2->cur_tx_op = NULL;
                wake_next = s2->tx_waiters_hint;
                s2->tx_waiters_hint = 0;
                if (s2->iocp_active && !s2->hdr.closing) {
                    cur_poller = s2->bound_poller_handle;
                    cur_nudge = s2->nudge_fn;
                }
            }
            sdr_win_pipe_op_drop_refs_locked(op, 3, &buf_free, &do_free_op);
            ReleaseSRWLockExclusive(&_pipe_tab.mu);
            free(buf_free);
            if (do_free_op) free(op);
            if (wake_next) sdr_win_pipe_notify_write_ready(fd, cur_poller, cur_nudge);
            sdr_pipe_release(fd, 0);
            sdr_pipe_release(fd, 0);
            return sdr_io_err_from_win32(err);
        }
    }
    /* Async IRP handed off to IOCP; submitter holds temp ref across end_fn/CancelIoEx
     * and atomic `wb_recorded` check; caller keeps its own ref on `op` via *out_op. */
    end_fn(&pin, 1, h, &op->ov);
    if (!sdr_proc_win_is_open((int64_t)fd)) {
        (void)CancelIoEx(h, &op->ov);
    }
    int need_nudge = 0;
    int do_free_op = 0;
    unsigned char *buf_free = NULL;
    AcquireSRWLockExclusive(&_pipe_tab.mu);
    if (!op->wb_recorded) {
        sdr_win_pipe_slot_t *s3 = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, fd, 1);
        if (s3 != NULL) {
            s3->write_wb_seq++;
            need_nudge = 1;
        }
        op->wb_recorded = 1;
    }
    op->refs--;
    if (op->refs <= 0) {
        buf_free = op->buf;
        op->buf = NULL;
        do_free_op = 1;
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);
    if (do_free_op) {
        free(buf_free);
        free(op);
    }
    if (need_nudge && nudge_fn != NULL && poller_handle > 0) nudge_fn(poller_handle);
    sdr_pipe_release(fd, 0);
    *out_op = (int64_t)(uintptr_t)op;
    return SDR_IO_WOULDBLOCK;
}

int32_t sdr_pipe_write_poll(int32_t fd, int64_t op_raw)
{
    (void)fd;
    if (op_raw == 0) return SDR_IO_INVALID_ARG;
    sdr_win_pipe_op_t *op = (sdr_win_pipe_op_t *)(uintptr_t)op_raw;
    int done = 0;
    int32_t res = SDR_IO_WOULDBLOCK;
    int do_free = 0;
    unsigned char *buf_free = NULL;

    AcquireSRWLockExclusive(&_pipe_tab.mu);
    if (op->completed) {
        done = 1;
        res = op->res;
        op->refs--;
        if (op->refs <= 0) {
            buf_free = op->buf;
            op->buf = NULL;
            do_free = 1;
        }
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);

    if (do_free) {
        free(buf_free);
        free(op);
    }
    return done ? res : SDR_IO_WOULDBLOCK;
}

void sdr_pipe_write_cancel(int32_t fd, int64_t op_raw)
{
    if (op_raw == 0) return; /* Waiter did not own any submitted op: never disturb another writer! */
    sdr_win_pipe_op_t *op = (sdr_win_pipe_op_t *)(uintptr_t)op_raw;
    HANDLE h_cancel = INVALID_HANDLE_VALUE;

    /* Keep caller's ref on `op` alive across `CancelIoEx` so concurrent IOCP completion
     * cannot free `op` while `&op->ov` is passed to `CancelIoEx` (fixes R2-4). */
    AcquireSRWLockExclusive(&_pipe_tab.mu);
    op->abandoned = 1;
    if (!op->completed) {
        sdr_win_pipe_slot_t *slot = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, fd, 0);
        if (slot != NULL && slot->hPipe != INVALID_HANDLE_VALUE && slot->hPipe != NULL) {
            h_cancel = slot->hPipe;
            slot->hdr.refs++;
        }
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);

    if (h_cancel != INVALID_HANDLE_VALUE) {
        (void)CancelIoEx(h_cancel, &op->ov);
        sdr_pipe_release(fd, 0);
    }
    sdr_win_pipe_op_unref(op);
}

int32_t sdr_pipe_cancel_write(int32_t fd)
{
    (void)fd;
    return 0;
}

/* ---- Internal Windows pipe <-> IOCP bridge for `sdr_os_poll.c` ---- */

int sdr_proc_win_is_canonical_pipe(int64_t tok)
{
    if (tok < 3 || tok > (int64_t)INT32_MAX) return 0;
    int32_t t = (int32_t)tok;
    return (sdr_handle_idx(t) >= 3u && sdr_handle_gen(t) != 0u) ? 1 : 0;
}

int sdr_proc_win_is_open(int64_t tok)
{
    if (!sdr_proc_win_is_canonical_pipe(tok)) return 0;
    int open = 0;
    AcquireSRWLockExclusive(&_pipe_tab.mu);
    if (sdr_htab_lookup_locked(&_pipe_tab, (int32_t)tok, 1) != NULL) open = 1;
    ReleaseSRWLockExclusive(&_pipe_tab.mu);
    return open;
}

int sdr_proc_win_read_edge_seqs(int64_t tok, int64_t *out_rseq, int64_t *out_wseq)
{
    if (out_rseq != NULL) *out_rseq = 0;
    if (out_wseq != NULL) *out_wseq = 0;
    if (!sdr_proc_win_is_canonical_pipe(tok)) return 0;
    int ok = 0;
    AcquireSRWLockExclusive(&_pipe_tab.mu);
    sdr_win_pipe_slot_t *slot = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, (int32_t)tok, 1);
    if (slot != NULL) {
        if (out_rseq != NULL) *out_rseq = slot->read_wb_seq;
        if (out_wseq != NULL) *out_wseq = slot->write_wb_seq;
        ok = 1;
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);
    return ok;
}

int32_t sdr_proc_win_bind_iocp(
    int64_t tok,
    HANDLE iocp,
    int64_t poller_handle,
    int64_t poll_token,
    uint64_t reg_gen,
    int32_t interest,
    int32_t mode,
    ULONG_PTR comp_key,
    sdr_win_pipe_op_begin_fn begin_fn,
    sdr_win_pipe_op_end_fn end_fn,
    sdr_win_pipe_nudge_fn nudge_fn,
    sdr_win_pipe_pump_fn pump_fn
)
{
    (void)mode;
    if (!sdr_proc_win_is_canonical_pipe(tok) || iocp == NULL || poller_handle <= 0 || reg_gen == 0u) {
        return SDR_IO_INVALID_ARG;
    }
    int32_t rc = SDR_IO_CLOSED;
    AcquireSRWLockExclusive(&_pipe_tab.mu);
    sdr_win_pipe_slot_t *slot = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, (int32_t)tok, 1);
    if (slot != NULL) {
        /* Reject mismatched direction-only interest on unidirectional named pipes */
        if (!slot->is_write_end && (interest & SDR_POLL_INT_READ) == 0) {
            rc = SDR_IO_INVALID_ARG;
        } else if (slot->is_write_end && (interest & SDR_POLL_INT_WRITE) == 0) {
            rc = SDR_IO_INVALID_ARG;
        } else if (slot->bound_iocp_handle != NULL) {
            /* Windows IOCP association is immutable for the lifetime of an open HANDLE:
             * allow re-registration/modify on the SAME Poller, reject migration to a DIFFERENT Poller. */
            if (slot->bound_poller_handle == poller_handle && slot->bound_iocp_handle == iocp) {
                slot->iocp_active = 1;
                slot->iocp_reg_gen = reg_gen;
                slot->poll_token = poll_token;
                slot->op_begin_fn = begin_fn;
                slot->op_end_fn = end_fn;
                slot->nudge_fn = nudge_fn;
                if (pump_fn != NULL) slot->pump_fn = pump_fn;
                rc = SDR_IO_OK;
            } else {
                rc = SDR_IO_INVALID_ARG;
            }
        } else {
            if (CreateIoCompletionPort(slot->hPipe, iocp, comp_key, 0) != NULL) {
                slot->bound_iocp_handle = iocp;
                slot->bound_poller_handle = poller_handle;
                slot->iocp_reg_gen = reg_gen;
                slot->iocp_active = 1;
                slot->poll_token = poll_token;
                slot->op_begin_fn = begin_fn;
                slot->op_end_fn = end_fn;
                slot->nudge_fn = nudge_fn;
                slot->pump_fn = pump_fn;
                rc = SDR_IO_OK;
            } else {
                rc = sdr_io_err_from_win32(GetLastError());
            }
        }
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);
    return rc;
}

void sdr_proc_win_unbind_iocp(int64_t tok, int64_t poller_handle)
{
    if (!sdr_proc_win_is_canonical_pipe(tok)) return;
    AcquireSRWLockExclusive(&_pipe_tab.mu);
    sdr_win_pipe_slot_t *slot = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, (int32_t)tok, 0);
    if (slot != NULL && slot->bound_poller_handle == poller_handle) {
        /* Keep bound_iocp_handle, bound_poller_handle, & pump_fn intact (OS association persists until CloseHandle) */
        slot->iocp_active = 0;
        slot->iocp_reg_gen = 0;
        slot->op_begin_fn = NULL;
        slot->op_end_fn = NULL;
        slot->nudge_fn = NULL;
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);
}

/* Cancel ONLY Poller-managed async ops (`cur_rx_op` / `cur_tx_op`) via targeted refcounted
 * `CancelIoEx(h, &op->ov)`, NEVER `CancelIoEx(h, NULL)`, so `pollerRemove`/`pollerClose`
 * cannot interrupt independent synchronous `sdr_pipe_read`/`sdr_pipe_write` calls (fixes R3-4). */
void sdr_proc_win_cancel_all(int64_t tok)
{
    if (!sdr_proc_win_is_canonical_pipe(tok)) return;
    HANDLE h = INVALID_HANDLE_VALUE;
    sdr_win_pipe_op_t *rx_op = NULL;
    sdr_win_pipe_op_t *tx_op = NULL;
    AcquireSRWLockExclusive(&_pipe_tab.mu);
    sdr_win_pipe_slot_t *slot = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, (int32_t)tok, 0);
    if (slot != NULL && slot->hPipe != INVALID_HANDLE_VALUE && slot->hPipe != NULL) {
        if (slot->cur_rx_op != NULL) {
            rx_op = slot->cur_rx_op;
            rx_op->refs++;
        }
        if (slot->cur_tx_op != NULL) {
            tx_op = slot->cur_tx_op;
            tx_op->refs++;
        }
        if (rx_op != NULL || tx_op != NULL) {
            h = slot->hPipe;
            slot->hdr.refs++;
        }
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);
    if (rx_op != NULL) {
        (void)CancelIoEx(h, &rx_op->ov);
        sdr_win_pipe_op_unref(rx_op);
    }
    if (tx_op != NULL) {
        (void)CancelIoEx(h, &tx_op->ov);
        sdr_win_pipe_op_unref(tx_op);
    }
    if (h != INVALID_HANDLE_VALUE) {
        sdr_pipe_release((int32_t)tok, 0);
    }
}

/* Called under `poller->state_mu` before `GetQueuedCompletionStatusEx`.
 * Ensures manual & Fiber pipe registrations have an active readiness source on Windows:
 * - For read-end pipes: arms a background overlapped ReadFile IRP into the C-heap staging
 *   buffer whenever none is in flight (even when `emit_allowed == 0`), and reports staged
 *   data/EOF/error when `emit_allowed != 0`.
 * - For write-end pipes: checks real kernel `WriteQuotaAvailable` / `NamedPipeState` via
 *   `NtQueryInformationFile(FilePipeLocalInformation)` when `!tx_in_flight` and `emit_allowed != 0`,
 *   setting `*out_write_full = 1` when the pipe buffer is currently full (fixes R2-6). */
int sdr_proc_win_poll_prepare(
    int64_t tok,
    int64_t poller_handle,
    int32_t interest,
    int32_t mode,
    int check_read,
    int check_write,
    int emit_allowed,
    uint32_t *out_flags,
    int *out_submitted_async,
    int *out_write_full,
    int64_t *out_rseq,
    int64_t *out_wseq
)
{
    (void)mode;
    if (out_flags != NULL) *out_flags = 0u;
    if (out_submitted_async != NULL) *out_submitted_async = 0;
    if (out_write_full != NULL) *out_write_full = 0;
    if (out_rseq != NULL) *out_rseq = 0;
    if (out_wseq != NULL) *out_wseq = 0;
    if (!sdr_proc_win_is_canonical_pipe(tok)) return -1;

    uint32_t flags = 0u;
    int need_arm_read = 0;
    int need_query_write = 0;
    HANDLE h = INVALID_HANDLE_VALUE;
    HANDLE h_write = INVALID_HANDLE_VALUE;
    int skip_iocp = 0;
    int64_t obs_rseq = 0;
    int64_t obs_wseq = 0;
    sdr_win_pipe_op_t *op = NULL;

    AcquireSRWLockExclusive(&_pipe_tab.mu);
    sdr_win_pipe_slot_t *slot = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, (int32_t)tok, 1);
    if (slot == NULL || !slot->iocp_active || slot->bound_poller_handle != poller_handle) {
        ReleaseSRWLockExclusive(&_pipe_tab.mu);
        return -1;
    }
    obs_rseq = slot->read_wb_seq;
    obs_wseq = slot->write_wb_seq;
    if (check_read && !slot->is_write_end && (interest & SDR_POLL_INT_READ) != 0) {
        if (slot->rx_pos < slot->rx_len) {
            if (emit_allowed) flags |= SDR_POLL_EVT_READABLE;
        } else if (slot->rx_eof) {
            if (emit_allowed) flags |= SDR_POLL_EVT_READABLE | SDR_POLL_EVT_READ_CLOSED;
        } else if (slot->rx_err != 0) {
            if (emit_allowed) flags |= SDR_POLL_EVT_READABLE | SDR_POLL_EVT_ERROR;
        } else if (!slot->rx_in_flight && !slot->sync_rx_active) {
            op = (sdr_win_pipe_op_t *)calloc(1, sizeof(*op));
            unsigned char *rx_mem = (op != NULL) ? (unsigned char *)malloc(16384u) : NULL;
            if (op != NULL && rx_mem != NULL) {
                op->pipe_tok = (int32_t)tok;
                op->is_write = 0;
                op->from_try = 0;
                op->wb_recorded = 1;
                op->refs = 2; /* 1 IOCP + 1 submitter temp ref across CancelIoEx (fixes R2-4) */
                op->completed = 0;
                op->abandoned = 0;
                op->res = 0;
                op->poller_handle = poller_handle;
                op->poll_token = slot->poll_token;
                op->buf_cap = 16384u;
                op->buf = rx_mem;
                slot->rx_in_flight = 1;
                slot->cur_rx_op = op;
                slot->hdr.refs += 2u; /* caller temp ref + IOCP op ref */
                h = slot->hPipe;
                skip_iocp = slot->skip_iocp_on_success;
                need_arm_read = 1;
            } else {
                free(rx_mem);
                free(op);
                op = NULL;
                if (emit_allowed) flags |= SDR_POLL_EVT_READABLE | SDR_POLL_EVT_ERROR;
            }
        }
    }
    if (check_write && slot->is_write_end && (interest & SDR_POLL_INT_WRITE) != 0 && emit_allowed) {
        if (!slot->tx_in_flight) {
            slot->hdr.refs++;
            h_write = slot->hPipe;
            need_query_write = 1;
        }
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);

    if (need_query_write) {
        int write_full = 0;
        uint32_t wflags = sdr_win_pipe_query_write_ready(h_write, &write_full);
        sdr_pipe_release((int32_t)tok, 0);
        flags |= wflags;
        if (write_full && out_write_full != NULL) *out_write_full = 1;
    }

    if (need_arm_read) {
        DWORD sync_n = 0;
        BOOL ok = ReadFile(h, op->buf, op->buf_cap, &sync_n, &op->ov);
        if (ok && skip_iocp) {
            unsigned char *buf_free = NULL;
            int do_free_op = 0;
            AcquireSRWLockExclusive(&_pipe_tab.mu);
            sdr_win_pipe_slot_t *s2 = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, (int32_t)tok, 0);
            if (s2 != NULL && s2->cur_rx_op == op) {
                s2->rx_in_flight = 0;
                s2->cur_rx_op = NULL;
                obs_rseq = s2->read_wb_seq;
                if (sync_n == 0) {
                    s2->rx_eof = 1;
                    if (emit_allowed) flags |= SDR_POLL_EVT_READABLE | SDR_POLL_EVT_READ_CLOSED;
                } else if (!s2->hdr.closing) {
                    free(s2->rx_buf);
                    s2->rx_buf = op->buf;
                    s2->rx_pos = 0;
                    s2->rx_len = (uint32_t)sync_n;
                    op->buf = NULL;
                    if (emit_allowed) flags |= SDR_POLL_EVT_READABLE;
                }
                if (s2->rx_cv != NULL) WakeAllConditionVariable(s2->rx_cv);
            }
            /* Unified refcounted release (fixes R3-1) */
            sdr_win_pipe_op_drop_refs_locked(op, 2, &buf_free, &do_free_op);
            ReleaseSRWLockExclusive(&_pipe_tab.mu);
            free(buf_free);
            if (do_free_op) free(op);
            sdr_pipe_release((int32_t)tok, 0);
            sdr_pipe_release((int32_t)tok, 0);
        } else if (!ok) {
            DWORD err = GetLastError();
            if (err != ERROR_IO_PENDING) {
                unsigned char *buf_free = NULL;
                int do_free_op = 0;
                AcquireSRWLockExclusive(&_pipe_tab.mu);
                sdr_win_pipe_slot_t *s2 = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, (int32_t)tok, 0);
                if (s2 != NULL && s2->cur_rx_op == op) {
                    s2->rx_in_flight = 0;
                    s2->cur_rx_op = NULL;
                    obs_rseq = s2->read_wb_seq;
                    if (err == ERROR_BROKEN_PIPE || err == ERROR_HANDLE_EOF) {
                        s2->rx_eof = 1;
                        if (emit_allowed) flags |= SDR_POLL_EVT_READABLE | SDR_POLL_EVT_READ_CLOSED;
                    } else {
                        s2->rx_err = sdr_io_err_from_win32(err);
                        if (emit_allowed) flags |= SDR_POLL_EVT_READABLE | SDR_POLL_EVT_ERROR;
                    }
                    if (s2->rx_cv != NULL) WakeAllConditionVariable(s2->rx_cv);
                }
                sdr_win_pipe_op_drop_refs_locked(op, 2, &buf_free, &do_free_op);
                ReleaseSRWLockExclusive(&_pipe_tab.mu);
                free(buf_free);
                if (do_free_op) free(op);
                sdr_pipe_release((int32_t)tok, 0);
                sdr_pipe_release((int32_t)tok, 0);
            } else {
                if (out_submitted_async != NULL) *out_submitted_async = 1;
                if (!sdr_proc_win_is_open(tok)) {
                    (void)CancelIoEx(h, &op->ov);
                }
                sdr_win_pipe_op_unref(op);
                sdr_pipe_release((int32_t)tok, 0);
            }
        } else {
            /* ok && !skip_iocp: completion packet WILL arrive on IOCP */
            if (out_submitted_async != NULL) *out_submitted_async = 1;
            if (!sdr_proc_win_is_open(tok)) {
                (void)CancelIoEx(h, &op->ov);
            }
            sdr_win_pipe_op_unref(op);
            sdr_pipe_release((int32_t)tok, 0);
        }
    }

    if (out_rseq != NULL) *out_rseq = obs_rseq;
    if (out_wseq != NULL) *out_wseq = obs_wseq;
    if (emit_allowed && flags != 0u) {
        if (out_flags != NULL) *out_flags = flags;
        return 1;
    }
    return 0;
}

int sdr_proc_win_on_iocp_complete(
    OVERLAPPED *ov,
    DWORD bytes,
    DWORD win_err,
    int64_t *out_pipe_tok,
    uint32_t *out_flags,
    int64_t *out_rseq,
    int64_t *out_wseq
)
{
    if (out_pipe_tok != NULL) *out_pipe_tok = 0;
    if (out_flags != NULL) *out_flags = 0u;
    if (out_rseq != NULL) *out_rseq = 0;
    if (out_wseq != NULL) *out_wseq = 0;
    if (ov == NULL) return 0;
    sdr_win_pipe_op_t *op = (sdr_win_pipe_op_t *)(void *)ov;
    int32_t pipe_tok = op->pipe_tok;
    int emit = 0;
    uint32_t flags_emit = 0u;
    int64_t comp_rseq = 0;
    int64_t comp_wseq = 0;
    int do_free = 0;
    unsigned char *buf_free = NULL;

    AcquireSRWLockExclusive(&_pipe_tab.mu);
    sdr_win_pipe_slot_t *slot = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, pipe_tok, 0);
    if (!op->is_write) {
        op->completed = 1;
        /* If this op came from TryRead and IOCP completed before TryRead's epilogue,
         * bump read_wb_seq ONCE right here so comp_rseq matches the post-increment seq (fixes R3-6). */
        if (op->from_try && !op->wb_recorded) {
            if (slot != NULL) slot->read_wb_seq++;
            op->wb_recorded = 1;
        }
        if (slot != NULL) {
            comp_rseq = slot->read_wb_seq;
            comp_wseq = slot->write_wb_seq;
        }
        if (slot != NULL && slot->cur_rx_op == op) {
            slot->rx_in_flight = 0;
            slot->cur_rx_op = NULL;
            if (win_err == 0) {
                if (bytes == 0) {
                    slot->rx_eof = 1;
                    flags_emit = SDR_POLL_EVT_READABLE | SDR_POLL_EVT_READ_CLOSED;
                } else if (!slot->hdr.closing) {
                    free(slot->rx_buf);
                    slot->rx_buf = op->buf;
                    slot->rx_pos = 0;
                    slot->rx_len = (uint32_t)bytes;
                    op->buf = NULL;
                    flags_emit = SDR_POLL_EVT_READABLE;
                }
            } else if (win_err == ERROR_BROKEN_PIPE || win_err == ERROR_HANDLE_EOF) {
                slot->rx_eof = 1;
                flags_emit = SDR_POLL_EVT_READABLE | SDR_POLL_EVT_READ_CLOSED;
            } else if (win_err != ERROR_OPERATION_ABORTED) {
                slot->rx_err = sdr_io_err_from_win32(win_err);
                flags_emit = SDR_POLL_EVT_READABLE | SDR_POLL_EVT_ERROR;
            }
            if (slot->rx_cv != NULL) WakeAllConditionVariable(slot->rx_cv);
            if (slot->iocp_active && !slot->hdr.closing && flags_emit != 0u) {
                emit = 1;
            }
        }
        buf_free = op->buf;
        op->buf = NULL;
        op->refs--;
        if (op->refs <= 0) {
            do_free = 1;
        }
    } else {
        /* Per-write completion: record result on `op` itself (NEVER shared on `slot`!) */
        op->res = (win_err == 0) ? (int32_t)bytes : sdr_io_err_from_win32(win_err);
        op->completed = 1;
        buf_free = op->buf;
        op->buf = NULL;
        int had_waiters = 0;
        if (op->from_try && !op->wb_recorded) {
            if (slot != NULL) slot->write_wb_seq++;
            op->wb_recorded = 1;
        }
        if (slot != NULL) {
            comp_rseq = slot->read_wb_seq;
            comp_wseq = slot->write_wb_seq;
        }
        if (slot != NULL && slot->cur_tx_op == op) {
            slot->tx_in_flight = 0;
            slot->cur_tx_op = NULL;
            had_waiters = slot->tx_waiters_hint;
            slot->tx_waiters_hint = 0;
        }
        if (slot != NULL && slot->iocp_active && !slot->hdr.closing) {
            if (!op->abandoned) {
                flags_emit = (win_err == 0)
                    ? SDR_POLL_EVT_WRITABLE
                    : (SDR_POLL_EVT_WRITABLE | SDR_POLL_EVT_WRITE_CLOSED);
                emit = 1;
            } else if (had_waiters) {
                /* Abandoned op freed the write slot: wake queued writers waiting for eligibility! */
                flags_emit = SDR_POLL_EVT_WRITABLE;
                emit = 1;
            }
        }
        op->refs--;
        if (op->refs <= 0) {
            do_free = 1;
        }
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);

    free(buf_free);
    if (do_free) free(op);
    sdr_pipe_release(pipe_tok, 0);

    if (out_rseq != NULL) *out_rseq = comp_rseq;
    if (out_wseq != NULL) *out_wseq = comp_wseq;
    if (emit) {
        if (out_pipe_tok != NULL) *out_pipe_tok = (int64_t)pipe_tok;
        if (out_flags != NULL) *out_flags = flags_emit;
        return 1;
    }
    return 0;
}

int32_t sdr_pipe_close(int32_t fd)
{
    if (fd < 3) return 0;
    HANDLE h_cancel = INVALID_HANDLE_VALUE;
    HANDLE ev_wake = NULL;
    int owned = 0;
    AcquireSRWLockExclusive(&_pipe_tab.mu);
    sdr_win_pipe_slot_t *slot = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, fd, 1);
    if (slot != NULL) {
        slot->hdr.closing = 1;
        h_cancel = slot->hPipe;
        ev_wake = slot->close_ev;
        if (slot->rx_cv != NULL) WakeAllConditionVariable(slot->rx_cv);
        owned = 1;
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);
    if (!owned) return 0;
    sdr_proc_fiber_close_fn hook = __atomic_load_n(&_sdr_proc_fiber_close_hook, __ATOMIC_ACQUIRE);
    if (hook != NULL) {
        hook(SDR_POLL_SRC_PIPE_HANDLE, (int64_t)fd, -1);
    }
    if (ev_wake != NULL) (void)SetEvent(ev_wake);
    if (h_cancel != INVALID_HANDLE_VALUE && h_cancel != NULL) {
        (void)CancelIoEx(h_cancel, NULL);
    }
    sdr_pipe_release(fd, 0);
    return 0;
}

static int sdr_win_pipe_ready(int32_t fd)
{
    if (fd < 0) return 0;
    int is_stdio = 0;
    HANDLE h = sdr_pipe_acquire(fd, &is_stdio);
    if (h == INVALID_HANDLE_VALUE || h == NULL) return 1;
    DWORD avail = 0;
    int ready = 1;
    if (PeekNamedPipe(h, NULL, 0, NULL, &avail, NULL)) {
        ready = (avail > 0) ? 1 : 0;
    }
    sdr_pipe_release(fd, is_stdio);
    return ready;
}

int32_t sdr_pipe_poll2(int32_t fd0, int32_t fd1, int32_t timeout_ms)
{
    if (fd0 < 0 && fd1 < 0) return 0;
    int64_t deadline_ns = (timeout_ms >= 0)
        ? (sdr_sys_time_mono_ns() + (int64_t)timeout_ms * 1000000LL)
        : -1;
    DWORD slice_ms = 1;
    for (;;) {
        int32_t mask = 0;
        if (fd0 >= 0 && sdr_win_pipe_ready(fd0)) mask |= 1;
        if (fd1 >= 0 && sdr_win_pipe_ready(fd1)) mask |= 2;
        if (mask != 0) return mask;
        if (timeout_ms == 0) return 0;
        if (deadline_ns >= 0) {
            int64_t rem_ns = deadline_ns - sdr_sys_time_mono_ns();
            if (rem_ns <= 0) return 0;
            DWORD rem_ms = (DWORD)((rem_ns + 999999LL) / 1000000LL);
            Sleep(slice_ms < rem_ms ? slice_ms : rem_ms);
        } else {
            Sleep(slice_ms);
        }
        if (slice_ms < 4) slice_ms *= 2;
    }
}

int32_t sdr_sys_shell(const char *cmd)
{
    if (cmd == NULL) return -1;
    wchar_t *wcmd = sdr_utf8_to_wide(cmd);
    if (wcmd == NULL) return -1;
    int rc = _wsystem(wcmd);
    free(wcmd);
    return (int32_t)rc;
}

int32_t sdr_proc_signal_group_only(int32_t pgid, int32_t sig_kind)
{
    return sdr_proc_signal(pgid, sig_kind, 1);
}

int32_t sdr_proc_poll_exited_no_reap(int32_t pid)
{
    HANDLE hProc = NULL;
    if (!sdr_proc_acquire(pid, &hProc, NULL) || hProc == NULL) return -1;
    DWORD w = WaitForSingleObject(hProc, 0);
    sdr_proc_release(pid, 0, NULL, NULL);
    if (w == WAIT_OBJECT_0) return 1;
    if (w == WAIT_TIMEOUT) return 0;
    return -1;
}

static volatile LONG g_gs_watch_stop = 0;

static BOOL WINAPI sdr_watch_ctrl_handler(DWORD ctrl_type)
{
    if (ctrl_type == CTRL_C_EVENT || ctrl_type == CTRL_BREAK_EVENT || ctrl_type == CTRL_CLOSE_EVENT) {
        InterlockedExchange(&g_gs_watch_stop, 1);
        return TRUE;
    }
    return FALSE;
}

void sdr_watch_install_signal_handlers(void)
{
    InterlockedExchange(&g_gs_watch_stop, 0);
    (void)SetConsoleCtrlHandler(sdr_watch_ctrl_handler, TRUE);
}

int32_t sdr_watch_should_stop(void)
{
    return InterlockedCompareExchange(&g_gs_watch_stop, 0, 0) != 0 ? 1 : 0;
}

#else /* !defined(_WIN32) */

#include "include/sdr_os_io.h"
#include "include/sdr_posix_internal.h"
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <TargetConditionals.h>
#if !TARGET_OS_IPHONE
#include <crt_externs.h>
#include <spawn.h>
#include <sys/event.h>
#endif
#else
#include <spawn.h>
extern char **environ;
#endif

int32_t sdr_sys_shell(const char *cmd)
{
#if defined(__APPLE__) && TARGET_OS_IPHONE
    (void)cmd;
    return -1;
#else
    if (cmd == NULL) return -1;
    int raw = system(cmd);
    if (raw < 0) return -1;
    if (WIFEXITED(raw)) return (int32_t)WEXITSTATUS(raw);
    if (WIFSIGNALED(raw)) return (int32_t)(128 + WTERMSIG(raw));
    return raw;
#endif
}

/* ---- Subprocess & Pipe Primitives (`sys.proc`) ---- */

/* ---- POSIX Generational Pipe Table (0..2 = stdio, >= 16384 = refcounted non-blocking pipes) ---- */

#define SDR_PPIPE_IDX_BITS 14
#define SDR_PPIPE_IDX_MASK ((1u << SDR_PPIPE_IDX_BITS) - 1u)
#define SDR_PPIPE_GEN_MASK 0x1FFFFu
#define SDR_PPIPE_MIN_IDX  3u

typedef struct {
    uint32_t gen;
    uint32_t refs;
    int in_use;
    int closing;
    int fd;
    int wake_r;
    int wake_w;
} sdr_posix_pipe_slot_t;

static pthread_mutex_t g_ppipe_mu = PTHREAD_MUTEX_INITIALIZER;
static sdr_posix_pipe_slot_t *g_ppipe_slots = NULL;
static uint32_t g_ppipe_cap = 0u;
static int32_t g_ppipe_test_alloc_fail = 0;

void sdr_proc_test_set_pipe_alloc_fail(int32_t count)
{
    __atomic_store_n(&g_ppipe_test_alloc_fail, count > 0 ? count : 0, __ATOMIC_RELEASE);
}

#if !(defined(__APPLE__) && TARGET_OS_IPHONE)
static int sdr_ppipe_consume_test_alloc_fail(void)
{
    int32_t cur = __atomic_load_n(&g_ppipe_test_alloc_fail, __ATOMIC_ACQUIRE);
    while (cur > 0) {
        if (__atomic_compare_exchange_n(&g_ppipe_test_alloc_fail, &cur, cur - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
            return 1;
        }
    }
    return 0;
}
#endif

#if !(defined(__APPLE__) && TARGET_OS_IPHONE)
static inline int32_t sdr_ppipe_make(uint32_t idx, uint32_t gen)
{
    return (int32_t)(((gen & SDR_PPIPE_GEN_MASK) << SDR_PPIPE_IDX_BITS) | (idx & SDR_PPIPE_IDX_MASK));
}
#endif

static inline uint32_t sdr_ppipe_idx(int32_t tok)
{
    return ((uint32_t)tok) & SDR_PPIPE_IDX_MASK;
}

static inline uint32_t sdr_ppipe_gen(int32_t tok)
{
    return (((uint32_t)tok) >> SDR_PPIPE_IDX_BITS) & SDR_PPIPE_GEN_MASK;
}

static inline uint32_t sdr_ppipe_next_gen(uint32_t g)
{
    return (g >= SDR_PPIPE_GEN_MASK) ? 1u : (g + 1u);
}

#if !(defined(__APPLE__) && TARGET_OS_IPHONE)
static int sdr_ppipe_set_nonblock(int fd)
{
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags < 0) return -1;
    if ((flags & O_NONBLOCK) == 0 && fcntl(fd, F_SETFL, flags | O_NONBLOCK) != 0) return -1;
    return 0;
}

static int32_t sdr_ppipe_alloc(int fd)
{
    if (fd < 0) return -1;
    if (sdr_ppipe_consume_test_alloc_fail()) return -1;
    if (sdr_ppipe_set_nonblock(fd) != 0) return -1;
    pthread_mutex_lock(&g_ppipe_mu);
    for (uint32_t i = SDR_PPIPE_MIN_IDX; i < g_ppipe_cap; i++) {
        if (!g_ppipe_slots[i].in_use) {
            if (g_ppipe_slots[i].gen == 0u) g_ppipe_slots[i].gen = 1u;
            g_ppipe_slots[i].refs = 1u;
            g_ppipe_slots[i].in_use = 1;
            __atomic_store_n(&g_ppipe_slots[i].closing, 0, __ATOMIC_RELEASE);
            g_ppipe_slots[i].fd = fd;
            g_ppipe_slots[i].wake_r = -1;
            g_ppipe_slots[i].wake_w = -1;
            int32_t tok = sdr_ppipe_make(i, g_ppipe_slots[i].gen);
            pthread_mutex_unlock(&g_ppipe_mu);
            return tok;
        }
    }
    if (g_ppipe_cap >= (1u << SDR_PPIPE_IDX_BITS)) {
        pthread_mutex_unlock(&g_ppipe_mu);
        return -1;
    }
    uint32_t ncap = (g_ppipe_cap == 0u) ? 64u : (g_ppipe_cap * 2u);
    if (ncap > (1u << SDR_PPIPE_IDX_BITS)) ncap = (1u << SDR_PPIPE_IDX_BITS);
    sdr_posix_pipe_slot_t *ns = (sdr_posix_pipe_slot_t *)realloc(g_ppipe_slots, (size_t)ncap * sizeof(*ns));
    if (ns == NULL) {
        pthread_mutex_unlock(&g_ppipe_mu);
        return -1;
    }
    memset(ns + g_ppipe_cap, 0, (size_t)(ncap - g_ppipe_cap) * sizeof(*ns));
    for (uint32_t i = g_ppipe_cap; i < ncap; i++) {
        ns[i].gen = 1u;
        ns[i].fd = -1;
        ns[i].wake_r = -1;
        ns[i].wake_w = -1;
    }
    uint32_t idx = (g_ppipe_cap < SDR_PPIPE_MIN_IDX) ? SDR_PPIPE_MIN_IDX : g_ppipe_cap;
    g_ppipe_slots = ns;
    g_ppipe_cap = ncap;
    ns[idx].refs = 1u;
    ns[idx].in_use = 1;
    __atomic_store_n(&ns[idx].closing, 0, __ATOMIC_RELEASE);
    ns[idx].fd = fd;
    ns[idx].wake_r = -1;
    ns[idx].wake_w = -1;
    int32_t tok = sdr_ppipe_make(idx, ns[idx].gen);
    pthread_mutex_unlock(&g_ppipe_mu);
    return tok;
}
#endif

static int sdr_ppipe_acquire(int32_t tok, int *out_is_stdio, sdr_posix_pipe_slot_t **out_slot)
{
    if (out_is_stdio != NULL) *out_is_stdio = 0;
    if (out_slot != NULL) *out_slot = NULL;
    if (tok >= 0 && tok < 3) {
        if (out_is_stdio != NULL) *out_is_stdio = 1;
        return (int)tok;
    }
    if (tok < 3) return -1;
    uint32_t idx = sdr_ppipe_idx(tok);
    uint32_t gen = sdr_ppipe_gen(tok);
    if (idx < SDR_PPIPE_MIN_IDX || gen == 0u) return -1;
    int fd = -1;
    pthread_mutex_lock(&g_ppipe_mu);
    if (idx < g_ppipe_cap) {
        sdr_posix_pipe_slot_t *s = &g_ppipe_slots[idx];
        if (s->in_use && s->gen == gen && !__atomic_load_n(&s->closing, __ATOMIC_ACQUIRE)) {
            s->refs++;
            fd = s->fd;
            if (out_slot != NULL) *out_slot = s;
        }
    }
    pthread_mutex_unlock(&g_ppipe_mu);
    return fd;
}

static int sdr_ppipe_release_tok(int32_t tok, int is_stdio)
{
    if (is_stdio || tok < 3) return 0;
    uint32_t idx = sdr_ppipe_idx(tok);
    uint32_t gen = sdr_ppipe_gen(tok);
    int fd_to_close = -1;
    int wake_r_to_close = -1;
    int wake_w_to_close = -1;
    pthread_mutex_lock(&g_ppipe_mu);
    if (idx >= SDR_PPIPE_MIN_IDX && idx < g_ppipe_cap) {
        sdr_posix_pipe_slot_t *s = &g_ppipe_slots[idx];
        if (s->in_use && s->gen == gen && s->refs > 0u) {
            s->refs--;
            if (s->refs == 0u && __atomic_load_n(&s->closing, __ATOMIC_ACQUIRE) != 0) {
                fd_to_close = s->fd;
                wake_r_to_close = s->wake_r;
                wake_w_to_close = s->wake_w;
                s->fd = -1;
                s->wake_r = -1;
                s->wake_w = -1;
                s->in_use = 0;
                __atomic_store_n(&s->closing, 0, __ATOMIC_RELEASE);
                s->gen = sdr_ppipe_next_gen(s->gen);
            }
        }
    }
    pthread_mutex_unlock(&g_ppipe_mu);
    if (wake_w_to_close >= 0) close(wake_w_to_close);
    if (wake_r_to_close >= 0) close(wake_r_to_close);
    if (fd_to_close >= 0) return close(fd_to_close);
    return 0;
}

/* Lazily create a close-broadcast wake pipe for synchronous poll waiters.
 * Returns wake_r (>= 0) while open, or -1 if closing/invalid.
 * Caller MUST hold a `refs` reference from `sdr_ppipe_acquire`. */
static int sdr_ppipe_ensure_wake_r(int32_t tok)
{
    if (tok < 3) return -1;
    uint32_t idx = sdr_ppipe_idx(tok);
    uint32_t gen = sdr_ppipe_gen(tok);
    if (idx < SDR_PPIPE_MIN_IDX || gen == 0u) return -1;

    pthread_mutex_lock(&g_ppipe_mu);
    if (idx >= g_ppipe_cap) {
        pthread_mutex_unlock(&g_ppipe_mu);
        return -1;
    }
    sdr_posix_pipe_slot_t *s = &g_ppipe_slots[idx];
    if (!s->in_use || s->gen != gen || __atomic_load_n(&s->closing, __ATOMIC_ACQUIRE)) {
        pthread_mutex_unlock(&g_ppipe_mu);
        return -1;
    }
    if (s->wake_r >= 0) {
        int wr = s->wake_r;
        pthread_mutex_unlock(&g_ppipe_mu);
        return wr;
    }
    pthread_mutex_unlock(&g_ppipe_mu);

    int wp[2] = {-1, -1};
#if defined(__linux__)
    if (pipe2(wp, O_CLOEXEC | O_NONBLOCK) != 0) return -1;
#else
    if (pipe(wp) != 0) return -1;
    (void)fcntl(wp[0], F_SETFD, FD_CLOEXEC);
    (void)fcntl(wp[1], F_SETFD, FD_CLOEXEC);
    (void)fcntl(wp[0], F_SETFL, fcntl(wp[0], F_GETFL, 0) | O_NONBLOCK);
    (void)fcntl(wp[1], F_SETFL, fcntl(wp[1], F_GETFL, 0) | O_NONBLOCK);
#endif

    int out_r = -1;
    int close_pair = 0;
    pthread_mutex_lock(&g_ppipe_mu);
    if (idx < g_ppipe_cap) {
        sdr_posix_pipe_slot_t *s2 = &g_ppipe_slots[idx];
        if (!s2->in_use || s2->gen != gen || __atomic_load_n(&s2->closing, __ATOMIC_ACQUIRE)) {
            close_pair = 1;
        } else if (s2->wake_r >= 0) {
            out_r = s2->wake_r;
            close_pair = 1;
        } else {
            s2->wake_r = wp[0];
            s2->wake_w = wp[1];
            out_r = wp[0];
        }
    } else {
        close_pair = 1;
    }
    pthread_mutex_unlock(&g_ppipe_mu);
    if (close_pair) {
        close(wp[0]);
        close(wp[1]);
    }
    return out_r;
}

int sdr_proc_posix_is_canonical_pipe(int64_t tok)
{
    if (tok < 3 || tok > (int64_t)INT32_MAX) return 0;
    int32_t t = (int32_t)tok;
    return (sdr_ppipe_idx(t) >= SDR_PPIPE_MIN_IDX && sdr_ppipe_gen(t) != 0u) ? 1 : 0;
}

int sdr_proc_posix_acquire_fd(int64_t tok)
{
    if (!sdr_proc_posix_is_canonical_pipe(tok)) return -1;
    return sdr_ppipe_acquire((int32_t)tok, NULL, NULL);
}

void sdr_proc_posix_release_fd(int64_t tok)
{
    if (!sdr_proc_posix_is_canonical_pipe(tok)) return;
    (void)sdr_ppipe_release_tok((int32_t)tok, 0);
}

static int sdr_ppipe_is_closing(int32_t tok)
{
    uint32_t idx = sdr_ppipe_idx(tok);
    uint32_t gen = sdr_ppipe_gen(tok);
    int closing = 1;
    pthread_mutex_lock(&g_ppipe_mu);
    if (idx >= SDR_PPIPE_MIN_IDX && idx < g_ppipe_cap) {
        sdr_posix_pipe_slot_t *s = &g_ppipe_slots[idx];
        if (s->in_use && s->gen == gen && !__atomic_load_n(&s->closing, __ATOMIC_ACQUIRE)) {
            closing = 0;
        }
    }
    pthread_mutex_unlock(&g_ppipe_mu);
    return closing;
}

static pthread_once_t sdr_sigpipe_once = PTHREAD_ONCE_INIT;

static void sdr_sigpipe_ignore_init(void)
{
    struct sigaction cur;
    if (sigaction(SIGPIPE, NULL, &cur) == 0 && cur.sa_handler == SIG_DFL) {
        struct sigaction ign;
        memset(&ign, 0, sizeof(ign));
        ign.sa_handler = SIG_IGN;
        sigemptyset(&ign.sa_mask);
        (void)sigaction(SIGPIPE, &ign, NULL);
    }
}

static void sdr_ensure_sigpipe_ignored(void)
{
    pthread_once(&sdr_sigpipe_once, sdr_sigpipe_ignore_init);
}

#if !(defined(__APPLE__) && TARGET_OS_IPHONE)
static char **sdr_host_environ(void)
{
#if defined(__APPLE__)
    char ***ep = _NSGetEnviron();
    return (ep != NULL) ? *ep : NULL;
#else
    return environ;
#endif
}

static int sdr_dup_above_stdio(int fd)
{
    if (fd >= 3) return fd;
#ifdef F_DUPFD_CLOEXEC
    int hi = fcntl(fd, F_DUPFD_CLOEXEC, 3);
#else
    int hi = fcntl(fd, F_DUPFD, 3);
    if (hi >= 0) (void)fcntl(hi, F_SETFD, FD_CLOEXEC);
#endif
    if (hi >= 0) {
        close(fd);
        return hi;
    }
    return fd;
}

static int sdr_make_pipe(int fds[2])
{
    sdr_ensure_sigpipe_ignored();
#if defined(__linux__)
    if (pipe2(fds, O_CLOEXEC) != 0) return -1;
#else
    if (pipe(fds) != 0) return -1;
    (void)fcntl(fds[0], F_SETFD, FD_CLOEXEC);
    (void)fcntl(fds[1], F_SETFD, FD_CLOEXEC);
#endif
    fds[0] = sdr_dup_above_stdio(fds[0]);
    fds[1] = sdr_dup_above_stdio(fds[1]);
#ifdef F_SETNOSIGPIPE
    (void)fcntl(fds[1], F_SETNOSIGPIPE, 1);
#endif
    return 0;
}

static int sdr_env_key_matches(const char *entry, const char *override_entry)
{
    const char *eq = strchr(override_entry, '=');
    if (eq == NULL) return 0;
    size_t klen = (size_t)(eq - override_entry);
    return strncmp(entry, override_entry, klen) == 0 && entry[klen] == '=';
}
#endif

int32_t sdr_proc_spawn(
    const char *program,
    const void *arg_blob,
    int32_t argc,
    const char *cwd,
    int32_t env_mode,
    const void *env_blob,
    int32_t envc,
    int32_t stdio_packed,
    int32_t own_group,
    void *out_ints
)
{
#if defined(__APPLE__) && TARGET_OS_IPHONE
    (void)program;
    (void)arg_blob;
    (void)argc;
    (void)cwd;
    (void)env_mode;
    (void)env_blob;
    (void)envc;
    (void)stdio_packed;
    (void)own_group;
    (void)out_ints;
    return -1;
#else
    if (program == NULL || program[0] == '\0' || argc < 1 || out_ints == NULL) {
        return -1;
    }

    int stdin_mode = stdio_packed & 3;
    int stdout_mode = (stdio_packed >> 2) & 3;
    int stderr_mode = (stdio_packed >> 4) & 3;

    int in_pipe[2] = {-1, -1};
    int out_pipe[2] = {-1, -1};
    int err_pipe[2] = {-1, -1};
    int32_t in_tok = -1, out_tok = -1, err_tok = -1;

    if (stdin_mode == 2 && sdr_make_pipe(in_pipe) != 0) goto fail_pipes;
    if (stdout_mode == 2 && sdr_make_pipe(out_pipe) != 0) goto fail_pipes;
    if (stderr_mode == 2 && sdr_make_pipe(err_pipe) != 0) goto fail_pipes;

    /* Prepare & allocate parent-side pipe slots BEFORE posix_spawnp so any
     * non-blocking setup or table-allocation failure cleanly aborts without
     * spawning an orphaned child or returning a partial Child with missing pipes. */
    if (in_pipe[1] >= 0) {
        in_tok = sdr_ppipe_alloc(in_pipe[1]);
        if (in_tok < 0) goto fail_pipes;
        in_pipe[1] = -1; /* ownership transferred to in_tok */
    }
    if (out_pipe[0] >= 0) {
        out_tok = sdr_ppipe_alloc(out_pipe[0]);
        if (out_tok < 0) goto fail_pipes;
        out_pipe[0] = -1; /* ownership transferred to out_tok */
    }
    if (err_pipe[0] >= 0) {
        err_tok = sdr_ppipe_alloc(err_pipe[0]);
        if (err_tok < 0) goto fail_pipes;
        err_pipe[0] = -1; /* ownership transferred to err_tok */
    }

    char **argv = (char **)calloc((size_t)argc + 1u, sizeof(char *));
    if (argv == NULL) goto fail_pipes;
    {
        const char *p = (const char *)arg_blob;
        for (int32_t i = 0; i < argc; i++) {
            argv[i] = (char *)p;
            p += strlen(p) + 1;
        }
        argv[argc] = NULL;
    }

    char **custom_envp = NULL;
    char **spawn_envp = sdr_host_environ();
    char *empty_env[1] = {NULL};
    if (spawn_envp == NULL) spawn_envp = empty_env;

    if (env_mode == 2) {
        int32_t n = (envc > 0) ? envc : 0;
        custom_envp = (char **)calloc((size_t)n + 1u, sizeof(char *));
        if (custom_envp == NULL) {
            free(argv);
            goto fail_pipes;
        }
        const char *p = (const char *)env_blob;
        for (int32_t i = 0; i < n; i++) {
            custom_envp[i] = (char *)p;
            p += strlen(p) + 1;
        }
        custom_envp[n] = NULL;
        spawn_envp = custom_envp;
    } else if (env_mode == 1 && envc > 0) {
        size_t base_count = 0;
        if (spawn_envp != NULL) {
            while (spawn_envp[base_count] != NULL) base_count++;
        }
        char **ov_ptrs = (char **)calloc((size_t)envc, sizeof(char *));
        custom_envp = (char **)calloc(base_count + (size_t)envc + 1u, sizeof(char *));
        if (ov_ptrs == NULL || custom_envp == NULL) {
            free(ov_ptrs);
            free(custom_envp);
            free(argv);
            goto fail_pipes;
        }
        const char *p = (const char *)env_blob;
        for (int32_t i = 0; i < envc; i++) {
            ov_ptrs[i] = (char *)p;
            p += strlen(p) + 1;
        }
        size_t out_idx = 0;
        for (size_t b = 0; b < base_count; b++) {
            int overridden = 0;
            for (int32_t i = 0; i < envc; i++) {
                if (sdr_env_key_matches(spawn_envp[b], ov_ptrs[i])) {
                    overridden = 1;
                    break;
                }
            }
            if (!overridden) {
                custom_envp[out_idx++] = spawn_envp[b];
            }
        }
        for (int32_t i = 0; i < envc; i++) {
            /* Keep only the last override if duplicate keys were passed */
            int shadowed_later = 0;
            for (int32_t j = i + 1; j < envc; j++) {
                if (sdr_env_key_matches(ov_ptrs[i], ov_ptrs[j])) {
                    shadowed_later = 1;
                    break;
                }
            }
            if (!shadowed_later) {
                custom_envp[out_idx++] = ov_ptrs[i];
            }
        }
        custom_envp[out_idx] = NULL;
        free(ov_ptrs);
        spawn_envp = custom_envp;
    }

    posix_spawn_file_actions_t actions;
    posix_spawnattr_t attr;
    if (posix_spawn_file_actions_init(&actions) != 0) {
        free(custom_envp);
        free(argv);
        goto fail_pipes;
    }
    if (posix_spawnattr_init(&attr) != 0) {
        posix_spawn_file_actions_destroy(&actions);
        free(custom_envp);
        free(argv);
        goto fail_pipes;
    }

    int rc = 0;
    if (own_group != 0) {
        rc = posix_spawnattr_setflags(&attr, POSIX_SPAWN_SETPGROUP);
        if (rc == 0) rc = posix_spawnattr_setpgroup(&attr, 0);
    }

    if (rc == 0 && cwd != NULL && cwd[0] != '\0') {
#if defined(__ANDROID__) && (!defined(__ANDROID_API__) || __ANDROID_API__ < 34)
        /* Android Bionic introduced posix_spawn_file_actions_addchdir_np in API 34. */
        rc = ENOSYS;
#else
        rc = posix_spawn_file_actions_addchdir_np(&actions, cwd);
#endif
    }

    if (rc == 0) {
        if (stdin_mode == 1) {
            rc = posix_spawn_file_actions_addopen(&actions, STDIN_FILENO, "/dev/null", O_RDONLY, 0);
        } else if (stdin_mode == 2) {
            rc = posix_spawn_file_actions_adddup2(&actions, in_pipe[0], STDIN_FILENO);
        }
    }
    if (rc == 0) {
        if (stdout_mode == 1) {
            rc = posix_spawn_file_actions_addopen(&actions, STDOUT_FILENO, "/dev/null", O_WRONLY, 0);
        } else if (stdout_mode == 2) {
            rc = posix_spawn_file_actions_adddup2(&actions, out_pipe[1], STDOUT_FILENO);
        }
    }
    if (rc == 0) {
        if (stderr_mode == 1) {
            rc = posix_spawn_file_actions_addopen(&actions, STDERR_FILENO, "/dev/null", O_WRONLY, 0);
        } else if (stderr_mode == 2) {
            rc = posix_spawn_file_actions_adddup2(&actions, err_pipe[1], STDERR_FILENO);
        }
    }

    pid_t pid = -1;
    if (rc == 0) {
        rc = posix_spawnp(&pid, program, &actions, &attr, argv, spawn_envp);
    }

    posix_spawnattr_destroy(&attr);
    posix_spawn_file_actions_destroy(&actions);
    free(custom_envp);
    free(argv);

    if (rc != 0 || pid <= 0) {
        goto fail_pipes;
    }

    /* Close child-side pipe ends in parent */
    if (in_pipe[0] >= 0) close(in_pipe[0]);
    if (out_pipe[1] >= 0) close(out_pipe[1]);
    if (err_pipe[1] >= 0) close(err_pipe[1]);

    int32_t *out = (int32_t *)out_ints;
    out[0] = (int32_t)pid;
    out[1] = in_tok;
    out[2] = out_tok;
    out[3] = err_tok;
    return 0;

fail_pipes:
    if (in_tok >= 0) (void)sdr_pipe_close(in_tok);
    if (out_tok >= 0) (void)sdr_pipe_close(out_tok);
    if (err_tok >= 0) (void)sdr_pipe_close(err_tok);
    if (in_pipe[0] >= 0) close(in_pipe[0]);
    if (in_pipe[1] >= 0) close(in_pipe[1]);
    if (out_pipe[0] >= 0) close(out_pipe[0]);
    if (out_pipe[1] >= 0) close(out_pipe[1]);
    if (err_pipe[0] >= 0) close(err_pipe[0]);
    if (err_pipe[1] >= 0) close(err_pipe[1]);
    return -1;
#endif
}

#if !(defined(__APPLE__) && TARGET_OS_IPHONE)
static int64_t sdr_decode_wait_status(int status)
{
    if (WIFEXITED(status)) {
        return (1LL << 32) | (int64_t)(uint32_t)WEXITSTATUS(status);
    }
    if (WIFSIGNALED(status)) {
        return (2LL << 32) | (int64_t)(uint32_t)WTERMSIG(status);
    }
    return (1LL << 32);
}
#endif

int64_t sdr_proc_wait(int32_t pid, int32_t nohang)
{
#if defined(__APPLE__) && TARGET_OS_IPHONE
    (void)pid;
    (void)nohang;
    return -1;
#else
    if (pid <= 0) return -1;
    int opts = (nohang != 0) ? WNOHANG : 0;
    for (;;) {
        int status = 0;
        pid_t r = waitpid((pid_t)pid, &status, opts);
        if (r == 0) return 0;
        if (r > 0) {
            if (WIFSTOPPED(status)) {
                if (nohang != 0) return 0;
                continue;
            }
            return sdr_decode_wait_status(status);
        }
        if (errno == EINTR) continue;
        return -1;
    }
#endif
}

int64_t sdr_proc_wait_timeout(int32_t pid, int32_t timeout_ms)
{
#if defined(__APPLE__) && TARGET_OS_IPHONE
    (void)pid;
    (void)timeout_ms;
    return -1;
#else
    if (pid <= 0) return -1;
    int64_t first = sdr_proc_wait(pid, 1);
    if (first != 0 || timeout_ms <= 0) return first;

    int64_t deadline_ns = sdr_sys_time_mono_ns() + (int64_t)timeout_ms * 1000000LL;

#if defined(__APPLE__)
    int kq = kqueue();
    if (kq >= 0) {
        (void)fcntl(kq, F_SETFD, FD_CLOEXEC);
        struct kevent kev;
        EV_SET(&kev, (uintptr_t)pid, EVFILT_PROC, EV_ADD | EV_ENABLE | EV_ONESHOT, NOTE_EXIT, 0, NULL);
        int reg = kevent(kq, &kev, 1, NULL, 0, NULL);
        if (reg == 0) {
            for (;;) {
                int64_t rem_ns = deadline_ns - sdr_sys_time_mono_ns();
                if (rem_ns <= 0) {
                    close(kq);
                    return sdr_proc_wait(pid, 1);
                }
                struct timespec ts;
                ts.tv_sec = (time_t)(rem_ns / 1000000000LL);
                ts.tv_nsec = (long)(rem_ns % 1000000000LL);
                struct kevent out_ev;
                int nev = kevent(kq, NULL, 0, &out_ev, 1, &ts);
                if (nev > 0) {
                    close(kq);
                    return sdr_proc_wait(pid, 0);
                }
                if (nev == 0) {
                    close(kq);
                    return sdr_proc_wait(pid, 1);
                }
                if (errno == EINTR) continue;
                close(kq);
                return sdr_proc_wait(pid, 1);
            }
        } else if (errno == ESRCH) {
            close(kq);
            return sdr_proc_wait(pid, 0);
        }
        close(kq);
    }
#endif

    int slice_ms = 1;
    for (;;) {
        int64_t rem_ns = deadline_ns - sdr_sys_time_mono_ns();
        if (rem_ns <= 0) {
            return sdr_proc_wait(pid, 1);
        }
        int rem_ms = (int)((rem_ns + 999999LL) / 1000000LL);
        int wait_ms = (slice_ms < rem_ms) ? slice_ms : rem_ms;
        (void)poll(NULL, 0, wait_ms);
        int64_t st = sdr_proc_wait(pid, 1);
        if (st != 0) return st;
        if (slice_ms < 4) slice_ms *= 2;
    }
#endif
}

int32_t sdr_proc_signal(int32_t pid, int32_t sig_kind, int32_t own_group)
{
#if defined(__APPLE__) && TARGET_OS_IPHONE
    (void)pid;
    (void)sig_kind;
    (void)own_group;
    return -1;
#else
    if (pid <= 0) return -1;
    int sig = SIGTERM;
    if (sig_kind == 1) sig = SIGKILL;
    else if (sig_kind == 2) sig = SIGINT;

    if (own_group != 0) {
        if (kill(-(pid_t)pid, sig) == 0) return 0;
        if (errno == ESRCH) {
            return (kill((pid_t)pid, sig) == 0 || errno == ESRCH) ? 0 : -1;
        }
    }
    if (kill((pid_t)pid, sig) == 0 || errno == ESRCH) return 0;
    return -1;
#endif
}

int32_t sdr_pipe_read(int32_t fd, void *buf, int32_t cap)
{
    if (fd < 0 || buf == NULL || cap <= 0) return -1;
    int is_stdio = 0;
    int os_fd = sdr_ppipe_acquire(fd, &is_stdio, NULL);
    if (os_fd < 0) return -1;
    int32_t out = -1;
    for (;;) {
        if (!is_stdio && sdr_ppipe_is_closing(fd)) break;
        ssize_t n = read(os_fd, buf, (size_t)cap);
        if (n >= 0) { out = (int32_t)n; break; }
        int err = errno;
        if (err == EINTR) continue;
        if (!is_stdio && (err == EAGAIN || err == EWOULDBLOCK)) {
            int wake_r = sdr_ppipe_ensure_wake_r(fd);
            if (wake_r < 0) break; /* closing or unable to arm wake pipe */
            struct pollfd pfds[2];
            pfds[0].fd = os_fd;
            pfds[0].events = POLLIN;
            pfds[0].revents = 0;
            pfds[1].fd = wake_r;
            pfds[1].events = POLLIN;
            pfds[1].revents = 0;
            int r = poll(pfds, 2, -1);
            if (r > 0) {
                if (pfds[1].revents != 0 || sdr_ppipe_is_closing(fd)) break;
                continue;
            }
            if (r < 0 && errno == EINTR) continue;
            break;
        }
        break;
    }
    (void)sdr_ppipe_release_tok(fd, is_stdio);
    return out;
}

int32_t sdr_pipe_write(int32_t fd, const void *buf, int32_t len)
{
    if (fd < 0) return -1;
    if (buf == NULL || len <= 0) return 0;
    sdr_ensure_sigpipe_ignored();
    int is_stdio = 0;
    int os_fd = sdr_ppipe_acquire(fd, &is_stdio, NULL);
    if (os_fd < 0) return -1;
    if (is_stdio) {
        return (sdr_sys_fd_write(os_fd, buf, (int64_t)len) == (int64_t)len) ? len : -1;
    }
    const unsigned char *p = (const unsigned char *)buf;
    int32_t rem = len;
    int32_t out = len;
    while (rem > 0) {
        if (sdr_ppipe_is_closing(fd)) { out = -1; break; }
        ssize_t n = write(os_fd, p, (size_t)rem);
        if (n > 0) {
            p += n;
            rem -= (int32_t)n;
            continue;
        }
        if (n == 0) { out = -1; break; }
        int err = errno;
        if (err == EINTR) continue;
        if (err == EAGAIN || err == EWOULDBLOCK) {
            int wake_r = sdr_ppipe_ensure_wake_r(fd);
            if (wake_r < 0) { out = -1; break; }
            struct pollfd pfds[2];
            pfds[0].fd = os_fd;
            pfds[0].events = POLLOUT;
            pfds[0].revents = 0;
            pfds[1].fd = wake_r;
            pfds[1].events = POLLIN;
            pfds[1].revents = 0;
            int r = poll(pfds, 2, -1);
            if (r > 0) {
                if (pfds[1].revents != 0 || sdr_ppipe_is_closing(fd)) { out = -1; break; }
                continue;
            }
            if (r < 0 && errno == EINTR) continue;
            out = -1;
            break;
        }
        out = -1;
        break;
    }
    (void)sdr_ppipe_release_tok(fd, is_stdio);
    return out;
}

int32_t sdr_pipe_try_read(int32_t fd, void *buf, int32_t cap)
{
    if (buf == NULL || cap < 0) return SDR_IO_INVALID_ARG;
    if (cap == 0) return 0;
    if (fd < 3) return SDR_IO_INVALID_ARG;
    int os_fd = sdr_ppipe_acquire(fd, NULL, NULL);
    if (os_fd < 0) return SDR_IO_CLOSED;
    int32_t out = SDR_IO_ERR_GENERIC;
    for (;;) {
        if (sdr_ppipe_is_closing(fd)) { out = SDR_IO_CLOSED; break; }
        ssize_t n = read(os_fd, buf, (size_t)cap);
        if (n >= 0) { out = (int32_t)n; break; }
        int err = errno;
        if (err == EINTR) continue;
        out = sdr_io_err_from_errno(err);
        break;
    }
    (void)sdr_ppipe_release_tok(fd, 0);
    return out;
}

int32_t sdr_pipe_try_write(int32_t fd, const void *buf, int32_t len)
{
    if (buf == NULL || len < 0) return SDR_IO_INVALID_ARG;
    if (len == 0) return 0;
    if (fd < 3) return SDR_IO_INVALID_ARG;
    sdr_ensure_sigpipe_ignored();
    int os_fd = sdr_ppipe_acquire(fd, NULL, NULL);
    if (os_fd < 0) return SDR_IO_CLOSED;
    int32_t out = SDR_IO_ERR_GENERIC;
    for (;;) {
        if (sdr_ppipe_is_closing(fd)) { out = SDR_IO_CLOSED; break; }
        ssize_t n = write(os_fd, buf, (size_t)len);
        if (n >= 0) { out = (int32_t)n; break; }
        int err = errno;
        if (err == EINTR) continue;
        out = sdr_io_err_from_errno(err);
        break;
    }
    (void)sdr_ppipe_release_tok(fd, 0);
    return out;
}

int32_t sdr_pipe_write_start(int32_t fd, const void *buf, int32_t len, int64_t *out_op)
{
    if (out_op != NULL) *out_op = 0;
    return sdr_pipe_try_write(fd, buf, len);
}

int32_t sdr_pipe_write_poll(int32_t fd, int64_t op_raw)
{
    (void)fd;
    (void)op_raw;
    return SDR_IO_INVALID_ARG;
}

void sdr_pipe_write_cancel(int32_t fd, int64_t op_raw)
{
    (void)fd;
    (void)op_raw;
}

int32_t sdr_pipe_cancel_write(int32_t fd)
{
    (void)fd;
    return 0;
}

int32_t sdr_pipe_close(int32_t fd)
{
    if (fd < 3) return 0;
    uint32_t idx = sdr_ppipe_idx(fd);
    uint32_t gen = sdr_ppipe_gen(fd);
    if (idx < SDR_PPIPE_MIN_IDX || gen == 0u) return 0;
    int owned = 0;
    int wake_w_to_close = -1;
    pthread_mutex_lock(&g_ppipe_mu);
    if (idx < g_ppipe_cap) {
        sdr_posix_pipe_slot_t *s = &g_ppipe_slots[idx];
        if (s->in_use && s->gen == gen && !__atomic_load_n(&s->closing, __ATOMIC_ACQUIRE)) {
            __atomic_store_n(&s->closing, 1, __ATOMIC_RELEASE);
            wake_w_to_close = s->wake_w;
            s->wake_w = -1;
            owned = 1;
        }
    }
    pthread_mutex_unlock(&g_ppipe_mu);
    if (!owned) return 0;
    /* Broadcast close to ALL blocked synchronous readers/writers via wake pipe EOF */
    if (wake_w_to_close >= 0) {
        unsigned char b = 1;
        (void)write(wake_w_to_close, &b, 1);
        close(wake_w_to_close);
    }
    sdr_proc_fiber_close_fn hook = __atomic_load_n(&_sdr_proc_fiber_close_hook, __ATOMIC_ACQUIRE);
    if (hook != NULL) {
        hook(SDR_POLL_SRC_PIPE_HANDLE, (int64_t)fd, -1);
    }
    return (sdr_ppipe_release_tok(fd, 0) == 0) ? 0 : -1;
}

int32_t sdr_pipe_poll2(int32_t fd0, int32_t fd1, int32_t timeout_ms)
{
    int is_std0 = 0, is_std1 = 0;
    int os0 = (fd0 >= 0) ? sdr_ppipe_acquire(fd0, &is_std0, NULL) : -1;
    int os1 = (fd1 >= 0) ? sdr_ppipe_acquire(fd1, &is_std1, NULL) : -1;

    struct pollfd pfds[4];
    int map[4] = {0, 0, 0, 0};
    nfds_t nfds = 0;

    if (os0 >= 0) {
        pfds[nfds].fd = os0;
        pfds[nfds].events = POLLIN;
        pfds[nfds].revents = 0;
        map[nfds] = 1;
        nfds++;
        if (!is_std0) {
            int w0 = sdr_ppipe_ensure_wake_r(fd0);
            if (w0 >= 0) {
                pfds[nfds].fd = w0;
                pfds[nfds].events = POLLIN;
                pfds[nfds].revents = 0;
                map[nfds] = 1;
                nfds++;
            }
        }
    }
    if (os1 >= 0) {
        pfds[nfds].fd = os1;
        pfds[nfds].events = POLLIN;
        pfds[nfds].revents = 0;
        map[nfds] = 2;
        nfds++;
        if (!is_std1) {
            int w1 = sdr_ppipe_ensure_wake_r(fd1);
            if (w1 >= 0) {
                pfds[nfds].fd = w1;
                pfds[nfds].events = POLLIN;
                pfds[nfds].revents = 0;
                map[nfds] = 2;
                nfds++;
            }
        }
    }
    if (nfds == 0) {
        if (os0 >= 0) (void)sdr_ppipe_release_tok(fd0, is_std0);
        if (os1 >= 0) (void)sdr_ppipe_release_tok(fd1, is_std1);
        return 0;
    }

    int64_t deadline_ns = (timeout_ms >= 0)
        ? (sdr_sys_time_mono_ns() + (int64_t)timeout_ms * 1000000LL)
        : -1;

    int32_t ret = 0;
    for (;;) {
        int wait_ms = -1;
        if (deadline_ns >= 0) {
            int64_t rem_ns = deadline_ns - sdr_sys_time_mono_ns();
            if (rem_ns <= 0) wait_ms = 0;
            else wait_ms = (int)((rem_ns + 999999LL) / 1000000LL);
        }
        int r = poll(pfds, nfds, wait_ms);
        if (r > 0) {
            int32_t mask = 0;
            for (nfds_t i = 0; i < nfds; i++) {
                if (pfds[i].revents & (POLLIN | POLLHUP | POLLERR | POLLNVAL)) {
                    mask |= map[i];
                }
            }
            ret = mask;
            break;
        }
        if (r == 0) { ret = 0; break; }
        if (errno == EINTR) continue;
        ret = -1;
        break;
    }
    if (os0 >= 0) (void)sdr_ppipe_release_tok(fd0, is_std0);
    if (os1 >= 0) (void)sdr_ppipe_release_tok(fd1, is_std1);
    return ret;
}

int32_t sdr_proc_signal_group_only(int32_t pgid, int32_t sig_kind)
{
#if defined(__APPLE__) && TARGET_OS_IPHONE
    (void)pgid;
    (void)sig_kind;
    return -1;
#else
    if (pgid <= 0) return -1;
    int sig = SIGTERM;
    if (sig_kind == 1) sig = SIGKILL;
    else if (sig_kind == 2) sig = SIGINT;
    // Strictly signal the process group `-pgid`; NEVER fall back to `+pgid`
    // so an unrelated recycled PID can never be signaled.
    if (kill(-(pid_t)pgid, sig) == 0 || errno == ESRCH) return 0;
    return -1;
#endif
}

int32_t sdr_proc_poll_exited_no_reap(int32_t pid)
{
#if defined(__APPLE__) && TARGET_OS_IPHONE
    (void)pid;
    return 0;
#else
    if (pid <= 0) return 0;
    siginfo_t si;
    memset(&si, 0, sizeof(si));
    for (;;) {
        int r = waitid(P_PID, (id_t)pid, &si, WEXITED | WNOHANG | WNOWAIT);
        if (r == 0) {
            return (si.si_pid == (pid_t)pid) ? 1 : 0;
        }
        if (errno == EINTR) continue;
        return -1;
    }
#endif
}

static volatile sig_atomic_t g_gs_watch_stop = 0;

static void sdr_watch_sig_handler(int sig)
{
    (void)sig;
    g_gs_watch_stop = 1;
}

void sdr_watch_install_signal_handlers(void)
{
    g_gs_watch_stop = 0;
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = sdr_watch_sig_handler;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = 0;
    (void)sigaction(SIGINT, &sa, NULL);
    (void)sigaction(SIGTERM, &sa, NULL);
}

int32_t sdr_watch_should_stop(void)
{
    return g_gs_watch_stop ? 1 : 0;
}

void sdr_proc_test_set_win_submit_delay_ms(int32_t ms)
{
    (void)ms;
}

void sdr_proc_test_set_win_pre_begin_delay_ms(int32_t ms)
{
    (void)ms;
}

void sdr_proc_test_set_win_post_submit_delay_ms(int32_t ms)
{
    (void)ms;
}

void sdr_proc_test_set_win_sync_read_delay_ms(int32_t ms)
{
    (void)ms;
}

#endif /* !defined(_WIN32) */

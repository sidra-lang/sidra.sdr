/* Sidra Thin On-Demand Cross-Platform Netpoller (`runtime/sdr_os_poll.c`)
 *
 * Independent static-archive member pulled in only when a program uses `sys.poll`.
 *
 * Backends:
 *   - Linux:       `epoll_create1` + `epoll_ctl` + `epoll_wait` + `eventfd` coalescing Waker
 *   - macOS/iOS/BSD: `kqueue` + `kevent` (same-fd coalescing + Oneshot dual-filter disarm) + `EVFILT_USER` Waker
 *   - Windows:     `CreateIoCompletionPort` + `NtDeviceIoControlFile(IOCTL_AFD_POLL)` on `\Device\Afd\Sidra`
 *                  with `SIO_BASE_HANDLE` LSP unwrapping, safe IRP/OVERLAPPED lifecycle, and
 *                  `PostQueuedCompletionStatus` coalescing Waker.
 */

#include "include/sdr_os_io.h"

#if defined(_WIN32)

#include "include/sdr_win32_internal.h"
#include <stdio.h>

#if defined(_MSC_VER) || defined(__clang__)
#pragma comment(lib, "ws2_32.lib")
#endif

#ifndef SIO_BSP_HANDLE_POLL
#define SIO_BSP_HANDLE_POLL 0x4800001DUL
#endif
#ifndef SIO_BASE_HANDLE
#define SIO_BASE_HANDLE 0x48000022UL
#endif
#ifndef FILE_SKIP_SET_EVENT_ON_HANDLE
#define FILE_SKIP_SET_EVENT_ON_HANDLE 0x02
#endif

/* ---- Native NT / AFD definitions (resolved dynamically from ntdll.dll) ---- */

typedef LONG SDR_NTSTATUS;

#define SDR_STATUS_SUCCESS       ((SDR_NTSTATUS)0x00000000L)
#define SDR_STATUS_PENDING       ((SDR_NTSTATUS)0x00000103L)
#define SDR_STATUS_CANCELLED     ((SDR_NTSTATUS)0xC0000120L)
#define SDR_STATUS_NOT_FOUND     ((SDR_NTSTATUS)0xC0000225L)

typedef struct {
    USHORT Length;
    USHORT MaximumLength;
    PWSTR  Buffer;
} SDR_UNICODE_STRING;

typedef struct {
    ULONG Length;
    HANDLE RootDirectory;
    SDR_UNICODE_STRING *ObjectName;
    ULONG Attributes;
    PVOID SecurityDescriptor;
    PVOID SecurityQualityOfService;
} SDR_OBJECT_ATTRIBUTES;

typedef struct {
    union {
        SDR_NTSTATUS Status;
        PVOID Pointer;
    };
    ULONG_PTR Information;
} SDR_IO_STATUS_BLOCK;

#define SDR_IOCTL_AFD_POLL 0x00012024UL

#define SDR_AFD_POLL_RECEIVE           0x0001UL
#define SDR_AFD_POLL_RECEIVE_EXPEDITED 0x0002UL
#define SDR_AFD_POLL_SEND              0x0004UL
#define SDR_AFD_POLL_DISCONNECT        0x0008UL
#define SDR_AFD_POLL_ABORT             0x0010UL
#define SDR_AFD_POLL_LOCAL_CLOSE       0x0020UL
#define SDR_AFD_POLL_CONNECT           0x0040UL
#define SDR_AFD_POLL_ACCEPT            0x0080UL
#define SDR_AFD_POLL_CONNECT_FAIL      0x0100UL

typedef struct {
    HANDLE Handle;
    ULONG  Events;
    SDR_NTSTATUS Status;
} SDR_AFD_POLL_HANDLE_INFO;

typedef struct {
    LARGE_INTEGER Timeout;
    ULONG NumberOfHandles;
    ULONG Exclusive;
    SDR_AFD_POLL_HANDLE_INFO Handles[1];
} SDR_AFD_POLL_INFO;

typedef SDR_NTSTATUS (NTAPI *sdr_nt_create_file_fn)(
    PHANDLE FileHandle,
    ACCESS_MASK DesiredAccess,
    SDR_OBJECT_ATTRIBUTES *ObjectAttributes,
    SDR_IO_STATUS_BLOCK *IoStatusBlock,
    PLARGE_INTEGER AllocationSize,
    ULONG FileAttributes,
    ULONG ShareAccess,
    ULONG CreateDisposition,
    ULONG CreateOptions,
    PVOID EaBuffer,
    ULONG EaLength
);

typedef SDR_NTSTATUS (NTAPI *sdr_nt_device_io_control_file_fn)(
    HANDLE FileHandle,
    HANDLE Event,
    PVOID ApcRoutine,
    PVOID ApcContext,
    SDR_IO_STATUS_BLOCK *IoStatusBlock,
    ULONG IoControlCode,
    PVOID InputBuffer,
    ULONG InputBufferLength,
    PVOID OutputBuffer,
    ULONG OutputBufferLength
);

typedef SDR_NTSTATUS (NTAPI *sdr_nt_cancel_io_file_ex_fn)(
    HANDLE FileHandle,
    SDR_IO_STATUS_BLOCK *IoRequestToCancel,
    SDR_IO_STATUS_BLOCK *IoStatusBlock
);

typedef ULONG (NTAPI *sdr_rtl_ntstatus_to_dos_error_fn)(SDR_NTSTATUS Status);

static INIT_ONCE g_nt_once = INIT_ONCE_STATIC_INIT;
static sdr_nt_create_file_fn g_NtCreateFile = NULL;
static sdr_nt_device_io_control_file_fn g_NtDeviceIoControlFile = NULL;
static sdr_nt_cancel_io_file_ex_fn g_NtCancelIoFileEx = NULL;
static sdr_rtl_ntstatus_to_dos_error_fn g_RtlNtStatusToDosError = NULL;

static void sdr_poll_win_nudge_poller(int64_t poller_handle);

static BOOL CALLBACK sdr_nt_init_cb(PINIT_ONCE once, PVOID param, PVOID *ctx)
{
    (void)once;
    (void)param;
    (void)ctx;
    WSADATA wsa;
    (void)WSAStartup(MAKEWORD(2, 2), &wsa);
    HMODULE ntdll = GetModuleHandleW(L"ntdll.dll");
    if (ntdll == NULL) return FALSE;
    g_NtCreateFile = (sdr_nt_create_file_fn)(void *)GetProcAddress(ntdll, "NtCreateFile");
    g_NtDeviceIoControlFile = (sdr_nt_device_io_control_file_fn)(void *)GetProcAddress(ntdll, "NtDeviceIoControlFile");
    g_NtCancelIoFileEx = (sdr_nt_cancel_io_file_ex_fn)(void *)GetProcAddress(ntdll, "NtCancelIoFileEx");
    g_RtlNtStatusToDosError = (sdr_rtl_ntstatus_to_dos_error_fn)(void *)GetProcAddress(ntdll, "RtlNtStatusToDosError");
    if (g_NtCreateFile == NULL || g_NtDeviceIoControlFile == NULL || g_NtCancelIoFileEx == NULL) {
        return FALSE;
    }
    sdr_net_win_set_edge_nudge_hook(sdr_poll_win_nudge_poller);
    return TRUE;
}

static int sdr_ensure_nt(void)
{
    return InitOnceExecuteOnce(&g_nt_once, sdr_nt_init_cb, NULL, NULL) ? 1 : 0;
}

static SOCKET sdr_win_get_base_socket(SOCKET s)
{
    SOCKET base = INVALID_SOCKET;
    DWORD bytes = 0;
    if (WSAIoctl(s, SIO_BASE_HANDLE, NULL, 0, &base, (DWORD)sizeof(base), &bytes, NULL, NULL) == 0
        && base != INVALID_SOCKET) {
        return base;
    }
    SOCKET bsp = INVALID_SOCKET;
    if (WSAIoctl(s, SIO_BSP_HANDLE_POLL, NULL, 0, &bsp, (DWORD)sizeof(bsp), &bytes, NULL, NULL) == 0
        && bsp != INVALID_SOCKET && bsp != s) {
        if (WSAIoctl(bsp, SIO_BASE_HANDLE, NULL, 0, &base, (DWORD)sizeof(base), &bytes, NULL, NULL) == 0
            && base != INVALID_SOCKET) {
            return base;
        }
        return bsp;
    }
    return s;
}

#define SDR_WIN_KEY_AFD   ((ULONG_PTR)0)
#define SDR_WIN_KEY_WAKE  ((ULONG_PTR)1)
#define SDR_WIN_KEY_NUDGE ((ULONG_PTR)2)
#define SDR_WIN_KEY_CLOSE ((ULONG_PTR)3)
#define SDR_WIN_KEY_PIPE  ((ULONG_PTR)4)

typedef struct {
    SDR_IO_STATUS_BLOCK iosb;
    SDR_AFD_POLL_INFO   poll_info;
    uint32_t            entry_idx;
    uint64_t            entry_gen;
    uint64_t            op_gen;
} sdr_afd_op_t;

typedef struct {
    int      active;
    int32_t  src_kind;
    int64_t  raw_handle;
    int64_t  token;
    int32_t  interest;
    int32_t  mode;
    uint64_t gen;
    uint64_t op_gen;
    int      armed;
    int      needs_rearm;
    int      pipe_disarmed;
    int      edge_latched_read;
    int      edge_latched_write;
    int      edge_latched_disconnect;
    int      edge_latched_abort;
    int64_t  seen_read_wb_seq;
    int64_t  seen_write_wb_seq;
    int      oom_reg_lost;
    uint32_t oom_pipe_flags;
    sdr_afd_op_t *cur_op;
} sdr_win_entry_t;

#define SDR_POLL_CHUNK_BITS 6
#define SDR_POLL_CHUNK_SIZE (1u << SDR_POLL_CHUNK_BITS)
#define SDR_POLL_MAX_CHUNKS 256u
#define SDR_POLL_MAX_SLOTS  (SDR_POLL_CHUNK_SIZE * SDR_POLL_MAX_CHUNKS)

typedef struct {
    SRWLOCK wake_mu;
    SRWLOCK state_mu;
    uint64_t gen;
    uint32_t idx;
    uint32_t refs;
    int in_use;
    volatile LONG closed;
    int ownership_released;
    int woken;
    int nudge_pending;
    uint32_t iocp_waiters;

    HANDLE iocp;
    HANDLE afd_handle;
    uint64_t in_flight_ops;

    sdr_win_entry_t *entries;
    uint32_t entries_cap;
    uint64_t next_reg_id; /* Poller-wide monotonic registration ID (never collides across slots, fixes R3-7) */
    uint32_t pipe_scan_cursor;
    uint32_t poll_fair_turn;

    /* Shared deferred completion queue populated by targeted sync-read IOCP pumping (fixes R3-5) */
    OVERLAPPED_ENTRY *deferred_cq;
    uint32_t deferred_cq_len;
    uint32_t deferred_cq_cap;
    int deferred_wake;
} sdr_poll_slot_t;

static SRWLOCK g_table_mu = SRWLOCK_INIT;
static sdr_poll_slot_t *volatile g_chunks[SDR_POLL_MAX_CHUNKS];
static uint32_t g_num_chunks = 0;

static volatile LONG _sdr_win_test_deferred_alloc_fail = 0;
static volatile LONG _sdr_win_test_wait_entry_delay_ms = 0;

static int sdr_win_poll_consume_deferred_alloc_fail(void)
{
    LONG cur = InterlockedCompareExchange(&_sdr_win_test_deferred_alloc_fail, 0, 0);
    while (cur > 0) {
        LONG prev = InterlockedCompareExchange(&_sdr_win_test_deferred_alloc_fail, cur - 1, cur);
        if (prev == cur) return 1;
        cur = prev;
    }
    return 0;
}

static sdr_poll_slot_t *sdr_slot_by_idx(uint32_t idx)
{
    uint32_t ci = idx >> SDR_POLL_CHUNK_BITS;
    if (ci >= SDR_POLL_MAX_CHUNKS) return NULL;
    sdr_poll_slot_t *chunk = (sdr_poll_slot_t *)InterlockedCompareExchangePointer((PVOID volatile *)&g_chunks[ci], NULL, NULL);
    if (chunk == NULL) return NULL;
    return &chunk[idx & (SDR_POLL_CHUNK_SIZE - 1u)];
}

static int64_t sdr_handle_encode(uint32_t idx, uint64_t gen)
{
    return (int64_t)((gen << 16) | (uint64_t)idx);
}

static sdr_poll_slot_t *sdr_slot_acquire(int64_t handle)
{
    if (handle <= 0) return NULL;
    uint32_t idx = (uint32_t)((uint64_t)handle & 0xFFFFu);
    uint64_t gen = ((uint64_t)handle) >> 16;
    if (gen == 0u || idx >= SDR_POLL_MAX_SLOTS) return NULL;
    sdr_poll_slot_t *slot = sdr_slot_by_idx(idx);
    if (slot == NULL) return NULL;
    AcquireSRWLockExclusive(&slot->wake_mu);
    if (!slot->in_use || slot->closed || slot->gen != gen) {
        ReleaseSRWLockExclusive(&slot->wake_mu);
        return NULL;
    }
    slot->refs++;
    ReleaseSRWLockExclusive(&slot->wake_mu);
    return slot;
}

/* Drain all in-flight AFD IRPs before closing handles and recycling `slot`.
 * Returns 1 if every in-flight IRP completed cleanly and `slot` can be recycled,
 * or 0 if an unrecoverable OS IOCP error prevented draining (in which case handles
 * and `slot` remain quarantined so the kernel can never UAF an in-flight OVERLAPPED). */
static int sdr_slot_destroy_resources(sdr_poll_slot_t *slot)
{
    int64_t self_handle = sdr_handle_encode(slot->idx, slot->gen);
    if (slot->entries != NULL) {
        for (uint32_t i = 0; i < slot->entries_cap; i++) {
            if (!slot->entries[i].active) continue;
            if (slot->entries[i].src_kind == SDR_POLL_SRC_NET_HANDLE) {
                sdr_net_win_unbind_poller(slot->entries[i].raw_handle, self_handle);
            } else if (slot->entries[i].src_kind == SDR_POLL_SRC_PIPE_HANDLE) {
                sdr_proc_win_cancel_all(slot->entries[i].raw_handle);
                sdr_proc_win_unbind_iocp(slot->entries[i].raw_handle, self_handle);
            }
        }
    }
    /* First drain any completions saved in the shared deferred queue (fixes R3-5) */
    if (slot->deferred_cq != NULL && slot->deferred_cq_len > 0u) {
        for (uint32_t i = 0; i < slot->deferred_cq_len; i++) {
            OVERLAPPED_ENTRY *de = &slot->deferred_cq[i];
            if (de->lpCompletionKey == SDR_WIN_KEY_AFD && de->lpOverlapped != NULL) {
                sdr_afd_op_t *op = (sdr_afd_op_t *)(void *)de->lpOverlapped;
                free(op);
                if (slot->in_flight_ops > 0) slot->in_flight_ops--;
            } else if (de->lpCompletionKey == SDR_WIN_KEY_PIPE && de->lpOverlapped != NULL) {
                SDR_NTSTATUS pst = (SDR_NTSTATUS)de->lpOverlapped->Internal;
                DWORD werr = (pst == SDR_STATUS_SUCCESS) ? 0u
                    : ((g_RtlNtStatusToDosError != NULL) ? g_RtlNtStatusToDosError(pst) : ERROR_OPERATION_ABORTED);
                (void)sdr_proc_win_on_iocp_complete(de->lpOverlapped, de->dwNumberOfBytesTransferred, werr, NULL, NULL, NULL, NULL);
                if (slot->in_flight_ops > 0) slot->in_flight_ops--;
            }
        }
        slot->deferred_cq_len = 0u;
    }
    slot->deferred_wake = 0;
    if (slot->iocp != NULL && slot->iocp != INVALID_HANDLE_VALUE) {
        OVERLAPPED_ENTRY tmp[64];
        int err_retries = 0;
        while (slot->in_flight_ops > 0) {
            if (slot->afd_handle != NULL && slot->afd_handle != INVALID_HANDLE_VALUE) {
                (void)CancelIoEx(slot->afd_handle, NULL);
            }
            ULONG removed = 0;
            BOOL ok = GetQueuedCompletionStatusEx(slot->iocp, tmp, 64u, &removed, 5000u, FALSE);
            if (ok && removed > 0u) {
                err_retries = 0;
                for (ULONG i = 0; i < removed; i++) {
                    if (tmp[i].lpCompletionKey == SDR_WIN_KEY_AFD && tmp[i].lpOverlapped != NULL) {
                        sdr_afd_op_t *op = (sdr_afd_op_t *)(void *)tmp[i].lpOverlapped;
                        free(op);
                        if (slot->in_flight_ops > 0) slot->in_flight_ops--;
                    } else if (tmp[i].lpCompletionKey == SDR_WIN_KEY_PIPE && tmp[i].lpOverlapped != NULL) {
                        SDR_NTSTATUS pst = (SDR_NTSTATUS)tmp[i].lpOverlapped->Internal;
                        DWORD werr = (pst == SDR_STATUS_SUCCESS) ? 0u
                            : ((g_RtlNtStatusToDosError != NULL) ? g_RtlNtStatusToDosError(pst) : ERROR_OPERATION_ABORTED);
                        (void)sdr_proc_win_on_iocp_complete(tmp[i].lpOverlapped, tmp[i].dwNumberOfBytesTransferred, werr, NULL, NULL, NULL, NULL);
                        if (slot->in_flight_ops > 0) slot->in_flight_ops--;
                    }
                }
                continue;
            }
            if (!ok && GetLastError() == WAIT_TIMEOUT) {
                /* Re-issue CancelIoEx and keep draining until the kernel completes every IRP */
                continue;
            }
            if (err_retries < 8) {
                err_retries++;
                Sleep(1);
                continue;
            }
            break;
        }
    }
    if (slot->in_flight_ops > 0) {
        /* Unrecoverable IOCP failure with kernel IRPs still outstanding: quarantine slot & handles
         * rather than freeing/reusing while kernel retains pointers to sdr_afd_op_t. */
        return 0;
    }
    if (slot->afd_handle != NULL && slot->afd_handle != INVALID_HANDLE_VALUE) {
        CloseHandle(slot->afd_handle);
        slot->afd_handle = NULL;
    }
    if (slot->iocp != NULL && slot->iocp != INVALID_HANDLE_VALUE) {
        CloseHandle(slot->iocp);
        slot->iocp = NULL;
    }
    free(slot->entries);
    slot->entries = NULL;
    slot->entries_cap = 0;
    free(slot->deferred_cq);
    slot->deferred_cq = NULL;
    slot->deferred_cq_len = 0u;
    slot->deferred_cq_cap = 0u;
    slot->deferred_wake = 0;
    return 1;
}

/* Close broadcast runs under `wake_mu` while other threads may still hold refs and access
 * `deferred_cq` under `state_mu`: NEVER touch `deferred_cq` or `in_flight_ops` here (fixes R4-1). */
static void sdr_win_close_broadcast_locked(sdr_poll_slot_t *slot)
{
    if (slot->iocp != NULL && slot->iocp != INVALID_HANDLE_VALUE) {
        (void)PostQueuedCompletionStatus(slot->iocp, 0, SDR_WIN_KEY_CLOSE, NULL);
    }
}

static void sdr_slot_release(sdr_poll_slot_t *slot)
{
    int do_destroy = 0;
    AcquireSRWLockExclusive(&slot->wake_mu);
    if (slot->refs > 0u) slot->refs--;
    if (slot->closed && slot->in_use) {
        if (slot->refs == 0u) {
            do_destroy = 1;
        } else {
            /* Relay close notification in case a single batch dequeued multiple close packets */
            sdr_win_close_broadcast_locked(slot);
        }
    }
    ReleaseSRWLockExclusive(&slot->wake_mu);
    if (do_destroy) {
        if (sdr_slot_destroy_resources(slot)) {
            AcquireSRWLockExclusive(&slot->wake_mu);
            slot->gen = (slot->gen >= 0x3FFFFFFFFFFFULL) ? 1ULL : (slot->gen + 1ULL);
            slot->in_use = 0;
            InterlockedExchange(&slot->closed, 0);
            slot->ownership_released = 0;
            slot->woken = 0;
            slot->nudge_pending = 0;
            slot->iocp_waiters = 0u;
            slot->next_reg_id = 1u;
            slot->pipe_scan_cursor = 0u;
            slot->poll_fair_turn = 0u;
            slot->deferred_wake = 0;
            ReleaseSRWLockExclusive(&slot->wake_mu);
        }
    }
}

static int sdr_win_find_entry_locked(const sdr_poll_slot_t *slot, int32_t src_kind, int64_t raw_handle);
static void sdr_win_relay_nudge_if_waiters_locked(sdr_poll_slot_t *slot);

/* Submit-phase Poller pin for Windows overlapped pipe IRPs (fixes B8 & R2-7):
 * Acquires a Poller ref, verifies the target pipe registration is STILL active under
 * the exact `reg_gen`, and reserves `in_flight_ops++` across `ReadFile`/`WriteFile`.
 * If the Poller closes or the pipe is removed/re-registered during submission, `end_cb`
 * cancels the newly-submitted IRP before releasing the Poller pin. */
static int sdr_poll_win_pipe_op_begin_cb(
    int64_t poller_handle,
    int64_t pipe_tok,
    uint64_t reg_gen,
    sdr_win_pipe_pin_t *out_pin
)
{
    if (out_pin == NULL || reg_gen == 0u) return 0;
    memset(out_pin, 0, sizeof(*out_pin));
    sdr_poll_slot_t *slot = sdr_slot_acquire(poller_handle);
    if (slot == NULL) return 0;
    int ok = 0;
    AcquireSRWLockExclusive(&slot->state_mu);
    if (InterlockedCompareExchange(&slot->closed, 0, 0) == 0) {
        int eidx = sdr_win_find_entry_locked(slot, SDR_POLL_SRC_PIPE_HANDLE, pipe_tok);
        if (eidx >= 0 && slot->entries[eidx].active && slot->entries[eidx].gen == reg_gen) {
            slot->in_flight_ops++;
            ok = 1;
        }
    }
    ReleaseSRWLockExclusive(&slot->state_mu);
    if (!ok) {
        sdr_slot_release(slot);
        return 0;
    }
    out_pin->slot = (void *)slot;
    out_pin->pipe_tok = pipe_tok;
    out_pin->reg_gen = reg_gen;
    return 1;
}

static void sdr_poll_win_pipe_op_end_cb(
    sdr_win_pipe_pin_t *pin,
    int submitted_async,
    HANDLE hPipe,
    OVERLAPPED *ov
)
{
    if (pin == NULL || pin->slot == NULL) return;
    sdr_poll_slot_t *slot = (sdr_poll_slot_t *)pin->slot;
    int need_cancel = 0;
    AcquireSRWLockExclusive(&slot->state_mu);
    if (!submitted_async) {
        if (slot->in_flight_ops > 0) {
            slot->in_flight_ops--;
        }
    } else if (InterlockedCompareExchange(&slot->closed, 0, 0) != 0) {
        /* Poller closed while we were inside ReadFile/WriteFile: cancel this newly-submitted IRP */
        need_cancel = 1;
    } else {
        /* Pipe removed (or removed + re-registered under a newer gen) while inside ReadFile/WriteFile:
         * cancel the orphaned IRP now so a later sdr_poll_close never hangs draining it (fixes R2-7). */
        int eidx = sdr_win_find_entry_locked(slot, SDR_POLL_SRC_PIPE_HANDLE, pin->pipe_tok);
        if (eidx < 0 || !slot->entries[eidx].active || slot->entries[eidx].gen != pin->reg_gen) {
            need_cancel = 1;
        }
    }
    ReleaseSRWLockExclusive(&slot->state_mu);
    if (need_cancel && hPipe != INVALID_HANDLE_VALUE && hPipe != NULL && ov != NULL) {
        (void)CancelIoEx(hPipe, ov);
    }
    pin->slot = NULL;
    sdr_slot_release(slot);
}

/* Settle an AFD or non-target Pipe completion under `state_mu` when `deferred_cq` OOMs:
 * validates generation, clears `cur_op`/`armed` (zero dangling cancel pointers!), and
 * records explicit `oom_reg_lost` (AFD) or `oom_pipe_flags` (Pipe) directly on the
 * already-allocated entry with zero heap allocation (fixes R4-4). */
static void sdr_win_settle_oom_packet_locked(sdr_poll_slot_t *slot, const OVERLAPPED_ENTRY *de)
{
    if (de == NULL || de->lpOverlapped == NULL) return;
    ULONG_PTR key = de->lpCompletionKey;
    if (key == SDR_WIN_KEY_AFD) {
        if (slot->in_flight_ops > 0) slot->in_flight_ops--;
        sdr_afd_op_t *op = (sdr_afd_op_t *)(void *)de->lpOverlapped;
        uint32_t eidx = op->entry_idx;
        uint64_t egen = op->entry_gen;
        uint64_t ogen = op->op_gen;
        SDR_NTSTATUS op_status = op->iosb.Status;
        ULONG ev_bits = (op->poll_info.NumberOfHandles > 0u) ? op->poll_info.Handles[0].Events : 0u;
        free(op);
        if (eidx < slot->entries_cap) {
            sdr_win_entry_t *e = &slot->entries[eidx];
            if (e->active && e->gen == egen && e->op_gen == ogen) {
                e->cur_op = NULL;
                e->armed = 0;
                if (op_status == SDR_STATUS_CANCELLED) {
                    /* Cancelled op: entry already updated */
                } else if ((ev_bits & SDR_AFD_POLL_LOCAL_CLOSE) != 0u) {
                    if (e->src_kind == SDR_POLL_SRC_NET_HANDLE) {
                        sdr_net_win_unbind_poller(e->raw_handle, sdr_handle_encode(slot->idx, slot->gen));
                    }
                    e->active = 0;
                    e->gen++;
                    e->needs_rearm = 0;
                    e->oom_reg_lost = 0;
                } else {
                    e->oom_reg_lost = 1;
                    e->needs_rearm = 1;
                }
            }
        }
    } else if (key == SDR_WIN_KEY_PIPE) {
        if (slot->in_flight_ops > 0) slot->in_flight_ops--;
        SDR_NTSTATUS pst = (SDR_NTSTATUS)de->lpOverlapped->Internal;
        DWORD werr = (pst == SDR_STATUS_SUCCESS) ? 0u
            : ((g_RtlNtStatusToDosError != NULL) ? g_RtlNtStatusToDosError(pst) : ERROR_OPERATION_ABORTED);
        int64_t pipe_tok = 0;
        uint32_t raw_flags = 0u;
        if (sdr_proc_win_on_iocp_complete(
                de->lpOverlapped, de->dwNumberOfBytesTransferred, werr,
                &pipe_tok, &raw_flags, NULL, NULL) && raw_flags != 0u) {
            int eidx = sdr_win_find_entry_locked(slot, SDR_POLL_SRC_PIPE_HANDLE, pipe_tok);
            if (eidx >= 0 && slot->entries[eidx].active) {
                sdr_win_entry_t *e = &slot->entries[eidx];
                e->oom_pipe_flags |= raw_flags;
                if (e->mode == SDR_POLL_MODE_EDGE) {
                    if ((raw_flags & (SDR_POLL_EVT_READABLE | SDR_POLL_EVT_READ_CLOSED)) != 0u) {
                        e->edge_latched_read = 0;
                    }
                    if ((raw_flags & (SDR_POLL_EVT_WRITABLE | SDR_POLL_EVT_WRITE_CLOSED)) != 0u) {
                        e->edge_latched_write = 0;
                    }
                }
            }
        }
    }
}

/* Targeted lossless IOCP completion pump for synchronous pipe read takeover (fixes R2-5, R3-5, R4-2, R4-3, R4-4):
 * 1. First claims any completions for `target_pipe_tok` already saved in `slot->deferred_cq` (R4-2).
 * 2. Pre-reserves `deferred_cq` capacity before dequeueing from IOCP (R4-4).
 * 3. Clears `nudge_pending` under `wake_mu` whenever consuming `SDR_WIN_KEY_NUDGE` so subsequent
 *    relays and sync-read nudges are never suppressed (R4-3).
 * 4. On extreme OOM, settles packets through `sdr_win_settle_oom_packet_locked` (clearing `cur_op`
 *    and recording `oom_reg_lost`/`oom_pipe_flags`, R4-4) and relays nudge to blocked waiters. */
static int sdr_poll_win_pump_pipe_completion(int64_t poller_handle, int64_t target_pipe_tok, DWORD timeout_ms)
{
    sdr_poll_slot_t *slot = sdr_slot_acquire(poller_handle);
    if (slot == NULL) return 0;
    HANDLE iocp = slot->iocp;
    int consumed = 0;
    int saved_any = 0;

    /* Step 1 (R4-2): Check `slot->deferred_cq` for target_pipe_tok packets saved by another pipe's pump! */
    {
        OVERLAPPED_ENTRY matched[64];
        uint32_t mcnt = 0u;
        AcquireSRWLockExclusive(&slot->state_mu);
        if (slot->deferred_cq != NULL && slot->deferred_cq_len > 0u) {
            uint32_t write_idx = 0u;
            for (uint32_t i = 0u; i < slot->deferred_cq_len; i++) {
                OVERLAPPED_ENTRY de = slot->deferred_cq[i];
                if (mcnt < 64u
                    && de.lpCompletionKey == SDR_WIN_KEY_PIPE
                    && de.lpOverlapped != NULL
                    && sdr_proc_win_ov_pipe_tok(de.lpOverlapped) == target_pipe_tok) {
                    matched[mcnt++] = de;
                    if (slot->in_flight_ops > 0) slot->in_flight_ops--;
                } else {
                    slot->deferred_cq[write_idx++] = de;
                }
            }
            slot->deferred_cq_len = write_idx;
        }
        ReleaseSRWLockExclusive(&slot->state_mu);
        for (uint32_t i = 0u; i < mcnt; i++) {
            SDR_NTSTATUS pst = (SDR_NTSTATUS)matched[i].lpOverlapped->Internal;
            DWORD werr = (pst == SDR_STATUS_SUCCESS) ? 0u
                : ((g_RtlNtStatusToDosError != NULL)
                    ? g_RtlNtStatusToDosError(pst)
                    : ERROR_OPERATION_ABORTED);
            (void)sdr_proc_win_on_iocp_complete(
                matched[i].lpOverlapped,
                matched[i].dwNumberOfBytesTransferred,
                werr,
                NULL, NULL, NULL, NULL
            );
            consumed++;
        }
    }

    if (consumed == 0 && iocp != NULL && iocp != INVALID_HANDLE_VALUE) {
        OVERLAPPED_ENTRY tmp[64];
        for (int pass = 0; pass < 4 && consumed == 0; pass++) {
            /* Step 2 (R4-4): Pre-reserve deferred_cq capacity BEFORE dequeueing from kernel IOCP */
            ULONG batch_cap = 64u;
            AcquireSRWLockExclusive(&slot->state_mu);
            uint32_t avail = (slot->deferred_cq_cap > slot->deferred_cq_len)
                ? (slot->deferred_cq_cap - slot->deferred_cq_len)
                : 0u;
            if (avail < 64u) {
                uint32_t need = slot->deferred_cq_len + 64u;
                uint32_t ncap = (slot->deferred_cq_cap == 0u) ? 64u : (slot->deferred_cq_cap * 2u);
                if (ncap < need) ncap = need;
                OVERLAPPED_ENTRY *nb = sdr_win_poll_consume_deferred_alloc_fail()
                    ? NULL
                    : (OVERLAPPED_ENTRY *)realloc(slot->deferred_cq, (size_t)ncap * sizeof(OVERLAPPED_ENTRY));
                if (nb != NULL) {
                    slot->deferred_cq = nb;
                    slot->deferred_cq_cap = ncap;
                    avail = slot->deferred_cq_cap - slot->deferred_cq_len;
                }
            }
            if (avail >= 64u) batch_cap = 64u;
            else if (avail > 0u) batch_cap = (ULONG)avail;
            else batch_cap = 1u;
            ReleaseSRWLockExclusive(&slot->state_mu);

            DWORD wait = (pass == 0) ? timeout_ms : 0u;
            ULONG removed = 0;
            BOOL ok = GetQueuedCompletionStatusEx(iocp, tmp, batch_cap, &removed, wait, FALSE);
            if (!ok || removed == 0u) break;
            for (ULONG i = 0; i < removed; i++) {
                ULONG_PTR key = tmp[i].lpCompletionKey;
                if (key == SDR_WIN_KEY_PIPE
                    && tmp[i].lpOverlapped != NULL
                    && sdr_proc_win_ov_pipe_tok(tmp[i].lpOverlapped) == target_pipe_tok) {
                    AcquireSRWLockExclusive(&slot->state_mu);
                    if (slot->in_flight_ops > 0) slot->in_flight_ops--;
                    ReleaseSRWLockExclusive(&slot->state_mu);
                    SDR_NTSTATUS pst = (SDR_NTSTATUS)tmp[i].lpOverlapped->Internal;
                    DWORD werr = (pst == SDR_STATUS_SUCCESS) ? 0u
                        : ((g_RtlNtStatusToDosError != NULL)
                            ? g_RtlNtStatusToDosError(pst)
                            : ERROR_OPERATION_ABORTED);
                    (void)sdr_proc_win_on_iocp_complete(
                        tmp[i].lpOverlapped,
                        tmp[i].dwNumberOfBytesTransferred,
                        werr,
                        NULL, NULL, NULL, NULL
                    );
                    consumed++;
                } else if (key == SDR_WIN_KEY_CLOSE) {
                    /* Close state is tracked on slot->closed and relayed on release */
                } else if (key == SDR_WIN_KEY_NUDGE) {
                    /* Step 3 (R4-3): Clear nudge_pending when consuming NUDGE so subsequent
                     * relays and sync-read nudges are NEVER suppressed! */
                    AcquireSRWLockExclusive(&slot->wake_mu);
                    slot->nudge_pending = 0;
                    ReleaseSRWLockExclusive(&slot->wake_mu);
                    saved_any = 1;
                } else if (key == SDR_WIN_KEY_WAKE) {
                    AcquireSRWLockExclusive(&slot->state_mu);
                    slot->deferred_wake = 1;
                    ReleaseSRWLockExclusive(&slot->state_mu);
                    saved_any = 1;
                } else if ((key == SDR_WIN_KEY_AFD || key == SDR_WIN_KEY_PIPE) && tmp[i].lpOverlapped != NULL) {
                    int oom = 0;
                    AcquireSRWLockExclusive(&slot->state_mu);
                    if (slot->deferred_cq_len >= slot->deferred_cq_cap) {
                        uint32_t ncap = (slot->deferred_cq_cap == 0u) ? 64u : (slot->deferred_cq_cap * 2u);
                        OVERLAPPED_ENTRY *nb = sdr_win_poll_consume_deferred_alloc_fail()
                            ? NULL
                            : (OVERLAPPED_ENTRY *)realloc(
                                slot->deferred_cq, (size_t)ncap * sizeof(OVERLAPPED_ENTRY)
                            );
                        if (nb != NULL) {
                            slot->deferred_cq = nb;
                            slot->deferred_cq_cap = ncap;
                        } else {
                            oom = 1;
                        }
                    }
                    if (!oom) {
                        slot->deferred_cq[slot->deferred_cq_len++] = tmp[i];
                    } else {
                        sdr_win_settle_oom_packet_locked(slot, &tmp[i]);
                    }
                    saved_any = 1;
                    ReleaseSRWLockExclusive(&slot->state_mu);
                }
            }
            if (removed < batch_cap) break;
        }
    }
    if (saved_any) {
        AcquireSRWLockExclusive(&slot->state_mu);
        sdr_win_relay_nudge_if_waiters_locked(slot);
        ReleaseSRWLockExclusive(&slot->state_mu);
    }
    sdr_slot_release(slot);
    return consumed;
}

static void sdr_poll_win_nudge_poller(int64_t poller_handle)
{
    if (poller_handle <= 0) return;
    uint32_t idx = (uint32_t)((uint64_t)poller_handle & 0xFFFFu);
    uint64_t gen = ((uint64_t)poller_handle) >> 16;
    if (gen == 0u || idx >= SDR_POLL_MAX_SLOTS) return;
    sdr_poll_slot_t *slot = sdr_slot_by_idx(idx);
    if (slot == NULL) return;
    /* Always publish nudge under wake_mu (Dekker paired with pollWait clearing nudge_pending
     * BEFORE scanning edge sequences), eliminating any missed-wakeup window. */
    AcquireSRWLockExclusive(&slot->wake_mu);
    if (slot->in_use && !slot->closed && slot->gen == gen && slot->iocp != NULL) {
        if (!slot->nudge_pending) {
            slot->nudge_pending = 1;
            if (!PostQueuedCompletionStatus(slot->iocp, 0, SDR_WIN_KEY_NUDGE, NULL)) {
                slot->nudge_pending = 0;
            }
        }
    }
    ReleaseSRWLockExclusive(&slot->wake_mu);
}

static ULONG sdr_win_compute_afd_mask(const sdr_win_entry_t *e)
{
    ULONG m = SDR_AFD_POLL_LOCAL_CLOSE;
    if (!e->edge_latched_abort) {
        m |= SDR_AFD_POLL_ABORT;
    }
    if ((e->interest & SDR_POLL_INT_READ) != 0) {
        if (e->mode != SDR_POLL_MODE_EDGE || !e->edge_latched_read) {
            m |= SDR_AFD_POLL_RECEIVE | SDR_AFD_POLL_ACCEPT;
        }
        if (e->mode != SDR_POLL_MODE_EDGE || !e->edge_latched_disconnect) {
            m |= SDR_AFD_POLL_DISCONNECT;
        }
    }
    if ((e->interest & SDR_POLL_INT_WRITE) != 0) {
        if (e->mode != SDR_POLL_MODE_EDGE || !e->edge_latched_write) {
            m |= SDR_AFD_POLL_SEND | SDR_AFD_POLL_CONNECT | SDR_AFD_POLL_CONNECT_FAIL;
        }
    }
    return m;
}

typedef struct {
    sdr_afd_op_t *op;
    int64_t       net_handle;
    int           release_net;
    int           noop;
} sdr_win_prepared_op_t;

static void sdr_win_cancel_cur_op_only_locked(sdr_poll_slot_t *slot, sdr_win_entry_t *e)
{
    if (e->cur_op != NULL) {
        SDR_IO_STATUS_BLOCK cancel_iosb;
        memset(&cancel_iosb, 0, sizeof(cancel_iosb));
        (void)g_NtCancelIoFileEx(slot->afd_handle, &e->cur_op->iosb, &cancel_iosb);
        e->cur_op = NULL;
    }
    e->armed = 0;
}

static void sdr_win_cancel_entry_op_locked(sdr_poll_slot_t *slot, sdr_win_entry_t *e)
{
    e->op_gen++;
    sdr_win_cancel_cur_op_only_locked(slot, e);
}

static int32_t sdr_win_prepare_op_locked(
    uint32_t idx,
    const sdr_win_entry_t *spec,
    uint64_t op_gen,
    sdr_win_prepared_op_t *prep
)
{
    memset(prep, 0, sizeof(*prep));
    ULONG mask = sdr_win_compute_afd_mask(spec);
    if (mask == SDR_AFD_POLL_LOCAL_CLOSE && spec->edge_latched_abort) {
        prep->noop = 1;
        return SDR_IO_OK;
    }

    SOCKET raw_s = INVALID_SOCKET;
    if (spec->src_kind == SDR_POLL_SRC_NET_HANDLE) {
        raw_s = sdr_net_win_acquire_socket(spec->raw_handle);
        if (raw_s == INVALID_SOCKET) {
            return SDR_IO_CLOSED;
        }
        prep->net_handle = spec->raw_handle;
        prep->release_net = 1;
    } else if (spec->src_kind == SDR_POLL_SRC_RAW_SOCKET) {
        raw_s = (SOCKET)(uintptr_t)spec->raw_handle;
        if (raw_s == INVALID_SOCKET) return SDR_IO_CLOSED;
    } else {
        return SDR_IO_INVALID_ARG;
    }

    SOCKET base_s = sdr_win_get_base_socket(raw_s);
    sdr_afd_op_t *op = (sdr_afd_op_t *)calloc(1, sizeof(sdr_afd_op_t));
    if (op == NULL) {
        if (prep->release_net) {
            sdr_net_win_release_socket(prep->net_handle);
            prep->release_net = 0;
        }
        return SDR_IO_ERR_GENERIC;
    }

    op->entry_idx = idx;
    op->entry_gen = spec->gen;
    op->op_gen = op_gen;
    op->iosb.Status = SDR_STATUS_PENDING;
    op->poll_info.Timeout.QuadPart = INT64_MAX;
    op->poll_info.NumberOfHandles = 1u;
    op->poll_info.Exclusive = 0u;
    op->poll_info.Handles[0].Handle = (HANDLE)base_s;
    op->poll_info.Handles[0].Events = mask;
    op->poll_info.Handles[0].Status = 0;

    prep->op = op;
    return SDR_IO_OK;
}

static int32_t sdr_win_commit_prepared_op_locked(
    sdr_poll_slot_t *slot,
    sdr_win_prepared_op_t *prep,
    sdr_afd_op_t **out_op
)
{
    *out_op = NULL;
    if (prep->noop) {
        return SDR_IO_OK;
    }

    sdr_afd_op_t *op = prep->op;
    prep->op = NULL;

    SDR_NTSTATUS st = g_NtDeviceIoControlFile(
        slot->afd_handle,
        NULL,
        NULL,
        (PVOID)op,
        &op->iosb,
        SDR_IOCTL_AFD_POLL,
        &op->poll_info,
        (ULONG)sizeof(op->poll_info),
        &op->poll_info,
        (ULONG)sizeof(op->poll_info)
    );

    if (prep->release_net) {
        sdr_net_win_release_socket(prep->net_handle);
        prep->release_net = 0;
    }

    if (st == SDR_STATUS_SUCCESS || st == SDR_STATUS_PENDING) {
        slot->in_flight_ops++;
        *out_op = op;
        return SDR_IO_OK;
    }

    free(op);
    DWORD dos = (g_RtlNtStatusToDosError != NULL) ? g_RtlNtStatusToDosError(st) : ERROR_INVALID_HANDLE;
    return sdr_io_err_from_win32(dos);
}

static int32_t sdr_win_submit_entry_locked(sdr_poll_slot_t *slot, uint32_t idx)
{
    sdr_win_entry_t *e = &slot->entries[idx];
    if (!e->active) return SDR_IO_OK;

    uint64_t next_op_gen = e->op_gen + 1u;
    sdr_win_prepared_op_t prep;
    int32_t rc = sdr_win_prepare_op_locked(idx, e, next_op_gen, &prep);
    if (rc != SDR_IO_OK) {
        if (rc == SDR_IO_CLOSED) {
            if (e->src_kind == SDR_POLL_SRC_NET_HANDLE && sdr_net_win_is_open(e->raw_handle)) {
                return SDR_IO_ERR_GENERIC;
            }
            sdr_win_cancel_entry_op_locked(slot, e);
            if (e->src_kind == SDR_POLL_SRC_NET_HANDLE) {
                sdr_net_win_unbind_poller(e->raw_handle, sdr_handle_encode(slot->idx, slot->gen));
            }
            e->active = 0;
            e->gen++;
            e->needs_rearm = 0;
        }
        return rc;
    }

    /* Cancel any prior pending AFD poll on this entry BEFORE submitting the replacement so
     * afd.sys never observes overlapping pending IOCTL_AFD_POLL IRPs on the same (afd_handle, base_s). */
    sdr_win_cancel_cur_op_only_locked(slot, e);
    e->op_gen = next_op_gen;

    sdr_afd_op_t *new_op = NULL;
    rc = sdr_win_commit_prepared_op_locked(slot, &prep, &new_op);
    if (rc != SDR_IO_OK) {
        if (rc == SDR_IO_CLOSED) {
            /* Authoritative socket table check: if the managed handle is still open,
             * report registration loss instead of silently dropping the entry. */
            if (e->src_kind == SDR_POLL_SRC_NET_HANDLE && sdr_net_win_is_open(e->raw_handle)) {
                return SDR_IO_ERR_GENERIC;
            }
            if (e->src_kind == SDR_POLL_SRC_NET_HANDLE) {
                sdr_net_win_unbind_poller(e->raw_handle, sdr_handle_encode(slot->idx, slot->gen));
            }
            e->active = 0;
            e->gen++;
            e->needs_rearm = 0;
        }
        return rc;
    }

    e->cur_op = new_op;
    e->armed = (new_op != NULL) ? 1 : 0;
    e->needs_rearm = 0;
    return SDR_IO_OK;
}

static int sdr_win_find_entry_locked(const sdr_poll_slot_t *slot, int32_t src_kind, int64_t raw_handle)
{
    for (uint32_t i = 0; i < slot->entries_cap; i++) {
        if (slot->entries[i].active
            && slot->entries[i].src_kind == src_kind
            && slot->entries[i].raw_handle == raw_handle) {
            return (int)i;
        }
    }
    return -1;
}

static int sdr_win_alloc_entry_locked(sdr_poll_slot_t *slot)
{
    for (uint32_t i = 0; i < slot->entries_cap; i++) {
        if (!slot->entries[i].active) return (int)i;
    }
    /* Before growing the entry table, reclaim any closed managed socket entries (including
     * disarmed Oneshot registrations whose sockets were closed without pollerRemove). */
    int64_t self_handle = sdr_handle_encode(slot->idx, slot->gen);
    int reclaimed = -1;
    for (uint32_t i = 0; i < slot->entries_cap; i++) {
        sdr_win_entry_t *e = &slot->entries[i];
        if (e->active && e->src_kind == SDR_POLL_SRC_NET_HANDLE && !sdr_net_win_is_open(e->raw_handle)) {
            sdr_win_cancel_entry_op_locked(slot, e);
            sdr_net_win_unbind_poller(e->raw_handle, self_handle);
            e->active = 0;
            e->gen++;
            e->needs_rearm = 0;
            if (reclaimed < 0) reclaimed = (int)i;
        }
    }
    if (reclaimed >= 0) return reclaimed;
    uint32_t ncap = (slot->entries_cap == 0u) ? 32u : (slot->entries_cap * 2u);
    sdr_win_entry_t *ne = (sdr_win_entry_t *)realloc(slot->entries, (size_t)ncap * sizeof(sdr_win_entry_t));
    if (ne == NULL) return -1;
    memset(ne + slot->entries_cap, 0, (size_t)(ncap - slot->entries_cap) * sizeof(sdr_win_entry_t));
    uint32_t idx = slot->entries_cap;
    slot->entries = ne;
    slot->entries_cap = ncap;
    return (int)idx;
}

int64_t sdr_poll_create(void)
{
    if (!sdr_ensure_nt()) return (int64_t)SDR_IO_ERR_GENERIC;

    HANDLE iocp = CreateIoCompletionPort(INVALID_HANDLE_VALUE, NULL, 0, 0);
    if (iocp == NULL) return (int64_t)sdr_io_err_from_win32(GetLastError());

    wchar_t dev_name[] = L"\\Device\\Afd\\Sidra";
    SDR_UNICODE_STRING ustr;
    ustr.Length = (USHORT)(sizeof(dev_name) - sizeof(wchar_t));
    ustr.MaximumLength = ustr.Length;
    ustr.Buffer = dev_name;

    SDR_OBJECT_ATTRIBUTES attr;
    memset(&attr, 0, sizeof(attr));
    attr.Length = (ULONG)sizeof(attr);
    attr.ObjectName = &ustr;

    SDR_IO_STATUS_BLOCK iosb;
    memset(&iosb, 0, sizeof(iosb));
    HANDLE afd = NULL;
    SDR_NTSTATUS st = g_NtCreateFile(
        &afd,
        SYNCHRONIZE,
        &attr,
        &iosb,
        NULL,
        0,
        FILE_SHARE_READ | FILE_SHARE_WRITE,
        1u, /* FILE_OPEN */
        0,
        NULL,
        0
    );
    if (st != SDR_STATUS_SUCCESS || afd == NULL) {
        CloseHandle(iocp);
        DWORD dos = (g_RtlNtStatusToDosError != NULL) ? g_RtlNtStatusToDosError(st) : ERROR_ACCESS_DENIED;
        return (int64_t)sdr_io_err_from_win32(dos);
    }

    if (CreateIoCompletionPort(afd, iocp, SDR_WIN_KEY_AFD, 0) == NULL) {
        DWORD err = GetLastError();
        CloseHandle(afd);
        CloseHandle(iocp);
        return (int64_t)sdr_io_err_from_win32(err);
    }
    (void)SetFileCompletionNotificationModes(afd, FILE_SKIP_SET_EVENT_ON_HANDLE);

    AcquireSRWLockExclusive(&g_table_mu);
    sdr_poll_slot_t *chosen = NULL;
    for (uint32_t ci = 0; ci < g_num_chunks && chosen == NULL; ci++) {
        sdr_poll_slot_t *chunk = g_chunks[ci];
        for (uint32_t j = 0; j < SDR_POLL_CHUNK_SIZE; j++) {
            AcquireSRWLockExclusive(&chunk[j].wake_mu);
            if (!chunk[j].in_use) {
                chosen = &chunk[j];
                if (chosen->gen == 0u) chosen->gen = 1u;
                chosen->in_use = 1;
                InterlockedExchange(&chosen->closed, 0);
                chosen->ownership_released = 0;
                chosen->woken = 0;
                chosen->nudge_pending = 0;
                chosen->iocp_waiters = 0u;
                chosen->refs = 1u;
                chosen->iocp = iocp;
                chosen->afd_handle = afd;
                chosen->in_flight_ops = 0;
                chosen->next_reg_id = 1u;
                chosen->pipe_scan_cursor = 0u;
                chosen->poll_fair_turn = 0u;
                chosen->deferred_cq = NULL;
                chosen->deferred_cq_len = 0u;
                chosen->deferred_cq_cap = 0u;
                chosen->deferred_wake = 0;
                ReleaseSRWLockExclusive(&chunk[j].wake_mu);
                break;
            }
            ReleaseSRWLockExclusive(&chunk[j].wake_mu);
        }
    }
    if (chosen == NULL && g_num_chunks < SDR_POLL_MAX_CHUNKS) {
        sdr_poll_slot_t *chunk = (sdr_poll_slot_t *)calloc(SDR_POLL_CHUNK_SIZE, sizeof(sdr_poll_slot_t));
        if (chunk != NULL) {
            uint32_t ci = g_num_chunks;
            for (uint32_t j = 0; j < SDR_POLL_CHUNK_SIZE; j++) {
                InitializeSRWLock(&chunk[j].wake_mu);
                InitializeSRWLock(&chunk[j].state_mu);
                chunk[j].idx = (ci << SDR_POLL_CHUNK_BITS) | j;
                chunk[j].gen = 1u;
                chunk[j].next_reg_id = 1u;
            }
            chosen = &chunk[0];
            chosen->in_use = 1;
            chosen->refs = 1u;
            chosen->iocp = iocp;
            chosen->afd_handle = afd;
            InterlockedExchangePointer((PVOID volatile *)&g_chunks[ci], chunk);
            g_num_chunks = ci + 1u;
        }
    }
    ReleaseSRWLockExclusive(&g_table_mu);

    if (chosen == NULL) {
        CloseHandle(afd);
        CloseHandle(iocp);
        return (int64_t)SDR_IO_ERR_GENERIC;
    }
    return sdr_handle_encode(chosen->idx, chosen->gen);
}

void sdr_poll_close(int64_t handle)
{
    if (handle <= 0) return;
    uint32_t idx = (uint32_t)((uint64_t)handle & 0xFFFFu);
    uint64_t gen = ((uint64_t)handle) >> 16;
    if (gen == 0u || idx >= SDR_POLL_MAX_SLOTS) return;
    sdr_poll_slot_t *slot = sdr_slot_by_idx(idx);
    if (slot == NULL) return;

    int marked_closed = 0;
    int pinned_temp = 0;
    AcquireSRWLockExclusive(&slot->wake_mu);
    if (slot->in_use && slot->gen == gen) {
        if (!slot->closed) {
            InterlockedExchange(&slot->closed, 1);
            marked_closed = 1;
            /* Wake all concurrent waiters (refs > 1 means active waiters beyond owner ref) */
            if (slot->iocp != NULL && slot->refs > 1u) {
                for (uint32_t k = 1u; k < slot->refs; k++) {
                    sdr_win_close_broadcast_locked(slot);
                }
            }
        } else if (!slot->ownership_released && slot->refs > 0u) {
            /* Another thread initiated close but has not yet finished unbinding sockets under
             * state_mu: pin slot temporarily and synchronize on state_mu before returning. */
            slot->refs++;
            pinned_temp = 1;
        }
    }
    ReleaseSRWLockExclusive(&slot->wake_mu);
    if (!marked_closed && !pinned_temp) return;

    /* Owner or temporary ref pins `slot` alive here: ensure all active AFD polls are cancelled
     * and socket ownership is fully released before ANY concurrent pollerClose returns. */
    AcquireSRWLockExclusive(&slot->state_mu);
    if (!slot->ownership_released) {
        if (slot->entries != NULL) {
            for (uint32_t i = 0; i < slot->entries_cap; i++) {
                sdr_win_entry_t *e = &slot->entries[i];
                if (!e->active) continue;
                sdr_win_cancel_entry_op_locked(slot, e);
                if (e->src_kind == SDR_POLL_SRC_NET_HANDLE) {
                    sdr_net_win_unbind_poller(e->raw_handle, handle);
                } else if (e->src_kind == SDR_POLL_SRC_PIPE_HANDLE) {
                    sdr_proc_win_cancel_all(e->raw_handle);
                    sdr_proc_win_unbind_iocp(e->raw_handle, handle);
                }
                e->active = 0;
                e->gen++;
                e->needs_rearm = 0;
            }
        }
        AcquireSRWLockExclusive(&slot->wake_mu);
        slot->ownership_released = 1;
        ReleaseSRWLockExclusive(&slot->wake_mu);
    }
    ReleaseSRWLockExclusive(&slot->state_mu);

    /* Drop owner ref (or temporary ref); destroys IOCP/AFD once all waiters exit */
    sdr_slot_release(slot);
}

int32_t sdr_poll_wake(int64_t handle)
{
    if (handle <= 0) return SDR_IO_CLOSED;
    uint32_t idx = (uint32_t)((uint64_t)handle & 0xFFFFu);
    uint64_t gen = ((uint64_t)handle) >> 16;
    if (gen == 0u || idx >= SDR_POLL_MAX_SLOTS) return SDR_IO_CLOSED;
    sdr_poll_slot_t *slot = sdr_slot_by_idx(idx);
    if (slot == NULL) return SDR_IO_CLOSED;

    int32_t rc = SDR_IO_OK;
    AcquireSRWLockExclusive(&slot->wake_mu);
    if (!slot->in_use || slot->closed || slot->gen != gen || slot->iocp == NULL) {
        rc = SDR_IO_CLOSED;
    } else if (!slot->woken) {
        slot->woken = 1;
        if (!PostQueuedCompletionStatus(slot->iocp, 0, SDR_WIN_KEY_WAKE, NULL)) {
            slot->woken = 0;
            rc = sdr_io_err_from_win32(GetLastError());
        }
    }
    ReleaseSRWLockExclusive(&slot->wake_mu);
    return rc;
}

int32_t sdr_poll_register(int64_t handle, int32_t src_kind, int64_t raw_handle, int64_t token, int32_t interest, int32_t mode)
{
    if ((interest & (SDR_POLL_INT_READ | SDR_POLL_INT_WRITE)) == 0) return SDR_IO_INVALID_ARG;
    if (mode < SDR_POLL_MODE_EDGE || mode > SDR_POLL_MODE_LEVEL) return SDR_IO_INVALID_ARG;
    if (src_kind != SDR_POLL_SRC_NET_HANDLE
        && src_kind != SDR_POLL_SRC_RAW_SOCKET
        && src_kind != SDR_POLL_SRC_PIPE_HANDLE) return SDR_IO_INVALID_ARG;
    if (src_kind == SDR_POLL_SRC_NET_HANDLE && !sdr_net_tok_is_canonical(raw_handle)) {
        return SDR_IO_INVALID_ARG;
    }
    if (src_kind == SDR_POLL_SRC_PIPE_HANDLE && !sdr_proc_win_is_canonical_pipe(raw_handle)) {
        return SDR_IO_INVALID_ARG;
    }
    /* External raw SOCKET handles cannot report WouldBlock back to AFD edge latches */
    if (src_kind == SDR_POLL_SRC_RAW_SOCKET && mode == SDR_POLL_MODE_EDGE) return SDR_IO_INVALID_ARG;

    sdr_poll_slot_t *slot = sdr_slot_acquire(handle);
    if (slot == NULL) return SDR_IO_CLOSED;

    AcquireSRWLockExclusive(&slot->state_mu);
    /* Recheck closed under state_mu to serialize strictly against sdr_poll_close's sweep */
    if (InterlockedCompareExchange(&slot->closed, 0, 0) != 0) {
        ReleaseSRWLockExclusive(&slot->state_mu);
        sdr_slot_release(slot);
        return SDR_IO_CLOSED;
    }
    int existing = sdr_win_find_entry_locked(slot, src_kind, raw_handle);
    if (existing >= 0) {
        ReleaseSRWLockExclusive(&slot->state_mu);
        sdr_slot_release(slot);
        return SDR_IO_INVALID_ARG;
    }
    int idx = sdr_win_alloc_entry_locked(slot);
    if (idx < 0) {
        ReleaseSRWLockExclusive(&slot->state_mu);
        sdr_slot_release(slot);
        return SDR_IO_ERR_GENERIC;
    }
    sdr_win_entry_t *e = &slot->entries[idx];
    if (slot->next_reg_id == 0u) slot->next_reg_id = 1u;
    uint64_t next_gen = slot->next_reg_id++;
    memset(e, 0, sizeof(*e));
    e->active = 1;
    e->src_kind = src_kind;
    e->raw_handle = raw_handle;
    e->token = token;
    e->interest = interest;
    e->mode = mode;
    e->gen = next_gen;

    if (src_kind == SDR_POLL_SRC_PIPE_HANDLE) {
        int32_t bind_rc = sdr_proc_win_bind_iocp(
            raw_handle,
            slot->iocp,
            handle,
            token,
            e->gen,
            interest,
            mode,
            SDR_WIN_KEY_PIPE,
            sdr_poll_win_pipe_op_begin_cb,
            sdr_poll_win_pipe_op_end_cb,
            sdr_poll_win_nudge_poller,
            sdr_poll_win_pump_pipe_completion
        );
        if (bind_rc != SDR_IO_OK) {
            e->active = 0;
        } else {
            e->pipe_disarmed = 0;
            (void)sdr_proc_win_read_edge_seqs(raw_handle, &e->seen_read_wb_seq, &e->seen_write_wb_seq);
            /* Wake any concurrent pollWait so it immediately arms readiness for this pipe */
            if (slot->iocp_waiters > 0u) {
                AcquireSRWLockExclusive(&slot->wake_mu);
                if (slot->in_use && !slot->closed && slot->iocp != NULL && !slot->nudge_pending) {
                    slot->nudge_pending = 1;
                    if (!PostQueuedCompletionStatus(slot->iocp, 0, SDR_WIN_KEY_NUDGE, NULL)) {
                        slot->nudge_pending = 0;
                    }
                }
                ReleaseSRWLockExclusive(&slot->wake_mu);
            }
        }
        ReleaseSRWLockExclusive(&slot->state_mu);
        sdr_slot_release(slot);
        return bind_rc;
    }

    int bound = 0;
    if (src_kind == SDR_POLL_SRC_NET_HANDLE) {
        int32_t bind_rc = sdr_net_win_bind_poller(raw_handle, handle);
        if (bind_rc != SDR_IO_OK) {
            e->active = 0;
            ReleaseSRWLockExclusive(&slot->state_mu);
            sdr_slot_release(slot);
            return bind_rc;
        }
        bound = 1;
        if (!sdr_net_win_read_edge_seqs(raw_handle, &e->seen_read_wb_seq, &e->seen_write_wb_seq)) {
            sdr_net_win_unbind_poller(raw_handle, handle);
            e->active = 0;
            ReleaseSRWLockExclusive(&slot->state_mu);
            sdr_slot_release(slot);
            return SDR_IO_CLOSED;
        }
    }

    int32_t rc = sdr_win_submit_entry_locked(slot, (uint32_t)idx);
    if (rc != SDR_IO_OK) {
        if (bound) {
            sdr_net_win_unbind_poller(raw_handle, handle);
        }
        e->active = 0;
    }
    ReleaseSRWLockExclusive(&slot->state_mu);
    sdr_slot_release(slot);
    return rc;
}

int32_t sdr_poll_modify(int64_t handle, int32_t src_kind, int64_t raw_handle, int64_t token, int32_t interest, int32_t mode)
{
    if ((interest & (SDR_POLL_INT_READ | SDR_POLL_INT_WRITE)) == 0) return SDR_IO_INVALID_ARG;
    if (mode < SDR_POLL_MODE_EDGE || mode > SDR_POLL_MODE_LEVEL) return SDR_IO_INVALID_ARG;
    if (src_kind == SDR_POLL_SRC_NET_HANDLE && !sdr_net_tok_is_canonical(raw_handle)) {
        return SDR_IO_INVALID_ARG;
    }
    if (src_kind == SDR_POLL_SRC_RAW_SOCKET && mode == SDR_POLL_MODE_EDGE) return SDR_IO_INVALID_ARG;

    sdr_poll_slot_t *slot = sdr_slot_acquire(handle);
    if (slot == NULL) return SDR_IO_CLOSED;

    AcquireSRWLockExclusive(&slot->state_mu);
    if (InterlockedCompareExchange(&slot->closed, 0, 0) != 0) {
        ReleaseSRWLockExclusive(&slot->state_mu);
        sdr_slot_release(slot);
        return SDR_IO_CLOSED;
    }
    int idx = sdr_win_find_entry_locked(slot, src_kind, raw_handle);
    if (idx < 0) {
        ReleaseSRWLockExclusive(&slot->state_mu);
        sdr_slot_release(slot);
        return SDR_IO_INVALID_ARG;
    }
    sdr_win_entry_t *e = &slot->entries[idx];
    if (src_kind == SDR_POLL_SRC_PIPE_HANDLE) {
        int32_t mrc = sdr_proc_win_bind_iocp(
            raw_handle,
            slot->iocp,
            handle,
            token,
            e->gen,
            interest,
            mode,
            SDR_WIN_KEY_PIPE,
            sdr_poll_win_pipe_op_begin_cb,
            sdr_poll_win_pipe_op_end_cb,
            sdr_poll_win_nudge_poller,
            sdr_poll_win_pump_pipe_completion
        );
        if (mrc == SDR_IO_OK) {
            e->token = token;
            e->interest = interest;
            e->mode = mode;
            e->pipe_disarmed = 0;
            e->oom_pipe_flags = 0u;
            e->edge_latched_read = 0;
            e->edge_latched_write = 0;
            (void)sdr_proc_win_read_edge_seqs(raw_handle, &e->seen_read_wb_seq, &e->seen_write_wb_seq);
            if (slot->iocp_waiters > 0u) {
                AcquireSRWLockExclusive(&slot->wake_mu);
                if (slot->in_use && !slot->closed && slot->iocp != NULL && !slot->nudge_pending) {
                    slot->nudge_pending = 1;
                    if (!PostQueuedCompletionStatus(slot->iocp, 0, SDR_WIN_KEY_NUDGE, NULL)) {
                        slot->nudge_pending = 0;
                    }
                }
                ReleaseSRWLockExclusive(&slot->wake_mu);
            }
        } else if (mrc == SDR_IO_CLOSED) {
            e->active = 0;
            e->gen++;
        }
        ReleaseSRWLockExclusive(&slot->state_mu);
        sdr_slot_release(slot);
        return mrc;
    }

    /* Validate & prepare the new AFD poll BEFORE cancelling the old op so validation/OOM/CLOSED
     * failures never disturb an intact active registration. Then cancel the old op BEFORE submitting
     * the new op so afd.sys never holds overlapping pending IOCTL_AFD_POLL IRPs on the same
     * (afd_handle, base_s), and roll back/re-arm the previous registration if submission fails. */
    sdr_win_entry_t candidate = *e;
    candidate.token = token;
    candidate.interest = interest;
    candidate.mode = mode;
    candidate.needs_rearm = 0;
    candidate.oom_reg_lost = 0;
    candidate.edge_latched_read = 0;
    candidate.edge_latched_write = 0;
    candidate.edge_latched_disconnect = 0;
    candidate.edge_latched_abort = 0;
    if (src_kind == SDR_POLL_SRC_NET_HANDLE) {
        if (!sdr_net_win_read_edge_seqs(raw_handle, &candidate.seen_read_wb_seq, &candidate.seen_write_wb_seq)) {
            sdr_win_cancel_entry_op_locked(slot, e);
            sdr_net_win_unbind_poller(raw_handle, handle);
            e->active = 0;
            e->gen++;
            ReleaseSRWLockExclusive(&slot->state_mu);
            sdr_slot_release(slot);
            return SDR_IO_CLOSED;
        }
    }

    uint64_t next_op_gen = e->op_gen + 1u;
    sdr_win_prepared_op_t prep;
    int32_t rc = sdr_win_prepare_op_locked((uint32_t)idx, &candidate, next_op_gen, &prep);
    if (rc != SDR_IO_OK) {
        if (rc == SDR_IO_CLOSED) {
            sdr_win_cancel_entry_op_locked(slot, e);
            if (src_kind == SDR_POLL_SRC_NET_HANDLE) {
                sdr_net_win_unbind_poller(raw_handle, handle);
            }
            e->active = 0;
            e->gen++;
        }
        ReleaseSRWLockExclusive(&slot->state_mu);
        sdr_slot_release(slot);
        return rc;
    }

    sdr_win_entry_t prev = *e;
    int prev_was_armed = prev.armed;
    sdr_win_cancel_cur_op_only_locked(slot, e);
    e->op_gen = next_op_gen;

    sdr_afd_op_t *new_op = NULL;
    rc = sdr_win_commit_prepared_op_locked(slot, &prep, &new_op);
    if (rc != SDR_IO_OK) {
        if (rc == SDR_IO_CLOSED) {
            if (src_kind == SDR_POLL_SRC_NET_HANDLE) {
                sdr_net_win_unbind_poller(raw_handle, handle);
            }
            e->active = 0;
            e->gen++;
        } else {
            /* Restore previous registration metadata and re-arm if it was armed; if re-arm
             * also fails, explicitly deactivate so no active=1 zombie entry can remain. */
            *e = prev;
            e->cur_op = NULL;
            e->armed = 0;
            e->op_gen = next_op_gen;
            if (prev_was_armed) {
                int32_t rb_rc = sdr_win_submit_entry_locked(slot, (uint32_t)idx);
                if (rb_rc != SDR_IO_OK && e->active) {
                    if (src_kind == SDR_POLL_SRC_NET_HANDLE) {
                        sdr_net_win_unbind_poller(raw_handle, handle);
                    }
                    e->active = 0;
                    e->gen++;
                    e->needs_rearm = 0;
                }
            }
        }
        ReleaseSRWLockExclusive(&slot->state_mu);
        sdr_slot_release(slot);
        return rc;
    }

    *e = candidate;
    e->op_gen = next_op_gen;
    e->cur_op = new_op;
    e->armed = (new_op != NULL) ? 1 : 0;
    e->needs_rearm = 0;
    ReleaseSRWLockExclusive(&slot->state_mu);
    sdr_slot_release(slot);
    return SDR_IO_OK;
}

int32_t sdr_poll_remove(int64_t handle, int32_t src_kind, int64_t raw_handle)
{
    if (src_kind == SDR_POLL_SRC_NET_HANDLE && !sdr_net_tok_is_canonical(raw_handle)) {
        return SDR_IO_INVALID_ARG;
    }
    if (src_kind == SDR_POLL_SRC_PIPE_HANDLE && !sdr_proc_win_is_canonical_pipe(raw_handle)) {
        return SDR_IO_INVALID_ARG;
    }
    sdr_poll_slot_t *slot = sdr_slot_acquire(handle);
    if (slot == NULL) return SDR_IO_CLOSED;

    AcquireSRWLockExclusive(&slot->state_mu);
    if (InterlockedCompareExchange(&slot->closed, 0, 0) != 0) {
        ReleaseSRWLockExclusive(&slot->state_mu);
        sdr_slot_release(slot);
        return SDR_IO_CLOSED;
    }
    int idx = sdr_win_find_entry_locked(slot, src_kind, raw_handle);
    if (idx < 0) {
        ReleaseSRWLockExclusive(&slot->state_mu);
        sdr_slot_release(slot);
        return SDR_IO_INVALID_ARG;
    }
    sdr_win_entry_t *e = &slot->entries[idx];
    sdr_win_cancel_entry_op_locked(slot, e);
    if (src_kind == SDR_POLL_SRC_NET_HANDLE) {
        sdr_net_win_unbind_poller(raw_handle, handle);
    } else if (src_kind == SDR_POLL_SRC_PIPE_HANDLE) {
        sdr_proc_win_cancel_all(raw_handle);
        sdr_proc_win_unbind_iocp(raw_handle, handle);
    }
    e->active = 0;
    e->gen++;
    e->needs_rearm = 0;
    e->oom_reg_lost = 0;
    e->oom_pipe_flags = 0u;
    ReleaseSRWLockExclusive(&slot->state_mu);
    sdr_slot_release(slot);
    return SDR_IO_OK;
}

static volatile LONG _sdr_win_test_fail_rearm_count = 0;
static volatile LONG64 _sdr_win_test_fail_rearm_handle = 0;
static volatile LONG _sdr_win_test_full_batch_defers = 0;

static int sdr_win_test_consume_fail_rearm(int64_t raw_handle, int64_t token)
{
    LONG cur = InterlockedCompareExchange(&_sdr_win_test_fail_rearm_count, 0, 0);
    if (cur <= 0) return 0;
    LONG64 target = InterlockedCompareExchange64(&_sdr_win_test_fail_rearm_handle, 0, 0);
    if (target != 0 && target != raw_handle && target != token) return 0;
    while (cur > 0) {
        LONG prev = InterlockedCompareExchange(&_sdr_win_test_fail_rearm_count, cur - 1, cur);
        if (prev == cur) return 1;
        cur = prev;
    }
    return 0;
}

static void sdr_win_rearm_report_err_locked(
    sdr_poll_slot_t *slot,
    sdr_win_entry_t *e,
    int32_t rc,
    sdr_poll_event_t *out,
    int32_t max_events,
    int32_t *out_count
)
{
    if (rc == SDR_IO_OK || rc == SDR_IO_CLOSED) return;
    if (*out_count < max_events) {
        uint32_t flags = SDR_POLL_EVT_ERROR | SDR_POLL_EVT_REG_LOST;
        if ((e->interest & SDR_POLL_INT_READ) != 0) flags |= SDR_POLL_EVT_READABLE;
        if ((e->interest & SDR_POLL_INT_WRITE) != 0) flags |= SDR_POLL_EVT_WRITABLE;
        out[*out_count].token = e->token;
        out[*out_count].flags = flags;
        out[*out_count].reserved = 0u;
        (*out_count)++;
        sdr_win_cancel_entry_op_locked(slot, e);
        if (e->src_kind == SDR_POLL_SRC_NET_HANDLE) {
            sdr_net_win_unbind_poller(e->raw_handle, sdr_handle_encode(slot->idx, slot->gen));
        }
        e->active = 0;
        e->gen++;
        e->needs_rearm = 0;
        e->oom_reg_lost = 0;
    } else {
        /* Batch is full: preserve `needs_rearm = 1` independently of `armed` so the
         * next scan retries replacement (or emits `REG_LOST` if failure persists) even
         * when an older reduced-mask AFD request is still armed. */
        e->needs_rearm = 1;
        InterlockedIncrement(&_sdr_win_test_full_batch_defers);
    }
}

static void sdr_win_rearm_pending_locked(
    sdr_poll_slot_t *slot,
    sdr_poll_event_t *out,
    int32_t max_events,
    int32_t *out_count,
    int include_level,
    int emit_pipes,
    int *out_deferred_rearm,
    int *out_any_write_full
)
{
    int64_t self_handle = sdr_handle_encode(slot->idx, slot->gen);
    uint32_t cap = slot->entries_cap;
    if (cap == 0u) return;
    uint32_t start = slot->pipe_scan_cursor % cap;
    for (uint32_t k = 0; k < cap; k++) {
        uint32_t i = (start + k) % cap;
        sdr_win_entry_t *e = &slot->entries[i];
        if (!e->active) continue;

        /* Reclaim closed managed sockets/pipes and arm/check Windows pipe readiness (fixes R2-6) */
        if (e->src_kind == SDR_POLL_SRC_PIPE_HANDLE) {
            if (!sdr_proc_win_is_open(e->raw_handle)) {
                sdr_proc_win_unbind_iocp(e->raw_handle, self_handle);
                e->active = 0;
                e->gen++;
                e->needs_rearm = 0;
                continue;
            }
            if (e->mode == SDR_POLL_MODE_ONESHOT && e->pipe_disarmed) {
                continue;
            }
            int can_emit_level = (e->mode != SDR_POLL_MODE_LEVEL) || include_level;
            if (!can_emit_level && out_deferred_rearm != NULL) {
                *out_deferred_rearm = 1;
            }
            if (e->mode == SDR_POLL_MODE_EDGE) {
                int64_t rseq = 0, wseq = 0;
                if (sdr_proc_win_read_edge_seqs(e->raw_handle, &rseq, &wseq)) {
                    if (e->edge_latched_read && rseq != e->seen_read_wb_seq) {
                        e->edge_latched_read = 0;
                        e->seen_read_wb_seq = rseq;
                    }
                    if (e->edge_latched_write && wseq != e->seen_write_wb_seq) {
                        e->edge_latched_write = 0;
                        e->seen_write_wb_seq = wseq;
                    }
                }
            }
            int check_read = ((e->interest & SDR_POLL_INT_READ) != 0)
                && (e->mode != SDR_POLL_MODE_EDGE || !e->edge_latched_read);
            int check_write = ((e->interest & SDR_POLL_INT_WRITE) != 0)
                && (e->mode != SDR_POLL_MODE_EDGE || !e->edge_latched_write);
            if (!check_read && !check_write) continue;

            int allow_emit = emit_pipes && can_emit_level && (*out_count < max_events);
            if ((!emit_pipes || *out_count >= max_events) && out_deferred_rearm != NULL) {
                *out_deferred_rearm = 1;
            }
            /* Deliver any pipe readiness flags preserved during an extreme deferred_cq OOM (R4-4) */
            if (e->oom_pipe_flags != 0u) {
                uint32_t filt_oom = 0u;
                if ((e->interest & SDR_POLL_INT_READ) != 0) {
                    filt_oom |= (e->oom_pipe_flags & (SDR_POLL_EVT_READABLE | SDR_POLL_EVT_READ_CLOSED | SDR_POLL_EVT_ERROR));
                }
                if ((e->interest & SDR_POLL_INT_WRITE) != 0) {
                    filt_oom |= (e->oom_pipe_flags & (SDR_POLL_EVT_WRITABLE | SDR_POLL_EVT_WRITE_CLOSED | SDR_POLL_EVT_ERROR));
                }
                if (filt_oom != 0u && allow_emit) {
                    int64_t oom_rseq = 0, oom_wseq = 0;
                    (void)sdr_proc_win_read_edge_seqs(e->raw_handle, &oom_rseq, &oom_wseq);
                    e->oom_pipe_flags = 0u;
                    out[*out_count].token = e->token;
                    out[*out_count].flags = filt_oom;
                    out[*out_count].reserved = 0u;
                    (*out_count)++;
                    slot->pipe_scan_cursor = (i + 1u) % cap;
                    if (e->mode == SDR_POLL_MODE_ONESHOT) {
                        e->pipe_disarmed = 1;
                    } else if (e->mode == SDR_POLL_MODE_EDGE) {
                        if ((filt_oom & (SDR_POLL_EVT_READABLE | SDR_POLL_EVT_READ_CLOSED)) != 0u) {
                            e->edge_latched_read = 1;
                            e->seen_read_wb_seq = oom_rseq;
                        }
                        if ((filt_oom & (SDR_POLL_EVT_WRITABLE | SDR_POLL_EVT_WRITE_CLOSED)) != 0u) {
                            e->edge_latched_write = 1;
                            e->seen_write_wb_seq = oom_wseq;
                        }
                    }
                    continue;
                } else if (filt_oom == 0u) {
                    e->oom_pipe_flags = 0u;
                }
            }
            /* Always call poll_prepare even when !allow_emit so unarmed read pipes still arm
             * their background ReadFile IRP into IOCP instead of starving behind max_events. */
            uint32_t pflags = 0u;
            int sub_async = 0;
            int write_full = 0;
            int64_t prep_rseq = 0, prep_wseq = 0;
            int prc = sdr_proc_win_poll_prepare(
                e->raw_handle, self_handle, e->interest, e->mode,
                check_read, check_write, allow_emit,
                &pflags, &sub_async, &write_full, &prep_rseq, &prep_wseq
            );
            if (sub_async) {
                slot->in_flight_ops++;
            }
            if (write_full && out_any_write_full != NULL) {
                *out_any_write_full = 1;
            }
            if (prc < 0) {
                sdr_proc_win_unbind_iocp(e->raw_handle, self_handle);
                e->active = 0;
                e->gen++;
                e->needs_rearm = 0;
            } else if (allow_emit && prc > 0 && pflags != 0u) {
                out[*out_count].token = e->token;
                out[*out_count].flags = pflags;
                out[*out_count].reserved = 0u;
                (*out_count)++;
                slot->pipe_scan_cursor = (i + 1u) % cap;
                if (e->mode == SDR_POLL_MODE_ONESHOT) {
                    e->pipe_disarmed = 1;
                } else if (e->mode == SDR_POLL_MODE_EDGE) {
                    if ((pflags & (SDR_POLL_EVT_READABLE | SDR_POLL_EVT_READ_CLOSED)) != 0u) {
                        e->edge_latched_read = 1;
                        e->seen_read_wb_seq = prep_rseq;
                    }
                    if ((pflags & (SDR_POLL_EVT_WRITABLE | SDR_POLL_EVT_WRITE_CLOSED)) != 0u) {
                        e->edge_latched_write = 1;
                        e->seen_write_wb_seq = prep_wseq;
                    }
                }
            }
            continue;
        }
        if (e->src_kind == SDR_POLL_SRC_NET_HANDLE && !sdr_net_win_is_open(e->raw_handle)) {
            sdr_win_cancel_entry_op_locked(slot, e);
            sdr_net_win_unbind_poller(e->raw_handle, self_handle);
            e->active = 0;
            e->gen++;
            e->needs_rearm = 0;
            continue;
        }
        /* Report explicit REG_LOST for an active AFD entry whose completion hit deferred_cq OOM (R4-4) */
        if (e->oom_reg_lost) {
            sdr_win_rearm_report_err_locked(slot, e, SDR_IO_ERR_GENERIC, out, max_events, out_count);
            if (e->active && e->needs_rearm && out_deferred_rearm != NULL) {
                *out_deferred_rearm = 1;
            }
            continue;
        }

        if (e->mode == SDR_POLL_MODE_LEVEL && e->needs_rearm && !e->armed) {
            if (include_level) {
                int32_t rc = sdr_win_submit_entry_locked(slot, i);
                sdr_win_rearm_report_err_locked(slot, e, rc, out, max_events, out_count);
            }
            if (e->active && e->needs_rearm && !e->armed && out_deferred_rearm != NULL) {
                *out_deferred_rearm = 1;
            }
            continue;
        }

        if (e->mode == SDR_POLL_MODE_EDGE && e->src_kind == SDR_POLL_SRC_NET_HANDLE) {
            int64_t rseq = 0, wseq = 0;
            if (!sdr_net_win_read_edge_seqs(e->raw_handle, &rseq, &wseq)) {
                /* Socket closed concurrently */
                sdr_win_cancel_entry_op_locked(slot, e);
                sdr_net_win_unbind_poller(e->raw_handle, self_handle);
                e->active = 0;
                e->gen++;
                e->needs_rearm = 0;
                continue;
            }
            int changed = 0;
            if (e->edge_latched_read && rseq != e->seen_read_wb_seq) {
                e->edge_latched_read = 0;
                e->seen_read_wb_seq = rseq;
                changed = 1;
            }
            if (e->edge_latched_write && wseq != e->seen_write_wb_seq) {
                e->edge_latched_write = 0;
                e->seen_write_wb_seq = wseq;
                changed = 1;
            }
            if (changed || e->needs_rearm) {
                int32_t rc = sdr_win_test_consume_fail_rearm(e->raw_handle, e->token)
                    ? SDR_IO_ERR_GENERIC
                    : sdr_win_submit_entry_locked(slot, i);
                sdr_win_rearm_report_err_locked(slot, e, rc, out, max_events, out_count);
                if (e->active && e->needs_rearm && out_deferred_rearm != NULL) {
                    *out_deferred_rearm = 1;
                }
            }
        }
    }
}

static void sdr_win_relay_nudge_if_waiters_locked(sdr_poll_slot_t *slot)
{
    /* Caller holds state_mu, which strictly serializes slot->iocp_waiters against every waiter's
     * pre-IOCP rearm scan so no waiter can enter GetQueuedCompletionStatusEx unobserved. */
    if (slot->iocp_waiters == 0u) return;
    AcquireSRWLockExclusive(&slot->wake_mu);
    if (slot->in_use && !slot->closed && slot->iocp != NULL && !slot->nudge_pending) {
        slot->nudge_pending = 1;
        if (!PostQueuedCompletionStatus(slot->iocp, 0, SDR_WIN_KEY_NUDGE, NULL)) {
            slot->nudge_pending = 0;
        }
    }
    ReleaseSRWLockExclusive(&slot->wake_mu);
}

int32_t sdr_poll_wait(int64_t handle, void *out_events, int32_t max_events, int64_t timeout_ms)
{
    if (out_events == NULL || max_events <= 0) return SDR_IO_INVALID_ARG;
    sdr_poll_slot_t *slot = sdr_slot_acquire(handle);
    if (slot == NULL) return SDR_IO_CLOSED;

    sdr_poll_event_t *out = (sdr_poll_event_t *)out_events;
    ULONGLONG deadline = 0;
    int has_deadline = (timeout_ms > 0);
    if (has_deadline) {
        deadline = GetTickCount64() + (ULONGLONG)timeout_ms;
    }

    OVERLAPPED_ENTRY stack_cq[256];
    OVERLAPPED_ENTRY *cq = stack_cq;
    uint32_t cq_cap = (uint32_t)max_events;
    if (cq_cap > 256u) {
        cq = (OVERLAPPED_ENTRY *)malloc((size_t)cq_cap * sizeof(OVERLAPPED_ENTRY));
        if (cq == NULL) {
            sdr_slot_release(slot);
            return SDR_IO_ERR_GENERIC;
        }
    }

    int32_t out_count = 0;
    int32_t err_rc = 0;
    int iocp_first_turn = -1;
    int did_iocp_first = 0;

    for (;;) {
        if (InterlockedCompareExchange(&slot->closed, 0, 0) != 0) {
            err_rc = SDR_IO_CLOSED;
            break;
        }

        /* Dekker publish-then-recheck: clear nudge_pending under wake_mu BEFORE scanning
         * edge WouldBlock sequences so any concurrent WouldBlock either precedes our scan
         * or posts a fresh SDR_WIN_KEY_NUDGE to IOCP. */
        AcquireSRWLockExclusive(&slot->wake_mu);
        slot->nudge_pending = 0;
        ReleaseSRWLockExclusive(&slot->wake_mu);

        int top_deferred = 0;
        int any_write_full = 0;
        int closed_top = 0;
        int waiting_published = 0;
        int force_zero_wait = 0;
        int did_probe_only = 0;
        int used_deferred = 0;
        ULONG removed = 0;
        AcquireSRWLockExclusive(&slot->state_mu);
        if (InterlockedCompareExchange(&slot->closed, 0, 0) != 0) {
            closed_top = 1;
        } else {
            if (iocp_first_turn < 0) {
                /* Alternate pipe-first vs IOCP-first turns so an always-ready Level pipe
                 * can NEVER starve queued AFD socket or async pipe completions even at max_events==1. */
                iocp_first_turn = (int)((slot->poll_fair_turn++) & 1u);
            }
            int emit_pipes_now = (iocp_first_turn && !did_iocp_first) ? 0 : 1;
            sdr_win_rearm_pending_locked(
                slot, out, max_events, &out_count, 1, emit_pipes_now, &top_deferred, &any_write_full
            );
            if (!emit_pipes_now) {
                did_iocp_first = 1;
            }
            if (out_count < max_events && (slot->deferred_cq_len > 0u || slot->deferred_wake)) {
                /* Drain packets saved by targeted sync-read pumping directly into cq[] (fixes R3-5) */
                uint32_t cap_take = (uint32_t)(max_events - out_count);
                uint32_t take = (slot->deferred_cq_len < cap_take) ? slot->deferred_cq_len : cap_take;
                if (take > 0u) {
                    memcpy(cq, slot->deferred_cq, (size_t)take * sizeof(OVERLAPPED_ENTRY));
                    uint32_t rem = slot->deferred_cq_len - take;
                    if (rem > 0u) {
                        memmove(slot->deferred_cq, slot->deferred_cq + take, (size_t)rem * sizeof(OVERLAPPED_ENTRY));
                    }
                    slot->deferred_cq_len = rem;
                    removed = (ULONG)take;
                }
                if (slot->deferred_wake && removed < cap_take) {
                    memset(&cq[removed], 0, sizeof(OVERLAPPED_ENTRY));
                    cq[removed].lpCompletionKey = SDR_WIN_KEY_WAKE;
                    removed++;
                    slot->deferred_wake = 0;
                }
                if (slot->deferred_cq_len > 0u || slot->deferred_wake) {
                    top_deferred = 1;
                }
                used_deferred = 1;
            } else if (!emit_pipes_now) {
                if (out_count >= max_events) {
                    if (top_deferred) sdr_win_relay_nudge_if_waiters_locked(slot);
                } else {
                    /* Probe IOCP non-blockingly first; if empty we loop to emit ready pipes. */
                    force_zero_wait = 1;
                    did_probe_only = (out_count == 0) ? 1 : 0;
                    slot->iocp_waiters++;
                    waiting_published = 1;
                }
            } else if (out_count >= max_events) {
                if (top_deferred) {
                    sdr_win_relay_nudge_if_waiters_locked(slot);
                }
            } else if (out_count > 0) {
                /* Still room in out[]: share the batch with any already-queued IOCP completions! */
                force_zero_wait = 1;
                slot->iocp_waiters++;
                waiting_published = 1;
            } else {
                /* Publish waiter intent under state_mu BEFORE releasing it so no concurrent
                 * waiter consuming a Level completion can skip relaying SDR_WIN_KEY_NUDGE. */
                slot->iocp_waiters++;
                waiting_published = 1;
            }
        }
        ReleaseSRWLockExclusive(&slot->state_mu);

        if (closed_top || InterlockedCompareExchange(&slot->closed, 0, 0) != 0) {
            if (waiting_published) {
                AcquireSRWLockExclusive(&slot->state_mu);
                if (slot->iocp_waiters > 0u) slot->iocp_waiters--;
                ReleaseSRWLockExclusive(&slot->state_mu);
            }
            if (used_deferred && removed > 0u) {
                /* Put popped deferred entries back so sdr_slot_destroy_resources drains them cleanly */
                AcquireSRWLockExclusive(&slot->state_mu);
                for (ULONG ri = 0; ri < removed; ri++) {
                    if (cq[ri].lpCompletionKey == SDR_WIN_KEY_WAKE) {
                        slot->deferred_wake = 1;
                    } else if (slot->deferred_cq != NULL && slot->deferred_cq_len < slot->deferred_cq_cap) {
                        slot->deferred_cq[slot->deferred_cq_len++] = cq[ri];
                    } else {
                        sdr_win_settle_oom_packet_locked(slot, &cq[ri]);
                    }
                }
                ReleaseSRWLockExclusive(&slot->state_mu);
            }
            err_rc = SDR_IO_CLOSED;
            break;
        }
        if (out_count >= max_events) break;

        BOOL ok = TRUE;
        if (!used_deferred) {
            DWORD wait_ms;
            if (force_zero_wait) {
                wait_ms = 0u;
            } else if (timeout_ms < 0) {
                wait_ms = any_write_full ? 5u : INFINITE;
            } else if (timeout_ms == 0) {
                wait_ms = 0u;
            } else {
                ULONGLONG now = GetTickCount64();
                if (now >= deadline) {
                    wait_ms = 0u;
                } else {
                    ULONGLONG rem = deadline - now;
                    wait_ms = (rem > (ULONGLONG)0x7FFFFFFFu) ? (DWORD)0x7FFFFFFFu : (DWORD)rem;
                    if (any_write_full && wait_ms > 5u) wait_ms = 5u;
                }
            }

            uint32_t want = (uint32_t)(max_events - out_count);
            LONG wdelay = InterlockedCompareExchange(&_sdr_win_test_wait_entry_delay_ms, 0, 0);
            if (wdelay > 0) Sleep((DWORD)wdelay);
            ok = GetQueuedCompletionStatusEx(slot->iocp, cq, want, &removed, wait_ms, FALSE);
        }

        if (!ok) {
            DWORD err = GetLastError();
            AcquireSRWLockExclusive(&slot->state_mu);
            if (waiting_published && slot->iocp_waiters > 0u) slot->iocp_waiters--;
            if (out_count > 0 && top_deferred) {
                sdr_win_relay_nudge_if_waiters_locked(slot);
            }
            ReleaseSRWLockExclusive(&slot->state_mu);
            if (err == WAIT_TIMEOUT) {
                if (InterlockedCompareExchange(&slot->closed, 0, 0) != 0) {
                    err_rc = SDR_IO_CLOSED;
                    break;
                }
                if (out_count > 0) break;
                if (did_probe_only) {
                    /* IOCP-first non-blocking probe found no queued completions: loop to check ready pipes */
                    continue;
                }
                if (any_write_full && timeout_ms != 0 && !(has_deadline && GetTickCount64() >= deadline)) {
                    /* Full write-end pipe 5ms slice expired before caller deadline: re-check quota */
                    continue;
                }
                break;
            }
            if (out_count > 0) break;
            err_rc = sdr_io_err_from_win32(err);
            break;
        }

        int woken_seen = 0;
        int closed_seen = 0;
        int nudge_seen = 0;
        int stale_seen = 0;
        int edge_fired = 0;
        int level_fired = 0;
        int64_t self_handle = sdr_handle_encode(slot->idx, slot->gen);

        AcquireSRWLockExclusive(&slot->state_mu);
        if (waiting_published && slot->iocp_waiters > 0u) slot->iocp_waiters--;
        for (ULONG i = 0; i < removed; i++) {
            ULONG_PTR key = cq[i].lpCompletionKey;
            if (key == SDR_WIN_KEY_CLOSE) {
                closed_seen = 1;
                continue;
            }
            if (key == SDR_WIN_KEY_WAKE) {
                AcquireSRWLockExclusive(&slot->wake_mu);
                slot->woken = 0;
                ReleaseSRWLockExclusive(&slot->wake_mu);
                woken_seen = 1;
                continue;
            }
            if (key == SDR_WIN_KEY_NUDGE) {
                nudge_seen = 1;
                continue;
            }
            if (key == SDR_WIN_KEY_PIPE && cq[i].lpOverlapped != NULL) {
                if (slot->in_flight_ops > 0) slot->in_flight_ops--;
                SDR_NTSTATUS pst = (SDR_NTSTATUS)cq[i].lpOverlapped->Internal;
                DWORD werr = (pst == SDR_STATUS_SUCCESS) ? 0u
                    : ((g_RtlNtStatusToDosError != NULL) ? g_RtlNtStatusToDosError(pst) : ERROR_BROKEN_PIPE);
                int64_t pipe_tok = 0;
                uint32_t raw_flags = 0u;
                int64_t comp_rseq = 0, comp_wseq = 0;
                if (sdr_proc_win_on_iocp_complete(
                        cq[i].lpOverlapped, cq[i].dwNumberOfBytesTransferred, werr,
                        &pipe_tok, &raw_flags, &comp_rseq, &comp_wseq)) {
                    int eidx = sdr_win_find_entry_locked(slot, SDR_POLL_SRC_PIPE_HANDLE, pipe_tok);
                    if (eidx >= 0) {
                        sdr_win_entry_t *e = &slot->entries[eidx];
                        if (e->active && !(e->mode == SDR_POLL_MODE_ONESHOT && e->pipe_disarmed)) {
                            uint32_t filt = 0u;
                            if ((e->interest & SDR_POLL_INT_READ) != 0) {
                                filt |= (raw_flags & (SDR_POLL_EVT_READABLE | SDR_POLL_EVT_READ_CLOSED | SDR_POLL_EVT_ERROR));
                            }
                            if ((e->interest & SDR_POLL_INT_WRITE) != 0) {
                                filt |= (raw_flags & (SDR_POLL_EVT_WRITABLE | SDR_POLL_EVT_WRITE_CLOSED | SDR_POLL_EVT_ERROR));
                            }
                            if (filt != 0u) {
                                if (out_count < max_events) {
                                    out[out_count].token = e->token;
                                    out[out_count].flags = filt;
                                    out[out_count].reserved = 0u;
                                    out_count++;
                                    if (e->mode == SDR_POLL_MODE_ONESHOT) {
                                        e->pipe_disarmed = 1;
                                    } else if (e->mode == SDR_POLL_MODE_EDGE) {
                                        if ((filt & (SDR_POLL_EVT_READABLE | SDR_POLL_EVT_READ_CLOSED)) != 0u) {
                                            e->edge_latched_read = 1;
                                            e->seen_read_wb_seq = comp_rseq;
                                            edge_fired = 1;
                                        }
                                        if ((filt & (SDR_POLL_EVT_WRITABLE | SDR_POLL_EVT_WRITE_CLOSED)) != 0u) {
                                            e->edge_latched_write = 1;
                                            e->seen_write_wb_seq = comp_wseq;
                                            edge_fired = 1;
                                        }
                                    } else if (e->mode == SDR_POLL_MODE_LEVEL) {
                                        level_fired = 1;
                                    }
                                } else {
                                    level_fired = 1;
                                }
                            } else {
                                stale_seen = 1;
                            }
                        } else {
                            stale_seen = 1;
                        }
                    } else {
                        stale_seen = 1;
                    }
                } else {
                    stale_seen = 1;
                }
                continue;
            }
            if (key != SDR_WIN_KEY_AFD || cq[i].lpOverlapped == NULL) continue;

            sdr_afd_op_t *op = (sdr_afd_op_t *)(void *)cq[i].lpOverlapped;
            if (slot->in_flight_ops > 0) slot->in_flight_ops--;

            uint32_t eidx = op->entry_idx;
            uint64_t egen = op->entry_gen;
            uint64_t ogen = op->op_gen;
            SDR_NTSTATUS op_status = op->iosb.Status;
            ULONG ev_bits = (op->poll_info.NumberOfHandles > 0u) ? op->poll_info.Handles[0].Events : 0u;
            free(op);

            if (eidx >= slot->entries_cap) {
                stale_seen = 1;
                continue;
            }
            sdr_win_entry_t *e = &slot->entries[eidx];
            if (!e->active || e->gen != egen || e->op_gen != ogen) {
                /* Stale or cancelled completion */
                stale_seen = 1;
                continue;
            }
            e->cur_op = NULL;
            e->armed = 0;

            if (op_status == SDR_STATUS_CANCELLED) {
                stale_seen = 1;
                continue;
            }
            if ((ev_bits & SDR_AFD_POLL_LOCAL_CLOSE) != 0u) {
                /* Local socket closed: disarm entry */
                if (e->src_kind == SDR_POLL_SRC_NET_HANDLE) {
                    sdr_net_win_unbind_poller(e->raw_handle, self_handle);
                }
                e->active = 0;
                e->gen++;
                e->needs_rearm = 0;
                stale_seen = 1;
                continue;
            }

            uint32_t flags = 0u;
            if ((ev_bits & (SDR_AFD_POLL_RECEIVE | SDR_AFD_POLL_RECEIVE_EXPEDITED | SDR_AFD_POLL_ACCEPT)) != 0u) {
                flags |= SDR_POLL_EVT_READABLE;
            }
            if ((ev_bits & (SDR_AFD_POLL_SEND | SDR_AFD_POLL_CONNECT)) != 0u) {
                flags |= SDR_POLL_EVT_WRITABLE;
            }
            if ((ev_bits & SDR_AFD_POLL_DISCONNECT) != 0u) {
                flags |= SDR_POLL_EVT_READABLE | SDR_POLL_EVT_READ_CLOSED;
            }
            if ((ev_bits & SDR_AFD_POLL_CONNECT_FAIL) != 0u) {
                flags |= SDR_POLL_EVT_WRITABLE | SDR_POLL_EVT_ERROR;
            }
            if ((ev_bits & SDR_AFD_POLL_ABORT) != 0u) {
                flags |= SDR_POLL_EVT_ERROR | SDR_POLL_EVT_READ_CLOSED | SDR_POLL_EVT_WRITE_CLOSED;
                if ((e->interest & SDR_POLL_INT_READ) != 0) flags |= SDR_POLL_EVT_READABLE;
                if ((e->interest & SDR_POLL_INT_WRITE) != 0) flags |= SDR_POLL_EVT_WRITABLE;
            }
            if (op_status != SDR_STATUS_SUCCESS && flags == 0u) {
                flags |= SDR_POLL_EVT_ERROR;
            }

            if (flags != 0u && out_count < max_events) {
                out[out_count].token = e->token;
                out[out_count].flags = flags;
                out[out_count].reserved = 0u;
                out_count++;
            }

            if (e->mode == SDR_POLL_MODE_LEVEL) {
                e->needs_rearm = 1;
                level_fired = 1;
            } else if (e->mode == SDR_POLL_MODE_EDGE && e->src_kind == SDR_POLL_SRC_NET_HANDLE) {
                int64_t cur_rseq = 0, cur_wseq = 0;
                (void)sdr_net_win_read_edge_seqs(e->raw_handle, &cur_rseq, &cur_wseq);
                /* Only update seen_*_wb_seq for the specific direction(s) latched on this delivery,
                 * never clobbering an unacknowledged WouldBlock in the opposite direction. */
                if ((flags & SDR_POLL_EVT_READABLE) != 0u
                    && (ev_bits & (SDR_AFD_POLL_RECEIVE | SDR_AFD_POLL_RECEIVE_EXPEDITED | SDR_AFD_POLL_ACCEPT)) != 0u) {
                    e->edge_latched_read = 1;
                    e->seen_read_wb_seq = cur_rseq;
                }
                if ((flags & SDR_POLL_EVT_WRITABLE) != 0u
                    && (ev_bits & (SDR_AFD_POLL_SEND | SDR_AFD_POLL_CONNECT | SDR_AFD_POLL_CONNECT_FAIL)) != 0u) {
                    e->edge_latched_write = 1;
                    e->seen_write_wb_seq = cur_wseq;
                }
                if ((ev_bits & SDR_AFD_POLL_DISCONNECT) != 0u) {
                    e->edge_latched_disconnect = 1;
                }
                if ((ev_bits & SDR_AFD_POLL_ABORT) != 0u) {
                    e->edge_latched_abort = 1;
                }
                /* Re-arm remaining unlatched bits (e.g. DISCONNECT/ABORT/WRITE while READ is latched) */
                e->needs_rearm = 1;
                edge_fired = 1;
            } else if (e->mode == SDR_POLL_MODE_ONESHOT) {
                /* Invalidate consumed generation until pollerModify re-arms */
                e->op_gen++;
            }
        }

        /* Before returning (or looping), immediately re-arm remaining unlatched Edge interests
         * and process any coalesced NUDGE so another waiter already blocked in IOCP can never
         * stall with unmonitored readiness. Level entries stay deferred until the next wait when
         * single-waiter, or relay a nudge to wake an already-blocked peer waiter on exit. */
        int deadline_expired = (has_deadline && GetTickCount64() >= deadline);
        if (!closed_seen && InterlockedCompareExchange(&slot->closed, 0, 0) == 0) {
            int deferred_rearm = level_fired || top_deferred;
            if (nudge_seen) {
                AcquireSRWLockExclusive(&slot->wake_mu);
                slot->nudge_pending = 0;
                ReleaseSRWLockExclusive(&slot->wake_mu);
            }
            if (edge_fired || nudge_seen) {
                sdr_win_rearm_pending_locked(slot, out, max_events, &out_count, 0, 0, &deferred_rearm, NULL);
            }
            int will_exit = (out_count > 0) || woken_seen || deadline_expired;
            if (deferred_rearm && will_exit) {
                sdr_win_relay_nudge_if_waiters_locked(slot);
            }
        }
        ReleaseSRWLockExclusive(&slot->state_mu);

        /* Close always takes priority over any same-batch I/O or Waker events */
        if (closed_seen || InterlockedCompareExchange(&slot->closed, 0, 0) != 0) {
            err_rc = SDR_IO_CLOSED;
            break;
        }
        if (out_count > 0) break;
        if (woken_seen) break;
        if (timeout_ms == 0 && !nudge_seen && !stale_seen && !did_probe_only) break;
        if (deadline_expired && !did_probe_only) break;
    }

    if (cq != stack_cq) free(cq);
    sdr_slot_release(slot);
    return (err_rc < 0) ? err_rc : out_count;
}

#else /* !defined(_WIN32) — POSIX (Linux epoll / macOS, iOS, BSD kqueue) */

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
#include <limits.h>
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include "include/sdr_posix_internal.h"

#if defined(__linux__)
#include <sys/epoll.h>
#include <sys/eventfd.h>
#define SDR_POLL_USE_EPOLL 1
#elif defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__) || defined(__DragonFly__)
#include <sys/event.h>
#include <sys/time.h>
#define SDR_POLL_USE_KQUEUE 1
#else
#error "Unsupported POSIX platform for sdr_os_poll.c (expected Linux epoll or BSD/Darwin kqueue)"
#endif

static int64_t sdr_mono_now_ms(void)
{
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
    return (int64_t)ts.tv_sec * 1000LL + (int64_t)(ts.tv_nsec / 1000000L);
}

#if !defined(SDR_POLL_USE_EPOLL)
static void sdr_poll_set_cloexec(int fd)
{
    int flags = fcntl(fd, F_GETFD);
    if (flags >= 0) {
        (void)fcntl(fd, F_SETFD, flags | FD_CLOEXEC);
    }
}
#endif

#if defined(SDR_POLL_USE_EPOLL)
#define SDR_EPOLL_WAKE_SENTINEL UINT64_MAX
typedef struct {
    int      active;
    uint32_t reg_gen;
    uint32_t next_alloc_gen;
    int64_t  token;
    int32_t  interest;
    int32_t  mode;
    int32_t  src_kind;
    int64_t  net_tok;
} sdr_fd_entry_t;

static uint32_t sdr_epoll_alloc_gen(sdr_fd_entry_t *e)
{
    uint32_t next = e->next_alloc_gen + 1u;
    if (next == 0u) next = 1u;
    e->next_alloc_gen = next;
    return next;
}

static void sdr_posix_retire_entry_locked(sdr_fd_entry_t *e)
{
    e->active = 0;
    e->reg_gen = sdr_epoll_alloc_gen(e);
    e->src_kind = 0;
    e->net_tok = -1;
}
#else
#define SDR_KQ_WAKE_IDENT  ((uintptr_t)0)
#define SDR_KQ_CLOSE_IDENT ((uintptr_t)1)
typedef struct {
    int       active;
    uintptr_t reg_gen;
    uintptr_t next_alloc_gen;
    int64_t   token;
    int32_t   interest;
    int32_t   mode;
    int32_t   src_kind;
    int64_t   net_tok;
    int       armed_read;
    int       armed_write;
    int32_t   batch_pos;
} sdr_fd_entry_t;

static uintptr_t sdr_kq_alloc_gen(sdr_fd_entry_t *e)
{
    uintptr_t next = e->next_alloc_gen + 1u;
    if (next == 0u) next = 1u;
    e->next_alloc_gen = next;
    return next;
}

static void sdr_posix_retire_entry_locked(sdr_fd_entry_t *e)
{
    e->active = 0;
    e->reg_gen = sdr_kq_alloc_gen(e);
    e->armed_read = 0;
    e->armed_write = 0;
    e->batch_pos = -1;
    e->src_kind = 0;
    e->net_tok = -1;
}
#endif

#define SDR_POLL_CHUNK_BITS 6
#define SDR_POLL_CHUNK_SIZE (1u << SDR_POLL_CHUNK_BITS)
#define SDR_POLL_MAX_CHUNKS 256u
#define SDR_POLL_MAX_SLOTS  (SDR_POLL_CHUNK_SIZE * SDR_POLL_MAX_CHUNKS)

typedef struct {
    pthread_mutex_t wake_mu;
    pthread_mutex_t state_mu;
    uint64_t gen;
    uint32_t idx;
    uint32_t refs;
    int in_use;
    int closed;
    int ownership_released;
    int woken;

    int os_fd;
#if defined(SDR_POLL_USE_EPOLL)
    int wake_fd;
#endif

    sdr_fd_entry_t *entries;
    int entries_cap;
} sdr_poll_slot_t;

static pthread_mutex_t g_table_mu = PTHREAD_MUTEX_INITIALIZER;
static sdr_poll_slot_t *g_chunks[SDR_POLL_MAX_CHUNKS];
static uint32_t g_num_chunks = 0;

static sdr_poll_slot_t *sdr_slot_by_idx(uint32_t idx)
{
    uint32_t ci = idx >> SDR_POLL_CHUNK_BITS;
    if (ci >= SDR_POLL_MAX_CHUNKS) return NULL;
    sdr_poll_slot_t *chunk = __atomic_load_n(&g_chunks[ci], __ATOMIC_ACQUIRE);
    if (chunk == NULL) return NULL;
    return &chunk[idx & (SDR_POLL_CHUNK_SIZE - 1u)];
}

static int64_t sdr_handle_encode(uint32_t idx, uint64_t gen)
{
    return (int64_t)((gen << 16) | (uint64_t)idx);
}

static sdr_poll_slot_t *sdr_slot_acquire(int64_t handle)
{
    if (handle <= 0) return NULL;
    uint32_t idx = (uint32_t)((uint64_t)handle & 0xFFFFu);
    uint64_t gen = ((uint64_t)handle) >> 16;
    if (gen == 0u || idx >= SDR_POLL_MAX_SLOTS) return NULL;
    sdr_poll_slot_t *slot = sdr_slot_by_idx(idx);
    if (slot == NULL) return NULL;
    pthread_mutex_lock(&slot->wake_mu);
    if (!slot->in_use || slot->closed || slot->gen != gen) {
        pthread_mutex_unlock(&slot->wake_mu);
        return NULL;
    }
    slot->refs++;
    pthread_mutex_unlock(&slot->wake_mu);
    return slot;
}

static void sdr_slot_destroy_resources(sdr_poll_slot_t *slot)
{
#if defined(SDR_POLL_USE_EPOLL)
    if (slot->wake_fd >= 0) {
        close(slot->wake_fd);
        slot->wake_fd = -1;
    }
#endif
    if (slot->os_fd >= 0) {
        close(slot->os_fd);
        slot->os_fd = -1;
    }
    free(slot->entries);
    slot->entries = NULL;
    slot->entries_cap = 0;
}

static int32_t sdr_wake_trigger_locked(sdr_poll_slot_t *slot);

static void sdr_close_broadcast_locked(sdr_poll_slot_t *slot)
{
#if defined(SDR_POLL_USE_EPOLL)
    if (slot->os_fd >= 0 && slot->wake_fd >= 0) {
        /* Switch wake_fd to level-triggered EPOLLIN and keep counter non-zero so ALL waiters wake */
        struct epoll_event wev;
        memset(&wev, 0, sizeof(wev));
        wev.events = EPOLLIN;
        wev.data.u64 = SDR_EPOLL_WAKE_SENTINEL;
        (void)epoll_ctl(slot->os_fd, EPOLL_CTL_MOD, slot->wake_fd, &wev);
        (void)sdr_wake_trigger_locked(slot);
    }
#else
    if (slot->os_fd >= 0) {
        /* Trigger the level-triggered (no EV_CLEAR) close EVFILT_USER so ALL waiters wake */
        struct kevent cev;
        EV_SET(&cev, SDR_KQ_CLOSE_IDENT, EVFILT_USER, 0, NOTE_TRIGGER, 0, NULL);
        for (;;) {
            if (kevent(slot->os_fd, &cev, 1, NULL, 0, NULL) == 0) break;
            if (errno == EINTR) continue;
            break;
        }
    }
#endif
}

static void sdr_slot_release(sdr_poll_slot_t *slot)
{
    int do_destroy = 0;
    pthread_mutex_lock(&slot->wake_mu);
    if (slot->refs > 0u) slot->refs--;
    if (slot->closed && slot->in_use) {
        if (slot->refs == 0u) {
            do_destroy = 1;
        } else {
            /* Chain-notify remaining waiters in case the OS uses exclusive/wakeup_one scheduling */
            sdr_close_broadcast_locked(slot);
        }
    }
    pthread_mutex_unlock(&slot->wake_mu);
    if (do_destroy) {
        sdr_slot_destroy_resources(slot);
        pthread_mutex_lock(&slot->wake_mu);
        slot->gen = (slot->gen >= 0x3FFFFFFFFFFFULL) ? 1ULL : (slot->gen + 1ULL);
        slot->in_use = 0;
        __atomic_store_n(&slot->closed, 0, __ATOMIC_RELEASE);
        slot->ownership_released = 0;
        slot->woken = 0;
        pthread_mutex_unlock(&slot->wake_mu);
    }
}

static int sdr_ensure_fd_entry_cap(sdr_poll_slot_t *slot, int fd)
{
    if (fd < 0) return -1;
    if (fd < slot->entries_cap) return 0;
    int ncap = (slot->entries_cap == 0) ? 64 : slot->entries_cap;
    while (ncap <= fd) {
        if (ncap > INT_MAX / 2) {
            ncap = fd + 1;
            break;
        }
        ncap *= 2;
    }
    sdr_fd_entry_t *ne = (sdr_fd_entry_t *)realloc(slot->entries, (size_t)ncap * sizeof(sdr_fd_entry_t));
    if (ne == NULL) return -1;
    memset(ne + slot->entries_cap, 0, (size_t)(ncap - slot->entries_cap) * sizeof(sdr_fd_entry_t));
    for (int i = slot->entries_cap; i < ncap; i++) {
        ne[i].net_tok = -1;
#if defined(SDR_POLL_USE_KQUEUE)
        ne[i].batch_pos = -1;
#endif
    }
    slot->entries = ne;
    slot->entries_cap = ncap;
    return 0;
}

static inline int sdr_posix_is_managed_kind(int32_t src_kind)
{
    return src_kind == SDR_POLL_SRC_NET_HANDLE || src_kind == SDR_POLL_SRC_PIPE_HANDLE;
}

static int32_t sdr_posix_acquire_source(int32_t src_kind, int64_t raw_handle, int *out_fd, int *out_pinned)
{
    *out_fd = -1;
    *out_pinned = 0;
    if (src_kind == SDR_POLL_SRC_NET_HANDLE) {
        if (!sdr_net_tok_is_canonical(raw_handle)) {
            return SDR_IO_INVALID_ARG;
        }
        int fd = sdr_net_posix_acquire_fd(raw_handle);
        if (fd < 0) {
            return SDR_IO_CLOSED;
        }
        *out_fd = fd;
        *out_pinned = 1;
        return SDR_IO_OK;
    }
    if (src_kind == SDR_POLL_SRC_PIPE_HANDLE) {
        if (!sdr_proc_posix_is_canonical_pipe(raw_handle)) {
            return SDR_IO_INVALID_ARG;
        }
        int fd = sdr_proc_posix_acquire_fd(raw_handle);
        if (fd < 0) {
            return SDR_IO_CLOSED;
        }
        *out_fd = fd;
        *out_pinned = 1;
        return SDR_IO_OK;
    }
    if (src_kind == SDR_POLL_SRC_RAW_SOCKET || src_kind == SDR_POLL_SRC_RAW_FD) {
        if (raw_handle < 0 || raw_handle > (int64_t)INT_MAX) {
            return SDR_IO_INVALID_ARG;
        }
        *out_fd = (int)raw_handle;
        return SDR_IO_OK;
    }
    return SDR_IO_INVALID_ARG;
}

static void sdr_posix_release_source(int32_t src_kind, int64_t raw_handle, int pinned)
{
    if (!pinned) return;
    if (src_kind == SDR_POLL_SRC_NET_HANDLE) {
        sdr_net_posix_release_fd(raw_handle);
    } else if (src_kind == SDR_POLL_SRC_PIPE_HANDLE) {
        sdr_proc_posix_release_fd(raw_handle);
    }
}

static int sdr_posix_retire_dead_managed_entry_locked(sdr_poll_slot_t *slot, int32_t src_kind, int64_t raw_handle)
{
    if (slot->entries == NULL) return 0;
    for (int i = 0; i < slot->entries_cap; i++) {
        sdr_fd_entry_t *e = &slot->entries[i];
        if (e->active && e->src_kind == src_kind && e->net_tok == raw_handle) {
            sdr_posix_retire_entry_locked(e);
            return 1;
        }
    }
    return 0;
}

static int sdr_posix_prepare_register_slot_locked(
    sdr_poll_slot_t *slot,
    int fd,
    int32_t src_kind,
    int64_t raw_handle
)
{
    sdr_fd_entry_t *e = &slot->entries[fd];
    if (!e->active) return SDR_IO_OK;

    if (sdr_posix_is_managed_kind(src_kind)) {
        if (e->src_kind == src_kind && e->net_tok == raw_handle) {
            return SDR_IO_INVALID_ARG;
        }
        sdr_posix_retire_entry_locked(e);
        return SDR_IO_OK;
    }

    if (e->src_kind == SDR_POLL_SRC_NET_HANDLE) {
        int probe_fd = sdr_net_posix_acquire_fd(e->net_tok);
        if (probe_fd >= 0) {
            sdr_net_posix_release_fd(e->net_tok);
            return SDR_IO_INVALID_ARG;
        }
        sdr_posix_retire_entry_locked(e);
        return SDR_IO_OK;
    }
    if (e->src_kind == SDR_POLL_SRC_PIPE_HANDLE) {
        int probe_fd = sdr_proc_posix_acquire_fd(e->net_tok);
        if (probe_fd >= 0) {
            sdr_proc_posix_release_fd(e->net_tok);
            return SDR_IO_INVALID_ARG;
        }
        sdr_posix_retire_entry_locked(e);
        return SDR_IO_OK;
    }

    return SDR_IO_INVALID_ARG;
}

static int32_t sdr_wake_trigger_locked(sdr_poll_slot_t *slot)
{
#if defined(SDR_POLL_USE_EPOLL)
    uint64_t one = 1u;
    for (;;) {
        ssize_t n = write(slot->wake_fd, &one, sizeof(one));
        if (n == (ssize_t)sizeof(one)) return SDR_IO_OK;
        if (n < 0) {
            if (errno == EINTR) continue;
            if (errno == EAGAIN) return SDR_IO_OK; /* Already signaled */
            return sdr_io_err_from_errno(errno);
        }
        return SDR_IO_OK;
    }
#else
    struct kevent uev;
    EV_SET(&uev, SDR_KQ_WAKE_IDENT, EVFILT_USER, 0, NOTE_TRIGGER, 0, NULL);
    for (;;) {
        if (kevent(slot->os_fd, &uev, 1, NULL, 0, NULL) == 0) return SDR_IO_OK;
        if (errno == EINTR) continue;
        return sdr_io_err_from_errno(errno);
    }
#endif
}

int64_t sdr_poll_create(void)
{
#if defined(SDR_POLL_USE_EPOLL)
    int os_fd = epoll_create1(EPOLL_CLOEXEC);
    if (os_fd < 0) return (int64_t)sdr_io_err_from_errno(errno);
    int wake_fd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
    if (wake_fd < 0) {
        int err = errno;
        close(os_fd);
        return (int64_t)sdr_io_err_from_errno(err);
    }
    struct epoll_event wev;
    memset(&wev, 0, sizeof(wev));
    wev.events = EPOLLIN | EPOLLET;
    wev.data.u64 = SDR_EPOLL_WAKE_SENTINEL;
    if (epoll_ctl(os_fd, EPOLL_CTL_ADD, wake_fd, &wev) != 0) {
        int err = errno;
        close(wake_fd);
        close(os_fd);
        return (int64_t)sdr_io_err_from_errno(err);
    }
#else
    int os_fd = kqueue();
    if (os_fd < 0) return (int64_t)sdr_io_err_from_errno(errno);
    sdr_poll_set_cloexec(os_fd);
    struct kevent uev[2];
    EV_SET(&uev[0], SDR_KQ_WAKE_IDENT, EVFILT_USER, EV_ADD | EV_CLEAR, 0, 0, NULL);
    EV_SET(&uev[1], SDR_KQ_CLOSE_IDENT, EVFILT_USER, EV_ADD | EV_ENABLE, 0, 0, NULL);
    if (kevent(os_fd, uev, 2, NULL, 0, NULL) != 0) {
        int err = errno;
        close(os_fd);
        return (int64_t)sdr_io_err_from_errno(err);
    }
#endif

    pthread_mutex_lock(&g_table_mu);
    sdr_poll_slot_t *chosen = NULL;
    for (uint32_t ci = 0; ci < g_num_chunks && chosen == NULL; ci++) {
        sdr_poll_slot_t *chunk = g_chunks[ci];
        for (uint32_t j = 0; j < SDR_POLL_CHUNK_SIZE; j++) {
            pthread_mutex_lock(&chunk[j].wake_mu);
            if (!chunk[j].in_use) {
                chosen = &chunk[j];
                if (chosen->gen == 0u) chosen->gen = 1u;
                chosen->in_use = 1;
                __atomic_store_n(&chosen->closed, 0, __ATOMIC_RELEASE);
                chosen->ownership_released = 0;
                chosen->woken = 0;
                chosen->refs = 1u;
                chosen->os_fd = os_fd;
#if defined(SDR_POLL_USE_EPOLL)
                chosen->wake_fd = wake_fd;
#endif
                pthread_mutex_unlock(&chunk[j].wake_mu);
                break;
            }
            pthread_mutex_unlock(&chunk[j].wake_mu);
        }
    }
    if (chosen == NULL && g_num_chunks < SDR_POLL_MAX_CHUNKS) {
        sdr_poll_slot_t *chunk = (sdr_poll_slot_t *)calloc(SDR_POLL_CHUNK_SIZE, sizeof(sdr_poll_slot_t));
        if (chunk != NULL) {
            uint32_t ci = g_num_chunks;
            for (uint32_t j = 0; j < SDR_POLL_CHUNK_SIZE; j++) {
                pthread_mutex_init(&chunk[j].wake_mu, NULL);
                pthread_mutex_init(&chunk[j].state_mu, NULL);
                chunk[j].idx = (ci << SDR_POLL_CHUNK_BITS) | j;
                chunk[j].gen = 1u;
                chunk[j].os_fd = -1;
#if defined(SDR_POLL_USE_EPOLL)
                chunk[j].wake_fd = -1;
#endif
            }
            chosen = &chunk[0];
            chosen->in_use = 1;
            chosen->refs = 1u;
            chosen->os_fd = os_fd;
#if defined(SDR_POLL_USE_EPOLL)
            chosen->wake_fd = wake_fd;
#endif
            __atomic_store_n(&g_chunks[ci], chunk, __ATOMIC_RELEASE);
            g_num_chunks = ci + 1u;
        }
    }
    pthread_mutex_unlock(&g_table_mu);

    if (chosen == NULL) {
#if defined(SDR_POLL_USE_EPOLL)
        close(wake_fd);
#endif
        close(os_fd);
        return (int64_t)SDR_IO_ERR_GENERIC;
    }
    return sdr_handle_encode(chosen->idx, chosen->gen);
}

void sdr_poll_close(int64_t handle)
{
    if (handle <= 0) return;
    uint32_t idx = (uint32_t)((uint64_t)handle & 0xFFFFu);
    uint64_t gen = ((uint64_t)handle) >> 16;
    if (gen == 0u || idx >= SDR_POLL_MAX_SLOTS) return;
    sdr_poll_slot_t *slot = sdr_slot_by_idx(idx);
    if (slot == NULL) return;

    int marked_closed = 0;
    int pinned_temp = 0;
    pthread_mutex_lock(&slot->wake_mu);
    if (slot->in_use && slot->gen == gen) {
        if (!slot->closed) {
            __atomic_store_n(&slot->closed, 1, __ATOMIC_RELEASE);
            marked_closed = 1;
            if (slot->refs > 1u && slot->os_fd >= 0) {
                sdr_close_broadcast_locked(slot);
            }
        } else if (!slot->ownership_released && slot->refs > 0u) {
            slot->refs++;
            pinned_temp = 1;
        }
    }
    pthread_mutex_unlock(&slot->wake_mu);
    if (!marked_closed && !pinned_temp) return;

    /* Owner or temporary ref pins `slot` alive here: serialize with in-flight register/modify/remove
     * under state_mu and retire all active entries before ANY concurrent pollerClose returns. */
    pthread_mutex_lock(&slot->state_mu);
    if (!slot->ownership_released) {
        if (slot->entries != NULL) {
            for (int i = 0; i < slot->entries_cap; i++) {
                if (slot->entries[i].active) {
                    sdr_posix_retire_entry_locked(&slot->entries[i]);
                }
            }
        }
        pthread_mutex_lock(&slot->wake_mu);
        slot->ownership_released = 1;
        pthread_mutex_unlock(&slot->wake_mu);
    }
    pthread_mutex_unlock(&slot->state_mu);

    /* Drop owner ref (or temporary ref); destroys os_fd/entries once all waiters exit */
    sdr_slot_release(slot);
}

int32_t sdr_poll_wake(int64_t handle)
{
    if (handle <= 0) return SDR_IO_CLOSED;
    uint32_t idx = (uint32_t)((uint64_t)handle & 0xFFFFu);
    uint64_t gen = ((uint64_t)handle) >> 16;
    if (gen == 0u || idx >= SDR_POLL_MAX_SLOTS) return SDR_IO_CLOSED;
    sdr_poll_slot_t *slot = sdr_slot_by_idx(idx);
    if (slot == NULL) return SDR_IO_CLOSED;

    int32_t rc = SDR_IO_OK;
    pthread_mutex_lock(&slot->wake_mu);
    if (!slot->in_use || slot->closed || slot->gen != gen || slot->os_fd < 0) {
        rc = SDR_IO_CLOSED;
    } else if (!slot->woken) {
        slot->woken = 1;
        rc = sdr_wake_trigger_locked(slot);
        if (rc != SDR_IO_OK) {
            slot->woken = 0;
        }
    }
    pthread_mutex_unlock(&slot->wake_mu);
    return rc;
}

#if defined(SDR_POLL_USE_EPOLL)

static uint64_t sdr_epoll_pack_data(int fd, uint32_t gen)
{
    /* fd >= 0 has bit 31 clear, so this never collides with SDR_EPOLL_WAKE_SENTINEL (UINT64_MAX) */
    return (((uint64_t)gen) << 32) | (uint64_t)(uint32_t)fd;
}

static uint32_t sdr_epoll_events_mask(int32_t interest, int32_t mode)
{
    uint32_t ev = EPOLLRDHUP;
    if ((interest & SDR_POLL_INT_READ) != 0) ev |= EPOLLIN;
    if ((interest & SDR_POLL_INT_WRITE) != 0) ev |= EPOLLOUT;
    if (mode == SDR_POLL_MODE_EDGE) ev |= EPOLLET;
    else if (mode == SDR_POLL_MODE_ONESHOT) ev |= EPOLLONESHOT;
    return ev;
}

int32_t sdr_poll_register(int64_t handle, int32_t src_kind, int64_t raw_handle, int64_t token, int32_t interest, int32_t mode)
{
    if ((interest & (SDR_POLL_INT_READ | SDR_POLL_INT_WRITE)) == 0) return SDR_IO_INVALID_ARG;
    if (mode < SDR_POLL_MODE_EDGE || mode > SDR_POLL_MODE_LEVEL) return SDR_IO_INVALID_ARG;

    int fd = -1;
    int pinned = 0;
    int32_t src_rc = sdr_posix_acquire_source(src_kind, raw_handle, &fd, &pinned);
    if (src_rc != SDR_IO_OK) return src_rc;

    sdr_poll_slot_t *slot = sdr_slot_acquire(handle);
    if (slot == NULL) {
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        return SDR_IO_CLOSED;
    }

    pthread_mutex_lock(&slot->state_mu);
    if (__atomic_load_n(&slot->closed, __ATOMIC_ACQUIRE)) {
        pthread_mutex_unlock(&slot->state_mu);
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        sdr_slot_release(slot);
        return SDR_IO_CLOSED;
    }
    if (sdr_ensure_fd_entry_cap(slot, fd) != 0) {
        pthread_mutex_unlock(&slot->state_mu);
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        sdr_slot_release(slot);
        return SDR_IO_ERR_GENERIC;
    }
    int32_t prep_rc = sdr_posix_prepare_register_slot_locked(slot, fd, src_kind, raw_handle);
    if (prep_rc != SDR_IO_OK) {
        pthread_mutex_unlock(&slot->state_mu);
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        sdr_slot_release(slot);
        return prep_rc;
    }

    sdr_fd_entry_t *e = &slot->entries[fd];
    uint32_t attempt_gen = sdr_epoll_alloc_gen(e);
    struct epoll_event ev;
    memset(&ev, 0, sizeof(ev));
    ev.events = sdr_epoll_events_mask(interest, mode);
    ev.data.u64 = sdr_epoll_pack_data(fd, attempt_gen);

    int32_t rc = SDR_IO_OK;
    if (epoll_ctl(slot->os_fd, EPOLL_CTL_ADD, fd, &ev) != 0) {
        rc = (errno == EEXIST) ? SDR_IO_INVALID_ARG : sdr_io_err_from_errno(errno);
    } else {
        e->active = 1;
        e->reg_gen = attempt_gen;
        e->token = token;
        e->interest = interest;
        e->mode = mode;
        e->src_kind = src_kind;
        e->net_tok = sdr_posix_is_managed_kind(src_kind) ? raw_handle : -1;
    }
    pthread_mutex_unlock(&slot->state_mu);
    sdr_posix_release_source(src_kind, raw_handle, pinned);
    sdr_slot_release(slot);
    return rc;
}

int32_t sdr_poll_modify(int64_t handle, int32_t src_kind, int64_t raw_handle, int64_t token, int32_t interest, int32_t mode)
{
    if ((interest & (SDR_POLL_INT_READ | SDR_POLL_INT_WRITE)) == 0) return SDR_IO_INVALID_ARG;
    if (mode < SDR_POLL_MODE_EDGE || mode > SDR_POLL_MODE_LEVEL) return SDR_IO_INVALID_ARG;

    int fd = -1;
    int pinned = 0;
    int32_t src_rc = sdr_posix_acquire_source(src_kind, raw_handle, &fd, &pinned);
    if (src_rc == SDR_IO_INVALID_ARG) return SDR_IO_INVALID_ARG;

    sdr_poll_slot_t *slot = sdr_slot_acquire(handle);
    if (slot == NULL) {
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        return SDR_IO_CLOSED;
    }

    pthread_mutex_lock(&slot->state_mu);
    if (__atomic_load_n(&slot->closed, __ATOMIC_ACQUIRE)) {
        pthread_mutex_unlock(&slot->state_mu);
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        sdr_slot_release(slot);
        return SDR_IO_CLOSED;
    }
    if (src_rc == SDR_IO_CLOSED) {
        int found = sdr_posix_retire_dead_managed_entry_locked(slot, src_kind, raw_handle);
        pthread_mutex_unlock(&slot->state_mu);
        sdr_slot_release(slot);
        return found ? SDR_IO_CLOSED : SDR_IO_INVALID_ARG;
    }
    if (fd >= slot->entries_cap
        || !slot->entries[fd].active
        || slot->entries[fd].src_kind != src_kind
        || (sdr_posix_is_managed_kind(src_kind) && slot->entries[fd].net_tok != raw_handle)) {
        pthread_mutex_unlock(&slot->state_mu);
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        sdr_slot_release(slot);
        return SDR_IO_INVALID_ARG;
    }

    sdr_fd_entry_t *e = &slot->entries[fd];
    uint32_t attempt_gen = sdr_epoll_alloc_gen(e);
    struct epoll_event ev;
    memset(&ev, 0, sizeof(ev));
    ev.events = sdr_epoll_events_mask(interest, mode);
    ev.data.u64 = sdr_epoll_pack_data(fd, attempt_gen);

    int32_t rc = SDR_IO_OK;
    if (epoll_ctl(slot->os_fd, EPOLL_CTL_MOD, fd, &ev) != 0) {
        int err = errno;
        if (err == EBADF || err == ENOENT) {
            sdr_posix_retire_entry_locked(e);
        }
        rc = sdr_io_err_from_errno(err);
    } else {
        e->reg_gen = attempt_gen;
        e->token = token;
        e->interest = interest;
        e->mode = mode;
    }
    pthread_mutex_unlock(&slot->state_mu);
    sdr_posix_release_source(src_kind, raw_handle, pinned);
    sdr_slot_release(slot);
    return rc;
}

int32_t sdr_poll_remove(int64_t handle, int32_t src_kind, int64_t raw_handle)
{
    int fd = -1;
    int pinned = 0;
    int32_t src_rc = sdr_posix_acquire_source(src_kind, raw_handle, &fd, &pinned);
    if (src_rc == SDR_IO_INVALID_ARG) return SDR_IO_INVALID_ARG;

    sdr_poll_slot_t *slot = sdr_slot_acquire(handle);
    if (slot == NULL) {
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        return SDR_IO_CLOSED;
    }

    pthread_mutex_lock(&slot->state_mu);
    if (__atomic_load_n(&slot->closed, __ATOMIC_ACQUIRE)) {
        pthread_mutex_unlock(&slot->state_mu);
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        sdr_slot_release(slot);
        return SDR_IO_CLOSED;
    }
    if (src_rc == SDR_IO_CLOSED) {
        int found = sdr_posix_retire_dead_managed_entry_locked(slot, src_kind, raw_handle);
        pthread_mutex_unlock(&slot->state_mu);
        sdr_slot_release(slot);
        return found ? SDR_IO_OK : SDR_IO_INVALID_ARG;
    }
    if (fd >= slot->entries_cap
        || !slot->entries[fd].active
        || slot->entries[fd].src_kind != src_kind
        || (sdr_posix_is_managed_kind(src_kind) && slot->entries[fd].net_tok != raw_handle)) {
        pthread_mutex_unlock(&slot->state_mu);
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        sdr_slot_release(slot);
        return SDR_IO_INVALID_ARG;
    }

    int32_t rc = SDR_IO_OK;
    if (epoll_ctl(slot->os_fd, EPOLL_CTL_DEL, fd, NULL) != 0) {
        if (errno != ENOENT && errno != EBADF) {
            rc = sdr_io_err_from_errno(errno);
        }
    }
    sdr_posix_retire_entry_locked(&slot->entries[fd]);
    pthread_mutex_unlock(&slot->state_mu);
    sdr_posix_release_source(src_kind, raw_handle, pinned);
    sdr_slot_release(slot);
    return rc;
}

int32_t sdr_poll_wait(int64_t handle, void *out_events, int32_t max_events, int64_t timeout_ms)
{
    if (out_events == NULL || max_events <= 0) return SDR_IO_INVALID_ARG;
    sdr_poll_slot_t *slot = sdr_slot_acquire(handle);
    if (slot == NULL) return SDR_IO_CLOSED;

    sdr_poll_event_t *out = (sdr_poll_event_t *)out_events;
    int has_deadline = (timeout_ms > 0);
    int64_t deadline = has_deadline ? (sdr_mono_now_ms() + timeout_ms) : 0;

    struct epoll_event stack_ev[256];
    struct epoll_event *evbuf = stack_ev;
    if (max_events > 256) {
        evbuf = (struct epoll_event *)malloc((size_t)max_events * sizeof(struct epoll_event));
        if (evbuf == NULL) {
            sdr_slot_release(slot);
            return SDR_IO_ERR_GENERIC;
        }
    }

    int32_t out_count = 0;
    int32_t err_rc = 0;

    for (;;) {
        if (__atomic_load_n(&slot->closed, __ATOMIC_ACQUIRE)) {
            err_rc = SDR_IO_CLOSED;
            break;
        }

        int wait_ms;
        if (timeout_ms < 0) {
            wait_ms = -1;
        } else if (timeout_ms == 0) {
            wait_ms = 0;
        } else {
            int64_t rem = deadline - sdr_mono_now_ms();
            if (rem <= 0) wait_ms = 0;
            else if (rem > (int64_t)INT_MAX) wait_ms = INT_MAX;
            else wait_ms = (int)rem;
        }

        int n = epoll_wait(slot->os_fd, evbuf, max_events, wait_ms);
        if (n < 0) {
            if (errno == EINTR) {
                if (__atomic_load_n(&slot->closed, __ATOMIC_ACQUIRE)) {
                    err_rc = SDR_IO_CLOSED;
                    break;
                }
                if (has_deadline && sdr_mono_now_ms() >= deadline) break;
                continue;
            }
            err_rc = sdr_io_err_from_errno(errno);
            break;
        }
        if (n == 0) {
            if (__atomic_load_n(&slot->closed, __ATOMIC_ACQUIRE)) {
                err_rc = SDR_IO_CLOSED;
            }
            break;
        }

        int woken_seen = 0;
        int closed_seen = 0;
        int stale_seen = 0;
        pthread_mutex_lock(&slot->state_mu);
        for (int i = 0; i < n; i++) {
            if (evbuf[i].data.u64 == SDR_EPOLL_WAKE_SENTINEL) {
                pthread_mutex_lock(&slot->wake_mu);
                if (slot->closed) {
                    /* Leave wake_fd level-triggered and non-empty so all concurrent waiters wake */
                    closed_seen = 1;
                } else {
                    uint64_t drain = 0;
                    while (read(slot->wake_fd, &drain, sizeof(drain)) > 0) { }
                    slot->woken = 0;
                    woken_seen = 1;
                }
                pthread_mutex_unlock(&slot->wake_mu);
                continue;
            }
            uint32_t ev_gen = (uint32_t)(evbuf[i].data.u64 >> 32);
            int fd = (int)(uint32_t)(evbuf[i].data.u64 & 0xFFFFFFFFu);
            if (fd < 0 || fd >= slot->entries_cap
                || !slot->entries[fd].active
                || slot->entries[fd].reg_gen != ev_gen) {
                stale_seen = 1;
                continue;
            }
            sdr_fd_entry_t *e = &slot->entries[fd];
            uint32_t rev = evbuf[i].events;
            uint32_t flags = 0u;
            if ((rev & EPOLLIN) != 0u) flags |= SDR_POLL_EVT_READABLE;
            if ((rev & EPOLLOUT) != 0u) flags |= SDR_POLL_EVT_WRITABLE;
            if ((rev & EPOLLRDHUP) != 0u) flags |= SDR_POLL_EVT_READABLE | SDR_POLL_EVT_READ_CLOSED;
            if ((rev & EPOLLHUP) != 0u) {
                flags |= SDR_POLL_EVT_READ_CLOSED | SDR_POLL_EVT_WRITE_CLOSED;
                if ((e->interest & SDR_POLL_INT_READ) != 0) flags |= SDR_POLL_EVT_READABLE;
                if ((e->interest & SDR_POLL_INT_WRITE) != 0) flags |= SDR_POLL_EVT_WRITABLE;
            }
            if ((rev & EPOLLERR) != 0u) {
                flags |= SDR_POLL_EVT_ERROR;
                if ((e->interest & SDR_POLL_INT_READ) != 0) flags |= SDR_POLL_EVT_READABLE;
                if ((e->interest & SDR_POLL_INT_WRITE) != 0) flags |= SDR_POLL_EVT_WRITABLE;
            }
            if (flags != 0u && out_count < max_events) {
                out[out_count].token = e->token;
                out[out_count].flags = flags;
                out[out_count].reserved = 0u;
                out_count++;
            }
        }
        pthread_mutex_unlock(&slot->state_mu);

        /* Close always takes priority over any same-batch I/O or Waker events */
        if (closed_seen || __atomic_load_n(&slot->closed, __ATOMIC_ACQUIRE)) {
            err_rc = SDR_IO_CLOSED;
            break;
        }
        if (out_count > 0) break;
        if (woken_seen) break;
        if (timeout_ms == 0 && !stale_seen) break;
        if (has_deadline && sdr_mono_now_ms() >= deadline) break;
    }

    if (evbuf != stack_ev) free(evbuf);
    sdr_slot_release(slot);
    return (err_rc < 0) ? err_rc : out_count;
}

#else /* SDR_POLL_USE_KQUEUE */

static uint16_t sdr_kq_add_flags(int32_t mode)
{
    uint16_t f = (uint16_t)(EV_ADD | EV_ENABLE);
    if (mode == SDR_POLL_MODE_EDGE) f |= (uint16_t)EV_CLEAR;
    else if (mode == SDR_POLL_MODE_ONESHOT) f |= (uint16_t)EV_ONESHOT;
    return f;
}

static void sdr_kq_delete_filter_ignore_enoent(int kq, int fd, int16_t filter)
{
    struct kevent kev;
    EV_SET(&kev, (uintptr_t)fd, filter, EV_DELETE, 0, 0, NULL);
    (void)kevent(kq, &kev, 1, NULL, 0, NULL);
}

static int sdr_kq_restore_filters_locked(
    int kq,
    int fd,
    int restore_read,
    int restore_write,
    int32_t old_mode,
    uintptr_t restore_gen
)
{
    if (!restore_read && !restore_write) return 1;
    uint16_t old_flags = sdr_kq_add_flags(old_mode);
#ifdef EV_RECEIPT
    struct kevent rch[2];
    struct kevent rrec[2];
    int rn = 0;
    int r_idx = -1, w_idx = -1;
    if (restore_read) {
        r_idx = rn;
        EV_SET(&rch[rn++], (uintptr_t)fd, EVFILT_READ, (uint16_t)(old_flags | EV_RECEIPT), 0, 0, (void *)restore_gen);
    }
    if (restore_write) {
        w_idx = rn;
        EV_SET(&rch[rn++], (uintptr_t)fd, EVFILT_WRITE, (uint16_t)(old_flags | EV_RECEIPT), 0, 0, (void *)restore_gen);
    }
    int rr = 0;
    for (;;) {
        rr = kevent(kq, rch, rn, rrec, rn, NULL);
        if (rr >= 0) break;
        if (errno == EINTR) continue;
        return 0;
    }
    int r_ok = 0, w_ok = 0, fail = (rr < rn);
    for (int i = 0; i < rr; i++) {
        if ((rrec[i].flags & EV_ERROR) != 0u && rrec[i].data != 0) {
            fail = 1;
        } else {
            if (i == r_idx) r_ok = 1;
            if (i == w_idx) w_ok = 1;
        }
    }
    if (fail) {
        if (r_ok) sdr_kq_delete_filter_ignore_enoent(kq, fd, EVFILT_READ);
        if (w_ok) sdr_kq_delete_filter_ignore_enoent(kq, fd, EVFILT_WRITE);
        return 0;
    }
    return 1;
#else
    struct kevent rch[2];
    int rn = 0;
    if (restore_read) EV_SET(&rch[rn++], (uintptr_t)fd, EVFILT_READ, old_flags, 0, 0, (void *)restore_gen);
    if (restore_write) EV_SET(&rch[rn++], (uintptr_t)fd, EVFILT_WRITE, old_flags, 0, 0, (void *)restore_gen);
    for (;;) {
        if (kevent(kq, rch, rn, NULL, 0, NULL) == 0) return 1;
        if (errno == EINTR) continue;
        if (restore_read) sdr_kq_delete_filter_ignore_enoent(kq, fd, EVFILT_READ);
        if (restore_write) sdr_kq_delete_filter_ignore_enoent(kq, fd, EVFILT_WRITE);
        return 0;
    }
#endif
}

static int32_t sdr_kq_apply_interest_locked(
    sdr_poll_slot_t *slot,
    int fd,
    int32_t src_kind,
    int64_t raw_handle,
    int64_t token,
    int32_t interest,
    int32_t mode,
    int is_modify
)
{
    sdr_fd_entry_t *e = &slot->entries[fd];
    uint16_t flags = sdr_kq_add_flags(mode);
    /* Every kernel-visible EV_ADD attempt gets a strictly distinct monotonic generation that
     * is never rolled back or reused, even if a partial ADD fails and rolls back. */
    uintptr_t attempt_gen = sdr_kq_alloc_gen(e);

    int want_read = (interest & SDR_POLL_INT_READ) != 0;
    int want_write = (interest & SDR_POLL_INT_WRITE) != 0;
    int old_armed_read = is_modify ? e->armed_read : 0;
    int old_armed_write = is_modify ? e->armed_write : 0;
    int32_t old_mode = e->mode;

    /* Always delete previously armed filters before EV_ADD:
     * XNU/BSD kqueue bitwise-ORs EV_CLEAR / EV_ONESHOT onto existing knotes instead of clearing old
     * trigger mode flags, and deleting purges any stale queued event for a prior token/generation. */
#ifdef EV_RECEIPT
    struct kevent ch[4];
    struct kevent receipts[4];
    int nch = 0;
    int del_read_idx = -1;
    int del_write_idx = -1;
    if (old_armed_read) {
        del_read_idx = nch;
        EV_SET(&ch[nch++], (uintptr_t)fd, EVFILT_READ, (uint16_t)(EV_DELETE | EV_RECEIPT), 0, 0, NULL);
    }
    if (old_armed_write) {
        del_write_idx = nch;
        EV_SET(&ch[nch++], (uintptr_t)fd, EVFILT_WRITE, (uint16_t)(EV_DELETE | EV_RECEIPT), 0, 0, NULL);
    }
    int add_start = nch;
    int add_read_idx = -1;
    int add_write_idx = -1;
    if (want_read) {
        add_read_idx = nch;
        EV_SET(&ch[nch++], (uintptr_t)fd, EVFILT_READ, (uint16_t)(flags | EV_RECEIPT), 0, 0, (void *)attempt_gen);
    }
    if (want_write) {
        add_write_idx = nch;
        EV_SET(&ch[nch++], (uintptr_t)fd, EVFILT_WRITE, (uint16_t)(flags | EV_RECEIPT), 0, 0, (void *)attempt_gen);
    }

    int r = 0;
    for (;;) {
        r = kevent(slot->os_fd, ch, nch, receipts, nch, NULL);
        if (r >= 0) break;
        if (errno == EINTR) continue;
        return sdr_io_err_from_errno(errno);
    }

    int del_err = 0;
    int was_deleted_read = 0;
    int was_deleted_write = 0;
    for (int i = 0; i < add_start && i < r; i++) {
        int rec_err = ((receipts[i].flags & EV_ERROR) != 0u) ? (int)receipts[i].data : 0;
        if (rec_err == 0) {
            if (i == del_read_idx) was_deleted_read = 1;
            if (i == del_write_idx) was_deleted_write = 1;
        } else if (rec_err != ENOENT) {
            if (del_err == 0) del_err = rec_err;
        }
    }

    int add_err = 0;
    int read_ok = 0;
    int write_ok = 0;
    for (int i = add_start; i < r; i++) {
        int rec_err = ((receipts[i].flags & EV_ERROR) != 0u) ? (int)receipts[i].data : 0;
        if (rec_err != 0) {
            if (add_err == 0) add_err = rec_err;
        } else {
            if (i == add_read_idx) read_ok = 1;
            if (i == add_write_idx) write_ok = 1;
        }
    }
    int fail_err = (del_err != 0) ? del_err : ((add_err != 0) ? add_err : ((r < nch) ? EIO : 0));
    if (fail_err != 0) {
        if (read_ok) sdr_kq_delete_filter_ignore_enoent(slot->os_fd, fd, EVFILT_READ);
        if (write_ok) sdr_kq_delete_filter_ignore_enoent(slot->os_fd, fd, EVFILT_WRITE);
        if (is_modify) {
            int oneshot_pending = (old_mode == SDR_POLL_MODE_ONESHOT)
                                  && ((old_armed_read && !was_deleted_read)
                                      || (old_armed_write && !was_deleted_write));
            if (fail_err == EBADF) {
                sdr_posix_retire_entry_locked(e);
            } else if (oneshot_pending) {
                /* At least one armed Oneshot filter returned ENOENT on EV_DELETE, meaning a
                 * concurrent waiter has ALREADY dequeued it with udata == old e->reg_gen and is
                 * waiting on state_mu to claim single delivery. Preserve active=1 and old e->reg_gen
                 * without restoring the deleted companion filter so the pending Oneshot delivers
                 * cleanly and is neither lost nor double-delivered. */
                e->armed_read = 0;
                e->armed_write = 0;
            } else if (was_deleted_read || was_deleted_write) {
                uintptr_t restore_gen = sdr_kq_alloc_gen(e);
                if (sdr_kq_restore_filters_locked(slot->os_fd, fd, was_deleted_read, was_deleted_write, old_mode, restore_gen)) {
                    e->reg_gen = restore_gen;
                    e->armed_read = was_deleted_read;
                    e->armed_write = was_deleted_write;
                } else {
                    /* Rollback also failed: explicitly deactivate so no zombie active=1/armed=0 remains */
                    sdr_posix_retire_entry_locked(e);
                }
            } else if (old_mode == SDR_POLL_MODE_ONESHOT) {
                /* Already-consumed Oneshot (old_armed_read == 0 && old_armed_write == 0) */
                e->armed_read = 0;
                e->armed_write = 0;
            } else if (old_armed_read || old_armed_write) {
                /* Non-Oneshot filters unexpectedly vanished from kernel: deactivate dead entry */
                sdr_posix_retire_entry_locked(e);
            }
        }
        return sdr_io_err_from_errno(fail_err);
    }
#else
    int was_deleted_read = 0;
    int was_deleted_write = 0;
    if (old_armed_read) {
        struct kevent dkev;
        EV_SET(&dkev, (uintptr_t)fd, EVFILT_READ, EV_DELETE, 0, 0, NULL);
        if (kevent(slot->os_fd, &dkev, 1, NULL, 0, NULL) == 0) was_deleted_read = 1;
        else if (errno != ENOENT) {
            int err = errno;
            if (err == EBADF) {
                sdr_posix_retire_entry_locked(e);
            }
            return sdr_io_err_from_errno(err);
        }
    }
    if (old_armed_write) {
        struct kevent dkev;
        EV_SET(&dkev, (uintptr_t)fd, EVFILT_WRITE, EV_DELETE, 0, 0, NULL);
        if (kevent(slot->os_fd, &dkev, 1, NULL, 0, NULL) == 0) was_deleted_write = 1;
        else if (errno != ENOENT) {
            int err = errno;
            if (is_modify && was_deleted_read) {
                uintptr_t rgen = sdr_kq_alloc_gen(e);
                if (sdr_kq_restore_filters_locked(slot->os_fd, fd, 1, 0, old_mode, rgen)) {
                    e->reg_gen = rgen;
                    e->armed_read = 1;
                    e->armed_write = 0;
                } else {
                    sdr_posix_retire_entry_locked(e);
                }
            } else if (err == EBADF) {
                sdr_posix_retire_entry_locked(e);
            }
            return sdr_io_err_from_errno(err);
        }
    }

    int read_ok = 0;
    int write_ok = 0;
    int add_err = 0;
    if (want_read) {
        struct kevent akev;
        EV_SET(&akev, (uintptr_t)fd, EVFILT_READ, flags, 0, 0, (void *)attempt_gen);
        for (;;) {
            if (kevent(slot->os_fd, &akev, 1, NULL, 0, NULL) == 0) { read_ok = 1; break; }
            if (errno == EINTR) continue;
            add_err = errno;
            break;
        }
    }
    if (add_err == 0 && want_write) {
        struct kevent akev;
        EV_SET(&akev, (uintptr_t)fd, EVFILT_WRITE, flags, 0, 0, (void *)attempt_gen);
        for (;;) {
            if (kevent(slot->os_fd, &akev, 1, NULL, 0, NULL) == 0) { write_ok = 1; break; }
            if (errno == EINTR) continue;
            add_err = errno;
            break;
        }
    }
    if (add_err != 0) {
        if (read_ok) sdr_kq_delete_filter_ignore_enoent(slot->os_fd, fd, EVFILT_READ);
        if (write_ok) sdr_kq_delete_filter_ignore_enoent(slot->os_fd, fd, EVFILT_WRITE);
        if (is_modify) {
            int oneshot_pending = (old_mode == SDR_POLL_MODE_ONESHOT)
                                  && ((old_armed_read && !was_deleted_read)
                                      || (old_armed_write && !was_deleted_write));
            if (add_err == EBADF) {
                sdr_posix_retire_entry_locked(e);
            } else if (oneshot_pending) {
                e->armed_read = 0;
                e->armed_write = 0;
            } else if (was_deleted_read || was_deleted_write) {
                uintptr_t restore_gen = sdr_kq_alloc_gen(e);
                if (sdr_kq_restore_filters_locked(slot->os_fd, fd, was_deleted_read, was_deleted_write, old_mode, restore_gen)) {
                    e->reg_gen = restore_gen;
                    e->armed_read = was_deleted_read;
                    e->armed_write = was_deleted_write;
                } else {
                    sdr_posix_retire_entry_locked(e);
                }
            } else if (old_mode == SDR_POLL_MODE_ONESHOT) {
                e->armed_read = 0;
                e->armed_write = 0;
            } else if (old_armed_read || old_armed_write) {
                sdr_posix_retire_entry_locked(e);
            }
        }
        return sdr_io_err_from_errno(add_err);
    }
#endif

    e->active = 1;
    e->reg_gen = attempt_gen;
    e->token = token;
    e->interest = interest;
    e->mode = mode;
    e->src_kind = src_kind;
    e->net_tok = sdr_posix_is_managed_kind(src_kind) ? raw_handle : -1;
    e->armed_read = want_read;
    e->armed_write = want_write;
    return SDR_IO_OK;
}

int32_t sdr_poll_register(int64_t handle, int32_t src_kind, int64_t raw_handle, int64_t token, int32_t interest, int32_t mode)
{
    if ((interest & (SDR_POLL_INT_READ | SDR_POLL_INT_WRITE)) == 0) return SDR_IO_INVALID_ARG;
    if (mode < SDR_POLL_MODE_EDGE || mode > SDR_POLL_MODE_LEVEL) return SDR_IO_INVALID_ARG;

    int fd = -1;
    int pinned = 0;
    int32_t src_rc = sdr_posix_acquire_source(src_kind, raw_handle, &fd, &pinned);
    if (src_rc != SDR_IO_OK) return src_rc;

    sdr_poll_slot_t *slot = sdr_slot_acquire(handle);
    if (slot == NULL) {
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        return SDR_IO_CLOSED;
    }

    pthread_mutex_lock(&slot->state_mu);
    if (__atomic_load_n(&slot->closed, __ATOMIC_ACQUIRE)) {
        pthread_mutex_unlock(&slot->state_mu);
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        sdr_slot_release(slot);
        return SDR_IO_CLOSED;
    }
    if (sdr_ensure_fd_entry_cap(slot, fd) != 0) {
        pthread_mutex_unlock(&slot->state_mu);
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        sdr_slot_release(slot);
        return SDR_IO_ERR_GENERIC;
    }
    int32_t prep_rc = sdr_posix_prepare_register_slot_locked(slot, fd, src_kind, raw_handle);
    if (prep_rc != SDR_IO_OK) {
        pthread_mutex_unlock(&slot->state_mu);
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        sdr_slot_release(slot);
        return prep_rc;
    }

    int32_t rc = sdr_kq_apply_interest_locked(slot, fd, src_kind, raw_handle, token, interest, mode, 0);
    pthread_mutex_unlock(&slot->state_mu);
    sdr_posix_release_source(src_kind, raw_handle, pinned);
    sdr_slot_release(slot);
    return rc;
}

int32_t sdr_poll_modify(int64_t handle, int32_t src_kind, int64_t raw_handle, int64_t token, int32_t interest, int32_t mode)
{
    if ((interest & (SDR_POLL_INT_READ | SDR_POLL_INT_WRITE)) == 0) return SDR_IO_INVALID_ARG;
    if (mode < SDR_POLL_MODE_EDGE || mode > SDR_POLL_MODE_LEVEL) return SDR_IO_INVALID_ARG;

    int fd = -1;
    int pinned = 0;
    int32_t src_rc = sdr_posix_acquire_source(src_kind, raw_handle, &fd, &pinned);
    if (src_rc == SDR_IO_INVALID_ARG) return SDR_IO_INVALID_ARG;

    sdr_poll_slot_t *slot = sdr_slot_acquire(handle);
    if (slot == NULL) {
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        return SDR_IO_CLOSED;
    }

    pthread_mutex_lock(&slot->state_mu);
    if (__atomic_load_n(&slot->closed, __ATOMIC_ACQUIRE)) {
        pthread_mutex_unlock(&slot->state_mu);
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        sdr_slot_release(slot);
        return SDR_IO_CLOSED;
    }
    if (src_rc == SDR_IO_CLOSED) {
        int found = sdr_posix_retire_dead_managed_entry_locked(slot, src_kind, raw_handle);
        pthread_mutex_unlock(&slot->state_mu);
        sdr_slot_release(slot);
        return found ? SDR_IO_CLOSED : SDR_IO_INVALID_ARG;
    }
    if (fd >= slot->entries_cap
        || !slot->entries[fd].active
        || slot->entries[fd].src_kind != src_kind
        || (sdr_posix_is_managed_kind(src_kind) && slot->entries[fd].net_tok != raw_handle)) {
        pthread_mutex_unlock(&slot->state_mu);
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        sdr_slot_release(slot);
        return SDR_IO_INVALID_ARG;
    }

    int32_t rc = sdr_kq_apply_interest_locked(slot, fd, src_kind, raw_handle, token, interest, mode, 1);
    pthread_mutex_unlock(&slot->state_mu);
    sdr_posix_release_source(src_kind, raw_handle, pinned);
    sdr_slot_release(slot);
    return rc;
}

int32_t sdr_poll_remove(int64_t handle, int32_t src_kind, int64_t raw_handle)
{
    int fd = -1;
    int pinned = 0;
    int32_t src_rc = sdr_posix_acquire_source(src_kind, raw_handle, &fd, &pinned);
    if (src_rc == SDR_IO_INVALID_ARG) return SDR_IO_INVALID_ARG;

    sdr_poll_slot_t *slot = sdr_slot_acquire(handle);
    if (slot == NULL) {
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        return SDR_IO_CLOSED;
    }

    pthread_mutex_lock(&slot->state_mu);
    if (__atomic_load_n(&slot->closed, __ATOMIC_ACQUIRE)) {
        pthread_mutex_unlock(&slot->state_mu);
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        sdr_slot_release(slot);
        return SDR_IO_CLOSED;
    }
    if (src_rc == SDR_IO_CLOSED) {
        int found = sdr_posix_retire_dead_managed_entry_locked(slot, src_kind, raw_handle);
        pthread_mutex_unlock(&slot->state_mu);
        sdr_slot_release(slot);
        return found ? SDR_IO_OK : SDR_IO_INVALID_ARG;
    }
    if (fd >= slot->entries_cap
        || !slot->entries[fd].active
        || slot->entries[fd].src_kind != src_kind
        || (sdr_posix_is_managed_kind(src_kind) && slot->entries[fd].net_tok != raw_handle)) {
        pthread_mutex_unlock(&slot->state_mu);
        sdr_posix_release_source(src_kind, raw_handle, pinned);
        sdr_slot_release(slot);
        return SDR_IO_INVALID_ARG;
    }
    sdr_fd_entry_t *e = &slot->entries[fd];
    if (e->armed_read) {
        sdr_kq_delete_filter_ignore_enoent(slot->os_fd, fd, EVFILT_READ);
    }
    if (e->armed_write) {
        sdr_kq_delete_filter_ignore_enoent(slot->os_fd, fd, EVFILT_WRITE);
    }
    sdr_posix_retire_entry_locked(e);
    pthread_mutex_unlock(&slot->state_mu);
    sdr_posix_release_source(src_kind, raw_handle, pinned);
    sdr_slot_release(slot);
    return SDR_IO_OK;
}

int32_t sdr_poll_wait(int64_t handle, void *out_events, int32_t max_events, int64_t timeout_ms)
{
    if (out_events == NULL || max_events <= 0) return SDR_IO_INVALID_ARG;
    sdr_poll_slot_t *slot = sdr_slot_acquire(handle);
    if (slot == NULL) return SDR_IO_CLOSED;

    sdr_poll_event_t *out = (sdr_poll_event_t *)out_events;
    int has_deadline = (timeout_ms > 0);
    int64_t deadline = has_deadline ? (sdr_mono_now_ms() + timeout_ms) : 0;

    struct kevent stack_ev[256];
    int stack_fired[256];
    struct kevent *evbuf = stack_ev;
    int *fired_fds = stack_fired;
    if (max_events > 256) {
        evbuf = (struct kevent *)malloc((size_t)max_events * sizeof(struct kevent));
        fired_fds = (int *)malloc((size_t)max_events * sizeof(int));
        if (evbuf == NULL || fired_fds == NULL) {
            if (evbuf != stack_ev) free(evbuf);
            if (fired_fds != stack_fired) free(fired_fds);
            sdr_slot_release(slot);
            return SDR_IO_ERR_GENERIC;
        }
    }

    int32_t out_count = 0;
    int32_t err_rc = 0;

    for (;;) {
        if (__atomic_load_n(&slot->closed, __ATOMIC_ACQUIRE)) {
            err_rc = SDR_IO_CLOSED;
            break;
        }

        struct timespec ts;
        struct timespec *ts_ptr = NULL;
        if (timeout_ms == 0) {
            ts.tv_sec = 0;
            ts.tv_nsec = 0;
            ts_ptr = &ts;
        } else if (timeout_ms > 0) {
            int64_t rem = deadline - sdr_mono_now_ms();
            if (rem <= 0) {
                ts.tv_sec = 0;
                ts.tv_nsec = 0;
            } else {
                ts.tv_sec = (time_t)(rem / 1000LL);
                ts.tv_nsec = (long)((rem % 1000LL) * 1000000LL);
            }
            ts_ptr = &ts;
        }

        int n = kevent(slot->os_fd, NULL, 0, evbuf, max_events, ts_ptr);
        if (n < 0) {
            if (errno == EINTR) {
                if (__atomic_load_n(&slot->closed, __ATOMIC_ACQUIRE)) {
                    err_rc = SDR_IO_CLOSED;
                    break;
                }
                if (has_deadline && sdr_mono_now_ms() >= deadline) break;
                continue;
            }
            err_rc = sdr_io_err_from_errno(errno);
            break;
        }
        if (n == 0) {
            if (__atomic_load_n(&slot->closed, __ATOMIC_ACQUIRE)) {
                err_rc = SDR_IO_CLOSED;
            }
            break;
        }

        int woken_seen = 0;
        int closed_seen = 0;
        int stale_seen = 0;
        pthread_mutex_lock(&slot->state_mu);
        for (int i = 0; i < n; i++) {
            struct kevent *k = &evbuf[i];
            if (k->filter == EVFILT_USER) {
                if (k->ident == SDR_KQ_CLOSE_IDENT) {
                    closed_seen = 1;
                } else {
                    pthread_mutex_lock(&slot->wake_mu);
                    slot->woken = 0;
                    pthread_mutex_unlock(&slot->wake_mu);
                    woken_seen = 1;
                }
                continue;
            }
            int fd = (int)k->ident;
            uintptr_t ev_gen = (uintptr_t)k->udata;
            if (fd < 0 || fd >= slot->entries_cap
                || !slot->entries[fd].active
                || slot->entries[fd].reg_gen != ev_gen) {
                /* Stale event from a prior registration/modification generation: drop it */
                stale_seen = 1;
                continue;
            }
            sdr_fd_entry_t *e = &slot->entries[fd];
            uint32_t flags = 0u;
            if (k->filter == EVFILT_READ) {
                flags |= SDR_POLL_EVT_READABLE;
                if ((k->flags & EV_EOF) != 0u) {
                    flags |= SDR_POLL_EVT_READ_CLOSED;
                    if (k->fflags != 0u) flags |= SDR_POLL_EVT_ERROR;
                }
                if ((k->flags & EV_ERROR) != 0u) flags |= SDR_POLL_EVT_ERROR;
                if (e->mode == SDR_POLL_MODE_ONESHOT) e->armed_read = 0;
            } else if (k->filter == EVFILT_WRITE) {
                flags |= SDR_POLL_EVT_WRITABLE;
                if ((k->flags & EV_EOF) != 0u) {
                    flags |= SDR_POLL_EVT_WRITE_CLOSED;
                    if (k->fflags != 0u) flags |= SDR_POLL_EVT_ERROR;
                }
                if ((k->flags & EV_ERROR) != 0u) flags |= SDR_POLL_EVT_ERROR;
                if (e->mode == SDR_POLL_MODE_ONESHOT) e->armed_write = 0;
            } else {
                continue;
            }

            /* Coalesce EVFILT_READ and EVFILT_WRITE for the same fd within this batch */
            if (e->batch_pos >= 0 && e->batch_pos < out_count) {
                out[e->batch_pos].flags |= flags;
            } else if (out_count < max_events) {
                e->batch_pos = out_count;
                fired_fds[out_count] = fd;
                out[out_count].token = e->token;
                out[out_count].flags = flags;
                out[out_count].reserved = 0u;
                out_count++;
            }
        }

        /* Reset batch_pos, disarm companion filter on Oneshot fds, and atomically invalidate
         * the consumed Oneshot generation before releasing state_mu so a concurrent waiter
         * holding the companion filter from the same generation cannot double-deliver it. */
        for (int i = 0; i < out_count; i++) {
            int fd = fired_fds[i];
            if (fd >= 0 && fd < slot->entries_cap) {
                sdr_fd_entry_t *e = &slot->entries[fd];
                e->batch_pos = -1;
                if (e->active && e->mode == SDR_POLL_MODE_ONESHOT) {
                    if (e->armed_read) {
                        sdr_kq_delete_filter_ignore_enoent(slot->os_fd, fd, EVFILT_READ);
                        e->armed_read = 0;
                    }
                    if (e->armed_write) {
                        sdr_kq_delete_filter_ignore_enoent(slot->os_fd, fd, EVFILT_WRITE);
                        e->armed_write = 0;
                    }
                    /* Advance reg_gen monotonically while keeping active=1 for subsequent pollerModify re-arm */
                    e->reg_gen = sdr_kq_alloc_gen(e);
                }
            }
        }
        pthread_mutex_unlock(&slot->state_mu);

        /* Close always takes priority over any same-batch I/O or Waker events */
        if (closed_seen || __atomic_load_n(&slot->closed, __ATOMIC_ACQUIRE)) {
            err_rc = SDR_IO_CLOSED;
            break;
        }
        if (out_count > 0) break;
        if (woken_seen) break;
        if (timeout_ms == 0 && !stale_seen) break;
        if (has_deadline && sdr_mono_now_ms() >= deadline) break;
    }

    if (evbuf != stack_ev) free(evbuf);
    if (fired_fds != stack_fired) free(fired_fds);
    sdr_slot_release(slot);
    return (err_rc < 0) ? err_rc : out_count;
}

#endif /* SDR_POLL_USE_EPOLL / SDR_POLL_USE_KQUEUE */

#endif /* !defined(_WIN32) */

/* ---- On-demand Fiber Runtime Netpoller Binding (shared POSIX + Win32) ---- */

extern int32_t sdr_fiber_netpoll_bind_ops(
    int64_t (*create_fn)(void),
    void (*close_fn)(int64_t),
    int32_t (*wake_fn)(int64_t),
    int32_t (*reg_fn)(int64_t, int32_t, int64_t, int64_t, int32_t, int32_t),
    int32_t (*mod_fn)(int64_t, int32_t, int64_t, int64_t, int32_t, int32_t),
    int32_t (*rem_fn)(int64_t, int32_t, int64_t),
    int32_t (*wait_fn)(int64_t, void *, int32_t, int64_t));

static int32_t _sdr_poll_fiber_bound = 0;

void sdr_poll_fiber_ensure(void)
{
    if (__atomic_load_n(&_sdr_poll_fiber_bound, __ATOMIC_ACQUIRE) != 0) return;
    int32_t ok = sdr_fiber_netpoll_bind_ops(
        sdr_poll_create,
        sdr_poll_close,
        sdr_poll_wake,
        sdr_poll_register,
        sdr_poll_modify,
        sdr_poll_remove,
        sdr_poll_wait);
    if (ok != 0) {
        __atomic_store_n(&_sdr_poll_fiber_bound, 1, __ATOMIC_RELEASE);
    }
}

/* Windows-only deterministic one-shot Edge rearm failure trigger for regression tests.
 * Returns 1 on Windows (supported), 0 on POSIX (no-op). */
int32_t sdr_poll_win_test_arm_rearm_fail(int64_t raw_handle, int32_t count)
{
#if defined(_WIN32)
    InterlockedExchange64(&_sdr_win_test_fail_rearm_handle, (LONG64)(count > 0 ? raw_handle : 0));
    InterlockedExchange(&_sdr_win_test_fail_rearm_count, (LONG)(count > 0 ? count : 0));
    return 1;
#else
    (void)raw_handle;
    (void)count;
    return 0;
#endif
}

/* Windows-only counter of full-batch deferred rearm errors for deterministic regression assertions. */
int32_t sdr_poll_win_test_full_batch_defer_count(void)
{
#if defined(_WIN32)
    return (int32_t)InterlockedCompareExchange(&_sdr_win_test_full_batch_defers, 0, 0);
#else
    return 0;
#endif
}

/* Windows-only deterministic test hooks for deferred_cq OOM (R4-4) and wait-entry race (R4-1/R4-3). */
void sdr_poll_win_test_set_deferred_alloc_fail(int32_t count)
{
#if defined(_WIN32)
    InterlockedExchange(&_sdr_win_test_deferred_alloc_fail, (LONG)(count > 0 ? count : 0));
#else
    (void)count;
#endif
}

void sdr_poll_win_test_set_wait_entry_delay_ms(int32_t ms)
{
#if defined(_WIN32)
    InterlockedExchange(&_sdr_win_test_wait_entry_delay_ms, (LONG)(ms > 0 ? ms : 0));
#else
    (void)ms;
#endif
}

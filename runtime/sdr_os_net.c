/* Sidra Thin On-Demand TCP Socket Syscalls (`runtime/sdr_os_net.c`)
 *
 * Independent static-archive member pulled in only when a program uses `sys.net`.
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

/* Authoritative close & shutdown notification hook registered lazily by the Fiber
 * netpoller bridge (`stdlib/sys/net.sdr`).
 *   - `action < 0` (-1): invoked inside `sdr_net_tcp_close` AFTER `slot->closing` is
 *     published (blocking all future acquires/registrations) and BEFORE the owner
 *     reference drops (keeping the native fd/SOCKET pinned during netpoller removal).
 *   - `action == 0` (ShutdownRead), `1` (ShutdownWrite), `2` (ShutdownBoth): invoked
 *     after `shutdown(s, how)` succeeds so parked fiber waiters wake immediately even
 *     on platforms (e.g. Windows AFD `SD_RECEIVE`) where local shutdown does not raise
 *     an OS readiness event. */
typedef void (*sdr_net_fiber_close_fn)(int32_t src_kind, int64_t tok, int32_t action);
static sdr_net_fiber_close_fn _sdr_net_fiber_close_hook = 0;

void sdr_net_set_fiber_close_hook(sdr_net_fiber_close_fn fn)
{
    __atomic_store_n(&_sdr_net_fiber_close_hook, fn, __ATOMIC_RELEASE);
}

typedef void (*sdr_dns_wake_fn)(void *ctx);

#if defined(_WIN32)

#include "include/sdr_os_io.h"
#include "include/sdr_win32_internal.h"
#include <stdio.h>

#if defined(_MSC_VER) || defined(__clang__)
#pragma comment(lib, "ws2_32.lib")
#endif

/* ---- Winsock2 TCP socket helpers (`sys.net`) with 62-bit chunked generational handle table ----
 *
 * Every managed `sys.net` socket (`TcpListener` / `TcpStream`) is represented by a positive
 * 62-bit generational token `(gen << 20) | idx` (up to 1,048,576 simultaneous sockets across
 * 4096 chunks of 256 slots, ~4.4 trillion retirements per slot, O(1) free-list alloc/release).
 */

#define SDR_WIN_SOCK_FREE_NONE UINT32_MAX

typedef struct {
    uint32_t idx;
    uint32_t next_free;
    uint64_t gen;
    uint32_t refs;
    int in_use;
    int closing;
    int peer_eof;
    int shut_rd;
    SOCKET sock;
    WSAEVENT close_ev;
    WSAEVENT accept_ev;     /* listener accept_ev OR lazily-created stream io_ev */
    WSAEVENT read_wake_ev;  /* lazily-created stream read/EOF wakeup relay */
    WSAEVENT write_wake_ev; /* lazily-created stream write wakeup relay */
    int is_listener;
    int is_udp;
    int family;
    int nonblocking;
    int32_t read_timeout_ms;
    int32_t write_timeout_ms;
    int64_t read_wb_seq;
    int64_t write_wb_seq;
    uint32_t write_waiters;
    uint64_t write_ready_seq;
    int64_t owner_poller_handle;
} sdr_win_sock_slot_t;

static INIT_ONCE _wsa_once = INIT_ONCE_STATIC_INIT;
static SRWLOCK g_win_tab_mu = SRWLOCK_INIT;
static sdr_win_sock_slot_t **g_win_chunks = NULL;
static uint32_t g_win_chunks_cap = 0;
static uint32_t g_win_num_chunks = 0;
static uint32_t g_win_free_head = SDR_WIN_SOCK_FREE_NONE;
static volatile PVOID _edge_nudge_hook = NULL;

static BOOL CALLBACK sdr_wsa_init_cb(PINIT_ONCE once, PVOID param, PVOID *ctx)
{
    (void)once;
    (void)param;
    (void)ctx;
    WSADATA wsa;
    return (WSAStartup(MAKEWORD(2, 2), &wsa) == 0) ? TRUE : FALSE;
}

static int sdr_ensure_wsa(void)
{
    return InitOnceExecuteOnce(&_wsa_once, sdr_wsa_init_cb, NULL, NULL) ? 1 : 0;
}

static inline sdr_win_sock_slot_t *sdr_win_slot_by_idx_locked(uint32_t idx)
{
    uint32_t ci = idx >> SDR_NET_TOK_CHUNK_BITS;
    if (ci >= g_win_num_chunks) return NULL;
    sdr_win_sock_slot_t *chunk = g_win_chunks[ci];
    if (chunk == NULL) return NULL;
    return &chunk[idx & (SDR_NET_TOK_CHUNK_SIZE - 1u)];
}

static inline sdr_win_sock_slot_t *sdr_win_lookup_locked(int64_t tok, int require_open)
{
    if (!sdr_net_tok_is_canonical(tok)) return NULL;
    uint32_t idx = sdr_net_tok_idx(tok);
    uint64_t gen = sdr_net_tok_gen(tok);
    sdr_win_sock_slot_t *slot = sdr_win_slot_by_idx_locked(idx);
    if (slot == NULL || !slot->in_use || slot->gen != gen) return NULL;
    if (require_open && slot->closing) return NULL;
    return slot;
}

static int64_t sdr_sock_alloc_fd_full(SOCKET s, WSAEVENT close_ev, WSAEVENT accept_ev, int is_listener, int nonblocking)
{
    int64_t tok = -1;
    AcquireSRWLockExclusive(&g_win_tab_mu);
    sdr_win_sock_slot_t *chosen = NULL;
    if (g_win_free_head != SDR_WIN_SOCK_FREE_NONE) {
        chosen = sdr_win_slot_by_idx_locked(g_win_free_head);
        if (chosen != NULL) {
            g_win_free_head = chosen->next_free;
            chosen->next_free = SDR_WIN_SOCK_FREE_NONE;
            if (chosen->gen == 0ULL) chosen->gen = 1ULL;
        }
    }
    if (chosen == NULL && g_win_num_chunks < SDR_NET_TOK_MAX_CHUNKS) {
        if (g_win_num_chunks >= g_win_chunks_cap) {
            uint32_t new_cap = g_win_chunks_cap ? g_win_chunks_cap * 2u : 16u;
            if (new_cap > SDR_NET_TOK_MAX_CHUNKS) new_cap = SDR_NET_TOK_MAX_CHUNKS;
            sdr_win_sock_slot_t **new_arr = (sdr_win_sock_slot_t **)realloc(
                g_win_chunks,
                (size_t)new_cap * sizeof(sdr_win_sock_slot_t *)
            );
            if (new_arr != NULL) {
                g_win_chunks = new_arr;
                g_win_chunks_cap = new_cap;
            }
        }
        sdr_win_sock_slot_t *chunk = (g_win_num_chunks < g_win_chunks_cap)
            ? (sdr_win_sock_slot_t *)calloc(SDR_NET_TOK_CHUNK_SIZE, sizeof(sdr_win_sock_slot_t))
            : NULL;
        if (chunk != NULL) {
            uint32_t ci = g_win_num_chunks;
            uint32_t base = ci << SDR_NET_TOK_CHUNK_BITS;
            for (uint32_t j = 0; j < SDR_NET_TOK_CHUNK_SIZE; j++) {
                chunk[j].idx = base | j;
                chunk[j].gen = 1ULL;
                chunk[j].sock = INVALID_SOCKET;
                chunk[j].close_ev = WSA_INVALID_EVENT;
                chunk[j].accept_ev = WSA_INVALID_EVENT;
                chunk[j].read_wake_ev = WSA_INVALID_EVENT;
                chunk[j].write_wake_ev = WSA_INVALID_EVENT;
                chunk[j].next_free = (j + 1u < SDR_NET_TOK_CHUNK_SIZE)
                    ? (base | (j + 1u))
                    : g_win_free_head;
            }
            g_win_chunks[ci] = chunk;
            g_win_num_chunks = ci + 1u;
            chosen = &chunk[0];
            g_win_free_head = (SDR_NET_TOK_CHUNK_SIZE > 1u) ? (base | 1u) : g_win_free_head;
            chosen->next_free = SDR_WIN_SOCK_FREE_NONE;
        }
    }
    if (chosen != NULL) {
        chosen->in_use = 1;
        chosen->closing = 0;
        chosen->peer_eof = 0;
        chosen->shut_rd = 0;
        chosen->refs = 1u;
        chosen->sock = s;
        chosen->close_ev = close_ev;
        chosen->accept_ev = accept_ev;
        chosen->read_wake_ev = WSA_INVALID_EVENT;
        chosen->write_wake_ev = WSA_INVALID_EVENT;
        chosen->is_listener = is_listener;
        chosen->is_udp = 0;
        chosen->family = AF_INET;
        chosen->nonblocking = nonblocking ? 1 : 0;
        chosen->read_timeout_ms = 0;
        chosen->write_timeout_ms = 0;
        chosen->read_wb_seq = 0;
        chosen->write_wb_seq = 0;
        chosen->write_waiters = 0u;
        chosen->write_ready_seq = 0ULL;
        chosen->owner_poller_handle = 0;
        tok = sdr_net_tok_make(chosen->idx, chosen->gen);
    }
    ReleaseSRWLockExclusive(&g_win_tab_mu);
    return tok;
}

static int64_t sdr_sock_alloc_fd_ex(SOCKET s, WSAEVENT close_ev, WSAEVENT accept_ev)
{
    return sdr_sock_alloc_fd_full(s, close_ev, accept_ev, 1, 0);
}

static int64_t sdr_sock_alloc_fd(SOCKET s)
{
    return sdr_sock_alloc_fd_full(s, WSA_INVALID_EVENT, WSA_INVALID_EVENT, 0, 0);
}

static SOCKET sdr_sock_acquire_ex(int64_t tok, WSAEVENT *out_close_ev, WSAEVENT *out_accept_ev, int *out_user_nb)
{
    if (out_close_ev != NULL) *out_close_ev = WSA_INVALID_EVENT;
    if (out_accept_ev != NULL) *out_accept_ev = WSA_INVALID_EVENT;
    if (out_user_nb != NULL) *out_user_nb = 0;
    SOCKET s = INVALID_SOCKET;
    AcquireSRWLockExclusive(&g_win_tab_mu);
    sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(tok, 1);
    if (slot != NULL) {
        slot->refs++;
        s = slot->sock;
        if (out_close_ev != NULL) *out_close_ev = slot->close_ev;
        if (out_accept_ev != NULL) *out_accept_ev = slot->accept_ev;
        if (out_user_nb != NULL) *out_user_nb = slot->nonblocking;
    }
    ReleaseSRWLockExclusive(&g_win_tab_mu);
    return s;
}

static SOCKET sdr_sock_acquire(int64_t tok)
{
    return sdr_sock_acquire_ex(tok, NULL, NULL, NULL);
}

static int32_t sdr_sock_release(int64_t tok)
{
    SOCKET to_close = INVALID_SOCKET;
    WSAEVENT ev_close = WSA_INVALID_EVENT;
    WSAEVENT ev_accept = WSA_INVALID_EVENT;
    WSAEVENT ev_read_wake = WSA_INVALID_EVENT;
    WSAEVENT ev_write_wake = WSA_INVALID_EVENT;
    AcquireSRWLockExclusive(&g_win_tab_mu);
    sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(tok, 0);
    if (slot != NULL && slot->refs > 0u) {
        slot->refs--;
        if (slot->refs == 0u && slot->closing) {
            to_close = slot->sock;
            ev_close = slot->close_ev;
            ev_accept = slot->accept_ev;
            ev_read_wake = slot->read_wake_ev;
            ev_write_wake = slot->write_wake_ev;
            slot->sock = INVALID_SOCKET;
            slot->close_ev = WSA_INVALID_EVENT;
            slot->accept_ev = WSA_INVALID_EVENT;
            slot->read_wake_ev = WSA_INVALID_EVENT;
            slot->write_wake_ev = WSA_INVALID_EVENT;
            slot->peer_eof = 0;
            slot->write_waiters = 0u;
            slot->write_ready_seq = 0ULL;
            slot->owner_poller_handle = 0;
            slot->is_udp = 0;
            slot->family = AF_INET;
            slot->in_use = 0;
            slot->closing = 0;
            slot->gen = sdr_net_tok_next_gen(slot->gen);
            slot->next_free = g_win_free_head;
            g_win_free_head = slot->idx;
        }
    }
    ReleaseSRWLockExclusive(&g_win_tab_mu);
    if (to_close != INVALID_SOCKET) {
        (void)WSAEventSelect(to_close, NULL, 0);
    }
    if (ev_accept != WSA_INVALID_EVENT && ev_accept != NULL) {
        (void)WSACloseEvent(ev_accept);
    }
    if (ev_read_wake != WSA_INVALID_EVENT && ev_read_wake != NULL) {
        (void)WSACloseEvent(ev_read_wake);
    }
    if (ev_write_wake != WSA_INVALID_EVENT && ev_write_wake != NULL) {
        (void)WSACloseEvent(ev_write_wake);
    }
    if (ev_close != WSA_INVALID_EVENT && ev_close != NULL) {
        (void)WSACloseEvent(ev_close);
    }
    if (to_close != INVALID_SOCKET) {
        return (closesocket(to_close) == 0) ? 0 : -1;
    }
    return 0;
}

/* ---- Internal bridge exported for `sdr_os_poll.c` on Windows ---- */

SOCKET sdr_net_win_acquire_socket(int64_t tok)
{
    return sdr_sock_acquire(tok);
}

void sdr_net_win_release_socket(int64_t tok)
{
    (void)sdr_sock_release(tok);
}

int sdr_net_win_is_open(int64_t tok)
{
    int open = 0;
    AcquireSRWLockExclusive(&g_win_tab_mu);
    if (sdr_win_lookup_locked(tok, 1) != NULL) open = 1;
    ReleaseSRWLockExclusive(&g_win_tab_mu);
    return open;
}

int sdr_net_win_read_edge_seqs(int64_t tok, int64_t *out_read_seq, int64_t *out_write_seq)
{
    int ok = 0;
    AcquireSRWLockExclusive(&g_win_tab_mu);
    sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(tok, 1);
    if (slot != NULL) {
        if (out_read_seq != NULL) *out_read_seq = slot->read_wb_seq;
        if (out_write_seq != NULL) *out_write_seq = slot->write_wb_seq;
        ok = 1;
    }
    ReleaseSRWLockExclusive(&g_win_tab_mu);
    return ok;
}

int32_t sdr_net_win_bind_poller(int64_t tok, int64_t poller_handle)
{
    if (poller_handle <= 0) return SDR_IO_INVALID_ARG;
    int32_t rc = SDR_IO_CLOSED;
    AcquireSRWLockExclusive(&g_win_tab_mu);
    sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(tok, 1);
    if (slot != NULL) {
        if (slot->owner_poller_handle == 0 || slot->owner_poller_handle == poller_handle) {
            slot->owner_poller_handle = poller_handle;
            rc = SDR_IO_OK;
        } else {
            /* Windows AFD IOCTL_AFD_POLL supports single-Poller ownership per socket. */
            rc = SDR_IO_INVALID_ARG;
        }
    }
    ReleaseSRWLockExclusive(&g_win_tab_mu);
    return rc;
}

void sdr_net_win_unbind_poller(int64_t tok, int64_t poller_handle)
{
    if (poller_handle <= 0) return;
    AcquireSRWLockExclusive(&g_win_tab_mu);
    sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(tok, 0);
    if (slot != NULL && slot->owner_poller_handle == poller_handle) {
        slot->owner_poller_handle = 0;
    }
    ReleaseSRWLockExclusive(&g_win_tab_mu);
}

void sdr_net_win_set_edge_nudge_hook(sdr_win_edge_nudge_fn fn)
{
    InterlockedExchangePointer(&_edge_nudge_hook, (PVOID)fn);
}

static void sdr_sock_note_wouldblock(int64_t tok, int is_write)
{
    int64_t target_poller = 0;
    AcquireSRWLockExclusive(&g_win_tab_mu);
    sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(tok, 1);
    if (slot != NULL) {
        if (is_write) slot->write_wb_seq++;
        else slot->read_wb_seq++;
        target_poller = slot->owner_poller_handle;
    }
    ReleaseSRWLockExclusive(&g_win_tab_mu);

    if (target_poller > 0) {
        sdr_win_edge_nudge_fn fn = (sdr_win_edge_nudge_fn)InterlockedCompareExchangePointer(&_edge_nudge_hook, NULL, NULL);
        if (fn != NULL) fn(target_poller);
    }
}

static void sdr_win_note_peer_eof(int64_t tok)
{
    AcquireSRWLockExclusive(&g_win_tab_mu);
    sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(tok, 1);
    if (slot != NULL) {
        slot->peer_eof = 1;
        if (slot->read_wake_ev != WSA_INVALID_EVENT && slot->read_wake_ev != NULL) {
            (void)WSASetEvent(slot->read_wake_ev);
        }
    }
    ReleaseSRWLockExclusive(&g_win_tab_mu);
}

static int sdr_win_sock_begin_write_attempt(int64_t tok, uint64_t *out_wseq)
{
    int open = 0;
    uint64_t wseq = 0ULL;
    AcquireSRWLockExclusive(&g_win_tab_mu);
    sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(tok, 1);
    if (slot != NULL) {
        open = 1;
        wseq = slot->write_ready_seq;
    }
    ReleaseSRWLockExclusive(&g_win_tab_mu);
    if (out_wseq != NULL) *out_wseq = wseq;
    return open;
}

static void sdr_win_note_write_progress(int64_t tok)
{
    AcquireSRWLockExclusive(&g_win_tab_mu);
    sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(tok, 1);
    if (slot != NULL) {
        slot->write_ready_seq++;
        if (slot->write_waiters > 0u
            && slot->write_wake_ev != WSA_INVALID_EVENT
            && slot->write_wake_ev != NULL) {
            (void)WSASetEvent(slot->write_wake_ev);
        }
    }
    ReleaseSRWLockExclusive(&g_win_tab_mu);
}

static int sdr_win_sock_is_closing(int64_t tok)
{
    int closing = 1;
    AcquireSRWLockExclusive(&g_win_tab_mu);
    if (sdr_win_lookup_locked(tok, 1) != NULL) closing = 0;
    ReleaseSRWLockExclusive(&g_win_tab_mu);
    return closing;
}

static int32_t sdr_win_sock_get_timeout_ms(int64_t tok, int is_write)
{
    int32_t ms = 0;
    AcquireSRWLockExclusive(&g_win_tab_mu);
    sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(tok, 1);
    if (slot != NULL) ms = is_write ? slot->write_timeout_ms : slot->read_timeout_ms;
    ReleaseSRWLockExclusive(&g_win_tab_mu);
    return ms;
}

static int sdr_win_ensure_stream_events(
    int64_t tok,
    SOCKET s,
    WSAEVENT *out_close,
    WSAEVENT *out_io,
    WSAEVENT *out_read_w,
    WSAEVENT *out_write_w,
    int *out_just_attached
)
{
    *out_close = WSA_INVALID_EVENT;
    *out_io = WSA_INVALID_EVENT;
    *out_read_w = WSA_INVALID_EVENT;
    *out_write_w = WSA_INVALID_EVENT;
    *out_just_attached = 0;

    AcquireSRWLockExclusive(&g_win_tab_mu);
    sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(tok, 1);
    if (slot == NULL) {
        ReleaseSRWLockExclusive(&g_win_tab_mu);
        return 0;
    }
    if (slot->close_ev != WSA_INVALID_EVENT && slot->accept_ev != WSA_INVALID_EVENT
        && slot->read_wake_ev != WSA_INVALID_EVENT && slot->write_wake_ev != WSA_INVALID_EVENT) {
        *out_close = slot->close_ev;
        *out_io = slot->accept_ev;
        *out_read_w = slot->read_wake_ev;
        *out_write_w = slot->write_wake_ev;
        ReleaseSRWLockExclusive(&g_win_tab_mu);
        return 1;
    }
    ReleaseSRWLockExclusive(&g_win_tab_mu);

    /* Lazily create wait events only when a blocking stream read/write actually hits WSAEWOULDBLOCK,
     * keeping non-blocking / sys.poll Fiber streams at zero extra kernel event handles. */
    WSAEVENT c_ev = WSACreateEvent();
    WSAEVENT i_ev = (c_ev != WSA_INVALID_EVENT) ? WSACreateEvent() : WSA_INVALID_EVENT;
    WSAEVENT r_ev = (i_ev != WSA_INVALID_EVENT) ? WSACreateEvent() : WSA_INVALID_EVENT;
    WSAEVENT w_ev = (r_ev != WSA_INVALID_EVENT) ? WSACreateEvent() : WSA_INVALID_EVENT;
    if (w_ev == WSA_INVALID_EVENT) {
        if (r_ev != WSA_INVALID_EVENT) (void)WSACloseEvent(r_ev);
        if (i_ev != WSA_INVALID_EVENT) (void)WSACloseEvent(i_ev);
        if (c_ev != WSA_INVALID_EVENT) (void)WSACloseEvent(c_ev);
        return 0;
    }

    int ok = 0;
    int used_new = 0;
    AcquireSRWLockExclusive(&g_win_tab_mu);
    slot = sdr_win_lookup_locked(tok, 1);
    if (slot != NULL) {
        if (slot->close_ev != WSA_INVALID_EVENT && slot->accept_ev != WSA_INVALID_EVENT
            && slot->read_wake_ev != WSA_INVALID_EVENT && slot->write_wake_ev != WSA_INVALID_EVENT) {
            *out_close = slot->close_ev;
            *out_io = slot->accept_ev;
            *out_read_w = slot->read_wake_ev;
            *out_write_w = slot->write_wake_ev;
            ok = 1;
        } else if (WSAEventSelect(s, i_ev, slot->is_udp ? (FD_READ | FD_WRITE) : (FD_READ | FD_WRITE | FD_CONNECT | FD_CLOSE)) == 0) {
            slot->close_ev = c_ev;
            slot->accept_ev = i_ev;
            slot->read_wake_ev = r_ev;
            slot->write_wake_ev = w_ev;
            if (slot->peer_eof) {
                (void)WSASetEvent(r_ev);
            }
            *out_close = c_ev;
            *out_io = i_ev;
            *out_read_w = r_ev;
            *out_write_w = w_ev;
            *out_just_attached = 1;
            used_new = 1;
            ok = 1;
        }
    }
    ReleaseSRWLockExclusive(&g_win_tab_mu);

    if (!used_new) {
        (void)WSACloseEvent(w_ev);
        (void)WSACloseEvent(r_ev);
        (void)WSACloseEvent(i_ev);
        (void)WSACloseEvent(c_ev);
    }
    return ok;
}

static int sdr_win_wait_ready(
    int64_t tok,
    SOCKET s,
    int is_write,
    ULONGLONG deadline,
    int has_deadline,
    uint64_t pre_wseq
)
{
    if (has_deadline && GetTickCount64() >= deadline) return 0;

    WSAEVENT close_ev = WSA_INVALID_EVENT;
    WSAEVENT io_ev = WSA_INVALID_EVENT;
    WSAEVENT read_ev = WSA_INVALID_EVENT;
    WSAEVENT write_ev = WSA_INVALID_EVENT;
    int just_attached = 0;
    if (!sdr_win_ensure_stream_events(tok, s, &close_ev, &io_ev, &read_ev, &write_ev, &just_attached)) {
        return -1;
    }
    if (just_attached) {
        if (has_deadline && GetTickCount64() >= deadline) return 0;
        /* Retry recv/send once immediately after WSAEventSelect attaches so no edge is missed */
        return 1;
    }

    WSAEVENT my_ev = is_write ? write_ev : read_ev;
    WSAEVENT peer_ev = is_write ? read_ev : write_ev;
    long my_mask = is_write ? (FD_WRITE | FD_CONNECT | FD_CLOSE) : (FD_READ | FD_CLOSE);
    long peer_mask = is_write ? (FD_READ | FD_CLOSE) : (FD_WRITE | FD_CONNECT | FD_CLOSE);

    for (;;) {
        if (WaitForSingleObject(close_ev, 0) == WAIT_OBJECT_0) return -1;
        /* Enforce absolute deadline BEFORE any immediate readiness retry (write_ready_seq,
         * my_ev, peer_eof, or WSAEnumNetworkEvents) so contention can never bypass timeouts. */
        if (has_deadline && GetTickCount64() >= deadline) return 0;

        int ready_now = 0;
        int failed = 0;
        int registered_writer = 0;
        AcquireSRWLockExclusive(&g_win_tab_mu);
        sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(tok, 1);
        if (slot == NULL) {
            failed = 1;
        } else if (!is_write && slot->peer_eof) {
            /* Sticky peer EOF: keep read_ev permanently signaled so ALL concurrent readers wake
             * and observe EOF (0) from recv() even though Winsock only delivers FD_CLOSE once. */
            (void)WSASetEvent(read_ev);
            ready_now = 1;
        } else if (is_write && slot->write_ready_seq != pre_wseq) {
            /* Write readiness (FD_WRITE or another writer's successful send) occurred after
             * our send() snapshot: retry send() immediately so Winsock FD_WRITE is never lost. */
            ready_now = 1;
        } else if (WaitForSingleObject(my_ev, 0) == WAIT_OBJECT_0) {
            (void)WSAResetEvent(my_ev);
            ready_now = 1;
        } else {
            WSANETWORKEVENTS ne;
            memset(&ne, 0, sizeof(ne));
            if (WSAEnumNetworkEvents(s, io_ev, &ne) == 0) {
                if ((ne.lNetworkEvents & FD_CLOSE) != 0) {
                    slot->peer_eof = 1;
                    (void)WSASetEvent(read_ev);
                }
                if ((ne.lNetworkEvents & (FD_WRITE | FD_CONNECT | FD_CLOSE)) != 0) {
                    slot->write_ready_seq++;
                    if (slot->write_waiters > 0u) {
                        (void)WSASetEvent(write_ev);
                    }
                }
                if ((ne.lNetworkEvents & peer_mask) != 0) {
                    (void)WSASetEvent(peer_ev);
                }
                if ((ne.lNetworkEvents & my_mask) != 0) {
                    ready_now = 1;
                }
            } else {
                failed = 1;
            }
        }
        if (!failed && !ready_now && is_write) {
            /* Publish waiting-writer intent under g_win_tab_mu BEFORE sleeping */
            slot->write_waiters++;
            registered_writer = 1;
        }
        ReleaseSRWLockExclusive(&g_win_tab_mu);
        if (failed) return -1;
        if (ready_now) return 1;

        DWORD wait_ms = WSA_INFINITE;
        if (has_deadline) {
            ULONGLONG now = GetTickCount64();
            if (now >= deadline) {
                if (registered_writer) {
                    AcquireSRWLockExclusive(&g_win_tab_mu);
                    sdr_win_sock_slot_t *s2 = sdr_win_lookup_locked(tok, 0);
                    if (s2 != NULL && s2->write_waiters > 0u) s2->write_waiters--;
                    ReleaseSRWLockExclusive(&g_win_tab_mu);
                }
                return 0;
            }
            ULONGLONG rem = deadline - now;
            wait_ms = (rem > (ULONGLONG)0x7FFFFFFFu) ? (DWORD)0x7FFFFFFFu : (DWORD)rem;
        }

        WSAEVENT evs[3];
        evs[0] = close_ev;
        evs[1] = io_ev;
        evs[2] = my_ev;
        DWORD w = WSAWaitForMultipleEvents(3, evs, FALSE, wait_ms, FALSE);

        if (registered_writer) {
            AcquireSRWLockExclusive(&g_win_tab_mu);
            sdr_win_sock_slot_t *s2 = sdr_win_lookup_locked(tok, 0);
            if (s2 != NULL && s2->write_waiters > 0u) s2->write_waiters--;
            ReleaseSRWLockExclusive(&g_win_tab_mu);
        }

        if (w == WSA_WAIT_EVENT_0) return -1;          /* close_ev signaled */
        if (w == WSA_WAIT_EVENT_0 + 1) continue;       /* io_ev signaled: re-enumerate under lock */
        if (w == WSA_WAIT_EVENT_0 + 2) continue;       /* peer relayed my_ev, writer handoff, or sticky EOF */
        if (w == WSA_WAIT_TIMEOUT) return 0;
        return -1;
    }
}

static void sdr_configure_socket(SOCKET s)
{
    (void)SetHandleInformation((HANDLE)s, HANDLE_FLAG_INHERIT, 0);
    int one = 1;
    setsockopt(s, IPPROTO_TCP, TCP_NODELAY, (const char *)&one, (int)sizeof(one));
}

int64_t sdr_net_tcp_listen(const char *host, int32_t port, int32_t backlog)
{
    if (port < 0 || port > 65535) return -1;
    if (!sdr_ensure_wsa()) return -1;
    SOCKET s = socket(AF_INET, SOCK_STREAM, IPPROTO_TCP);
    if (s == INVALID_SOCKET) return -1;
    (void)SetHandleInformation((HANDLE)s, HANDLE_FLAG_INHERIT, 0);

    int one = 1;
    setsockopt(s, SOL_SOCKET, SO_REUSEADDR, (const char *)&one, (int)sizeof(one));

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_port = htons((uint16_t)port);
    if (host == NULL || host[0] == '\0' || strcmp(host, "0.0.0.0") == 0) {
        addr.sin_addr.s_addr = htonl(INADDR_ANY);
    } else if (inet_pton(AF_INET, host, &addr.sin_addr) != 1) {
        closesocket(s);
        return -1;
    }

    if (bind(s, (struct sockaddr *)&addr, (int)sizeof(addr)) != 0) {
        closesocket(s);
        return -1;
    }
    int q = (backlog > 0) ? backlog : 128;
    if (listen(s, q) != 0) {
        closesocket(s);
        return -1;
    }
    WSAEVENT close_ev = WSACreateEvent();
    if (close_ev == WSA_INVALID_EVENT) {
        closesocket(s);
        return -1;
    }
    WSAEVENT accept_ev = WSACreateEvent();
    if (accept_ev == WSA_INVALID_EVENT) {
        (void)WSACloseEvent(close_ev);
        closesocket(s);
        return -1;
    }
    /* Register WSAEventSelect once for the listener lifetime so concurrent accepts never overwrite it */
    if (WSAEventSelect(s, accept_ev, FD_ACCEPT | FD_CLOSE) != 0) {
        (void)WSACloseEvent(accept_ev);
        (void)WSACloseEvent(close_ev);
        closesocket(s);
        return -1;
    }
    int64_t fd = sdr_sock_alloc_fd_ex(s, close_ev, accept_ev);
    if (fd < 0) {
        (void)WSAEventSelect(s, NULL, 0);
        (void)WSACloseEvent(accept_ev);
        (void)WSACloseEvent(close_ev);
        closesocket(s);
    }
    return fd;
}

int32_t sdr_net_tcp_local_port(int64_t fd)
{
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return -1;
    struct sockaddr_in addr;
    int len = (int)sizeof(addr);
    memset(&addr, 0, sizeof(addr));
    int rc = getsockname(s, (struct sockaddr *)&addr, &len);
    (void)sdr_sock_release(fd);
    if (rc != 0) return -1;
    return (int32_t)ntohs(addr.sin_port);
}

int64_t sdr_net_tcp_accept(int64_t listen_fd)
{
    WSAEVENT close_ev = WSA_INVALID_EVENT;
    WSAEVENT accept_ev = WSA_INVALID_EVENT;
    int user_nb = 0;
    SOCKET ls = sdr_sock_acquire_ex(listen_fd, &close_ev, &accept_ev, &user_nb);
    if (ls == INVALID_SOCKET) return -1;
    if (accept_ev == WSA_INVALID_EVENT || accept_ev == NULL) {
        (void)sdr_sock_release(listen_fd);
        return -1;
    }

    int64_t res = -1;
    for (;;) {
        if (close_ev != WSA_INVALID_EVENT && close_ev != NULL
            && WaitForSingleObject(close_ev, 0) == WAIT_OBJECT_0) {
            break;
        }
        SOCKET client = accept(ls, NULL, NULL);
        if (client != INVALID_SOCKET) {
            /* Keep underlying OS socket non-blocking while logical mode defaults to blocking */
            (void)WSAEventSelect(client, NULL, 0);
            u_long nb = 1u;
            if (ioctlsocket(client, FIONBIO, &nb) != 0) {
                closesocket(client);
                break;
            }
            sdr_configure_socket(client);
            res = sdr_sock_alloc_fd(client);
            if (res < 0) closesocket(client);
            break;
        }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err != WSAEWOULDBLOCK) break;
        if (user_nb) break;

        /* Only reset accept_ev after accept() observed WSAEWOULDBLOCK so queued peers are never swallowed */
        WSANETWORKEVENTS net_ev;
        memset(&net_ev, 0, sizeof(net_ev));
        if (WSAEnumNetworkEvents(ls, accept_ev, &net_ev) == 0) {
            if (net_ev.lNetworkEvents & FD_ACCEPT) continue;
            if (net_ev.lNetworkEvents & FD_CLOSE) break;
        }

        WSAEVENT evs[2];
        DWORD nev = 0;
        if (close_ev != WSA_INVALID_EVENT && close_ev != NULL) {
            evs[nev++] = close_ev;
        }
        DWORD acc_idx = nev;
        evs[nev++] = accept_ev;
        DWORD w = WSAWaitForMultipleEvents(nev, evs, FALSE, WSA_INFINITE, FALSE);
        if (w == WSA_WAIT_EVENT_0 + acc_idx) {
            continue;
        }
        /* close_ev signaled or wait failed: abort accept */
        break;
    }

    (void)sdr_sock_release(listen_fd);
    return res;
}

typedef struct {
    struct sockaddr_storage addr;
    int addrlen;
    int family;
    int socktype;
    int protocol;
} sdr_win_addr_cand_t;

typedef struct {
    sdr_win_addr_cand_t *cands;
    uint32_t count;
    uint32_t next_idx;
    int last_err;
} sdr_win_connect_iter_t;

static volatile LONG _win_test_pair_active = 0;
static char _win_test_pair_host[128] = {0};
static int32_t _win_test_pair_p1 = 0;
static int32_t _win_test_pair_p2 = 0;

void sdr_net_test_set_connect_pair(const char *host, int32_t port1, int32_t port2)
{
    AcquireSRWLockExclusive(&g_win_tab_mu);
    if (host == NULL || host[0] == '\0') {
        _win_test_pair_host[0] = '\0';
        _win_test_pair_p1 = 0;
        _win_test_pair_p2 = 0;
        InterlockedExchange(&_win_test_pair_active, 0);
    } else {
        snprintf(_win_test_pair_host, sizeof(_win_test_pair_host), "%s", host);
        _win_test_pair_p1 = port1;
        _win_test_pair_p2 = port2;
        InterlockedExchange(&_win_test_pair_active, 1);
    }
    ReleaseSRWLockExclusive(&g_win_tab_mu);
}

static sdr_win_connect_iter_t *sdr_win_resolve_connect_iter(const char *host, int32_t port)
{
    if (host == NULL || port <= 0 || port > 65535) return NULL;
    if (!sdr_ensure_wsa()) return NULL;

    int32_t tp1 = 0, tp2 = 0;
    int use_pair = 0;
    if (InterlockedCompareExchange(&_win_test_pair_active, 0, 0) != 0) {
        AcquireSRWLockShared(&g_win_tab_mu);
        if (_win_test_pair_host[0] != '\0' && strcmp(_win_test_pair_host, host) == 0) {
            tp1 = _win_test_pair_p1;
            tp2 = _win_test_pair_p2;
            use_pair = 1;
        }
        ReleaseSRWLockShared(&g_win_tab_mu);
    }

    if (use_pair) {
        sdr_win_connect_iter_t *it = (sdr_win_connect_iter_t *)calloc(1, sizeof(*it));
        if (it == NULL) return NULL;
        it->cands = (sdr_win_addr_cand_t *)calloc(2, sizeof(*it->cands));
        if (it->cands == NULL) { free(it); return NULL; }
        int32_t ports[2] = { tp1, tp2 };
        for (int i = 0; i < 2; i++) {
            struct sockaddr_in sa;
            memset(&sa, 0, sizeof(sa));
            sa.sin_family = AF_INET;
            sa.sin_port = htons((uint16_t)ports[i]);
            sa.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
            memcpy(&it->cands[i].addr, &sa, sizeof(sa));
            it->cands[i].addrlen = (int)sizeof(sa);
            it->cands[i].family = AF_INET;
            it->cands[i].socktype = SOCK_STREAM;
            it->cands[i].protocol = IPPROTO_TCP;
        }
        it->count = 2;
        it->next_idx = 0;
        it->last_err = WSAECONNREFUSED;
        return it;
    }

    char port_str[16];
    snprintf(port_str, sizeof(port_str), "%d", port);

    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_INET;
    hints.ai_socktype = SOCK_STREAM;

    struct addrinfo *res = NULL;
    if (getaddrinfo(host, port_str, &hints, &res) != 0 || res == NULL) {
        return NULL;
    }

    uint32_t cnt = 0;
    for (struct addrinfo *p = res; p != NULL; p = p->ai_next) {
        if (p->ai_addr != NULL && p->ai_addrlen > 0 && p->ai_addrlen <= sizeof(struct sockaddr_storage)) {
            cnt++;
        }
    }
    if (cnt == 0) {
        freeaddrinfo(res);
        return NULL;
    }
    sdr_win_connect_iter_t *it = (sdr_win_connect_iter_t *)calloc(1, sizeof(*it));
    if (it == NULL) {
        freeaddrinfo(res);
        return NULL;
    }
    it->cands = (sdr_win_addr_cand_t *)calloc(cnt, sizeof(*it->cands));
    if (it->cands == NULL) {
        free(it);
        freeaddrinfo(res);
        return NULL;
    }
    uint32_t idx = 0;
    for (struct addrinfo *p = res; p != NULL; p = p->ai_next) {
        if (p->ai_addr != NULL && p->ai_addrlen > 0 && p->ai_addrlen <= sizeof(struct sockaddr_storage)) {
            memcpy(&it->cands[idx].addr, p->ai_addr, p->ai_addrlen);
            it->cands[idx].addrlen = (int)p->ai_addrlen;
            it->cands[idx].family = p->ai_family;
            it->cands[idx].socktype = p->ai_socktype;
            it->cands[idx].protocol = p->ai_protocol;
            idx++;
        }
    }
    freeaddrinfo(res);
    it->count = idx;
    it->next_idx = 0;
    it->last_err = WSAECONNREFUSED;
    return it;
}

void *sdr_net_tcp_connect_iter_open(const char *host, int32_t port)
{
    return (void *)sdr_win_resolve_connect_iter(host, port);
}

int64_t sdr_net_tcp_connect_iter_next(void *iter_raw, int32_t logical_nonblocking, int32_t *out_in_progress)
{
    if (out_in_progress != NULL) *out_in_progress = 0;
    sdr_win_connect_iter_t *it = (sdr_win_connect_iter_t *)iter_raw;
    if (it == NULL) return (int64_t)SDR_IO_INVALID_ARG;
    while (it->next_idx < it->count) {
        sdr_win_addr_cand_t *c = &it->cands[it->next_idx++];
        SOCKET cand = socket(c->family, c->socktype, c->protocol);
        if (cand == INVALID_SOCKET) {
            it->last_err = WSAGetLastError();
            continue;
        }
        (void)SetHandleInformation((HANDLE)cand, HANDLE_FLAG_INHERIT, 0);
        u_long nb = 1u;
        if (ioctlsocket(cand, FIONBIO, &nb) != 0) {
            it->last_err = WSAGetLastError();
            closesocket(cand);
            continue;
        }
        sdr_configure_socket(cand);
        if (connect(cand, (const struct sockaddr *)&c->addr, c->addrlen) == 0) {
            int64_t fd = sdr_sock_alloc_fd_full(cand, WSA_INVALID_EVENT, WSA_INVALID_EVENT, 0, logical_nonblocking ? 1 : 0);
            if (fd < 0) {
                closesocket(cand);
                return (int64_t)SDR_IO_ERR_GENERIC;
            }
            if (out_in_progress != NULL) *out_in_progress = 0;
            return fd;
        }
        int err = WSAGetLastError();
        if (err == WSAEWOULDBLOCK || err == WSAEINPROGRESS) {
            int64_t fd = sdr_sock_alloc_fd_full(cand, WSA_INVALID_EVENT, WSA_INVALID_EVENT, 0, logical_nonblocking ? 1 : 0);
            if (fd < 0) {
                closesocket(cand);
                return (int64_t)SDR_IO_ERR_GENERIC;
            }
            if (out_in_progress != NULL) *out_in_progress = 1;
            return fd;
        }
        it->last_err = err;
        closesocket(cand);
    }
    return (int64_t)sdr_io_err_from_wsa(it->last_err);
}

void sdr_net_tcp_connect_iter_close(void *iter_raw)
{
    sdr_win_connect_iter_t *it = (sdr_win_connect_iter_t *)iter_raw;
    if (it == NULL) return;
    free(it->cands);
    free(it);
}

int64_t sdr_net_tcp_connect(const char *host, int32_t port)
{
    sdr_win_connect_iter_t *it = sdr_win_resolve_connect_iter(host, port);
    if (it == NULL) return -1;

    SOCKET connected = INVALID_SOCKET;
    for (uint32_t i = 0; i < it->count; i++) {
        sdr_win_addr_cand_t *c = &it->cands[i];
        SOCKET cand = socket(c->family, c->socktype, c->protocol);
        if (cand == INVALID_SOCKET) continue;
        (void)SetHandleInformation((HANDLE)cand, HANDLE_FLAG_INHERIT, 0);
        if (connect(cand, (const struct sockaddr *)&c->addr, c->addrlen) == 0) {
            u_long nb = 1u;
            if (ioctlsocket(cand, FIONBIO, &nb) != 0) {
                closesocket(cand);
                continue;
            }
            sdr_configure_socket(cand);
            connected = cand;
            break;
        }
        closesocket(cand);
    }
    sdr_net_tcp_connect_iter_close(it);
    if (connected == INVALID_SOCKET) return -1;
    int64_t fd = sdr_sock_alloc_fd(connected);
    if (fd < 0) closesocket(connected);
    return fd;
}

static int32_t sdr_net_tcp_recv_flags(int64_t fd, void *buf, int32_t cap, int flags)
{
    if (buf == NULL || cap <= 0) return 0;
    int user_nb = 0;
    SOCKET s = sdr_sock_acquire_ex(fd, NULL, NULL, &user_nb);
    if (s == INVALID_SOCKET) return -1;
    int32_t tms = sdr_win_sock_get_timeout_ms(fd, 0);
    int has_deadline = (tms > 0);
    ULONGLONG deadline = has_deadline ? (GetTickCount64() + (ULONGLONG)tms) : 0ULL;
    int32_t out = -1;
    for (;;) {
        if (sdr_win_sock_is_closing(fd)) break;
        int n = recv(s, (char *)buf, cap, flags);
        if (n >= 0) {
            if (n == 0) sdr_win_note_peer_eof(fd);
            out = (int32_t)n;
            break;
        }
        int err = WSAGetLastError();
        if (err == WSAEINTR) {
            if (has_deadline && GetTickCount64() >= deadline) break;
            continue;
        }
        if (err == WSAEWOULDBLOCK) {
            if (user_nb || sdr_win_sock_is_closing(fd)) break;
            if (has_deadline && GetTickCount64() >= deadline) break;
            int w = sdr_win_wait_ready(fd, s, 0, deadline, has_deadline, 0ULL);
            if (w > 0) continue;
            break;
        }
        break;
    }
    sdr_sock_release(fd);
    return out;
}

int32_t sdr_net_tcp_read(int64_t fd, void *buf, int32_t cap)
{
    return sdr_net_tcp_recv_flags(fd, buf, cap, 0);
}

int32_t sdr_net_tcp_peek(int64_t fd, void *buf, int32_t cap)
{
    return sdr_net_tcp_recv_flags(fd, buf, cap, MSG_PEEK);
}

int32_t sdr_net_tcp_write(int64_t fd, const void *buf, int32_t len)
{
    if (buf == NULL || len <= 0) return 0;
    int user_nb = 0;
    SOCKET s = sdr_sock_acquire_ex(fd, NULL, NULL, &user_nb);
    if (s == INVALID_SOCKET) return -1;
    int32_t tms = sdr_win_sock_get_timeout_ms(fd, 1);
    int has_deadline = (tms > 0);
    ULONGLONG deadline = has_deadline ? (GetTickCount64() + (ULONGLONG)tms) : 0ULL;
    int32_t out = -1;
    for (;;) {
        uint64_t pre_wseq = 0ULL;
        if (!sdr_win_sock_begin_write_attempt(fd, &pre_wseq)) break;
        int n = send(s, (const char *)buf, len, 0);
        if (n >= 0) {
            if (n > 0) sdr_win_note_write_progress(fd);
            out = (int32_t)n;
            break;
        }
        int err = WSAGetLastError();
        if (err == WSAEINTR) {
            if (has_deadline && GetTickCount64() >= deadline) break;
            continue;
        }
        if (err == WSAEWOULDBLOCK) {
            if (user_nb || sdr_win_sock_is_closing(fd)) break;
            if (has_deadline && GetTickCount64() >= deadline) break;
            int w = sdr_win_wait_ready(fd, s, 1, deadline, has_deadline, pre_wseq);
            if (w > 0) continue;
            break;
        }
        break;
    }
    sdr_sock_release(fd);
    return out;
}

static int32_t sdr_net_tcp_set_timeout_opt(int64_t fd, int optname, int32_t ms)
{
    int32_t norm_ms = (ms <= 0) ? 0 : ms;
    SOCKET s = INVALID_SOCKET;
    AcquireSRWLockExclusive(&g_win_tab_mu);
    sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(fd, 1);
    if (slot != NULL) {
        slot->refs++;
        s = slot->sock;
        if (optname == SO_RCVTIMEO) slot->read_timeout_ms = norm_ms;
        else if (optname == SO_SNDTIMEO) slot->write_timeout_ms = norm_ms;
    }
    ReleaseSRWLockExclusive(&g_win_tab_mu);
    if (s == INVALID_SOCKET) return -1;
    DWORD timeout_ms = (DWORD)norm_ms;
    int rc = setsockopt(s, SOL_SOCKET, optname, (const char *)&timeout_ms, (int)sizeof(timeout_ms));
    (void)sdr_sock_release(fd);
    return (rc == 0) ? 0 : -1;
}

int32_t sdr_net_tcp_set_read_timeout(int64_t fd, int32_t ms)
{
    return sdr_net_tcp_set_timeout_opt(fd, SO_RCVTIMEO, ms);
}

int32_t sdr_net_tcp_set_write_timeout(int64_t fd, int32_t ms)
{
    return sdr_net_tcp_set_timeout_opt(fd, SO_SNDTIMEO, ms);
}

int32_t sdr_net_tcp_set_nodelay(int64_t fd, int32_t enabled)
{
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return -1;
    int flag = enabled ? 1 : 0;
    int rc = setsockopt(s, IPPROTO_TCP, TCP_NODELAY, (const char *)&flag, (int)sizeof(flag));
    (void)sdr_sock_release(fd);
    return (rc == 0) ? 0 : -1;
}

static int sdr_win_is_shut_rd(int64_t tok)
{
    int shut = 0;
    AcquireSRWLockShared(&g_win_tab_mu);
    sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(tok, 0);
    if (slot != NULL) shut = slot->shut_rd;
    ReleaseSRWLockShared(&g_win_tab_mu);
    return shut;
}

int32_t sdr_net_tcp_shutdown(int64_t fd, int32_t how)
{
    int sd_how;
    if (how == 0) sd_how = SD_RECEIVE;
    else if (how == 1) sd_how = SD_SEND;
    else if (how == 2) sd_how = SD_BOTH;
    else return -1;
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return -1;
    int rc = shutdown(s, sd_how);
    if (rc == 0) {
        if (how == 0 || how == 2) {
            WSAEVENT rd_wake = WSA_INVALID_EVENT;
            AcquireSRWLockExclusive(&g_win_tab_mu);
            sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(fd, 0);
            if (slot != NULL) {
                slot->shut_rd = 1;
                rd_wake = slot->read_wake_ev;
            }
            ReleaseSRWLockExclusive(&g_win_tab_mu);
            if (rd_wake != WSA_INVALID_EVENT && rd_wake != NULL) {
                (void)WSASetEvent(rd_wake);
            }
        }
        sdr_net_fiber_close_fn hook = __atomic_load_n(&_sdr_net_fiber_close_hook, __ATOMIC_ACQUIRE);
        if (hook != NULL) {
            hook(SDR_POLL_SRC_NET_HANDLE, fd, how);
        }
    }
    (void)sdr_sock_release(fd);
    return (rc == 0) ? 0 : -1;
}

int32_t sdr_net_tcp_close(int64_t fd)
{
    if (!sdr_net_tok_is_canonical(fd)) return 0;
    SOCKET to_cancel = INVALID_SOCKET;
    WSAEVENT to_wake = WSA_INVALID_EVENT;
    int owned = 0;
    int is_udp = 0;
    AcquireSRWLockExclusive(&g_win_tab_mu);
    sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(fd, 1);
    if (slot != NULL) {
        slot->closing = 1;
        /* Retain the owner ref across shutdown/WSASetEvent so no concurrent release can closesocket early */
        to_cancel = slot->sock;
        to_wake = slot->close_ev;
        is_udp = slot->is_udp;
        owned = 1;
    }
    ReleaseSRWLockExclusive(&g_win_tab_mu);
    if (!owned) return 0;
    sdr_net_fiber_close_fn close_hook = __atomic_load_n(&_sdr_net_fiber_close_hook, __ATOMIC_ACQUIRE);
    if (close_hook != NULL) {
        close_hook(SDR_POLL_SRC_NET_HANDLE, fd, -1);
    }
    if (to_cancel != INVALID_SOCKET && !is_udp) {
        (void)shutdown(to_cancel, SD_BOTH);
    }
    if (to_wake != WSA_INVALID_EVENT && to_wake != NULL) {
        (void)WSASetEvent(to_wake);
    }
    return sdr_sock_release(fd);
}

int32_t sdr_net_tcp_set_nonblocking(int64_t fd, int32_t enabled)
{
    /* All managed Windows sockets remain permanently non-blocking at the OS level
     * (FIONBIO=1, and listeners keep their WSAEventSelect intact for concurrent tcpAccept).
     * Toggling logical nonblocking updates only the PAL slot state with zero mode-switch race. */
    int32_t res = SDR_IO_CLOSED;
    AcquireSRWLockExclusive(&g_win_tab_mu);
    sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(fd, 1);
    if (slot != NULL) {
        slot->nonblocking = enabled ? 1 : 0;
        res = SDR_IO_OK;
    }
    ReleaseSRWLockExclusive(&g_win_tab_mu);
    return res;
}

int64_t sdr_net_tcp_try_accept(int64_t listen_fd)
{
    SOCKET ls = sdr_sock_acquire(listen_fd);
    if (ls == INVALID_SOCKET) return (int64_t)SDR_IO_CLOSED;
    int64_t res = (int64_t)SDR_IO_ERR_GENERIC;
    for (;;) {
        SOCKET client = accept(ls, NULL, NULL);
        if (client != INVALID_SOCKET) {
            (void)WSAEventSelect(client, NULL, 0);
            u_long nb = 1u;
            if (ioctlsocket(client, FIONBIO, &nb) != 0) {
                int nb_err = WSAGetLastError();
                closesocket(client);
                res = (int64_t)sdr_io_err_from_wsa(nb_err);
                break;
            }
            sdr_configure_socket(client);
            res = sdr_sock_alloc_fd_full(client, WSA_INVALID_EVENT, WSA_INVALID_EVENT, 0, 1);
            if (res < 0) {
                closesocket(client);
                res = (int64_t)SDR_IO_ERR_GENERIC;
            }
            break;
        }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            sdr_sock_note_wouldblock(listen_fd, 0);
            res = (int64_t)SDR_IO_WOULDBLOCK;
            break;
        }
        res = (int64_t)sdr_io_err_from_wsa(err);
        break;
    }
    (void)sdr_sock_release(listen_fd);
    return res;
}

int32_t sdr_net_tcp_try_read(int64_t fd, void *buf, int32_t cap)
{
    if (buf == NULL || cap <= 0) return 0;
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return SDR_IO_CLOSED;
    int32_t out = SDR_IO_ERR_GENERIC;
    for (;;) {
        int n = recv(s, (char *)buf, cap, 0);
        if (n >= 0) {
            if (n == 0) sdr_win_note_peer_eof(fd);
            out = (int32_t)n;
            break;
        }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            if (sdr_win_is_shut_rd(fd)) {
                out = 0;
                break;
            }
            sdr_sock_note_wouldblock(fd, 0);
            out = SDR_IO_WOULDBLOCK;
            break;
        }
        out = sdr_io_err_from_wsa(err);
        break;
    }
    (void)sdr_sock_release(fd);
    return out;
}

int32_t sdr_net_tcp_try_peek(int64_t fd, void *buf, int32_t cap)
{
    if (buf == NULL || cap <= 0) return 0;
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return SDR_IO_CLOSED;
    int32_t out = SDR_IO_ERR_GENERIC;
    for (;;) {
        int n = recv(s, (char *)buf, cap, MSG_PEEK);
        if (n >= 0) {
            if (n == 0) sdr_win_note_peer_eof(fd);
            out = (int32_t)n;
            break;
        }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            if (sdr_win_is_shut_rd(fd)) {
                out = 0;
                break;
            }
            sdr_sock_note_wouldblock(fd, 0);
            out = SDR_IO_WOULDBLOCK;
            break;
        }
        out = sdr_io_err_from_wsa(err);
        break;
    }
    (void)sdr_sock_release(fd);
    return out;
}

int32_t sdr_net_tcp_try_write(int64_t fd, const void *buf, int32_t len)
{
    if (buf == NULL || len <= 0) return 0;
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return SDR_IO_CLOSED;
    int32_t out = SDR_IO_ERR_GENERIC;
    for (;;) {
        int n = send(s, (const char *)buf, len, 0);
        if (n >= 0) {
            if (n > 0) sdr_win_note_write_progress(fd);
            out = (int32_t)n;
            break;
        }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            sdr_sock_note_wouldblock(fd, 1);
            out = SDR_IO_WOULDBLOCK;
            break;
        }
        out = sdr_io_err_from_wsa(err);
        break;
    }
    (void)sdr_sock_release(fd);
    return out;
}

int64_t sdr_net_tcp_connect_nonblocking_ex(const char *host, int32_t port, int32_t logical_nonblocking, int32_t *out_in_progress)
{
    if (out_in_progress != NULL) *out_in_progress = 0;
    if (host == NULL || port <= 0 || port > 65535) return (int64_t)SDR_IO_INVALID_ARG;
    if (!sdr_ensure_wsa()) return (int64_t)SDR_IO_ERR_GENERIC;
    char port_str[16];
    snprintf(port_str, sizeof(port_str), "%d", port);

    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_INET;
    hints.ai_socktype = SOCK_STREAM;

    struct addrinfo *res = NULL;
    if (getaddrinfo(host, port_str, &hints, &res) != 0 || res == NULL) {
        return (int64_t)SDR_IO_INVALID_ARG;
    }

    SOCKET connected = INVALID_SOCKET;
    int in_prog = 0;
    int last_err = WSAECONNREFUSED;
    for (struct addrinfo *p = res; p != NULL; p = p->ai_next) {
        SOCKET cand = socket(p->ai_family, p->ai_socktype, p->ai_protocol);
        if (cand == INVALID_SOCKET) {
            last_err = WSAGetLastError();
            continue;
        }
        (void)SetHandleInformation((HANDLE)cand, HANDLE_FLAG_INHERIT, 0);
        u_long nb = 1u;
        if (ioctlsocket(cand, FIONBIO, &nb) != 0) {
            last_err = WSAGetLastError();
            closesocket(cand);
            continue;
        }
        sdr_configure_socket(cand);
        if (connect(cand, p->ai_addr, (int)p->ai_addrlen) == 0) {
            connected = cand;
            in_prog = 0;
            break;
        }
        int err = WSAGetLastError();
        if (err == WSAEWOULDBLOCK || err == WSAEINPROGRESS) {
            connected = cand;
            in_prog = 1;
            break;
        }
        last_err = err;
        closesocket(cand);
    }
    freeaddrinfo(res);
    if (connected == INVALID_SOCKET) return (int64_t)sdr_io_err_from_wsa(last_err);
    int64_t fd = sdr_sock_alloc_fd_full(connected, WSA_INVALID_EVENT, WSA_INVALID_EVENT, 0, logical_nonblocking ? 1 : 0);
    if (fd < 0) {
        closesocket(connected);
        return (int64_t)SDR_IO_ERR_GENERIC;
    }
    if (out_in_progress != NULL) *out_in_progress = in_prog;
    return fd;
}

int64_t sdr_net_tcp_connect_nonblocking(const char *host, int32_t port)
{
    return sdr_net_tcp_connect_nonblocking_ex(host, port, 1, NULL);
}

int32_t sdr_net_tcp_fiber_meta(int64_t fd, int32_t is_write, int32_t *out_nonblocking, int32_t *out_timeout_ms)
{
    if (out_nonblocking != NULL) *out_nonblocking = 0;
    if (out_timeout_ms != NULL) *out_timeout_ms = 0;
    int user_nb = 0;
    SOCKET s = sdr_sock_acquire_ex(fd, NULL, NULL, &user_nb);
    if (s == INVALID_SOCKET) return SDR_IO_CLOSED;
    int32_t tms = sdr_win_sock_get_timeout_ms(fd, is_write != 0);
    (void)sdr_sock_release(fd);
    if (out_nonblocking != NULL) *out_nonblocking = user_nb ? 1 : 0;
    if (out_timeout_ms != NULL) *out_timeout_ms = (tms > 0) ? tms : 0;
    return SDR_IO_OK;
}

int32_t sdr_net_tcp_take_error(int64_t fd)
{
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return SDR_IO_CLOSED;
    int so_err = 0;
    int len = (int)sizeof(so_err);
    int rc = getsockopt(s, SOL_SOCKET, SO_ERROR, (char *)&so_err, &len);
    int err = (rc != 0) ? WSAGetLastError() : so_err;
    (void)sdr_sock_release(fd);
    if (err == 0) return SDR_IO_OK;
    return sdr_io_err_from_wsa(err);
}

/* ---- Windows UDP Sockets (`sys.net.UdpSocket`) & Bounded Async DNS Offload ---- */

#ifndef SIO_UDP_CONNRESET
#define SIO_UDP_CONNRESET _WSAIOW(IOC_VENDOR, 12)
#endif

static int sdr_win_parse_ip_sockaddr(const char *host, int32_t port, struct sockaddr_storage *out_ss, int *out_len)
{
    if (host == NULL || port < 0 || port > 65535) return 0;
    memset(out_ss, 0, sizeof(*out_ss));
    if (strchr(host, ':') != NULL) {
        struct sockaddr_in6 *s6 = (struct sockaddr_in6 *)out_ss;
        s6->sin6_family = AF_INET6;
        s6->sin6_port = htons((uint16_t)port);
        if (strcmp(host, "::") == 0) {
            s6->sin6_addr = in6addr_any;
        } else if (inet_pton(AF_INET6, host, &s6->sin6_addr) != 1) {
            return 0;
        }
        *out_len = (int)sizeof(*s6);
        return 1;
    }
    struct sockaddr_in *s4 = (struct sockaddr_in *)out_ss;
    s4->sin_family = AF_INET;
    s4->sin_port = htons((uint16_t)port);
    if (host[0] == '\0' || strcmp(host, "0.0.0.0") == 0) {
        s4->sin_addr.s_addr = htonl(INADDR_ANY);
    } else if (inet_pton(AF_INET, host, &s4->sin_addr) != 1) {
        return 0;
    }
    *out_len = (int)sizeof(*s4);
    return 1;
}

static void sdr_win_format_sockaddr(
    const struct sockaddr_storage *ss,
    char *out_host,
    int32_t host_cap,
    int32_t *out_host_len,
    int32_t *out_port
)
{
    if (out_host_len != NULL) *out_host_len = 0;
    if (out_port != NULL) *out_port = 0;
    if (out_host != NULL && host_cap > 0) out_host[0] = '\0';
    if (ss->ss_family == AF_INET) {
        const struct sockaddr_in *s4 = (const struct sockaddr_in *)ss;
        if (out_port != NULL) *out_port = (int32_t)ntohs(s4->sin_port);
        if (out_host != NULL && host_cap > 0) {
            if (inet_ntop(AF_INET, &s4->sin_addr, out_host, (size_t)host_cap) != NULL) {
                if (out_host_len != NULL) *out_host_len = (int32_t)strlen(out_host);
            }
        }
    } else if (ss->ss_family == AF_INET6) {
        const struct sockaddr_in6 *s6 = (const struct sockaddr_in6 *)ss;
        if (out_port != NULL) *out_port = (int32_t)ntohs(s6->sin6_port);
        if (out_host != NULL && host_cap > 0) {
            if (inet_ntop(AF_INET6, &s6->sin6_addr, out_host, (size_t)host_cap) != NULL) {
                if (out_host_len != NULL) *out_host_len = (int32_t)strlen(out_host);
            }
        }
    }
}

static int64_t sdr_win_sock_alloc_udp(SOCKET s, int family)
{
    int64_t tok = sdr_sock_alloc_fd_full(s, WSA_INVALID_EVENT, WSA_INVALID_EVENT, 0, 0);
    if (tok > 0) {
        AcquireSRWLockExclusive(&g_win_tab_mu);
        sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(tok, 1);
        if (slot != NULL) {
            slot->is_udp = 1;
            slot->family = family;
        }
        ReleaseSRWLockExclusive(&g_win_tab_mu);
    }
    return tok;
}

static int sdr_win_sock_get_family(int64_t tok)
{
    int fam = AF_UNSPEC;
    AcquireSRWLockShared(&g_win_tab_mu);
    sdr_win_sock_slot_t *slot = sdr_win_lookup_locked(tok, 1);
    if (slot != NULL) fam = slot->family;
    ReleaseSRWLockShared(&g_win_tab_mu);
    return fam;
}

int64_t sdr_net_udp_bind(const char *host, int32_t port)
{
    if (port < 0 || port > 65535) return -1;
    if (!sdr_ensure_wsa()) return -1;
    struct sockaddr_storage ss;
    int sslen = 0;
    const char *bind_host = (host == NULL) ? "" : host;
    if (!sdr_win_parse_ip_sockaddr(bind_host, port, &ss, &sslen)) return -1;

    SOCKET s = socket(ss.ss_family, SOCK_DGRAM, IPPROTO_UDP);
    if (s == INVALID_SOCKET) return -1;
    (void)SetHandleInformation((HANDLE)s, HANDLE_FLAG_INHERIT, 0);

    u_long nb = 1u;
    if (ioctlsocket(s, FIONBIO, &nb) != 0) {
        closesocket(s);
        return -1;
    }
    /* Suppress spurious ICMP Port Unreachable WSAECONNRESET on unconnected UDP sockets */
    BOOL conn_reset = FALSE;
    DWORD bytes_ret = 0;
    if (WSAIoctl(s, SIO_UDP_CONNRESET, &conn_reset, sizeof(conn_reset), NULL, 0, &bytes_ret, NULL, NULL) != 0) {
        /* Best-effort: older/non-standard providers may not implement SIO_UDP_CONNRESET */
        (void)WSAGetLastError();
    }

    if (bind(s, (const struct sockaddr *)&ss, sslen) != 0) {
        closesocket(s);
        return -1;
    }
    int64_t tok = sdr_win_sock_alloc_udp(s, ss.ss_family);
    if (tok < 0) closesocket(s);
    return tok;
}

int32_t sdr_net_udp_local_port(int64_t fd)
{
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return -1;
    struct sockaddr_storage ss;
    int len = (int)sizeof(ss);
    memset(&ss, 0, sizeof(ss));
    int rc = getsockname(s, (struct sockaddr *)&ss, &len);
    (void)sdr_sock_release(fd);
    if (rc != 0) return -1;
    if (ss.ss_family == AF_INET) return (int32_t)ntohs(((struct sockaddr_in *)&ss)->sin_port);
    if (ss.ss_family == AF_INET6) return (int32_t)ntohs(((struct sockaddr_in6 *)&ss)->sin6_port);
    return -1;
}

int32_t sdr_net_udp_set_broadcast(int64_t fd, int32_t enabled)
{
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return -1;
    BOOL flag = enabled ? TRUE : FALSE;
    int rc = setsockopt(s, SOL_SOCKET, SO_BROADCAST, (const char *)&flag, (int)sizeof(flag));
    (void)sdr_sock_release(fd);
    return (rc == 0) ? 0 : -1;
}

int32_t sdr_net_udp_connect_iter(int64_t fd, void *iter_raw)
{
    sdr_win_connect_iter_t *it = (sdr_win_connect_iter_t *)iter_raw;
    if (it == NULL || it->count == 0) return SDR_IO_INVALID_ARG;
    int fam = sdr_win_sock_get_family(fd);
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return SDR_IO_CLOSED;
    int32_t rc = SDR_IO_INVALID_ARG;
    for (uint32_t i = 0; i < it->count; i++) {
        if (fam != AF_UNSPEC && it->cands[i].family != fam) continue;
        if (connect(s, (const struct sockaddr *)&it->cands[i].addr, it->cands[i].addrlen) == 0) {
            rc = SDR_IO_OK;
            break;
        }
        rc = sdr_io_err_from_wsa(WSAGetLastError());
    }
    (void)sdr_sock_release(fd);
    return rc;
}

int32_t sdr_net_udp_connect(int64_t fd, const char *host, int32_t port)
{
    if (host == NULL || port <= 0 || port > 65535) return SDR_IO_INVALID_ARG;
    if (!sdr_ensure_wsa()) return SDR_IO_ERR_GENERIC;
    int fam = sdr_win_sock_get_family(fd);
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return SDR_IO_CLOSED;

    struct sockaddr_storage ss;
    int sslen = 0;
    int32_t rc = SDR_IO_INVALID_ARG;
    if (sdr_win_parse_ip_sockaddr(host, port, &ss, &sslen)) {
        if (fam == AF_UNSPEC || ss.ss_family == fam) {
            rc = (connect(s, (const struct sockaddr *)&ss, sslen) == 0)
                ? SDR_IO_OK
                : sdr_io_err_from_wsa(WSAGetLastError());
        }
    } else {
        char port_str[16];
        snprintf(port_str, sizeof(port_str), "%d", port);
        struct addrinfo hints;
        memset(&hints, 0, sizeof(hints));
        hints.ai_family = (fam != AF_UNSPEC) ? fam : AF_UNSPEC;
        hints.ai_socktype = SOCK_DGRAM;
        struct addrinfo *res = NULL;
        if (getaddrinfo(host, port_str, &hints, &res) != 0 || res == NULL) {
            rc = SDR_IO_INVALID_ARG;
        } else {
            for (struct addrinfo *p = res; p != NULL; p = p->ai_next) {
                if (fam != AF_UNSPEC && p->ai_family != fam) continue;
                if (connect(s, p->ai_addr, (int)p->ai_addrlen) == 0) {
                    rc = SDR_IO_OK;
                    break;
                }
                rc = sdr_io_err_from_wsa(WSAGetLastError());
            }
            freeaddrinfo(res);
        }
    }
    (void)sdr_sock_release(fd);
    return rc;
}

int32_t sdr_net_udp_try_recv_from(
    int64_t fd,
    void *buf,
    int32_t cap,
    char *out_host,
    int32_t host_cap,
    int32_t *out_host_len,
    int32_t *out_port
)
{
    if (out_host_len != NULL) *out_host_len = 0;
    if (out_port != NULL) *out_port = 0;
    if (buf == NULL || cap < 0) return SDR_IO_INVALID_ARG;
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return SDR_IO_CLOSED;
    int32_t out = SDR_IO_ERR_GENERIC;
    for (;;) {
        struct sockaddr_storage ss;
        int sslen = (int)sizeof(ss);
        memset(&ss, 0, sizeof(ss));
        int n = recvfrom(s, (char *)buf, cap, 0, (struct sockaddr *)&ss, &sslen);
        if (n >= 0) {
            sdr_win_format_sockaddr(&ss, out_host, host_cap, out_host_len, out_port);
            out = (int32_t)n;
            break;
        }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            sdr_sock_note_wouldblock(fd, 0);
            out = SDR_IO_WOULDBLOCK;
            break;
        }
        out = sdr_io_err_from_wsa(err);
        break;
    }
    (void)sdr_sock_release(fd);
    return out;
}

int32_t sdr_net_udp_try_recv(int64_t fd, void *buf, int32_t cap)
{
    if (buf == NULL || cap < 0) return SDR_IO_INVALID_ARG;
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return SDR_IO_CLOSED;
    int32_t out = SDR_IO_ERR_GENERIC;
    for (;;) {
        int n = recv(s, (char *)buf, cap, 0);
        if (n >= 0) { out = (int32_t)n; break; }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            sdr_sock_note_wouldblock(fd, 0);
            out = SDR_IO_WOULDBLOCK;
            break;
        }
        out = sdr_io_err_from_wsa(err);
        break;
    }
    (void)sdr_sock_release(fd);
    return out;
}

int32_t sdr_net_udp_try_send_to(int64_t fd, const void *buf, int32_t len, const char *host, int32_t port)
{
    if (buf == NULL || len < 0 || host == NULL || port <= 0 || port > 65535) return SDR_IO_INVALID_ARG;
    struct sockaddr_storage ss;
    int sslen = 0;
    if (!sdr_win_parse_ip_sockaddr(host, port, &ss, &sslen)) return SDR_IO_INVALID_ARG;
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return SDR_IO_CLOSED;
    int32_t out = SDR_IO_ERR_GENERIC;
    for (;;) {
        int n = sendto(s, (const char *)buf, len, 0, (const struct sockaddr *)&ss, sslen);
        if (n >= 0) {
            sdr_win_note_write_progress(fd);
            out = (int32_t)n;
            break;
        }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            sdr_sock_note_wouldblock(fd, 1);
            out = SDR_IO_WOULDBLOCK;
            break;
        }
        out = sdr_io_err_from_wsa(err);
        break;
    }
    (void)sdr_sock_release(fd);
    return out;
}

int32_t sdr_net_udp_try_send(int64_t fd, const void *buf, int32_t len)
{
    if (buf == NULL || len < 0) return SDR_IO_INVALID_ARG;
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return SDR_IO_CLOSED;
    int32_t out = SDR_IO_ERR_GENERIC;
    for (;;) {
        int n = send(s, (const char *)buf, len, 0);
        if (n >= 0) {
            sdr_win_note_write_progress(fd);
            out = (int32_t)n;
            break;
        }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            sdr_sock_note_wouldblock(fd, 1);
            out = SDR_IO_WOULDBLOCK;
            break;
        }
        out = sdr_io_err_from_wsa(err);
        break;
    }
    (void)sdr_sock_release(fd);
    return out;
}

int32_t sdr_net_udp_recv_from(
    int64_t fd,
    void *buf,
    int32_t cap,
    char *out_host,
    int32_t host_cap,
    int32_t *out_host_len,
    int32_t *out_port
)
{
    if (out_host_len != NULL) *out_host_len = 0;
    if (out_port != NULL) *out_port = 0;
    if (buf == NULL || cap < 0) return -1;
    int user_nb = 0;
    SOCKET s = sdr_sock_acquire_ex(fd, NULL, NULL, &user_nb);
    if (s == INVALID_SOCKET) return -1;

    int32_t tms = sdr_win_sock_get_timeout_ms(fd, 0);
    int has_deadline = (tms > 0);
    ULONGLONG deadline = has_deadline ? (GetTickCount64() + (ULONGLONG)tms) : 0ULL;
    int32_t out = -1;
    for (;;) {
        if (sdr_win_sock_is_closing(fd)) break;
        struct sockaddr_storage ss;
        int sslen = (int)sizeof(ss);
        memset(&ss, 0, sizeof(ss));
        int n = recvfrom(s, (char *)buf, cap, 0, (struct sockaddr *)&ss, &sslen);
        if (n >= 0) {
            sdr_win_format_sockaddr(&ss, out_host, host_cap, out_host_len, out_port);
            out = (int32_t)n;
            break;
        }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            if (user_nb || sdr_win_sock_is_closing(fd)) break;
            if (sdr_win_wait_ready(fd, s, 0, deadline, has_deadline, 0ULL) > 0) continue;
            break;
        }
        break;
    }
    (void)sdr_sock_release(fd);
    return out;
}

int32_t sdr_net_udp_recv(int64_t fd, void *buf, int32_t cap)
{
    if (buf == NULL || cap < 0) return -1;
    int user_nb = 0;
    SOCKET s = sdr_sock_acquire_ex(fd, NULL, NULL, &user_nb);
    if (s == INVALID_SOCKET) return -1;

    int32_t tms = sdr_win_sock_get_timeout_ms(fd, 0);
    int has_deadline = (tms > 0);
    ULONGLONG deadline = has_deadline ? (GetTickCount64() + (ULONGLONG)tms) : 0ULL;
    int32_t out = -1;
    for (;;) {
        if (sdr_win_sock_is_closing(fd)) break;
        int n = recv(s, (char *)buf, cap, 0);
        if (n >= 0) { out = (int32_t)n; break; }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            if (user_nb || sdr_win_sock_is_closing(fd)) break;
            if (sdr_win_wait_ready(fd, s, 0, deadline, has_deadline, 0ULL) > 0) continue;
            break;
        }
        break;
    }
    (void)sdr_sock_release(fd);
    return out;
}

int32_t sdr_net_udp_send_to(int64_t fd, const void *buf, int32_t len, const char *host, int32_t port)
{
    if (buf == NULL || len < 0 || host == NULL || port <= 0 || port > 65535) return -1;
    struct sockaddr_storage ss;
    int sslen = 0;
    if (!sdr_win_parse_ip_sockaddr(host, port, &ss, &sslen)) return -1;
    int user_nb = 0;
    SOCKET s = sdr_sock_acquire_ex(fd, NULL, NULL, &user_nb);
    if (s == INVALID_SOCKET) return -1;

    int32_t tms = sdr_win_sock_get_timeout_ms(fd, 1);
    int has_deadline = (tms > 0);
    ULONGLONG deadline = has_deadline ? (GetTickCount64() + (ULONGLONG)tms) : 0ULL;
    int32_t out = -1;
    for (;;) {
        uint64_t pre_wseq = 0ULL;
        if (!sdr_win_sock_begin_write_attempt(fd, &pre_wseq)) break;
        int n = sendto(s, (const char *)buf, len, 0, (const struct sockaddr *)&ss, sslen);
        if (n >= 0) { sdr_win_note_write_progress(fd); out = (int32_t)n; break; }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            if (user_nb || sdr_win_sock_is_closing(fd)) break;
            if (sdr_win_wait_ready(fd, s, 1, deadline, has_deadline, pre_wseq) > 0) continue;
            break;
        }
        break;
    }
    (void)sdr_sock_release(fd);
    return out;
}

int32_t sdr_net_udp_try_send_to_iter(int64_t fd, const void *buf, int32_t len, void *iter_raw)
{
    sdr_win_connect_iter_t *it = (sdr_win_connect_iter_t *)iter_raw;
    if (buf == NULL || len < 0 || it == NULL || it->count == 0) return SDR_IO_INVALID_ARG;
    int fam = sdr_win_sock_get_family(fd);
    const sdr_win_addr_cand_t *chosen = NULL;
    for (uint32_t i = 0; i < it->count; i++) {
        if (fam == AF_UNSPEC || it->cands[i].family == fam) {
            chosen = &it->cands[i];
            break;
        }
    }
    if (chosen == NULL) return SDR_IO_INVALID_ARG;
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return SDR_IO_CLOSED;
    int32_t out = SDR_IO_ERR_GENERIC;
    for (;;) {
        int n = sendto(s, (const char *)buf, len, 0, (const struct sockaddr *)&chosen->addr, chosen->addrlen);
        if (n >= 0) {
            sdr_win_note_write_progress(fd);
            out = (int32_t)n;
            break;
        }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            sdr_sock_note_wouldblock(fd, 1);
            out = SDR_IO_WOULDBLOCK;
            break;
        }
        out = sdr_io_err_from_wsa(err);
        break;
    }
    (void)sdr_sock_release(fd);
    return out;
}

int32_t sdr_net_udp_send_to_iter(int64_t fd, const void *buf, int32_t len, void *iter_raw)
{
    sdr_win_connect_iter_t *it = (sdr_win_connect_iter_t *)iter_raw;
    if (buf == NULL || len < 0 || it == NULL || it->count == 0) return -1;
    int fam = sdr_win_sock_get_family(fd);
    const sdr_win_addr_cand_t *chosen = NULL;
    for (uint32_t i = 0; i < it->count; i++) {
        if (fam == AF_UNSPEC || it->cands[i].family == fam) {
            chosen = &it->cands[i];
            break;
        }
    }
    if (chosen == NULL) return -1;
    int user_nb = 0;
    SOCKET s = sdr_sock_acquire_ex(fd, NULL, NULL, &user_nb);
    if (s == INVALID_SOCKET) return -1;

    int32_t tms = sdr_win_sock_get_timeout_ms(fd, 1);
    int has_deadline = (tms > 0);
    ULONGLONG deadline = has_deadline ? (GetTickCount64() + (ULONGLONG)tms) : 0ULL;
    int32_t out = -1;
    for (;;) {
        uint64_t pre_wseq = 0ULL;
        if (!sdr_win_sock_begin_write_attempt(fd, &pre_wseq)) break;
        int n = sendto(s, (const char *)buf, len, 0, (const struct sockaddr *)&chosen->addr, chosen->addrlen);
        if (n >= 0) { sdr_win_note_write_progress(fd); out = (int32_t)n; break; }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            if (user_nb || sdr_win_sock_is_closing(fd)) break;
            if (sdr_win_wait_ready(fd, s, 1, deadline, has_deadline, pre_wseq) > 0) continue;
            break;
        }
        break;
    }
    (void)sdr_sock_release(fd);
    return out;
}

int32_t sdr_net_udp_send(int64_t fd, const void *buf, int32_t len)
{
    if (buf == NULL || len < 0) return -1;
    int user_nb = 0;
    SOCKET s = sdr_sock_acquire_ex(fd, NULL, NULL, &user_nb);
    if (s == INVALID_SOCKET) return -1;

    int32_t tms = sdr_win_sock_get_timeout_ms(fd, 1);
    int has_deadline = (tms > 0);
    ULONGLONG deadline = has_deadline ? (GetTickCount64() + (ULONGLONG)tms) : 0ULL;
    int32_t out = -1;
    for (;;) {
        uint64_t pre_wseq = 0ULL;
        if (!sdr_win_sock_begin_write_attempt(fd, &pre_wseq)) break;
        int n = send(s, (const char *)buf, len, 0);
        if (n >= 0) { sdr_win_note_write_progress(fd); out = (int32_t)n; break; }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            if (user_nb || sdr_win_sock_is_closing(fd)) break;
            if (sdr_win_wait_ready(fd, s, 1, deadline, has_deadline, pre_wseq) > 0) continue;
            break;
        }
        break;
    }
    (void)sdr_sock_release(fd);
    return out;
}

/* ---- Windows Bounded Async DNS Resolver Pool ---- */

static volatile LONG _win_dns_delay_active = 0;
static char _win_dns_delay_host[128] = {0};
static int32_t _win_dns_delay_ms = 0;

void sdr_net_test_set_dns_delay(const char *host, int32_t delay_ms)
{
    AcquireSRWLockExclusive(&g_win_tab_mu);
    if (host == NULL || host[0] == '\0' || delay_ms <= 0) {
        _win_dns_delay_host[0] = '\0';
        _win_dns_delay_ms = 0;
        InterlockedExchange(&_win_dns_delay_active, 0);
    } else {
        snprintf(_win_dns_delay_host, sizeof(_win_dns_delay_host), "%s", host);
        _win_dns_delay_ms = delay_ms;
        InterlockedExchange(&_win_dns_delay_active, 1);
    }
    ReleaseSRWLockExclusive(&g_win_tab_mu);
}

static int32_t sdr_win_get_dns_test_delay(const char *host)
{
    if (InterlockedCompareExchange(&_win_dns_delay_active, 0, 0) == 0) return 0;
    int32_t ms = 0;
    AcquireSRWLockShared(&g_win_tab_mu);
    if (_win_dns_delay_host[0] != '\0' && strcmp(_win_dns_delay_host, host) == 0) {
        ms = _win_dns_delay_ms;
    }
    ReleaseSRWLockShared(&g_win_tab_mu);
    return ms;
}

void *sdr_net_resolve_numeric_iter(const char *host, int32_t port, int32_t is_udp)
{
    if (host == NULL || host[0] == '\0' || port < 0 || port > 65535) return NULL;
    if (!sdr_ensure_wsa()) return NULL;
    /* Do not bypass injected test DNS delay */
    if (sdr_win_get_dns_test_delay(host) > 0) return NULL;
    /* Fast-path test pair hook (TCP only) */
    if (!is_udp && InterlockedCompareExchange(&_win_test_pair_active, 0, 0) != 0) {
        int match = 0;
        AcquireSRWLockShared(&g_win_tab_mu);
        if (_win_test_pair_host[0] != '\0' && strcmp(_win_test_pair_host, host) == 0) match = 1;
        ReleaseSRWLockShared(&g_win_tab_mu);
        if (match && port > 0) return (void *)sdr_win_resolve_connect_iter(host, port);
    }
    struct sockaddr_storage ss;
    int sslen = 0;
    if (!sdr_win_parse_ip_sockaddr(host, port, &ss, &sslen)) return NULL;
    sdr_win_connect_iter_t *it = (sdr_win_connect_iter_t *)calloc(1, sizeof(*it));
    if (it == NULL) return NULL;
    it->cands = (sdr_win_addr_cand_t *)calloc(1, sizeof(*it->cands));
    if (it->cands == NULL) { free(it); return NULL; }
    memcpy(&it->cands[0].addr, &ss, (size_t)sslen);
    it->cands[0].addrlen = sslen;
    it->cands[0].family = ss.ss_family;
    it->cands[0].socktype = is_udp ? SOCK_DGRAM : SOCK_STREAM;
    it->cands[0].protocol = is_udp ? IPPROTO_UDP : IPPROTO_TCP;
    it->count = 1;
    it->next_idx = 0;
    it->last_err = WSAECONNREFUSED;
    return (void *)it;
}

static sdr_win_connect_iter_t *sdr_win_resolve_connect_iter_ex(const char *host, int32_t port, int32_t is_udp)
{
    if (host == NULL || host[0] == '\0' || port < 0 || port > 65535) return NULL;
    if (!sdr_ensure_wsa()) return NULL;
    if (!is_udp && port > 0 && InterlockedCompareExchange(&_win_test_pair_active, 0, 0) != 0) {
        int match = 0;
        AcquireSRWLockShared(&g_win_tab_mu);
        if (_win_test_pair_host[0] != '\0' && strcmp(_win_test_pair_host, host) == 0) match = 1;
        ReleaseSRWLockShared(&g_win_tab_mu);
        if (match) return sdr_win_resolve_connect_iter(host, port);
    }
    /* Synthetic test host with delay resolves to loopback */
    if (sdr_win_get_dns_test_delay(host) > 0 && strcmp(host, "slow-dns.test") == 0) {
        struct sockaddr_in sa;
        memset(&sa, 0, sizeof(sa));
        sa.sin_family = AF_INET;
        sa.sin_port = htons((uint16_t)port);
        sa.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        sdr_win_connect_iter_t *it = (sdr_win_connect_iter_t *)calloc(1, sizeof(*it));
        if (it == NULL) return NULL;
        it->cands = (sdr_win_addr_cand_t *)calloc(1, sizeof(*it->cands));
        if (it->cands == NULL) { free(it); return NULL; }
        memcpy(&it->cands[0].addr, &sa, sizeof(sa));
        it->cands[0].addrlen = (int)sizeof(sa);
        it->cands[0].family = AF_INET;
        it->cands[0].socktype = is_udp ? SOCK_DGRAM : SOCK_STREAM;
        it->cands[0].protocol = is_udp ? IPPROTO_UDP : IPPROTO_TCP;
        it->count = 1;
        it->next_idx = 0;
        it->last_err = WSAECONNREFUSED;
        return it;
    }

    char port_str[16];
    const char *serv = NULL;
    if (port > 0) {
        snprintf(port_str, sizeof(port_str), "%d", port);
        serv = port_str;
    }

    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = is_udp ? SOCK_DGRAM : SOCK_STREAM;

    struct addrinfo *res = NULL;
    if (getaddrinfo(host, serv, &hints, &res) != 0 || res == NULL) {
        return NULL;
    }

    uint32_t cnt = 0;
    for (struct addrinfo *p = res; p != NULL; p = p->ai_next) {
        if ((p->ai_family == AF_INET || p->ai_family == AF_INET6)
            && p->ai_addr != NULL && p->ai_addrlen > 0
            && p->ai_addrlen <= sizeof(struct sockaddr_storage)) {
            cnt++;
        }
    }
    if (cnt == 0) { freeaddrinfo(res); return NULL; }
    sdr_win_connect_iter_t *it = (sdr_win_connect_iter_t *)calloc(1, sizeof(*it));
    if (it == NULL) { freeaddrinfo(res); return NULL; }
    it->cands = (sdr_win_addr_cand_t *)calloc(cnt, sizeof(*it->cands));
    if (it->cands == NULL) { free(it); freeaddrinfo(res); return NULL; }
    uint32_t idx = 0;
    /* Place IPv4 first, then IPv6 for deterministic dual-stack fallback */
    for (int pass = 0; pass < 2; pass++) {
        int want_fam = (pass == 0) ? AF_INET : AF_INET6;
        for (struct addrinfo *p = res; p != NULL; p = p->ai_next) {
            if (p->ai_family == want_fam
                && p->ai_addr != NULL && p->ai_addrlen > 0
                && p->ai_addrlen <= sizeof(struct sockaddr_storage)) {
                memcpy(&it->cands[idx].addr, p->ai_addr, p->ai_addrlen);
                it->cands[idx].addrlen = (int)p->ai_addrlen;
                it->cands[idx].family = p->ai_family;
                it->cands[idx].socktype = p->ai_socktype;
                it->cands[idx].protocol = p->ai_protocol;
                idx++;
            }
        }
    }
    freeaddrinfo(res);
    it->count = idx;
    it->next_idx = 0;
    it->last_err = WSAECONNREFUSED;
    return it;
}

int32_t sdr_net_connect_iter_count(void *iter_raw)
{
    sdr_win_connect_iter_t *it = (sdr_win_connect_iter_t *)iter_raw;
    return (it == NULL) ? 0 : (int32_t)it->count;
}

int32_t sdr_net_connect_iter_addr_str(void *iter_raw, int32_t idx, char *out_buf, int32_t cap)
{
    sdr_win_connect_iter_t *it = (sdr_win_connect_iter_t *)iter_raw;
    if (it == NULL || idx < 0 || (uint32_t)idx >= it->count || out_buf == NULL || cap <= 0) return -1;
    int32_t hlen = 0;
    sdr_win_format_sockaddr(&it->cands[idx].addr, out_buf, cap, &hlen, NULL);
    return hlen;
}

void *sdr_net_resolve_host_iter_sync(const char *host)
{
    return (void *)sdr_win_resolve_connect_iter_ex(host, 0, 0);
}

void *sdr_net_resolve_udp_iter_sync(const char *host, int32_t port)
{
    return (void *)sdr_win_resolve_connect_iter_ex(host, port, 1);
}

int64_t sdr_net_tcp_connect_timeout(const char *host, int32_t port, int32_t timeout_ms)
{
    if (timeout_ms <= 0) return sdr_net_tcp_connect(host, port);
    ULONGLONG deadline = GetTickCount64() + (ULONGLONG)timeout_ms;
    sdr_win_connect_iter_t *it = sdr_win_resolve_connect_iter_ex(host, port, 0);
    if (it == NULL) return -1;
    if (GetTickCount64() >= deadline) {
        sdr_net_tcp_connect_iter_close(it);
        return (int64_t)SDR_IO_TIMED_OUT;
    }

    int64_t res = (int64_t)SDR_IO_ERR_GENERIC;
    for (uint32_t i = 0; i < it->count; i++) {
        ULONGLONG now = GetTickCount64();
        if (now >= deadline) { res = (int64_t)SDR_IO_TIMED_OUT; break; }
        sdr_win_addr_cand_t *c = &it->cands[i];
        SOCKET cand = socket(c->family, c->socktype, c->protocol);
        if (cand == INVALID_SOCKET) continue;
        (void)SetHandleInformation((HANDLE)cand, HANDLE_FLAG_INHERIT, 0);
        u_long nb = 1u;
        if (ioctlsocket(cand, FIONBIO, &nb) != 0) { closesocket(cand); continue; }
        sdr_configure_socket(cand);
        if (connect(cand, (const struct sockaddr *)&c->addr, c->addrlen) == 0) {
            int64_t tok = sdr_sock_alloc_fd_full(cand, WSA_INVALID_EVENT, WSA_INVALID_EVENT, 0, 0);
            if (tok > 0) { res = tok; break; }
            closesocket(cand);
            continue;
        }
        int err = WSAGetLastError();
        if (err != WSAEWOULDBLOCK && err != WSAEINPROGRESS) {
            closesocket(cand);
            res = (int64_t)sdr_io_err_from_wsa(err);
            continue;
        }
        ULONGLONG rem_ms = (deadline > GetTickCount64()) ? (deadline - GetTickCount64()) : 0ULL;
        fd_set wfds, efds;
        FD_ZERO(&wfds); FD_ZERO(&efds);
        FD_SET(cand, &wfds); FD_SET(cand, &efds);
        struct timeval tv;
        tv.tv_sec = (long)(rem_ms / 1000ULL);
        tv.tv_usec = (long)((rem_ms % 1000ULL) * 1000ULL);
        int sr = select(0, NULL, &wfds, &efds, &tv);
        if (sr <= 0) {
            closesocket(cand);
            res = (sr == 0) ? (int64_t)SDR_IO_TIMED_OUT : (int64_t)SDR_IO_ERR_GENERIC;
            if (sr == 0) break;
            continue;
        }
        int so_err = 0;
        int slen = (int)sizeof(so_err);
        if (getsockopt(cand, SOL_SOCKET, SO_ERROR, (char *)&so_err, &slen) == 0 && so_err == 0) {
            int64_t tok = sdr_sock_alloc_fd_full(cand, WSA_INVALID_EVENT, WSA_INVALID_EVENT, 0, 0);
            if (tok > 0) { res = tok; break; }
        }
        closesocket(cand);
        res = (so_err != 0) ? (int64_t)sdr_io_err_from_wsa(so_err) : (int64_t)SDR_IO_CONN_REFUSED;
    }
    sdr_net_tcp_connect_iter_close(it);
    return res;
}

typedef struct sdr_win_dns_job {
    char *host;
    int32_t port;
    int32_t is_udp;
    volatile LONG cancelled;
    int in_queue;
    int refs;
    void *result_iter;
    sdr_dns_wake_fn wake_fn;
    void *wake_ctx;
    struct sdr_win_dns_job *next;
} sdr_win_dns_job_t;

#define SDR_DNS_MAX_WORKERS 8
#define SDR_DNS_MAX_QUEUE   1024
#define SDR_DNS_IDLE_MS     30000u

static SRWLOCK g_win_dns_mu = SRWLOCK_INIT;
static CONDITION_VARIABLE g_win_dns_cv = CONDITION_VARIABLE_INIT;
static sdr_win_dns_job_t *g_win_dns_head = NULL;
static sdr_win_dns_job_t *g_win_dns_tail = NULL;
static int g_win_dns_qlen = 0;
static int g_win_dns_live_workers = 0;
static int g_win_dns_starting_workers = 0;
static int g_win_dns_idle = 0;
static volatile LONG g_win_dns_test_fail_spawns = 0;

void sdr_net_test_set_dns_fail_spawn(int32_t count)
{
    InterlockedExchange(&g_win_dns_test_fail_spawns, (LONG)(count > 0 ? count : 0));
}

static int sdr_win_dns_consume_fail_spawn(void)
{
    LONG cur = InterlockedCompareExchange(&g_win_dns_test_fail_spawns, 0, 0);
    while (cur > 0) {
        LONG prev = InterlockedCompareExchange(&g_win_dns_test_fail_spawns, cur - 1, cur);
        if (prev == cur) return 1;
        cur = prev;
    }
    return 0;
}

static void sdr_win_dns_job_unref(sdr_win_dns_job_t *job)
{
    void *iter_to_free = NULL;
    int free_job = 0;
    AcquireSRWLockExclusive(&g_win_dns_mu);
    job->refs--;
    if (job->refs <= 0) {
        iter_to_free = job->result_iter;
        job->result_iter = NULL;
        free_job = 1;
    }
    ReleaseSRWLockExclusive(&g_win_dns_mu);
    if (iter_to_free != NULL) sdr_net_tcp_connect_iter_close(iter_to_free);
    if (free_job) {
        free(job->host);
        free(job);
    }
}

static DWORD WINAPI sdr_win_dns_worker_main(LPVOID arg)
{
    (void)arg;
    AcquireSRWLockExclusive(&g_win_dns_mu);
    g_win_dns_starting_workers--;
    g_win_dns_live_workers++;
    ReleaseSRWLockExclusive(&g_win_dns_mu);
    for (;;) {
        AcquireSRWLockExclusive(&g_win_dns_mu);
        while (g_win_dns_head == NULL) {
            g_win_dns_idle++;
            BOOL ok = SleepConditionVariableSRW(&g_win_dns_cv, &g_win_dns_mu, SDR_DNS_IDLE_MS, 0);
            g_win_dns_idle--;
            if (!ok && GetLastError() == ERROR_TIMEOUT && g_win_dns_head == NULL) {
                g_win_dns_live_workers--;
                ReleaseSRWLockExclusive(&g_win_dns_mu);
                return 0;
            }
        }
        sdr_win_dns_job_t *job = g_win_dns_head;
        g_win_dns_head = job->next;
        if (g_win_dns_head == NULL) g_win_dns_tail = NULL;
        job->next = NULL;
        job->in_queue = 0;
        if (g_win_dns_qlen > 0) g_win_dns_qlen--;
        ReleaseSRWLockExclusive(&g_win_dns_mu);

        void *iter = NULL;
        if (InterlockedCompareExchange(&job->cancelled, 0, 0) == 0) {
            int32_t delay_ms = sdr_win_get_dns_test_delay(job->host);
            if (delay_ms > 0) {
                ULONGLONG end_t = GetTickCount64() + (ULONGLONG)delay_ms;
                while (InterlockedCompareExchange(&job->cancelled, 0, 0) == 0) {
                    ULONGLONG now = GetTickCount64();
                    if (now >= end_t) break;
                    DWORD sl = (DWORD)((end_t - now > 10ULL) ? 10ULL : (end_t - now));
                    Sleep(sl);
                }
            }
            if (InterlockedCompareExchange(&job->cancelled, 0, 0) == 0) {
                iter = (void *)sdr_win_resolve_connect_iter_ex(job->host, job->port, job->is_udp);
            }
        }

        int caller_cancelled = 0;
        AcquireSRWLockExclusive(&g_win_dns_mu);
        if (InterlockedCompareExchange(&job->cancelled, 0, 0) != 0) {
            caller_cancelled = 1;
        } else {
            job->result_iter = iter;
        }
        ReleaseSRWLockExclusive(&g_win_dns_mu);

        if (caller_cancelled && iter != NULL) {
            sdr_net_tcp_connect_iter_close(iter);
        }
        if (job->wake_fn != NULL) {
            job->wake_fn(job->wake_ctx);
        }
        sdr_win_dns_job_unref(job);
    }
}

void *sdr_net_dns_submit(const char *host, int32_t port, int32_t is_udp, sdr_dns_wake_fn wake_fn, void *wake_ctx)
{
    if (host == NULL || host[0] == '\0' || port < 0 || port > 65535) return NULL;
    sdr_win_dns_job_t *job = (sdr_win_dns_job_t *)calloc(1, sizeof(*job));
    if (job == NULL) return NULL;
    size_t hlen = strlen(host);
    job->host = (char *)malloc(hlen + 1u);
    if (job->host == NULL) { free(job); return NULL; }
    memcpy(job->host, host, hlen + 1u);
    job->port = port;
    job->is_udp = is_udp;
    job->refs = 2; /* caller + worker */
    job->wake_fn = wake_fn;
    job->wake_ctx = wake_ctx;

    int need_spawn = 0;
    int queue_full = 0;
    AcquireSRWLockExclusive(&g_win_dns_mu);
    if (g_win_dns_qlen >= SDR_DNS_MAX_QUEUE) {
        queue_full = 1;
    } else {
        job->in_queue = 1;
        if (g_win_dns_tail != NULL) g_win_dns_tail->next = job;
        else g_win_dns_head = job;
        g_win_dns_tail = job;
        g_win_dns_qlen++;
        if (g_win_dns_idle > 0) {
            WakeConditionVariable(&g_win_dns_cv);
        } else if ((g_win_dns_live_workers + g_win_dns_starting_workers) < SDR_DNS_MAX_WORKERS) {
            g_win_dns_starting_workers++;
            need_spawn = 1;
        }
    }
    ReleaseSRWLockExclusive(&g_win_dns_mu);

    if (queue_full) {
        free(job->host);
        free(job);
        return NULL;
    }

    if (need_spawn) {
        HANDLE th = sdr_win_dns_consume_fail_spawn()
            ? NULL
            : CreateThread(NULL, 0, sdr_win_dns_worker_main, NULL, 0, NULL);
        if (th != NULL) {
            /* Worker atomically transitions starting_workers -> live_workers on entry */
            CloseHandle(th);
        } else {
            sdr_win_dns_job_t *orphaned = NULL;
            AcquireSRWLockExclusive(&g_win_dns_mu);
            g_win_dns_starting_workers--;
            if (g_win_dns_live_workers == 0 && g_win_dns_starting_workers == 0) {
                orphaned = g_win_dns_head;
                g_win_dns_head = NULL;
                g_win_dns_tail = NULL;
                g_win_dns_qlen = 0;
                for (sdr_win_dns_job_t *cur = orphaned; cur != NULL; cur = cur->next) {
                    cur->in_queue = 0;
                }
            }
            ReleaseSRWLockExclusive(&g_win_dns_mu);
            while (orphaned != NULL) {
                sdr_win_dns_job_t *nxt = orphaned->next;
                orphaned->next = NULL;
                if (orphaned->wake_fn != NULL) {
                    orphaned->wake_fn(orphaned->wake_ctx);
                }
                sdr_win_dns_job_unref(orphaned);
                orphaned = nxt;
            }
        }
    }
    return (void *)job;
}

void *sdr_net_dns_take_iter(void *job_raw)
{
    sdr_win_dns_job_t *job = (sdr_win_dns_job_t *)job_raw;
    if (job == NULL) return NULL;
    AcquireSRWLockExclusive(&g_win_dns_mu);
    void *it = job->result_iter;
    job->result_iter = NULL;
    ReleaseSRWLockExclusive(&g_win_dns_mu);
    return it;
}

void sdr_net_dns_release(void *job_raw)
{
    sdr_win_dns_job_t *job = (sdr_win_dns_job_t *)job_raw;
    if (job == NULL) return;
    InterlockedExchange(&job->cancelled, 1);
    int unlinked_from_queue = 0;
    sdr_dns_wake_fn wake_fn = NULL;
    void *wake_ctx = NULL;
    AcquireSRWLockExclusive(&g_win_dns_mu);
    if (job->in_queue) {
        sdr_win_dns_job_t **pp = &g_win_dns_head;
        sdr_win_dns_job_t *prev = NULL;
        while (*pp != NULL) {
            if (*pp == job) {
                *pp = job->next;
                if (g_win_dns_tail == job) g_win_dns_tail = prev;
                job->next = NULL;
                job->in_queue = 0;
                if (g_win_dns_qlen > 0) g_win_dns_qlen--;
                unlinked_from_queue = 1;
                wake_fn = job->wake_fn;
                wake_ctx = job->wake_ctx;
                break;
            }
            prev = *pp;
            pp = &(*pp)->next;
        }
    }
    ReleaseSRWLockExclusive(&g_win_dns_mu);
    if (unlinked_from_queue) {
        if (wake_fn != NULL) wake_fn(wake_ctx);
        sdr_win_dns_job_unref(job);
    }
    sdr_win_dns_job_unref(job);
}

#else /* !defined(_WIN32) */

#include "include/sdr_os_io.h"
#include "include/sdr_posix_internal.h"
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>

/* ---- POSIX TCP socket helpers (`sys.net`) with 62-bit chunked generational handle table ----
 *
 * Every managed `sys.net` socket (`TcpListener` / `TcpStream`) is represented by a positive
 * 62-bit generational token `(gen << 20) | idx` backed by a stable chunked slot table
 * (up to 1,048,576 simultaneous sockets across 4096 chunks of 256 slots, ~4.4 trillion
 * retirements per slot, O(1) free-list alloc/release — matching the Windows Winsock2 table).
 *
 * - All managed sockets remain permanently `O_NONBLOCK` at the OS kernel level so `tcpTryAccept` /
 *   `tcpTryRead` / `tcpTryWrite` NEVER block regardless of logical mode toggles.
 * - Every operation (`accept`, `read`, `peek`, `write`, `try*`, `set*`, `shutdown`, `takeError`,
 *   and `sys.poll` registration/modification) pins the slot ref across the entire call (including
 *   waits and retries) and snapshots logical `nonblocking` mode on entry.
 * - `sdr_net_tcp_close` immediately rejects new acquires, signals listener wake pipes / stream
 *   `shutdown(SHUT_RDWR)`, and defers physical `close(fd)` until the last outstanding reference
 *   exits — eliminating concurrent close/fd-reuse races across all POSIX operations.
 */

#define SDR_POSIX_SOCK_FREE_NONE UINT32_MAX

typedef struct {
    uint32_t idx;
    uint32_t next_free;
    uint64_t gen;
    uint32_t refs;
    int in_use;
    int closing;
    int fd;
    int wake_r;
    int wake_w;
    int is_listener;
    int is_udp;
    int family;
    int nonblocking;
} sdr_posix_sock_slot_t;

static pthread_mutex_t g_posix_tab_mu = PTHREAD_MUTEX_INITIALIZER;
static sdr_posix_sock_slot_t **g_posix_chunks = NULL;
static uint32_t g_posix_chunks_cap = 0;
static uint32_t g_posix_num_chunks = 0;
static uint32_t g_posix_free_head = SDR_POSIX_SOCK_FREE_NONE;

static inline sdr_posix_sock_slot_t *sdr_posix_slot_by_idx_locked(uint32_t idx)
{
    uint32_t ci = idx >> SDR_NET_TOK_CHUNK_BITS;
    if (ci >= g_posix_num_chunks) return NULL;
    sdr_posix_sock_slot_t *chunk = g_posix_chunks[ci];
    if (chunk == NULL) return NULL;
    return &chunk[idx & (SDR_NET_TOK_CHUNK_SIZE - 1u)];
}

static int64_t sdr_posix_sock_alloc(int fd, int wake_r, int wake_w, int is_listener, int nonblocking)
{
    pthread_mutex_lock(&g_posix_tab_mu);
    sdr_posix_sock_slot_t *chosen = NULL;
    if (g_posix_free_head != SDR_POSIX_SOCK_FREE_NONE) {
        chosen = sdr_posix_slot_by_idx_locked(g_posix_free_head);
        if (chosen != NULL) {
            g_posix_free_head = chosen->next_free;
            chosen->next_free = SDR_POSIX_SOCK_FREE_NONE;
            if (chosen->gen == 0ULL) chosen->gen = 1ULL;
        }
    }
    if (chosen == NULL && g_posix_num_chunks < SDR_NET_TOK_MAX_CHUNKS) {
        if (g_posix_num_chunks >= g_posix_chunks_cap) {
            uint32_t new_cap = g_posix_chunks_cap ? g_posix_chunks_cap * 2u : 16u;
            if (new_cap > SDR_NET_TOK_MAX_CHUNKS) new_cap = SDR_NET_TOK_MAX_CHUNKS;
            sdr_posix_sock_slot_t **new_arr = (sdr_posix_sock_slot_t **)realloc(
                g_posix_chunks,
                (size_t)new_cap * sizeof(sdr_posix_sock_slot_t *)
            );
            if (new_arr != NULL) {
                g_posix_chunks = new_arr;
                g_posix_chunks_cap = new_cap;
            }
        }
        sdr_posix_sock_slot_t *chunk = (g_posix_num_chunks < g_posix_chunks_cap)
            ? (sdr_posix_sock_slot_t *)calloc(SDR_NET_TOK_CHUNK_SIZE, sizeof(sdr_posix_sock_slot_t))
            : NULL;
        if (chunk != NULL) {
            uint32_t ci = g_posix_num_chunks;
            uint32_t base = ci << SDR_NET_TOK_CHUNK_BITS;
            for (uint32_t j = 0; j < SDR_NET_TOK_CHUNK_SIZE; j++) {
                chunk[j].idx = base | j;
                chunk[j].gen = 1ULL;
                chunk[j].fd = -1;
                chunk[j].wake_r = -1;
                chunk[j].wake_w = -1;
                chunk[j].next_free = (j + 1u < SDR_NET_TOK_CHUNK_SIZE)
                    ? (base | (j + 1u))
                    : g_posix_free_head;
            }
            g_posix_chunks[ci] = chunk;
            g_posix_num_chunks = ci + 1u;
            chosen = &chunk[0];
            g_posix_free_head = (SDR_NET_TOK_CHUNK_SIZE > 1u) ? (base | 1u) : g_posix_free_head;
            chosen->next_free = SDR_POSIX_SOCK_FREE_NONE;
        }
    }
    int64_t tok = -1;
    if (chosen != NULL) {
        chosen->in_use = 1;
        __atomic_store_n(&chosen->closing, 0, __ATOMIC_RELEASE);
        chosen->refs = 1u;
        chosen->fd = fd;
        chosen->wake_r = wake_r;
        chosen->wake_w = wake_w;
        chosen->is_listener = is_listener;
        chosen->is_udp = 0;
        chosen->family = AF_INET;
        chosen->nonblocking = nonblocking ? 1 : 0;
        tok = sdr_net_tok_make(chosen->idx, chosen->gen);
    }
    pthread_mutex_unlock(&g_posix_tab_mu);
    return tok;
}

static sdr_posix_sock_slot_t *sdr_posix_sock_acquire(
    int64_t tok,
    int *out_fd,
    int *out_wake_r,
    int *out_user_nb
)
{
    if (out_fd != NULL) *out_fd = -1;
    if (out_wake_r != NULL) *out_wake_r = -1;
    if (out_user_nb != NULL) *out_user_nb = 0;
    if (!sdr_net_tok_is_canonical(tok)) return NULL;
    uint32_t idx = sdr_net_tok_idx(tok);
    uint64_t gen = sdr_net_tok_gen(tok);

    sdr_posix_sock_slot_t *res = NULL;
    pthread_mutex_lock(&g_posix_tab_mu);
    sdr_posix_sock_slot_t *slot = sdr_posix_slot_by_idx_locked(idx);
    if (slot != NULL && slot->in_use && slot->gen == gen
        && !__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE)) {
        slot->refs++;
        if (out_fd != NULL) *out_fd = slot->fd;
        if (out_wake_r != NULL) *out_wake_r = slot->wake_r;
        if (out_user_nb != NULL) *out_user_nb = slot->nonblocking;
        res = slot;
    }
    pthread_mutex_unlock(&g_posix_tab_mu);
    return res;
}

static int sdr_posix_sock_release(sdr_posix_sock_slot_t *slot)
{
    if (slot == NULL) return 0;
    int fd_to_close = -1;
    int wr_to_close = -1;
    int ww_to_close = -1;
    pthread_mutex_lock(&g_posix_tab_mu);
    if (slot->refs > 0u) slot->refs--;
    if (slot->refs == 0u && __atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) {
        fd_to_close = slot->fd;
        wr_to_close = slot->wake_r;
        ww_to_close = slot->wake_w;
        slot->fd = -1;
        slot->wake_r = -1;
        slot->wake_w = -1;
        slot->is_listener = 0;
        slot->is_udp = 0;
        slot->family = AF_INET;
        slot->nonblocking = 0;
        slot->gen = sdr_net_tok_next_gen(slot->gen);
        slot->in_use = 0;
        __atomic_store_n(&slot->closing, 0, __ATOMIC_RELEASE);
        slot->next_free = g_posix_free_head;
        g_posix_free_head = slot->idx;
    }
    pthread_mutex_unlock(&g_posix_tab_mu);
    if (ww_to_close >= 0) (void)close(ww_to_close);
    if (wr_to_close >= 0) (void)close(wr_to_close);
    if (fd_to_close >= 0) return close(fd_to_close);
    return 0;
}

/* ---- Internal bridge exported for `sdr_os_poll.c` on POSIX ---- */

int sdr_net_posix_acquire_fd(int64_t tok)
{
    int fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, NULL);
    return (slot != NULL) ? fd : -1;
}

void sdr_net_posix_release_fd(int64_t tok)
{
    if (!sdr_net_tok_is_canonical(tok)) return;
    uint32_t idx = sdr_net_tok_idx(tok);
    uint64_t gen = sdr_net_tok_gen(tok);

    int fd_to_close = -1;
    int wr_to_close = -1;
    int ww_to_close = -1;
    pthread_mutex_lock(&g_posix_tab_mu);
    sdr_posix_sock_slot_t *slot = sdr_posix_slot_by_idx_locked(idx);
    if (slot != NULL && slot->in_use && slot->gen == gen && slot->refs > 0u) {
        slot->refs--;
        if (slot->refs == 0u && __atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) {
            fd_to_close = slot->fd;
            wr_to_close = slot->wake_r;
            ww_to_close = slot->wake_w;
            slot->fd = -1;
            slot->wake_r = -1;
            slot->wake_w = -1;
            slot->is_listener = 0;
            slot->is_udp = 0;
            slot->family = AF_INET;
            slot->nonblocking = 0;
            slot->gen = sdr_net_tok_next_gen(slot->gen);
            slot->in_use = 0;
            __atomic_store_n(&slot->closing, 0, __ATOMIC_RELEASE);
            slot->next_free = g_posix_free_head;
            g_posix_free_head = slot->idx;
        }
    }
    pthread_mutex_unlock(&g_posix_tab_mu);
    if (ww_to_close >= 0) (void)close(ww_to_close);
    if (wr_to_close >= 0) (void)close(wr_to_close);
    if (fd_to_close >= 0) (void)close(fd_to_close);
}

static int64_t sdr_net_mono_now_ms(void)
{
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
    return (int64_t)ts.tv_sec * 1000LL + (int64_t)(ts.tv_nsec / 1000000L);
}

static int sdr_posix_get_timeout_ms(int fd, int optname)
{
    if (optname == 0) return -1;
    struct timeval tv;
    socklen_t len = sizeof(tv);
    memset(&tv, 0, sizeof(tv));
    if (getsockopt(fd, SOL_SOCKET, optname, &tv, &len) != 0) return -1;
    if (tv.tv_sec <= 0 && tv.tv_usec <= 0) return -1;
    int64_t ms = (int64_t)tv.tv_sec * 1000LL + (int64_t)((tv.tv_usec + 999) / 1000);
    if (ms <= 0) ms = 1;
    if (ms > (int64_t)INT_MAX) ms = INT_MAX;
    return (int)ms;
}

static int sdr_posix_wait_fd(
    sdr_posix_sock_slot_t *slot,
    int fd,
    short events,
    int has_deadline,
    int64_t deadline
)
{
    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) return -1;
        int wait_ms = -1;
        if (has_deadline) {
            int64_t rem = deadline - sdr_net_mono_now_ms();
            if (rem <= 0) return 0;
            wait_ms = (rem > (int64_t)INT_MAX) ? INT_MAX : (int)rem;
        }
        struct pollfd pfd;
        pfd.fd = fd;
        pfd.events = events;
        pfd.revents = 0;
        int r = poll(&pfd, 1, wait_ms);
        if (r > 0) {
            if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) return -1;
            return 1;
        }
        if (r == 0) return 0;
        if (errno == EINTR) {
            if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) return -1;
            if (has_deadline && sdr_net_mono_now_ms() >= deadline) return 0;
            continue;
        }
        return -1;
    }
}

static void sdr_set_cloexec(int fd)
{
    int flags = fcntl(fd, F_GETFD);
    if (flags >= 0) {
        (void)fcntl(fd, F_SETFD, flags | FD_CLOEXEC);
    }
}

static int32_t sdr_set_nonblocking_fd(int fd, int enabled)
{
    if (fd < 0) return SDR_IO_CLOSED;
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags < 0) return sdr_io_err_from_errno(errno);
    int nflags = enabled ? (flags | O_NONBLOCK) : (flags & ~O_NONBLOCK);
    if (nflags != flags && fcntl(fd, F_SETFL, nflags) != 0) {
        return sdr_io_err_from_errno(errno);
    }
    return SDR_IO_OK;
}

static void sdr_configure_socket(int fd)
{
    sdr_set_cloexec(fd);
    int one = 1;
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
#ifdef SO_NOSIGPIPE
    setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
#endif
}

int64_t sdr_net_tcp_listen(const char *host, int32_t port, int32_t backlog)
{
    if (port < 0 || port > 65535) return -1;
    int sock_type = SOCK_STREAM;
#ifdef SOCK_CLOEXEC
    sock_type |= SOCK_CLOEXEC;
#endif
#ifdef SOCK_NONBLOCK
    sock_type |= SOCK_NONBLOCK;
#endif
    int fd = socket(AF_INET, sock_type, 0);
    if (fd < 0) return -1;
    sdr_set_cloexec(fd);
#ifndef SOCK_NONBLOCK
    if (sdr_set_nonblocking_fd(fd, 1) != SDR_IO_OK) {
        close(fd);
        return -1;
    }
#endif

    int one = 1;
    setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
#ifdef SO_NOSIGPIPE
    setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
#endif

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_port = htons((uint16_t)port);
    if (host == NULL || host[0] == '\0' || strcmp(host, "0.0.0.0") == 0) {
        addr.sin_addr.s_addr = htonl(INADDR_ANY);
    } else if (inet_pton(AF_INET, host, &addr.sin_addr) != 1) {
        close(fd);
        return -1;
    }

    if (bind(fd, (struct sockaddr *)&addr, sizeof(addr)) != 0) {
        close(fd);
        return -1;
    }
    int q = (backlog > 0) ? backlog : 128;
    if (listen(fd, q) != 0) {
        close(fd);
        return -1;
    }
    int pfd[2] = { -1, -1 };
    if (pipe(pfd) != 0) {
        close(fd);
        return -1;
    }
    sdr_set_cloexec(pfd[0]);
    sdr_set_cloexec(pfd[1]);
    (void)sdr_set_nonblocking_fd(pfd[0], 1);
    (void)sdr_set_nonblocking_fd(pfd[1], 1);

    int64_t tok = sdr_posix_sock_alloc(fd, pfd[0], pfd[1], 1, 0);
    if (tok < 0) {
        close(pfd[0]);
        close(pfd[1]);
        close(fd);
        return -1;
    }
    return tok;
}

int32_t sdr_net_tcp_local_port(int64_t tok)
{
    int fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, NULL);
    if (slot == NULL || fd < 0) return -1;
    struct sockaddr_in addr;
    socklen_t len = sizeof(addr);
    memset(&addr, 0, sizeof(addr));
    int rc = getsockname(fd, (struct sockaddr *)&addr, &len);
    (void)sdr_posix_sock_release(slot);
    if (rc != 0) return -1;
    return (int32_t)ntohs(addr.sin_port);
}

int64_t sdr_net_tcp_accept(int64_t listen_tok)
{
    int listen_fd = -1;
    int wake_r = -1;
    int user_nb = 0;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(listen_tok, &listen_fd, &wake_r, &user_nb);
    if (slot == NULL || listen_fd < 0 || wake_r < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return -1;
    }

    int tms = -1;
    int tms_loaded = 0;
    int has_deadline = 0;
    int64_t deadline = 0;
    int64_t res = -1;

    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) {
            break;
        }
#if defined(__linux__) && defined(SOCK_CLOEXEC) && defined(SOCK_NONBLOCK)
        int client = accept4(listen_fd, NULL, NULL, SOCK_CLOEXEC | SOCK_NONBLOCK);
#elif defined(__linux__) && defined(SOCK_CLOEXEC)
        int client = accept4(listen_fd, NULL, NULL, SOCK_CLOEXEC);
#else
        int client = accept(listen_fd, NULL, NULL);
#endif
        if (client >= 0) {
            if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) {
                close(client);
                break;
            }
            sdr_configure_socket(client);
#if !(defined(__linux__) && defined(SOCK_CLOEXEC) && defined(SOCK_NONBLOCK))
            if (sdr_set_nonblocking_fd(client, 1) != SDR_IO_OK) {
                close(client);
                break;
            }
#endif
            res = sdr_posix_sock_alloc(client, -1, -1, 0, 0);
            if (res < 0) close(client);
            break;
        }
        int err = errno;
        if (err == EINTR) continue;
        if (err == EAGAIN || err == EWOULDBLOCK) {
            if (user_nb || __atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) {
                break;
            }
            if (!tms_loaded) {
                tms = sdr_posix_get_timeout_ms(listen_fd, SO_RCVTIMEO);
                has_deadline = (tms > 0);
                if (has_deadline) deadline = sdr_net_mono_now_ms() + (int64_t)tms;
                tms_loaded = 1;
            }
            int wait_ms = -1;
            if (has_deadline) {
                int64_t rem = deadline - sdr_net_mono_now_ms();
                if (rem <= 0) break;
                wait_ms = (rem > (int64_t)INT_MAX) ? INT_MAX : (int)rem;
            }
            struct pollfd pfds[2];
            pfds[0].fd = listen_fd;
            pfds[0].events = POLLIN;
            pfds[0].revents = 0;
            pfds[1].fd = wake_r;
            pfds[1].events = POLLIN;
            pfds[1].revents = 0;
            int r = poll(pfds, 2, wait_ms);
            if (r < 0) {
                if (errno == EINTR) continue;
                break;
            }
            if (r == 0) break;
            if (pfds[1].revents != 0 || __atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) {
                break;
            }
            if ((pfds[0].revents & (POLLNVAL | POLLERR | POLLHUP)) != 0) {
                break;
            }
            continue;
        }
        break;
    }

    (void)sdr_posix_sock_release(slot);
    return res;
}

typedef struct {
    struct sockaddr_storage addr;
    socklen_t addrlen;
    int family;
    int socktype;
    int protocol;
} sdr_posix_addr_cand_t;

typedef struct {
    sdr_posix_addr_cand_t *cands;
    uint32_t count;
    uint32_t next_idx;
    int last_err;
} sdr_posix_connect_iter_t;

static int32_t _posix_test_pair_active = 0;
static char _posix_test_pair_host[128] = {0};
static int32_t _posix_test_pair_p1 = 0;
static int32_t _posix_test_pair_p2 = 0;

void sdr_net_test_set_connect_pair(const char *host, int32_t port1, int32_t port2)
{
    pthread_mutex_lock(&g_posix_tab_mu);
    if (host == NULL || host[0] == '\0') {
        _posix_test_pair_host[0] = '\0';
        _posix_test_pair_p1 = 0;
        _posix_test_pair_p2 = 0;
        __atomic_store_n(&_posix_test_pair_active, 0, __ATOMIC_RELEASE);
    } else {
        snprintf(_posix_test_pair_host, sizeof(_posix_test_pair_host), "%s", host);
        _posix_test_pair_p1 = port1;
        _posix_test_pair_p2 = port2;
        __atomic_store_n(&_posix_test_pair_active, 1, __ATOMIC_RELEASE);
    }
    pthread_mutex_unlock(&g_posix_tab_mu);
}

static sdr_posix_connect_iter_t *sdr_posix_resolve_connect_iter(const char *host, int32_t port)
{
    if (host == NULL || port <= 0 || port > 65535) return NULL;

    int32_t tp1 = 0, tp2 = 0;
    int use_pair = 0;
    if (__atomic_load_n(&_posix_test_pair_active, __ATOMIC_ACQUIRE) != 0) {
        pthread_mutex_lock(&g_posix_tab_mu);
        if (_posix_test_pair_host[0] != '\0' && strcmp(_posix_test_pair_host, host) == 0) {
            tp1 = _posix_test_pair_p1;
            tp2 = _posix_test_pair_p2;
            use_pair = 1;
        }
        pthread_mutex_unlock(&g_posix_tab_mu);
    }

    if (use_pair) {
        sdr_posix_connect_iter_t *it = (sdr_posix_connect_iter_t *)calloc(1, sizeof(*it));
        if (it == NULL) return NULL;
        it->cands = (sdr_posix_addr_cand_t *)calloc(2, sizeof(*it->cands));
        if (it->cands == NULL) { free(it); return NULL; }
        int32_t ports[2] = { tp1, tp2 };
        for (int i = 0; i < 2; i++) {
            struct sockaddr_in sa;
            memset(&sa, 0, sizeof(sa));
            sa.sin_family = AF_INET;
            sa.sin_port = htons((uint16_t)ports[i]);
            sa.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
            memcpy(&it->cands[i].addr, &sa, sizeof(sa));
            it->cands[i].addrlen = (socklen_t)sizeof(sa);
            it->cands[i].family = AF_INET;
            it->cands[i].socktype = SOCK_STREAM;
            it->cands[i].protocol = IPPROTO_TCP;
        }
        it->count = 2;
        it->next_idx = 0;
        it->last_err = ECONNREFUSED;
        return it;
    }

    char port_str[16];
    snprintf(port_str, sizeof(port_str), "%d", port);

    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_INET;
    hints.ai_socktype = SOCK_STREAM;

    struct addrinfo *res = NULL;
    if (getaddrinfo(host, port_str, &hints, &res) != 0 || res == NULL) {
        return NULL;
    }

    uint32_t cnt = 0;
    for (struct addrinfo *p = res; p != NULL; p = p->ai_next) {
        if (p->ai_addr != NULL && p->ai_addrlen > 0 && p->ai_addrlen <= sizeof(struct sockaddr_storage)) {
            cnt++;
        }
    }
    if (cnt == 0) {
        freeaddrinfo(res);
        return NULL;
    }
    sdr_posix_connect_iter_t *it = (sdr_posix_connect_iter_t *)calloc(1, sizeof(*it));
    if (it == NULL) {
        freeaddrinfo(res);
        return NULL;
    }
    it->cands = (sdr_posix_addr_cand_t *)calloc(cnt, sizeof(*it->cands));
    if (it->cands == NULL) {
        free(it);
        freeaddrinfo(res);
        return NULL;
    }
    uint32_t idx = 0;
    for (struct addrinfo *p = res; p != NULL; p = p->ai_next) {
        if (p->ai_addr != NULL && p->ai_addrlen > 0 && p->ai_addrlen <= sizeof(struct sockaddr_storage)) {
            memcpy(&it->cands[idx].addr, p->ai_addr, p->ai_addrlen);
            it->cands[idx].addrlen = p->ai_addrlen;
            it->cands[idx].family = p->ai_family;
            it->cands[idx].socktype = p->ai_socktype;
            it->cands[idx].protocol = p->ai_protocol;
            idx++;
        }
    }
    freeaddrinfo(res);
    it->count = idx;
    it->next_idx = 0;
    it->last_err = ECONNREFUSED;
    return it;
}

void *sdr_net_tcp_connect_iter_open(const char *host, int32_t port)
{
    return (void *)sdr_posix_resolve_connect_iter(host, port);
}

int64_t sdr_net_tcp_connect_iter_next(void *iter_raw, int32_t logical_nonblocking, int32_t *out_in_progress)
{
    if (out_in_progress != NULL) *out_in_progress = 0;
    sdr_posix_connect_iter_t *it = (sdr_posix_connect_iter_t *)iter_raw;
    if (it == NULL) return (int64_t)SDR_IO_INVALID_ARG;
    while (it->next_idx < it->count) {
        sdr_posix_addr_cand_t *c = &it->cands[it->next_idx++];
        int sock_type = c->socktype;
#ifdef SOCK_CLOEXEC
        sock_type |= SOCK_CLOEXEC;
#endif
#ifdef SOCK_NONBLOCK
        sock_type |= SOCK_NONBLOCK;
#endif
        int cand = socket(c->family, sock_type, c->protocol);
        if (cand < 0) {
            it->last_err = errno;
            continue;
        }
        sdr_set_cloexec(cand);
        sdr_configure_socket(cand);
#ifndef SOCK_NONBLOCK
        if (sdr_set_nonblocking_fd(cand, 1) != SDR_IO_OK) {
            it->last_err = errno;
            close(cand);
            continue;
        }
#endif
        if (connect(cand, (const struct sockaddr *)&c->addr, c->addrlen) == 0) {
            int64_t tok = sdr_posix_sock_alloc(cand, -1, -1, 0, logical_nonblocking ? 1 : 0);
            if (tok < 0) {
                close(cand);
                return (int64_t)SDR_IO_ERR_GENERIC;
            }
            if (out_in_progress != NULL) *out_in_progress = 0;
            return tok;
        }
        int err = errno;
        if (err == EINPROGRESS) {
            int64_t tok = sdr_posix_sock_alloc(cand, -1, -1, 0, logical_nonblocking ? 1 : 0);
            if (tok < 0) {
                close(cand);
                return (int64_t)SDR_IO_ERR_GENERIC;
            }
            if (out_in_progress != NULL) *out_in_progress = 1;
            return tok;
        }
        it->last_err = err;
        close(cand);
    }
    if (it->last_err == EAGAIN) return (int64_t)SDR_IO_WOULDBLOCK;
    return (int64_t)sdr_io_err_from_errno(it->last_err);
}

void sdr_net_tcp_connect_iter_close(void *iter_raw)
{
    sdr_posix_connect_iter_t *it = (sdr_posix_connect_iter_t *)iter_raw;
    if (it == NULL) return;
    free(it->cands);
    free(it);
}

int64_t sdr_net_tcp_connect(const char *host, int32_t port)
{
    sdr_posix_connect_iter_t *it = sdr_posix_resolve_connect_iter(host, port);
    if (it == NULL) return -1;

    int fd = -1;
    for (uint32_t i = 0; i < it->count; i++) {
        sdr_posix_addr_cand_t *c = &it->cands[i];
        int sock_type = c->socktype;
#ifdef SOCK_CLOEXEC
        sock_type |= SOCK_CLOEXEC;
#endif
        int cand = socket(c->family, sock_type, c->protocol);
        if (cand < 0) continue;
        sdr_set_cloexec(cand);
        if (connect(cand, (const struct sockaddr *)&c->addr, c->addrlen) == 0) {
            sdr_configure_socket(cand);
            if (sdr_set_nonblocking_fd(cand, 1) != SDR_IO_OK) {
                close(cand);
                continue;
            }
            fd = cand;
            break;
        }
        close(cand);
    }
    sdr_net_tcp_connect_iter_close(it);
    if (fd < 0) return -1;
    int64_t tok = sdr_posix_sock_alloc(fd, -1, -1, 0, 0);
    if (tok < 0) close(fd);
    return tok;
}

static int32_t sdr_net_tcp_recv_flags(int64_t tok, void *buf, int32_t cap, int flags)
{
    if (buf == NULL || cap <= 0) return 0;
    int fd = -1;
    int user_nb = 0;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, &user_nb);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return -1;
    }

    int tms = -1;
    int tms_loaded = 0;
    int has_deadline = 0;
    int64_t deadline = 0;
    int32_t out = -1;

    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) break;
        ssize_t n = recv(fd, buf, (size_t)cap, flags);
        if (n >= 0) { out = (int32_t)n; break; }
        int err = errno;
        if (err == EINTR) {
            if (has_deadline && sdr_net_mono_now_ms() >= deadline) break;
            continue;
        }
        if (err == EAGAIN || err == EWOULDBLOCK) {
            if (user_nb || __atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) break;
            if (!tms_loaded) {
                tms = sdr_posix_get_timeout_ms(fd, SO_RCVTIMEO);
                has_deadline = (tms > 0);
                if (has_deadline) deadline = sdr_net_mono_now_ms() + (int64_t)tms;
                tms_loaded = 1;
            }
            if (has_deadline && sdr_net_mono_now_ms() >= deadline) break;
            if (sdr_posix_wait_fd(slot, fd, POLLIN, has_deadline, deadline) > 0) continue;
            break;
        }
        break;
    }

    (void)sdr_posix_sock_release(slot);
    return out;
}

int32_t sdr_net_tcp_read(int64_t tok, void *buf, int32_t cap)
{
    return sdr_net_tcp_recv_flags(tok, buf, cap, 0);
}

int32_t sdr_net_tcp_peek(int64_t tok, void *buf, int32_t cap)
{
    return sdr_net_tcp_recv_flags(tok, buf, cap, MSG_PEEK);
}

int32_t sdr_net_tcp_write(int64_t tok, const void *buf, int32_t len)
{
    if (buf == NULL || len <= 0) return 0;
    int fd = -1;
    int user_nb = 0;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, &user_nb);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return -1;
    }

    int flags = 0;
#ifdef MSG_NOSIGNAL
    flags = MSG_NOSIGNAL;
#endif
    int tms = -1;
    int tms_loaded = 0;
    int has_deadline = 0;
    int64_t deadline = 0;
    int32_t out = -1;

    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) break;
        ssize_t n = send(fd, buf, (size_t)len, flags);
        if (n >= 0) { out = (int32_t)n; break; }
        int err = errno;
        if (err == EINTR) {
            if (has_deadline && sdr_net_mono_now_ms() >= deadline) break;
            continue;
        }
        if (err == EAGAIN || err == EWOULDBLOCK) {
            if (user_nb || __atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) break;
            if (!tms_loaded) {
                tms = sdr_posix_get_timeout_ms(fd, SO_SNDTIMEO);
                has_deadline = (tms > 0);
                if (has_deadline) deadline = sdr_net_mono_now_ms() + (int64_t)tms;
                tms_loaded = 1;
            }
            if (has_deadline && sdr_net_mono_now_ms() >= deadline) break;
            if (sdr_posix_wait_fd(slot, fd, POLLOUT, has_deadline, deadline) > 0) continue;
            break;
        }
        break;
    }

    (void)sdr_posix_sock_release(slot);
    return out;
}

int32_t sdr_net_tcp_close(int64_t tok)
{
    if (!sdr_net_tok_is_canonical(tok)) return 0;
    uint32_t idx = sdr_net_tok_idx(tok);
    uint64_t gen = sdr_net_tok_gen(tok);

    sdr_posix_sock_slot_t *slot = NULL;
    int wake_w = -1;
    int fd_to_shut = -1;
    int is_listener = 0;
    int is_udp = 0;

    pthread_mutex_lock(&g_posix_tab_mu);
    sdr_posix_sock_slot_t *cand = sdr_posix_slot_by_idx_locked(idx);
    if (cand != NULL && cand->in_use && cand->gen == gen
        && !__atomic_load_n(&cand->closing, __ATOMIC_ACQUIRE)) {
        __atomic_store_n(&cand->closing, 1, __ATOMIC_RELEASE);
        wake_w = cand->wake_w;
        cand->wake_w = -1;
        fd_to_shut = cand->fd;
        is_listener = cand->is_listener;
        is_udp = cand->is_udp;
        /* Keep owner ref pinned across wake_w close / shutdown so physical close(fd) waits */
        slot = cand;
    }
    pthread_mutex_unlock(&g_posix_tab_mu);

    if (slot == NULL) return 0;
    sdr_net_fiber_close_fn close_hook = __atomic_load_n(&_sdr_net_fiber_close_hook, __ATOMIC_ACQUIRE);
    if (close_hook != NULL) {
        close_hook(SDR_POLL_SRC_NET_HANDLE, tok, -1);
    }
    if (wake_w >= 0) {
        /* Closing the write end of the listener/udp pipe broadcasts POLLHUP to all blocked waiters */
        (void)close(wake_w);
    }
    if (!is_listener && !is_udp && fd_to_shut >= 0) {
        /* Wake any thread blocked inside poll() on a connected stream socket */
        (void)shutdown(fd_to_shut, SHUT_RDWR);
    }
    /* Drop owner ref: defers physical close(fd) & close(wake_r) until all active operations exit */
    return (int32_t)sdr_posix_sock_release(slot);
}

static int32_t sdr_net_tcp_set_timeout_opt(int64_t tok, int optname, int32_t ms)
{
    int fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, NULL);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return -1;
    }
    struct timeval tv;
    if (ms <= 0) {
        tv.tv_sec = 0;
        tv.tv_usec = 0;
    } else {
        tv.tv_sec = (time_t)(ms / 1000);
        tv.tv_usec = (suseconds_t)((ms % 1000) * 1000);
    }
    int rc = setsockopt(fd, SOL_SOCKET, optname, &tv, sizeof(tv));
    (void)sdr_posix_sock_release(slot);
    return (rc == 0) ? 0 : -1;
}

int32_t sdr_net_tcp_set_read_timeout(int64_t tok, int32_t ms)
{
    return sdr_net_tcp_set_timeout_opt(tok, SO_RCVTIMEO, ms);
}

int32_t sdr_net_tcp_set_write_timeout(int64_t tok, int32_t ms)
{
    return sdr_net_tcp_set_timeout_opt(tok, SO_SNDTIMEO, ms);
}

int32_t sdr_net_tcp_set_nodelay(int64_t tok, int32_t enabled)
{
    int fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, NULL);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return -1;
    }
    int flag = enabled ? 1 : 0;
    int rc = setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &flag, sizeof(flag));
    (void)sdr_posix_sock_release(slot);
    return (rc == 0) ? 0 : -1;
}

int32_t sdr_net_tcp_shutdown(int64_t tok, int32_t how)
{
    int sd_how;
    if (how == 0) sd_how = SHUT_RD;
    else if (how == 1) sd_how = SHUT_WR;
    else if (how == 2) sd_how = SHUT_RDWR;
    else return -1;
    int fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, NULL);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return -1;
    }
    int rc = shutdown(fd, sd_how);
    if (rc == 0) {
        sdr_net_fiber_close_fn hook = __atomic_load_n(&_sdr_net_fiber_close_hook, __ATOMIC_ACQUIRE);
        if (hook != NULL) {
            hook(SDR_POLL_SRC_NET_HANDLE, tok, how);
        }
    }
    (void)sdr_posix_sock_release(slot);
    return (rc == 0) ? 0 : -1;
}

int32_t sdr_net_tcp_set_nonblocking(int64_t tok, int32_t enabled)
{
    if (!sdr_net_tok_is_canonical(tok)) return SDR_IO_CLOSED;
    uint32_t idx = sdr_net_tok_idx(tok);
    uint64_t gen = sdr_net_tok_gen(tok);

    int32_t rc = SDR_IO_CLOSED;
    pthread_mutex_lock(&g_posix_tab_mu);
    sdr_posix_sock_slot_t *slot = sdr_posix_slot_by_idx_locked(idx);
    if (slot != NULL && slot->in_use && slot->gen == gen
        && !__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE)) {
        /* Kernel O_NONBLOCK stays permanently enabled; update logical mode only */
        slot->nonblocking = enabled ? 1 : 0;
        rc = SDR_IO_OK;
    }
    pthread_mutex_unlock(&g_posix_tab_mu);
    return rc;
}

int64_t sdr_net_tcp_try_accept(int64_t listen_tok)
{
    int listen_fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(listen_tok, &listen_fd, NULL, NULL);
    if (slot == NULL || listen_fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return (int64_t)SDR_IO_CLOSED;
    }
    int64_t res = (int64_t)SDR_IO_ERR_GENERIC;
    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) {
            res = (int64_t)SDR_IO_CLOSED;
            break;
        }
#if defined(__linux__) && defined(SOCK_CLOEXEC) && defined(SOCK_NONBLOCK)
        int client = accept4(listen_fd, NULL, NULL, SOCK_CLOEXEC | SOCK_NONBLOCK);
#elif defined(__linux__) && defined(SOCK_CLOEXEC)
        int client = accept4(listen_fd, NULL, NULL, SOCK_CLOEXEC);
#else
        int client = accept(listen_fd, NULL, NULL);
#endif
        if (client >= 0) {
            if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) {
                close(client);
                res = (int64_t)SDR_IO_CLOSED;
                break;
            }
            sdr_configure_socket(client);
#if !(defined(__linux__) && defined(SOCK_CLOEXEC) && defined(SOCK_NONBLOCK))
            int32_t nb_rc = sdr_set_nonblocking_fd(client, 1);
            if (nb_rc != SDR_IO_OK) {
                close(client);
                res = (int64_t)nb_rc;
                break;
            }
#endif
            res = sdr_posix_sock_alloc(client, -1, -1, 0, 1);
            if (res < 0) {
                close(client);
                res = (int64_t)SDR_IO_ERR_GENERIC;
            }
            break;
        }
        int err = errno;
        if (err == EINTR) continue;
        res = (int64_t)sdr_io_err_from_errno(err);
        break;
    }
    (void)sdr_posix_sock_release(slot);
    return res;
}

int32_t sdr_net_tcp_try_read(int64_t tok, void *buf, int32_t cap)
{
    if (buf == NULL || cap <= 0) return 0;
    int fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, NULL);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return SDR_IO_CLOSED;
    }
    int flags = 0;
#ifdef MSG_DONTWAIT
    flags |= MSG_DONTWAIT;
#endif
    int32_t res = SDR_IO_ERR_GENERIC;
    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) {
            res = SDR_IO_CLOSED;
            break;
        }
        ssize_t n = recv(fd, buf, (size_t)cap, flags);
        if (n >= 0) { res = (int32_t)n; break; }
        int err = errno;
        if (err == EINTR) continue;
        res = sdr_io_err_from_errno(err);
        break;
    }
    (void)sdr_posix_sock_release(slot);
    return res;
}

int32_t sdr_net_tcp_try_peek(int64_t tok, void *buf, int32_t cap)
{
    if (buf == NULL || cap <= 0) return 0;
    int fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, NULL);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return SDR_IO_CLOSED;
    }
    int flags = MSG_PEEK;
#ifdef MSG_DONTWAIT
    flags |= MSG_DONTWAIT;
#endif
    int32_t res = SDR_IO_ERR_GENERIC;
    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) {
            res = SDR_IO_CLOSED;
            break;
        }
        ssize_t n = recv(fd, buf, (size_t)cap, flags);
        if (n >= 0) { res = (int32_t)n; break; }
        int err = errno;
        if (err == EINTR) continue;
        res = sdr_io_err_from_errno(err);
        break;
    }
    (void)sdr_posix_sock_release(slot);
    return res;
}

int32_t sdr_net_tcp_try_write(int64_t tok, const void *buf, int32_t len)
{
    if (buf == NULL || len <= 0) return 0;
    int fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, NULL);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return SDR_IO_CLOSED;
    }
    int flags = 0;
#ifdef MSG_NOSIGNAL
    flags |= MSG_NOSIGNAL;
#endif
#ifdef MSG_DONTWAIT
    flags |= MSG_DONTWAIT;
#endif
    int32_t res = SDR_IO_ERR_GENERIC;
    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) {
            res = SDR_IO_CLOSED;
            break;
        }
        ssize_t n = send(fd, buf, (size_t)len, flags);
        if (n >= 0) { res = (int32_t)n; break; }
        int err = errno;
        if (err == EINTR) continue;
        res = sdr_io_err_from_errno(err);
        break;
    }
    (void)sdr_posix_sock_release(slot);
    return res;
}

int64_t sdr_net_tcp_connect_nonblocking_ex(const char *host, int32_t port, int32_t logical_nonblocking, int32_t *out_in_progress)
{
    if (out_in_progress != NULL) *out_in_progress = 0;
    if (host == NULL || port <= 0 || port > 65535) return (int64_t)SDR_IO_INVALID_ARG;
    char port_str[16];
    snprintf(port_str, sizeof(port_str), "%d", port);

    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_INET;
    hints.ai_socktype = SOCK_STREAM;

    struct addrinfo *res = NULL;
    if (getaddrinfo(host, port_str, &hints, &res) != 0 || res == NULL) {
        return (int64_t)SDR_IO_INVALID_ARG;
    }

    int fd = -1;
    int in_prog = 0;
    int last_err = ECONNREFUSED;
    for (struct addrinfo *p = res; p != NULL; p = p->ai_next) {
        int sock_type = p->ai_socktype;
#ifdef SOCK_CLOEXEC
        sock_type |= SOCK_CLOEXEC;
#endif
#ifdef SOCK_NONBLOCK
        sock_type |= SOCK_NONBLOCK;
#endif
        int cand = socket(p->ai_family, sock_type, p->ai_protocol);
        if (cand < 0) {
            last_err = errno;
            continue;
        }
        sdr_configure_socket(cand);
#ifndef SOCK_NONBLOCK
        if (sdr_set_nonblocking_fd(cand, 1) != SDR_IO_OK) {
            last_err = errno;
            close(cand);
            continue;
        }
#endif
        if (connect(cand, p->ai_addr, p->ai_addrlen) == 0) {
            fd = cand;
            in_prog = 0;
            break;
        }
        int err = errno;
        if (err == EINPROGRESS) {
            fd = cand;
            in_prog = 1;
            break;
        }
        last_err = err;
        close(cand);
    }
    freeaddrinfo(res);
    if (fd >= 0) {
        int64_t tok = sdr_posix_sock_alloc(fd, -1, -1, 0, logical_nonblocking ? 1 : 0);
        if (tok < 0) {
            close(fd);
            return (int64_t)SDR_IO_ERR_GENERIC;
        }
        if (out_in_progress != NULL) *out_in_progress = in_prog;
        return tok;
    }
    if (last_err == EAGAIN) return (int64_t)SDR_IO_WOULDBLOCK;
    return (int64_t)sdr_io_err_from_errno(last_err);
}

int64_t sdr_net_tcp_connect_nonblocking(const char *host, int32_t port)
{
    return sdr_net_tcp_connect_nonblocking_ex(host, port, 1, NULL);
}

int32_t sdr_net_tcp_fiber_meta(int64_t tok, int32_t is_write, int32_t *out_nonblocking, int32_t *out_timeout_ms)
{
    if (out_nonblocking != NULL) *out_nonblocking = 0;
    if (out_timeout_ms != NULL) *out_timeout_ms = 0;
    int fd = -1;
    int user_nb = 0;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, &user_nb);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return SDR_IO_CLOSED;
    }
    int32_t tms = sdr_posix_get_timeout_ms(fd, is_write ? SO_SNDTIMEO : SO_RCVTIMEO);
    (void)sdr_posix_sock_release(slot);
    if (out_nonblocking != NULL) *out_nonblocking = user_nb ? 1 : 0;
    if (out_timeout_ms != NULL) *out_timeout_ms = (tms > 0) ? tms : 0;
    return SDR_IO_OK;
}

int32_t sdr_net_tcp_take_error(int64_t tok)
{
    int fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, NULL);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return SDR_IO_CLOSED;
    }
    int so_err = 0;
    socklen_t len = sizeof(so_err);
    int rc = getsockopt(fd, SOL_SOCKET, SO_ERROR, &so_err, &len);
    int err = (rc != 0) ? errno : so_err;
    (void)sdr_posix_sock_release(slot);
    if (err == 0) return SDR_IO_OK;
    return sdr_io_err_from_errno(err);
}

/* ---- POSIX UDP Sockets (`sys.net.UdpSocket`) & Bounded Async DNS Offload ---- */

static int sdr_posix_parse_ip_sockaddr(const char *host, int32_t port, struct sockaddr_storage *out_ss, socklen_t *out_len)
{
    if (host == NULL || port < 0 || port > 65535) return 0;
    memset(out_ss, 0, sizeof(*out_ss));
    if (strchr(host, ':') != NULL) {
        struct sockaddr_in6 *s6 = (struct sockaddr_in6 *)out_ss;
        s6->sin6_family = AF_INET6;
        s6->sin6_port = htons((uint16_t)port);
        if (strcmp(host, "::") == 0) {
            s6->sin6_addr = in6addr_any;
        } else if (inet_pton(AF_INET6, host, &s6->sin6_addr) != 1) {
            return 0;
        }
        *out_len = (socklen_t)sizeof(*s6);
        return 1;
    }
    struct sockaddr_in *s4 = (struct sockaddr_in *)out_ss;
    s4->sin_family = AF_INET;
    s4->sin_port = htons((uint16_t)port);
    if (host[0] == '\0' || strcmp(host, "0.0.0.0") == 0) {
        s4->sin_addr.s_addr = htonl(INADDR_ANY);
    } else if (inet_pton(AF_INET, host, &s4->sin_addr) != 1) {
        return 0;
    }
    *out_len = (socklen_t)sizeof(*s4);
    return 1;
}

static void sdr_posix_format_sockaddr(
    const struct sockaddr_storage *ss,
    char *out_host,
    int32_t host_cap,
    int32_t *out_host_len,
    int32_t *out_port
)
{
    if (out_host_len != NULL) *out_host_len = 0;
    if (out_port != NULL) *out_port = 0;
    if (out_host != NULL && host_cap > 0) out_host[0] = '\0';
    if (ss->ss_family == AF_INET) {
        const struct sockaddr_in *s4 = (const struct sockaddr_in *)ss;
        if (out_port != NULL) *out_port = (int32_t)ntohs(s4->sin_port);
        if (out_host != NULL && host_cap > 0) {
            if (inet_ntop(AF_INET, &s4->sin_addr, out_host, (socklen_t)host_cap) != NULL) {
                if (out_host_len != NULL) *out_host_len = (int32_t)strlen(out_host);
            }
        }
    } else if (ss->ss_family == AF_INET6) {
        const struct sockaddr_in6 *s6 = (const struct sockaddr_in6 *)ss;
        if (out_port != NULL) *out_port = (int32_t)ntohs(s6->sin6_port);
        if (out_host != NULL && host_cap > 0) {
            if (inet_ntop(AF_INET6, &s6->sin6_addr, out_host, (socklen_t)host_cap) != NULL) {
                if (out_host_len != NULL) *out_host_len = (int32_t)strlen(out_host);
            }
        }
    }
}

static int sdr_posix_wait_fd_wake(
    sdr_posix_sock_slot_t *slot,
    int fd,
    int wake_r,
    short events,
    int has_deadline,
    int64_t deadline
)
{
    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) return -1;
        int wait_ms = -1;
        if (has_deadline) {
            int64_t rem = deadline - sdr_net_mono_now_ms();
            if (rem <= 0) return 0;
            wait_ms = (rem > (int64_t)INT_MAX) ? INT_MAX : (int)rem;
        }
        struct pollfd pfds[2];
        pfds[0].fd = fd;
        pfds[0].events = events;
        pfds[0].revents = 0;
        nfds_t nfds = 1;
        if (wake_r >= 0) {
            pfds[1].fd = wake_r;
            pfds[1].events = POLLIN;
            pfds[1].revents = 0;
            nfds = 2;
        }
        int r = poll(pfds, nfds, wait_ms);
        if (r > 0) {
            if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) return -1;
            if (nfds == 2 && pfds[1].revents != 0) return -1;
            return 1;
        }
        if (r == 0) return 0;
        if (errno == EINTR) {
            if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) return -1;
            if (has_deadline && sdr_net_mono_now_ms() >= deadline) return 0;
            continue;
        }
        return -1;
    }
}

int64_t sdr_net_udp_bind(const char *host, int32_t port)
{
    if (port < 0 || port > 65535) return -1;
    struct sockaddr_storage ss;
    socklen_t sslen = 0;
    const char *bind_host = (host == NULL) ? "" : host;
    if (!sdr_posix_parse_ip_sockaddr(bind_host, port, &ss, &sslen)) return -1;

    int sock_type = SOCK_DGRAM;
#ifdef SOCK_CLOEXEC
    sock_type |= SOCK_CLOEXEC;
#endif
#ifdef SOCK_NONBLOCK
    sock_type |= SOCK_NONBLOCK;
#endif
    int fd = socket(ss.ss_family, sock_type, 0);
    if (fd < 0) return -1;
    sdr_set_cloexec(fd);
#ifndef SOCK_NONBLOCK
    if (sdr_set_nonblocking_fd(fd, 1) != SDR_IO_OK) {
        close(fd);
        return -1;
    }
#endif
#ifdef SO_NOSIGPIPE
    int one = 1;
    setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
#endif
    if (bind(fd, (const struct sockaddr *)&ss, sslen) != 0) {
        close(fd);
        return -1;
    }
    int pfd[2] = { -1, -1 };
    if (pipe(pfd) != 0) {
        close(fd);
        return -1;
    }
    sdr_set_cloexec(pfd[0]);
    sdr_set_cloexec(pfd[1]);
    (void)sdr_set_nonblocking_fd(pfd[0], 1);
    (void)sdr_set_nonblocking_fd(pfd[1], 1);

    int64_t tok = sdr_posix_sock_alloc(fd, pfd[0], pfd[1], 0, 0);
    if (tok < 0) {
        close(pfd[0]);
        close(pfd[1]);
        close(fd);
        return -1;
    }
    pthread_mutex_lock(&g_posix_tab_mu);
    sdr_posix_sock_slot_t *slot = sdr_posix_slot_by_idx_locked(sdr_net_tok_idx(tok));
    if (slot != NULL && slot->in_use && slot->gen == sdr_net_tok_gen(tok)) {
        slot->is_udp = 1;
        slot->family = ss.ss_family;
    }
    pthread_mutex_unlock(&g_posix_tab_mu);
    return tok;
}

static int sdr_posix_sock_get_family(int64_t tok)
{
    if (!sdr_net_tok_is_canonical(tok)) return AF_UNSPEC;
    int fam = AF_UNSPEC;
    pthread_mutex_lock(&g_posix_tab_mu);
    sdr_posix_sock_slot_t *slot = sdr_posix_slot_by_idx_locked(sdr_net_tok_idx(tok));
    if (slot != NULL && slot->in_use && slot->gen == sdr_net_tok_gen(tok)
        && !__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE)) {
        fam = slot->family;
    }
    pthread_mutex_unlock(&g_posix_tab_mu);
    return fam;
}

int32_t sdr_net_udp_local_port(int64_t tok)
{
    int fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, NULL);
    if (slot == NULL || fd < 0) return -1;
    struct sockaddr_storage ss;
    socklen_t len = sizeof(ss);
    memset(&ss, 0, sizeof(ss));
    int rc = getsockname(fd, (struct sockaddr *)&ss, &len);
    (void)sdr_posix_sock_release(slot);
    if (rc != 0) return -1;
    if (ss.ss_family == AF_INET) return (int32_t)ntohs(((struct sockaddr_in *)&ss)->sin_port);
    if (ss.ss_family == AF_INET6) return (int32_t)ntohs(((struct sockaddr_in6 *)&ss)->sin6_port);
    return -1;
}

int32_t sdr_net_udp_set_broadcast(int64_t tok, int32_t enabled)
{
    int fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, NULL);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return -1;
    }
    int flag = enabled ? 1 : 0;
    int rc = setsockopt(fd, SOL_SOCKET, SO_BROADCAST, &flag, sizeof(flag));
    (void)sdr_posix_sock_release(slot);
    return (rc == 0) ? 0 : -1;
}

int32_t sdr_net_udp_connect_iter(int64_t tok, void *iter_raw)
{
    sdr_posix_connect_iter_t *it = (sdr_posix_connect_iter_t *)iter_raw;
    if (it == NULL || it->count == 0) return SDR_IO_INVALID_ARG;
    int fam = sdr_posix_sock_get_family(tok);
    int fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, NULL);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return SDR_IO_CLOSED;
    }
    int32_t rc = SDR_IO_INVALID_ARG;
    for (uint32_t i = 0; i < it->count; i++) {
        if (fam != AF_UNSPEC && it->cands[i].family != fam) continue;
        if (connect(fd, (const struct sockaddr *)&it->cands[i].addr, it->cands[i].addrlen) == 0) {
            rc = SDR_IO_OK;
            break;
        }
        rc = sdr_io_err_from_errno(errno);
    }
    (void)sdr_posix_sock_release(slot);
    return rc;
}

int32_t sdr_net_udp_connect(int64_t tok, const char *host, int32_t port)
{
    if (host == NULL || port <= 0 || port > 65535) return SDR_IO_INVALID_ARG;
    int fam = sdr_posix_sock_get_family(tok);
    int fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, NULL);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return SDR_IO_CLOSED;
    }
    struct sockaddr_storage ss;
    socklen_t sslen = 0;
    int32_t rc = SDR_IO_INVALID_ARG;
    if (sdr_posix_parse_ip_sockaddr(host, port, &ss, &sslen)) {
        if (fam == AF_UNSPEC || ss.ss_family == fam) {
            rc = (connect(fd, (const struct sockaddr *)&ss, sslen) == 0)
                ? SDR_IO_OK
                : sdr_io_err_from_errno(errno);
        }
    } else {
        char port_str[16];
        snprintf(port_str, sizeof(port_str), "%d", port);
        struct addrinfo hints;
        memset(&hints, 0, sizeof(hints));
        hints.ai_family = (fam != AF_UNSPEC) ? fam : AF_UNSPEC;
        hints.ai_socktype = SOCK_DGRAM;
        struct addrinfo *res = NULL;
        if (getaddrinfo(host, port_str, &hints, &res) != 0 || res == NULL) {
            rc = SDR_IO_INVALID_ARG;
        } else {
            for (struct addrinfo *p = res; p != NULL; p = p->ai_next) {
                if (fam != AF_UNSPEC && p->ai_family != fam) continue;
                if (connect(fd, p->ai_addr, p->ai_addrlen) == 0) {
                    rc = SDR_IO_OK;
                    break;
                }
                rc = sdr_io_err_from_errno(errno);
            }
            freeaddrinfo(res);
        }
    }
    (void)sdr_posix_sock_release(slot);
    return rc;
}

int32_t sdr_net_udp_try_recv_from(
    int64_t tok,
    void *buf,
    int32_t cap,
    char *out_host,
    int32_t host_cap,
    int32_t *out_host_len,
    int32_t *out_port
)
{
    if (out_host_len != NULL) *out_host_len = 0;
    if (out_port != NULL) *out_port = 0;
    if (buf == NULL || cap < 0) return SDR_IO_INVALID_ARG;
    int fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, NULL);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return SDR_IO_CLOSED;
    }
    int flags = 0;
#ifdef MSG_DONTWAIT
    flags |= MSG_DONTWAIT;
#endif
    int32_t res = SDR_IO_ERR_GENERIC;
    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) {
            res = SDR_IO_CLOSED;
            break;
        }
        struct sockaddr_storage ss;
        socklen_t sslen = sizeof(ss);
        memset(&ss, 0, sizeof(ss));
        ssize_t n = recvfrom(fd, buf, (size_t)cap, flags, (struct sockaddr *)&ss, &sslen);
        if (n >= 0) {
            sdr_posix_format_sockaddr(&ss, out_host, host_cap, out_host_len, out_port);
            res = (int32_t)n;
            break;
        }
        int err = errno;
        if (err == EINTR) continue;
        res = sdr_io_err_from_errno(err);
        break;
    }
    (void)sdr_posix_sock_release(slot);
    return res;
}

int32_t sdr_net_udp_try_recv(int64_t tok, void *buf, int32_t cap)
{
    if (buf == NULL || cap < 0) return SDR_IO_INVALID_ARG;
    int fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, NULL);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return SDR_IO_CLOSED;
    }
    int flags = 0;
#ifdef MSG_DONTWAIT
    flags |= MSG_DONTWAIT;
#endif
    int32_t res = SDR_IO_ERR_GENERIC;
    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) {
            res = SDR_IO_CLOSED;
            break;
        }
        ssize_t n = recv(fd, buf, (size_t)cap, flags);
        if (n >= 0) { res = (int32_t)n; break; }
        int err = errno;
        if (err == EINTR) continue;
        res = sdr_io_err_from_errno(err);
        break;
    }
    (void)sdr_posix_sock_release(slot);
    return res;
}

int32_t sdr_net_udp_try_send_to(int64_t tok, const void *buf, int32_t len, const char *host, int32_t port)
{
    if (buf == NULL || len < 0 || host == NULL || port <= 0 || port > 65535) return SDR_IO_INVALID_ARG;
    struct sockaddr_storage ss;
    socklen_t sslen = 0;
    if (!sdr_posix_parse_ip_sockaddr(host, port, &ss, &sslen)) return SDR_IO_INVALID_ARG;
    int fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, NULL);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return SDR_IO_CLOSED;
    }
    int flags = 0;
#ifdef MSG_NOSIGNAL
    flags |= MSG_NOSIGNAL;
#endif
#ifdef MSG_DONTWAIT
    flags |= MSG_DONTWAIT;
#endif
    int32_t res = SDR_IO_ERR_GENERIC;
    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) {
            res = SDR_IO_CLOSED;
            break;
        }
        ssize_t n = sendto(fd, buf, (size_t)len, flags, (const struct sockaddr *)&ss, sslen);
        if (n >= 0) { res = (int32_t)n; break; }
        int err = errno;
        if (err == EINTR) continue;
        res = sdr_io_err_from_errno(err);
        break;
    }
    (void)sdr_posix_sock_release(slot);
    return res;
}

int32_t sdr_net_udp_try_send(int64_t tok, const void *buf, int32_t len)
{
    if (buf == NULL || len < 0) return SDR_IO_INVALID_ARG;
    int fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, NULL);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return SDR_IO_CLOSED;
    }
    int flags = 0;
#ifdef MSG_NOSIGNAL
    flags |= MSG_NOSIGNAL;
#endif
#ifdef MSG_DONTWAIT
    flags |= MSG_DONTWAIT;
#endif
    int32_t res = SDR_IO_ERR_GENERIC;
    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) {
            res = SDR_IO_CLOSED;
            break;
        }
        ssize_t n = send(fd, buf, (size_t)len, flags);
        if (n >= 0) { res = (int32_t)n; break; }
        int err = errno;
        if (err == EINTR) continue;
        res = sdr_io_err_from_errno(err);
        break;
    }
    (void)sdr_posix_sock_release(slot);
    return res;
}

int32_t sdr_net_udp_recv_from(
    int64_t tok,
    void *buf,
    int32_t cap,
    char *out_host,
    int32_t host_cap,
    int32_t *out_host_len,
    int32_t *out_port
)
{
    if (out_host_len != NULL) *out_host_len = 0;
    if (out_port != NULL) *out_port = 0;
    if (buf == NULL || cap < 0) return -1;
    int fd = -1, wake_r = -1, user_nb = 0;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, &wake_r, &user_nb);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return -1;
    }
    int tms = -1, tms_loaded = 0, has_deadline = 0;
    int64_t deadline = 0;
    int32_t out = -1;
    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) break;
        struct sockaddr_storage ss;
        socklen_t sslen = sizeof(ss);
        memset(&ss, 0, sizeof(ss));
        ssize_t n = recvfrom(fd, buf, (size_t)cap, 0, (struct sockaddr *)&ss, &sslen);
        if (n >= 0) {
            sdr_posix_format_sockaddr(&ss, out_host, host_cap, out_host_len, out_port);
            out = (int32_t)n;
            break;
        }
        int err = errno;
        if (err == EINTR) {
            if (has_deadline && sdr_net_mono_now_ms() >= deadline) break;
            continue;
        }
        if (err == EAGAIN || err == EWOULDBLOCK) {
            if (user_nb || __atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) break;
            if (!tms_loaded) {
                tms = sdr_posix_get_timeout_ms(fd, SO_RCVTIMEO);
                has_deadline = (tms > 0);
                if (has_deadline) deadline = sdr_net_mono_now_ms() + (int64_t)tms;
                tms_loaded = 1;
            }
            if (has_deadline && sdr_net_mono_now_ms() >= deadline) break;
            if (sdr_posix_wait_fd_wake(slot, fd, wake_r, POLLIN, has_deadline, deadline) > 0) continue;
            break;
        }
        break;
    }
    (void)sdr_posix_sock_release(slot);
    return out;
}

int32_t sdr_net_udp_recv(int64_t tok, void *buf, int32_t cap)
{
    if (buf == NULL || cap < 0) return -1;
    int fd = -1, wake_r = -1, user_nb = 0;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, &wake_r, &user_nb);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return -1;
    }
    int tms = -1, tms_loaded = 0, has_deadline = 0;
    int64_t deadline = 0;
    int32_t out = -1;
    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) break;
        ssize_t n = recv(fd, buf, (size_t)cap, 0);
        if (n >= 0) { out = (int32_t)n; break; }
        int err = errno;
        if (err == EINTR) {
            if (has_deadline && sdr_net_mono_now_ms() >= deadline) break;
            continue;
        }
        if (err == EAGAIN || err == EWOULDBLOCK) {
            if (user_nb || __atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) break;
            if (!tms_loaded) {
                tms = sdr_posix_get_timeout_ms(fd, SO_RCVTIMEO);
                has_deadline = (tms > 0);
                if (has_deadline) deadline = sdr_net_mono_now_ms() + (int64_t)tms;
                tms_loaded = 1;
            }
            if (has_deadline && sdr_net_mono_now_ms() >= deadline) break;
            if (sdr_posix_wait_fd_wake(slot, fd, wake_r, POLLIN, has_deadline, deadline) > 0) continue;
            break;
        }
        break;
    }
    (void)sdr_posix_sock_release(slot);
    return out;
}

int32_t sdr_net_udp_send_to(int64_t tok, const void *buf, int32_t len, const char *host, int32_t port)
{
    if (buf == NULL || len < 0 || host == NULL || port <= 0 || port > 65535) return -1;
    struct sockaddr_storage ss;
    socklen_t sslen = 0;
    if (!sdr_posix_parse_ip_sockaddr(host, port, &ss, &sslen)) return -1;
    int fd = -1, wake_r = -1, user_nb = 0;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, &wake_r, &user_nb);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return -1;
    }
    int flags = 0;
#ifdef MSG_NOSIGNAL
    flags |= MSG_NOSIGNAL;
#endif
    int tms = -1, tms_loaded = 0, has_deadline = 0;
    int64_t deadline = 0;
    int32_t out = -1;
    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) break;
        ssize_t n = sendto(fd, buf, (size_t)len, flags, (const struct sockaddr *)&ss, sslen);
        if (n >= 0) { out = (int32_t)n; break; }
        int err = errno;
        if (err == EINTR) {
            if (has_deadline && sdr_net_mono_now_ms() >= deadline) break;
            continue;
        }
        if (err == EAGAIN || err == EWOULDBLOCK) {
            if (user_nb || __atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) break;
            if (!tms_loaded) {
                tms = sdr_posix_get_timeout_ms(fd, SO_SNDTIMEO);
                has_deadline = (tms > 0);
                if (has_deadline) deadline = sdr_net_mono_now_ms() + (int64_t)tms;
                tms_loaded = 1;
            }
            if (has_deadline && sdr_net_mono_now_ms() >= deadline) break;
            if (sdr_posix_wait_fd_wake(slot, fd, wake_r, POLLOUT, has_deadline, deadline) > 0) continue;
            break;
        }
        break;
    }
    (void)sdr_posix_sock_release(slot);
    return out;
}

int32_t sdr_net_udp_try_send_to_iter(int64_t tok, const void *buf, int32_t len, void *iter_raw)
{
    sdr_posix_connect_iter_t *it = (sdr_posix_connect_iter_t *)iter_raw;
    if (buf == NULL || len < 0 || it == NULL || it->count == 0) return SDR_IO_INVALID_ARG;
    int fam = sdr_posix_sock_get_family(tok);
    const sdr_posix_addr_cand_t *chosen = NULL;
    for (uint32_t i = 0; i < it->count; i++) {
        if (fam == AF_UNSPEC || it->cands[i].family == fam) {
            chosen = &it->cands[i];
            break;
        }
    }
    if (chosen == NULL) return SDR_IO_INVALID_ARG;
    int fd = -1;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, NULL, NULL);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return SDR_IO_CLOSED;
    }
    int flags = 0;
#ifdef MSG_NOSIGNAL
    flags |= MSG_NOSIGNAL;
#endif
#ifdef MSG_DONTWAIT
    flags |= MSG_DONTWAIT;
#endif
    int32_t res = SDR_IO_ERR_GENERIC;
    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) {
            res = SDR_IO_CLOSED;
            break;
        }
        ssize_t n = sendto(fd, buf, (size_t)len, flags, (const struct sockaddr *)&chosen->addr, chosen->addrlen);
        if (n >= 0) { res = (int32_t)n; break; }
        int err = errno;
        if (err == EINTR) continue;
        res = sdr_io_err_from_errno(err);
        break;
    }
    (void)sdr_posix_sock_release(slot);
    return res;
}

int32_t sdr_net_udp_send_to_iter(int64_t tok, const void *buf, int32_t len, void *iter_raw)
{
    sdr_posix_connect_iter_t *it = (sdr_posix_connect_iter_t *)iter_raw;
    if (buf == NULL || len < 0 || it == NULL || it->count == 0) return -1;
    int fam = sdr_posix_sock_get_family(tok);
    const sdr_posix_addr_cand_t *chosen = NULL;
    for (uint32_t i = 0; i < it->count; i++) {
        if (fam == AF_UNSPEC || it->cands[i].family == fam) {
            chosen = &it->cands[i];
            break;
        }
    }
    if (chosen == NULL) return -1;
    int fd = -1, wake_r = -1, user_nb = 0;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, &wake_r, &user_nb);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return -1;
    }
    int flags = 0;
#ifdef MSG_NOSIGNAL
    flags |= MSG_NOSIGNAL;
#endif
    int tms = -1, tms_loaded = 0, has_deadline = 0;
    int64_t deadline = 0;
    int32_t out = -1;
    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) break;
        ssize_t n = sendto(fd, buf, (size_t)len, flags, (const struct sockaddr *)&chosen->addr, chosen->addrlen);
        if (n >= 0) { out = (int32_t)n; break; }
        int err = errno;
        if (err == EINTR) {
            if (has_deadline && sdr_net_mono_now_ms() >= deadline) break;
            continue;
        }
        if (err == EAGAIN || err == EWOULDBLOCK) {
            if (user_nb || __atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) break;
            if (!tms_loaded) {
                tms = sdr_posix_get_timeout_ms(fd, SO_SNDTIMEO);
                has_deadline = (tms > 0);
                if (has_deadline) deadline = sdr_net_mono_now_ms() + (int64_t)tms;
                tms_loaded = 1;
            }
            if (has_deadline && sdr_net_mono_now_ms() >= deadline) break;
            if (sdr_posix_wait_fd_wake(slot, fd, wake_r, POLLOUT, has_deadline, deadline) > 0) continue;
            break;
        }
        break;
    }
    (void)sdr_posix_sock_release(slot);
    return out;
}

int32_t sdr_net_udp_send(int64_t tok, const void *buf, int32_t len)
{
    if (buf == NULL || len < 0) return -1;
    int fd = -1, wake_r = -1, user_nb = 0;
    sdr_posix_sock_slot_t *slot = sdr_posix_sock_acquire(tok, &fd, &wake_r, &user_nb);
    if (slot == NULL || fd < 0) {
        if (slot != NULL) (void)sdr_posix_sock_release(slot);
        return -1;
    }
    int flags = 0;
#ifdef MSG_NOSIGNAL
    flags |= MSG_NOSIGNAL;
#endif
    int tms = -1, tms_loaded = 0, has_deadline = 0;
    int64_t deadline = 0;
    int32_t out = -1;
    for (;;) {
        if (__atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) break;
        ssize_t n = send(fd, buf, (size_t)len, flags);
        if (n >= 0) { out = (int32_t)n; break; }
        int err = errno;
        if (err == EINTR) {
            if (has_deadline && sdr_net_mono_now_ms() >= deadline) break;
            continue;
        }
        if (err == EAGAIN || err == EWOULDBLOCK) {
            if (user_nb || __atomic_load_n(&slot->closing, __ATOMIC_ACQUIRE) != 0) break;
            if (!tms_loaded) {
                tms = sdr_posix_get_timeout_ms(fd, SO_SNDTIMEO);
                has_deadline = (tms > 0);
                if (has_deadline) deadline = sdr_net_mono_now_ms() + (int64_t)tms;
                tms_loaded = 1;
            }
            if (has_deadline && sdr_net_mono_now_ms() >= deadline) break;
            if (sdr_posix_wait_fd_wake(slot, fd, wake_r, POLLOUT, has_deadline, deadline) > 0) continue;
            break;
        }
        break;
    }
    (void)sdr_posix_sock_release(slot);
    return out;
}

/* ---- POSIX Bounded Async DNS Resolver Pool ---- */

static int32_t _posix_dns_delay_active = 0;
static char _posix_dns_delay_host[128] = {0};
static int32_t _posix_dns_delay_ms = 0;

void sdr_net_test_set_dns_delay(const char *host, int32_t delay_ms)
{
    pthread_mutex_lock(&g_posix_tab_mu);
    if (host == NULL || host[0] == '\0' || delay_ms <= 0) {
        _posix_dns_delay_host[0] = '\0';
        _posix_dns_delay_ms = 0;
        __atomic_store_n(&_posix_dns_delay_active, 0, __ATOMIC_RELEASE);
    } else {
        snprintf(_posix_dns_delay_host, sizeof(_posix_dns_delay_host), "%s", host);
        _posix_dns_delay_ms = delay_ms;
        __atomic_store_n(&_posix_dns_delay_active, 1, __ATOMIC_RELEASE);
    }
    pthread_mutex_unlock(&g_posix_tab_mu);
}

static int32_t sdr_posix_get_dns_test_delay(const char *host)
{
    if (__atomic_load_n(&_posix_dns_delay_active, __ATOMIC_ACQUIRE) == 0) return 0;
    int32_t ms = 0;
    pthread_mutex_lock(&g_posix_tab_mu);
    if (_posix_dns_delay_host[0] != '\0' && strcmp(_posix_dns_delay_host, host) == 0) {
        ms = _posix_dns_delay_ms;
    }
    pthread_mutex_unlock(&g_posix_tab_mu);
    return ms;
}

void *sdr_net_resolve_numeric_iter(const char *host, int32_t port, int32_t is_udp)
{
    if (host == NULL || host[0] == '\0' || port < 0 || port > 65535) return NULL;
    if (sdr_posix_get_dns_test_delay(host) > 0) return NULL;
    if (!is_udp && __atomic_load_n(&_posix_test_pair_active, __ATOMIC_ACQUIRE) != 0) {
        int match = 0;
        pthread_mutex_lock(&g_posix_tab_mu);
        if (_posix_test_pair_host[0] != '\0' && strcmp(_posix_test_pair_host, host) == 0) match = 1;
        pthread_mutex_unlock(&g_posix_tab_mu);
        if (match && port > 0) return (void *)sdr_posix_resolve_connect_iter(host, port);
    }
    struct sockaddr_storage ss;
    socklen_t sslen = 0;
    if (!sdr_posix_parse_ip_sockaddr(host, port, &ss, &sslen)) return NULL;
    sdr_posix_connect_iter_t *it = (sdr_posix_connect_iter_t *)calloc(1, sizeof(*it));
    if (it == NULL) return NULL;
    it->cands = (sdr_posix_addr_cand_t *)calloc(1, sizeof(*it->cands));
    if (it->cands == NULL) { free(it); return NULL; }
    memcpy(&it->cands[0].addr, &ss, sslen);
    it->cands[0].addrlen = sslen;
    it->cands[0].family = ss.ss_family;
    it->cands[0].socktype = is_udp ? SOCK_DGRAM : SOCK_STREAM;
    it->cands[0].protocol = is_udp ? IPPROTO_UDP : IPPROTO_TCP;
    it->count = 1;
    it->next_idx = 0;
    it->last_err = ECONNREFUSED;
    return (void *)it;
}

static sdr_posix_connect_iter_t *sdr_posix_resolve_connect_iter_ex(const char *host, int32_t port, int32_t is_udp)
{
    if (host == NULL || host[0] == '\0' || port < 0 || port > 65535) return NULL;
    if (!is_udp && port > 0 && __atomic_load_n(&_posix_test_pair_active, __ATOMIC_ACQUIRE) != 0) {
        int match = 0;
        pthread_mutex_lock(&g_posix_tab_mu);
        if (_posix_test_pair_host[0] != '\0' && strcmp(_posix_test_pair_host, host) == 0) match = 1;
        pthread_mutex_unlock(&g_posix_tab_mu);
        if (match) return sdr_posix_resolve_connect_iter(host, port);
    }
    if (sdr_posix_get_dns_test_delay(host) > 0 && strcmp(host, "slow-dns.test") == 0) {
        struct sockaddr_in sa;
        memset(&sa, 0, sizeof(sa));
        sa.sin_family = AF_INET;
        sa.sin_port = htons((uint16_t)port);
        sa.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        sdr_posix_connect_iter_t *it = (sdr_posix_connect_iter_t *)calloc(1, sizeof(*it));
        if (it == NULL) return NULL;
        it->cands = (sdr_posix_addr_cand_t *)calloc(1, sizeof(*it->cands));
        if (it->cands == NULL) { free(it); return NULL; }
        memcpy(&it->cands[0].addr, &sa, sizeof(sa));
        it->cands[0].addrlen = (socklen_t)sizeof(sa);
        it->cands[0].family = AF_INET;
        it->cands[0].socktype = is_udp ? SOCK_DGRAM : SOCK_STREAM;
        it->cands[0].protocol = is_udp ? IPPROTO_UDP : IPPROTO_TCP;
        it->count = 1;
        it->next_idx = 0;
        it->last_err = ECONNREFUSED;
        return it;
    }

    char port_str[16];
    const char *serv = NULL;
    if (port > 0) {
        snprintf(port_str, sizeof(port_str), "%d", port);
        serv = port_str;
    }

    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = is_udp ? SOCK_DGRAM : SOCK_STREAM;

    struct addrinfo *res = NULL;
    if (getaddrinfo(host, serv, &hints, &res) != 0 || res == NULL) {
        return NULL;
    }

    uint32_t cnt = 0;
    for (struct addrinfo *p = res; p != NULL; p = p->ai_next) {
        if ((p->ai_family == AF_INET || p->ai_family == AF_INET6)
            && p->ai_addr != NULL && p->ai_addrlen > 0
            && p->ai_addrlen <= sizeof(struct sockaddr_storage)) {
            cnt++;
        }
    }
    if (cnt == 0) { freeaddrinfo(res); return NULL; }
    sdr_posix_connect_iter_t *it = (sdr_posix_connect_iter_t *)calloc(1, sizeof(*it));
    if (it == NULL) { freeaddrinfo(res); return NULL; }
    it->cands = (sdr_posix_addr_cand_t *)calloc(cnt, sizeof(*it->cands));
    if (it->cands == NULL) { free(it); freeaddrinfo(res); return NULL; }
    uint32_t idx = 0;
    for (int pass = 0; pass < 2; pass++) {
        int want_fam = (pass == 0) ? AF_INET : AF_INET6;
        for (struct addrinfo *p = res; p != NULL; p = p->ai_next) {
            if (p->ai_family == want_fam
                && p->ai_addr != NULL && p->ai_addrlen > 0
                && p->ai_addrlen <= sizeof(struct sockaddr_storage)) {
                memcpy(&it->cands[idx].addr, p->ai_addr, p->ai_addrlen);
                it->cands[idx].addrlen = p->ai_addrlen;
                it->cands[idx].family = p->ai_family;
                it->cands[idx].socktype = p->ai_socktype;
                it->cands[idx].protocol = p->ai_protocol;
                idx++;
            }
        }
    }
    freeaddrinfo(res);
    it->count = idx;
    it->next_idx = 0;
    it->last_err = ECONNREFUSED;
    return it;
}

int32_t sdr_net_connect_iter_count(void *iter_raw)
{
    sdr_posix_connect_iter_t *it = (sdr_posix_connect_iter_t *)iter_raw;
    return (it == NULL) ? 0 : (int32_t)it->count;
}

int32_t sdr_net_connect_iter_addr_str(void *iter_raw, int32_t idx, char *out_buf, int32_t cap)
{
    sdr_posix_connect_iter_t *it = (sdr_posix_connect_iter_t *)iter_raw;
    if (it == NULL || idx < 0 || (uint32_t)idx >= it->count || out_buf == NULL || cap <= 0) return -1;
    int32_t hlen = 0;
    sdr_posix_format_sockaddr(&it->cands[idx].addr, out_buf, cap, &hlen, NULL);
    return hlen;
}

void *sdr_net_resolve_host_iter_sync(const char *host)
{
    return (void *)sdr_posix_resolve_connect_iter_ex(host, 0, 0);
}

void *sdr_net_resolve_udp_iter_sync(const char *host, int32_t port)
{
    return (void *)sdr_posix_resolve_connect_iter_ex(host, port, 1);
}

int64_t sdr_net_tcp_connect_timeout(const char *host, int32_t port, int32_t timeout_ms)
{
    if (timeout_ms <= 0) return sdr_net_tcp_connect(host, port);
    int64_t deadline = sdr_net_mono_now_ms() + (int64_t)timeout_ms;
    sdr_posix_connect_iter_t *it = sdr_posix_resolve_connect_iter_ex(host, port, 0);
    if (it == NULL) return -1;
    if (sdr_net_mono_now_ms() >= deadline) {
        sdr_net_tcp_connect_iter_close(it);
        return (int64_t)SDR_IO_TIMED_OUT;
    }

    int64_t res = (int64_t)SDR_IO_ERR_GENERIC;
    for (uint32_t i = 0; i < it->count; i++) {
        if (sdr_net_mono_now_ms() >= deadline) { res = (int64_t)SDR_IO_TIMED_OUT; break; }
        sdr_posix_addr_cand_t *c = &it->cands[i];
        int sock_type = c->socktype;
#ifdef SOCK_CLOEXEC
        sock_type |= SOCK_CLOEXEC;
#endif
#ifdef SOCK_NONBLOCK
        sock_type |= SOCK_NONBLOCK;
#endif
        int cand = socket(c->family, sock_type, c->protocol);
        if (cand < 0) continue;
        sdr_set_cloexec(cand);
        sdr_configure_socket(cand);
#ifndef SOCK_NONBLOCK
        if (sdr_set_nonblocking_fd(cand, 1) != SDR_IO_OK) { close(cand); continue; }
#endif
        if (connect(cand, (const struct sockaddr *)&c->addr, c->addrlen) == 0) {
            int64_t tok = sdr_posix_sock_alloc(cand, -1, -1, 0, 0);
            if (tok > 0) { res = tok; break; }
            close(cand);
            continue;
        }
        int err = errno;
        if (err != EINPROGRESS) {
            close(cand);
            res = (int64_t)sdr_io_err_from_errno(err);
            continue;
        }
        int timed_out = 0;
        int connected = 0;
        for (;;) {
            int64_t rem = deadline - sdr_net_mono_now_ms();
            if (rem <= 0) { timed_out = 1; break; }
            struct pollfd pfd;
            pfd.fd = cand;
            pfd.events = POLLOUT;
            pfd.revents = 0;
            int pr = poll(&pfd, 1, (rem > (int64_t)INT_MAX) ? INT_MAX : (int)rem);
            if (pr > 0) {
                int so_err = 0;
                socklen_t slen = sizeof(so_err);
                if (getsockopt(cand, SOL_SOCKET, SO_ERROR, &so_err, &slen) == 0 && so_err == 0) {
                    connected = 1;
                } else {
                    res = (so_err != 0) ? (int64_t)sdr_io_err_from_errno(so_err) : (int64_t)SDR_IO_CONN_REFUSED;
                }
                break;
            }
            if (pr == 0) { timed_out = 1; break; }
            if (errno == EINTR) continue;
            res = (int64_t)sdr_io_err_from_errno(errno);
            break;
        }
        if (connected) {
            int64_t tok = sdr_posix_sock_alloc(cand, -1, -1, 0, 0);
            if (tok > 0) { res = tok; break; }
        }
        close(cand);
        if (timed_out) { res = (int64_t)SDR_IO_TIMED_OUT; break; }
    }
    sdr_net_tcp_connect_iter_close(it);
    return res;
}

typedef struct sdr_posix_dns_job {
    char *host;
    int32_t port;
    int32_t is_udp;
    int cancelled;
    int in_queue;
    int refs;
    void *result_iter;
    sdr_dns_wake_fn wake_fn;
    void *wake_ctx;
    struct sdr_posix_dns_job *next;
} sdr_posix_dns_job_t;

#define SDR_DNS_MAX_WORKERS 8
#define SDR_DNS_MAX_QUEUE   1024
#define SDR_DNS_IDLE_SEC    30

static pthread_mutex_t g_posix_dns_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t g_posix_dns_cv = PTHREAD_COND_INITIALIZER;
static sdr_posix_dns_job_t *g_posix_dns_head = NULL;
static sdr_posix_dns_job_t *g_posix_dns_tail = NULL;
static int g_posix_dns_qlen = 0;
static int g_posix_dns_live_workers = 0;
static int g_posix_dns_starting_workers = 0;
static int g_posix_dns_idle = 0;
static int32_t g_posix_dns_test_fail_spawns = 0;

void sdr_net_test_set_dns_fail_spawn(int32_t count)
{
    __atomic_store_n(&g_posix_dns_test_fail_spawns, count > 0 ? count : 0, __ATOMIC_RELEASE);
}

static int sdr_posix_dns_consume_fail_spawn(void)
{
    int32_t cur = __atomic_load_n(&g_posix_dns_test_fail_spawns, __ATOMIC_ACQUIRE);
    while (cur > 0) {
        if (__atomic_compare_exchange_n(&g_posix_dns_test_fail_spawns, &cur, cur - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
            return 1;
        }
    }
    return 0;
}

static void sdr_posix_dns_job_unref(sdr_posix_dns_job_t *job)
{
    void *iter_to_free = NULL;
    int free_job = 0;
    pthread_mutex_lock(&g_posix_dns_mu);
    job->refs--;
    if (job->refs <= 0) {
        iter_to_free = job->result_iter;
        job->result_iter = NULL;
        free_job = 1;
    }
    pthread_mutex_unlock(&g_posix_dns_mu);
    if (iter_to_free != NULL) sdr_net_tcp_connect_iter_close(iter_to_free);
    if (free_job) {
        free(job->host);
        free(job);
    }
}

static void *sdr_posix_dns_worker_main(void *arg)
{
    (void)arg;
    pthread_mutex_lock(&g_posix_dns_mu);
    g_posix_dns_starting_workers--;
    g_posix_dns_live_workers++;
    pthread_mutex_unlock(&g_posix_dns_mu);
    for (;;) {
        pthread_mutex_lock(&g_posix_dns_mu);
        while (g_posix_dns_head == NULL) {
            struct timespec ts;
            clock_gettime(CLOCK_REALTIME, &ts);
            ts.tv_sec += SDR_DNS_IDLE_SEC;
            g_posix_dns_idle++;
            int wr = pthread_cond_timedwait(&g_posix_dns_cv, &g_posix_dns_mu, &ts);
            g_posix_dns_idle--;
            if (wr == ETIMEDOUT && g_posix_dns_head == NULL) {
                g_posix_dns_live_workers--;
                pthread_mutex_unlock(&g_posix_dns_mu);
                return NULL;
            }
        }
        sdr_posix_dns_job_t *job = g_posix_dns_head;
        g_posix_dns_head = job->next;
        if (g_posix_dns_head == NULL) g_posix_dns_tail = NULL;
        job->next = NULL;
        job->in_queue = 0;
        if (g_posix_dns_qlen > 0) g_posix_dns_qlen--;
        pthread_mutex_unlock(&g_posix_dns_mu);

        void *iter = NULL;
        if (__atomic_load_n(&job->cancelled, __ATOMIC_ACQUIRE) == 0) {
            int32_t delay_ms = sdr_posix_get_dns_test_delay(job->host);
            if (delay_ms > 0) {
                int64_t end_t = sdr_net_mono_now_ms() + (int64_t)delay_ms;
                while (__atomic_load_n(&job->cancelled, __ATOMIC_ACQUIRE) == 0) {
                    int64_t now = sdr_net_mono_now_ms();
                    if (now >= end_t) break;
                    int sl = (int)((end_t - now > 10) ? 10 : (end_t - now));
                    (void)poll(NULL, 0, sl);
                }
            }
            if (__atomic_load_n(&job->cancelled, __ATOMIC_ACQUIRE) == 0) {
                iter = (void *)sdr_posix_resolve_connect_iter_ex(job->host, job->port, job->is_udp);
            }
        }

        int caller_cancelled = 0;
        pthread_mutex_lock(&g_posix_dns_mu);
        if (__atomic_load_n(&job->cancelled, __ATOMIC_ACQUIRE) != 0) {
            caller_cancelled = 1;
        } else {
            job->result_iter = iter;
        }
        pthread_mutex_unlock(&g_posix_dns_mu);

        if (caller_cancelled && iter != NULL) {
            sdr_net_tcp_connect_iter_close(iter);
        }
        if (job->wake_fn != NULL) {
            job->wake_fn(job->wake_ctx);
        }
        sdr_posix_dns_job_unref(job);
    }
}

void *sdr_net_dns_submit(const char *host, int32_t port, int32_t is_udp, sdr_dns_wake_fn wake_fn, void *wake_ctx)
{
    if (host == NULL || host[0] == '\0' || port < 0 || port > 65535) return NULL;
    sdr_posix_dns_job_t *job = (sdr_posix_dns_job_t *)calloc(1, sizeof(*job));
    if (job == NULL) return NULL;
    size_t hlen = strlen(host);
    job->host = (char *)malloc(hlen + 1u);
    if (job->host == NULL) { free(job); return NULL; }
    memcpy(job->host, host, hlen + 1u);
    job->port = port;
    job->is_udp = is_udp;
    job->refs = 2; /* caller + worker */
    job->wake_fn = wake_fn;
    job->wake_ctx = wake_ctx;

    int need_spawn = 0;
    int queue_full = 0;
    pthread_mutex_lock(&g_posix_dns_mu);
    if (g_posix_dns_qlen >= SDR_DNS_MAX_QUEUE) {
        queue_full = 1;
    } else {
        job->in_queue = 1;
        if (g_posix_dns_tail != NULL) g_posix_dns_tail->next = job;
        else g_posix_dns_head = job;
        g_posix_dns_tail = job;
        g_posix_dns_qlen++;
        if (g_posix_dns_idle > 0) {
            pthread_cond_signal(&g_posix_dns_cv);
        } else if ((g_posix_dns_live_workers + g_posix_dns_starting_workers) < SDR_DNS_MAX_WORKERS) {
            g_posix_dns_starting_workers++;
            need_spawn = 1;
        }
    }
    pthread_mutex_unlock(&g_posix_dns_mu);

    if (queue_full) {
        free(job->host);
        free(job);
        return NULL;
    }

    if (need_spawn) {
        int spawn_ok = 0;
        if (!sdr_posix_dns_consume_fail_spawn()) {
            pthread_t tid;
            pthread_attr_t attr;
            pthread_attr_init(&attr);
            pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);
            if (pthread_create(&tid, &attr, sdr_posix_dns_worker_main, NULL) == 0) {
                spawn_ok = 1;
            }
            pthread_attr_destroy(&attr);
        }
        if (spawn_ok) {
            /* Worker atomically transitions starting_workers -> live_workers on entry */
        } else {
            sdr_posix_dns_job_t *orphaned = NULL;
            pthread_mutex_lock(&g_posix_dns_mu);
            g_posix_dns_starting_workers--;
            if (g_posix_dns_live_workers == 0 && g_posix_dns_starting_workers == 0) {
                orphaned = g_posix_dns_head;
                g_posix_dns_head = NULL;
                g_posix_dns_tail = NULL;
                g_posix_dns_qlen = 0;
                for (sdr_posix_dns_job_t *cur = orphaned; cur != NULL; cur = cur->next) {
                    cur->in_queue = 0;
                }
            }
            pthread_mutex_unlock(&g_posix_dns_mu);
            while (orphaned != NULL) {
                sdr_posix_dns_job_t *nxt = orphaned->next;
                orphaned->next = NULL;
                if (orphaned->wake_fn != NULL) {
                    orphaned->wake_fn(orphaned->wake_ctx);
                }
                sdr_posix_dns_job_unref(orphaned);
                orphaned = nxt;
            }
        }
    }
    return (void *)job;
}

void *sdr_net_dns_take_iter(void *job_raw)
{
    sdr_posix_dns_job_t *job = (sdr_posix_dns_job_t *)job_raw;
    if (job == NULL) return NULL;
    pthread_mutex_lock(&g_posix_dns_mu);
    void *it = job->result_iter;
    job->result_iter = NULL;
    pthread_mutex_unlock(&g_posix_dns_mu);
    return it;
}

void sdr_net_dns_release(void *job_raw)
{
    sdr_posix_dns_job_t *job = (sdr_posix_dns_job_t *)job_raw;
    if (job == NULL) return;
    __atomic_store_n(&job->cancelled, 1, __ATOMIC_RELEASE);
    int unlinked_from_queue = 0;
    sdr_dns_wake_fn wake_fn = NULL;
    void *wake_ctx = NULL;
    pthread_mutex_lock(&g_posix_dns_mu);
    if (job->in_queue) {
        sdr_posix_dns_job_t **pp = &g_posix_dns_head;
        sdr_posix_dns_job_t *prev = NULL;
        while (*pp != NULL) {
            if (*pp == job) {
                *pp = job->next;
                if (g_posix_dns_tail == job) g_posix_dns_tail = prev;
                job->next = NULL;
                job->in_queue = 0;
                if (g_posix_dns_qlen > 0) g_posix_dns_qlen--;
                unlinked_from_queue = 1;
                wake_fn = job->wake_fn;
                wake_ctx = job->wake_ctx;
                break;
            }
            prev = *pp;
            pp = &(*pp)->next;
        }
    }
    pthread_mutex_unlock(&g_posix_dns_mu);
    if (unlinked_from_queue) {
        if (wake_fn != NULL) wake_fn(wake_ctx);
        sdr_posix_dns_job_unref(job);
    }
    sdr_posix_dns_job_unref(job);
}

#endif /* !defined(_WIN32) */

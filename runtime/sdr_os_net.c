/* Sidra Thin On-Demand TCP Socket Syscalls (`runtime/sdr_os_net.c`)
 *
 * Independent static-archive member pulled in only when a program uses `sys.net`.
 */

#if defined(_WIN32)

#include "include/sdr_os_io.h"
#include "include/sdr_win32_internal.h"
#include <stdio.h>

#if defined(_MSC_VER) || defined(__clang__)
#pragma comment(lib, "ws2_32.lib")
#endif

/* ---- Winsock2 TCP socket helpers (`sys.net`) with generational refcounted table ---- */

#define SDR_WIN_INLINE_POLLERS 4u

typedef struct {
    sdr_hslot_hdr_t hdr;
    SOCKET sock;
    WSAEVENT close_ev;
    WSAEVENT accept_ev;
    int is_listener;
    int nonblocking;
    int32_t read_timeout_ms;
    int32_t write_timeout_ms;
    int64_t read_wb_seq;
    int64_t write_wb_seq;
    int64_t inline_pollers[SDR_WIN_INLINE_POLLERS];
    int64_t *extra_pollers;
    uint32_t poller_count;
    uint32_t extra_cap;
} sdr_win_sock_slot_t;

static INIT_ONCE _wsa_once = INIT_ONCE_STATIC_INIT;
static sdr_htab_t _sock_tab = { SRWLOCK_INIT, NULL, 0u, sizeof(sdr_win_sock_slot_t), 0u };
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

static int32_t sdr_sock_alloc_fd_full(SOCKET s, WSAEVENT close_ev, WSAEVENT accept_ev, int is_listener, int nonblocking)
{
    void *raw = NULL;
    AcquireSRWLockExclusive(&_sock_tab.mu);
    int32_t tok = sdr_htab_alloc_locked(&_sock_tab, &raw);
    if (tok >= 0) {
        sdr_win_sock_slot_t *slot = (sdr_win_sock_slot_t *)raw;
        slot->sock = s;
        slot->close_ev = close_ev;
        slot->accept_ev = accept_ev;
        slot->is_listener = is_listener;
        slot->nonblocking = nonblocking;
        slot->read_timeout_ms = 0;
        slot->write_timeout_ms = 0;
        slot->read_wb_seq = 0;
        slot->write_wb_seq = 0;
        memset(slot->inline_pollers, 0, sizeof(slot->inline_pollers));
        slot->extra_pollers = NULL;
        slot->poller_count = 0u;
        slot->extra_cap = 0u;
    }
    ReleaseSRWLockExclusive(&_sock_tab.mu);
    return tok;
}

static int32_t sdr_sock_alloc_fd_ex(SOCKET s, WSAEVENT close_ev, WSAEVENT accept_ev)
{
    return sdr_sock_alloc_fd_full(s, close_ev, accept_ev, 1, 0);
}

static int32_t sdr_sock_alloc_fd(SOCKET s)
{
    return sdr_sock_alloc_fd_full(s, WSA_INVALID_EVENT, WSA_INVALID_EVENT, 0, 0);
}

static SOCKET sdr_sock_acquire_ex(int32_t tok, WSAEVENT *out_close_ev, WSAEVENT *out_accept_ev)
{
    if (out_close_ev != NULL) *out_close_ev = WSA_INVALID_EVENT;
    if (out_accept_ev != NULL) *out_accept_ev = WSA_INVALID_EVENT;
    AcquireSRWLockExclusive(&_sock_tab.mu);
    SOCKET s = INVALID_SOCKET;
    sdr_win_sock_slot_t *slot = (sdr_win_sock_slot_t *)sdr_htab_lookup_locked(&_sock_tab, tok, 1);
    if (slot != NULL) {
        slot->hdr.refs++;
        s = slot->sock;
        if (out_close_ev != NULL) *out_close_ev = slot->close_ev;
        if (out_accept_ev != NULL) *out_accept_ev = slot->accept_ev;
    }
    ReleaseSRWLockExclusive(&_sock_tab.mu);
    return s;
}

static SOCKET sdr_sock_acquire(int32_t tok)
{
    return sdr_sock_acquire_ex(tok, NULL, NULL);
}

static int32_t sdr_sock_release(int32_t tok)
{
    SOCKET to_close = INVALID_SOCKET;
    WSAEVENT ev_close = WSA_INVALID_EVENT;
    WSAEVENT ev_accept = WSA_INVALID_EVENT;
    int64_t *to_free_pollers = NULL;
    void *raw = NULL;
    AcquireSRWLockExclusive(&_sock_tab.mu);
    if (sdr_htab_drop_ref_locked(&_sock_tab, tok, &raw)) {
        sdr_win_sock_slot_t *slot = (sdr_win_sock_slot_t *)raw;
        to_close = slot->sock;
        ev_close = slot->close_ev;
        ev_accept = slot->accept_ev;
        to_free_pollers = slot->extra_pollers;
        slot->sock = INVALID_SOCKET;
        slot->close_ev = WSA_INVALID_EVENT;
        slot->accept_ev = WSA_INVALID_EVENT;
        slot->extra_pollers = NULL;
        slot->poller_count = 0u;
        slot->extra_cap = 0u;
    }
    ReleaseSRWLockExclusive(&_sock_tab.mu);
    free(to_free_pollers);
    if (to_close != INVALID_SOCKET) {
        (void)WSAEventSelect(to_close, NULL, 0);
    }
    if (ev_accept != WSA_INVALID_EVENT && ev_accept != NULL) {
        (void)WSACloseEvent(ev_accept);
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

SOCKET sdr_net_win_acquire_socket(int32_t tok)
{
    return sdr_sock_acquire(tok);
}

void sdr_net_win_release_socket(int32_t tok)
{
    (void)sdr_sock_release(tok);
}

int sdr_net_win_read_edge_seqs(int32_t tok, int64_t *out_read_seq, int64_t *out_write_seq)
{
    int ok = 0;
    AcquireSRWLockExclusive(&_sock_tab.mu);
    sdr_win_sock_slot_t *slot = (sdr_win_sock_slot_t *)sdr_htab_lookup_locked(&_sock_tab, tok, 1);
    if (slot != NULL) {
        if (out_read_seq != NULL) *out_read_seq = slot->read_wb_seq;
        if (out_write_seq != NULL) *out_write_seq = slot->write_wb_seq;
        ok = 1;
    }
    ReleaseSRWLockExclusive(&_sock_tab.mu);
    return ok;
}

static int64_t sdr_win_slot_poller_at(const sdr_win_sock_slot_t *slot, uint32_t i)
{
    if (i < SDR_WIN_INLINE_POLLERS) return slot->inline_pollers[i];
    return slot->extra_pollers[i - SDR_WIN_INLINE_POLLERS];
}

static void sdr_win_slot_poller_set(sdr_win_sock_slot_t *slot, uint32_t i, int64_t h)
{
    if (i < SDR_WIN_INLINE_POLLERS) slot->inline_pollers[i] = h;
    else slot->extra_pollers[i - SDR_WIN_INLINE_POLLERS] = h;
}

int sdr_net_win_subscribe_edge_poller(int32_t tok, int64_t poller_handle)
{
    if (poller_handle <= 0) return 0;
    int ok = 0;
    AcquireSRWLockExclusive(&_sock_tab.mu);
    sdr_win_sock_slot_t *slot = (sdr_win_sock_slot_t *)sdr_htab_lookup_locked(&_sock_tab, tok, 1);
    if (slot != NULL) {
        int exists = 0;
        for (uint32_t i = 0; i < slot->poller_count; i++) {
            if (sdr_win_slot_poller_at(slot, i) == poller_handle) {
                exists = 1;
                break;
            }
        }
        if (exists) {
            ok = 1;
        } else if (slot->poller_count < SDR_WIN_INLINE_POLLERS) {
            slot->inline_pollers[slot->poller_count++] = poller_handle;
            ok = 1;
        } else {
            uint32_t extra_idx = slot->poller_count - SDR_WIN_INLINE_POLLERS;
            if (extra_idx >= slot->extra_cap) {
                uint32_t ncap = (slot->extra_cap == 0u) ? 8u : (slot->extra_cap * 2u);
                int64_t *np = (int64_t *)realloc(slot->extra_pollers, (size_t)ncap * sizeof(int64_t));
                if (np != NULL) {
                    slot->extra_pollers = np;
                    slot->extra_cap = ncap;
                }
            }
            if (extra_idx < slot->extra_cap) {
                slot->extra_pollers[extra_idx] = poller_handle;
                slot->poller_count++;
                ok = 1;
            }
        }
    }
    ReleaseSRWLockExclusive(&_sock_tab.mu);
    return ok;
}

void sdr_net_win_unsubscribe_edge_poller(int32_t tok, int64_t poller_handle)
{
    if (poller_handle <= 0) return;
    AcquireSRWLockExclusive(&_sock_tab.mu);
    sdr_win_sock_slot_t *slot = (sdr_win_sock_slot_t *)sdr_htab_lookup_locked(&_sock_tab, tok, 0);
    if (slot != NULL) {
        for (uint32_t i = 0; i < slot->poller_count; i++) {
            if (sdr_win_slot_poller_at(slot, i) == poller_handle) {
                uint32_t last = slot->poller_count - 1u;
                if (i != last) {
                    sdr_win_slot_poller_set(slot, i, sdr_win_slot_poller_at(slot, last));
                }
                sdr_win_slot_poller_set(slot, last, 0);
                slot->poller_count--;
                break;
            }
        }
    }
    ReleaseSRWLockExclusive(&_sock_tab.mu);
}

void sdr_net_win_set_edge_nudge_hook(sdr_win_edge_nudge_fn fn)
{
    InterlockedExchangePointer(&_edge_nudge_hook, (PVOID)fn);
}

static void sdr_sock_note_wouldblock(int32_t tok, int is_write)
{
    int64_t stack_targets[16];
    int64_t *targets = stack_targets;
    uint32_t ntargets = 0u;

    AcquireSRWLockExclusive(&_sock_tab.mu);
    sdr_win_sock_slot_t *slot = (sdr_win_sock_slot_t *)sdr_htab_lookup_locked(&_sock_tab, tok, 1);
    if (slot != NULL) {
        if (is_write) slot->write_wb_seq++;
        else slot->read_wb_seq++;
        if (slot->poller_count > 0u) {
            if (slot->poller_count > 16u) {
                targets = (int64_t *)malloc((size_t)slot->poller_count * sizeof(int64_t));
            }
            if (targets != NULL) {
                for (uint32_t i = 0; i < slot->poller_count; i++) {
                    targets[ntargets++] = sdr_win_slot_poller_at(slot, i);
                }
            }
        }
    }
    ReleaseSRWLockExclusive(&_sock_tab.mu);

    if (ntargets > 0u) {
        sdr_win_edge_nudge_fn fn = (sdr_win_edge_nudge_fn)InterlockedCompareExchangePointer(&_edge_nudge_hook, NULL, NULL);
        if (fn != NULL) {
            for (uint32_t i = 0; i < ntargets; i++) {
                if (targets[i] != 0) fn(targets[i]);
            }
        }
    }
    if (targets != NULL && targets != stack_targets) free(targets);
}

static int sdr_win_sock_is_user_nb(int32_t tok)
{
    int nb = 0;
    AcquireSRWLockExclusive(&_sock_tab.mu);
    sdr_win_sock_slot_t *slot = (sdr_win_sock_slot_t *)sdr_htab_lookup_locked(&_sock_tab, tok, 1);
    if (slot != NULL) nb = slot->nonblocking;
    ReleaseSRWLockExclusive(&_sock_tab.mu);
    return nb;
}

static int sdr_win_sock_is_closing(int32_t tok)
{
    int closing = 1;
    AcquireSRWLockExclusive(&_sock_tab.mu);
    sdr_win_sock_slot_t *slot = (sdr_win_sock_slot_t *)sdr_htab_lookup_locked(&_sock_tab, tok, 1);
    if (slot != NULL) closing = 0;
    ReleaseSRWLockExclusive(&_sock_tab.mu);
    return closing;
}

static int32_t sdr_win_sock_get_timeout_ms(int32_t tok, int is_write)
{
    int32_t ms = 0;
    AcquireSRWLockExclusive(&_sock_tab.mu);
    sdr_win_sock_slot_t *slot = (sdr_win_sock_slot_t *)sdr_htab_lookup_locked(&_sock_tab, tok, 1);
    if (slot != NULL) ms = is_write ? slot->write_timeout_ms : slot->read_timeout_ms;
    ReleaseSRWLockExclusive(&_sock_tab.mu);
    return ms;
}

static int sdr_win_wait_ready(SOCKET s, int is_write, ULONGLONG deadline, int has_deadline)
{
    for (;;) {
        fd_set rwset;
        fd_set eset;
        FD_ZERO(&rwset);
        FD_ZERO(&eset);
        FD_SET(s, &rwset);
        FD_SET(s, &eset);
        struct timeval tv;
        struct timeval *tv_ptr = NULL;
        if (has_deadline) {
            ULONGLONG now = GetTickCount64();
            if (now >= deadline) return 0;
            ULONGLONG rem = deadline - now;
            tv.tv_sec = (long)(rem / 1000ULL);
            tv.tv_usec = (long)((rem % 1000ULL) * 1000ULL);
            tv_ptr = &tv;
        }
        int rc = is_write ? select(0, NULL, &rwset, &eset, tv_ptr)
                          : select(0, &rwset, NULL, &eset, tv_ptr);
        if (rc > 0) return 1;
        if (rc == 0) return 0;
        if (WSAGetLastError() == WSAEINTR) continue;
        return -1;
    }
}

static void sdr_configure_socket(SOCKET s)
{
    (void)SetHandleInformation((HANDLE)s, HANDLE_FLAG_INHERIT, 0);
    int one = 1;
    setsockopt(s, IPPROTO_TCP, TCP_NODELAY, (const char *)&one, (int)sizeof(one));
}

int32_t sdr_net_tcp_listen(const char *host, int32_t port, int32_t backlog)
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
    int32_t fd = sdr_sock_alloc_fd_ex(s, close_ev, accept_ev);
    if (fd < 0) {
        (void)WSAEventSelect(s, NULL, 0);
        (void)WSACloseEvent(accept_ev);
        (void)WSACloseEvent(close_ev);
        closesocket(s);
    }
    return fd;
}

int32_t sdr_net_tcp_local_port(int32_t fd)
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

int32_t sdr_net_tcp_accept(int32_t listen_fd)
{
    WSAEVENT close_ev = WSA_INVALID_EVENT;
    WSAEVENT accept_ev = WSA_INVALID_EVENT;
    SOCKET ls = sdr_sock_acquire_ex(listen_fd, &close_ev, &accept_ev);
    if (ls == INVALID_SOCKET) return -1;
    if (accept_ev == WSA_INVALID_EVENT || accept_ev == NULL) {
        (void)sdr_sock_release(listen_fd);
        return -1;
    }

    int32_t res = -1;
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
        if (sdr_win_sock_is_user_nb(listen_fd)) break;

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

int32_t sdr_net_tcp_connect(const char *host, int32_t port)
{
    if (host == NULL || port <= 0 || port > 65535) return -1;
    if (!sdr_ensure_wsa()) return -1;
    char port_str[16];
    snprintf(port_str, sizeof(port_str), "%d", port);

    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_INET;
    hints.ai_socktype = SOCK_STREAM;

    struct addrinfo *res = NULL;
    if (getaddrinfo(host, port_str, &hints, &res) != 0 || res == NULL) {
        return -1;
    }

    SOCKET connected = INVALID_SOCKET;
    for (struct addrinfo *p = res; p != NULL; p = p->ai_next) {
        SOCKET cand = socket(p->ai_family, p->ai_socktype, p->ai_protocol);
        if (cand == INVALID_SOCKET) continue;
        (void)SetHandleInformation((HANDLE)cand, HANDLE_FLAG_INHERIT, 0);
        if (connect(cand, p->ai_addr, (int)p->ai_addrlen) == 0) {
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
    freeaddrinfo(res);
    if (connected == INVALID_SOCKET) return -1;
    int32_t fd = sdr_sock_alloc_fd(connected);
    if (fd < 0) closesocket(connected);
    return fd;
}

static int32_t sdr_net_tcp_recv_flags(int32_t fd, void *buf, int32_t cap, int flags)
{
    if (buf == NULL || cap <= 0) return 0;
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return -1;
    int32_t tms = sdr_win_sock_get_timeout_ms(fd, 0);
    int has_deadline = (tms > 0);
    ULONGLONG deadline = has_deadline ? (GetTickCount64() + (ULONGLONG)tms) : 0ULL;
    int32_t out = -1;
    for (;;) {
        int n = recv(s, (char *)buf, cap, flags);
        if (n >= 0) { out = (int32_t)n; break; }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            if (sdr_win_sock_is_user_nb(fd) || sdr_win_sock_is_closing(fd)) break;
            int w = sdr_win_wait_ready(s, 0, deadline, has_deadline);
            if (w > 0) continue;
            break;
        }
        break;
    }
    sdr_sock_release(fd);
    return out;
}

int32_t sdr_net_tcp_read(int32_t fd, void *buf, int32_t cap)
{
    return sdr_net_tcp_recv_flags(fd, buf, cap, 0);
}

int32_t sdr_net_tcp_peek(int32_t fd, void *buf, int32_t cap)
{
    return sdr_net_tcp_recv_flags(fd, buf, cap, MSG_PEEK);
}

int32_t sdr_net_tcp_write(int32_t fd, const void *buf, int32_t len)
{
    if (buf == NULL || len <= 0) return 0;
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return -1;
    int32_t tms = sdr_win_sock_get_timeout_ms(fd, 1);
    int has_deadline = (tms > 0);
    ULONGLONG deadline = has_deadline ? (GetTickCount64() + (ULONGLONG)tms) : 0ULL;
    int32_t out = -1;
    for (;;) {
        int n = send(s, (const char *)buf, len, 0);
        if (n >= 0) { out = (int32_t)n; break; }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            if (sdr_win_sock_is_user_nb(fd) || sdr_win_sock_is_closing(fd)) break;
            int w = sdr_win_wait_ready(s, 1, deadline, has_deadline);
            if (w > 0) continue;
            break;
        }
        break;
    }
    sdr_sock_release(fd);
    return out;
}

static int32_t sdr_net_tcp_set_timeout_opt(int32_t fd, int optname, int32_t ms)
{
    int32_t norm_ms = (ms <= 0) ? 0 : ms;
    SOCKET s = INVALID_SOCKET;
    AcquireSRWLockExclusive(&_sock_tab.mu);
    sdr_win_sock_slot_t *slot = (sdr_win_sock_slot_t *)sdr_htab_lookup_locked(&_sock_tab, fd, 1);
    if (slot != NULL) {
        slot->hdr.refs++;
        s = slot->sock;
        if (optname == SO_RCVTIMEO) slot->read_timeout_ms = norm_ms;
        else if (optname == SO_SNDTIMEO) slot->write_timeout_ms = norm_ms;
    }
    ReleaseSRWLockExclusive(&_sock_tab.mu);
    if (s == INVALID_SOCKET) return -1;
    DWORD timeout_ms = (DWORD)norm_ms;
    int rc = setsockopt(s, SOL_SOCKET, optname, (const char *)&timeout_ms, (int)sizeof(timeout_ms));
    (void)sdr_sock_release(fd);
    return (rc == 0) ? 0 : -1;
}

int32_t sdr_net_tcp_set_read_timeout(int32_t fd, int32_t ms)
{
    return sdr_net_tcp_set_timeout_opt(fd, SO_RCVTIMEO, ms);
}

int32_t sdr_net_tcp_set_write_timeout(int32_t fd, int32_t ms)
{
    return sdr_net_tcp_set_timeout_opt(fd, SO_SNDTIMEO, ms);
}

int32_t sdr_net_tcp_set_nodelay(int32_t fd, int32_t enabled)
{
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return -1;
    int flag = enabled ? 1 : 0;
    int rc = setsockopt(s, IPPROTO_TCP, TCP_NODELAY, (const char *)&flag, (int)sizeof(flag));
    (void)sdr_sock_release(fd);
    return (rc == 0) ? 0 : -1;
}

int32_t sdr_net_tcp_shutdown(int32_t fd, int32_t how)
{
    int sd_how;
    if (how == 0) sd_how = SD_RECEIVE;
    else if (how == 1) sd_how = SD_SEND;
    else if (how == 2) sd_how = SD_BOTH;
    else return -1;
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return -1;
    int rc = shutdown(s, sd_how);
    (void)sdr_sock_release(fd);
    return (rc == 0) ? 0 : -1;
}

int32_t sdr_net_tcp_close(int32_t fd)
{
    if (fd < 0) return 0;
    SOCKET to_cancel = INVALID_SOCKET;
    WSAEVENT to_wake = WSA_INVALID_EVENT;
    int owned = 0;
    AcquireSRWLockExclusive(&_sock_tab.mu);
    sdr_win_sock_slot_t *slot = (sdr_win_sock_slot_t *)sdr_htab_lookup_locked(&_sock_tab, fd, 1);
    if (slot != NULL) {
        slot->hdr.closing = 1;
        /* Retain the owner ref across shutdown/WSASetEvent so no concurrent release can closesocket early */
        to_cancel = slot->sock;
        to_wake = slot->close_ev;
        owned = 1;
    }
    ReleaseSRWLockExclusive(&_sock_tab.mu);
    if (!owned) return 0;
    if (to_cancel != INVALID_SOCKET) {
        (void)shutdown(to_cancel, SD_BOTH);
    }
    if (to_wake != WSA_INVALID_EVENT && to_wake != NULL) {
        (void)WSASetEvent(to_wake);
    }
    return sdr_sock_release(fd);
}

int32_t sdr_net_tcp_set_nonblocking(int32_t fd, int32_t enabled)
{
    /* All managed Windows sockets remain permanently non-blocking at the OS level
     * (FIONBIO=1, and listeners keep their WSAEventSelect intact for concurrent tcpAccept).
     * Toggling logical nonblocking updates only the PAL slot state with zero mode-switch race. */
    int32_t res = SDR_IO_CLOSED;
    AcquireSRWLockExclusive(&_sock_tab.mu);
    sdr_win_sock_slot_t *slot = (sdr_win_sock_slot_t *)sdr_htab_lookup_locked(&_sock_tab, fd, 1);
    if (slot != NULL) {
        slot->nonblocking = enabled ? 1 : 0;
        res = SDR_IO_OK;
    }
    ReleaseSRWLockExclusive(&_sock_tab.mu);
    return res;
}

int32_t sdr_net_tcp_try_accept(int32_t listen_fd)
{
    SOCKET ls = sdr_sock_acquire(listen_fd);
    if (ls == INVALID_SOCKET) return SDR_IO_CLOSED;
    int32_t res = SDR_IO_ERR_GENERIC;
    for (;;) {
        SOCKET client = accept(ls, NULL, NULL);
        if (client != INVALID_SOCKET) {
            (void)WSAEventSelect(client, NULL, 0);
            u_long nb = 1u;
            if (ioctlsocket(client, FIONBIO, &nb) != 0) {
                int nb_err = WSAGetLastError();
                closesocket(client);
                res = sdr_io_err_from_wsa(nb_err);
                break;
            }
            sdr_configure_socket(client);
            res = sdr_sock_alloc_fd_full(client, WSA_INVALID_EVENT, WSA_INVALID_EVENT, 0, 1);
            if (res < 0) {
                closesocket(client);
                res = SDR_IO_ERR_GENERIC;
            }
            break;
        }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            sdr_sock_note_wouldblock(listen_fd, 0);
            res = SDR_IO_WOULDBLOCK;
            break;
        }
        res = sdr_io_err_from_wsa(err);
        break;
    }
    (void)sdr_sock_release(listen_fd);
    return res;
}

int32_t sdr_net_tcp_try_read(int32_t fd, void *buf, int32_t cap)
{
    if (buf == NULL || cap <= 0) return 0;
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

int32_t sdr_net_tcp_try_write(int32_t fd, const void *buf, int32_t len)
{
    if (buf == NULL || len <= 0) return 0;
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return SDR_IO_CLOSED;
    int32_t out = SDR_IO_ERR_GENERIC;
    for (;;) {
        int n = send(s, (const char *)buf, len, 0);
        if (n >= 0) { out = (int32_t)n; break; }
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

int32_t sdr_net_tcp_connect_nonblocking(const char *host, int32_t port)
{
    if (host == NULL || port <= 0 || port > 65535) return SDR_IO_INVALID_ARG;
    if (!sdr_ensure_wsa()) return SDR_IO_ERR_GENERIC;
    char port_str[16];
    snprintf(port_str, sizeof(port_str), "%d", port);

    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_INET;
    hints.ai_socktype = SOCK_STREAM;

    struct addrinfo *res = NULL;
    if (getaddrinfo(host, port_str, &hints, &res) != 0 || res == NULL) {
        return SDR_IO_INVALID_ARG;
    }

    SOCKET connected = INVALID_SOCKET;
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
            break;
        }
        int err = WSAGetLastError();
        if (err == WSAEWOULDBLOCK || err == WSAEINPROGRESS) {
            connected = cand;
            break;
        }
        last_err = err;
        closesocket(cand);
    }
    freeaddrinfo(res);
    if (connected == INVALID_SOCKET) return sdr_io_err_from_wsa(last_err);
    int32_t fd = sdr_sock_alloc_fd_full(connected, WSA_INVALID_EVENT, WSA_INVALID_EVENT, 0, 1);
    if (fd < 0) {
        closesocket(connected);
        return SDR_IO_ERR_GENERIC;
    }
    return fd;
}

int32_t sdr_net_tcp_take_error(int32_t fd)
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

#include "include/sdr_os_io.h"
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

/* ---- POSIX TCP socket helpers (`sys.net`) ----
 *
 * All managed `sys.net` sockets (listeners and streams) stay permanently `O_NONBLOCK` at the OS
 * kernel level so `tcpTryAccept` / `tcpTryRead` / `tcpTryWrite` NEVER block regardless of whether
 * `tcpSetNonBlocking` was called or toggled. Logical blocking APIs (`tcpAccept`, `tcpRead`,
 * `tcpPeek`, `tcpWrite`) perform a fast non-blocking attempt first and, when `user_nb == 0`,
 * wait via `poll(2)` honoring `SO_RCVTIMEO` / `SO_SNDTIMEO`.
 */

#define SDR_POSIX_FD_USER_NB    1u
#define SDR_POSIX_FD_LISTENER   2u

typedef struct {
    int wake_r;
    int wake_w;
    int closing;
    int refs;
} sdr_posix_listener_t;

static pthread_mutex_t g_posix_fd_mu = PTHREAD_MUTEX_INITIALIZER;
static uint8_t *g_posix_fd_flags = NULL;
static sdr_posix_listener_t **g_posix_listeners = NULL;
static int g_posix_fd_cap = 0;

static int sdr_posix_fd_ensure_cap_locked(int fd)
{
    if (fd < 0) return 0;
    if (fd < g_posix_fd_cap) return 1;
    int ncap = (g_posix_fd_cap == 0) ? 64 : g_posix_fd_cap;
    while (ncap <= fd) {
        if (ncap > INT_MAX / 2) { ncap = fd + 1; break; }
        ncap *= 2;
    }
    uint8_t *nf = (uint8_t *)realloc(g_posix_fd_flags, (size_t)ncap * sizeof(uint8_t));
    if (nf == NULL) return 0;
    memset(nf + g_posix_fd_cap, 0, (size_t)(ncap - g_posix_fd_cap) * sizeof(uint8_t));
    g_posix_fd_flags = nf;

    sdr_posix_listener_t **nl = (sdr_posix_listener_t **)realloc(
        g_posix_listeners,
        (size_t)ncap * sizeof(sdr_posix_listener_t *)
    );
    if (nl == NULL) return 0;
    memset(nl + g_posix_fd_cap, 0, (size_t)(ncap - g_posix_fd_cap) * sizeof(sdr_posix_listener_t *));
    g_posix_listeners = nl;
    g_posix_fd_cap = ncap;
    return 1;
}

static void sdr_posix_listener_release(sdr_posix_listener_t *lst)
{
    if (lst == NULL) return;
    int do_free = 0;
    int wr = -1;
    int ww = -1;
    pthread_mutex_lock(&g_posix_fd_mu);
    if (lst->refs > 0) lst->refs--;
    if (lst->refs == 0) {
        do_free = 1;
        wr = lst->wake_r;
        ww = lst->wake_w;
        lst->wake_r = -1;
        lst->wake_w = -1;
    }
    pthread_mutex_unlock(&g_posix_fd_mu);
    if (do_free) {
        if (ww >= 0) (void)close(ww);
        if (wr >= 0) (void)close(wr);
        free(lst);
    }
}

static sdr_posix_listener_t *sdr_posix_listener_acquire(int fd)
{
    if (fd < 0) return NULL;
    sdr_posix_listener_t *lst = NULL;
    pthread_mutex_lock(&g_posix_fd_mu);
    if (fd < g_posix_fd_cap) {
        sdr_posix_listener_t *cand = g_posix_listeners[fd];
        if (cand != NULL && !__atomic_load_n(&cand->closing, __ATOMIC_ACQUIRE)) {
            cand->refs++;
            lst = cand;
        }
    }
    pthread_mutex_unlock(&g_posix_fd_mu);
    return lst;
}

static void sdr_posix_fd_set_flags(int fd, uint8_t flags)
{
    if (fd < 0) return;
    pthread_mutex_lock(&g_posix_fd_mu);
    if (sdr_posix_fd_ensure_cap_locked(fd)) {
        g_posix_fd_flags[fd] = flags;
    }
    pthread_mutex_unlock(&g_posix_fd_mu);
}

static int sdr_posix_fd_install_listener(int fd, sdr_posix_listener_t *lst)
{
    if (fd < 0 || lst == NULL) return 0;
    sdr_posix_listener_t *stale = NULL;
    int ok = 0;
    pthread_mutex_lock(&g_posix_fd_mu);
    if (sdr_posix_fd_ensure_cap_locked(fd)) {
        stale = g_posix_listeners[fd];
        g_posix_listeners[fd] = lst;
        g_posix_fd_flags[fd] = (uint8_t)SDR_POSIX_FD_LISTENER;
        ok = 1;
    }
    pthread_mutex_unlock(&g_posix_fd_mu);
    if (stale != NULL) {
        sdr_posix_listener_release(stale);
    }
    return ok;
}

static void sdr_posix_fd_set_user_nb(int fd, int enabled)
{
    if (fd < 0) return;
    pthread_mutex_lock(&g_posix_fd_mu);
    if (sdr_posix_fd_ensure_cap_locked(fd)) {
        if (enabled) g_posix_fd_flags[fd] |= (uint8_t)SDR_POSIX_FD_USER_NB;
        else g_posix_fd_flags[fd] &= (uint8_t)(~SDR_POSIX_FD_USER_NB);
    }
    pthread_mutex_unlock(&g_posix_fd_mu);
}

static uint8_t sdr_posix_fd_get_flags(int fd)
{
    uint8_t f = 0u;
    if (fd < 0) return f;
    pthread_mutex_lock(&g_posix_fd_mu);
    if (fd < g_posix_fd_cap) f = g_posix_fd_flags[fd];
    pthread_mutex_unlock(&g_posix_fd_mu);
    return f;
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

static int sdr_posix_wait_fd(int fd, short events, int has_deadline, int64_t deadline)
{
    for (;;) {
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
        if (r > 0) return 1;
        if (r == 0) return 0;
        if (errno == EINTR) {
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

int32_t sdr_net_tcp_listen(const char *host, int32_t port, int32_t backlog)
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
    sdr_posix_listener_t *lst = (sdr_posix_listener_t *)calloc(1, sizeof(sdr_posix_listener_t));
    if (lst == NULL) {
        close(pfd[0]);
        close(pfd[1]);
        close(fd);
        return -1;
    }
    lst->wake_r = pfd[0];
    lst->wake_w = pfd[1];
    lst->closing = 0;
    lst->refs = 1;
    if (!sdr_posix_fd_install_listener(fd, lst)) {
        sdr_posix_listener_release(lst);
        close(fd);
        return -1;
    }
    return (int32_t)fd;
}

int32_t sdr_net_tcp_local_port(int32_t fd)
{
    struct sockaddr_in addr;
    socklen_t len = sizeof(addr);
    memset(&addr, 0, sizeof(addr));
    if (getsockname(fd, (struct sockaddr *)&addr, &len) != 0) return -1;
    return (int32_t)ntohs(addr.sin_port);
}

int32_t sdr_net_tcp_accept(int32_t listen_fd)
{
    if (listen_fd < 0) return -1;
    sdr_posix_listener_t *lst = sdr_posix_listener_acquire(listen_fd);
    if (lst == NULL) return -1;

    int tms = -1;
    int tms_loaded = 0;
    int has_deadline = 0;
    int64_t deadline = 0;
    int32_t res = -1;

    for (;;) {
        if (__atomic_load_n(&lst->closing, __ATOMIC_ACQUIRE) != 0) {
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
            sdr_configure_socket(client);
#if !(defined(__linux__) && defined(SOCK_CLOEXEC) && defined(SOCK_NONBLOCK))
            if (sdr_set_nonblocking_fd(client, 1) != SDR_IO_OK) {
                close(client);
                break;
            }
#endif
            sdr_posix_fd_set_flags(client, 0u);
            res = (int32_t)client;
            break;
        }
        int err = errno;
        if (err == EINTR) continue;
        if (err == EAGAIN || err == EWOULDBLOCK) {
            if ((sdr_posix_fd_get_flags(listen_fd) & SDR_POSIX_FD_USER_NB) != 0u) {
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
            pfds[1].fd = lst->wake_r;
            pfds[1].events = POLLIN;
            pfds[1].revents = 0;
            int r = poll(pfds, 2, wait_ms);
            if (r < 0) {
                if (errno == EINTR) continue;
                break;
            }
            if (r == 0) break;
            if (pfds[1].revents != 0 || __atomic_load_n(&lst->closing, __ATOMIC_ACQUIRE) != 0) {
                break;
            }
            if ((pfds[0].revents & (POLLNVAL | POLLERR | POLLHUP)) != 0) {
                break;
            }
            continue;
        }
        break;
    }

    sdr_posix_listener_release(lst);
    return res;
}

int32_t sdr_net_tcp_connect(const char *host, int32_t port)
{
    if (host == NULL || port <= 0 || port > 65535) return -1;
    char port_str[16];
    snprintf(port_str, sizeof(port_str), "%d", port);

    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_INET;
    hints.ai_socktype = SOCK_STREAM;

    struct addrinfo *res = NULL;
    if (getaddrinfo(host, port_str, &hints, &res) != 0 || res == NULL) {
        return -1;
    }

    int fd = -1;
    for (struct addrinfo *p = res; p != NULL; p = p->ai_next) {
        int sock_type = p->ai_socktype;
#ifdef SOCK_CLOEXEC
        sock_type |= SOCK_CLOEXEC;
#endif
        int cand = socket(p->ai_family, sock_type, p->ai_protocol);
        if (cand < 0) continue;
        sdr_set_cloexec(cand);
        if (connect(cand, p->ai_addr, p->ai_addrlen) == 0) {
            sdr_configure_socket(cand);
            if (sdr_set_nonblocking_fd(cand, 1) != SDR_IO_OK) {
                close(cand);
                continue;
            }
            sdr_posix_fd_set_flags(cand, 0u);
            fd = cand;
            break;
        }
        close(cand);
    }
    freeaddrinfo(res);
    return (int32_t)fd;
}

static int32_t sdr_net_tcp_recv_flags(int32_t fd, void *buf, int32_t cap, int flags)
{
    if (buf == NULL || cap <= 0) return 0;
    if (fd < 0) return -1;
    int tms = -1;
    int tms_loaded = 0;
    int has_deadline = 0;
    int64_t deadline = 0;
    for (;;) {
        ssize_t n = recv(fd, buf, (size_t)cap, flags);
        if (n >= 0) return (int32_t)n;
        int err = errno;
        if (err == EINTR) continue;
        if (err == EAGAIN || err == EWOULDBLOCK) {
            if ((sdr_posix_fd_get_flags(fd) & SDR_POSIX_FD_USER_NB) != 0u) return -1;
            if (!tms_loaded) {
                tms = sdr_posix_get_timeout_ms(fd, SO_RCVTIMEO);
                has_deadline = (tms > 0);
                if (has_deadline) deadline = sdr_net_mono_now_ms() + (int64_t)tms;
                tms_loaded = 1;
            }
            if (sdr_posix_wait_fd(fd, POLLIN, has_deadline, deadline) > 0) continue;
            return -1;
        }
        return -1;
    }
}

int32_t sdr_net_tcp_read(int32_t fd, void *buf, int32_t cap)
{
    return sdr_net_tcp_recv_flags(fd, buf, cap, 0);
}

int32_t sdr_net_tcp_peek(int32_t fd, void *buf, int32_t cap)
{
    return sdr_net_tcp_recv_flags(fd, buf, cap, MSG_PEEK);
}

int32_t sdr_net_tcp_write(int32_t fd, const void *buf, int32_t len)
{
    if (buf == NULL || len <= 0) return 0;
    if (fd < 0) return -1;
    int flags = 0;
#ifdef MSG_NOSIGNAL
    flags = MSG_NOSIGNAL;
#endif
    int tms = -1;
    int tms_loaded = 0;
    int has_deadline = 0;
    int64_t deadline = 0;
    for (;;) {
        ssize_t n = send(fd, buf, (size_t)len, flags);
        if (n >= 0) return (int32_t)n;
        int err = errno;
        if (err == EINTR) continue;
        if (err == EAGAIN || err == EWOULDBLOCK) {
            if ((sdr_posix_fd_get_flags(fd) & SDR_POSIX_FD_USER_NB) != 0u) return -1;
            if (!tms_loaded) {
                tms = sdr_posix_get_timeout_ms(fd, SO_SNDTIMEO);
                has_deadline = (tms > 0);
                if (has_deadline) deadline = sdr_net_mono_now_ms() + (int64_t)tms;
                tms_loaded = 1;
            }
            if (sdr_posix_wait_fd(fd, POLLOUT, has_deadline, deadline) > 0) continue;
            return -1;
        }
        return -1;
    }
}

int32_t sdr_net_tcp_close(int32_t fd)
{
    if (fd < 0) return 0;
    sdr_posix_listener_t *lst = NULL;
    int wake_w = -1;
    pthread_mutex_lock(&g_posix_fd_mu);
    if (fd < g_posix_fd_cap) {
        g_posix_fd_flags[fd] = 0u;
        lst = g_posix_listeners[fd];
        g_posix_listeners[fd] = NULL;
        if (lst != NULL) {
            __atomic_store_n(&lst->closing, 1, __ATOMIC_RELEASE);
            wake_w = lst->wake_w;
            lst->wake_w = -1;
        }
    }
    pthread_mutex_unlock(&g_posix_fd_mu);
    if (wake_w >= 0) {
        /* Closing the write end of the listener pipe broadcasts POLLHUP to all blocked tcpAccept waiters */
        (void)close(wake_w);
    }
    /* Wake any thread blocked inside poll() on a connected stream socket */
    (void)shutdown(fd, SHUT_RDWR);
    int rc = close(fd);
    if (lst != NULL) {
        sdr_posix_listener_release(lst);
    }
    return (int32_t)rc;
}

static int32_t sdr_net_tcp_set_timeout_opt(int32_t fd, int optname, int32_t ms)
{
    if (fd < 0) return -1;
    struct timeval tv;
    if (ms <= 0) {
        tv.tv_sec = 0;
        tv.tv_usec = 0;
    } else {
        tv.tv_sec = (time_t)(ms / 1000);
        tv.tv_usec = (suseconds_t)((ms % 1000) * 1000);
    }
    return (setsockopt(fd, SOL_SOCKET, optname, &tv, sizeof(tv)) == 0) ? 0 : -1;
}

int32_t sdr_net_tcp_set_read_timeout(int32_t fd, int32_t ms)
{
    return sdr_net_tcp_set_timeout_opt(fd, SO_RCVTIMEO, ms);
}

int32_t sdr_net_tcp_set_write_timeout(int32_t fd, int32_t ms)
{
    return sdr_net_tcp_set_timeout_opt(fd, SO_SNDTIMEO, ms);
}

int32_t sdr_net_tcp_set_nodelay(int32_t fd, int32_t enabled)
{
    if (fd < 0) return -1;
    int flag = enabled ? 1 : 0;
    return (setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &flag, sizeof(flag)) == 0) ? 0 : -1;
}

int32_t sdr_net_tcp_shutdown(int32_t fd, int32_t how)
{
    if (fd < 0) return -1;
    int sd_how;
    if (how == 0) sd_how = SHUT_RD;
    else if (how == 1) sd_how = SHUT_WR;
    else if (how == 2) sd_how = SHUT_RDWR;
    else return -1;
    return (shutdown(fd, sd_how) == 0) ? 0 : -1;
}

int32_t sdr_net_tcp_set_nonblocking(int32_t fd, int32_t enabled)
{
    if (fd < 0) return SDR_IO_CLOSED;
    /* Keep kernel O_NONBLOCK permanently enabled so Try ops never block; update logical mode only */
    int32_t rc = sdr_set_nonblocking_fd((int)fd, 1);
    if (rc != SDR_IO_OK) return rc;
    sdr_posix_fd_set_user_nb((int)fd, enabled ? 1 : 0);
    return SDR_IO_OK;
}

int32_t sdr_net_tcp_try_accept(int32_t listen_fd)
{
    if (listen_fd < 0) return SDR_IO_CLOSED;
    for (;;) {
#if defined(__linux__) && defined(SOCK_CLOEXEC) && defined(SOCK_NONBLOCK)
        int client = accept4(listen_fd, NULL, NULL, SOCK_CLOEXEC | SOCK_NONBLOCK);
#elif defined(__linux__) && defined(SOCK_CLOEXEC)
        int client = accept4(listen_fd, NULL, NULL, SOCK_CLOEXEC);
#else
        int client = accept(listen_fd, NULL, NULL);
#endif
        if (client >= 0) {
            sdr_configure_socket(client);
#if !(defined(__linux__) && defined(SOCK_CLOEXEC) && defined(SOCK_NONBLOCK))
            int32_t nb_rc = sdr_set_nonblocking_fd(client, 1);
            if (nb_rc != SDR_IO_OK) {
                close(client);
                return nb_rc;
            }
#endif
            sdr_posix_fd_set_flags(client, (uint8_t)SDR_POSIX_FD_USER_NB);
            return (int32_t)client;
        }
        int err = errno;
        if (err == EINTR) continue;
        return sdr_io_err_from_errno(err);
    }
}

int32_t sdr_net_tcp_try_read(int32_t fd, void *buf, int32_t cap)
{
    if (buf == NULL || cap <= 0) return 0;
    if (fd < 0) return SDR_IO_CLOSED;
    int flags = 0;
#ifdef MSG_DONTWAIT
    flags |= MSG_DONTWAIT;
#endif
    for (;;) {
        ssize_t n = recv(fd, buf, (size_t)cap, flags);
        if (n >= 0) return (int32_t)n;
        int err = errno;
        if (err == EINTR) continue;
        return sdr_io_err_from_errno(err);
    }
}

int32_t sdr_net_tcp_try_write(int32_t fd, const void *buf, int32_t len)
{
    if (buf == NULL || len <= 0) return 0;
    if (fd < 0) return SDR_IO_CLOSED;
    int flags = 0;
#ifdef MSG_NOSIGNAL
    flags |= MSG_NOSIGNAL;
#endif
#ifdef MSG_DONTWAIT
    flags |= MSG_DONTWAIT;
#endif
    for (;;) {
        ssize_t n = send(fd, buf, (size_t)len, flags);
        if (n >= 0) return (int32_t)n;
        int err = errno;
        if (err == EINTR) continue;
        return sdr_io_err_from_errno(err);
    }
}

int32_t sdr_net_tcp_connect_nonblocking(const char *host, int32_t port)
{
    if (host == NULL || port <= 0 || port > 65535) return SDR_IO_INVALID_ARG;
    char port_str[16];
    snprintf(port_str, sizeof(port_str), "%d", port);

    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_INET;
    hints.ai_socktype = SOCK_STREAM;

    struct addrinfo *res = NULL;
    if (getaddrinfo(host, port_str, &hints, &res) != 0 || res == NULL) {
        return SDR_IO_INVALID_ARG;
    }

    int fd = -1;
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
            sdr_posix_fd_set_flags(cand, (uint8_t)SDR_POSIX_FD_USER_NB);
            fd = cand;
            break;
        }
        int err = errno;
        if (err == EINPROGRESS) {
            sdr_posix_fd_set_flags(cand, (uint8_t)SDR_POSIX_FD_USER_NB);
            fd = cand;
            break;
        }
        last_err = err;
        close(cand);
    }
    freeaddrinfo(res);
    if (fd >= 0) return (int32_t)fd;
    if (last_err == EAGAIN) return SDR_IO_WOULDBLOCK;
    return sdr_io_err_from_errno(last_err);
}

int32_t sdr_net_tcp_take_error(int32_t fd)
{
    if (fd < 0) return SDR_IO_CLOSED;
    int so_err = 0;
    socklen_t len = sizeof(so_err);
    if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &so_err, &len) != 0) {
        return sdr_io_err_from_errno(errno);
    }
    if (so_err == 0) return SDR_IO_OK;
    return sdr_io_err_from_errno(so_err);
}

#endif /* !defined(_WIN32) */

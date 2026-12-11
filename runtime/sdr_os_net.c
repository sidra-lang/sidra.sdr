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

typedef struct {
    sdr_hslot_hdr_t hdr;
    SOCKET sock;
    WSAEVENT close_ev;
    WSAEVENT accept_ev;
    int is_listener;
    int nonblocking;
    int64_t read_wb_seq;
    int64_t write_wb_seq;
    int64_t edge_poller_handle;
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
        slot->read_wb_seq = 0;
        slot->write_wb_seq = 0;
        slot->edge_poller_handle = 0;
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
    void *raw = NULL;
    AcquireSRWLockExclusive(&_sock_tab.mu);
    if (sdr_htab_drop_ref_locked(&_sock_tab, tok, &raw)) {
        sdr_win_sock_slot_t *slot = (sdr_win_sock_slot_t *)raw;
        to_close = slot->sock;
        ev_close = slot->close_ev;
        ev_accept = slot->accept_ev;
        slot->sock = INVALID_SOCKET;
        slot->close_ev = WSA_INVALID_EVENT;
        slot->accept_ev = WSA_INVALID_EVENT;
    }
    ReleaseSRWLockExclusive(&_sock_tab.mu);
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

void sdr_net_win_bind_edge_poller(int32_t tok, int64_t poller_handle)
{
    AcquireSRWLockExclusive(&_sock_tab.mu);
    sdr_win_sock_slot_t *slot = (sdr_win_sock_slot_t *)sdr_htab_lookup_locked(&_sock_tab, tok, 1);
    if (slot != NULL) {
        slot->edge_poller_handle = poller_handle;
    }
    ReleaseSRWLockExclusive(&_sock_tab.mu);
}

void sdr_net_win_set_edge_nudge_hook(sdr_win_edge_nudge_fn fn)
{
    InterlockedExchangePointer(&_edge_nudge_hook, (PVOID)fn);
}

static void sdr_sock_note_wouldblock(int32_t tok, int is_write)
{
    int64_t poller_h = 0;
    AcquireSRWLockExclusive(&_sock_tab.mu);
    sdr_win_sock_slot_t *slot = (sdr_win_sock_slot_t *)sdr_htab_lookup_locked(&_sock_tab, tok, 1);
    if (slot != NULL) {
        if (is_write) slot->write_wb_seq++;
        else slot->read_wb_seq++;
        poller_h = slot->edge_poller_handle;
    }
    ReleaseSRWLockExclusive(&_sock_tab.mu);
    if (poller_h != 0) {
        sdr_win_edge_nudge_fn fn = (sdr_win_edge_nudge_fn)InterlockedCompareExchangePointer(&_edge_nudge_hook, NULL, NULL);
        if (fn != NULL) fn(poller_h);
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
            /* Accepted socket inherits listener's WSAEventSelect non-blocking mode; restore blocking */
            (void)WSAEventSelect(client, NULL, 0);
            u_long blocking = 0;
            (void)ioctlsocket(client, FIONBIO, &blocking);
            sdr_configure_socket(client);
            res = sdr_sock_alloc_fd(client);
            if (res < 0) closesocket(client);
            break;
        }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err != WSAEWOULDBLOCK) break;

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
    int32_t out = -1;
    for (;;) {
        int n = recv(s, (char *)buf, cap, flags);
        if (n >= 0) { out = (int32_t)n; break; }
        if (WSAGetLastError() == WSAEINTR) continue;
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
    int32_t out = -1;
    for (;;) {
        int n = send(s, (const char *)buf, len, 0);
        if (n >= 0) { out = (int32_t)n; break; }
        if (WSAGetLastError() == WSAEINTR) continue;
        break;
    }
    sdr_sock_release(fd);
    return out;
}

static int32_t sdr_net_tcp_set_timeout_opt(int32_t fd, int optname, int32_t ms)
{
    SOCKET s = sdr_sock_acquire(fd);
    if (s == INVALID_SOCKET) return -1;
    DWORD timeout_ms = (ms <= 0) ? 0u : (DWORD)ms;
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
    int is_listener = 0;
    SOCKET s = INVALID_SOCKET;
    WSAEVENT accept_ev = WSA_INVALID_EVENT;
    AcquireSRWLockExclusive(&_sock_tab.mu);
    sdr_win_sock_slot_t *slot = (sdr_win_sock_slot_t *)sdr_htab_lookup_locked(&_sock_tab, fd, 1);
    if (slot != NULL) {
        slot->hdr.refs++;
        slot->nonblocking = enabled ? 1 : 0;
        is_listener = slot->is_listener;
        s = slot->sock;
        accept_ev = slot->accept_ev;
    }
    ReleaseSRWLockExclusive(&_sock_tab.mu);
    if (s == INVALID_SOCKET) return SDR_IO_CLOSED;
    int32_t res = SDR_IO_OK;
    if (is_listener) {
        if (enabled) {
            (void)WSAEventSelect(s, NULL, 0);
            u_long nb = 1u;
            if (ioctlsocket(s, FIONBIO, &nb) != 0) {
                res = sdr_io_err_from_wsa(WSAGetLastError());
            }
        } else if (accept_ev != WSA_INVALID_EVENT && accept_ev != NULL) {
            if (WSAEventSelect(s, accept_ev, FD_ACCEPT | FD_CLOSE) != 0) {
                res = sdr_io_err_from_wsa(WSAGetLastError());
            }
        }
    } else {
        u_long nb = enabled ? 1u : 0u;
        if (ioctlsocket(s, FIONBIO, &nb) != 0) {
            res = sdr_io_err_from_wsa(WSAGetLastError());
        }
    }
    (void)sdr_sock_release(fd);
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
            (void)ioctlsocket(client, FIONBIO, &nb);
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
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <unistd.h>

/* ---- POSIX TCP socket helpers (`sys.net`) ---- */

static void sdr_set_cloexec(int fd)
{
    int flags = fcntl(fd, F_GETFD);
    if (flags >= 0) {
        (void)fcntl(fd, F_SETFD, flags | FD_CLOEXEC);
    }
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
    int fd = socket(AF_INET, sock_type, 0);
    if (fd < 0) return -1;
    sdr_set_cloexec(fd);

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
    for (;;) {
#if defined(__linux__) && defined(SOCK_CLOEXEC)
        int client = accept4(listen_fd, NULL, NULL, SOCK_CLOEXEC);
#else
        int client = accept(listen_fd, NULL, NULL);
#endif
        if (client >= 0) {
            sdr_configure_socket(client);
            return (int32_t)client;
        }
        if (errno == EINTR) continue;
        return -1;
    }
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
    for (;;) {
        ssize_t n = recv(fd, buf, (size_t)cap, flags);
        if (n >= 0) return (int32_t)n;
        if (errno == EINTR) continue;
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
    int flags = 0;
#ifdef MSG_NOSIGNAL
    flags = MSG_NOSIGNAL;
#endif
    for (;;) {
        ssize_t n = send(fd, buf, (size_t)len, flags);
        if (n >= 0) return (int32_t)n;
        if (errno == EINTR) continue;
        return -1;
    }
}

int32_t sdr_net_tcp_close(int32_t fd)
{
    if (fd < 0) return 0;
    return (int32_t)close(fd);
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

int32_t sdr_net_tcp_set_nonblocking(int32_t fd, int32_t enabled)
{
    return sdr_set_nonblocking_fd((int)fd, enabled ? 1 : 0);
}

int32_t sdr_net_tcp_try_accept(int32_t listen_fd)
{
    if (listen_fd < 0) return SDR_IO_CLOSED;
    for (;;) {
#if defined(__linux__) && defined(SOCK_CLOEXEC) && defined(SOCK_NONBLOCK)
        int client = accept4(listen_fd, NULL, NULL, SOCK_CLOEXEC | SOCK_NONBLOCK);
#else
        int client = accept(listen_fd, NULL, NULL);
#endif
        if (client >= 0) {
            sdr_configure_socket(client);
#if !(defined(__linux__) && defined(SOCK_CLOEXEC) && defined(SOCK_NONBLOCK))
            (void)sdr_set_nonblocking_fd(client, 1);
#endif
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
    for (;;) {
        ssize_t n = recv(fd, buf, (size_t)cap, 0);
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
    flags = MSG_NOSIGNAL;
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
            fd = cand;
            break;
        }
        int err = errno;
        if (err == EINPROGRESS) {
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

/* Portable normalized I/O status codes and poller ABI structs (`runtime/include/sdr_os_io.h`)
 *
 * Shared header-only definitions used by `sdr_os_net.c` and `sdr_os_poll.c`
 * (and mirrored in `stdlib/sys/io.sdr` and `stdlib/sys/poll.sdr`).
 */
#ifndef SDR_OS_IO_H
#define SDR_OS_IO_H

#include <stdint.h>

/* ---- Normalized negative I/O status codes (returned directly by C PAL) ---- */
#define SDR_IO_OK            0
#define SDR_IO_ERR_GENERIC   (-1)
#define SDR_IO_WOULDBLOCK    (-2)
#define SDR_IO_BROKEN_PIPE   (-3)
#define SDR_IO_CONN_RESET    (-4)
#define SDR_IO_CONN_REFUSED  (-5)
#define SDR_IO_TIMED_OUT     (-6)
#define SDR_IO_CLOSED        (-7)
#define SDR_IO_INVALID_ARG   (-8)
#define SDR_IO_OS_BASE       (-1000)

/* ---- Poller ABI constants & 16-byte flat event record ---- */
#define SDR_POLL_EVT_READABLE     (1u << 0)
#define SDR_POLL_EVT_WRITABLE     (1u << 1)
#define SDR_POLL_EVT_READ_CLOSED  (1u << 2)
#define SDR_POLL_EVT_WRITE_CLOSED (1u << 3)
#define SDR_POLL_EVT_ERROR        (1u << 4)

#define SDR_POLL_INT_READ         (1u << 0)
#define SDR_POLL_INT_WRITE        (1u << 1)

#define SDR_POLL_MODE_EDGE        0
#define SDR_POLL_MODE_ONESHOT     1
#define SDR_POLL_MODE_LEVEL       2

#define SDR_POLL_SRC_NET_HANDLE   0
#define SDR_POLL_SRC_RAW_SOCKET   1
#define SDR_POLL_SRC_RAW_FD       2

typedef struct {
    int64_t  token;
    uint32_t flags;
    uint32_t reserved;
} sdr_poll_event_t;

#if defined(_WIN32)

#include "sdr_win32_internal.h"

static inline int32_t sdr_io_err_from_wsa(int err)
{
    switch (err) {
    case WSAEWOULDBLOCK:
    case WSAEINPROGRESS:
        return SDR_IO_WOULDBLOCK;
    case WSAESHUTDOWN:
    case ERROR_BROKEN_PIPE:
        return SDR_IO_BROKEN_PIPE;
    case WSAECONNRESET:
    case WSAECONNABORTED:
    case WSAENETRESET:
        return SDR_IO_CONN_RESET;
    case WSAECONNREFUSED:
        return SDR_IO_CONN_REFUSED;
    case WSAETIMEDOUT:
    case WAIT_TIMEOUT:
        return SDR_IO_TIMED_OUT;
    case WSAENOTCONN:
    case WSAENOTSOCK:
    case WSAEBADF:
    case ERROR_INVALID_HANDLE:
        return SDR_IO_CLOSED;
    case WSAEINVAL:
    case ERROR_INVALID_PARAMETER:
        return SDR_IO_INVALID_ARG;
    default:
        return (err > 0) ? (SDR_IO_OS_BASE - (int32_t)err) : SDR_IO_ERR_GENERIC;
    }
}

static inline int32_t sdr_io_err_from_win32(DWORD err)
{
    return sdr_io_err_from_wsa((int)err);
}

#else /* !defined(_WIN32) */

#include <errno.h>

static inline int32_t sdr_io_err_from_errno(int err)
{
    switch (err) {
    case EAGAIN:
#if defined(EWOULDBLOCK) && (EWOULDBLOCK != EAGAIN)
    case EWOULDBLOCK:
#endif
    case EINPROGRESS:
        return SDR_IO_WOULDBLOCK;
    case EPIPE:
#ifdef ESHUTDOWN
    case ESHUTDOWN:
#endif
        return SDR_IO_BROKEN_PIPE;
    case ECONNRESET:
    case ECONNABORTED:
        return SDR_IO_CONN_RESET;
    case ECONNREFUSED:
        return SDR_IO_CONN_REFUSED;
    case ETIMEDOUT:
        return SDR_IO_TIMED_OUT;
    case EBADF:
    case ENOTCONN:
    case ENOTSOCK:
        return SDR_IO_CLOSED;
    case EINVAL:
        return SDR_IO_INVALID_ARG;
    default:
        return (err > 0) ? (SDR_IO_OS_BASE - (int32_t)err) : SDR_IO_ERR_GENERIC;
    }
}

#endif /* !defined(_WIN32) */

#endif /* SDR_OS_IO_H */

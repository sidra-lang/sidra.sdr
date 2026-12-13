#ifndef SDR_POSIX_INTERNAL_H
#define SDR_POSIX_INTERNAL_H

#if !defined(_WIN32)

#include <stdint.h>

/* ---- Internal POSIX managed socket <-> poller bridge (`sdr_os_net.c` <-> `sdr_os_poll.c`) ----
 *
 * Managed `sys.net` sockets (`TcpListener`, `TcpStream`) use 31-bit generational refcounted
 * tokens `(gen << 14) | idx`, pinning their underlying OS file descriptor until all concurrent
 * operations exit so physical `close(fd)` can never race with in-flight syscalls or fd reuse.
 */
int  sdr_net_posix_acquire_fd(int32_t tok);
void sdr_net_posix_release_fd(int32_t tok);

#endif /* !defined(_WIN32) */
#endif /* SDR_POSIX_INTERNAL_H */

#ifndef SDR_POSIX_INTERNAL_H
#define SDR_POSIX_INTERNAL_H

#if !defined(_WIN32)

#include <stdint.h>

/* ---- Internal POSIX managed socket <-> poller bridge (`sdr_os_net.c` <-> `sdr_os_poll.c`) ----
 *
 * Managed `sys.net` sockets (`TcpListener`, `TcpStream`) use 62-bit generational refcounted
 * tokens `(gen << 20) | idx`, pinning their underlying OS file descriptor until all concurrent
 * operations exit so physical `close(fd)` can never race with in-flight syscalls or fd reuse.
 */
int  sdr_net_posix_acquire_fd(int64_t tok);
void sdr_net_posix_release_fd(int64_t tok);

/* ---- Internal POSIX managed pipe <-> poller bridge (`sdr_os_proc.c` <-> `sdr_os_poll.c`) ----
 *
 * Subprocess parent-side pipes (`sys.proc.Pipe`) use 31-bit generational refcounted tokens
 * (`tok >= 16384`, leaving `0..2` for raw stdio) so closing a pipe can never race with
 * concurrent reads/writes, netpoller registration, or OS fd reuse.
 */
int  sdr_proc_posix_is_canonical_pipe(int64_t tok);
int  sdr_proc_posix_acquire_fd(int64_t tok);
void sdr_proc_posix_release_fd(int64_t tok);

#endif /* !defined(_WIN32) */
#endif /* SDR_POSIX_INTERNAL_H */

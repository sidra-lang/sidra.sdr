#ifndef SDR_OS_STAT_H
#define SDR_OS_STAT_H

#include <stdint.h>

/* Portable fixed-offset file metadata struct shared between `runtime/sdr_os_fs.c`
 * and `runtime/src/sys_fs.sdr`.
 *
 * `mode` argument to `sdr_os_stat(path, mode, out)`:
 *   0 = non-following lstat classification (`lstat_kind`)
 *   1 = following fast stat (`is_dir`, `file_size`, `file_mtime_ms`)
 *   2 = following stat with full identity (`file_identity`: dev/ino/size/mtime/ctime)
 *   3 = following stat + executable bit check (`is_executable`)
 *   4 = existence check (`file_exists`: POSIX `access(F_OK)` / Win32 `GetFileAttributesW`)
 */
typedef struct {
    int32_t kind;       /* 0 = ENOENT/ENOTDIR, -1 = error, 1 = reg/other, 2 = dir, 3 = symlink, 4 = win dir symlink */
    int32_t is_reg;     /* 1 if regular file, else 0 */
    int32_t is_exec;    /* 1 if regular file & executable, else 0 */
    int32_t file_mode;  /* POSIX st_mode & 07777, or -1 when unavailable/Win32 */
    uint64_t dev;       /* POSIX st_dev / Win32 dwVolumeSerialNumber */
    uint64_t ino;       /* POSIX st_ino / Win32 nFileIndexHigh<<32|Low */
    int64_t size;       /* file size in bytes (or -1) */
    int64_t mtime_sec;  /* POSIX tv_sec, or Win32 raw FILETIME uint64 ticks */
    int64_t mtime_nsec; /* POSIX tv_nsec (0..999999999), or -1 on Win32 */
    int64_t ctime_sec;  /* POSIX tv_sec, or Win32 raw ChangeTime uint64 ticks */
    int64_t ctime_nsec; /* POSIX tv_nsec (0..999999999), or -1 on Win32 */
    int64_t mtime_ms;   /* Unix epoch milliseconds (or -1) */
} sdr_os_stat_t;

int32_t sdr_os_stat(const char *path, int32_t mode, sdr_os_stat_t *out);

#endif /* SDR_OS_STAT_H */

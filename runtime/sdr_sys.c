#if defined(_WIN32)
#include "sdr_sys_win32.inc"
#else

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

#include <arpa/inet.h>
#include <dirent.h>
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#ifndef MAP_ANON
#define MAP_ANON MAP_ANONYMOUS
#endif
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <TargetConditionals.h>
#include <mach-o/dyld.h>
#if !TARGET_OS_IPHONE
#include <crt_externs.h>
#include <spawn.h>
#include <sys/event.h>
#endif
#else
#include <spawn.h>
extern char **environ;
#endif

int64_t sdr_sys_rand_seed(void);
int64_t sdr_sys_time_mono_ns(void);

/* ---- Host platform & executable path discovery (`sys.env`) ---- */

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

static char sdr_exe_path_buf[4096];
static pthread_once_t sdr_exe_path_once = PTHREAD_ONCE_INIT;

static void sdr_sys_exe_path_init(void)
{
    char tmp[4096];
    tmp[0] = '\0';
#if defined(__APPLE__)
    uint32_t sz = (uint32_t)sizeof(tmp);
    if (_NSGetExecutablePath(tmp, &sz) == 0) {
        char real_tmp[4096];
        if (realpath(tmp, real_tmp) != NULL) {
            snprintf(sdr_exe_path_buf, sizeof(sdr_exe_path_buf), "%s", real_tmp);
        } else {
            snprintf(sdr_exe_path_buf, sizeof(sdr_exe_path_buf), "%s", tmp);
        }
    }
#elif defined(__linux__)
    ssize_t n = readlink("/proc/self/exe", tmp, sizeof(tmp) - 1);
    if (n > 0) {
        tmp[n] = '\0';
        snprintf(sdr_exe_path_buf, sizeof(sdr_exe_path_buf), "%s", tmp);
    }
#endif
}

const char *sdr_sys_exe_path(void)
{
    pthread_once(&sdr_exe_path_once, sdr_sys_exe_path_init);
    return sdr_exe_path_buf[0] != '\0' ? sdr_exe_path_buf : NULL;
}

int32_t sdr_sys_getpid(void)
{
    return (int32_t)getpid();
}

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

char *sdr_sys_realpath(const char *path)
{
    if (path == NULL || path[0] == '\0') return NULL;
    return realpath(path, NULL);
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

void *sdr_sys_fopen(const char *path, const char *mode)
{
    if (path == NULL || mode == NULL) return NULL;
    return (void *)fopen(path, mode);
}

int32_t sdr_sys_remove(const char *path)
{
    if (path == NULL || path[0] == '\0') return -1;
    return (unlink(path) == 0) ? 0 : -1;
}

int32_t sdr_sys_file_exists(const char *path)
{
    if (path == NULL || path[0] == '\0') return 0;
    return (access(path, F_OK) == 0) ? 1 : 0;
}

int32_t sdr_sys_rmdir(const char *path)
{
    if (path == NULL || path[0] == '\0') return -1;
    return (rmdir(path) == 0) ? 0 : -1;
}

/* Non-following entry classification for safe recursive deletion (`lstat`):
 *   0 = does not exist (ENOENT / ENOTDIR)
 *  -1 = error
 *   1 = regular file or non-directory non-symlink entry
 *   2 = real directory (not a symlink)
 *   3 = symbolic link (never recurse into symlink targets)
 */
int32_t sdr_sys_lstat_kind(const char *path)
{
    if (path == NULL || path[0] == '\0') return -1;
    struct stat st;
    if (lstat(path, &st) != 0) {
        if (errno == ENOENT || errno == ENOTDIR) return 0;
        return -1;
    }
    if (S_ISLNK(st.st_mode)) return 3;
    if (S_ISDIR(st.st_mode)) return 2;
    return 1;
}

int32_t sdr_sys_is_dir(const char *path)
{
    if (path == NULL) return 0;
    struct stat st;
    if (stat(path, &st) != 0) return 0;
    return S_ISDIR(st.st_mode) ? 1 : 0;
}

int32_t sdr_sys_mkdir(const char *path)
{
    if (path == NULL || path[0] == '\0') return -1;
    if (mkdir(path, 0755) == 0) return 0;
    if (errno == EEXIST) {
        return sdr_sys_is_dir(path) ? 0 : -1;
    }
    return -1;
}

void *sdr_sys_dir_open(const char *path)
{
    if (path == NULL) return NULL;
    return (void *)opendir(path);
}

const char *sdr_sys_dir_next(void *dir)
{
    if (dir == NULL) return NULL;
    DIR *d = (DIR *)dir;
    for (;;) {
        struct dirent *ent = readdir(d);
        if (ent == NULL) return NULL;
        if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) {
            continue;
        }
        return ent->d_name;
    }
}

int32_t sdr_sys_dir_close(void *dir)
{
    if (dir == NULL) return 0;
    return closedir((DIR *)dir);
}

int64_t sdr_sys_file_size(const char *path)
{
    if (path == NULL) return -1;
    struct stat st;
    if (stat(path, &st) != 0) return -1;
    if (!S_ISREG(st.st_mode)) return -1;
    return (int64_t)st.st_size;
}

int32_t sdr_sys_is_executable(const char *path)
{
    if (path == NULL || path[0] == '\0') return 0;
    struct stat st;
    if (stat(path, &st) != 0) return 0;
    if (!S_ISREG(st.st_mode)) return 0;
    return access(path, X_OK) == 0 ? 1 : 0;
}

char *sdr_sys_file_identity(const char *path)
{
    if (path == NULL || path[0] == '\0') return NULL;
    struct stat st;
    if (stat(path, &st) != 0) return NULL;
    if (!S_ISREG(st.st_mode)) return NULL;
    long long m_sec = (long long)st.st_mtime;
    long long m_nsec = 0;
    long long c_sec = (long long)st.st_ctime;
    long long c_nsec = 0;
#if defined(__APPLE__)
    m_sec = (long long)st.st_mtimespec.tv_sec;
    m_nsec = (long long)st.st_mtimespec.tv_nsec;
    c_sec = (long long)st.st_ctimespec.tv_sec;
    c_nsec = (long long)st.st_ctimespec.tv_nsec;
#elif defined(_POSIX_C_SOURCE) && _POSIX_C_SOURCE >= 200809L
    m_sec = (long long)st.st_mtim.tv_sec;
    m_nsec = (long long)st.st_mtim.tv_nsec;
    c_sec = (long long)st.st_ctim.tv_sec;
    c_nsec = (long long)st.st_ctim.tv_nsec;
#endif
    char buf[192];
    int n = snprintf(buf, sizeof(buf), "%llu:%llu:%lld:%lld.%09lld:%lld.%09lld",
        (unsigned long long)st.st_dev,
        (unsigned long long)st.st_ino,
        (long long)st.st_size,
        m_sec, m_nsec, c_sec, c_nsec);
    if (n <= 0) return NULL;
    char *out = (char *)malloc((size_t)n + 1);
    if (out == NULL) return NULL;
    memcpy(out, buf, (size_t)n + 1);
    return out;
}

int64_t sdr_sys_fp_size(void *fp)
{
    if (fp == NULL) return -1;
    int fd = fileno((FILE *)fp);
    if (fd < 0) return -1;
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size < 0) return -1;
    return (int64_t)st.st_size;
}

void *sdr_sys_mmap_open_len(const char *path, int64_t *out_len)
{
    if (out_len != NULL) *out_len = -1;
    if (path == NULL) return NULL;
    int fd = open(path, O_RDONLY | O_NONBLOCK);
    if (fd < 0) return NULL;
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size < 0) {
        close(fd);
        return NULL;
    }
    if (st.st_size == 0) {
        close(fd);
        if (out_len != NULL) *out_len = 0;
        return NULL;
    }
    void *mapped = mmap(NULL, (size_t)st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    close(fd);
    if (mapped == MAP_FAILED) return NULL;
    if (out_len != NULL) *out_len = (int64_t)st.st_size;
    return mapped;
}

void *sdr_sys_mmap_open(const char *path)
{
    return sdr_sys_mmap_open_len(path, NULL);
}

int32_t sdr_sys_mmap_close(void *ptr, int64_t len)
{
    if (ptr == NULL || len <= 0) return 0;
    return (int32_t)munmap(ptr, (size_t)len);
}

int32_t sdr_sys_write_atomic(const char *path, const void *buf, int64_t len, int32_t mode)
{
    if (path == NULL || path[0] == '\0' || len < 0 || (len > 0 && buf == NULL)) {
        return -1;
    }

    struct stat st;
    int has_explicit_mode = (mode >= 0);
    mode_t target_mode = 0644;
    if (has_explicit_mode) {
        target_mode = (mode_t)(mode & 07777);
    } else if (stat(path, &st) == 0) {
        has_explicit_mode = 1;
        target_mode = st.st_mode & 07777;
    }

    size_t plen = strlen(path);
    char *tmp_path = (char *)malloc(plen + 40);
    if (tmp_path == NULL) return -1;

    const char *slash = strrchr(path, '/');
    int fd = -1;
    uint64_t rng = (uint64_t)sdr_sys_rand_seed();
    for (int attempt = 0; attempt < 32; attempt++) {
        rng = rng * 6364136223846793005ULL + 1442695040888963407ULL + (uint64_t)attempt;
        unsigned long long tag = (unsigned long long)rng;
        if (slash == NULL) {
            snprintf(tmp_path, plen + 40, ".%s.tmp.%016llx", path, tag);
        } else if (slash == path) {
            snprintf(tmp_path, plen + 40, "/.%s.tmp.%016llx", slash + 1, tag);
        } else {
            size_t dlen = (size_t)(slash - path);
            memcpy(tmp_path, path, dlen);
            snprintf(tmp_path + dlen, plen + 40 - dlen, "/.%s.tmp.%016llx", slash + 1, tag);
        }
        mode_t open_mode = has_explicit_mode ? 0600 : 0666;
        fd = open(tmp_path, O_CREAT | O_EXCL | O_WRONLY | O_CLOEXEC, open_mode);
        if (fd >= 0) break;
        if (errno != EEXIST) {
            free(tmp_path);
            return -1;
        }
    }
    if (fd < 0) {
        free(tmp_path);
        return -1;
    }

    if (has_explicit_mode && fchmod(fd, target_mode) != 0) goto fail;
    if (len > 0 && sdr_sys_fd_write(fd, buf, len) != len) goto fail;
    if (fsync(fd) != 0 && errno != EINVAL && errno != ENOTSUP && errno != EROFS) goto fail;

    int close_rc = close(fd);
    fd = -1;
    if (close_rc != 0) goto fail;
    if (rename(tmp_path, path) != 0) goto fail;

    free(tmp_path);
    return 0;

fail:
    if (fd >= 0) close(fd);
    unlink(tmp_path);
    free(tmp_path);
    return -1;
}

int32_t sdr_sys_rename(const char *src, const char *dst)
{
    if (src == NULL || dst == NULL) return -1;
    return (rename(src, dst) == 0) ? 0 : -1;
}

int32_t sdr_sys_copy_file(const char *src, const char *dst, int32_t make_exec)
{
    if (src == NULL || dst == NULL) return -1;
    struct stat st;
    if (stat(src, &st) != 0 || !S_ISREG(st.st_mode)) return -1;
    if (make_exec && (st.st_mode & 0100) == 0) return -1;
    (void)unlink(dst);
    if (link(src, dst) == 0) {
        return 0;
    }
    int sfd = open(src, O_RDONLY);
    if (sfd < 0) return -1;
    mode_t mode = (mode_t)(st.st_mode & 0777);
    if (fstat(sfd, &st) == 0) {
        mode = (mode_t)(st.st_mode & 0777);
    }
    if (make_exec && (mode & 0100) == 0) {
        close(sfd);
        return -1;
    }
    int dfd = open(dst, O_WRONLY | O_CREAT | O_TRUNC, mode);
    if (dfd < 0) {
        close(sfd);
        return -1;
    }
    char buf[65536];
    ssize_t n;
    int ok = 1;
    while ((n = read(sfd, buf, sizeof(buf))) > 0) {
        if (sdr_sys_fd_write(dfd, buf, (int64_t)n) != (int64_t)n) {
            ok = 0;
            break;
        }
    }
    if (n < 0) ok = 0;
    if (ok) (void)fchmod(dfd, mode);
    close(dfd);
    close(sfd);
    if (!ok) {
        (void)unlink(dst);
        return -1;
    }
    return 0;
}

static int sdr_read_macho64_uuid(const char *path, unsigned char out_uuid[16])
{
    int fd = open(path, O_RDONLY);
    if (fd < 0) return 0;
    unsigned char hdr[32];
    if (read(fd, hdr, 32) != 32) {
        close(fd);
        return 0;
    }
    uint32_t magic = 0, ncmds = 0, sizeofcmds = 0;
    memcpy(&magic, hdr, 4);
    memcpy(&ncmds, hdr + 16, 4);
    memcpy(&sizeofcmds, hdr + 20, 4);
    if (magic != 0xfeedfacfu || ncmds == 0 || sizeofcmds == 0 || sizeofcmds > 1024u * 1024u) {
        close(fd);
        return 0;
    }
    unsigned char *cmds = (unsigned char *)malloc(sizeofcmds);
    if (cmds == NULL) {
        close(fd);
        return 0;
    }
    size_t got = 0;
    while (got < sizeofcmds) {
        ssize_t r = read(fd, cmds + got, sizeofcmds - got);
        if (r <= 0) {
            if (r < 0 && errno == EINTR) continue;
            break;
        }
        got += (size_t)r;
    }
    close(fd);
    if (got != sizeofcmds) {
        free(cmds);
        return 0;
    }
    int found = 0;
    uint32_t off = 0;
    for (uint32_t i = 0; i < ncmds && off + 8 <= sizeofcmds; i++) {
        uint32_t cmd = 0, cmdsize = 0;
        memcpy(&cmd, cmds + off, 4);
        memcpy(&cmdsize, cmds + off + 4, 4);
        if (cmdsize < 8 || off + cmdsize > sizeofcmds) break;
        if (cmd == 0x1bu && cmdsize >= 24) {
            memcpy(out_uuid, cmds + off + 8, 16);
            found = 1;
            break;
        }
        off += cmdsize;
    }
    free(cmds);
    return found;
}

int32_t sdr_sys_macho_uuid_match(const char *bin_path, const char *dwarf_path)
{
    if (bin_path == NULL || dwarf_path == NULL) return 0;
    unsigned char u1[16], u2[16];
    if (!sdr_read_macho64_uuid(bin_path, u1)) return 0;
    if (!sdr_read_macho64_uuid(dwarf_path, u2)) return 0;
    return (memcmp(u1, u2, 16) == 0) ? 1 : 0;
}

int32_t sdr_sys_chmod(const char *path, int32_t mode)
{
    if (path == NULL || mode < 0) return -1;
    return (chmod(path, (mode_t)(mode & 07777)) == 0) ? 0 : -1;
}

#ifdef __APPLE__
#include <sys/acl.h>
#elif defined(__linux__)
#include <sys/xattr.h>
#endif

/* Atomically create a brand-new file with O_CREAT|O_EXCL|O_NOFOLLOW at restrictive `mode` (default 0600),
 * write all `len` bytes, and close. Returns: 0 = ok, 1 = EEXIST (caller may pick next name), -1 = error. */
int32_t sdr_sys_write_excl(const char *path, const void *buf, int64_t len, int32_t mode)
{
    if (path == NULL || path[0] == '\0' || len < 0 || (len > 0 && buf == NULL)) return -1;
    mode_t m = (mode >= 0) ? (mode_t)(mode & 07777) : (mode_t)0600;
    int fd = open(path, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW, m);
    if (fd < 0) {
        if (errno == EEXIST) return 1;
        return -1;
    }
    if (fchmod(fd, m) != 0 || (len > 0 && sdr_sys_fd_write(fd, buf, len) != len)) {
        close(fd);
        unlink(path);
        return -1;
    }
    if (close(fd) != 0) {
        unlink(path);
        return -1;
    }
    return 0;
}

/* Copy POSIX owner/group, permission bits AND platform ACLs (macOS copyfile COPYFILE_ACL,
 * Linux POSIX ACL xattr) from `src` to `dst`. Fails closed (-1) if ownership, permission,
 * or ACL preservation fails. */
int32_t sdr_sys_copy_file_acl(const char *src, const char *dst)
{
    if (src == NULL || dst == NULL || src[0] == '\0' || dst[0] == '\0') return -1;
    struct stat st;
    struct stat dst_st;
    if (lstat(src, &st) != 0) return -1;
    if (lstat(dst, &dst_st) != 0) return -1;
    if (dst_st.st_uid != st.st_uid || dst_st.st_gid != st.st_gid) {
        if (chown(dst, st.st_uid, st.st_gid) != 0) return -1;
    }
#ifdef __APPLE__
    /* Copy exact macOS extended ACL (including inherited entries), or clear `dst`'s ACL when
     * `src` has no extended ACL (acl_get_file returns NULL with ENOENT). */
    errno = 0;
    acl_t src_acl = acl_get_file(src, ACL_TYPE_EXTENDED);
    if (src_acl != NULL) {
        int set_rc = acl_set_file(dst, ACL_TYPE_EXTENDED, src_acl);
        acl_free(src_acl);
        if (set_rc != 0) return -1;
    } else if (errno == ENOENT) {
        acl_t empty_acl = acl_init(0);
        if (empty_acl == NULL) return -1;
        int clr_rc = acl_set_file(dst, ACL_TYPE_EXTENDED, empty_acl);
        int clr_err = errno;
        acl_free(empty_acl);
        if (clr_rc != 0 && clr_err != ENOTSUP && clr_err != EOPNOTSUPP) return -1;
    } else if (errno != ENOTSUP && errno != EOPNOTSUPP) {
        return -1;
    }
    if (chmod(dst, st.st_mode & 07777) != 0) return -1;
#elif defined(__linux__)
    ssize_t sz = getxattr(src, "system.posix_acl_access", NULL, 0);
    if (sz < 0) {
        if (errno == ENODATA) {
            if (removexattr(dst, "system.posix_acl_access") != 0 &&
                errno != ENODATA && errno != ENOTSUP && errno != EOPNOTSUPP) {
                return -1;
            }
        } else if (errno != ENOTSUP && errno != EOPNOTSUPP) {
            return -1;
        }
        if (chmod(dst, st.st_mode & 07777) != 0) return -1;
    } else if (sz > 0) {
        if (chmod(dst, st.st_mode & 07777) != 0) return -1;
        void *abuf = malloc((size_t)sz);
        if (abuf == NULL) return -1;
        ssize_t got = getxattr(src, "system.posix_acl_access", abuf, (size_t)sz);
        if (got < 0 || setxattr(dst, "system.posix_acl_access", abuf, (size_t)got, 0) != 0) {
            free(abuf);
            return -1;
        }
        free(abuf);
    } else {
        if (chmod(dst, st.st_mode & 07777) != 0) return -1;
    }
#else
    if (chmod(dst, st.st_mode & 07777) != 0) return -1;
#endif
    return 0;
}

/* Set permissions/ACLs for a brand-new staged file by creating an empty kernel-default
 * template sibling (`O_CREAT|O_EXCL|O_NOFOLLOW`, `base_mode`), copying its kernel-computed
 * owner/group/mode/ACL onto `path`, and removing the empty template. Never mutates process umask
 * and accurately reflects both umask and parent-directory default/inherited ACLs. */
int32_t sdr_sys_apply_umask_mode(const char *path, int32_t base_mode)
{
    if (path == NULL || path[0] == '\0' || base_mode < 0) return -1;
    static unsigned int sdr_umask_seq = 0;
    const char *slash = strrchr(path, '/');
    size_t pfx_len = (slash != NULL) ? (size_t)(slash - path + 1) : 0;
    unsigned long pid = (unsigned long)getpid();
    size_t buf_len = pfx_len + 64;
    char *tmpl = (char *)malloc(buf_len);
    if (tmpl == NULL) return -1;
    if (pfx_len > 0) memcpy(tmpl, path, pfx_len);
    mode_t m = (mode_t)(base_mode & 0777);

    int created = 0;
    for (int attempt = 0; attempt < 10000; attempt++) {
        unsigned int seq = __atomic_add_fetch(&sdr_umask_seq, 1u, __ATOMIC_RELAXED);
        snprintf(tmpl + pfx_len, 64, ".gsp_%lu_%u", pid, seq);
        int fd = open(tmpl, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW, m);
        if (fd >= 0) {
            close(fd);
            created = 1;
            break;
        }
        if (errno != EEXIST) {
            free(tmpl);
            return -1;
        }
    }
    if (!created) {
        free(tmpl);
        return -1;
    }
    int32_t rc = sdr_sys_copy_file_acl(tmpl, path);
    unlink(tmpl);
    free(tmpl);
    return rc;
}

int64_t sdr_sys_file_mtime_ms(const char *path)
{
    if (path == NULL) return -1;
    struct stat st;
    if (stat(path, &st) != 0) return -1;
#if defined(__APPLE__)
    return (int64_t)st.st_mtimespec.tv_sec * 1000LL + (int64_t)(st.st_mtimespec.tv_nsec / 1000000L);
#else
    return (int64_t)st.st_mtim.tv_sec * 1000LL + (int64_t)(st.st_mtim.tv_nsec / 1000000L);
#endif
}

/* ---- Time helpers (`sys.time`) ---- */

int64_t sdr_sys_time_now_ms(void)
{
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) != 0) return 0;
    return (int64_t)ts.tv_sec * 1000LL + (int64_t)(ts.tv_nsec / 1000000L);
}

int64_t sdr_sys_time_mono_ms(void)
{
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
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

/* ---- Dynamic Library Loading (`sys.ffi`) ---- */

void *sdr_dlopen(const char *path)
{
    if (path == NULL || path[0] == '\0') {
        return dlopen(NULL, RTLD_LAZY | RTLD_GLOBAL);
    }
    return dlopen(path, RTLD_LAZY | RTLD_GLOBAL);
}

void *sdr_dlsym(void *handle, const char *symbol)
{
    if (symbol == NULL || symbol[0] == '\0') return NULL;
    return dlsym(handle != NULL ? handle : RTLD_DEFAULT, symbol);
}

int32_t sdr_dlclose(void *handle)
{
    if (handle == NULL) return 0;
    return (int32_t)dlclose(handle);
}

/* ---- Subprocess & Pipe Primitives (`sys.proc`) ---- */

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

    if (stdin_mode == 2 && sdr_make_pipe(in_pipe) != 0) goto fail_pipes;
    if (stdout_mode == 2 && sdr_make_pipe(out_pipe) != 0) goto fail_pipes;
    if (stderr_mode == 2 && sdr_make_pipe(err_pipe) != 0) goto fail_pipes;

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
        rc = posix_spawn_file_actions_addchdir_np(&actions, cwd);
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
    out[1] = in_pipe[1];
    out[2] = out_pipe[0];
    out[3] = err_pipe[0];
    return 0;

fail_pipes:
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
    for (;;) {
        ssize_t n = read(fd, buf, (size_t)cap);
        if (n >= 0) return (int32_t)n;
        if (errno == EINTR) continue;
        return -1;
    }
}

int32_t sdr_sys_touch_file(const char *path)
{
    if (path == NULL || path[0] == '\0') return -1;
    return utimensat(AT_FDCWD, path, NULL, 0) == 0 ? 0 : -1;
}

int32_t sdr_pipe_write(int32_t fd, const void *buf, int32_t len)
{
    if (fd < 0) return -1;
    if (buf == NULL || len <= 0) return 0;
    sdr_ensure_sigpipe_ignored();
    return (sdr_sys_fd_write(fd, buf, (int64_t)len) == (int64_t)len) ? len : -1;
}

int32_t sdr_pipe_close(int32_t fd)
{
    if (fd < 0) return 0;
    return (close(fd) == 0) ? 0 : -1;
}

int32_t sdr_pipe_poll2(int32_t fd0, int32_t fd1, int32_t timeout_ms)
{
    struct pollfd pfds[2];
    int map[2] = {0, 0};
    nfds_t nfds = 0;

    if (fd0 >= 0) {
        pfds[nfds].fd = fd0;
        pfds[nfds].events = POLLIN;
        pfds[nfds].revents = 0;
        map[nfds] = 1;
        nfds++;
    }
    if (fd1 >= 0) {
        pfds[nfds].fd = fd1;
        pfds[nfds].events = POLLIN;
        pfds[nfds].revents = 0;
        map[nfds] = 2;
        nfds++;
    }
    if (nfds == 0) return 0;

    int64_t deadline_ns = (timeout_ms >= 0)
        ? (sdr_sys_time_mono_ns() + (int64_t)timeout_ms * 1000000LL)
        : -1;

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
            return mask;
        }
        if (r == 0) return 0;
        if (errno == EINTR) continue;
        return -1;
    }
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

#endif /* !defined(_WIN32) */

/* ---- Platform-independent helpers shared by POSIX and Win32 ---- */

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

static sdr_mutex_t g_stdin_mu = SDR_MUTEX_INIT;
static unsigned char g_stdin_buf[4096];
static int32_t g_stdin_pos = 0;
static int32_t g_stdin_len = 0;

int32_t sdr_sys_stdin_read(void *buf, int32_t cap)
{
    if (buf == NULL || cap <= 0) return 0;
    sdr_mutex_lock(&g_stdin_mu);
    if (g_stdin_pos < g_stdin_len) {
        int32_t avail = g_stdin_len - g_stdin_pos;
        int32_t take = avail < cap ? avail : cap;
        memcpy(buf, g_stdin_buf + g_stdin_pos, (size_t)take);
        g_stdin_pos += take;
        if (g_stdin_pos >= g_stdin_len) {
            g_stdin_pos = 0;
            g_stdin_len = 0;
        }
        sdr_mutex_unlock(&g_stdin_mu);
        return take;
    }
    int32_t n = sdr_pipe_read(0, buf, cap);
    sdr_mutex_unlock(&g_stdin_mu);
    return n;
}

/* Atomically reads one complete line from fd 0 while holding g_stdin_mu until '\n' or EOF.
 * Returns NULL on immediate EOF or read error.
 * Otherwise returns a malloc'd buffer with a 4-byte little-endian length header followed by
 * the line bytes (trailing '\n' and immediately preceding raw '\r' stripped).
 * Caller must free with sdr_sys_stdin_free().
 */
void *sdr_sys_stdin_readline_alloc(void)
{
    sdr_mutex_lock(&g_stdin_mu);
    size_t cap = 4096;
    size_t len = 0;
    unsigned char *out = (unsigned char *)malloc(4 + cap + 1);
    if (out == NULL) {
        sdr_mutex_unlock(&g_stdin_mu);
        return NULL;
    }
    int got_any = 0;
    int saw_lf = 0;
    int saw_err = 0;
    for (;;) {
        if (g_stdin_pos >= g_stdin_len) {
            int32_t n = sdr_pipe_read(0, g_stdin_buf, (int32_t)sizeof(g_stdin_buf));
            if (n < 0) {
                saw_err = 1;
                break;
            }
            if (n == 0) {
                break;
            }
            g_stdin_pos = 0;
            g_stdin_len = n;
        }
        int32_t avail = g_stdin_len - g_stdin_pos;
        int32_t i = 0;
        while (i < avail && g_stdin_buf[g_stdin_pos + i] != (unsigned char)'\n') {
            i++;
        }
        int found_lf = (i < avail);
        if (i > 0 || found_lf) got_any = 1;
        if (i > 0) {
            if (len + (size_t)i > cap) {
                size_t new_cap = cap;
                while (len + (size_t)i > new_cap) new_cap *= 2;
                unsigned char *nb = (unsigned char *)realloc(out, 4 + new_cap + 1);
                if (nb == NULL) {
                    free(out);
                    sdr_mutex_unlock(&g_stdin_mu);
                    return NULL;
                }
                out = nb;
                cap = new_cap;
            }
            memcpy(out + 4 + len, g_stdin_buf + g_stdin_pos, (size_t)i);
            len += (size_t)i;
        }
        g_stdin_pos += i + (found_lf ? 1 : 0);
        if (g_stdin_pos >= g_stdin_len) {
            g_stdin_pos = 0;
            g_stdin_len = 0;
        }
        if (found_lf) {
            saw_lf = 1;
            break;
        }
    }
    sdr_mutex_unlock(&g_stdin_mu);
    if (saw_err || !got_any) {
        free(out);
        return NULL;
    }
    if (saw_lf && len > 0 && out[4 + len - 1] == (unsigned char)'\r') {
        len--;
    }
    out[4 + len] = '\0';
    uint32_t ulen = (uint32_t)len;
    out[0] = (unsigned char)(ulen & 0xffu);
    out[1] = (unsigned char)((ulen >> 8) & 0xffu);
    out[2] = (unsigned char)((ulen >> 16) & 0xffu);
    out[3] = (unsigned char)((ulen >> 24) & 0xffu);
    return out;
}

void sdr_sys_stdin_free(void *p)
{
    if (p != NULL) free(p);
}

/* ---- Portable OS Thread / Mutex / Cond / Once wrappers for freestanding runtime ---- */

static sdr_mutex_t _sdr_os_static_mu[8] = {
    SDR_MUTEX_INIT, SDR_MUTEX_INIT, SDR_MUTEX_INIT, SDR_MUTEX_INIT,
    SDR_MUTEX_INIT, SDR_MUTEX_INIT, SDR_MUTEX_INIT, SDR_MUTEX_INIT
};
static sdr_cond_t _sdr_os_static_cv[8] = {
    SDR_COND_INIT, SDR_COND_INIT, SDR_COND_INIT, SDR_COND_INIT,
    SDR_COND_INIT, SDR_COND_INIT, SDR_COND_INIT, SDR_COND_INIT
};
static sdr_once_t _sdr_os_static_once[8] = {
    SDR_ONCE_INIT, SDR_ONCE_INIT, SDR_ONCE_INIT, SDR_ONCE_INIT,
    SDR_ONCE_INIT, SDR_ONCE_INIT, SDR_ONCE_INIT, SDR_ONCE_INIT
};

void *sdr_os_static_mutex(int32_t id)
{
    return (id >= 0 && id < 8) ? (void *)&_sdr_os_static_mu[id] : NULL;
}

void *sdr_os_static_cond(int32_t id)
{
    return (id >= 0 && id < 8) ? (void *)&_sdr_os_static_cv[id] : NULL;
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

int32_t sdr_os_cond_timedwait_ms(void *c, void *m, int32_t ms)
{
    return sdr_cond_timedwait_ms((sdr_cond_t *)c, (sdr_mutex_t *)m, (uint32_t)ms) ? 1 : 0;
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
    return sdr_mono_cond_timedwait_ms((sdr_mono_cond_t *)mc, (sdr_mutex_t *)m, (uint32_t)ms) ? 1 : 0;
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

void sdr_os_vm_release_pages(void *addr, size_t len, int32_t aggressive)
{
    size_t ps = sdr_os_page_size();
    uintptr_t raw_start = (uintptr_t)addr;
    uintptr_t raw_end = raw_start + len;
    if (raw_end < raw_start) return;
    uintptr_t aligned_start = (raw_start + (ps - 1u)) & ~(uintptr_t)(ps - 1u);
    uintptr_t aligned_end = raw_end & ~(uintptr_t)(ps - 1u);
    if (aligned_end <= aligned_start) return;
    void *a = (void *)aligned_start;
    size_t n = (size_t)(aligned_end - aligned_start);
#if defined(_WIN32)
    (void)aggressive;
    VirtualAlloc(a, n, MEM_RESET, PAGE_READWRITE);
#elif defined(__APPLE__) && defined(MADV_FREE_REUSABLE)
    madvise(a, n, (aggressive != 0) ? MADV_DONTNEED : MADV_FREE_REUSABLE);
#elif defined(__APPLE__) && defined(MADV_FREE)
    madvise(a, n, (aggressive != 0) ? MADV_DONTNEED : MADV_FREE);
#elif defined(MADV_DONTNEED)
    (void)aggressive;
    madvise(a, n, MADV_DONTNEED);
#else
    (void)aggressive;
    (void)a;
    (void)n;
#endif
}

int32_t sdr_os_env_i64(const char *name, int64_t *out_val)
{
    if (name == NULL || out_val == NULL) return 0;
    const char *v = getenv(name);
    if (v == NULL || v[0] == '\0') return 0;
    *out_val = (int64_t)strtoll(v, NULL, 10);
    return 1;
}

void sdr_os_atexit(void (*fn)(void))
{
    if (fn != NULL) (void)atexit(fn);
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
               "runtime/src/rt_core.sdr u16 byte-pair accessors require little-endian host");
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
extern int32_t gc_aux_cleanup_cancel_i32(int64_t token);
extern int32_t gc_aux_thread_is_blocking_i32(void);
extern int32_t gc_aux_stw_is_requested_i32(void);
extern int32_t gc_core_conc_mark_is_active_i32(void);
extern int32_t gc_internal_is_obj_marked(const void *payload_ptr);
extern int32_t gc_internal_mark_ptr(const void *payload_ptr);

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
__attribute__((naked, noinline)) void gc_enter_blocking_capture(void)
{
    __asm__ volatile(
        "leaq 8(%rsp), %rdi\n\t"
        "subq $56, %rsp\n\t"
        "movq %rbx,  0(%rsp)\n\t"
        "movq %rbp,  8(%rsp)\n\t"
        "movq %r12, 16(%rsp)\n\t"
        "movq %r13, 24(%rsp)\n\t"
        "movq %r14, 32(%rsp)\n\t"
        "movq %r15, 40(%rsp)\n\t"
        "movq %rsp, %rsi\n\t"
        "movl $6, %edx\n\t"
        "call " SDR_ASM_SYM(__sdr_enter_blocking_regs) "\n\t"
        "addq $56, %rsp\n\t"
        "ret\n\t"
    );
}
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

__attribute__((noinline)) void gc_collect_major(void)
{
    void *self = __sdr_tls_thread;
    jmp_buf regs;
    uintptr_t sp_here = sdr_os_current_stack_sp();
    SDR_SAVE_REGS(regs);
    gc_core_collect_major_with_regs(self, &regs, sp_here);
    __asm__ volatile("" : : "r"(&regs) : "memory");
}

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

/* Public C `bool` ABI wrappers (pure Sidra modules return `int32_t`, avoiding `zeroext i1` ABI) */
bool gc_cleanup_cancel(int64_t token)
{
    return gc_aux_cleanup_cancel_i32(token) != 0;
}

bool gc_thread_is_blocking(void)
{
    return gc_aux_thread_is_blocking_i32() != 0;
}

bool gc_stw_is_requested(void)
{
    return gc_aux_stw_is_requested_i32() != 0;
}

bool gc_conc_mark_is_active(void)
{
    return gc_core_conc_mark_is_active_i32() != 0;
}

bool gc_is_obj_marked(const void *payload_ptr)
{
    return gc_internal_is_obj_marked(payload_ptr) != 0;
}

bool gc_mark_ptr(const void *payload_ptr)
{
    return gc_internal_mark_ptr(payload_ptr) != 0;
}

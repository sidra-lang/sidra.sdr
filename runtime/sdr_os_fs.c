/* Sidra Thin On-Demand Filesystem & Dynamic Loader Syscalls (`runtime/sdr_os_fs.c`)
 *
 * Independent static-archive member pulled in only when a program uses `sys.fs`,
 * `sys.env` path/pid queries, or `dlopen`. Consolidates all 7 `stat`-family queries
 * into a single thin `sdr_os_stat()` syscall consumed by pure Sidra `runtime/src/sys_fs.sdr`.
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

#include <stddef.h>
#include <stdint.h>
#include "include/sdr_os_stat.h"

_Static_assert(offsetof(sdr_os_stat_t, kind) == 0 &&
               offsetof(sdr_os_stat_t, is_reg) == 4 &&
               offsetof(sdr_os_stat_t, is_exec) == 8 &&
               offsetof(sdr_os_stat_t, file_mode) == 12 &&
               offsetof(sdr_os_stat_t, dev) == 16 &&
               offsetof(sdr_os_stat_t, ino) == 24 &&
               offsetof(sdr_os_stat_t, size) == 32 &&
               offsetof(sdr_os_stat_t, mtime_sec) == 40 &&
               offsetof(sdr_os_stat_t, mtime_nsec) == 48 &&
               offsetof(sdr_os_stat_t, ctime_sec) == 56 &&
               offsetof(sdr_os_stat_t, ctime_nsec) == 64 &&
               offsetof(sdr_os_stat_t, mtime_ms) == 72 &&
               sizeof(sdr_os_stat_t) == 80,
               "sdr_os_stat_t layout must match runtime/src/sys_fs.sdr");

int64_t sdr_sys_fd_write(int32_t fd, const void *buf, int64_t len);

static int sdr_is_single_component(const char *name)
{
    if (name == NULL || name[0] == '\0') return 0;
    if (name[0] == '.' && (name[1] == '\0' || (name[1] == '.' && name[2] == '\0'))) return 0;
    for (const char *p = name; *p != '\0'; ++p) {
        if (*p == '/' || *p == '\\') return 0;
    }
    return 1;
}

#if defined(_WIN32)

#include "include/sdr_win32_internal.h"
#include <aclapi.h>
#include <fcntl.h>
#include <io.h>
#include <stdio.h>
#include <sys/stat.h>

#if defined(_MSC_VER) || defined(__clang__)
#pragma comment(lib, "advapi32.lib")
#endif

int32_t sdr_os_stat(const char *path, int32_t mode, sdr_os_stat_t *out)
{
    if (out == NULL) return -1;
    memset(out, 0, sizeof(*out));
    out->kind = (mode == 0) ? -1 : 0;
    out->file_mode = -1;
    out->size = -1;
    out->mtime_nsec = -1;
    out->ctime_nsec = -1;
    out->mtime_ms = -1;
    if (path == NULL || path[0] == '\0') return -1;

    wchar_t *wp = sdr_utf8_to_wide(path);
    if (wp == NULL) return -1;

    if (mode == 0) {
        size_t wlen = wcslen(wp);
        while (wlen > 1u && (wp[wlen - 1u] == L'/' || wp[wlen - 1u] == L'\\')) {
            if (wlen == 3u && wp[1] == L':') break;
            wp[--wlen] = L'\0';
        }
        WIN32_FILE_ATTRIBUTE_DATA fad;
        BOOL ok = GetFileAttributesExW(wp, GetFileExInfoStandard, &fad);
        DWORD err = ok ? 0 : GetLastError();
        free(wp);
        if (!ok) {
            if (err == ERROR_FILE_NOT_FOUND || err == ERROR_PATH_NOT_FOUND) out->kind = 0;
            else out->kind = -1;
            return -1;
        }
        DWORD attrs = fad.dwFileAttributes;
        if (attrs & FILE_ATTRIBUTE_REPARSE_POINT) {
            out->kind = (attrs & FILE_ATTRIBUTE_DIRECTORY) ? 4 : 3;
            return 0;
        }
        if (attrs & FILE_ATTRIBUTE_DIRECTORY) {
            out->kind = 2;
            out->mtime_ms = sdr_filetime_to_unix_ms(fad.ftLastWriteTime);
            return 0;
        }
        out->kind = 1;
        out->is_reg = 1;
        out->size = (int64_t)(((uint64_t)fad.nFileSizeHigh << 32) | (uint64_t)fad.nFileSizeLow);
        out->mtime_ms = sdr_filetime_to_unix_ms(fad.ftLastWriteTime);
        return 0;
    }

    if (mode == 4) {
        DWORD attrs = GetFileAttributesW(wp);
        free(wp);
        if (attrs != INVALID_FILE_ATTRIBUTES) {
            out->kind = 1;
            return 0;
        }
        out->kind = 0;
        return -1;
    }

    if (mode == 2) {
        HANDLE h = CreateFileW(
            wp, FILE_READ_ATTRIBUTES, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
            NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
        free(wp);
        if (h == INVALID_HANDLE_VALUE) return -1;
        BY_HANDLE_FILE_INFORMATION fi;
        BOOL ok = GetFileInformationByHandle(h, &fi);
        FILE_BASIC_INFO bi;
        memset(&bi, 0, sizeof(bi));
        BOOL okBasic = ok ? GetFileInformationByHandleEx(h, FileBasicInfo, &bi, (DWORD)sizeof(bi)) : FALSE;
        CloseHandle(h);
        if (!ok || (fi.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY)) return -1;
        out->kind = 1;
        out->is_reg = 1;
        out->dev = (uint64_t)(unsigned long)fi.dwVolumeSerialNumber;
        out->ino = ((uint64_t)fi.nFileIndexHigh << 32) | (uint64_t)fi.nFileIndexLow;
        out->size = (int64_t)(((uint64_t)fi.nFileSizeHigh << 32) | (uint64_t)fi.nFileSizeLow);
        out->mtime_sec = (int64_t)(((uint64_t)fi.ftLastWriteTime.dwHighDateTime << 32) | (uint64_t)fi.ftLastWriteTime.dwLowDateTime);
        out->ctime_sec = (okBasic && bi.ChangeTime.QuadPart > 0) ? (int64_t)bi.ChangeTime.QuadPart : 0;
        out->mtime_ms = sdr_filetime_to_unix_ms(fi.ftLastWriteTime);
        return 0;
    }

    WIN32_FILE_ATTRIBUTE_DATA fad;
    BOOL ok = GetFileAttributesExW(wp, GetFileExInfoStandard, &fad);
    free(wp);
    if (!ok) return -1;
    int is_dir = (fad.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) ? 1 : 0;
    out->kind = is_dir ? 2 : 1;
    out->is_reg = is_dir ? 0 : 1;
    out->is_exec = is_dir ? 0 : 1;
    out->size = is_dir ? -1 : (int64_t)(((uint64_t)fad.nFileSizeHigh << 32) | (uint64_t)fad.nFileSizeLow);
    out->mtime_ms = sdr_filetime_to_unix_ms(fad.ftLastWriteTime);
    return 0;
}

static int32_t sdr_win_is_dir_local(const char *path)
{
    sdr_os_stat_t st;
    return (sdr_os_stat(path, 1, &st) == 0 && st.kind == 2) ? 1 : 0;
}

static INIT_ONCE _exe_path_once = INIT_ONCE_STATIC_INIT;
static char _exe_path_buf[4096];

static BOOL CALLBACK sdr_init_exe_path_cb(PINIT_ONCE once, PVOID param, PVOID *ctx)
{
    (void)once;
    (void)param;
    (void)ctx;
    wchar_t wbuf[2048];
    DWORD n = GetModuleFileNameW(NULL, wbuf, (DWORD)(sizeof(wbuf) / sizeof(wbuf[0])));
    if (n > 0 && n < (DWORD)(sizeof(wbuf) / sizeof(wbuf[0]))) {
        wbuf[n] = L'\0';
        int ulen = WideCharToMultiByte(
            CP_UTF8, 0, wbuf, -1, _exe_path_buf, (int)sizeof(_exe_path_buf), NULL, NULL);
        if (ulen <= 0) _exe_path_buf[0] = '\0';
    }
    return TRUE;
}

const char *sdr_sys_exe_path(void)
{
    InitOnceExecuteOnce(&_exe_path_once, sdr_init_exe_path_cb, NULL, NULL);
    return _exe_path_buf[0] != '\0' ? _exe_path_buf : NULL;
}

int32_t sdr_sys_getpid(void)
{
    return (int32_t)GetCurrentProcessId();
}

char *sdr_sys_realpath(const char *path)
{
    if (path == NULL || path[0] == '\0') return NULL;
    wchar_t *wp = sdr_utf8_to_wide(path);
    if (wp == NULL) return NULL;

    /* Prefer GetFinalPathNameByHandleW to resolve directory junctions/symlinks & normalize case/volume */
    HANDLE h = CreateFileW(
        wp, 0, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
        NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, NULL);
    if (h != INVALID_HANDLE_VALUE) {
        DWORD need = GetFinalPathNameByHandleW(h, NULL, 0, FILE_NAME_NORMALIZED | VOLUME_NAME_DOS);
        if (need > 0) {
            wchar_t *wfinal = (wchar_t *)malloc(((size_t)need + 1u) * sizeof(wchar_t));
            if (wfinal != NULL) {
                DWORD got = GetFinalPathNameByHandleW(h, wfinal, need, FILE_NAME_NORMALIZED | VOLUME_NAME_DOS);
                CloseHandle(h);
                free(wp);
                if (got > 0 && got < need) {
                    /* Normalize `\\?\UNC\server\share` -> `\\server\share` and `\\?\C:\...` -> `C:\...` */
                    const wchar_t *norm = wfinal;
                    wchar_t *unc_buf = NULL;
                    if (wcsncmp(wfinal, L"\\\\?\\UNC\\", 8) == 0) {
                        size_t rlen = wcslen(wfinal + 8);
                        unc_buf = (wchar_t *)malloc((rlen + 3u) * sizeof(wchar_t));
                        if (unc_buf != NULL) {
                            unc_buf[0] = L'\\';
                            unc_buf[1] = L'\\';
                            memcpy(unc_buf + 2, wfinal + 8, (rlen + 1u) * sizeof(wchar_t));
                            norm = unc_buf;
                        }
                    } else if (wcsncmp(wfinal, L"\\\\?\\", 4) == 0) {
                        norm = wfinal + 4;
                    }
                    char *utf8 = sdr_wide_to_utf8_alloc(norm);
                    free(unc_buf);
                    free(wfinal);
                    return utf8;
                }
                free(wfinal);
                return NULL;
            }
        }
        CloseHandle(h);
    }

    /* Fallback if entry exists but handle could not be opened */
    DWORD attrs = GetFileAttributesW(wp);
    if (attrs == INVALID_FILE_ATTRIBUTES) {
        free(wp);
        return NULL;
    }
    DWORD need = GetFullPathNameW(wp, 0, NULL, NULL);
    if (need == 0) {
        free(wp);
        return NULL;
    }
    wchar_t *wfull = (wchar_t *)malloc(((size_t)need + 1u) * sizeof(wchar_t));
    if (wfull == NULL) {
        free(wp);
        return NULL;
    }
    DWORD got = GetFullPathNameW(wp, need, wfull, NULL);
    free(wp);
    if (got == 0) {
        free(wfull);
        return NULL;
    }
    char *utf8 = sdr_wide_to_utf8_alloc(wfull);
    free(wfull);
    return utf8;
}

void *sdr_sys_fopen(const char *path, const char *mode)
{
    if (path == NULL || mode == NULL) return NULL;
    wchar_t *wp = sdr_utf8_to_wide(path);
    if (wp == NULL) return NULL;
    /* For read-only opens, grant FILE_SHARE_DELETE so concurrent atomic
     * replace/rename (e.g. editors or `os.replace` during `--watch`) never
     * fails with ERROR_ACCESS_DENIED (WinError 5). */
    if (mode[0] == 'r' && strchr(mode, '+') == NULL) {
        HANDLE h = CreateFileW(
            wp,
            GENERIC_READ,
            FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
            NULL,
            OPEN_EXISTING,
            FILE_ATTRIBUTE_NORMAL,
            NULL);
        free(wp);
        if (h == INVALID_HANDLE_VALUE) return NULL;
        int flags = _O_RDONLY | (strchr(mode, 'b') != NULL ? _O_BINARY : _O_TEXT);
        int fd = _open_osfhandle((intptr_t)h, flags);
        if (fd < 0) {
            CloseHandle(h);
            return NULL;
        }
        FILE *fp = _fdopen(fd, mode);
        if (fp == NULL) {
            _close(fd);
            return NULL;
        }
        return (void *)fp;
    }
    wchar_t *wm = sdr_utf8_to_wide(mode);
    if (wm == NULL) {
        free(wp);
        return NULL;
    }
    FILE *fp = _wfopen(wp, wm);
    free(wp);
    free(wm);
    return (void *)fp;
}

int32_t sdr_sys_remove(const char *path)
{
    if (path == NULL || path[0] == '\0') return -1;
    wchar_t *wp = sdr_utf8_to_wide(path);
    if (wp == NULL) return -1;
    BOOL ok = DeleteFileW(wp);
    if (!ok && GetLastError() == ERROR_ACCESS_DENIED) {
        DWORD attrs = GetFileAttributesW(wp);
        if (attrs != INVALID_FILE_ATTRIBUTES && (attrs & FILE_ATTRIBUTE_READONLY)) {
            if (SetFileAttributesW(wp, attrs & ~FILE_ATTRIBUTE_READONLY)) {
                ok = DeleteFileW(wp);
                if (!ok) {
                    DWORD del_err = GetLastError();
                    (void)SetFileAttributesW(wp, attrs);
                    SetLastError(del_err);
                }
            }
        }
    }
    free(wp);
    return ok ? 0 : -1;
}

int32_t sdr_sys_rmdir(const char *path)
{
    if (path == NULL || path[0] == '\0') return -1;
    wchar_t *wp = sdr_utf8_to_wide(path);
    if (wp == NULL) return -1;
    BOOL ok = RemoveDirectoryW(wp);
    free(wp);
    return ok ? 0 : -1;
}

int32_t sdr_sys_mkdir(const char *path)
{
    if (path == NULL || path[0] == '\0') return -1;
    wchar_t *wp = sdr_utf8_to_wide(path);
    if (wp == NULL) return -1;
    BOOL ok = CreateDirectoryW(wp, NULL);
    DWORD err = ok ? 0 : GetLastError();
    free(wp);
    if (ok) return 0;
    if (err == ERROR_ALREADY_EXISTS) {
        return sdr_win_is_dir_local(path) ? 0 : -1;
    }
    return -1;
}

typedef struct {
    HANDLE hFind;
    WIN32_FIND_DATAW ffd;
    int has_first;
    char name_utf8[1040];
} sdr_win_dir_t;

void *sdr_sys_dir_open(const char *path)
{
    if (path == NULL || path[0] == '\0') return NULL;
    size_t len = strlen(path);
    char *pat = (char *)malloc(len + 4u);
    if (pat == NULL) return NULL;
    memcpy(pat, path, len);
    if (len > 0 && (path[len - 1] == '/' || path[len - 1] == '\\')) {
        pat[len] = '*';
        pat[len + 1] = '\0';
    } else {
        pat[len] = '\\';
        pat[len + 1] = '*';
        pat[len + 2] = '\0';
    }
    wchar_t *wpat = sdr_utf8_to_wide(pat);
    free(pat);
    if (wpat == NULL) return NULL;

    sdr_win_dir_t *d = (sdr_win_dir_t *)calloc(1, sizeof(sdr_win_dir_t));
    if (d == NULL) {
        free(wpat);
        return NULL;
    }
    d->hFind = FindFirstFileW(wpat, &d->ffd);
    free(wpat);
    if (d->hFind == INVALID_HANDLE_VALUE) {
        free(d);
        return NULL;
    }
    d->has_first = 1;
    return (void *)d;
}

const char *sdr_sys_dir_next(void *dir)
{
    if (dir == NULL) return NULL;
    sdr_win_dir_t *d = (sdr_win_dir_t *)dir;
    for (;;) {
        if (d->has_first) {
            d->has_first = 0;
        } else {
            if (!FindNextFileW(d->hFind, &d->ffd)) return NULL;
        }
        if (wcscmp(d->ffd.cFileName, L".") == 0 || wcscmp(d->ffd.cFileName, L"..") == 0) {
            continue;
        }
        int n = WideCharToMultiByte(
            CP_UTF8, 0, d->ffd.cFileName, -1, d->name_utf8, (int)sizeof(d->name_utf8), NULL, NULL);
        if (n <= 0) continue;
        return d->name_utf8;
    }
}

int32_t sdr_sys_dir_close(void *dir)
{
    if (dir == NULL) return 0;
    sdr_win_dir_t *d = (sdr_win_dir_t *)dir;
    if (d->hFind != INVALID_HANDLE_VALUE) {
        FindClose(d->hFind);
    }
    free(d);
    return 0;
}

int64_t sdr_sys_fp_size(void *fp)
{
    if (fp == NULL) return -1;
    int fd = _fileno((FILE *)fp);
    if (fd < 0) return -1;
    struct _stat64 st;
    if (_fstat64(fd, &st) != 0 || (st.st_mode & _S_IFREG) == 0 || st.st_size < 0) return -1;
    return (int64_t)st.st_size;
}

void *sdr_sys_mmap_open_len(const char *path, int64_t *out_len)
{
    if (out_len != NULL) *out_len = -1;
    if (path == NULL || path[0] == '\0') return NULL;
    wchar_t *wp = sdr_utf8_to_wide(path);
    if (wp == NULL) return NULL;
    HANDLE hFile = CreateFileW(
        wp, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
        NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
    free(wp);
    if (hFile == INVALID_HANDLE_VALUE) return NULL;

    if (GetFileType(hFile) != FILE_TYPE_DISK) {
        CloseHandle(hFile);
        return NULL;
    }
    BY_HANDLE_FILE_INFORMATION fi;
    if (!GetFileInformationByHandle(hFile, &fi) || (fi.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY)) {
        CloseHandle(hFile);
        return NULL;
    }
    LARGE_INTEGER sz;
    if (!GetFileSizeEx(hFile, &sz) || sz.QuadPart < 0) {
        CloseHandle(hFile);
        return NULL;
    }
    if (sz.QuadPart == 0) {
        CloseHandle(hFile);
        if (out_len != NULL) *out_len = 0;
        return NULL;
    }
    if ((uint64_t)sz.QuadPart > (uint64_t)((SIZE_T)-1)) {
        CloseHandle(hFile);
        return NULL;
    }
    HANDLE hMap = CreateFileMappingW(
        hFile, NULL, PAGE_READONLY,
        (DWORD)sz.HighPart, (DWORD)sz.LowPart, NULL);
    CloseHandle(hFile);
    if (hMap == NULL) return NULL;

    SIZE_T map_len = (SIZE_T)sz.QuadPart;
    void *view = MapViewOfFile(hMap, FILE_MAP_READ, 0, 0, map_len);
    CloseHandle(hMap);
    if (view == NULL) return NULL;
    MEMORY_BASIC_INFORMATION mbi;
    if (VirtualQuery(view, &mbi, sizeof(mbi)) == 0 || mbi.RegionSize < map_len) {
        UnmapViewOfFile(view);
        return NULL;
    }
    if (out_len != NULL) *out_len = (int64_t)sz.QuadPart;
    return view;
}

int32_t sdr_sys_mmap_close(void *ptr, int64_t len)
{
    if (ptr == NULL || len <= 0) return 0;
    return UnmapViewOfFile(ptr) ? 0 : -1;
}

void *sdr_sys_mmap_open_owned(const char *path, int64_t *out_len)
{
    return sdr_sys_mmap_open_len(path, out_len);
}

void sdr_sys_mmap_unmap_owned(void *ptr)
{
    if (ptr != NULL) {
        (void)UnmapViewOfFile(ptr);
    }
}

void *sdr_sys_mmap_unmap_fn(void)
{
    return (void *)(uintptr_t)&sdr_sys_mmap_unmap_owned;
}

typedef struct sdr_rfd {
    HANDLE h;
} sdr_rfd_t;

void *sdr_sys_rfd_open(const char *path, int64_t *out_size)
{
    if (out_size != NULL) *out_size = -1;
    if (path == NULL || path[0] == '\0') return NULL;
    wchar_t *wp = sdr_utf8_to_wide(path);
    if (wp == NULL) return NULL;
    HANDLE h = CreateFileW(
        wp, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
        NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
    free(wp);
    if (h == INVALID_HANDLE_VALUE) return NULL;
    if (GetFileType(h) != FILE_TYPE_DISK) {
        CloseHandle(h);
        return NULL;
    }
    BY_HANDLE_FILE_INFORMATION fi;
    if (!GetFileInformationByHandle(h, &fi) || (fi.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY)) {
        CloseHandle(h);
        return NULL;
    }
    LARGE_INTEGER sz;
    if (!GetFileSizeEx(h, &sz) || sz.QuadPart < 0) {
        CloseHandle(h);
        return NULL;
    }
    sdr_rfd_t *r = (sdr_rfd_t *)malloc(sizeof(sdr_rfd_t));
    if (r == NULL) {
        CloseHandle(h);
        return NULL;
    }
    r->h = h;
    if (out_size != NULL) *out_size = (int64_t)sz.QuadPart;
    return (void *)r;
}

int64_t sdr_sys_rfd_read_at(void *rfd, int64_t off, void *dst, int64_t count)
{
    if (rfd == NULL || dst == NULL || off < 0 || count < 0) return -1;
    if (count == 0) return 0;
    sdr_rfd_t *r = (sdr_rfd_t *)rfd;
    uint8_t *out = (uint8_t *)dst;
    int64_t total = 0;
    while (total < count) {
        int64_t rem = count - total;
        DWORD want = (rem > (int64_t)0x40000000LL) ? (DWORD)0x40000000U : (DWORD)rem;
        uint64_t pos = (uint64_t)(off + total);
        OVERLAPPED ov;
        memset(&ov, 0, sizeof(ov));
        ov.Offset = (DWORD)(pos & 0xFFFFFFFFULL);
        ov.OffsetHigh = (DWORD)(pos >> 32);
        DWORD got = 0;
        if (!ReadFile(r->h, out + total, want, &got, &ov)) {
            DWORD err = GetLastError();
            if (err == ERROR_HANDLE_EOF) break;
            return (total > 0) ? total : -1;
        }
        if (got == 0) break;
        total += (int64_t)got;
    }
    return total;
}

void sdr_sys_rfd_close(void *rfd)
{
    if (rfd == NULL) return;
    sdr_rfd_t *r = (sdr_rfd_t *)rfd;
    if (r->h != INVALID_HANDLE_VALUE) CloseHandle(r->h);
    free(r);
}

void *sdr_sys_rfd_close_fn(void)
{
    return (void *)(uintptr_t)&sdr_sys_rfd_close;
}

int32_t sdr_os_replace_file(const char *src, const char *dst)
{
    if (src == NULL || dst == NULL) return -1;
    wchar_t *wsrc = sdr_utf8_to_wide(src);
    wchar_t *wdst = sdr_utf8_to_wide(dst);
    if (wsrc == NULL || wdst == NULL) {
        free(wsrc);
        free(wdst);
        return -1;
    }
    BOOL ok = MoveFileExW(wsrc, wdst, MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH);
    free(wsrc);
    free(wdst);
    return ok ? 0 : -1;
}

int32_t sdr_sys_rename(const char *src, const char *dst)
{
    if (src == NULL || dst == NULL) return -1;
    wchar_t *wsrc = sdr_utf8_to_wide(src);
    wchar_t *wdst = sdr_utf8_to_wide(dst);
    if (wsrc == NULL || wdst == NULL) {
        free(wsrc);
        free(wdst);
        return -1;
    }
    BOOL ok = MoveFileExW(wsrc, wdst, MOVEFILE_REPLACE_EXISTING);
    free(wsrc);
    free(wdst);
    return ok ? 0 : -1;
}

int32_t sdr_sys_rename_noreplace(const char *src, const char *dst)
{
    /* Publish-if-absent for immutable content-addressed files: flags=0 makes an existing `dst`
     * fail with ERROR_ALREADY_EXISTS *without* opening/deleting it, so a concurrent reader
     * (e.g. `link.exe` holding the `.o`) is never disturbed (replace-rename would LNK1104). */
    if (src == NULL || dst == NULL) return -1;
    wchar_t *wsrc = sdr_utf8_to_wide(src);
    wchar_t *wdst = sdr_utf8_to_wide(dst);
    if (wsrc == NULL || wdst == NULL) {
        free(wsrc);
        free(wdst);
        return -1;
    }
    BOOL ok = MoveFileExW(wsrc, wdst, 0);
    free(wsrc);
    free(wdst);
    return ok ? 0 : -1;
}

int32_t sdr_os_replace_hardlink(const char *src, const char *dst)
{
    if (src == NULL || dst == NULL) return -1;
    wchar_t *wsrc = sdr_utf8_to_wide(src);
    wchar_t *wdst = sdr_utf8_to_wide(dst);
    if (wsrc == NULL || wdst == NULL) {
        free(wsrc);
        free(wdst);
        return -1;
    }
    /* Plain DeleteFileW intentionally preserves FILE_ATTRIBUTE_READONLY destinations. */
    (void)DeleteFileW(wdst);
    BOOL ok = CreateHardLinkW(wdst, wsrc, NULL);
    free(wsrc);
    free(wdst);
    return ok ? 0 : -1;
}

int32_t sdr_os_copy_file_data(const char *src, const char *dst, int32_t make_exec)
{
    (void)make_exec;
    if (src == NULL || dst == NULL) return -1;
    wchar_t *wsrc = sdr_utf8_to_wide(src);
    wchar_t *wdst = sdr_utf8_to_wide(dst);
    if (wsrc == NULL || wdst == NULL) {
        free(wsrc);
        free(wdst);
        return -1;
    }
    BOOL ok = CopyFileW(wsrc, wdst, FALSE);
    free(wsrc);
    free(wdst);
    return ok ? 0 : -1;
}

int32_t sdr_sys_chmod(const char *path, int32_t mode)
{
    if (path == NULL || mode < 0) return -1;
    wchar_t *wp = sdr_utf8_to_wide(path);
    if (wp == NULL) return -1;
    int pmode = (mode & 0222) ? (_S_IREAD | _S_IWRITE) : _S_IREAD;
    int rc = _wchmod(wp, pmode);
    free(wp);
    return (rc == 0) ? 0 : -1;
}

/* Create a brand-new file exclusively (`CREATE_NEW`), write `len` bytes, optionally flush,
 * and close. `flags`: bit 0 = FlushFileBuffers, bit 1 = owner-only protected DACL,
 * bit 2 = template mode (skip readonly chmod). Returns 0 = ok, 1 = exists, -1 = error. */
int32_t sdr_os_create_write_file(
    const char *path, const void *buf, int64_t len, int32_t mode, int32_t flags)
{
    if (path == NULL || path[0] == '\0' || len < 0 || (len > 0 && buf == NULL)) return -1;
    wchar_t *wp = sdr_utf8_to_wide(path);
    if (wp == NULL) return -1;

    HANDLE h = INVALID_HANDLE_VALUE;
    DWORD createErr = ERROR_SUCCESS;
    if ((flags & 2) != 0) {
        /* Build a restrictive owner-only protected DACL so the staged file is never
         * readable by other users between CreateFileW and sdr_sys_copy_file_acl. */
        HANDLE tok = NULL;
        if (!OpenProcessToken(GetCurrentProcess(), TOKEN_QUERY, &tok)) {
            free(wp);
            return -1;
        }
        DWORD need = 0;
        GetTokenInformation(tok, TokenUser, NULL, 0, &need);
        if (need == 0) {
            CloseHandle(tok);
            free(wp);
            return -1;
        }
        TOKEN_USER *tu = (TOKEN_USER *)malloc(need);
        if (tu == NULL || !GetTokenInformation(tok, TokenUser, tu, need, &need)) {
            free(tu);
            CloseHandle(tok);
            free(wp);
            return -1;
        }
        CloseHandle(tok);

        EXPLICIT_ACCESSW ea;
        ZeroMemory(&ea, sizeof(ea));
        ea.grfAccessPermissions = FILE_ALL_ACCESS;
        ea.grfAccessMode = SET_ACCESS;
        ea.grfInheritance = NO_INHERITANCE;
        ea.Trustee.TrusteeForm = TRUSTEE_IS_SID;
        ea.Trustee.TrusteeType = TRUSTEE_IS_USER;
        ea.Trustee.ptstrName = (LPWCH)tu->User.Sid;

        PACL ownerDacl = NULL;
        if (SetEntriesInAclW(1, &ea, NULL, &ownerDacl) != ERROR_SUCCESS || ownerDacl == NULL) {
            free(tu);
            free(wp);
            return -1;
        }
        SECURITY_DESCRIPTOR sd;
        if (!InitializeSecurityDescriptor(&sd, SECURITY_DESCRIPTOR_REVISION) ||
            !SetSecurityDescriptorDacl(&sd, TRUE, ownerDacl, FALSE) ||
            !SetSecurityDescriptorControl(&sd, SE_DACL_PROTECTED, SE_DACL_PROTECTED)) {
            LocalFree(ownerDacl);
            free(tu);
            free(wp);
            return -1;
        }
        SECURITY_ATTRIBUTES sa;
        sa.nLength = sizeof(sa);
        sa.lpSecurityDescriptor = &sd;
        sa.bInheritHandle = FALSE;

        h = CreateFileW(wp, GENERIC_WRITE, 0, &sa, CREATE_NEW, FILE_ATTRIBUTE_NORMAL, NULL);
        if (h == INVALID_HANDLE_VALUE) createErr = GetLastError();
        LocalFree(ownerDacl);
        free(tu);
    } else {
        h = CreateFileW(wp, GENERIC_WRITE, 0, NULL, CREATE_NEW, FILE_ATTRIBUTE_NORMAL, NULL);
        if (h == INVALID_HANDLE_VALUE) createErr = GetLastError();
    }

    if (h == INVALID_HANDLE_VALUE) {
        free(wp);
        if (createErr == ERROR_FILE_EXISTS || createErr == ERROR_ALREADY_EXISTS) return 1;
        return -1;
    }

    const uint8_t *p = (const uint8_t *)buf;
    int64_t rem = len;
    int ok = 1;
    while (rem > 0) {
        DWORD chunk = (rem > 0x40000000LL) ? (DWORD)0x40000000U : (DWORD)rem;
        DWORD written = 0;
        if (!WriteFile(h, p, chunk, &written, NULL) || written == 0) {
            ok = 0;
            break;
        }
        p += written;
        rem -= (int64_t)written;
    }
    if (ok && (flags & 1) != 0 && !FlushFileBuffers(h)) ok = 0;
    if (!CloseHandle(h)) ok = 0;
    if (!ok) {
        DeleteFileW(wp);
        free(wp);
        return -1;
    }
    if ((flags & 6) == 0 && mode >= 0 && (mode & 0222) == 0) {
        (void)_wchmod(wp, _S_IREAD);
    }
    free(wp);
    return 0;
}

int32_t sdr_sys_copy_file_acl(const char *src, const char *dst)
{
    if (src == NULL || dst == NULL || src[0] == '\0' || dst[0] == '\0') return -1;
    wchar_t *wsrc = sdr_utf8_to_wide(src);
    wchar_t *wdst = sdr_utf8_to_wide(dst);
    if (wsrc == NULL || wdst == NULL) {
        free(wsrc);
        free(wdst);
        return -1;
    }
    PACL dacl = NULL;
    PSECURITY_DESCRIPTOR sd = NULL;
    DWORD grc = GetNamedSecurityInfoW(wsrc, SE_FILE_OBJECT, DACL_SECURITY_INFORMATION, NULL, NULL, &dacl, NULL, &sd);
    if (grc != ERROR_SUCCESS) {
        free(wsrc);
        free(wdst);
        return -1;
    }
    SECURITY_DESCRIPTOR_CONTROL ctrl = 0;
    DWORD rev = 0;
    SECURITY_INFORMATION secInfo = DACL_SECURITY_INFORMATION;
    if (GetSecurityDescriptorControl(sd, &ctrl, &rev)) {
        if (ctrl & SE_DACL_PROTECTED) secInfo |= PROTECTED_DACL_SECURITY_INFORMATION;
        else secInfo |= UNPROTECTED_DACL_SECURITY_INFORMATION;
    }
    DWORD src_rc = SetNamedSecurityInfoW(wdst, SE_FILE_OBJECT, secInfo, NULL, NULL, dacl, NULL);
    LocalFree(sd);
    DWORD attrs = GetFileAttributesW(wsrc);
    if (src_rc == ERROR_SUCCESS && attrs != INVALID_FILE_ATTRIBUTES && (attrs & FILE_ATTRIBUTE_READONLY)) {
        DWORD dattrs = GetFileAttributesW(wdst);
        if (dattrs != INVALID_FILE_ATTRIBUTES) {
            SetFileAttributesW(wdst, dattrs | FILE_ATTRIBUTE_READONLY);
        }
    }
    free(wsrc);
    free(wdst);
    return (src_rc == ERROR_SUCCESS) ? 0 : -1;
}

int32_t sdr_sys_touch_file(const char *path)
{
    if (path == NULL || path[0] == '\0') return -1;
    wchar_t *wpath = sdr_utf8_to_wide(path);
    if (wpath == NULL) return -1;
    DWORD attrs = GetFileAttributesW(wpath);
    if (attrs == INVALID_FILE_ATTRIBUTES || (attrs & (FILE_ATTRIBUTE_REPARSE_POINT | FILE_ATTRIBUTE_DIRECTORY))) {
        free(wpath);
        return -1;
    }
    HANDLE h = CreateFileW(wpath, FILE_WRITE_ATTRIBUTES, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
    free(wpath);
    if (h == INVALID_HANDLE_VALUE) return -1;
    FILETIME ft;
    GetSystemTimeAsFileTime(&ft);
    int32_t ok = SetFileTime(h, NULL, NULL, &ft) ? 0 : -1;
    CloseHandle(h);
    return ok;
}

int64_t sdr_sys_disk_free_bytes(const char *path)
{
    if (path == NULL || path[0] == '\0') return -1;
    wchar_t *wpath = sdr_utf8_to_wide(path);
    if (wpath == NULL) return -1;
    ULARGE_INTEGER avail;
    BOOL ok = GetDiskFreeSpaceExW(wpath, &avail, NULL, NULL);
    free(wpath);
    if (!ok) return -1;
    return (avail.QuadPart > (ULONGLONG)INT64_MAX) ? INT64_MAX : (int64_t)avail.QuadPart;
}

/* OS-native reader-writer file lock (Win32 LockFileEx; auto-released by kernel on exit/crash).
 * mode: 0=SH blocking, 1=SH non-blocking, 2=EX blocking, 3=EX non-blocking.
 * Returns: >0 handle on success, 0 on BUSY (non-blocking), -1 on error. */
int64_t sdr_sys_flock_open(const char *path, int32_t mode)
{
    if (path == NULL || path[0] == '\0') return -1;
    wchar_t *wpath = sdr_utf8_to_wide(path);
    if (wpath == NULL) return -1;
    DWORD attrs = GetFileAttributesW(wpath);
    if (attrs != INVALID_FILE_ATTRIBUTES && (attrs & (FILE_ATTRIBUTE_REPARSE_POINT | FILE_ATTRIBUTE_DIRECTORY))) {
        free(wpath);
        return -1;
    }
    HANDLE h = CreateFileW(
        wpath, GENERIC_READ | GENERIC_WRITE,
        FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
        NULL, OPEN_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    free(wpath);
    if (h == INVALID_HANDLE_VALUE) return -1;
    OVERLAPPED ov;
    memset(&ov, 0, sizeof(ov));
    DWORD flags = ((mode == 2 || mode == 3) ? LOCKFILE_EXCLUSIVE_LOCK : 0)
                | ((mode == 1 || mode == 3) ? LOCKFILE_FAIL_IMMEDIATELY : 0);
    if (!LockFileEx(h, flags, 0, 1, 0, &ov)) {
        DWORD err = GetLastError();
        CloseHandle(h);
        return (err == ERROR_LOCK_VIOLATION) ? 0 : -1;
    }
    return (int64_t)(uintptr_t)h;
}

int32_t sdr_sys_flock_downgrade(int64_t handle)
{
    if (handle <= 0) return -1;
    HANDLE h = (HANDLE)(uintptr_t)handle;
    OVERLAPPED ov;
    memset(&ov, 0, sizeof(ov));
    if (!UnlockFileEx(h, 0, 1, 0, &ov)) return -1;
    memset(&ov, 0, sizeof(ov));
    return LockFileEx(h, 0, 0, 1, 0, &ov) ? 0 : -1;
}

int32_t sdr_sys_flock_close(int64_t handle)
{
    if (handle <= 0) return -1;
    HANDLE h = (HANDLE)(uintptr_t)handle;
    OVERLAPPED ov;
    memset(&ov, 0, sizeof(ov));
    (void)UnlockFileEx(h, 0, 1, 0, &ov);
    return CloseHandle(h) ? 0 : -1;
}

int64_t sdr_os_fd_soft_limit(void)
{
    return 1024;
}

typedef struct {
    char *utf8_path;
} sdr_win_safedir_t;

static char *sdr_win_join_child(const char *parent, const char *name)
{
    size_t lp = strlen(parent);
    size_t ln = strlen(name);
    while (lp > 1u && (parent[lp - 1u] == '/' || parent[lp - 1u] == '\\')) {
        if (lp == 3u && parent[1] == ':') break;
        lp--;
    }
    char *out = (char *)malloc(lp + ln + 2u);
    if (out == NULL) return NULL;
    memcpy(out, parent, lp);
    out[lp] = '\\';
    memcpy(out + lp + 1u, name, ln + 1u);
    return out;
}

void *sdr_sys_safedir_open_root(const char *path)
{
    if (path == NULL || path[0] == '\0') return NULL;
    wchar_t *wp = sdr_utf8_to_wide(path);
    if (wp == NULL) return NULL;
    size_t wlen = wcslen(wp);
    while (wlen > 1u && (wp[wlen - 1u] == L'/' || wp[wlen - 1u] == L'\\')) {
        if (wlen == 3u && wp[1] == L':') break;
        wp[--wlen] = L'\0';
    }
    DWORD attrs = GetFileAttributesW(wp);
    free(wp);
    if (attrs == INVALID_FILE_ATTRIBUTES || (attrs & FILE_ATTRIBUTE_REPARSE_POINT) || !(attrs & FILE_ATTRIBUTE_DIRECTORY)) {
        return NULL;
    }
    sdr_win_safedir_t *d = (sdr_win_safedir_t *)malloc(sizeof(sdr_win_safedir_t));
    if (d == NULL) return NULL;
    size_t len = strlen(path);
    d->utf8_path = (char *)malloc(len + 1u);
    if (d->utf8_path == NULL) {
        free(d);
        return NULL;
    }
    memcpy(d->utf8_path, path, len + 1u);
    return (void *)d;
}

void *sdr_sys_safedir_open_child(void *parent, const char *name)
{
    if (parent == NULL || !sdr_is_single_component(name)) return NULL;
    sdr_win_safedir_t *p = (sdr_win_safedir_t *)parent;
    char *child = sdr_win_join_child(p->utf8_path, name);
    if (child == NULL) return NULL;
    void *res = sdr_sys_safedir_open_root(child);
    free(child);
    return res;
}

void sdr_sys_safedir_close(void *dir)
{
    if (dir == NULL) return;
    sdr_win_safedir_t *d = (sdr_win_safedir_t *)dir;
    free(d->utf8_path);
    free(d);
}

void *sdr_sys_safedir_iter_open(void *dir)
{
    if (dir == NULL) return NULL;
    sdr_win_safedir_t *d = (sdr_win_safedir_t *)dir;
    return sdr_sys_dir_open(d->utf8_path);
}

int32_t sdr_sys_safedir_stat(void *dir, const char *name, int64_t *out_pair)
{
    if (out_pair != NULL) { out_pair[0] = -1; out_pair[1] = -1; }
    if (dir == NULL || !sdr_is_single_component(name)) return -1;
    sdr_win_safedir_t *d = (sdr_win_safedir_t *)dir;
    char *child = sdr_win_join_child(d->utf8_path, name);
    if (child == NULL) return -1;
    sdr_os_stat_t st;
    int32_t rc = sdr_os_stat(child, 0, &st);
    free(child);
    if (out_pair != NULL && rc == 0) {
        out_pair[0] = st.size;
        out_pair[1] = st.mtime_ms;
    }
    return st.kind;
}

int32_t sdr_sys_safedir_unlink_reg(void *dir, const char *name)
{
    if (dir == NULL || !sdr_is_single_component(name)) return -1;
    sdr_win_safedir_t *d = (sdr_win_safedir_t *)dir;
    char *child = sdr_win_join_child(d->utf8_path, name);
    if (child == NULL) return -1;
    wchar_t *wp = sdr_utf8_to_wide(child);
    free(child);
    if (wp == NULL) return -1;
    DWORD attrs = GetFileAttributesW(wp);
    if (attrs == INVALID_FILE_ATTRIBUTES || (attrs & (FILE_ATTRIBUTE_REPARSE_POINT | FILE_ATTRIBUTE_DIRECTORY))) {
        free(wp);
        return -1;
    }
    if (attrs & FILE_ATTRIBUTE_READONLY) {
        SetFileAttributesW(wp, attrs & ~FILE_ATTRIBUTE_READONLY);
    }
    BOOL ok = DeleteFileW(wp);
    free(wp);
    return ok ? 0 : -1;
}

int32_t sdr_sys_safedir_rmdir(void *dir, const char *name)
{
    if (dir == NULL || !sdr_is_single_component(name)) return -1;
    sdr_win_safedir_t *d = (sdr_win_safedir_t *)dir;
    char *child = sdr_win_join_child(d->utf8_path, name);
    if (child == NULL) return -1;
    wchar_t *wp = sdr_utf8_to_wide(child);
    free(child);
    if (wp == NULL) return -1;
    DWORD attrs = GetFileAttributesW(wp);
    if (attrs == INVALID_FILE_ATTRIBUTES || (attrs & FILE_ATTRIBUTE_REPARSE_POINT) || !(attrs & FILE_ATTRIBUTE_DIRECTORY)) {
        free(wp);
        return -1;
    }
    BOOL ok = RemoveDirectoryW(wp);
    free(wp);
    return ok ? 0 : -1;
}

int32_t sdr_sys_safedir_rename_child(void *dir, const char *old_name, const char *new_name)
{
    if (dir == NULL || !sdr_is_single_component(old_name) || !sdr_is_single_component(new_name)) return -1;
    sdr_win_safedir_t *d = (sdr_win_safedir_t *)dir;
    char *c_old = sdr_win_join_child(d->utf8_path, old_name);
    char *c_new = sdr_win_join_child(d->utf8_path, new_name);
    if (c_old == NULL || c_new == NULL) {
        free(c_old);
        free(c_new);
        return -1;
    }
    wchar_t *w_old = sdr_utf8_to_wide(c_old);
    wchar_t *w_new = sdr_utf8_to_wide(c_new);
    free(c_old);
    free(c_new);
    if (w_old == NULL || w_new == NULL) {
        free(w_old);
        free(w_new);
        return -1;
    }
    DWORD attrs = GetFileAttributesW(w_old);
    if (attrs == INVALID_FILE_ATTRIBUTES || (attrs & FILE_ATTRIBUTE_REPARSE_POINT)) {
        free(w_old);
        free(w_new);
        return -1;
    }
    BOOL ok = MoveFileExW(w_old, w_new, 0);
    free(w_old);
    free(w_new);
    return ok ? 0 : -1;
}

int32_t sdr_sys_safedir_read_small(void *dir, const char *name, char *buf, int32_t cap)
{
    if (dir == NULL || !sdr_is_single_component(name) || buf == NULL || cap <= 0) return -1;
    sdr_win_safedir_t *d = (sdr_win_safedir_t *)dir;
    char *child = sdr_win_join_child(d->utf8_path, name);
    if (child == NULL) return -1;
    wchar_t *wp = sdr_utf8_to_wide(child);
    free(child);
    if (wp == NULL) return -1;
    DWORD attrs = GetFileAttributesW(wp);
    if (attrs == INVALID_FILE_ATTRIBUTES || (attrs & (FILE_ATTRIBUTE_REPARSE_POINT | FILE_ATTRIBUTE_DIRECTORY))) {
        free(wp);
        return -1;
    }
    HANDLE h = CreateFileW(wp, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
    free(wp);
    if (h == INVALID_HANDLE_VALUE) return -1;
    DWORD got = 0;
    BOOL ok = ReadFile(h, buf, (DWORD)cap, &got, NULL);
    CloseHandle(h);
    return ok ? (int32_t)got : -1;
}

/* ---- Dynamic Library Loading (`sys.ffi`) ---- */

void *sdr_dlopen(const char *path)
{
    if (path == NULL || path[0] == '\0') {
        return (void *)GetModuleHandleW(NULL);
    }
    wchar_t *wp = sdr_utf8_to_wide(path);
    if (wp == NULL) return NULL;
    HMODULE h = LoadLibraryW(wp);
    free(wp);
    return (void *)h;
}

static INIT_ONCE g_sdr_crt_dl_once = INIT_ONCE_STATIC_INIT;
static HMODULE g_sdr_crt_dl_mod = NULL;

static BOOL CALLBACK sdr_crt_dl_init_cb(PINIT_ONCE once, PVOID param, PVOID *ctx)
{
    (void)once;
    (void)param;
    (void)ctx;
    HMODULE m = LoadLibraryW(L"ucrtbase.dll");
    if (m == NULL) m = LoadLibraryW(L"msvcrt.dll");
    g_sdr_crt_dl_mod = m;
    return TRUE;
}

void *sdr_dlsym(void *handle, const char *symbol)
{
    if (symbol == NULL || symbol[0] == '\0') return NULL;
    HMODULE self = GetModuleHandleW(NULL);
    HMODULE h = (handle != NULL) ? (HMODULE)handle : self;
    FARPROC p = GetProcAddress(h, symbol);
    if (p != NULL) return (void *)(uintptr_t)p;
    if (h == self) {
        static const wchar_t *const kMods[] = {
            L"ucrtbase.dll", L"api-ms-win-crt-string-l1-1-0.dll",
            L"msvcrt.dll", L"kernel32.dll", L"ntdll.dll"
        };
        for (size_t i = 0; i < sizeof(kMods) / sizeof(kMods[0]); i++) {
            HMODULE m = GetModuleHandleW(kMods[i]);
            if (m != NULL) {
                p = GetProcAddress(m, symbol);
                if (p != NULL) return (void *)(uintptr_t)p;
            }
        }
        /* Static CRT executables that dead-strip unused DLL imports (e.g. bcrypt.dll)
           may not have ucrtbase.dll mapped yet; lazily load it once so dlOpenSelf()
           matches POSIX RTLD_DEFAULT C-runtime symbol visibility. */
        InitOnceExecuteOnce(&g_sdr_crt_dl_once, sdr_crt_dl_init_cb, NULL, NULL);
        if (g_sdr_crt_dl_mod != NULL) {
            p = GetProcAddress(g_sdr_crt_dl_mod, symbol);
            if (p != NULL) return (void *)(uintptr_t)p;
        }
    }
    return NULL;
}

int32_t sdr_dlclose(void *handle)
{
    if (handle == NULL) return 0;
    if ((HMODULE)handle == GetModuleHandleW(NULL)) return 0;
    return FreeLibrary((HMODULE)handle) ? 0 : -1;
}

#else /* !defined(_WIN32) */

#include <dirent.h>
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <sys/types.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <mach-o/dyld.h>
#endif

static const char *sdr_posix_trim_trailing_slashes(const char *path, char *stack_buf, size_t stack_cap, char **heap_out)
{
    *heap_out = NULL;
    size_t len = strlen(path);
    size_t trimmed = len;
    while (trimmed > 1u && path[trimmed - 1u] == '/') {
        trimmed--;
    }
    if (trimmed == len) return path;
    char *dst = stack_buf;
    if (trimmed + 1u > stack_cap) {
        dst = (char *)malloc(trimmed + 1u);
        if (dst == NULL) return NULL;
        *heap_out = dst;
    }
    memcpy(dst, path, trimmed);
    dst[trimmed] = '\0';
    return dst;
}

int32_t sdr_os_stat(const char *path, int32_t mode, sdr_os_stat_t *out)
{
    if (out == NULL) return -1;
    memset(out, 0, sizeof(*out));
    out->kind = (mode == 0) ? -1 : 0;
    out->file_mode = -1;
    out->size = -1;
    out->mtime_ms = -1;
    if (path == NULL || path[0] == '\0') return -1;

    struct stat st;
    if (mode == 0) {
        char stack_buf[1024];
        char *heap_buf = NULL;
        const char *lpath = sdr_posix_trim_trailing_slashes(path, stack_buf, sizeof(stack_buf), &heap_buf);
        if (lpath == NULL) return -1;
        int rc = lstat(lpath, &st);
        int err = (rc != 0) ? errno : 0;
        free(heap_buf);
        if (rc != 0) {
            if (err == ENOENT || err == ENOTDIR) out->kind = 0;
            else out->kind = -1;
            return -1;
        }
        if (S_ISLNK(st.st_mode)) out->kind = 3;
        else if (S_ISDIR(st.st_mode)) out->kind = 2;
        else if (S_ISREG(st.st_mode)) out->kind = 1;
        else out->kind = 5;
        out->is_reg = S_ISREG(st.st_mode) ? 1 : 0;
        out->size = out->is_reg ? (int64_t)st.st_size : -1;
        int64_t lm_sec = (int64_t)st.st_mtime;
        int64_t lm_nsec = 0;
#if defined(__APPLE__)
        lm_sec = (int64_t)st.st_mtimespec.tv_sec;
        lm_nsec = (int64_t)st.st_mtimespec.tv_nsec;
#elif defined(_POSIX_C_SOURCE) && _POSIX_C_SOURCE >= 200809L
        lm_sec = (int64_t)st.st_mtim.tv_sec;
        lm_nsec = (int64_t)st.st_mtim.tv_nsec;
#endif
        out->mtime_sec = lm_sec;
        out->mtime_nsec = lm_nsec;
        out->mtime_ms = lm_sec * 1000LL + lm_nsec / 1000000LL;
        return 0;
    }

    if (mode == 4) {
        if (access(path, F_OK) == 0) {
            out->kind = 1;
            return 0;
        }
        out->kind = 0;
        return -1;
    }

    if (stat(path, &st) != 0) return -1;
    out->kind = S_ISDIR(st.st_mode) ? 2 : 1;
    out->is_reg = S_ISREG(st.st_mode) ? 1 : 0;
    out->is_exec = (mode == 3 && out->is_reg && access(path, X_OK) == 0) ? 1 : 0;
    out->file_mode = (int32_t)(st.st_mode & 07777);
    out->dev = (uint64_t)st.st_dev;
    out->ino = (uint64_t)st.st_ino;
    out->size = out->is_reg ? (int64_t)st.st_size : -1;

    int64_t m_sec = (int64_t)st.st_mtime;
    int64_t m_nsec = 0;
    int64_t c_sec = (int64_t)st.st_ctime;
    int64_t c_nsec = 0;
#if defined(__APPLE__)
    m_sec = (int64_t)st.st_mtimespec.tv_sec;
    m_nsec = (int64_t)st.st_mtimespec.tv_nsec;
    c_sec = (int64_t)st.st_ctimespec.tv_sec;
    c_nsec = (int64_t)st.st_ctimespec.tv_nsec;
#elif defined(_POSIX_C_SOURCE) && _POSIX_C_SOURCE >= 200809L
    m_sec = (int64_t)st.st_mtim.tv_sec;
    m_nsec = (int64_t)st.st_mtim.tv_nsec;
    c_sec = (int64_t)st.st_ctim.tv_sec;
    c_nsec = (int64_t)st.st_ctim.tv_nsec;
#endif
    out->mtime_sec = m_sec;
    out->mtime_nsec = m_nsec;
    out->ctime_sec = c_sec;
    out->ctime_nsec = c_nsec;
    out->mtime_ms = m_sec * 1000LL + m_nsec / 1000000LL;
    return 0;
}

static int32_t sdr_posix_is_dir_local(const char *path)
{
    sdr_os_stat_t st;
    return (sdr_os_stat(path, 1, &st) == 0 && st.kind == 2) ? 1 : 0;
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

char *sdr_sys_realpath(const char *path)
{
    if (path == NULL || path[0] == '\0') return NULL;
    return realpath(path, NULL);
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

int32_t sdr_sys_rmdir(const char *path)
{
    if (path == NULL || path[0] == '\0') return -1;
    return (rmdir(path) == 0) ? 0 : -1;
}

int32_t sdr_sys_mkdir(const char *path)
{
    if (path == NULL || path[0] == '\0') return -1;
    if (mkdir(path, 0755) == 0) return 0;
    if (errno == EEXIST) {
        return sdr_posix_is_dir_local(path) ? 0 : -1;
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

int32_t sdr_sys_mmap_close(void *ptr, int64_t len)
{
    if (ptr == NULL || len <= 0) return 0;
    return (int32_t)munmap(ptr, (size_t)len);
}

typedef struct sdr_mmap_entry {
    void *ptr;
    size_t len;
    struct sdr_mmap_entry *next;
} sdr_mmap_entry_t;

static pthread_mutex_t sdr_mmap_owned_mu = PTHREAD_MUTEX_INITIALIZER;
static sdr_mmap_entry_t *sdr_mmap_owned_head = NULL;

void *sdr_sys_mmap_open_owned(const char *path, int64_t *out_len)
{
    int64_t len = -1;
    void *mapped = sdr_sys_mmap_open_len(path, &len);
    if (out_len != NULL) *out_len = len;
    if (mapped == NULL || len <= 0) return mapped;
    sdr_mmap_entry_t *node = (sdr_mmap_entry_t *)malloc(sizeof(sdr_mmap_entry_t));
    if (node == NULL) {
        (void)munmap(mapped, (size_t)len);
        if (out_len != NULL) *out_len = -1;
        return NULL;
    }
    node->ptr = mapped;
    node->len = (size_t)len;
    pthread_mutex_lock(&sdr_mmap_owned_mu);
    node->next = sdr_mmap_owned_head;
    sdr_mmap_owned_head = node;
    pthread_mutex_unlock(&sdr_mmap_owned_mu);
    return mapped;
}

void sdr_sys_mmap_unmap_owned(void *ptr)
{
    if (ptr == NULL) return;
    size_t len = 0;
    sdr_mmap_entry_t *found = NULL;
    pthread_mutex_lock(&sdr_mmap_owned_mu);
    sdr_mmap_entry_t **cur = &sdr_mmap_owned_head;
    while (*cur != NULL) {
        if ((*cur)->ptr == ptr) {
            found = *cur;
            *cur = found->next;
            len = found->len;
            break;
        }
        cur = &(*cur)->next;
    }
    pthread_mutex_unlock(&sdr_mmap_owned_mu);
    if (found != NULL) {
        free(found);
        if (len > 0) (void)munmap(ptr, len);
    }
}

void *sdr_sys_mmap_unmap_fn(void)
{
    return (void *)(uintptr_t)&sdr_sys_mmap_unmap_owned;
}

typedef struct sdr_rfd {
    int fd;
} sdr_rfd_t;

void *sdr_sys_rfd_open(const char *path, int64_t *out_size)
{
    if (out_size != NULL) *out_size = -1;
    if (path == NULL) return NULL;
    int fd = open(path, O_RDONLY | O_NONBLOCK);
    if (fd < 0) return NULL;
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size < 0) {
        close(fd);
        return NULL;
    }
    sdr_rfd_t *r = (sdr_rfd_t *)malloc(sizeof(sdr_rfd_t));
    if (r == NULL) {
        close(fd);
        return NULL;
    }
    r->fd = fd;
    if (out_size != NULL) *out_size = (int64_t)st.st_size;
    return (void *)r;
}

int64_t sdr_sys_rfd_read_at(void *rfd, int64_t off, void *dst, int64_t count)
{
    if (rfd == NULL || dst == NULL || off < 0 || count < 0) return -1;
    if (count == 0) return 0;
    sdr_rfd_t *r = (sdr_rfd_t *)rfd;
    uint8_t *out = (uint8_t *)dst;
    int64_t total = 0;
    while (total < count) {
        ssize_t got = pread(r->fd, out + total, (size_t)(count - total), (off_t)(off + total));
        if (got < 0) {
            if (errno == EINTR) continue;
            return (total > 0) ? total : -1;
        }
        if (got == 0) break;
        total += (int64_t)got;
    }
    return total;
}

void sdr_sys_rfd_close(void *rfd)
{
    if (rfd == NULL) return;
    sdr_rfd_t *r = (sdr_rfd_t *)rfd;
    if (r->fd >= 0) close(r->fd);
    free(r);
}

void *sdr_sys_rfd_close_fn(void)
{
    return (void *)(uintptr_t)&sdr_sys_rfd_close;
}

int32_t sdr_os_replace_file(const char *src, const char *dst)
{
    if (src == NULL || dst == NULL) return -1;
    return (rename(src, dst) == 0) ? 0 : -1;
}

int32_t sdr_sys_rename(const char *src, const char *dst)
{
    if (src == NULL || dst == NULL) return -1;
    return (rename(src, dst) == 0) ? 0 : -1;
}

int32_t sdr_sys_rename_noreplace(const char *src, const char *dst)
{
    /* Atomic publish-if-absent: `link(2)` fails with EEXIST instead of replacing `dst`. */
    if (src == NULL || dst == NULL) return -1;
    if (link(src, dst) == 0) {
        (void)unlink(src);
        return 0;
    }
    if (errno == EEXIST) return -1;
    /* Filesystems without hard links: best-effort exists-check + rename. */
    struct stat st;
    if (lstat(dst, &st) == 0) return -1;
    return (rename(src, dst) == 0) ? 0 : -1;
}

int32_t sdr_os_replace_hardlink(const char *src, const char *dst)
{
    if (src == NULL || dst == NULL) return -1;
    (void)unlink(dst);
    return (link(src, dst) == 0) ? 0 : -1;
}

int32_t sdr_os_copy_file_data(const char *src, const char *dst, int32_t make_exec)
{
    if (src == NULL || dst == NULL) return -1;
    int sfd = open(src, O_RDONLY);
    if (sfd < 0) return -1;
    struct stat st;
    if (fstat(sfd, &st) != 0 || !S_ISREG(st.st_mode)) {
        close(sfd);
        return -1;
    }
    mode_t mode = (mode_t)(st.st_mode & 0777);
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

/* Create a brand-new file exclusively (`O_CREAT|O_EXCL|O_NOFOLLOW|O_CLOEXEC`), write `len`
 * bytes, optionally fsync, and close. `flags`: bit 0 = fsync, bit 1 = owner-only (Win32),
 * bit 2 = template mode (let kernel umask/default ACL apply without fchmod).
 * Returns: 0 = ok, 1 = EEXIST, -1 = error (already unlinked on failure). */
int32_t sdr_os_create_write_file(
    const char *path, const void *buf, int64_t len, int32_t mode, int32_t flags)
{
    if (path == NULL || path[0] == '\0' || len < 0 || (len > 0 && buf == NULL)) return -1;
    int use_umask = (flags & 4) != 0;
    int has_explicit = (!use_umask && mode >= 0);
    mode_t open_mode = use_umask
        ? (mode_t)((mode >= 0) ? (mode & 0777) : 0666)
        : (has_explicit ? (mode_t)0600 : (mode_t)0666);
    int fd = open(path, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, open_mode);
    if (fd < 0) return (errno == EEXIST) ? 1 : -1;
    if (has_explicit && fchmod(fd, (mode_t)(mode & 07777)) != 0) goto fail;
    if (len > 0 && sdr_sys_fd_write(fd, buf, len) != len) goto fail;
    if ((flags & 1) != 0 && fsync(fd) != 0 &&
        errno != EINVAL && errno != ENOTSUP && errno != EROFS) goto fail;
    int close_rc = close(fd);
    fd = -1;
    if (close_rc != 0) goto fail;
    return 0;
fail:
    if (fd >= 0) close(fd);
    unlink(path);
    return -1;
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

int32_t sdr_sys_touch_file(const char *path)
{
    if (path == NULL || path[0] == '\0') return -1;
    return utimensat(AT_FDCWD, path, NULL, AT_SYMLINK_NOFOLLOW) == 0 ? 0 : -1;
}

int64_t sdr_sys_disk_free_bytes(const char *path)
{
    if (path == NULL || path[0] == '\0') return -1;
    struct statvfs st;
    if (statvfs(path, &st) != 0) return -1;
    uint64_t fr = (st.f_frsize > 0) ? (uint64_t)st.f_frsize : (uint64_t)st.f_bsize;
    if (fr == 0) return -1;
    uint64_t avail = (uint64_t)st.f_bavail;
    if (avail > (uint64_t)INT64_MAX / fr) return INT64_MAX;
    return (int64_t)(avail * fr);
}

/* OS-native reader-writer file lock (POSIX flock with O_NOFOLLOW|O_CLOEXEC).
 * Never unlinked on close; kernel releases lock automatically on process exit/crash.
 * mode: 0=SH blocking, 1=SH non-blocking, 2=EX blocking, 3=EX non-blocking.
 * Returns: >0 handle (fd+1) on success, 0 on EWOULDBLOCK, -1 on error. */
int64_t sdr_sys_flock_open(const char *path, int32_t mode)
{
    if (path == NULL || path[0] == '\0') return -1;
    int fd = open(path, O_CREAT | O_RDWR | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK, 0600);
    if (fd < 0) return -1;
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
        close(fd);
        return -1;
    }
    int op = ((mode == 2 || mode == 3) ? LOCK_EX : LOCK_SH)
           | ((mode == 1 || mode == 3) ? LOCK_NB : 0);
    int rc;
    do {
        rc = flock(fd, op);
    } while (rc != 0 && errno == EINTR);
    if (rc != 0) {
        int err = errno;
        close(fd);
        return (err == EWOULDBLOCK || err == EAGAIN) ? 0 : -1;
    }
    return (int64_t)fd + 1;
}

int32_t sdr_sys_flock_downgrade(int64_t handle)
{
    if (handle <= 0) return -1;
    int fd = (int)(handle - 1);
    int rc;
    do {
        rc = flock(fd, LOCK_SH);
    } while (rc != 0 && errno == EINTR);
    return (rc == 0) ? 0 : -1;
}

int32_t sdr_sys_flock_close(int64_t handle)
{
    if (handle <= 0) return -1;
    int fd = (int)(handle - 1);
    (void)flock(fd, LOCK_UN);
    return (close(fd) == 0) ? 0 : -1;
}

int64_t sdr_os_fd_soft_limit(void)
{
    struct rlimit rl;
    if (getrlimit(RLIMIT_NOFILE, &rl) != 0) return 1024;
    if (rl.rlim_cur == RLIM_INFINITY || rl.rlim_cur > (rlim_t)1048576) return 1048576;
    if (rl.rlim_cur < (rlim_t)1) return 1;
    return (int64_t)rl.rlim_cur;
}

static int64_t sdr_posix_stat_mtime_ms(const struct stat *st)
{
    int64_t sec = (int64_t)st->st_mtime;
    int64_t nsec = 0;
#if defined(__APPLE__)
    sec = (int64_t)st->st_mtimespec.tv_sec;
    nsec = (int64_t)st->st_mtimespec.tv_nsec;
#elif defined(_POSIX_C_SOURCE) && _POSIX_C_SOURCE >= 200809L
    sec = (int64_t)st->st_mtim.tv_sec;
    nsec = (int64_t)st->st_mtim.tv_nsec;
#endif
    return sec * 1000LL + nsec / 1000000LL;
}

void *sdr_sys_safedir_open_root(const char *path)
{
    if (path == NULL || path[0] == '\0') return NULL;
    char stack_buf[1024];
    char *heap_buf = NULL;
    const char *clean = sdr_posix_trim_trailing_slashes(path, stack_buf, sizeof(stack_buf), &heap_buf);
    if (clean == NULL) return NULL;
    int fd = open(clean, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    free(heap_buf);
    if (fd < 0) return NULL;
    return (void *)(intptr_t)(fd + 1);
}

void *sdr_sys_safedir_open_child(void *parent, const char *name)
{
    if (parent == NULL || !sdr_is_single_component(name)) return NULL;
    int pfd = (int)((intptr_t)parent - 1);
    int cfd = openat(pfd, name, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    if (cfd < 0) return NULL;
    return (void *)(intptr_t)(cfd + 1);
}

void sdr_sys_safedir_close(void *dir)
{
    if (dir == NULL) return;
    int fd = (int)((intptr_t)dir - 1);
    close(fd);
}

void *sdr_sys_safedir_iter_open(void *dir)
{
    if (dir == NULL) return NULL;
    int fd = (int)((intptr_t)dir - 1);
    int dfd = dup(fd);
    if (dfd < 0) return NULL;
    /* Rewind dup'd directory offset in case dir was iterated earlier. */
    (void)lseek(dfd, 0, SEEK_SET);
    DIR *dp = fdopendir(dfd);
    if (dp == NULL) {
        close(dfd);
        return NULL;
    }
    return (void *)dp;
}

int32_t sdr_sys_safedir_stat(void *dir, const char *name, int64_t *out_pair)
{
    if (out_pair != NULL) { out_pair[0] = -1; out_pair[1] = -1; }
    if (dir == NULL || !sdr_is_single_component(name)) return -1;
    int fd = (int)((intptr_t)dir - 1);
    struct stat st;
    if (fstatat(fd, name, &st, AT_SYMLINK_NOFOLLOW) != 0) {
        return (errno == ENOENT || errno == ENOTDIR) ? 0 : -1;
    }
    int32_t kind;
    if (S_ISLNK(st.st_mode)) kind = 3;
    else if (S_ISDIR(st.st_mode)) kind = 2;
    else if (S_ISREG(st.st_mode)) kind = 1;
    else kind = 5;
    if (out_pair != NULL) {
        out_pair[0] = S_ISREG(st.st_mode) ? (int64_t)st.st_size : -1;
        out_pair[1] = sdr_posix_stat_mtime_ms(&st);
    }
    return kind;
}

int32_t sdr_sys_safedir_unlink_reg(void *dir, const char *name)
{
    if (dir == NULL || !sdr_is_single_component(name)) return -1;
    int fd = (int)((intptr_t)dir - 1);
    struct stat st;
    if (fstatat(fd, name, &st, AT_SYMLINK_NOFOLLOW) != 0 || !S_ISREG(st.st_mode)) {
        return -1;
    }
    return (unlinkat(fd, name, 0) == 0) ? 0 : -1;
}

int32_t sdr_sys_safedir_rmdir(void *dir, const char *name)
{
    if (dir == NULL || !sdr_is_single_component(name)) return -1;
    int fd = (int)((intptr_t)dir - 1);
    struct stat st;
    if (fstatat(fd, name, &st, AT_SYMLINK_NOFOLLOW) != 0 || !S_ISDIR(st.st_mode)) {
        return -1;
    }
    return (unlinkat(fd, name, AT_REMOVEDIR) == 0) ? 0 : -1;
}

int32_t sdr_sys_safedir_rename_child(void *dir, const char *old_name, const char *new_name)
{
    if (dir == NULL || !sdr_is_single_component(old_name) || !sdr_is_single_component(new_name)) return -1;
    int fd = (int)((intptr_t)dir - 1);
    struct stat st;
    if (fstatat(fd, old_name, &st, AT_SYMLINK_NOFOLLOW) != 0 || S_ISLNK(st.st_mode)) {
        return -1;
    }
    return (renameat(fd, old_name, fd, new_name) == 0) ? 0 : -1;
}

int32_t sdr_sys_safedir_read_small(void *dir, const char *name, char *buf, int32_t cap)
{
    if (dir == NULL || !sdr_is_single_component(name) || buf == NULL || cap <= 0) return -1;
    int pfd = (int)((intptr_t)dir - 1);
    struct stat st;
    if (fstatat(pfd, name, &st, AT_SYMLINK_NOFOLLOW) != 0 || !S_ISREG(st.st_mode)) {
        return -1;
    }
    int fd = openat(pfd, name, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK);
    if (fd < 0) return -1;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
        close(fd);
        return -1;
    }
    int32_t total = 0;
    while (total < cap) {
        ssize_t n = read(fd, buf + total, (size_t)(cap - total));
        if (n < 0) {
            if (errno == EINTR) continue;
            close(fd);
            return -1;
        }
        if (n == 0) break;
        total += (int32_t)n;
    }
    close(fd);
    return total;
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

#endif /* !defined(_WIN32) */

/* Single-syscall lstat returning kind (0=missing, 1=file, 2=dir, 3=symlink, 4=dir-symlink, -1=err)
 * and populating out_pair[0] = size, out_pair[1] = mtime_ms without following symlinks. */
int32_t sdr_sys_lstat_meta(const char *path, int64_t *out_pair)
{
    sdr_os_stat_t st;
    int32_t rc = sdr_os_stat(path, 0, &st);
    if (out_pair != NULL) {
        out_pair[0] = (rc == 0) ? st.size : -1;
        out_pair[1] = (rc == 0) ? st.mtime_ms : -1;
    }
    return st.kind;
}

/* ============================================================================
 * Thin OS Primitives for Streaming 64 KiB Buffered FileWriter (`sys.fs.FileWriter`)
 *
 * All open-phase sequencing, staging, split, shift, capacity, direct-write
 * outcome, unified write-outcome accounting, and close-state transitions are
 * owned by the verified Sidra kernels in `stdlib/sys/fs.sdr` (`fileWriterOpenPlan`,
 * `fileWriterWritePlan`, `fileWriterFlushAfterWrite`, `fileWriterDirectWriteResult`,
 * `fileWriterWriteOutcome`, `fileWriterCloseState`). This C layer provides only
 * OS handle open/fchmod/ftruncate/write/fsync/close, raw buffer copy/shift,
 * last-write accepted progress storage, and RC drop.
 * ============================================================================ */

#define SDR_FW_BUF_SIZE 65536u

typedef struct sdr_fw {
    size_t buf_used;
    int64_t last_write_accepted;
    int32_t closed;
#if defined(_WIN32)
    HANDLE hFile;
#else
    int fd;
#endif
    uint8_t buf[SDR_FW_BUF_SIZE];
} sdr_fw_t;

static int32_t sdr_fw_write_raw_partial(sdr_fw_t *fw, const uint8_t *data, size_t len, size_t *out_written)
{
    size_t off = 0;
    while (off < len) {
#if defined(_WIN32)
        DWORD chunk = (len - off > (size_t)0x40000000u) ? (DWORD)0x40000000u : (DWORD)(len - off);
        DWORD got = 0;
        if (!WriteFile(fw->hFile, data + off, chunk, &got, NULL) || got == 0) {
            if (out_written != NULL) *out_written = off;
            return -1;
        }
        off += (size_t)got;
#else
        size_t chunk = (len - off > (size_t)0x40000000u) ? (size_t)0x40000000u : (len - off);
        ssize_t n = write(fw->fd, data + off, chunk);
        if (n < 0) {
            if (errno == EINTR) continue;
            if (out_written != NULL) *out_written = off;
            return -1;
        }
        if (n == 0) {
            if (out_written != NULL) *out_written = off;
            return -1;
        }
        off += (size_t)n;
#endif
    }
    if (out_written != NULL) *out_written = off;
    return 0;
}

#if !defined(_WIN32)
static int sdr_fw_unlinkat_retry(int dirfd, const char *name)
{
    for (;;) {
        if (unlinkat(dirfd, name, 0) == 0) return 0;
        if (errno == EINTR) continue;
        return -1;
    }
}
#endif

void *sdr_sys_fw_open(
    const char *path,
    int32_t mode,
    int32_t excl,
    int32_t open_trunc,
    int32_t need_fchmod,
    int32_t post_fchmod_trunc,
    int32_t stage_via_private_tmp
)
{
    if (path == NULL || path[0] == '\0') return NULL;
    if (need_fchmod != 0 && open_trunc != 0) return NULL;
    if (open_trunc != 0 && post_fchmod_trunc != 0) return NULL;
    if (excl != 0 && (open_trunc != 0 || post_fchmod_trunc != 0)) return NULL;
    if (excl != 0 && need_fchmod != 0 && stage_via_private_tmp == 0) return NULL;
    if (stage_via_private_tmp != 0 && (excl == 0 || need_fchmod == 0 || open_trunc != 0 || post_fchmod_trunc != 0)) {
        return NULL;
    }

    sdr_fw_t *fw = (sdr_fw_t *)malloc(sizeof(sdr_fw_t));
    if (fw == NULL) return NULL;
    fw->buf_used = 0u;
    fw->last_write_accepted = 0;
    fw->closed = 0;

#if defined(_WIN32)
    (void)mode;
    (void)open_trunc;
    (void)need_fchmod;
    (void)post_fchmod_trunc;
    (void)stage_via_private_tmp;
    wchar_t *wp = sdr_utf8_to_wide(path);
    if (wp == NULL) {
        free(fw);
        return NULL;
    }
    DWORD disp = (excl != 0) ? CREATE_NEW : CREATE_ALWAYS;
    HANDLE h = CreateFileW(
        wp,
        GENERIC_WRITE,
        FILE_SHARE_READ | FILE_SHARE_DELETE,
        NULL,
        disp,
        FILE_ATTRIBUTE_NORMAL,
        NULL);
    free(wp);
    if (h == INVALID_HANDLE_VALUE) {
        free(fw);
        return NULL;
    }
    fw->hFile = h;
    return (void *)fw;
#else
    if (stage_via_private_tmp != 0) {
        /* Exclusive creation with explicit POSIX mode pinned to parent `dirfd`:
         * 1. Open and pin the parent directory (`O_RDONLY|O_DIRECTORY|O_CLOEXEC`) so concurrent
         *    renames of the parent directory cannot detach `linkat`/`unlinkat` from the same dir inode.
         * 2. Create a private temp file via `openat(dirfd, tmp_name, O_CREAT|O_EXCL|O_NOFOLLOW|O_CLOEXEC, 0600)`.
         * 3. Perform all fallible initialization (`fchmod`) on the private `fd`.
         * 4. Atomically publish at `base_name` via `linkat(dirfd, tmp_name, dirfd, base_name, 0)`,
         *    always clean up `tmp_name` via `unlinkat(dirfd, tmp_name, 0)` (retrying `EINTR`),
         *    and fail closed if cleanup fails so no second hard link is silently left behind.
         * Target `base_name` is never unlinked on any error path. */
        size_t path_len = strlen(path);
        if (path_len == 0u || path[path_len - 1u] == '/') {
            free(fw);
            return NULL;
        }
        const char *slash = strrchr(path, '/');
        const char *base_name = (slash != NULL) ? (slash + 1) : path;
        if (base_name[0] == '\0'
            || (base_name[0] == '.' && base_name[1] == '\0')
            || (base_name[0] == '.' && base_name[1] == '.' && base_name[2] == '\0')) {
            free(fw);
            return NULL;
        }
        int dirfd = -1;
        if (slash == NULL) {
            dirfd = open(".", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
        } else if (slash == path) {
            dirfd = open("/", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
        } else {
            size_t dir_len = (size_t)(slash - path);
            char *parent_dir = (char *)malloc(dir_len + 1u);
            if (parent_dir == NULL) {
                free(fw);
                return NULL;
            }
            memcpy(parent_dir, path, dir_len);
            parent_dir[dir_len] = '\0';
            dirfd = open(parent_dir, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
            free(parent_dir);
        }
        if (dirfd < 0) {
            free(fw);
            return NULL;
        }
        static uint64_t sdr_fw_tmp_seq = 0u;
        unsigned long pid_u = (unsigned long)getpid();
        char tmp_name[80];
        int fd = -1;
        for (int attempt = 0; attempt < 64; attempt++) {
            uint64_t seq = __atomic_add_fetch(&sdr_fw_tmp_seq, 1u, __ATOMIC_RELAXED);
            int n = snprintf(
                tmp_name,
                sizeof(tmp_name),
                ".sdr_fw_new.%lu.%llu.%d",
                pid_u,
                (unsigned long long)seq,
                attempt);
            if (n <= 0 || (size_t)n >= sizeof(tmp_name)) {
                close(dirfd);
                free(fw);
                return NULL;
            }
            fd = openat(dirfd, tmp_name, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, (mode_t)0600);
            if (fd >= 0) break;
            if (errno != EEXIST) {
                close(dirfd);
                free(fw);
                return NULL;
            }
        }
        if (fd < 0) {
            close(dirfd);
            free(fw);
            return NULL;
        }
        if (fchmod(fd, (mode_t)(mode & 07777)) != 0) {
            close(fd);
            (void)sdr_fw_unlinkat_retry(dirfd, tmp_name);
            close(dirfd);
            free(fw);
            return NULL;
        }
        int link_rc = linkat(dirfd, tmp_name, dirfd, base_name, 0);
        int unlink_rc = sdr_fw_unlinkat_retry(dirfd, tmp_name);
        close(dirfd);
        if (link_rc != 0 || unlink_rc != 0) {
            close(fd);
            free(fw);
            return NULL;
        }
        fw->fd = fd;
        return (void *)fw;
    }

    int flags = O_WRONLY | O_CREAT | O_CLOEXEC
        | ((excl != 0) ? (O_EXCL | O_NOFOLLOW) : ((open_trunc != 0) ? O_TRUNC : 0));
    mode_t open_mode = (need_fchmod != 0) ? (mode_t)0600 : (mode_t)0666;
    int fd = open(path, flags, open_mode);
    if (fd < 0) {
        free(fw);
        return NULL;
    }
    if (need_fchmod != 0 && fchmod(fd, (mode_t)(mode & 07777)) != 0) {
        close(fd);
        free(fw);
        return NULL;
    }
    if (post_fchmod_trunc != 0) {
        struct stat st;
        if (fstat(fd, &st) != 0) {
            close(fd);
            free(fw);
            return NULL;
        }
        if (S_ISREG(st.st_mode)) {
            for (;;) {
                if (ftruncate(fd, 0) == 0) break;
                if (errno == EINTR) continue;
                close(fd);
                free(fw);
                return NULL;
            }
        }
    }
    fw->fd = fd;
    return (void *)fw;
#endif
}

int32_t sdr_sys_fw_buf_copy_in(
    void *raw,
    int64_t dst_off,
    const uint8_t *src,
    int64_t src_off,
    int64_t len,
    int64_t next_used
)
{
    if (raw == NULL || dst_off < 0 || src_off < 0 || len < 0 || next_used < 0) return -1;
    sdr_fw_t *fw = (sdr_fw_t *)raw;
    if (fw->closed != 0) return -1;
    if ((uint64_t)dst_off > SDR_FW_BUF_SIZE || (uint64_t)len > SDR_FW_BUF_SIZE - (uint64_t)dst_off) return -1;
    if ((uint64_t)next_used > SDR_FW_BUF_SIZE) return -1;
    if (len > 0) {
        if (src == NULL) return -1;
        memcpy(fw->buf + (size_t)dst_off, src + (size_t)src_off, (size_t)len);
    }
    fw->buf_used = (size_t)next_used;
    return 0;
}

void sdr_sys_fw_buf_shift(void *raw, int64_t shift_off, int64_t next_used)
{
    if (raw == NULL || shift_off < 0 || next_used < 0) return;
    sdr_fw_t *fw = (sdr_fw_t *)raw;
    if ((uint64_t)shift_off > SDR_FW_BUF_SIZE || (uint64_t)next_used > SDR_FW_BUF_SIZE - (uint64_t)shift_off) return;
    if (shift_off > 0 && next_used > 0) {
        memmove(fw->buf, fw->buf + (size_t)shift_off, (size_t)next_used);
    }
    fw->buf_used = (size_t)next_used;
}

int32_t sdr_sys_fw_flush_raw(void *raw, int64_t count, int64_t *out_written)
{
    if (out_written != NULL) *out_written = 0;
    if (raw == NULL || count < 0 || (uint64_t)count > SDR_FW_BUF_SIZE) return -1;
    sdr_fw_t *fw = (sdr_fw_t *)raw;
    if (fw->closed != 0) return -1;
    if (count == 0) return 0;
    size_t written = 0;
    int32_t rc = sdr_fw_write_raw_partial(fw, fw->buf, (size_t)count, &written);
    if (out_written != NULL) *out_written = (int64_t)written;
    return rc;
}

int32_t sdr_sys_fw_write_raw(void *raw, const uint8_t *src, int64_t src_off, int64_t len, int64_t *out_written)
{
    if (out_written != NULL) *out_written = 0;
    if (raw == NULL || src_off < 0 || len < 0) return -1;
    sdr_fw_t *fw = (sdr_fw_t *)raw;
    if (fw->closed != 0) return -1;
    if (len == 0) return 0;
    if (src == NULL) return -1;
    size_t written = 0;
    int32_t rc = sdr_fw_write_raw_partial(fw, src + (size_t)src_off, (size_t)len, &written);
    if (out_written != NULL) *out_written = (int64_t)written;
    return rc;
}

int32_t sdr_sys_fw_sync_raw(void *raw)
{
    if (raw == NULL) return -1;
    sdr_fw_t *fw = (sdr_fw_t *)raw;
    if (fw->closed != 0) return -1;
#if defined(_WIN32)
    return FlushFileBuffers(fw->hFile) ? 0 : -1;
#else
    for (;;) {
        if (fsync(fw->fd) == 0) return 0;
        if (errno == EINTR) continue;
        return -1;
    }
#endif
}

int32_t sdr_sys_fw_close_os(void *raw)
{
    if (raw == NULL) return -1;
    sdr_fw_t *fw = (sdr_fw_t *)raw;
    int32_t close_rc = 0;
#if defined(_WIN32)
    if (fw->hFile != INVALID_HANDLE_VALUE) {
        if (!CloseHandle(fw->hFile)) close_rc = -1;
        fw->hFile = INVALID_HANDLE_VALUE;
    }
#else
    if (fw->fd >= 0) {
        if (close(fw->fd) != 0) close_rc = -1;
        fw->fd = -1;
    }
#endif
    return close_rc;
}

void sdr_sys_fw_set_state(void *raw, int32_t next_closed, int64_t next_used)
{
    if (raw == NULL) return;
    sdr_fw_t *fw = (sdr_fw_t *)raw;
    fw->buf_used = (next_used >= 0 && (uint64_t)next_used <= SDR_FW_BUF_SIZE) ? (size_t)next_used : 0u;
    fw->closed = (next_closed != 0) ? 1 : 0;
    if (fw->closed != 0) {
        fw->last_write_accepted = 0;
    }
}

void sdr_sys_fw_set_last_accepted(void *raw, int64_t accepted)
{
    if (raw == NULL) return;
    sdr_fw_t *fw = (sdr_fw_t *)raw;
    fw->last_write_accepted = (accepted >= 0) ? accepted : 0;
}

int64_t sdr_sys_fw_last_accepted(void *raw)
{
    if (raw == NULL) return 0;
    sdr_fw_t *fw = (sdr_fw_t *)raw;
    return fw->last_write_accepted;
}

int64_t sdr_sys_fw_buffered(void *raw)
{
    if (raw == NULL) return 0;
    sdr_fw_t *fw = (sdr_fw_t *)raw;
    return (fw->closed != 0) ? 0 : (int64_t)fw->buf_used;
}

int32_t sdr_sys_fw_is_closed(void *raw)
{
    if (raw == NULL) return 1;
    sdr_fw_t *fw = (sdr_fw_t *)raw;
    return (fw->closed != 0) ? 1 : 0;
}

void sdr_sys_fw_drop(void *raw)
{
    if (raw == NULL) return;
    sdr_fw_t *fw = (sdr_fw_t *)raw;
    if (fw->closed == 0) {
        if (fw->buf_used > 0u) {
            size_t written = 0;
            (void)sdr_fw_write_raw_partial(fw, fw->buf, fw->buf_used, &written);
        }
        (void)sdr_sys_fw_close_os(raw);
        sdr_sys_fw_set_state(raw, 1, 0);
    }
    free(fw);
}

void *sdr_sys_fw_drop_fn(void)
{
    return (void *)(uintptr_t)&sdr_sys_fw_drop;
}

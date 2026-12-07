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

int64_t sdr_sys_rand_seed(void);
int64_t sdr_sys_fd_write(int32_t fd, const void *buf, int64_t len);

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
        DWORD attrs = GetFileAttributesW(wp);
        free(wp);
        if (attrs == INVALID_FILE_ATTRIBUTES) {
            DWORD err = GetLastError();
            if (err == ERROR_FILE_NOT_FOUND || err == ERROR_PATH_NOT_FOUND) out->kind = 0;
            else out->kind = -1;
            return -1;
        }
        if (attrs & FILE_ATTRIBUTE_REPARSE_POINT) {
            out->kind = (attrs & FILE_ATTRIBUTE_DIRECTORY) ? 4 : 3;
            return 0;
        }
        if (attrs & FILE_ATTRIBUTE_DIRECTORY) {
            out->kind = 2;
            return 0;
        }
        out->kind = 1;
        out->is_reg = 1;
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

int32_t sdr_sys_write_atomic(const char *path, const void *buf, int64_t len, int32_t mode)
{
    if (path == NULL || path[0] == '\0' || len < 0 || (len > 0 && buf == NULL)) {
        return -1;
    }
    size_t plen = strlen(path);
    char *tmp_path = (char *)malloc(plen + 40u);
    if (tmp_path == NULL) return -1;

    const char *slash_f = strrchr(path, '/');
    const char *slash_b = strrchr(path, '\\');
    const char *slash = (slash_b != NULL && (slash_f == NULL || slash_b > slash_f)) ? slash_b : slash_f;

    HANDLE hFile = INVALID_HANDLE_VALUE;
    wchar_t *wtmp = NULL;
    uint64_t rng = (uint64_t)sdr_sys_rand_seed();
    for (int attempt = 0; attempt < 32; attempt++) {
        rng = rng * 6364136223846793005ULL + 1442695040888963407ULL + (uint64_t)attempt;
        unsigned long long tag = (unsigned long long)rng;
        if (slash == NULL) {
            snprintf(tmp_path, plen + 40u, ".%s.tmp.%016llx", path, tag);
        } else {
            size_t dlen = (size_t)(slash - path) + 1u;
            memcpy(tmp_path, path, dlen);
            snprintf(tmp_path + dlen, plen + 40u - dlen, ".%s.tmp.%016llx", slash + 1, tag);
        }
        wtmp = sdr_utf8_to_wide(tmp_path);
        if (wtmp == NULL) {
            free(tmp_path);
            return -1;
        }
        hFile = CreateFileW(
            wtmp, GENERIC_WRITE, 0, NULL, CREATE_NEW, FILE_ATTRIBUTE_NORMAL, NULL);
        if (hFile != INVALID_HANDLE_VALUE) break;
        DWORD err = GetLastError();
        free(wtmp);
        wtmp = NULL;
        if (err != ERROR_FILE_EXISTS) {
            free(tmp_path);
            return -1;
        }
    }
    free(tmp_path);
    if (hFile == INVALID_HANDLE_VALUE || wtmp == NULL) {
        free(wtmp);
        return -1;
    }

    const unsigned char *p = (const unsigned char *)buf;
    int64_t rem = len;
    while (rem > 0) {
        DWORD chunk = (rem > (int64_t)0x40000000LL) ? (DWORD)0x40000000UL : (DWORD)rem;
        DWORD written = 0;
        if (!WriteFile(hFile, p, chunk, &written, NULL) || written == 0) {
            CloseHandle(hFile);
            DeleteFileW(wtmp);
            free(wtmp);
            return -1;
        }
        p += written;
        rem -= (int64_t)written;
    }

    if (!FlushFileBuffers(hFile)) {
        CloseHandle(hFile);
        DeleteFileW(wtmp);
        free(wtmp);
        return -1;
    }
    if (!CloseHandle(hFile)) {
        DeleteFileW(wtmp);
        free(wtmp);
        return -1;
    }

    if (mode >= 0 && (mode & 0222) == 0) {
        (void)_wchmod(wtmp, _S_IREAD);
    }

    wchar_t *wdst = sdr_utf8_to_wide(path);
    if (wdst == NULL) {
        DeleteFileW(wtmp);
        free(wtmp);
        return -1;
    }
    BOOL moved = MoveFileExW(wtmp, wdst, MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH);
    free(wdst);
    if (!moved) {
        DeleteFileW(wtmp);
        free(wtmp);
        return -1;
    }
    free(wtmp);
    return 0;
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

int32_t sdr_sys_copy_file(const char *src, const char *dst, int32_t make_exec)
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
    (void)DeleteFileW(wdst);
    BOOL ok = CreateHardLinkW(wdst, wsrc, NULL);
    if (!ok) {
        ok = CopyFileW(wsrc, wdst, FALSE);
    }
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

int32_t sdr_sys_write_excl(const char *path, const void *buf, int64_t len, int32_t mode)
{
    (void)mode;
    if (path == NULL || path[0] == '\0' || len < 0 || (len > 0 && buf == NULL)) return -1;
    wchar_t *wp = sdr_utf8_to_wide(path);
    if (wp == NULL) return -1;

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

    HANDLE h = CreateFileW(wp, GENERIC_WRITE, 0, &sa, CREATE_NEW, FILE_ATTRIBUTE_NORMAL, NULL);
    DWORD createErr = (h == INVALID_HANDLE_VALUE) ? GetLastError() : ERROR_SUCCESS;
    LocalFree(ownerDacl);
    free(tu);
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
    if (!CloseHandle(h)) ok = 0;
    if (!ok) {
        DeleteFileW(wp);
        free(wp);
        return -1;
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

/* For a brand-new file staged with an owner-only protected DACL, obtain the exact kernel-computed
 * default DACL (inheritable parent ACEs or fallback to the creator token's default DACL) by
 * creating an empty sibling template with NULL SECURITY_ATTRIBUTES, copying its DACL onto `path`,
 * and deleting the empty template. */
int32_t sdr_sys_apply_umask_mode(const char *path, int32_t base_mode)
{
    (void)base_mode;
    if (path == NULL || path[0] == '\0') return -1;
    static volatile LONG sdr_win_tmpl_seq = 0;
    const char *s1 = strrchr(path, '\\');
    const char *s2 = strrchr(path, '/');
    const char *sep = (s1 != NULL && (s2 == NULL || s1 > s2)) ? s1 : s2;
    size_t pfx_len = (sep != NULL) ? (size_t)(sep - path + 1) : 0;
    unsigned long pid = (unsigned long)GetCurrentProcessId();
    char *tmpl = (char *)malloc(pfx_len + 64);
    if (tmpl == NULL) return -1;
    if (pfx_len > 0) memcpy(tmpl, path, pfx_len);

    wchar_t *wtmpl = NULL;
    int created = 0;
    for (int attempt = 0; attempt < 10000; attempt++) {
        LONG seq = InterlockedIncrement(&sdr_win_tmpl_seq);
        snprintf(tmpl + pfx_len, 64, ".gsp_%lu_%ld", pid, (long)seq);
        wtmpl = sdr_utf8_to_wide(tmpl);
        if (wtmpl == NULL) {
            free(tmpl);
            return -1;
        }
        HANDLE h = CreateFileW(wtmpl, GENERIC_WRITE, 0, NULL, CREATE_NEW, FILE_ATTRIBUTE_NORMAL, NULL);
        if (h != INVALID_HANDLE_VALUE) {
            CloseHandle(h);
            created = 1;
            break;
        }
        DWORD err = GetLastError();
        free(wtmpl);
        wtmpl = NULL;
        if (err != ERROR_FILE_EXISTS && err != ERROR_ALREADY_EXISTS) {
            free(tmpl);
            return -1;
        }
    }
    if (!created) {
        free(tmpl);
        return -1;
    }
    int32_t rc = sdr_sys_copy_file_acl(tmpl, path);
    DeleteFileW(wtmpl);
    free(wtmpl);
    free(tmpl);
    return rc;
}

int32_t sdr_sys_touch_file(const char *path)
{
    if (path == NULL || path[0] == '\0') return -1;
    wchar_t *wpath = sdr_utf8_to_wide(path);
    if (wpath == NULL) return -1;
    HANDLE h = CreateFileW(wpath, FILE_WRITE_ATTRIBUTES, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
    free(wpath);
    if (h == INVALID_HANDLE_VALUE) return -1;
    FILETIME ft;
    GetSystemTimeAsFileTime(&ft);
    int32_t ok = SetFileTime(h, NULL, NULL, &ft) ? 0 : -1;
    CloseHandle(h);
    return ok;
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
            L"msvcrt.dll", L"kernel32.dll"
        };
        for (size_t i = 0; i < sizeof(kMods) / sizeof(kMods[0]); i++) {
            HMODULE m = GetModuleHandleW(kMods[i]);
            if (m != NULL) {
                p = GetProcAddress(m, symbol);
                if (p != NULL) return (void *)(uintptr_t)p;
            }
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
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <mach-o/dyld.h>
#endif

int32_t sdr_os_stat(const char *path, int32_t mode, sdr_os_stat_t *out)
{
    if (out == NULL) return -1;
    memset(out, 0, sizeof(*out));
    out->kind = (mode == 0) ? -1 : 0;
    out->size = -1;
    out->mtime_ms = -1;
    if (path == NULL || path[0] == '\0') return -1;

    struct stat st;
    if (mode == 0) {
        if (lstat(path, &st) != 0) {
            if (errno == ENOENT || errno == ENOTDIR) out->kind = 0;
            else out->kind = -1;
            return -1;
        }
        if (S_ISLNK(st.st_mode)) out->kind = 3;
        else if (S_ISDIR(st.st_mode)) out->kind = 2;
        else out->kind = 1;
        out->is_reg = S_ISREG(st.st_mode) ? 1 : 0;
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

int32_t sdr_sys_touch_file(const char *path)
{
    if (path == NULL || path[0] == '\0') return -1;
    return utimensat(AT_FDCWD, path, NULL, 0) == 0 ? 0 : -1;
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

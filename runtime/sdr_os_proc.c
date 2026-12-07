/* Sidra Thin On-Demand Subprocess, Pipe & Watch Signal Syscalls (`runtime/sdr_os_proc.c`)
 *
 * Independent static-archive member pulled in only when a program uses `sys.proc`,
 * `sdr_sys_shell`, pipes, or watch-mode signal handling.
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

int64_t sdr_sys_time_mono_ns(void);
int64_t sdr_sys_fd_write(int32_t fd, const void *buf, int64_t len);

#if defined(_WIN32)

#include "include/sdr_win32_internal.h"
#include <fcntl.h>
#include <io.h>
#include <stdio.h>

int32_t sdr_pipe_close(int32_t fd);

/* ---- Subprocess & Pipe Primitives (`sys.proc`) with generational refcounted tables ---- */

typedef struct {
    sdr_hslot_hdr_t hdr;
    HANDLE hProc;
    HANDLE hJob;
    int32_t term_sig;
    DWORD term_exit_code;
} sdr_win_proc_slot_t;

typedef struct {
    sdr_hslot_hdr_t hdr;
    HANDLE hPipe;
} sdr_win_pipe_slot_t;

static sdr_htab_t _proc_tab = { SRWLOCK_INIT, NULL, 0u, sizeof(sdr_win_proc_slot_t), 1u };
static sdr_htab_t _pipe_tab = { SRWLOCK_INIT, NULL, 0u, sizeof(sdr_win_pipe_slot_t), 3u };

/* Serialize CreatePipe + CreateProcessW so inheritable child handles never overlap across spawns */
static SRWLOCK _spawn_inherit_mu = SRWLOCK_INIT;

static int32_t sdr_proc_alloc_slot(HANDLE hProc, HANDLE hJob)
{
    void *raw = NULL;
    AcquireSRWLockExclusive(&_proc_tab.mu);
    int32_t tok = sdr_htab_alloc_locked(&_proc_tab, &raw);
    if (tok >= 0) {
        sdr_win_proc_slot_t *slot = (sdr_win_proc_slot_t *)raw;
        slot->hProc = hProc;
        slot->hJob = hJob;
        slot->term_sig = 0;
        slot->term_exit_code = 0;
    }
    ReleaseSRWLockExclusive(&_proc_tab.mu);
    return tok;
}

static void sdr_proc_discard_slot(int32_t tok)
{
    if (tok <= 0) return;
    AcquireSRWLockExclusive(&_proc_tab.mu);
    sdr_win_proc_slot_t *slot = (sdr_win_proc_slot_t *)sdr_htab_lookup_locked(&_proc_tab, tok, 0);
    if (slot != NULL) {
        slot->hProc = NULL;
        slot->hJob = NULL;
        slot->term_sig = 0;
        slot->term_exit_code = 0;
        sdr_htab_retire_locked(&slot->hdr);
    }
    ReleaseSRWLockExclusive(&_proc_tab.mu);
}

static int sdr_proc_acquire(int32_t tok, HANDLE *out_proc, HANDLE *out_job)
{
    if (tok <= 0) return 0;
    AcquireSRWLockExclusive(&_proc_tab.mu);
    int ok = 0;
    sdr_win_proc_slot_t *slot = (sdr_win_proc_slot_t *)sdr_htab_lookup_locked(&_proc_tab, tok, 1);
    if (slot != NULL) {
        slot->hdr.refs++;
        if (out_proc != NULL) *out_proc = slot->hProc;
        if (out_job != NULL) *out_job = slot->hJob;
        ok = 1;
    }
    ReleaseSRWLockExclusive(&_proc_tab.mu);
    return ok;
}

static void sdr_proc_release(int32_t tok, int mark_reaped, int32_t *out_term_sig, DWORD *out_term_exit_code)
{
    uint32_t idx = sdr_handle_idx(tok);
    HANDLE hProcClose = NULL;
    HANDLE hJobClose = NULL;
    AcquireSRWLockExclusive(&_proc_tab.mu);
    if (idx >= _proc_tab.min_idx && idx < _proc_tab.cap) {
        sdr_win_proc_slot_t *slot = (sdr_win_proc_slot_t *)sdr_htab_at(&_proc_tab, idx);
        if (slot->hdr.in_use) {
            if (out_term_sig != NULL) *out_term_sig = slot->term_sig;
            if (out_term_exit_code != NULL) *out_term_exit_code = slot->term_exit_code;
            if (mark_reaped && !slot->hdr.closing) {
                slot->hdr.closing = 1;
                if (slot->hdr.refs > 0u) slot->hdr.refs--; /* drop owner ref */
            }
            if (slot->hdr.refs > 0u) slot->hdr.refs--; /* drop caller ref */
            if (slot->hdr.refs == 0u && slot->hdr.closing) {
                hProcClose = slot->hProc;
                hJobClose = slot->hJob;
                slot->hProc = NULL;
                slot->hJob = NULL;
                slot->term_sig = 0;
                slot->term_exit_code = 0;
                sdr_htab_retire_locked(&slot->hdr);
            }
        }
    }
    ReleaseSRWLockExclusive(&_proc_tab.mu);
    if (hProcClose != NULL) CloseHandle(hProcClose);
    if (hJobClose != NULL) CloseHandle(hJobClose);
}

/* Pipe slot indices start at 3 so 0/1/2 map directly to stdin/stdout/stderr (used by `sidra lsp`) */
static int32_t sdr_pipe_alloc_slot(HANDLE h)
{
    void *raw = NULL;
    AcquireSRWLockExclusive(&_pipe_tab.mu);
    int32_t tok = sdr_htab_alloc_locked(&_pipe_tab, &raw);
    if (tok >= 0) {
        ((sdr_win_pipe_slot_t *)raw)->hPipe = h;
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);
    return tok;
}

static HANDLE sdr_pipe_acquire(int32_t tok, int *is_stdio)
{
    if (is_stdio != NULL) *is_stdio = 0;
    if (tok == 0) {
        static int stdin_bin = 0;
        if (!__atomic_load_n(&stdin_bin, __ATOMIC_ACQUIRE)) {
            int fno = _fileno(stdin);
            if (fno >= 0) (void)_setmode(fno, _O_BINARY);
            __atomic_store_n(&stdin_bin, 1, __ATOMIC_RELEASE);
        }
        if (is_stdio != NULL) *is_stdio = 1;
        return GetStdHandle(STD_INPUT_HANDLE);
    }
    if (tok == 1) {
        static int stdout_bin = 0;
        if (!__atomic_load_n(&stdout_bin, __ATOMIC_ACQUIRE)) {
            int fno = _fileno(stdout);
            if (fno >= 0) (void)_setmode(fno, _O_BINARY);
            __atomic_store_n(&stdout_bin, 1, __ATOMIC_RELEASE);
        }
        if (is_stdio != NULL) *is_stdio = 1;
        return GetStdHandle(STD_OUTPUT_HANDLE);
    }
    if (tok == 2) {
        if (is_stdio != NULL) *is_stdio = 1;
        return GetStdHandle(STD_ERROR_HANDLE);
    }
    if (tok < 3) return INVALID_HANDLE_VALUE;
    AcquireSRWLockExclusive(&_pipe_tab.mu);
    HANDLE h = INVALID_HANDLE_VALUE;
    sdr_win_pipe_slot_t *slot = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, tok, 1);
    if (slot != NULL) {
        slot->hdr.refs++;
        h = slot->hPipe;
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);
    return h;
}

static void sdr_pipe_release(int32_t tok, int is_stdio)
{
    if (is_stdio) return;
    HANDLE to_close = INVALID_HANDLE_VALUE;
    void *raw = NULL;
    AcquireSRWLockExclusive(&_pipe_tab.mu);
    if (sdr_htab_drop_ref_locked(&_pipe_tab, tok, &raw)) {
        sdr_win_pipe_slot_t *slot = (sdr_win_pipe_slot_t *)raw;
        to_close = slot->hPipe;
        slot->hPipe = INVALID_HANDLE_VALUE;
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);
    if (to_close != INVALID_HANDLE_VALUE && to_close != NULL) {
        CloseHandle(to_close);
    }
}

/* Windows CommandLineToArgvW quoting rules */
static int sdr_wbuf_append_arg(sdr_wbuf_t *b, const wchar_t *arg)
{
    int need_quote = (arg[0] == L'\0');
    for (const wchar_t *p = arg; *p != L'\0'; p++) {
        if (*p == L' ' || *p == L'\t' || *p == L'"' || *p == L'\n' || *p == L'\v') {
            need_quote = 1;
            break;
        }
    }
    if (!need_quote) {
        for (const wchar_t *p = arg; *p != L'\0'; p++) {
            if (sdr_wbuf_push(b, *p) != 0) return -1;
        }
        return 0;
    }
    if (sdr_wbuf_push(b, L'"') != 0) return -1;
    size_t bs = 0;
    for (const wchar_t *p = arg; *p != L'\0'; p++) {
        if (*p == L'\\') {
            bs++;
        } else if (*p == L'"') {
            for (size_t k = 0; k < bs * 2u + 1u; k++) {
                if (sdr_wbuf_push(b, L'\\') != 0) return -1;
            }
            if (sdr_wbuf_push(b, L'"') != 0) return -1;
            bs = 0;
        } else {
            for (size_t k = 0; k < bs; k++) {
                if (sdr_wbuf_push(b, L'\\') != 0) return -1;
            }
            bs = 0;
            if (sdr_wbuf_push(b, *p) != 0) return -1;
        }
    }
    for (size_t k = 0; k < bs * 2u; k++) {
        if (sdr_wbuf_push(b, L'\\') != 0) return -1;
    }
    return sdr_wbuf_push(b, L'"');
}

static int sdr_wenv_key_matches(const wchar_t *entry, const wchar_t *ov)
{
    const wchar_t *eq = wcschr(ov, L'=');
    if (eq == NULL) return 0;
    size_t klen = (size_t)(eq - ov);
    return _wcsnicmp(entry, ov, klen) == 0 && entry[klen] == L'=';
}

/* Returns 0 on success (*out_env == NULL means inherit host env), -1 on error (never silently inherit). */
static int sdr_build_win_env_block(int32_t env_mode, const void *env_blob, int32_t envc, wchar_t **out_env)
{
    *out_env = NULL;
    if (env_mode == 0 || (env_mode == 1 && envc <= 0)) return 0;

    wchar_t **ov_w = NULL;
    int32_t n_ov = (envc > 0) ? envc : 0;
    if (n_ov > 0) {
        if (env_blob == NULL) return -1;
        ov_w = (wchar_t **)calloc((size_t)n_ov, sizeof(wchar_t *));
        if (ov_w == NULL) return -1;
        const char *p = (const char *)env_blob;
        for (int32_t i = 0; i < n_ov; i++) {
            ov_w[i] = sdr_utf8_to_wide(p);
            p += strlen(p) + 1;
            if (ov_w[i] == NULL) {
                for (int32_t k = 0; k < i; k++) free(ov_w[k]);
                free(ov_w);
                return -1;
            }
        }
    }

    sdr_wbuf_t out = {NULL, 0, 0};
    if (env_mode == 1) {
        LPWCH cur_env = GetEnvironmentStringsW();
        if (cur_env == NULL) goto fail_env;
        for (const wchar_t *e = cur_env; *e != L'\0'; e += wcslen(e) + 1u) {
            int overridden = 0;
            for (int32_t i = 0; i < n_ov; i++) {
                if (sdr_wenv_key_matches(e, ov_w[i])) {
                    overridden = 1;
                    break;
                }
            }
            if (!overridden) {
                for (const wchar_t *q = e; *q != L'\0'; q++) {
                    if (sdr_wbuf_push(&out, *q) != 0) {
                        FreeEnvironmentStringsW(cur_env);
                        goto fail_env;
                    }
                }
                if (sdr_wbuf_push(&out, L'\0') != 0) {
                    FreeEnvironmentStringsW(cur_env);
                    goto fail_env;
                }
            }
        }
        FreeEnvironmentStringsW(cur_env);
    }

    for (int32_t i = 0; i < n_ov; i++) {
        int shadowed = 0;
        for (int32_t j = i + 1; j < n_ov; j++) {
            if (sdr_wenv_key_matches(ov_w[i], ov_w[j])) {
                shadowed = 1;
                break;
            }
        }
        if (!shadowed) {
            for (const wchar_t *q = ov_w[i]; *q != L'\0'; q++) {
                if (sdr_wbuf_push(&out, *q) != 0) goto fail_env;
            }
            if (sdr_wbuf_push(&out, L'\0') != 0) goto fail_env;
        }
    }
    if (sdr_wbuf_push(&out, L'\0') != 0) goto fail_env;
    if (out.len == 1 && sdr_wbuf_push(&out, L'\0') != 0) goto fail_env;

    for (int32_t i = 0; i < n_ov; i++) free(ov_w[i]);
    free(ov_w);
    *out_env = out.buf;
    return 0;

fail_env:
    free(out.buf);
    for (int32_t i = 0; i < n_ov; i++) free(ov_w[i]);
    free(ov_w);
    return -1;
}

/* Prepare a child stdio handle for PROC_THREAD_ATTRIBUTE_HANDLE_LIST.
 * If a valid host handle is not marked inheritable, create a temporary inheritable duplicate
 * (stored in *dup_out for closing after CreateProcessW) so redirected host streams are never dropped.
 */
static int sdr_prepare_inherit_handle(HANDLE *h_inout, HANDLE *dup_out, HANDLE *list, DWORD *count)
{
    *dup_out = INVALID_HANDLE_VALUE;
    HANDLE h = *h_inout;
    if (h == NULL || h == INVALID_HANDLE_VALUE) return 0;
    DWORD flags = 0;
    if (!GetHandleInformation(h, &flags)) return -1;
    if (!(flags & HANDLE_FLAG_INHERIT)) {
        HANDLE dup = INVALID_HANDLE_VALUE;
        if (!DuplicateHandle(
                GetCurrentProcess(), h, GetCurrentProcess(), &dup,
                0, TRUE, DUPLICATE_SAME_ACCESS)) {
            return -1;
        }
        *dup_out = dup;
        *h_inout = dup;
        h = dup;
    }
    for (DWORD i = 0; i < *count; i++) {
        if (list[i] == h) return 0;
    }
    if (*count < 3u) {
        list[(*count)++] = h;
    }
    return 0;
}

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
    if (program == NULL || program[0] == '\0' || argc < 1 || arg_blob == NULL || out_ints == NULL) {
        return -1;
    }

    int stdin_mode = stdio_packed & 3;
    int stdout_mode = (stdio_packed >> 2) & 3;
    int stderr_mode = (stdio_packed >> 4) & 3;

    /* Build Win32 command line from arg_blob (argv[0] = program) */
    sdr_wbuf_t cmdline = {NULL, 0, 0};
    {
        const char *p = (const char *)arg_blob;
        for (int32_t i = 0; i < argc; i++) {
            if (i > 0 && sdr_wbuf_push(&cmdline, L' ') != 0) {
                free(cmdline.buf);
                return -1;
            }
            wchar_t *warg = sdr_utf8_to_wide(p);
            p += strlen(p) + 1;
            if (warg == NULL || sdr_wbuf_append_arg(&cmdline, warg) != 0) {
                free(warg);
                free(cmdline.buf);
                return -1;
            }
            free(warg);
        }
    }

    wchar_t *wcwd = NULL;
    if (cwd != NULL && cwd[0] != '\0') {
        wcwd = sdr_utf8_to_wide(cwd);
        if (wcwd == NULL) {
            free(cmdline.buf);
            return -1;
        }
    }

    wchar_t *wenv = NULL;
    if (sdr_build_win_env_block(env_mode, env_blob, envc, &wenv) != 0) {
        free(cmdline.buf);
        free(wcwd);
        return -1;
    }

    HANDLE in_r = INVALID_HANDLE_VALUE, in_w = INVALID_HANDLE_VALUE;
    HANDLE out_r = INVALID_HANDLE_VALUE, out_w = INVALID_HANDLE_VALUE;
    HANDLE err_r = INVALID_HANDLE_VALUE, err_w = INVALID_HANDLE_VALUE;
    HANDLE nul_r = INVALID_HANDLE_VALUE, nul_w = INVALID_HANDLE_VALUE;
    HANDLE dup_std[3] = { INVALID_HANDLE_VALUE, INVALID_HANDLE_VALUE, INVALID_HANDLE_VALUE };
    LPPROC_THREAD_ATTRIBUTE_LIST attr_list = NULL;
    int attr_inited = 0;

    SECURITY_ATTRIBUTES sa;
    sa.nLength = sizeof(sa);
    sa.lpSecurityDescriptor = NULL;
    sa.bInheritHandle = TRUE;

    AcquireSRWLockExclusive(&_spawn_inherit_mu);

    if (stdin_mode == 2) {
        if (!CreatePipe(&in_r, &in_w, &sa, 0)) goto fail_spawn;
        if (!SetHandleInformation(in_w, HANDLE_FLAG_INHERIT, 0)) goto fail_spawn;
    } else if (stdin_mode == 1) {
        nul_r = CreateFileW(L"NUL", GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE, &sa, OPEN_EXISTING, 0, NULL);
        if (nul_r == INVALID_HANDLE_VALUE) goto fail_spawn;
    }

    if (stdout_mode == 2) {
        if (!CreatePipe(&out_r, &out_w, &sa, 0)) goto fail_spawn;
        if (!SetHandleInformation(out_r, HANDLE_FLAG_INHERIT, 0)) goto fail_spawn;
    }
    if (stderr_mode == 2) {
        if (!CreatePipe(&err_r, &err_w, &sa, 0)) goto fail_spawn;
        if (!SetHandleInformation(err_r, HANDLE_FLAG_INHERIT, 0)) goto fail_spawn;
    }
    if (stdout_mode == 1 || stderr_mode == 1) {
        nul_w = CreateFileW(L"NUL", GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE, &sa, OPEN_EXISTING, 0, NULL);
        if (nul_w == INVALID_HANDLE_VALUE) goto fail_spawn;
    }

    STARTUPINFOEXW siex;
    memset(&siex, 0, sizeof(siex));
    siex.StartupInfo.cb = sizeof(siex);
    siex.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
    siex.StartupInfo.hStdInput  = (stdin_mode == 2) ? in_r : (stdin_mode == 1 ? nul_r : GetStdHandle(STD_INPUT_HANDLE));
    siex.StartupInfo.hStdOutput = (stdout_mode == 2) ? out_w : (stdout_mode == 1 ? nul_w : GetStdHandle(STD_OUTPUT_HANDLE));
    siex.StartupInfo.hStdError  = (stderr_mode == 2) ? err_w : (stderr_mode == 1 ? nul_w : GetStdHandle(STD_ERROR_HANDLE));

    /* Restrict inheritance strictly to the child's stdio handles via PROC_THREAD_ATTRIBUTE_HANDLE_LIST */
    HANDLE inherit_list[3];
    DWORD inherit_count = 0;
    if (sdr_prepare_inherit_handle(&siex.StartupInfo.hStdInput,  &dup_std[0], inherit_list, &inherit_count) != 0) goto fail_spawn;
    if (sdr_prepare_inherit_handle(&siex.StartupInfo.hStdOutput, &dup_std[1], inherit_list, &inherit_count) != 0) goto fail_spawn;
    if (sdr_prepare_inherit_handle(&siex.StartupInfo.hStdError,  &dup_std[2], inherit_list, &inherit_count) != 0) goto fail_spawn;

    BOOL inherit_flag = FALSE;
    DWORD flags = CREATE_UNICODE_ENVIRONMENT | CREATE_SUSPENDED;
    if (own_group != 0) flags |= CREATE_NEW_PROCESS_GROUP;

    if (inherit_count > 0) {
        SIZE_T attr_sz = 0;
        (void)InitializeProcThreadAttributeList(NULL, 1, 0, &attr_sz);
        if (attr_sz == 0) goto fail_spawn;
        attr_list = (LPPROC_THREAD_ATTRIBUTE_LIST)malloc(attr_sz);
        if (attr_list == NULL) goto fail_spawn;
        if (!InitializeProcThreadAttributeList(attr_list, 1, 0, &attr_sz)) goto fail_spawn;
        attr_inited = 1;
        if (!UpdateProcThreadAttribute(
                attr_list, 0, PROC_THREAD_ATTRIBUTE_HANDLE_LIST,
                inherit_list, (SIZE_T)inherit_count * sizeof(HANDLE), NULL, NULL)) {
            goto fail_spawn;
        }
        siex.lpAttributeList = attr_list;
        inherit_flag = TRUE;
        flags |= EXTENDED_STARTUPINFO_PRESENT;
    }

    PROCESS_INFORMATION pi;
    memset(&pi, 0, sizeof(pi));
    BOOL ok = CreateProcessW(
        NULL, cmdline.buf, NULL, NULL, inherit_flag, flags,
        (LPVOID)wenv, wcwd, &siex.StartupInfo, &pi);

    /* Close child-side handles & attribute list immediately before releasing spawn lock */
    if (attr_inited) DeleteProcThreadAttributeList(attr_list);
    free(attr_list);
    attr_list = NULL;
    attr_inited = 0;
    if (in_r != INVALID_HANDLE_VALUE) { CloseHandle(in_r); in_r = INVALID_HANDLE_VALUE; }
    if (out_w != INVALID_HANDLE_VALUE) { CloseHandle(out_w); out_w = INVALID_HANDLE_VALUE; }
    if (err_w != INVALID_HANDLE_VALUE) { CloseHandle(err_w); err_w = INVALID_HANDLE_VALUE; }
    if (nul_r != INVALID_HANDLE_VALUE) { CloseHandle(nul_r); nul_r = INVALID_HANDLE_VALUE; }
    if (nul_w != INVALID_HANDLE_VALUE) { CloseHandle(nul_w); nul_w = INVALID_HANDLE_VALUE; }
    for (int k = 0; k < 3; k++) {
        if (dup_std[k] != INVALID_HANDLE_VALUE) { CloseHandle(dup_std[k]); dup_std[k] = INVALID_HANDLE_VALUE; }
    }

    ReleaseSRWLockExclusive(&_spawn_inherit_mu);

    free(cmdline.buf);
    free(wcwd);
    free(wenv);

    if (!ok) {
        if (in_w != INVALID_HANDLE_VALUE) CloseHandle(in_w);
        if (out_r != INVALID_HANDLE_VALUE) CloseHandle(out_r);
        if (err_r != INVALID_HANDLE_VALUE) CloseHandle(err_r);
        return -1;
    }

    /* Set up Job Object (for own_group) and allocate all table slots BEFORE resuming child */
    HANDLE hJob = NULL;
    int32_t proc_id = -1;
    int32_t in_fd = -1, out_fd = -1, err_fd = -1;

    if (own_group != 0) {
        hJob = CreateJobObjectW(NULL, NULL);
        if (hJob == NULL) goto fail_after_create;
        JOBOBJECT_EXTENDED_LIMIT_INFORMATION jeli;
        memset(&jeli, 0, sizeof(jeli));
        jeli.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
        if (!SetInformationJobObject(hJob, JobObjectExtendedLimitInformation, &jeli, sizeof(jeli))) {
            goto fail_after_create;
        }
        if (!AssignProcessToJobObject(hJob, pi.hProcess)) {
            goto fail_after_create;
        }
    }

    proc_id = sdr_proc_alloc_slot(pi.hProcess, hJob);
    if (proc_id < 0) goto fail_after_create;

    if (in_w != INVALID_HANDLE_VALUE) {
        in_fd = sdr_pipe_alloc_slot(in_w);
        if (in_fd < 0) goto fail_after_create;
        in_w = INVALID_HANDLE_VALUE; /* owned by pipe table */
    }
    if (out_r != INVALID_HANDLE_VALUE) {
        out_fd = sdr_pipe_alloc_slot(out_r);
        if (out_fd < 0) goto fail_after_create;
        out_r = INVALID_HANDLE_VALUE;
    }
    if (err_r != INVALID_HANDLE_VALUE) {
        err_fd = sdr_pipe_alloc_slot(err_r);
        if (err_fd < 0) goto fail_after_create;
        err_r = INVALID_HANDLE_VALUE;
    }

    if (ResumeThread(pi.hThread) == (DWORD)-1) {
        goto fail_after_create;
    }
    CloseHandle(pi.hThread);

    int32_t *out = (int32_t *)out_ints;
    out[0] = proc_id;
    out[1] = in_fd;
    out[2] = out_fd;
    out[3] = err_fd;
    return 0;

fail_after_create:
    if (in_fd >= 0) (void)sdr_pipe_close(in_fd);
    if (out_fd >= 0) (void)sdr_pipe_close(out_fd);
    if (err_fd >= 0) (void)sdr_pipe_close(err_fd);
    if (in_w != INVALID_HANDLE_VALUE) CloseHandle(in_w);
    if (out_r != INVALID_HANDLE_VALUE) CloseHandle(out_r);
    if (err_r != INVALID_HANDLE_VALUE) CloseHandle(err_r);
    if (proc_id > 0) sdr_proc_discard_slot(proc_id);
    if (hJob != NULL) {
        (void)TerminateJobObject(hJob, 1u);
        CloseHandle(hJob);
    }
    (void)TerminateProcess(pi.hProcess, 1u);
    (void)WaitForSingleObject(pi.hProcess, 5000u);
    CloseHandle(pi.hThread);
    CloseHandle(pi.hProcess);
    return -1;

fail_spawn:
    if (attr_inited) DeleteProcThreadAttributeList(attr_list);
    free(attr_list);
    if (in_r != INVALID_HANDLE_VALUE) CloseHandle(in_r);
    if (in_w != INVALID_HANDLE_VALUE) CloseHandle(in_w);
    if (out_r != INVALID_HANDLE_VALUE) CloseHandle(out_r);
    if (out_w != INVALID_HANDLE_VALUE) CloseHandle(out_w);
    if (err_r != INVALID_HANDLE_VALUE) CloseHandle(err_r);
    if (err_w != INVALID_HANDLE_VALUE) CloseHandle(err_w);
    if (nul_r != INVALID_HANDLE_VALUE) CloseHandle(nul_r);
    if (nul_w != INVALID_HANDLE_VALUE) CloseHandle(nul_w);
    for (int k = 0; k < 3; k++) {
        if (dup_std[k] != INVALID_HANDLE_VALUE) CloseHandle(dup_std[k]);
    }
    ReleaseSRWLockExclusive(&_spawn_inherit_mu);
    free(cmdline.buf);
    free(wcwd);
    free(wenv);
    return -1;
}

static int64_t sdr_proc_wait_ms_impl(int32_t pid, DWORD timeout_ms)
{
    HANDLE hProc = NULL;
    if (!sdr_proc_acquire(pid, &hProc, NULL) || hProc == NULL) return -1;

    DWORD w = WaitForSingleObject(hProc, timeout_ms);
    if (w == WAIT_TIMEOUT) {
        sdr_proc_release(pid, 0, NULL, NULL);
        return 0;
    }
    if (w != WAIT_OBJECT_0) {
        sdr_proc_release(pid, 0, NULL, NULL);
        return -1;
    }

    DWORD code = 0;
    (void)GetExitCodeProcess(hProc, &code);
    int32_t term_sig = 0;
    DWORD term_exit_code = 0;
    sdr_proc_release(pid, 1, &term_sig, &term_exit_code);
    /* Only report Signaled if the process actually terminated with our sentinel exit code */
    if (term_sig != 0 && code == term_exit_code) {
        return (2LL << 32) | (int64_t)(uint32_t)term_sig;
    }
    return (1LL << 32) | (int64_t)(uint32_t)code;
}

int64_t sdr_proc_wait(int32_t pid, int32_t nohang)
{
    return sdr_proc_wait_ms_impl(pid, nohang != 0 ? 0 : INFINITE);
}

int64_t sdr_proc_wait_timeout(int32_t pid, int32_t timeout_ms)
{
    DWORD ms = (timeout_ms <= 0) ? 0 : (DWORD)timeout_ms;
    return sdr_proc_wait_ms_impl(pid, ms);
}

int32_t sdr_proc_signal(int32_t pid, int32_t sig_kind, int32_t own_group)
{
    if (pid <= 0) return 0;

    int32_t sig_num = (sig_kind == 1) ? 9 : ((sig_kind == 2) ? 2 : 15);
    /* Distinct sentinel exit code so natural exits (e.g. Exited(7)) are never misclassified as Signaled */
    UINT exit_code = 0x80000000u | (UINT)sig_num;

    int32_t rc = 0;
    AcquireSRWLockExclusive(&_proc_tab.mu);
    sdr_win_proc_slot_t *slot = (sdr_win_proc_slot_t *)sdr_htab_lookup_locked(&_proc_tab, pid, 1);
    if (slot != NULL) {
        HANDLE hProc = slot->hProc;
        HANDLE hJob = slot->hJob;
        if (hProc != NULL) {
            if (own_group != 0 && hJob != NULL) {
                /* Group mode: always terminate the Job Object; failure must return -1 even if leader exited */
                if (TerminateJobObject(hJob, exit_code)) {
                    if (slot->term_sig == 0) {
                        slot->term_sig = sig_num;
                        slot->term_exit_code = (DWORD)exit_code;
                    }
                    rc = 0;
                } else {
                    rc = -1;
                }
            } else if (WaitForSingleObject(hProc, 0) == WAIT_OBJECT_0) {
                /* Non-group mode: process already exited naturally; preserve its Exited(code) status */
                rc = 0;
            } else if (TerminateProcess(hProc, exit_code)) {
                if (slot->term_sig == 0) {
                    slot->term_sig = sig_num;
                    slot->term_exit_code = (DWORD)exit_code;
                }
                rc = 0;
            } else {
                DWORD exit_cur = 0;
                rc = (GetExitCodeProcess(hProc, &exit_cur) && exit_cur != STILL_ACTIVE) ? 0 : -1;
            }
        }
    }
    ReleaseSRWLockExclusive(&_proc_tab.mu);
    return rc;
}

int32_t sdr_pipe_read(int32_t fd, void *buf, int32_t cap)
{
    if (fd < 0 || buf == NULL || cap <= 0) return -1;
    int is_stdio = 0;
    HANDLE h = sdr_pipe_acquire(fd, &is_stdio);
    if (h == INVALID_HANDLE_VALUE || h == NULL) return -1;
    DWORD n = 0;
    int32_t rc = -1;
    if (ReadFile(h, buf, (DWORD)cap, &n, NULL)) {
        rc = (int32_t)n;
    } else {
        DWORD err = GetLastError();
        if (err == ERROR_BROKEN_PIPE || err == ERROR_HANDLE_EOF) rc = 0;
    }
    sdr_pipe_release(fd, is_stdio);
    return rc;
}

int32_t sdr_pipe_write(int32_t fd, const void *buf, int32_t len)
{
    if (fd < 0) return -1;
    if (buf == NULL || len <= 0) return 0;
    int is_stdio = 0;
    HANDLE h = sdr_pipe_acquire(fd, &is_stdio);
    if (h == INVALID_HANDLE_VALUE || h == NULL) return -1;
    const unsigned char *p = (const unsigned char *)buf;
    int32_t rem = len;
    int32_t rc = len;
    while (rem > 0) {
        DWORD written = 0;
        if (!WriteFile(h, p, (DWORD)rem, &written, NULL) || written == 0) {
            rc = -1;
            break;
        }
        p += written;
        rem -= (int32_t)written;
    }
    sdr_pipe_release(fd, is_stdio);
    return rc;
}

int32_t sdr_pipe_close(int32_t fd)
{
    if (fd < 3) return 0;
    HANDLE to_close = INVALID_HANDLE_VALUE;
    AcquireSRWLockExclusive(&_pipe_tab.mu);
    sdr_win_pipe_slot_t *slot = (sdr_win_pipe_slot_t *)sdr_htab_lookup_locked(&_pipe_tab, fd, 1);
    if (slot != NULL) {
        slot->hdr.closing = 1;
        if (sdr_htab_drop_ref_locked(&_pipe_tab, fd, NULL)) {
            to_close = slot->hPipe;
            slot->hPipe = INVALID_HANDLE_VALUE;
        }
    }
    ReleaseSRWLockExclusive(&_pipe_tab.mu);
    if (to_close != INVALID_HANDLE_VALUE && to_close != NULL) {
        return CloseHandle(to_close) ? 0 : -1;
    }
    return 0;
}

static int sdr_win_pipe_ready(int32_t fd)
{
    if (fd < 0) return 0;
    int is_stdio = 0;
    HANDLE h = sdr_pipe_acquire(fd, &is_stdio);
    if (h == INVALID_HANDLE_VALUE || h == NULL) return 1;
    DWORD avail = 0;
    int ready = 1;
    if (PeekNamedPipe(h, NULL, 0, NULL, &avail, NULL)) {
        ready = (avail > 0) ? 1 : 0;
    }
    sdr_pipe_release(fd, is_stdio);
    return ready;
}

int32_t sdr_pipe_poll2(int32_t fd0, int32_t fd1, int32_t timeout_ms)
{
    if (fd0 < 0 && fd1 < 0) return 0;
    int64_t deadline_ns = (timeout_ms >= 0)
        ? (sdr_sys_time_mono_ns() + (int64_t)timeout_ms * 1000000LL)
        : -1;
    DWORD slice_ms = 1;
    for (;;) {
        int32_t mask = 0;
        if (fd0 >= 0 && sdr_win_pipe_ready(fd0)) mask |= 1;
        if (fd1 >= 0 && sdr_win_pipe_ready(fd1)) mask |= 2;
        if (mask != 0) return mask;
        if (timeout_ms == 0) return 0;
        if (deadline_ns >= 0) {
            int64_t rem_ns = deadline_ns - sdr_sys_time_mono_ns();
            if (rem_ns <= 0) return 0;
            DWORD rem_ms = (DWORD)((rem_ns + 999999LL) / 1000000LL);
            Sleep(slice_ms < rem_ms ? slice_ms : rem_ms);
        } else {
            Sleep(slice_ms);
        }
        if (slice_ms < 4) slice_ms *= 2;
    }
}

int32_t sdr_sys_shell(const char *cmd)
{
    if (cmd == NULL) return -1;
    wchar_t *wcmd = sdr_utf8_to_wide(cmd);
    if (wcmd == NULL) return -1;
    int rc = _wsystem(wcmd);
    free(wcmd);
    return (int32_t)rc;
}

int32_t sdr_proc_signal_group_only(int32_t pgid, int32_t sig_kind)
{
    return sdr_proc_signal(pgid, sig_kind, 1);
}

int32_t sdr_proc_poll_exited_no_reap(int32_t pid)
{
    HANDLE hProc = NULL;
    if (!sdr_proc_acquire(pid, &hProc, NULL) || hProc == NULL) return -1;
    DWORD w = WaitForSingleObject(hProc, 0);
    sdr_proc_release(pid, 0, NULL, NULL);
    if (w == WAIT_OBJECT_0) return 1;
    if (w == WAIT_TIMEOUT) return 0;
    return -1;
}

static volatile LONG g_gs_watch_stop = 0;

static BOOL WINAPI sdr_watch_ctrl_handler(DWORD ctrl_type)
{
    if (ctrl_type == CTRL_C_EVENT || ctrl_type == CTRL_BREAK_EVENT || ctrl_type == CTRL_CLOSE_EVENT) {
        InterlockedExchange(&g_gs_watch_stop, 1);
        return TRUE;
    }
    return FALSE;
}

void sdr_watch_install_signal_handlers(void)
{
    InterlockedExchange(&g_gs_watch_stop, 0);
    (void)SetConsoleCtrlHandler(sdr_watch_ctrl_handler, TRUE);
}

int32_t sdr_watch_should_stop(void)
{
    return InterlockedCompareExchange(&g_gs_watch_stop, 0, 0) != 0 ? 1 : 0;
}

#else /* !defined(_WIN32) */

#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <TargetConditionals.h>
#if !TARGET_OS_IPHONE
#include <crt_externs.h>
#include <spawn.h>
#include <sys/event.h>
#endif
#else
#include <spawn.h>
extern char **environ;
#endif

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

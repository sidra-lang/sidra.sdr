#ifndef SDR_WIN32_INTERNAL_H
#define SDR_WIN32_INTERNAL_H

#if defined(_WIN32)

#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0600
#endif
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>

/* ---- UTF-8 <-> UTF-16 helpers ---- */

static inline wchar_t *sdr_utf8_to_wide(const char *s)
{
    if (s == NULL) return NULL;
    int need = MultiByteToWideChar(CP_UTF8, 0, s, -1, NULL, 0);
    if (need <= 0) return NULL;
    wchar_t *w = (wchar_t *)malloc((size_t)need * sizeof(wchar_t));
    if (w == NULL) return NULL;
    if (MultiByteToWideChar(CP_UTF8, 0, s, -1, w, need) <= 0) {
        free(w);
        return NULL;
    }
    return w;
}

static inline char *sdr_wide_to_utf8_alloc(const wchar_t *w)
{
    if (w == NULL) return NULL;
    int need = WideCharToMultiByte(CP_UTF8, 0, w, -1, NULL, 0, NULL, NULL);
    if (need <= 0) return NULL;
    char *s = (char *)malloc((size_t)need);
    if (s == NULL) return NULL;
    if (WideCharToMultiByte(CP_UTF8, 0, w, -1, s, need, NULL, NULL) <= 0) {
        free(s);
        return NULL;
    }
    return s;
}

typedef struct {
    wchar_t *buf;
    size_t len;
    size_t cap;
} sdr_wbuf_t;

static inline int sdr_wbuf_push(sdr_wbuf_t *b, wchar_t ch)
{
    if (b->len + 1u >= b->cap) {
        size_t ncap = (b->cap == 0) ? 256u : (b->cap * 2u);
        wchar_t *nb = (wchar_t *)realloc(b->buf, ncap * sizeof(wchar_t));
        if (nb == NULL) return -1;
        b->buf = nb;
        b->cap = ncap;
    }
    b->buf[b->len++] = ch;
    b->buf[b->len] = L'\0';
    return 0;
}

static inline int64_t sdr_filetime_to_unix_ms(FILETIME ft)
{
    uint64_t t = ((uint64_t)ft.dwHighDateTime << 32) | (uint64_t)ft.dwLowDateTime;
    const uint64_t EPOCH_DIFF = 116444736000000000ULL;
    if (t < EPOCH_DIFF) return 0;
    return (int64_t)((t - EPOCH_DIFF) / 10000ULL);
}

/* ---- Generational handle token helpers (31-bit non-negative token) ----
 * Lower 14 bits: slot index (0..16383)
 * Upper 17 bits: generation (1..131071, never 0 so dynamic tokens >= 16384)
 */
#define SDR_HANDLE_IDX_BITS 14
#define SDR_HANDLE_IDX_MASK ((1u << SDR_HANDLE_IDX_BITS) - 1u)
#define SDR_HANDLE_GEN_MASK 0x1FFFFu

static inline int32_t sdr_handle_make(uint32_t idx, uint32_t gen)
{
    return (int32_t)(((gen & SDR_HANDLE_GEN_MASK) << SDR_HANDLE_IDX_BITS) | (idx & SDR_HANDLE_IDX_MASK));
}

static inline uint32_t sdr_handle_idx(int32_t tok)
{
    return ((uint32_t)tok) & SDR_HANDLE_IDX_MASK;
}

static inline uint32_t sdr_handle_gen(int32_t tok)
{
    return (((uint32_t)tok) >> SDR_HANDLE_IDX_BITS) & SDR_HANDLE_GEN_MASK;
}

static inline uint32_t sdr_handle_next_gen(uint32_t g)
{
    return (g >= SDR_HANDLE_GEN_MASK) ? 1u : (g + 1u);
}

typedef struct {
    uint32_t gen;
    uint32_t refs;
    int in_use;
    int closing;
} sdr_hslot_hdr_t;

typedef struct {
    SRWLOCK mu;
    void *slots;
    uint32_t cap;
    size_t elem_size;
    uint32_t min_idx;
} sdr_htab_t;

static inline sdr_hslot_hdr_t *sdr_htab_at(sdr_htab_t *t, uint32_t idx)
{
    return (sdr_hslot_hdr_t *)((unsigned char *)t->slots + (size_t)idx * t->elem_size);
}

static inline int32_t sdr_htab_alloc_locked(sdr_htab_t *t, void **out_slot)
{
    for (uint32_t i = t->min_idx; i < t->cap; i++) {
        sdr_hslot_hdr_t *h = sdr_htab_at(t, i);
        if (!h->in_use) {
            if (h->gen == 0u) h->gen = 1u;
            h->refs = 1u;
            h->in_use = 1;
            h->closing = 0;
            *out_slot = h;
            return sdr_handle_make(i, h->gen);
        }
    }
    if (t->cap >= (1u << SDR_HANDLE_IDX_BITS)) return -1;
    uint32_t new_cap = (t->cap == 0u) ? 64u : (t->cap * 2u);
    if (new_cap > (1u << SDR_HANDLE_IDX_BITS)) new_cap = (1u << SDR_HANDLE_IDX_BITS);
    void *ns = realloc(t->slots, (size_t)new_cap * t->elem_size);
    if (ns == NULL) return -1;
    memset((unsigned char *)ns + (size_t)t->cap * t->elem_size, 0, (size_t)(new_cap - t->cap) * t->elem_size);
    t->slots = ns;
    for (uint32_t i = t->cap; i < new_cap; i++) {
        sdr_htab_at(t, i)->gen = 1u;
    }
    uint32_t idx = (t->cap < t->min_idx) ? t->min_idx : t->cap;
    t->cap = new_cap;
    sdr_hslot_hdr_t *h = sdr_htab_at(t, idx);
    h->refs = 1u;
    h->in_use = 1;
    h->closing = 0;
    *out_slot = h;
    return sdr_handle_make(idx, h->gen);
}

static inline void *sdr_htab_lookup_locked(sdr_htab_t *t, int32_t tok, int require_open)
{
    if (tok < 0) return NULL;
    uint32_t idx = sdr_handle_idx(tok);
    uint32_t gen = sdr_handle_gen(tok);
    if (idx < t->min_idx || gen == 0u || idx >= t->cap) return NULL;
    sdr_hslot_hdr_t *h = sdr_htab_at(t, idx);
    if (!h->in_use || (require_open && h->closing) || h->gen != gen) return NULL;
    return h;
}

static inline void sdr_htab_retire_locked(sdr_hslot_hdr_t *h)
{
    h->refs = 0u;
    h->in_use = 0;
    h->closing = 0;
    h->gen = sdr_handle_next_gen(h->gen);
}

static inline int sdr_htab_drop_ref_locked(sdr_htab_t *t, int32_t tok, void **out_slot)
{
    uint32_t idx = sdr_handle_idx(tok);
    if (idx < t->min_idx || idx >= t->cap) return 0;
    sdr_hslot_hdr_t *h = sdr_htab_at(t, idx);
    if (!h->in_use || h->refs == 0u) return 0;
    h->refs--;
    if (h->refs == 0u && h->closing) {
        sdr_htab_retire_locked(h);
        if (out_slot != NULL) *out_slot = h;
        return 1;
    }
    return 0;
}

/* ---- Internal Windows socket <-> poller bridge (`sdr_os_net.c` <-> `sdr_os_poll.c`) ---- */
typedef void (*sdr_win_edge_nudge_fn)(int64_t poller_handle);

SOCKET  sdr_net_win_acquire_socket(int64_t tok);
void    sdr_net_win_release_socket(int64_t tok);
int     sdr_net_win_is_open(int64_t tok);
int     sdr_net_win_read_edge_seqs(int64_t tok, int64_t *out_read_seq, int64_t *out_write_seq);
int32_t sdr_net_win_bind_poller(int64_t tok, int64_t poller_handle);
void    sdr_net_win_unbind_poller(int64_t tok, int64_t poller_handle);
void    sdr_net_win_set_edge_nudge_hook(sdr_win_edge_nudge_fn fn);

/* ---- Internal Windows overlapped pipe <-> IOCP poller bridge (`sdr_os_proc.c` <-> `sdr_os_poll.c`) ---- */
typedef struct {
    void    *slot;
    int64_t  pipe_tok;
    uint64_t reg_gen;
} sdr_win_pipe_pin_t;

typedef int  (*sdr_win_pipe_op_begin_fn)(int64_t poller_handle, int64_t pipe_tok, uint64_t reg_gen, sdr_win_pipe_pin_t *out_pin);
typedef void (*sdr_win_pipe_op_end_fn)(sdr_win_pipe_pin_t *pin, int submitted_async, HANDLE hPipe, OVERLAPPED *ov);
typedef void (*sdr_win_pipe_nudge_fn)(int64_t poller_handle);
typedef int  (*sdr_win_pipe_pump_fn)(int64_t poller_handle, int64_t target_pipe_tok, DWORD timeout_ms);

int     sdr_proc_win_is_canonical_pipe(int64_t tok);
int     sdr_proc_win_is_open(int64_t tok);
int     sdr_proc_win_read_edge_seqs(int64_t tok, int64_t *out_rseq, int64_t *out_wseq);
int64_t sdr_proc_win_ov_pipe_tok(const OVERLAPPED *ov);
int32_t sdr_proc_win_bind_iocp(
    int64_t tok,
    HANDLE iocp,
    int64_t poller_handle,
    int64_t poll_token,
    uint64_t reg_gen,
    int32_t interest,
    int32_t mode,
    ULONG_PTR comp_key,
    sdr_win_pipe_op_begin_fn begin_fn,
    sdr_win_pipe_op_end_fn end_fn,
    sdr_win_pipe_nudge_fn nudge_fn,
    sdr_win_pipe_pump_fn pump_fn
);
void    sdr_proc_win_unbind_iocp(int64_t tok, int64_t poller_handle);
void    sdr_proc_win_cancel_all(int64_t tok);
int     sdr_proc_win_poll_prepare(
    int64_t tok,
    int64_t poller_handle,
    int32_t interest,
    int32_t mode,
    int check_read,
    int check_write,
    int emit_allowed,
    uint32_t *out_flags,
    int *out_submitted_async,
    int *out_write_full,
    int64_t *out_rseq,
    int64_t *out_wseq
);
int     sdr_proc_win_on_iocp_complete(
    OVERLAPPED *ov,
    DWORD bytes,
    DWORD win_err,
    int64_t *out_pipe_tok,
    uint32_t *out_flags,
    int64_t *out_rseq,
    int64_t *out_wseq
);

#endif /* defined(_WIN32) */
#endif /* SDR_WIN32_INTERNAL_H */

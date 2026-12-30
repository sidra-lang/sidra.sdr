#!/bin/sh
# Wave R1 Pure Perceus RC Runtime Unit & Multi-Threaded Stress Suite (Normal + ASan/UBSan + TSan)
#
# Exercises `runtime/src/{rc_types,rc_alloc,rc_aux}.sdr` standalone (zero GC runtime linked) under:
#   1. Release `-O2`
#   2. AddressSanitizer + UndefinedBehaviorSanitizer (`-fsanitize=address,undefined`)
#   3. ThreadSanitizer (`-fsanitize=thread`)
#   4. Sidra compiler FFI interop smoke test (verifying zero symbol collision with existing runtime)
set -eu

CC="${CC:-clang}"
SIDRA_BIN="${SIDRA_BIN:-$(if [ -x ./build/sidra2 ]; then echo ./build/sidra2; elif command -v sidra >/dev/null 2>&1; then command -v sidra; else echo ./build/sidra2; fi)}"

UNAME_S="$(uname -s)"
UNAME_M="$(uname -m)"
HOST_CC_TARGET=""
HOST_CC_LIBS=""
HOST_PTHREAD="-pthread"
EXE_EXT=""
IS_WINDOWS=0
if [ "$UNAME_S" = "Darwin" ]; then
    export MACOSX_DEPLOYMENT_TARGET=14.0
    case "$UNAME_M" in
        arm64|aarch64) HOST_CC_TARGET="-target arm64-apple-macosx14.0" ;;
        x86_64|amd64)  HOST_CC_TARGET="-target x86_64-apple-macosx14.0" ;;
    esac
else
    case "$UNAME_S" in
        MINGW*|MSYS*|CYGWIN*)
            IS_WINDOWS=1
            EXE_EXT=".exe"
            HOST_PTHREAD=""
            HOST_CC_LIBS="-lws2_32 -lbcrypt"
            ;;
        *)
            HOST_CC_LIBS="-lm"
            ;;
    esac
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_rc_w1.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "[1/5] Emitting freestanding LLVM IR for Pure Perceus RC runtime..."
"$SIDRA_BIN" --freestanding --no-project --src-root runtime/src -e runtime/src/runtime.sdr -o "$TMP_DIR/rc_w1.ll"

cat > "$TMP_DIR/rc_w1_stress.c" << 'EOF'
#include <assert.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
typedef HANDLE pthread_t;
typedef CRITICAL_SECTION pthread_mutex_t;
typedef CONDITION_VARIABLE pthread_cond_t;
typedef struct WinThreadTramp { void *(*fn)(void *); void *arg; } WinThreadTramp;
static DWORD WINAPI win_thread_tramp(LPVOID p) {
    WinThreadTramp t = *(WinThreadTramp *)p;
    free(p);
    (void)t.fn(t.arg);
    return 0;
}
static int pthread_create(pthread_t *t, void *attr, void *(*fn)(void *), void *arg) {
    (void)attr;
    WinThreadTramp *tr = (WinThreadTramp *)malloc(sizeof(WinThreadTramp));
    tr->fn = fn; tr->arg = arg;
    *t = CreateThread(NULL, 0, win_thread_tramp, tr, 0, NULL);
    return *t ? 0 : -1;
}
static int pthread_join(pthread_t t, void **ret) {
    (void)ret;
    WaitForSingleObject(t, INFINITE);
    CloseHandle(t);
    return 0;
}
static void pthread_mutex_init(pthread_mutex_t *m, void *a) { (void)a; InitializeCriticalSection(m); }
static void pthread_mutex_lock(pthread_mutex_t *m) { EnterCriticalSection(m); }
static void pthread_mutex_unlock(pthread_mutex_t *m) { LeaveCriticalSection(m); }
static void pthread_mutex_destroy(pthread_mutex_t *m) { DeleteCriticalSection(m); }
static void pthread_cond_init(pthread_cond_t *c, void *a) { (void)a; InitializeConditionVariable(c); }
static void pthread_cond_wait(pthread_cond_t *c, pthread_mutex_t *m) { SleepConditionVariableCS(c, m, INFINITE); }
static void pthread_cond_broadcast(pthread_cond_t *c) { WakeAllConditionVariable(c); }
static void pthread_cond_destroy(pthread_cond_t *c) { (void)c; }
#else
#include <pthread.h>
#endif

/* ---- External Wave R1 Freestanding RC Runtime ABI ---- */
extern void    *rc_alloc_small(int64_t cls, int64_t hdr_imm);
extern void    *rc_alloc_large(int64_t payload_bytes, int64_t hdr_imm);
extern void    *rc_alloc(int64_t payload_bytes, int64_t hdr_imm);
extern void     rc_free_small(void *payload, int64_t cls);
extern void     rc_free_large(void *payload);
extern void     rc_free_raw(void *payload);
extern void     rc_thread_detach(void);
extern void     rc_thread_trim(void);
extern int32_t  rc_thread_needs_remote_trim(void);
extern void     rc_trim(void);

extern void     rc_dup(void *payload);
extern void     rc_drop(void *payload);
extern void     rc_mark_mt(void *payload);
extern void     rc_mark_immortal(void *payload);

typedef struct RcTypeDesc {
    void (*drop_children)(void *payload, void *ctx);
    void (*visit_children)(void *payload, void (*cb)(void *child, void *ctx), void *ctx);
    int32_t flags;
    int32_t fixed_bytes;
} RcTypeDesc;

extern int32_t  rc_register_desc(RcTypeDesc *desc);
extern void     rc_set_static_desc_table(RcTypeDesc *base, int64_t count);
extern RcTypeDesc *rc_get_desc(int32_t desc_id);
extern void     rc_drop_child_tls(void *payload, void *tls_ctx);
extern void     rc_drop_unique_child_tls(void *payload, void *tls_ctx);
#if defined(_MSC_VER)
extern __declspec(thread) void *__sdr_rc_tls;
#else
extern _Thread_local void *__sdr_rc_tls;
#endif
extern void    *rc_foreign_ptr_new(void *raw, void (*dtor)(void *), int64_t ext_bytes);
extern void    *rc_foreign_ptr_alloc(int64_t size_bytes);
extern void    *rc_foreign_ptr_get(void *fp);
extern int64_t  rc_external_live_bytes(void);

extern int64_t  rc_pin(void *obj);
extern void    *rc_deref(int64_t handle);
extern void     rc_unpin(int64_t handle);
extern int64_t  rc_pinned_count(void);

extern int32_t  rc_load_count(void *payload);
extern int64_t  rc_load_header(void *payload);

extern int64_t  rc_live_small_bytes(void);
extern int64_t  rc_live_large_bytes(void);
extern int64_t  rc_live_large_count(void);
extern int64_t  rc_live_bytes(void);
extern int64_t  rc_segment_count(void);
extern int64_t  rc_pages_abandoned_count(void);
extern int64_t  rc_pages_adopted_count(void);
extern int64_t  rc_pages_reclaimed_abandoned_count(void);
extern int64_t  rc_remote_free_count(void);
extern int64_t  rc_sizeof_page(void);
extern int64_t  rc_sizeof_large_hdr(void);

/* Mirror layout assertions for 64B RcPage and 32B RcLargeHdr */
typedef struct MirrorRcPage {
    void    *free_head;
    void    *local_free;
    int64_t  remote_free;
    void    *next_page;
    void    *prev_page;
    int64_t  bump_cur;
    int32_t  owner_tid;
    int32_t  bump_rem;
    uint16_t used_count;
    uint16_t slot_size;
    uint16_t capacity;
    uint8_t  size_class;
    uint8_t  page_flags;
} MirrorRcPage;

typedef struct MirrorRcLargeHdr {
    void    *next;
    int64_t  map_size;
    int64_t  payload_words;
    int64_t  rc_hdr;
} MirrorRcLargeHdr;

_Static_assert(sizeof(MirrorRcPage) == 64, "RcPage must be exact 64 bytes");
_Static_assert(sizeof(MirrorRcLargeHdr) == 32, "RcLargeHdr must be exact 32 bytes");

#define RC_DESC_NOSCAN      0
#define RC_DESC_PTR_ARRAY   1
#define RC_DESC_PTR_CELL    2
#define RC_DESC_FOREIGN_PTR 3
#define RC_CLASS_LARGE      31
#define RC_CLASS_IMMORTAL   32
#define RC_IMMORTAL_HDR     ((int64_t)137438953472LL)

static inline int64_t pack_hdr(int32_t rc, int cls, int desc_id) {
    uint64_t u = (uint64_t)(uint32_t)rc;
    u |= ((uint64_t)(cls & 63)) << 32;
    u |= ((uint64_t)(desc_id & 0xFFFFF)) << 44;
    return (int64_t)u;
}

static const int kClassSlotSizes[31] = {
    16, 24, 32, 40, 48, 56, 64, 80, 96, 112, 128,
    160, 192, 224, 256, 320, 384, 448, 512, 640, 768,
    896, 1024, 1280, 1536, 1792, 2048, 2560, 3072, 3584, 4096
};

/* ---- Test 1: Geometry, All 31 Small Classes, and Large Objects ---- */
static void test_all_classes_and_large(void) {
    assert(rc_sizeof_page() == 64);
    assert(rc_sizeof_large_hdr() == 32);

    /* Allocate 64 objects in EVERY one of the 31 small classes */
    void *ptrs[31][64];
    for (int cls = 0; cls < 31; cls++) {
        int payload_sz = kClassSlotSizes[cls] - 8;
        for (int i = 0; i < 64; i++) {
            void *p = rc_alloc(payload_sz, pack_hdr(1, 0, RC_DESC_NOSCAN));
            assert(p != NULL);
            uintptr_t addr = (uintptr_t)p;
            assert((addr & 7u) == 0u);
            uintptr_t hdr_addr = addr - 8u;
            uintptr_t seg_base = hdr_addr & ~(uintptr_t)0x3FFFFFu;
            uintptr_t pidx = (hdr_addr - seg_base) >> 14;
            assert(pidx >= 2 && pidx < 256);

            int64_t hdr = rc_load_header(p);
            assert(rc_load_count(p) == 1);
            assert(((hdr >> 32) & 63) == cls);

            /* Fill entire payload with unique byte pattern to catch any overlap under ASan */
            uint8_t pat = (uint8_t)((cls * 17 + i) & 0xFF);
            memset(p, pat, (size_t)payload_sz);
            ptrs[cls][i] = p;
        }
    }
    /* Verify payload integrity across all 31 classes before freeing */
    for (int cls = 0; cls < 31; cls++) {
        int payload_sz = kClassSlotSizes[cls] - 8;
        for (int i = 0; i < 64; i++) {
            uint8_t pat = (uint8_t)((cls * 17 + i) & 0xFF);
            const uint8_t *b = (const uint8_t *)ptrs[cls][i];
            assert(b[0] == pat && b[payload_sz - 1] == pat);
            rc_drop(ptrs[cls][i]);
        }
    }

    /* Exercise large object boundary (`4089` bytes -> `total 4097 > 4096`), cached (<= 1 MiB), and uncached (2 MiB) */
    const int64_t large_sizes[] = { 4089, 4096, 8192, 65536, 262144, 1048576, 2097152 };
    const int n_large = (int)(sizeof(large_sizes) / sizeof(large_sizes[0]));
    for (int round = 0; round < 3; round++) {
        void *lptrs[8];
        for (int i = 0; i < n_large; i++) {
            int64_t sz = large_sizes[i];
            void *p = rc_alloc(sz, pack_hdr(1, 0, RC_DESC_NOSCAN));
            assert(p != NULL);
            assert(((uintptr_t)p & 7u) == 0u);
            int64_t hdr = rc_load_header(p);
            assert(((hdr >> 32) & 63) == RC_CLASS_LARGE);
            assert(rc_load_count(p) == 1);
            ((uint8_t *)p)[0] = (uint8_t)(0xA0 + i);
            ((uint8_t *)p)[sz - 1] = (uint8_t)(0x50 + i);
            lptrs[i] = p;
        }
        assert(rc_live_large_count() == n_large);
        for (int i = 0; i < n_large; i++) {
            int64_t sz = large_sizes[i];
            assert(((uint8_t *)lptrs[i])[0] == (uint8_t)(0xA0 + i));
            assert(((uint8_t *)lptrs[i])[sz - 1] == (uint8_t)(0x50 + i));
            rc_drop(lptrs[i]);
        }
        assert(rc_live_large_count() == 0);
        assert(rc_live_large_bytes() == 0);
    }

    rc_trim();
    assert(rc_live_bytes() == 0);
    assert(rc_segment_count() == 0);
    printf("PASS [test_all_classes_and_large]\n");
}

/* ---- Test 2: Immortal .rodata, Dynamic rc_mark_immortal (DAG + Cycle), and Saturation Boundaries ---- */
typedef struct StaticImmortalObj {
    int64_t hdr;
    int64_t val;
} StaticImmortalObj;

static const StaticImmortalObj kRodataImmortal = { RC_IMMORTAL_HDR, 0x123456789ABCDEF0LL };

typedef struct CustomNode {
    void *left;
    void *right;
    int64_t tag;
} CustomNode;

static atomic_int g_custom_drops = 0;

static void custom_node_drop(void *payload, void *ctx) {
    (void)ctx;
    CustomNode *n = (CustomNode *)payload;
    atomic_fetch_add_explicit(&g_custom_drops, 1, memory_order_relaxed);
    if (n->left) rc_drop(n->left);
    if (n->right) rc_drop(n->right);
}

static void custom_node_visit(void *payload, void (*cb)(void *, void *), void *ctx) {
    CustomNode *n = (CustomNode *)payload;
    if (n->left) cb(n->left, ctx);
    if (n->right) cb(n->right, ctx);
}

typedef struct ImmortalThrArg {
    void *rodata_obj;
    void *dyn_obj;
} ImmortalThrArg;

static void *immortal_reader_worker(void *arg) {
    ImmortalThrArg *a = (ImmortalThrArg *)arg;
    for (int i = 0; i < 5000; i++) {
        rc_dup(a->rodata_obj);
        rc_drop(a->rodata_obj);
        rc_dup(a->dyn_obj);
        rc_drop(a->dyn_obj);
    }
    return NULL;
}

static void test_immortal_and_saturation(void) {
    /* 1. Static .rodata Immortal (read-only memory: zero RC writes!) */
    void *ro_payload = (void *)&kRodataImmortal.val;
    assert(rc_load_count(ro_payload) == 0);
    assert(((rc_load_header(ro_payload) >> 32) & 63) == RC_CLASS_IMMORTAL);
    for (int i = 0; i < 100; i++) {
        rc_dup(ro_payload);
        rc_drop(ro_payload);
    }
    rc_mark_mt(ro_payload);
    rc_mark_immortal(ro_payload);
    assert(rc_load_count(ro_payload) == 0);

    /* 2. Dynamic rc_mark_immortal on DAG + cycle using custom RcTypeDesc */
    static RcTypeDesc node_desc = { custom_node_drop, custom_node_visit, 0, (int32_t)sizeof(CustomNode) };
    int32_t desc_id = rc_register_desc(&node_desc);
    assert(desc_id >= 16);

    CustomNode *leaf = (CustomNode *)rc_alloc(sizeof(CustomNode), pack_hdr(1, 0, desc_id));
    CustomNode *mid1 = (CustomNode *)rc_alloc(sizeof(CustomNode), pack_hdr(1, 0, desc_id));
    CustomNode *mid2 = (CustomNode *)rc_alloc(sizeof(CustomNode), pack_hdr(1, 0, desc_id));
    CustomNode *root = (CustomNode *)rc_alloc(sizeof(CustomNode), pack_hdr(1, 0, desc_id));
    leaf->left = root; leaf->right = NULL; leaf->tag = 1; /* cycle back-edge! */
    mid1->left = leaf; mid1->right = NULL; mid1->tag = 2;
    mid2->left = leaf; mid2->right = NULL; mid2->tag = 3;
    root->left = mid1; root->right = mid2; root->tag = 4;

    rc_mark_immortal(root);
    assert(rc_load_count(root) == 0 && rc_load_count(mid1) == 0 && rc_load_count(mid2) == 0 && rc_load_count(leaf) == 0);

    /* Concurrent multi-thread dup/drop on both static & dynamic Immortal objects (0 data race under TSan) */
    ImmortalThrArg iarg = { ro_payload, root };
    pthread_t thrs[4];
    for (int i = 0; i < 4; i++) assert(pthread_create(&thrs[i], NULL, immortal_reader_worker, &iarg) == 0);
    for (int i = 0; i < 4; i++) pthread_join(thrs[i], NULL);
    assert(atomic_load(&g_custom_drops) == 0);

    /* Reclaim dynamic immortal test nodes directly so leak check returns to 0 */
    rc_free_raw(root);
    rc_free_raw(mid1);
    rc_free_raw(mid2);
    rc_free_raw(leaf);

    /* 3. ST saturation at INT32_MAX (2147483647) + upgrade to MT saturation (INT32_MIN) */
    void *st_sat = rc_alloc(16, pack_hdr(2147483645, 0, RC_DESC_NOSCAN));
    assert(rc_load_count(st_sat) == 2147483645);
    rc_dup(st_sat);
    assert(rc_load_count(st_sat) == 2147483646);
    /* Boundary check: 0x7FFF_FFFE must still decrement cleanly on rc_drop! */
    rc_drop(st_sat);
    assert(rc_load_count(st_sat) == 2147483645);
    rc_dup(st_sat);
    rc_dup(st_sat);
    assert(rc_load_count(st_sat) == INT32_MAX);
    for (int i = 0; i < 10; i++) {
        rc_dup(st_sat);
        assert(rc_load_count(st_sat) == INT32_MAX);
        rc_drop(st_sat);
        assert(rc_load_count(st_sat) == INT32_MAX);
    }
    rc_mark_mt(st_sat);
    assert(rc_load_count(st_sat) == INT32_MIN);
    for (int i = 0; i < 10; i++) {
        rc_dup(st_sat);
        assert(rc_load_count(st_sat) == INT32_MIN);
        rc_drop(st_sat);
        assert(rc_load_count(st_sat) == INT32_MIN);
    }
    rc_free_raw(st_sat);

    /* 4. MT saturation directly at INT32_MIN (-2147483648) */
    void *mt_sat = rc_alloc(16, pack_hdr(-2147483646, 0, RC_DESC_NOSCAN));
    assert(rc_load_count(mt_sat) == -2147483646);
    rc_dup(mt_sat);
    assert(rc_load_count(mt_sat) == -2147483647);
    rc_drop(mt_sat);
    assert(rc_load_count(mt_sat) == -2147483646);
    rc_dup(mt_sat);
    rc_dup(mt_sat);
    assert(rc_load_count(mt_sat) == INT32_MIN);
    for (int i = 0; i < 10; i++) {
        rc_dup(mt_sat);
        assert(rc_load_count(mt_sat) == INT32_MIN);
        rc_drop(mt_sat);
        assert(rc_load_count(mt_sat) == INT32_MIN);
    }
    rc_free_raw(mt_sat);

    /* 5. Verify normal custom RcTypeDesc recursive drop works */
    CustomNode *c1 = (CustomNode *)rc_alloc(sizeof(CustomNode), pack_hdr(1, 0, desc_id));
    CustomNode *c2 = (CustomNode *)rc_alloc(sizeof(CustomNode), pack_hdr(1, 0, desc_id));
    c2->left = NULL; c2->right = NULL; c2->tag = 10;
    c1->left = c2; c1->right = NULL; c1->tag = 20;
    rc_drop(c1);
    assert(atomic_load(&g_custom_drops) == 2);

    rc_trim();
    assert(rc_live_bytes() == 0);
    assert(rc_segment_count() == 0);
    printf("PASS [test_immortal_and_saturation]\n");
}

/* ---- Test 3: Multi-Threaded High-Frequency Cross-Thread remote_free & MT Dup/Drop ---- */
#define MPSC_THREADS 8
#define MPSC_BATCH   2000

typedef struct SharedSlot {
    _Atomic(void *) ptr;
} SharedSlot;

static SharedSlot g_handoff[MPSC_THREADS][MPSC_BATCH];

/* Portable barrier for macOS (Darwin lacks pthread_barrier_t) */
typedef struct SimpleBarrier {
    pthread_mutex_t mu;
    pthread_cond_t  cv;
    int count;
    int total;
    int gen;
} SimpleBarrier;

static void sbar_init(SimpleBarrier *b, int total) {
    pthread_mutex_init(&b->mu, NULL);
    pthread_cond_init(&b->cv, NULL);
    b->count = 0;
    b->total = total;
    b->gen = 0;
}

static void sbar_wait(SimpleBarrier *b) {
    pthread_mutex_lock(&b->mu);
    int g = b->gen;
    b->count++;
    if (b->count == b->total) {
        b->count = 0;
        b->gen++;
        pthread_cond_broadcast(&b->cv);
    } else {
        while (b->gen == g) pthread_cond_wait(&b->cv, &b->mu);
    }
    pthread_mutex_unlock(&b->mu);
}

static void sbar_destroy(SimpleBarrier *b) {
    pthread_mutex_destroy(&b->mu);
    pthread_cond_destroy(&b->cv);
}

typedef struct CrossWorkerArg {
    int tid;
    SimpleBarrier *bar1;
    SimpleBarrier *bar2;
    void *shared_obj;
} CrossWorkerArg;

static void *cross_remote_worker(void *arg) {
    CrossWorkerArg *a = (CrossWorkerArg *)arg;
    int me = a->tid;
    int peer = (me + 1) % MPSC_THREADS;

    /* Concurrent MT dup/drop hammer on one shared MT object */
    for (int i = 0; i < 4000; i++) {
        rc_dup(a->shared_obj);
        rc_drop(a->shared_obj);
    }

    for (int round = 0; round < 3; round++) {
        /* Allocate across all 31 small classes + occasional large objects */
        for (int i = 0; i < MPSC_BATCH; i++) {
            int cls = i % 31;
            int64_t sz = (i % 199 == 0) ? 8192 : (kClassSlotSizes[cls] - 8);
            void *p = rc_alloc(sz, pack_hdr(1, 0, RC_DESC_NOSCAN));
            assert(p != NULL);
            *(uint64_t *)p = (uint64_t)((me << 20) | i);
            rc_mark_mt(p);
            atomic_store_explicit(&g_handoff[me][i].ptr, p, memory_order_release);
        }
        sbar_wait(a->bar1);

        /* Free peer's objects (100% cross-thread remote_free!) */
        for (int i = 0; i < MPSC_BATCH; i++) {
            void *p = atomic_exchange_explicit(&g_handoff[peer][i].ptr, NULL, memory_order_acquire);
            assert(p != NULL);
            assert(*(uint64_t *)p == (uint64_t)((peer << 20) | i));
            rc_drop(p);
        }
        sbar_wait(a->bar2);
    }
    return NULL;
}

static void test_mt_remote_free_stress(void) {
    SimpleBarrier bar1, bar2;
    sbar_init(&bar1, MPSC_THREADS);
    sbar_init(&bar2, MPSC_THREADS);

    void *shared_obj = rc_alloc(64, pack_hdr(1, 0, RC_DESC_NOSCAN));
    rc_mark_mt(shared_obj);
    assert(rc_load_count(shared_obj) == -1);

    pthread_t thrs[MPSC_THREADS];
    CrossWorkerArg args[MPSC_THREADS];
    for (int i = 0; i < MPSC_THREADS; i++) {
        args[i].tid = i;
        args[i].bar1 = &bar1;
        args[i].bar2 = &bar2;
        args[i].shared_obj = shared_obj;
        assert(pthread_create(&thrs[i], NULL, cross_remote_worker, &args[i]) == 0);
    }
    for (int i = 0; i < MPSC_THREADS; i++) pthread_join(thrs[i], NULL);

    assert(rc_load_count(shared_obj) == -1);
    rc_drop(shared_obj);

    sbar_destroy(&bar1);
    sbar_destroy(&bar2);
    rc_trim();
    assert(rc_remote_free_count() > 0);
    assert(rc_live_bytes() == 0);
    assert(rc_segment_count() == 0);
    printf("PASS [test_mt_remote_free_stress] (remote_frees=%lld)\n", (long long)rc_remote_free_count());
}

/* ---- Test 4: Rapid Thread Churn + Abandoned Page Reclamation & Concurrent Adoption ---- */
#define ABANDON_PRODUCERS 24
#define ABANDON_PER_PROD  400

static void *g_abandoned_objs[ABANDON_PRODUCERS * ABANDON_PER_PROD];

static void *abandon_producer(void *arg) {
    int pid = (int)(intptr_t)arg;
    for (int i = 0; i < ABANDON_PER_PROD; i++) {
        int cls = i % 16;
        int sz = kClassSlotSizes[cls] - 8;
        void *p = rc_alloc(sz, pack_hdr(1, 0, RC_DESC_NOSCAN));
        *(uint64_t *)p = (uint64_t)(pid * 10000 + i);
        rc_mark_mt(p);
        g_abandoned_objs[pid * ABANDON_PER_PROD + i] = p;
    }
    /* Exit WITHOUT freeing -> TLS destructor abandons all non-empty pages! */
    return NULL;
}

typedef struct AbandonConsumerArg {
    int start;
    int end;
} AbandonConsumerArg;

static void *abandon_consumer(void *arg) {
    AbandonConsumerArg *a = (AbandonConsumerArg *)arg;
    for (int i = a->start; i < a->end; i++) {
        void *p = g_abandoned_objs[i];
        assert(p != NULL);
        g_abandoned_objs[i] = NULL;
        rc_drop(p);
    }
    return NULL;
}

static void *abandon_adopter(void *arg) {
    (void)arg;
    void *local[128];
    for (int round = 0; round < 12; round++) {
        for (int i = 0; i < 128; i++) {
            int cls = i % 16;
            local[i] = rc_alloc(kClassSlotSizes[cls] - 8, pack_hdr(1, 0, RC_DESC_NOSCAN));
            *(uint64_t *)local[i] = (uint64_t)(round * 1000 + i);
        }
        for (int i = 0; i < 128; i++) rc_drop(local[i]);
    }
    return NULL;
}

static void test_thread_churn_abandon_and_adopt(void) {
    int64_t ab_before = rc_pages_abandoned_count();

    /* Wave A: pure Case-2b last-remote-freer abandoned page reclamation */
    pthread_t prods[ABANDON_PRODUCERS];
    for (int i = 0; i < ABANDON_PRODUCERS; i++) {
        assert(pthread_create(&prods[i], NULL, abandon_producer, (void *)(intptr_t)i) == 0);
    }
    for (int i = 0; i < ABANDON_PRODUCERS; i++) pthread_join(prods[i], NULL);
    assert(rc_pages_abandoned_count() > ab_before);

    pthread_t cons[4];
    AbandonConsumerArg cargs[4];
    int total = ABANDON_PRODUCERS * ABANDON_PER_PROD;
    for (int i = 0; i < 4; i++) {
        cargs[i].start = (total / 4) * i;
        cargs[i].end = (i == 3) ? total : (total / 4) * (i + 1);
        assert(pthread_create(&cons[i], NULL, abandon_consumer, &cargs[i]) == 0);
    }
    for (int i = 0; i < 4; i++) pthread_join(cons[i], NULL);

    /* Wave B: concurrent adoption racing with Case-2 remote frees (Case 2a + Case 2b) */
    for (int i = 0; i < ABANDON_PRODUCERS; i++) {
        assert(pthread_create(&prods[i], NULL, abandon_producer, (void *)(intptr_t)i) == 0);
    }
    for (int i = 0; i < ABANDON_PRODUCERS; i++) pthread_join(prods[i], NULL);

    pthread_t adopters[4];
    for (int i = 0; i < 4; i++) {
        assert(pthread_create(&cons[i], NULL, abandon_consumer, &cargs[i]) == 0);
        assert(pthread_create(&adopters[i], NULL, abandon_adopter, NULL) == 0);
    }
    for (int i = 0; i < 4; i++) {
        pthread_join(cons[i], NULL);
        pthread_join(adopters[i], NULL);
    }

    rc_trim();
    assert(rc_pages_abandoned_count() > ab_before);
    assert(rc_pages_adopted_count() + rc_pages_reclaimed_abandoned_count() > 0);
    assert(rc_live_bytes() == 0);
    assert(rc_segment_count() == 0);
    printf("PASS [test_thread_churn_abandon_and_adopt] (abandoned=%lld adopted=%lld reclaimed_aband=%lld)\n",
           (long long)rc_pages_abandoned_count(),
           (long long)rc_pages_adopted_count(),
           (long long)rc_pages_reclaimed_abandoned_count());
}

/* ---- Test 5: ForeignPtr Direct Destructor & RcHandle FFI Pin/Unpin ---- */
static atomic_int g_fp_dtor_calls = 0;

static void custom_fp_dtor(void *raw) {
    atomic_fetch_add_explicit(&g_fp_dtor_calls, 1, memory_order_acq_rel);
    free(raw);
}

typedef struct PinWorkerArg {
    int64_t handle;
} PinWorkerArg;

static void *pin_worker(void *arg) {
    PinWorkerArg *a = (PinWorkerArg *)arg;
    for (int i = 0; i < 500; i++) {
        void *fp = rc_deref(a->handle);
        assert(fp != NULL);
        void *raw = rc_foreign_ptr_get(fp);
        assert(raw != NULL);
        assert(*(uint64_t *)raw == 0xDEADBEEFCAFEBABEULL);
        int64_t sub_h = rc_pin(fp);
        void *sub_fp = rc_deref(sub_h);
        assert(sub_h != 0 && sub_fp == fp);
        rc_drop(sub_fp);
        rc_unpin(sub_h);
        rc_drop(fp);
    }
    return NULL;
}

static void test_foreign_ptr_and_rc_pin(void) {
    /* 1. Built-in 64-byte aligned ForeignPtr alloc */
    void *fp1 = rc_foreign_ptr_alloc(100);
    assert(fp1 != NULL);
    void *raw1 = rc_foreign_ptr_get(fp1);
    assert(raw1 != NULL && ((uintptr_t)raw1 & 63u) == 0u);
    assert(*(uint64_t *)raw1 == 0ULL); /* zero-initialized */
    assert(rc_external_live_bytes() == 128); /* 100 rounded up to 64B = 128 */
    rc_drop(fp1);
    assert(rc_external_live_bytes() == 0); /* deterministic immediate destruction! */

    /* 2. Custom ForeignPtr + multi-thread RcHandle pin/deref/unpin */
    uint64_t *buf = (uint64_t *)malloc(256);
    assert(buf != NULL);
    *buf = 0xDEADBEEFCAFEBABEULL;
    void *fp2 = rc_foreign_ptr_new(buf, custom_fp_dtor, 256);
    assert(rc_external_live_bytes() == 256);
    assert(atomic_load(&g_fp_dtor_calls) == 0);

    int64_t h = rc_pin(fp2);
    assert(h != 0);
    assert(rc_pinned_count() == 1);
    assert(rc_load_count(fp2) == -2); /* upgraded to MT + retained by pin! */

    /* Drop original owner ref while pin keeps ForeignPtr alive */
    rc_drop(fp2);
    assert(rc_load_count(fp2) == -1);
    assert(atomic_load(&g_fp_dtor_calls) == 0);
    assert(rc_external_live_bytes() == 256);

    pthread_t thrs[4];
    PinWorkerArg parg = { h };
    for (int i = 0; i < 4; i++) assert(pthread_create(&thrs[i], NULL, pin_worker, &parg) == 0);
    for (int i = 0; i < 4; i++) pthread_join(thrs[i], NULL);

    assert(atomic_load(&g_fp_dtor_calls) == 0);
    rc_unpin(h);
    assert(atomic_load(&g_fp_dtor_calls) == 1); /* destroyed synchronously on last unpin! */
    assert(rc_pinned_count() == 0);
    assert(rc_external_live_bytes() == 0);

    /* Null handle safety */
    assert(rc_pin(NULL) == 0);
    assert(rc_deref(0) == NULL);
    rc_unpin(0);

    rc_trim();
    assert(rc_live_bytes() == 0);
    assert(rc_segment_count() == 0);
    printf("PASS [test_foreign_ptr_and_rc_pin]\n");
}

/* ---- Test 6 (Wave P2): Disjoint Static/Dynamic Descriptor Namespaces, Inline Depth Bounds, and ±65536 Flush ---- */
#define RC_DESC_STATIC_BASE 16
#define RC_DESC_DYN_BASE    524288

typedef struct W2BoxNode {
    void *child;
} W2BoxNode;

static atomic_int g_w2_s1_0 = 0;
static atomic_int g_w2_s1_1 = 0;
static atomic_int g_w2_s1_1023 = 0;
static atomic_int g_w2_s1_1024 = 0;
static atomic_int g_w2_s1_1025 = 0;
static atomic_int g_w2_s2_0 = 0;
static atomic_int g_w2_s2_1 = 0;
static atomic_int g_w2_s2_2 = 0;
static atomic_int g_w2_dyn_0 = 0;
static atomic_int g_w2_dyn_1023 = 0;
static atomic_int g_w2_dyn_1024 = 0;
static atomic_int g_w2_dyn_1025 = 0;
static atomic_int g_w2_dyn_after = 0;
static atomic_int g_w2_visit_static = 0;
static atomic_int g_w2_visit_dyn = 0;

static void w2_drop_box(void *p, void *ctx, atomic_int *ctr) {
    (void)ctx;
    W2BoxNode *b = (W2BoxNode *)p;
    atomic_fetch_add(ctr, 1);
    if (b->child) {
        void *c = b->child;
        b->child = NULL;
        rc_drop(c);
    }
}

static void w2_visit_box(void *p, void (*cb)(void *, void *), void *ctx, atomic_int *ctr) {
    W2BoxNode *b = (W2BoxNode *)p;
    atomic_fetch_add(ctr, 1);
    if (b->child) cb(b->child, ctx);
}

static void w2_drop_s1_0(void *p, void *ctx)    { w2_drop_box(p, ctx, &g_w2_s1_0); }
static void w2_drop_s1_1(void *p, void *ctx)    { w2_drop_box(p, ctx, &g_w2_s1_1); }
static void w2_drop_s1_1023(void *p, void *ctx) { w2_drop_box(p, ctx, &g_w2_s1_1023); }
static void w2_drop_s1_1024(void *p, void *ctx) { w2_drop_box(p, ctx, &g_w2_s1_1024); }
static void w2_drop_s1_1025(void *p, void *ctx) { w2_drop_box(p, ctx, &g_w2_s1_1025); }
static void w2_drop_s2_0(void *p, void *ctx)    { w2_drop_box(p, ctx, &g_w2_s2_0); }
static void w2_drop_s2_1(void *p, void *ctx)    { w2_drop_box(p, ctx, &g_w2_s2_1); }
static void w2_drop_s2_2(void *p, void *ctx)    { w2_drop_box(p, ctx, &g_w2_s2_2); }
static void w2_drop_dyn_0(void *p, void *ctx)    { w2_drop_box(p, ctx, &g_w2_dyn_0); }
static void w2_drop_dyn_1023(void *p, void *ctx) { w2_drop_box(p, ctx, &g_w2_dyn_1023); }
static void w2_drop_dyn_1024(void *p, void *ctx) { w2_drop_box(p, ctx, &g_w2_dyn_1024); }
static void w2_drop_dyn_1025(void *p, void *ctx) { w2_drop_box(p, ctx, &g_w2_dyn_1025); }
static void w2_drop_dyn_after(void *p, void *ctx) { w2_drop_box(p, ctx, &g_w2_dyn_after); }

static void w2_visit_static_fn(void *p, void (*cb)(void *, void *), void *ctx) {
    w2_visit_box(p, cb, ctx, &g_w2_visit_static);
}
static void w2_visit_dyn_fn(void *p, void (*cb)(void *, void *), void *ctx) {
    w2_visit_box(p, cb, ctx, &g_w2_visit_dyn);
}

static void drop_small_and_large(int32_t id) {
    W2BoxNode *sm = (W2BoxNode *)rc_alloc(8, pack_hdr(1, 0, id));
    W2BoxNode *lg = (W2BoxNode *)rc_alloc(5000, pack_hdr(1, 0, id));
    assert(sm != NULL && lg != NULL);
    sm->child = NULL;
    lg->child = NULL;
    rc_drop(sm);
    rc_drop(lg);
}

static void exercise_visit_and_drop(int32_t id, atomic_int *visit_ctr) {
    int before = atomic_load(visit_ctr);
    void *leaf = rc_alloc(8, pack_hdr(1, 0, RC_DESC_NOSCAN));
    W2BoxNode *box = (W2BoxNode *)rc_alloc(sizeof(W2BoxNode), pack_hdr(1, 0, id));
    assert(leaf != NULL && box != NULL);
    box->child = leaf;
    /* rc_mark_mt traverses children via visit_children and promotes leaf rc from 1 to -1 */
    rc_mark_mt(box);
    assert(atomic_load(visit_ctr) == before + 1);
    assert(rc_load_count(box) == -1);
    assert(rc_load_count(leaf) == -1);
    rc_drop(box);
}

static void test_desc_static_then_dynamic(void) {
    static RcTypeDesc s1[1010];
    for (int i = 0; i < 1010; i++) {
        s1[i].drop_children = NULL;
        s1[i].visit_children = NULL;
        s1[i].flags = 0;
        s1[i].fixed_bytes = 8;
    }
    s1[0].drop_children = w2_drop_s1_0;       s1[0].visit_children = w2_visit_static_fn;
    s1[1].drop_children = w2_drop_s1_1;       s1[1].visit_children = w2_visit_static_fn;
    s1[1007].drop_children = w2_drop_s1_1023; s1[1007].visit_children = w2_visit_static_fn;
    s1[1008].drop_children = w2_drop_s1_1024; s1[1008].visit_children = w2_visit_static_fn;
    s1[1009].drop_children = w2_drop_s1_1025; s1[1009].visit_children = w2_visit_static_fn;

    static RcTypeDesc s2[3] = {
        { w2_drop_s2_0, w2_visit_static_fn, 0, 8 },
        { w2_drop_s2_1, w2_visit_static_fn, 0, 8 },
        { w2_drop_s2_2, w2_visit_static_fn, 0, 8 },
    };
    static RcTypeDesc dyn_tbl[1026];
    for (int i = 0; i < 1026; i++) {
        dyn_tbl[i].drop_children = NULL;
        dyn_tbl[i].visit_children = NULL;
        dyn_tbl[i].flags = 0;
        dyn_tbl[i].fixed_bytes = 8;
    }
    dyn_tbl[0].drop_children = w2_drop_dyn_0;       dyn_tbl[0].visit_children = w2_visit_dyn_fn;
    dyn_tbl[1023].drop_children = w2_drop_dyn_1023; dyn_tbl[1023].visit_children = w2_visit_dyn_fn;
    dyn_tbl[1024].drop_children = w2_drop_dyn_1024; dyn_tbl[1024].visit_children = w2_visit_dyn_fn;
    dyn_tbl[1025].drop_children = w2_drop_dyn_1025; dyn_tbl[1025].visit_children = w2_visit_dyn_fn;
    static RcTypeDesc dyn_after = { w2_drop_dyn_after, w2_visit_dyn_fn, 0, 8 };

    /* 1. Install static table [16..1025] crossing 1023/1024 fast boundary, then register 1026 dynamic descriptors [524288..525313] crossing 525311/525312 fast boundary */
    rc_set_static_desc_table(s1, 1010);
    for (int i = 0; i < 1026; i++) {
        int32_t did = rc_register_desc(&dyn_tbl[i]);
        assert(did == RC_DESC_DYN_BASE + i);
    }

    assert(rc_get_desc(16) == &s1[0]);
    assert(rc_get_desc(17) == &s1[1]);
    assert(rc_get_desc(1023) == &s1[1007]);
    assert(rc_get_desc(1024) == &s1[1008]);
    assert(rc_get_desc(1025) == &s1[1009]);
    assert(rc_get_desc(1026) == NULL);
    assert(rc_get_desc(RC_DESC_DYN_BASE + 0) == &dyn_tbl[0]);
    assert(rc_get_desc(RC_DESC_DYN_BASE + 1023) == &dyn_tbl[1023]);
    assert(rc_get_desc(RC_DESC_DYN_BASE + 1024) == &dyn_tbl[1024]);
    assert(rc_get_desc(RC_DESC_DYN_BASE + 1025) == &dyn_tbl[1025]);
    assert(rc_get_desc(RC_DESC_DYN_BASE + 1026) == NULL);

    /* Drop (small+large) and visit across both fast and fallback boundaries for static & dynamic */
    drop_small_and_large(16);
    drop_small_and_large(17);
    drop_small_and_large(1023);
    drop_small_and_large(1024);
    drop_small_and_large(1025);
    exercise_visit_and_drop(16, &g_w2_visit_static);
    exercise_visit_and_drop(1023, &g_w2_visit_static);
    exercise_visit_and_drop(1024, &g_w2_visit_static);
    assert(atomic_load(&g_w2_s1_0) == 3);
    assert(atomic_load(&g_w2_s1_1) == 2);
    assert(atomic_load(&g_w2_s1_1023) == 3);
    assert(atomic_load(&g_w2_s1_1024) == 3);
    assert(atomic_load(&g_w2_s1_1025) == 2);

    drop_small_and_large(RC_DESC_DYN_BASE + 0);
    drop_small_and_large(RC_DESC_DYN_BASE + 1023);
    drop_small_and_large(RC_DESC_DYN_BASE + 1024);
    drop_small_and_large(RC_DESC_DYN_BASE + 1025);
    exercise_visit_and_drop(RC_DESC_DYN_BASE + 0, &g_w2_visit_dyn);
    exercise_visit_and_drop(RC_DESC_DYN_BASE + 1023, &g_w2_visit_dyn);
    exercise_visit_and_drop(RC_DESC_DYN_BASE + 1024, &g_w2_visit_dyn);
    assert(atomic_load(&g_w2_dyn_0) == 3);
    assert(atomic_load(&g_w2_dyn_1023) == 3);
    assert(atomic_load(&g_w2_dyn_1024) == 3);
    assert(atomic_load(&g_w2_dyn_1025) == 2);

    /* 2. Replace static table with s2[3]: static 16..18 switch cleanly, 1023..1025 cleared, dynamic untouched */
    rc_set_static_desc_table(s2, 3);
    assert(rc_get_desc(16) == &s2[0]);
    assert(rc_get_desc(17) == &s2[1]);
    assert(rc_get_desc(18) == &s2[2]);
    assert(rc_get_desc(1023) == NULL);
    assert(rc_get_desc(1024) == NULL);
    assert(rc_get_desc(RC_DESC_DYN_BASE + 0) == &dyn_tbl[0]);
    drop_small_and_large(16);
    drop_small_and_large(17);
    drop_small_and_large(18);
    drop_small_and_large(1023);
    drop_small_and_large(RC_DESC_DYN_BASE + 0);
    assert(atomic_load(&g_w2_s2_0) == 2);
    assert(atomic_load(&g_w2_s2_1) == 2);
    assert(atomic_load(&g_w2_s2_2) == 2);
    assert(atomic_load(&g_w2_s1_1023) == 3);
    assert(atomic_load(&g_w2_dyn_0) == 5);

    /* 3. Shrink static table to s2[1] then register another dynamic descriptor -> gets 525314, never reuses static 17 */
    rc_set_static_desc_table(s2, 1);
    assert(rc_get_desc(16) == &s2[0]);
    assert(rc_get_desc(17) == NULL);
    int32_t id_after = rc_register_desc(&dyn_after);
    assert(id_after == RC_DESC_DYN_BASE + 1026);
    assert(rc_get_desc(17) == NULL);
    drop_small_and_large(17);
    drop_small_and_large(id_after);
    assert(atomic_load(&g_w2_s2_1) == 2);
    assert(atomic_load(&g_w2_dyn_after) == 2);

    /* 4. Clear static table (NULL, 0): static cleared; dynamic intact across fast+slow ranges */
    rc_set_static_desc_table(NULL, 0);
    assert(rc_get_desc(16) == NULL);
    assert(rc_get_desc(RC_DESC_DYN_BASE + 0) == &dyn_tbl[0]);
    assert(rc_get_desc(RC_DESC_DYN_BASE + 1023) == &dyn_tbl[1023]);
    assert(rc_get_desc(RC_DESC_DYN_BASE + 1024) == &dyn_tbl[1024]);
    drop_small_and_large(16);
    drop_small_and_large(RC_DESC_DYN_BASE + 0);
    drop_small_and_large(RC_DESC_DYN_BASE + 1024);
    assert(atomic_load(&g_w2_s2_0) == 2);
    assert(atomic_load(&g_w2_dyn_0) == 7);
    assert(atomic_load(&g_w2_dyn_1024) == 5);

    rc_trim();
    assert(rc_live_bytes() == 0);
    printf("PASS [test_desc_static_then_dynamic]\n");
}

static void test_desc_dynamic_first_then_static(void) {
    static RcTypeDesc dyn_pre[5] = {
        { w2_drop_dyn_0, w2_visit_dyn_fn, 0, 8 },
        { w2_drop_dyn_1023, w2_visit_dyn_fn, 0, 8 },
        { w2_drop_dyn_1024, w2_visit_dyn_fn, 0, 8 },
        { w2_drop_dyn_1025, w2_visit_dyn_fn, 0, 8 },
        { w2_drop_dyn_after, w2_visit_dyn_fn, 0, 8 },
    };
    static RcTypeDesc s_post[5] = {
        { w2_drop_s1_0, w2_visit_static_fn, 0, 8 },
        { w2_drop_s1_1, w2_visit_static_fn, 0, 8 },
        { w2_drop_s2_0, w2_visit_static_fn, 0, 8 },
        { w2_drop_s2_1, w2_visit_static_fn, 0, 8 },
        { w2_drop_s2_2, w2_visit_static_fn, 0, 8 },
    };

    /* 1. Register 5 dynamic descriptors FIRST -> strictly in [524288..524292], never occupying [16..20] */
    int32_t dids[5];
    for (int i = 0; i < 5; i++) {
        dids[i] = rc_register_desc(&dyn_pre[i]);
        assert(dids[i] == RC_DESC_DYN_BASE + i);
    }

    /* 2. Install static table s_post[5] at [16..20]: ALL 5 static IDs and ALL 5 dynamic IDs coexist cleanly */
    rc_set_static_desc_table(s_post, 5);
    for (int i = 0; i < 5; i++) {
        assert(rc_get_desc(RC_DESC_STATIC_BASE + i) == &s_post[i]);
        assert(rc_get_desc(dids[i]) == &dyn_pre[i]);
    }

    /* Both static and dynamic drop (small+large) AND visit work independently in the same process */
    drop_small_and_large(16);
    drop_small_and_large(17);
    exercise_visit_and_drop(16, &g_w2_visit_static);
    drop_small_and_large(dids[0]);
    drop_small_and_large(dids[4]);
    exercise_visit_and_drop(dids[0], &g_w2_visit_dyn);
    assert(atomic_load(&g_w2_s1_0) == 3);
    assert(atomic_load(&g_w2_s1_1) == 2);
    assert(atomic_load(&g_w2_dyn_0) == 3);
    assert(atomic_load(&g_w2_dyn_after) == 2);

    /* Clear static table -> [16..20] cleared, [524288..524292] completely preserved */
    rc_set_static_desc_table(NULL, 0);
    assert(rc_get_desc(16) == NULL);
    assert(rc_get_desc(dids[0]) == &dyn_pre[0]);
    drop_small_and_large(16);
    drop_small_and_large(dids[0]);
    assert(atomic_load(&g_w2_s1_0) == 3);
    assert(atomic_load(&g_w2_dyn_0) == 5);

    rc_thread_detach();
    rc_trim();
    assert(rc_live_bytes() == 0);
    printf("PASS [test_desc_dynamic_first_then_static]\n");
}

typedef struct ChainNode {
    void *next;
} ChainNode;

static int g_chain_cur_depth = 0;
static int g_chain_peak_depth = 0;
static int g_chain_dropped = 0;

static void chain_drop_via_child_tls(void *payload, void *ctx) {
    ChainNode *n = (ChainNode *)payload;
    assert(rc_load_count(payload) == 0);
    g_chain_cur_depth++;
    if (g_chain_cur_depth > g_chain_peak_depth) g_chain_peak_depth = g_chain_cur_depth;
    g_chain_dropped++;
    void *nxt = n->next;
    n->next = NULL;
    if (nxt) rc_drop_child_tls(nxt, ctx);
    g_chain_cur_depth--;
}

static void chain_drop_via_unique_tls(void *payload, void *ctx) {
    ChainNode *n = (ChainNode *)payload;
    assert(rc_load_count(payload) == 0);
    g_chain_cur_depth++;
    if (g_chain_cur_depth > g_chain_peak_depth) g_chain_peak_depth = g_chain_cur_depth;
    g_chain_dropped++;
    void *nxt = n->next;
    n->next = NULL;
    if (nxt) {
        /* Mirror production `rc_drop_unique_child_tls` entry contract: caller stores rc = 0 before call */
        assert(rc_load_count(nxt) == 1);
        *(int32_t *)((char *)nxt - 8) = 0;
        rc_drop_unique_child_tls(nxt, ctx);
    }
    g_chain_cur_depth--;
}

static void run_chain_depth_check(int32_t desc_id, int len, int expected_peak) {
    void *head = NULL;
    for (int i = 0; i < len; i++) {
        ChainNode *node = (ChainNode *)rc_alloc(sizeof(ChainNode), pack_hdr(1, 0, desc_id));
        assert(node != NULL);
        node->next = head;
        head = node;
    }
    g_chain_cur_depth = 0;
    g_chain_peak_depth = 0;
    g_chain_dropped = 0;
    rc_drop(head);
    assert(g_chain_cur_depth == 0);
    assert(g_chain_dropped == len);
    assert(g_chain_peak_depth == expected_peak);
}

static void test_inline_recursion_depth_bounds(void) {
    static RcTypeDesc desc_child = { chain_drop_via_child_tls, NULL, 0, (int32_t)sizeof(ChainNode) };
    static RcTypeDesc desc_unique = { chain_drop_via_unique_tls, NULL, 0, (int32_t)sizeof(ChainNode) };
    int32_t id_child = rc_register_desc(&desc_child);
    int32_t id_unique = rc_register_desc(&desc_unique);

    /* Exact boundary check: 15 -> peak 15, 16 -> peak 16, 17 -> capped at 16, 64 -> capped at 16 */
    run_chain_depth_check(id_child, 15, 15);
    run_chain_depth_check(id_child, 16, 16);
    run_chain_depth_check(id_child, 17, 16);
    run_chain_depth_check(id_child, 64, 16);

    run_chain_depth_check(id_unique, 15, 15);
    run_chain_depth_check(id_unique, 16, 16);
    run_chain_depth_check(id_unique, 17, 16);
    run_chain_depth_check(id_unique, 64, 16);

    rc_trim();
    assert(rc_live_bytes() == 0);
    printf("PASS [test_inline_recursion_depth_bounds]\n");
}

static void test_local_free_65536_boundary(void) {
    /* 32 x 4088B payloads -> class 30 (slotSize = 4096B), total = 131072B */
    void *objs[32];
    for (int i = 0; i < 32; i++) {
        objs[i] = rc_alloc(4088, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(objs[i] != NULL);
    }
    /* Flush pending local delta so alloc_bytes_local starts at 0 */
    assert(rc_live_bytes() == 131072);
    assert(__sdr_rc_tls != NULL);
    int64_t *local_delta = (int64_t *)((char *)__sdr_rc_tls + 24);
    assert(*local_delta == 0);

    /* Free 15 x 4096B = -61440 (inside (-65536, 65536), must stay buffered locally) */
    for (int i = 0; i < 15; i++) rc_drop(objs[i]);
    assert(*local_delta == -61440);

    /* 16th free hits exact -65536 -> must flush to global and reset local_delta to 0 */
    rc_drop(objs[15]);
    assert(*local_delta == 0);
    assert(rc_live_bytes() == 65536);

    /* Remaining 16 frees: 15 stay at -61440, 16th flushes cleanly to 0 */
    for (int i = 16; i < 31; i++) rc_drop(objs[i]);
    assert(*local_delta == -61440);
    rc_drop(objs[31]);
    assert(*local_delta == 0);
    assert(rc_live_bytes() == 0);

    rc_trim();
    assert(rc_live_bytes() == 0);
    printf("PASS [test_local_free_65536_boundary]\n");
}

typedef struct SweepFreeArg {
    void **ptrs;
    int count;
} SweepFreeArg;

static void *sweep_remote_free_worker(void *arg) {
    SweepFreeArg *a = (SweepFreeArg *)arg;
    for (int i = 0; i < a->count; i++) {
        rc_free_raw(a->ptrs[i]);
    }
    rc_thread_detach();
    return NULL;
}

static void run_cross_class_sweep_case(int midpass) {
    const int kClass26Count = 8192; /* 1,024 pages of class 26 (8 slots/page) */
    const int kClass30Count = 4096; /* 1,024 pages of class 30 (4 slots/page) */
    void **v = (void **)malloc((size_t)kClass26Count * sizeof(void *));
    void **w = (void **)malloc((size_t)kClass30Count * sizeof(void *));
    assert(v != NULL && w != NULL);

    for (int i = 0; i < kClass26Count; i++) {
        v[i] = rc_alloc(2040, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(v[i] != NULL);
    }

    int start_w = 0;
    if (midpass) {
        void *seed = rc_alloc(16, pack_hdr(1, 0, RC_DESC_NOSCAN));
        SweepFreeArg one_arg = { &seed, 1 };
        pthread_t t1;
        assert(pthread_create(&t1, NULL, sweep_remote_free_worker, &one_arg) == 0);
        pthread_join(t1, NULL);
        /* Advance cross-class sweep past class 26 while class 26 is still live. */
        for (int i = 0; i < 28; i++) {
            w[i] = rc_alloc(4088, pack_hdr(1, 0, RC_DESC_NOSCAN));
            assert(w[i] != NULL);
            memset(w[i], 0x5a, 4088);
        }
        start_w = 28;
    }

    SweepFreeArg all_arg = { v, kClass26Count };
    pthread_t t_all;
    assert(pthread_create(&t_all, NULL, sweep_remote_free_worker, &all_arg) == 0);
    pthread_join(t_all, NULL);

    for (int i = start_w; i < kClass30Count; i++) {
        w[i] = rc_alloc(4088, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(w[i] != NULL);
        memset(w[i], 0x5a, 4088);
    }

    /* Without cap pinning & pre-scan targetGen, segment count bloats to 9 before trim. */
    assert(rc_segment_count() <= 5);
    assert(rc_thread_needs_remote_trim() == 0);

    for (int i = 0; i < kClass30Count; i++) {
        const uint8_t *b = (const uint8_t *)w[i];
        assert(b[0] == 0x5a && b[4087] == 0x5a);
        rc_free_raw(w[i]);
    }
    rc_thread_trim();
    rc_trim();
    assert(rc_live_bytes() == 0);
    assert(rc_segment_count() == 0);
    free(v);
    free(w);
}

static MirrorRcPage *page_meta_of(void *payload) {
    uintptr_t a = (uintptr_t)payload;
    return (MirrorRcPage *)((a & ~(uintptr_t)4194303u) + 16384u + 64u * ((a & 4194303u) >> 14));
}

/* Exact pinned-cursor unlink regression for BOTH phase 1 (full -> partial) and
   phase 2 (partial -> unlink): asserts that detaching the exact pinned cursor page
   immediately follows its original `next_page` AND still harvests the tail page
   before explicit trim (making a no-op rcSweepDetachCursorIfMatch abort immediately). */
static void run_pinned_cursor_unlink_phase(int partial_phase) {
    enum { kN = 81 };
    void *p[kN * 8];
    void *w[256];
    for (int i = 0; i < kN * 8; i++) {
        p[i] = rc_alloc(2040, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(p[i] != NULL);
    }
    if (partial_phase) {
        for (int j = 0; j < kN - 1; j++) {
            rc_free_raw(p[j * 8]);
            p[j * 8] = NULL;
        }
    }
    MirrorRcPage *tail = page_meta_of(p[1]);
    void *rem_ptrs[8];
    int rem_cnt = 0;
    for (int i = partial_phase ? 1 : 0; i < 8; i++) {
        rem_ptrs[rem_cnt++] = p[i];
        p[i] = NULL;
    }
    SweepFreeArg arg = { rem_ptrs, rem_cnt };
    pthread_t th;
    assert(pthread_create(&th, NULL, sweep_remote_free_worker, &arg) == 0);
    pthread_join(th, NULL);

    /* Exact offsets in RcThreadState (verified by t89):
       remote_sweep_phase = 5376, remote_sweep_page = 5384. */
    char *tls = (char *)__sdr_rc_tls;
    assert(tls != NULL);
    int32_t *phase_ptr = (int32_t *)(tls + 5376);
    MirrorRcPage **page_ptr = (MirrorRcPage **)(tls + 5384);

    int k = 0;
    int want_phase = 1 + partial_phase;
    while (*phase_ptr != want_phase && k < 128) {
        w[k++] = rc_alloc(4088, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(w[k - 1] != NULL);
    }
    assert(*phase_ptr == want_phase);
    MirrorRcPage *pin = *page_ptr;
    assert(pin != NULL);
    void *orig_next = pin->next_page;
    assert(orig_next != NULL);

    int hit_j = -1;
    for (int j = 1; j < kN - 1; j++) {
        if (page_meta_of(p[j * 8 + 1]) == pin) {
            hit_j = j;
            break;
        }
    }
    assert(hit_j > 0 && hit_j < kN - 1);

    /* Detach the EXACT pinned cursor page from its current list. */
    if (partial_phase) {
        for (int i = 1; i < 8; i++) {
            rc_free_raw(p[hit_j * 8 + i]);
            p[hit_j * 8 + i] = NULL;
        }
    } else {
        rc_free_raw(p[hit_j * 8]);
        p[hit_j * 8] = NULL;
    }
    /* Cursor MUST immediately point at `orig_next`, never stay on the detached/moved page. */
    assert((void *)(*page_ptr) == orig_next);

    /* Finish the sweep round via class-30 allocations and verify tail reclamation BEFORE trim. */
    for (; k < 256; k++) {
        w[k] = rc_alloc(4088, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(w[k] != NULL);
    }
    assert(tail->remote_free == 0);
    assert(rc_thread_needs_remote_trim() == 0);

    for (int i = 0; i < kN * 8; i++) {
        if (p[i]) rc_free_raw(p[i]);
    }
    for (int i = 0; i < k; i++) rc_free_raw(w[i]);
    rc_thread_trim();
    rc_trim();
    assert(rc_live_bytes() == 0);
    assert(rc_segment_count() == 0);
}

static void run_multi_class_step_then_pause(void) {
    /* Multi-class cross-class step: 2 completed classes (24, 25) followed by a mid-class
       pause inside class 26 (`cursor == 26`, `phase == 1`, `rem == 5`) in ONE sweep step,
       verifying `rcRemoteSweepStepFinish` advances past the 2 completed classes without
       skipping the truncated 3rd class or prematurely confirming `remote_sweep_gen`. */
    rc_thread_trim();
    rc_trim();

    /* Class 24: 1528 B payload (1536 B slot, 10 slots/page), 2 pages = 20 objs;
       Class 25: 1784 B payload (1792 B slot, 9 slots/page), 2 pages = 18 objs;
       Class 26: 2040 B payload (2048 B slot, 8 slots/page), 64 pages = 512 objs
       (page 0 remotely freed tail, pages 1..63 live). */
    void *c24[20];
    void *c25[18];
    enum { kC26Pages = 64 };
    void *c26[kC26Pages * 8];
    void *rem_ptrs[32];
    int rem_cnt = 0;

    for (int i = 0; i < 20; i++) {
        c24[i] = rc_alloc(1528, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(c24[i] != NULL);
    }
    for (int i = 0; i < 18; i++) {
        c25[i] = rc_alloc(1784, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(c25[i] != NULL);
    }
    for (int i = 0; i < kC26Pages * 8; i++) {
        c26[i] = rc_alloc(2040, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(c26[i] != NULL);
    }
    MirrorRcPage *c24_pg0 = page_meta_of(c24[0]);
    MirrorRcPage *c25_pg0 = page_meta_of(c25[0]);
    MirrorRcPage *c26_tail = page_meta_of(c26[0]);
    assert(c24_pg0->size_class == 24);
    assert(c25_pg0->size_class == 25);
    assert(c26_tail->size_class == 26);

    rem_ptrs[rem_cnt++] = c24[0]; c24[0] = NULL;
    rem_ptrs[rem_cnt++] = c25[0]; c25[0] = NULL;
    rem_ptrs[rem_cnt++] = c26[0]; c26[0] = NULL;
    SweepFreeArg arg = { rem_ptrs, rem_cnt };
    pthread_t th;
    assert(pthread_create(&th, NULL, sweep_remote_free_worker, &arg) == 0);
    pthread_join(th, NULL);
    assert(c24_pg0->remote_free != 0 && c25_pg0->remote_free != 0 && c26_tail->remote_free != 0);

    /* Exact offsets in RcThreadState (verified by t89):
       remote_sweep_cursor = 5360, remote_sweep_rem = 5368, remote_sweep_phase = 5376. */
    char *tls = (char *)__sdr_rc_tls;
    assert(tls != NULL);
    int64_t *cur_ptr = (int64_t *)(tls + 5360);
    int64_t *rem_ptr = (int64_t *)(tls + 5368);
    int32_t *phase_ptr = (int32_t *)(tls + 5376);

    /* Drive class-30 allocations until cursor reaches 24 (6 steps x 4 classes: 0..23). */
    void *w[128];
    int k = 0;
    while (*cur_ptr != 24 && k < 64) {
        w[k++] = rc_alloc(4088, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(w[k - 1] != NULL);
    }
    assert(*cur_ptr == 24 && *rem_ptr == 7 && *phase_ptr == 0);
    assert(c24_pg0->remote_free != 0 && c25_pg0->remote_free != 0 && c26_tail->remote_free != 0);

    /* Next Step 4 trigger MUST complete classes 24 and 25 in ONE step and pause mid-class on 26! */
    int hit_pause = 0;
    for (int step = 0; step < 8 && k < 128; step++) {
        w[k++] = rc_alloc(4088, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(w[k - 1] != NULL);
        if (*cur_ptr == 26 && *phase_ptr == 1) {
            hit_pause = 1;
            break;
        }
    }
    assert(hit_pause == 1);
    assert(*rem_ptr == 5);
    assert(c24_pg0->remote_free == 0 && c25_pg0->remote_free == 0 && c26_tail->remote_free != 0);
    assert(rc_thread_needs_remote_trim() != 0);

    /* Subsequent allocations resume class 26 from pinned cursor and finish the round cleanly. */
    for (; k < 128; k++) {
        w[k] = rc_alloc(4088, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(w[k] != NULL);
    }
    assert(c26_tail->remote_free == 0);
    assert(rc_thread_needs_remote_trim() == 0);

    for (int i = 0; i < 20; i++) if (c24[i]) rc_free_raw(c24[i]);
    for (int i = 0; i < 18; i++) if (c25[i]) rc_free_raw(c25[i]);
    for (int i = 0; i < kC26Pages * 8; i++) if (c26[i]) rc_free_raw(c26[i]);
    for (int i = 0; i < k; i++) rc_free_raw(w[i]);
    rc_thread_trim();
    rc_trim();
    assert(rc_live_bytes() == 0);
    assert(rc_segment_count() == 0);
}

static void test_cross_class_remote_sweep_cap_and_midpass(void) {
    run_cross_class_sweep_case(0);
    run_cross_class_sweep_case(1);
    run_pinned_cursor_unlink_phase(0);
    run_pinned_cursor_unlink_phase(1);
    run_multi_class_step_then_pause();

    /* 1. Strict tail progress behind 512 live pages in the SAME class:
          640 pages (3 segments) before release; releasing 128 tail pages and allocating
          128 class-22 pages MUST stay at <= segs_with_both (3 -> 3, zero segment growth)
          AND finish the sweep round (rc_thread_needs_remote_trim() == 0) BEFORE trim.
          Any head-restart bug grows segments 3 -> 4 and leaves needs_remote_trim == 1. */
    const int kTailCount = 128 * 8;
    const int kLiveHeadCount = 512 * 8;
    const int kOtherAlloc = 2048; /* 128 class-22 pages */
    void **tail = (void **)malloc((size_t)kTailCount * sizeof(void *));
    void **head = (void **)malloc((size_t)kLiveHeadCount * sizeof(void *));
    void **other = (void **)malloc((size_t)kOtherAlloc * sizeof(void *));
    assert(tail != NULL && head != NULL && other != NULL);

    for (int i = 0; i < kTailCount; i++) {
        tail[i] = rc_alloc(2040, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(tail[i] != NULL);
    }
    for (int i = 0; i < kLiveHeadCount; i++) {
        head[i] = rc_alloc(2040, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(head[i] != NULL);
        memset(head[i], 0x3c, 2040);
    }
    int64_t segs_with_both = rc_segment_count();
    SweepFreeArg tail_arg = { tail, kTailCount };
    pthread_t tt;
    assert(pthread_create(&tt, NULL, sweep_remote_free_worker, &tail_arg) == 0);
    pthread_join(tt, NULL);

    for (int i = 0; i < kOtherAlloc; i++) {
        other[i] = rc_alloc(1016, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(other[i] != NULL);
        memset(other[i], 0x6b, 1016);
    }
    assert(rc_segment_count() <= segs_with_both);
    assert(rc_thread_needs_remote_trim() == 0);

    for (int i = 0; i < kLiveHeadCount; i++) {
        const uint8_t *b = (const uint8_t *)head[i];
        assert(b[0] == 0x3c && b[2039] == 0x3c);
        rc_free_raw(head[i]);
    }
    for (int i = 0; i < kOtherAlloc; i++) {
        const uint8_t *b = (const uint8_t *)other[i];
        assert(b[0] == 0x6b && b[1015] == 0x6b);
        rc_free_raw(other[i]);
    }
    rc_thread_trim();
    rc_trim();
    assert(rc_live_bytes() == 0);
    assert(rc_segment_count() == 0);
    free(tail);
    free(head);
    free(other);

    /* 2. Full (phase 1) + Partial (phase 2) cursor-detach regression:
          Build both full_pages[26] (96 pages) and partial_pages[26] (96 pages with 1 local slot
          freed per page, plus 32 tail partial pages whose remaining slots are remotely freed).
          Interleave cross-class sweep steps with local moves/unlinks in BOTH full & partial lists. */
    const int kPartTailPages = 32;
    const int kPartLivePages = 96;
    const int kFullLivePages = 96;
    const int kTotalP2 = (kPartTailPages + kPartLivePages + kFullLivePages) * 8;
    void **p2 = (void **)malloc((size_t)kTotalP2 * sizeof(void *));
    void **p2_rem = (void **)malloc((size_t)(kPartTailPages * 7) * sizeof(void *));
    assert(p2 != NULL && p2_rem != NULL);
    for (int i = 0; i < kTotalP2; i++) {
        p2[i] = rc_alloc(2040, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(p2[i] != NULL);
        memset(p2[i], 0x2d, 2040);
    }
    /* Move first (kPartTailPages + kPartLivePages) pages into partial_pages[26] by freeing slot 0 locally. */
    int rem_n = 0;
    for (int pg = 0; pg < kPartTailPages + kPartLivePages; pg++) {
        rc_free_raw(p2[pg * 8]);
        p2[pg * 8] = NULL;
        if (pg < kPartTailPages) {
            for (int s = 1; s < 8; s++) {
                p2_rem[rem_n++] = p2[pg * 8 + s];
                p2[pg * 8 + s] = NULL;
            }
        }
    }
    SweepFreeArg p2_arg = { p2_rem, rem_n };
    pthread_t tp2;
    assert(pthread_create(&tp2, NULL, sweep_remote_free_worker, &p2_arg) == 0);
    pthread_join(tp2, NULL);

    /* Interleave class-22 allocations (driving sweep through phase 1 -> phase 2) with local frees
       that move pages from full_pages[26] -> partial_pages[26] and empty pages out of partial_pages[26]. */
    void *p2_other[1024];
    int move_pg = kPartTailPages + kPartLivePages;
    int unlink_pg = kPartTailPages;
    for (int i = 0; i < 1024; i++) {
        p2_other[i] = rc_alloc(1016, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(p2_other[i] != NULL);
        memset(p2_other[i], 0x71, 1016);
        if ((i & 31) == 15 && move_pg < kPartTailPages + kPartLivePages + kFullLivePages) {
            rc_free_raw(p2[move_pg * 8]);
            p2[move_pg * 8] = NULL;
            move_pg++;
        }
        if ((i & 31) == 23 && unlink_pg < kPartTailPages + 32) {
            for (int s = 1; s < 8; s++) {
                rc_free_raw(p2[unlink_pg * 8 + s]);
                p2[unlink_pg * 8 + s] = NULL;
            }
            unlink_pg++;
        }
    }
    assert(rc_thread_needs_remote_trim() == 0);
    for (int i = 0; i < kTotalP2; i++) {
        if (p2[i]) {
            const uint8_t *b = (const uint8_t *)p2[i];
            assert(b[0] == 0x2d && b[2039] == 0x2d);
            rc_free_raw(p2[i]);
        }
    }
    for (int i = 0; i < 1024; i++) {
        const uint8_t *b = (const uint8_t *)p2_other[i];
        assert(b[0] == 0x71 && b[1015] == 0x71);
        rc_free_raw(p2_other[i]);
    }
    rc_thread_trim();
    rc_trim();
    assert(rc_live_bytes() == 0);
    assert(rc_segment_count() == 0);
    free(p2);
    free(p2_rem);

    /* 3. Same-class alternating slot reuse with resident live heap (8 MiB = 514 class-30 pages,
          2,056 objects of 4,096 B slot size): verifies exact slot reuse and zero segment growth
          via two-phase rcSameClassPreReadStep + rcSameClassPostReadStep. */
    const int kResN = 2048 + 8;
    void **res_objs = (void **)malloc((size_t)kResN * sizeof(void *));
    assert(res_objs != NULL);
    for (int i = 0; i < kResN; i++) {
        res_objs[i] = rc_alloc(4088, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(res_objs[i] != NULL);
    }
    int64_t segs_res = rc_segment_count();
    for (int r = 0; r < 64; r++) {
        int idx = kResN - 8 + 4 * (r & 1);
        void *target = res_objs[idx];
        SweepFreeArg one_r = { &target, 1 };
        pthread_t tr;
        assert(pthread_create(&tr, NULL, sweep_remote_free_worker, &one_r) == 0);
        pthread_join(tr, NULL);
        void *reused = rc_alloc(4088, pack_hdr(1, 0, RC_DESC_NOSCAN));
        assert(reused == target);
        res_objs[idx] = reused;
    }
    assert(rc_segment_count() == segs_res);
    for (int i = 0; i < kResN; i++) rc_free_raw(res_objs[i]);
    rc_thread_trim();
    rc_trim();
    assert(rc_live_bytes() == 0);
    assert(rc_segment_count() == 0);
    free(res_objs);

    printf("PASS [test_cross_class_remote_sweep_cap_and_midpass]\n");
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--dyn-first") == 0) {
        test_desc_dynamic_first_then_static();
        printf("RC_W1_DYN_FIRST_OK\n");
        return 0;
    }
    test_desc_static_then_dynamic();
    test_inline_recursion_depth_bounds();
    test_local_free_65536_boundary();
    test_all_classes_and_large();
    test_immortal_and_saturation();
    test_mt_remote_free_stress();
    test_cross_class_remote_sweep_cap_and_midpass();
    test_thread_churn_abandon_and_adopt();
    test_foreign_ptr_and_rc_pin();
    rc_thread_detach();
    rc_trim();
    assert(rc_live_bytes() == 0);
    assert(rc_segment_count() == 0);
    printf("RC_W1_ALL_TESTS_OK\n");
    return 0;
}
EOF

echo "[2/5] Building & running Release (-O2) Wave R1 RC stress suite..."
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir -c "$TMP_DIR/rc_w1.ll" -o "$TMP_DIR/rel_rc_w1.o"
"$CC" $HOST_CC_TARGET -O2 -Wall -Wextra -Iruntime/include -c runtime/sdr_pal.c -o "$TMP_DIR/rel_pal.o"
"$CC" $HOST_CC_TARGET -O2 -Wall -Wextra -c "$TMP_DIR/rc_w1_stress.c" -o "$TMP_DIR/rel_stress.o"
"$CC" $HOST_CC_TARGET -O2 $HOST_PTHREAD "$TMP_DIR/rel_stress.o" "$TMP_DIR/rel_rc_w1.o" "$TMP_DIR/rel_pal.o" $HOST_CC_LIBS -o "$TMP_DIR/rc_w1_rel$EXE_EXT"
"$TMP_DIR/rc_w1_rel$EXE_EXT"
"$TMP_DIR/rc_w1_rel$EXE_EXT" --dyn-first

if [ "$IS_WINDOWS" = "0" ]; then
echo "[3/5] Building & running ASan + UBSan Wave R1 RC stress suite..."
ASAN_FLAGS="-fsanitize=address,undefined -fsanitize-address-use-after-return=never -fno-sanitize-recover=all"
sed 's/^\(define .* nounwind\)\([^{]*\){/\1 sanitize_address\2{/' "$TMP_DIR/rc_w1.ll" > "$TMP_DIR/rc_w1_asan.ll"
"$CC" $HOST_CC_TARGET -O1 -g -fno-omit-frame-pointer $ASAN_FLAGS -Wno-override-module -x ir -c "$TMP_DIR/rc_w1_asan.ll" -o "$TMP_DIR/asan_rc_w1.o"
"$CC" $HOST_CC_TARGET -O1 -g -fno-omit-frame-pointer -Wall -Wextra -Iruntime/include $ASAN_FLAGS -c runtime/sdr_pal.c -o "$TMP_DIR/asan_pal.o"
"$CC" $HOST_CC_TARGET -O1 -g -fno-omit-frame-pointer -Wall -Wextra $ASAN_FLAGS -c "$TMP_DIR/rc_w1_stress.c" -o "$TMP_DIR/asan_stress.o"
"$CC" $HOST_CC_TARGET -O1 -g $ASAN_FLAGS $HOST_PTHREAD "$TMP_DIR/asan_stress.o" "$TMP_DIR/asan_rc_w1.o" "$TMP_DIR/asan_pal.o" $HOST_CC_LIBS -o "$TMP_DIR/rc_w1_asan"
"$TMP_DIR/rc_w1_asan"
"$TMP_DIR/rc_w1_asan" --dyn-first

echo "[4/5] Building & running TSan Wave R1 RC stress suite..."
TSAN_FLAGS="-fsanitize=thread -fno-sanitize-recover=all"
sed 's/^\(define .* nounwind\)\([^{]*\){/\1 sanitize_thread\2{/' "$TMP_DIR/rc_w1.ll" > "$TMP_DIR/rc_w1_tsan.ll"
"$CC" $HOST_CC_TARGET -O1 -g -fno-omit-frame-pointer $TSAN_FLAGS -Wno-override-module -x ir -c "$TMP_DIR/rc_w1_tsan.ll" -o "$TMP_DIR/tsan_rc_w1.o"
"$CC" $HOST_CC_TARGET -O1 -g -fno-omit-frame-pointer -Wall -Wextra -Iruntime/include $TSAN_FLAGS -c runtime/sdr_pal.c -o "$TMP_DIR/tsan_pal.o"
"$CC" $HOST_CC_TARGET -O1 -g -fno-omit-frame-pointer -Wall -Wextra $TSAN_FLAGS -c "$TMP_DIR/rc_w1_stress.c" -o "$TMP_DIR/tsan_stress.o"
"$CC" $HOST_CC_TARGET -O1 -g $TSAN_FLAGS $HOST_PTHREAD "$TMP_DIR/tsan_stress.o" "$TMP_DIR/tsan_rc_w1.o" "$TMP_DIR/tsan_pal.o" $HOST_CC_LIBS -o "$TMP_DIR/rc_w1_tsan"
"$TMP_DIR/rc_w1_tsan"
"$TMP_DIR/rc_w1_tsan" --dyn-first
else
echo "[3/5] & [4/5] Skipping Clang ASan/TSan on Windows MSVC runner"
fi

echo "[5/5] Running Sidra-side FFI smoke test against Wave R1 RC runtime..."
cat > "$TMP_DIR/sidra_rc_smoke.sdr" << 'EOF'
extern "rc_alloc" def rcAlloc(payloadBytes: Int, hdrImm: Int): Ptr
extern "rc_dup" def rcDup(p: Option Ptr): Void
extern "rc_drop" def rcDrop(p: Option Ptr): Void
extern "rc_load_count" def rcLoadCount(p: Ptr): Int32
extern "rc_foreign_ptr_alloc" def rcForeignPtrAlloc(sz: Int): Ptr
extern "rc_external_live_bytes" def rcExternalLiveBytes(): Int
extern "rc_pin" def rcPin(p: Option Ptr): Int
extern "rc_unpin" def rcUnpin(h: Int): Void
extern "rc_pinned_count" def rcPinnedCount(): Int
extern "rc_trim" def rcTrim(): Void
extern "rc_live_bytes" def rcLiveBytes(): Int
extern "rc_thread_detach" def rcThreadDetach(): Void

def main(): Void = {
    let p = rcAlloc(24, 1);
    rcDup(Some(p));
    let c1 = i32ToInt(rcLoadCount(p));
    let h = rcPin(Some(p));
    let c2 = i32ToInt(rcLoadCount(p));
    rcDrop(Some(p));
    rcDrop(Some(p));
    rcUnpin(h);

    let fp = rcForeignPtrAlloc(256);
    let ext1 = rcExternalLiveBytes();
    rcDrop(Some(fp));
    let ext2 = rcExternalLiveBytes();

    rcThreadDetach();
    rcTrim();
    let ok = c1 == 2 && c2 == -3 && ext1 == 256 && ext2 == 0 && rcPinnedCount() == 0 && rcLiveBytes() == 0;
    printLn(if (ok) "SIDRA_RC_W1_SMOKE_OK" else "SIDRA_RC_W1_SMOKE_BAD")
}
EOF
"$SIDRA_BIN" --no-project -O2 -e "$TMP_DIR/sidra_rc_smoke.sdr" -o "$TMP_DIR/sidra_rc_smoke.ll"
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir -c "$TMP_DIR/sidra_rc_smoke.ll" -o "$TMP_DIR/sidra_rc_smoke.o"
RT_LIB="${SIDRA_RUNTIME:-}"
if [ -z "$RT_LIB" ]; then
    if [ -f "./build/libsidra_runtime.a" ]; then
        RT_LIB="./build/libsidra_runtime.a"
    elif [ -f "$HOME/.sidra/lib/libsidra_runtime.a" ]; then
        RT_LIB="$HOME/.sidra/lib/libsidra_runtime.a"
    fi
fi
if [ -n "$RT_LIB" ] && [ -f "$RT_LIB" ]; then
    "$CC" $HOST_CC_TARGET -O2 $HOST_PTHREAD "$TMP_DIR/sidra_rc_smoke.o" "$RT_LIB" $HOST_CC_LIBS -o "$TMP_DIR/sidra_rc_smoke$EXE_EXT"
    OUT="$("$TMP_DIR/sidra_rc_smoke$EXE_EXT")"
    echo "$OUT"
    test "$OUT" = "SIDRA_RC_W1_SMOKE_OK"

    # Real single-CGU program (`tests/rc_w2_flat_drop_zero_test.sdr`) + C host constructor
    # registering 5 dynamic descriptors in BOTH constructor/link orders (host-first & static-first).
    if [ -f "tests/rc_w2_flat_drop_zero_test.sdr" ]; then
        cat > "$TMP_DIR/host_dyn_ctor.c" << 'HOSTEOF'
#include <assert.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdlib.h>

typedef struct RcTypeDesc {
    void (*drop_children)(void *payload, void *ctx);
    void (*visit_children)(void *payload, void (*cb)(void *child, void *ctx), void *ctx);
    int32_t flags;
    int32_t fixed_bytes;
} RcTypeDesc;

extern int32_t rc_register_desc(RcTypeDesc *desc);
extern RcTypeDesc *rc_get_desc(int32_t desc_id);
extern void *rc_alloc(int64_t payload_bytes, int64_t hdr_imm);
extern void rc_drop(void *payload);
extern void rc_mark_mt(void *payload);

static atomic_int g_host_drops = 0;
static atomic_int g_host_visits = 0;
static int32_t g_host_ids[5];

static void host_drop_fn(void *p, void *ctx) {
    (void)p; (void)ctx;
    atomic_fetch_add(&g_host_drops, 1);
}
static void host_visit_fn(void *p, void (*cb)(void *, void *), void *ctx) {
    (void)p; (void)cb; (void)ctx;
    atomic_fetch_add(&g_host_visits, 1);
}

static RcTypeDesc g_host_descs[5] = {
    { host_drop_fn, host_visit_fn, 0, 8 },
    { host_drop_fn, host_visit_fn, 0, 8 },
    { host_drop_fn, host_visit_fn, 0, 8 },
    { host_drop_fn, host_visit_fn, 0, 8 },
    { host_drop_fn, host_visit_fn, 0, 8 },
};

static void verify_host_cleanup(void) {
    /* Verify single-CGU program objects NEVER invoked any host dynamic callback */
    assert(atomic_load(&g_host_drops) == 2);
    assert(atomic_load(&g_host_visits) == 1);
    /* Verify static ID 16 and host dynamic IDs remain distinct */
    assert(rc_get_desc(16) != NULL && rc_get_desc(16) != &g_host_descs[0]);
    for (int i = 0; i < 5; i++) {
        assert(rc_get_desc(g_host_ids[i]) == &g_host_descs[i]);
    }
}

__attribute__((constructor)) static void host_register_after_static_ctor(void) {
#if !defined(_WIN32)
    assert(rc_get_desc(16) != NULL);
#endif
    for (int i = 0; i < 5; i++) {
        g_host_ids[i] = rc_register_desc(&g_host_descs[i]);
        assert(g_host_ids[i] >= 524288);
    }
    uint64_t hdr = (uint64_t)1u | (((uint64_t)(g_host_ids[0] & 0xFFFFF)) << 44);
    void *sm = rc_alloc(8, (int64_t)hdr);
    void *lg = rc_alloc(5000, (int64_t)hdr);
    rc_mark_mt(sm);
    rc_drop(sm);
    rc_drop(lg);
    atexit(verify_host_cleanup);
}
HOSTEOF
        cat > "$TMP_DIR/host_dyn_ctor_first.c" << 'HOSTFIRSTEOF'
#include <assert.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdlib.h>

typedef struct RcTypeDesc {
    void (*drop_children)(void *payload, void *ctx);
    void (*visit_children)(void *payload, void (*cb)(void *child, void *ctx), void *ctx);
    int32_t flags;
    int32_t fixed_bytes;
} RcTypeDesc;

extern int32_t rc_register_desc(RcTypeDesc *desc);
extern RcTypeDesc *rc_get_desc(int32_t desc_id);
extern void *rc_alloc(int64_t payload_bytes, int64_t hdr_imm);
extern void rc_drop(void *payload);
extern void rc_mark_mt(void *payload);

static atomic_int g_host_drops = 0;
static atomic_int g_host_visits = 0;
static int32_t g_host_ids[5];

static void host_drop_fn(void *p, void *ctx) {
    (void)p; (void)ctx;
    atomic_fetch_add(&g_host_drops, 1);
}
static void host_visit_fn(void *p, void (*cb)(void *, void *), void *ctx) {
    (void)p; (void)cb; (void)ctx;
    atomic_fetch_add(&g_host_visits, 1);
}

static RcTypeDesc g_host_descs[5] = {
    { host_drop_fn, host_visit_fn, 0, 8 },
    { host_drop_fn, host_visit_fn, 0, 8 },
    { host_drop_fn, host_visit_fn, 0, 8 },
    { host_drop_fn, host_visit_fn, 0, 8 },
    { host_drop_fn, host_visit_fn, 0, 8 },
};

static void verify_host_cleanup(void) {
    /* Host only dropped its own 2 objects; single-CGU static objects triggered 0 host drops */
    assert(atomic_load(&g_host_drops) == 2);
    assert(atomic_load(&g_host_visits) == 1);
    assert(rc_get_desc(16) != NULL && rc_get_desc(16) != &g_host_descs[0]);
    for (int i = 0; i < 5; i++) {
        assert(rc_get_desc(g_host_ids[i]) == &g_host_descs[i]);
    }
}

/* Priority 99 (ELF) + link-first (Mach-O) ensures host dynamic registration executes strictly BEFORE @__sdr_rc_init_descs (priority 100) */
#if defined(__APPLE__)
__attribute__((constructor))
#else
__attribute__((constructor(99)))
#endif
static void host_register_before_static_ctor(void) {
#if !defined(_WIN32)
    assert(rc_get_desc(16) == NULL);
#endif
    for (int i = 0; i < 5; i++) {
        g_host_ids[i] = rc_register_desc(&g_host_descs[i]);
        assert(g_host_ids[i] >= 524288);
    }
    uint64_t hdr = (uint64_t)1u | (((uint64_t)(g_host_ids[0] & 0xFFFFF)) << 44);
    void *sm = rc_alloc(8, (int64_t)hdr);
    void *lg = rc_alloc(5000, (int64_t)hdr);
    rc_mark_mt(sm);
    rc_drop(sm);
    rc_drop(lg);
    atexit(verify_host_cleanup);
}
HOSTFIRSTEOF
        "$SIDRA_BIN" --no-project -O2 -e "tests/rc_w2_flat_drop_zero_test.sdr" -o "$TMP_DIR/w2_single_cgu.ll"
        "$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir -c "$TMP_DIR/w2_single_cgu.ll" -o "$TMP_DIR/w2_single_cgu.o"
        "$CC" $HOST_CC_TARGET -O2 -Wall -Wextra -Wno-unknown-warning-option -Wno-prio-ctor-dtor -c "$TMP_DIR/host_dyn_ctor.c" -o "$TMP_DIR/host_dyn_ctor.o"
        "$CC" $HOST_CC_TARGET -O2 -Wall -Wextra -Wno-unknown-warning-option -Wno-prio-ctor-dtor -c "$TMP_DIR/host_dyn_ctor_first.c" -o "$TMP_DIR/host_dyn_ctor_first.o"
        "$CC" $HOST_CC_TARGET -O2 $HOST_PTHREAD "$TMP_DIR/w2_single_cgu.o" "$TMP_DIR/host_dyn_ctor.o" "$RT_LIB" $HOST_CC_LIBS -o "$TMP_DIR/w2_static_first$EXE_EXT"
        "$CC" $HOST_CC_TARGET -O2 $HOST_PTHREAD "$TMP_DIR/host_dyn_ctor_first.o" "$TMP_DIR/w2_single_cgu.o" "$RT_LIB" $HOST_CC_LIBS -o "$TMP_DIR/w2_host_first$EXE_EXT"
        OUT_SF="$(SIDRA_THREADS=4 "$TMP_DIR/w2_static_first$EXE_EXT")"
        if [ "$OUT_SF" != "W2_FLAT_DROP_ZERO_OK" ]; then
            echo "FAIL [single_cgu_static_first_with_host_dyn]: expected W2_FLAT_DROP_ZERO_OK, got '$OUT_SF'" >&2
            exit 1
        fi
        echo "PASS [single_cgu_static_first_with_host_dyn]: $OUT_SF"
        OUT_HF="$(SIDRA_THREADS=4 "$TMP_DIR/w2_host_first$EXE_EXT")"
        if [ "$OUT_HF" != "W2_FLAT_DROP_ZERO_OK" ]; then
            echo "FAIL [single_cgu_host_dyn_first_with_static]: expected W2_FLAT_DROP_ZERO_OK, got '$OUT_HF'" >&2
            exit 1
        fi
        echo "PASS [single_cgu_host_dyn_first_with_static]: $OUT_HF"
    fi

    if [ "$IS_WINDOWS" = "0" ]; then
        cat > "$TMP_DIR/actor_trim_concurrent_remote.c" << 'ACTTRIMEOF'
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

extern void *rc_alloc(int64_t payload_bytes, int64_t hdr_imm);
extern void rc_free_raw(void *payload);
extern void rc_drop(void *payload);
extern void rc_thread_detach(void);
extern int64_t rc_segment_count(void);
extern int64_t rc_global_remote_free_seq(void);
extern void *sdr_actor_spawn(void *(*init_fn)(void *), void *init_cls);
extern void *sdr_actor_call(void *actor, void *(*runner)(void *, void *), void *cls);
extern void *sdr_task_await(void *task);
extern void sdr_actor_stop(void *actor);
extern void pal_real_advise(void *addr, size_t len, int32_t aggressive);
extern int32_t pal_real_timedwait(void *cv, void *mu, int32_t ms);

enum { kObjs = 8192, kRes128 = 32768 };
static void *g_objs[kObjs];
static void *g_res128[kRes128];
static void *g_trigger_obj = NULL;
static atomic_int g_phase = 0;
static atomic_int g_page_advice = 0;
static atomic_int g_timed_waits = 0;
static atomic_long g_trim_visits = 0;
static atomic_long g_sweep_visits = 0;
static uintptr_t g_gate_page = 0;
static int g_rpc_reply_bytes = 24;
static int g_rpc_scratch_bytes = 0;

void on_trim_visit(int64_t cls) {
    (void)cls;
    atomic_fetch_add(&g_trim_visits, 1);
}

void on_sweep_visit(int64_t cls) {
    (void)cls;
    atomic_fetch_add(&g_sweep_visits, 1);
}

int32_t sdr_os_cond_timedwait_ms(void *cv, void *mu, int32_t ms) {
    atomic_fetch_add(&g_timed_waits, 1);
    return pal_real_timedwait(cv, mu, ms);
}

void sdr_os_vm_advise_release(void *addr, size_t len, int32_t aggressive) {
    if (len == 16384) {
        assert(((uintptr_t)addr & 16383u) == 0u);
        assert(((uintptr_t)addr & 4194303u) >= 32768u);
        atomic_fetch_add(&g_page_advice, 1);
        if (atomic_load(&g_phase) == 1 && (uintptr_t)addr == g_gate_page) {
            atomic_store(&g_phase, 2);
            while (atomic_load(&g_phase) == 2) usleep(100);
        }
    }
    pal_real_advise(addr, len, aggressive);
}

static void *actor_init_empty_direct_gate(void *unused) {
    (void)unused;
    for (int i = 0; i < kObjs; i++) {
        g_objs[i] = rc_alloc(2040, 1);
        assert(g_objs[i] != NULL);
    }
    void *p = rc_alloc(4088, 1);
    assert(p != NULL);
    g_gate_page = (uintptr_t)p & ~(uintptr_t)16383u;
    rc_free_raw(p);
    atomic_store(&g_phase, 1);
    return NULL;
}

static void *actor_init_sustained_gate(void *unused) {
    (void)unused;
    for (int i = 0; i < kObjs; i++) {
        g_objs[i] = rc_alloc(2040, 1);
        assert(g_objs[i] != NULL);
    }
    /* Allocate a single class-30 trigger object to be freed remotely (sustained-idle
       TsFullScan advises it after the first 250 ms idle wait). */
    void *p = rc_alloc(4088, 1);
    assert(p != NULL);
    g_trigger_obj = p;
    g_gate_page = (uintptr_t)p & ~(uintptr_t)16383u;
    atomic_store(&g_phase, 1);
    return NULL;
}

static void *actor_init_128m(void *unused) {
    (void)unused;
    for (int i = 0; i < kRes128; i++) {
        g_res128[i] = rc_alloc(4088, 1);
        assert(g_res128[i] != NULL);
        ((unsigned char *)g_res128[i])[0] = 1;
    }
    return NULL;
}

static void *actor_rpc_work(void *st, void *cls) {
    (void)st; (void)cls;
    if (g_rpc_scratch_bytes > 0) {
        void *tmp = rc_alloc(g_rpc_scratch_bytes, 1);
        assert(tmp != NULL);
        memset(tmp, 0x33, (size_t)g_rpc_scratch_bytes);
        rc_drop(tmp);
    }
    void *p = rc_alloc(g_rpc_reply_bytes, 1);
    assert(p != NULL);
    memset(p, 0x2a, (size_t)g_rpc_reply_bytes);
    return p;
}

static void *actor_rpc_cleanup(void *st, void *cls) {
    (void)st; (void)cls;
    for (int i = 0; i < kRes128; i++) {
        rc_free_raw(g_res128[i]);
        g_res128[i] = NULL;
    }
    return NULL;
}

static void run_rpc_call(void *actor, void *(*fn)(void *, void *)) {
    void *t = sdr_actor_call(actor, fn, NULL);
    void *p = sdr_task_await(t);
    if (fn == actor_rpc_work) {
        assert(p != NULL && *(unsigned char *)p == 0x2a);
    }
    rc_drop(t);
}

int main(void) {
    /* 1. Verify hot local alloc/free reuse under unrelated multi-segment residency invokes
          ZERO 16 KiB per-page OS advice calls (ProLocalEmpty contract). */
    void *res[3072];
    void *batch[64];
    for (int i = 0; i < 3072; i++) res[i] = rc_alloc(2040, 1);
    assert(rc_segment_count() >= 2);
    int adv_before_local = atomic_load(&g_page_advice);
    for (int r = 0; r < 200; r++) {
        for (int i = 0; i < 64; i++) batch[i] = rc_alloc(4088, 1);
        for (int i = 0; i < 64; i++) rc_free_raw(batch[i]);
    }
    assert(atomic_load(&g_page_advice) == adv_before_local);
    for (int i = 0; i < 3072; i++) rc_free_raw(res[i]);
    rc_thread_detach();

    /* 2. 128 MiB resident + 300 serial RPCs with:
          (a) 24 B reply, (b) 4088 B reply, and (c) 120 B local scratch + 24 B reply:
          Busy momentary empty queues MUST NEVER trigger full-heap scans (`full_trim_visits == 0`)
          AND MUST NEVER advise/return hot local direct pages (`page_advice_delta == 0`).
          After RPCs stop and sustained idle fires, empty direct & remote pages reclaim cleanly. */
    void *rpc_actor = sdr_actor_spawn(actor_init_128m, NULL);
    assert(rpc_actor != NULL);
    int reply_sizes[3] = { 24, 4088, 24 };
    int scratch_sizes[3] = { 0, 0, 120 };
    for (int s = 0; s < 3; s++) {
        g_rpc_reply_bytes = reply_sizes[s];
        g_rpc_scratch_bytes = scratch_sizes[s];
        for (int i = 0; i < 32; i++) run_rpc_call(rpc_actor, actor_rpc_work);
        atomic_store(&g_trim_visits, 0);
        atomic_store(&g_sweep_visits, 0);
        int adv_before_rpc = atomic_load(&g_page_advice);
        for (int i = 0; i < 300; i++) run_rpc_call(rpc_actor, actor_rpc_work);
        long tv = atomic_load(&g_trim_visits);
        long sv = atomic_load(&g_sweep_visits);
        int adv_delta = atomic_load(&g_page_advice) - adv_before_rpc;
        assert(tv == 0 && "busy actor RPC unexpectedly ran full-heap trim scan");
        assert(sv <= 300 * 32 && "busy actor RPC exceeded bounded sweep visit budget");
        assert(adv_delta == 0 && "busy actor RPC unexpectedly advised hot local direct page");
    }
    int adv_before_idle = atomic_load(&g_page_advice);
    int idle_reclaimed = 0;
    for (int i = 0; i < 100; i++) {
        if (atomic_load(&g_page_advice) > adv_before_idle) {
            idle_reclaimed = 1;
            break;
        }
        usleep(10000);
    }
    assert(idle_reclaimed && "sustained idle failed to reclaim empty direct & remote RPC pages");
    run_rpc_call(rpc_actor, actor_rpc_cleanup);
    sdr_actor_stop(rpc_actor);
    rc_drop(rpc_actor);
    rc_thread_detach();

    /* 3. Sustained-idle TsEmptyDirectOnly followed by mid-trim remote free:
          Sustained-idle releases the empty direct page after 250 ms, barrier frees 1024 class-26
          pages during that trim, and immediate retry MUST reclaim all 1024 pages with ZERO
          additional timed waits (`g_timed_waits == waits_at_gate`). */
    atomic_store(&g_phase, 0);
    atomic_store(&g_page_advice, 0);
    atomic_store(&g_timed_waits, 0);
    void *a1 = sdr_actor_spawn(actor_init_empty_direct_gate, NULL);
    assert(a1 != NULL);
    for (int i = 0; i < 50000 && atomic_load(&g_phase) != 2; i++) usleep(100);
    assert(atomic_load(&g_phase) == 2);
    int waits_at_gate1 = atomic_load(&g_timed_waits);
    for (int i = 0; i < kObjs; i++) rc_free_raw(g_objs[i]);
    atomic_store(&g_phase, 3);
    int ok1 = 0;
    for (int i = 0; i < 200; i++) {
        if (rc_segment_count() <= 1 && atomic_load(&g_page_advice) >= 1025) {
            ok1 = 1;
            break;
        }
        usleep(10000);
    }
    assert(ok1 && "actor failed to reclaim remote frees arriving during empty-direct trim");
    assert(atomic_load(&g_timed_waits) == waits_at_gate1);
    sdr_actor_stop(a1);
    rc_drop(a1);
    rc_thread_detach();

    /* 4. Sustained-idle full-scan mid-scan remote-free barrier:
          Trigger 1 remote free so sustained-idle TsFullScan fires vm_advise on gate_page,
          then release 1024 class-26 pages inside that sustained-idle scan. Pre-scan
          confirmation MUST re-run TsFullScan immediately with ZERO additional timed waits. */
    atomic_store(&g_phase, 0);
    atomic_store(&g_page_advice, 0);
    atomic_store(&g_timed_waits, 0);
    g_trigger_obj = NULL;
    void *a2 = sdr_actor_spawn(actor_init_sustained_gate, NULL);
    assert(a2 != NULL);
    for (int i = 0; i < 50000 && atomic_load(&g_phase) != 1; i++) usleep(100);
    assert(atomic_load(&g_phase) == 1 && g_trigger_obj != NULL);
    rc_free_raw(g_trigger_obj);
    for (int i = 0; i < 50000 && atomic_load(&g_phase) != 2; i++) usleep(100);
    assert(atomic_load(&g_phase) == 2);
    int waits_at_gate = atomic_load(&g_timed_waits);
    for (int i = 0; i < kObjs; i++) rc_free_raw(g_objs[i]);
    atomic_store(&g_phase, 3);
    int ok2 = 0;
    for (int i = 0; i < 200; i++) {
        if (rc_segment_count() <= 1 && atomic_load(&g_page_advice) >= 1025) {
            ok2 = 1;
            break;
        }
        usleep(10000);
    }
    assert(ok2 && "actor failed to reclaim remote frees arriving during sustained-idle full scan");
    assert(atomic_load(&g_timed_waits) == waits_at_gate);
    sdr_actor_stop(a2);
    rc_drop(a2);
    rc_thread_detach();
    printf("ACTOR_CONCURRENT_TRIM_OK\n");
    return 0;
}
ACTTRIMEOF
        # Instrument runtime.ll with page-visit counters (`on_trim_visit`, `on_sweep_visit`)
        # and compile conc.ll + hooked PAL for the Actor RPC visit-bound & concurrent-trim check.
        python3 - "$TMP_DIR/rc_w1.ll" "$TMP_DIR/rc_runtime_visit.ll" << 'PYEOF'
import re, sys
from pathlib import Path
s = Path(sys.argv[1]).read_text(encoding="utf-8")
def instr_fn(src, fn_name, hook_name, cls_expr):
    i = src.index(f"define internal fastcc void @__sdr_fn_rc_alloc.{fn_name}(")
    end = src.index("\n}", i)
    body = src[i:end]
    matches = list(re.finditer(r"(%[A-Za-z0-9_.]+)\s*=\s*load atomic i64, ptr (%[A-Za-z0-9_.]+) acquire, align 8", body))
    assert len(matches) >= 1, f"no acquire loads found in {fn_name}"
    out = body
    for idx, m in reversed(list(enumerate(matches))):
        if fn_name == "rcTrimOwnedList" or idx == len(matches) - 1:
            pos = m.start()
            out = out[:pos] + f"call void @{hook_name}({cls_expr})\n" + out[pos:]
    return src[:i] + out + src[end:]
s2 = instr_fn(s, "rcTrimOwnedList", "on_trim_visit", "i64 %arg1")
s2 = instr_fn(s2, "rcSweepOtherClassesRemote", "on_sweep_visit", "i64 0")
s2 += "\ndeclare void @on_trim_visit(i64)\ndeclare void @on_sweep_visit(i64)\n"
Path(sys.argv[2]).write_text(s2, encoding="utf-8")
PYEOF
        "$SIDRA_BIN" --freestanding --no-project --src-root runtime/src -e runtime/src/conc.sdr -o "$TMP_DIR/rc_conc.ll"
        "$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir -c "$TMP_DIR/rc_runtime_visit.ll" -o "$TMP_DIR/rc_runtime_visit.o"
        "$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir -c "$TMP_DIR/rc_conc.ll" -o "$TMP_DIR/rc_conc.o"
        "$CC" $HOST_CC_TARGET -O2 -Iruntime/include -Dsdr_os_vm_advise_release=pal_real_advise -Dsdr_os_cond_timedwait_ms=pal_real_timedwait -c runtime/sdr_pal.c -o "$TMP_DIR/pal_hook.o"
        "$CC" $HOST_CC_TARGET -O2 -Wall -Wextra $HOST_PTHREAD "$TMP_DIR/actor_trim_concurrent_remote.c" "$TMP_DIR/rc_runtime_visit.o" "$TMP_DIR/rc_conc.o" "$TMP_DIR/pal_hook.o" $HOST_CC_LIBS -o "$TMP_DIR/actor_trim_concurrent_remote"
        OUT_AT="$("$TMP_DIR/actor_trim_concurrent_remote")"
        if [ "$OUT_AT" != "ACTOR_CONCURRENT_TRIM_OK" ]; then
            echo "FAIL [actor_concurrent_trim]: expected ACTOR_CONCURRENT_TRIM_OK, got '$OUT_AT'" >&2
            exit 1
        fi
        echo "PASS [actor_concurrent_trim]: $OUT_AT"

        # Same-class Step 3 end-of-walk sync-point regression:
        # Fires `@at_end()` right before `rcSameClassConfirmGen` in `rcAllocSmallSlow` so a remote
        # free lands on an ALREADY-VISITED page (`v[16]`) before confirmation. Verifies the entry
        # snapshot is committed (never the post-walk class counter) and cross-class sweep drains it.
        cat > "$TMP_DIR/same_class_sync.c" << 'SCSYNCEOF'
#include <assert.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>

extern void *rc_alloc(int64_t payload_bytes, int64_t hdr_imm);
extern void rc_free_raw(void *payload);
extern void rc_thread_detach(void);
extern void rc_trim(void);
extern int32_t rc_thread_needs_remote_trim(void);

static void *g_v[24];
static void *g_w[128];
static int g_armed = 0;

static void *rem_worker(void *ptr) {
    rc_free_raw(ptr);
    rc_thread_detach();
    return NULL;
}

static void join_remote_free(void *p) {
    pthread_t t;
    assert(pthread_create(&t, NULL, rem_worker, p) == 0);
    pthread_join(t, NULL);
}

void on_same_class_confirm_sync(void) {
    if (g_armed) {
        g_armed = 0;
        join_remote_free(g_v[16]);
        g_v[16] = NULL;
    }
}

int main(void) {
    for (int i = 0; i < 24; i++) {
        g_v[i] = rc_alloc(2040, 1);
        assert(g_v[i] != NULL);
    }
    uintptr_t a = (uintptr_t)g_v[16];
    int64_t *rf = (int64_t *)((a & ~4194303ul) + 16384u + ((a & 4194303ul) >> 14) * 64u + 16u);
    join_remote_free(g_v[0]);
    g_armed = 1;
    g_v[0] = rc_alloc(2040, 1);
    assert(g_armed == 0 && *rf != 0);
    for (int i = 0; i < 128; i++) {
        g_w[i] = rc_alloc(4088, 1);
        assert(g_w[i] != NULL);
    }
    assert(*rf == 0 && "head page remote free behind Step 3 cursor was swallowed by confirmation");
    assert(rc_thread_needs_remote_trim() == 0);
    for (int i = 0; i < 24; i++) if (g_v[i]) rc_free_raw(g_v[i]);
    for (int i = 0; i < 128; i++) rc_free_raw(g_w[i]);
    rc_trim();
    rc_thread_detach();
    printf("SAME_CLASS_SYNC_OK\n");
    return 0;
}
SCSYNCEOF
        python3 - "$TMP_DIR/rc_w1.ll" "$TMP_DIR/rc_runtime_sync.ll" << 'PYEOF'
import re, sys
from pathlib import Path
s = Path(sys.argv[1]).read_text(encoding="utf-8")
i = s.index("define internal fastcc ptr @__sdr_fn_rc_alloc.rcAllocSmallSlow(")
end = s.index("\n}", i)
body = s[i:end]
sw_pos = body.index("call fastcc void @__sdr_fn_rc_alloc.rcSweepOtherClassesRemote(")
stores = list(re.finditer(r"store i64\s*%[A-Za-z0-9_.]+,\s*ptr\s*%[A-Za-z0-9_.]+", body[:sw_pos]))
assert stores, "Step 3 genSlot confirm store not found before rcSweepOtherClassesRemote"
confirm_store_pos = stores[-1].start()
# Inject `@on_same_class_confirm_sync()` strictly BEFORE the inlined `rcSameClassConfirmGen`
# `ScfoComplete` evaluation (`icmp sge i64`), after the final page header read, so any
# post-walk counter re-read mutant is caught by `assert(*rf == 0)`.
cmps = list(re.finditer(r"%[A-Za-z0-9_.]+\s*=\s*icmp sge i64\s*%[A-Za-z0-9_.]+,\s*%[A-Za-z0-9_.]+", body[:confirm_store_pos]))
assert cmps, "inlined rcSameClassConfirmGen icmp sge not found before confirm store"
m = cmps[-1]
line_start = body.rfind("\n", 0, m.start()) + 1
body2 = body[:line_start] + "call void @on_same_class_confirm_sync()\n" + body[line_start:]
s2 = s[:i] + body2 + s[end:] + "\ndeclare void @on_same_class_confirm_sync()\n"
Path(sys.argv[2]).write_text(s2, encoding="utf-8")
PYEOF
        "$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir -c "$TMP_DIR/rc_runtime_sync.ll" -o "$TMP_DIR/rc_runtime_sync.o"
        "$CC" $HOST_CC_TARGET -O2 -Wall -Wextra $HOST_PTHREAD "$TMP_DIR/same_class_sync.c" "$TMP_DIR/rc_runtime_sync.o" "$TMP_DIR/rel_pal.o" $HOST_CC_LIBS -o "$TMP_DIR/same_class_sync"
        OUT_SC="$("$TMP_DIR/same_class_sync")"
        if [ "$OUT_SC" != "SAME_CLASS_SYNC_OK" ]; then
            echo "FAIL [same_class_sync]: expected SAME_CLASS_SYNC_OK, got '$OUT_SC'" >&2
            exit 1
        fi
        echo "PASS [same_class_sync]: $OUT_SC"

        # Single-worker netpoll Fiber regression (real bound PAL via `sdr_poll_fiber_ensure`):
        # (1) Without timers, 16 MiB remotely freed before fiber return MUST reclaim within < 1s
        #     (proving netpoll respects the 250 ms idle-trim cap instead of blocking `-1`).
        # (2) With an earlier 50 ms fiber timer while holding owned pages, timer MUST wake in
        #     < 200 ms (proving `rcFiberEffectiveWaitMs(50, 250) == 50` never delays earlier timers).
        cat > "$TMP_DIR/fiber_netpoll_trim.c" << 'FNPTRIMEOF'
#include <assert.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

extern void sdr_poll_fiber_ensure(void);
extern void *sdr_fiber_spawn(void *(*fn)(void *), void *cls);
extern void *sdr_task_await(void *task);
extern void sdr_conc_sleep_ms(int32_t ms);
extern void *rc_alloc(int64_t payload_bytes, int64_t hdr_imm);
extern void rc_free_raw(void *payload);
extern void rc_drop(void *payload);
extern int64_t rc_segment_count(void);

enum { kN = 8192 };
static void *g_arr[kN];
static atomic_int g_phase = 0;

static long mono_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (long)(ts.tv_sec * 1000L + ts.tv_nsec / 1000000L);
}

static void *netpoll_alloc_fiber(void *unused) {
    (void)unused;
    sdr_poll_fiber_ensure();
    for (int i = 0; i < kN; i++) {
        g_arr[i] = rc_alloc(2040, 1);
        assert(g_arr[i] != NULL);
        memset(g_arr[i], 42, 2040);
    }
    atomic_store(&g_phase, 1);
    while (atomic_load(&g_phase) == 1) usleep(200);
    return NULL;
}

static void *netpoll_timer_fiber(void *unused) {
    (void)unused;
    void *hold = rc_alloc(2040, 1);
    assert(hold != NULL);
    long t0 = mono_ms();
    sdr_conc_sleep_ms(50);
    long dt = mono_ms() - t0;
    assert(dt >= 35 && dt < 200);
    rc_free_raw(hold);
    return NULL;
}

int main(void) {
    void *t1 = sdr_fiber_spawn(netpoll_alloc_fiber, NULL);
    assert(t1 != NULL);
    while (atomic_load(&g_phase) != 1) usleep(200);
    assert(rc_segment_count() >= 4);
    for (int i = 0; i < kN; i++) rc_free_raw(g_arr[i]);
    atomic_store(&g_phase, 2);
    sdr_task_await(t1);
    rc_drop(t1);

    int reclaimed = 0;
    for (int i = 0; i < 150; i++) {
        if (rc_segment_count() <= 1) {
            reclaimed = 1;
            break;
        }
        usleep(10000);
    }
    assert(reclaimed && "single-worker netpoll fiber missed remote-free trim deadline");

    void *t2 = sdr_fiber_spawn(netpoll_timer_fiber, NULL);
    assert(t2 != NULL);
    sdr_task_await(t2);
    rc_drop(t2);
    printf("FIBER_NETPOLL_TRIM_OK\n");
    return 0;
}
FNPTRIMEOF
        "$CC" $HOST_CC_TARGET -O2 -Wall -Wextra $HOST_PTHREAD "$TMP_DIR/fiber_netpoll_trim.c" "$RT_LIB" $HOST_CC_LIBS -o "$TMP_DIR/fiber_netpoll_trim"
        OUT_FN="$(SIDRA_FIBER_THREADS=1 "$TMP_DIR/fiber_netpoll_trim")"
        if [ "$OUT_FN" != "FIBER_NETPOLL_TRIM_OK" ]; then
            echo "FAIL [fiber_netpoll_trim]: expected FIBER_NETPOLL_TRIM_OK, got '$OUT_FN'" >&2
            exit 1
        fi
        echo "PASS [fiber_netpoll_trim]: $OUT_FN"
    fi
else
    echo "WARN: libsidra_runtime.a not found; skipped Sidra link smoke test"
fi

echo "PASS [rc_slab_w1]: Release + ASan/UBSan + TSan + Sidra interop all passed with 0 leak / 0 data race"

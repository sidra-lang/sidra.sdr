#include "gc.h"

#include <assert.h>
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

static void *collect_minor_worker(void *arg)
{
    (void)arg;
    gc_thread_attach(&arg);
    size_t before = gc_minor_collection_count();
    for (size_t i = 0; i < 1000000 && gc_minor_collection_count() == before; ++i) {
        (void)gc_alloc_atomic(200);
    }
    assert(gc_minor_collection_count() > before);
    gc_thread_detach();
    return NULL;
}

static void trigger_minor_with_owner_idle(void *stack)
{
    pthread_t worker;
    gc_host_leave(3);
    assert(pthread_create(&worker, NULL, collect_minor_worker, NULL) == 0);
    assert(pthread_join(worker, NULL) == 0);
    assert(gc_host_enter(stack) == 3);
}

static void *collect_major_worker(void *arg)
{
    (void)arg;
    gc_thread_attach(&arg);
    gc_collect_major();
    gc_thread_detach();
    return NULL;
}

static void trigger_major_with_owner_idle(void *stack)
{
    pthread_t worker;
    gc_host_leave(3);
    assert(pthread_create(&worker, NULL, collect_major_worker, NULL) == 0);
    assert(pthread_join(worker, NULL) == 0);
    assert(gc_host_enter(stack) == 3);
}

typedef void (*violation_fn)(void *stack);

static void run_expect_wb_violation(const char *label, const char *expected_substr, violation_fn fn)
{
    int pipefd[2];
    assert(pipe(pipefd) == 0);
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        close(pipefd[0]);
        dup2(pipefd[1], STDERR_FILENO);
        close(pipefd[1]);
        volatile int stack_anchor = 0;
        setenv("SIDRA_GC_VERIFY_WB", "1", 1);
        setenv("SIDRA_GC_STRESS", "0", 1);
        gc_init_with_stack(4096, (void *)&stack_anchor);
        gc_enable_generational();
        fn((void *)&stack_anchor);
        _exit(0);
    }
    close(pipefd[1]);
    char buf[4096];
    size_t total = 0;
    ssize_t n;
    while (total + 1 < sizeof(buf) && (n = read(pipefd[0], buf + total, sizeof(buf) - 1 - total)) > 0) {
        total += (size_t)n;
    }
    buf[total] = '\0';
    close(pipefd[0]);

    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    if (!WIFSIGNALED(status) || WTERMSIG(status) != SIGABRT) {
        fprintf(stderr, "FAIL [%s]: expected SIGABRT, got status=0x%x, stderr:\n%s\n", label, status, buf);
        exit(1);
    }
    if (strstr(buf, expected_substr) == NULL) {
        fprintf(stderr, "FAIL [%s]: missing expected diagnostic '%s' in stderr:\n%s\n", label, expected_substr, buf);
        exit(1);
    }
}

static void violate_masked_old_nursery(void *stack)
{
    /* Word 0 = scalar tag, Word 1 = pointer (mask = 0x2) */
    uintptr_t *old_obj = (uintptr_t *)gc_alloc_masked(16, 0x2ULL);
    old_obj[0] = 42;
    old_obj[1] = 0;
    gc_collect_major(); /* Promote old_obj to Old */

    void *young = gc_alloc_atomic(32);
    /* Deliberately OMIT gc_write_barrier(old_obj)! */
    old_obj[1] = (uintptr_t)young;
    trigger_minor_with_owner_idle(stack);
}

static void violate_slab_old_object(void *stack)
{
    uintptr_t *old_slab = (uintptr_t *)gc_alloc(1024);
    gc_collect_major(); /* Promote 1024-byte slab object to Old */

    void *young = gc_alloc_atomic(32);
    /* Deliberately OMIT gc_write_barrier(old_slab)! */
    old_slab[5] = (uintptr_t)young;
    trigger_minor_with_owner_idle(stack);
}

static void violate_large_old_object(void *stack)
{
    uintptr_t *old_large = (uintptr_t *)gc_alloc(8192);
    gc_collect_major(); /* Promote to Old */

    void *young = gc_alloc_atomic(32);
    /* Deliberately OMIT gc_write_barrier(old_large)! */
    old_large[3] = (uintptr_t)young;
    trigger_minor_with_owner_idle(stack);
}

static struct {
    uint32_t desc_id;
    uint32_t bitmap_words;
    uint64_t bitmap[1];
} g_arr_stride3_mid_desc = { 0u, GC_TDESC_ARRAY_FLAG | 3u, { 0x2ULL } };

static void violate_typedesc_array_large(void *stack)
{
    /* Large card-table array (>8 KiB), stride=3 words, pointer only at element word 1. */
    const size_t N_ELEMS = 512u;
    uintptr_t *arr = (uintptr_t *)gc_alloc_typed_array(
        (1u + N_ELEMS * 3u) * sizeof(uintptr_t), (gc_type_desc_t *)&g_arr_stride3_mid_desc);
    arr[0] = (uintptr_t)N_ELEMS;
    gc_collect_major(); /* Promote to Old */

    void *young = gc_alloc_atomic(32);
    /* Non-pointer slots (word 0 length & element word 0/2) must NOT trigger WB verifier */
    arr[1 + 42u * 3u + 0u] = (uintptr_t)young;
    arr[1 + 42u * 3u + 2u] = (uintptr_t)young;
    /* Deliberately write young pointer to pointer slot (word 128, card 2 boundary) without WB! */
    arr[1 + 42u * 3u + 1u] = (uintptr_t)young;
    trigger_minor_with_owner_idle(stack);
}

static void violate_scoped_ptr_array(void *stack)
{
    uint64_t *arr = (uint64_t *)sdr_scoped_ptr_alloc(4, sizeof(void *), NULL, 1);
    gc_collect_major(); /* Mark scoped_ptr_array Old & clean */

    void *young = gc_alloc_atomic(32);
    /* Deliberately OMIT gc_write_barrier(arr)! */
    ((void **)(arr + 1))[2] = young;
    trigger_minor_with_owner_idle(stack);
}

static void violate_scanned_region_prefix(void *stack)
{
    sdr_scanned_region_t reg;
    sdr_region_scanned_enter(&reg);
    /* 2 words, mask = bit 1 (word 1 is a GC pointer) */
    uint64_t *node = (uint64_t *)sdr_region_scanned_alloc(&reg, (UINT64_C(2) << 8) | 2u);
    node[0] = 1;
    node[1] = 0;
    gc_collect_major(); /* Advances scanned_used past node */

    void *young = gc_alloc_atomic(32);
    /* Mutating an already-scanned region node violates scanned-region immutability */
    node[1] = (uintptr_t)young;
    trigger_minor_with_owner_idle(stack);
    sdr_region_scanned_release(&reg);
}

static void violate_stale_remembered_bit(void *stack)
{
    void *old_noscan = gc_alloc_atomic(32);
    gc_collect_major(); /* Promote to Old */

    /* Corrupt header: set HEADER_REMEMBERED_BIT without inserting into any remset */
    header_t *hp = (header_t *)old_noscan - 1;
    __atomic_fetch_or(hp, HEADER_REMEMBERED_BIT, __ATOMIC_RELAXED);
    trigger_minor_with_owner_idle(stack);
}

static void *orphan_remset_worker(void *arg)
{
    uintptr_t *old_box = (uintptr_t *)arg;
    gc_thread_attach(&arg);
    void *young = gc_alloc_atomic(32);
    memset(young, 0x77, 32);
    old_box[1] = (uintptr_t)young;
    gc_write_barrier(old_box);
    /* Detach transfers old_box from worker remset to _orphan_remset */
    gc_thread_detach();
    return NULL;
}

static uintptr_t alloc_and_hide_nursery_obj(void);

static void test_orphan_remset_and_live_nursery_poison(void)
{
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        volatile int stack_anchor = 0;
        setenv("SIDRA_GC_VERIFY_WB", "1", 1);
        setenv("SIDRA_GC_POISON", "1", 1);
        setenv("SIDRA_GC_STRESS", "0", 1);
        gc_init_with_stack(4096, (void *)&stack_anchor);
        gc_enable_generational();

        /* Explicitly root anchor & old_box so they stay live across owner-idle GCs */
        static void *g_anchor = NULL;
        static void *g_old_box = NULL;
        gc_register_root(&g_anchor);
        gc_register_root(&g_old_box);

        g_anchor = gc_alloc_atomic(32);
        memset(g_anchor, 0x55, 32);
        uintptr_t hidden_victim = alloc_and_hide_nursery_obj();
        uintptr_t *old_box = (uintptr_t *)gc_alloc_masked(16, 0x2ULL);
        old_box[0] = 9;
        old_box[1] = 0;
        g_old_box = old_box;

        /* Major GC with g_anchor live in the SAME nursery as hidden_victim exercises
         * the live_count > 0 per-object nursery poisoning path! */
        trigger_major_with_owner_idle((void *)&stack_anchor);

        const unsigned char *live_bytes = (const unsigned char *)g_anchor;
        for (size_t i = 0; i < 32; ++i) {
            if (live_bytes[i] != 0x55) {
                fprintf(stderr, "FAIL [live_nursery_poison]: live anchor corrupted at %zu (0x%02x)\n", i, live_bytes[i]);
                _exit(2);
            }
        }
        const volatile unsigned char *dead_bytes =
            (const volatile unsigned char *)(hidden_victim ^ 0x5A5A5A5A5A5A5A5AULL);
        for (size_t i = 0; i < 32; ++i) {
            if (dead_bytes[i] != 0xDE) {
                fprintf(stderr, "FAIL [live_nursery_poison]: dead victim not poisoned at %zu (0x%02x)\n", i, dead_bytes[i]);
                _exit(3);
            }
        }

        /* Orphan remset positive test: detached worker records Old -> Young in _orphan_remset */
        pthread_t worker;
        assert(pthread_create(&worker, NULL, orphan_remset_worker, old_box) == 0);
        assert(pthread_join(worker, NULL) == 0);
        trigger_minor_with_owner_idle((void *)&stack_anchor);
        assert(gc_wb_verify_count() >= 1);
        const unsigned char *child = (const unsigned char *)old_box[1];
        for (size_t i = 0; i < 32; ++i) {
            if (child[i] != 0x77) {
                fprintf(stderr, "FAIL [orphan_remset]: young child corrupted at %zu (0x%02x)\n", i, child[i]);
                _exit(4);
            }
        }
        _exit(0);
    }

    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        fprintf(stderr, "FAIL [orphan_remset_and_live_nursery_poison]: child exited with status=0x%x\n", status);
        exit(1);
    }
}

static uintptr_t alloc_and_hide_nursery_obj(void)
{
    void *victim = gc_alloc_masked(32, 0ULL);
    memset(victim, 0xAA, 32);
    return (uintptr_t)victim ^ 0x5A5A5A5A5A5A5A5AULL;
}

static uintptr_t alloc_and_hide_noscan_slab_obj(void)
{
    void *victim = gc_alloc_atomic(32);
    memset(victim, 0xBB, 32);
    return (uintptr_t)victim ^ 0x5A5A5A5A5A5A5A5AULL;
}

__attribute__((noinline)) static unsigned char *alloc_interior_ptr_atomic(size_t size, size_t offset, unsigned char fill)
{
    unsigned char *base = (unsigned char *)gc_alloc_atomic(size);
    memset(base, fill, size);
    return base + offset;
}

__attribute__((noinline)) static unsigned char *alloc_interior_ptr_nursery(size_t size, size_t offset, unsigned char fill)
{
    unsigned char *base = (unsigned char *)gc_alloc_masked(size, 0ULL);
    memset(base, fill, size);
    return base + offset;
}

static void test_interior_pointer_stack_roots(void)
{
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        volatile int stack_anchor = 0;
        setenv("SIDRA_GC_POISON", "1", 1);
        setenv("SIDRA_GC_VERIFY_WB", "1", 1);
        setenv("SIDRA_GC_STRESS", "0", 1);
        gc_init_with_stack(4096, (void *)&stack_anchor);
        gc_enable_generational();

        /* Only interior pointers remain live across Major GC (models LLVM post-indexed
         * `ldr w1, [x20], #8` and byte-cursor GEPs hoisted across allocation safepoints).
         * Cover pointer nurseries, small noscan slabs, larger slabs, and large objects. */
        volatile unsigned char *nurs_p8 = alloc_interior_ptr_nursery(64, 8, 0x41);
        volatile unsigned char *nurs_p11 = alloc_interior_ptr_nursery(64, 11, 0x42);
        volatile unsigned char *ns_slab_p11 = alloc_interior_ptr_atomic(64, 11, 0x45);
        volatile unsigned char *slab_p27 = alloc_interior_ptr_atomic(1024, 27, 0x43);
        volatile unsigned char *large_p1027 = alloc_interior_ptr_atomic(8192, 1027, 0x44);

        gc_collect_major();

        assert(*nurs_p8 == 0x41);
        assert(*nurs_p11 == 0x42);
        assert(*ns_slab_p11 == 0x45);
        assert(*slab_p27 == 0x43);
        assert(*large_p1027 == 0x44);
        _exit(0);
    }

    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        fprintf(stderr, "FAIL [interior_pointer_stack_roots]: child exited with status=0x%x\n", status);
        exit(1);
    }
}

static void test_positive_stress_and_poison(void)
{
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        volatile int stack_anchor = 0;
        setenv("SIDRA_GC_STRESS", "1", 1);
        setenv("SIDRA_GC_STRESS_MAJOR", "4", 1);
        setenv("SIDRA_GC_VERIFY_WB", "1", 1);
        setenv("SIDRA_GC_POISON", "1", 1);
        gc_init_with_stack(4096, (void *)&stack_anchor);
        gc_enable_generational();

        /* Keep one survivor in the nursery and one in the 32B noscan slab */
        void *anchor = gc_alloc_atomic(32);
        uintptr_t *old_box = (uintptr_t *)gc_alloc_masked(16, 0x2ULL);
        old_box[0] = 7;
        old_box[1] = (uintptr_t)anchor;

        /* Mutate old_box properly WITH write barrier across many stress collections */
        for (int i = 0; i < 40; ++i) {
            void *fresh = gc_alloc_atomic(24);
            memset(fresh, (unsigned char)(i + 1), 24);
            old_box[1] = (uintptr_t)fresh;
            gc_write_barrier(old_box);
        }

        assert(gc_minor_collection_count() >= 10);
        assert(gc_major_collection_count() >= 3);
        assert(gc_wb_verify_count() == gc_minor_collection_count());

        /* Pin same-nursery and same-noscan-slab survivors so both regions stay mapped
         * while verifying dead slots in both regions are poisoned with 0xDE. */
        int64_t nurs_pin = gc_handle_new(gc_alloc_masked(32, 0ULL));
        uintptr_t hidden_nurs = alloc_and_hide_nursery_obj();
        int64_t slab_pin = gc_handle_new(gc_alloc_atomic(32));
        uintptr_t hidden_slab = alloc_and_hide_noscan_slab_obj();
        trigger_major_with_owner_idle((void *)&stack_anchor);
        const volatile unsigned char *poisoned_nurs =
            (const volatile unsigned char *)(hidden_nurs ^ 0x5A5A5A5A5A5A5A5AULL);
        for (size_t i = 0; i < 32; ++i) {
            if (poisoned_nurs[i] != 0xDE) {
                fprintf(stderr, "FAIL [poison_nursery]: expected 0xDE at offset %zu, got 0x%02x\n", i, poisoned_nurs[i]);
                _exit(2);
            }
        }
        const volatile unsigned char *poisoned_slab =
            (const volatile unsigned char *)(hidden_slab ^ 0x5A5A5A5A5A5A5A5AULL);
        for (size_t i = 0; i < 32; ++i) {
            if (poisoned_slab[i] != 0xDE) {
                fprintf(stderr, "FAIL [poison_noscan_slab]: expected 0xDE at offset %zu, got 0x%02x\n", i, poisoned_slab[i]);
                _exit(3);
            }
        }
        gc_handle_free(nurs_pin);
        gc_handle_free(slab_pin);
        (void)anchor;
        (void)old_box;
        _exit(0);
    }

    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        fprintf(stderr, "FAIL [positive_stress_and_poison]: child exited with status=0x%x\n", status);
        exit(1);
    }
}

static int _inc_cleanup_ran = 0;

static void inc_test_cleanup_cb(void *arg)
{
    int *flag = (int *)arg;
    (*flag)++;
}

static void *alloc_inc_payload(uint64_t magic, unsigned char fill)
{
    unsigned char *p = (unsigned char *)gc_alloc_atomic(48);
    memset(p, fill, 48);
    memcpy(p, &magic, sizeof(magic));
    return p;
}

static void verify_inc_payload(const void *ptr, uint64_t magic, unsigned char fill, const char *ctx)
{
    assert(ptr != NULL);
    uint64_t got = 0;
    memcpy(&got, ptr, sizeof(got));
    if (got != magic) {
        fprintf(stderr, "FAIL [inc_mark %s]: magic mismatch expected=0x%llx got=0x%llx\n",
                ctx, (unsigned long long)magic, (unsigned long long)got);
        _exit(3);
    }
    const unsigned char *b = (const unsigned char *)ptr;
    for (size_t i = sizeof(magic); i < 48; ++i) {
        if (b[i] != fill) {
            fprintf(stderr, "FAIL [inc_mark %s]: payload corruption at +%zu expected=0x%02x got=0x%02x\n",
                    ctx, i, fill, b[i]);
            _exit(4);
        }
    }
}

static void test_incremental_mark_mutations_and_poison(void)
{
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        volatile int stack_anchor = 0;
        setenv("SIDRA_GC_INC_MARK_MIN_BYTES", "1", 1);
        setenv("SIDRA_GC_INC_SLICE_OBJECTS", "32", 1);
        setenv("SIDRA_GC_INC_SLICE_US", "0", 1);
        setenv("SIDRA_GC_POISON", "1", 1);
        setenv("SIDRA_GC_VERIFY_WB", "1", 1);
        setenv("SIDRA_GC_STRESS", "0", 1);
        gc_init_with_stack(8192, (void *)&stack_anchor);
        gc_enable_generational();
        gc_set_thresholds(64u * 1024u, 256u * 1024u);
        gc_set_mem_limit(512u * 1024u);
        gc_set_percent(50u);

        /* Build a scannable graph across nursery, slab, and large card-table objects */
        const size_t N_NODES = 1200;
        uintptr_t **root_arr = (uintptr_t **)gc_alloc(N_NODES * sizeof(uintptr_t *));
        for (size_t i = 0; i < N_NODES; ++i) {
            void *p = alloc_inc_payload(0x10000ULL + i, (unsigned char)((i & 0x3F) + 1));
            uintptr_t *node = (uintptr_t *)gc_alloc_masked(32, 0x3ULL);
            node[0] = (uintptr_t)p;
            node[1] = (i > 0) ? (uintptr_t)root_arr[i - 1] : 0;
            node[2] = 0xCAFE0000ULL + i;
            node[3] = i;
            root_arr[i] = node;
            gc_write_barrier_slot(root_arr, &root_arr[i], sizeof(uintptr_t));
        }
        uintptr_t *slab_box = (uintptr_t *)gc_alloc(1024);
        for (size_t i = 0; i < 64; ++i) {
            slab_box[i] = (uintptr_t)alloc_inc_payload(0x20000ULL + i, (unsigned char)((i & 0x3F) + 0x41));
            gc_write_barrier(slab_box);
        }
        uintptr_t *large_arr = (uintptr_t *)gc_alloc(16384);
        for (size_t i = 0; i < 128; ++i) {
            large_arr[i * 15] = (uintptr_t)alloc_inc_payload(0x30000ULL + i, (unsigned char)((i & 0x3F) + 0x81));
            gc_write_barrier_slot(large_arr, &large_arr[i * 15], sizeof(uintptr_t));
        }

        /* Establish non-zero scannable live bytes */
        gc_collect_major();
        size_t major_base = gc_major_collection_count();

        /* Medium-lived survivor ring so old-gen growth triggers multiple incremental Major GCs */
        void **churn_ring = (void **)gc_alloc(64 * sizeof(void *));

        /* Repeatedly allocate garbage + mutate Black/Grey objects to point to brand-new White objects
         * across many incremental mark slices and completed Major cycles */
        for (size_t round = 0; round < 320; ++round) {
            size_t idx = round % N_NODES;
            void *fresh_n = alloc_inc_payload(0x50000ULL + round, (unsigned char)((round & 0x3F) + 1));
            root_arr[idx][0] = (uintptr_t)fresh_n;
            gc_write_barrier(root_arr[idx]);

            size_t sidx = round & 63u;
            void *fresh_s = alloc_inc_payload(0x60000ULL + round, (unsigned char)((round & 0x3F) + 0x41));
            slab_box[sidx] = (uintptr_t)fresh_s;
            gc_write_barrier(slab_box);

            size_t lidx = (round & 127u) * 15u;
            void *fresh_l = alloc_inc_payload(0x70000ULL + round, (unsigned char)((round & 0x3F) + 0x81));
            large_arr[lidx] = (uintptr_t)fresh_l;
            gc_write_barrier_slot(large_arr, &large_arr[lidx], sizeof(uintptr_t));

            churn_ring[round & 63u] = gc_alloc_atomic(16384);
            gc_write_barrier(churn_ring);

            /* Allocate transient garbage (nursery + noscan + large) to drive slices & cycles */
            for (size_t g = 0; g < 64; ++g) {
                void *leaf = gc_alloc_atomic(40);
                uintptr_t *tmp = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
                tmp[0] = (uintptr_t)leaf;
                tmp[1] = g;
            }
        }

        assert(gc_inc_mark_slice_count() >= 10);
        assert(gc_major_collection_count() > major_base);

        /* Verify every single mutated & unmutated live object survived intact (no 0xDE poison!) */
        for (size_t i = 0; i < N_NODES; ++i) {
            assert(root_arr[i][2] == 0xCAFE0000ULL + i);
            assert(root_arr[i][3] == i);
            if (i < 320) {
                verify_inc_payload((const void *)root_arr[i][0], 0x50000ULL + i,
                                   (unsigned char)((i & 0x3F) + 1), "nursery_mutated");
            } else {
                verify_inc_payload((const void *)root_arr[i][0], 0x10000ULL + i,
                                   (unsigned char)((i & 0x3F) + 1), "nursery_orig");
            }
        }
        for (size_t s = 0; s < 64; ++s) {
            size_t last_round = 320 - 64 + s;
            verify_inc_payload((const void *)slab_box[s], 0x60000ULL + last_round,
                               (unsigned char)((last_round & 0x3F) + 0x41), "slab_mutated");
        }
        for (size_t l = 0; l < 128; ++l) {
            /* Rounds 0..319 hit (round & 127) == l at last_round = l + 256 (for l < 64) or l + 128 (for l >= 64) */
            size_t last_round = (l < 64) ? (l + 256u) : (l + 128u);
            verify_inc_payload((const void *)large_arr[l * 15u], 0x70000ULL + last_round,
                               (unsigned char)((last_round & 0x3F) + 0x81), "large_card_mutated");
        }
        _exit(0);
    }

    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        fprintf(stderr, "FAIL [incremental_mark_mutations_and_poison]: child exited with status=0x%x\n", status);
        exit(1);
    }
}

__attribute__((noinline)) static void register_ephemeral_foreign_ptr(void)
{
    void *fp = gc_foreign_ptr_new(&_inc_cleanup_ran, inc_test_cleanup_cb, 4096);
    assert(gc_foreign_ptr_get(fp) == &_inc_cleanup_ran);
}

static void test_incremental_mark_force_major_and_cleanup(void)
{
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        volatile int stack_anchor = 0;
        setenv("SIDRA_GC_INC_MARK_MIN_BYTES", "1", 1);
        setenv("SIDRA_GC_INC_SLICE_OBJECTS", "16", 1);
        setenv("SIDRA_GC_INC_SLICE_US", "0", 1);
        setenv("SIDRA_GC_POISON", "1", 1);
        setenv("SIDRA_GC_STRESS", "0", 1);
        gc_init_with_stack(8192, (void *)&stack_anchor);
        gc_enable_generational();
        gc_set_thresholds(64u * 1024u, 256u * 1024u);
        gc_set_mem_limit(512u * 1024u);
        gc_set_percent(50u);

        /* Keep a scannable linked list alive via StableHandle across THR_IDLE Major GC */
        uintptr_t *head = NULL;
        for (size_t i = 0; i < 600; ++i) {
            uintptr_t *n = (uintptr_t *)gc_alloc_masked(16, 0x1ULL);
            n[0] = (uintptr_t)head;
            n[1] = 0xBEEF0000ULL + i;
            head = n;
        }
        int64_t head_handle = gc_handle_new(head);
        gc_collect_major();

        _inc_cleanup_ran = 0;
        register_ephemeral_foreign_ptr();

        /* Drive old-gen/large allocation until at least one incremental slice has started */
        void **churn = (void **)gc_alloc(64 * sizeof(void *));
        for (size_t i = 0; i < 500 && gc_inc_mark_slice_count() == 0; ++i) {
            churn[i & 63u] = gc_alloc_atomic(16384);
            gc_write_barrier(churn);
        }
        (void)churn;
        assert(gc_inc_mark_slice_count() > 0);

        /* Explicit gc_collect_major mid-cycle must cleanly abandon partial mark & collect ForeignPtr */
        trigger_major_with_owner_idle((void *)&stack_anchor);
        /* Trigger one allocation to drain pending cleanups on our thread */
        (void)gc_alloc_atomic(16);
        assert(_inc_cleanup_ran == 1);

        /* Verify the live linked list is 100% intact */
        head = (uintptr_t *)gc_handle_get(head_handle);
        size_t cnt = 0;
        for (uintptr_t *cur = head; cur != NULL; cur = (uintptr_t *)cur[0]) {
            assert(cur[1] == 0xBEEF0000ULL + (599u - cnt));
            cnt++;
        }
        assert(cnt == 600);
        gc_handle_free(head_handle);
        _exit(0);
    }

    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        fprintf(stderr, "FAIL [incremental_mark_force_major_and_cleanup]: child exited with status=0x%x\n", status);
        exit(1);
    }
}

static int _trim_cb_ran = 0;

static void trim_start_inc_slice_cb(void *arg)
{
    (void)arg;
    _trim_cb_ran = 1;
    size_t slices_before = gc_inc_mark_slice_count();
    void **churn = (void **)gc_alloc(64 * sizeof(void *));
    int64_t pin = gc_handle_new(churn);
    for (size_t i = 0; i < 400 && gc_inc_mark_slice_count() == slices_before; ++i) {
        churn[i & 63u] = gc_alloc_atomic(16384);
        gc_write_barrier(churn);
    }
    gc_handle_free(pin);
}

__attribute__((noinline)) static void register_trim_slice_foreign_ptr(void)
{
    void *fp = gc_foreign_ptr_new(&_trim_cb_ran, trim_start_inc_slice_cb, 4096);
    assert(gc_foreign_ptr_get(fp) == &_trim_cb_ran);
}

static void test_exact_heap_live_bytes_after_major_and_trim(void)
{
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        volatile int stack_anchor = 0;
        setenv("SIDRA_GC_POISON", "0", 1);
        setenv("SIDRA_GC_STRESS", "0", 1);
        gc_init_with_stack(8192, (void *)&stack_anchor);
        gc_enable_generational();
        gc_set_thresholds(64u * 1024u, 256u * 1024u);

        /* Mixed-size nurseries: 10,000 x 16B (160,000 B) + 400 x 512B (204,800 B) = 364,800 B */
        const size_t N_SMALL = 10000;
        const size_t N_BIG = 400;
        void **arr = (void **)gc_alloc((N_SMALL + N_BIG) * sizeof(void *));
        int64_t arr_pin = gc_handle_new(arr);
        for (size_t i = 0; i < N_SMALL; ++i) {
            void *obj = gc_alloc_masked(8, 0ULL);
            arr[i] = obj;
            gc_write_barrier_slot(arr, &arr[i], sizeof(void *));
        }
        for (size_t i = 0; i < N_BIG; ++i) {
            void *obj = gc_alloc_masked(504, 0ULL);
            arr[N_SMALL + i] = obj;
            gc_write_barrier_slot(arr, &arr[N_SMALL + i], sizeof(void *));
        }
        /* Also create a sparse/recyclable nursery (live objects interleaved with >512B dead gaps) */
        const size_t N_SPARSE = 40;
        void **sparse_arr = (void **)gc_alloc(N_SPARSE * sizeof(void *));
        int64_t sparse_pin = gc_handle_new(sparse_arr);
        for (size_t i = 0; i < N_SPARSE; ++i) {
            void *keep = gc_alloc_masked(64, 0ULL);
            sparse_arr[i] = keep;
            gc_write_barrier_slot(sparse_arr, &sparse_arr[i], sizeof(void *));
            for (size_t g = 0; g < 4; ++g) {
                (void)gc_alloc_masked(504, 0ULL); /* dead gap > 2 KB ensures recyclable holes */
            }
        }

        trigger_major_with_owner_idle((void *)&stack_anchor);
        size_t live_major = gc_heap_live_bytes();
        size_t expected_nursery = N_SMALL * 16u + N_BIG * 512u + N_SPARSE * 72u;
        if (live_major < expected_nursery) {
            fprintf(stderr, "FAIL [exact_live_major]: expected >= %zu, got %zu\n", expected_nursery, live_major);
            _exit(5);
        }

        /* Drive a slab-only Minor GC on a helper thread (zero nursery refills, zero owner stack roots) */
        trigger_minor_with_owner_idle((void *)&stack_anchor);
        size_t live_minor = gc_heap_live_bytes();
        if (live_minor < live_major) {
            fprintf(stderr, "FAIL [exact_live_slab_minor]: dropped from %zu to %zu across slab-only Minor\n",
                    live_major, live_minor);
            _exit(6);
        }

        gc_trim();
        size_t live_trim = gc_heap_live_bytes();
        if (live_trim != live_major) {
            fprintf(stderr, "FAIL [exact_live_trim]: expected exact %zu, got %zu\n", live_major, live_trim);
            _exit(7);
        }

        /* Regression test (PR #126 P1): after gc_trim() sweeps both packed & recyclable unswept
         * nurseries into clean lists, a subsequent slab-only Minor MUST preserve 100% of clean
         * nursery live bytes (no drop in gc_heap_live_bytes()). */
        trigger_minor_with_owner_idle((void *)&stack_anchor);
        size_t live_after_trim_minor = gc_heap_live_bytes();
        if (live_after_trim_minor < live_trim) {
            fprintf(stderr, "FAIL [exact_live_after_trim_minor]: dropped from %zu to %zu after gc_trim + slab Minor\n",
                    live_trim, live_after_trim_minor);
            _exit(8);
        }
        gc_handle_free(sparse_pin);
        gc_handle_free(arr_pin);
        _exit(0);
    }

    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        fprintf(stderr, "FAIL [exact_heap_live_bytes_after_major_and_trim]: child exited with status=0x%x\n", status);
        exit(1);
    }
}

static void evac_scrub_stack(void);

static void test_trim_cleanup_starts_incremental_slice(void)
{
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        volatile int stack_anchor = 0;
        setenv("SIDRA_GC_POISON", "0", 1);
        setenv("SIDRA_GC_STRESS", "0", 1);
        setenv("SIDRA_GC_INC_MARK_MIN_BYTES", "1", 1);
        setenv("SIDRA_GC_INC_SLICE_OBJECTS", "16", 1);
        setenv("SIDRA_GC_INC_SLICE_US", "0", 1);
        gc_init_with_stack(8192, (void *)&stack_anchor);
        gc_enable_generational();
        gc_set_thresholds(64u * 1024u, 256u * 1024u);
        gc_set_percent(50u);

        uintptr_t *head = NULL;
        for (size_t i = 0; i < 1000; ++i) {
            uintptr_t *n = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
            n[0] = (uintptr_t)head;
            n[1] = 0xCAFE0000ULL + i;
            head = n;
        }
        int64_t head_pin = gc_handle_new(head);
        gc_collect_major();
        size_t live_before = gc_heap_live_bytes();
        assert(live_before >= 1000u * 40u);

        _trim_cb_ran = 0;
        register_trim_slice_foreign_ptr();
        /* Scrub dead stack frames below SP (not just caller locals) so ephemeral ForeignPtr is unreachable under ASan */
        evac_scrub_stack();

        gc_trim();
        assert(_trim_cb_ran == 1);
        assert(gc_inc_mark_slice_count() > 0);
        size_t live_after = gc_heap_live_bytes();
        if (live_after < live_before) {
            fprintf(stderr, "FAIL [trim_inc_slice_live]: expected >= %zu, got %zu\n", live_before, live_after);
            _exit(8);
        }
        gc_handle_free(head_pin);
        _exit(0);
    }

    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        fprintf(stderr, "FAIL [trim_cleanup_starts_incremental_slice]: child exited with status=0x%x\n", status);
        exit(1);
    }
}

typedef struct {
    uintptr_t **nodes;
    size_t start;
    size_t count;
    size_t tid;
} tsan_inc_worker_arg_t;

static void *tsan_inc_mutator_worker(void *arg)
{
    volatile int stack_anchor = 0;
    gc_thread_attach((void *)&stack_anchor);
    tsan_inc_worker_arg_t *w = (tsan_inc_worker_arg_t *)arg;

    void **churn = (void **)gc_alloc(64 * sizeof(void *));
    for (size_t r = 0; r < 180; ++r) {
        /* Concurrently mutate old live nursery nodes (firing HEADER_REMEMBERED_BIT write barrier)
         * while allocating new nursery objects (triggering concurrent lazy Major nursery sweeps). */
        for (size_t k = 0; k < 16; ++k) {
            size_t idx = w->start + ((r * 131u + k * 17u) % w->count);
            uintptr_t *node = w->nodes[idx];
            void *fresh = gc_alloc_atomic(32);
            uint64_t magic = 0xAA000000ULL | ((uint64_t)w->tid << 20) | (uint64_t)idx;
            memcpy(fresh, &magic, sizeof(magic));
            __atomic_store_n(&node[0], (uintptr_t)fresh, __ATOMIC_RELAXED);
            gc_write_barrier(node);
        }
        for (size_t g = 0; g < 48; ++g) {
            void *leaf = gc_alloc_atomic(24);
            uintptr_t *tmp = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
            tmp[0] = (uintptr_t)leaf;
            tmp[1] = g;
        }
        churn[r & 63u] = gc_alloc_atomic(16384);
        gc_write_barrier(churn);
    }
    (void)churn;
    gc_thread_detach();
    return NULL;
}

static void run_tsan_parallel_inc_and_lazy_sweep(void)
{
    volatile int stack_anchor = 0;
    gc_init_with_stack(32768, (void *)&stack_anchor);
    gc_enable_generational();
    gc_set_thresholds(256u * 1024u, 2u * 1024u * 1024u);
    gc_set_percent(20u);

    /* Retain >9 MiB of scannable nursery graph (>8 MiB PMARK_MIN_SCANNABLE_BYTES)
     * so parallel _pmark workers AND lazy Major nursery sweep BOTH engage under TSan! */
    const size_t N_NODES = 240000; /* 240k x 40B = ~9.6 MiB scannable nursery live */
    uintptr_t **nodes = (uintptr_t **)gc_alloc(N_NODES * sizeof(uintptr_t *));
    for (size_t i = 0; i < N_NODES; ++i) {
        uintptr_t *node = (uintptr_t *)gc_alloc_masked(32, 0x3ULL);
        node[0] = 0;
        node[1] = (i > 0) ? (uintptr_t)nodes[i - 1] : 0;
        node[2] = 0x55AA0000ULL + i;
        node[3] = i;
        nodes[i] = node;
        gc_write_barrier_slot(nodes, &nodes[i], sizeof(uintptr_t));
    }

    gc_collect_major();
    size_t live0 = gc_heap_live_bytes();
    assert(live0 >= 8u * 1024u * 1024u);
    size_t major_base = gc_major_collection_count();

    const size_t N_THREADS = 3;
    pthread_t thrs[3];
    tsan_inc_worker_arg_t args[3];
    size_t chunk = N_NODES / N_THREADS;
    for (size_t t = 0; t < N_THREADS; ++t) {
        args[t].nodes = nodes;
        args[t].start = t * chunk;
        args[t].count = chunk;
        args[t].tid = t + 1;
        assert(pthread_create(&thrs[t], NULL, tsan_inc_mutator_worker, &args[t]) == 0);
    }

    /* Main thread also allocates & drives incremental slices */
    for (size_t r = 0; r < 120; ++r) {
        for (size_t g = 0; g < 64; ++g) {
            void *leaf = gc_alloc_atomic(24);
            uintptr_t *tmp = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
            tmp[0] = (uintptr_t)leaf;
            tmp[1] = g;
        }
    }

    /* Wrap blocking pthread_join in GC blocking section so workers can run STW GC while main joins */
    jmp_buf join_regs;
    setjmp(join_regs);
    gc_enter_blocking(&join_regs);
    for (size_t t = 0; t < N_THREADS; ++t) {
        assert(pthread_join(thrs[t], NULL) == 0);
    }
    gc_leave_blocking();

    assert(gc_inc_mark_slice_count() >= 10);
    assert(gc_major_collection_count() > major_base);
    assert(gc_heap_live_bytes() >= 8u * 1024u * 1024u);

    /* Verify all 240k nodes and every mutated leaf payload survived intact */
    for (size_t i = 0; i < N_NODES; ++i) {
        assert(nodes[i][2] == 0x55AA0000ULL + i);
        assert(nodes[i][3] == i);
        uintptr_t p = nodes[i][0];
        if (p != 0) {
            uint64_t got = 0;
            memcpy(&got, (const void *)p, sizeof(got));
            assert((got & 0xFF000000ULL) == 0xAA000000ULL);
            assert((got & 0xFFFFFULL) == (uint64_t)i);
        }
    }
    puts("GC_TSAN_INC_LAZY_OK");
}

typedef struct {
    volatile int *stop_flag;
    size_t tid;
} tsan_idle_worker_arg_t;

static void *tsan_idle_toggle_worker(void *arg)
{
    volatile int stack_anchor = 0;
    gc_thread_attach((void *)&stack_anchor);
    tsan_idle_worker_arg_t *w = (tsan_idle_worker_arg_t *)arg;
    size_t iters = 0;
    while (__atomic_load_n(w->stop_flag, __ATOMIC_ACQUIRE) == 0 && iters < 2000) {
        /* Allocate briefly, then enter/leave THR_IDLE with zero live roots */
        void *tmp = gc_alloc_atomic_uninit(24);
        memset(tmp, (int)(w->tid & 0xFF), 24);
        gc_enter_idle();
        /* Brief spin/yield while idle during concurrent STW GCs */
        for (volatile int k = 0; k < 200; ++k) {}
        gc_leave_idle();
        iters++;
    }
    gc_thread_detach();
    return NULL;
}

#define TSAN_MINOR_ROUNDS   400u
#define TSAN_MINOR_RING_LEN 128u
#define TSAN_MINOR_DEPTH    32u

typedef struct {
    uintptr_t **ring;
    size_t ring_len;
    size_t tid;
} tsan_minor_worker_arg_t;

static void *tsan_parallel_minor_worker(void *arg)
{
    volatile int stack_anchor = 0;
    gc_thread_attach((void *)&stack_anchor);
    tsan_minor_worker_arg_t *w = (tsan_minor_worker_arg_t *)arg;

    for (size_t r = 0; r < TSAN_MINOR_ROUNDS; ++r) {
        /* 256B masked nodes x 32 depth = 8 KiB/chain -> 128-slot ring holds ~1 MiB/worker (~4 MiB
         * across 4 workers, >= 16 marked dirty nurseries per Minor so BOTH PWORK_MARK_MINOR and
         * PWORK_NURSERY_MINOR_SWEEP reliably engage alongside multicore noscan spare slabs). */
        uintptr_t *prev = NULL;
        for (size_t d = 0; d < TSAN_MINOR_DEPTH; ++d) {
            void *leaf = gc_alloc_atomic_uninit(40);
            uint64_t tag = 0xBB000000ULL | ((uint64_t)w->tid << 20) | ((uint64_t)r << 8) | (uint64_t)d;
            memcpy(leaf, &tag, sizeof(tag));
            uintptr_t *node = (uintptr_t *)gc_alloc_masked(248, 0x3ULL);
            node[0] = (uintptr_t)leaf;
            node[1] = (uintptr_t)prev;
            node[2] = tag;
            node[3] = d;
            prev = node;
        }
        size_t slot = r % w->ring_len;
        __atomic_store_n(&w->ring[slot], prev, __ATOMIC_RELEASE);
        gc_write_barrier_slot(w->ring, &w->ring[slot], sizeof(uintptr_t *));
    }
    gc_thread_detach();
    return NULL;
}

static void run_tsan_parallel_minor_and_idle(void)
{
    gc_init(32768);
    gc_enable_generational();
    /* 6 MiB minor threshold across 4 workers ensures >= 20 dirty nurseries (~17+ marked) per Minor,
     * engaging both parallel Minor Mark and parallel Minor Nursery Sweep (>= 16 dirty nurseries). */
    gc_set_thresholds(6u * 1024u * 1024u, 64u * 1024u * 1024u);

    const size_t N_WORKERS = 4;
    const size_t RING_LEN = TSAN_MINOR_RING_LEN;
    uintptr_t **rings[4];
    int64_t ring_handles[4];
    for (size_t t = 0; t < N_WORKERS; ++t) {
        rings[t] = (uintptr_t **)gc_alloc(RING_LEN * sizeof(uintptr_t *));
        ring_handles[t] = gc_handle_new(rings[t]);
    }
    /* Promote rings to old gen so mutations hit write barriers & drive Minor remset + parallel minor mark */
    gc_collect_major();

    size_t minor_before = gc_minor_collection_count();
    volatile int stop_idle = 0;
    pthread_t idle_thrs[2];
    tsan_idle_worker_arg_t idle_args[2];
    for (size_t i = 0; i < 2; ++i) {
        idle_args[i].stop_flag = &stop_idle;
        idle_args[i].tid = i + 1;
        assert(pthread_create(&idle_thrs[i], NULL, tsan_idle_toggle_worker, &idle_args[i]) == 0);
    }

    pthread_t thrs[4];
    tsan_minor_worker_arg_t args[4];
    for (size_t t = 0; t < N_WORKERS; ++t) {
        args[t].ring = rings[t];
        args[t].ring_len = RING_LEN;
        args[t].tid = t + 1;
        assert(pthread_create(&thrs[t], NULL, tsan_parallel_minor_worker, &args[t]) == 0);
    }

    jmp_buf join_regs;
    setjmp(join_regs);
    gc_enter_blocking(&join_regs);
    for (size_t t = 0; t < N_WORKERS; ++t) {
        assert(pthread_join(thrs[t], NULL) == 0);
    }
    __atomic_store_n(&stop_idle, 1, __ATOMIC_RELEASE);
    for (size_t i = 0; i < 2; ++i) {
        assert(pthread_join(idle_thrs[i], NULL) == 0);
    }
    gc_leave_blocking();

    assert(gc_minor_collection_count() > minor_before);
    /* Verify exact deterministic tag for each (worker, slot, depth) — rejects stale earlier chains */
    for (size_t t = 0; t < N_WORKERS; ++t) {
        for (size_t s = 0; s < RING_LEN; ++s) {
            size_t last_r = ((TSAN_MINOR_ROUNDS - 1u - s) / RING_LEN) * RING_LEN + s;
            uintptr_t *cur = rings[t][s];
            assert(cur != NULL);
            size_t len = 0;
            while (cur != NULL) {
                assert(len < TSAN_MINOR_DEPTH);
                size_t expected_d = TSAN_MINOR_DEPTH - 1u - len;
                uint64_t expected_tag = 0xBB000000ULL
                                      | ((uint64_t)(t + 1) << 20)
                                      | ((uint64_t)last_r << 8)
                                      | (uint64_t)expected_d;
                assert(cur[2] == expected_tag);
                assert(cur[3] == expected_d);
                uint64_t leaf_tag = 0;
                memcpy(&leaf_tag, (const void *)cur[0], sizeof(leaf_tag));
                assert(leaf_tag == expected_tag);
                cur = (uintptr_t *)cur[1];
                len++;
            }
            assert(len == TSAN_MINOR_DEPTH);
        }
    }
    gc_collect_major();
    assert(gc_heap_live_bytes() > 0);
    for (size_t t = 0; t < N_WORKERS; ++t) {
        gc_handle_free(ring_handles[t]);
    }

    /* Phase 2: deterministic verification of parallel Minor Mark (>= 8 MiB young allocs),
     * parallel Minor Nursery Sweep (>= 16 marked dirty nurseries), and Major-only counter
     * isolation (parallel Major PWORK_MARK must NOT increment parallel Minor counters). */
    const size_t DET_CHAINS = 32u;
    const size_t DET_DEPTH = 1152u; /* 32 * 1152 * 256B = 9 MiB (~36 fresh dirty nurseries) */
    uintptr_t **det_roots = (uintptr_t **)gc_alloc(DET_CHAINS * sizeof(uintptr_t *));
    int64_t det_handle = gc_handle_new(det_roots);
    gc_collect_major();
    gc_set_thresholds(128u * 1024u * 1024u, 256u * 1024u * 1024u);

    size_t minor_det = gc_minor_collection_count();
    size_t major_det = gc_major_collection_count();
    size_t pmark_det = gc_parallel_minor_mark_count();
    size_t psweep_det = gc_parallel_minor_sweep_count();

    for (size_t c = 0; c < DET_CHAINS; ++c) {
        uintptr_t *prev = NULL;
        for (size_t d = 0; d < DET_DEPTH; ++d) {
            uintptr_t *node = (uintptr_t *)gc_alloc_masked(248, 0x2ULL);
            uint64_t tag = 0xCC000000ULL | ((uint64_t)c << 16) | (uint64_t)d;
            node[0] = 0;
            node[1] = (uintptr_t)prev;
            node[2] = tag;
            prev = node;
            if ((d & 7u) == 0u) {
                /* Mix in short-lived young nursery garbage so parallel Minor sweep reclaims lines too */
                uintptr_t *dead = (uintptr_t *)gc_alloc_masked(248, 0x2ULL);
                dead[1] = 0;
            }
        }
        det_roots[c] = prev;
        gc_write_barrier_slot(det_roots, &det_roots[c], sizeof(uintptr_t *));
    }
    /* High threshold guarantees no collection fired while populating 36+ fresh dirty nurseries */
    assert(gc_minor_collection_count() == minor_det);
    assert(gc_major_collection_count() == major_det);

    /* Lower Minor threshold below 9+ MiB already allocated and trigger one deterministic Minor */
    gc_set_thresholds(4u * 1024u * 1024u, 256u * 1024u * 1024u);
    for (size_t k = 0; k < 2048u && gc_minor_collection_count() == minor_det; ++k) {
        uintptr_t *dead = (uintptr_t *)gc_alloc_masked(248, 0x2ULL);
        dead[1] = 0;
    }
    assert(gc_minor_collection_count() == minor_det + 1u);
    assert(gc_major_collection_count() == major_det);
    assert(gc_parallel_minor_mark_count() == pmark_det + 1u);
    assert(gc_parallel_minor_sweep_count() == psweep_det + 1u);

    /* Verify all 9 MiB of live chains survived parallel Minor Mark + Sweep intact */
    for (size_t c = 0; c < DET_CHAINS; ++c) {
        uintptr_t *cur = det_roots[c];
        size_t len = 0;
        while (cur != NULL) {
            assert(len < DET_DEPTH);
            size_t expected_d = DET_DEPTH - 1u - len;
            uint64_t expected_tag = 0xCC000000ULL | ((uint64_t)c << 16) | (uint64_t)expected_d;
            assert(cur[2] == expected_tag);
            cur = (uintptr_t *)cur[1];
            len++;
        }
        assert(len == DET_DEPTH);
    }

    /* Major-only counter isolation: with >= 9 MiB live scannable bytes, gc_collect_major()
     * engages parallel Major (PWORK_MARK) and must NOT increment parallel Minor counters. */
    size_t major_iso = gc_major_collection_count();
    size_t minor_iso = gc_minor_collection_count();
    size_t pmark_iso = gc_parallel_minor_mark_count();
    size_t psweep_iso = gc_parallel_minor_sweep_count();
    gc_collect_major();
    assert(gc_major_collection_count() == major_iso + 1u);
    assert(gc_minor_collection_count() == minor_iso);
    assert(gc_parallel_minor_mark_count() == pmark_iso);
    assert(gc_parallel_minor_sweep_count() == psweep_iso);

    gc_handle_free(det_handle);
    gc_set_thresholds(6u * 1024u * 1024u, 64u * 1024u * 1024u);
    gc_collect_major();
    puts("GC_TSAN_PARALLEL_MINOR_IDLE_OK");
}

static struct {
    uint32_t desc_id;
    uint32_t bitmap_words;
    uint64_t bitmap[1];
} g_arr_stride1_desc = { 0u, GC_TDESC_ARRAY_FLAG | 1u, { 0x1ULL } };

static struct {
    uint32_t desc_id;
    uint32_t bitmap_words;
    uint64_t bitmap[1];
} g_arr_stride3_ends_desc = { 0u, GC_TDESC_ARRAY_FLAG | 3u, { 0x5ULL } };

static struct {
    uint32_t desc_id;
    uint32_t bitmap_words;
    uint64_t bitmap[2];
} g_arr_stride70_desc = { 0u, GC_TDESC_ARRAY_FLAG | 70u, { 0x1ULL, (1ULL << 4) } };

static struct {
    uint32_t desc_id;
    uint32_t bitmap_words;
    uint64_t bitmap[1];
} g_arr_stride0_invalid_desc = { 0u, GC_TDESC_ARRAY_FLAG | 0u, { 0x1ULL } };

static __attribute__((noinline)) uintptr_t alloc_dead_atomic_addr_for_false_retention(void)
{
    /* Allocate a 64 KiB large noscan object whose address will be stored ONLY in non-pointer
     * integer slots of a typed array; exact scanning must NOT retain it! */
    volatile uintptr_t addr = (uintptr_t)gc_alloc_atomic(65536);
    return addr;
}

static void test_typedesc_array_exact_scan_and_cards(void)
{
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        volatile int stack_anchor = 0;
        setenv("SIDRA_GC_POISON", "1", 1);
        setenv("SIDRA_GC_VERIFY_WB", "1", 1);
        setenv("SIDRA_GC_STRESS", "0", 1);
        gc_init_with_stack(8192, (void *)&stack_anchor);
        gc_enable_generational();

        /* 1. Guarded fallback: stride==0 array descriptor falls back cleanly to gc_alloc */
        uintptr_t *fb = (uintptr_t *)gc_alloc_typed_array(32, (gc_type_desc_t *)&g_arr_stride0_invalid_desc);
        assert(fb != NULL);
        fb[0] = 1;

        /* 2. Small nursery/slab + large card-table arrays across stride 1, stride 3, and stride 70 (>64) */
        const size_t N1 = 16u;
        const size_t N3 = 512u;  /* 1 + 512*3 = 1537 words (> 12 KiB, 25 cards; elem 42 straddles card 1/2!) */
        const size_t N70 = 16u;  /* 1 + 16*70 = 1121 words (> 8 KiB, 18 cards; elems span multiple cards!) */

        uintptr_t *a1 = (uintptr_t *)gc_alloc_typed_array((1u + N1) * sizeof(uintptr_t), (gc_type_desc_t *)&g_arr_stride1_desc);
        uintptr_t *a3 = (uintptr_t *)gc_alloc_typed_array((1u + N3 * 3u) * sizeof(uintptr_t), (gc_type_desc_t *)&g_arr_stride3_ends_desc);
        uintptr_t *a70 = (uintptr_t *)gc_alloc_typed_array((1u + N70 * 70u) * sizeof(uintptr_t), (gc_type_desc_t *)&g_arr_stride70_desc);
        a1[0] = (uintptr_t)N1;
        a3[0] = (uintptr_t)N3;
        a70[0] = (uintptr_t)N70;

        int64_t h1 = gc_handle_new(a1);
        int64_t h3 = gc_handle_new(a3);
        int64_t h70 = gc_handle_new(a70);
        gc_collect_major(); /* Promote all 3 arrays to Old */

        /* Phase A: Per-card dirty scan (`gc_write_barrier_slot`, `card_all_dirty == 0`) verified by
         * an explicit Minor GC (with Major count held constant) under WB shadow verifier + poison. */
        gc_set_thresholds(64u * 1024u, 256u * 1024u * 1024u);
        size_t minor_a = gc_minor_collection_count();
        size_t major_a = gc_major_collection_count();

        for (size_t i = 0; i < N1; ++i) {
            uint64_t *leaf = (uint64_t *)gc_alloc_atomic(16);
            leaf[0] = 0x11000000ULL + i;
            a1[1u + i] = (uintptr_t)leaf;
            gc_write_barrier_slot(a1, &a1[1u + i], sizeof(uintptr_t));
        }
        /* Straddling indices for stride=3: elem 20 (words 61..63), elem 21 (64..66), elem 42 (127..129), elem 511 */
        const size_t idx3[] = { 0u, 20u, 21u, 42u, 63u, 64u, 255u, 511u };
        for (size_t k = 0; k < sizeof(idx3) / sizeof(idx3[0]); ++k) {
            size_t e = idx3[k];
            uint64_t *p0 = (uint64_t *)gc_alloc_atomic(16);
            uint64_t *p2 = (uint64_t *)gc_alloc_atomic(16);
            p0[0] = 0x33000000ULL + e;
            p2[0] = 0x33800000ULL + e;
            size_t base = 1u + e * 3u;
            a3[base + 0u] = (uintptr_t)p0;
            a3[base + 1u] = (uintptr_t)(0xDEAD0000ULL + e); /* non-pointer word */
            a3[base + 2u] = (uintptr_t)p2;
            gc_write_barrier_slot(a3, &a3[base], 3u * sizeof(uintptr_t));
        }
        /* Stride=70 (>64 words): pointers at offset 0 and offset 68 (bit 4 of bitmap[1]) */
        for (size_t e = 0; e < N70; ++e) {
            uint64_t *p0 = (uint64_t *)gc_alloc_atomic(16);
            uint64_t *p68 = (uint64_t *)gc_alloc_atomic(16);
            p0[0] = 0x70000000ULL + e;
            p68[0] = 0x70800000ULL + e;
            size_t base = 1u + e * 70u;
            a70[base + 0u] = (uintptr_t)p0;
            a70[base + 33u] = (uintptr_t)(0xBEEF0000ULL + e); /* non-pointer word */
            a70[base + 68u] = (uintptr_t)p68;
            gc_write_barrier_slot(a70, &a70[base], 70u * sizeof(uintptr_t));
        }

        /* Trigger Minor GC with owner thread idle (so no stack/register can accidentally retain
         * young children — ONLY the exact per-card array scan keeps them alive!). */
        trigger_minor_with_owner_idle((void *)&stack_anchor);
        assert(gc_minor_collection_count() > minor_a);
        assert(gc_major_collection_count() == major_a);
        assert(gc_wb_verify_count() == gc_minor_collection_count());

        /* Verify all young children survived per-card Minor GC + poison intact */
        for (size_t i = 0; i < N1; ++i) {
            uint64_t *leaf = (uint64_t *)a1[1u + i];
            assert(leaf != NULL && leaf[0] == 0x11000000ULL + i);
        }
        for (size_t k = 0; k < sizeof(idx3) / sizeof(idx3[0]); ++k) {
            size_t e = idx3[k];
            size_t base = 1u + e * 3u;
            uint64_t *p0 = (uint64_t *)a3[base + 0u];
            uint64_t *p2 = (uint64_t *)a3[base + 2u];
            assert(p0 != NULL && p0[0] == 0x33000000ULL + e);
            assert(p2 != NULL && p2[0] == 0x33800000ULL + e);
        }
        for (size_t e = 0; e < N70; ++e) {
            size_t base = 1u + e * 70u;
            uint64_t *p0 = (uint64_t *)a70[base + 0u];
            uint64_t *p68 = (uint64_t *)a70[base + 68u];
            assert(p0 != NULL && p0[0] == 0x70000000ULL + e);
            assert(p68 != NULL && p68[0] == 0x70800000ULL + e);
        }

        /* Phase B: `card_all_dirty` full-scan path (`gc_write_barrier` coarse barrier) verified by
         * a second explicit Minor GC (again with Major count held constant). */
        size_t minor_b = gc_minor_collection_count();
        size_t major_b = gc_major_collection_count();
        for (size_t k = 0; k < sizeof(idx3) / sizeof(idx3[0]); ++k) {
            size_t e = idx3[k];
            uint64_t *p0 = (uint64_t *)gc_alloc_atomic(16);
            uint64_t *p2 = (uint64_t *)gc_alloc_atomic(16);
            p0[0] = 0x44000000ULL + e;
            p2[0] = 0x44800000ULL + e;
            size_t base = 1u + e * 3u;
            a3[base + 0u] = (uintptr_t)p0;
            a3[base + 2u] = (uintptr_t)p2;
        }
        gc_write_barrier(a3);
        for (size_t e = 0; e < N70; ++e) {
            uint64_t *p0 = (uint64_t *)gc_alloc_atomic(16);
            uint64_t *p68 = (uint64_t *)gc_alloc_atomic(16);
            p0[0] = 0x80000000ULL + e;
            p68[0] = 0x80800000ULL + e;
            size_t base = 1u + e * 70u;
            a70[base + 0u] = (uintptr_t)p0;
            a70[base + 68u] = (uintptr_t)p68;
        }
        gc_write_barrier(a70);
        trigger_minor_with_owner_idle((void *)&stack_anchor);
        assert(gc_minor_collection_count() > minor_b);
        assert(gc_major_collection_count() == major_b);
        assert(gc_wb_verify_count() == gc_minor_collection_count());

        /* Phase C: False-retention proof — store raw address of a 64 KiB dead object ONLY in
         * non-pointer slots (element word 1 of a3 & element word 33 of a70), WITHOUT pinning it. */
        gc_collect_major();
        size_t live_before = gc_heap_live_bytes();
        uintptr_t forged_dead = alloc_dead_atomic_addr_for_false_retention();
        a3[1u + 42u * 3u + 1u] = forged_dead;
        a70[1u + 5u * 70u + 33u] = forged_dead;
        forged_dead = 0;
        for (int r = 0; r < 64; ++r) {
            volatile void *churn = gc_alloc_atomic(256);
            (void)churn;
        }
        gc_collect_major();
        size_t live_after = gc_heap_live_bytes();
        /* Exact array bitmap must NOT have retained the 64 KiB dead object via non-pointer slots */
        assert(live_after <= live_before + 4096u);

        /* Verify Phase B live children survived Minor + Major GC + poison intact */
        for (size_t i = 0; i < N1; ++i) {
            uint64_t *leaf = (uint64_t *)a1[1u + i];
            assert(leaf != NULL && leaf[0] == 0x11000000ULL + i);
        }
        for (size_t k = 0; k < sizeof(idx3) / sizeof(idx3[0]); ++k) {
            size_t e = idx3[k];
            size_t base = 1u + e * 3u;
            uint64_t *p0 = (uint64_t *)a3[base + 0u];
            uint64_t *p2 = (uint64_t *)a3[base + 2u];
            assert(p0 != NULL && p0[0] == 0x44000000ULL + e);
            assert(p2 != NULL && p2[0] == 0x44800000ULL + e);
        }
        for (size_t e = 0; e < N70; ++e) {
            size_t base = 1u + e * 70u;
            uint64_t *p0 = (uint64_t *)a70[base + 0u];
            uint64_t *p68 = (uint64_t *)a70[base + 68u];
            assert(p0 != NULL && p0[0] == 0x80000000ULL + e);
            assert(p68 != NULL && p68[0] == 0x80800000ULL + e);
        }

        gc_handle_free(h1);
        gc_handle_free(h3);
        gc_handle_free(h70);
        _exit(0);
    }

    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        fprintf(stderr, "FAIL [test_typedesc_array_exact_scan_and_cards]: child exited with status=0x%x\n", status);
        exit(1);
    }
}

static void *evac_global_root_slot = NULL;
static volatile int evac_cleanup_ran = 0;

#define EVAC_TOK_KEY ((uintptr_t)0x5A5A5A5A5A5A5A5AULL)

static inline uintptr_t evac_obfuscate(uintptr_t p)
{
    return p ^ EVAC_TOK_KEY;
}

static void evac_noop_cleanup(void *arg)
{
    (void)arg;
    evac_cleanup_ran++;
}

__attribute__((noinline)) static void evac_scrub_stack(void)
{
    volatile uintptr_t pad[128];
    for (size_t i = 0; i < 128; ++i) {
        pad[i] = 0;
    }
    (void)pad[0];
}

__attribute__((noinline)) static void evac_fill_nursery_garbage(void)
{
    /* Fill >245 KiB of dead nursery objects so the next allocation lands in a fresh 256 KiB nursery */
    for (size_t g = 0; g < 1100; ++g) {
        uintptr_t *dead = (uintptr_t *)gc_alloc_masked(224, 0ULL);
        dead[0] = g;
    }
}

__attribute__((noinline)) static uintptr_t evac_alloc_pinned_into_global(void)
{
    evac_fill_nursery_garbage();
    uintptr_t *p = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
    p[0] = 0;
    p[1] = 0x33330003ULL;
    evac_global_root_slot = (void *)p;
    gc_register_root(&evac_global_root_slot);
    return evac_obfuscate((uintptr_t)p);
}

__attribute__((noinline)) static uintptr_t evac_alloc_pinned_into_handle(int64_t *h_out)
{
    evac_fill_nursery_garbage();
    uintptr_t *p = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
    p[0] = 0;
    p[1] = 0x44440004ULL;
    *h_out = gc_handle_new(p);
    return evac_obfuscate((uintptr_t)p);
}

__attribute__((noinline)) static uintptr_t evac_alloc_pinned_into_conservative(uintptr_t *cons_holder)
{
    evac_fill_nursery_garbage();
    uintptr_t *p = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
    p[0] = 0;
    p[1] = 0x55550005ULL;
    cons_holder[7] = (uintptr_t)p;
    gc_write_barrier(cons_holder);
    return evac_obfuscate((uintptr_t)p);
}

__attribute__((noinline)) static uintptr_t evac_alloc_pinned_into_cleanup(
    uintptr_t *cleanup_keeper, int64_t *tok_out)
{
    evac_fill_nursery_garbage();
    uintptr_t *p = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
    p[0] = 0;
    p[1] = 0x66660006ULL;
    *tok_out = gc_cleanup_register(p, evac_noop_cleanup, NULL, 64);
    cleanup_keeper[0] = (uintptr_t)p;
    gc_write_barrier(cleanup_keeper);
    return evac_obfuscate((uintptr_t)p);
}

__attribute__((noinline)) static void evac_build_sparse_chain_into_holders(
    uintptr_t *slab_holder,
    uintptr_t *large_arr_holder,
    uintptr_t *scoped_arr_holder,
    sdr_scanned_region_t *region,
    uintptr_t *pin_stack,
    uintptr_t *orig_head_tok_out,
    uint64_t **rnode_out)
{
    const size_t N_NURSERIES = 44;
    uintptr_t head = 0;
    for (size_t i = 0; i < N_NURSERIES; ++i) {
        evac_fill_nursery_garbage();
        uint64_t *leaf = (uint64_t *)gc_alloc_atomic(24);
        leaf[0] = 0xE7AC0000ULL + i;
        /* 32B masked nursery node: word 0 = next ptr, word 1 = leaf ptr, word 2 = magic, word 3 = index */
        uintptr_t *node = (uintptr_t *)gc_alloc_masked(32, 0x3ULL);
        node[0] = head;
        node[1] = (uintptr_t)leaf;
        node[2] = 0xCAFE0000ULL + i;
        node[3] = i;
        head = (uintptr_t)node;
    }
    /* Push one more nursery of garbage so the last node's nursery is retired (!owned) */
    evac_fill_nursery_garbage();

    slab_holder[0] = head;
    gc_write_barrier(slab_holder);

    large_arr_holder[1] = head;
    gc_write_barrier(large_arr_holder);

    scoped_arr_holder[1] = head;
    gc_write_barrier(scoped_arr_holder);

    /* Store head in a scanned region node with word-0 outbound pointer (mask=1, words=2) */
    uint64_t *rnode = (uint64_t *)sdr_region_scanned_alloc(region, (1ULL << 8) | 2ULL);
    rnode[0] = (uint64_t)head;
    rnode[1] = 0x12345678ULL;

    /* Also have pinned objects point into the evacuated chain so we verify fixup INSIDE pinned nurseries! */
    pin_stack[0] = head;
    gc_write_barrier(pin_stack);
    ((uintptr_t *)evac_global_root_slot)[0] = head;
    gc_write_barrier(evac_global_root_slot);

    /* Return XOR-obfuscated token so caller's stack cannot conservatively pin `head` */
    *orig_head_tok_out = evac_obfuscate(head);
    *rnode_out = rnode;
}

static void evac_verify_chain(uintptr_t head, size_t expected_len)
{
    uintptr_t cur = head;
    for (size_t step = 0; step < expected_len; ++step) {
        size_t expected_idx = expected_len - 1u - step;
        assert(cur != 0);
        uintptr_t *node = (uintptr_t *)cur;
        assert(node[2] == 0xCAFE0000ULL + expected_idx);
        assert(node[3] == expected_idx);
        uint64_t *leaf = (uint64_t *)node[1];
        assert(leaf != NULL && leaf[0] == 0xE7AC0000ULL + expected_idx);
        cur = node[0];
    }
    assert(cur == 0);
}

/* Re-entrant cleanup dispatch pinning test state */
static uintptr_t *reent_arg_holder = NULL;
static uintptr_t reent_arg1_tok = 0;
static uintptr_t reent_arg2_tok = 0;
static volatile int reent_cb1_ran = 0;
static volatile int reent_cb2_ran = 0;

static void evac_reentrant_cb2(void *arg)
{
    uintptr_t *p = (uintptr_t *)arg;
    assert(p != NULL);
    assert(evac_obfuscate((uintptr_t)p) == reent_arg2_tok);
    assert(reent_arg_holder[1] == (uintptr_t)p);
    assert(p[1] == 0xC1EA0002ULL);
    reent_cb2_ran++;
}

__attribute__((noinline)) static void evac_reentrant_stage_sparse(uintptr_t *holder)
{
    /* Exceed the ~6 recyclable pinned nurseries so >= 12 brand-new unpinned sparse nurseries
     * are guaranteed to be created and evacuated during the nested Major GC. */
    for (size_t i = 0; i < 20; ++i) {
        evac_fill_nursery_garbage();
        uintptr_t *tmp = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
        tmp[0] = holder[2];
        tmp[1] = 0xD00D0000ULL + i;
        holder[2] = (uintptr_t)tmp;
        gc_write_barrier(holder);
    }
    evac_fill_nursery_garbage();
}

static void evac_reentrant_cb1(void *arg)
{
    uintptr_t *p = (uintptr_t *)arg;
    assert(p != NULL);
    assert(evac_obfuscate((uintptr_t)p) == reent_arg1_tok);
    assert(reent_arg_holder[0] == (uintptr_t)p);
    assert(p[1] == 0xC1EA0001ULL);
    assert(reent_cb2_ran == 0);
    reent_cb1_ran++;

    /* Allocate sparse nurseries & re-enter Major GC while cb1 is in-flight AND cb2 is still pending!
     * Same-thread re-entrancy guard MUST prevent cb2 from running recursively before cb1 returns,
     * and both arg1 (in-flight) and arg2 (still pending) MUST remain pinned and un-moved even
     * while the nested Major GC evacuates & poisons the newly-allocated sparse nurseries. */
    evac_reentrant_stage_sparse(reent_arg_holder);
    evac_scrub_stack();
    assert(reent_cb2_ran == 0);

    size_t recl_before = gc_evac_nurseries_reclaimed();
    gc_collect_major();
    assert(gc_evac_nurseries_reclaimed() >= recl_before + 8u);
    assert(reent_cb2_ran == 0);

    assert(evac_obfuscate(reent_arg_holder[0]) == reent_arg1_tok);
    assert(((uintptr_t *)reent_arg_holder[0])[1] == 0xC1EA0001ULL);
    assert(evac_obfuscate(reent_arg_holder[1]) == reent_arg2_tok);
}

__attribute__((noinline)) static void evac_setup_reentrant_cleanups(uintptr_t *holder)
{
    /* Allocate arg1 and arg2 in separate sparse nurseries kept alive ONLY by exact slab holder */
    evac_fill_nursery_garbage();
    uintptr_t *arg1 = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
    arg1[0] = 0;
    arg1[1] = 0xC1EA0001ULL;
    holder[0] = (uintptr_t)arg1;
    gc_write_barrier(holder);
    reent_arg1_tok = evac_obfuscate((uintptr_t)arg1);

    evac_fill_nursery_garbage();
    uintptr_t *arg2 = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
    arg2[0] = 0;
    arg2[1] = 0xC1EA0002ULL;
    holder[1] = (uintptr_t)arg2;
    gc_write_barrier(holder);
    reent_arg2_tok = evac_obfuscate((uintptr_t)arg2);

    /* Allocate two ephemeral owners and register cleanups (note LIFO active list ->
     * register cb2 first so cb1 is pushed onto pending list ahead of cb2). */
    evac_fill_nursery_garbage();
    uintptr_t *owner2 = (uintptr_t *)gc_alloc_masked(32, 0ULL);
    owner2[0] = 2;
    (void)gc_cleanup_register(owner2, evac_reentrant_cb2, arg2, 64);

    uintptr_t *owner1 = (uintptr_t *)gc_alloc_masked(32, 0ULL);
    owner1[0] = 1;
    (void)gc_cleanup_register(owner1, evac_reentrant_cb1, arg1, 64);

    /* Retire arg2's & owners' nurseries so arg1/arg2 would be eligible for evacuation if not pinned */
    evac_fill_nursery_garbage();
}

static void test_immix_evacuation_compaction_and_pinning(void)
{
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        volatile int stack_anchor = 0;
        setenv("SIDRA_GC_STRESS", "0", 1);
        setenv("SIDRA_GC_POISON", "1", 1);
        setenv("SIDRA_GC_VERIFY_WB", "1", 1);
        setenv("SIDRA_GC_EVAC_ALWAYS", "1", 1);
        setenv("SIDRA_GC_NO_EVAC", "0", 1);
        gc_init_with_stack(65536, (void *)&stack_anchor);
        gc_enable_generational();
        gc_set_thresholds(64u * 1024u * 1024u, 128u * 1024u * 1024u);

        /* Verify re-entrant cleanup dispatch keeps both in-flight & still-pending cleanup args pinned */
        reent_arg_holder = (uintptr_t *)gc_alloc_masked(1024, 0x7ULL);
        reent_arg_holder[0] = reent_arg_holder[1] = reent_arg_holder[2] = 0;
        gc_register_root((void **)&reent_arg_holder);
        evac_setup_reentrant_cleanups(reent_arg_holder);
        evac_scrub_stack();
        gc_collect_major();
        assert(reent_cb1_ran == 1);
        assert(reent_cb2_ran == 1);
        assert(evac_obfuscate(reent_arg_holder[0]) == reent_arg1_tok);
        assert(evac_obfuscate(reent_arg_holder[1]) == reent_arg2_tok);

        /* Holders in slab, large typed array, scoped ptr array, and scanned region */
        uintptr_t *slab_holder = (uintptr_t *)gc_alloc_masked(1024, 0x1ULL);
        slab_holder[0] = 0;

        static gc_type_desc_t arr_ptr_desc = { 0, GC_TDESC_ARRAY_FLAG | 1u, { 1ULL } };
        uintptr_t *large_arr = (uintptr_t *)gc_alloc_typed_array(2048 * sizeof(uintptr_t), &arr_ptr_desc);
        large_arr[0] = 2047;

        uintptr_t *scoped_arr = (uintptr_t *)sdr_scoped_ptr_alloc(4, (int64_t)sizeof(uintptr_t), NULL, 1);
        sdr_scanned_region_t region = {0};
        sdr_region_scanned_enter(&region);

        /* 6 distinct pinned nurseries; non-stack categories return XOR-obfuscated tokens
         * from noinline helpers so the caller stack cannot accidentally pin them. */
        evac_fill_nursery_garbage();
        uintptr_t *pin_stack = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
        pin_stack[0] = 0;
        pin_stack[1] = 0x11110001ULL;
        uintptr_t pin_stack_tok = evac_obfuscate((uintptr_t)pin_stack);

        evac_fill_nursery_garbage();
        uintptr_t *pin_interior_base = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
        pin_interior_base[0] = 0;
        pin_interior_base[2] = 0x22220002ULL;
        volatile uintptr_t pin_interior = (uintptr_t)pin_interior_base + 16u;
        uintptr_t pin_interior_tok = evac_obfuscate((uintptr_t)pin_interior_base);
        pin_interior_base = NULL; /* Only interior pointer remains on stack! */

        uintptr_t pin_global_tok = evac_alloc_pinned_into_global();

        int64_t h_pin = 0;
        uintptr_t pin_handle_tok = evac_alloc_pinned_into_handle(&h_pin);

        /* Conservative heap object (gc_alloc, no mask/typedesc) holding pin_cons_target */
        uintptr_t *cons_holder = (uintptr_t *)gc_alloc(1024);
        uintptr_t pin_cons_tok = evac_alloc_pinned_into_conservative(cons_holder);

        uintptr_t *cleanup_keeper = (uintptr_t *)gc_alloc_masked(1024, 0x1ULL);
        int64_t cleanup_tok = 0;
        uintptr_t pin_cleanup_tok = evac_alloc_pinned_into_cleanup(cleanup_keeper, &cleanup_tok);

        /* Build 44 sparse unpinned nurseries + store chain head in all 4 fixup holder kinds */
        uintptr_t orig_head_tok = 0;
        uint64_t *rnode = NULL;
        evac_build_sparse_chain_into_holders(
            slab_holder, large_arr, scoped_arr, &region, pin_stack, &orig_head_tok, &rnode);

        /* Scrub stack & run Major GC with poison+unmap of every evacuated nursery */
        evac_scrub_stack();
        size_t recl_before = gc_evac_nurseries_reclaimed();
        size_t moved_before = gc_evac_objects_moved();
        gc_collect_major();

        size_t recl_after = gc_evac_nurseries_reclaimed();
        size_t moved_after = gc_evac_objects_moved();
        assert(recl_after >= recl_before + 30u);
        assert(moved_after >= moved_before + 40u);

        /* All 4 holders + pinned nursery children MUST point to the exact same RELOCATED head != orig! */
        uintptr_t new_head = slab_holder[0];
        assert(new_head != 0 && evac_obfuscate(new_head) != orig_head_tok);
        assert(large_arr[1] == new_head);
        assert(scoped_arr[1] == new_head);
        assert((uintptr_t)rnode[0] == new_head && rnode[1] == 0x12345678ULL);
        assert(pin_stack[0] == new_head);
        assert(((uintptr_t *)evac_global_root_slot)[0] == new_head);

        /* Walk the full 44-node chain (every evacuated nursery was poisoned + munmap'd!) */
        evac_verify_chain(new_head, 44);

        /* Verify all 6 pinned nurseries did NOT move */
        assert(evac_obfuscate((uintptr_t)pin_stack) == pin_stack_tok && pin_stack[1] == 0x11110001ULL);
        uintptr_t *interior_recovered = (uintptr_t *)(pin_interior - 16u);
        assert(evac_obfuscate((uintptr_t)interior_recovered) == pin_interior_tok && interior_recovered[2] == 0x22220002ULL);
        assert(evac_obfuscate((uintptr_t)evac_global_root_slot) == pin_global_tok && ((uintptr_t *)evac_global_root_slot)[1] == 0x33330003ULL);
        assert(evac_obfuscate((uintptr_t)gc_handle_get(h_pin)) == pin_handle_tok && ((uintptr_t *)gc_handle_get(h_pin))[1] == 0x44440004ULL);
        assert(evac_obfuscate(cons_holder[7]) == pin_cons_tok && ((uintptr_t *)cons_holder[7])[1] == 0x55550005ULL);
        assert(evac_obfuscate(cleanup_keeper[0]) == pin_cleanup_tok && ((uintptr_t *)cleanup_keeper[0])[1] == 0x66660006ULL);
        assert(evac_cleanup_ran == 0);

        /* Verify subsequent Minor GC + write-barrier verifier + gc_trim() stay 100% consistent */
        trigger_minor_with_owner_idle((void *)&stack_anchor);
        evac_verify_chain(slab_holder[0], 44);
        gc_trim();
        evac_verify_chain(slab_holder[0], 44);

        gc_cleanup_cancel(cleanup_tok);
        gc_handle_free(h_pin);
        sdr_region_scanned_release(&region);
        sdr_scoped_ptr_free(scoped_arr);
        _exit(0);
    }

    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        fprintf(stderr, "FAIL [test_immix_evacuation_compaction_and_pinning]: child exited with status=0x%x\n", status);
        exit(1);
    }
}

typedef struct {
    uintptr_t *shared_holder;
    size_t tid;
} tsan_evac_arg_t;

static void *tsan_evac_worker(void *arg)
{
    volatile int stack_anchor = 0;
    gc_thread_attach((void *)&stack_anchor);
    tsan_evac_arg_t *w = (tsan_evac_arg_t *)arg;
    for (size_t r = 0; r < 24; ++r) {
        for (size_t g = 0; g < 1100; ++g) {
            uintptr_t *dead = (uintptr_t *)gc_alloc_masked(224, 0ULL);
            dead[0] = g ^ w->tid;
        }
        uintptr_t *node = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
        node[0] = __atomic_load_n(&w->shared_holder[w->tid], __ATOMIC_RELAXED);
        node[1] = 0x77000000ULL + (w->tid << 12) + r;
        __atomic_store_n(&w->shared_holder[w->tid], (uintptr_t)node, __ATOMIC_RELAXED);
        gc_write_barrier(w->shared_holder);
    }
    gc_thread_detach();
    return NULL;
}

__attribute__((noinline)) static void tsan_evac_create_pinned_fixup_nurseries(
    int64_t *handles_out, size_t count, uintptr_t *holder)
{
    for (size_t i = 0; i < count; ++i) {
        evac_fill_nursery_garbage();
        uintptr_t *p = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
        p[0] = holder[0];
        p[1] = 0xAA000000ULL + i;
        handles_out[i] = gc_handle_new(p);
    }
    evac_fill_nursery_garbage();
}

static void run_tsan_parallel_evacuation(void)
{
    volatile int stack_anchor = 0;
    gc_init_with_stack(65536, (void *)&stack_anchor);
    gc_enable_generational();
    /* High threshold while staging 36 sparse + 24 pinned distinct nurseries */
    gc_set_thresholds(64u * 1024u * 1024u, 128u * 1024u * 1024u);

    /* 4-slot slab holder (words 0..3 are pointers, mask=0xF) shared across 3 workers + main */
    uintptr_t *holder = (uintptr_t *)gc_alloc_masked(1024, 0xFULL);
    holder[0] = holder[1] = holder[2] = holder[3] = 0;
    int64_t h_hold = gc_handle_new(holder);

    /* Pre-populate 36 sparse unpinned nurseries linked at holder[0] */
    for (size_t i = 0; i < 36; ++i) {
        evac_fill_nursery_garbage();
        uintptr_t *node = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
        node[0] = holder[0];
        node[1] = 0x99000000ULL + i;
        holder[0] = (uintptr_t)node;
        gc_write_barrier(holder);
    }
    evac_fill_nursery_garbage();

    /* Pin 24 distinct scannable nurseries (>= 16 parallel fixup threshold!) pointing into holder[0] */
    int64_t pinned_handles[24];
    tsan_evac_create_pinned_fixup_nurseries(pinned_handles, 24, holder);

    /* Lower Major threshold so automatic (non-force_major) Major GCs trigger during worker & main
     * allocations, exercising BOTH PWORK_EVAC_FIXUP_NURSERIES and async out-of-STW unmap! */
    gc_set_thresholds(1u * 1024u * 1024u, 2u * 1024u * 1024u);

    pthread_t thrs[3];
    tsan_evac_arg_t args[3];
    for (size_t t = 0; t < 3; ++t) {
        args[t].shared_holder = holder;
        args[t].tid = t + 1u;
        assert(pthread_create(&thrs[t], NULL, tsan_evac_worker, &args[t]) == 0);
    }

    jmp_buf join_regs;
    setjmp(join_regs);
    gc_enter_blocking(&join_regs);
    for (size_t t = 0; t < 3; ++t) {
        assert(pthread_join(thrs[t], NULL) == 0);
    }
    gc_leave_blocking();

    /* Allocate enough garbage to guarantee an automatic (non-force) Major GC + async unmap drain */
    evac_scrub_stack();
    for (size_t k = 0; k < 24; ++k) {
        evac_fill_nursery_garbage();
    }

    assert(gc_evac_nurseries_reclaimed() >= 16u);
    assert(gc_evac_parallel_fixups() >= 1u);
    const char *poison_env = getenv("SIDRA_GC_POISON");
    if (poison_env == NULL || strcmp(poison_env, "1") != 0) {
        assert(gc_evac_async_unmaps() >= 1u);
    }

    /* Verify all 4 chains & all 24 pinned nurseries' updated links intact */
    uintptr_t cur = holder[0];
    size_t cnt = 0;
    while (cur != 0) {
        uintptr_t *n = (uintptr_t *)cur;
        assert((n[1] & 0xFF000000ULL) == 0x99000000ULL);
        cur = n[0];
        cnt++;
    }
    assert(cnt == 36u);
    for (size_t i = 0; i < 24; ++i) {
        uintptr_t *p = (uintptr_t *)gc_handle_get(pinned_handles[i]);
        assert(p != NULL && p[1] == 0xAA000000ULL + i && p[0] == holder[0]);
    }
    for (size_t t = 1; t <= 3; ++t) {
        cur = holder[t];
        cnt = 0;
        while (cur != 0) {
            uintptr_t *n = (uintptr_t *)cur;
            assert((n[1] & 0xFF000000ULL) == 0x77000000ULL);
            cur = n[0];
            cnt++;
        }
        assert(cnt == 24u);
    }

    for (size_t i = 0; i < 24; ++i) {
        gc_handle_free(pinned_handles[i]);
    }
    gc_handle_free(h_hold);
    puts("GC_TSAN_PARALLEL_EVAC_OK");
}

typedef struct {
    uintptr_t *slab_holder;
    uintptr_t *large_typed_arr;
    size_t large_elems;
    size_t tid;
    volatile int *overlap_done;
} tsan_conc_mark_arg_t;

/* Run worker body in a noinline callee frame strictly below `stack_anchor` so local GC roots
 * (`leaf`, `cobj`, `cons_child`) can never be spilled at a higher stack address than `root_start`
 * under x86_64 TSan `-O1` stack-frame layout. */
__attribute__((noinline)) static void tsan_conc_mark_worker_body(tsan_conc_mark_arg_t *w)
{
    uintptr_t *w_ring = (uintptr_t *)gc_alloc_masked(12u * sizeof(uintptr_t), 0xFFFULL);
    int64_t h_wring = gc_handle_new(w_ring);
    for (size_t r = 0; r < 24; ++r) {
        /* Allocate young nursery & slab garbage to trigger concurrent mark start,
         * periodic mutator assist, and budget-limit assist-until-done pacing. */
        for (size_t g = 0; g < 1600; ++g) {
            uintptr_t *dead = (uintptr_t *)gc_alloc_masked(160, 0x1ULL);
            dead[0] = 0;
            dead[1] = g ^ (w->tid << 16) ^ r;
        }
        /* Allocate a medium slab garbage object to hit acquire_page_for_class_locked assist,
         * plus a live sliding window of 128 KiB large objects so automatic Major GCs (and
         * concurrent mark cycles) trigger repeatedly while all 3 mutators are active. */
        uintptr_t *slab_dead = (uintptr_t *)gc_alloc_masked(1024, 0x1ULL);
        slab_dead[0] = 0;
        slab_dead[1] = 0x51AB0000ULL + r;
        uintptr_t *large_win = (uintptr_t *)gc_alloc_atomic(128u * 1024u);
        large_win[0] = 0x1A860000ULL + (w->tid << 12) + r;
        __atomic_store_n(&w_ring[r % 12u], (uintptr_t)large_win, __ATOMIC_RELAXED);
        gc_write_barrier(w_ring);

        /* Prepend a live masked nursery node onto this thread's old slab holder slot
         * using relaxed atomic store + write barrier (exact Sidra codegen contract).
         * Allocate all children BEFORE allocating `node` so no safepoint occurs while
         * `node` is under construction. */
        uintptr_t cons_child = 0;
        if ((r & 3u) == 0u) {
            uintptr_t *leaf = (uintptr_t *)gc_alloc_masked(24, 0ULL);
            leaf[0] = 0xC0050000ULL + (w->tid << 12) + r;
            uintptr_t *cobj = (uintptr_t *)gc_alloc(32);
            cobj[0] = (uintptr_t)leaf;
            cobj[1] = 0xC05E0000ULL + (w->tid << 12) + r;
            cons_child = (uintptr_t)cobj;
        }
        uintptr_t prev = __atomic_load_n(&w->slab_holder[w->tid], __ATOMIC_RELAXED);
        uintptr_t *node = (uintptr_t *)gc_alloc_masked(32, 0x3ULL);
        node[0] = prev;
        node[1] = cons_child;
        node[2] = 0x66000000ULL + (w->tid << 12) + r;
        __atomic_store_n(&w->slab_holder[w->tid], (uintptr_t)node, __ATOMIC_RELAXED);
        gc_write_barrier(w->slab_holder);

        /* Mutate this thread's disjoint stripe of the old large typed array (stride=3, ptr at +1) */
        size_t idx = (w->tid - 1u) * 64u + (r % 64u);
        assert(idx < w->large_elems);
        uintptr_t *elem = (uintptr_t *)gc_alloc_masked(24, 0ULL);
        elem[0] = 0xA8800000ULL + (w->tid << 12) + r;
        size_t slot = 1u + idx * 3u + 1u;
        __atomic_store_n(&w->large_typed_arr[slot], (uintptr_t)elem, __ATOMIC_RELAXED);
        gc_write_barrier_slot(w->large_typed_arr, &w->large_typed_arr[slot], sizeof(uintptr_t));
    }

    /* Keep allocating dead garbage until main observes an overlapping force_major abort
     * while an assister actively holds a work packet (capped to prevent unbounded spin). */
    for (size_t extra = 0; extra < 48 && __atomic_load_n(w->overlap_done, __ATOMIC_ACQUIRE) == 0; ++extra) {
        for (size_t g = 0; g < 1600 && __atomic_load_n(w->overlap_done, __ATOMIC_ACQUIRE) == 0; ++g) {
            uintptr_t *dead = (uintptr_t *)gc_alloc_masked(160, 0x1ULL);
            dead[0] = 0;
            dead[1] = g ^ (extra << 12) ^ w->tid;
        }
        uintptr_t *large_win = (uintptr_t *)gc_alloc_atomic(128u * 1024u);
        large_win[0] = 0x1A86E000ULL + (w->tid << 12) + extra;
        __atomic_store_n(&w_ring[extra % 12u], (uintptr_t)large_win, __ATOMIC_RELAXED);
        gc_write_barrier(w_ring);
    }

    gc_handle_free(h_wring);
}

static void *tsan_conc_mark_worker(void *arg)
{
    volatile int stack_anchor = 0;
    gc_thread_attach((void *)&stack_anchor);
    tsan_conc_mark_worker_body((tsan_conc_mark_arg_t *)arg);
    gc_thread_detach();
    return NULL;
}

/* Stage pre-existing young (HEADER_OLD_BIT==0) nursery, conservative, slab, and masked large
 * objects in a noinline frame so none remain pinned/promoted via main's stack roots during
 * Initial Mark — ensuring concurrent workers encounter them via slab_holder[4..7] and defer
 * all four categories to STW Final Remark. */
__attribute__((noinline)) static void conc_stage_deferred_objects(uintptr_t *slab_holder)
{
    uintptr_t young_chain = 0;
    for (size_t i = 0; i < 128u; ++i) {
        uintptr_t *yn = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
        yn[0] = young_chain;
        yn[1] = 0x55000000ULL + i;
        young_chain = (uintptr_t)yn;
    }
    __atomic_store_n(&slab_holder[4], young_chain, __ATOMIC_RELAXED);

    uintptr_t *cons_leaf = (uintptr_t *)gc_alloc_masked(24, 0ULL);
    cons_leaf[0] = 0x5C00CAFEULL;
    uintptr_t *cons_root = (uintptr_t *)gc_alloc(32);
    cons_root[0] = (uintptr_t)cons_leaf;
    cons_root[1] = 0x5C00BEEFULL;
    __atomic_store_n(&slab_holder[5], (uintptr_t)cons_root, __ATOMIC_RELAXED);

    uintptr_t *yslab_leaf = (uintptr_t *)gc_alloc_masked(24, 0ULL);
    yslab_leaf[0] = 0x51AB1EAFULL;
    uintptr_t *yslab = (uintptr_t *)gc_alloc_masked(1024, 0x1ULL);
    yslab[0] = (uintptr_t)yslab_leaf;
    yslab[1] = 0x51ABFACEULL;
    __atomic_store_n(&slab_holder[6], (uintptr_t)yslab, __ATOMIC_RELAXED);

    uintptr_t *ylarge_leaf = (uintptr_t *)gc_alloc_masked(24, 0ULL);
    ylarge_leaf[0] = 0x1A861EAFULL;
    uintptr_t *ylarge = (uintptr_t *)gc_alloc_masked(16u * 1024u, 0x1ULL);
    ylarge[0] = (uintptr_t)ylarge_leaf;
    ylarge[1] = 0x1A86FACEULL;
    __atomic_store_n(&slab_holder[7], (uintptr_t)ylarge, __ATOMIC_RELAXED);
    gc_write_barrier(slab_holder);
}

static const uintptr_t g_conc_rodata_sentinel = 0x50DA7A00CAFEBABEULL;

__attribute__((noinline)) static void run_tsan_concurrent_tricolor_mark_body(void)
{
    gc_enable_generational_atomic();
    gc_set_thresholds(64u * 1024u * 1024u, 128u * 1024u * 1024u);

    /* 1. Build a rich Old-generation graph across nurseries, multi-chunk slabs, and large typed arrays */
    uintptr_t *slab_holder = (uintptr_t *)gc_alloc_masked(1024, 0x1FFULL);
    for (size_t i = 0; i < 9; ++i) slab_holder[i] = 0;
    int64_t h_slab = gc_handle_new(slab_holder);

    const size_t N_LARGE = 512u;
    uintptr_t *large_arr = (uintptr_t *)gc_alloc_typed_array(
        (1u + N_LARGE * 3u) * sizeof(uintptr_t), (gc_type_desc_t *)&g_arr_stride3_mid_desc);
    large_arr[0] = (uintptr_t)N_LARGE;
    for (size_t i = 0; i < N_LARGE; ++i) {
        large_arr[1u + i * 3u + 0u] = 0x10000000ULL + i;
        if (i >= 192u) {
            /* Wide 320-way parallel fan-out (320 x 96 = 30,720 Old nodes) so `_pmark_head`
             * splits into many work packets and mutator assisters actively mark in parallel. */
            uintptr_t sub = 0;
            for (size_t k = 0; k < 95u; ++k) {
                uintptr_t *sn = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
                sn[0] = sub;
                sn[1] = 0x21000000ULL + (i << 8) + k;
                sub = (uintptr_t)sn;
            }
            uintptr_t *head_leaf = (uintptr_t *)gc_alloc_masked(32, 0x2ULL);
            head_leaf[0] = 0x20000000ULL + i;
            head_leaf[1] = sub;
            large_arr[1u + i * 3u + 1u] = (uintptr_t)head_leaf;
        } else {
            uintptr_t *init_leaf = (uintptr_t *)gc_alloc_masked(24, 0ULL);
            init_leaf[0] = 0x20000000ULL + i;
            large_arr[1u + i * 3u + 1u] = (uintptr_t)init_leaf;
        }
        large_arr[1u + i * 3u + 2u] = 0x30000000ULL + i;
    }
    int64_t h_large = gc_handle_new(large_arr);

    /* Root-direct Old conservative object so Initial Mark enqueues it directly for workers */
    uintptr_t *old_cons_leaf = (uintptr_t *)gc_alloc_masked(24, 0ULL);
    old_cons_leaf[0] = 0x01DC005EULL;
    uintptr_t *old_cons_root = (uintptr_t *)gc_alloc(32);
    old_cons_root[0] = (uintptr_t)old_cons_leaf;
    old_cons_root[1] = 0x01DC05E1ULL;
    int64_t h_old_cons = gc_handle_new(old_cons_root);

    /* Old nursery chain (~24,000 nodes -> >1.5 MiB scannable old graph) */
    uintptr_t old_chain = 0;
    for (size_t i = 0; i < 24000u; ++i) {
        uintptr_t *n = (uintptr_t *)gc_alloc_masked(64, 0x1ULL);
        n[0] = old_chain;
        n[1] = 0x44000000ULL + i;
        old_chain = (uintptr_t)n;
    }
    slab_holder[0] = old_chain;
    /* Multi-chunk slab chain (~2,500 x 4000B = ~10 MiB spanning >=3 distinct 4 MiB chunks)
     * with mixed cross-chunk heap edges and non-heap pointers (.rodata, low/high sentinels)
     * to exercise O(1) cmark_chunk_index lookup and [min_heap_addr, max_heap_addr) fast-filter. */
    uintptr_t multi_chunk_chain = 0;
    for (size_t i = 0; i < 2500u; ++i) {
        uintptr_t *cn = (uintptr_t *)gc_alloc_masked(4000, 0xFULL);
        cn[0] = multi_chunk_chain;
        cn[1] = (uintptr_t)&g_conc_rodata_sentinel;
        cn[2] = (uintptr_t)0x1000ULL;
        cn[3] = (uintptr_t)0x7FFFFFFFFFF0ULL;
        cn[4] = 0x51C00000ULL + i;
        multi_chunk_chain = (uintptr_t)cn;
    }
    slab_holder[8] = multi_chunk_chain;
    gc_write_barrier(slab_holder);

    /* Promote base graph (including old_cons_root) to Old */
    gc_collect_major();

    /* Attach pre-existing young (HEADER_OLD_BIT==0) nursery, conservative, slab, and masked large
     * objects in a noinline frame + stack scrub so none are promoted via stack roots at Initial
     * Mark — concurrent workers discover them via slab_holder[4..7] and hit ALL 4 deferred paths! */
    conc_stage_deferred_objects(slab_holder);
    evac_scrub_stack();

    /* Trigger first concurrent Major cycle immediately while slab_holder[4..7] are still young,
     * and let it complete through Final Remark. */
    gc_set_thresholds(64u * 1024u, 64u * 1024u);
    gc_set_mem_limit(8u * 1024u * 1024u);
    for (size_t round = 0; round < 64 && gc_conc_mark_cycle_count() < 1u; ++round) {
        uintptr_t *tmp_l = (uintptr_t *)gc_alloc_atomic(96u * 1024u);
        tmp_l[0] = 0xF1857000ULL + round;
        for (size_t g = 0; g < 200; ++g) {
            uintptr_t *dead = (uintptr_t *)gc_alloc_masked(160, 0ULL);
            dead[0] = g ^ round;
        }
    }
    assert(gc_conc_mark_cycle_count() >= 1u);

    /* Deterministically start an active concurrent cycle and interrupt it mid-flight via
     * explicit gc_collect_major() (force_major), verifying clean abort & state reset! */
    gc_set_thresholds(512u * 1024u, 1024u * 1024u);
    for (size_t attempt = 0; attempt < 64 && gc_conc_mark_aborted_count() == 0u; ++attempt) {
        for (size_t step = 0; step < 64 && !gc_conc_mark_is_active(); ++step) {
            uintptr_t *tmp_l = (uintptr_t *)gc_alloc_atomic(64u * 1024u);
            tmp_l[0] = 0xAB087000ULL + (attempt << 8) + step;
        }
        if (gc_conc_mark_is_active()) {
            gc_collect_major();
        }
    }
    assert(gc_conc_mark_aborted_count() >= 1u);

    /* 2. Spawn 3 mutator threads racing with repeated concurrent mark cycles & assist pacing */
    volatile int overlap_done = 0;
    pthread_t thrs[3];
    tsan_conc_mark_arg_t args[3];
    for (size_t t = 0; t < 3; ++t) {
        args[t].slab_holder = slab_holder;
        args[t].large_typed_arr = large_arr;
        args[t].large_elems = N_LARGE;
        args[t].tid = t + 1u;
        args[t].overlap_done = &overlap_done;
        assert(pthread_create(&thrs[t], NULL, tsan_conc_mark_worker, &args[t]) == 0);
    }

    /* Wait until at least one worker mutator actively holds a concurrent assist packet, then
     * call gc_collect_major() and verify that THIS exact call both aborts an active concurrent
     * cycle and triggers an assist STW yield! */
    bool got_overlap_abort = false;
    for (size_t poll = 0; poll < 400000 && !got_overlap_abort; ++poll) {
        if (gc_conc_mark_active_assisters() > 0u) {
            size_t ab0 = gc_conc_mark_aborted_count();
            size_t y0 = gc_conc_mark_assist_stw_yields();
            gc_collect_major();
            if (gc_conc_mark_aborted_count() > ab0 &&
                gc_conc_mark_assist_stw_yields() > y0) {
                got_overlap_abort = true;
            }
        } else if ((poll & 511u) == 0u) {
            for (size_t g = 0; g < 128; ++g) {
                uintptr_t *dead = (uintptr_t *)gc_alloc_masked(160, 0ULL);
                dead[0] = g ^ poll;
            }
        } else {
            sched_yield();
        }
    }
    __atomic_store_n(&overlap_done, 1, __ATOMIC_RELEASE);
    assert(got_overlap_abort);

    jmp_buf join_regs;
    setjmp(join_regs);
    gc_enter_blocking(&join_regs);
    for (size_t t = 0; t < 3; ++t) {
        assert(pthread_join(thrs[t], NULL) == 0);
    }
    gc_leave_blocking();

    /* Drive additional allocations with a GC-rooted sliding window of 256 KiB large objects
     * (24 * 256 KiB = 6 MiB > 4 MiB soft limit) so `_large_total_bytes` genuinely crosses
     * `_major_threshold_bytes` and at least 4 full concurrent mark cycles complete Final Remark. */
    uintptr_t *large_ring = (uintptr_t *)gc_alloc_masked(24u * sizeof(uintptr_t), 0xFFFFFFULL);
    int64_t h_ring = gc_handle_new(large_ring);
    for (size_t round = 0; round < 256 && gc_conc_mark_cycle_count() < 4u; ++round) {
        for (size_t g = 0; g < 600; ++g) {
            uintptr_t *dead = (uintptr_t *)gc_alloc_masked(160, 0ULL);
            dead[0] = g ^ (round << 8);
        }
        uintptr_t *large_win = (uintptr_t *)gc_alloc_atomic(256u * 1024u);
        large_win[0] = 0x2A860000ULL + round;
        __atomic_store_n(&large_ring[round % 24u], (uintptr_t)large_win, __ATOMIC_RELAXED);
        gc_write_barrier(large_ring);
        if ((round % 24u) == 23u) {
            for (size_t i = 0; i < 24u; ++i) {
                __atomic_store_n(&large_ring[i], 0, __ATOMIC_RELAXED);
            }
        }
    }
    gc_handle_free(h_ring);

    assert(gc_conc_mark_cycle_count() >= 4u);
    assert(gc_conc_mark_aborted_count() >= 2u);
    assert(gc_conc_mark_assist_stw_yields() >= 1u);
    const char *poison_env = getenv("SIDRA_GC_POISON");
    if (poison_env == NULL || strcmp(poison_env, "1") != 0) {
        /* With zero cleanups registered, verify async nursery unmap still drains out-of-STW! */
        assert(gc_evac_async_unmaps() >= 1u);
    }

    /* 3. Verify 100% integrity of every retained object & edge */
    uintptr_t cur = slab_holder[0];
    size_t cnt = 0;
    while (cur != 0) {
        uintptr_t *n = (uintptr_t *)cur;
        assert(n[1] == 0x44000000ULL + (23999u - cnt));
        cur = n[0];
        cnt++;
    }
    assert(cnt == 24000u);

    cur = slab_holder[4];
    cnt = 0;
    while (cur != 0) {
        uintptr_t *n = (uintptr_t *)cur;
        assert(n[1] == 0x55000000ULL + (127u - cnt));
        cur = n[0];
        cnt++;
    }
    assert(cnt == 128u);

    uintptr_t *cr = (uintptr_t *)slab_holder[5];
    assert(cr != NULL && cr[1] == 0x5C00BEEFULL);
    assert(((uintptr_t *)cr[0])[0] == 0x5C00CAFEULL);

    uintptr_t *ys = (uintptr_t *)slab_holder[6];
    assert(ys != NULL && ys[1] == 0x51ABFACEULL);
    assert(((uintptr_t *)ys[0])[0] == 0x51AB1EAFULL);

    uintptr_t *yl = (uintptr_t *)slab_holder[7];
    assert(yl != NULL && yl[1] == 0x1A86FACEULL);
    assert(((uintptr_t *)yl[0])[0] == 0x1A861EAFULL);

    uintptr_t *oc = (uintptr_t *)gc_handle_get(h_old_cons);
    assert(oc != NULL && oc[1] == 0x01DC05E1ULL);
    assert(((uintptr_t *)oc[0])[0] == 0x01DC005EULL);

    for (size_t t = 1; t <= 3; ++t) {
        cur = slab_holder[t];
        cnt = 0;
        while (cur != 0) {
            uintptr_t *n = (uintptr_t *)cur;
            size_t r = 23u - cnt;
            assert(n[2] == 0x66000000ULL + (t << 12) + r);
            if ((r & 3u) == 0u) {
                uintptr_t *cobj = (uintptr_t *)n[1];
                assert(cobj != NULL && cobj[1] == 0xC05E0000ULL + (t << 12) + r);
                assert(((uintptr_t *)cobj[0])[0] == 0xC0050000ULL + (t << 12) + r);
            } else {
                assert(n[1] == 0);
            }
            cur = n[0];
            cnt++;
        }
        assert(cnt == 24u);
    }

    for (size_t t = 1; t <= 3; ++t) {
        for (size_t r = 0; r < 24; ++r) {
            size_t idx = (t - 1u) * 64u + r;
            uintptr_t *elem = (uintptr_t *)large_arr[1u + idx * 3u + 1u];
            assert(elem != NULL && elem[0] == 0xA8800000ULL + (t << 12) + r);
        }
    }
    for (size_t i = 192u; i < N_LARGE; ++i) {
        uintptr_t *leaf = (uintptr_t *)large_arr[1u + i * 3u + 1u];
        assert(leaf != NULL && leaf[0] == 0x20000000ULL + i);
        uintptr_t sub = leaf[1];
        size_t scnt = 0;
        while (sub != 0) {
            uintptr_t *sn = (uintptr_t *)sub;
            assert(sn[1] == 0x21000000ULL + (i << 8) + (94u - scnt));
            sub = sn[0];
            scnt++;
        }
        assert(scnt == 95u);
    }

    cur = slab_holder[8];
    cnt = 0;
    while (cur != 0) {
        uintptr_t *cn = (uintptr_t *)cur;
        assert(cn[1] == (uintptr_t)&g_conc_rodata_sentinel);
        assert(cn[2] == (uintptr_t)0x1000ULL);
        assert(cn[3] == (uintptr_t)0x7FFFFFFFFFF0ULL);
        assert(cn[4] == 0x51C00000ULL + (2499u - cnt));
        cur = cn[0];
        cnt++;
    }
    assert(cnt == 2500u);

    gc_handle_free(h_old_cons);
    gc_handle_free(h_large);
    gc_handle_free(h_slab);
    puts("GC_TSAN_CONC_MARK_OK");
}

static void run_tsan_concurrent_tricolor_mark(void)
{
    volatile int stack_anchor = 0;
    gc_init_with_stack(65536, (void *)&stack_anchor);
    run_tsan_concurrent_tricolor_mark_body();
}

static int64_t g_atexit_root_handle = 0;
static uintptr_t g_atexit_old_box_xor = 0;

__attribute__((noinline)) static void atexit_stage_deep_old_box(uintptr_t *root)
{
    /* Place old_box at the tail of a 40,000-node chain so Initial Mark does NOT mark old_box
     * directly from stack or handle roots (keeps it deeply reachable behind root[0]). */
    uintptr_t *old_box = (uintptr_t *)gc_alloc_masked(32, 0x1ULL);
    old_box[0] = 0;
    old_box[1] = 0xA7E01D00ULL;
    g_atexit_old_box_xor = ((uintptr_t)old_box) ^ EVAC_TOK_KEY;

    uintptr_t ch = (uintptr_t)old_box;
    for (size_t i = 0; i < 40000u; ++i) {
        /* Make direct parent (i == 0) a conservative object so concurrent workers always defer
         * scanning it until Final Remark, guaranteeing old_box stays WHITE regardless of worker
         * scheduling before exit(0). */
        uintptr_t *n = (uintptr_t *)((i == 0u) ? gc_alloc(64) : gc_alloc_masked(64, 0x1ULL));
        n[0] = ch;
        n[1] = 0x44000000ULL + i;
        ch = (uintptr_t)n;
    }
    root[0] = ch;
    gc_write_barrier(root);
}

static void post_shutdown_atexit_mutator(void)
{
    /* Runs AFTER gc_atexit_shutdown() (LIFO atexit order) aborted an active concurrent cycle!
     * Keep thresholds high until AFTER the write barrier so old_box is still WHITE when the
     * write barrier runs; assert no GC occurred before the barrier, old_box was unmarked before
     * the barrier, and the barrier set HEADER_REMEMBERED_BIT via alloc_bits. Then lower minor
     * threshold to 64 KiB (with major = 128 MiB) so ordinary allocation would pick Minor GC,
     * and verify _gc_mark_bits_dirty forces an automatic synchronous Major GC (zero Minor GCs)
     * preserving the entire 40,000-node chain and fresh_child under POISON=1. */
    size_t maj_before = gc_major_collection_count();
    size_t min_before = gc_minor_collection_count();

    uintptr_t *old_box = (uintptr_t *)(g_atexit_old_box_xor ^ EVAC_TOK_KEY);
    assert(old_box != NULL && old_box[1] == 0xA7E01D00ULL);
    assert(!gc_is_obj_marked(old_box));

    uintptr_t *fresh_child = (uintptr_t *)gc_alloc_masked(32, 0ULL);
    fresh_child[0] = 0xA7E0C41DULL;
    fresh_child[1] = 0xCAFEBABEULL;

    /* No GC may have rebuilt mark_bits before the write barrier under test! */
    assert(gc_major_collection_count() == maj_before);
    assert(gc_minor_collection_count() == min_before);
    assert(!gc_is_obj_marked(old_box));

    __atomic_store_n(&old_box[0], (uintptr_t)fresh_child, __ATOMIC_RELAXED);
    gc_write_barrier(old_box);
    assert(((((const uint64_t *)old_box)[-1]) & HEADER_REMEMBERED_BIT) != 0);

    /* Now lower minor threshold to 64 KiB with a huge 128 MiB major threshold:
     * allocation MUST trigger an automatic GC, and _gc_mark_bits_dirty MUST force it to Major. */
    gc_set_thresholds(64u * 1024u, 128u * 1024u * 1024u);
    for (size_t i = 0; i < 4096; ++i) {
        uintptr_t *dead = (uintptr_t *)gc_alloc_masked(256, 0ULL);
        dead[0] = i;
    }

    assert(gc_major_collection_count() > maj_before);
    assert(gc_minor_collection_count() == min_before);
    assert(gc_is_obj_marked(old_box));
    assert(gc_is_obj_marked(fresh_child));

    /* Walk from root handle through all 40,000 nodes to old_box -> fresh_child */
    uintptr_t *root = (uintptr_t *)gc_handle_get(g_atexit_root_handle);
    assert(root != NULL);
    uintptr_t cur = root[0];
    for (size_t i = 0; i < 40000u; ++i) {
        uintptr_t *n = (uintptr_t *)cur;
        assert(n != NULL && n[1] == 0x44000000ULL + (39999u - i));
        cur = n[0];
    }
    uintptr_t *check_box = (uintptr_t *)cur;
    assert(check_box == old_box && check_box[1] == 0xA7E01D00ULL);
    uintptr_t *check_child = (uintptr_t *)check_box[0];
    assert(check_child != NULL && check_child[0] == 0xA7E0C41DULL && check_child[1] == 0xCAFEBABEULL);
    gc_handle_free(g_atexit_root_handle);
}

static volatile int g_legacy_go = 0;
static volatile int g_legacy_ready = 0;

static void *legacy_host_racer(void *arg)
{
    (void)arg;
    volatile int anchor = 0;
    __atomic_fetch_add(&g_legacy_ready, 1, __ATOMIC_RELEASE);
    while (__atomic_load_n(&g_legacy_go, __ATOMIC_ACQUIRE) == 0) {
        sched_yield();
    }
    int64_t tok = gc_host_enter((void *)&anchor);
    /* Neither concurrent legacy caller may return while concurrent mark is still active! */
    assert(!gc_conc_mark_is_active());
    gc_host_leave(tok);
    return NULL;
}

static void test_conc_mark_legacy_veto_and_atexit_safety(void)
{
    /* Subtest A: Legacy main (`gc_enable_generational`) + new library (`gc_host_enter_atomic`)
     * must keep concurrent mark permanently disabled. */
    pid_t p1 = fork();
    assert(p1 >= 0);
    if (p1 == 0) {
        setenv("SIDRA_GC_INC_MARK_MIN_BYTES", "1", 1);
        setenv("SIDRA_GC_MARK_THREADS", "4", 1);
        volatile int anchor = 0;
        gc_init_with_stack(65536, (void *)&anchor);
        gc_enable_generational();
        int64_t tok = gc_host_enter_atomic((void *)&anchor);
        uintptr_t *root = (uintptr_t *)gc_alloc_masked(1024, 0x1ULL);
        int64_t hr = gc_handle_new(root);
        uintptr_t ch = 0;
        for (size_t i = 0; i < 8000; ++i) {
            uintptr_t *n = (uintptr_t *)gc_alloc_masked(64, 0x1ULL);
            n[0] = ch; n[1] = i; ch = (uintptr_t)n;
        }
        root[0] = ch;
        gc_collect_major();
        gc_set_thresholds(64u * 1024u, 64u * 1024u);
        for (size_t r = 0; r < 16; ++r) {
            (void)gc_alloc_atomic(96u * 1024u);
            for (size_t g = 0; g < 200; ++g) (void)gc_alloc_masked(160, 0ULL);
        }
        assert(gc_conc_mark_cycle_count() == 0u);
        assert(!gc_conc_mark_is_active());
        gc_handle_free(hr);
        gc_host_leave(tok);
        _exit(0);
    }
    int st1 = 0;
    assert(waitpid(p1, &st1, 0) == p1 && WIFEXITED(st1) && WEXITSTATUS(st1) == 0);

    /* Subtest B: New main (`gc_enable_generational_atomic`) starts an active concurrent cycle,
     * then TWO threads concurrently enter via legacy `gc_host_enter`: BOTH must wait until
     * concurrent mark is fully drained before returning, and future cycles stay vetoed. */
    pid_t p2 = fork();
    assert(p2 >= 0);
    if (p2 == 0) {
        setenv("SIDRA_GC_INC_MARK_MIN_BYTES", "1", 1);
        setenv("SIDRA_GC_MARK_THREADS", "4", 1);
        volatile int anchor = 0;
        gc_init_with_stack(65536, (void *)&anchor);
        gc_enable_generational_atomic();
        uintptr_t *root = (uintptr_t *)gc_alloc_masked(1024, 0x1ULL);
        int64_t hr = gc_handle_new(root);
        uintptr_t ch = 0;
        for (size_t i = 0; i < 40000; ++i) {
            uintptr_t *n = (uintptr_t *)gc_alloc_masked(64, 0x1ULL);
            n[0] = ch; n[1] = i; ch = (uintptr_t)n;
        }
        root[0] = ch;
        gc_collect_major();

        g_legacy_go = 0;
        g_legacy_ready = 0;
        pthread_t lt[2];
        for (size_t k = 0; k < 2; ++k) {
            assert(pthread_create(&lt[k], NULL, legacy_host_racer, NULL) == 0);
        }
        while (__atomic_load_n(&g_legacy_ready, __ATOMIC_ACQUIRE) < 2) {
            sched_yield();
        }

        gc_set_thresholds(64u * 1024u, 64u * 1024u);
        for (size_t s = 0; s < 64 && !gc_conc_mark_is_active(); ++s) {
            (void)gc_alloc_atomic(96u * 1024u);
        }
        assert(gc_conc_mark_is_active());
        __atomic_store_n(&g_legacy_go, 1, __ATOMIC_RELEASE);

        jmp_buf jregs;
        setjmp(jregs);
        gc_enter_blocking(&jregs);
        for (size_t k = 0; k < 2; ++k) {
            assert(pthread_join(lt[k], NULL) == 0);
        }
        gc_leave_blocking();

        assert(!gc_conc_mark_is_active());
        size_t cycles_before = gc_conc_mark_cycle_count();
        for (size_t r = 0; r < 16; ++r) {
            (void)gc_alloc_atomic(96u * 1024u);
            for (size_t g = 0; g < 200; ++g) (void)gc_alloc_masked(160, 0ULL);
        }
        assert(gc_conc_mark_cycle_count() == cycles_before);
        assert(!gc_conc_mark_is_active());
        gc_handle_free(hr);
        _exit(0);
    }
    int st2 = 0;
    assert(waitpid(p2, &st2, 0) == p2 && WIFEXITED(st2) && WEXITSTATUS(st2) == 0);

    /* Subtest C: Process exits during active concurrent mark; earlier-registered atexit handler
     * mutates a deep WHITE Old object + forces an automatic Major GC AFTER gc_atexit_shutdown() ran. */
    pid_t p3 = fork();
    assert(p3 >= 0);
    if (p3 == 0) {
        setenv("SIDRA_GC_INC_MARK_MIN_BYTES", "1", 1);
        setenv("SIDRA_GC_POISON", "1", 1);
        setenv("SIDRA_GC_MARK_THREADS", "2", 1);
        /* Register BEFORE gc_init_with_stack so LIFO runs gc_atexit_shutdown() first! */
        assert(atexit(post_shutdown_atexit_mutator) == 0);
        volatile int anchor = 0;
        gc_init_with_stack(65536, (void *)&anchor);
        gc_enable_generational_atomic();
        uintptr_t *root = (uintptr_t *)gc_alloc_masked(1024, 0x1ULL);
        g_atexit_root_handle = gc_handle_new(root);
        atexit_stage_deep_old_box(root);
        evac_scrub_stack();
        gc_collect_major();
        gc_set_thresholds(64u * 1024u, 64u * 1024u);
        for (size_t s = 0; s < 64 && !gc_conc_mark_is_active(); ++s) {
            (void)gc_alloc_atomic(96u * 1024u);
        }
        assert(gc_conc_mark_is_active());
        exit(0); /* Triggers LIFO atexit: gc_atexit_shutdown() -> post_shutdown_atexit_mutator() */
    }
    int st3 = 0;
    assert(waitpid(p3, &st3, 0) == p3 && WIFEXITED(st3) && WEXITSTATUS(st3) == 0);
}

/* ---- Regression: GcLarge LSR negative-offset header & one-past-end stack roots ---- */

__attribute__((noinline)) static uintptr_t alloc_large_offset_root(size_t size, intptr_t signed_off, unsigned char fill)
{
    unsigned char *base = (unsigned char *)gc_alloc_atomic(size);
    memset(base, fill, size);
    return (uintptr_t)((intptr_t)(uintptr_t)base + signed_off);
}

__attribute__((noinline)) static void run_large_lsr_linear_body(void)
{
    /* Mirrors LLVM -O2 LSR `sub x19, payload_ptr, #40` (48B element stride -> -40 into GcLarge header),
     * exact GcLarge base (`payload_ptr - 80`), and one-past-the-end (`payload_ptr + size`). */
    volatile uintptr_t neg40 = alloc_large_offset_root(8192, -40, 0x61);
    volatile uintptr_t neg80 = alloc_large_offset_root(8192, -80, 0x62);
    volatile uintptr_t end_p = alloc_large_offset_root(8192, 8192, 0x63);
    evac_scrub_stack();
    gc_collect_major();
    gc_collect_major();

    assert(((const unsigned char *)(neg40 + 40))[0] == 0x61);
    assert(((const unsigned char *)(neg40 + 40))[8191] == 0x61);
    assert(((const unsigned char *)(neg80 + 80))[0] == 0x62);
    assert(((const unsigned char *)(neg80 + 80))[8191] == 0x62);
    assert(((const unsigned char *)(end_p - 8192))[0] == 0x63);
    assert(((const unsigned char *)(end_p - 8192))[8191] == 0x63);
}

__attribute__((noinline)) static void run_large_lsr_bsearch_body(void)
{
    enum { N_LARGE = 16 };
    volatile uintptr_t roots[N_LARGE];
    const intptr_t offs[3] = { -40, -80, 8192 };
    for (int i = 0; i < N_LARGE; ++i) {
        roots[i] = alloc_large_offset_root(8192, offs[i % 3], (unsigned char)(0x70 + i));
    }
    evac_scrub_stack();
    gc_collect_major();
    gc_collect_major();

    for (int i = 0; i < N_LARGE; ++i) {
        const unsigned char *base = (const unsigned char *)((intptr_t)roots[i] - offs[i % 3]);
        unsigned char expect = (unsigned char)(0x70 + i);
        assert(base[0] == expect);
        assert(base[4096] == expect);
        assert(base[8191] == expect);
    }
}

static void test_large_object_lsr_header_interior_roots(void)
{
    /* Subtest A: linear interior lookup path (large_count <= 8) */
    pid_t p1 = fork();
    assert(p1 >= 0);
    if (p1 == 0) {
        volatile int stack_anchor = 0;
        setenv("SIDRA_GC_POISON", "1", 1);
        setenv("SIDRA_GC_VERIFY_WB", "1", 1);
        setenv("SIDRA_GC_STRESS", "0", 1);
        gc_init_with_stack(4096, (void *)&stack_anchor);
        gc_enable_generational();
        run_large_lsr_linear_body();
        _exit(0);
    }
    int st1 = 0;
    assert(waitpid(p1, &st1, 0) == p1);
    if (!WIFEXITED(st1) || WEXITSTATUS(st1) != 0) {
        fprintf(stderr, "FAIL [large_lsr_header_linear]: child exited with status=0x%x\n", st1);
        exit(1);
    }

    /* Subtest B: sorted binary-search interior lookup path (large_count > 8) */
    pid_t p2 = fork();
    assert(p2 >= 0);
    if (p2 == 0) {
        volatile int stack_anchor = 0;
        setenv("SIDRA_GC_POISON", "1", 1);
        setenv("SIDRA_GC_VERIFY_WB", "1", 1);
        setenv("SIDRA_GC_STRESS", "0", 1);
        gc_init_with_stack(4096, (void *)&stack_anchor);
        gc_enable_generational();
        run_large_lsr_bsearch_body();
        _exit(0);
    }
    int st2 = 0;
    assert(waitpid(p2, &st2, 0) == p2);
    if (!WIFEXITED(st2) || WEXITSTATUS(st2) != 0) {
        fprintf(stderr, "FAIL [large_lsr_header_bsearch]: child exited with status=0x%x\n", st2);
        exit(1);
    }
}

/* ---- Regression: blocking-section `gc_collect_major` + `gc_leave_blocking` register safety ---- */

typedef struct {
    volatile int done;
} BlockingGcHammerCtx;

static void *blocking_gc_hammer_worker(void *arg)
{
    BlockingGcHammerCtx *ctx = (BlockingGcHammerCtx *)arg;
    volatile int anchor = 0;
    gc_thread_attach((void *)&anchor);
    while (__atomic_load_n(&ctx->done, __ATOMIC_ACQUIRE) == 0) {
        gc_collect_major();
    }
    gc_thread_detach();
    return NULL;
}

#if defined(__clang__)
#define SDR_TEST_NOSAN __attribute__((no_sanitize("address", "thread"), noinline))
#elif defined(__GNUC__)
#define SDR_TEST_NOSAN __attribute__((no_sanitize_address, no_sanitize_thread, noinline))
#else
#define SDR_TEST_NOSAN __attribute__((noinline))
#endif

SDR_TEST_NOSAN static void blocking_gc_clobber_and_collect(void)
{
#if defined(__aarch64__)
    register uint64_t z __asm__("x28") = 0;
    __asm__ volatile("mov x28, #0\n\t" : "+r"(z) :: "memory");
    gc_collect_major();
    __asm__ volatile("" : "+r"(z) :: "memory");
#elif defined(__x86_64__)
    register uint64_t z __asm__("r12") = 0;
    __asm__ volatile("xorq %%r12, %%r12\n\t" : "+r"(z) :: "memory");
    gc_collect_major();
    __asm__ volatile("" : "+r"(z) :: "memory");
#else
    gc_collect_major();
#endif
}

SDR_TEST_NOSAN static void blocking_gc_scrub_frame(void)
{
    char buf[4096];
    memset(buf, 0, sizeof(buf));
    __asm__ volatile("" :: "r"(buf) : "memory");
}

SDR_TEST_NOSAN static void blocking_gc_leave_deep(void)
{
    char pad[1024];
    memset(pad, 0, sizeof(pad));
    __asm__ volatile("" :: "r"(pad) : "memory");
    gc_leave_blocking();
}

SDR_TEST_NOSAN static int blocking_gc_one_iter(void)
{
    uint64_t *o = (uint64_t *)gc_alloc_masked(16, 0ULL);
    o[0] = 0x7777777777777777ULL;
    o[1] = 0x8888888888888888ULL;
#if defined(__aarch64__)
    register uint64_t *p __asm__("x28") = o;
    __asm__ volatile(
        "mov x0,#0\n\tmov x1,#0\n\tmov x19,#0\n\tmov x20,#0\n\tmov x21,#0\n\t"
        "mov x22,#0\n\tmov x23,#0\n\tmov x24,#0\n\tmov x25,#0\n\tmov x26,#0\n\tmov x27,#0\n\t"
        : "+r"(p) :: "x0","x1","x19","x20","x21","x22","x23","x24","x25","x26","x27","memory");
#elif defined(__x86_64__)
    register uint64_t *p __asm__("r12") = o;
    __asm__ volatile(
        "xorq %%rax,%%rax\n\txorq %%rbx,%%rbx\n\txorq %%r13,%%r13\n\t"
        "xorq %%r14,%%r14\n\txorq %%r15,%%r15\n\t"
        : "+r"(p) :: "rax","rbx","r13","r14","r15","memory");
#else
    volatile uint64_t *p = o;
#endif

    gc_enter_blocking_capture();
    blocking_gc_clobber_and_collect();
    blocking_gc_scrub_frame();
    while (__atomic_load_n(&__sdr_gc_stw_requested, __ATOMIC_ACQUIRE) == 0) {
#if defined(__aarch64__)
        __asm__ volatile("yield" ::: "memory");
#elif defined(__x86_64__)
        __asm__ volatile("pause" ::: "memory");
#endif
    }
    blocking_gc_leave_deep();

#if defined(__aarch64__) || defined(__x86_64__)
    __asm__ volatile("" : "+r"(p) :: "memory");
#endif
    if (p[0] != 0x7777777777777777ULL || p[1] != 0x8888888888888888ULL) {
        fprintf(stderr, "FAIL [blocking_gc_collect_and_leave_preserves_regs]: p=%p v0=0x%016llx v1=0x%016llx\n",
                (const void *)p, (unsigned long long)p[0], (unsigned long long)p[1]);
        return -1;
    }
    return 0;
}

__attribute__((noinline)) static void blocking_gc_host_reenter_iter(void *stack_anchor, uint64_t tag)
{
    uint64_t *hobj = (uint64_t *)gc_alloc_masked(16, 0ULL);
    hobj[0] = 0x123456789abcdef0ULL + tag;
    gc_enter_blocking_capture();
    int64_t tok = gc_host_enter(stack_anchor);
    assert(tok == 2);
    (void)gc_alloc_atomic(64);
    gc_host_leave(tok);
    gc_leave_blocking();
    assert(hobj[0] == 0x123456789abcdef0ULL + tag);
}

static void test_blocking_gc_collect_and_leave_preserves_regs(void)
{
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        volatile int stack_anchor = 0;
        setenv("SIDRA_GC_POISON", "1", 1);
        setenv("SIDRA_GC_EVAC_ALWAYS", "1", 1);
        setenv("SIDRA_GC_VERIFY_WB", "1", 1);
        setenv("SIDRA_GC_STRESS", "0", 1);
        gc_init_with_stack(4096, (void *)&stack_anchor);
        gc_enable_generational();

        BlockingGcHammerCtx ctx;
        ctx.done = 0;
        pthread_t th;
        assert(pthread_create(&th, NULL, blocking_gc_hammer_worker, &ctx) == 0);

        for (int i = 0; i < 64; ++i) {
            if (blocking_gc_one_iter() != 0) {
                __atomic_store_n(&ctx.done, 1, __ATOMIC_RELEASE);
                gc_enter_blocking_capture();
                pthread_join(th, NULL);
                gc_leave_blocking();
                _exit(1);
            }
            /* Also exercise reentrant gc_host_enter/gc_host_leave from thrBlocked under concurrent STW */
            blocking_gc_host_reenter_iter((void *)&stack_anchor, (uint64_t)i);
        }

        __atomic_store_n(&ctx.done, 1, __ATOMIC_RELEASE);
        gc_enter_blocking_capture();
        assert(pthread_join(th, NULL) == 0);
        gc_leave_blocking();
        _exit(0);
    }
    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        fprintf(stderr, "FAIL [blocking_gc_collect_and_leave_preserves_regs]: child exited with status=0x%x\n", status);
        exit(1);
    }
}

int main(int argc, char **argv)
{
    if (argc > 1 && strcmp(argv[1], "--tsan-inc") == 0) {
        run_tsan_parallel_inc_and_lazy_sweep();
        return 0;
    }
    if (argc > 1 && strcmp(argv[1], "--tsan-minor") == 0) {
        run_tsan_parallel_minor_and_idle();
        return 0;
    }
    if (argc > 1 && strcmp(argv[1], "--tsan-evac") == 0) {
        run_tsan_parallel_evacuation();
        return 0;
    }
    if (argc > 1 && strcmp(argv[1], "--tsan-conc-mark") == 0) {
        run_tsan_concurrent_tricolor_mark();
        return 0;
    }
    run_expect_wb_violation("wb_masked_old_nursery", "mask=0x0000000002", violate_masked_old_nursery);
    run_expect_wb_violation("wb_slab_old_object", "region=slab", violate_slab_old_object);
    run_expect_wb_violation("wb_large_old_object", "region=large", violate_large_old_object);
    run_expect_wb_violation("wb_typedesc_array_large", "typedesc=", violate_typedesc_array_large);
    run_expect_wb_violation("wb_scoped_ptr_array", "scoped_ptr_array", violate_scoped_ptr_array);
    run_expect_wb_violation("wb_scanned_region_prefix", "scanned_region", violate_scanned_region_prefix);
    run_expect_wb_violation("wb_stale_remembered_bit", "missing from remsets", violate_stale_remembered_bit);
    test_positive_stress_and_poison();
    test_typedesc_array_exact_scan_and_cards();
    test_orphan_remset_and_live_nursery_poison();
    test_interior_pointer_stack_roots();
    test_large_object_lsr_header_interior_roots();
    test_blocking_gc_collect_and_leave_preserves_regs();
    test_incremental_mark_mutations_and_poison();
    test_incremental_mark_force_major_and_cleanup();
    test_exact_heap_live_bytes_after_major_and_trim();
    test_trim_cleanup_starts_incremental_slice();
    test_immix_evacuation_compaction_and_pinning();
    test_conc_mark_legacy_veto_and_atexit_safety();
    puts("GC_STRESS_VERIFIER_OK");
    return 0;
}

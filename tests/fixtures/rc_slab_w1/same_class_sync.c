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

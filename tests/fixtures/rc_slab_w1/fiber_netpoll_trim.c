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

#include <stdint.h>
#include <stdlib.h>

static int64_t g_join_fp_fin = 0;

static void join_fp_finalizer(void *p) {
    if (p) {
        *(int64_t *)p = 0xDEAD;
        free(p);
    }
    g_join_fp_fin++;
}

void *sdr_test_join_fp_alloc(int64_t val) {
    int64_t *p = (int64_t *)malloc(sizeof(int64_t));
    *p = val;
    return p;
}

void *sdr_test_join_fp_fin_ptr(void) {
    return (void *)&join_fp_finalizer;
}

int64_t sdr_test_join_fp_read(void *raw, int64_t expectFin, int64_t exactFin) {
    int64_t *p = (int64_t *)raw;
    if (exactFin && g_join_fp_fin != expectFin) return -9999;
    return (*p == 0xDEAD) ? -8888 : *p;
}

int64_t sdr_test_join_fp_count(void) {
    return g_join_fp_fin;
}

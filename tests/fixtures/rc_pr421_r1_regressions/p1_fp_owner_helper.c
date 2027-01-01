#include <stdint.h>
#include <stdlib.h>

static int64_t g_fp_finalized = 0;

void *sdr_test_fp_alloc_magic(int64_t magic) {
    int64_t *p = (int64_t *)malloc(sizeof(int64_t));
    *p = magic;
    return p;
}

void sdr_test_fp_finalizer(void *raw) {
    int64_t *p = (int64_t *)raw;
    *p = 0xDEAD;
    g_fp_finalized++;
    free(p);
}

void *sdr_test_fp_get_finalizer(void) {
    return (void *)&sdr_test_fp_finalizer;
}

int64_t sdr_test_fp_read_magic(void *raw, int64_t tag) {
    int64_t *p = (int64_t *)raw;
    return (*p == 0xCAFE && g_fp_finalized == 0) ? (1000 + tag) : -1;
}

int64_t sdr_test_fp_finalized_count(void) {
    return g_fp_finalized;
}

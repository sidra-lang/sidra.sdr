#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
typedef HANDLE thr_t;
static DWORD WINAPI win_tramp(LPVOID p) {
    int id = (int)(intptr_t)p;
    extern int32_t sdr_read_global_len(int32_t n);
    for (int i = 0; i < 2000; i++) {
        int32_t len = sdr_read_global_len(id * 10000 + i);
        assert(len >= 19);
    }
    return 0;
}
#else
#include <pthread.h>
typedef pthread_t thr_t;
extern int32_t sdr_read_global_len(int32_t n);
static void *posix_tramp(void *p) {
    int id = (int)(intptr_t)p;
    for (int i = 0; i < 2000; i++) {
        int32_t len = sdr_read_global_len(id * 10000 + i);
        assert(len >= 19);
    }
    return NULL;
}
#endif

int main(void) {
    thr_t th[4];
#ifdef _WIN32
    for (int i = 0; i < 4; i++) th[i] = CreateThread(NULL, 0, win_tramp, (LPVOID)(intptr_t)i, 0, NULL);
    for (int i = 0; i < 4; i++) { WaitForSingleObject(th[i], INFINITE); CloseHandle(th[i]); }
#else
    for (int i = 0; i < 4; i++) assert(pthread_create(&th[i], NULL, posix_tramp, (void *)(intptr_t)i) == 0);
    for (int i = 0; i < 4; i++) pthread_join(th[i], NULL);
#endif
    printf("P1_9_BARE_C_THREADS_OK\n");
    return 0;
}

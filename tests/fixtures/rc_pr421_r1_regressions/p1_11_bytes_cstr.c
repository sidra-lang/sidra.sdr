#include <stdint.h>
const char *sdr_test_bytes_ret_cstr(const uint8_t *buf, int64_t (*resize_cb)(void)) {
    // Re-entrant callback resizes the Sidra `Bytes` buffer (replacing its backing ForeignPtr).
    // The caller's pinned pre-call owner MUST remain live until AFTER Sidra copies this `const char *`!
    (void)resize_cb();
    return (const char *)buf;
}

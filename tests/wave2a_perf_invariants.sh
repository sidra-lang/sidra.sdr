#!/bin/sh
# End-to-end & Z3 negative-mutant regression suite for Wave 2A compiler/runtime/stdlib optimizations:
#   1. Runtime large-object 2-slot oversize cache (1 MiB..16 MiB) reuse + slot-1 hit + accounting + trim,
#      OS-zeroed ForeignPtr, `Vec` / `Map` fast/grow paths, and `Bytes` / SIMD aliasing.
#   2. CLI `--cpu[=]<native|v3|v2|portable>` parsing, validation, and cross-platform native CC-spy
#      forwarding checks (`build -c`, `build --emit-bc`, `run -g`, `test --no-run -j2`).
#   3. `Vec` `@llvm.assume(len <= arrayLen(arr))` positive check (scoped to `addVecF64` body + LLVM
#      loop-vectorize remark) plus negative IR controls (different Vecs, branch grow, loop back-edge grow,
#      and user-defined `data Vec a` with identical field shape).
#   4. Untyped raw `Ptr` TBAA soundness (C FFI `Cell Int` + `Ptr` and `MutArray Int` + `Ptr`
#      `-O0` vs `-O2` parity, no narrow `!tbaa` on raw `Ptr` ops), `__bytesWithSyncPtr`
#      stdlib-only restriction, and `noalias nonnull` on `__sdr_rc_alloc_fast`.
#   5. Cold Z3 proofs + body-only `error[verify]` negative mutants for all 11 new `verified def` kernels.
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
CC="${CC:-clang}"
PYTHON="${PYTHON:-python3}"
SIDRA_SKIP_VERIFY="${SIDRA_SKIP_VERIFY:-0}"

UNAME_S="$(uname -s)"
UNAME_M="$(uname -m)"
HOST_CC_TARGET=""
HOST_CC_LIBS=""
HOST_CC_PTHREAD="-pthread"
EXE_EXT=""
IS_WIN=0
if [ "${OS:-}" = "Windows_NT" ] || case "$UNAME_S" in MINGW*|MSYS*|CYGWIN*) true ;; *) false ;; esac; then
    IS_WIN=1
    HOST_CC_LIBS="-lws2_32 -lbcrypt -Wl,/STACK:16777216"
    HOST_CC_PTHREAD=""
    EXE_EXT=".exe"
elif [ "$UNAME_S" = "Darwin" ]; then
    export MACOSX_DEPLOYMENT_TARGET=14.0
    case "$UNAME_M" in
        arm64|aarch64) HOST_CC_TARGET="-target arm64-apple-macosx14.0" ;;
        x86_64|amd64)  HOST_CC_TARGET="-target x86_64-apple-macosx14.0" ;;
    esac
else
    HOST_CC_LIBS="-lm"
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_wave2a.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

strip_cr() {
    printf '%s' "$1" | tr -d '\r'
}

# ---------------------------------------------------------------------------
# 1. Native functional test: oversize large-cache reuse + zero-init + trim,
#    OS-zeroed `bytesZeroed` (small & >= 16 KiB), Vec growth/OOB, Map growth/remove,
#    and raw-mem Bytes/SIMD aliasing soundness.
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/functional.sdr" << 'EOF'
use std.vec.{Vec, vecNew, vecWithCap, vecPush, vecPop, vecAt, vecSet, vecGet, vecGetOr, vecLen}
use std.map.{Map, mapNew, mapWithCapacity, mapInsert, mapGet, mapRemove, mapLen}
use std.bytes.{Bytes, bytesZeroed, bytesLen, bytesGet, bytesSet, bytesReadI64Le}
use std.simd.{U8x16, simdLoadBytes, simdStoreBytes, extract, splat}
use std.option.{Option, Some, None}
use std.str.intToStr
use sys.rc.trim
use sys.proc.exit

def fail(code: Int): Void = exit(code)

def checkLargeReuseZero(): Void = {
    // 250,000 * 8 = 2,000,000 B -> > 1 MiB, hits the 2-slot oversize cache.
    // Dirty all boundary slots, release, reallocate zeroed, and assert strict zeroing.
    for (r = 0) {
        if (r < 6) {
            let a = arrayNew(250000, 123456789);
            if (arrayGet(a, 0) != 123456789 || arrayGet(a, 249999) != 123456789) fail(10);
            let z: MutArray Int = arrayNewZeroed(250000);
            if (arrayGet(z, 0) != 0 || arrayGet(z, 123456) != 0 || arrayGet(z, 249999) != 0) fail(11);
            arraySet(z, 0, 999);
            arraySet(z, 249999, 888);
            continue(r + 1)
        }
    };
    trim();
    // Allocate 3 distinct oversize arrays (> 2 slots) and verify clean release + trim.
    let _ = {
        let x1 = arrayNew(200000, 7);
        let x2 = arrayNew(300000, 8);
        let x3 = arrayNew(400000, 9);
        arrayGet(x1, 0) + arrayGet(x2, 0) + arrayGet(x3, 0)
    };
    trim()
}

def checkBytesZeroAndTbaa(): Void = {
    // Small (< 16 KiB) and large (>= 16 KiB `calloc` path) must both be strictly zero.
    let sm = bytesZeroed(1024);
    let lg = bytesZeroed(262144);
    if (bytesGet(sm, 0) != 0 || bytesGet(sm, 1023) != 0) fail(20);
    if (bytesGet(lg, 0) != 0 || bytesGet(lg, 65535) != 0 || bytesGet(lg, 262143) != 0) fail(21);

    // Aliasing soundness: `bytesSet` must be visible to `simdLoadBytes` & `bytesReadI64Le`.
    bytesSet(lg, 0, 0x11);
    bytesSet(lg, 1, 0x22);
    bytesSet(lg, 2, 0x33);
    bytesSet(lg, 3, 0x44);
    bytesSet(lg, 4, 0x55);
    bytesSet(lg, 5, 0x66);
    bytesSet(lg, 6, 0x77);
    bytesSet(lg, 7, 0x01);
    let v: U8x16 = simdLoadBytes(lg, 0);
    if (extract(v, 0) != 0x11 || extract(v, 7) != 0x01) fail(22);
    let w = bytesReadI64Le(lg, 0);
    if (w != 0x0177665544332211) fail(23);
    let fill: U8x16 = splat(0x5A);
    simdStoreBytes(lg, 16, fill);
    if (bytesGet(lg, 16) != 0x5A || bytesGet(lg, 31) != 0x5A) fail(24)
}

def checkVecAndMap(): Void = {
    // Vec growth across multiple doublings (fast path + grow slow path)
    let v: Vec Int = vecNew();
    for (i = 0) {
        if (i < 5000) {
            vecPush(v, i * 3 + 1);
            continue(i + 1)
        }
    };
    if (vecLen(v) != 5000 || vecAt(v, 0) != 1 || vecAt(v, 4999) != 14998) fail(30);
    vecSet(v, 100, 777);
    if (vecGetOr(v, 100, -1) != 777 || vecGetOr(v, -1, -1) != -1 || vecGetOr(v, 5000, -1) != -1) fail(31);
    match vecGet(v, 5000) {
        Some(_) -> fail(32),
        None -> (),
    };
    match vecPop(v) {
        Some(x) if (x == 14998) -> (),
        _ -> fail(33),
    };
    if (vecLen(v) != 4999) fail(34);

    // Map growth from empty (`None`), updates, deletes, and tombstone reuse
    let m: Map Int Int = mapNew();
    for (i = 0) {
        if (i < 2000) {
            mapInsert(m, i, i * 10);
            continue(i + 1)
        }
    };
    for (i = 0) {
        if (i < 500) {
            mapInsert(m, i, i * 20);
            continue(i + 1)
        }
    };
    if (mapLen(m) != 2000) fail(35);
    match mapGet(m, 42) {
        Some(x) if (x == 840) -> (),
        _ -> fail(36),
    };
    for (i = 0) {
        if (i < 1000) {
            if (!mapRemove(m, i)) fail(37);
            continue(i + 1)
        }
    };
    if (mapLen(m) != 1000) fail(38);
    for (i = 0) {
        if (i < 1000) {
            mapInsert(m, i + 10000, i);
            continue(i + 1)
        }
    };
    if (mapLen(m) != 2000) fail(39);
    let m2: Map Int Int = mapWithCapacity(64);
    mapInsert(m2, 7, 70);
    if (!mapRemove(m2, 7) || mapRemove(m2, 7) || mapLen(m2) != 0) fail(40);

    // Heap-element Vec & Map growth/overwrite/remove (Perceus RC soundness on fast/grow split)
    let vs: Vec String = vecNew();
    let ms: Map String String = mapNew();
    for (i = 0) {
        if (i < 256) {
            let k = "k_" + intToStr(i);
            let val = "v_" + intToStr(i);
            vecPush(vs, val);
            mapInsert(ms, k, val);
            continue(i + 1)
        }
    };
    if (vecLen(vs) != 256 || mapLen(ms) != 256) fail(41);
    mapInsert(ms, "k_42", "updated_42");
    match mapGet(ms, "k_42") {
        Some(s) if (s == "updated_42") -> (),
        _ -> fail(42),
    };
    if (!mapRemove(ms, "k_42") || mapLen(ms) != 255) fail(43)
}

def main(): Void = {
    checkLargeReuseZero();
    checkBytesZeroAndTbaa();
    checkVecAndMap();
    printLn("WAVE2A_FUNC_OK")
}
EOF

"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/functional$EXE_EXT" "$TMP_DIR/functional.sdr"
FUNC_OUT="$(strip_cr "$("$TMP_DIR/functional$EXE_EXT")")"
if [ "$FUNC_OUT" != "WAVE2A_FUNC_OK" ]; then
    echo "FAIL [wave2a_functional]: got '$FUNC_OUT'" >&2
    exit 1
fi

# ---------------------------------------------------------------------------
# 1b. Direct C runtime probe for 2-slot oversize cache state machine:
#     dirty-free 2/3/4 MiB -> 2+3 cached (5242880 B), 4 rejected (full) ->
#     re-alloc 3 MiB zeroed hits slot 1 (all zero bytes, balance drops to 2097152 B) ->
#     trim resets balance to 0 -> re-free 2 MiB re-enters cache (2097152 B).
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/oversize_probe.c" << 'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void *rc_alloc_zeroed(int64_t payload_bytes, int64_t hdr_imm);
extern void rc_free_large(void *payload);
extern void rc_trim(void);
extern int64_t rc_large_cache_bytes(void);

static void check(int cond, int code) {
    if (!cond) {
        fprintf(stderr, "oversize_probe failed at step %d (cache_bytes=%lld)\n",
                code, (long long)rc_large_cache_bytes());
        exit(code);
    }
}

int main(void) {
    const int64_t m2 = 2 * 1024 * 1024;
    const int64_t m3 = 3 * 1024 * 1024;
    const int64_t m4 = 4 * 1024 * 1024;
    const int64_t hdr = 32;

    rc_trim();
    check(rc_large_cache_bytes() == 0, 1);

    uint8_t *p2 = (uint8_t *)rc_alloc_zeroed(m2 - hdr, 0);
    uint8_t *p3 = (uint8_t *)rc_alloc_zeroed(m3 - hdr, 0);
    uint8_t *p4 = (uint8_t *)rc_alloc_zeroed(m4 - hdr, 0);
    check(p2 != NULL && p3 != NULL && p4 != NULL, 2);

    memset(p2, 0xA2, (size_t)(m2 - hdr));
    memset(p3, 0xB3, (size_t)(m3 - hdr));
    memset(p4, 0xC4, (size_t)(m4 - hdr));

    rc_free_large(p2);
    check(rc_large_cache_bytes() == m2, 3);
    rc_free_large(p3);
    check(rc_large_cache_bytes() == m2 + m3, 4);
    /* Both oversize slots are occupied -> 4 MiB must be rejected without growing cache_bytes. */
    rc_free_large(p4);
    check(rc_large_cache_bytes() == m2 + m3, 5);

    /* Requesting 3 MiB must hit slot 1, return strictly zeroed memory, and drop cache_bytes to 2 MiB. */
    uint8_t *q3 = (uint8_t *)rc_alloc_zeroed(m3 - hdr, 0);
    check(q3 != NULL, 6);
    check(rc_large_cache_bytes() == m2, 7);
    for (int64_t i = 0; i < m3 - hdr; i++) {
        if (q3[i] != 0) check(0, 8);
    }

    /* Requesting an uncached size (4 MiB) must miss both slots and leave cache_bytes at 2 MiB. */
    uint8_t *q4 = (uint8_t *)rc_alloc_zeroed(m4 - hdr, 0);
    check(q4 != NULL, 9);
    check(rc_large_cache_bytes() == m2, 10);

    rc_free_large(q3);
    check(rc_large_cache_bytes() == m2 + m3, 11);
    rc_free_large(q4);
    check(rc_large_cache_bytes() == m2 + m3, 12);

    /* Trim drains both slots and returns cache_bytes to 0. */
    rc_trim();
    check(rc_large_cache_bytes() == 0, 13);

    /* Re-entry after trim must work cleanly. */
    uint8_t *r2 = (uint8_t *)rc_alloc_zeroed(m2 - hdr, 0);
    check(r2 != NULL, 14);
    rc_free_large(r2);
    check(rc_large_cache_bytes() == m2, 15);
    rc_trim();
    check(rc_large_cache_bytes() == 0, 16);

    printf("OVERSIZE_PROBE_OK\n");
    return 0;
}
EOF
$CC $HOST_CC_TARGET -O2 "$TMP_DIR/oversize_probe.c" "$SIDRA_RUNTIME" $HOST_CC_LIBS $HOST_CC_PTHREAD -o "$TMP_DIR/oversize_probe$EXE_EXT"
PROBE_OUT="$(strip_cr "$("$TMP_DIR/oversize_probe$EXE_EXT")")"
if [ "$PROBE_OUT" != "OVERSIZE_PROBE_OK" ]; then
    echo "FAIL [wave2a_oversize_probe]: got '$PROBE_OUT'" >&2
    exit 1
fi

# ---------------------------------------------------------------------------
# 2. CLI `--cpu` profile validation (valid modes + error rejection) and
#    cross-platform native CC-spy propagation check (`build -c`, `--emit-bc`,
#    `run -g`, `test --no-run -j2`).
# ---------------------------------------------------------------------------
for mode in native v3 v2 portable x86-64-v3 x86-64-v2; do
    "$SIDRA_BIN" build --no-project --no-cache -O2 "--cpu=$mode" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/cpu_${mode}$EXE_EXT" "$TMP_DIR/functional.sdr"
done
"$SIDRA_BIN" build --no-project --no-cache -O2 --cpu native --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/cpu_sep$EXE_EXT" "$TMP_DIR/functional.sdr"
if [ "$(strip_cr "$("$TMP_DIR/cpu_native$EXE_EXT")")" != "WAVE2A_FUNC_OK" ] || [ "$(strip_cr "$("$TMP_DIR/cpu_sep$EXE_EXT")")" != "WAVE2A_FUNC_OK" ]; then
    echo "FAIL [wave2a_cpu_modes]: --cpu binary execution mismatch" >&2
    exit 1
fi
if "$SIDRA_BIN" build --no-project --cpu=invalid_isa "$TMP_DIR/functional.sdr" >/dev/null 2>&1; then
    echo "FAIL [wave2a_cpu_invalid]: expected --cpu=invalid_isa to fail" >&2
    exit 1
fi
if "$SIDRA_BIN" build --no-project --cpu >/dev/null 2>&1; then
    echo "FAIL [wave2a_cpu_missing]: expected bare --cpu to fail" >&2
    exit 1
fi

EXPECTED_CPU_FLAG=""
case "$UNAME_M" in
    arm64|aarch64) EXPECTED_CPU_FLAG="-mcpu=native" ;;
    x86_64|amd64)  EXPECTED_CPU_FLAG="-march=native" ;;
esac
if [ -n "$EXPECTED_CPU_FLAG" ]; then
    REAL_CC="$("$PYTHON" -c 'import shutil, sys; p = shutil.which(sys.argv[1]); assert p, sys.argv[1]; print(p)' "$CC")"
    cat > "$TMP_DIR/cc_spy.c" << 'EOF'
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#include <process.h>
static char *quote_win_arg(const char *s) {
    int need = (*s == '\0');
    for (const char *p = s; *p; p++) {
        if (*p == ' ' || *p == '\t' || *p == '"') { need = 1; break; }
    }
    if (!need) return _strdup(s);
    size_t cap = strlen(s) * 2 + 4;
    char *out = (char *)malloc(cap);
    char *w = out;
    *w++ = '"';
    for (const char *p = s; *p; p++) {
        size_t bs = 0;
        while (*p == '\\') { bs++; p++; }
        if (*p == '\0') {
            for (size_t k = 0; k < bs * 2; k++) *w++ = '\\';
            break;
        } else if (*p == '"') {
            for (size_t k = 0; k < bs * 2 + 1; k++) *w++ = '\\';
            *w++ = '"';
        } else {
            for (size_t k = 0; k < bs; k++) *w++ = '\\';
            *w++ = *p;
        }
    }
    *w++ = '"';
    *w = '\0';
    return out;
}
#else
#include <unistd.h>
#endif

int main(int argc, char **argv) {
    const char *real_cc = getenv("SIDRA_CC_SPY_REAL");
    const char *log_path = getenv("SIDRA_CC_SPY_LOG");
    if (!real_cc || !*real_cc) return 127;
    if (log_path && *log_path) {
        FILE *f = fopen(log_path, "a");
        if (f) {
            for (int i = 1; i < argc; i++) {
                if (i > 1) fputc(' ', f);
                fputs(argv[i], f);
            }
            fputc('\n', f);
            fclose(f);
        }
    }
#ifdef _WIN32
    const char **qargv = (const char **)malloc((size_t)(argc + 1) * sizeof(char *));
    if (!qargv) return 126;
    qargv[0] = quote_win_arg(real_cc);
    for (int i = 1; i < argc; i++) qargv[i] = quote_win_arg(argv[i]);
    qargv[argc] = NULL;
    int rc = (int)_spawnvp(_P_WAIT, real_cc, (const char *const *)qargv);
    return rc < 0 ? 127 : rc;
#else
    char **fwd = (char **)malloc((size_t)(argc + 1) * sizeof(char *));
    if (!fwd) return 126;
    fwd[0] = (char *)real_cc;
    for (int i = 1; i < argc; i++) fwd[i] = argv[i];
    fwd[argc] = NULL;
    execvp(real_cc, fwd);
    return 127;
#endif
}
EOF
    CC_SPY="$TMP_DIR/cc_spy$EXE_EXT"
    $CC $HOST_CC_TARGET -O2 "$TMP_DIR/cc_spy.c" -o "$CC_SPY"

    cat > "$TMP_DIR/cpu_tiny.sdr" << 'EOF'
def main(): Void = printLn("CPU_TINY_OK")
EOF
    cat > "$TMP_DIR/test_a.sdr" << 'EOF'
def test_a(): Void = if (1 + 1 != 2) panic("bad") else ()
EOF
    cat > "$TMP_DIR/test_b.sdr" << 'EOF'
def test_b(): Void = if (2 + 2 != 4) panic("bad") else ()
EOF

    check_spy_cpu_log() {
        _label="$1"
        _log="$2"
        _min_hits="$3"
        "$PYTHON" - "$_label" "$_log" "$EXPECTED_CPU_FLAG" "$_min_hits" << 'PY'
import pathlib, sys
label, log_path, flag, min_hits = sys.argv[1], pathlib.Path(sys.argv[2]), sys.argv[3], int(sys.argv[4])
lines = [ln.strip() for ln in log_path.read_text(encoding="utf-8").replace("\r\n", "\n").splitlines() if ln.strip()]
ir_lines = [ln for ln in lines if "-x ir" in ln]
assert len(ir_lines) >= min_hits, f"{label}: expected >= {min_hits} IR clang calls, got {len(ir_lines)} (all={lines})"
missing = [ln for ln in ir_lines if flag not in ln]
assert not missing, f"{label}: clang IR invocation(s) missing {flag!r}: {missing}"
PY
    }

    LOG_OBJ="$TMP_DIR/spy_obj.log"
    : > "$LOG_OBJ"
    CC="$CC_SPY" SIDRA_CC_SPY_REAL="$REAL_CC" SIDRA_CC_SPY_LOG="$LOG_OBJ" \
        "$SIDRA_BIN" build --no-project --no-cache -O2 --cpu=native -c -o "$TMP_DIR/cpu_tiny.o" "$TMP_DIR/cpu_tiny.sdr"
    check_spy_cpu_log "build -c" "$LOG_OBJ" 1

    LOG_BC="$TMP_DIR/spy_bc.log"
    : > "$LOG_BC"
    CC="$CC_SPY" SIDRA_CC_SPY_REAL="$REAL_CC" SIDRA_CC_SPY_LOG="$LOG_BC" \
        "$SIDRA_BIN" build --no-project --no-cache -O2 --cpu=native --emit-bc -o "$TMP_DIR/cpu_tiny.bc" "$TMP_DIR/cpu_tiny.sdr"
    check_spy_cpu_log "build --emit-bc" "$LOG_BC" 1

    LOG_RUNG="$TMP_DIR/spy_rung.log"
    : > "$LOG_RUNG"
    RUNG_OUT="$(strip_cr "$(CC="$CC_SPY" SIDRA_CC_SPY_REAL="$REAL_CC" SIDRA_CC_SPY_LOG="$LOG_RUNG" \
        "$SIDRA_BIN" run -g --no-project --no-cache --cpu=native --runtime "$SIDRA_RUNTIME" "$TMP_DIR/cpu_tiny.sdr")")"
    if [ "$RUNG_OUT" != "CPU_TINY_OK" ]; then
        echo "FAIL [wave2a_cpu_run_g]: got '$RUNG_OUT'" >&2
        exit 1
    fi
    check_spy_cpu_log "run -g" "$LOG_RUNG" 1

    LOG_TESTJ2="$TMP_DIR/spy_testj2.log"
    : > "$LOG_TESTJ2"
    CC="$CC_SPY" SIDRA_CC_SPY_REAL="$REAL_CC" SIDRA_CC_SPY_LOG="$LOG_TESTJ2" \
        "$SIDRA_BIN" test --no-run --no-cache --cpu=native -j2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/test_a.sdr" "$TMP_DIR/test_b.sdr" >/dev/null
    check_spy_cpu_log "test -j2" "$LOG_TESTJ2" 2
fi

# ---------------------------------------------------------------------------
# 3. `Vec` `@llvm.assume` positive check (scoped to `addVecF64` body + operands +
#    LLVM loop-vectorize remark) AND negative IR controls (different Vecs, branch
#    mutation, loop back-edge mutation, and user-shadowed `data Vec a` with
#    identical `{ arr: Cell (MutArray a), len: Cell Int }` field shape).
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/vec_autovec.sdr" << 'EOF'
use std.vec.{Vec, vecLen, vecAt, vecSet, vecNew, vecPush}
use std.str.floatToStr

pub def addVecF64(a: Vec Float, b: Vec Float, out: Vec Float): Void = {
    let n = vecLen(a);
    if (n <= vecLen(b) && n <= vecLen(out)) {
        for (i = 0) {
            if (i < n) {
                vecSet(out, i, vecAt(a, i) + vecAt(b, i));
                continue(i + 1)
            }
        }
    }
}

def main(): Void = {
    let a: Vec Float = vecNew();
    let b: Vec Float = vecNew();
    let c: Vec Float = vecNew();
    vecPush(a, 1.5); vecPush(b, 2.5); vecPush(c, 0.0);
    addVecF64(a, b, c);
    printLn(floatToStr(vecAt(c, 0)))
}
EOF

"$SIDRA_BIN" --no-project --export addVecF64 -e "$TMP_DIR/vec_autovec.sdr" -O2 -o "$TMP_DIR/vec_autovec.ll"
"$PYTHON" - "$TMP_DIR/vec_autovec.ll" << 'PY'
import pathlib, re, sys

ir = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
m = re.search(r'^define [^\n]*@(?:__sdr_fn_)?addVecF64\([^\n]*\n(.*?^\})', ir, re.M | re.S)
assert m, "addVecF64 not found in vec_autovec.ll"
body_add = m.group(1)
assumes = re.findall(r'call void @llvm\.assume\(i1 (%\w+)\)', body_add)
assert len(assumes) >= 3, f"expected >= 3 @llvm.assume calls in addVecF64, got {len(assumes)}:\n{body_add}"
for ok_reg in assumes:
    m_cmp = re.search(rf'^\s*{re.escape(ok_reg)}\s*=\s*icmp ule i64 (%\w+),\s*(%\w+)', body_add, re.M)
    assert m_cmp, f"assume operand {ok_reg} in addVecF64 is not `icmp ule i64`:\n{body_add}"
    cap_reg = m_cmp.group(2)
    m_cap = re.search(rf'^\s*{re.escape(cap_reg)}\s*=\s*load i64,\s*ptr\s*%\w+,[^\n]*!invariant\.group[^\n]*!tbaa', body_add, re.M)
    assert m_cap, f"assume RHS {cap_reg} in addVecF64 is not an invariant array-len load:\n{body_add}"
PY

LV_REMARKS="$($CC $HOST_CC_TARGET -O2 -Rpass=loop-vectorize -Rpass-missed=loop-vectorize -Wno-override-module -x ir "$TMP_DIR/vec_autovec.ll" -S -emit-llvm -o "$TMP_DIR/vec_autovec.opt.ll" 2>&1 || true)"
if ! printf '%s\n' "$LV_REMARKS" | grep -q "vectorized loop"; then
    echo "FAIL [wave2a_vec_autovec]: expected LLVM loop-vectorize to vectorize addVecF64; remarks: $LV_REMARKS" >&2
    exit 1
fi
if printf '%s\n' "$LV_REMARKS" | grep -q "loop not vectorized"; then
    echo "FAIL [wave2a_vec_autovec]: unexpected missed loop vectorization; remarks: $LV_REMARKS" >&2
    exit 1
fi

# Negative controls 1-3: different containers, branch grow, and loop back-edge grow must never
# pair a stale or cross-container `len` load into `@llvm.assume`.
cat > "$TMP_DIR/vec_assume_neg.sdr" << 'EOF'
use std.vec.{Vec, vecLen, vecAt, vecNew, vecPush}

pub def negDiffVecs(a: Vec Int, b: Vec Int): Int = {
    let na = vecLen(a);
    na + vecAt(b, 0)
}

pub def negBranchGrow(v: Vec Int, cond: Bool): Int = {
    let n0 = vecLen(v);
    if (cond) { vecPush(v, 99) } else ();
    n0 + vecAt(v, 0)
}

pub def negLoopBackEdgeGrow(v: Vec Int, k: Int): Int = {
    let n0 = vecLen(v);
    let acc = for (s = 0, i = 0) {
        if (i < k) {
            vecPush(v, i);
            continue(s + vecAt(v, i), i + 1)
        } else s
    };
    acc + n0
}

def main(): Void = {
    let vi: Vec Int = vecNew();
    let vb: Vec Int = vecNew();
    vecPush(vb, 7);
    let r1 = negBranchGrow(vi, true);
    let r2 = negLoopBackEdgeGrow(vi, 20);
    let r3 = negDiffVecs(vi, vb);
    if (r1 != 99 || r2 < 0 || r3 != 28) panic("neg controls runtime mismatch") else ()
}
EOF
"$SIDRA_BIN" --no-project --export negDiffVecs --export negBranchGrow --export negLoopBackEdgeGrow -e "$TMP_DIR/vec_assume_neg.sdr" -O2 -o "$TMP_DIR/vec_assume_neg.ll"
"$PYTHON" - "$TMP_DIR/vec_assume_neg.ll" << 'PY'
import pathlib, re, sys

ir = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")

def get_fn_body(fn_stem: str) -> str:
    m = re.search(rf'^define [^\n]*@(?:__sdr_fn_)?{re.escape(fn_stem)}\([^\n]*\n(.*?^\}})', ir, re.M | re.S)
    assert m, f"function {fn_stem} not found in vec_assume_neg.ll"
    return m.group(1)

for neg_fn in ("negDiffVecs", "negBranchGrow", "negLoopBackEdgeGrow"):
    neg_body = get_fn_body(neg_fn)
    entry_block = neg_body.split("\n\n", 1)[0]
    m_first_len = re.search(r'^\s*(%\w+)\s*=\s*load i64,\s*ptr\s*%\w+,', entry_block, re.M)
    assert m_first_len, f"expected entry-block len load in {neg_fn}:\n{entry_block}"
    stale_len_reg = m_first_len.group(1)
    for ok_reg in re.findall(r'call void @llvm\.assume\(i1 (%\w+)\)', neg_body):
        m_cmp = re.search(rf'^\s*{re.escape(ok_reg)}\s*=\s*icmp ule i64 (%\w+),\s*(%\w+)', neg_body, re.M)
        assert m_cmp, f"assume operand {ok_reg} in {neg_fn} is not icmp ule i64"
        assert m_cmp.group(1) != stale_len_reg, (
            f"stale/cross-container len {stale_len_reg} was erroneously paired in @llvm.assume inside {neg_fn}:\n{neg_body}"
        )
PY
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/vec_assume_neg$EXE_EXT" "$TMP_DIR/vec_assume_neg.sdr"
"$TMP_DIR/vec_assume_neg$EXE_EXT"

# Negative control 4: user-defined `Vec` shadowing `std.vec.Vec` with IDENTICAL field names and types.
cat > "$TMP_DIR/shadow_vec.sdr" << 'EOF'
pub data Vec a {
    Vec { arr: Cell (MutArray a), len: Cell Int },
}

pub def readShadowVec(v: Vec Int): Int = match v {
    Vec { arr: arrCell, len: lenCell } -> {
        let n = @lenCell;
        let a = @arrCell;
        n + arrayLen(a)
    },
}

def main(): Void = {
    let v = Vec { arr: cell arrayNew(2, 0), len: cell 10 };
    if (readShadowVec(v) != 12) panic("shadow mismatch") else ()
}
EOF
"$SIDRA_BIN" --no-project --export readShadowVec -e "$TMP_DIR/shadow_vec.sdr" -O2 -o "$TMP_DIR/shadow_vec.ll"
"$PYTHON" - "$TMP_DIR/shadow_vec.ll" << 'PY'
import pathlib, re, sys
ir = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
m = re.search(r'^define [^\n]*@(?:__sdr_fn_)?readShadowVec\([^\n]*\n(.*?^\})', ir, re.M | re.S)
assert m, "readShadowVec not found in shadow_vec.ll"
assert "@llvm.assume" not in m.group(1), f"user-shadowed Vec must never emit @llvm.assume:\n{m.group(1)}"
PY
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/shadow_vec$EXE_EXT" "$TMP_DIR/shadow_vec.sdr"
"$TMP_DIR/shadow_vec$EXE_EXT"

# ---------------------------------------------------------------------------
# 4. Internal `__bytesWithSyncPtr` restriction & untyped raw `Ptr` TBAA soundness
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/bad_sync_ptr.sdr" << 'EOF'
use std.bytes.{bytesZeroed, __bytesWithSyncPtr}

def main(): Void = {
    let b = bytesZeroed(16);
    let _ = __bytesWithSyncPtr(b, (_, n) -> n);
    ()
}
EOF
if "$SIDRA_BIN" check --no-project "$TMP_DIR/bad_sync_ptr.sdr" >/dev/null 2>&1; then
    echo "FAIL [wave2a_sync_ptr_restrict]: user code was allowed to call __bytesWithSyncPtr" >&2
    exit 1
fi

"$SIDRA_BIN" --no-project -e "$TMP_DIR/functional.sdr" -O2 -o "$TMP_DIR/functional.ll"
if grep -q "sidra_raw_mem" "$TMP_DIR/functional.ll"; then
    echo "FAIL [wave2a_tbaa_raw_ptr]: unexpected narrow sidra_raw_mem TBAA node in functional.ll" >&2
    exit 1
fi
if ! grep -q "noalias nonnull ptr @__sdr_rc_alloc_fast" "$TMP_DIR/functional.ll"; then
    echo "FAIL [wave2a_alloc_fast_noalias]: expected noalias nonnull ptr on __sdr_rc_alloc_fast" >&2
    exit 1
fi

# C FFI same-address `Cell Int` + `Ptr` AND `MutArray Int` elem0 + `Ptr` aliasing parity
# (`-O0` vs `-O2` must both return 35 35; raw `Ptr` stores must omit `!tbaa`).
cat > "$TMP_DIR/ffi_ptr_alias.sdr" << 'EOF'
use sys.ffi.writeI64Le

extern "c_mutarr_elem0_ptr" def cMutArrElem0Ptr(a: MutArray Int): Ptr

pub def cell_ptr_alias_diff(c: Cell Int, p: Ptr): Int = {
    let before = @c;
    writeI64Le(p, 0, 42);
    let after = @c;
    after - before
}

pub def mutarr_ptr_alias_diff(): Int = {
    let a = arrayNew(4, 7);
    let p = cMutArrElem0Ptr(a);
    let before = arrayGet(a, 0);
    writeI64Le(p, 0, 42);
    let after = arrayGet(a, 0);
    after - before
}
EOF
cat > "$TMP_DIR/ffi_ptr_driver.c" << 'EOF'
#include <stdint.h>
#include <stdio.h>

void *c_mutarr_elem0_ptr(void *arr) {
    return (void *)((char *)arr + 8);
}

extern int64_t cell_ptr_alias_diff(int64_t *c, void *p);
extern int64_t mutarr_ptr_alias_diff(void);

int main(void) {
    int64_t v = 7;
    int64_t d1 = cell_ptr_alias_diff(&v, (void *)&v);
    int64_t d2 = mutarr_ptr_alias_diff();
    printf("%lld %lld\n", (long long)d1, (long long)d2);
    return 0;
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --no-main --export cell_ptr_alias_diff --export mutarr_ptr_alias_diff -e -O2 -o "$TMP_DIR/ffi_ptr_alias.ll" "$TMP_DIR/ffi_ptr_alias.sdr"
"$PYTHON" - "$TMP_DIR/ffi_ptr_alias.ll" << 'PY'
import pathlib, sys
ir = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
assert "sidra_raw_mem" not in ir, "raw Ptr accesses must not emit narrow sidra_raw_mem TBAA node"
stores = [ln.strip() for ln in ir.splitlines() if "store i64 42," in ln]
assert len(stores) >= 2, f"expected >=2 raw Ptr i64 42 stores in ffi_ptr_alias.ll, got {stores}"
for st in stores:
    assert "!tbaa" not in st, f"raw Ptr store must omit !tbaa: {st}"
PY
for opt_lvl in 0 2; do
    "$SIDRA_BIN" build --no-project --no-cache --no-main --export cell_ptr_alias_diff --export mutarr_ptr_alias_diff -c "-O${opt_lvl}" -o "$TMP_DIR/ffi_ptr_O${opt_lvl}.o" "$TMP_DIR/ffi_ptr_alias.sdr"
    $CC $HOST_CC_TARGET "-O${opt_lvl}" "$TMP_DIR/ffi_ptr_driver.c" "$TMP_DIR/ffi_ptr_O${opt_lvl}.o" "$SIDRA_RUNTIME" $HOST_CC_LIBS $HOST_CC_PTHREAD -o "$TMP_DIR/ffi_ptr_O${opt_lvl}$EXE_EXT"
    ALIAS_OUT="$(strip_cr "$("$TMP_DIR/ffi_ptr_O${opt_lvl}$EXE_EXT")")"
    if [ "$ALIAS_OUT" != "35 35" ]; then
        echo "FAIL [wave2a_ffi_ptr_alias_O${opt_lvl}]: expected '35 35', got '$ALIAS_OUT'" >&2
        exit 1
    fi
done

# ---------------------------------------------------------------------------
# 5. Cold Z3 proofs + body-only `error[verify]` negative mutants for all 11 new kernels
# ---------------------------------------------------------------------------
VERIFY_STATUS="SKIP"
if [ "$SIDRA_SKIP_VERIFY" != "1" ]; then
    "$SIDRA_BIN" verify --freestanding --no-project --src-root runtime/src --no-cache \
        --fn rcLargeCacheClassify --fn rcLargeCacheCanAdmit --fn rcLargeCacheSubBytes --fn rcAlignUp64 \
        --fn rcOversizePopStep --fn rcOversizePushStep --fn rcOversizeTrimStep \
        runtime/src/rc_types/kernel.sdr >/dev/null

    "$SIDRA_BIN" verify --no-project --no-cache \
        --fn vecNextCap --fn vecPushPlan \
        std.vec >/dev/null

    "$SIDRA_BIN" verify --no-project --no-cache \
        --fn mapInsertFastPlan \
        std.map >/dev/null

    "$SIDRA_BIN" verify --no-project --no-cache \
        --fn tbaaAllowsNarrowTag \
        src/codegen/purity_kernel.sdr >/dev/null

    "$SIDRA_BIN" verify --no-cache \
        --fn vecAssumeMatchEntry \
        src/core/facts/env.sdr >/dev/null

    "$PYTHON" - "$SIDRA_BIN" "$TMP_DIR" << 'PY'
import pathlib, subprocess, sys

sidra_bin = sys.argv[1]
tmp_dir = pathlib.Path(sys.argv[2])

rt_src = pathlib.Path("runtime/src/rc_types/kernel.sdr").read_text(encoding="utf-8")
vec_src = pathlib.Path("stdlib/std/vec.sdr").read_text(encoding="utf-8")
map_src = pathlib.Path("stdlib/std/map.sdr").read_text(encoding="utf-8")
tbaa_src = pathlib.Path("src/codegen/purity_kernel.sdr").read_text(encoding="utf-8")
facts_env_src = pathlib.Path("src/core/facts/env.sdr").read_text(encoding="utf-8")

def extract_block(src: str, sig_prefix: str) -> str:
    idx = src.index(sig_prefix)
    lines = src[idx:].splitlines()
    out = []
    for i, ln in enumerate(lines):
        if i > 0 and ln == "":
            break
        out.append(ln)
    return "\n".join(out) + "\n"

vec_kernels_src = (
    extract_block(vec_src, "pub verified def vecNextCap(")
    + "\n"
    + extract_block(vec_src, "pub data VecPushAction {")
    + "\n"
    + extract_block(vec_src, "pub verified def vecPushPlan(")
)
map_kernels_src = (
    extract_block(map_src, "pub data MapInsertAction {")
    + "\n"
    + extract_block(map_src, "pub verified def mapInsertFastPlan(")
)
vec_assume_src = (
    extract_block(facts_env_src, "pub data VecFieldKind {")
    + "\n"
    + extract_block(facts_env_src, "pub data VecAssumeMatch {")
    + "\n"
    + extract_block(facts_env_src, "pub verified def vecAssumeMatchEntry(")
)

# Confirm extracted production std.vec, std.map & core.facts.env kernels prove cold cleanly
for fname, content, fn_flags in [
    ("vec_kernels_ok.sdr", vec_kernels_src, ["--fn", "vecNextCap", "--fn", "vecPushPlan"]),
    ("map_kernels_ok.sdr", map_kernels_src, ["--fn", "mapInsertFastPlan"]),
    ("vec_assume_ok.sdr", vec_assume_src, ["--fn", "vecAssumeMatchEntry"]),
]:
    p_path = tmp_dir / fname
    p_path.write_text(content, encoding="utf-8")
    p_ok = subprocess.run(
        [sidra_bin, "verify", "--no-project", "--no-cache", *fn_flags, str(p_path)],
        capture_output=True, text=True,
    )
    assert p_ok.returncode == 0, f"extracted {fname} failed verify:\n{p_ok.stdout}\n{p_ok.stderr}"

def check_mutant(name, base_src, old, new, fn_name, extra_args):
    assert old in base_src, f"anchor not found for mutant {name}: {old!r}"
    mut_src = base_src.replace(old, new, 1)
    mut_path = tmp_dir / f"mut_{name}.sdr"
    mut_path.write_text(mut_src, encoding="utf-8")
    p = subprocess.run(
        [sidra_bin, "verify", "--no-project", "--no-cache", *extra_args, "--fn", fn_name, str(mut_path)],
        capture_output=True, text=True,
    )
    out = p.stdout + "\n" + p.stderr
    assert p.returncode != 0, f"mutant {name} unexpectedly passed verify!\n{out}"
    assert "error[verify]" in out, f"mutant {name} did not fail with error[verify]!\n{out}"
    assert "0 unknown" in out, f"mutant {name} returned unknown instead of refutation!\n{out}"

# Runtime kernel mutants (body-only)
check_mutant(
    "classify_oversize_oob",
    rt_src,
    "= if ((mapSize & 16383) != 0 || mapSize < 16384 || mapSize > 16777216) LctNone",
    "= if ((mapSize & 16383) != 0 || mapSize < 16384 || mapSize > 33554432) LctNone",
    "rcLargeCacheClassify",
    ["--freestanding", "--src-root", "runtime/src"],
)
check_mutant(
    "classify_wrong_tier",
    rt_src,
    "else if (mapSize <= 1048576) LctBucket(rcLargeCacheBucket(mapSize))",
    "else if (mapSize < 1048576) LctBucket(rcLargeCacheBucket(mapSize))",
    "rcLargeCacheClassify",
    ["--freestanding", "--src-root", "runtime/src"],
)
check_mutant(
    "admit_off_by_one",
    rt_src,
    "= mapSize <= limit && curBytes <= limit - mapSize",
    "= mapSize <= limit && curBytes <= limit - mapSize + 1",
    "rcLargeCacheCanAdmit",
    ["--freestanding", "--src-root", "runtime/src"],
)
check_mutant(
    "sub_underflow",
    rt_src,
    "= if (curBytes >= mapSize) curBytes - mapSize else 0",
    "= curBytes - mapSize",
    "rcLargeCacheSubBytes",
    ["--freestanding", "--src-root", "runtime/src"],
)
check_mutant(
    "align64_overflow",
    rt_src,
    "= if (sizeBytes > 9223372036854775744) 0",
    "= if (sizeBytes > 9223372036854775800) 0",
    "rcAlignUp64",
    ["--freestanding", "--src-root", "runtime/src"],
)
check_mutant(
    "align64_mask",
    rt_src,
    "else (sizeBytes + 63) & (-64)",
    "else (sizeBytes + 62) & (-64)",
    "rcAlignUp64",
    ["--freestanding", "--src-root", "runtime/src"],
)
check_mutant(
    "oversize_pop_disable_slot1",
    rt_src,
    "else if (s1 == reqSize) (1, s0, 0, rcLargeCacheSubBytes(curBytes, reqSize))",
    "else if (false) (1, s0, 0, rcLargeCacheSubBytes(curBytes, reqSize))",
    "rcOversizePopStep",
    ["--freestanding", "--src-root", "runtime/src"],
)
check_mutant(
    "oversize_push_ignore_full",
    rt_src,
    "else if (s1 == 0) (1, s0, mapSize, curBytes + mapSize)",
    "else if (s1 >= 0) (1, s0, mapSize, curBytes + mapSize)",
    "rcOversizePushStep",
    ["--freestanding", "--src-root", "runtime/src"],
)
check_mutant(
    "oversize_trim_drop_s1",
    rt_src,
    "= (0, 0, rcLargeCacheSubBytes(rcLargeCacheSubBytes(curBytes, s0), s1))",
    "= (0, 0, rcLargeCacheSubBytes(curBytes, s0))",
    "rcOversizeTrimStep",
    ["--freestanding", "--src-root", "runtime/src"],
)

# Stdlib std.vec kernel mutants (body-only)
check_mutant(
    "vec_next_cap_under_min",
    vec_kernels_src,
    "if (curCap < 8) 8 else if (curCap >= halfMax) maxCap else curCap * 2",
    "if (curCap < 8) 4 else if (curCap >= halfMax) maxCap else curCap * 2",
    "vecNextCap",
    [],
)
check_mutant(
    "vec_next_cap_linear_growth",
    vec_kernels_src,
    "if (curCap < 8) 8 else if (curCap >= halfMax) maxCap else curCap * 2",
    "if (curCap < 8) 8 else if (curCap >= halfMax) maxCap else curCap + 1",
    "vecNextCap",
    [],
)
check_mutant(
    "vec_push_fast_len_plus_two",
    vec_kernels_src,
    "else if (curLen < curCap) (VpaWriteInPlace, curCap, curLen + 1)",
    "else if (curLen < curCap) (VpaWriteInPlace, curCap, curLen + 2)",
    "vecPushPlan",
    [],
)
check_mutant(
    "vec_push_grow_wrong_len",
    vec_kernels_src,
    "(VpaGrow, vecNextCap(baseCap), curLen + 1)",
    "(VpaGrow, vecNextCap(baseCap), curLen)",
    "vecPushPlan",
    [],
)

# Stdlib std.map kernel mutants (body-only)
check_mutant(
    "map_insert_tombstone_bumps_used",
    map_kernels_src,
    "else if (!isFreshEmpty || used < limit) (MiaWriteSlot, len + 1, if (isFreshEmpty) used + 1 else used)",
    "else if (!isFreshEmpty || used < limit) (MiaWriteSlot, len + 1, used + 1)",
    "mapInsertFastPlan",
    [],
)
check_mutant(
    "map_insert_skip_grow_at_limit",
    map_kernels_src,
    "else if (!isFreshEmpty || used < limit) (MiaWriteSlot, len + 1, if (isFreshEmpty) used + 1 else used)",
    "else if (!isFreshEmpty || used <= limit) (MiaWriteSlot, len + 1, if (isFreshEmpty) used + 1 else used)",
    "mapInsertFastPlan",
    [],
)

# Codegen TBAA narrow-tag admission kernel mutants (body-only)
check_mutant(
    "tbaa_raw_ptr_narrow_tag",
    tbaa_src,
    "    TakRawPtr -> false,",
    "    TakRawPtr -> true,",
    "tbaaAllowsNarrowTag",
    [],
)
check_mutant(
    "tbaa_cell_freestanding_narrow_tag",
    tbaa_src,
    "    TakCell -> !isFreestanding,",
    "    TakCell -> true,",
    "tbaaAllowsNarrowTag",
    [],
)

# Core facts Vec assume pairing/invalidation kernel mutants (body-only)
check_mutant(
    "vec_assume_ignore_mut_epoch",
    vec_assume_src,
    "|| candMutCount != curMutCount || candScopeDepth > curScopeDepth) VamIgnore",
    "|| candScopeDepth > curScopeDepth) VamIgnore",
    "vecAssumeMatchEntry",
    [],
)
check_mutant(
    "vec_assume_ignore_scope_depth",
    vec_assume_src,
    "|| candMutCount != curMutCount || candScopeDepth > curScopeDepth) VamIgnore",
    "|| candMutCount != curMutCount) VamIgnore",
    "vecAssumeMatchEntry",
    [],
)
check_mutant(
    "vec_assume_ignore_vec_id",
    vec_assume_src,
    "= if (!candActive || candVecId < 0 || candVecId != curVecId",
    "= if (!candActive || candVecId < 0",
    "vecAssumeMatchEntry",
    [],
)

print("Z3_WAVE2A_MUTANTS_OK (11 kernels, 20 mutants refuted)")
PY
    VERIFY_STATUS="PASS"
fi

echo "PASS [wave2a_perf_invariants]: functional=PASS oversize=PASS cpu=PASS autovec=PASS tbaa=PASS verify=$VERIFY_STATUS"

#!/bin/sh
# Wave 1 regression test suite: FFI auto-pin & out-params (`Bytes`, `Cell T`, `ForeignPtr`).
# Covers:
#   1. Direct `Bytes` (boxed & inline-cell) in blocking & `noalloc` `extern` calls + newtype.
#      Asserts LLVM IR loads `%rawBuf` BEFORE `gc_enter_blocking_capture()` and pins BOTH
#      `%bytesObj` AND `%rawBuf` via `asm sideeffect "", "r,~{memory}"`.
#   2. Multi-threaded & re-entrant evacuating GC stress on blocking `extern` with nursery `Bytes`.
#   3. Direct `Cell T` (`Int`, `Int32`, `Float`, `Float32`, `Char`, `Ptr`, `Option Ptr`,
#      `extern data`, nested `extern data`, transparent newtypes, `extern ptr`, loop reuse).
#      Asserts `escape.sdr` lowers local `Cell T` passed to `extern` to stack `alloca` (0 `gc_alloc`).
#   4. Escaping / `ActiveInlineCell` `Cell T` passed to `extern` (pins host + slotPtr).
#   5. Direct `ForeignPtr` (and transparent newtype) auto-unwrap via `gc_foreign_ptr_get` + keep-alive.
#   6. Negative compile-time checks: `Cell Bool`, `extern data` w/ `Bool`, newtype w/ `Bool`,
#      GC-scanned `Cell` payloads (`String`, `Option String`, `Option Int`, `Bytes`, `List Int`,
#      `ForeignPtr`, nested `Cell`), polymorphic `Cell a`, `Bytes`/`Cell` return types, `extern ptr`.
#   7. `--target js` and `--target wasm-gc` compile-time rejections for C FFI `Bytes`/`Cell`/`ForeignPtr`.
#   8. Parameter order independence and `SIDRA_JOBS=1` vs `SIDRA_JOBS=4` consistency.
set -eu

SIDRA_TEST_PREFIX="sidra_ffi_auto_pin"
. "$(dirname "$0")/lib_test.sh"

expect_check_err() {
    name="$1"
    file="$2"
    pattern="$3"
    set +e
    out="$("$ABS_SIDRA_BIN" check --no-project --no-cache "$file" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [$name]: expected sidra check error matching '$pattern', but succeeded" >&2
        exit 1
    fi
    if ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
        echo "FAIL [$name]: error did not match '$pattern': $out" >&2
        exit 1
    fi
    echo "PASS [$name]"
    PASS=$((PASS + 1))
}

expect_target_err() {
    name="$1"
    target="$2"
    file="$3"
    pattern="$4"
    set +e
    out="$("$ABS_SIDRA_BIN" build --no-project --no-cache --target "$target" "$file" -o "$TMP_DIR/${name}.out" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [$name]: expected --target $target build error matching '$pattern', but succeeded" >&2
        exit 1
    fi
    if ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
        echo "FAIL [$name]: error did not match '$pattern': $out" >&2
        exit 1
    fi
    echo "PASS [$name]"
    PASS=$((PASS + 1))
}

# Build C test harness object
cat > "$TMP_DIR/ffi_helper.c" <<'EOF'
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int32_t a;
    double b;
} TestPair;

typedef struct {
    TestPair p;
    void* q;
} TestOuter;

static int32_t g_sentinel = 12345;

void ffi_fill_bytes_blocking(uint8_t* buf, int32_t len, uint8_t seed) {
    for (int32_t i = 0; i < len; i++) {
        buf[i] = (uint8_t)((seed + i) & 0xFF);
    }
}

void ffi_fill_bytes_noalloc(uint8_t* buf, int32_t len, uint8_t seed) {
    for (int32_t i = 0; i < len; i++) {
        buf[i] = (uint8_t)((seed + i * 3) & 0xFF);
    }
}

void ffi_bytes_gc_callback(uint8_t* buf, int32_t len, void (*cb)(void)) {
    for (int32_t i = 0; i < len; i++) {
        buf[i] = (uint8_t)((0xA5 ^ (i & 0xFF)) & 0xFF);
    }
    if (cb) cb();
    for (int32_t i = 0; i < len; i++) {
        buf[i] = (uint8_t)(buf[i] ^ 0x5A);
    }
}

void ffi_out_scalars(int64_t* oi, int32_t* oi32, double* of, float* of32, uint8_t* oc) {
    *oi = 9001234567LL;
    *oi32 = -42;
    *of = 3.25;
    *of32 = 1.5f;
    *oc = 'Z';
}

void ffi_out_opt_ptr(void** outp, int32_t make_null) {
    *outp = make_null ? NULL : (void*)&g_sentinel;
}

int32_t ffi_read_ptr_i32(void* p) {
    return p ? *(int32_t*)p : -1;
}

void ffi_out_pair(TestPair* p, int32_t a, double b) {
    p->a = a;
    p->b = b;
}

void ffi_out_outer(TestOuter* o, int32_t a, double b, int32_t make_null) {
    o->p.a = a;
    o->p.b = b;
    o->q = make_null ? NULL : (void*)&g_sentinel;
}

void ffi_out_reordered_a(int32_t* out, uint8_t* buf, int64_t x) {
    *out = (int32_t)x + (int32_t)buf[0];
}

void ffi_out_reordered_b(int64_t x, uint8_t* buf, int32_t* out) {
    *out = (int32_t)x + (int32_t)buf[0];
}

void ffi_inc_cell_i32(int32_t* out, int32_t delta) {
    *out += delta;
}

int32_t ffi_read_foreign(const int32_t* p) {
    return p ? *p : -999;
}

void ffi_write_foreign(int32_t* p, int32_t v) {
    if (p) *p = v;
}

void* ffi_inc_cell_fn_ptr(void) {
    return (void*)ffi_inc_cell_i32;
}
EOF

"$CC" -O2 -c "$TMP_DIR/ffi_helper.c" -o "$TMP_DIR/ffi_helper.o"

# 1. Positive E2E test + GC evacuation stress + stack cell + inline cell + ForeignPtr
cat > "$TMP_DIR/pos_ffi.sdr" <<'EOF'
use std.bytes.{Bytes, bytesNew, bytesZeroed, bytesGet, bytesSet, bytesPushByte, bytesLen}
use std.conc.{spawn, await}
use sys.ffi.{foreignAlloc, writeI32Le}
use std.str.intToStr

extern "rc_trim" def gcCollectMajor(): Void
extern "ffi_fill_bytes_blocking" def cFillBlocking(b: Bytes, len: Int32, seed: Char): Void
extern noalloc "ffi_fill_bytes_noalloc" def cFillNoAlloc(b: Bytes, len: Int32, seed: Char): Void
extern "ffi_bytes_gc_callback" def cBytesGcCb(b: Bytes, len: Int32, cb: CFnPtr (() -> Void)): Void
extern "ffi_out_scalars" def cOutScalars(oi: Cell Int, oi32: Cell Int32, of: Cell Float, of32: Cell Float32, oc: Cell Char): Void
extern "ffi_out_opt_ptr" def cOutOptPtr(outp: Cell (Option Ptr), makeNull: Int32): Void
extern "ffi_read_ptr_i32" def cReadPtrI32(p: Ptr): Int32
extern "ffi_out_pair" def cOutPair(p: Cell TestPair, a: Int32, b: Float): Void
extern "ffi_out_outer" def cOutOuter(o: Cell TestOuter, a: Int32, b: Float, makeNull: Int32): Void
extern "ffi_out_reordered_a" def cReorderA(out: Cell Int32, buf: Bytes, x: Int): Void
extern "ffi_out_reordered_b" def cReorderB(x: Int, buf: Bytes, out: Cell Int32): Void
extern "ffi_inc_cell_i32" def cIncCell(out: Cell Int32, delta: Int32): Void
extern "ffi_read_foreign" def cReadForeign(p: ForeignPtr): Int32
extern "ffi_write_foreign" def cWriteForeign(p: ForeignPtr, v: Int32): Void
extern "ffi_read_foreign" def cReadId(p: FpId): Int32
extern noalloc "rc_foreign_ptr_get" def cFpRawNoDoubleUnwrap(fp: ForeignPtr): Ptr
extern "ffi_fill_bytes_blocking" def cFillMyBytes(b: MyBytes, len: Int32, seed: Char): Void
extern "ffi_inc_cell_i32" def cIncMyOut(out: MyOut, delta: Int32): Void
extern "ffi_inc_cell_i32" def cIncMyInt32(out: Cell MyInt32, delta: Int32): Void
extern "ffi_inc_cell_fn_ptr" def cIncCellFnPtr(): Ptr
extern ptr def callIncCell(fp: Ptr, out: Cell Int32, delta: Int32): Void

extern data TestPair {
    a: Int32,
    b: Float,
}

extern data TestOuter {
    p: TestPair,
    q: Option Ptr,
}

data FpId(ForeignPtr)
data MyBytes(Bytes)
data MyOut(Cell Int32)
data MyInt32(Int32)
data Holder {
    hCell: Cell Int32,
}

data HeapInlineHolder {
    hhCell: Cell Int32,
    hhF0: Int,
    hhF1: Int,
    hhF2: Int,
    hhF3: Int,
    hhF4: Int,
    hhF5: Int,
    hhF6: Int,
    hhF7: Int,
}

def makeHeapCell(v: Int32): Cell Int32 = cell v

def makeHeapInline(v: Int32): HeapInlineHolder = {
    let c = cell v;
    HeapInlineHolder { hhCell: c, hhF0: 1, hhF1: 2, hhF2: 3, hhF3: 4, hhF4: 5, hhF5: 6, hhF6: 7, hhF7: 8 }
}

def gResizeTarget: Cell Bytes = cell bytesZeroed(32)

def resizeTargetCb(): Void = {
    let b = @gResizeTarget;
    let i = cell 0;
    while (@i < 512) {
        bytesPushByte(b, (@i + 7) & 255);
        i <- @i + 1
    }
}

def forceMajorGcCb(): Void = {
    let i = cell 0;
    while (@i < 200) {
        let _ = bytesZeroed(128);
        i <- @i + 1
    };
    gcCollectMajor()
}

def testStackCellOut(): Int32 = {
    let oi = cell 0;
    let oi32 = cell 0i32;
    let of = cell 0.0;
    let of32 = cell 0.0f32;
    let oc = cell 'A';
    cOutScalars(oi, oi32, of, of32, oc);
    if (@oi != 9001234567) panic("bad Int out");
    if (@oi32 != -42i32) panic("bad Int32 out");
    if (@of != 3.25) panic("bad Float out");
    if (@of32 != 1.5f32) panic("bad Float32 out");
    if (@oc != 'Z') panic("bad Char out");
    @oi32
}

def testStackOptPtrAndStructs(): Void = {
    let op: Cell (Option Ptr) = cell None;
    cOutOptPtr(op, 0i32);
    match @op {
        Some(p) -> if (cReadPtrI32(p) != 12345i32) panic("bad sentinel"),
        None -> panic("expected Some(ptr)"),
    };
    cOutOptPtr(op, 1i32);
    match @op {
        None -> (),
        Some(_) -> panic("expected None"),
    };
    let tp = cell TestPair { a: 0i32, b: 0.0 };
    cOutPair(tp, 77i32, 2.5);
    let tv = @tp;
    if (tv.a != 77i32 || tv.b != 2.5) panic("bad TestPair out");
    let outer = cell TestOuter { p: TestPair { a: 0i32, b: 0.0 }, q: None };
    cOutOuter(outer, 99i32, 4.75, 0i32);
    let ov = @outer;
    if (ov.p.a != 99i32 || ov.p.b != 4.75) panic("bad TestOuter.p out");
    match ov.q {
        Some(p) -> if (cReadPtrI32(p) != 12345i32) panic("bad TestOuter.q sentinel"),
        None -> panic("expected Some(TestOuter.q)"),
    }
}

def testLoopAndOrder(): Void = {
    let acc = cell 0i32;
    let i = cell 0;
    while (@i < 10) {
        cIncCell(acc, 3i32);
        i <- @i + 1
    };
    if (@acc != 30i32) panic("bad loop cell inc");

    let b = bytesZeroed(8);
    cFillBlocking(b, 8i32, intToChar(10));
    let oa = cell 0i32;
    let ob = cell 0i32;
    cReorderA(oa, b, 5);
    cReorderB(5, b, ob);
    if (@oa != @ob || @oa != 15i32) panic("bad order independence");

    let fp = cIncCellFnPtr();
    callIncCell(fp, acc, 12i32);
    if (@acc != 42i32) panic("bad extern ptr Cell out");

    let wrapOut = MyOut(acc);
    cIncMyOut(wrapOut, 8i32);
    if (@acc != 50i32) panic("bad transparent Cell newtype out");

    let wrapInner = cell MyInt32(20i32);
    cIncMyInt32(wrapInner, 5i32);
    match @wrapInner {
        MyInt32(v) -> if (v != 25i32) panic("bad Cell transparent inner newtype"),
    }
}

def mutateHeapCell(hc: Cell Int32): Void = {
    cIncCell(hc, 7i32)
}

def mutateHeapInline(hi: HeapInlineHolder): Void =
    match hi {
        HeapInlineHolder { hhCell: hc, hhF0: _, hhF1: _, hhF2: _, hhF3: _, hhF4: _, hhF5: _, hhF6: _, hhF7: _ } -> {
            cIncCell(hc, 23i32);
            if (@hc != 123i32) panic("bad HeapInlineHolder matched var");
            cIncCell(hc, 7i32);
            if (@hc != 130i32) panic("bad HeapInlineHolder matched var 2")
        },
    }

def testEscapingAndInlineCell(): Void = {
    // Escaped heap cell stored in MutArray (cannot be stack-promoted)
    let cArr = arrayNew(1, cell 10i32);
    let escaped = arrayGet(cArr, 0);
    mutateHeapCell(escaped);
    if (@escaped != 17i32) panic("bad escaped cell out");

    // Non-stack heap Cell path via >64B ADT stored in MutArray (tests heap Cell keep-alive pin)
    let hArr = arrayNew(1, makeHeapInline(100i32));
    let hi = arrayGet(hArr, 0);
    mutateHeapInline(hi);

    // Unboxed Holder record (still safe & stack-promoted)
    let c = cell 100i32;
    let h = Holder { hCell: c };
    cIncCell(c, 23i32);
    match h {
        Holder { hCell: hc } -> {
            if (@hc != 123i32) panic("bad ActiveInlineCell direct var");
            cIncCell(hc, 7i32);
            if (@hc != 130i32) panic("bad ActiveInlineCell matched var")
        },
    }
}

def testBytesPinAndGcStress(): Void = {
    let b1 = bytesZeroed(64);
    cFillBlocking(b1, 64i32, intToChar(11));
    let i = cell 0;
    while (@i < 64) {
        if (bytesGet(b1, @i) != ((11 + @i) & 255)) panic("bad blocking bytes fill");
        i <- @i + 1
    };

    let b2 = bytesZeroed(64);
    cFillNoAlloc(b2, 64i32, intToChar(7));
    i <- 0;
    while (@i < 64) {
        if (bytesGet(b2, @i) != ((7 + @i * 3) & 255)) panic("bad noalloc bytes fill");
        i <- @i + 1
    };

    // Transparent newtype over Bytes
    let mb = bytesZeroed(16);
    cFillMyBytes(MyBytes(mb), 16i32, intToChar(3));
    if (bytesGet(mb, 5) != 8) panic("bad MyBytes fill");

    // Re-entrant GC evacuation stress during blocking extern holding nursery Bytes
    let cb = sys.ffi.fnPtrTyped(forceMajorGcCb);
    let r = cell 0;
    while (@r < 12) {
        let bs = bytesZeroed(96);
        cBytesGcCb(bs, 96i32, cb);
        let j = cell 0;
        while (@j < 96) {
            let expected = (0xA5 ^ (@j & 255)) ^ 0x5A;
            if (bytesGet(bs, @j) != expected) panic("corrupted bytes after GC callback");
            j <- @j + 1
        };
        r <- @r + 1
    };

    // Resize Bytes between calls (must reload rawBuf, never stale pointer)
    let grow = bytesNew();
    bytesPushByte(grow, 1);
    cFillBlocking(grow, 1i32, intToChar(90));
    if (bytesGet(grow, 0) != 90) panic("bad grow fill 1");
    let k = cell 0;
    while (@k < 128) {
        bytesPushByte(grow, 0);
        k <- @k + 1
    };
    cFillBlocking(grow, 64i32, intToChar(20));
    if (bytesGet(grow, 63) != 83) panic("bad grow fill 2");

    // P1 #11 regression: re-entrant callback resizing the SAME `Bytes` mid-call MUST NOT
    // free the pre-resize `ForeignPtr` backing buffer while the C extern still reads/writes it!
    let reent = bytesZeroed(32);
    gResizeTarget <- reent;
    let resizeCb = sys.ffi.fnPtrTyped(resizeTargetCb);
    cBytesGcCb(reent, 32i32, resizeCb);
    if (bytesLen(reent) != 544) panic("bad reentrant resize length");
    if (bytesGet(reent, 0) != 0xA5 || bytesGet(reent, 31) != (0xA5 ^ 31)) panic("bad reentrant resize prefix");
    if (bytesGet(reent, 32) != 7 || bytesGet(reent, 543) != ((511 + 7) & 255)) panic("bad reentrant resize suffix");

    // Concurrent thread triggering major GCs while main runs blocking Bytes calls
    let t = spawn(() -> {
        let g = cell 0;
        while (@g < 15) {
            let _ = bytesZeroed(256);
            gcCollectMajor();
            g <- @g + 1
        };
        1
    });
    let m = cell 0;
    while (@m < 30) {
        let tmp = bytesZeroed(128);
        cBytesGcCb(tmp, 128i32, cb);
        if (bytesGet(tmp, 127) != ((0xA5 ^ 127) ^ 0x5A)) panic("corrupted bytes under concurrent GC");
        m <- @m + 1
    };
    let _ = await(t);
    ()
}

def growAndReturnLen(b: Bytes): Int32 = {
    let i = cell 0;
    while (@i < 1600) {
        bytesPushByte(b, 0);
        i <- @i + 1
    };
    intToI32(bytesLen(b))
}

def testBytesGrowArgEvalOrder(): Void = {
    // P1-3 regression: `b` starts with 32B capacity; arg 2 grows `b` to 1600B.
    // Codegen MUST load `b.raw` after arg 2 finishes evaluating.
    let b = bytesNew();
    cFillBlocking(b, growAndReturnLen(b), intToChar(7));
    if (bytesLen(b) != 1600) panic("bad grown bytes len");
    let i = cell 0;
    while (@i < 1600) {
        if (bytesGet(b, @i) != ((7 + @i) & 255)) panic("corrupted bytes after arg-eval resize");
        i <- @i + 1
    }
}

def testForeignPtrDirect(): Void = {
    let fp = foreignAlloc(16);
    cWriteForeign(fp, 777i32);
    if (cReadForeign(fp) != 777i32) panic("bad direct ForeignPtr");
    if (cReadId(FpId(fp)) != 777i32) panic("bad transparent ForeignPtr newtype");
    // P1-1 regression: direct binding to `gc_foreign_ptr_get` must NOT double-unwrap
    let raw = cFpRawNoDoubleUnwrap(fp);
    if (cReadPtrI32(raw) != 777i32) panic("bad gc_foreign_ptr_get no double-unwrap");
    sys.ffi.withForeign(fp, p -> {
        writeI32Le(p, 0, 888);
        if (cReadForeign(fp) != 888i32) panic("bad withForeign + direct ForeignPtr")
    })
}

def main(): Void = {
    let _ = testStackCellOut();
    testStackOptPtrAndStructs();
    testLoopAndOrder();
    testEscapingAndInlineCell();
    testBytesPinAndGcStress();
    testBytesGrowArgEvalOrder();
    testForeignPtrDirect();
    printLn("OK")
}
EOF

# Build with SIDRA_JOBS=1 and SIDRA_JOBS=4 and emit IR to verify invariants
SIDRA_JOBS=1 "$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -e "$TMP_DIR/pos_ffi.sdr" -o "$TMP_DIR/pos_ffi_j1.ll"
SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -e "$TMP_DIR/pos_ffi.sdr" -o "$TMP_DIR/pos_ffi_j4.ll"
CC="$CC" HOST_CC_TARGET="$HOST_CC_TARGET" TMP_DIR="$TMP_DIR" sh "$(dirname "$0")/verify_ir.sh" "$TMP_DIR/pos_ffi_j1.ll" "$TMP_DIR/pos_ffi_j4.ll"
diff -u "$TMP_DIR/pos_ffi_j1.ll" "$TMP_DIR/pos_ffi_j4.ll"
echo "PASS [jobs_1_vs_4_ir_identical]"
PASS=$((PASS + 1))

# Verify LLVM IR invariants using Python
"$PYTHON" - "$TMP_DIR/pos_ffi_j1.ll" <<'PY'
import re, sys

ir = open(sys.argv[1]).read()

def fn_body(substr):
    for m in re.finditer(r'define [^@]*@([^\s(]+)\([^)]*\)[^{]*\{(.*?)\n\}', ir, re.S):
        nm = m.group(1)
        if substr in nm and "closure" not in nm and "$cls" not in nm:
            return nm, m.group(2)
    raise AssertionError(f"function containing {substr!r} not found")

# 1. Blocking Bytes call: pure RC has zero STW blocking wrapper and pins BOTH ForeignPtr owner and rawBuf
name, body = fn_body("testBytesPinAndGcStress")
assert "gc_enter_blocking_capture" not in body and "gc_leave_blocking" not in body, f"unexpected legacy GC blocking call in {name}"
m_call = re.search(r'call void @ffi_fill_bytes_blocking\(ptr (%[^\s,]+),([^\n]+)\n(?:call void @sdr_sched_leave_blocking\([^\n]*\n)?(.*?)(?:store |call (?:fastcc )?void @|br )', body, re.S)
assert m_call, f"blocking ffi_fill_bytes_blocking pattern missing in {name}:\n{body[:1200]}"
raw_buf = m_call.group(1)
after = m_call.group(3)
pins = re.findall(r'call void asm sideeffect "", "r,~\{memory\}"\(ptr (%[^\s)]+)\)', after)
assert raw_buf in pins, f"rawBuf {raw_buf} not pinned in keepAlive asm {pins}"
assert len(pins) >= 2, f"expected both owner ForeignPtr and rawBuf pinned, got {pins}"

# 2. noalloc Bytes call: STILL emits keep-alive asm on rawBuf and owner ForeignPtr
m_na = re.search(r'call void @ffi_fill_bytes_noalloc\(ptr (%[^\s,]+),([^\n]+)\n(.*?)(?:store |call void @|br )', body, re.S)
assert m_na, "noalloc ffi_fill_bytes_noalloc missing"
na_raw = m_na.group(1)
na_after = m_na.group(3)
na_pins = re.findall(r'call void asm sideeffect "", "r,~\{memory\}"\(ptr (%[^\s)]+)\)', na_after)
assert na_raw in na_pins and len(na_pins) >= 2, f"noalloc call missing keep-alive pins for {na_raw}: {na_pins}"

# 3. Stack Cell out-params: zero heap alloc in testStackCellOut and testStackOptPtrAndStructs
for fn_sub in ("testStackCellOut", "testStackOptPtrAndStructs"):
    nm, fb = fn_body(fn_sub)
    assert "alloca " in fb, f"{nm} expected stack alloca"
    assert "gc_alloc" not in fb and "tlab_alloc" not in fb and "rc_alloc" not in fb, f"{nm} unexpectedly heap-allocated:\n{fb}"

# 4. Direct ForeignPtr unwraps via rc_foreign_ptr_get and emits keep-alive;
#    direct `rc_foreign_ptr_get` extern itself must NOT double-unwrap (P1-1).
nm_fp, fb_fp = fn_body("testForeignPtrDirect")
assert "rc_foreign_ptr_get" in fb_fp, f"{nm_fp} missing rc_foreign_ptr_get"
assert 'asm sideeffect "", "r,~{memory}"' in fb_fp, f"{nm_fp} missing ForeignPtr keep-alive"
fp_get_calls = re.findall(r'call ptr @rc_foreign_ptr_get\(ptr %[^\s)]+\)', fb_fp)
for m_dbl in re.finditer(r'(%[^\s=]+)\s*=\s*call ptr @rc_foreign_ptr_get\([^)]*\)\s*\n\s*%[^\s=]+\s*=\s*call ptr @rc_foreign_ptr_get\(ptr \1\)', fb_fp):
    raise AssertionError(f"double rc_foreign_ptr_get unwrap detected: {m_dbl.group(0)}")

# 5. Heap Cell passed to extern emits keep-alive pins
nm_hc, fb_hc = fn_body("mutateHeapCell")
hc_pins = re.findall(r'call void asm sideeffect "", "r,~\{memory\}"\(ptr (%[^\s)]+)\)', fb_hc)
assert len(hc_pins) >= 1, f"{nm_hc} expected keep-alive pin for heap cell, got {hc_pins}"

nm_in, fb_in = fn_body("mutateHeapInline")
in_pins = re.findall(r'call void asm sideeffect "", "r,~\{memory\}"\(ptr (%[^\s)]+)\)', fb_in)
assert len(in_pins) >= 1, f"{nm_in} expected keep-alive pins for heap cell, got {in_pins}"

# 6. Two-phase evaluation (P1-3): in testBytesGrowArgEvalOrder, growAndReturnLen MUST run before loading Bytes.raw
nm_gr, fb_gr = fn_body("testBytesGrowArgEvalOrder")
idx_grow = fb_gr.find("growAndReturnLen")
idx_fill = fb_gr.find("ffi_fill_bytes_blocking")
assert idx_grow != -1 and idx_fill != -1 and idx_grow < idx_fill, f"expected grow before fill in {nm_gr}"
if "extractvalue" in fb_gr[:idx_grow]:
    raise AssertionError(f"Bytes.raw extracted before growAndReturnLen finished in {nm_gr}:\n{fb_gr}")

print("PASS [ir_invariants_verified]")
PY
PASS=$((PASS + 1))

# Compile and run pos_ffi (native -O2)
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 -c "$TMP_DIR/pos_ffi.sdr" -o "$TMP_DIR/pos_ffi.o"
"$CC" -O2 "$TMP_DIR/pos_ffi.o" "$TMP_DIR/ffi_helper.o" "$ABS_RUNTIME" -pthread -o "$TMP_DIR/pos_ffi$EXE_EXT"
out="$("$TMP_DIR/pos_ffi$EXE_EXT")"
[ "$out" = "OK" ] || { echo "FAIL [pos_ffi_o2]: expected OK, got '$out'" >&2; exit 1; }
echo "PASS [pos_ffi_o2]"
PASS=$((PASS + 1))

# Also run under -O0 to check debug/unoptimized behavior
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O0 -c "$TMP_DIR/pos_ffi.sdr" -o "$TMP_DIR/pos_ffi_o0.o"
"$CC" -O0 "$TMP_DIR/pos_ffi_o0.o" "$TMP_DIR/ffi_helper.o" "$ABS_RUNTIME" -pthread -o "$TMP_DIR/pos_ffi_o0$EXE_EXT"
out0="$("$TMP_DIR/pos_ffi_o0$EXE_EXT")"
[ "$out0" = "OK" ] || { echo "FAIL [pos_ffi_o0]: expected OK, got '$out0'" >&2; exit 1; }
echo "PASS [pos_ffi_o0]"
PASS=$((PASS + 1))

# 2. Negative compile-time checks
cat > "$TMP_DIR/neg_cell_bool.sdr" <<'EOF'
extern "c_bad" def cBad(p: Cell Bool): Void
def main(): Void = ()
EOF
expect_check_err "neg_cell_bool" "$TMP_DIR/neg_cell_bool.sdr" "hint: use 'Cell Int32' or 'Cell Char'"

cat > "$TMP_DIR/neg_cell_struct_bool.sdr" <<'EOF'
extern data BadFlags { ok: Bool, code: Int32 }
extern "c_bad" def cBad(p: Cell BadFlags): Void
def main(): Void = ()
EOF
expect_check_err "neg_cell_struct_bool" "$TMP_DIR/neg_cell_struct_bool.sdr" "Cell Bool.*i1"

cat > "$TMP_DIR/neg_cell_newtype_bool.sdr" <<'EOF'
data BoolWrap(Bool)
extern "c_bad" def cBad(p: Cell BoolWrap): Void
def main(): Void = ()
EOF
expect_check_err "neg_cell_newtype_bool" "$TMP_DIR/neg_cell_newtype_bool.sdr" "Cell Bool.*i1"

cat > "$TMP_DIR/neg_cell_string.sdr" <<'EOF'
extern "c_bad" def cBad(p: Cell String): Void
def main(): Void = ()
EOF
expect_check_err "neg_cell_string" "$TMP_DIR/neg_cell_string.sdr" "Cell String.*cannot be used"

cat > "$TMP_DIR/neg_cell_opt_string.sdr" <<'EOF'
extern "c_bad" def cBad(p: Cell (Option String)): Void
def main(): Void = ()
EOF
expect_check_err "neg_cell_opt_string" "$TMP_DIR/neg_cell_opt_string.sdr" "hint: only 'Cell \(Option Ptr\)'"

cat > "$TMP_DIR/neg_cell_opt_int.sdr" <<'EOF'
extern "c_bad" def cBad(p: Cell (Option Int)): Void
def main(): Void = ()
EOF
expect_check_err "neg_cell_opt_int" "$TMP_DIR/neg_cell_opt_int.sdr" "hint: only 'Cell \(Option Ptr\)'"

cat > "$TMP_DIR/neg_cell_bytes.sdr" <<'EOF'
use std.bytes.Bytes
extern "c_bad" def cBad(p: Cell Bytes): Void
def main(): Void = ()
EOF
expect_check_err "neg_cell_bytes" "$TMP_DIR/neg_cell_bytes.sdr" "Cell.*Bytes.*cannot be used"

cat > "$TMP_DIR/neg_cell_list.sdr" <<'EOF'
extern "c_bad" def cBad(p: Cell (List Int)): Void
def main(): Void = ()
EOF
expect_check_err "neg_cell_list" "$TMP_DIR/neg_cell_list.sdr" "Cell.*List.*Int.*cannot be used"

cat > "$TMP_DIR/neg_cell_foreign_ptr.sdr" <<'EOF'
extern "c_bad" def cBad(p: Cell ForeignPtr): Void
def main(): Void = ()
EOF
expect_check_err "neg_cell_foreign_ptr" "$TMP_DIR/neg_cell_foreign_ptr.sdr" "Cell ForeignPtr.*cannot be used"

cat > "$TMP_DIR/neg_cell_nested.sdr" <<'EOF'
extern "c_bad" def cBad(p: Cell (Cell Int)): Void
def main(): Void = ()
EOF
expect_check_err "neg_cell_nested" "$TMP_DIR/neg_cell_nested.sdr" "Cell Cell.*cannot be used"

cat > "$TMP_DIR/neg_cell_poly.sdr" <<'EOF'
extern "c_bad" def cBad(p: Cell a): Void
def main(): Void = ()
EOF
expect_check_err "neg_cell_poly" "$TMP_DIR/neg_cell_poly.sdr" "polymorphic 'Cell"

cat > "$TMP_DIR/neg_ret_bytes.sdr" <<'EOF'
use std.bytes.Bytes
extern "c_bad" def cBad(): Bytes
def main(): Void = ()
EOF
expect_check_err "neg_ret_bytes" "$TMP_DIR/neg_ret_bytes.sdr" "'Bytes' cannot be used as an 'extern' return type"

cat > "$TMP_DIR/neg_ret_bytes_newtype.sdr" <<'EOF'
use std.bytes.Bytes
data MyBytes(Bytes)
extern "c_bad" def cBad(): MyBytes
def main(): Void = ()
EOF
expect_check_err "neg_ret_bytes_newtype" "$TMP_DIR/neg_ret_bytes_newtype.sdr" "'Bytes' cannot be used as an 'extern' return type"

cat > "$TMP_DIR/neg_ret_cell.sdr" <<'EOF'
extern "c_bad" def cBad(): Cell Int32
def main(): Void = ()
EOF
expect_check_err "neg_ret_cell" "$TMP_DIR/neg_ret_cell.sdr" "cannot be used as an 'extern' return type"

cat > "$TMP_DIR/neg_extern_ptr_cell_bool.sdr" <<'EOF'
extern ptr def cBad(fp: Ptr, p: Cell Bool): Void
def main(): Void = ()
EOF
expect_check_err "neg_extern_ptr_cell_bool" "$TMP_DIR/neg_extern_ptr_cell_bool.sdr" "Cell Bool.*i1"

# P1-4: Simd inside Cell (and extern data containing Simd) violates 16B/32B alignment
cat > "$TMP_DIR/neg_cell_simd_128.sdr" <<'EOF'
use std.simd.F32x4
extern "c_bad" def cBad(p: Cell F32x4): Void
def main(): Void = ()
EOF
expect_check_err "neg_cell_simd_128" "$TMP_DIR/neg_cell_simd_128.sdr" "8-byte alignment.*SIMD"

cat > "$TMP_DIR/neg_cell_simd_256.sdr" <<'EOF'
use std.simd.I64x4
extern "c_bad" def cBad(p: Cell I64x4): Void
def main(): Void = ()
EOF
expect_check_err "neg_cell_simd_256" "$TMP_DIR/neg_cell_simd_256.sdr" "8-byte alignment.*SIMD"

# P1-2: pub extern export & sys.ffi.fnPtrTyped reject Bytes, ForeignPtr, and invalid Cell payloads/returns
cat > "$TMP_DIR/neg_exp_bytes_param.sdr" <<'EOF'
use std.bytes.Bytes
pub extern "c_exp" def cExp(b: Bytes): Void = ()
def main(): Void = ()
EOF
expect_check_err "neg_exp_bytes_param" "$TMP_DIR/neg_exp_bytes_param.sdr" "'Bytes' cannot be used as a parameter"

cat > "$TMP_DIR/neg_exp_bytes_ret.sdr" <<'EOF'
use std.bytes.{Bytes, bytesNew}
pub extern "c_exp" def cExp(): Bytes = bytesNew()
def main(): Void = ()
EOF
expect_check_err "neg_exp_bytes_ret" "$TMP_DIR/neg_exp_bytes_ret.sdr" "'Bytes' cannot be used as a return type"

cat > "$TMP_DIR/neg_exp_fp_param.sdr" <<'EOF'
pub extern "c_exp" def cExp(p: ForeignPtr): Void = ()
def main(): Void = ()
EOF
expect_check_err "neg_exp_fp_param" "$TMP_DIR/neg_exp_fp_param.sdr" "'ForeignPtr' cannot be used as a parameter"

cat > "$TMP_DIR/neg_exp_fp_ret.sdr" <<'EOF'
use sys.ffi.foreignAlloc
pub extern "c_exp" def cExp(): ForeignPtr = foreignAlloc(8)
def main(): Void = ()
EOF
expect_check_err "neg_exp_fp_ret" "$TMP_DIR/neg_exp_fp_ret.sdr" "'ForeignPtr' cannot be used as a return type"

cat > "$TMP_DIR/neg_exp_cell_bool.sdr" <<'EOF'
pub extern "c_exp" def cExp(c: Cell Bool): Void = ()
def main(): Void = ()
EOF
expect_check_err "neg_exp_cell_bool" "$TMP_DIR/neg_exp_cell_bool.sdr" "Cell Bool.*i1"

cat > "$TMP_DIR/neg_exp_cell_ret.sdr" <<'EOF'
pub extern "c_exp" def cExp(): Cell Int32 = cell 0i32
def main(): Void = ()
EOF
expect_check_err "neg_exp_cell_ret" "$TMP_DIR/neg_exp_cell_ret.sdr" "cannot be used as a return type"

cat > "$TMP_DIR/neg_cb_bytes.sdr" <<'EOF'
use std.bytes.Bytes
use sys.ffi.fnPtrTyped
def cb(b: Bytes): Void = ()
def main(): Void = { let _ = fnPtrTyped(cb); () }
EOF
expect_check_err "neg_cb_bytes" "$TMP_DIR/neg_cb_bytes.sdr" "'Bytes' cannot be used as a parameter"

cat > "$TMP_DIR/neg_cb_fp.sdr" <<'EOF'
use sys.ffi.fnPtrTyped
def cb(p: ForeignPtr): Void = ()
def main(): Void = { let _ = fnPtrTyped(cb); () }
EOF
expect_check_err "neg_cb_fp" "$TMP_DIR/neg_cb_fp.sdr" "'ForeignPtr' cannot be used as a parameter"

cat > "$TMP_DIR/neg_cb_cell_bool.sdr" <<'EOF'
use sys.ffi.fnPtrTyped
def cb(c: Cell Bool): Void = ()
def main(): Void = { let _ = fnPtrTyped(cb); () }
EOF
expect_check_err "neg_cb_cell_bool" "$TMP_DIR/neg_cb_cell_bool.sdr" "Cell Bool.*i1"

# 3. Multi-target rejections: JS & WasmGC
cat > "$TMP_DIR/target_bytes.sdr" <<'EOF'
use std.bytes.{Bytes, bytesZeroed}
extern "c_fill" def cFill(b: Bytes): Void
def main(): Void = {
    let b = bytesZeroed(8);
    cFill(b)
}
EOF
expect_target_err "js_reject_bytes" "js" "$TMP_DIR/target_bytes.sdr" "JS target does not support C FFI 'Bytes'"
expect_target_err "wgc_reject_bytes" "wasm-gc" "$TMP_DIR/target_bytes.sdr" "unsupported parameter type in WasmGC host extern"

cat > "$TMP_DIR/target_cell.sdr" <<'EOF'
extern "c_out" def cOut(p: Cell Int32): Void
def main(): Void = {
    let c = cell 0i32;
    cOut(c)
}
EOF
expect_target_err "js_reject_cell" "js" "$TMP_DIR/target_cell.sdr" "JS target does not support C FFI 'Cell'"
expect_target_err "wgc_reject_cell" "wasm-gc" "$TMP_DIR/target_cell.sdr" "unsupported parameter type in WasmGC host extern"

cat > "$TMP_DIR/target_fp.sdr" <<'EOF'
use sys.ffi.foreignAlloc
extern "c_fp" def cFp(p: ForeignPtr): Void
def main(): Void = {
    let fp = foreignAlloc(8);
    cFp(fp)
}
EOF
expect_target_err "js_reject_foreign_ptr" "js" "$TMP_DIR/target_fp.sdr" "JS target does not support C FFI 'ForeignPtr'"
expect_target_err "wgc_reject_foreign_ptr" "wasm-gc" "$TMP_DIR/target_fp.sdr" "unsupported parameter type in WasmGC host extern"

# 4. Parallel-inference (`listLen(allDefs) >= 64`) frozenCtx parity: SIDRA_JOBS=1 vs SIDRA_JOBS=4
#    Covers `ctxUnwrapTransparentNewtype` (`MyBytes` export rejection), `ctxIsExtern`
#    (`fnPtrTyped(cFillBlocking)` allowed), and `ctxGetAdt` (`Cell TestPair` callback allowed).
"$PYTHON" - "$TMP_DIR/par_pos_ffi.sdr" "$TMP_DIR/par_neg_mybytes_exp.sdr" <<'PY'
import sys

pad = "\n".join(f"def padFn{i}(x: Int): Int = x + {i}" for i in range(72))

pos = f"""use std.bytes.Bytes
use sys.ffi.fnPtrTyped

extern "ffi_fill_bytes_blocking" def cFillBlocking(b: Bytes, len: Int32, seed: Char): Void
extern data TestPair {{ a: Int32, b: Float }}

def cbPair(p: Cell TestPair): Void = ()

{pad}

def main(): Void = {{
    let _ = fnPtrTyped(cFillBlocking);
    let _ = fnPtrTyped(cbPair);
    ()
}}
"""

neg = f"""use std.bytes.Bytes

data MyBytes(Bytes)

{pad}

pub extern "c_exp_mybytes" def expMyBytes(b: MyBytes): Void = ()

def main(): Void = ()
"""

open(sys.argv[1], "w").write(pos)
open(sys.argv[2], "w").write(neg)
PY

for j in 1 4; do
    SIDRA_JOBS="$j" "$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/par_pos_ffi.sdr" > "$TMP_DIR/par_pos_j${j}.out" 2>&1
    echo "PASS [par_pos_ffi_jobs_${j}]"
    PASS=$((PASS + 1))

    set +e
    out="$(SIDRA_JOBS="$j" "$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/par_neg_mybytes_exp.sdr" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -Eq "'Bytes' cannot be used as a parameter"; then
        echo "FAIL [par_neg_mybytes_exp_jobs_${j}]: expected MyBytes export rejection (rc=$rc): $out" >&2
        exit 1
    fi
    echo "PASS [par_neg_mybytes_exp_jobs_${j}]"
    PASS=$((PASS + 1))
done

echo "PASS: all $PASS FFI auto-pin / out-param tests succeeded!"

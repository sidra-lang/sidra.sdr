#!/bin/sh
# Targeted end-to-end regression suite for:
# 1. std.simd & sys.fs.Mmap/ImmBytes/Bytes/String 64B bitmask, nibble-LUT, findNthByte, scanNewlinesUtf16
#    (byte-for-byte equivalence against scalar reference across 0..4097B + 16321B, plus high-byte 0x80/0x8F/0xF0/0xFF)
# 2. owns_main = true + boot_symbol + sdr_set_args -> sys.env.args() (multi-CGU, single-CGU, & zero-arg compat)
# 3. Cold Z3 verification + negative mutants for all new std.simd verified kernels
# 4. Portable 3-backend (Native / JS / WasmGC) parity for 16B direct, 64B cross-segment, bit 63, 0x80, SimdByteSet, 16321B

set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
CC="${CC:-clang}"
PYTHON="${PYTHON:-python3}"

case "$(uname -s)" in
    MINGW*|MSYS*|CYGWIN*|Windows_NT) EXE_EXT=".exe"; IS_WIN=1 ;;
    *) EXE_EXT=""; IS_WIN=0 ;;
esac

ROOT_DIR="$(pwd)"
case "$SIDRA_BIN" in
    /*) ABS_SIDRA="$SIDRA_BIN" ;;
    *) ABS_SIDRA="$ROOT_DIR/$SIDRA_BIN" ;;
esac
case "$SIDRA_RUNTIME" in
    /*) ABS_RT="$SIDRA_RUNTIME" ;;
    *) ABS_RT="$ROOT_DIR/$SIDRA_RUNTIME" ;;
esac

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_simd_mmap_owns_main.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

assert_eq() {
    name="$1"
    expected="$2"
    actual="$3"
    if [ "$expected" != "$actual" ]; then
        echo "FAIL [$name]: expected '$expected', got '$actual'" >&2
        exit 1
    fi
}

# ---------------------------------------------------------------------------
# 1. Mmap + ImmBytes + Bytes + String 64B SIMD scalar-equivalence & boundary suite
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/test_simd_mmap.sdr" << 'EOF'
use sys.fs.{
    writeFileBytes, removeFile, withMmap, mmapBytes,
    mmapCountByteRange, mmapFindNthByte,
    mmapScanNewlinesUtf16, mmapScanNewlinesUtf16Range,
    mmapEqMask64, mmapLut16Classify64
}
use sys.env.getEnv
use std.bytes.{
    Bytes, ImmBytes, bytesZeroed, bytesLen, bytesGet, bytesSet,
    bytesToString, bytesToImm,
    immBytesSlice, immBytesSliceToBytes, immBytesToString
}
use std.simd.{
    U8x16, u8x16FromBytes, byteSetEmpty, byteSetAdd, byteSetFromStr,
    simdLoadBytes4x16, simdByteSetMask64,
    bytesEqMask64, immBytesEqMask64, strEqMask64,
    bytesLut16Classify64, immBytesLut16Classify64, strLut16Classify64,
    bytesCountByte, bytesCountByteRange, immBytesCountByteRange, strCountByte, strCountByteRange,
    bytesFindNthByte, bytesFindNthByteRange, immBytesFindNthByte, immBytesFindNthByteRange,
    strFindNthByte, strFindNthByteRange,
    bytesScanNewlinesUtf16, bytesScanNewlinesUtf16Range,
    immBytesScanNewlinesUtf16, immBytesScanNewlinesUtf16Range,
    strScanNewlinesUtf16, strScanNewlinesUtf16Range
}

// Pure scalar reference oracle for 64-byte equality bitmask
def scalarEqMask64(b: Bytes, off: Int, target: Int): Int = {
    let n = bytesLen(b);
    if (target < 0 || target > 255 || off >= n) 0
    else {
        let rem = n - off;
        let lim = if (rem < 64) rem else 64;
        for (k = 0, mask = 0) {
            if (k < lim) {
                let nextMask = if (bytesGet(b, off + k) == target) mask | (1 << k) else mask;
                continue(k + 1, nextMask)
            } else mask
        }
    }
}

// Pure scalar reference oracle for 16-byte nibble-LUT classification
def scalarLutClassify64(
    b: Bytes, off: Int,
    loLut: U8x16, hiLut: U8x16, classMask: Int
): Int = {
    let n = bytesLen(b);
    let cm = classMask & 255;
    if (cm == 0 || off >= n) 0
    else {
        let rem = n - off;
        let lim = if (rem < 64) rem else 64;
        for (k = 0, mask = 0) {
            if (k < lim) {
                let v = bytesGet(b, off + k);
                let lo = v & 15;
                let hi = v >>> 4;
                let cls = std.simd.extract(loLut, lo) & std.simd.extract(hiLut, hi);
                let nextMask = if ((cls & cm) != 0) mask | (1 << k) else mask;
                continue(k + 1, nextMask)
            } else mask
        }
    }
}

// Pure scalar reference oracle for findNthByte in [off, off + count)
def scalarFindNth(b: Bytes, off: Int, count: Int, target: Int, nth: Int): Int =
    if (target < 0 || target > 255 || nth < 0) -1
    else {
        let found = cell (-1);
        let seen = cell 0;
        for (k = 0) {
            if (@found < 0 && k < count) {
                if (bytesGet(b, off + k) == target) {
                    if (@seen == nth) found <- k else seen <- @seen + 1
                } else ();
                continue(k + 1)
            }
        };
        @found
    }

// Pure scalar reference oracle for (newlineCount, utf16Units) in [off, off + count)
def scalarScanNlUtf16(b: Bytes, off: Int, count: Int): (Int, Int) = {
    let nl = cell 0;
    let cont = cell 0;
    let lead4 = cell 0;
    for (k = 0) {
        if (k < count) {
            let v = bytesGet(b, off + k);
            if (v == 10) nl <- @nl + 1 else ();
            if ((v & 0xC0) == 0x80) cont <- @cont + 1
            else if ((v & 0xF0) == 0xF0) lead4 <- @lead4 + 1
            else ();
            continue(k + 1)
        }
    };
    (@nl, count - @cont + @lead4)
}

def makePatternBytes(n: Int, includeUtf8: Bool): Bytes = {
    let b = bytesZeroed(n);
    if (!includeUtf8) {
        // Pure ASCII with newlines, structural delimiters, and embedded NULs
        for (i = 0) {
            if (i < n) {
                let v =
                    if (i % 29 == 0) 10
                    else if (i % 37 == 0) 0
                    else if (i % 19 == 0) 123 // '{'
                    else if (i % 23 == 0) 58  // ':'
                    else if (i % 11 == 0) 32  // ' '
                    else 97 + (i % 26);
                bytesSet(b, i, v);
                continue(i + 1)
            }
        };
        b
    } else {
        // Mix ASCII, 2-byte UTF-8 (0xC3 0xA9), 3-byte (0xE4 0xB8 0xAD), 4-byte (0xF0 0x9F 0x9A 0x80), '\n'
        let pos = cell 0;
        let step = cell 0;
        for () {
            if (@pos < n) {
                let rem = n - @pos;
                let s = @step % 6;
                if (s == 0 && rem >= 4) {
                    bytesSet(b, @pos, 0xF0);
                    bytesSet(b, @pos + 1, 0x9F);
                    bytesSet(b, @pos + 2, 0x9A);
                    bytesSet(b, @pos + 3, 0x80);
                    pos <- @pos + 4
                } else if (s == 1 && rem >= 3) {
                    bytesSet(b, @pos, 0xE4);
                    bytesSet(b, @pos + 1, 0xB8);
                    bytesSet(b, @pos + 2, 0xAD);
                    pos <- @pos + 3
                } else if (s == 2 && rem >= 2) {
                    bytesSet(b, @pos, 0xC3);
                    bytesSet(b, @pos + 1, 0xA9);
                    pos <- @pos + 2
                } else if (s == 3) {
                    bytesSet(b, @pos, 10);
                    pos <- @pos + 1
                } else {
                    bytesSet(b, @pos, 65 + (@pos % 26));
                    pos <- @pos + 1
                };
                step <- @step + 1;
                continue()
            }
        };
        b
    }
}

def testSimdEquivalence(tmpDir: String): Bool = {
    // 2-table nibble LUT:
    //   class 0x01: whitespace ('\t'=0x09, '\n'=0x0A, '\r'=0x0D, ' '=0x20)
    //   class 0x02: structural ('{'=0x7B, '}'=0x7D, '['=0x5B, ']'=0x5D, ':'=0x3A, ','=0x2C)
    //   class 0x04: NUL byte (0x00) — verifies tail-zero masking when byte 0 matches
    let loLut = u8x16FromBytes(
        0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x01, 0x03, 0x02, 0x02, 0x03, 0x00, 0x00
    );
    let hiLut = u8x16FromBytes(
        0x05, 0x00, 0x03, 0x02, 0x00, 0x02, 0x00, 0x02,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
    );

    let lengths: List Int = [0, 1, 2, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 4031, 4032, 4033, 4097];
    let ok = cell true;
    let mmPath = tmpDir + "/simd_prop.bin";

    for n in lengths {
        for mode in [0, 1] {
            let b = makePatternBytes(n, mode == 1);
            let imm = bytesToImm(b);
            let s = bytesToString(b);
            let wrOk = match writeFileBytes(mmPath, b) { Ok(()) -> true, Err(_) -> false };
            if (!wrOk) ok <- false else ();

            // Verify zero-copy mmapBytes matches file content and SIMD results
            let mmImmOk = match mmapBytes(mmPath) {
                Err(_) -> false,
                Ok(mImm) -> {
                    let (mNl, mU16) = immBytesScanNewlinesUtf16(mImm);
                    let (eNl, eU16) = scalarScanNlUtf16(b, 0, n);
                    mNl == eNl && mU16 == eU16
                },
            };
            if (!mmImmOk) ok <- false else ();

            // 1. scanNewlinesUtf16 equivalence across Bytes / ImmBytes / String / Mmap
            let (expNl, expU16) = scalarScanNlUtf16(b, 0, n);
            let (bNl, bU16) = bytesScanNewlinesUtf16(b);
            let (iNl, iU16) = immBytesScanNewlinesUtf16(imm);
            let (sNl, sU16) = strScanNewlinesUtf16(s);
            let (mNl, mU16) = match withMmap(mmPath, m -> mmapScanNewlinesUtf16(m)) {
                Ok(p) -> p,
                Err(_) -> (-1, -1),
            };
            if (bNl != expNl || bU16 != expU16 || iNl != expNl || iU16 != expU16
                || sNl != expNl || sU16 != expU16 || mNl != expNl || mU16 != expU16) {
                ok <- false
            } else ();

            // 2. countByte + findNthByte (every edge nth: -1, 0, mid, last, last+1)
            let cntB = bytesCountByte(b, 10);
            let cntS = strCountByte(s, 10);
            if (cntB != expNl || cntS != expNl) ok <- false else ();

            let probeNths: List Int = [-1, 0, 1, expNl / 2, if (expNl > 0) expNl - 1 else 0, expNl, expNl + 1];
            for nth in probeNths {
                let expPos = scalarFindNth(b, 0, n, 10, nth);
                let pB = bytesFindNthByte(b, 10, nth);
                let pI = immBytesFindNthByte(imm, 10, nth);
                let pS = strFindNthByte(s, 10, nth);
                let pM = match withMmap(mmPath, m -> mmapFindNthByte(m, 0, n, 10, nth)) {
                    Ok(v) -> v,
                    Err(_) -> -99,
                };
                if (pB != expPos || pI != expPos || pS != expPos || pM != expPos) {
                    ok <- false
                } else ()
            };

            // 3. eqMask64 & lut16Classify64 at offset 0, middle, near-end tail (<64B), and off == n
            let probeOffs: List Int =
                if (n == 0) [0]
                else if (n <= 64) [0, n / 2, n - 1, n]
                else [0, 1, 17, n - 64, n - 33, n - 1, n];
            for off in probeOffs {
                for targetByte in [10, 0, 123, -1, 256] {
                    let expM = scalarEqMask64(b, off, targetByte);
                    let mB = bytesEqMask64(b, off, targetByte);
                    let mI = immBytesEqMask64(imm, off, targetByte);
                    let mS = strEqMask64(s, off, targetByte);
                    let mM = match withMmap(mmPath, m -> mmapEqMask64(m, off, targetByte)) {
                        Ok(v) -> v,
                        Err(_) -> -99,
                    };
                    if (mB != expM || mI != expM || mS != expM || mM != expM) ok <- false else ()
                };
                for cls in [0x01, 0x02, 0x04, 0x07, 0x00] {
                    let expL = scalarLutClassify64(b, off, loLut, hiLut, cls);
                    let lB = bytesLut16Classify64(b, off, loLut, hiLut, cls);
                    let lI = immBytesLut16Classify64(imm, off, loLut, hiLut, cls);
                    let lS = strLut16Classify64(s, off, loLut, hiLut, cls);
                    let lM = match withMmap(mmPath, m -> mmapLut16Classify64(m, off, loLut, hiLut, cls)) {
                        Ok(v) -> v,
                        Err(_) -> -99,
                    };
                    if (lB != expL || lI != expL || lS != expL || lM != expL) ok <- false else ()
                }
            };

            // 4. Range + nested non-zero sub-sliced ImmBytes + zero-length copy equivalence
            if (n >= 10) {
                let rOff = 3;
                let rCnt = n - 7;
                let (expRNl, expRU16) = scalarScanNlUtf16(b, rOff, rCnt);
                let sub = immBytesSlice(imm, rOff, rOff + rCnt);
                let subCopy = immBytesSliceToBytes(imm, rOff, rCnt);
                let nestedSub = immBytesSlice(sub, 1, rCnt);
                let nestedCopy = immBytesSliceToBytes(nestedSub, 1, rCnt - 2);
                let zeroCopy = immBytesSliceToBytes(sub, rCnt, 0);
                let expectedNested = immBytesSlice(imm, rOff + 2, rOff + rCnt);
                let (rbNl, rbU16) = bytesScanNewlinesUtf16Range(b, rOff, rCnt);
                let (riNl, riU16) = immBytesScanNewlinesUtf16Range(imm, rOff, rCnt);
                let (rsNl, rsU16) = strScanNewlinesUtf16Range(s, rOff, rCnt);
                let (rmNl, rmU16) = match withMmap(mmPath, m -> mmapScanNewlinesUtf16Range(m, rOff, rCnt)) {
                    Ok(p) -> p,
                    Err(_) -> (-1, -1),
                };
                let (subNl, subU16) = immBytesScanNewlinesUtf16(sub);
                let rcB = bytesCountByteRange(b, rOff, rCnt, 10);
                let rcI = immBytesCountByteRange(imm, rOff, rCnt, 10);
                let rcS = strCountByteRange(s, rOff, rCnt, 10);
                let rcM = match withMmap(mmPath, m -> mmapCountByteRange(m, rOff, rCnt, 10)) {
                    Ok(v) -> v,
                    Err(_) -> -1,
                };
                let expR0 = scalarFindNth(b, rOff, rCnt, 10, 0);
                let rfB = bytesFindNthByteRange(b, rOff, rCnt, 10, 0);
                let rfI = immBytesFindNthByteRange(imm, rOff, rCnt, 10, 0);
                let rfS = strFindNthByteRange(s, rOff, rCnt, 10, 0);
                let rfSub = immBytesFindNthByte(sub, 10, 0);
                if (rbNl != expRNl || rbU16 != expRU16 || riNl != expRNl || riU16 != expRU16
                    || rsNl != expRNl || rsU16 != expRU16 || rmNl != expRNl || rmU16 != expRU16
                    || subNl != expRNl || subU16 != expRU16
                    || rcB != expRNl || rcI != expRNl || rcS != expRNl || rcM != expRNl
                    || rfB != expR0 || rfI != expR0 || rfS != expR0 || rfSub != expR0
                    || bytesLen(subCopy) != rCnt || bytesToString(subCopy) != immBytesToString(sub)
                    || bytesLen(nestedCopy) != rCnt - 2 || bytesToString(nestedCopy) != immBytesToString(expectedNested)
                    || bytesLen(zeroCopy) != 0) {
                    ok <- false
                } else ()
            } else ()
        }
    };

    // 5. Explicit 64-byte segment-isolation check (segments 0..3, bit 63, classMask 0x80, high bytes, simdByteSetMask64)
    let segBuf = bytesZeroed(64);
    bytesSet(segBuf, 0, 0x80);
    bytesSet(segBuf, 15, 0x8F);
    bytesSet(segBuf, 16, 0xF0);
    bytesSet(segBuf, 32, 0xFF);
    bytesSet(segBuf, 48, 88);   // 'X'
    bytesSet(segBuf, 63, 88);   // bit 63 (sign bit)
    let segBsSet = byteSetAdd(byteSetAdd(byteSetAdd(byteSetAdd(byteSetAdd(byteSetEmpty(), 0x80), 0x8F), 0xF0), 0xFF), 88);
    let segExp = 1 | (1 << 15) | (1 << 16) | (1 << 32) | (1 << 48) | (1 << 63);
    let (sv0, sv1, sv2, sv3) = simdLoadBytes4x16(segBuf, 0);
    let segBs = simdByteSetMask64(segBsSet, sv0, sv1, sv2, sv3);
    let segEqX = bytesEqMask64(segBuf, 0, 88);
    let segEqFF = bytesEqMask64(segBuf, 0, 0xFF);
    let hiBitLo = u8x16FromBytes(0,0,0,0,0,0,0,0,0x80,0,0,0,0,0,0,0); // lo nibble 8 ('X'=0x58)
    let hiBitHi = u8x16FromBytes(0,0,0,0,0,0x80,0,0,0,0,0,0,0,0,0,0); // hi nibble 5 ('X'=0x58)
    let segHiCls = bytesLut16Classify64(segBuf, 0, hiBitLo, hiBitHi, 0x80);
    if (segBs != segExp || segEqX != ((1 << 48) | (1 << 63)) || segEqFF != (1 << 32) || segHiCls != ((1 << 48) | (1 << 63))) {
        ok <- false
    } else ();

    // 6. Sparse 64B 3rd hit (offsets 48/53/63 -> segMask 0x8021, nth=2 -> 63),
    //    16B all-matches (16th hit -> 15), and non-zero subrange findNth across Bytes/ImmBytes/String/Mmap
    let sp64 = bytesZeroed(64);
    bytesSet(sp64, 48, 88);
    bytesSet(sp64, 53, 88);
    bytesSet(sp64, 63, 88);
    let sp64Imm = bytesToImm(sp64);
    let sp64Str = bytesToString(sp64);
    let _ = writeFileBytes(mmPath, sp64);
    let sp64Mm2 = match withMmap(mmPath, m -> mmapFindNthByte(m, 0, 64, 88, 2)) { Ok(v) -> v, Err(_) -> -99 };
    let sp64Mm3 = match withMmap(mmPath, m -> mmapFindNthByte(m, 0, 64, 88, 3)) { Ok(v) -> v, Err(_) -> -99 };
    let all16 = bytesZeroed(16);
    for (k = 0) { if (k < 16) { bytesSet(all16, k, 90); continue(k + 1) } };
    let all16Imm = bytesToImm(all16);
    let all16Str = bytesToString(all16);
    let _ = writeFileBytes(mmPath, all16);
    let all16Mm15 = match withMmap(mmPath, m -> mmapFindNthByte(m, 0, 16, 90, 15)) { Ok(v) -> v, Err(_) -> -99 };
    let all16Mm16 = match withMmap(mmPath, m -> mmapFindNthByte(m, 0, 16, 90, 16)) { Ok(v) -> v, Err(_) -> -99 };
    let sub75 = bytesZeroed(75);
    bytesSet(sub75, 5 + 48, 88);
    bytesSet(sub75, 5 + 53, 88);
    bytesSet(sub75, 5 + 63, 88);
    let sub75Imm = bytesToImm(sub75);
    let sub75Str = bytesToString(sub75);
    let _ = writeFileBytes(mmPath, sub75);
    let sub75Mm2 = match withMmap(mmPath, m -> mmapFindNthByte(m, 5, 64, 88, 2)) { Ok(v) -> v, Err(_) -> -99 };
    if (bytesFindNthByte(sp64, 88, 0) != 48 || bytesFindNthByte(sp64, 88, 1) != 53
        || bytesFindNthByte(sp64, 88, 2) != 63 || bytesFindNthByte(sp64, 88, 3) != -1
        || immBytesFindNthByte(sp64Imm, 88, 2) != 63 || strFindNthByte(sp64Str, 88, 2) != 63
        || sp64Mm2 != 63 || sp64Mm3 != -1
        || bytesFindNthByte(all16, 90, 15) != 15 || bytesFindNthByte(all16, 90, 16) != -1
        || immBytesFindNthByte(all16Imm, 90, 15) != 15 || strFindNthByte(all16Str, 90, 15) != 15
        || all16Mm15 != 15 || all16Mm16 != -1
        || bytesFindNthByteRange(sub75, 5, 64, 88, 2) != 63
        || immBytesFindNthByteRange(sub75Imm, 5, 64, 88, 2) != 63
        || strFindNthByteRange(sub75Str, 5, 64, 88, 2) != 63
        || sub75Mm2 != 63) {
        ok <- false
    } else ();

    // 6b. Cross-block empty-middle-64B (129B hits at 0, 128 -> nth=1 == 128) & 64/16/1 boundary transition
    let gap129 = bytesZeroed(129);
    bytesSet(gap129, 0, 88);
    bytesSet(gap129, 128, 88);
    let gap129Imm = bytesToImm(gap129);
    let gap129Str = bytesToString(gap129);
    let _ = writeFileBytes(mmPath, gap129);
    let gap129Mm1 = match withMmap(mmPath, m -> mmapFindNthByte(m, 0, 129, 88, 1)) { Ok(v) -> v, Err(_) -> -99 };
    let gap129Mm2 = match withMmap(mmPath, m -> mmapFindNthByte(m, 0, 129, 88, 2)) { Ok(v) -> v, Err(_) -> -99 };
    let mix147 = bytesZeroed(147); // 2x64B + 1x16B + 3x1B: hits at 0 (64B #0), empty 64B #1, 130 (16B), 145 (1B)
    bytesSet(mix147, 0, 89);
    bytesSet(mix147, 130, 89);
    bytesSet(mix147, 145, 89);
    let mix147Imm = bytesToImm(mix147);
    let mix147Str = bytesToString(mix147);
    let _ = writeFileBytes(mmPath, mix147);
    let mix147Mm1 = match withMmap(mmPath, m -> mmapFindNthByte(m, 0, 147, 89, 1)) { Ok(v) -> v, Err(_) -> -99 };
    let mix147Mm2 = match withMmap(mmPath, m -> mmapFindNthByte(m, 0, 147, 89, 2)) { Ok(v) -> v, Err(_) -> -99 };
    if (bytesFindNthByte(gap129, 88, 0) != 0 || bytesFindNthByte(gap129, 88, 1) != 128
        || bytesFindNthByte(gap129, 88, 2) != -1 || bytesFindNthByte(gap129, 88, 9223372036854775807) != -1
        || immBytesFindNthByte(gap129Imm, 88, 1) != 128 || strFindNthByte(gap129Str, 88, 1) != 128
        || strFindNthByte(gap129Str, 88, 9223372036854775807) != -1
        || gap129Mm1 != 128 || gap129Mm2 != -1
        || bytesFindNthByte(mix147, 89, 0) != 0 || bytesFindNthByte(mix147, 89, 1) != 130
        || bytesFindNthByte(mix147, 89, 2) != 145 || bytesFindNthByte(mix147, 89, 3) != -1
        || immBytesFindNthByte(mix147Imm, 89, 2) != 145 || strFindNthByte(mix147Str, 89, 2) != 145
        || mix147Mm1 != 130 || mix147Mm2 != 145) {
        ok <- false
    } else ();

    let _ = removeFile(mmPath);
    @ok
}

def main(): Void = {
    let tmpDir = match getEnv("SIDRA_TEST_TMP") {
        Some(d) -> d,
        None -> "/tmp",
    };
    if (testSimdEquivalence(tmpDir)) {
        printLn("SIMD_MMAP_OK")
    } else {
        printLn("SIMD_MMAP_FAIL")
    }
}
EOF

"$ABS_SIDRA" --contracts=check --runtime "$ABS_RT" -O2 -o "$TMP_DIR/test_simd_mmap$EXE_EXT" "$TMP_DIR/test_simd_mmap.sdr"
assert_eq "simd_mmap_native" "SIMD_MMAP_OK" "$(SIDRA_TEST_TMP="$TMP_DIR" "$TMP_DIR/test_simd_mmap$EXE_EXT")"

# Out-of-bounds panic checks (must exit non-zero cleanly)
cat > "$TMP_DIR/oob_eqmask.sdr" << 'EOF'
use std.bytes.bytesFromString
use std.simd.bytesEqMask64
def main(): Void = {
    let _ = bytesEqMask64(bytesFromString("abc"), 4, 97);
    ()
}
EOF
"$ABS_SIDRA" --runtime "$ABS_RT" -o "$TMP_DIR/oob_eqmask$EXE_EXT" "$TMP_DIR/oob_eqmask.sdr"
if "$TMP_DIR/oob_eqmask$EXE_EXT" >/dev/null 2>&1; then
    echo "FAIL [oob_eqmask]: expected non-zero trap on OOB block offset" >&2
    exit 1
fi

cat > "$TMP_DIR/oob_imm_slice.sdr" << 'EOF'
use std.bytes.{immBytesFromString, immBytesSliceToBytes}
def main(): Void = {
    let _ = immBytesSliceToBytes(immBytesFromString("abc"), 2, 2);
    ()
}
EOF
"$ABS_SIDRA" --runtime "$ABS_RT" -o "$TMP_DIR/oob_imm_slice$EXE_EXT" "$TMP_DIR/oob_imm_slice.sdr"
if "$TMP_DIR/oob_imm_slice$EXE_EXT" >/dev/null 2>&1; then
    echo "FAIL [oob_imm_slice]: expected non-zero trap on OOB ImmBytes slice" >&2
    exit 1
fi

# ---------------------------------------------------------------------------
# 2. owns_main = true + boot_symbol + sdr_set_args -> sys.env.args()
#    Uses a separate `reader` module so default `--release` actually emits multiple CGUs (`cgu_total > 1`)
#    and `--single-cgu` emits `cgu_total == 1`.
# ---------------------------------------------------------------------------
OWN_PROJ="$TMP_DIR/owns_main_args_proj"
mkdir -p "$OWN_PROJ/src"
cat > "$OWN_PROJ/sidra.toml" << 'EOF'
name = "owns_main_args_proj"
version = "0.1.0"

[target.native]
owns_main = true
boot_symbol = "__sidra_custom_host_boot"
c_sources = ["host.c"]
EOF
cat > "$OWN_PROJ/src/reader.sdr" << 'EOF'
use sys.env.{argCount, argAt, args}
use std.str.strJoin

pub def formatArgsSummary(): String = {
    let n = argCount();
    let tail = match args() {
        Nil -> "",
        Cons(_, rest) -> strJoin(rest, "|"),
    };
    let a1 = if (n > 1) argAt(1) else "<none>";
    f"ARGC={n};A1={a1};TAIL={tail}"
}
EOF
cat > "$OWN_PROJ/src/main.sdr" << 'EOF'
use reader.formatArgsSummary

def main(): Void = printLn(formatArgsSummary())
EOF
cat > "$OWN_PROJ/host.c" << 'EOF'
#include <stdint.h>
#include <stddef.h>
extern void sdr_set_args(int32_t argc, char **argv);
extern void __sidra_custom_host_boot(void);

int main(int argc, char **argv) {
    sdr_set_args(argc, argv);
    __sidra_custom_host_boot();
    return 0;
}
EOF

MCGU_LOG="$(cd "$OWN_PROJ" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA" build --release --no-cache --runtime "$ABS_RT" -o "$TMP_DIR/owns_args_mcgu$EXE_EXT" 2>&1)"
SCGU_LOG="$(cd "$OWN_PROJ" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA" build --release --single-cgu --no-cache --runtime "$ABS_RT" -o "$TMP_DIR/owns_args_scgu$EXE_EXT" 2>&1)"
"$PYTHON" - "$MCGU_LOG" "$SCGU_LOG" << 'PY'
import re, sys
mcgu_log, scgu_log = sys.argv[1], sys.argv[2]
m_mcgu = re.search(r"cgu_total=(\d+)", mcgu_log)
m_scgu = re.search(r"cgu_total=(\d+)", scgu_log)
assert m_mcgu, f"missing cgu_total in multi-CGU build output:\n{mcgu_log}"
assert m_scgu, f"missing cgu_total in single-CGU build output:\n{scgu_log}"
mcgu_n, scgu_n = int(m_mcgu.group(1)), int(m_scgu.group(1))
assert mcgu_n > 1, f"expected multi-CGU build to emit > 1 CGU, got cgu_total={mcgu_n}:\n{mcgu_log}"
assert scgu_n == 1, f"expected --single-cgu build to emit 1 CGU, got cgu_total={scgu_n}:\n{scgu_log}"
print(f"PASS [owns_main_cgu_count]: multi_cgu={mcgu_n} single_cgu={scgu_n}")
PY
assert_eq "owns_main_args_mcgu" "ARGC=5;A1=alpha;TAIL=alpha|beta gamma||42" "$("$TMP_DIR/owns_args_mcgu$EXE_EXT" alpha "beta gamma" "" 42)"
assert_eq "owns_main_args_scgu" "ARGC=5;A1=alpha;TAIL=alpha|beta gamma||42" "$("$TMP_DIR/owns_args_scgu$EXE_EXT" alpha "beta gamma" "" 42)"

# Backward compatibility: owns_main host calling zero-arg boot_symbol WITHOUT sdr_set_args
OWN_COMPAT="$TMP_DIR/owns_main_compat_proj"
mkdir -p "$OWN_COMPAT/src"
cat > "$OWN_COMPAT/sidra.toml" << 'EOF'
name = "owns_main_compat_proj"
version = "0.1.0"

[target.native]
owns_main = true
boot_symbol = "__sidra_compat_boot"
c_sources = ["host.c"]
EOF
cat > "$OWN_COMPAT/src/main.sdr" << 'EOF'
use sys.env.{argCount, args}
def main(): Void = {
    let empty = match args() { Nil -> true, _ -> false };
    printLn(f"COMPAT_ARGC={argCount()};EMPTY={empty}")
}
EOF
cat > "$OWN_COMPAT/host.c" << 'EOF'
extern void __sidra_compat_boot(void);
int main(void) {
    __sidra_compat_boot();
    return 0;
}
EOF
(cd "$OWN_COMPAT" && "$ABS_SIDRA" build --release --no-cache --runtime "$ABS_RT" -o "$TMP_DIR/owns_compat$EXE_EXT")
assert_eq "owns_main_zero_arg_compat" "COMPAT_ARGC=0;EMPTY=true" "$("$TMP_DIR/owns_compat$EXE_EXT" ignored_arg)"

# ---------------------------------------------------------------------------
# 3. Cold Z3 verification + negative mutants for all newly added std.simd kernels
# ---------------------------------------------------------------------------
VERIFY_STATUS="SKIP"
if [ "${SIDRA_SKIP_VERIFY:-0}" != "1" ]; then
    "$ABS_SIDRA" verify --no-cache --timeout 15000 --json std.simd >/dev/null

    "$PYTHON" - "$ABS_SIDRA" "$TMP_DIR" "$ROOT_DIR" << 'PY'
import json, pathlib, subprocess, sys

sidra_bin, tmp_dir, root_dir = sys.argv[1], pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3])
simd_src = (root_dir / "stdlib" / "std" / "simd.sdr").read_text(encoding="utf-8")

def extract_prod_fn(src_text: str, fn_name: str) -> str:
    marker = f"pub verified def {fn_name}("
    start = src_text.index(marker)
    lines = src_text[start:].splitlines()
    out = []
    for idx, line in enumerate(lines):
        if idx > 0 and line == "":
            break
        out.append(line)
    return "\n".join(out)

def make_mutant(prod_src: str, fn_name: str, old_body: str, new_body: str, prefix: str = "") -> str:
    import re
    block = extract_prod_fn(prod_src, fn_name)
    m_eq = re.search(r"\n[ \t]*= ", block)
    assert m_eq is not None, f"body separator not found in {fn_name}: {block}"
    eq_idx = m_eq.start()
    hdr = block[:eq_idx]
    body = block[eq_idx:]
    assert old_body in body, f"old body not found in {fn_name}: {body}"
    mut_body = body.replace(old_body, new_body, 1)
    assert mut_body != body
    src = (prefix + "\n" + hdr + mut_body) if prefix else (hdr + mut_body)
    return src.strip() + "\n"

mutants = [
    ("mut_pack4u16", "simdPack4U16ToI64", "ensures", "", make_mutant(simd_src, "simdPack4U16ToI64", "<< 48", "<< 47")),
    ("mut_tailmask64", "simdTailMask64", "ensures", "", make_mutant(simd_src, "simdTailMask64", "(1 << rem) - 1", "(1 << (rem - 1)) - 1", "use std.bits.popCount")),
    ("mut_batch63", "simdScanBatchEnd63", "ensures", "", make_mutant(simd_src, "simdScanBatchEnd63", "if (groups > 63) 63", "if (groups > 64) 64")),
    ("mut_utf8u16", "simdUtf8ToUtf16Units", "ensures", "", make_mutant(simd_src, "simdUtf8ToUtf16Units", "+ lead4Count", "- lead4Count")),
    ("mut_blkoff", "simdBlockOffsetValid", "ensures", "", make_mutant(simd_src, "simdBlockOffsetValid", "bytesRangeValid(len, off, 0)", "bytesRangeValid(len, off, 1)", "use std.bytes.bytesRangeValid")),
    ("mut_clear_mask", "simdClearLowestBit16", "ensures", "", make_mutant(simd_src, "simdClearLowestBit16", "mask16 & (mask16 - 1)", "mask16 & (mask16 - 2)")),
    ("mut_clear_bit1_order", "simdClearLowestBit16", "ensures", "", make_mutant(simd_src, "simdClearLowestBit16", "= mask16 & (mask16 - 1)", "= if ((mask16 & 2) != 0) mask16 ^ 2 else mask16 & (mask16 - 1)")),
    ("mut_select_nth_plus1", "simdSelectNthBit16", "ensures", "", make_mutant(simd_src, "simdSelectNthBit16", "trailingZeros(cur)", "trailingZeros(cur) + 1", "use std.bits.{popCount, trailingZeros}\nuse std.simd.simdClearLowestBit16")),
    ("mut_select_nth_rem2", "simdSelectNthBit16", "invariant_preserve", "popCount(m ^ cur) + rem == target", make_mutant(simd_src, "simdSelectNthBit16", "rem - 1", "rem - 2", "use std.bits.{popCount, trailingZeros}\nuse std.simd.simdClearLowestBit16")),
    ("mut_select4x16_off", "simdSelectBlock4x16", "ensures", "", make_mutant(simd_src, "simdSelectBlock4x16", "(2, 32, r2)", "(2, 16, r2)")),
    ("mut_select4x16_rank", "simdSelectBlock4x16", "ensures", "", make_mutant(simd_src, "simdSelectBlock4x16", "(3, 48, r2 - c2)", "(3, 48, r2)")),
    ("mut_nth_step_drop_seen", "simdFindNthStep", "ensures", "", make_mutant(simd_src, "simdFindNthStep", "seen + blockCount", "blockCount")),
    ("mut_nth_step_bad_rank", "simdFindNthStep", "ensures", "", make_mutant(simd_src, "simdFindNthStep", "(true, rem, relOff, seen)", "(true, nth, relOff, seen)")),
    ("mut_nth_step_bad_adv", "simdFindNthStep", "ensures", "", make_mutant(simd_src, "simdFindNthStep", "relOff + width", "relOff + 1")),
]

for mname, fn_name, exp_kind, exp_substr, src in mutants:
    p = tmp_dir / f"{mname}.sdr"
    p.write_text(src, encoding="utf-8")
    res = subprocess.run([sidra_bin, "verify", "--no-project", "--no-cache", "--timeout", "15000", "--json", str(p)], capture_output=True, text=True)
    if res.returncode == 0:
        raise SystemExit(f"FAIL [mutant:{mname}]: unexpectedly verified:\n{res.stdout}")
    data = json.loads(res.stdout)
    refuted = [
        o for o in data.get("obligations", [])
        if o.get("fn") == fn_name
        and o.get("kind") == exp_kind
        and o.get("verdict") == "refuted"
        and (not exp_substr or exp_substr in o.get("source_line", ""))
    ]
    if not refuted or data.get("unknown", 0) != 0:
        raise SystemExit(f"FAIL [mutant:{mname}]: expected {exp_kind}/refuted with 0 unknown, got:\n{res.stdout}")

print(f"PASS [verify_mutants]: {len(mutants)} negative mutants refuted by Z3")
PY
    VERIFY_STATUS="PASS"
else
    echo "SKIP [verify_mutants]: SIDRA_SKIP_VERIFY=1"
fi

# ---------------------------------------------------------------------------
# 4. Portable 3-backend (Native / JS / WasmGC) parity for 16B direct, 64B cross-segment,
#    sparse 3rd hit (48/53/63), 16B full-match (nth=15), non-zero subrange, bit 63,
#    high-byte UTF-16 byte-class classification, split UTF-8, nested/zero-len ImmBytes copy,
#    high-classMask, SimdByteSet, and 16,321 consecutive newlines
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/portable_simd_parity.sdr" << 'EOF'
use std.bytes.{bytesZeroed, bytesSet, bytesLen, bytesFromString, bytesToImm, immBytesSlice, immBytesSliceToBytes, bytesToString}
use std.simd.{
    U8x16, u8x16FromBytes, byteSetEmpty, byteSetAdd, byteSetFromStr, extract,
    simdLoadBytes, simdLoadBytes4x16, simdEqMask16, simdLut16Classify16, simdLut16Mask16, simdByteSetMask64,
    bytesEqMask64, immBytesEqMask64, strEqMask64,
    bytesLut16Classify64, immBytesLut16Classify64, strLut16Classify64,
    bytesCountByte, strCountByte,
    bytesFindNthByte, bytesFindNthByteRange, immBytesFindNthByte, immBytesFindNthByteRange,
    strFindNthByte, strFindNthByteRange,
    bytesScanNewlinesUtf16, bytesScanNewlinesUtf16Range,
    immBytesScanNewlinesUtf16, immBytesScanNewlinesUtf16Range,
    strScanNewlinesUtf16, strScanNewlinesUtf16Range
}
def main(): Void = {
    // 1. UTF-8 multi-byte + 16B direct + tail masking + nested non-zero & zero-length ImmBytes copy
    let s = "hello\n世界\n🚀!\n";
    let b = bytesFromString(s);
    let imm = bytesToImm(b);
    let (nl1, u161) = bytesScanNewlinesUtf16(b);
    let (nl2, u162) = immBytesScanNewlinesUtf16(imm);
    let (nl3, u163) = strScanNewlinesUtf16(s);
    let lo = u8x16FromBytes(0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0);
    let hi = u8x16FromBytes(1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0);
    let m1 = bytesEqMask64(b, 0, 10);
    let m2 = immBytesEqMask64(imm, 0, 10);
    let m3 = strEqMask64(s, 0, 10);
    let l1 = bytesLut16Classify64(b, 0, lo, hi, 1);
    let l2 = immBytesLut16Classify64(imm, 0, lo, hi, 1);
    let l3 = strLut16Classify64(s, 0, lo, hi, 1);
    let f1 = bytesFindNthByte(b, 10, 1);
    let f2 = immBytesFindNthByte(imm, 10, 1);
    let f3 = strFindNthByte(s, 10, 1);
    let sl = bytesToString(immBytesSliceToBytes(imm, 0, 5));
    let sub1 = immBytesSlice(imm, 1, 6); // "ello\n"
    let sub2 = immBytesSlice(sub1, 1, 4); // "llo"
    let slNested = bytesToString(immBytesSliceToBytes(sub2, 1, 2)); // "lo"
    let slZero = immBytesSliceToBytes(sub2, 2, 0);
    let okSmall = nl1 == 3 && u161 == 13 && nl2 == 3 && u162 == 13 && nl3 == 3 && u163 == 13
        && strCountByte(s, 10) == 3 && m1 == m2 && m1 == m3 && m1 == l1 && l1 == l2 && l1 == l3
        && f1 == f2 && f1 == f3 && f1 == 12 && sl == "hello"
        && slNested == "lo" && bytesLen(slZero) == 0;

    // 2. 64-byte cross-segment (0..15, 16..31, 32..47, 48..63), bit 63, classMask=0x80, 16B direct, SimdByteSet
    let seg = bytesZeroed(64);
    bytesSet(seg, 0, 88);   // 'X' = 0x58
    bytesSet(seg, 15, 88);
    bytesSet(seg, 16, 88);
    bytesSet(seg, 32, 88);
    bytesSet(seg, 48, 88);
    bytesSet(seg, 63, 88);
    let segImm = bytesToImm(seg);
    let segStr = bytesToString(seg);
    let segExp = 1 | (1 << 15) | (1 << 16) | (1 << 32) | (1 << 48) | (1 << 63);
    let hiBitLo = u8x16FromBytes(0,0,0,0,0,0,0,0,0x80,0,0,0,0,0,0,0);
    let hiBitHi = u8x16FromBytes(0,0,0,0,0,0x80,0,0,0,0,0,0,0,0,0,0);
    let v0Direct: U8x16 = simdLoadBytes(seg, 0);
    let eq16 = simdEqMask16(v0Direct, 88);
    let cls16 = simdLut16Classify16(hiBitLo, hiBitHi, v0Direct);
    let lm16 = simdLut16Mask16(hiBitLo, hiBitHi, v0Direct, 0x80);
    let (sv0, sv1, sv2, sv3) = simdLoadBytes4x16(seg, 0);
    let bs64 = simdByteSetMask64(byteSetFromStr("X"), sv0, sv1, sv2, sv3);
    let okSeg = eq16 == (1 | (1 << 15))
        && extract(cls16, 0) == 0x80 && extract(cls16, 1) == 0 && extract(cls16, 15) == 0x80
        && lm16 == (1 | (1 << 15))
        && bs64 == segExp
        && bytesEqMask64(seg, 0, 88) == segExp
        && immBytesEqMask64(segImm, 0, 88) == segExp
        && strEqMask64(segStr, 0, 88) == segExp
        && bytesLut16Classify64(seg, 0, hiBitLo, hiBitHi, 0x80) == segExp
        && strLut16Classify64(segStr, 0, hiBitLo, hiBitHi, 0x80) == segExp
        && bytesFindNthByte(seg, 88, 0) == 0
        && bytesFindNthByte(seg, 88, 2) == 16
        && bytesFindNthByte(seg, 88, 3) == 32
        && bytesFindNthByte(seg, 88, 4) == 48
        && bytesFindNthByte(seg, 88, 5) == 63
        && strFindNthByte(segStr, 88, 5) == 63
        && bytesFindNthByte(seg, 88, 6) == -1;

    // 2a. Sparse 64B 3rd hit (48/53/63 -> segMask 0x8021, nth=2 -> 63),
    //     16B all-matches (16th hit -> 15), and non-zero subrange FindNthByteRange
    let sp64 = bytesZeroed(64);
    bytesSet(sp64, 48, 88);
    bytesSet(sp64, 53, 88);
    bytesSet(sp64, 63, 88);
    let sp64Imm = bytesToImm(sp64);
    let sp64Str = bytesToString(sp64);
    let all16 = bytesZeroed(16);
    for (k = 0) { if (k < 16) { bytesSet(all16, k, 90); continue(k + 1) } };
    let all16Imm = bytesToImm(all16);
    let all16Str = bytesToString(all16);
    let sub75 = bytesZeroed(75);
    bytesSet(sub75, 5 + 48, 88);
    bytesSet(sub75, 5 + 53, 88);
    bytesSet(sub75, 5 + 63, 88);
    let sub75Imm = bytesToImm(sub75);
    let sub75Str = bytesToString(sub75);
    let gap129 = bytesZeroed(129);
    bytesSet(gap129, 0, 88);
    bytesSet(gap129, 128, 88);
    let gap129Imm = bytesToImm(gap129);
    let gap129Str = bytesToString(gap129);
    let mix147 = bytesZeroed(147);
    bytesSet(mix147, 0, 89);
    bytesSet(mix147, 130, 89);
    bytesSet(mix147, 145, 89);
    let mix147Imm = bytesToImm(mix147);
    let mix147Str = bytesToString(mix147);
    let okNthEdge = bytesFindNthByte(sp64, 88, 0) == 48
        && bytesFindNthByte(sp64, 88, 1) == 53
        && bytesFindNthByte(sp64, 88, 2) == 63
        && bytesFindNthByte(sp64, 88, 3) == -1
        && immBytesFindNthByte(sp64Imm, 88, 2) == 63
        && strFindNthByte(sp64Str, 88, 2) == 63
        && bytesFindNthByte(all16, 90, 15) == 15
        && bytesFindNthByte(all16, 90, 16) == -1
        && immBytesFindNthByte(all16Imm, 90, 15) == 15
        && strFindNthByte(all16Str, 90, 15) == 15
        && bytesFindNthByteRange(sub75, 5, 64, 88, 2) == 63
        && immBytesFindNthByteRange(sub75Imm, 5, 64, 88, 2) == 63
        && strFindNthByteRange(sub75Str, 5, 64, 88, 2) == 63
        && bytesFindNthByteRange(sub75, 5, 64, 88, 3) == -1
        && bytesFindNthByte(gap129, 88, 1) == 128
        && immBytesFindNthByte(gap129Imm, 88, 1) == 128
        && strFindNthByte(gap129Str, 88, 1) == 128
        && bytesFindNthByte(gap129, 88, 9223372036854775807) == -1
        && bytesFindNthByte(mix147, 89, 1) == 130
        && bytesFindNthByte(mix147, 89, 2) == 145
        && immBytesFindNthByte(mix147Imm, 89, 2) == 145
        && strFindNthByte(mix147Str, 89, 2) == 145
        && bytesFindNthByte(mix147, 89, 3) == -1;

    // 2b. High-byte values (0x80/0xBF continuations, 0xF0/0xFF 4-byte leads, split UTF-8 subranges)
    let hiBuf = bytesZeroed(64);
    bytesSet(hiBuf, 0, 0x80);
    bytesSet(hiBuf, 15, 0x8F);
    bytesSet(hiBuf, 16, 0xF0);
    bytesSet(hiBuf, 63, 0xFF);
    let hiSet = byteSetAdd(byteSetAdd(byteSetAdd(byteSetAdd(byteSetEmpty(), 0x80), 0x8F), 0xF0), 0xFF);
    let (hv0, hv1, hv2, hv3) = simdLoadBytes4x16(hiBuf, 0);
    let hiBs = simdByteSetMask64(hiSet, hv0, hv1, hv2, hv3);
    let hiExp = 1 | (1 << 15) | (1 << 16) | (1 << 63);
    // 64B all-continuation (0x80/0xBF alternating -> 0 UTF-16 units) & 64B all-lead4 (0xF0/0xFF -> 128 UTF-16 units)
    let cont64 = bytesZeroed(64);
    let lead64 = bytesZeroed(64);
    for (k = 0) {
        if (k < 64) {
            bytesSet(cont64, k, if ((k & 1) == 0) 0x80 else 0xBF);
            bytesSet(lead64, k, if ((k & 1) == 0) 0xF0 else 0xFF);
            continue(k + 1)
        }
    };
    let (cNlB, cU16B) = bytesScanNewlinesUtf16(cont64);
    let (cNlI, cU16I) = immBytesScanNewlinesUtf16(bytesToImm(cont64));
    let (lNlB, lU16B) = bytesScanNewlinesUtf16(lead64);
    let (lNlI, lU16I) = immBytesScanNewlinesUtf16(bytesToImm(lead64));
    // Split UTF-8 subranges inside "hello\n世界\n🚀!\n" (bytes: 6..12="世界", 13..17="🚀"=[0xF0,0x9F,0x9A,0x80])
    // Range [13, 2) = [0xF0, 0x9F] -> 1 lead4 (+2), 1 cont (+0) -> 2 UTF-16 units
    // Range [14, 3) = [0x9F, 0x9A, 0x80] -> 3 cont -> 0 UTF-16 units
    let (spNlB1, spU16B1) = bytesScanNewlinesUtf16Range(b, 13, 2);
    let (spNlI1, spU16I1) = immBytesScanNewlinesUtf16Range(imm, 13, 2);
    let (spNlS1, spU16S1) = strScanNewlinesUtf16Range(s, 13, 2);
    let (spNlB2, spU16B2) = bytesScanNewlinesUtf16Range(b, 14, 3);
    let (spNlI2, spU16I2) = immBytesScanNewlinesUtf16Range(imm, 14, 3);
    let (spNlS2, spU16S2) = strScanNewlinesUtf16Range(s, 14, 3);
    let okHi = hiBs == hiExp
        && bytesEqMask64(hiBuf, 0, 0x80) == 1
        && bytesEqMask64(hiBuf, 0, 0xFF) == (1 << 63)
        && bytesCountByte(hiBuf, 0xF0) == 1
        && bytesFindNthByte(hiBuf, 0xFF, 0) == 63
        && cNlB == 0 && cU16B == 0 && cNlI == 0 && cU16I == 0
        && lNlB == 0 && lU16B == 128 && lNlI == 0 && lU16I == 128
        && spNlB1 == 0 && spU16B1 == 2 && spNlI1 == 0 && spU16I1 == 2 && spNlS1 == 0 && spU16S1 == 2
        && spNlB2 == 0 && spU16B2 == 0 && spNlI2 == 0 && spU16I2 == 0 && spNlS2 == 0 && spU16S2 == 0;

    // 3. 16,321 consecutive '\n' bytes (exceeds both 4,032-byte and 16,320-byte vertical accumulator batches)
    let nBig = 16321;
    let bigNl = bytesZeroed(nBig);
    for (i = 0) {
        if (i < nBig) {
            bytesSet(bigNl, i, 10);
            continue(i + 1)
        }
    };
    let bigImm = bytesToImm(bigNl);
    let bigStr = bytesToString(bigNl);
    let (bnl1, bu161) = bytesScanNewlinesUtf16(bigNl);
    let (bnl2, bu162) = immBytesScanNewlinesUtf16(bigImm);
    let (bnl3, bu163) = strScanNewlinesUtf16(bigStr);
    let okBig = bytesCountByte(bigNl, 10) == nBig
        && strCountByte(bigStr, 10) == nBig
        && bnl1 == nBig && bu161 == nBig
        && bnl2 == nBig && bu162 == nBig
        && bnl3 == nBig && bu163 == nBig
        && bytesFindNthByte(bigNl, 10, 0) == 0
        && bytesFindNthByte(bigNl, 10, 4032) == 4032
        && bytesFindNthByte(bigNl, 10, 16320) == 16320
        && immBytesFindNthByte(bigImm, 10, 16320) == 16320
        && strFindNthByte(bigStr, 10, 16320) == 16320
        && bytesFindNthByte(bigNl, 10, 16321) == -1;

    if (okSmall && okSeg && okNthEdge && okHi && okBig) {
        printLn("PORTABLE_SIMD_PARITY_OK")
    } else {
        printLn(f"PORTABLE_SIMD_PARITY_FAIL small={okSmall} seg={okSeg} nth={okNthEdge} hi={okHi} big={okBig}")
    }
}
EOF
"$ABS_SIDRA" --contracts=check --runtime "$ABS_RT" -O2 -o "$TMP_DIR/portable_simd_native$EXE_EXT" "$TMP_DIR/portable_simd_parity.sdr"
assert_eq "portable_simd_native" "PORTABLE_SIMD_PARITY_OK" "$("$TMP_DIR/portable_simd_native$EXE_EXT")"
JS_WASM_STATUS="SKIP"
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA" --contracts=check --target js -o "$TMP_DIR/portable_simd_js.mjs" "$TMP_DIR/portable_simd_parity.sdr"
    assert_eq "portable_simd_js" "PORTABLE_SIMD_PARITY_OK" "$(node "$TMP_DIR/portable_simd_js.mjs")"
    "$ABS_SIDRA" --contracts=check --target wasm-gc -o "$TMP_DIR/portable_simd_gc.wasm" "$TMP_DIR/portable_simd_parity.sdr"
    assert_eq "portable_simd_wasmgc" "PORTABLE_SIMD_PARITY_OK" "$(node "$TMP_DIR/portable_simd_gc.mjs")"
    JS_WASM_STATUS="PASS"
else
    echo "SKIP [portable_simd_js_wasmgc]: node not found in PATH"
fi

echo "PASS [simd_mmap_owns_main]: native=PASS owns_main=PASS js_wasmgc=${JS_WASM_STATUS} verify=${VERIFY_STATUS}"

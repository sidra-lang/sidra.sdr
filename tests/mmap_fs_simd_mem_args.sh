#!/bin/sh
# Targeted end-to-end regression suite for:
# 1. sys.fs.FileWriter (64 KiB buffered streaming + fsync + RC Drop auto flush/close + atomic rename)
# 2. std.simd & sys.fs.Mmap/ImmBytes/Bytes/String 64B bitmask, nibble-LUT, findNthByte, scanNewlinesUtf16
#    (byte-for-byte equivalence against scalar reference across 0..8192B including 4032B batch boundary)
# 3. sys.mem process physical/resident memory & page-size probes
# 4. owns_main = true + boot_symbol + sdr_set_args -> sys.env.args() (multi-CGU, single-CGU, & zero-arg compat)
# 5. Cold Z3 verification + negative mutants for all new verified kernels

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

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_mmap_fs_simd_mem.XXXXXX")"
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
# 1. FileWriter + Mmap + SIMD + sys.mem comprehensive runtime & property suite
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/test_fs_simd_mem.sdr" << 'EOF'
use sys.fs.{
    writeFile, writeFileBytes, readFile, readFileBytes, removeFile, renameFile,
    withMmap, mmapBytes, mmapLen, mmapReadBytes, mmapCountByteRange, mmapFindNthByte,
    mmapScanNewlinesUtf16, mmapScanNewlinesUtf16Range, mmapEqMask64, mmapLut16Classify64,
    FileWriter, fileWriterOpen, fileWriterOpenMode, fileWriterOpenNew,
    fileWriterWriteBytes, fileWriterWriteSlice, fileWriterWriteImmBytes, fileWriterWriteImmSlice,
    fileWriterWriteMmap, fileWriterWriteStr, fileWriterWriteStrSlice,
    fileWriterFlush, fileWriterSync, fileWriterClose, fileWriterBuffered, fileWriterIsClosed
}
use sys.mem.{processPhysicalBytes, processResidentBytes, pageSize}
use sys.rc.{externalLiveBytes, trim}
use sys.env.{getEnv}
use std.bytes.{
    Bytes, ImmBytes, bytesNew, bytesZeroed, bytesLen, bytesGet, bytesSet,
    bytesPushByte, bytesPushStr, bytesToString, bytesFreeze, bytesToImm,
    immBytesLen, immBytesSlice, immBytesSliceToBytes, immBytesToString
}
use std.simd.{
    U8x16, u8x16FromBytes, byteSetFromStr, simdLoadBytes4x16, simdByteSetMask64,
    bytesEqMask64, immBytesEqMask64, strEqMask64,
    bytesLut16Classify64, immBytesLut16Classify64, strLut16Classify64,
    bytesCountByte, bytesCountByteRange, immBytesCountByteRange, strCountByte, strCountByteRange,
    bytesFindNthByte, bytesFindNthByteRange, immBytesFindNthByte, immBytesFindNthByteRange,
    strFindNthByte, strFindNthByteRange,
    bytesScanNewlinesUtf16, bytesScanNewlinesUtf16Range,
    immBytesScanNewlinesUtf16, immBytesScanNewlinesUtf16Range,
    strScanNewlinesUtf16, strScanNewlinesUtf16Range
}
use std.sha256.{sha256HexBytes, sha256HexImmBytes}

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
        // Mix ASCII, 2-byte UTF-8 (0xC3 0xA9 'é'), 3-byte (0xE4 0xB8 0xAD '中'), 4-byte (0xF0 0x9F 0x9A 0x80 '🚀'), '\n'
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
    // Build a simdjson-like 2-table nibble LUT:
    //   class 0x01: whitespace ('\t'=0x09, '\n'=0x0A, '\r'=0x0D, ' '=0x20)
    //   class 0x02: structural ('{'=0x7B, '}'=0x7D, '['=0x5B, ']'=0x5D, ':'=0x3A, ','=0x2C)
    //   class 0x04: NUL byte (0x00) — explicitly tests tail-zero masking when byte 0 matches!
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

            // 4. Range + sub-sliced ImmBytes equivalence
            if (n >= 10) {
                let rOff = 3;
                let rCnt = n - 7;
                let (expRNl, expRU16) = scalarScanNlUtf16(b, rOff, rCnt);
                let sub = immBytesSlice(imm, rOff, rOff + rCnt);
                let subCopy = immBytesSliceToBytes(imm, rOff, rCnt);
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
                    || bytesLen(subCopy) != rCnt || bytesToString(subCopy) != immBytesToString(sub)) {
                    ok <- false
                } else ()
            } else ()
        }
    };
    // 5. Explicit 64-byte segment-isolation check (segments 0..3, bit 63, classMask 0x80, simdByteSetMask64)
    let segBuf = bytesZeroed(64);
    bytesSet(segBuf, 0, 88);   // seg 0 bit 0
    bytesSet(segBuf, 15, 88);  // seg 0 bit 15
    bytesSet(segBuf, 16, 88);  // seg 1 bit 16
    bytesSet(segBuf, 32, 88);  // seg 2 bit 32
    bytesSet(segBuf, 48, 88);  // seg 3 bit 48
    bytesSet(segBuf, 63, 88);  // seg 3 bit 63 (sign bit)
    let segExp = 1 | (1 << 15) | (1 << 16) | (1 << 32) | (1 << 48) | (1 << 63);
    let segEq = bytesEqMask64(segBuf, 0, 88);
    let (sv0, sv1, sv2, sv3) = simdLoadBytes4x16(segBuf, 0);
    let segBs = simdByteSetMask64(byteSetFromStr("X"), sv0, sv1, sv2, sv3);
    let hiBitLo = u8x16FromBytes(0,0,0,0,0,0,0,0,0x80,0,0,0,0,0,0,0); // lo nibble 8 ('X'=0x58)
    let hiBitHi = u8x16FromBytes(0,0,0,0,0,0x80,0,0,0,0,0,0,0,0,0,0); // hi nibble 5 ('X'=0x58)
    let segHiCls = bytesLut16Classify64(segBuf, 0, hiBitLo, hiBitHi, 0x80);
    let segNth0 = bytesFindNthByte(segBuf, 88, 0);
    let segNth2 = bytesFindNthByte(segBuf, 88, 2);
    let segNth3 = bytesFindNthByte(segBuf, 88, 3);
    let segNth4 = bytesFindNthByte(segBuf, 88, 4);
    let segNth5 = bytesFindNthByte(segBuf, 88, 5);
    let segNth6 = bytesFindNthByte(segBuf, 88, 6);
    if (segEq != segExp || segBs != segExp || segHiCls != segExp
        || segNth0 != 0 || segNth2 != 16 || segNth3 != 32 || segNth4 != 48 || segNth5 != 63 || segNth6 != -1) {
        ok <- false
    } else ();

    let _ = removeFile(mmPath);
    @ok
}

def dropAutoFlushPass(path: String, payload: String): Bool =
    match fileWriterOpen(path) {
        Err(_) -> false,
        Ok(w) -> match fileWriterWriteStr(w, payload) {
            Err(_) -> false,
            Ok(()) -> fileWriterBuffered(w) == strLen(payload) && !fileWriterIsClosed(w),
        },
    }

def testFileWriterDropReclaim(path: String): Bool = {
    let okDrop = cell true;
    for (round = 0) {
        if (round < 32) {
            let payload = "rc-drop-flush-round";
            if (!dropAutoFlushPass(path, payload)) okDrop <- false else ();
            trim();
            match readFile(path) {
                Ok(s) -> if (s != payload) okDrop <- false else (),
                Err(_) -> okDrop <- false,
            };
            continue(round + 1)
        }
    };
    let _ = removeFile(path);
    trim();
    @okDrop && externalLiveBytes() == 0
}

def testFileWriter(tmpDir: String): Bool = {
    let p1 = tmpDir + "/fw_basic.bin";
    let p2 = tmpDir + "/fw_drop.bin";
    let p3 = tmpDir + "/fw_excl.bin";
    let pSrc = tmpDir + "/fw_src.bin";
    let pTmp = tmpDir + "/fw_atomic.tmp";
    let pDst = tmpDir + "/fw_atomic.bin";

    // 0. Perceus RC Drop auto flush+close across 32 rounds with zero externalLiveBytes leak
    //    (run before allocating sibling `Bytes` buffers so live count must return to exact 0)
    let okDropZeroLeak = testFileWriterDropReclaim(p2);

    // 1. Buffering, exact 64KiB boundaries, large direct-write, flush, sync, idempotent close, write-after-close rejection
    let big = makePatternBytes(200000, false);
    let exact64k = makePatternBytes(65536, false);
    let small = bytesNew();
    bytesPushStr(small, "hdr:");
    bytesPushByte(small, 0);
    bytesPushStr(small, ":end");

    let ok1 = match fileWriterOpen(p1) {
        Err(_) -> false,
        Ok(w) -> {
            let r1 = fileWriterWriteBytes(w, small);
            let b1 = fileWriterBuffered(w);
            // Invalid slice bounds rejected cleanly
            let bad1 = match fileWriterWriteSlice(w, small, -1, 1) { Err(_) -> true, Ok(()) -> false };
            let bad2 = match fileWriterWriteSlice(w, small, 5, 10) { Err(_) -> true, Ok(()) -> false };
            let bad3 = match fileWriterWriteStrSlice(w, "abc", 2, 2) { Err(_) -> true, Ok(()) -> false };
            // Flush drains staging buffer
            let rf = fileWriterFlush(w);
            let b2 = fileWriterBuffered(w);
            // Write exact 64KiB + 1 byte + 200KiB large direct write + string slice with NUL
            let r2 = fileWriterWriteBytes(w, exact64k);
            let r3 = fileWriterWriteStrSlice(w, "X_mid_Y", 2, 3);
            let b3 = fileWriterBuffered(w);
            let r4 = fileWriterWriteSlice(w, big, 1000, 150000);
            let b4 = fileWriterBuffered(w);
            let rs = fileWriterSync(w);
            let rc1 = fileWriterClose(w);
            let rc2 = fileWriterClose(w); // idempotent close
            let closedFlag = fileWriterIsClosed(w);
            // Write (including 0-byte), flush, sync after close must fail
            let postW0 = match fileWriterWriteStr(w, "") { Err(_) -> true, Ok(()) -> false };
            let postW1 = match fileWriterWriteStr(w, "z") { Err(_) -> true, Ok(()) -> false };
            let postF = match fileWriterFlush(w) { Err(_) -> true, Ok(()) -> false };
            let postS = match fileWriterSync(w) { Err(_) -> true, Ok(()) -> false };
            match (r1, rf, r2, r3, r4, rs, rc1, rc2) {
                (Ok(()), Ok(()), Ok(()), Ok(()), Ok(()), Ok(()), Ok(()), Ok(())) ->
                    b1 == bytesLen(small) && b2 == 0 && b3 == 3 && b4 == 0
                    && bad1 && bad2 && bad3 && closedFlag && postW0 && postW1 && postF && postS,
                _ -> false,
            }
        },
    };
    let ok1Content = match readFileBytes(p1) {
        Err(_) -> false,
        Ok(got) -> {
            let exp = bytesNew();
            std.bytes.bytesPushBytes(exp, small);
            std.bytes.bytesPushBytes(exp, exact64k);
            bytesPushStr(exp, "mid");
            std.bytes.bytesPushSlice(exp, big, 1000, 150000);
            bytesLen(got) == bytesLen(exp) && sha256HexBytes(got) == sha256HexBytes(exp)
        },
    };

    // 3. fileWriterOpenNew exclusive creation & mode validation
    let _ = removeFile(p3);
    let okExcl = match fileWriterOpenNew(p3, 0o644) {
        Err(_) -> false,
        Ok(w) -> {
            let dupFails = match fileWriterOpenNew(p3, -1) { Err(_) -> true, Ok(_) -> false };
            let badMode1 = match fileWriterOpenNew(p3 + ".x", -2) { Err(_) -> true, Ok(_) -> false };
            let badMode2 = match fileWriterOpenNew(p3 + ".x", 0o10000) { Err(_) -> true, Ok(_) -> false };
            let badMode3 = match fileWriterOpenMode(p3 + ".x", -1) { Err(_) -> true, Ok(_) -> false };
            let _ = fileWriterWriteStr(w, "excl");
            let _ = fileWriterClose(w);
            dupFails && badMode1 && badMode2 && badMode3
        },
    };

    // 4. Zero-bloat streaming atomic save: mmapBytes + local Mmap -> FileWriter -> sync -> close -> renameFile
    let okWriteSrc = match writeFileBytes(pSrc, big) { Ok(()) -> true, Err(_) -> false };
    let okAtomic = match mmapBytes(pSrc) {
        Err(_) -> false,
        Ok(mm) -> {
            let sub = immBytesSlice(mm, 100, 120100); // 120 KiB sub-slice (off > 0)
            let _ = removeFile(pTmp);
            let res = match fileWriterOpenNew(pTmp, 0o644) {
                Err(_) -> false,
                Ok(w) -> {
                    let a = fileWriterWriteImmSlice(w, sub, 0, 50000);
                    let b = fileWriterWriteStr(w, "\n--PATCH--\n");
                    let c = fileWriterWriteImmSlice(w, sub, 50000, 70000);
                    let d = match withMmap(pSrc, m -> fileWriterWriteMmap(w, m, 0, 256)) {
                        Ok(Ok(())) -> Ok(()),
                        _ -> Err("mmap write failed"),
                    };
                    let e = fileWriterSync(w);
                    let f = fileWriterClose(w);
                    match (a, b, c, d, e, f) {
                        (Ok(()), Ok(()), Ok(()), Ok(()), Ok(()), Ok(())) ->
                            match renameFile(pTmp, pDst) { Ok(()) -> true, Err(_) -> false },
                        _ -> false,
                    }
                },
            };
            if (!res) false
            else match mmapBytes(pDst) {
                Err(_) -> false,
                Ok(dstMm) -> {
                    let exp = bytesNew();
                    std.bytes.bytesPushSlice(exp, big, 100, 50000);
                    bytesPushStr(exp, "\n--PATCH--\n");
                    std.bytes.bytesPushSlice(exp, big, 50100, 70000);
                    std.bytes.bytesPushSlice(exp, big, 0, 256);
                    immBytesLen(dstMm) == bytesLen(exp) && sha256HexImmBytes(dstMm) == sha256HexBytes(exp)
                },
            }
        },
    };

    // 4b. Two consecutive small writes filling exact 64 KiB (65535 + 1), crossing by 1 byte (65535 + 2),
    //     and mid-buffer crossing (40000 + 30000 == 70000) with exact buffered counts & SHA-256 verification.
    let pCross1 = tmpDir + "/fw_cross_exact.bin";
    let pCross2 = tmpDir + "/fw_cross_plus1.bin";
    let pCross3 = tmpDir + "/fw_cross_mid.bin";
    let buf65535 = makePatternBytes(65535, false);
    let okCrossExact = match fileWriterOpen(pCross1) {
        Err(_) -> false,
        Ok(w) -> {
            let r1 = fileWriterWriteBytes(w, buf65535);
            let b1 = fileWriterBuffered(w);
            let r2 = fileWriterWriteStr(w, "Z");
            let b2 = fileWriterBuffered(w);
            let rc = fileWriterClose(w);
            match (r1, r2, rc) {
                (Ok(()), Ok(()), Ok(())) -> b1 == 65535 && b2 == 0,
                _ -> false,
            }
        },
    };
    let okCrossExactContent = match readFileBytes(pCross1) {
        Err(_) -> false,
        Ok(got) -> {
            let exp = bytesNew();
            std.bytes.bytesPushBytes(exp, buf65535);
            bytesPushStr(exp, "Z");
            bytesLen(got) == 65536 && sha256HexBytes(got) == sha256HexBytes(exp)
        },
    };
    let okCrossPlus1 = match fileWriterOpen(pCross2) {
        Err(_) -> false,
        Ok(w) -> {
            let r1 = fileWriterWriteBytes(w, buf65535);
            let b1 = fileWriterBuffered(w);
            let r2 = fileWriterWriteStr(w, "ab");
            let b2 = fileWriterBuffered(w);
            let rc = fileWriterClose(w);
            match (r1, r2, rc) {
                (Ok(()), Ok(()), Ok(())) -> b1 == 65535 && b2 == 1,
                _ -> false,
            }
        },
    };
    let okCrossPlus1Content = match readFileBytes(pCross2) {
        Err(_) -> false,
        Ok(got) -> {
            let exp = bytesNew();
            std.bytes.bytesPushBytes(exp, buf65535);
            bytesPushStr(exp, "ab");
            bytesLen(got) == 65537 && bytesGet(got, 65535) == 97 && bytesGet(got, 65536) == 98
                && sha256HexBytes(got) == sha256HexBytes(exp)
        },
    };
    let buf40k = makePatternBytes(40000, false);
    let buf30k = makePatternBytes(30000, true);
    let okCrossMid = match fileWriterOpen(pCross3) {
        Err(_) -> false,
        Ok(w) -> {
            let r1 = fileWriterWriteBytes(w, buf40k);
            let b1 = fileWriterBuffered(w);
            let r2 = fileWriterWriteBytes(w, buf30k);
            let b2 = fileWriterBuffered(w);
            let rc = fileWriterClose(w);
            match (r1, r2, rc) {
                (Ok(()), Ok(()), Ok(())) -> b1 == 40000 && b2 == 4464,
                _ -> false,
            }
        },
    };
    let okCrossMidContent = match readFileBytes(pCross3) {
        Err(_) -> false,
        Ok(got) -> {
            let exp = bytesNew();
            std.bytes.bytesPushBytes(exp, buf40k);
            std.bytes.bytesPushBytes(exp, buf30k);
            bytesLen(got) == 70000 && sha256HexBytes(got) == sha256HexBytes(exp)
        },
    };

    trim();
    let _ = removeFile(p1);
    let _ = removeFile(p3);
    let _ = removeFile(pSrc);
    let _ = removeFile(pTmp);
    let _ = removeFile(pDst);
    let _ = removeFile(pCross1);
    let _ = removeFile(pCross2);
    let _ = removeFile(pCross3);
    okDropZeroLeak && ok1 && ok1Content && okExcl && okWriteSrc && okAtomic
        && okCrossExact && okCrossExactContent && okCrossPlus1 && okCrossPlus1Content
        && okCrossMid && okCrossMidContent
}

def testSysMem(): Bool = {
    let ps = pageSize();
    let okPs = ps >= 4096 && ((ps & (ps - 1)) == 0);
    let p0 = processPhysicalBytes();
    let r0 = processResidentBytes();
    // Touch 4 MiB of pages to ensure probe stays valid and positive
    let blob = bytesZeroed(4194304);
    for (i = 0) {
        if (i < 4194304) {
            bytesSet(blob, i, (i >>> 12) & 255);
            continue(i + 4096)
        }
    };
    let p1 = processPhysicalBytes();
    let r1 = processResidentBytes();
    let keep = bytesGet(blob, 0) + bytesGet(blob, 4194303);
    let okProbes = match (p0, r0, p1, r1) {
        (Some(a), Some(b), Some(c), Some(d)) -> a > 0 && b > 0 && c > 0 && d > 0 && keep >= 0,
        _ -> false,
    };
    okPs && okProbes
}

def main(): Void = {
    let tmpDir = match getEnv("SIDRA_TEST_TMP") {
        Some(d) -> d,
        None -> "/tmp",
    };
    let okFw = testFileWriter(tmpDir);
    let okSimd = testSimdEquivalence(tmpDir);
    let okMem = testSysMem();
    if (okFw && okSimd && okMem) {
        printLn("FS_SIMD_MEM_OK")
    } else {
        printLn(f"FS_SIMD_MEM_FAIL fw={okFw} simd={okSimd} mem={okMem}")
    }
}
EOF

"$ABS_SIDRA" --contracts=check --runtime "$ABS_RT" -O2 -o "$TMP_DIR/test_fs_simd_mem$EXE_EXT" "$TMP_DIR/test_fs_simd_mem.sdr"
assert_eq "fs_simd_mem_native" "FS_SIMD_MEM_OK" "$(SIDRA_TEST_TMP="$TMP_DIR" "$TMP_DIR/test_fs_simd_mem$EXE_EXT")"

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
# 1b. POSIX short-write failure + suffix retention + retry end-to-end test
#     Uses RLIMIT_FSIZE=3 (with SIGXFSZ ignored) to force a real 3-byte short
#     write + EFBIG inside `sys.fs.fileWriterFlush`, verifies exact 65533-byte
#     buffered suffix retention, lifts limit, retries flush+sync+close, and
#     verifies exact 65536-byte SHA-256 parity.
# ---------------------------------------------------------------------------
if [ "$IS_WIN" != "1" ]; then
    SW_PROJ="$TMP_DIR/fw_short_write_proj"
    mkdir -p "$SW_PROJ/src"
    cat > "$SW_PROJ/sidra.toml" << 'EOF'
name = "fw_short_write_proj"
version = "0.1.0"

[target.native]
c_sources = ["rlimit_helper.c"]
EOF
    cat > "$SW_PROJ/rlimit_helper.c" << 'EOF'
#include <signal.h>
#include <stdint.h>
#include <sys/resource.h>

static struct rlimit g_saved_fsize;
static int g_has_saved = 0;

int32_t test_set_fsize_limit(int64_t bytes) {
    signal(SIGXFSZ, SIG_IGN);
    struct rlimit cur;
    if (getrlimit(RLIMIT_FSIZE, &cur) != 0) return -1;
    if (!g_has_saved) {
        g_saved_fsize = cur;
        g_has_saved = 1;
    }
    struct rlimit next = cur;
    next.rlim_cur = (bytes < 0) ? g_saved_fsize.rlim_cur : (rlim_t)bytes;
    return setrlimit(RLIMIT_FSIZE, &next) == 0 ? 0 : -1;
}
EOF
    cat > "$SW_PROJ/src/main.sdr" << 'EOF'
use sys.env.getEnv
use sys.fs.{
    fileWriterOpen, fileWriterWriteBytes, fileWriterWriteStr, fileWriterFlush,
    fileWriterSync, fileWriterClose, fileWriterBuffered, readFileBytes, removeFile
}
use std.bytes.{bytesZeroed, bytesSet, bytesLen}
use std.sha256.sha256HexBytes

extern "test_set_fsize_limit" def c_set_fsize_limit(limit: Int): Int32

def main(): Void = {
    let p = match getEnv("SIDRA_SW_FILE") {
        Some(v) -> v,
        None -> "/tmp/sidra_sw_test.bin",
    };
    let payload = bytesZeroed(65535);
    for (i = 0) {
        if (i < 65535) {
            bytesSet(payload, i, (i * 31 + 7) & 255);
            continue(i + 1)
        }
    };
    let fullExp = bytesZeroed(65536);
    for (j = 0) {
        if (j < 65535) {
            bytesSet(fullExp, j, (j * 31 + 7) & 255);
            continue(j + 1)
        }
    };
    bytesSet(fullExp, 65535, 81); // 'Q'

    let ok = match fileWriterOpen(p) {
        Err(_) -> false,
        Ok(w) -> {
            let r1 = fileWriterWriteBytes(w, payload);
            let b1 = fileWriterBuffered(w);
            let limOk = c_set_fsize_limit(3) == 0i32;
            // Crossing to exact 65536 triggers flush under RLIMIT_FSIZE=3: writes 3 bytes, fails EFBIG, retains 65533 bytes!
            let r2Err = match fileWriterWriteStr(w, "Q") { Err(_) -> true, Ok(()) -> false };
            let bAfterShort = fileWriterBuffered(w);
            let unlimOk = c_set_fsize_limit(-1) == 0i32;
            // Retry flush + sync + close must persist the exact remaining 65533 bytes without duplication or loss
            let rf = fileWriterFlush(w);
            let bAfterRetry = fileWriterBuffered(w);
            let rs = fileWriterSync(w);
            let rc = fileWriterClose(w);
            match (r1, rf, rs, rc) {
                (Ok(()), Ok(()), Ok(()), Ok(())) ->
                    b1 == 65535 && limOk && r2Err && bAfterShort == 65533 && unlimOk && bAfterRetry == 0,
                _ -> false,
            }
        },
    };
    let okContent = match readFileBytes(p) {
        Err(_) -> false,
        Ok(got) -> bytesLen(got) == 65536 && sha256HexBytes(got) == sha256HexBytes(fullExp),
    };
    let _ = removeFile(p);

    // Case 2: Close directly under short-write failure (write 6B "abcdef" -> RLIMIT_FSIZE=3 -> close returns Err,
    //         handle enters closed=true & buffered=0, disk holds "abc", lift limit -> flush fails, 2nd close Ok).
    let pClose = p + ".close_short";
    let okCloseShort = match fileWriterOpen(pClose) {
        Err(_) -> false,
        Ok(w) -> {
            let w6 = fileWriterWriteStr(w, "abcdef");
            let b6 = fileWriterBuffered(w);
            let limOk = c_set_fsize_limit(3) == 0i32;
            let c1Err = match fileWriterClose(w) { Err(_) -> true, Ok(()) -> false };
            let closedNow = sys.fs.fileWriterIsClosed(w);
            let bAfterClose = fileWriterBuffered(w);
            let unlimOk = c_set_fsize_limit(-1) == 0i32;
            let flushAfterCloseErr = match fileWriterFlush(w) { Err(_) -> true, Ok(()) -> false };
            let c2Ok = match fileWriterClose(w) { Ok(()) -> true, Err(_) -> false };
            match w6 {
                Ok(()) ->
                    b6 == 6 && limOk && c1Err && closedNow && bAfterClose == 0
                    && unlimOk && flushAfterCloseErr && c2Ok,
                Err(_) -> false,
            }
        },
    };
    let okCloseShortContent = match sys.fs.readFile(pClose) {
        Ok(s) -> s == "abc",
        Err(_) -> false,
    };
    let _ = removeFile(pClose);

    if (ok && okContent && okCloseShort && okCloseShortContent) printLn("SHORT_WRITE_RETRY_OK")
    else printLn(f"SHORT_WRITE_RETRY_FAIL ok={ok} content={okContent} closeShort={okCloseShort} closeContent={okCloseShortContent}")
}
EOF
    (cd "$SW_PROJ" && "$ABS_SIDRA" build --contracts=check --no-cache --runtime "$ABS_RT" -o "$TMP_DIR/fw_short_write$EXE_EXT")
    assert_eq "fw_short_write_retry" "SHORT_WRITE_RETRY_OK" "$(SIDRA_SW_FILE="$TMP_DIR/sw_target.bin" "$TMP_DIR/fw_short_write$EXE_EXT")"
fi

# ---------------------------------------------------------------------------
# 2. owns_main = true + boot_symbol + sdr_set_args -> sys.env.args()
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
cat > "$OWN_PROJ/src/main.sdr" << 'EOF'
use sys.env.{argCount, argAt, args}
use std.str.strJoin

def main(): Void = {
    let n = argCount();
    let tail = match args() {
        Nil -> "",
        Cons(_, rest) -> strJoin(rest, "|"),
    };
    let a1 = if (n > 1) argAt(1) else "<none>";
    printLn(f"ARGC={n};A1={a1};TAIL={tail}")
}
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

(cd "$OWN_PROJ" && "$ABS_SIDRA" build --release --no-cache --runtime "$ABS_RT" -o "$TMP_DIR/owns_args_mcgu$EXE_EXT")
(cd "$OWN_PROJ" && "$ABS_SIDRA" build --release --single-cgu --no-cache --runtime "$ABS_RT" -o "$TMP_DIR/owns_args_scgu$EXE_EXT")
assert_eq "owns_main_args_mcgu" "ARGC=4;A1=alpha;TAIL=alpha|beta gamma|42" "$("$TMP_DIR/owns_args_mcgu$EXE_EXT" alpha "beta gamma" 42)"
assert_eq "owns_main_args_scgu" "ARGC=4;A1=alpha;TAIL=alpha|beta gamma|42" "$("$TMP_DIR/owns_args_scgu$EXE_EXT" alpha "beta gamma" 42)"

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
# 3. Cold Z3 verification + negative mutants for all newly added verified kernels
# ---------------------------------------------------------------------------
if [ "${SIDRA_SKIP_VERIFY:-0}" != "1" ]; then
    "$ABS_SIDRA" verify --no-cache --timeout 15000 --json std.simd >/dev/null
    "$ABS_SIDRA" verify --no-cache --timeout 15000 --json sys.fs >/dev/null
    "$ABS_SIDRA" verify --no-cache --timeout 15000 --json sys.mem >/dev/null
    "$ABS_SIDRA" verify --no-cache --protocol --induction --timeout 15000 --json verify/file_writer_protocol.sdr >/dev/null

    "$PYTHON" - "$ABS_SIDRA" "$TMP_DIR" "$ROOT_DIR" << 'PY'
import json, pathlib, subprocess, sys

sidra_bin, tmp_dir, root_dir = sys.argv[1], pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3])
simd_src = (root_dir / "stdlib" / "std" / "simd.sdr").read_text(encoding="utf-8")
fs_src = (root_dir / "stdlib" / "sys" / "fs.sdr").read_text(encoding="utf-8")
mem_src = (root_dir / "stdlib" / "sys" / "mem.sdr").read_text(encoding="utf-8")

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
    block = extract_prod_fn(prod_src, fn_name)
    eq_idx = block.index("\n= ")
    hdr = block[:eq_idx]
    body = block[eq_idx:]
    assert old_body in body, f"old body not found in {fn_name}: {body}"
    mut_body = body.replace(old_body, new_body, 1)
    assert mut_body != body
    src = (prefix + "\n" + hdr + mut_body) if prefix else (hdr + mut_body)
    return src.strip() + "\n"

mutants = [
    ("mut_pack4u16", "simdPack4U16ToI64", make_mutant(simd_src, "simdPack4U16ToI64", "<< 48", "<< 47")),
    ("mut_tailmask64", "simdTailMask64", make_mutant(simd_src, "simdTailMask64", "(1 << rem) - 1", "(1 << (rem - 1)) - 1")),
    ("mut_batch63", "simdScanBatchEnd63", make_mutant(simd_src, "simdScanBatchEnd63", "if (groups > 63) 63", "if (groups > 64) 64")),
    ("mut_utf8u16", "simdUtf8ToUtf16Units", make_mutant(simd_src, "simdUtf8ToUtf16Units", "+ lead4Count", "- lead4Count")),
    ("mut_blkoff", "simdBlockOffsetValid", make_mutant(simd_src, "simdBlockOffsetValid", "off <= len", "off < len")),
    ("mut_clear_mask", "simdClearLowestBit16", make_mutant(simd_src, "simdClearLowestBit16", "mask16 & (mask16 - 1)", "mask16 & (mask16 - 2)")),
    ("mut_clear_bit1_order", "simdClearLowestBit16", make_mutant(simd_src, "simdClearLowestBit16", "= mask16 & (mask16 - 1)", "= if ((mask16 & 2) != 0) mask16 ^ 2 else mask16 & (mask16 - 1)")),
    ("mut_select4x16_off", "simdSelectBlock4x16", make_mutant(simd_src, "simdSelectBlock4x16", "(2, 32, r2)", "(2, 16, r2)")),
    ("mut_select4x16_rank", "simdSelectBlock4x16", make_mutant(simd_src, "simdSelectBlock4x16", "(3, 48, r2 - c2)", "(3, 48, r2)")),
    ("mut_fw_plan_drop_tail", "fileWriterWritePlan", make_mutant(fs_src, "fileWriterWritePlan", "(4, fill, 0, writeLen - fill)", "(4, fill, 0, writeLen - fill - 1)")),
    ("mut_fw_plan_closed_ok", "fileWriterWritePlan", make_mutant(fs_src, "fileWriterWritePlan", "if (closed) (0, 0, 0, 0)", "if (closed) (1, 0, 0, 0)")),
    ("mut_fw_flush_shift0", "fileWriterFlushAfterWrite", make_mutant(fs_src, "fileWriterFlushAfterWrite", "else (written, rem)", "else (0, rem)")),
    ("mut_fw_flush_drop1", "fileWriterFlushAfterWrite", make_mutant(fs_src, "fileWriterFlushAfterWrite", "let rem = bufUsed - written;", "let rem = if (bufUsed > written) bufUsed - written - 1 else 0;")),
    ("mut_fw_close_used1", "fileWriterCloseState", make_mutant(fs_src, "fileWriterCloseState", "else (true, 0, remBufAfterFlush,", "else (true, 1, remBufAfterFlush,", "use sys.fs.fileWriterWritePlan")),
    ("mut_fw_close_drop_lost", "fileWriterCloseState", make_mutant(fs_src, "fileWriterCloseState", "else (true, 0, remBufAfterFlush,", "else (true, 0, 0,", "use sys.fs.fileWriterWritePlan")),
    ("mut_fw_close_ok_on_rem", "fileWriterCloseState", make_mutant(fs_src, "fileWriterCloseState", "flushOk && osCloseOk && remBufAfterFlush == 0)", "osCloseOk)", "use sys.fs.fileWriterWritePlan")),
    ("mut_fw_mode", "fileWriterModeValid", make_mutant(fs_src, "fileWriterModeValid", "mode <= 4095", "mode <= 4096")),
    ("mut_fw_expmode", "fileWriterExplicitModeValid", make_mutant(fs_src, "fileWriterExplicitModeValid", "mode >= 0", "mode >= -1")),
    ("mut_fw_slice", "fileWriterSliceValid", make_mutant(fs_src, "fileWriterSliceValid", "= bytesRangeValid(totalLen, off, count)", "= off >= 0 && count >= 0 && off <= totalLen", "use std.bytes.bytesRangeValid")),
    ("mut_mem_probe", "memProbeOption", make_mutant(mem_src, "memProbeOption", "if (raw < 0) None else Some(raw)", "if (raw <= 0) None else Some(raw)", "use std.option.{Option, Some, None}")),
    ("mut_mem_ps", "memNormalizePageSize", make_mutant(mem_src, "memNormalizePageSize", "if (raw < 4096) 4096 else raw", "if (raw <= 0) 4096 else raw")),
]

for mname, fn_name, src in mutants:
    p = tmp_dir / f"{mname}.sdr"
    p.write_text(src, encoding="utf-8")
    res = subprocess.run([sidra_bin, "verify", "--no-project", "--no-cache", "--json", str(p)], capture_output=True, text=True)
    if res.returncode == 0:
        raise SystemExit(f"FAIL [mutant:{mname}]: unexpectedly verified:\n{res.stdout}")
    data = json.loads(res.stdout)
    refuted = [
        o for o in data.get("obligations", [])
        if o.get("fn") == fn_name and o.get("kind") == "ensures" and o.get("verdict") == "refuted"
    ]
    if not refuted or data.get("unknown", 0) != 0:
        raise SystemExit(f"FAIL [mutant:{mname}]: expected ensures/refuted with 0 unknown, got:\n{res.stdout}")

print(f"PASS [verify_mutants]: {len(mutants)} negative mutants refuted by Z3")
PY
fi

# ---------------------------------------------------------------------------
# 4. Portable 3-backend (Native / JS / WasmGC) parity for 16B direct, 64B cross-segment,
#    bit 63, high-classMask, SimdByteSet, and 16,321 consecutive newlines (> 4032 & > 16320)
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/portable_simd_parity.sdr" << 'EOF'
use std.bytes.{bytesZeroed, bytesSet, bytesFromString, bytesToImm, immBytesSliceToBytes, bytesToString}
use std.simd.{
    U8x16, u8x16FromBytes, byteSetFromStr, extract,
    simdLoadBytes, simdLoadBytes4x16, simdEqMask16, simdLut16Classify16, simdLut16Mask16, simdByteSetMask64,
    bytesEqMask64, immBytesEqMask64, strEqMask64,
    bytesLut16Classify64, immBytesLut16Classify64, strLut16Classify64,
    bytesCountByte, strCountByte,
    bytesFindNthByte, immBytesFindNthByte, strFindNthByte,
    bytesScanNewlinesUtf16, immBytesScanNewlinesUtf16, strScanNewlinesUtf16
}
def main(): Void = {
    // 1. UTF-8 multi-byte + 16B direct + tail masking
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
    let okSmall = nl1 == 3 && u161 == 13 && nl2 == 3 && u162 == 13 && nl3 == 3 && u163 == 13
        && strCountByte(s, 10) == 3 && m1 == m2 && m1 == m3 && m1 == l1 && l1 == l2 && l1 == l3
        && f1 == f2 && f1 == f3 && f1 == 12 && sl == "hello";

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

    if (okSmall && okSeg && okBig) {
        printLn("PORTABLE_SIMD_PARITY_OK")
    } else {
        printLn(f"PORTABLE_SIMD_PARITY_FAIL small={okSmall} seg={okSeg} big={okBig}")
    }
}
EOF
"$ABS_SIDRA" --contracts=check --runtime "$ABS_RT" -O2 -o "$TMP_DIR/portable_simd_native$EXE_EXT" "$TMP_DIR/portable_simd_parity.sdr"
assert_eq "portable_simd_native" "PORTABLE_SIMD_PARITY_OK" "$("$TMP_DIR/portable_simd_native$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA" --contracts=check --target js -o "$TMP_DIR/portable_simd_js.mjs" "$TMP_DIR/portable_simd_parity.sdr"
    assert_eq "portable_simd_js" "PORTABLE_SIMD_PARITY_OK" "$(node "$TMP_DIR/portable_simd_js.mjs")"
    "$ABS_SIDRA" --contracts=check --target wasm-gc -o "$TMP_DIR/portable_simd_gc.wasm" "$TMP_DIR/portable_simd_parity.sdr"
    assert_eq "portable_simd_wasmgc" "PORTABLE_SIMD_PARITY_OK" "$(node "$TMP_DIR/portable_simd_gc.mjs")"
fi

echo "PASS [mmap_fs_simd_mem_args]: FileWriter, Mmap/SIMD equivalence, sys.mem, owns_main sdr_set_args, and Z3 negative mutants verified"

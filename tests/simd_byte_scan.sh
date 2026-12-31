#!/bin/sh
# Targeted end-to-end regression suite for Wave 1 high-level SIMD ByteScan API:
# 1. ByteScan concept + UFCS across String / Bytes / ImmBytes + sys.fs Mmap wrappers:
#    findByte, findAny2, findAny3, findByteLt, findByteGe, findNotByte,
#    findByteSet, findNotByteSet, findByteRev, findBytes, countByte, findNthByte,
#    skipWhileByte, skipWhileByteSet (scalar-oracle equivalence across 0..257B + high bytes + bit 63)
# 2. Portable 3-backend (Native / JS / WasmGC) parity
# 3. Cold Z3 verification + body-only negative mutants for all 8 new std.simd verified kernels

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

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_simd_byte_scan.XXXXXX")"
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
# 1. Native scalar-oracle equivalence across String / Bytes / ImmBytes / Mmap
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/test_byte_scan.sdr" << 'EOF'
use sys.fs.{
    writeFileBytes, removeFile, withMmap, mmapBytes,
    mmapFindByte, mmapFindAny2, mmapFindAny3, mmapFindByteLt, mmapFindByteGe,
    mmapFindNotByte, mmapFindByteSet16, mmapFindNotByteSet, mmapFindByteRev,
    mmapFindBytes, mmapSkipWhileByte, mmapSkipWhileByteSet
}
use sys.env.getEnv
use std.bytes.{
    Bytes, ImmBytes, bytesZeroed, bytesLen, bytesGet, bytesSet,
    bytesToString, bytesToImm
}
use std.simd.{
    ByteScan, SimdByteSet, byteSetEmpty, byteSetAdd, byteSetAddRange, byteSetFromStr, byteSetInvert, byteSetContains,
    findByte, findAny2, findAny3, findByteLt, findByteGe,
    findNotByte, findByteSet, findNotByteSet, findByteRev, findBytes,
    countByte, findNthByte, skipWhileByte, skipWhileByteSet
}

def clampPos(pos: Int, len: Int): Int =
    if (pos <= 0) 0 else if (pos >= len) len else pos

def scalarFindByte(b: Bytes, start: Int, target: Int): Int = {
    let n = bytesLen(b);
    let s0 = clampPos(start, n);
    if (target < 0 || target > 255 || s0 >= n) -1
    else for (i = s0) {
        if (i < n) {
            if (bytesGet(b, i) == target) i else continue(i + 1)
        } else -1
    }
}

def scalarFindAny2(b: Bytes, start: Int, b1: Int, b2: Int): Int = {
    let n = bytesLen(b);
    let s0 = clampPos(start, n);
    for (i = s0) {
        if (i < n) {
            let c = bytesGet(b, i);
            if (c == b1 || c == b2) i else continue(i + 1)
        } else -1
    }
}

def scalarFindAny3(b: Bytes, start: Int, b1: Int, b2: Int, b3: Int): Int = {
    let n = bytesLen(b);
    let s0 = clampPos(start, n);
    for (i = s0) {
        if (i < n) {
            let c = bytesGet(b, i);
            if (c == b1 || c == b2 || c == b3) i else continue(i + 1)
        } else -1
    }
}

def scalarFindByteLt(b: Bytes, start: Int, bound: Int): Int = {
    let n = bytesLen(b);
    let s0 = clampPos(start, n);
    for (i = s0) {
        if (i < n) {
            if (bytesGet(b, i) < bound) i else continue(i + 1)
        } else -1
    }
}

def scalarFindByteGe(b: Bytes, start: Int, bound: Int): Int = {
    let n = bytesLen(b);
    let s0 = clampPos(start, n);
    for (i = s0) {
        if (i < n) {
            if (bytesGet(b, i) >= bound) i else continue(i + 1)
        } else -1
    }
}

def scalarFindNotByte(b: Bytes, start: Int, target: Int): Int = {
    let n = bytesLen(b);
    let s0 = clampPos(start, n);
    for (i = s0) {
        if (i < n) {
            if (bytesGet(b, i) != target) i else continue(i + 1)
        } else -1
    }
}

def scalarFindByteSet(b: Bytes, start: Int, bs: SimdByteSet): Int = {
    let n = bytesLen(b);
    let s0 = clampPos(start, n);
    for (i = s0) {
        if (i < n) {
            if (byteSetContains(bs, bytesGet(b, i))) i else continue(i + 1)
        } else -1
    }
}

def scalarFindNotByteSet(b: Bytes, start: Int, bs: SimdByteSet): Int = {
    let n = bytesLen(b);
    let s0 = clampPos(start, n);
    for (i = s0) {
        if (i < n) {
            if (!byteSetContains(bs, bytesGet(b, i))) i else continue(i + 1)
        } else -1
    }
}

def scalarFindByteRev(b: Bytes, end: Int, target: Int): Int = {
    let n = bytesLen(b);
    let e0 = clampPos(end, n);
    if (target < 0 || target > 255 || e0 <= 0) -1
    else for (i = e0 - 1) {
        if (i >= 0) {
            if (bytesGet(b, i) == target) i else continue(i - 1)
        } else -1
    }
}

def scalarFindBytes(b: Bytes, start: Int, needle: String): Int = {
    let n = bytesLen(b);
    let nl = strLen(needle);
    if (start > n) -1
    else {
        let s0 = clampPos(start, n);
        if (nl == 0) s0
        else if (nl > n - s0) -1
        else {
            let maxPos = n - nl;
            for (p = s0) {
                if (p <= maxPos) {
                    let ok = for (j = 0) {
                        if (j < nl) {
                            if (bytesGet(b, p + j) != strByteAt(needle, j)) false
                            else continue(j + 1)
                        } else true
                    };
                    if (ok) p else continue(p + 1)
                } else -1
            }
        }
    }
}

// Generic polymorphic ByteScan UFCS consumer
def (ByteScan a) => genericScanDigest(src: a, wsSet: SimdByteSet): Int = {
    let p0 = src.skipWhileByteSet(0, wsSet);
    let p1 = src.findAny2(p0, 10, 13);
    let p2 = src.findAny3(0, 34, 92, 10);
    let p3 = src.findByteLt(0, 32);
    let p4 = src.findByteGe(0, 128);
    let p5 = src.findBytes(0, "ab");
    let p6 = src.countByte(10);
    let p7 = src.findNthByte(10, 0);
    p0 + p1 * 3 + p2 * 5 + p3 * 7 + p4 * 11 + p5 * 13 + p6 * 17 + p7 * 19
}

def assertEqInt(label: String, expected: Int, actual: Int): Void =
    if (expected != actual) panic(f"MISMATCH [{label}]: expected {expected}, got {actual}")
    else ()

def makePatternBytes(n: Int): Bytes = {
    let b = bytesZeroed(n);
    for (i = 0) {
        if (i < n) {
            // Mix ASCII, spaces, quotes, backslashes, newlines, controls, and high bytes (0x80, 0xFF)
            let v =
                if (i == 0 && n > 0) 32
                else if (i % 73 == 63) 10
                else if (i % 59 == 15) 0x80
                else if (i % 97 == 64) 0xFF
                else if (i % 41 == 17) 34
                else if (i % 43 == 19) 92
                else if (i % 37 == 5) 7
                else 65 + (i % 26);
            bytesSet(b, i, v);
            continue(i + 1)
        }
    };
    b
}

def checkAllScans(path: String, b: Bytes, wsSet: SimdByteSet, hiSet: SimdByteSet, jsonStop: SimdByteSet): Void = {
    let n = bytesLen(b);
    let s = bytesToString(b);
    let ib = bytesToImm(b);
    match writeFileBytes(path, b) {
        Err(e) -> panic("writeFileBytes failed: " + e),
        Ok(_) -> (),
    };
    let mmIb = match mmapBytes(path) {
        Err(e) -> panic("mmapBytes failed: " + e),
        Ok(x) -> x,
    };

    // Generic ByteScan polymorphism check across String, Bytes, ImmBytes, mmapBytes
    let dS = genericScanDigest(s, wsSet);
    let dB = genericScanDigest(b, wsSet);
    let dI = genericScanDigest(ib, wsSet);
    let dM = genericScanDigest(mmIb, wsSet);
    assertEqInt("genericDigest B", dS, dB);
    assertEqInt("genericDigest I", dS, dI);
    assertEqInt("genericDigest M", dS, dM);

    let starts = [-3, 0, 1, 15, 16, 63, 64, n / 2, n, n + 2];
    match withMmap(path, mm -> {
        for st in starts {
            // findByte
            for target in [-1, 0, 10, 32, 34, 128, 255, 256] {
                let exp = scalarFindByte(b, st, target);
                assertEqInt("findByte S", exp, s.findByte(st, target));
                assertEqInt("findByte B", exp, b.findByte(st, target));
                assertEqInt("findByte I", exp, ib.findByte(st, target));
                assertEqInt("findByte M", exp, mmapFindByte(mm, st, target))
            };
            // findAny2 (including sentinels & duplicates)
            for (b1, b2) in [(10, 13), (34, 92), (128, 255), (10, 10), (10, -1), (-1, 34), (256, 92), (-1, 256)] {
                let exp = scalarFindAny2(b, st, b1, b2);
                assertEqInt("findAny2 S", exp, s.findAny2(st, b1, b2));
                assertEqInt("findAny2 B", exp, b.findAny2(st, b1, b2));
                assertEqInt("findAny2 I", exp, ib.findAny2(st, b1, b2));
                assertEqInt("findAny2 M", exp, mmapFindAny2(mm, st, b1, b2))
            };
            // findAny3 (including sentinels & duplicates)
            for (b1, b2, b3) in [(34, 92, 10), (128, 255, 7), (10, 10, 34), (10, -1, 256), (-1, 256, 300), (92, 92, 92)] {
                let exp = scalarFindAny3(b, st, b1, b2, b3);
                assertEqInt("findAny3 S", exp, s.findAny3(st, b1, b2, b3));
                assertEqInt("findAny3 B", exp, b.findAny3(st, b1, b2, b3));
                assertEqInt("findAny3 I", exp, ib.findAny3(st, b1, b2, b3));
                assertEqInt("findAny3 M", exp, mmapFindAny3(mm, st, b1, b2, b3))
            };
            // findByteLt & findByteGe (including U8 truncation boundaries -1, 0, 1, 32, 127, 128, 255, 256)
            for bound in [-1, 0, 1, 32, 127, 128, 255, 256] {
                let expLt = scalarFindByteLt(b, st, bound);
                assertEqInt("findByteLt S", expLt, s.findByteLt(st, bound));
                assertEqInt("findByteLt B", expLt, b.findByteLt(st, bound));
                assertEqInt("findByteLt I", expLt, ib.findByteLt(st, bound));
                assertEqInt("findByteLt M", expLt, mmapFindByteLt(mm, st, bound));

                let expGe = scalarFindByteGe(b, st, bound);
                assertEqInt("findByteGe S", expGe, s.findByteGe(st, bound));
                assertEqInt("findByteGe B", expGe, b.findByteGe(st, bound));
                assertEqInt("findByteGe I", expGe, ib.findByteGe(st, bound));
                assertEqInt("findByteGe M", expGe, mmapFindByteGe(mm, st, bound))
            };
            // findNotByte & skipWhileByte
            for target in [-1, 0, 32, 65, 255, 256] {
                let exp = scalarFindNotByte(b, st, target);
                let expSkip = if (exp < 0) n else exp;
                assertEqInt("findNotByte S", exp, s.findNotByte(st, target));
                assertEqInt("findNotByte B", exp, b.findNotByte(st, target));
                assertEqInt("findNotByte I", exp, ib.findNotByte(st, target));
                assertEqInt("findNotByte M", exp, mmapFindNotByte(mm, st, target));
                assertEqInt("skipWhileByte S", expSkip, s.skipWhileByte(st, target));
                assertEqInt("skipWhileByte B", expSkip, b.skipWhileByte(st, target));
                assertEqInt("skipWhileByte I", expSkip, ib.skipWhileByte(st, target));
                assertEqInt("skipWhileByte M", expSkip, mmapSkipWhileByte(mm, st, target))
            };
            // findByteSet, findNotByteSet, skipWhileByteSet (ASCII + high-byte + empty + full)
            for bs in [wsSet, hiSet, jsonStop, byteSetEmpty(), byteSetInvert(byteSetEmpty())] {
                let expIn = scalarFindByteSet(b, st, bs);
                assertEqInt("findByteSet S", expIn, s.findByteSet(st, bs));
                assertEqInt("findByteSet B", expIn, b.findByteSet(st, bs));
                assertEqInt("findByteSet I", expIn, ib.findByteSet(st, bs));
                assertEqInt("findByteSet M", expIn, mmapFindByteSet16(mm, st, bs));

                let expNot = scalarFindNotByteSet(b, st, bs);
                let expSkip = if (expNot < 0) n else expNot;
                assertEqInt("findNotByteSet S", expNot, s.findNotByteSet(st, bs));
                assertEqInt("findNotByteSet B", expNot, b.findNotByteSet(st, bs));
                assertEqInt("findNotByteSet I", expNot, ib.findNotByteSet(st, bs));
                assertEqInt("findNotByteSet M", expNot, mmapFindNotByteSet(mm, st, bs));
                assertEqInt("skipWhileByteSet S", expSkip, s.skipWhileByteSet(st, bs));
                assertEqInt("skipWhileByteSet B", expSkip, b.skipWhileByteSet(st, bs));
                assertEqInt("skipWhileByteSet I", expSkip, ib.skipWhileByteSet(st, bs));
                assertEqInt("skipWhileByteSet M", expSkip, mmapSkipWhileByteSet(mm, st, bs))
            };
            // findByteRev
            for target in [-1, 10, 32, 34, 128, 255, 256] {
                let exp = scalarFindByteRev(b, st, target);
                assertEqInt("findByteRev S", exp, s.findByteRev(st, target));
                assertEqInt("findByteRev B", exp, b.findByteRev(st, target));
                assertEqInt("findByteRev I", exp, ib.findByteRev(st, target));
                assertEqInt("findByteRev M", exp, mmapFindByteRev(mm, st, target))
            };
            // findBytes
            for needle in ["", "A", "BC", "BCD", "EFGHI", "ZZZ"] {
                let exp = scalarFindBytes(b, st, needle);
                assertEqInt("findBytes S", exp, s.findBytes(st, needle));
                assertEqInt("findBytes B", exp, b.findBytes(st, needle));
                assertEqInt("findBytes I", exp, ib.findBytes(st, needle));
                assertEqInt("findBytes M", exp, mmapFindBytes(mm, st, needle))
            }
        }
    }) {
        Err(e) -> panic("withMmap failed in checkAllScans: " + e),
        Ok(_) -> (),
    }
}

def checkMemmemAndBit63Edges(path: String): Void = {
    // 1. False-positive first+last byte candidates before true match at bit 63 (offset 63) & in 16B & tail
    let b = bytesZeroed(140);
    for (i = 0) {
        if (i < 140) { bytesSet(b, i, 120); continue(i + 1) } // 'x'
    };
    // False positive at offset 0 ("aXXXb"), offset 15 ("aYYYb"), offset 48 ("aWWWb"), true match at offset 63 ("aZZZb")!
    bytesSet(b, 0, 97); bytesSet(b, 1, 88); bytesSet(b, 2, 88); bytesSet(b, 3, 88); bytesSet(b, 4, 98);
    bytesSet(b, 15, 97); bytesSet(b, 16, 89); bytesSet(b, 17, 89); bytesSet(b, 18, 89); bytesSet(b, 19, 98);
    bytesSet(b, 48, 97); bytesSet(b, 49, 87); bytesSet(b, 50, 87); bytesSet(b, 51, 87); bytesSet(b, 52, 98);
    bytesSet(b, 63, 97); bytesSet(b, 64, 90); bytesSet(b, 65, 90); bytesSet(b, 66, 90); bytesSet(b, 67, 98);
    // True match for "aQQQb" AFTER a bit-63 false positive (tests i64Min bits & (bits - 1) drain!)
    bytesSet(b, 72, 97); bytesSet(b, 73, 81); bytesSet(b, 74, 81); bytesSet(b, 75, 81); bytesSet(b, 76, 98);
    // Also place a 2-byte match right at the end (138..139) and bit-63 reverse hit at 63
    bytesSet(b, 138, 13); bytesSet(b, 139, 10);

    let s = bytesToString(b);
    let ib = bytesToImm(b);
    match writeFileBytes(path, b) { Err(e) -> panic(e), Ok(_) -> () };
    match withMmap(path, mm -> {
        assertEqInt("memmem bit63 S", 63, s.findBytes(0, "aZZZb"));
        assertEqInt("memmem bit63 B", 63, b.findBytes(0, "aZZZb"));
        assertEqInt("memmem bit63 I", 63, ib.findBytes(0, "aZZZb"));
        assertEqInt("memmem bit63 M", 63, mmapFindBytes(mm, 0, "aZZZb"));

        // Bit-63 false positive ("aZZZb" at 63) must drain via bits & (bits - 1) and find "aQQQb" at 72!
        assertEqInt("memmem bit63-fp-drain S", 72, s.findBytes(0, "aQQQb"));
        assertEqInt("memmem bit63-fp-drain B", 72, b.findBytes(0, "aQQQb"));
        assertEqInt("memmem bit63-fp-drain I", 72, ib.findBytes(0, "aQQQb"));
        assertEqInt("memmem bit63-fp-drain M", 72, mmapFindBytes(mm, 0, "aQQQb"));

        assertEqInt("memmem tail2 S", 138, s.findBytes(0, "\r\n"));
        assertEqInt("memmem tail2 B", 138, b.findBytes(0, "\r\n"));
        assertEqInt("memmem tail2 I", 138, ib.findBytes(0, "\r\n"));
        assertEqInt("memmem tail2 M", 138, mmapFindBytes(mm, 0, "\r\n"));

        // Exact needle == haystack
        assertEqInt("memmem exact S", 0, s.findBytes(0, s));
        assertEqInt("memmem exact B", 0, b.findBytes(0, s));
        assertEqInt("memmem exact I", 0, ib.findBytes(0, s));
        assertEqInt("memmem exact M", 0, mmapFindBytes(mm, 0, s));

        // Reverse hit at bit 63 of 64-byte window [0..64)
        assertEqInt("rev bit63 S", 63, s.findByteRev(64, 97));
        assertEqInt("rev bit63 B", 63, b.findByteRev(64, 97));
        assertEqInt("rev bit63 I", 63, ib.findByteRev(64, 97));
        assertEqInt("rev bit63 M", 63, mmapFindByteRev(mm, 64, 97));

        // Overlapping needle "aaab" inside "aaaaab"
        let ov = "xxaaaaab";
        assertEqInt("memmem overlap", 4, ov.findBytes(0, "aaab"));

        // Pure uniform buffer for skipWhileByte / findNotByte
        let sp = bytesZeroed(131);
        for (i = 0) {
            if (i < 131) { bytesSet(sp, i, 32); continue(i + 1) }
        };
        let spS = bytesToString(sp);
        let spI = bytesToImm(sp);
        assertEqInt("all-space findNotByte S", -1, spS.findNotByte(0, 32));
        assertEqInt("all-space skipWhileByte S", 131, spS.skipWhileByte(0, 32));
        assertEqInt("all-space findNotByte B", -1, sp.findNotByte(0, 32));
        assertEqInt("all-space skipWhileByte B", 131, sp.skipWhileByte(0, 32));
        assertEqInt("all-space findNotByte I", -1, spI.findNotByte(0, 32));
        assertEqInt("all-space skipWhileByte I", 131, spI.skipWhileByte(0, 32));
        // Exact 64B boundary forward hit ("~"*64 + "a" -> 64) & same-block false-positive drain ("axbaab" + "~"*60 -> 3)
        let b65 = bytesZeroed(65);
        for (i = 0) {
            if (i < 64) { bytesSet(b65, i, 126); continue(i + 1) }
        };
        bytesSet(b65, 64, 97);
        assertEqInt("fwd 64B boundary S", 64, bytesToString(b65).findByte(0, 97));
        assertEqInt("fwd 64B boundary B", 64, b65.findByte(0, 97));
        assertEqInt("fwd 64B boundary I", 64, bytesToImm(b65).findByte(0, 97));

        let bDrain = bytesZeroed(66);
        for (i = 0) {
            if (i < 66) { bytesSet(bDrain, i, 126); continue(i + 1) }
        };
        bytesSet(bDrain, 0, 97); bytesSet(bDrain, 1, 120); bytesSet(bDrain, 2, 98);
        bytesSet(bDrain, 3, 97); bytesSet(bDrain, 4, 97); bytesSet(bDrain, 5, 98);
        assertEqInt("same-block drain S", 3, bytesToString(bDrain).findBytes(0, "aab"));
        assertEqInt("same-block drain B", 3, bDrain.findBytes(0, "aab"));
        assertEqInt("same-block drain I", 3, bytesToImm(bDrain).findBytes(0, "aab"));

        // Mutate last byte (130) -> found at 130
        bytesSet(sp, 130, 33);
        let spS2 = bytesToString(sp);
        assertEqInt("tail-diff findNotByte S", 130, spS2.findNotByte(0, 32));
        assertEqInt("tail-diff skipWhileByte S", 130, spS2.skipWhileByte(0, 32));
        assertEqInt("tail-diff findNotByte B", 130, sp.findNotByte(0, 32));
        assertEqInt("tail-diff skipWhileByte B", 130, sp.skipWhileByte(0, 32))
    }) {
        Err(e) -> panic("withMmap failed in checkMemmemAndBit63Edges: " + e),
        Ok(_) -> (),
    }
}

pub def main(): Void = {
    let path = match getEnv("SIDRA_SCAN_TEST_FILE") {
        Some(p) -> p,
        None -> panic("missing SIDRA_SCAN_TEST_FILE"),
    };
    let wsSet = byteSetFromStr(" \t\n\r");
    let hiSet = byteSetAdd(byteSetAdd(byteSetEmpty(), 0x80), 0xFF);
    let jsonStop = byteSetAdd(byteSetAdd(byteSetAddRange(byteSetEmpty(), 0, 31), 34), 92);

    let lens = [0, 1, 2, 15, 16, 17, 31, 32, 33, 63, 64, 65, 79, 80, 81, 127, 128, 129, 193, 257];
    for n in lens {
        let b = makePatternBytes(n);
        checkAllScans(path, b, wsSet, hiSet, jsonStop)
    };
    checkMemmemAndBit63Edges(path);
    // Middle-byte mismatch & match across scalar tail (4B), 16B block (19B), and 64B block (68B)
    // covering String / Bytes / ImmBytes / Mmap (verifies ptrEqStrMiddle & strEqStrMiddle via simdForwardStep)
    for totalLen in [4, 19, 68] {
        let bm = bytesZeroed(totalLen);
        for (i = 0) {
            if (i < totalLen) { bytesSet(bm, i, 126); continue(i + 1) } // '~'
        };
        // "abxd" + "~" * (totalLen - 4): first ('a') and last ('d') match, interior 'x' != 'c' -> -1
        bytesSet(bm, 0, 97); bytesSet(bm, 1, 98); bytesSet(bm, 2, 120); bytesSet(bm, 3, 100);
        let sm = bytesToString(bm);
        let im = bytesToImm(bm);
        match writeFileBytes(path, bm) { Err(e) -> panic(e), Ok(_) -> () };
        match withMmap(path, mm -> {
            assertEqInt(f"mid-mismatch({totalLen}) S", -1, sm.findBytes(0, "abcd"));
            assertEqInt(f"mid-mismatch({totalLen}) B", -1, bm.findBytes(0, "abcd"));
            assertEqInt(f"mid-mismatch({totalLen}) I", -1, im.findBytes(0, "abcd"));
            assertEqInt(f"mid-mismatch({totalLen}) M", -1, mmapFindBytes(mm, 0, "abcd"))
        }) {
            Err(e) -> panic("withMmap failed in mid-mismatch: " + e),
            Ok(_) -> (),
        };
        // Positive control: "abcd" + "~" * (totalLen - 4) -> 0
        bytesSet(bm, 2, 99);
        let sm2 = bytesToString(bm);
        let im2 = bytesToImm(bm);
        match writeFileBytes(path, bm) { Err(e) -> panic(e), Ok(_) -> () };
        match withMmap(path, mm -> {
            assertEqInt(f"mid-match({totalLen}) S", 0, sm2.findBytes(0, "abcd"));
            assertEqInt(f"mid-match({totalLen}) B", 0, bm.findBytes(0, "abcd"));
            assertEqInt(f"mid-match({totalLen}) I", 0, im2.findBytes(0, "abcd"));
            assertEqInt(f"mid-match({totalLen}) M", 0, mmapFindBytes(mm, 0, "abcd"))
        }) {
            Err(e) -> panic("withMmap failed in mid-match: " + e),
            Ok(_) -> (),
        }
    };
    let _ = removeFile(path);
    printLn("NATIVE_BYTE_SCAN_OK")
}
EOF

CC="$CC" "$ABS_SIDRA" build --no-project -O2 --runtime "$ABS_RT" -o "$TMP_DIR/test_byte_scan$EXE_EXT" "$TMP_DIR/test_byte_scan.sdr"
NATIVE_OUT="$(SIDRA_SCAN_TEST_FILE="$TMP_DIR/scan_probe.bin" "$TMP_DIR/test_byte_scan$EXE_EXT")"
assert_eq "native_byte_scan" "NATIVE_BYTE_SCAN_OK" "$NATIVE_OUT"

# ---------------------------------------------------------------------------
# 2. Portable 3-backend (Native / JS / WasmGC) parity
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/test_portable.sdr" << 'EOF'
use std.bytes.{Bytes, ImmBytes, bytesZeroed, bytesSet, bytesToString, bytesToImm}
use std.simd.{
    ByteScan, SimdByteSet, byteSetEmpty, byteSetAdd, byteSetAddRange, byteSetFromStr,
    findByte, findAny2, findAny3, findByteLt, findByteGe,
    findNotByte, findByteSet, findNotByteSet, findByteRev, findBytes,
    countByte, findNthByte, skipWhileByte, skipWhileByteSet
}

def (ByteScan a) => runSuite(src: a, wsSet: SimdByteSet, hiSet: SimdByteSet, jsonStop: SimdByteSet): String = {
    let r1 = src.findByte(0, 10);
    let r2 = src.findAny2(0, 34, 92);
    let r3 = src.findAny2(0, -1, 256);
    let r4 = src.findAny3(0, 256, 34, 10);
    let r5 = src.findByteLt(0, 32);
    let r6 = src.findByteLt(0, 0);
    let r7 = src.findByteLt(0, 256);
    let r8 = src.findByteGe(0, 128);
    let r9 = src.findByteGe(0, 0);
    let r10 = src.findByteGe(0, 256);
    let r11 = src.findNotByte(0, 32);
    let r12 = src.skipWhileByte(0, 32);
    let r13 = src.findByteSet(0, jsonStop);
    let r14 = src.findNotByteSet(0, wsSet);
    let r15 = src.skipWhileByteSet(0, wsSet);
    let r16 = src.findByteSet(0, hiSet);
    let r17 = src.findNotByteSet(70, hiSet);
    let r18 = src.findByteRev(64, 97);
    let r19 = src.findByteRev(200, 10);
    let r20 = src.findBytes(0, "aZZZb");
    let r20b = src.findBytes(0, "aQQQb");
    let r21 = src.findBytes(0, "\r\n");
    let r22 = src.findBytes(0, "");
    let r23 = src.findBytes(200, "");
    let r24 = src.countByte(10);
    let r25 = src.findNthByte(10, 0);
    f"{r1},{r2},{r3},{r4},{r5},{r6},{r7},{r8},{r9},{r10},{r11},{r12},{r13},{r14},{r15},{r16},{r17},{r18},{r19},{r20},{r20b},{r21},{r22},{r23},{r24},{r25}"
}

pub def main(): Void = {
    let b = bytesZeroed(140);
    for (i = 0) {
        if (i < 140) { bytesSet(b, i, 120); continue(i + 1) }
    };
    // Leading spaces & tabs (0..18)
    for (i = 0) {
        if (i < 17) { bytesSet(b, i, 32); continue(i + 1) }
    };
    bytesSet(b, 17, 9);
    bytesSet(b, 18, 9);
    // False-positive "aXXXb" at 20, quote at 35, backslash at 42, bit-63 "aZZZb" at 63
    bytesSet(b, 20, 97); bytesSet(b, 21, 88); bytesSet(b, 22, 88); bytesSet(b, 23, 88); bytesSet(b, 24, 98);
    bytesSet(b, 35, 34);
    bytesSet(b, 42, 92);
    bytesSet(b, 63, 97); bytesSet(b, 64, 90); bytesSet(b, 65, 90); bytesSet(b, 66, 90); bytesSet(b, 67, 98);
    // True match for "aQQQb" at 75 after bit-63 false positive at 63
    bytesSet(b, 75, 97); bytesSet(b, 76, 81); bytesSet(b, 77, 81); bytesSet(b, 78, 81); bytesSet(b, 79, 98);
    // High bytes at 70..71, newline at 100, CRLF at 138..139
    bytesSet(b, 70, 0x80);
    bytesSet(b, 71, 0xFF);
    bytesSet(b, 100, 10);
    bytesSet(b, 138, 13);
    bytesSet(b, 139, 10);

    let s = bytesToString(b);
    let ib = bytesToImm(b);
    let wsSet = byteSetFromStr(" \t\n\r");
    let hiSet = byteSetAdd(byteSetAdd(byteSetEmpty(), 0x80), 0xFF);
    let jsonStop = byteSetAdd(byteSetAdd(byteSetAddRange(byteSetEmpty(), 0, 31), 34), 92);

    let outS = runSuite(s, wsSet, hiSet, jsonStop);
    let outB = runSuite(b, wsSet, hiSet, jsonStop);
    let outI = runSuite(ib, wsSet, hiSet, jsonStop);
    if (outS != outB || outS != outI) panic(f"PARITY MISMATCH:\nS={outS}\nB={outB}\nI={outI}")
    else printLn(outS)
}
EOF

CC="$CC" "$ABS_SIDRA" build --no-project --contracts=check -O2 --runtime "$ABS_RT" -o "$TMP_DIR/test_portable$EXE_EXT" "$TMP_DIR/test_portable.sdr"
NAT_PORT="$("$TMP_DIR/test_portable$EXE_EXT")"

JS_WASM_STATUS="SKIP(no node)"
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA" build --no-project --contracts=check --target js -o "$TMP_DIR/test_portable_js.mjs" "$TMP_DIR/test_portable.sdr"
    JS_PORT="$(node "$TMP_DIR/test_portable_js.mjs")"
    assert_eq "js_parity" "$NAT_PORT" "$JS_PORT"

    "$ABS_SIDRA" build --no-project --contracts=check --target wasm-gc -o "$TMP_DIR/test_portable_gc.wasm" "$TMP_DIR/test_portable.sdr"
    WASM_PORT="$(node "$TMP_DIR/test_portable_gc.mjs")"
    assert_eq "wasmgc_parity" "$NAT_PORT" "$WASM_PORT"
    JS_WASM_STATUS="PASS"
fi

# ---------------------------------------------------------------------------
# 3. Cold Z3 verification (--check-wired) + 22 body-only negative mutants
# ---------------------------------------------------------------------------
VERIFY_STATUS="SKIP(SIDRA_SKIP_VERIFY=1)"
if [ "${SIDRA_SKIP_VERIFY:-0}" != "1" ]; then
    "$PYTHON" - "$ABS_SIDRA" "$ROOT_DIR" "$TMP_DIR" << 'PYEOF'
import json, pathlib, re, shutil, subprocess, sys

sidra, root_dir, tmp_dir = sys.argv[1], pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3])
z3_bin = shutil.which("z3")
if not z3_bin:
    print("FAIL: z3 not found on PATH", file=sys.stderr)
    sys.exit(1)

simd_src = (root_dir / "stdlib" / "std" / "simd.sdr").read_text(encoding="utf-8")

def extract_prod_fn(fn_name: str) -> str:
    marker = f"pub verified def {fn_name}("
    start = simd_src.index(marker)
    lines = simd_src[start:].splitlines()
    out = []
    for idx, line in enumerate(lines):
        if idx > 0 and line == "":
            break
        out.append(line)
    return "\n".join(out)

def make_mutant(fn_name: str, old_body: str, new_body: str, prefix: str = "") -> str:
    block = extract_prod_fn(fn_name)
    m_eq = re.search(r"\n[ \t]*= ", block)
    assert m_eq is not None, f"body separator not found in {fn_name}:\n{block}"
    eq_idx = m_eq.start()
    hdr, body = block[:eq_idx], block[eq_idx:]
    assert old_body in body, f"{old_body!r} not in {fn_name} body:\n{body}"
    mut_body = body.replace(old_body, new_body, 1)
    assert mut_body != body
    full = (prefix + "\n" if prefix else "") + hdr + mut_body
    return full.strip() + "\n"

# 1. Cold verify all 11 new kernels on std.simd with explicit --check-wired and 0-orphan assertion
new_fns = [
    "simdClampCursor",
    "simdForwardStep",
    "simdSelectFirst4x16",
    "simdSelectLast4x16",
    "simdDrainMask64Step",
    "simdRevStepBase",
    "simdThresholdClass",
    "simdNormalizeAny3",
    "simdMemmemPlan",
    "simdMemmemBlockValid",
    "simdMemmemBlockStep",
]
cmd = [sidra, "verify", "--no-cache", "--timeout", "15000", "--check-wired", "--allow-pub-unwired", "--json", "--solver", z3_bin]
for fn in new_fns:
    cmd += ["--fn", fn]
cmd.append("std.simd")
r = subprocess.run(cmd, capture_output=True, text=True)
assert r.returncode == 0, f"cold verify failed:\n{r.stdout}\n{r.stderr}"
d = json.loads(r.stdout)
assert d["ok"] and d["failed"] == 0 and d["unknown"] == 0 and d.get("orphans", 0) == 0, d

# 1b. Strict private-wiring probe: extract all 11 new kernels (demoted to private) together with
#     the exact production String host callers from stdlib/std/simd.sdr (using only public std.simd
#     APIs, zero internal __simd* primitives), then run --check-wired without --allow-pub-unwired
#     to prove all 11 kernels are genuinely reachable from production hosts (0 orphans) AND that
#     disconnecting a kernel call site is accurately caught as an orphan.
def extract_any_fn(fn_sig_prefix: str) -> str:
    start = simd_src.index(fn_sig_prefix)
    lines = simd_src[start:].splitlines()
    out = []
    for idx, line in enumerate(lines):
        if idx > 0 and line == "":
            break
        out.append(line)
    return "\n".join(out)

priv_header = (
    "use std.bits.{popCount, trailingZeros, leadingZeros}\n"
    "use std.bytes.bytesRangeValid\n"
    "use std.simd.{\n"
    "    U8x16, SimdByteSet, splat, bitmask, any, firstTrue, lastTrue,\n"
    "    simdLoadStr, simdPack4U16ToI64, simdBitmask64,\n"
    "    matchByteSet16, byteSetContains, (==~), (!=~), (<~), (>=~)\n"
    "}\n\n"
)
priv_kernels_src = "\n\n".join(
    extract_prod_fn(fn).replace(f"pub verified def {fn}(", f"verified def {fn}(", 1)
    for fn in new_fns
)
host_prefixes = [
    "pub def strFindByte(",
    "pub def strFindByteSet16(",
    "def strFindAny2Core(",
    "def strFindAny2(",
    "def strFindAny3(",
    "def strFindByteLt(",
    "def strFindByteGe(",
    "def strFindNotByte(",
    "def strFindNotByteSet16(",
    "def strFindByteRev(",
    "def strEqStrMiddle(",
    "def strFindBytes(",
]
hosts_src = "\n\n".join(extract_any_fn(pfx) for pfx in host_prefixes)
priv_main = (
    "\npub def main(s: String, bs: SimdByteSet): Int =\n"
    "    strFindByte(s, 0, 10) + strFindByteSet16(s, 0, bs)\n"
    "    + strFindAny2(s, 0, 34, 92) + strFindAny3(s, 0, 34, 92, 10)\n"
    "    + strFindByteLt(s, 0, 32) + strFindByteGe(s, 0, 128)\n"
    "    + strFindNotByte(s, 0, 32) + strFindNotByteSet16(s, 0, bs)\n"
    "    + strFindByteRev(s, 64, 10) + strFindBytes(s, 0, \"abcd\")\n"
)
priv_src = priv_header + priv_kernels_src + "\n\n" + hosts_src + "\n" + priv_main
priv_path = tmp_dir / "simd_priv_wiring.sdr"
priv_path.write_text(priv_src, encoding="utf-8")
r_priv = subprocess.run(
    [sidra, "verify", "--no-project", "--timeout", "15000", "--check-wired", "--json", "--solver", z3_bin, str(priv_path)],
    capture_output=True, text=True,
)
assert r_priv.returncode == 0, f"private wiring verify failed:\n{r_priv.stdout}\n{r_priv.stderr}"
d_priv = json.loads(r_priv.stdout)
assert d_priv["ok"] and d_priv["failed"] == 0 and d_priv["unknown"] == 0 and d_priv.get("orphans", -1) == 0, d_priv

orphan_src = priv_src.replace("simdDrainMask64Step(bits)", "(trailingZeros(bits), bits & (bits - 1))")
assert orphan_src != priv_src
orphan_path = tmp_dir / "simd_priv_orphan.sdr"
orphan_path.write_text(orphan_src, encoding="utf-8")
r_orph = subprocess.run(
    [sidra, "verify", "--no-project", "--timeout", "15000", "--check-wired", "--json", "--solver", z3_bin, str(orphan_path)],
    capture_output=True, text=True,
)
assert r_orph.returncode != 0, f"disconnected private kernel unexpectedly passed --check-wired:\n{r_orph.stdout}"
d_orph = json.loads(r_orph.stdout)
assert d_orph.get("orphans", 0) >= 1 and ("simdDrainMask64Step" in str(d_orph)), d_orph

# 2. 22 body-only negative mutants (exact production contract headers preserved)
p_first = "use std.bits.trailingZeros\nuse std.simd.simdPack4U16ToI64"
p_last = "use std.bits.leadingZeros\nuse std.simd.simdPack4U16ToI64"
p_drain = "use std.bits.{popCount, trailingZeros}"
p_plan = "use std.simd.simdClampCursor"
p_blk = "use std.bytes.bytesRangeValid"
p_mstep = "use std.bytes.bytesRangeValid\nuse std.simd.simdMemmemBlockValid"

mutants = [
    ("mut_clamp_neg", "simdClampCursor", make_mutant("simdClampCursor", "if (pos <= 0) 0", "if (pos <= 0) -1")),
    ("mut_clamp_hi", "simdClampCursor", make_mutant("simdClampCursor", "else if (pos >= len) len", "else if (pos > len) pos")),
    ("mut_fwd_step_skip65", "simdForwardStep", make_mutant("simdForwardStep", "(true, off + width)", "(true, off + width + 1)", p_blk)),
    ("mut_fwd_step_strict_lt", "simdForwardStep", make_mutant("simdForwardStep", "if (off <= len - width)", "if (off < len - width)", p_blk)),
    ("mut_sel_first_plus1", "simdSelectFirst4x16", make_mutant("simdSelectFirst4x16", "else trailingZeros(p64)", "else trailingZeros(p64) + 1", p_first)),
    ("mut_sel_first_zero", "simdSelectFirst4x16", make_mutant("simdSelectFirst4x16", "if (p64 == 0) -1", "if (p64 == 0) 0", p_first)),
    ("mut_sel_last_off1", "simdSelectLast4x16", make_mutant("simdSelectLast4x16", "63 - leadingZeros(p64)", "62 - leadingZeros(p64)", p_last)),
    ("mut_sel_last_tz", "simdSelectLast4x16", make_mutant("simdSelectLast4x16", "63 - leadingZeros(p64)", "trailingZeros(p64)", "use std.bits.{leadingZeros, trailingZeros}\nuse std.simd.simdPack4U16ToI64")),
    ("mut_drain64_zero_rem", "simdDrainMask64Step", make_mutant("simdDrainMask64Step", "bits & (bits - 1)", "0", p_drain)),
    ("mut_drain64_plus1", "simdDrainMask64Step", make_mutant("simdDrainMask64Step", "trailingZeros(bits)", "trailingZeros(bits) + 1", p_drain)),
    ("mut_rev_strict_gt", "simdRevStepBase", make_mutant("simdRevStepBase", "if (curEnd >= width)", "if (curEnd > width)")),
    ("mut_rev_plus1", "simdRevStepBase", make_mutant("simdRevStepBase", "(true, curEnd - width)", "(true, curEnd - width + 1)")),
    ("mut_thresh_zero", "simdThresholdClass", make_mutant("simdThresholdClass", "if (bound <= 0)", "if (bound < 0)")),
    ("mut_thresh_255", "simdThresholdClass", make_mutant("simdThresholdClass", "else if (bound > 255)", "else if (bound >= 255)")),
    ("mut_norm3_drop_b3", "simdNormalizeAny3", make_mutant("simdNormalizeAny3", "else if (d3) (2, b1, b3, 0)", "else if (d3) (1, b1, 0, 0)")),
    ("mut_norm3_no_dedup", "simdNormalizeAny3", make_mutant("simdNormalizeAny3", "let d2 = v2 && b2 != b1;", "let d2 = v2;")),
    ("mut_memmem_plan_oob", "simdMemmemPlan", make_mutant("simdMemmemPlan", "if (needleLen < 0 || start > hayLen)", "if (needleLen < 0)", p_plan)),
    ("mut_memmem_plan_shift0", "simdMemmemPlan", make_mutant("simdMemmemPlan", "(0, s0, s0)", "(0, hayLen, hayLen)", p_plan)),
    ("mut_memmem_plan_shift1", "simdMemmemPlan", make_mutant("simdMemmemPlan", "(1, s0, hayLen - 1)", "(1, hayLen - 1, hayLen - 1)", p_plan)),
    ("mut_memmem_plan_shift2", "simdMemmemPlan", make_mutant("simdMemmemPlan", "(2, s0, hayLen - needleLen)", "(2, hayLen - needleLen, hayLen - needleLen)", p_plan)),
    ("mut_memmem_blk_oob", "simdMemmemBlockValid", make_mutant("simdMemmemBlockValid", "(blockWidth - 1) <= (hayLen - needleLen) - off", "(blockWidth - 2) <= (hayLen - needleLen) - off", p_blk)),
    ("mut_memmem_step_skip", "simdMemmemBlockStep", make_mutant("simdMemmemBlockStep", "(true, off + blockWidth)", "(true, off + blockWidth + 1)", p_mstep)),
]

for mname, fn, src in mutants:
    p = tmp_dir / f"{mname}.sdr"
    p.write_text(src, encoding="utf-8")
    rm = subprocess.run([sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(p)], capture_output=True, text=True)
    assert rm.returncode != 0, f"Mutant {mname} unexpectedly verified:\n{rm.stdout}\n{rm.stderr}"
    dm = json.loads(rm.stdout)
    refuted = [o for o in dm.get("obligations", []) if o.get("fn") == fn and o.get("kind") == "ensures" and o.get("verdict") == "refuted"]
    assert refuted, f"Mutant {mname} did not refute ensures of {fn}: {dm}"

print(f"Z3_BYTE_SCAN_VERIFY_OK ({len(new_fns)} kernels, {len(mutants)} mutants refuted)")
PYEOF
    VERIFY_STATUS="PASS"
fi

echo "PASS [simd_byte_scan]: native=PASS js_wasmgc=$JS_WASM_STATUS verify=$VERIFY_STATUS"

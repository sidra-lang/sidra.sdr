#!/bin/sh
# Targeted end-to-end regression suite for `sys.fs.FileWriter` and `sys.mem`:
# 1. `sys.fs.FileWriter` (64 KiB buffered streaming, fsync, RC Drop auto flush/close, atomic rename,
#    exact/cross-boundary/direct writes, `fileWriterLastWriteAccepted`, `sys.mem` probes)
# 2. POSIX `RLIMIT_FSIZE=3` short-write failure + exact accepted progress + suffix retention + lossless retry
#    (exact-fill auto-flush, direct 65,536 B write, direct String write, direct pre-flush, cross-boundary,
#    zero-byte direct write, and short-write close)
# 3. Darwin Apple `TASK_VM_INFO` / `MACH_TASK_BASIC_INFO` fault-injection tests (verifying `processPhysicalBytes`
#    returns `None` on `KERN_FAILURE` or `count < TASK_VM_INFO_REV1_COUNT` without substituting RSS,
#    distinguishes `Some(0)`, and saturates `UINT64_MAX`)
# 4. Cold Z3 verification + negative kernel & protocol transition mutants

set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
CC="${CC:-clang}"
PYTHON="${PYTHON:-python3}"

UNAME_S="$(uname -s)"
case "$UNAME_S" in
    MINGW*|MSYS*|CYGWIN*|Windows_NT) EXE_EXT=".exe"; IS_WIN=1; IS_DARWIN=0 ;;
    Darwin) EXE_EXT=""; IS_WIN=0; IS_DARWIN=1 ;;
    *) EXE_EXT=""; IS_WIN=0; IS_DARWIN=0 ;;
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

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_fw_sys_mem.XXXXXX")"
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
# 1. FileWriter + sys.mem runtime & property suite
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/test_fw_mem.sdr" << 'EOF'
use sys.fs.{
    writeFile, writeFileBytes, readFile, readFileBytes, removeFile, renameFile,
    withMmap, mmapBytes,
    FileWriter, fileWriterOpen, fileWriterOpenMode, fileWriterOpenNew,
    fileWriterWriteBytes, fileWriterWriteSlice, fileWriterWriteImmBytes, fileWriterWriteImmSlice,
    fileWriterWriteMmap, fileWriterWriteStr, fileWriterWriteStrSlice,
    fileWriterFlush, fileWriterSync, fileWriterClose, fileWriterBuffered,
    fileWriterLastWriteAccepted, fileWriterIsClosed
}
use sys.mem.{processPhysicalBytes, processResidentBytes, pageSize}
use sys.rc.{externalLiveBytes, trim}
use sys.env.{getEnv}
use std.bytes.{
    Bytes, ImmBytes, bytesNew, bytesZeroed, bytesLen, bytesGet, bytesSet,
    bytesPushByte, bytesPushStr, bytesPushBytes, bytesPushSlice,
    immBytesLen, immBytesSlice
}
use std.sha256.{sha256HexBytes, sha256HexImmBytes}

def makePatternBytes(n: Int): Bytes = {
    let b = bytesZeroed(n);
    for (i = 0) {
        if (i < n) {
            let v =
                if (i % 29 == 0) 10
                else if (i % 37 == 0) 0
                else if (i % 19 == 0) 123
                else if (i % 23 == 0) 58
                else if (i % 11 == 0) 32
                else 97 + (i % 26);
            bytesSet(b, i, v);
            continue(i + 1)
        }
    };
    b
}

def dropAutoFlushPass(path: String, payload: String): Bool =
    match fileWriterOpen(path) {
        Err(_) -> false,
        Ok(w) -> match fileWriterWriteStr(w, payload) {
            Err(_) -> false,
            Ok(()) ->
                fileWriterBuffered(w) == strLen(payload)
                && fileWriterLastWriteAccepted(w) == strLen(payload)
                && !fileWriterIsClosed(w),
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
    let okDropZeroLeak = testFileWriterDropReclaim(p2);

    // 1. Buffering, exact 64KiB boundaries, large direct-write, flush, sync, idempotent close,
    //    fileWriterLastWriteAccepted tracking, and write-after-close rejection
    let big = makePatternBytes(200000);
    let exact64k = makePatternBytes(65536);
    let small = bytesNew();
    bytesPushStr(small, "hdr:");
    bytesPushByte(small, 0);
    bytesPushStr(small, ":end");

    let ok1 = match fileWriterOpen(p1) {
        Err(_) -> false,
        Ok(w) -> {
            let a0 = fileWriterLastWriteAccepted(w);
            let r1 = fileWriterWriteBytes(w, small);
            let b1 = fileWriterBuffered(w);
            let a1 = fileWriterLastWriteAccepted(w);
            // Invalid slice bounds rejected cleanly and reset lastWriteAccepted to 0
            let bad1 = match fileWriterWriteSlice(w, small, -1, 1) { Err(_) -> fileWriterLastWriteAccepted(w) == 0, Ok(()) -> false };
            let bad2 = match fileWriterWriteSlice(w, small, 5, 10) { Err(_) -> fileWriterLastWriteAccepted(w) == 0, Ok(()) -> false };
            let bad3 = match fileWriterWriteStrSlice(w, "abc", 2, 2) { Err(_) -> fileWriterLastWriteAccepted(w) == 0, Ok(()) -> false };
            // Flush drains staging buffer
            let rf = fileWriterFlush(w);
            let b2 = fileWriterBuffered(w);
            // Write exact 64KiB + 3-byte string slice + 150KiB large direct write
            let r2 = fileWriterWriteBytes(w, exact64k);
            let a2 = fileWriterLastWriteAccepted(w);
            let r3 = fileWriterWriteStrSlice(w, "X_mid_Y", 2, 3);
            let b3 = fileWriterBuffered(w);
            let a3 = fileWriterLastWriteAccepted(w);
            let r4 = fileWriterWriteSlice(w, big, 1000, 150000);
            let b4 = fileWriterBuffered(w);
            let a4 = fileWriterLastWriteAccepted(w);
            let rs = fileWriterSync(w);
            let rc1 = fileWriterClose(w);
            let aClosed = fileWriterLastWriteAccepted(w);
            let rc2 = fileWriterClose(w); // idempotent close
            let closedFlag = fileWriterIsClosed(w);
            // Write (including 0-byte), flush, sync after close must fail
            let postW0 = match fileWriterWriteStr(w, "") { Err(_) -> fileWriterLastWriteAccepted(w) == 0, Ok(()) -> false };
            let postW1 = match fileWriterWriteStr(w, "z") { Err(_) -> fileWriterLastWriteAccepted(w) == 0, Ok(()) -> false };
            let postF = match fileWriterFlush(w) { Err(_) -> true, Ok(()) -> false };
            let postS = match fileWriterSync(w) { Err(_) -> true, Ok(()) -> false };
            match (r1, rf, r2, r3, r4, rs, rc1, rc2) {
                (Ok(()), Ok(()), Ok(()), Ok(()), Ok(()), Ok(()), Ok(()), Ok(())) ->
                    a0 == 0 && b1 == bytesLen(small) && a1 == bytesLen(small)
                    && b2 == 0 && a2 == 65536 && b3 == 3 && a3 == 3 && b4 == 0 && a4 == 150000
                    && aClosed == 0 && bad1 && bad2 && bad3 && closedFlag && postW0 && postW1 && postF && postS,
                _ -> false,
            }
        },
    };
    let ok1Content = match readFileBytes(p1) {
        Err(_) -> false,
        Ok(got) -> {
            let exp = bytesNew();
            bytesPushBytes(exp, small);
            bytesPushBytes(exp, exact64k);
            bytesPushStr(exp, "mid");
            bytesPushSlice(exp, big, 1000, 150000);
            bytesLen(got) == bytesLen(exp) && sha256HexBytes(got) == sha256HexBytes(exp)
        },
    };

    // 2. fileWriterOpenNew exclusive creation & mode validation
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

    // 3. Zero-bloat streaming atomic save: mmapBytes + local Mmap -> FileWriter -> sync -> close -> renameFile
    let okWriteSrc = match writeFileBytes(pSrc, big) { Ok(()) -> true, Err(_) -> false };
    let okAtomic = match mmapBytes(pSrc) {
        Err(_) -> false,
        Ok(mm) -> {
            let sub = immBytesSlice(mm, 100, 120100);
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
                    bytesPushSlice(exp, big, 100, 50000);
                    bytesPushStr(exp, "\n--PATCH--\n");
                    bytesPushSlice(exp, big, 50100, 70000);
                    bytesPushSlice(exp, big, 0, 256);
                    immBytesLen(dstMm) == bytesLen(exp) && sha256HexImmBytes(dstMm) == sha256HexBytes(exp)
                },
            }
        },
    };

    // 4. Consecutive small writes: exact 64 KiB (65535 + 1), crossing +1 (65535 + 2), mid-buffer crossing (40000 + 30000)
    let pCross1 = tmpDir + "/fw_cross_exact.bin";
    let pCross2 = tmpDir + "/fw_cross_plus1.bin";
    let pCross3 = tmpDir + "/fw_cross_mid.bin";
    let buf65535 = makePatternBytes(65535);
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
            bytesPushBytes(exp, buf65535);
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
            bytesPushBytes(exp, buf65535);
            bytesPushStr(exp, "ab");
            bytesLen(got) == 65537 && bytesGet(got, 65535) == 97 && bytesGet(got, 65536) == 98
                && sha256HexBytes(got) == sha256HexBytes(exp)
        },
    };
    let buf40k = makePatternBytes(40000);
    let buf30k = makePatternBytes(30000);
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
            bytesPushBytes(exp, buf40k);
            bytesPushBytes(exp, buf30k);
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
    let okMem = testSysMem();
    if (okFw && okMem) {
        printLn("FW_SYS_MEM_OK")
    } else {
        printLn(f"FW_SYS_MEM_FAIL fw={okFw} mem={okMem}")
    }
}
EOF

"$ABS_SIDRA" --contracts=check --runtime "$ABS_RT" -O2 -o "$TMP_DIR/test_fw_mem$EXE_EXT" "$TMP_DIR/test_fw_mem.sdr"
assert_eq "fw_sys_mem_native" "FW_SYS_MEM_OK" "$(SIDRA_TEST_TMP="$TMP_DIR" "$TMP_DIR/test_fw_mem$EXE_EXT")"

# ---------------------------------------------------------------------------
# 2. POSIX RLIMIT_FSIZE=3 short-write failure + progress + lossless retry suite
#    Note: POSIX delivers SIGXFSZ (default action: terminate process) when a
#    write exceeds RLIMIT_FSIZE. Recovery from EFBIG requires the process to
#    ignore/handle SIGXFSZ so write(2) returns -1/EFBIG rather than exiting.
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
    fileWriterOpen, fileWriterWriteBytes, fileWriterWriteSlice,
    fileWriterWriteStr, fileWriterWriteStrSlice, fileWriterFlush,
    fileWriterSync, fileWriterClose, fileWriterBuffered,
    fileWriterLastWriteAccepted, fileWriterIsClosed,
    readFile, readFileBytes, removeFile
}
use std.bytes.{Bytes, bytesNew, bytesZeroed, bytesSet, bytesLen, bytesPushBytes, bytesToString}
use std.sha256.sha256HexBytes

extern "test_set_fsize_limit" def c_set_fsize_limit(limit: Int): Int32

def makeBytes(n: Int, seed: Int): Bytes = {
    let b = bytesZeroed(n);
    for (i = 0) {
        if (i < n) {
            bytesSet(b, i, 65 + ((i * 31 + seed) % 26));
            continue(i + 1)
        }
    };
    b
}

def main(): Void = {
    let basePath = match getEnv("SIDRA_SW_FILE") {
        Some(v) -> v,
        None -> "/tmp/sidra_sw_test.bin",
    };

    // Case 1 (act 2 exact fill): 65535 + 1 under RLIMIT_FSIZE=3 -> 3B persisted, 65533B retained, accepted=1
    let p1 = basePath + ".exact";
    let payload65535 = makeBytes(65535, 7);
    let exp65536 = bytesNew();
    bytesPushBytes(exp65536, payload65535);
    std.bytes.bytesPushStr(exp65536, "Q");
    let ok1 = match fileWriterOpen(p1) {
        Err(_) -> false,
        Ok(w) -> {
            let r1 = fileWriterWriteBytes(w, payload65535);
            let b1 = fileWriterBuffered(w);
            let limOk = c_set_fsize_limit(3) == 0i32;
            let r2Err = match fileWriterWriteStr(w, "Q") { Err(_) -> true, Ok(()) -> false };
            let bShort = fileWriterBuffered(w);
            let accShort = fileWriterLastWriteAccepted(w);
            let unlimOk = c_set_fsize_limit(-1) == 0i32;
            let rf = fileWriterFlush(w);
            let bRetry = fileWriterBuffered(w);
            let rs = fileWriterSync(w);
            let rc = fileWriterClose(w);
            match (r1, rf, rs, rc) {
                (Ok(()), Ok(()), Ok(()), Ok(())) ->
                    b1 == 65535 && limOk && r2Err && bShort == 65533 && accShort == 1 && unlimOk && bRetry == 0,
                _ -> false,
            }
        },
    };
    let ok1Content = match readFileBytes(p1) {
        Ok(got) -> bytesLen(got) == 65536 && sha256HexBytes(got) == sha256HexBytes(exp65536),
        Err(_) -> false,
    };
    let _ = removeFile(p1);

    // Case 2 (close short flush): 6B "abcdef" under RLIMIT_FSIZE=3 -> close Err, closed=true, buffered=0, disk="abc"
    let p2 = basePath + ".close_short";
    let ok2 = match fileWriterOpen(p2) {
        Err(_) -> false,
        Ok(w) -> {
            let w6 = fileWriterWriteStr(w, "abcdef");
            let b6 = fileWriterBuffered(w);
            let limOk = c_set_fsize_limit(3) == 0i32;
            let c1Err = match fileWriterClose(w) { Err(_) -> true, Ok(()) -> false };
            let closedNow = fileWriterIsClosed(w);
            let bAfterClose = fileWriterBuffered(w);
            let aAfterClose = fileWriterLastWriteAccepted(w);
            let unlimOk = c_set_fsize_limit(-1) == 0i32;
            let flushErr = match fileWriterFlush(w) { Err(_) -> true, Ok(()) -> false };
            let c2Ok = match fileWriterClose(w) { Ok(()) -> true, Err(_) -> false };
            match w6 {
                Ok(()) ->
                    b6 == 6 && limOk && c1Err && closedNow && bAfterClose == 0 && aAfterClose == 0
                    && unlimOk && flushErr && c2Ok,
                Err(_) -> false,
            }
        },
    };
    let ok2Content = match readFile(p2) {
        Ok(s) -> s == "abc",
        Err(_) -> false,
    };
    let _ = removeFile(p2);

    // Case 3 (act 3 direct write 65,536 B under RLIMIT_FSIZE=3):
    //   Must return Err, buffered == 0, lastWriteAccepted == 3!
    //   Resuming from off + 3 for 65533 B must produce exact 65,536 B with zero duplication.
    let p3 = basePath + ".direct64k";
    let direct64k = makeBytes(65536, 13);
    let ok3 = match fileWriterOpen(p3) {
        Err(_) -> false,
        Ok(w) -> {
            let limOk = c_set_fsize_limit(3) == 0i32;
            let wErr = match fileWriterWriteBytes(w, direct64k) { Err(_) -> true, Ok(()) -> false };
            let bAfter = fileWriterBuffered(w);
            let acc = fileWriterLastWriteAccepted(w);
            let unlimOk = c_set_fsize_limit(-1) == 0i32;
            let rResume = fileWriterWriteSlice(w, direct64k, acc, 65536 - acc);
            let acc2 = fileWriterLastWriteAccepted(w);
            let rs = fileWriterSync(w);
            let rc = fileWriterClose(w);
            match (rResume, rs, rc) {
                (Ok(()), Ok(()), Ok(())) ->
                    limOk && wErr && bAfter == 0 && acc == 3 && unlimOk && acc2 == 65533,
                _ -> false,
            }
        },
    };
    let ok3Content = match readFileBytes(p3) {
        Ok(got) -> bytesLen(got) == 65536 && sha256HexBytes(got) == sha256HexBytes(direct64k),
        Err(_) -> false,
    };
    let _ = removeFile(p3);

    // Case 4 (act 3 String direct write 65,536 B under RLIMIT_FSIZE=3):
    let p4 = basePath + ".direct_str";
    let directStr = bytesToString(direct64k);
    let ok4 = match fileWriterOpen(p4) {
        Err(_) -> false,
        Ok(w) -> {
            let limOk = c_set_fsize_limit(3) == 0i32;
            let wErr = match fileWriterWriteStr(w, directStr) { Err(_) -> true, Ok(()) -> false };
            let bAfter = fileWriterBuffered(w);
            let acc = fileWriterLastWriteAccepted(w);
            let unlimOk = c_set_fsize_limit(-1) == 0i32;
            let rResume = fileWriterWriteStrSlice(w, directStr, acc, 65536 - acc);
            let acc2 = fileWriterLastWriteAccepted(w);
            let rs = fileWriterSync(w);
            let rc = fileWriterClose(w);
            match (rResume, rs, rc) {
                (Ok(()), Ok(()), Ok(())) ->
                    limOk && wErr && bAfter == 0 && acc == 3 && unlimOk && acc2 == 65533,
                _ -> false,
            }
        },
    };
    let ok4Content = match readFileBytes(p4) {
        Ok(got) -> bytesLen(got) == 65536 && sha256HexBytes(got) == sha256HexBytes(direct64k),
        Err(_) -> false,
    };
    let _ = removeFile(p4);

    // Case 5 (act 3 pre-flush fail): 100B buffered + 65,537B direct write under RLIMIT_FSIZE=3
    //   Pre-flush persists 3B of the 100B, retains 97B, accepts 0B of the 65,537B request.
    let p5 = basePath + ".direct_preflush";
    let pre100 = makeBytes(100, 3);
    let big65537 = makeBytes(65537, 19);
    let exp5 = bytesNew();
    bytesPushBytes(exp5, pre100);
    bytesPushBytes(exp5, big65537);
    let ok5 = match fileWriterOpen(p5) {
        Err(_) -> false,
        Ok(w) -> {
            let rPre = fileWriterWriteBytes(w, pre100);
            let limOk = c_set_fsize_limit(3) == 0i32;
            let wErr = match fileWriterWriteBytes(w, big65537) { Err(_) -> true, Ok(()) -> false };
            let bAfter = fileWriterBuffered(w);
            let acc = fileWriterLastWriteAccepted(w);
            let unlimOk = c_set_fsize_limit(-1) == 0i32;
            let rf = fileWriterFlush(w);
            let rResume = fileWriterWriteSlice(w, big65537, acc, 65537 - acc);
            let rs = fileWriterSync(w);
            let rc = fileWriterClose(w);
            match (rPre, rf, rResume, rs, rc) {
                (Ok(()), Ok(()), Ok(()), Ok(()), Ok(())) ->
                    limOk && wErr && bAfter == 97 && acc == 0 && unlimOk,
                _ -> false,
            }
        },
    };
    let ok5Content = match readFileBytes(p5) {
        Ok(got) -> bytesLen(got) == 65637 && sha256HexBytes(got) == sha256HexBytes(exp5),
        Err(_) -> false,
    };
    let _ = removeFile(p5);

    // Case 6 (act 4 cross-boundary fail): 40000B buffered + 30000B write under RLIMIT_FSIZE=3
    //   fillLen=25536 copied, flush writes 3B, retains 65533B, lastWriteAccepted=25536;
    //   flush + resume remaining 4464B produces exact 70000B.
    let p6 = basePath + ".cross_fail";
    let b40k = makeBytes(40000, 5);
    let b30k = makeBytes(30000, 11);
    let exp6 = bytesNew();
    bytesPushBytes(exp6, b40k);
    bytesPushBytes(exp6, b30k);
    let ok6 = match fileWriterOpen(p6) {
        Err(_) -> false,
        Ok(w) -> {
            let r1 = fileWriterWriteBytes(w, b40k);
            let limOk = c_set_fsize_limit(3) == 0i32;
            let wErr = match fileWriterWriteBytes(w, b30k) { Err(_) -> true, Ok(()) -> false };
            let bAfter = fileWriterBuffered(w);
            let acc = fileWriterLastWriteAccepted(w);
            let unlimOk = c_set_fsize_limit(-1) == 0i32;
            let rf = fileWriterFlush(w);
            let rResume = fileWriterWriteSlice(w, b30k, acc, 30000 - acc);
            let bTail = fileWriterBuffered(w);
            let rs = fileWriterSync(w);
            let rc = fileWriterClose(w);
            match (r1, rf, rResume, rs, rc) {
                (Ok(()), Ok(()), Ok(()), Ok(()), Ok(())) ->
                    limOk && wErr && bAfter == 65533 && acc == 25536 && unlimOk && bTail == 4464,
                _ -> false,
            }
        },
    };
    let ok6Content = match readFileBytes(p6) {
        Ok(got) -> bytesLen(got) == 70000 && sha256HexBytes(got) == sha256HexBytes(exp6),
        Err(_) -> false,
    };
    let _ = removeFile(p6);

    // Case 7 (act 3 zero-progress direct fail): RLIMIT_FSIZE=0 -> accepted=0, buffered=0, full resume succeeds
    let p7 = basePath + ".direct_zero";
    let ok7 = match fileWriterOpen(p7) {
        Err(_) -> false,
        Ok(w) -> {
            let limOk = c_set_fsize_limit(0) == 0i32;
            let wErr = match fileWriterWriteBytes(w, direct64k) { Err(_) -> true, Ok(()) -> false };
            let bAfter = fileWriterBuffered(w);
            let acc = fileWriterLastWriteAccepted(w);
            let unlimOk = c_set_fsize_limit(-1) == 0i32;
            let rResume = fileWriterWriteSlice(w, direct64k, acc, 65536 - acc);
            let rs = fileWriterSync(w);
            let rc = fileWriterClose(w);
            match (rResume, rs, rc) {
                (Ok(()), Ok(()), Ok(())) ->
                    limOk && wErr && bAfter == 0 && acc == 0 && unlimOk,
                _ -> false,
            }
        },
    };
    let ok7Content = match readFileBytes(p7) {
        Ok(got) -> bytesLen(got) == 65536 && sha256HexBytes(got) == sha256HexBytes(direct64k),
        Err(_) -> false,
    };
    let _ = removeFile(p7);

    if (ok1 && ok1Content && ok2 && ok2Content && ok3 && ok3Content && ok4 && ok4Content
        && ok5 && ok5Content && ok6 && ok6Content && ok7 && ok7Content) {
        printLn("SHORT_WRITE_RETRY_OK")
    } else {
        printLn(f"SHORT_WRITE_RETRY_FAIL c1={ok1},{ok1Content} c2={ok2},{ok2Content} c3={ok3},{ok3Content} c4={ok4},{ok4Content} c5={ok5},{ok5Content} c6={ok6},{ok6Content} c7={ok7},{ok7Content}")
    }
}
EOF
    (cd "$SW_PROJ" && "$ABS_SIDRA" build --contracts=check --no-cache --runtime "$ABS_RT" -o "$TMP_DIR/fw_short_write$EXE_EXT")
    assert_eq "fw_short_write_retry" "SHORT_WRITE_RETRY_OK" "$(SIDRA_SW_FILE="$TMP_DIR/sw_target.bin" "$TMP_DIR/fw_short_write$EXE_EXT")"

    # 2b. POSIX fileWriterOpenMode & fileWriterOpenNew deterministic error-stub & concurrent-publish tests:
    #     - When fchmod returns EPERM on an existing regular file, fileWriterOpenMode returns Err
    #       AND preserves original file bytes untouched (no truncation before fchmod).
    #     - When fchmod returns EPERM on fileWriterOpenNew (uncontended), returns Err with no target
    #       and no leftover private temp file in the directory.
    #     - When a concurrent writer publishes a 13 B file ("OTHER-PUBLISH") via rename at the target
    #       path while fileWriterOpenNew is inside fchmod (both when fchmod returns EPERM and when
    #       fchmod succeeds and link(2) observes EEXIST), fileWriterOpenNew returns Err AND preserves
    #       the 13 B published file untouched with zero leftover temp files.
    #     - When fchmod succeeds and ftruncate returns EIO on fileWriterOpenMode, Err is returned
    #       with original bytes intact; when both succeed, existing file is truncated cleanly.
    FCHMOD_PROJ="$TMP_DIR/fw_fchmod_fault_proj"
    mkdir -p "$FCHMOD_PROJ/src"
    cat > "$FCHMOD_PROJ/sidra.toml" << 'EOF'
name = "fw_fchmod_fault_proj"
version = "0.1.0"

[target.native]
c_sources = ["fchmod_fault.c"]
EOF
    cat > "$FCHMOD_PROJ/fchmod_fault.c" << 'EOF'
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

typedef int (*real_fchmod_fn)(int, mode_t);
typedef int (*real_ftruncate_fn)(int, off_t);
typedef int (*real_linkat_fn)(int, const char *, int, const char *, int);
typedef int (*real_unlinkat_fn)(int, const char *, int);

static int32_t g_fail_fchmod = 0;
static int32_t g_fail_ftruncate = 0;
static int32_t g_publish_on_fchmod = 0;
static char g_publish_src[1024];
static char g_publish_dst[1024];
static int32_t g_rename_dir_before_linkat = 0;
static int32_t g_rename_dir_after_linkat = 0;
static char g_dir_old[1024];
static char g_dir_new[1024];
static int32_t g_unlinkat_eintr_once = 0;
static int32_t g_unlinkat_fail_always = 0;

void test_set_open_mode_fault(int32_t fail_fchmod, int32_t fail_ftruncate) {
    g_fail_fchmod = fail_fchmod;
    g_fail_ftruncate = fail_ftruncate;
    g_publish_on_fchmod = 0;
    g_rename_dir_before_linkat = 0;
    g_rename_dir_after_linkat = 0;
    g_unlinkat_eintr_once = 0;
    g_unlinkat_fail_always = 0;
}

void test_set_concurrent_publish_on_fchmod(
    const char *src_path,
    const char *dst_path,
    int32_t fail_fchmod
) {
    test_set_open_mode_fault(fail_fchmod, 0);
    g_publish_on_fchmod = 1;
    snprintf(g_publish_src, sizeof(g_publish_src), "%s", src_path != NULL ? src_path : "");
    snprintf(g_publish_dst, sizeof(g_publish_dst), "%s", dst_path != NULL ? dst_path : "");
}

void test_set_dir_rename_on_linkat(
    const char *old_dir,
    const char *new_dir,
    int32_t before_linkat,
    int32_t after_linkat
) {
    test_set_open_mode_fault(0, 0);
    g_rename_dir_before_linkat = before_linkat;
    g_rename_dir_after_linkat = after_linkat;
    snprintf(g_dir_old, sizeof(g_dir_old), "%s", old_dir != NULL ? old_dir : "");
    snprintf(g_dir_new, sizeof(g_dir_new), "%s", new_dir != NULL ? new_dir : "");
}

void test_set_unlinkat_fault(int32_t eintr_once, int32_t fail_always) {
    test_set_open_mode_fault(0, 0);
    g_unlinkat_eintr_once = eintr_once;
    g_unlinkat_fail_always = fail_always;
}

int64_t test_file_nlink(const char *path) {
    struct stat st;
    if (lstat(path, &st) != 0) return -1;
    return (int64_t)st.st_nlink;
}

int fchmod(int fd, mode_t mode) {
    if (g_publish_on_fchmod != 0) {
        g_publish_on_fchmod = 0;
        (void)rename(g_publish_src, g_publish_dst);
    }
    if (g_fail_fchmod != 0) {
        errno = EPERM;
        return -1;
    }
    real_fchmod_fn real_fn = (real_fchmod_fn)dlsym(RTLD_NEXT, "fchmod");
    return real_fn(fd, mode);
}

int ftruncate(int fd, off_t length) {
    if (g_fail_ftruncate != 0) {
        errno = EIO;
        return -1;
    }
    real_ftruncate_fn real_fn = (real_ftruncate_fn)dlsym(RTLD_NEXT, "ftruncate");
    return real_fn(fd, length);
}

int linkat(int olddirfd, const char *oldpath, int newdirfd, const char *newpath, int flags) {
    if (g_rename_dir_before_linkat != 0) {
        g_rename_dir_before_linkat = 0;
        (void)rename(g_dir_old, g_dir_new);
    }
    real_linkat_fn real_fn = (real_linkat_fn)dlsym(RTLD_NEXT, "linkat");
    int rc = real_fn(olddirfd, oldpath, newdirfd, newpath, flags);
    if (g_rename_dir_after_linkat != 0) {
        g_rename_dir_after_linkat = 0;
        (void)rename(g_dir_old, g_dir_new);
    }
    return rc;
}

int unlinkat(int dirfd, const char *pathname, int flags) {
    if (g_unlinkat_fail_always != 0) {
        errno = EIO;
        return -1;
    }
    if (g_unlinkat_eintr_once != 0) {
        g_unlinkat_eintr_once = 0;
        errno = EINTR;
        return -1;
    }
    real_unlinkat_fn real_fn = (real_unlinkat_fn)dlsym(RTLD_NEXT, "unlinkat");
    return real_fn(dirfd, pathname, flags);
}
EOF
    cat > "$FCHMOD_PROJ/src/main.sdr" << 'EOF'
use sys.env.getEnv
use sys.fs.{
    writeFile, readFile, readDir, mkdirAll, fileExists, removeFile, removeDirAll,
    fileWriterOpen, fileWriterOpenMode, fileWriterOpenNew,
    fileWriterWriteStr, fileWriterClose
}
use std.str.strStartsWith

extern "test_set_open_mode_fault" def c_set_open_mode_fault(failFchmod: Int32, failFtrunc: Int32): Void
extern "test_set_concurrent_publish_on_fchmod" def c_set_concurrent_publish(src: String, dst: String, failFchmod: Int32): Void
extern "test_set_dir_rename_on_linkat" def c_set_dir_rename_on_linkat(oldDir: String, newDir: String, beforeLink: Int32, afterLink: Int32): Void
extern "test_set_unlinkat_fault" def c_set_unlinkat_fault(eintrOnce: Int32, failAlways: Int32): Void
extern "test_file_nlink" def c_file_nlink(path: String): Int

def countPrivateTemps(dir: String): Int =
    match readDir(dir) {
        Err(_) -> -1,
        Ok(entries) -> {
            let n = cell 0;
            for name in entries {
                if (strStartsWith(name, ".sdr_fw_new.")) n <- @n + 1 else ()
            };
            @n
        },
    }

def main(): Void = {
    let root = match getEnv("SIDRA_FCHMOD_TMP") {
        Some(d) -> d,
        None -> "/tmp",
    };
    let dir = root + "/open_order_sub";
    let _ = removeDirAll(dir);
    let _ = mkdirAll(dir);

    let pExist = dir + "/existing_mode.txt";
    let pNew = dir + "/new_excl_mode.txt";
    let pRace1 = dir + "/race_eperm.txt";
    let pRace1Src = dir + "/race_eperm.peer";
    let pRace2 = dir + "/race_eexist.txt";
    let pRace2Src = dir + "/race_eexist.peer";
    let orig = "PRESERVED_ORIGINAL_CONTENT_2026";
    let peerPayload = "OTHER-PUBLISH"; // exact 13 bytes
    let okSeed = match writeFile(pExist, orig) { Ok(()) -> true, Err(_) -> false };

    // 1. fchmod returns EPERM -> fileWriterOpenMode returns Err AND original bytes are preserved
    c_set_open_mode_fault(1i32, 0i32);
    let okErr1 = match fileWriterOpenMode(pExist, 0o640) { Err(_) -> true, Ok(_) -> false };
    let okKeep1 = match readFile(pExist) { Ok(s) -> s == orig, Err(_) -> false };

    // 2. Uncontended fchmod EPERM on fileWriterOpenNew -> returns Err, target absent, zero leaked temp files
    let _ = removeFile(pNew);
    let okErrExcl = match fileWriterOpenNew(pNew, 0o640) { Err(_) -> true, Ok(_) -> false };
    let okAbsent = !fileExists(pNew);
    let okNoTmp2 = countPrivateTemps(dir) == 0;

    // 3. Concurrent rename publishes 13 B peer file B at target during fileWriterOpenNew's fchmod,
    //    and fchmod returns EPERM -> open returns Err, target B (13 B) stays intact, zero temp files left
    let okPeer1Seed = match writeFile(pRace1Src, peerPayload) { Ok(()) -> true, Err(_) -> false };
    c_set_concurrent_publish(pRace1Src, pRace1, 1i32);
    let okRace1Err = match fileWriterOpenNew(pRace1, 0o640) { Err(_) -> true, Ok(_) -> false };
    let okRace1Intact = match readFile(pRace1) { Ok(s) -> s == peerPayload && strLen(s) == 13, Err(_) -> false };
    let okNoTmp3 = countPrivateTemps(dir) == 0;

    // 4. Concurrent rename publishes 13 B peer file B during fchmod, and fchmod succeeds ->
    //    atomic linkat(dirfd, tmp, dirfd, base, 0) fails with EEXIST -> Err, B intact, zero temp files
    let okPeer2Seed = match writeFile(pRace2Src, peerPayload) { Ok(()) -> true, Err(_) -> false };
    c_set_concurrent_publish(pRace2Src, pRace2, 0i32);
    let okRace2Err = match fileWriterOpenNew(pRace2, 0o640) { Err(_) -> true, Ok(_) -> false };
    let okRace2Intact = match readFile(pRace2) { Ok(s) -> s == peerPayload && strLen(s) == 13, Err(_) -> false };
    let okNoTmp4 = countPrivateTemps(dir) == 0;

    // 5. fchmod succeeds but ftruncate returns EIO -> fileWriterOpenMode returns Err AND original bytes preserved
    c_set_open_mode_fault(0i32, 1i32);
    let okErr2 = match fileWriterOpenMode(pExist, 0o640) { Err(_) -> true, Ok(_) -> false };
    let okKeep2 = match readFile(pExist) { Ok(s) -> s == orig, Err(_) -> false };

    // 6. Both fchmod and ftruncate succeed -> existing longer content is truncated and replaced by "SHORT"
    c_set_open_mode_fault(0i32, 0i32);
    let okReplace = match fileWriterOpenMode(pExist, 0o640) {
        Err(_) -> false,
        Ok(w) -> match (fileWriterWriteStr(w, "SHORT"), fileWriterClose(w)) {
            (Ok(()), Ok(())) -> true,
            _ -> false,
        },
    };
    let okNewContent = match readFile(pExist) { Ok(s) -> s == "SHORT", Err(_) -> false };

    // 7. Uncontended fileWriterOpenNew with explicit mode succeeds cleanly with nlink == 1 and zero temp files
    let okExclCreate = match fileWriterOpenNew(pNew, 0o640) {
        Err(_) -> false,
        Ok(w) -> match (fileWriterWriteStr(w, "FRESH"), fileWriterClose(w)) {
            (Ok(()), Ok(())) -> true,
            _ -> false,
        },
    };
    let okExclRead = match readFile(pNew) { Ok(s) -> s == "FRESH", Err(_) -> false };
    let okNoTmp7 = countPrivateTemps(dir) == 0 && c_file_nlink(pNew) == 1;

    // 8. Concurrent parent-directory rename BEFORE linkat -> dirfd keeps linkat & unlinkat on the same
    //    directory inode: file published inside renamed dir with nlink == 1 and zero leftover temp files
    let dBeforeOld = root + "/dir_before_old";
    let dBeforeNew = root + "/dir_before_new";
    let _ = removeDirAll(dBeforeOld);
    let _ = removeDirAll(dBeforeNew);
    let _ = mkdirAll(dBeforeOld);
    c_set_dir_rename_on_linkat(dBeforeOld, dBeforeNew, 1i32, 0i32);
    let okDirBefore = match fileWriterOpenNew(dBeforeOld + "/target.txt", 0o640) {
        Err(_) -> false,
        Ok(w) -> match (fileWriterWriteStr(w, "DIR-BEFORE"), fileWriterClose(w)) {
            (Ok(()), Ok(())) -> true,
            _ -> false,
        },
    };
    let okDirBeforeCheck =
        match readFile(dBeforeNew + "/target.txt") { Ok(s) -> s == "DIR-BEFORE", Err(_) -> false }
        && countPrivateTemps(dBeforeNew) == 0
        && c_file_nlink(dBeforeNew + "/target.txt") == 1;
    let _ = removeDirAll(dBeforeNew);

    // 9. Concurrent parent-directory rename AFTER linkat -> dirfd still unlinks temp name in the renamed
    //    directory: published file has nlink == 1 (no extra hard link) and zero leftover temp files
    let dAfterOld = root + "/dir_after_old";
    let dAfterNew = root + "/dir_after_new";
    let _ = removeDirAll(dAfterOld);
    let _ = removeDirAll(dAfterNew);
    let _ = mkdirAll(dAfterOld);
    c_set_dir_rename_on_linkat(dAfterOld, dAfterNew, 0i32, 1i32);
    let okDirAfter = match fileWriterOpenNew(dAfterOld + "/target.txt", 0o640) {
        Err(_) -> false,
        Ok(w) -> match (fileWriterWriteStr(w, "DIR-AFTER"), fileWriterClose(w)) {
            (Ok(()), Ok(())) -> true,
            _ -> false,
        },
    };
    let okDirAfterCheck =
        match readFile(dAfterNew + "/target.txt") { Ok(s) -> s == "DIR-AFTER", Err(_) -> false }
        && countPrivateTemps(dAfterNew) == 0
        && c_file_nlink(dAfterNew + "/target.txt") == 1;
    let _ = removeDirAll(dAfterNew);

    // 10. First unlinkat returns EINTR -> retried cleanly -> open succeeds with nlink == 1 and zero temp files
    let pEintr = dir + "/unlink_eintr.txt";
    c_set_unlinkat_fault(1i32, 0i32);
    let okEintr = match fileWriterOpenNew(pEintr, 0o640) {
        Err(_) -> false,
        Ok(w) -> match (fileWriterWriteStr(w, "EINTR-OK"), fileWriterClose(w)) {
            (Ok(()), Ok(())) -> true,
            _ -> false,
        },
    };
    let okEintrCheck =
        match readFile(pEintr) { Ok(s) -> s == "EINTR-OK", Err(_) -> false }
        && countPrivateTemps(dir) == 0
        && c_file_nlink(pEintr) == 1;

    // 11. Persistent unlinkat failure (EIO) -> fail closed (returns Err rather than silently leaving extra link)
    let pUnlinkFail = dir + "/unlink_fail.txt";
    c_set_unlinkat_fault(0i32, 1i32);
    let okUnlinkFailErr = match fileWriterOpenNew(pUnlinkFail, 0o640) { Err(_) -> true, Ok(_) -> false };
    c_set_open_mode_fault(0i32, 0i32);

    // 12. Special file `/dev/null` works cleanly with fileWriterOpen (no fchmod/ftruncate needed)
    let okDevNull = match fileWriterOpen("/dev/null") {
        Err(_) -> false,
        Ok(w) -> match (fileWriterWriteStr(w, "discard"), fileWriterClose(w)) {
            (Ok(()), Ok(())) -> true,
            _ -> false,
        },
    };

    let _ = removeDirAll(dir);
    if (okSeed && okErr1 && okKeep1 && okErrExcl && okAbsent && okNoTmp2
        && okPeer1Seed && okRace1Err && okRace1Intact && okNoTmp3
        && okPeer2Seed && okRace2Err && okRace2Intact && okNoTmp4
        && okErr2 && okKeep2 && okReplace && okNewContent
        && okExclCreate && okExclRead && okNoTmp7
        && okDirBefore && okDirBeforeCheck
        && okDirAfter && okDirAfterCheck
        && okEintr && okEintrCheck && okUnlinkFailErr && okDevNull) {
        printLn("FCHMOD_PRESERVE_OK")
    } else {
        printLn(f"FCHMOD_PRESERVE_FAIL seed={okSeed} e1={okErr1},{okKeep1} excl={okErrExcl},{okAbsent},{okNoTmp2} r1={okPeer1Seed},{okRace1Err},{okRace1Intact},{okNoTmp3} r2={okPeer2Seed},{okRace2Err},{okRace2Intact},{okNoTmp4} e2={okErr2},{okKeep2} rep={okReplace},{okNewContent} cr={okExclCreate},{okExclRead},{okNoTmp7} db={okDirBefore},{okDirBeforeCheck} da={okDirAfter},{okDirAfterCheck} ei={okEintr},{okEintrCheck} uf={okUnlinkFailErr} dn={okDevNull}")
    }
}
EOF
    (cd "$FCHMOD_PROJ" && "$ABS_SIDRA" build --contracts=check --no-cache --runtime "$ABS_RT" -o "$TMP_DIR/fw_fchmod_fault$EXE_EXT")
    assert_eq "fw_open_mode_fchmod_preserve" "FCHMOD_PRESERVE_OK" "$(SIDRA_FCHMOD_TMP="$TMP_DIR" "$TMP_DIR/fw_fchmod_fault$EXE_EXT")"
fi

# ---------------------------------------------------------------------------
# 3. Darwin Apple `TASK_VM_INFO` / `MACH_TASK_BASIC_INFO` fault-injection suite
#    Verifies `processPhysicalBytes` returns `None` when `TASK_VM_INFO` fails
#    or returns `count < TASK_VM_INFO_REV1_COUNT` (never substituting RSS),
#    distinguishes `Some(0)`, and saturates `UINT64_MAX` to `INT64_MAX`.
# ---------------------------------------------------------------------------
if [ "$IS_DARWIN" = "1" ]; then
    MEM_PROJ="$TMP_DIR/darwin_mem_fault_proj"
    mkdir -p "$MEM_PROJ/src"
    cat > "$MEM_PROJ/sidra.toml" << 'EOF'
name = "darwin_mem_fault_proj"
version = "0.1.0"

[target.native]
c_sources = ["task_info_fault.c"]
EOF
    cat > "$MEM_PROJ/task_info_fault.c" << 'EOF'
#include <dlfcn.h>
#include <mach/mach.h>
#include <mach/task_info.h>
#include <stdint.h>
#include <string.h>

typedef kern_return_t (*real_task_info_fn)(
    task_name_t, task_flavor_t, task_info_t, mach_msg_type_number_t *);

static int32_t g_fault_mode = 0;

void test_set_task_info_fault_mode(int32_t mode) {
    g_fault_mode = mode;
}

kern_return_t task_info(
    task_name_t target_task,
    task_flavor_t flavor,
    task_info_t task_info_out,
    mach_msg_type_number_t *task_info_outCnt
) {
    real_task_info_fn real_fn = (real_task_info_fn)dlsym(RTLD_NEXT, "task_info");
    if (flavor == TASK_VM_INFO) {
        if (g_fault_mode == 1) {
            return KERN_FAILURE;
        }
        if (g_fault_mode == 2) {
            /* Return KERN_SUCCESS with rev0 count (missing phys_footprint field) */
            if (task_info_out != NULL) {
                task_vm_info_data_t *vm = (task_vm_info_data_t *)task_info_out;
                memset(vm, 0, sizeof(*vm));
                vm->phys_footprint = 123456789u;
            }
            if (task_info_outCnt != NULL) *task_info_outCnt = TASK_VM_INFO_REV0_COUNT;
            return KERN_SUCCESS;
        }
        if (g_fault_mode == 4) {
            if (task_info_out != NULL) {
                task_vm_info_data_t *vm = (task_vm_info_data_t *)task_info_out;
                memset(vm, 0, sizeof(*vm));
                vm->phys_footprint = 0u;
            }
            if (task_info_outCnt != NULL) *task_info_outCnt = TASK_VM_INFO_REV1_COUNT;
            return KERN_SUCCESS;
        }
        if (g_fault_mode == 5) {
            if (task_info_out != NULL) {
                task_vm_info_data_t *vm = (task_vm_info_data_t *)task_info_out;
                memset(vm, 0, sizeof(*vm));
                vm->phys_footprint = UINT64_MAX;
            }
            if (task_info_outCnt != NULL) *task_info_outCnt = TASK_VM_INFO_REV1_COUNT;
            return KERN_SUCCESS;
        }
    }
    if (flavor == MACH_TASK_BASIC_INFO && g_fault_mode == 3) {
        if (task_info_out != NULL) {
            mach_task_basic_info_data_t *b = (mach_task_basic_info_data_t *)task_info_out;
            memset(b, 0, sizeof(*b));
            b->resident_size = 987654321u;
        }
        if (task_info_outCnt != NULL) *task_info_outCnt = MACH_TASK_BASIC_INFO_COUNT - 1u;
        return KERN_SUCCESS;
    }
    return real_fn(target_task, flavor, task_info_out, task_info_outCnt);
}
EOF
    cat > "$MEM_PROJ/src/main.sdr" << 'EOF'
use sys.mem.{processPhysicalBytes, processResidentBytes}

extern "test_set_task_info_fault_mode" def c_set_fault_mode(mode: Int32): Void

def main(): Void = {
    // Mode 0: normal Darwin behavior — both probes return Some(>0)
    c_set_fault_mode(0i32);
    let ok0 = match (processPhysicalBytes(), processResidentBytes()) {
        (Some(p), Some(r)) -> p > 0 && r > 0,
        _ -> false,
    };

    // Mode 1: TASK_VM_INFO fails with KERN_FAILURE while MACH_TASK_BASIC_INFO succeeds ->
    // processPhysicalBytes() MUST return None (never RSS!), processResidentBytes() still returns Some(>0)
    c_set_fault_mode(1i32);
    let ok1 = match (processPhysicalBytes(), processResidentBytes()) {
        (None, Some(r)) -> r > 0,
        _ -> false,
    };

    // Mode 2: TASK_VM_INFO returns KERN_SUCCESS with rev0 count (< TASK_VM_INFO_REV1_COUNT) -> None
    c_set_fault_mode(2i32);
    let ok2 = match processPhysicalBytes() {
        None -> true,
        Some(_) -> false,
    };

    // Mode 3: MACH_TASK_BASIC_INFO returns KERN_SUCCESS with short count -> None
    c_set_fault_mode(3i32);
    let ok3 = match processResidentBytes() {
        None -> true,
        Some(_) -> false,
    };

    // Mode 4: TASK_VM_INFO returns rev1 count with phys_footprint == 0 -> Some(0)
    c_set_fault_mode(4i32);
    let ok4 = match processPhysicalBytes() {
        Some(0) -> true,
        _ -> false,
    };

    // Mode 5: TASK_VM_INFO returns rev1 count with phys_footprint == UINT64_MAX -> Some(INT64_MAX)
    c_set_fault_mode(5i32);
    let ok5 = match processPhysicalBytes() {
        Some(v) -> v == 9223372036854775807,
        None -> false,
    };

    c_set_fault_mode(0i32);
    if (ok0 && ok1 && ok2 && ok3 && ok4 && ok5) {
        printLn("DARWIN_MEM_FAULT_OK")
    } else {
        printLn(f"DARWIN_MEM_FAULT_FAIL m0={ok0} m1={ok1} m2={ok2} m3={ok3} m4={ok4} m5={ok5}")
    }
}
EOF
    (cd "$MEM_PROJ" && "$ABS_SIDRA" build --contracts=check --no-cache --runtime "$ABS_RT" -o "$TMP_DIR/darwin_mem_fault$EXE_EXT")
    assert_eq "darwin_mem_fault_injection" "DARWIN_MEM_FAULT_OK" "$("$TMP_DIR/darwin_mem_fault$EXE_EXT")"
fi

# ---------------------------------------------------------------------------
# 4. Cold Z3 verification + negative mutants (shared single source of truth with tests/test_verify.py)
# ---------------------------------------------------------------------------
if [ "${SIDRA_SKIP_VERIFY:-0}" != "1" ]; then
    "$PYTHON" - "$ABS_SIDRA" "$ROOT_DIR" << 'PY'
import pathlib, shutil, sys
sidra_bin, root_dir = sys.argv[1], pathlib.Path(sys.argv[2])
sys.path.insert(0, str(root_dir / "tests"))
import test_verify as tv
z3_bin = shutil.which("z3") or "z3"
tv.test_verify_filewriter_and_sys_mem(sidra_bin, z3_bin, root_dir)
PY
fi

echo "PASS [filewriter_and_sys_mem]: FileWriter (incl. open-mode fchmod preservation & RLIMIT_FSIZE=3 direct/cross/exact-fill/close retry), sys.mem (+ Darwin fault injection), and shared Z3 kernel/protocol mutants verified"

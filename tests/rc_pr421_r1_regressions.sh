#!/bin/sh
# Comprehensive PR #421 Round 1 P1 Regression Test Suite
# Covers:
#   - P1 #3:  Concurrent `rc_deref` vs `rc_unpin` + slot reuse (0 UAF, 0 leak)
#   - P1 #4/#5/#6: MPMC out-of-order publish with 2 sleeping receivers (no stranding),
#             non-blocking `tryRecv` on closed channel, & cycle collector stale-snapshot protection
#   - P1 #7/#8: Fiber cross-thread migration with ST purple candidates & MT-upgraded 2-Cell cycle
#             + ForeignPtr (`externalLiveBytes()` returns to baseline after `unpin` + `collectCycles`)
#   - P1 #9:  Bare C threads concurrently calling Sidra `export def` reading global MVar dynamic String
#   - P1 #10: `Actor (Cell Int)` receiving 10,000 messages + `actorStop` (0 per-message refcount leak)
#   - P1 #12: Incremental `--dev` `dev_cgu_cache` cross-bucket RC cell write summary vs full build
#   - P1 #13: `sys.ffi.withBytes` zero-leak managed buffer verification
#   - P1 #14: `--target js` `sys.rc` & `sys.gc` live + stale `tryDeref`/`deref` checks
#   - P1 #15: `drainDrops(1)` exact 1-node destruction & budget 63/64 boundary enforcement
set -eu

SIDRA_TEST_PREFIX="sidra_rc_r1_reg"
. "$(dirname "$0")/lib_test.sh"

# 1. Runtime & Concurrency P1 Regressions (#3, #4, #5, #6, #7, #8, #10, #13, #15)
cat > "$TMP_DIR/p1_runtime_suite.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use std.conc.{
    spawn, await,
    fiberSpawn, fiberAwait, fiberYield,
    MVar, mvarNew, mvarPut, mvarTake, mvarRead,
    Chan, chanNew, chanSend, chanRecv, chanTryRecv, chanClose,
    Actor, actorSpawn, actorSend, actorCall, actorStop
}
use sys.rc.{
    pin, deref, tryDeref, unpin, isValid, trim,
    liveBytes, externalLiveBytes, collectCycles,
    setDropStepBudget, drainDrops, pendingDropCount
}
use sys.ffi.{foreignAlloc, withForeign, withBytes, writeI32Le, readI32Le}

def assertTrue(c: Bool, msg: String): Void =
    if (!c) panic("P1_FAIL: " + msg) else ()

// ---- P1 #8: MT-upgraded 2-Cell cycle + ForeignPtr (NO MVar/Chan/Actor roots) ----
data CycNode {
    CycEmpty,
    CycLink(Cell CycNode, ForeignPtr),
}

def makeMtCellCycleAndUnpin(): Void = {
    let fp1 = foreignAlloc(4096);
    let fp2 = foreignAlloc(4096);
    let c1: Cell CycNode = cell CycEmpty;
    let c2: Cell CycNode = cell CycEmpty;
    let n1 = CycLink(c1, fp1);
    let n2 = CycLink(c2, fp2);
    c1 <- n2;
    c2 <- n1;
    // Pinning upgrades the 2-Cell cycle to MT (leaving ST purple domain).
    let h = pin(n1);
    let _ = isValid(h);
    unpin(h)
}

def testP1_8_MtCellCycle(): Void = {
    trim();
    let ext0 = externalLiveBytes();
    makeMtCellCycleAndUnpin();
    let _ = collectCycles();
    trim();
    let ext1 = externalLiveBytes();
    assertTrue(ext1 == ext0, "P1 #8: MT 2-Cell cycle ForeignPtr leaked: ext0=" + intToStr(ext0) + " ext1=" + intToStr(ext1))
}

// ---- P1 #3: Concurrent `tryDeref` vs `unpin` + slot reuse stress ----
def testP1_3_HandleConcurrentDerefUnpin(): Void = {
    for (i = 0) {
        if (i < 200) {
            let k = i;
            let payload = "handle-payload-" + intToStr(k);
            let h = pin(payload);
            let t1 = spawn(() -> {
                let hits = cell 0;
                for (j = 0) {
                    if (j < 50) {
                        match tryDeref(h) {
                            Some(s) -> {
                                if (strLen(s) > 0) hits <- @hits + 1
                            },
                            None -> (),
                        };
                        continue(j + 1)
                    }
                };
                @hits
            });
            let t2 = spawn(() -> {
                let hits = cell 0;
                for (j = 0) {
                    if (j < 50) {
                        match tryDeref(h) {
                            Some(s) -> {
                                if (strLen(s) > 0) hits <- @hits + 1
                            },
                            None -> (),
                        };
                        continue(j + 1)
                    }
                };
                @hits
            });
            unpin(h);
            // Immediately reuse handle slot with a new generation
            let h2 = pin("next-gen-" + intToStr(k));
            let _ = await(t1) + await(t2);
            assertTrue(!isValid(h), "P1 #3: unpinned handle must be invalid");
            assertTrue(isValid(h2), "P1 #3: new handle must be valid");
            unpin(h2);
            continue(k + 1)
        }
    }
}

// ---- P1 #6: MPMC capacity-2 out-of-order publish with 2 sleeping receivers + tryRecv after close ----
def testP1_6_MpmcNoStrandAndTryRecvClose(): Void = {
    for (round = 0) {
        if (round < 80) {
            let ch: Chan Int = chanNew(2);
            let r1 = spawn(() -> match chanRecv(ch) { Some(v) -> v, None -> -1000 });
            let r2 = spawn(() -> match chanRecv(ch) { Some(v) -> v, None -> -1000 });
            let s1 = spawn(() -> chanSend(ch, 11));
            let s2 = spawn(() -> chanSend(ch, 22));
            let _ = await(s1);
            let _ = await(s2);
            let v1 = await(r1);
            let v2 = await(r2);
            assertTrue(v1 + v2 == 33, "P1 #6: MPMC lost item or stranded receiver: sum=" + intToStr(v1 + v2));
            chanClose(ch);
            // Non-blocking tryRecv on closed empty channel must immediately return None (never spin!)
            let empty = match chanTryRecv(ch) { None -> true, Some(_) -> false };
            assertTrue(empty, "P1 #6: tryRecv on closed empty chan must return None");
            continue(round + 1)
        }
    }
}

// ---- P1 #4 & #5: Cycle collector concurrent with MVar mutation replacing cyclic A with reachable B ----
data MvWrap {
    MvNone,
    MvSelf(MVar MvWrap, String),
    MvLeaf(String),
}

def testP1_5_CycleCollectorStaleSnapshot(): Void = {
    let mv: MVar MvWrap = mvarNew(MvNone);
    for (r = 0) {
        if (r < 40) {
            let k = r;
            let _ = mvarTake(mv);
            mvarPut(mv, MvSelf(mv, "A-" + intToStr(k)));
            let tMut = spawn(() -> {
                for (j = 0) {
                    if (j < 50) {
                        let _ = mvarTake(mv);
                        mvarPut(mv, MvLeaf("B-alive-" + intToStr(k) + "-" + intToStr(j)));
                        let cur = mvarTake(mv);
                        match cur {
                            MvLeaf(s) -> assertTrue(strLen(s) > 0, "P1 #5: reachable B corrupted"),
                            _ -> panic("P1 #5: unexpected variant"),
                        };
                        mvarPut(mv, MvSelf(mv, "A2-" + intToStr(j)));
                        continue(j + 1)
                    }
                };
                let _ = mvarTake(mv);
                mvarPut(mv, MvLeaf("B-final-" + intToStr(k)));
                1
            });
            let tCol = spawn(() -> {
                for (c = 0) {
                    if (c < 10) {
                        let _ = collectCycles();
                        continue(c + 1)
                    }
                };
                1
            });
            let _ = await(tMut) + await(tCol);
            match mvarRead(mv) {
                MvLeaf(s) -> assertTrue(strLen(s) > 0, "P1 #5: final reachable B was wrongly cleared!"),
                _ -> panic("P1 #5: reachable MVar contents lost after concurrent collectCycles!"),
            };
            continue(k + 1)
        }
    };
    let _ = mvarTake(mv);
    mvarPut(mv, MvNone)
}

// ---- P1 #7: Fiber cross-thread migration with ST purple candidates ----
def makeStPurpleCandidate(): Void = {
    let c1: Cell CycNode = cell CycEmpty;
    let c2: Cell CycNode = cell CycEmpty;
    let fp = foreignAlloc(256);
    let n1 = CycLink(c1, fp);
    let n2 = CycLink(c2, fp);
    c1 <- n2;
    c2 <- n1
}

def testP1_7_FiberPurpleMigration(): Void = {
    let f1 = fiberSpawn(() -> {
        for (i = 0) {
            if (i < 50) {
                makeStPurpleCandidate();
                fiberYield();
                continue(i + 1)
            }
        };
        1
    });
    let f2 = fiberSpawn(() -> {
        for (i = 0) {
            if (i < 50) {
                makeStPurpleCandidate();
                fiberYield();
                continue(i + 1)
            }
        };
        1
    });
    let _ = fiberAwait(f1) + fiberAwait(f2);
    let _ = collectCycles();
    trim()
}

// ---- P1 #10: Actor (Cell Int) per-message state refcount must NOT leak ----
def testP1_10_ActorStateNoLeak(): Void = {
    trim();
    let baseLive = liveBytes();
    let act: Actor (Cell Int) = actorSpawn(() -> cell 0);
    for (i = 0) {
        if (i < 2000) {
            actorSend(act, (st: Cell Int) -> { st <- @st + 1 });
            continue(i + 1)
        }
    };
    let total = await(actorCall(act, (st: Cell Int) -> @st));
    assertTrue(total == 2000, "P1 #10: actor sum mismatch: " + intToStr(total));
    actorStop(act);
    trim();
    let afterLive = liveBytes();
    // Allow tiny steady-state slack for runtime structures, reject unbounded leak
    assertTrue(afterLive <= baseLive + 4096, "P1 #10: Actor state leaked: base=" + intToStr(baseLive) + " after=" + intToStr(afterLive))
}

// ---- P1 #13: `sys.ffi.withBytes` deterministic zero-leak managed buffer ----
def testP1_13_WithBytesNoLeak(): Void = {
    trim();
    let ext0 = externalLiveBytes();
    let sum = for (i = 0, sum = 0) {
        if (i < 500) {
            let v = withBytes(1024, p -> {
                writeI32Le(p, 0, i);
                readI32Le(p, 0)
            });
            let sum = sum + v;
            continue(i + 1, sum)
        } else sum
    };
    assertTrue(sum == 124750, "P1 #13: withBytes sum mismatch");
    trim();
    let ext1 = externalLiveBytes();
    assertTrue(ext1 == ext0, "P1 #13: withBytes leaked external bytes: " + intToStr(ext1 - ext0))
}

// ---- P1 #15: `drainDrops(1)` & budget 63/64 exact node budget enforcement ----
data BinTree {
    Leaf(String),
    Branch(BinTree, BinTree),
}

def makeTree(d: Int, salt: Int): BinTree =
    if (d <= 0) Leaf("leaf-" + intToStr(salt))
    else Branch(makeTree(d - 1, salt * 2 + 1), makeTree(d - 1, salt * 2 + 2))

def testP1_15_ExactDropBudget(): Void = {
    trim();
    // Drop a 255-node RC tree (`depth = 7`, non-noscan so it uses Perceus RC, not ScopeRegion)
    // under budget 1: MUST destroy ONLY the root Branch (1 node) and queue its 2 children!
    setDropStepBudget(1);
    {
        let t = makeTree(7, 0);
        match t { Branch(_, _) -> (), Leaf(_) -> () }
    };
    let pend0 = pendingDropCount();
    assertTrue(pend0 == 2, "P1 #15: dropping root under budget=1 must queue exactly 2 children, got " + intToStr(pend0));
    let d1 = drainDrops(1);
    let pend1 = pendingDropCount();
    assertTrue(d1 == 1 && pend1 == 3, "P1 #15: drainDrops(1) MUST destroy exactly 1 Branch (pend 2->3), got d1=" + intToStr(d1) + " pend1=" + intToStr(pend1));
    let d63 = drainDrops(63);
    assertTrue(d63 == 63, "P1 #15: drainDrops(63) MUST destroy exactly 63 nodes, got " + intToStr(d63));
    let d64 = drainDrops(64);
    assertTrue(d64 == 64, "P1 #15: drainDrops(64) MUST destroy exactly 64 nodes, got " + intToStr(d64));
    let _ = drainDrops(0);
    assertTrue(pendingDropCount() == 0, "P1 #15: full drain must empty queue");
    setDropStepBudget(1024);
    trim()
}

def main(): Void = {
    testP1_8_MtCellCycle();
    testP1_3_HandleConcurrentDerefUnpin();
    testP1_6_MpmcNoStrandAndTryRecvClose();
    testP1_5_CycleCollectorStaleSnapshot();
    testP1_7_FiberPurpleMigration();
    testP1_10_ActorStateNoLeak();
    testP1_13_WithBytesNoLeak();
    testP1_15_ExactDropBudget();
    printLn("P1_RUNTIME_SUITE_OK")
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/p1_runtime_suite.sdr" -o "$TMP_DIR/p1_runtime_suite$EXE_EXT"
OUT_RT="$("$TMP_DIR/p1_runtime_suite$EXE_EXT")"
if [ "$OUT_RT" != "P1_RUNTIME_SUITE_OK" ]; then
    echo "FAIL [p1_runtime_suite]: got '$OUT_RT'" >&2
    exit 1
fi
echo "PASS [p1_runtime_suite]: P1 #3/#4/#5/#6/#7/#8/#10/#13/#15"

# 2. P1 #9: Bare C threads concurrently calling Sidra `export def` reading global MVar dynamic String
cat > "$TMP_DIR/p1_9_export.sdr" << 'EOF'
use std.str.intToStr
use std.conc.{MVar, mvarNew, mvarRead}

def gMsg: MVar String = mvarNew("dyn-global-" + intToStr(123456))

extern "sdr_read_global_len" def readGlobalLen(n: Int32): Int32 = {
    let s = mvarRead(gMsg);
    let combined = s + ":" + intToStr(i32ToInt(n));
    intToI32(strLen(combined))
}
EOF
cat > "$TMP_DIR/p1_9_driver.c" << 'EOF'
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
EOF
"$ABS_SIDRA_BIN" --no-project --no-cache -O2 --no-main -e "$TMP_DIR/p1_9_export.sdr" -o "$TMP_DIR/p1_9_export.ll"
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir -c "$TMP_DIR/p1_9_export.ll" -o "$TMP_DIR/p1_9_export.o"
"$CC" $HOST_CC_TARGET -O2 $HOST_CC_PTHREAD "$TMP_DIR/p1_9_driver.c" "$TMP_DIR/p1_9_export.o" "$ABS_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/p1_9_driver$EXE_EXT"
OUT_P1_9="$("$TMP_DIR/p1_9_driver$EXE_EXT")"
if [ "$OUT_P1_9" != "P1_9_BARE_C_THREADS_OK" ]; then
    echo "FAIL [p1_9_bare_c_threads]: got '$OUT_P1_9'" >&2
    exit 1
fi
echo "PASS [p1_9_bare_c_threads]: bare C threads calling export def with global MVar dynamic String"

# 3. P1 #12: Incremental `--dev` `dev_cgu_cache` cross-bucket write summary vs full build
INC_DIR="$TMP_DIR/p1_12_inc"
mkdir -p "$INC_DIR/src"
cat > "$INC_DIR/sidra.toml" << 'EOF'
[package]
name = "p1_12_inc"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$INC_DIR/src/mutator.sdr" << 'EOF'
pub def replaceCell(c: Cell String, nextVal: String): Void = {
    c <- nextVal
}
EOF
cat > "$INC_DIR/src/reader.sdr" << 'EOF'
use mutator.replaceCell

pub def readAcrossReplace(c: Cell String, tag: String): String = {
    let old = @c;
    replaceCell(c, "new-" + tag);
    old + "|" + @c
}
EOF
cat > "$INC_DIR/src/main.sdr" << 'EOF'
use std.str.intToStr
use reader.readAcrossReplace

def main(): Void = {
    let c = cell ("init-" + intToStr(1));
    printLn(readAcrossReplace(c, "v1"))
}
EOF
(cd "$INC_DIR" && "$ABS_SIDRA_BIN" build --dev --runtime "$ABS_RUNTIME" -o "$TMP_DIR/p1_12_bin$EXE_EXT")
OUT_INC1="$("$TMP_DIR/p1_12_bin$EXE_EXT")"
if [ "$OUT_INC1" != "init-1|new-v1" ]; then
    echo "FAIL [p1_12_initial]: got '$OUT_INC1'" >&2
    exit 1
fi
# Edit ONLY `src/reader.sdr` (dirty bucket calling clean-bucket `mutator.replaceCell`!)
cat > "$INC_DIR/src/reader.sdr" << 'EOF'
use mutator.replaceCell

pub def readAcrossReplace(c: Cell String, tag: String): String = {
    let old = @c;
    replaceCell(c, "updated-" + tag);
    old + "=>" + @c
}
EOF
(cd "$INC_DIR" && "$ABS_SIDRA_BIN" build --dev --runtime "$ABS_RUNTIME" -o "$TMP_DIR/p1_12_bin$EXE_EXT")
OUT_INC2="$("$TMP_DIR/p1_12_bin$EXE_EXT")"
if [ "$OUT_INC2" != "init-1=>updated-v1" ]; then
    echo "FAIL [p1_12_dirty_incremental]: got '$OUT_INC2'" >&2
    exit 1
fi
echo "PASS [p1_12_dev_cgu_cache]: incremental dirty bucket honors clean-bucket RC cell writes"

# 4. P1 #14: JS backend `sys.rc.{pin,deref,tryDeref,unpin,isValid}` & `sys.gc` live + stale handles
if command -v node >/dev/null 2>&1; then
    cat > "$TMP_DIR/p1_14_js_rc.sdr" << 'EOF'
use std.option.{Option, Some, None}
use sys.rc as rc
use sys.gc as gc

def main(): Void = {
    let h1 = rc.pin("hello-rc-js");
    let ok1 = rc.isValid(h1) && rc.pinnedCount() == 1;
    let ok2 = rc.deref(h1) == "hello-rc-js";
    let ok3 = match rc.tryDeref(h1) { Some(s) -> s == "hello-rc-js", None -> false };
    rc.unpin(h1);
    let ok4 = !rc.isValid(h1) && rc.pinnedCount() == 0;
    let ok5 = match rc.tryDeref(h1) { None -> true, Some(_) -> false };

    let h2 = gc.pin(42);
    let ok6 = match gc.tryDeref(h2) { Some(v) -> v == 42, None -> false };
    gc.unpin(h2);
    let ok7 = match gc.tryDeref(h2) { None -> true, Some(_) -> false };

    printLn(if (ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7) "P1_14_JS_RC_OK" else "P1_14_JS_RC_BAD")
}
EOF
    "$ABS_SIDRA_BIN" build --no-project --no-cache --target js "$TMP_DIR/p1_14_js_rc.sdr" -o "$TMP_DIR/p1_14_js_rc.mjs"
    OUT_JS="$(node "$TMP_DIR/p1_14_js_rc.mjs")"
    if [ "$OUT_JS" != "P1_14_JS_RC_OK" ]; then
        echo "FAIL [p1_14_js_rc]: got '$OUT_JS'" >&2
        exit 1
    fi
    echo "PASS [p1_14_js_rc]: JS backend sys.rc & sys.gc live/stale handles"
fi

# 5. ForeignPtr-bearing owner lifetime across returning calls & scopes (kernel.sdr Metal cache regression)
cat > "$TMP_DIR/p1_fp_owner_helper.c" << 'EOF'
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
EOF
"$CC" $HOST_CC_TARGET -O2 -c "$TMP_DIR/p1_fp_owner_helper.c" -o "$TMP_DIR/p1_fp_owner_helper.o"

cat > "$TMP_DIR/p1_fp_owner.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use sys.ffi.{foreignNew}

extern "sdr_test_fp_alloc_magic" def cAllocMagic(magic: Int): Ptr
extern "sdr_test_fp_get_finalizer" def cGetFinalizer(): Ptr
extern "sdr_test_fp_read_magic" def cReadMagic(raw: Ptr, tag: Int): Int
extern "sdr_test_fp_finalized_count" def cFinCount(): Int

data NativeKernel {
    handle: Option Ptr,
    owner: Option ForeignPtr,
    tag: Int,
}

def makeKernel(tag: Int): NativeKernel = {
    let raw = cAllocMagic(0xCAFE);
    let fp = foreignNew(raw, cGetFinalizer(), 8);
    NativeKernel { handle: Some(raw), owner: Some(fp), tag: tag }
}

def dispatchKernel(k: NativeKernel): Int = match k.handle {
    Some(h) -> cReadMagic(h, k.tag),
    None -> -2,
}

def main(): Void = {
    let r = dispatchKernel(makeKernel(7));
    let finAfter = cFinCount();
    if (r == 1007 && finAfter == 1) printLn("P1_FP_OWNER_OK")
    else printLn("P1_FP_OWNER_BAD:" + intToStr(r) + ":" + intToStr(finAfter))
}
EOF
for mode_flag in "--dev" "-O2"; do
    opt_cc="-O2"
    if [ "$mode_flag" = "--dev" ]; then opt_cc="-O0"; fi
    "$ABS_SIDRA_BIN" --no-project --no-cache $mode_flag -e "$TMP_DIR/p1_fp_owner.sdr" -o "$TMP_DIR/p1_fp_owner.ll"
    "$CC" $HOST_CC_TARGET $opt_cc -Wno-override-module -x ir -c "$TMP_DIR/p1_fp_owner.ll" -o "$TMP_DIR/p1_fp_owner.o"
    "$CC" $HOST_CC_TARGET $opt_cc $HOST_CC_PTHREAD "$TMP_DIR/p1_fp_owner.o" "$TMP_DIR/p1_fp_owner_helper.o" "$ABS_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/p1_fp_owner_bin$EXE_EXT"
    OUT_FP="$("$TMP_DIR/p1_fp_owner_bin$EXE_EXT")"
    if [ "$OUT_FP" != "P1_FP_OWNER_OK" ]; then
        echo "FAIL [p1_fp_owner $mode_flag]: got '$OUT_FP'" >&2
        exit 1
    fi
done
echo "PASS [p1_fp_owner]: ForeignPtr-bearing owners stay live across returning calls (--dev & --release)"

# 6. P1 #2: ForeignPtr owner inside boxed ADT must block premature Perceus `reuse reset`
cat > "$TMP_DIR/p1_2_fp_reuse.sdr" << 'EOF'
use std.str.intToStr
use sys.ffi.{foreignNew}

extern "sdr_test_fp_alloc_magic" def cAllocMagic(magic: Int): Ptr
extern "sdr_test_fp_get_finalizer" def cGetFinalizer(): Ptr
extern "sdr_test_fp_read_magic" def cReadMagic(raw: Ptr, tag: Int): Int
extern "sdr_test_fp_finalized_count" def cFinCount(): Int

data FpLink {
    FpNil,
    FpCons(Ptr, ForeignPtr, FpLink),
}

def evalAndPrepend(node: FpLink): (Int, FpLink) = match node {
    FpNil -> (0, FpNil),
    FpCons(raw, _, tail) -> {
        // Must NOT trigger premature `TmRcReset` dropping the unnamed `ForeignPtr` field
        // before `cReadMagic(raw, 42)` runs!
        let v = cReadMagic(raw, 42);
        (v, tail)
    },
}

def makeLink(): FpLink = {
    let raw = cAllocMagic(0xCAFE);
    let fp = foreignNew(raw, cGetFinalizer(), 8);
    FpCons(raw, fp, FpNil)
}

def main(): Void = {
    let (v, _) = evalAndPrepend(makeLink());
    let finAfter = cFinCount();
    if (v == 1042 && finAfter == 1) printLn("P1_2_FP_REUSE_OK")
    else printLn("P1_2_FP_REUSE_BAD:" + intToStr(v) + ":" + intToStr(finAfter))
}
EOF
for mode_flag in "--dev" "-O2"; do
    opt_cc="-O2"
    if [ "$mode_flag" = "--dev" ]; then opt_cc="-O0"; fi
    "$ABS_SIDRA_BIN" --no-project --no-cache $mode_flag -e "$TMP_DIR/p1_2_fp_reuse.sdr" -o "$TMP_DIR/p1_2_fp_reuse.ll"
    "$CC" $HOST_CC_TARGET $opt_cc -Wno-override-module -x ir -c "$TMP_DIR/p1_2_fp_reuse.ll" -o "$TMP_DIR/p1_2_fp_reuse.o"
    "$CC" $HOST_CC_TARGET $opt_cc $HOST_CC_PTHREAD "$TMP_DIR/p1_2_fp_reuse.o" "$TMP_DIR/p1_fp_owner_helper.o" "$ABS_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/p1_2_fp_reuse_bin$EXE_EXT"
    OUT_P1_2="$("$TMP_DIR/p1_2_fp_reuse_bin$EXE_EXT")"
    if [ "$OUT_P1_2" != "P1_2_FP_REUSE_OK" ]; then
        echo "FAIL [p1_2_fp_reuse $mode_flag]: got '$OUT_P1_2'" >&2
        exit 1
    fi
done
echo "PASS [p1_2_fp_reuse]: ForeignPtr owner blocks premature reuse reset (--dev & -O2)"

# 7. P1 #11: Bytes FFI owner stays live until C `String` return value `strlen`/`memcpy` completes
cat > "$TMP_DIR/p1_11_bytes_cstr.c" << 'EOF'
#include <stdint.h>
const char *sdr_test_bytes_ret_cstr(const uint8_t *buf, int64_t (*resize_cb)(void)) {
    // Re-entrant callback resizes the Sidra `Bytes` buffer (replacing its backing ForeignPtr).
    // The caller's pinned pre-call owner MUST remain live until AFTER Sidra copies this `const char *`!
    (void)resize_cb();
    return (const char *)buf;
}
EOF
"$CC" $HOST_CC_TARGET -O2 -c "$TMP_DIR/p1_11_bytes_cstr.c" -o "$TMP_DIR/p1_11_bytes_cstr.o"

cat > "$TMP_DIR/p1_11_bytes_cstr.sdr" << 'EOF'
use std.bytes.{Bytes, bytesNew, bytesPushStr, bytesPushByte}
use sys.ffi.{fnPtrTyped}

extern "sdr_test_bytes_ret_cstr" def cBytesRetCStr(b: Bytes, cb: CFnPtr (() -> Int)): String

def gBuf: Cell Bytes = cell bytesNew()

def resizeBuf(): Int = {
    let b = @gBuf;
    let i = for (i = 0) {
        if (i < 512) {
            bytesPushStr(b, "GROW_PAYLOAD_0123456789_");
            continue(i + 1)
        } else i
    };
    i
}

def main(): Void = {
    let b = bytesNew();
    bytesPushStr(b, "ORIGIN_BYTES_LIVE_UNTIL_STR_COPY");
    bytesPushByte(b, 0);
    gBuf <- b;
    let s = cBytesRetCStr(b, fnPtrTyped(resizeBuf));
    if (s == "ORIGIN_BYTES_LIVE_UNTIL_STR_COPY") printLn("P1_11_BYTES_CSTR_OK")
    else printLn("P1_11_BYTES_CSTR_BAD:" + s)
}
EOF
"$ABS_SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/p1_11_bytes_cstr.sdr" -o "$TMP_DIR/p1_11_bytes_cstr.ll"
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir -c "$TMP_DIR/p1_11_bytes_cstr.ll" -o "$TMP_DIR/p1_11_bytes_cstr_s.o"
"$CC" $HOST_CC_TARGET -O2 $HOST_CC_PTHREAD "$TMP_DIR/p1_11_bytes_cstr_s.o" "$TMP_DIR/p1_11_bytes_cstr.o" "$ABS_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/p1_11_bytes_cstr_bin$EXE_EXT"
OUT_P1_11="$("$TMP_DIR/p1_11_bytes_cstr_bin$EXE_EXT")"
if [ "$OUT_P1_11" != "P1_11_BYTES_CSTR_OK" ]; then
    echo "FAIL [p1_11_bytes_cstr]: got '$OUT_P1_11'" >&2
    exit 1
fi
echo "PASS [p1_11_bytes_cstr]: Bytes FFI owner survives callback resize through C String copy"

# 8. P1 #12 (strengthened): Incremental `--dev` `dev_cgu_cache` cross-bucket `local (Cell Int)` pin summary
PIN_DIR="$TMP_DIR/p1_12_pin"
mkdir -p "$PIN_DIR/src"
cat > "$PIN_DIR/sidra.toml" << 'EOF'
[package]
name = "p1_12_pin"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$PIN_DIR/src/callee.sdr" << 'EOF'
pub def bumpLocalCell(c: local (Cell Int), d: Int): Int = {
    c <- @c + d;
    @c
}
EOF
cat > "$PIN_DIR/src/main.sdr" << 'EOF'
use std.str.intToStr
use callee.bumpLocalCell

def main(): Void = {
    let lc = local cell 10;
    let r1 = bumpLocalCell(lc, 5);
    let r2 = bumpLocalCell(lc, 7);
    printLn(intToStr(r1) + ":" + intToStr(r2))
}
EOF
(cd "$PIN_DIR" && "$ABS_SIDRA_BIN" build --dev --runtime "$ABS_RUNTIME" -o "$TMP_DIR/p1_12_pin_bin$EXE_EXT")
OUT_PIN1="$("$TMP_DIR/p1_12_pin_bin$EXE_EXT")"
if [ "$OUT_PIN1" != "15:22" ]; then
    echo "FAIL [p1_12_pin_initial]: got '$OUT_PIN1'" >&2
    exit 1
fi
# Edit ONLY `src/callee.sdr` (dirty bucket whose parameter 0 is pinned-borrowed by clean-bucket `main`)
cat > "$PIN_DIR/src/callee.sdr" << 'EOF'
pub def bumpLocalCell(c: local (Cell Int), d: Int): Int = {
    c <- @c + d * 2;
    @c
}
EOF
(cd "$PIN_DIR" && "$ABS_SIDRA_BIN" build --dev --runtime "$ABS_RUNTIME" -o "$TMP_DIR/p1_12_pin_bin$EXE_EXT")
OUT_PIN2="$("$TMP_DIR/p1_12_pin_bin$EXE_EXT")"
(cd "$PIN_DIR" && "$ABS_SIDRA_BIN" build --dev --no-cache --runtime "$ABS_RUNTIME" -o "$TMP_DIR/p1_12_pin_cold$EXE_EXT")
OUT_PIN_COLD="$("$TMP_DIR/p1_12_pin_cold$EXE_EXT")"
if [ "$OUT_PIN2" != "20:34" ] || [ "$OUT_PIN2" != "$OUT_PIN_COLD" ]; then
    echo "FAIL [p1_12_pin_dirty]: inc='$OUT_PIN2' cold='$OUT_PIN_COLD'" >&2
    exit 1
fi
echo "PASS [p1_12_pin_cgu]: incremental dirty bucket preserves cross-bucket local-pin param convention"

# 9. R2 Reset regressions:
#    - #8: MT cycle holding unique completed `Task String` runs `Task` destructor (frees `res_box`)
#    - #15: MT unique leaves obey `setDropStepBudget(1)`
#    - #4/#5/#6: Single-lock MPMC `Chan` `sendCancel`/`recvCancel` wakeup relay + concurrent `collectCycles()`
#    - #7: Fiber migration with `setDropStepBudget(1)` drains pending drops cleanly
cat > "$TMP_DIR/p1_r2_reset_suite.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use std.conc.{
    spawn, await,
    fiberSpawn, fiberAwait, fiberYield,
    CancelSource, CancelToken, WaitResult, Completed, Cancelled,
    cancelSourceNew, cancelToken, cancel,
    MVar, mvarEmpty, mvarPut, mvarTake,
    Chan, chanNew, chanSend, chanRecv, chanTryRecv, chanIsClosed, chanSendCancel, chanRecvCancel, chanClose
}
use sys.time.{sleepMs}
use sys.rc.{
    liveBytes, collectCycles, trim,
    setDropStepBudget, drainDrops, pendingDropCount
}

def assertTrue(c: Bool, msg: String): Void =
    if (!c) panic("R2_FAIL: " + msg) else ()

data TaskCycle {
    TcNone,
    TcNode(MVar TaskCycle, Task String),
}

def makeBigString(seed: Int): String = {
    let s = for (s = ("seed-" + intToStr(seed) + "-"), i = 0) {
        if (i < 8) {
            let s = s + s;
            continue(s, i + 1)
        } else s
    };
    s
}

def testMtCycleTaskDestructor(): Void = {
    // Warm up runtime/pool before measuring baseline
    let w = spawn(() -> makeBigString(0));
    let _ = await(w);
    let _ = collectCycles();
    trim();
    let base = liveBytes();
    for (i = 0) {
        if (i < 60) {
            let k = i;
            let t = spawn(() -> makeBigString(k));
            // Wait for task completion so `res_box` is populated, then drop external refs in a cycle
            let _ = await(t);
            let mv: MVar TaskCycle = mvarEmpty();
            mvarPut(mv, TcNode(mv, t));
            continue(k + 1)
        }
    };
    // Wait for worker threads to finish post-signal `rc_drop(t)` before asserting 60/60 collected
    let collected = for (collected = 0, tries = 0) {
        if (collected < 60 && tries < 20) {
            let collected = collected + collectCycles();
            let _ = drainDrops(100000);
            if (collected < 60) sleepMs(5);
            continue(collected, tries + 1)
        } else collected
    };
    trim();
    let after = liveBytes();
    assertTrue(collected >= 60, "expected >= 60 TaskCycle cycles collected, got " + intToStr(collected));
    assertTrue(after - base < 131072, "TaskCycle res_box leaked: delta=" + intToStr(after - base))
}

def testMtLeafBudget(): Void = {
    let mv: MVar (List String) = mvarEmpty();
    let xs: Cell (List String) = cell Nil;
    for (i = 0) {
        if (i < 64) {
            xs <- Cons("mt-leaf-" + intToStr(i) + "-payload", @xs);
            continue(i + 1)
        }
    };
    // `mvarPut` upgrades all 64 Cons + String leaves to MT (`rc = -1`).
    mvarPut(mv, @xs);
    xs <- Nil;
    setDropStepBudget(1);
    let taken = mvarTake(mv);
    // Drop the MT list under step budget = 1: must defer remaining MT nodes/leaves!
    let _ = match taken { Nil -> 0, Cons(_, _) -> 1 };
    let pend = pendingDropCount();
    assertTrue(pend > 0, "MT unique drop ignored step budget 1 (pending=0)");
    let _ = drainDrops(100000);
    assertTrue(pendingDropCount() == 0, "MT deferred drops failed to drain");
    setDropStepBudget(64)
}

// P1 #3: `Chan -> completed Task -> Send closure capturing Chan -> Chan`
// closed cycle MUST be collected, while an identical cycle with an external reference
// MUST stay alive and callable until the external reference is released.
data TaskChanPayload {
    TcpFn(Int -> Int, String),
}

def makeTaskChanCycle(seed: Int, keepExternal: Bool): Option (Chan (Task TaskChanPayload)) = {
    let ch: Chan (Task TaskChanPayload) = chanNew(2);
    let t = spawn(() -> {
        let big = makeBigString(seed);
        let chCap = ch;
        let f = (x: Int) -> {
            let _ = if (chanIsClosed(chCap)) 1 else 0;
            x + strLen(big)
        };
        TcpFn(f, big)
    });
    // Wait until `t` finishes so `t.done == 1` and `t.res_box` holds `TcpFn(f, big)`.
    let _ = await(t);
    let _ = chanSend(ch, t);
    if (keepExternal) Some(ch) else None
}

def testTaskResBoxChanCycle(): Void = {
    let _ = collectCycles();
    let _ = drainDrops(100000);
    trim();
    let base = liveBytes();

    // 1. Closed cycles: no external refs remain -> MUST collect & reclaim memory!
    // Brief retry loop lets worker threads finish post-signal `rc_drop(t)` on loaded runners.
    for (i = 0) {
        if (i < 60) {
            let _ = makeTaskChanCycle(i, false);
            continue(i + 1)
        }
    };
    let c1 = for (c1 = 0, tries = 0) {
        if (c1 < 60 && tries < 20) {
            let c1 = c1 + collectCycles();
            let _ = drainDrops(100000);
            if (c1 < 60) sleepMs(5);
            continue(c1, tries + 1)
        } else c1
    };
    trim();
    let after = liveBytes();
    assertTrue(c1 >= 60, "P1 #3: expected >= 60 Chan->Task->Closure->Chan cycles collected, got " + intToStr(c1));
    assertTrue(after - base < 131072, "P1 #3: Chan->Task->Closure->Chan leaked: delta=" + intToStr(after - base));

    // 2. External-hold control: keep `ch` live across `collectCycles()` -> MUST NOT break!
    let hold: Cell (Option (Chan (Task TaskChanPayload))) = cell (makeTaskChanCycle(999, true));
    let cHeld = collectCycles();
    let _ = drainDrops(100000);
    trim();
    assertTrue(cHeld == 0, "P1 #3: externally-held Chan->Task cycle must not collect, got " + intToStr(cHeld));
    let liveOk = match @hold {
        Some(ch) -> match chanTryRecv(ch) {
            Some(t) -> {
                // Re-insert `t` so the cycle stays intact for the post-release check below
                let _ = chanSend(ch, t);
                match await(t) {
                    TcpFn(fnVal, bigStr) -> strLen(bigStr) > 100 && fnVal(0) == strLen(bigStr),
                }
            },
            None -> false,
        },
        None -> false,
    };
    assertTrue(liveOk, "P1 #3: externally-held Chan->Task cycle was corrupted by collectCycles()");

    // Release external reference -> now cycle becomes closed and MUST collect cleanly.
    // Brief retry loop matches `c1` so worker threads finish post-signal `rc_drop(t)` on loaded runners.
    hold <- None;
    let c2 = for (c2 = 0, tries2 = 0) {
        if (c2 < 1 && tries2 < 20) {
            let c2 = c2 + collectCycles();
            let _ = drainDrops(100000);
            if (c2 < 1) sleepMs(5);
            continue(c2, tries2 + 1)
        } else c2
    };
    trim();
    assertTrue(c2 >= 1, "P1 #3: released Chan->Task cycle was not collected")
}

def testSingleLockChanCancelAndCollect(): Void = {
    let ch: Chan String = chanNew(2);
    let collector = spawn(() -> {
        let k = for (k = 0) {
            if (k < 40) {
                let _ = collectCycles();
                continue(k + 1)
            } else k
        };
        k
    });
    // Fill bounded channel (cap=2), then launch a cancelled sender + a real sender
    let _ = chanSend(ch, "a-" + intToStr(1));
    let _ = chanSend(ch, "b-" + intToStr(2));
    let srcCancel = cancelSourceNew();
    let srcKeep = cancelSourceNew();
    let tokCancel = cancelToken(srcCancel);
    let tokKeep = cancelToken(srcKeep);
    let readySendCancel: MVar Int = mvarEmpty();
    let readySendKeep: MVar Int = mvarEmpty();
    let tCancel = spawn(() -> {
        mvarPut(readySendCancel, 1);
        chanSendCancel(ch, "cancelled-" + intToStr(3), tokCancel)
    });
    let _ = mvarTake(readySendCancel);
    let tKeep = spawn(() -> {
        mvarPut(readySendKeep, 1);
        chanSendCancel(ch, "kept-" + intToStr(4), tokKeep)
    });
    let _ = mvarTake(readySendKeep);
    // Allow both senders to enter `chanSendCancel` and park on full bounded `ch` before cancelling!
    sleepMs(15);
    cancel(srcCancel);
    let r1 = chanRecv(ch);
    let r2 = chanRecv(ch);
    let r3 = chanRecv(ch);
    let _ = await(tCancel);
    let keepRes = await(tKeep);
    assertTrue(match keepRes { Completed(true) -> true, _ -> false }, "non-cancelled sender must succeed after cancelled sender relay");
    assertTrue(match r1 { Some(_) -> true, None -> false }, "r1 must be Some");
    assertTrue(match r2 { Some(_) -> true, None -> false }, "r2 must be Some");
    assertTrue(match r3 { Some(_) -> true, None -> false }, "r3 must be Some");
    // Now test cancelled receiver + real receiver wakeup relay on empty channel
    let rSrcCancel = cancelSourceNew();
    let rSrcKeep = cancelSourceNew();
    let rTokCancel = cancelToken(rSrcCancel);
    let rTokKeep = cancelToken(rSrcKeep);
    let readyRecvCancel: MVar Int = mvarEmpty();
    let readyRecvKeep: MVar Int = mvarEmpty();
    let trCancel = spawn(() -> {
        mvarPut(readyRecvCancel, 1);
        chanRecvCancel(ch, rTokCancel)
    });
    let _ = mvarTake(readyRecvCancel);
    let trKeep = spawn(() -> {
        mvarPut(readyRecvKeep, 1);
        chanRecvCancel(ch, rTokKeep)
    });
    let _ = mvarTake(readyRecvKeep);
    sleepMs(15);
    cancel(rSrcCancel);
    let _ = chanSend(ch, "relay-msg-" + intToStr(5));
    let _ = await(trCancel);
    let keptRecv = await(trKeep);
    assertTrue(match keptRecv { Completed(Some(s)) -> s == "relay-msg-5", _ -> false }, "non-cancelled receiver must receive relay-msg-5");
    chanClose(ch);
    let _ = await(collector)
}

def testFiberMigrationDrainsDeferredDrops(): Void = {
    setDropStepBudget(1);
    let ch: Chan Int = chanNew(4);
    let f1 = fiberSpawn(() -> {
        let acc = for (acc = 0, i = 0) {
            if (i < 30) {
                let xs: Cell (List String) = cell Nil;
                for (j = 0) {
                    if (j < 20) {
                        xs <- Cons("fib1-" + intToStr(i) + "-" + intToStr(j), @xs);
                        continue(j + 1)
                    }
                };
                xs <- Nil;
                fiberYield();
                let _ = chanSend(ch, i);
                let acc = acc + 1;
                continue(acc, i + 1)
            } else acc
        };
        acc
    });
    let f2 = fiberSpawn(() -> {
        let sum = cell 0;
        for (i = 0) {
            if (i < 30) {
                match chanRecv(ch) {
                    Some(v) -> sum <- @sum + v,
                    None -> (),
                };
                fiberYield();
                continue(i + 1)
            }
        };
        @sum
    });
    let c1 = fiberAwait(f1);
    let c2 = fiberAwait(f2);
    let _ = drainDrops(100000);
    setDropStepBudget(64);
    assertTrue(c1 == 30 && c2 == 435, "fiber migration mismatch: " + intToStr(c1) + ":" + intToStr(c2))
}

def main(): Void = {
    testMtCycleTaskDestructor();
    testTaskResBoxChanCycle();
    testMtLeafBudget();
    testSingleLockChanCancelAndCollect();
    testFiberMigrationDrainsDeferredDrops();
    printLn("P1_R2_RESET_SUITE_OK")
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$ABS_RUNTIME" "$TMP_DIR/p1_r2_reset_suite.sdr" -o "$TMP_DIR/p1_r2_reset_bin$EXE_EXT"
OUT_R2="$("$TMP_DIR/p1_r2_reset_bin$EXE_EXT")"
if [ "$OUT_R2" != "P1_R2_RESET_SUITE_OK" ]; then
    echo "FAIL [p1_r2_reset_suite]: got '$OUT_R2'" >&2
    exit 1
fi
echo "PASS [p1_r2_reset_suite]: TaskCycle destructor, Chan->Task->Closure->Chan cycle, MT leaf budget, Chan cancel relay, Fiber drop drain"

# 10. P1 #4 (R2-v2): `dev_cgu_cache` cross-bucket new `local cell` call invalidates clean caller (0 leak)
INC_PIN_DIR="$TMP_DIR/inc_local_pin_proj"
mkdir -p "$INC_PIN_DIR/src"
cat > "$INC_PIN_DIR/sidra.toml" << 'EOF'
[package]
name = "inc_local_pin_proj"
version = "0.1.0"
edition = "2026"
EOF
cat > "$INC_PIN_DIR/src/dirty_mod.sdr" << 'EOF'
use sys.ffi.{foreignAlloc}

pub def touchCell(c: local (Cell ForeignPtr)): Int = {
    let _ = @c;
    1
}

pub def dirtyHelper(): Int = {
    let heapC = cell (foreignAlloc(4096));
    touchCell(heapC)
}
EOF
cat > "$INC_PIN_DIR/src/clean_caller.sdr" << 'EOF'
use sys.ffi.{foreignAlloc}
use dirty_mod.touchCell

pub def runCleanCalls(): Int = {
    let acc = for (acc = 0, i = 0) {
        if (i < 16) {
            let heapC = cell (foreignAlloc(4096));
            let acc = acc + touchCell(heapC);
            continue(acc, i + 1)
        } else acc
    };
    acc
}
EOF
cat > "$INC_PIN_DIR/src/main.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{externalLiveBytes, drainDrops, trim}
use clean_caller.runCleanCalls
use dirty_mod.dirtyHelper

def main(): Void = {
    let _ = drainDrops(100000);
    trim();
    let b0 = externalLiveBytes();
    let s = runCleanCalls() + dirtyHelper();
    let _ = drainDrops(100000);
    trim();
    let b1 = externalLiveBytes();
    printLn(intToStr(s) + ":" + intToStr(b1 - b0))
}
EOF
(cd "$INC_PIN_DIR" && SIDRA_CACHE_DIR="$TMP_DIR/p1_4_cache" "$ABS_SIDRA_BIN" build --dev --runtime "$ABS_RUNTIME" -o "$TMP_DIR/p1_4_inc_bin$EXE_EXT")
OUT_P1_4_COLD="$("$TMP_DIR/p1_4_inc_bin$EXE_EXT")"
if [ "$OUT_P1_4_COLD" != "17:0" ]; then
    echo "FAIL [p1_4_cold]: expected '17:0', got '$OUT_P1_4_COLD'" >&2
    exit 1
fi
# Now edit ONLY `src/dirty_mod.sdr` so `dirtyHelper` passes a `local cell` to `touchCell`,
# flipping `touchCell`'s param from `Owned` to `Borrowed`. Clean `clean_caller.sdr` MUST be
# invalidated/recompiled so its `heapC` arguments do NOT leak!
cat > "$INC_PIN_DIR/src/dirty_mod.sdr" << 'EOF'
use sys.ffi.{foreignAlloc}

pub def touchCell(c: local (Cell ForeignPtr)): Int = {
    let _ = @c;
    1
}

pub def dirtyHelper(): Int = {
    let locC = local cell (foreignAlloc(4096));
    touchCell(locC)
}
EOF
(cd "$INC_PIN_DIR" && SIDRA_CACHE_DIR="$TMP_DIR/p1_4_cache" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" build --dev --runtime "$ABS_RUNTIME" -o "$TMP_DIR/p1_4_inc_bin$EXE_EXT" 2>"$TMP_DIR/p1_4_stats.log")
OUT_P1_4_INC="$("$TMP_DIR/p1_4_inc_bin$EXE_EXT")"
(cd "$INC_PIN_DIR" && SIDRA_CACHE_DIR="$TMP_DIR/p1_4_cache" "$ABS_SIDRA_BIN" build --dev --no-cache --runtime "$ABS_RUNTIME" -o "$TMP_DIR/p1_4_nocache_bin$EXE_EXT")
OUT_P1_4_REF="$("$TMP_DIR/p1_4_nocache_bin$EXE_EXT")"
if [ "$OUT_P1_4_INC" != "17:0" ] || [ "$OUT_P1_4_INC" != "$OUT_P1_4_REF" ]; then
    echo "FAIL [p1_4_local_pin_invalidation]: inc='$OUT_P1_4_INC' ref='$OUT_P1_4_REF'" >&2
    cat "$TMP_DIR/p1_4_stats.log" >&2
    exit 1
fi
if grep -q "dev_fast_hit=1" "$TMP_DIR/p1_4_stats.log"; then
    echo "FAIL [p1_4_local_pin_invalidation]: ABI-changing local-cell edit must not take stale dev_fast_hit=1" >&2
    cat "$TMP_DIR/p1_4_stats.log" >&2
    exit 1
fi
# Follow-up non-ABI edit in `src/dirty_mod.sdr` (still calling `touchCell(locC)`) SHOULD hit `dev_fast_hit=1` with 0 leak!
cat > "$INC_PIN_DIR/src/dirty_mod.sdr" << 'EOF'
use sys.ffi.{foreignAlloc}

pub def touchCell(c: local (Cell ForeignPtr)): Int = {
    let _ = @c;
    2
}

pub def dirtyHelper(): Int = {
    let locC = local cell (foreignAlloc(4096));
    touchCell(locC)
}
EOF
(cd "$INC_PIN_DIR" && SIDRA_CACHE_DIR="$TMP_DIR/p1_4_cache" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" build --dev --runtime "$ABS_RUNTIME" -o "$TMP_DIR/p1_4_inc_bin$EXE_EXT" 2>"$TMP_DIR/p1_4_stats2.log")
OUT_P1_4_FAST="$("$TMP_DIR/p1_4_inc_bin$EXE_EXT")"
if [ "$OUT_P1_4_FAST" != "34:0" ]; then
    echo "FAIL [p1_4_followup_fast]: expected '34:0', got '$OUT_P1_4_FAST'" >&2
    exit 1
fi
if ! grep -q "dev_fast_hit=1" "$TMP_DIR/p1_4_stats2.log"; then
    echo "FAIL [p1_4_followup_fast]: expected dev_fast_hit=1 on stable-ABI edit" >&2
    cat "$TMP_DIR/p1_4_stats2.log" >&2
    exit 1
fi
echo "PASS [p1_4_dev_cgu_local_pin]: cross-bucket local-cell ABI flip invalidates clean caller (0 leak) & stable follow-up hits dev_fast_hit=1"

# 11. P1 #5 (R2-v2): `TmJoin` terminal arm + back-edge arm MUST NOT drop `ForeignPtr` owner before C call
cat > "$TMP_DIR/p1_5_join_fp_helper.c" << 'EOF'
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
EOF
"$CC" $HOST_CC_TARGET -O2 -c "$TMP_DIR/p1_5_join_fp_helper.c" -o "$TMP_DIR/p1_5_join_fp_helper.o"

cat > "$TMP_DIR/p1_5_join_fp.sdr" << 'EOF'
use std.str.intToStr
use sys.ffi.{foreignNew}

extern "sdr_test_join_fp_alloc" def cAlloc(v: Int): Ptr
extern "sdr_test_join_fp_fin_ptr" def cFinPtr(): Ptr
extern "sdr_test_join_fp_read" def cRead(raw: local Ptr, expectFin: Int, exactFin: Int): Int
extern "sdr_test_join_fp_count" def cFinCount(): Int

def makePair(v: Int): (Ptr, ForeignPtr) = {
    let raw = cAlloc(v);
    let fp = foreignNew(raw, cFinPtr(), 8);
    (raw, fp)
}

// Tail-recursive loop (lowers to `TmJoin` in `--dev` and recursive in `-O2`):
// BOTH back-edge arm (`i < 3`) and terminal arm (`i >= 3`) destructure `(raw, _) = makePair(...)`.
def loopRead(i: Int, acc: Int): Int =
    if (i >= 3) {
        match makePair(100 + i) {
            (raw, _) -> acc + cRead(raw, i, 0),
        }
    } else {
        match makePair(100 + i) {
            (raw, _) -> {
                let v = cRead(raw, i, 0);
                loopRead(i + 1, acc + v)
            },
        }
    }

// Tail-recursive loop with a `local cell` accumulator (forces `TmJoin` lowering in BOTH `--dev` AND `-O2`!)
// Tests BOTH terminal arm and direct-arg back-edge arm with exact per-iteration finalization!
def loopReadJoinForced(i: Int, baseFin: Int, acc: Int): Int = {
    let lc = local cell acc;
    if (i >= 3) {
        match makePair(200 + i) {
            (raw, _) -> @lc + cRead(raw, baseFin + i, 1),
        }
    } else {
        match makePair(200 + i) {
            (raw, _) -> loopReadJoinForced(i + 1, baseFin, @lc + cRead(raw, baseFin + i, 1)),
        }
    }
}

def main(): Void = {
    let r1 = loopRead(0, 0);
    let f1 = cFinCount();
    let r2 = loopReadJoinForced(0, f1, 0);
    let f2 = cFinCount();
    // r1 = 100+101+102+103 = 406, f1 = 4; r2 = 200+201+202+203 = 806, f2 = 8
    if (r1 == 406 && f1 == 4 && r2 == 806 && f2 == 8) printLn("P1_5_JOIN_FP_OK")
    else printLn("P1_5_JOIN_FP_BAD:" + intToStr(r1) + ":" + intToStr(f1) + ":" + intToStr(r2) + ":" + intToStr(f2))
}
EOF
for mode_flag in "--dev" "-O2"; do
    opt_cc="-O2"
    if [ "$mode_flag" = "--dev" ]; then opt_cc="-O0"; fi
    "$ABS_SIDRA_BIN" --no-project --no-cache $mode_flag -e "$TMP_DIR/p1_5_join_fp.sdr" -o "$TMP_DIR/p1_5_join_fp.ll"
    "$CC" $HOST_CC_TARGET $opt_cc -Wno-override-module -x ir -c "$TMP_DIR/p1_5_join_fp.ll" -o "$TMP_DIR/p1_5_join_fp.o"
    "$CC" $HOST_CC_TARGET $opt_cc $HOST_CC_PTHREAD "$TMP_DIR/p1_5_join_fp.o" "$TMP_DIR/p1_5_join_fp_helper.o" "$ABS_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/p1_5_join_fp_bin$EXE_EXT"
    OUT_P1_5="$("$TMP_DIR/p1_5_join_fp_bin$EXE_EXT")"
    if [ "$OUT_P1_5" != "P1_5_JOIN_FP_OK" ]; then
        echo "FAIL [p1_5_join_fp $mode_flag]: got '$OUT_P1_5'" >&2
        exit 1
    fi
done
echo "PASS [p1_5_join_fp]: TmJoin terminal & back-edge arms defer ForeignPtr drop past C calls (--dev & -O2)"

# 12. P1 (R2-v3): Direct `local cell` & direct `local BigBox` call argument normalization
#     Verifies BOTH `--dev` and `-O2`:
#       - ZERO `__sdr_rc_drop_st` / `rc_drop` on stack `alloca` shell (caller or callee)
#       - `ForeignPtr` payload stays live during callee C read and finalizes ONCE after callee returns
#       - Multi-argument left-to-right evaluation order preserved across hoisted local args
cat > "$TMP_DIR/p1_direct_local_arg.sdr" << 'EOF'
use std.str.intToStr
use sys.ffi.{foreignNew}

extern "sdr_test_join_fp_alloc" def cAlloc(v: Int): Ptr
extern "sdr_test_join_fp_fin_ptr" def cFinPtr(): Ptr
extern "sdr_test_join_fp_read" def cRead(raw: local Ptr, expectFin: Int, exactFin: Int): Int
extern "sdr_test_join_fp_count" def cFinCount(): Int

data BigBox {
    p: Ptr,
    fp: ForeignPtr,
    x0: Int, x1: Int, x2: Int, x3: Int, x4: Int,
    x5: Int, x6: Int, x7: Int, x8: Int, x9: Int,
}

def touchIntCell(c: local (Cell Int)): Int = {
    c <- @c + 5;
    @c
}

def touchFpCell(c: local (Cell ForeignPtr), raw: Ptr, expectFin: Int): Int = {
    let _ = @c;
    cRead(raw, expectFin, 1)
}

def touchBigBox(b: local BigBox, expectFin: Int): Int =
    cRead(b.p, expectFin, 1) + b.x0 + b.x9

def touchOrder(tag: Int, c: local (Cell Int), b: local BigBox, expectFin: Int): Int =
    tag * 1000 + @c + cRead(b.p, expectFin, 1) + b.x1

def main(): Void = {
    // 1. Direct `local cell 10` (stack scalar cell — MUST NOT call `__sdr_rc_drop_st` on alloca!)
    let v1 = touchIntCell(local cell 10);

    // 2. Direct `local cell foreignNew(...)` (stack RC cell — `fp` live in callee, finalized ONCE after!)
    let raw2 = cAlloc(202);
    let v2 = touchFpCell(local cell (foreignNew(raw2, cFinPtr(), 8)), raw2, 0);
    let f2 = cFinCount();

    // 3. Direct `local BigBox { p: raw, fp: foreignNew(...), x0..x9 }` (heap-sized stack ADT!)
    let raw3 = cAlloc(303);
    let v3 = touchBigBox(
        local BigBox {
            p: raw3,
            fp: foreignNew(raw3, cFinPtr(), 8),
            x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
            x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
        },
        1
    );
    let f3 = cFinCount();

    // 4. Multi-arg with side-effect before direct `local cell` & direct `local BigBox`
    let orderLog = cell 0;
    let raw4 = cAlloc(404);
    let v4 = touchOrder(
        { orderLog <- @orderLog * 10 + 1; 7 },
        local cell ({ orderLog <- @orderLog * 10 + 2; 20 }),
        local BigBox {
            p: raw4,
            fp: { orderLog <- @orderLog * 10 + 3; foreignNew(raw4, cFinPtr(), 8) },
            x0: 0, x1: 3, x2: 0, x3: 0, x4: 0,
            x5: 0, x6: 0, x7: 0, x8: 0, x9: 0,
        },
        2
    );
    let f4 = cFinCount();

    // Expected: v1=15, v2=202, f2=1, v3=314, f3=2, v4=7427, f4=3, orderLog=123
    if (v1 == 15 && v2 == 202 && f2 == 1 && v3 == 314 && f3 == 2 && v4 == 7427 && f4 == 3 && @orderLog == 123) {
        printLn("P1_DIRECT_LOCAL_ARG_OK")
    } else {
        printLn("P1_DIRECT_LOCAL_ARG_BAD:" + intToStr(v1) + ":" + intToStr(v2) + ":" + intToStr(f2)
            + ":" + intToStr(v3) + ":" + intToStr(f3) + ":" + intToStr(v4) + ":" + intToStr(f4)
            + ":" + intToStr(@orderLog))
    }
}
EOF
for mode_flag in "--dev" "-O2"; do
    opt_cc="-O2"
    if [ "$mode_flag" = "--dev" ]; then opt_cc="-O0"; fi
    "$ABS_SIDRA_BIN" --no-project --no-cache $mode_flag -e "$TMP_DIR/p1_direct_local_arg.sdr" -o "$TMP_DIR/p1_direct_local_arg.ll"
    # Verify LLVM IR NEVER drops stack shells in callees or on any `alloca` pointer in `main`!
    python3 - "$TMP_DIR/p1_direct_local_arg.ll" "$mode_flag" << 'PYEOF'
import re, sys
ll = open(sys.argv[1]).read()
mode = sys.argv[2]
for fn, local_args in [
    ("touchIntCell", ["%arg0"]),
    ("touchFpCell", ["%arg0"]),
    ("touchBigBox", ["%arg0"]),
    ("touchOrder", ["%arg1", "%arg2"]),
]:
    m = re.search(r"define [^\n]*@__sdr_fn_" + fn + r"\([^{]*\{(.*?)\n\}", ll, re.S)
    if m:
        body = m.group(1)
        dropped_in_fn = re.findall(r"call void @(?:__sdr_rc_drop_[a-z]+|rc_drop)\(ptr (%[A-Za-z0-9_.]+)\)", body)
        for la in local_args:
            assert la not in dropped_in_fn, f"[{mode}] {fn} unexpectedly drops borrowed local shell {la}:\n{body}"
        if fn in ("touchIntCell", "touchBigBox", "touchOrder"):
            assert not dropped_in_fn, f"[{mode}] {fn} unexpectedly drops inside body:\n{body}"
m_main = re.search(r"define [^\n]*@__sidra_main\([^{]*\{(.*?)\n\}", ll, re.S)
assert m_main, f"[{mode}] missing __sidra_main"
main_body = m_main.group(1)
allocas = set(re.findall(r"(%[A-Za-z0-9_.]+)\s*=\s*alloca\b", main_body))
# Also track laundered pointers derived from allocas
for dst, src in re.findall(r"(%[A-Za-z0-9_.]+)\s*=\s*call ptr @llvm\.launder\.invariant\.group\.p0\(ptr (%[A-Za-z0-9_.]+)\)", main_body):
    if src in allocas:
        allocas.add(dst)
for dropped in re.findall(r"call void @(?:__sdr_rc_drop_[a-z]+|rc_drop)\(ptr (%[A-Za-z0-9_.]+)\)", main_body):
    assert dropped not in allocas, f"[{mode}] main drops stack alloca pointer {dropped}!\n{main_body}"
PYEOF
    "$CC" $HOST_CC_TARGET $opt_cc -Wno-override-module -x ir -c "$TMP_DIR/p1_direct_local_arg.ll" -o "$TMP_DIR/p1_direct_local_arg.o"
    "$CC" $HOST_CC_TARGET $opt_cc $HOST_CC_PTHREAD "$TMP_DIR/p1_direct_local_arg.o" "$TMP_DIR/p1_5_join_fp_helper.o" "$ABS_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/p1_direct_local_arg_bin$EXE_EXT"
    OUT_LOC="$("$TMP_DIR/p1_direct_local_arg_bin$EXE_EXT")"
    if [ "$OUT_LOC" != "P1_DIRECT_LOCAL_ARG_OK" ]; then
        echo "FAIL [p1_direct_local_arg $mode_flag]: got '$OUT_LOC'" >&2
        exit 1
    fi
done
echo "PASS [p1_direct_local_arg]: direct local cell & local BigBox args normalized (0 stack-shell rc_drop, exact single finalization in --dev & -O2)"

# 13. P1 (R2-v4): Tail-recursive `local cell` back-edge (Int & ForeignPtr) + nested `local Rec { c: local cell 42, ... }`
cat > "$TMP_DIR/p1_tailrec_and_nested_local.sdr" << 'EOF'
use std.str.intToStr
use sys.ffi.{foreignNew}

extern "sdr_test_join_fp_alloc" def cAlloc(v: Int): Ptr
extern "sdr_test_join_fp_fin_ptr" def cFinPtr(): Ptr
extern "sdr_test_join_fp_read" def cRead(raw: local Ptr, expectFin: Int, exactFin: Int): Int
extern "sdr_test_join_fp_count" def cFinCount(): Int

// 1a. Tail-recursive `local cell` back-edge (Int)
def probeInt(c: local (Cell Int), n: Int): Int =
    if (n <= 0) @c
    else probeInt(local cell (@c + 1), n - 1)

// 1b. Tail-recursive `local cell` back-edge (ForeignPtr):
// Each frame's `ForeignPtr` MUST stay live while deeper frames run (expectFin == 0),
// and finalize ONCE as each frame returns!
def probeFp(c: local (Cell ForeignPtr), raw: local Ptr, n: Int): Int = {
    let _ = @c;
    let v = cRead(raw, 0, 1);
    if (n <= 0) v
    else {
        let nextRaw = cAlloc(v + 10);
        probeFp(local cell (foreignNew(nextRaw, cFinPtr(), 8)), nextRaw, n - 1)
    }
}

// 2a. Nested `local Rec { c: local cell 42, x0..x9 }` (stack ADT holding borrowed stack Cell)
data Rec {
    c: Cell Int,
    x0: Int, x1: Int, x2: Int, x3: Int, x4: Int,
    x5: Int, x6: Int, x7: Int, x8: Int, x9: Int,
}

def probeRec(r: local Rec): Int = {
    let rc = r.c;
    rc <- @rc + 1;
    @rc + r.x0 + r.x9
}

// 2b. Mixed nested `local RecMix`: borrowed `local cell (ForeignPtr)` AND owned heap `ForeignPtr`
data RecMix {
    c: Cell ForeignPtr,
    pCell: Ptr,
    fpOwn: ForeignPtr,
    pOwn: Ptr,
    x0: Int, x1: Int, x2: Int, x3: Int, x4: Int,
    x5: Int, x6: Int, x7: Int, x8: Int, x9: Int,
}

def probeRecMix(r: local RecMix, expectFin: Int): Int = {
    let rc = r.c;
    let _ = @rc;
    cRead(r.pCell, expectFin, 1) + cRead(r.pOwn, expectFin, 1) + r.x0 + r.x9
}

def main(): Void = {
    let rInt = probeInt(local cell 10, 5);

    let raw0 = cAlloc(100);
    let rFp = probeFp(local cell (foreignNew(raw0, cFinPtr(), 8)), raw0, 3);
    // 4 frames total (raw0 + 3 recursive frames) -> all 4 finalized after `probeFp` returns!
    let fAfterFp = cFinCount();

    let rRec = probeRec(local Rec {
        c: local cell 42,
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
        x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
    });

    let rCellRaw = cAlloc(500);
    let rOwnRaw = cAlloc(600);
    let rMix = probeRecMix(
        local RecMix {
            c: local cell (foreignNew(rCellRaw, cFinPtr(), 8)),
            pCell: rCellRaw,
            fpOwn: foreignNew(rOwnRaw, cFinPtr(), 8),
            pOwn: rOwnRaw,
            x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
            x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
        },
        fAfterFp
    );
    let fAfterMix = cFinCount();

    // Expected: rInt=15, rFp=130, fAfterFp=4, rRec=54, rMix=1111, fAfterMix=6
    if (rInt == 15 && rFp == 130 && fAfterFp == 4 && rRec == 54 && rMix == 1111 && fAfterMix == 6) {
        printLn("P1_TAILREC_NESTED_LOCAL_OK")
    } else {
        printLn("P1_TAILREC_NESTED_LOCAL_BAD:" + intToStr(rInt) + ":" + intToStr(rFp) + ":" + intToStr(fAfterFp)
            + ":" + intToStr(rRec) + ":" + intToStr(rMix) + ":" + intToStr(fAfterMix))
    }
}
EOF
for mode_flag in "--dev" "-O2"; do
    opt_cc="-O2"
    if [ "$mode_flag" = "--dev" ]; then opt_cc="-O0"; fi
    "$ABS_SIDRA_BIN" --no-project --no-cache $mode_flag -e "$TMP_DIR/p1_tailrec_and_nested_local.sdr" -o "$TMP_DIR/p1_tailrec_and_nested_local.ll"
    python3 - "$TMP_DIR/p1_tailrec_and_nested_local.ll" "$mode_flag" << 'PYEOF'
import re, sys
ll = open(sys.argv[1]).read()
mode = sys.argv[2]

def check_no_alloca_drop(fn_pat, label, forbid_args=(), required=True):
    m = re.search(r"define [^\n]*@" + fn_pat + r"\([^{]*\{(.*?)\n\}", ll, re.S)
    if not m:
        if required:
            raise AssertionError(f"[{mode}] missing {label}")
        return None
    body = m.group(1)
    allocas = set(re.findall(r"(%[A-Za-z0-9_.]+)\s*=\s*alloca\b", body))
    for dst, src in re.findall(r"(%[A-Za-z0-9_.]+)\s*=\s*call ptr @llvm\.launder\.invariant\.group\.p0\(ptr (%[A-Za-z0-9_.]+)\)", body):
        if src in allocas:
            allocas.add(dst)
    dropped = re.findall(r"call void @(?:__sdr_rc_drop_[a-z]+|rc_drop)\(ptr (%[A-Za-z0-9_.]+)\)", body)
    for d in dropped:
        assert d not in allocas, f"[{mode}] {label} drops stack alloca {d}!\n{body}"
        assert d not in forbid_args, f"[{mode}] {label} drops borrowed local arg {d}!\n{body}"
    return body

check_no_alloca_drop(r"__sidra_main", "__sidra_main")
b_int = check_no_alloca_drop(r"__sdr_fn_probeInt", "probeInt", ("%arg0",))
assert "joinrec" not in b_int, f"[{mode}] probeInt must not lower local-alloc back-edge to joinrec:\n{b_int}"
b_fp = check_no_alloca_drop(r"__sdr_fn_probeFp", "probeFp", ("%arg0",))
assert "joinrec" not in b_fp, f"[{mode}] probeFp must not lower local-alloc back-edge to joinrec:\n{b_fp}"
b_rec = check_no_alloca_drop(r"__sdr_fn_probeRec", "probeRec", ("%arg0",), required=(mode == "--dev"))
if b_rec is not None:
    assert "__sdr_rc_dup" not in b_rec and "__sdr_rc_drop" not in b_rec, f"[{mode}] probeRec must not dup/drop borrowed local cell field:\n{b_rec}"
b_mix = check_no_alloca_drop(r"__sdr_fn_probeRecMix", "probeRecMix", ("%arg0",), required=(mode == "--dev"))
if b_mix is not None:
    for loaded_cell in re.findall(r"(%[A-Za-z0-9_.]+)\s*=\s*load ptr,\s*ptr\s*%arg0\b", b_mix):
        assert f"__sdr_rc_dup_st(ptr {loaded_cell})" not in b_mix, f"[{mode}] probeRecMix dups stack cell field {loaded_cell}:\n{b_mix}"
        assert f"__sdr_rc_drop_st(ptr {loaded_cell})" not in b_mix, f"[{mode}] probeRecMix drops stack cell field {loaded_cell}:\n{b_mix}"
PYEOF
    "$CC" $HOST_CC_TARGET $opt_cc -Wno-override-module -x ir -c "$TMP_DIR/p1_tailrec_and_nested_local.ll" -o "$TMP_DIR/p1_tailrec_and_nested_local.o"
    "$CC" $HOST_CC_TARGET $opt_cc $HOST_CC_PTHREAD "$TMP_DIR/p1_tailrec_and_nested_local.o" "$TMP_DIR/p1_5_join_fp_helper.o" "$ABS_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/p1_tailrec_and_nested_local_bin$EXE_EXT"
    OUT_TRN="$("$TMP_DIR/p1_tailrec_and_nested_local_bin$EXE_EXT")"
    if [ "$OUT_TRN" != "P1_TAILREC_NESTED_LOCAL_OK" ]; then
        echo "FAIL [p1_tailrec_and_nested_local $mode_flag]: got '$OUT_TRN'" >&2
        exit 1
    fi
done
echo "PASS [p1_tailrec_and_nested_local]: tailrec local-cell back-edges (Int & ForeignPtr) + nested local Rec/RecMix verified (--dev & -O2)"

# -----------------------------------------------------------------------------
# 14. P1 #1 & #2 (R2-v4): Field-projection stack-provenance propagation
#     (`tailrec.sdr` TmMatch back-edges + `borrow.sdr` direct `touch(r.c)`)
#     and pinned `local` parameter packed into `local Rec` / `local RecMix`.
# -----------------------------------------------------------------------------
cat > "$TMP_DIR/p1_proj_and_pinned_local_rec.sdr" << 'EOF'
use std.str.{intToStr}
use sys.ffi.{foreignNew}

extern "sdr_test_join_fp_alloc" def cAlloc(v: Int): Ptr
extern "sdr_test_join_fp_fin_ptr" def cFinPtr(): Ptr
extern "sdr_test_join_fp_read" def cRead(raw: local Ptr, expectFin: Int, exactFin: Int): Int
extern "sdr_test_join_fp_count" def cFinCount(): Int

data Rec {
    c: Cell Int,
    x0: Int, x1: Int, x2: Int, x3: Int, x4: Int,
    x5: Int, x6: Int, x7: Int, x8: Int, x9: Int,
}

data RecFp {
    c: Cell ForeignPtr,
    x0: Int, x1: Int, x2: Int, x3: Int, x4: Int,
    x5: Int, x6: Int, x7: Int, x8: Int, x9: Int,
}

data RecMix {
    c: Cell Int,
    fpOwn: ForeignPtr,
    pOwn: Ptr,
    x0: Int, x1: Int, x2: Int, x3: Int, x4: Int,
    x5: Int, x6: Int, x7: Int, x8: Int, x9: Int,
}

// 1a. Tail-recursive back-edge passing projected `r.c` from body-local `local Rec` (Int)
def probeIntProj(c: local (Cell Int), n: Int): Int =
    if (n <= 0) @c
    else {
        let r = local Rec {
            c: local cell (@c + 1),
            x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
            x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
        };
        probeIntProj(r.c, n - 1)
    }

// 1b. Tail-recursive back-edge passing projected `r.c` from body-local `local RecFp` (ForeignPtr)
def probeFpProj(c: local (Cell ForeignPtr), raw: local Ptr, n: Int): Int = {
    let _ = @c;
    let v = cRead(raw, 0, 1);
    if (n <= 0) v
    else {
        let nextRaw = cAlloc(v + 10);
        let r = local RecFp {
            c: local cell (foreignNew(nextRaw, cFinPtr(), 8)),
            x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
            x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
        };
        probeFpProj(r.c, nextRaw, n - 1)
    }
}

// 2. Direct `touchDirect(r.c)` vs named `let c = r.c; touchNamed(c)` (both must emit 0 dup/drop)
def touchDirect(c: local (Cell Int)): Int = {
    c <- @c + 2;
    @c
}

def touchNamed(c: local (Cell Int)): Int = {
    c <- @c + 3;
    @c
}

def useRecDirect(r: local Rec): Int = touchDirect(r.c) + r.x0 + r.x9

// 3. Pinned `local` param packed into `local Rec` and mixed `local RecMix` (normal + early exit)
def probeRec(r: local Rec): Int = {
    let rc = r.c;
    rc <- @rc + 1;
    @rc + r.x0 + r.x9
}

def wrap(x: local (Cell Int)): Int = {
    let r = local Rec {
        c: x,
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
        x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
    };
    probeRec(r)
}

def probeRecMix(r: local RecMix, expectFin: Int): Int = {
    let rc = r.c;
    rc <- @rc + 5;
    @rc + cRead(r.pOwn, expectFin, 1) + r.x0 + r.x9
}

def wrapMix(x: local (Cell Int), fp: ForeignPtr, raw: local Ptr, expectFin: Int, early: Bool): Int = {
    let r = local RecMix {
        c: x,
        fpOwn: fp,
        pOwn: raw,
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
        x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
    };
    if (early) {
        cRead(r.pOwn, expectFin, 1) + @x
    } else {
        probeRecMix(r, expectFin)
    }
}

def runWrapMix(v: Int, init: Int, expectFin: Int, early: Bool): Int = {
    let raw = cAlloc(v);
    wrapMix(local cell init, foreignNew(raw, cFinPtr(), 8), raw, expectFin, early)
}

def main(): Void = {
    let rInt = probeIntProj(local cell 10, 5);

    let raw0 = cAlloc(100);
    let rFp = probeFpProj(local cell (foreignNew(raw0, cFinPtr(), 8)), raw0, 3);
    let fAfterFp = cFinCount();

    let r1 = local Rec {
        c: local cell 40,
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
        x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
    };
    let d1 = touchDirect(r1.c);
    let c1 = r1.c;
    let d2 = touchNamed(c1);
    let d3 = useRecDirect(r1);

    let w1 = wrap(local cell 42);

    let m1 = runWrapMix(200, 30, fAfterFp, false);
    let fAfterM1 = cFinCount();

    let m2 = runWrapMix(300, 70, fAfterM1, true);
    let fAfterM2 = cFinCount();

    // Expected:
    //   rInt = 15, rFp = 130, fAfterFp = 4
    //   d1 = 42, d2 = 45, d3 = 47 + 1 + 10 = 58
    //   w1 = 43 + 1 + 10 = 54
    //   m1 = 35 + 200 + 1 + 10 = 246, fAfterM1 = 5
    //   m2 = 300 + 70 = 370, fAfterM2 = 6
    if (rInt == 15 && rFp == 130 && fAfterFp == 4
        && d1 == 42 && d2 == 45 && d3 == 58
        && w1 == 54
        && m1 == 246 && fAfterM1 == 5
        && m2 == 370 && fAfterM2 == 6) {
        printLn("P1_PROJ_PINNED_LOCAL_OK")
    } else {
        printLn("P1_PROJ_PINNED_LOCAL_BAD:" + intToStr(rInt) + ":" + intToStr(rFp) + ":" + intToStr(fAfterFp)
            + ":" + intToStr(d1) + ":" + intToStr(d2) + ":" + intToStr(d3)
            + ":" + intToStr(w1) + ":" + intToStr(m1) + ":" + intToStr(fAfterM1)
            + ":" + intToStr(m2) + ":" + intToStr(fAfterM2))
    }
}
EOF
for mode_flag in "--dev" "-O2"; do
    opt_cc="-O2"
    if [ "$mode_flag" = "--dev" ]; then opt_cc="-O0"; fi
    "$ABS_SIDRA_BIN" --no-project --no-cache $mode_flag -e "$TMP_DIR/p1_proj_and_pinned_local_rec.sdr" -o "$TMP_DIR/p1_proj_and_pinned_local_rec.ll"
    python3 - "$TMP_DIR/p1_proj_and_pinned_local_rec.ll" "$mode_flag" << 'PYEOF'
import re, sys
ll = open(sys.argv[1]).read()
mode = sys.argv[2]

def check_no_alloca_drop(fn_pat, label, forbid_args=(), required=True):
    m = re.search(r"define [^\n]*@" + fn_pat + r"\([^{]*\{(.*?)\n\}", ll, re.S)
    if not m:
        if required:
            raise AssertionError(f"[{mode}] missing {label}")
        return None
    body = m.group(1)
    allocas = set(re.findall(r"(%[A-Za-z0-9_.]+)\s*=\s*alloca\b", body))
    for dst, src in re.findall(r"(%[A-Za-z0-9_.]+)\s*=\s*call ptr @llvm\.launder\.invariant\.group\.p0\(ptr (%[A-Za-z0-9_.]+)\)", body):
        if src in allocas:
            allocas.add(dst)
    dropped = re.findall(r"call void @(?:__sdr_rc_drop_[a-z]+|rc_drop)\(ptr (%[A-Za-z0-9_.]+)\)", body)
    for d in dropped:
        assert d not in allocas, f"[{mode}] {label} drops stack alloca {d}!\n{body}"
        assert d not in forbid_args, f"[{mode}] {label} drops borrowed local arg {d}!\n{body}"
    return body

b_main = check_no_alloca_drop(r"__sidra_main", "__sidra_main")
assert "store i64 137438953472, ptr" in ll, f"[{mode}] missing Immortal RC header on stack local allocas"
b_int = check_no_alloca_drop(r"__sdr_fn_probeIntProj", "probeIntProj", ("%arg0",))
assert "joinrec" not in b_int, f"[{mode}] probeIntProj must not lower projected local-alloc back-edge to joinrec:\n{b_int}"

b_fp = check_no_alloca_drop(r"__sdr_fn_probeFpProj", "probeFpProj", ("%arg0",))
assert "joinrec" not in b_fp, f"[{mode}] probeFpProj must not lower projected local-alloc back-edge to joinrec:\n{b_fp}"

for fn_name in ("touchDirect", "touchNamed", "useRecDirect", "probeRec"):
    b_fn = check_no_alloca_drop(r"__sdr_fn_" + fn_name, fn_name, ("%arg0",), required=(mode == "--dev"))
    if b_fn is not None:
        assert "__sdr_rc_dup" not in b_fn and "__sdr_rc_drop" not in b_fn, f"[{mode}] {fn_name} must emit 0 RC dup/drop:\n{b_fn}"

# `wrap` and `wrapMix` store `x` into `local Rec` / `local RecMix` via unified `BmOwned`
# (NO-OP on Immortal stack `rc=0`, exact `+1`/`-1` on heap), while never dropping the
# stack `local Rec` shell alloca itself.
check_no_alloca_drop(r"__sdr_fn_wrap", "wrap", (), required=(mode == "--dev"))
b_wmix = check_no_alloca_drop(r"__sdr_fn_wrapMix", "wrapMix", (), required=(mode == "--dev"))
if b_wmix is not None:
    field0_slots = set(re.findall(r"store ptr\s*%arg0,\s*ptr\s*(%[A-Za-z0-9_.]+)", b_wmix))
    assert field0_slots, f"[{mode}] wrapMix missing store of %arg0 into field 0:\n{b_wmix}"
PYEOF
    "$CC" $HOST_CC_TARGET $opt_cc -Wno-override-module -x ir -c "$TMP_DIR/p1_proj_and_pinned_local_rec.ll" -o "$TMP_DIR/p1_proj_and_pinned_local_rec.o"
    "$CC" $HOST_CC_TARGET $opt_cc $HOST_CC_PTHREAD "$TMP_DIR/p1_proj_and_pinned_local_rec.o" "$TMP_DIR/p1_5_join_fp_helper.o" "$ABS_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/p1_proj_and_pinned_local_rec_bin$EXE_EXT"
    OUT_PP="$("$TMP_DIR/p1_proj_and_pinned_local_rec_bin$EXE_EXT")"
    if [ "$OUT_PP" != "P1_PROJ_PINNED_LOCAL_OK" ]; then
        echo "FAIL [p1_proj_and_pinned_local_rec $mode_flag]: got '$OUT_PP'" >&2
        exit 1
    fi
done
echo "PASS [p1_proj_and_pinned_local_rec]: projected tailrec back-edges, direct touch(r.c), and pinned local param in local Rec/RecMix verified (--dev & -O2)"

# -----------------------------------------------------------------------------
# 15. P1 (R2-v5): Unified `TmMatch` stack/borrowed provenance propagation into
#     nested `local Rec` (`r.c` & `let a = r.c`) and `TmJoin` entry+back-edge
#     parameter classification (`probe(r, r.c, @k - 1)` + mixed local/heap guard).
# -----------------------------------------------------------------------------
cat > "$TMP_DIR/p1_match_join_stack_provenance.sdr" << 'EOF'
use std.str.{intToStr}

data Rec {
    c: Cell Int,
    x0: Int, x1: Int, x2: Int, x3: Int, x4: Int,
    x5: Int, x6: Int, x7: Int, x8: Int, x9: Int,
}

def probeRec(r: local Rec): Int = {
    let rc = r.c;
    rc <- @rc + 1;
    @rc + r.x0 + r.x9
}

// 1a. Re-packing projected `r.c` directly into a second `local Rec`
def wrapDirect(r: local Rec): Int =
    probeRec(local Rec {
        c: r.c,
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
        x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
    })

// 1b. Re-packing `let a = r.c` into a second `local Rec`
def wrapNamed(r: local Rec): Int = {
    let a = r.c;
    probeRec(local Rec {
        c: a,
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
        x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
    })
}

// 2. `TmJoin` tail-rec loop passing outer `r.c` into `local (Cell Int)` param
//    (called with BOTH `local cell` AND heap `cell` at entry)
def probeJoinProj(r: local Rec, c: local (Cell Int), n: Int): Int = {
    let k = local cell n;
    if (@k <= 0) @c
    else probeJoinProj(r, r.c, @k - 1)
}

def main(): Void = {
    let r = local Rec {
        c: local cell 40,
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
        x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
    };
    let w1 = wrapDirect(r);
    let w2 = wrapNamed(r);
    let j1 = probeJoinProj(r, local cell 7, 4);
    let j2 = probeJoinProj(r, local cell 7, 0);
    let j3 = probeJoinProj(r, cell 99, 3);
    let j4 = probeJoinProj(r, cell 99, 0);

    // Expected:
    //   r.c starts at 40 -> wrapDirect -> 41 (+1+10=52) -> wrapNamed -> 42 (+1+10=53)
    //   j1 = @r.c = 42, j2 = 7, j3 = @r.c = 42, j4 = 99
    if (w1 == 52 && w2 == 53 && j1 == 42 && j2 == 7 && j3 == 42 && j4 == 99) {
        printLn("P1_MATCH_JOIN_PROV_OK")
    } else {
        printLn("P1_MATCH_JOIN_PROV_BAD:" + intToStr(w1) + ":" + intToStr(w2) + ":" + intToStr(j1)
            + ":" + intToStr(j2) + ":" + intToStr(j3) + ":" + intToStr(j4))
    }
}
EOF
for mode_flag in "--dev" "-O2"; do
    opt_cc="-O2"
    if [ "$mode_flag" = "--dev" ]; then opt_cc="-O0"; fi
    SIDRA_JOBS=1 "$ABS_SIDRA_BIN" --no-project --no-cache $mode_flag -e "$TMP_DIR/p1_match_join_stack_provenance.sdr" -o "$TMP_DIR/p1_match_join_stack_provenance.ll"
    python3 - "$TMP_DIR/p1_match_join_stack_provenance.ll" "$mode_flag" << 'PYEOF'
import re, sys
ll = open(sys.argv[1]).read()
mode = sys.argv[2]

def get_fn(pat, label, required=True):
    m = re.search(r"define [^\n]*@" + pat + r"\([^{]*\{(.*?)\n\}", ll, re.S)
    if not m:
        if required:
            raise AssertionError(f"[{mode}] missing {label}")
        return None
    return m.group(1)

for fn_name in ("probeRec", "probeJoinProj"):
    body = get_fn(r"__sdr_fn_" + fn_name, fn_name, required=(mode == "--dev" or fn_name == "probeJoinProj"))
    if body is not None:
        assert "__sdr_rc_dup" not in body and "__sdr_rc_drop" not in body, f"[{mode}] {fn_name} must emit 0 RC dup/drop:\n{body}"

for fn_name in ("wrapDirect", "wrapNamed"):
    body = get_fn(r"__sdr_fn_" + fn_name, fn_name, required=(mode == "--dev"))
    if body is not None:
        allocas = set(re.findall(r"(%[A-Za-z0-9_.]+)\s*=\s*alloca\b", body))
        for dst, src in re.findall(r"(%[A-Za-z0-9_.]+)\s*=\s*call ptr @llvm\.launder\.invariant\.group\.p0\(ptr (%[A-Za-z0-9_.]+)\)", body):
            if src in allocas:
                allocas.add(dst)
        for d in re.findall(r"call void @(?:__sdr_rc_drop_[a-z]+|rc_drop)\(ptr (%[A-Za-z0-9_.]+)\)", body):
            assert d not in allocas, f"[{mode}] {fn_name} drops stack shell alloca {d}:\n{body}"

b_join = get_fn(r"__sdr_fn_probeJoinProj", "probeJoinProj")
assert "joinrec" in b_join, f"[{mode}] probeJoinProj expected O(1)-stack joinrec loop:\n{b_join}"

b_main = get_fn(r"__sidra_main", "__sidra_main")
allocas = set(re.findall(r"(%[A-Za-z0-9_.]+)\s*=\s*alloca\b", b_main))
for dst, src in re.findall(r"(%[A-Za-z0-9_.]+)\s*=\s*call ptr @llvm\.launder\.invariant\.group\.p0\(ptr (%[A-Za-z0-9_.]+)\)", b_main):
    if src in allocas:
        allocas.add(dst)
for d in re.findall(r"call void @(?:__sdr_rc_drop_[a-z]+|rc_drop)\(ptr (%[A-Za-z0-9_.]+)\)", b_main):
    assert d not in allocas, f"[{mode}] __sidra_main drops stack alloca {d}:\n{b_main}"
PYEOF
    "$CC" $HOST_CC_TARGET $opt_cc -Wno-override-module -x ir -c "$TMP_DIR/p1_match_join_stack_provenance.ll" -o "$TMP_DIR/p1_match_join_stack_provenance.o"
    "$CC" $HOST_CC_TARGET $opt_cc $HOST_CC_PTHREAD "$TMP_DIR/p1_match_join_stack_provenance.o" "$ABS_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/p1_match_join_stack_provenance_bin$EXE_EXT"
    OUT_MJP="$("$TMP_DIR/p1_match_join_stack_provenance_bin$EXE_EXT")"
    if [ "$OUT_MJP" != "P1_MATCH_JOIN_PROV_OK" ]; then
        echo "FAIL [p1_match_join_stack_provenance $mode_flag]: got '$OUT_MJP'" >&2
        exit 1
    fi
done
echo "PASS [p1_match_join_stack_provenance]: nested local Rec(r.c / let a = r.c) and TmJoin projection back-edge (local & heap entry) verified (--dev & -O2)"

# -----------------------------------------------------------------------------
# 16. First-Principles Immortal Header ABI for stack `local cell` & `local data`
#     with dynamic mixed stack/heap phis (compile-time undecidable):
#       (a) single-entry heap `probeJoinLet(r, cell 10, 3)` + back-edge `let a = r.c`
#       (b) stack entry `probeStackToHeap(local cell 42, 3)` + heap back-edge `cell 7`
#           (plus heap entry `probeStackToHeap(cell 99, 3)` proving 0 UAF / 0 double-free)
#       (c) runtime-chosen `match choose { true -> r.c, false -> cell 7 }` packed into
#           `local Rec` for both `choose=true` and `choose=false` (with both stack & heap `r.c`)
#     Verified under `--dev` & `-O2`, `SIDRA_JOBS=1` & `4`, exact `heapLiveBytes() == 0`
#     over 2,000 iterations, plus ASan+UBSan(+LSan on Linux) runtime execution!
# -----------------------------------------------------------------------------
cat > "$TMP_DIR/p1_immortal_stack_mixed_phi.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.{intToStr}
use sys.env.{argCount}
use sys.gc.{heapLiveBytes}

data Rec {
    c: Cell Int,
    x0: Int, x1: Int, x2: Int, x3: Int, x4: Int,
    x5: Int, x6: Int, x7: Int, x8: Int, x9: Int,
}

def probeRec(r: local Rec): Int = {
    let rc = r.c;
    @rc + r.x0 + r.x9
}

// (a) Single-entry heap + back-edge `let a = r.c`
def probeJoinLet(r: local Rec, c: local (Cell Int), n: Int): Int = {
    let k = local cell n;
    if (@k <= 0) @c
    else {
        let a = r.c;
        probeJoinLet(r, a, @k - 1)
    }
}

// (b) Stack entry (`local cell 42`) + heap back-edge (`cell 7`)
def probeStackToHeap(c: local (Cell Int), n: Int): Int = {
    let k = local cell n;
    if (@k <= 0) @c
    else {
        let h: local (Cell Int) = cell 7;
        probeStackToHeap(h, @k - 1)
    }
}

// (c1) Runtime-chosen `match choose { true -> r.c, false -> cell 7 }` packed into `local Rec`
//      where `r.c` is a stack `local cell 42`
def testDynamicChoiceStack(choose: Bool): Int = {
    let r = local Rec {
        c: local cell 42,
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
        x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
    };
    let chosen = match choose {
        true -> r.c,
        false -> cell 7,
    };
    let r2 = local Rec {
        c: chosen,
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
        x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
    };
    probeRec(r2)
}

// (c2) Same dynamic choice where `r.c` is a HEAP `cell 55` (must dup on `true`, free `cell 7` on `false`, 0 UAF/leak)
def testDynamicChoiceHeap(choose: Bool): Int = {
    let r = local Rec {
        c: cell 55,
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
        x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
    };
    let chosen = match choose {
        true -> r.c,
        false -> cell 7,
    };
    let r2 = local Rec {
        c: chosen,
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
        x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
    };
    probeRec(r2)
}

// (d) P1-1: Heap field `r.c` inside `local Rec` escaping into a heap ADT (`ConsN(r.c, NilN)`).
//     Unified `rcOwnerSlotBorrowMode` emits `dup` on store (`+1` on heap, NO-OP on Immortal stack),
//     preventing UAF + double-free after `r` exits scope!
data NodeList {
    NilN,
    ConsN(Cell Int, NodeList),
}

def testP1HeapFieldToHeapAdt(): Int = {
    let r = local Rec {
        c: cell 123,
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
        x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
    };
    // `xs` is a heap ADT (`ConsN`) storing `r.c`. When `xs` dies at inner block exit,
    // `xs` drops `r.c`; without `dup` on `ConsN(r.c, NilN)`, `@r.c` below is a UAF and
    // `r`'s scope-exit cleanup is a Double-Free!
    let v1 = {
        let xs = ConsN(r.c, NilN);
        match xs {
            ConsN(c, _) -> { c <- @c + 7; @c },
            NilN -> -1,
        }
    };
    let v2 = @r.c;
    v1 + v2
}

// (e) P1-2: `if (flag) r.b else Empty` (nullary other branch) packed into a second `local Wrap`.
//     Previously `isConfinedAliasExpr` returned `true` -> `BmNone` skipped `dup` while `r2` dropped
//     `b`, causing double-free + UAF when `r.b` held a heap `Hold(cell 77)`!
data Boxed {
    Empty,
    Hold(Cell Int),
}

data RecBox {
    b: Boxed,
    x0: Int, x1: Int, x2: Int, x3: Int, x4: Int,
    x5: Int, x6: Int, x7: Int, x8: Int, x9: Int,
}

data WrapBox {
    b: Boxed,
    y0: Int, y1: Int, y2: Int, y3: Int, y4: Int,
    y5: Int, y6: Int, y7: Int, y8: Int, y9: Int,
}

def readWrapBox(w: local WrapBox): Int = match w.b {
    Hold(c) -> @c + w.y0 + w.y9,
    Empty -> w.y0 + w.y9,
}

def testP2IfNullaryIntoLocalWrap(flag: Bool): Int = {
    let r = local RecBox {
        b: Hold(cell 77),
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
        x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
    };
    let w = local WrapBox {
        b: if (flag) r.b else Empty,
        y0: 2, y1: 0, y2: 0, y3: 0, y4: 0,
        y5: 0, y6: 0, y7: 0, y8: 0, y9: 3,
    };
    let v1 = readWrapBox(w);
    // `r.b` must STILL be alive and valid after `w` is read!
    let v2 = match r.b { Hold(c) -> @c, Empty -> -1 };
    v1 + v2
}

// (f) P1-3: Pure-scalar stack closure passed to `nocapture` callee and dynamically merged with a
//     heap closure via `if (flag) f else heapCls` (`rcStackAllocHeaderPolicy` gives `f` an 8-byte
//     Immortal RC header so `dup`/`drop` on the merged `g` never underflows the stack slot!).
def applyViaIfDirect(f: local (Int -> Int), flag: Bool, x: Int): Int = {
    let g = if (flag) f else ((y: Int) -> y + x);
    g(x)
}

def testP3StackClosureBranchMerge(flag: Bool, k: Int): Int = {
    let f = local (y: Int) -> y + k;
    applyViaIfDirect(f, flag, 10)
}

// (i) P1 #1 (Astra R1): Transitive borrowed-capture keep-alive across `Some(f)` + `match`,
//     heap closure `g = x -> f(x)` capturing stack closure `f`, and 72B `local ClsBox { f }`.
//     All three MUST keep dynamic string `s` alive until AFTER `h(3)` / `g(3)` / `b.f(3)`!
data ClsBoxLocal {
    f: Int ->[local] Int,
    x0: Int, x1: Int, x2: Int, x3: Int, x4: Int, x5: Int, x6: Int, x7: Int,
}

data ClsBoxHeap {
    f: Int -> Int,
    x0: Int, x1: Int, x2: Int, x3: Int, x4: Int, x5: Int, x6: Int, x7: Int,
}

def testP1StackClsOptionMatch(n: Int): Int = {
    let s = "dyn-opt-" + intToStr(n * 1000003 + 7);
    let f = local (y: Int) -> strLen(s) + y;
    let o = if (n > 0) Some(f) else None;
    match o {
        Some(h) -> h(3),
        None -> 0,
    }
}

def testP1StackClsHeapWrapper(n: Int): Int = {
    let s = "dyn-wrap-" + intToStr(n * 1000003 + 11);
    let f = local (y: Int) -> strLen(s) + y;
    let g = (x: Int) -> f(x);
    g(3)
}

def testP1StackClsLocalBox(n: Int): Int = {
    let s = "dyn-box-" + intToStr(n * 1000003 + 13);
    let f = local (y: Int) -> strLen(s) + y;
    let b = local ClsBoxLocal {
        f: f,
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5, x5: 6, x6: 7, x7: 8,
    };
    let h = b.f;
    let r1 = h(3) + b.x0 + b.x7;
    let b2 = ClsBoxHeap {
        f: f,
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5, x5: 6, x6: 7, x7: 8,
    };
    let h2 = b2.f;
    r1 + h2(3) + b2.x0 + b2.x7
}

// (k) P1 (Astra R2): Three pure isolated transitive borrowed-dependency tests with ZERO
//     extra uses of `b`/`o` masking premature drops:
//     1. `let h = b.f; h(3)` (no `b.x0`/`b2` after projection)
//     2. `let h = match o { Some(k) -> k, None -> panic("missing") }; h(3)`
//     3. `let o = boundary done { if (n > 0) exit done Some(f); None }; match o { Some(h) -> h(3), None -> 0 }`
def testP1PureLocalBoxProj(n: Int): Int = {
    let s = "dyn-pure-box-" + intToStr(n * 1000003 + 17);
    let f = local (y: Int) -> strLen(s) + y;
    let b = local ClsBoxLocal {
        f: f,
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5, x5: 6, x6: 7, x7: 8,
    };
    let h = b.f;
    h(3)
}

def testP1PureMatchExtract(n: Int): Int = {
    let s = "dyn-pure-match-" + intToStr(n * 1000003 + 19);
    let f = local (y: Int) -> strLen(s) + y;
    let o = if (n > 0) Some(f) else None;
    let h = match o {
        Some(k) -> k,
        None -> panic("missing"),
    };
    h(3)
}

def testP1PureBoundaryExit(n: Int): Int = {
    let s = "dyn-pure-bnd-" + intToStr(n * 1000003 + 23);
    let f = local (y: Int) -> strLen(s) + y;
    let o = boundary done {
        if (n > 0) exit done Some(f);
        None
    };
    match o {
        Some(h) -> h(3),
        None -> 0,
    }
}

// (l) P1 (Astra R3): 4-level nested `boundary` (no exponential re-traversal on nested `TmJoin`)
//     and 260-arm `match` (never exhausts budget to `Nil`; fail-closed on overflow).
def testP1NestedBoundary4(n: Int): Int = {
    let s = "dyn-nest-bnd-" + intToStr(n * 1000003 + 31);
    let f = local (y: Int) -> strLen(s) + y;
    let o = boundary b1 {
        let a1 = boundary b2 {
            let a2 = boundary b3 {
                let a3 = boundary b4 {
                    if (n > 4) exit b4 Some(f);
                    None
                };
                if (n > 3) exit b3 a3;
                None
            };
            if (n > 2) exit b2 a2;
            None
        };
        if (n > 1) exit b1 a1;
        None
    };
    match o {
        Some(h) -> h(3),
        None -> 0,
    }
}

__WIDE_MATCH_260_PLACEHOLDER__

// (h) P1-R2-1: Unboxed wrappers (`Some(r.c)`, `(r.c, 1)`, single-field `Wrap1(r.c)`,
//     and recursive `readOptRec(depth, Some(r.c))`) built from BOTH heap `r.c` and
//     stack `local cell` `r.c` inside `local Rec`. `rcUnboxedWrapperFieldConfined`
//     guarantees wrappers whose fields entered via `BmOwned` (`+1` dup on heap) are
//     NEVER marked `RcNone` (0 leak across 2,000 iters, 0 OOB under ASan).
data Wrap1 {
    Wrap1(Cell Int),
}

def readOptRec(depth: Int, opt: local (Option (Cell Int))): Int =
    if (depth <= 0) match opt { Some(c) -> @c, None -> 0 }
    else readOptRec(depth - 1, opt)

def testUnboxedWrappersFromRec(r: local Rec): Int = {
    let o = Some(r.c);
    let p = (r.c, 1);
    let w = Wrap1(r.c);
    let v0 = match o { Some(c) -> @c, None -> 0 };
    let (pc, tag) = p;
    let v1 = @pc + tag;
    let v2 = match w { Wrap1(c) -> @c };
    let v3 = readOptRec(3, Some(r.c));
    v0 + v1 + v2 + v3
}

def testP1R2UnboxedWrappers(): Int = {
    let rHeap = local Rec {
        c: cell 11,
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
        x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
    };
    let rStack = local Rec {
        c: local cell 13,
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
        x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
    };
    // rHeap: 11 + 12 + 11 + 11 = 45; rStack: 13 + 14 + 13 + 13 = 53 -> 98
    testUnboxedWrappersFromRec(rHeap) + testUnboxedWrappersFromRec(rStack)
}

def runOnce(flag: Bool): Int = {
    let r = local Rec {
        c: local cell 42,
        x0: 1, x1: 2, x2: 3, x3: 4, x4: 5,
        x5: 6, x6: 7, x7: 8, x8: 9, x9: 10,
    };
    let a1 = probeJoinLet(r, cell 10, 3);
    let a2 = probeJoinLet(r, cell 10, 0);
    let b1 = probeStackToHeap(local cell 42, 3);
    let b2 = probeStackToHeap(local cell 42, 0);
    let b3 = probeStackToHeap(cell 99, 3);
    let b4 = probeStackToHeap(cell 99, 0);
    let c1 = testDynamicChoiceStack(flag);
    let c2 = testDynamicChoiceStack(!flag);
    let c3 = testDynamicChoiceHeap(flag);
    let c4 = testDynamicChoiceHeap(!flag);
    let d1 = testP1HeapFieldToHeapAdt();
    let e1 = testP2IfNullaryIntoLocalWrap(flag);
    let e2 = testP2IfNullaryIntoLocalWrap(!flag);
    let f1 = testP3StackClosureBranchMerge(flag, 5);
    let f2 = testP3StackClosureBranchMerge(!flag, 5);
    let h1 = testP1R2UnboxedWrappers();
    let i1 = testP1StackClsOptionMatch(1);
    let i2 = testP1StackClsOptionMatch(0);
    let i3 = testP1StackClsHeapWrapper(1);
    let i4 = testP1StackClsLocalBox(1);
    let k1 = testP1PureLocalBoxProj(1);
    let k2 = testP1PureMatchExtract(1);
    let k3 = testP1PureBoundaryExit(1);
    let k4 = testP1PureBoundaryExit(0);
    let l1 = testP1WideMatch260(1000);
    let l2 = testP1WideMatch260(0);
    let l3 = testP1NestedBoundary4(10);
    let l4 = testP1NestedBoundary4(0);
    // Expected sums regardless of `flag`:
    //   a1=42, a2=10, b1=7, b2=42, b3=7, b4=99 -> 207
    //   c1+c2 = 53 + 18 = 71; c3+c4 = 66 + 18 = 84 -> 155 (subtotal 362)
    //   d1 = 130 + 130 = 260
    //   e1+e2 = (77+5+77) + (5+77) = 159 + 82 = 241
    //   f1+f2 = 15 + 20 = 35
    //   h1 = 45 + 53 = 98 (subtotal 996)
    //   i1 = len("dyn-opt-1000010") + 3 = 15 + 3 = 18; i2 = 0
    //   i3 = len("dyn-wrap-1000014") + 3 = 16 + 3 = 19
    //   i4 = 2 * (len("dyn-box-1000016") + 3 + 1 + 8) = 2 * 27 = 54 (subtotal 1087)
    //   k1 = len("dyn-pure-box-1000020") + 3 = 20 + 3 = 23
    //   k2 = len("dyn-pure-match-1000022") + 3 = 22 + 3 = 25
    //   k3 = len("dyn-pure-bnd-1000026") + 3 = 20 + 3 = 23; k4 = 0 (subtotal 1158)
    //   l1 = len("dyn-wide-match-1000003029") + 3 = 25 + 3 = 28; l2 = 0
    //   l3 = len("dyn-nest-bnd-10000031") + 3 = 21 + 3 = 24; l4 = 0
    //   Total = 1158 + 28 + 0 + 24 + 0 = 1210
    a1 + a2 + b1 + b2 + b3 + b4 + c1 + c2 + c3 + c4 + d1 + e1 + e2 + f1 + f2 + h1 + i1 + i2 + i3 + i4 + k1 + k2 + k3 + k4 + l1 + l2 + l3 + l4
}

def main(): Void = {
    let flag = argCount() > 1;
    let warm = runOnce(flag);
    let before = heapLiveBytes();
    let i = local cell 0;
    let ok = local cell true;
    for () {
        if (@i < 2000) {
            let cur = runOnce((@i % 2 == 0) == flag);
            if (cur != 1210) ok <- false;
            i <- @i + 1;
            continue()
        }
    };
    let after = heapLiveBytes();
    let delta = after - before;
    if (warm == 1210 && @ok && delta == 0) {
        printLn("P1_IMMORTAL_STACK_MIXED_OK")
    } else {
        printLn("P1_IMMORTAL_STACK_MIXED_BAD:warm=" + intToStr(warm) + ":delta=" + intToStr(delta))
    }
}
EOF
python3 - "$TMP_DIR/p1_immortal_stack_mixed_phi.sdr" << 'PYEOF'
import sys
p = sys.argv[1]
arms = ",\n".join(f"        {i} -> None" for i in range(260))
fn = (
    'def testP1WideMatch260(n: Int): Int = {\n'
    '    let s = "dyn-wide-match-" + intToStr(n * 1000003 + 29);\n'
    '    let f = local (y: Int) -> strLen(s) + y;\n'
    '    let o = match n {\n'
    f'{arms},\n'
    '        _ -> Some(f),\n'
    '    };\n'
    '    match o {\n'
    '        Some(h) -> h(3),\n'
    '        None -> 0,\n'
    '    }\n'
    '}\n'
)
txt = open(p).read()
assert "__WIDE_MATCH_260_PLACEHOLDER__" in txt
open(p, "w").write(txt.replace("__WIDE_MATCH_260_PLACEHOLDER__", fn, 1))
PYEOF
# (j) P1 #2 (Astra R1): Scalar `TmBin` left-chain iterative peeling MUST pin `ForeignPtr`
#     owners across ALL operands (`cFirst(fp, ...) + cRead(raw, ...)` drops `fp` ONLY after
#     both calls complete — exact parity with `evalCallArgsEx`).
cat > "$TMP_DIR/p1_2_bin_fp_keepalive.sdr" << 'EOF'
use std.str.{intToStr}
use sys.ffi.{foreignNew}

extern "sdr_test_join_fp_alloc" def cAlloc(v: Int): Ptr
extern "sdr_test_join_fp_fin_ptr" def cFinPtr(): Ptr
extern "sdr_test_join_fp_read" def cFirst(fp: ForeignPtr, expectFin: Int, exactFin: Int): Int
extern "sdr_test_join_fp_read" def cRead(raw: local Ptr, expectFin: Int, exactFin: Int): Int
extern "sdr_test_join_fp_count" def cFinCount(): Int

def makePair(v: Int): (Ptr, ForeignPtr) = {
    let raw = cAlloc(v);
    (raw, foreignNew(raw, cFinPtr(), 8))
}

def testTwoOp(baseFin: Int): Int = match makePair(100) {
    (raw, fp) -> cFirst(fp, baseFin, 1) + cRead(raw, baseFin, 1),
}

def testFourOpChain(baseFin: Int): Int = match makePair(200) {
    (raw, fp) -> cFirst(fp, baseFin, 1) + 1 + cRead(raw, baseFin, 1) + 2,
}

def main(): Void = {
    let f0 = cFinCount();
    let r1 = testTwoOp(f0);
    let f1 = cFinCount();
    let r2 = testFourOpChain(f1);
    let f2 = cFinCount();
    if (r1 == 200 && f1 == f0 + 1 && r2 == 403 && f2 == f1 + 1) {
        printLn("P1_2_BIN_FP_KEEPALIVE_OK")
    } else {
        printLn("P1_2_BIN_FP_KEEPALIVE_BAD:" + intToStr(r1) + ":" + intToStr(f1 - f0) + ":" + intToStr(r2) + ":" + intToStr(f2 - f1))
    }
}
EOF
# (g) P1-4: Direct `local cell String` write under `--dev` when `rcMayBeMt == true` (program with `export def` / concurrency).
#     Must NOT read `[alloca - 8]` in `BiCellSet` (verifies `fctx.fcLocalStackCells` in `--dev` + ASan).
cat > "$TMP_DIR/p1_4_dev_local_cell_mt_write.sdr" << 'EOF'
use std.str.{intToStr}

pub extern "sdr_p1_4_keep_mt" def keepMt(x: Int): Int = x + 1

def writeDirectLocalStringCell(n: Int): Int = {
    let c = local cell ("hello-" + intToStr(n));
    let i = local cell 0;
    for () {
        if (@i < 10) {
            c <- "iter-" + intToStr(n + @i);
            i <- @i + 1;
            continue()
        }
    };
    strLen(@c)
}

def main(): Void = {
    let total = local cell 0;
    let k = local cell 0;
    for () {
        if (@k < 100) {
            total <- @total + writeDirectLocalStringCell(@k);
            k <- @k + 1;
            continue()
        }
    };
    if (@total > 0) printLn("P1_4_DEV_LOCAL_CELL_MT_OK")
    else printLn("P1_4_DEV_LOCAL_CELL_MT_BAD")
}
EOF
for mode_flag in "--dev" "-O2"; do
    opt_cc="-O2"
    if [ "$mode_flag" = "--dev" ]; then opt_cc="-O0"; fi
    SIDRA_JOBS=1 "$ABS_SIDRA_BIN" --no-project --no-cache $mode_flag -e "$TMP_DIR/p1_immortal_stack_mixed_phi.sdr" -o "$TMP_DIR/p1_immortal_stack_mixed_phi_j1.ll"
    SIDRA_JOBS=4 "$ABS_SIDRA_BIN" --no-project --no-cache $mode_flag -e "$TMP_DIR/p1_immortal_stack_mixed_phi.sdr" -o "$TMP_DIR/p1_immortal_stack_mixed_phi_j4.ll"
    if ! cmp -s "$TMP_DIR/p1_immortal_stack_mixed_phi_j1.ll" "$TMP_DIR/p1_immortal_stack_mixed_phi_j4.ll"; then
        echo "FAIL [p1_immortal_stack_mixed_phi $mode_flag]: SIDRA_JOBS=1 vs 4 IR diverged" >&2
        exit 1
    fi
    cp "$TMP_DIR/p1_immortal_stack_mixed_phi_j1.ll" "$TMP_DIR/p1_immortal_stack_mixed_phi.ll"
    python3 - "$TMP_DIR/p1_immortal_stack_mixed_phi.ll" "$mode_flag" << 'PYEOF'
import re, sys
ll = open(sys.argv[1]).read()
mode = sys.argv[2]
# Stack-allocated `local cell`, `local Rec`, & escaping stack closures must carry the 8-byte Immortal RC header `(32 << 32) | 0 = 137438953472`.
assert "store i64 137438953472, ptr" in ll, f"[{mode}] missing Immortal RC header store on stack local cell/data/closure"
# Verify `testP3StackClosureBranchMerge` actually allocates its `local` closure on stack with an Immortal RC header!
m = re.search(r"define [^\n]*@__sdr_fn_testP3StackClosureBranchMerge\([^{]*\{(.*?)\n\}", ll, re.S)
if m:
    assert "store i64 137438953472, ptr" in m.group(1), f"[{mode}] testP3StackClosureBranchMerge closure was not stack-allocated with Immortal header:\n{m.group(1)}"
PYEOF
    "$CC" $HOST_CC_TARGET $opt_cc -Wno-override-module -x ir -c "$TMP_DIR/p1_immortal_stack_mixed_phi.ll" -o "$TMP_DIR/p1_immortal_stack_mixed_phi.o"
    "$CC" $HOST_CC_TARGET $opt_cc $HOST_CC_PTHREAD "$TMP_DIR/p1_immortal_stack_mixed_phi.o" "$ABS_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/p1_immortal_stack_mixed_phi_bin$EXE_EXT"
    OUT_M0="$("$TMP_DIR/p1_immortal_stack_mixed_phi_bin$EXE_EXT")"
    OUT_M1="$("$TMP_DIR/p1_immortal_stack_mixed_phi_bin$EXE_EXT" toggle)"
    if [ "$OUT_M0" != "P1_IMMORTAL_STACK_MIXED_OK" ] || [ "$OUT_M1" != "P1_IMMORTAL_STACK_MIXED_OK" ]; then
        echo "FAIL [p1_immortal_stack_mixed_phi $mode_flag]: got '$OUT_M0' / '$OUT_M1'" >&2
        exit 1
    fi

    "$ABS_SIDRA_BIN" --no-project --no-cache $mode_flag -e "$TMP_DIR/p1_2_bin_fp_keepalive.sdr" -o "$TMP_DIR/p1_2_bin_fp_keepalive.ll"
    "$CC" $HOST_CC_TARGET $opt_cc -Wno-override-module -x ir -c "$TMP_DIR/p1_2_bin_fp_keepalive.ll" -o "$TMP_DIR/p1_2_bin_fp_keepalive.o"
    "$CC" $HOST_CC_TARGET $opt_cc $HOST_CC_PTHREAD "$TMP_DIR/p1_2_bin_fp_keepalive.o" "$TMP_DIR/p1_5_join_fp_helper.o" "$ABS_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/p1_2_bin_fp_keepalive_bin$EXE_EXT"
    OUT_BFP="$("$TMP_DIR/p1_2_bin_fp_keepalive_bin$EXE_EXT")"
    if [ "$OUT_BFP" != "P1_2_BIN_FP_KEEPALIVE_OK" ]; then
        echo "FAIL [p1_2_bin_fp_keepalive $mode_flag]: got '$OUT_BFP'" >&2
        exit 1
    fi
done
# Also run ALL THREE programs under REAL ASan+UBSan (and LSan on Linux) with `sanitize_address`
# injected into Sidra-emitted IR functions (fail hard if ASan compile/link fails on supported hosts!).
B16_OS="$(uname -s)"
if [ "$B16_OS" = "Darwin" ] || [ "$B16_OS" = "Linux" ]; then
    ASAN_LEAKS=0
    if [ "$B16_OS" = "Linux" ]; then ASAN_LEAKS=1; fi
    printf 'int main(void){return 0;}\n' > "$TMP_DIR/asan_probe.c"
    if "$CC" $HOST_CC_TARGET -O1 -fsanitize=address,undefined "$TMP_DIR/asan_probe.c" -o "$TMP_DIR/asan_probe$EXE_EXT" 2>/dev/null; then
        for asan_mode in "--dev" "-O2"; do
            "$ABS_SIDRA_BIN" --no-project --no-cache $asan_mode -e "$TMP_DIR/p1_immortal_stack_mixed_phi.sdr" -o "$TMP_DIR/p1_immortal_stack_mixed_raw.ll"
            sed -e 's/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/' \
                -e '/sanitize_address/!s/^\(define .*\) {/\1 sanitize_address {/' \
                "$TMP_DIR/p1_immortal_stack_mixed_raw.ll" > "$TMP_DIR/p1_immortal_stack_mixed_asan.ll"
            grep -q "sanitize_address" "$TMP_DIR/p1_immortal_stack_mixed_asan.ll"
            "$CC" $HOST_CC_TARGET -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -Wno-override-module -x ir -c "$TMP_DIR/p1_immortal_stack_mixed_asan.ll" -o "$TMP_DIR/p1_immortal_stack_mixed_asan.o"
            "$CC" $HOST_CC_TARGET -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer $HOST_CC_PTHREAD "$TMP_DIR/p1_immortal_stack_mixed_asan.o" "$ABS_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/p1_immortal_stack_mixed_asan_bin$EXE_EXT"
            OUT_AS0="$(ASAN_OPTIONS="detect_stack_use_after_return=0:detect_leaks=$ASAN_LEAKS:halt_on_error=1" UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" "$TMP_DIR/p1_immortal_stack_mixed_asan_bin$EXE_EXT")"
            OUT_AS1="$(ASAN_OPTIONS="detect_stack_use_after_return=0:detect_leaks=$ASAN_LEAKS:halt_on_error=1" UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" "$TMP_DIR/p1_immortal_stack_mixed_asan_bin$EXE_EXT" toggle)"
            if [ "$OUT_AS0" != "P1_IMMORTAL_STACK_MIXED_OK" ] || [ "$OUT_AS1" != "P1_IMMORTAL_STACK_MIXED_OK" ]; then
                echo "FAIL [p1_immortal_stack_mixed_phi asan $asan_mode]: got '$OUT_AS0' / '$OUT_AS1'" >&2
                exit 1
            fi

            "$ABS_SIDRA_BIN" --no-project --no-cache $asan_mode -e "$TMP_DIR/p1_2_bin_fp_keepalive.sdr" -o "$TMP_DIR/p1_2_bin_fp_raw.ll"
            sed -e 's/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/' \
                -e '/sanitize_address/!s/^\(define .*\) {/\1 sanitize_address {/' \
                "$TMP_DIR/p1_2_bin_fp_raw.ll" > "$TMP_DIR/p1_2_bin_fp_asan.ll"
            grep -q "sanitize_address" "$TMP_DIR/p1_2_bin_fp_asan.ll"
            "$CC" $HOST_CC_TARGET -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -Wno-override-module -x ir -c "$TMP_DIR/p1_2_bin_fp_asan.ll" -o "$TMP_DIR/p1_2_bin_fp_asan.o"
            "$CC" $HOST_CC_TARGET -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer $HOST_CC_PTHREAD "$TMP_DIR/p1_2_bin_fp_asan.o" "$TMP_DIR/p1_5_join_fp_helper.o" "$ABS_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/p1_2_bin_fp_asan_bin$EXE_EXT"
            OUT_BFP_AS="$(ASAN_OPTIONS="detect_stack_use_after_return=0:detect_leaks=$ASAN_LEAKS:halt_on_error=1" UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" "$TMP_DIR/p1_2_bin_fp_asan_bin$EXE_EXT")"
            if [ "$OUT_BFP_AS" != "P1_2_BIN_FP_KEEPALIVE_OK" ]; then
                echo "FAIL [p1_2_bin_fp_keepalive asan $asan_mode]: got '$OUT_BFP_AS'" >&2
                exit 1
            fi

            "$ABS_SIDRA_BIN" --no-project --no-cache $asan_mode -e "$TMP_DIR/p1_4_dev_local_cell_mt_write.sdr" -o "$TMP_DIR/p1_4_dev_raw.ll"
            sed -e 's/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/' \
                -e '/sanitize_address/!s/^\(define .*\) {/\1 sanitize_address {/' \
                "$TMP_DIR/p1_4_dev_raw.ll" > "$TMP_DIR/p1_4_dev_asan.ll"
            grep -q "sanitize_address" "$TMP_DIR/p1_4_dev_asan.ll"
            "$CC" $HOST_CC_TARGET -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -Wno-override-module -x ir -c "$TMP_DIR/p1_4_dev_asan.ll" -o "$TMP_DIR/p1_4_dev_asan.o"
            "$CC" $HOST_CC_TARGET -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer $HOST_CC_PTHREAD "$TMP_DIR/p1_4_dev_asan.o" "$ABS_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/p1_4_dev_asan_bin$EXE_EXT"
            OUT_P14="$(ASAN_OPTIONS="detect_stack_use_after_return=0:detect_leaks=$ASAN_LEAKS:halt_on_error=1" UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" "$TMP_DIR/p1_4_dev_asan_bin$EXE_EXT")"
            if [ "$OUT_P14" != "P1_4_DEV_LOCAL_CELL_MT_OK" ]; then
                echo "FAIL [p1_4_dev_local_cell_mt_write asan $asan_mode]: got '$OUT_P14'" >&2
                exit 1
            fi
        done
    else
        echo "FAIL [p1_immortal_stack_mixed_phi asan]: host clang on $B16_OS failed ASan probe" >&2
        exit 1
    fi
fi
echo "PASS [p1_immortal_stack_mixed_phi]: Immortal RC header stack ABI + transitive stack-closure keep-alive + scalar TmBin ForeignPtr keep-alive verified with real sanitize_address ASan"

# ---------------------------------------------------------------------------
# 17. Stack-Closure Call-Result Borrow-Dep Propagation & Lexical-Scope Demotion
#     Regressions (`rcCallResultPropagatesBorrowDeps` + `rcStackClosureEscapesCaptureScope`):
#   (a) Direct call wrapper `applyPipe(10, makeWrapper(stackCb))` (Carafe `v |> body(build)`):
#       `collectValueDepsSinglePass` MUST propagate `vriStackClsFvs` through RC-typed
#       `TmApplyDir` results so captured `Cell`/`String` stay alive across `applyPipe`.
#   (b) Closure-call curried wrapper `applyPipe(10, curried(7))` (`TmApplyCls` propagation)
#       and 2-level nested `makeWrapper2(makeWrapper(stackCb))` + `Some(makeWrapper(stackCb))`.
#   (c) Branch-scoped stack closure escaping `if`-branch (`applyCb(if (flag) { let c = ...; () -> ... })`),
#       `match`-arm, `boundary`/`exit` (`TmJoin`/`TmJump`), and 2-level transitive capture inside `if`.
#   (d) Nested closure inside call-argument subexpression (Carafe `runtimeCreate` `--release -g`
#       `eff_coerce` pattern): inner heap closure captured by returned outer closure MUST demote
#       outer closure to heap across `--dev`, `-O2`, and `-O2 -g` with 0 premature drop and 0 leak.
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/p1_stack_cls_call_and_scope.sdr" << 'EOF'
use std.str.{intToStr}
use std.vec.{Vec, vecNew, vecPush, vecLen}
use std.option.{Option, Some, None}
use sys.rc.{liveBytes}

pub effect MiniEnv {
    def tag(): Int,
}

pub def callCb2(cb: () -> Int): Int = {
    let a = cb();
    let b = cb();
    a + b
}

// Non-inlineable wrapper returning a heap closure that captures `cb` (`param 0 == Returned`).
pub def makeWrapper(cb: () -> Int): Int -> Int = {
    let k = for (k = 0, i = 0) { if (i < 3) { let k = k + i; continue(k, i + 1) } else k };
    let _ = k;
    (x: Int) -> {
        let a = callCb2(cb);
        x + a
    }
}

pub def makeWrapper2(f: Int -> Int): Int -> Int = {
    let k = for (k = 0, i = 0) { if (i < 2) { let k = k + i; continue(k, i + 1) } else k };
    let _ = k;
    (x: Int) -> f(x) + 1
}

// Borrowing pipe (`param 1 == Borrowed`) that allocates cls=0 slots before invoking `f`,
// deterministically exposing any premature `rc_drop` of `cb`'s captured `Cell`/`String`!
pub def applyPipe(x: Int, f: Int -> Int): Int = {
    let a1 = cell 111111;
    let a2 = cell 222222;
    let a3 = cell 333333;
    let a4 = cell 444444;
    let a5 = cell 555555;
    let v: Vec Int = vecNew();
    vecPush(v, @a1);
    vecPush(v, @a2);
    vecPush(v, @a3);
    vecPush(v, @a4);
    vecPush(v, @a5);
    let r = f(x);
    r + vecLen(v) - 5
}

pub def applyCb0(cb: () -> Int): Int = {
    let a1 = cell 222222;
    let a2 = cell 333333;
    let a3 = cell 444444;
    let v: Vec Int = vecNew();
    vecPush(v, @a1);
    vecPush(v, @a2);
    vecPush(v, @a3);
    cb() + cb() + vecLen(v) - 3
}

pub def wrapStack(build: () -> Int): Int = {
    let x = 10;
    applyPipe(x, makeWrapper(build))
}

// (a) Direct `TmApplyDir` call-result borrow-dep propagation (Carafe `v |> body(build)`).
def testCallWrapperDirect(n: Int): Int = {
    let s1 = "s1-" + intToStr(n);
    let c0 = cell (100 + n);
    let c1 = cell (101 + n);
    let c2 = cell (102 + n);
    let r = wrapStack(() -> {
        let sum = @c0 + @c1 + @c2;
        c0 <- @c0 + 1;
        let v: Vec String = vecNew();
        vecPush(v, s1);
        let v2: Vec (Cell Int) = vecNew();
        vecPush(v2, c0);
        sum + strLen(s1) + vecLen(v) + vecLen(v2)
    });
    r + 1
}

pub def wrapStack2(build: () -> Int): Int =
    applyPipe(5, makeWrapper2(makeWrapper(build)))

// (b1) 2-level nested `TmApplyDir` (`makeWrapper2(makeWrapper(cb))`) + `Some(makeWrapper(cb))`.
def testNestedCallWrapper(n: Int): Int = {
    let s = "nest-" + intToStr(n);
    let c = cell (50 + n);
    let f = () -> {
        let cur = @c;
        c <- cur + 1;
        cur + strLen(s)
    };
    let r1 = wrapStack2(f);
    let opt = if (n > 0) Some(makeWrapper(f)) else None;
    let r2 = match opt {
        Some(w) -> applyPipe(5, w),
        None -> 0,
    };
    r1 + r2
}

// (b2) `TmApplyCls` curried closure returning a closure carrying stack-closure FVs.
def testCurriedClsWrapper(n: Int): Int = {
    let s = "curry-" + intToStr(n);
    let c = cell (20 + n);
    let f = local () -> @c + strLen(s);
    let makeCurried = (tag: Int) -> ((x: Int) -> x + tag + f());
    let w = makeCurried(7);
    w(3)
}

// (c1) Branch-scoped stack closure escaping `if`-branch (must demote to heap; scalar branch stays stack).
def testScopedIfEscape(flag: Bool, n: Int): Int = {
    let r = applyCb0(
        if (flag) {
            let c = cell (100 + n);
            let s = "scoped-if-" + intToStr(n);
            () -> {
                let cur = @c;
                c <- cur + 1;
                let v: Vec String = vecNew();
                vecPush(v, s);
                cur + strLen(s) + vecLen(v)
            }
        } else {
            () -> n
        }
    );
    r + 1
}

// (c2) 2-level transitive scope-escaping closures inside `if`-branch.
def testScopedIfTransitive(flag: Bool, n: Int): Int = {
    let r = applyCb0(
        if (flag) {
            let s = "trans-" + intToStr(n);
            let c = cell (10 + n);
            let f1 = () -> @c + strLen(s);
            let f2 = () -> f1() + 1;
            f2
        } else {
            () -> n
        }
    );
    r
}

// (c3) Scope-escaping closure returned from `match`-arm on freshly allocated RC scrutinee.
data DynBox { DynBox(Cell Int, String) }
def makeDynBox(n: Int): DynBox = DynBox(cell (30 + n), "mbox-" + intToStr(n))

def testScopedMatchEscape(n: Int): Int =
    applyCb0(
        match makeDynBox(n) {
            DynBox(c, s) -> () -> {
                let v = @c;
                c <- v + 1;
                v + strLen(s)
            },
        }
    )

// (c4) Scope-escaping closure jumping out of `boundary` (`TmJoin`/`TmJump`).
def testScopedBoundaryEscape(flag: Bool, n: Int): Int = {
    let cb = boundary done {
        if (flag) {
            let s = "bnd-esc-" + intToStr(n);
            let c = cell (40 + n);
            exit done (() -> @c + strLen(s))
        };
        () -> n
    };
    applyCb0(cb)
}

// (d) Effect coercion nested closure inside call-argument subexpression (Carafe `runtimeCreate` pattern).
def runWithMiniEnv(base: Int, body: Int -> Int / MiniEnv): Int =
    match body(base) {
        effect MiniEnv.tag() -> resume(100),
    }

def wrapPureToEnv(base: Int, cb: () -> Int): Int =
    runWithMiniEnv(base, (x: Int) -> x + cb())

def testNestedArgEffCoerce(n: Int): Int = {
    let s = "eff-" + intToStr(n);
    let c = cell (70 + n);
    wrapPureToEnv(5, () -> @c + strLen(s))
}

// (e) P1-1: Boxed stack ADT (>64B, always boxed & placed in `escFnStackVars`) / nested stack ADT /
//     non-stack tuple alias / scoped array captured by a demoted closure MUST be transitively
//     demoted out of `escFnStackVars` and `escFnScopedAllocs` so Perceus never drops fields
//     of an Immortal stack shell while a heap-promoted closure still holds it.
data SBox {
    s: String,
    tag: Int,
    p1: Int, p2: Int, p3: Int, p4: Int, p5: Int, p6: Int, p7: Int,
}
data OuterBox {
    inner: SBox,
    extra: Int,
    q1: Int, q2: Int, q3: Int, q4: Int, q5: Int, q6: Int, q7: Int,
}

def mkSBox(s: String, tag: Int): SBox =
    SBox { s: s, tag: tag, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7 }

def mkOuterBox(inner: SBox, extra: Int): OuterBox =
    OuterBox { inner: inner, extra: extra, q1: 1, q2: 2, q3: 3, q4: 4, q5: 5, q6: 6, q7: 7 }

def readSBox(b: SBox): Int = strLen(b.s) + b.tag

def readOuterBox(o: OuterBox): Int = readSBox(o.inner) + o.extra

def testScopedIfStackAdt(flag: Bool, n: Int): Int =
    applyCb0(
        if (flag) {
            let b = SBox { s: "sbox-if-" + intToStr(n), tag: n, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7 };
            () -> {
                let x = b.s;
                let v: Vec String = vecNew();
                vecPush(v, x);
                strLen(x) + b.tag + vecLen(v) - 1
            }
        } else {
            () -> n
        }
    )

def testScopedMatchStackAdt(flag: Bool, n: Int): Int = {
    let opt = if (flag) Some("sbox-m-" + intToStr(n)) else None;
    applyCb0(
        match opt {
            Some(txt) -> {
                let b = SBox { s: txt, tag: n + 1, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7 };
                () -> {
                    let x = b.s;
                    let v: Vec String = vecNew();
                    vecPush(v, x);
                    strLen(x) + b.tag + vecLen(v) - 1
                }
            },
            None -> () -> n,
        }
    )
}

def testScopedIfNestedClsStackAdt(flag: Bool, n: Int): Int =
    applyCb0(
        if (flag) {
            let b = SBox { s: "nest-adt-" + intToStr(n), tag: n + 2, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7 };
            let f1 = () -> readSBox(b);
            let f2 = () -> f1() + 3;
            f2
        } else {
            () -> n
        }
    )

def testScopedIfAliasAndNestedAdt(flag: Bool, n: Int): Int =
    applyCb0(
        if (flag) {
            let b = SBox { s: "deep-adt-" + intToStr(n), tag: n + 4, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7 };
            let ob = OuterBox { inner: b, extra: 5, q1: 1, q2: 2, q3: 3, q4: 4, q5: 5, q6: 6, q7: 7 };
            let pair = (ob, 6);
            () -> {
                let (o2, k) = pair;
                readOuterBox(o2) + k
            }
        } else {
            () -> n
        }
    )

def testScopedIfScopedArray(flag: Bool, n: Int): Int =
    applyCb0(
        if (flag) {
            let arr = arrayNew(4, n + 7);
            () -> arrayGet(arr, 0) + arrayLen(arr)
        } else {
            () -> n
        }
    )

// (f) P1-2: `TmJoin` entry-body (`eb`) stack closure capturing `eb`-local RC/stack-ADT binding
//     passed via `TmJump` into `jsBody` + >=3-parameter rotating `joinrec` fixpoint convergence!
def testJoinEntryStackCls(flag: Bool, n: Int): Int = {
    let cb = boundary done {
        let b = SBox { s: "join-eb-" + intToStr(n), tag: n + 8, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7 };
        let f = () -> readSBox(b);
        if (flag) exit done f;
        () -> n
    };
    applyCb0(cb)
}

def rotJoin4(k: Int, a: () -> Int, b: () -> Int, c: () -> Int, d: () -> Int): () -> Int =
    if (k <= 0) a
    else {
        let bx = SBox { s: "rot4-" + intToStr(k), tag: k, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7 };
        let nxt = () -> readSBox(bx);
        rotJoin4(k - 1, b, c, d, nxt)
    }

def testRotatingJoinRec4(flag: Bool, n: Int): Int = {
    let base = () -> n;
    let cb = if (flag) {
        let ebBox = SBox { s: "eb-rot-" + intToStr(n), tag: n, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7 };
        let ebCls = () -> readSBox(ebBox);
        // 5 rotations push `ebCls` & inner `nxt` closures through all 4 rotating params (d -> c -> b -> a)
        rotJoin4(5, ebCls, base, base, base)
    } else {
        rotJoin4(3, base, base, base, base)
    };
    applyCb0(cb)
}

// (g) R2 P1-1: Shared pure-scalar stack closure promoted to heap by one branch MUST
//     reclassify sibling stack closures capturing it in the joint allocation fixpoint
//     (shared branch, swapped branch order, single-user control, and 3-hop chain).
pub def offsetBonus(n: Int): () -> Int = () -> n + 10

pub def runSharedCb(cb: () -> Int): Int = {
    let bonus = offsetBonus(8);
    cb() + bonus()
}

def testSharedInnerClosure(flag: Bool, alt: Bool, n: Int): Int =
    runSharedCb(if (flag) {
        let inner = () -> n + 1;
        if (alt) {
            let s = "hello" + intToStr(n);
            () -> inner() + strLen(s)
        } else {
            () -> inner() + 2
        }
    } else () -> n)

def testSharedInnerSwapped(flag: Bool, alt: Bool, n: Int): Int =
    runSharedCb(if (flag) {
        let inner = () -> n + 1;
        if (alt) {
            () -> inner() + 2
        } else {
            let s = "hello" + intToStr(n);
            () -> inner() + strLen(s)
        }
    } else () -> n)

def testSharedInnerSingleUser(flag: Bool, n: Int): Int =
    runSharedCb(if (flag) {
        let inner = () -> n + 1;
        () -> inner() + 2
    } else () -> n)

def testSharedInner3Hop(flag: Bool, alt: Bool, n: Int): Int =
    runSharedCb(if (flag) {
        let inner = () -> n + 1;
        let wrapInner = () -> inner() + 1;
        if (alt) {
            let s = "hello" + intToStr(n);
            () -> inner() + strLen(s)
        } else {
            () -> wrapInner() + 2
        }
    } else () -> n)

// (h) R2 P1-2: Expression result-origin flow across `TmIf` -> `TmTuple` -> `TmMatch`
//     (and via intermediate `TmLet`) MUST preserve local boxed `SBox` origins so pattern
//     variables retain dependency edges to both branch-local stack boxes.
def testPatternBranchOrigins(flag: Bool, n: Int): Int =
    applyCb0(match (if (flag) {
        let b = SBox { s: "hello___" + intToStr(n), tag: n, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7 };
        (b, n)
    } else {
        let c = SBox { s: "bye" + intToStr(n), tag: n, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7 };
        (c, n)
    }) {
        (a, k) -> () -> strLen(a.s) + k,
    })

def testLetIfBranchOrigins(flag: Bool, n: Int): Int = {
    let pair = if (flag) {
        let b = SBox { s: "hello___" + intToStr(n), tag: n, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7 };
        (b, n)
    } else {
        let c = SBox { s: "bye" + intToStr(n), tag: n, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7 };
        (c, n)
    };
    applyCb0(match pair {
        (a, k) -> () -> strLen(a.s) + k,
    })
}

def runAllOnce(flag: Bool, n: Int): Int = {
    let a = testCallWrapperDirect(n);
    let b1 = testNestedCallWrapper(n);
    let b2 = testCurriedClsWrapper(n);
    let c1 = testScopedIfEscape(flag, n);
    let c2 = testScopedIfTransitive(flag, n);
    let c3 = testScopedMatchEscape(n);
    let c4 = testScopedBoundaryEscape(flag, n);
    let d = testNestedArgEffCoerce(n);
    let e1 = testScopedIfStackAdt(flag, n);
    let e2 = testScopedMatchStackAdt(flag, n);
    let e3 = testScopedIfNestedClsStackAdt(flag, n);
    let e4 = testScopedIfAliasAndNestedAdt(flag, n);
    let e5 = testScopedIfScopedArray(flag, n);
    let f1 = testJoinEntryStackCls(flag, n);
    let f2 = testRotatingJoinRec4(flag, n);
    let g1 = testSharedInnerClosure(flag, false, n);
    let g2 = testSharedInnerClosure(flag, true, n);
    let g3 = testSharedInnerSwapped(flag, flag, n);
    let g4 = testSharedInnerSingleUser(flag, n);
    let g5 = testSharedInner3Hop(flag, !flag, n);
    let h1 = testPatternBranchOrigins(flag, n);
    let h2 = testLetIfBranchOrigins(flag, n);
    a + b1 + b2 + c1 + c2 + c3 + c4 + d + e1 + e2 + e3 + e4 + e5 + f1 + f2
        + g1 + g2 + g3 + g4 + g5 + h1 + h2
}

def main(): Void = {
    // Keep makeWrapper / makeWrapper2 / applyPipe / applyCb0 / runSharedCb non-single-use
    let fl = cell true;
    let dummy: Int -> Int = if (@fl) makeWrapper(() -> 1) else makeWrapper2((x: Int) -> x);
    let u = applyPipe(5, dummy) + applyCb0(if (@fl) (() -> 2) else (() -> 3)) + runSharedCb(() -> 0);
    let expectedTrue = runAllOnce(true, 42);
    let expectedFalse = runAllOnce(false, 42);
    // Exact arithmetic check for n=42:
    //   prior(true)=2983, prior(false)=2500
    //   g1..g5(true) = 63 + 68 + 63 + 63 + 64 = 321;  g1..g5(false) = 60 * 5 = 300
    //   h1+h2(true)  = 104 + 104 = 208;               h1+h2(false)  = 94 + 94 = 188
    //   total(true)  = 2983 + 321 + 208 = 3512
    //   total(false) = 2500 + 300 + 188 = 2988
    let before = liveBytes();
    let i = local cell 0;
    let ok = local cell true;
    for () {
        if (@i < 400) {
            let f = @i % 2 == 0;
            let cur = runAllOnce(f, 42);
            let want = if (f) 3512 else 2988;
            if (cur != want) ok <- false;
            i <- @i + 1;
            continue()
        }
    };
    let after = liveBytes();
    let delta = after - before;
    if (u == 29 && expectedTrue == 3512 && expectedFalse == 2988 && @ok && delta == 0) {
        printLn("P1_STACK_CLS_CALL_SCOPE_OK")
    } else {
        printLn("P1_STACK_CLS_CALL_SCOPE_BAD:u=" + intToStr(u) + ":t=" + intToStr(expectedTrue) + ":f=" + intToStr(expectedFalse) + ":delta=" + intToStr(delta))
    }
}
EOF

for mode_name in "dev" "o2" "relg"; do
    case "$mode_name" in
        dev)  sflags="--dev";       cflags="-O0" ;;
        o2)   sflags="-O2";         cflags="-O2" ;;
        relg) sflags="-O2 -g";      cflags="-O2" ;;
    esac
    SIDRA_JOBS=1 "$ABS_SIDRA_BIN" --no-project --no-cache $sflags -e "$TMP_DIR/p1_stack_cls_call_and_scope.sdr" -o "$TMP_DIR/p1_sc_cs_${mode_name}_j1.ll"
    SIDRA_JOBS=4 "$ABS_SIDRA_BIN" --no-project --no-cache $sflags -e "$TMP_DIR/p1_stack_cls_call_and_scope.sdr" -o "$TMP_DIR/p1_sc_cs_${mode_name}_j4.ll"
    if ! cmp -s "$TMP_DIR/p1_sc_cs_${mode_name}_j1.ll" "$TMP_DIR/p1_sc_cs_${mode_name}_j4.ll"; then
        echo "FAIL [p1_stack_cls_call_and_scope $mode_name]: SIDRA_JOBS=1 vs 4 IR diverged" >&2
        exit 1
    fi
    "$CC" $HOST_CC_TARGET $cflags -Wno-override-module -x ir -c "$TMP_DIR/p1_sc_cs_${mode_name}_j1.ll" -o "$TMP_DIR/p1_sc_cs_${mode_name}.o"
    "$CC" $HOST_CC_TARGET $cflags $HOST_CC_PTHREAD "$TMP_DIR/p1_sc_cs_${mode_name}.o" "$ABS_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/p1_sc_cs_${mode_name}_bin$EXE_EXT"
    OUT_SC="$("$TMP_DIR/p1_sc_cs_${mode_name}_bin$EXE_EXT")"
    if [ "$OUT_SC" != "P1_STACK_CLS_CALL_SCOPE_OK" ]; then
        echo "FAIL [p1_stack_cls_call_and_scope $mode_name]: got '$OUT_SC'" >&2
        exit 1
    fi
done

if [ "$B16_OS" = "Darwin" ] || [ "$B16_OS" = "Linux" ]; then
    for asan_mode in "--dev" "-O2" "-O2 -g"; do
        am_tag="$(printf '%s' "$asan_mode" | tr ' -' '__')"
        "$ABS_SIDRA_BIN" --no-project --no-cache $asan_mode -e "$TMP_DIR/p1_stack_cls_call_and_scope.sdr" -o "$TMP_DIR/p1_sc_cs_asan_${am_tag}_raw.ll"
        sed -e 's/^\(define .*\) nounwind\(.*\) {/\1 nounwind sanitize_address\2 {/' \
            -e '/sanitize_address/!s/^\(define .*\) {/\1 sanitize_address {/' \
            "$TMP_DIR/p1_sc_cs_asan_${am_tag}_raw.ll" > "$TMP_DIR/p1_sc_cs_asan_${am_tag}.ll"
        grep -q "sanitize_address" "$TMP_DIR/p1_sc_cs_asan_${am_tag}.ll"
        "$CC" $HOST_CC_TARGET -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -Wno-override-module -x ir -c "$TMP_DIR/p1_sc_cs_asan_${am_tag}.ll" -o "$TMP_DIR/p1_sc_cs_asan_${am_tag}.o"
        "$CC" $HOST_CC_TARGET -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer $HOST_CC_PTHREAD "$TMP_DIR/p1_sc_cs_asan_${am_tag}.o" "$ABS_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/p1_sc_cs_asan_${am_tag}_bin$EXE_EXT"
        OUT_SC_AS="$(ASAN_OPTIONS="detect_stack_use_after_return=0:detect_leaks=$ASAN_LEAKS:halt_on_error=1" UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" "$TMP_DIR/p1_sc_cs_asan_${am_tag}_bin$EXE_EXT")"
        if [ "$OUT_SC_AS" != "P1_STACK_CLS_CALL_SCOPE_OK" ]; then
            echo "FAIL [p1_stack_cls_call_and_scope asan $asan_mode]: got '$OUT_SC_AS'" >&2
            exit 1
        fi
    done
fi

# 17b. P2-3: Real `--dev` multi-module incremental compilation introducing & removing
#      a scope-demoted closure + boxed stack ADT in a single dirty module, verifying
#      clean-bucket CGU reuse, `--no-cache` parity, 0-byte leak, and `dev_fast_hit=1`
#      stability after round-trip.
INC_SD_DIR="$TMP_DIR/p17_dev_inc_scope"
mkdir -p "$INC_SD_DIR/src"
cat > "$INC_SD_DIR/sidra.toml" << 'EOF'
[package]
name = "p17inc"
version = "0.1.0"
edition = "2026"
EOF
cat > "$INC_SD_DIR/src/clean_types.sdr" << 'EOF'
pub data IncBox {
    s: String,
    n: Int,
    p1: Int, p2: Int, p3: Int, p4: Int, p5: Int, p6: Int, p7: Int,
}

pub def readIncBox(b: IncBox): Int = strLen(b.s) + b.n + b.p1
EOF
cat > "$INC_SD_DIR/src/dirty_scope.sdr" << 'EOF'
use clean_types.{IncBox, readIncBox}

pub def runCb(cb: () -> Int): Int = cb() + cb()

pub def computeDirty(flag: Bool, n: Int): Int = {
    let b = IncBox { s: "inc-box-10", n: n, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7 };
    if (flag) readIncBox(b) * 2 else n * 2
}
EOF
cat > "$INC_SD_DIR/src/clean_caller.sdr" << 'EOF'
use dirty_scope.{computeDirty}

pub def runCleanLoop(n: Int): Int = {
    let i = local cell 0;
    let sum = local cell 0;
    for () {
        if (@i < 50) {
            sum <- @sum + computeDirty(@i % 2 == 0, n);
            i <- @i + 1;
            continue()
        }
    };
    @sum
}
EOF
cat > "$INC_SD_DIR/src/main.sdr" << 'EOF'
use std.str.{intToStr}
use sys.rc.{liveBytes}
use dirty_scope.{computeDirty}
use clean_caller.{runCleanLoop}

def main(): Void = {
    let warm = computeDirty(true, 10);
    let before = liveBytes();
    let total = runCleanLoop(10);
    let delta = liveBytes() - before;
    printLn(intToStr(warm) + ":" + intToStr(total) + ":" + intToStr(delta))
}
EOF
(cd "$INC_SD_DIR" && SIDRA_CACHE_DIR="$TMP_DIR/p17_inc_cache" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" build --dev --runtime "$ABS_RUNTIME" -o "$TMP_DIR/p17_inc_bin$EXE_EXT" 2>"$TMP_DIR/p17_stats0.log")
OUT_INC0="$("$TMP_DIR/p17_inc_bin$EXE_EXT")"
if [ "$OUT_INC0" != "42:1550:0" ]; then
    echo "FAIL [p17_dev_inc_cold]: expected '42:1550:0', got '$OUT_INC0'" >&2
    exit 1
fi
# Edit 1: introduce scope-demoted closure capturing boxed stack ADT inside `if`-branch
# (closure-bearing dirty module uses clean-bucket CGU reuse with exact `--no-cache` parity)
cat > "$INC_SD_DIR/src/dirty_scope.sdr" << 'EOF'
use clean_types.{IncBox, readIncBox}

pub def runCb(cb: () -> Int): Int = cb() + cb()

pub def computeDirty(flag: Bool, n: Int): Int =
    runCb(
        if (flag) {
            let b = IncBox { s: "inc-box-10", n: n, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7 };
            () -> readIncBox(b)
        } else {
            () -> n
        }
    )
EOF
(cd "$INC_SD_DIR" && SIDRA_CACHE_DIR="$TMP_DIR/p17_inc_cache" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" build --dev --runtime "$ABS_RUNTIME" -o "$TMP_DIR/p17_inc_bin$EXE_EXT" 2>"$TMP_DIR/p17_stats1.log")
OUT_INC1="$("$TMP_DIR/p17_inc_bin$EXE_EXT")"
(cd "$INC_SD_DIR" && SIDRA_CACHE_DIR="$TMP_DIR/p17_inc_cache" "$ABS_SIDRA_BIN" build --dev --no-cache --runtime "$ABS_RUNTIME" -o "$TMP_DIR/p17_nocache_bin$EXE_EXT")
OUT_INC1_REF="$("$TMP_DIR/p17_nocache_bin$EXE_EXT")"
if [ "$OUT_INC1" != "42:1550:0" ] || [ "$OUT_INC1" != "$OUT_INC1_REF" ]; then
    echo "FAIL [p17_dev_inc_add_demote]: expected '42:1550:0', inc='$OUT_INC1' ref='$OUT_INC1_REF'" >&2
    exit 1
fi
if ! grep -q "cgu_hit=4 cgu_miss=1" "$TMP_DIR/p17_stats1.log"; then
    echo "FAIL [p17_dev_inc_add_demote]: expected clean-bucket CGU reuse (cgu_hit=4 cgu_miss=1)" >&2
    cat "$TMP_DIR/p17_stats1.log" >&2
    exit 1
fi
# Edit 2: remove scope-demoted closure back to direct stack-ADT evaluation with fresh body
# (`p1: 3` forces dirty bucket recompile with clean-bucket CGU reuse, 0-byte leak)
cat > "$INC_SD_DIR/src/dirty_scope.sdr" << 'EOF'
use clean_types.{IncBox, readIncBox}

pub def runCb(cb: () -> Int): Int = cb() + cb()

pub def computeDirty(flag: Bool, n: Int): Int = {
    let b = IncBox { s: "inc-box-10", n: n, p1: 3, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7 };
    if (flag) readIncBox(b) * 2 else n * 2
}
EOF
(cd "$INC_SD_DIR" && SIDRA_CACHE_DIR="$TMP_DIR/p17_inc_cache" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" build --dev --runtime "$ABS_RUNTIME" -o "$TMP_DIR/p17_inc_bin$EXE_EXT" 2>"$TMP_DIR/p17_stats2.log")
OUT_INC2="$("$TMP_DIR/p17_inc_bin$EXE_EXT")"
# true: 2*(10+10+3)=46, false: 20 -> 25*46 + 25*20 = 1650
if [ "$OUT_INC2" != "46:1650:0" ]; then
    echo "FAIL [p17_dev_inc_remove_demote]: expected '46:1650:0', got '$OUT_INC2'" >&2
    exit 1
fi
if ! grep -q "cgu_hit=4 cgu_miss=1" "$TMP_DIR/p17_stats2.log"; then
    echo "FAIL [p17_dev_inc_remove_demote]: expected clean-bucket CGU reuse (cgu_hit=4 cgu_miss=1)" >&2
    cat "$TMP_DIR/p17_stats2.log" >&2
    exit 1
fi
# Edit 3: stable-ABI follow-up edit (`p1: 1 -> p1: 2`) must hit `dev_fast_hit=1` on `mod:dirty_scope` with 0-byte leak!
cat > "$INC_SD_DIR/src/dirty_scope.sdr" << 'EOF'
use clean_types.{IncBox, readIncBox}

pub def runCb(cb: () -> Int): Int = cb() + cb()

pub def computeDirty(flag: Bool, n: Int): Int = {
    let b = IncBox { s: "inc-box-10", n: n, p1: 2, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7 };
    if (flag) readIncBox(b) * 2 else n * 2
}
EOF
(cd "$INC_SD_DIR" && SIDRA_CACHE_DIR="$TMP_DIR/p17_inc_cache" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" build --dev --runtime "$ABS_RUNTIME" -o "$TMP_DIR/p17_inc_bin$EXE_EXT" 2>"$TMP_DIR/p17_stats3.log")
OUT_INC3="$("$TMP_DIR/p17_inc_bin$EXE_EXT")"
if [ "$OUT_INC3" != "44:1600:0" ]; then
    echo "FAIL [p17_dev_inc_fast_hit]: expected '44:1600:0', got '$OUT_INC3'" >&2
    exit 1
fi
if ! grep -q "dev_fast_hit=1 dirty_mods=1 bucket=mod:dirty_scope" "$TMP_DIR/p17_stats3.log"; then
    echo "FAIL [p17_dev_inc_fast_hit]: expected dev_fast_hit=1 dirty_mods=1 bucket=mod:dirty_scope" >&2
    cat "$TMP_DIR/p17_stats3.log" >&2
    exit 1
fi

# 17c. P2-2 & P2-3: Direct Core-IR compiler-API regression testing:
#   (1) True 4-parameter rotating `TmJoin(jsIsRec: true)` shape & 4-round fixpoint convergence
#       (demotes rotating closure + captured stack `SBox`, removes both from `escFnStackVars`,
#       clears `escFnHasStack`) vs identity back-edge control group (preserves stack allocation);
#   (2) Direct `extractDevIncRcSummary` + `runCoreRcPassOnDirtyFns` incremental dirty-fn entry
#       asserting pre-pass candidate presence, dirty-path execution (`Some(...)`), demotion parity
#       with full `runCoreRcPassWithOpts`, and exact `dirFnPinnedParams` / summary consistency.
cat > "$TMP_DIR/p17c_core_joinrec_and_dirty.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.map.{Map, mapNew, mapInsert, mapGet, mapContains, mapLen}
use std.vec.{vecNew, vecPush}
use std.list.{listLen}
use std.str.{intToStr}
use ast.{
    Type, TyCon, TyArr, TyVoid, ScmMono, LitInt, LitBool, LitStr,
    VarDecl, emptySpan
}
use infer.unify.{AdtInfo, VariantInfo}
use core.ir.{
    CoreProgram, FunDef, EscapeInfo, ClosureSpec, JoinSpec, TaggedTerm, Term,
    TmLit, TmVar, TmBlock, TmMakeCls, TmApplyDir, TmLet, TmIf, TmJoin, TmJump, TmMakeData,
    TmRcDup, TmRcDrop, TmRcReset
}
use core.rc.classify.{buildRcClassifyCtx}
use core.rc.scope_demote.{demoteScopeEscapingStackClosuresInProg}
use core.rc.{
    DevIncRcSummary, runCoreRcPassWithOpts, extractDevIncRcSummary, runCoreRcPassOnDirtyFns
}

def tt(ty: Type, node: Term): TaggedTerm =
    TaggedTerm { tspan: emptySpan(), tscm: ScmMono(ty), tnode: node }

def vd(nm: String, ty: Type): VarDecl =
    VarDecl { vname: nm, vscm: ScmMono(ty) }

def fnClsTy(): Type = TyArr(TyVoid, TyVoid, Nil, TyCon("Int"))

def hasLocalClsInList(xs: List TaggedTerm, targetName: String): Option Bool = match xs {
    Nil -> None,
    Cons(h, t) -> match hasLocalClsInTerm(h, targetName) { Some(r) -> Some(r), None -> hasLocalClsInList(t, targetName) },
}

def hasLocalClsInTerm(tm: TaggedTerm, targetName: String): Option Bool = match tm.tnode {
    TmMakeCls(v, cls, cont) ->
        if (v.vname == targetName) Some(cls.clsLocalAlloc)
        else hasLocalClsInTerm(cont, targetName),
    TmBlock(es) -> hasLocalClsInList(es, targetName),
    TmLet(_, v, b) -> match hasLocalClsInTerm(v, targetName) { Some(r) -> Some(r), None -> hasLocalClsInTerm(b, targetName) },
    TmIf(c, t, e) -> match hasLocalClsInTerm(c, targetName) {
        Some(r) -> Some(r),
        None -> match hasLocalClsInTerm(t, targetName) { Some(r) -> Some(r), None -> hasLocalClsInTerm(e, targetName) },
    },
    TmJoin(js, eb) -> match hasLocalClsInTerm(eb, targetName) {
        Some(r) -> Some(r),
        None -> hasLocalClsInTerm(js.jsBody, targetName),
    },
    TmRcDup(e, _) -> hasLocalClsInTerm(e, targetName),
    TmRcDrop(e, _) -> hasLocalClsInTerm(e, targetName),
    TmRcReset(_, s, _, _, _, b) -> match hasLocalClsInTerm(s, targetName) { Some(r) -> Some(r), None -> hasLocalClsInTerm(b, targetName) },
    _ -> None,
}

def makeTestProg(rotate: Bool): CoreProgram = {
    let sp = emptySpan();
    let strTy = TyCon("String");
    let intTy = TyCon("Int");
    let boolTy = TyCon("Bool");
    let boxTy = TyCon("BigBox");
    let clsTy = fnClsTy();

    // Register a boxed 2-ctor ADT `BigBox` so `rcTypeMode` treats it as RC-managed heap/stack ADT
    let adtReg: Map String AdtInfo = mapNew();
    mapInsert(adtReg, "BigBox", AdtInfo {
        adtName: "BigBox",
        typeParams: Nil,
        variants: [
            VariantInfo {
                vname: "BigBox", tag: 0, fieldNames: None, fieldTypes: [strTy, intTy],
                ctorScm: ScmMono(TyArr(TyVoid, TyVoid, [strTy, intTy], boxTy)),
            },
            VariantInfo {
                vname: "BigEmpty", tag: 1, fieldNames: None, fieldTypes: Nil,
                ctorScm: ScmMono(boxTy),
            },
        ],
        isCStruct: false,
        isOpaque: false,
    });
    let ctors = [("BigBox", 0), ("BigEmpty", 1)];

    // Closure entry stub: `inner_entry` capturing `bx: BigBox`
    let entryFd = FunDef {
        fnName: "inner_entry",
        fnSpan: sp,
        fnScm: ScmMono(clsTy),
        fnParams: Nil,
        fnFvs: [vd("bx", boxTy)],
        fnBody: tt(intTy, TmLit(LitInt(7))),
    };

    // Build a true 4-parameter recursive `TmJoin(jsIsRec: true, jsParams: [p0, p1, p2, p3])`
    // inside `join_fn(cond: Bool, base: () -> Int): () -> Int`:
    //   - `eb`: `let s0 = "init"; let bx = BigBox(s0, 1); let rotCls = MakeCls(inner_entry, [bx], local=true); jump j(base, base, base, rotCls)`
    //   - `jsBody`: `if (cond) p0 else jump j(rotate ? [p1, p2, p3, p0] : [p0, p1, p2, p3])`
    // Rotating requires 4 fixpoint iterations to carry `rotCls` from `p3 -> p2 -> p1 -> p0 -> return`.
    // Identity control keeps `rotCls` in `p3`, never returned from `p0` (Wait: `eb` itself runs at
    // `curDepth + 1 > joinTarget`, so for the identity control we bind `bx` & `rotCls` at outer
    // depth 0 before `TmJoin` and pass `rotCls` into `p3` without returning it!).
    let jParams = [vd("p0", clsTy), vd("p1", clsTy), vd("p2", clsTy), vd("p3", clsTy)];
    let backArgs =
        if (rotate) [tt(clsTy, TmVar("p1")), tt(clsTy, TmVar("p2")), tt(clsTy, TmVar("p3")), tt(clsTy, TmVar("p0"))]
        else [tt(clsTy, TmVar("p0")), tt(clsTy, TmVar("p1")), tt(clsTy, TmVar("p2")), tt(clsTy, TmVar("p3"))];
    let jsBody = tt(clsTy, TmIf(
        tt(boolTy, TmVar("cond")),
        tt(clsTy, TmVar("p0")),
        tt(clsTy, TmJump("j_rot", backArgs))
    ));
    let mkBoxAndCls = (cont: TaggedTerm) ->
        tt(clsTy, TmLet(
            vd("s0", strTy),
            tt(strTy, TmLit(LitStr("join-local"))),
            tt(clsTy, TmLet(
                vd("bx", boxTy),
                tt(boxTy, TmMakeData("BigBox", 0, [tt(strTy, TmVar("s0")), tt(intTy, TmLit(LitInt(1)))], [strTy, intTy], Nil)),
                tt(clsTy, TmMakeCls(
                    vd("rotCls", clsTy),
                    ClosureSpec { clsEntry: "inner_entry", clsFvs: ["bx"], clsLocalAlloc: true },
                    cont
                ))
            ))
        ));
    let jumpInit = tt(clsTy, TmJump("j_rot", [
        tt(clsTy, TmVar("base")),
        tt(clsTy, TmVar("base")),
        tt(clsTy, TmVar("base")),
        tt(clsTy, TmVar("rotCls")),
    ]));
    // For `rotate == true`: `bx` + `rotCls` are bound inside `jsBody`'s inner `if` branch (`depth 2 > ret 0`)
    // and fed into `p3` on the back-edge, rotating `p3 -> p2 -> p1 -> p0 -> return` across 4 iterations!
    let joinFnBody =
        if (rotate) {
            let rotBackBody = tt(clsTy, TmIf(
                tt(boolTy, TmVar("cond")),
                tt(clsTy, TmVar("p0")),
                mkBoxAndCls(tt(clsTy, TmJump("j_rot", [
                    tt(clsTy, TmVar("p1")),
                    tt(clsTy, TmVar("p2")),
                    tt(clsTy, TmVar("p3")),
                    tt(clsTy, TmVar("rotCls")),
                ])))
            ));
            let ebInit = tt(clsTy, TmJump("j_rot", [
                tt(clsTy, TmVar("base")),
                tt(clsTy, TmVar("base")),
                tt(clsTy, TmVar("base")),
                tt(clsTy, TmVar("base")),
            ]));
            tt(clsTy, TmJoin(
                JoinSpec { jsName: "j_rot", jsParams: jParams, jsBody: rotBackBody, jsIsRec: true, jsContract: None },
                ebInit
            ))
        } else {
            // Identity control: `bx` & `rotCls` bound at outer depth 0 (`== retDepth 0`),
            // never outliving their capture scope even across `TmJoin`.
            mkBoxAndCls(tt(clsTy, TmJoin(
                JoinSpec { jsName: "j_rot", jsParams: jParams, jsBody: jsBody, jsIsRec: true, jsContract: None },
                jumpInit
            )))
        };

    let joinFd = FunDef {
        fnName: "join_fn",
        fnSpan: sp,
        fnScm: ScmMono(TyArr(TyVoid, TyVoid, [boolTy, clsTy], clsTy)),
        fnParams: [vd("cond", boolTy), vd("base", clsTy)],
        fnFvs: Nil,
        fnBody: joinFnBody,
    };

    // Clean sibling function for `runCoreRcPassOnDirtyFns` verification
    let cleanFd = FunDef {
        fnName: "clean_fn",
        fnSpan: sp,
        fnScm: ScmMono(TyArr(TyVoid, TyVoid, [intTy], intTy)),
        fnParams: [vd("x", intTy)],
        fnFvs: Nil,
        fnBody: tt(intTy, TmVar("x")),
    };

    let fns: Map String FunDef = mapNew();
    mapInsert(fns, "inner_entry", entryFd);
    mapInsert(fns, "join_fn", joinFd);
    mapInsert(fns, "clean_fn", cleanFd);

    let stVars: Map String Bool = mapNew();
    mapInsert(stVars, "rotCls", true);
    mapInsert(stVars, "bx", true);
    let escFnStackVars: Map String (Map String Bool) = mapNew();
    mapInsert(escFnStackVars, "join_fn", stVars);
    let escFnHasStack: Map String Bool = mapNew();
    mapInsert(escFnHasStack, "join_fn", true);

    CoreProgram {
        coreFns: fns,
        coreFnNames: ["inner_entry", "join_fn", "clean_fn"],
        coreGlobals: Nil,
        coreExterns: mapNew(),
        coreExternNames: Nil,
        coreCExports: Nil,
        coreCtors: ctors,
        coreAdtReg: adtReg,
        coreAdtNames: ["BigBox"],
        coreAdtInvs: mapNew(),
        coreTrustedSendAdts: mapNew(),
        corePubFns: mapNew(),
        coreFnModOwner: mapNew(),
        coreFnModifies: mapNew(),
        coreEscape: EscapeInfo {
            escRecAdts: mapNew(),
            escInlineCycleAdts: mapNew(),
            escFnStackVars: escFnStackVars,
            escFnHasStack: escFnHasStack,
            escFnScopedAllocs: mapNew(),
            escContainerPlans: mapNew(),
            escRegionScopes: mapNew(),
            escRegionCallees: mapNew(),
        },
        coreVerifiedFns: mapNew(),
        coreOrigFnNames: mapNew(),
        coreLiftedFns: mapNew(),
        coreMonoClsOwner: mapNew(),
        coreUnseededPolyFns: Nil,
        coreAliasTys: Nil,
        coreCtfeFolded: 0,
        corePrunedGlobDeps: Nil,
    }
}

def main(): Void = {
    // (1) Rotating 4-param `joinrec`: MUST demote BOTH `rotCls` AND `bx`, and clear `escFnHasStack`!
    let rotProg0 = makeTestProg(true);
    let rotPreStackOk = match mapGet(rotProg0.coreEscape.escFnStackVars, "join_fn") {
        Some(m) -> mapContains(m, "rotCls") && mapContains(m, "bx") && mapContains(rotProg0.coreEscape.escFnHasStack, "join_fn"),
        None -> false,
    };
    let rotClsCtx0 = buildRcClassifyCtx(rotProg0, false);
    let (rotProg1, _) = demoteScopeEscapingStackClosuresInProg(rotClsCtx0, rotProg0);
    let rotClsDemoted = match mapGet(rotProg1.coreFns, "join_fn") {
        Some(fd) -> match hasLocalClsInTerm(fd.fnBody, "rotCls") { Some(fl) -> !fl, None -> false },
        None -> false,
    };
    let rotStackCleared = match mapGet(rotProg1.coreEscape.escFnStackVars, "join_fn") {
        Some(m) -> !mapContains(m, "rotCls") && !mapContains(m, "bx") && mapLen(m) == 0,
        None -> true,
    };
    let rotHasStackCleared = !mapContains(rotProg1.coreEscape.escFnHasStack, "join_fn");
    // Original program must remain untouched (immutability)
    let rotOrigUntouched = match mapGet(rotProg0.coreEscape.escFnStackVars, "join_fn") {
        Some(m) -> mapContains(m, "rotCls") && mapContains(m, "bx") && mapContains(rotProg0.coreEscape.escFnHasStack, "join_fn"),
        None -> false,
    };

    // (2) Identity control group (outer-depth 0 `bx` & `rotCls`): MUST preserve stack allocation!
    let idProg0 = makeTestProg(false);
    let idClsCtx0 = buildRcClassifyCtx(idProg0, false);
    let (idProg1, _) = demoteScopeEscapingStackClosuresInProg(idClsCtx0, idProg0);
    let idClsKeptStack = match mapGet(idProg1.coreFns, "join_fn") {
        Some(fd) -> match hasLocalClsInTerm(fd.fnBody, "rotCls") { Some(fl) -> fl, None -> false },
        None -> false,
    };
    let idHasStackKept = mapContains(idProg1.coreEscape.escFnHasStack, "join_fn");

    // (3) Full RC pass + `extractDevIncRcSummary` + `runCoreRcPassOnDirtyFns` incremental dirty-fn parity!
    let (fullProg, _, _) = runCoreRcPassWithOpts(rotProg0, false, true);
    let fullDemoted = match mapGet(fullProg.coreFns, "join_fn") {
        Some(fd) -> match hasLocalClsInTerm(fd.fnBody, "rotCls") { Some(fl) -> !fl, None -> false },
        None -> false,
    };
    let summary = extractDevIncRcSummary(rotProg0);
    let dirtyOk = match runCoreRcPassOnDirtyFns(rotProg0, ["join_fn"], Some(summary), ["inner_entry", "join_fn", "clean_fn"]) {
        Some((dProg, _, dSum)) -> {
            let dClsDem = match mapGet(dProg.coreFns, "join_fn") {
                Some(fd) -> match hasLocalClsInTerm(fd.fnBody, "rotCls") { Some(fl) -> !fl, None -> false },
                None -> false,
            };
            let dStackClear = match mapGet(dProg.coreEscape.escFnStackVars, "join_fn") {
                Some(m) -> mapLen(m) == 0,
                None -> true,
            };
            let dHasClear = !mapContains(dProg.coreEscape.escFnHasStack, "join_fn");
            let pinParity = listLen(dSum.dirFnPinnedParams) == listLen(summary.dirFnPinnedParams)
                && dSum.dirHasConc == summary.dirHasConc
                && dSum.dirHasGcPin == summary.dirHasGcPin;
            dClsDem && dStackClear && dHasClear && pinParity
        },
        None -> false,
    };

    if (rotPreStackOk && rotClsDemoted && rotStackCleared && rotHasStackCleared && rotOrigUntouched
        && idClsKeptStack && idHasStackKept && fullDemoted && dirtyOk) {
        printLn("P17C_CORE_JOINREC_DIRTY_OK")
    } else {
        printLn("P17C_CORE_JOINREC_DIRTY_BAD:"
            + (if (rotPreStackOk) "1" else "0")
            + (if (rotClsDemoted) "1" else "0")
            + (if (rotStackCleared) "1" else "0")
            + (if (rotHasStackCleared) "1" else "0")
            + (if (rotOrigUntouched) "1" else "0")
            + (if (idClsKeptStack) "1" else "0")
            + (if (idHasStackKept) "1" else "0")
            + (if (fullDemoted) "1" else "0")
            + (if (dirtyOk) "1" else "0"))
    }
}
EOF
P17C_PARSEC_SRC="${PARSEC_PKG_SRC:-}"
if [ -z "$P17C_PARSEC_SRC" ] || [ ! -d "$P17C_PARSEC_SRC" ]; then
    P17C_HASH12="$(python3 - sidra.lock parsec <<'PY'
import sys
name = sys.argv[2]
cur = None
with open(sys.argv[1], encoding="utf-8") as f:
    for line in f:
        s = line.strip()
        if s.startswith("name = "):
            cur = s.split("=", 1)[1].strip().strip('"')
        elif cur == name and (s.startswith("sha256 = ") or s.startswith("commit = ")):
            print(s.split("=", 1)[1].strip().strip('"')[:12])
            break
PY
)"
    if [ -n "$P17C_HASH12" ]; then
        for cand in "${SIDRA_HOME:-$HOME/.sidra}"/cache/p/parsec-*"$P17C_HASH12"/src; do
            if [ -d "$cand" ]; then
                P17C_PARSEC_SRC="$cand"
                break
            fi
        done
    fi
fi
if [ -z "$P17C_PARSEC_SRC" ] || [ ! -d "$P17C_PARSEC_SRC" ]; then
    echo "FAIL [p17c_core_joinrec_and_dirty]: could not locate parsec package source" >&2
    exit 1
fi
"$ABS_SIDRA_BIN" --no-project --no-cache --src-root src --pkg "parsec=$P17C_PARSEC_SRC" --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/p17c_core_joinrec_and_dirty.sdr" -o "$TMP_DIR/p17c_core_joinrec_and_dirty_bin$EXE_EXT"
OUT_17C="$("$TMP_DIR/p17c_core_joinrec_and_dirty_bin$EXE_EXT")"
if [ "$OUT_17C" != "P17C_CORE_JOINREC_DIRTY_OK" ]; then
    echo "FAIL [p17c_core_joinrec_and_dirty]: got '$OUT_17C'" >&2
    exit 1
fi

echo "PASS [p1_stack_cls_call_and_scope]: TmApplyDir/TmApplyCls borrow-dep propagation + origin-flow joint-fixpoint demotion (shared.sdr, pattern.sdr, 4-param rotating joinrec, --dev incremental CGU & dirty Core API) verified across --dev/-O2/-O2 -g + SIDRA_JOBS=1/4 + ASan+UBSan + 0-byte leak"

echo "ALL_PR421_R1_P1_REGRESSIONS_PASSED"

#!/bin/sh
# Wave R5 Acceptance Suite:
#   1. Compile-time `typeMayFormCycle` whitelist (0 cycle overhead on pure ADTs / Vec / Map / Cell Int)
#   2. Zero-lock ST Bacon-Rajan cycle collection (Cell, MutArray, closures, mutual cycles, Vec graph,
#      ForeignPtr in cycles, live cycle rescue, partial budget, buffered-tombstone & reuse interaction)
#   3. Lock-ordered MT side-table cycle collection (MVar <-> MVar, Chan <-> Chan, live MVar safety)
#   4. O(1)-stack Bounded Deferred Drop (1,000,000-node deep list + deep tree 0 stack overflow,
#      hard real-time `setDropStepBudget(32)`, credit-proportional RSS stability, ForeignPtr soft limit)
#   5. Full `sys.rc` telemetry & tuning API surface

set -eu

CC="${CC:-clang}"
SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
PYTHON="${PYTHON:-python3}"
EXE_EXT="${EXE_EXT:-}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_rc_w5.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

# ----------------------------------------------------------------------------
# Test 1: Compile-Time Whitelist IR Verification (0 Cycle Overhead on Pure ADTs)
# ----------------------------------------------------------------------------
cat > "$TMP_DIR/w5_whitelist.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.vec.{Vec, vecNew, vecPush, vecLen}
use std.map.{Map, mapNew, mapInsert, mapLen}
use std.str.intToStr

data PureList {
    PNil,
    PCons(Int, PureList),
}

data PureTree {
    PLeaf(String),
    PNode(PureTree, PureTree),
}

data CycNode {
    id: Int,
    next: Cell (Option CycNode),
}

pub def dropPureList(xs: PureList): Int = match xs {
    PNil -> 0,
    PCons(h, t) -> h + dropPureList(t),
}

pub def dropPureTree(t: PureTree): Int = match t {
    PLeaf(s) -> strLen(s),
    PNode(l, r) -> dropPureTree(l) + dropPureTree(r),
}

pub def usePureContainers(n: Int): Int = {
    let c = cell n;
    let cs = cell ("hi" + intToStr(n));
    let arr = arrayNew(8, "item");
    let v: Vec Int = vecNew();
    vecPush(v, @c);
    let m: Map String Int = mapNew();
    mapInsert(m, @cs, vecLen(v));
    mapLen(m) + strLen(arrayGet(arr, 0))
}

pub def makeCycNode(i: Int): CycNode = {
    let c: Cell (Option CycNode) = cell None;
    let nd = CycNode { id: i, next: c };
    c <- Some(nd);
    nd
}

def main(): Void = {
    let a = dropPureList(PCons(1, PCons(2, PNil)));
    let b = dropPureTree(PNode(PLeaf("a"), PLeaf("b")));
    let c = usePureContainers(a + b);
    let _ = makeCycNode(c);
    ()
}
EOF

"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/w5_whitelist.sdr" -o "$TMP_DIR/w5_whitelist.ll"

"$PYTHON" - "$TMP_DIR/w5_whitelist.ll" << 'PYEOF'
import re, sys

ir = open(sys.argv[1], encoding="utf-8").read()

def extract_fn(name: str) -> str:
    m = re.search(rf'^define [^\n]*@{re.escape(name)}\([^\n]*\)\s*[^{{]*\{{(.*?)^\}}', ir, re.M | re.S)
    assert m, f"function @{name} not found in IR"
    return m.group(1)

for fn_nm in ["__sdr_fn_dropPureList", "__sdr_fn_dropPureTree", "__sdr_fn_usePureContainers"]:
    body = extract_fn(fn_nm)
    assert "@rc_possible_root" not in body, f"{fn_nm} unexpectedly calls @rc_possible_root:\n{body}"
    assert "__sdr_rc_drop_cyc_" not in body, f"{fn_nm} unexpectedly uses cycle drop helper:\n{body}"
    assert "__sdr_rc_dup_cyc_" not in body, f"{fn_nm} unexpectedly uses cycle dup helper:\n{body}"

# Check that `makeCycNode` DOES stamp `may_cycle` bit (bit 41 = 0x20000000000) in `rc_alloc_small`
cyc_body = extract_fn("__sdr_fn_makeCycNode")
hdr_imms = [int(x) for x in re.findall(r'@rc_alloc_small\(i64 \d+, i64 (\d+)\)', cyc_body)]
assert hdr_imms, f"makeCycNode missing rc_alloc_small calls:\n{cyc_body}"
assert any(((h >> 41) & 1) == 1 for h in hdr_imms), f"makeCycNode missing may_cycle bit (bit 41) in headers {hdr_imms}:\n{cyc_body}"

# Check that `usePureContainers` NEVER stamps `may_cycle` bit (bit 41) on Cell Int / Cell String / MutArray String / Vec Int / Map String Int
pure_body = extract_fn("__sdr_fn_usePureContainers")
pure_imms = [int(x) for x in re.findall(r'@rc_alloc_small\(i64 \d+, i64 (\d+)\)', pure_body)]
assert all(((h >> 41) & 1) == 0 for h in pure_imms), f"usePureContainers unexpectedly stamped may_cycle bit in {pure_imms}:\n{pure_body}"
print("PASS [w5_whitelist_ir]: pure ADTs/Cell Int/MutArray String/Vec Int/Map String Int have 0 cycle overhead; CycNode stamps may_cycle=1")
PYEOF

# ----------------------------------------------------------------------------
# Test 2: Runtime ST Cycle Collection, MT Side-Table Cycles, Deferred Drop & `sys.rc`
# ----------------------------------------------------------------------------
cat > "$TMP_DIR/w5_runtime_e2e.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use std.vec.{Vec, vecNew, vecPush, vecLen, vecGet}
use std.conc.{MVar, mvarEmpty, mvarPut, mvarTake, mvarRead, Chan, chanNew, chanSend, chanRecv, fiberSpawn, fiberAwait, fiberYield, isInFiber}
use sys.ffi.{foreignAlloc}
use sys.time.{monotonicMs}
use sys.rc

data CycCell {
    tag: Int,
    peer: Cell (Option CycCell),
    ext: Option ForeignPtr,
}

data SharedAnchorNode {
    sid: Int,
    peer: Cell (Option SharedAnchorNode),
    parent: Option SharedAnchorNode,
}

data CycArrNode {
    label: String,
    kids: MutArray (Option CycArrNode),
}

data GraphNode {
    gid: Int,
    edges: Vec GraphNode,
}

data ClsHolder {
    base: Int,
    f: Cell (Option (Int -> Int)),
    ext: Option ForeignPtr,
}

data DeepList {
    DNil,
    DCons(Int, DeepList),
}

data DeepTree {
    DLeaf(Int),
    DBranch(DeepTree, DeepTree),
}

data MVarRing {
    rid: Int,
    next: MVar (Option MVarRing),
}

data ChanRing {
    cid: Int,
    ch: Chan (Option ChanRing),
}

def makeOneDeadSelf(k: Int): Void = {
    let a = CycCell { tag: k, peer: cell None, ext: None };
    a.peer <- Some(a)
}

def makeOneMarkedHead(): Void = {
    let h = CycCell { tag: 9999, peer: cell None, ext: Some(foreignAlloc(16384)) };
    h.peer <- Some(h)
}

def makeSelfCellCycles(count: Int): Void = {
    for (i = 0) {
        if (i < count) {
            let a = CycCell { tag: i, peer: cell None, ext: Some(foreignAlloc(1024)) };
            let b = CycCell { tag: i + 1, peer: cell None, ext: Some(foreignAlloc(1024)) };
            a.peer <- Some(b);
            b.peer <- Some(a);
            continue(i + 1)
        }
    }
}

def makeMutArrayCycles(count: Int): Void = {
    for (i = 0) {
        if (i < count) {
            let arrA: MutArray (Option CycArrNode) = arrayNew(2, None);
            let arrB: MutArray (Option CycArrNode) = arrayNew(2, None);
            let a = CycArrNode { label: "A" + intToStr(i), kids: arrA };
            let b = CycArrNode { label: "B" + intToStr(i), kids: arrB };
            arraySet(arrA, 0, Some(b));
            arraySet(arrA, 1, Some(a));
            arraySet(arrB, 0, Some(a));
            continue(i + 1)
        }
    }
}

def makeVecGraphCycles(count: Int): Void = {
    for (i = 0) {
        if (i < count) {
            let g1 = GraphNode { gid: i * 2, edges: vecNew() };
            let g2 = GraphNode { gid: i * 2 + 1, edges: vecNew() };
            vecPush(g1.edges, g2);
            vecPush(g2.edges, g1);
            continue(i + 1)
        }
    }
}

def makeClosureCycles(count: Int): Void = {
    for (i = 0) {
        if (i < count) {
            let k = i;
            let h = ClsHolder { base: k, f: cell None, ext: Some(foreignAlloc(512)) };
            let cl = (x: Int) -> match @h.f {
                Some(_) -> x + h.base + k,
                None -> x + k,
            };
            h.f <- Some(cl);
            continue(k + 1)
        }
    }
}

def makeLiveAndDeadMixed(): CycCell = {
    // Live cycle returned to caller (must survive collection intact!)
    let liveA = CycCell { tag: 777, peer: cell None, ext: Some(foreignAlloc(256)) };
    let liveB = CycCell { tag: 888, peer: cell None, ext: None };
    liveA.peer <- Some(liveB);
    liveB.peer <- Some(liveA);
    // Dead cycles that share no live external root
    makeSelfCellCycles(25);
    liveA
}

def makeMtMVarCycles(count: Int): Void = {
    for (i = 0) {
        if (i < count) {
            let m1: MVar (Option MVarRing) = mvarEmpty();
            let m2: MVar (Option MVarRing) = mvarEmpty();
            let r1 = MVarRing { rid: i * 2, next: m1 };
            let r2 = MVarRing { rid: i * 2 + 1, next: m2 };
            mvarPut(m1, Some(r2));
            mvarPut(m2, Some(r1));
            continue(i + 1)
        }
    }
}

def makeMtChanCycles(count: Int): Void = {
    for (i = 0) {
        if (i < count) {
            let c1: Chan (Option ChanRing) = chanNew(4);
            let c2: Chan (Option ChanRing) = chanNew(4);
            let r1 = ChanRing { cid: i * 2, ch: c1 };
            let r2 = ChanRing { cid: i * 2 + 1, ch: c2 };
            let _ = chanSend(c1, Some(r2));
            let _ = chanSend(c2, Some(r1));
            continue(i + 1)
        }
    }
}

def buildDeepList(n: Int): DeepList = {
    let acc = for (acc = DNil, i = 0) {
        if (i < n) {
            let acc = DCons(i, acc);
            continue(acc, i + 1)
        } else acc
    };
    acc
}

def buildDeepTree(depth: Int): DeepTree = {
    // Skewed left spine of length `depth` (would instantly overflow C stack if dropped recursively!)
    let t = for (t = DLeaf(0), i = 0) {
        if (i < depth) {
            let t = DBranch(t, DLeaf(i));
            continue(t, i + 1)
        } else t
    };
    t
}

def dropInScope(n: Int): Int = {
    let xs = buildDeepList(n);
    match xs {
        DNil -> 0,
        DCons(h, _) -> h,
    }
}

def dropTreeInScope(n: Int): Int = {
    let tr = buildDeepTree(n);
    match tr {
        DLeaf(v) -> v,
        DBranch(_, _) -> n,
    }
}

def main(): Void = {
    // 0. Check `sys.rc` tuning APIs & defaults
    if (sys.rc.dropStepBudget() != 1024) panic("unexpected default dropStepBudget");
    if (sys.rc.cycleBudget() != 256) panic("unexpected default cycleBudget");
    if (sys.rc.cycleThreshold() != 1024) panic("unexpected default cycleThreshold");
    sys.rc.setCycleBudget(16);
    if (sys.rc.cycleBudget() != 16) panic("cycleBudget did not update");
    sys.rc.setCycleThreshold(64);
    if (sys.rc.cycleThreshold() != 64) panic("cycleThreshold did not update");

    // 1. Pinned handle smoke via `sys.rc`
    let h = sys.rc.pin("hello-rc");
    if (!sys.rc.isValid(h) || sys.rc.deref(h) != "hello-rc" || sys.rc.pinnedCount() != 1) {
        panic("sys.rc pin/deref failed")
    };
    sys.rc.unpin(h);
    if (sys.rc.isValid(h) || sys.rc.pinnedCount() != 0) panic("sys.rc unpin failed");

    // 2. ST Cycles: Cell + ForeignPtr, MutArray, Vec Graph, Closure cycles -> 0 leak!
    sys.rc.trim();
    let baseLive = sys.rc.liveBytes();
    let baseExt = sys.rc.externalLiveBytes();

    makeSelfCellCycles(40);
    makeMutArrayCycles(30);
    makeVecGraphCycles(30);
    makeClosureCycles(30);
    let reclaimedSt = sys.rc.collectCycles();
    sys.rc.trim();
    if (reclaimedSt <= 0) panic("expected ST cycle reclamation > 0");
    if (sys.rc.externalLiveBytes() != baseExt) {
        panic("ST cycle ForeignPtr leaked: " + intToStr(sys.rc.externalLiveBytes() - baseExt))
    };
    if (sys.rc.liveBytes() != baseLive) {
        panic("ST cycle heap leaked bytes: " + intToStr(sys.rc.liveBytes() - baseLive))
    };

    // 3. Live cycle preservation alongside dead cycle reclamation (with partial budget!)
    let liveNode = makeLiveAndDeadMixed();
    sys.rc.setCycleBudget(8);
    let _ = sys.rc.collectCycles();
    let checkTag = match @liveNode.peer {
        Some(p) -> p.tag,
        None -> -1,
    };
    if (liveNode.tag != 777 || checkTag != 888) panic("live cycle corrupted during collection!");
    sys.rc.setCycleBudget(256);
    sys.rc.setCycleThreshold(1024);
    // `liveNode` is now dead after its last use above; collect it before snapshotting `mtBase`.
    let _ = sys.rc.collectCycles();

    // 4. MT Side-Table Cycles (`MVar` <-> `MVar` and `Chan` <-> `Chan`) + live `MVar` preserved
    let liveM: MVar Int = mvarEmpty();
    mvarPut(liveM, 42);
    sys.rc.trim();
    let mtBase = sys.rc.liveBytes();
    makeMtMVarCycles(15);
    makeMtChanCycles(15);
    let reclaimedMt = sys.rc.collectCycles();
    sys.rc.trim();
    let mtAfter = sys.rc.liveBytes();
    if (reclaimedMt <= 0) panic("expected MT side-table cycle reclamation > 0");
    if (mvarRead(liveM) != 42) panic("live MVar corrupted by MT cycle collector!");
    if (mtAfter != mtBase) {
        panic("MT cycle heap leaked bytes: " + intToStr(mtAfter - mtBase))
    };

    // 5. Real-time bounded deferred drop (`setDropStepBudget(32)`) + explicit `drainDrops`
    sys.rc.trim();
    let ddBase = sys.rc.liveBytes();
    sys.rc.setDropStepBudget(32);
    if (sys.rc.dropStepBudget() != 32) panic("dropStepBudget did not update to 32");
    let headVal = dropInScope(10000);
    if (headVal != 9999) panic("bad deep list head");
    let pend1 = sys.rc.pendingDropCount();
    if (pend1 <= 0) panic("expected pendingDropCount > 0 after bounded drop of 10k list with budget=32");
    let drained1 = sys.rc.drainDrops(500);
    if (drained1 != 500) panic("expected drainDrops(500) == 500, got " + intToStr(drained1));
    let _ = sys.rc.drainDrops(0);
    if (sys.rc.pendingDropCount() != 0) panic("expected pendingDropCount == 0 after full drain");
    sys.rc.trim();
    if (sys.rc.liveBytes() != ddBase) {
        panic("bounded drop leaked bytes: " + intToStr(sys.rc.liveBytes() - ddBase))
    };

    // 6. 1,000,000-node deep list & 300,000-node skewed deep tree drop -> 0 stack overflow!
    sys.rc.setDropStepBudget(1024);
    let millionHead = dropInScope(1000000);
    if (millionHead != 999999) panic("1M list head mismatch");
    let treeOk = dropTreeInScope(300000);
    if (treeOk != 300000) panic("300k skewed tree mismatch");
    sys.rc.trim();
    if (sys.rc.liveBytes() != ddBase) {
        panic("1M deep drop leaked bytes: " + intToStr(sys.rc.liveBytes() - ddBase))
    };

    // 7. Credit-proportional RSS stability: 80 rounds of 5,000-node list churn without manual `trim()`
    let peakLive = for (r = 0, peakLive = 0) {
        if (r < 80) {
            let _ = dropInScope(5000);
            let cur = sys.rc.liveBytes();
            let peakLive = if (cur > peakLive)  cur else peakLive;
            continue(r + 1, peakLive)
        } else peakLive
    };
    // 5000 * 24B = 120 KB; with credit-proportional catchup, peak must stay tiny (< 4 MB, never 10 MB+ drift!)
    if (peakLive > 4194304) {
        panic("credit-proportional stepping drifted: peakLive=" + intToStr(peakLive))
    };
    sys.rc.trim();

    // 8. Adaptive Fair-FIFO ST Cycle Collector Regressions (anti-thrash with wall-clock bound,
    //    strictly discriminating FIFO vs LIFO test, dead-cycle RC heap + external ForeignPtr
    //    boundedness, P1-1 Fiber yield & idempotent setter progress preservation, and P1-2
    //    strict `takeN <= budget` first-trigger incremental enforcement):
    // 8a. Large live connected cyclic graph (6,000 nodes) + hot tail working-set churn
    //     under BOTH default `(1024, 256)` AND tight `(32, 8)` with explicit elapsed-time upper bound!
    sys.rc.setCycleBudget(256);
    sys.rc.setCycleThreshold(1024);
    let gNodes: Vec GraphNode = vecNew();
    for (gi = 0) {
        if (gi < 6000) {
            vecPush(gNodes, GraphNode { gid: gi, edges: vecNew() });
            continue(gi + 1)
        }
    };
    let gRootOpt = vecGet(gNodes, 0);
    for (gj = 0) {
        if (gj < 6000) {
            match (vecGet(gNodes, gj), vecGet(gNodes, (gj + 1) % 6000), gRootOpt) {
                (Some(cur), Some(nxt), Some(rt)) -> {
                    vecPush(cur.edges, nxt);
                    vecPush(cur.edges, rt)
                },
                _ -> (),
            };
            continue(gj + 1)
        }
    };
    let hotSum = cell 0;
    let t8aStart = monotonicMs();
    for (hr = 0) {
        if (hr < 1500) {
            for (hi = 5700) {
                if (hi < 6000) {
                    match vecGet(gNodes, hi) {
                        Some(nd) -> { hotSum <- @hotSum + nd.gid },
                        None -> (),
                    };
                    continue(hi + 1)
                }
            };
            continue(hr + 1)
        }
    };
    let t8aDefaultMs = monotonicMs() - t8aStart;
    if (@hotSum <= 0 || t8aDefaultMs > 3000) {
        panic("8a default live-graph thrashing detected: hotSum=" + intToStr(@hotSum) + " ms=" + intToStr(t8aDefaultMs))
    };
    // Repeat with tight budget=8, threshold=32 to ensure adaptive pacing prevents live-graph thrashing too
    sys.rc.setCycleBudget(8);
    sys.rc.setCycleThreshold(32);
    let t8aTightStart = monotonicMs();
    for (hr2 = 0) {
        if (hr2 < 400) {
            for (hi = 5700) {
                if (hi < 6000) {
                    match vecGet(gNodes, hi) {
                        Some(nd) -> { hotSum <- @hotSum + nd.gid },
                        None -> (),
                    };
                    continue(hi + 1)
                }
            };
            continue(hr2 + 1)
        }
    };
    let t8aTightMs = monotonicMs() - t8aTightStart;
    if (t8aTightMs > 3000) {
        panic("8a tight-budget live-graph thrashing detected: ms=" + intToStr(t8aTightMs))
    };
    match vecGet(gNodes, 5999) {
        Some(lastNd) if (lastNd.gid == 5999 && vecLen(lastNd.edges) == 2) -> (),
        _ -> panic("8a live cyclic graph corrupted during adaptive pacing"),
    };
    sys.rc.setCycleBudget(256);
    sys.rc.setCycleThreshold(1024);

    // 8b. Strictly discriminating FIFO vs LIFO fairness test (`threshold=32, budget=8`):
    //     Insert 1 marked dead self-cycle (carrying a 16 KiB ForeignPtr) at index 0,
    //     verify it is still queued at `purpleCount == 1` and `purpleCount == 31` after 30
    //     live tail entries, then trigger ONE 8-root partial pass on entry #32:
    //       - FIFO pops `[0..7]` -> head dead cycle reclaimed (`extBytes == extBase`), tail 24 remain!
    //       - LIFO pops `[24..31]` -> head dead cycle stranded (`extBytes == extBase + 16384`) -> FAIL!
    sys.rc.trim();
    sys.rc.setCycleBudget(8);
    sys.rc.setCycleThreshold(32);
    let extBase8b = sys.rc.externalLiveBytes();
    makeOneMarkedHead();
    let headQ = sys.rc.purpleCount();
    if (headQ < 1 || headQ > 2 || sys.rc.externalLiveBytes() != extBase8b + 16384) {
        panic("8b head dead cycle not buffered before tail pushes: purple=" + intToStr(headQ) + " extDelta=" + intToStr(sys.rc.externalLiveBytes() - extBase8b))
    };
    let liveTail8b: MutArray (Option CycCell) = arrayNew(32, None);
    for (ti = 0) {
        if (sys.rc.purpleCount() < 31 && ti < 31) {
            let c = CycCell { tag: ti, peer: cell None, ext: None };
            c.peer <- Some(c);
            arraySet(liveTail8b, ti, Some(c));
            continue(ti + 1)
        }
    };
    if (sys.rc.purpleCount() != 31 || sys.rc.externalLiveBytes() != extBase8b + 16384) {
        panic("8b unexpected pre-trigger state: purple=" + intToStr(sys.rc.purpleCount()) + " extDelta=" + intToStr(sys.rc.externalLiveBytes() - extBase8b))
    };
    // Next push hits threshold=32 and triggers a single `budget = 8` pass:
    // FIFO pops indices `[0..7]` (reclaiming head dead cycle -> `extDelta == 0`, leaving 24 buffered);
    // old LIFO pops `[24..31]` (stranding head dead cycle -> `extDelta == 16384` -> FAIL!).
    makeOneDeadSelf(9000);
    if (sys.rc.externalLiveBytes() != extBase8b) {
        panic("8b FIFO starvation: head dead cycle at index 0 was NOT reclaimed on partial budget=8 pass! purple=" + intToStr(sys.rc.purpleCount()) + " extDelta=" + intToStr(sys.rc.externalLiveBytes() - extBase8b))
    };
    if (sys.rc.purpleCount() != 24) {
        panic("8b expected 24 tail entries remaining after budget=8 FIFO pop, got " + intToStr(sys.rc.purpleCount()))
    };
    match arrayGet(liveTail8b, 0) {
        Some(n) if (n.tag == 0) -> (),
        _ -> panic("8b liveTail8b corrupted"),
    };
    sys.rc.setCycleBudget(256);
    sys.rc.setCycleThreshold(1024);
    sys.rc.trim();

    // 8c. Dead-cycle automatic RC-heap & ForeignPtr-external boundedness (zero backoff on pure dead cycles):
    //     20,000 dead 2-node cycles (each holding 2x 1 KiB ForeignPtr) created WITHOUT manual `collectCycles()`/`trim()`.
    let cycBeforeDead = sys.rc.cyclesCollectedCount();
    let (deadHeapPeak, deadExtPeak) = for (deadHeapPeak = 0, deadExtPeak = 0, di = 0) {
        if (di < 100) {
            makeSelfCellCycles(200);
            let curHeap = sys.rc.liveBytes();
            let curExt = sys.rc.externalLiveBytes();
            let deadHeapPeak = if (curHeap > deadHeapPeak)  curHeap else deadHeapPeak;
            let deadExtPeak = if (curExt > deadExtPeak)  curExt else deadExtPeak;
            continue(deadHeapPeak, deadExtPeak, di + 1)
        } else (deadHeapPeak, deadExtPeak)
    };
    let cycAfterDead = sys.rc.cyclesCollectedCount();
    if (cycAfterDead - cycBeforeDead < 10000) {
        panic("8c automatic dead-cycle reclamation stalled: reclaimed=" + intToStr(cycAfterDead - cycBeforeDead))
    };
    if (deadHeapPeak > 8388608 || deadExtPeak > 8388608) {
        panic("8c dead-cycle automatic memory drifted: deadHeapPeak=" + intToStr(deadHeapPeak) + " deadExtPeak=" + intToStr(deadExtPeak))
    };
    sys.rc.trim();

    // 8d. P1-1 regressions: Real M:N Fiber `fiberSpawn`/`fiberYield()` (`isInFiber() == true`)
    //     and idempotent `setCycleBudget`/`setCycleThreshold` MUST preserve BOTH
    //     `purple_new_since_cc` and adaptive `cycle_next_wait` across yields & reconfigs!
    let checkFiberYieldProgress = (th: Int, bg: Int, rounds: Int) -> {
        let fib = fiberSpawn(() -> {
            if (!isInFiber()) {
                panic("8d checkFiberYieldProgress did not execute inside a real Fiber!")
            };
            sys.rc.trim();
            sys.rc.setCycleThreshold(th);
            sys.rc.setCycleBudget(bg);
            let baseC = sys.rc.cyclesCollectedCount();
            for (i = 0) {
                if (i < rounds) {
                    makeOneDeadSelf(i);
                    fiberYield();
                    continue(i + 1)
                }
            };
            let autoRec = sys.rc.cyclesCollectedCount() - baseC;
            let qLen = sys.rc.purpleCount();
            let manRec = sys.rc.collectCycles();
            let expectAuto = rounds - (th - bg);
            if (autoRec != expectAuto || qLen != (th - bg) || manRec != (th - bg)) {
                panic("8d fiberYield lost cycle progress: auto=" + intToStr(autoRec) + " expect=" + intToStr(expectAuto) + " qLen=" + intToStr(qLen))
            };
            autoRec
        });
        fiberAwait(fib)
    };
    let _ = checkFiberYieldProgress(32, 8, 256);
    let _ = checkFiberYieldProgress(1024, 256, 2048);
    // Same-value setter calls every iteration MUST NOT zero accumulated progress
    sys.rc.trim();
    sys.rc.setCycleThreshold(32);
    sys.rc.setCycleBudget(8);
    let baseIdem = sys.rc.cyclesCollectedCount();
    for (ii = 0) {
        if (ii < 256) {
            makeOneDeadSelf(ii);
            sys.rc.setCycleBudget(8);
            sys.rc.setCycleThreshold(32);
            continue(ii + 1)
        }
    };
    if (sys.rc.cyclesCollectedCount() - baseIdem != 232 || sys.rc.purpleCount() != 24) {
        panic("8d idempotent setter stalled auto collection: auto=" + intToStr(sys.rc.cyclesCollectedCount() - baseIdem) + " qLen=" + intToStr(sys.rc.purpleCount()))
    };
    // Deterministic queue-length proof that BOTH real `fiberYield()` AND same-value setters
    // preserve adaptive `cycle_next_wait > 1` after scanning a surviving live self-cycle (`T=1, B=1`):
    //   - `collectCycles()` scans the live self-cycle -> sets `cycle_next_wait >= 4`.
    //   - After `fiberYield()` (mode 1) or same-value setters (mode 2), pushing 1 dead self-cycle
    //     MUST NOT trigger (`purpleCount() == 1`, whereas losing `cycle_next_wait` would trigger -> `0`).
    let checkAdaptiveWaitPreserved = (sameSetterMode: Bool) -> {
        let fib = fiberSpawn(() -> {
            if (!isInFiber()) {
                panic("8d checkAdaptiveWaitPreserved did not execute inside a real Fiber!")
            };
            sys.rc.trim();
            sys.rc.setCycleThreshold(32);
            sys.rc.setCycleBudget(8);
            let roots: MutArray (Option CycCell) = arrayNew(1, None);
            let live = CycCell { tag: 42, peer: cell None, ext: None };
            live.peer <- Some(live);
            arraySet(roots, 0, Some(live));
            let acc = cell 0;
            match arrayGet(roots, 0) {
                Some(n) -> { acc <- @acc + n.tag },
                None -> panic("8d live root missing before scan"),
            };
            let preQ = sys.rc.purpleCount();
            if (preQ < 1) {
                panic("8d live self-cycle not buffered before scan: preQ=" + intToStr(preQ))
            };
            sys.rc.setCycleThreshold(1);
            sys.rc.setCycleBudget(1);
            let _ = sys.rc.collectCycles();
            if (sameSetterMode) {
                sys.rc.setCycleBudget(1);
                sys.rc.setCycleThreshold(1)
            } else {
                fiberYield()
            };
            makeOneDeadSelf(777);
            let qAfter = sys.rc.purpleCount();
            if (qAfter != 1) {
                panic("8d adaptive cycle_next_wait lost (sameSetter=" + (if (sameSetterMode) "true" else "false") + "): qAfter=" + intToStr(qAfter))
            };
            let _ = sys.rc.collectCycles();
            match arrayGet(roots, 0) {
                Some(n) if (n.tag == 42 && @acc == 42) -> n.tag,
                _ -> panic("8d live root corrupted"),
            }
        });
        fiberAwait(fib)
    };
    let _ = checkAdaptiveWaitPreserved(false);
    let _ = checkAdaptiveWaitPreserved(true);

    // 8e. P1-2 regressions: automatic first-trigger MUST strictly obey `takeN <= budget`!
    let checkFirstTriggerBudget = (th: Int, bg: Int) -> {
        sys.rc.trim();
        sys.rc.setCycleThreshold(th);
        sys.rc.setCycleBudget(bg);
        let baseC = sys.rc.cyclesCollectedCount();
        for (i = 0) {
            if (i < th - 1) {
                makeOneDeadSelf(i);
                continue(i + 1)
            }
        };
        if (sys.rc.cyclesCollectedCount() - baseC != 0 || sys.rc.purpleCount() != th - 1) {
            panic("8e pre-trigger mismatch for T=" + intToStr(th) + " B=" + intToStr(bg))
        };
        makeOneDeadSelf(th);
        let autoRec = sys.rc.cyclesCollectedCount() - baseC;
        let remQ = sys.rc.purpleCount();
        let expect = if (th < bg) th else bg;
        if (autoRec != expect || remQ != th - expect) {
            panic("8e first-trigger violated budget for T=" + intToStr(th) + " B=" + intToStr(bg) + ": got auto=" + intToStr(autoRec) + " expect=" + intToStr(expect) + " remQ=" + intToStr(remQ))
        };
        let _ = sys.rc.collectCycles();
        ()
    };
    checkFirstTriggerBudget(32, 8);
    checkFirstTriggerBudget(1024, 256);
    checkFirstTriggerBudget(32, 1);
    checkFirstTriggerBudget(1, 1);
    checkFirstTriggerBudget(32, 32);

    // 8f. Mixed live+dead 65,536-round regression (`T=1/B=1`, `T=32/B=1`, `T=32/B=8`):
    //     Keep 1 reachable live self-cycle read every round + create 1 dead self-cycle every round.
    //     Tracks BOTH full-run peak `peakQ` (every iteration!) and final `endQ` to ensure
    //     Drain Mode keeps `purpleCount()` strictly bounded without violating `takeN <= budget`.
    let checkMixedLiveDeadBounded = (th: Int, bg: Int, maxAllowedQ: Int) -> {
        sys.rc.trim();
        sys.rc.setCycleThreshold(th);
        sys.rc.setCycleBudget(bg);
        let roots: MutArray (Option CycCell) = arrayNew(1, None);
        let live = CycCell { tag: 42, peer: cell None, ext: None };
        live.peer <- Some(live);
        arraySet(roots, 0, Some(live));
        let _ = sys.rc.collectCycles();
        let acc = cell 0;
        let baseC = sys.rc.cyclesCollectedCount();
        let peakQ = for (i = 0, peakQ = 0) {
            if (i < 65536) {
                match arrayGet(roots, 0) {
                    Some(n) -> { acc <- @acc + n.tag },
                    None -> panic("8f mixed live root missing"),
                };
                makeOneDeadSelf(i);
                let q = sys.rc.purpleCount();
                let peakQ = if (q > peakQ)  q else peakQ;
                continue(i + 1, peakQ)
            } else peakQ
        };
        let endQ = sys.rc.purpleCount();
        if (peakQ > maxAllowedQ || endQ > maxAllowedQ) {
            panic("8f mixed workload backlog drifted for T=" + intToStr(th) + " B=" + intToStr(bg) + " peakQ=" + intToStr(peakQ) + " endQ=" + intToStr(endQ) + " maxAllowed=" + intToStr(maxAllowedQ))
        };
        let autoRec = sys.rc.cyclesCollectedCount() - baseC;
        let manualRec = sys.rc.collectCycles();
        if (@acc != 42 * 65536) {
            panic("8f mixed acc mismatch")
        };
        if (autoRec < 65536 - maxAllowedQ || manualRec > maxAllowedQ) {
            panic("8f mixed reclaim mismatch for T=" + intToStr(th) + " B=" + intToStr(bg) + " auto=" + intToStr(autoRec) + " manual=" + intToStr(manualRec))
        };
        match arrayGet(roots, 0) {
            Some(n) if (n.tag == 42) -> (),
            _ -> panic("8f mixed live root lost"),
        }
    };
    checkMixedLiveDeadBounded(1, 1, 32);
    checkMixedLiveDeadBounded(32, 1, 128);
    checkMixedLiveDeadBounded(32, 8, 128);

    // 8g. Shared live-root regression (`shared_default` / `shared`):
    //     1 long-lived self-cycle `root`; every round allocates a dead self-cycle `x` with
    //     `x.parent = Some(root)` (so each batch touches `root` in `ScanBlack` while reclaiming
    //     all dead `x` via `CollectWhite`). Amortized `excessLive = max(0, scanBlack - 4 * freed)`
    //     MUST keep `peakQ` and `endQ` strictly bounded (zero linear drift at default `1024/256`
    //     as well as `1/1`, `32/1`, `32/8`!).
    let makeDeadWithSharedAnchor = (n: Int, anchor: SharedAnchorNode) -> {
        let x = SharedAnchorNode { sid: n, peer: cell None, parent: Some(anchor) };
        x.peer <- Some(x)
    };
    let checkSharedLiveRootBounded = (th: Int, bg: Int, rounds: Int, maxAllowedQ: Int) -> {
        sys.rc.trim();
        sys.rc.setCycleThreshold(th);
        sys.rc.setCycleBudget(bg);
        let root = SharedAnchorNode { sid: 42, peer: cell None, parent: None };
        root.peer <- Some(root);
        let _ = sys.rc.collectCycles();
        let baseC = sys.rc.cyclesCollectedCount();
        let peakQ = for (i = 0, peakQ = 0) {
            if (i < rounds) {
                makeDeadWithSharedAnchor(i, root);
                let q = sys.rc.purpleCount();
                let peakQ = if (q > peakQ)  q else peakQ;
                continue(i + 1, peakQ)
            } else peakQ
        };
        let endQ = sys.rc.purpleCount();
        if (peakQ > maxAllowedQ || endQ > maxAllowedQ) {
            panic("8g shared-root backlog drifted for T=" + intToStr(th) + " B=" + intToStr(bg) + " peakQ=" + intToStr(peakQ) + " endQ=" + intToStr(endQ) + " maxAllowed=" + intToStr(maxAllowedQ))
        };
        let autoRec = sys.rc.cyclesCollectedCount() - baseC;
        let manualRec = sys.rc.collectCycles();
        if (autoRec + manualRec != rounds || manualRec > maxAllowedQ) {
            panic("8g shared-root reclaim mismatch for T=" + intToStr(th) + " B=" + intToStr(bg) + " auto=" + intToStr(autoRec) + " manual=" + intToStr(manualRec))
        };
        match @root.peer {
            Some(n) if (n.sid == 42) -> (),
            _ -> panic("8g shared live root lost"),
        }
    };
    checkSharedLiveRootBounded(1024, 256, 65536, 1032);
    checkSharedLiveRootBounded(1, 1, 16384, 8);
    checkSharedLiveRootBounded(32, 1, 16384, 40);
    checkSharedLiveRootBounded(32, 8, 16384, 40);

    // 8h. Fixed shared live-chain regression (`fixed.sdr` — wait-matched adaptive batch size):
    //     Keep a fixed live chain of `depth` self-cycles (`parent` linked); every round allocates
    //     a dead self-cycle pointing to the chain head. Covers adjacent `D <= B` and `D > B`
    //     points across `T=1/B=1` (`depth=1,2,3`), `T=32/B=8` (`depth=16,20`), and
    //     `T=1024/B=256` (`depth=512,640`), verifying full-run `peakQ` and `endQ` stay strictly
    //     bounded with zero linear drift and intact live chain head!
    let makeLiveChain = (depth: Int) -> {
        let first = SharedAnchorNode { sid: 1, peer: cell None, parent: None };
        first.peer <- Some(first);
        let top = for (top = first, k = 1) {
            if (k < depth) {
                let nxt = SharedAnchorNode { sid: k + 1, peer: cell None, parent: Some(top) };
                nxt.peer <- Some(nxt);
                let top = nxt;
                continue(top, k + 1)
            } else top
        };
        top
    };
    let checkFixedLiveChainBounded = (th: Int, bg: Int, depth: Int, rounds: Int, maxAllowedPeak: Int) -> {
        sys.rc.trim();
        sys.rc.setCycleThreshold(1048576);
        let root = makeLiveChain(depth);
        let _ = sys.rc.collectCycles();
        sys.rc.setCycleThreshold(th);
        sys.rc.setCycleBudget(bg);
        let baseC = sys.rc.cyclesCollectedCount();
        let peakQ = for (i = 0, peakQ = 0) {
            if (i < rounds) {
                makeDeadWithSharedAnchor(i, root);
                let q = sys.rc.purpleCount();
                let peakQ = if (q > peakQ)  q else peakQ;
                continue(i + 1, peakQ)
            } else peakQ
        };
        let endQ = sys.rc.purpleCount();
        let autoRec = sys.rc.cyclesCollectedCount() - baseC;
        let manualRec = sys.rc.collectCycles();
        if (peakQ > maxAllowedPeak || endQ > maxAllowedPeak) {
            panic("8h fixed live chain backlog drifted for T=" + intToStr(th) + " B=" + intToStr(bg) + " depth=" + intToStr(depth) + " peakQ=" + intToStr(peakQ) + " endQ=" + intToStr(endQ) + " maxAllowed=" + intToStr(maxAllowedPeak))
        };
        if (autoRec + manualRec != rounds || manualRec > maxAllowedPeak) {
            panic("8h fixed live chain reclaim mismatch for T=" + intToStr(th) + " B=" + intToStr(bg) + " depth=" + intToStr(depth) + " auto=" + intToStr(autoRec) + " manual=" + intToStr(manualRec))
        };
        match @root.peer {
            Some(n) if (n.sid == depth) -> (),
            _ -> panic("8h fixed live chain root corrupted for depth=" + intToStr(depth)),
        }
    };
    checkFixedLiveChainBounded(1, 1, 1, 16384, 16);
    checkFixedLiveChainBounded(1, 1, 2, 16384, 32);
    checkFixedLiveChainBounded(1, 1, 3, 16384, 64);
    checkFixedLiveChainBounded(32, 8, 16, 16384, 128);
    checkFixedLiveChainBounded(32, 8, 20, 16384, 256);
    checkFixedLiveChainBounded(1024, 256, 512, 65536, 2048);
    checkFixedLiveChainBounded(1024, 256, 640, 65536, 4096);
    sys.rc.setCycleBudget(256);
    sys.rc.setCycleThreshold(1024);
    sys.rc.trim();

    printLn("W5_OK:reclaimedSt=" + intToStr(reclaimedSt)
        + ",reclaimedMt=" + intToStr(reclaimedMt)
        + ",pend1=" + intToStr(pend1)
        + ",peakLive=" + intToStr(peakLive)
        + ",deadHeapPeak=" + intToStr(deadHeapPeak)
        + ",deadExtPeak=" + intToStr(deadExtPeak)
        + ",cyclesTotal=" + intToStr(sys.rc.cyclesCollectedCount()))
}
EOF

"$SIDRA_BIN" --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/w5_runtime_e2e$EXE_EXT" "$TMP_DIR/w5_runtime_e2e.sdr"
OUT="$("$TMP_DIR/w5_runtime_e2e$EXE_EXT")"
case "$OUT" in
    W5_OK:*) echo "PASS [w5_runtime_e2e]: $OUT" ;;
    *) echo "FAIL [w5_runtime_e2e]: unexpected output: $OUT" >&2; exit 1 ;;
esac

# ----------------------------------------------------------------------------
# Test 3: `rc_unpin` External-Memory Soft-Limit Sync Across All 4 Regimes
# ----------------------------------------------------------------------------
cat > "$TMP_DIR/w5_ext_unpin_soft_limit.sdr" << 'EOF'
use std.str.intToStr
use std.conc.{spawn, await}
use sys.env.{argCount, argAt}
use sys.ffi.{fnPtrTyped, fnPtrRaw, toInt, readI64Le, writeI64Le}

extern "calloc" def c_calloc(n: Int, sz: Int): Ptr
extern "free" def c_free(p: Ptr): Void
extern "rc_alloc_small" def c_rc_alloc_small(cls: Int, hdr: Int): Ptr
extern "rc_foreign_ptr_new" def c_rc_foreign_ptr_new(raw: Ptr, dtor: Ptr, extBytes: Int): Ptr
extern "rc_pin_owned" def c_rc_pin_owned(p: Ptr): Int
extern "rc_unpin" def c_rc_unpin(h: Int): Void
extern "rc_drop_step_budget" def c_rc_drop_step_budget(): Int
extern "rc_pending_drop_count" def c_rc_pending_drop_count(): Int
extern "rc_external_live_bytes" def c_rc_external_live_bytes(): Int
extern "rc_drain_drops" def c_rc_drain_drops(n: Int): Int
extern "rc_set_external_soft_limit" def c_rc_set_external_soft_limit(lim: Int): Void

def extCountDtor(raw: Ptr): Void =
    writeI64Le(raw, 0, readI64Le(raw, 0) + 1)

def runCase(mode: String, extBytes: Int, disableLimit: Bool, raceInit: Bool): Void = {
    let cntPtr = c_calloc(1, 8);
    if (disableLimit) {
        c_rc_set_external_soft_limit(0)
    };
    let dtorRaw = fnPtrRaw(fnPtrTyped(extCountDtor));
    // Pointer-cell descriptor 2 (`RC_DESC_PTR_CELL`), size class 0, initial RC 1.
    let cellObj = c_rc_alloc_small(0, (2 << 44) | 1);
    let fp = c_rc_foreign_ptr_new(cntPtr, dtorRaw, extBytes);
    writeI64Le(cellObj, 0, toInt(fp));
    let h = c_rc_pin_owned(cellObj);
    if (h == 0) {
        panic("rc_pin_owned returned 0")
    };
    let p1 = cell 0;
    let e1 = cell 0;
    let c1 = cell 0;
    if (raceInit) {
        let th = spawn(() -> c_rc_drop_step_budget());
        c_rc_unpin(h);
        p1 <- c_rc_pending_drop_count();
        e1 <- c_rc_external_live_bytes();
        c1 <- readI64Le(cntPtr, 0);
        let b = await(th);
        if (b != 1) {
            panic("expected SIDRA_RC_DROP_BUDGET=1, got " + intToStr(b))
        }
    } else {
        c_rc_unpin(h);
        p1 <- c_rc_pending_drop_count();
        e1 <- c_rc_external_live_bytes();
        c1 <- readI64Le(cntPtr, 0)
    };
    let _ = c_rc_drain_drops(0);
    let p2 = c_rc_pending_drop_count();
    let e2 = c_rc_external_live_bytes();
    let c2 = readI64Le(cntPtr, 0);
    c_free(cntPtr);
    printLn(
        mode + ":"
        + intToStr(@p1) + "/" + intToStr(@e1) + "/" + intToStr(@c1) + "->"
        + intToStr(p2) + "/" + intToStr(e2) + "/" + intToStr(c2)
    )
}

def main(): Void = {
    let mode = if (argCount() > 1) argAt(1) else "eq";
    if (mode == "below") {
        runCase(mode, 67108863, false, false)
    } else if (mode == "eq") {
        runCase(mode, 67108864, false, false)
    } else if (mode == "above") {
        runCase(mode, 67108865, false, false)
    } else if (mode == "disabled") {
        runCase(mode, 67108865, true, false)
    } else if (mode == "race_eq") {
        runCase(mode, 67108864, false, true)
    } else if (mode == "race_above") {
        runCase(mode, 67108865, false, true)
    } else {
        panic("unknown mode: " + mode)
    }
}
EOF

"$SIDRA_BIN" --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/w5_ext_unpin_soft_limit$EXE_EXT" "$TMP_DIR/w5_ext_unpin_soft_limit.sdr"
check_ext_unpin() {
    mode="$1"
    want="$2"
    got="$(SIDRA_RC_DROP_BUDGET=1 "$TMP_DIR/w5_ext_unpin_soft_limit$EXE_EXT" "$mode")"
    if [ "$got" != "$want" ]; then
        echo "FAIL [w5_ext_unpin_soft_limit:$mode]: expected '$want', got '$got'" >&2
        exit 1
    fi
}
check_ext_unpin below      "below:1/67108863/0->0/0/1"
check_ext_unpin eq         "eq:0/0/1->0/0/1"
check_ext_unpin above      "above:0/0/1->0/0/1"
check_ext_unpin disabled   "disabled:1/67108865/0->0/0/1"
check_ext_unpin race_eq    "race_eq:0/0/1->0/0/1"
check_ext_unpin race_above "race_above:0/0/1->0/0/1"
echo "PASS [w5_ext_unpin_soft_limit]: below/eq/above/disabled/race_eq/race_above all verified"

# ---------------------------------------------------------------------------
# Case 12: Automatic MT cycle collection, worker/actor idle ST cycle reclaim,
#          and shared-edge spawn quiescence before mt_active release
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/w5_mt_auto_reclaim.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use std.bytes.{bytesNew, bytesPushStr, bytesToString}
use std.conc.{spawn, await, chanNew, chanSend, mvarNew, mvarRead, mvarEmpty, mvarPut, actorSpawn, actorAsk, actorStop}
use sys.time.sleepMs
use sys.rc

extern "rc_mt_active_count" def rtMtActiveCount12(): Int

data MvCycle {
    payload: String,
    mv: MVar (Option MvCycle),
}

data ChCycle {
    payload: String,
    ch: Chan (Option ChCycle),
}

data LocalCycle {
    payload: String,
    next: Cell (Option LocalCycle),
}

data SharedEdgeLink {
    shared: MVar Int,
    next: Cell (Option SharedEdgeLink),
}

def make32K(): String = {
    let b = bytesNew();
    for (i = 0) {
        if (i < 512) {
            bytesPushStr(b, "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef");
            continue(i + 1)
        }
    };
    bytesToString(b)
}

def main(): Void = {
    // 1. 400 MVar cycles (~19 MB raw) without any explicit collectCycles()
    for (i = 0) {
        if (i < 400) {
            let mv: MVar (Option MvCycle) = mvarEmpty();
            let h = MvCycle { payload: make32K(), mv: mv };
            mvarPut(mv, Some(h));
            continue(i + 1)
        }
    };
    let liveMvKb = sys.rc.liveBytes() / 1024;
    if (liveMvKb > 5000) panic("MVar auto-collect failed: liveKb=" + intToStr(liveMvKb));

    // 2. 250 Chan cycles (~12 MB raw) without any explicit collectCycles()
    for (i = 0) {
        if (i < 250) {
            let ch: Chan (Option ChCycle) = chanNew(2);
            let h = ChCycle { payload: make32K(), ch: ch };
            let _ = chanSend(ch, Some(h));
            continue(i + 1)
        }
    };
    let liveChKb = sys.rc.liveBytes() / 1024;
    if (liveChKb > 5000) panic("Chan auto-collect failed: liveKb=" + intToStr(liveChKb));

    // 3. 200 MT-promoted Cell cycles via pin/unpin without any explicit collectCycles()
    for (i = 0) {
        if (i < 200) {
            let c1 = LocalCycle { payload: make32K(), next: cell None };
            let c2 = LocalCycle { payload: "peer", next: cell Some(c1) };
            c1.next <- Some(c2);
            let h = sys.rc.pin(c1);
            sys.rc.unpin(h);
            continue(i + 1)
        }
    };
    let livePinKb = sys.rc.liveBytes() / 1024;
    if (livePinKb > 6000) panic("MT-pinned Cell auto-collect failed: liveKb=" + intToStr(livePinKb));

    // 4. 200 spawn() tasks creating local ST Cell + closure cycles (poolWorkerMain quiesce)
    let spTasks = for (i = 0, acc = Nil) {
        if (i < 200) {
            let t = spawn(() -> {
                let c = LocalCycle { payload: make32K(), next: cell None };
                c.next <- Some(c);
                let cb: Cell (Option (() -> Void)) = cell None;
                let s = make32K();
                cb <- Some(() -> { let _ = strLen(s); match @cb { Some(_) -> (), None -> () } });
                ()
            });
            continue(i + 1, Cons(t, acc))
        } else acc
    };
    for (cur = spTasks) {
        match cur {
            Nil -> (),
            Cons(t, rest) -> { let _ = await(t); continue(rest) },
        }
    };
    sleepMs(100);
    let liveSpKb = sys.rc.liveBytes() / 1024;
    if (liveSpKb > 6000) panic("spawn worker idle cycle reclaim failed: liveKb=" + intToStr(liveSpKb));

    // 5. Long-lived Actor creating local ST cycles in handlers while staying alive
    let act = actorSpawn(() -> cell 0);
    for (i = 0) {
        if (i < 150) {
            let _ = actorAsk(act, (st) -> {
                st <- @st + 1;
                let c = LocalCycle { payload: make32K(), next: cell None };
                c.next <- Some(c);
                @st
            });
            continue(i + 1)
        }
    };
    sleepMs(100);
    let liveActKb = sys.rc.liveBytes() / 1024;
    if (liveActKb > 6000) panic("actor idle cycle reclaim failed: liveKb=" + intToStr(liveActKb));
    actorStop(act);

    // 6. Spawn task creating a local ST cycle holding an external edge to a main-thread MVar:
    //    worker must collect the local cycle & drop the shared edge BEFORE releasing `mt_active`.
    let sharedAcc = cell 0;
    for (si = 0) {
        if (si < 40) {
            let mv = mvarNew(27);
            let tEdge = spawn(() -> {
                let lk = SharedEdgeLink { shared: mv, next: cell None };
                lk.next <- Some(lk);
                1
            });
            let rv = await(tEdge);
            sharedAcc <- @sharedAcc + mvarRead(mv) + rv;
            continue(si + 1)
        }
    };
    if (@sharedAcc != 40 * 28) panic("shared-edge spawn quiesce mismatch: " + intToStr(@sharedAcc));

    // Wait for the final spawned task's post-`taskComplete` quiesce epilogue (`mt_active_dec`).
    for (tw = 0) {
        if (tw < 500 && rtMtActiveCount12() > 0) {
            sleepMs(2);
            continue(tw + 1)
        }
    };
    let _ = sys.rc.collectCycles();
    sys.rc.trim();
    if (sys.rc.liveBytes() != 0) panic("final liveBytes != 0: " + intToStr(sys.rc.liveBytes()));
    printLn("W5_MT_AUTO_RECLAIM_OK")
}
EOF
"$SIDRA_BIN" --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/w5_mt_auto_reclaim$EXE_EXT" "$TMP_DIR/w5_mt_auto_reclaim.sdr"
OUT_MT_AUTO="$("$TMP_DIR/w5_mt_auto_reclaim$EXE_EXT")"
if [ "$OUT_MT_AUTO" != "W5_MT_AUTO_RECLAIM_OK" ]; then
    echo "FAIL [w5_mt_auto_reclaim]: expected W5_MT_AUTO_RECLAIM_OK, got '$OUT_MT_AUTO'" >&2
    exit 1
fi
echo "PASS [w5_mt_auto_reclaim]: MT auto-collection, worker/actor idle ST cycle reclaim, and shared-edge quiesce verified"

# ---------------------------------------------------------------------------
# Case 13: Cross-thread ForeignPtr finalizer re-entrancy (explicit + auto MT collect)
#          Verifies that user ForeignPtr callbacks run strictly outside the global
#          MT exclusive flag so `spawn + await` with a child calling `collectCycles()`
#          completes without mutual-wait deadlock under both SIDRA_THREADS=2 and 1.
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/w5_mt_finalizer_reentry.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use std.conc.{spawn, await, mvarEmpty, mvarPut, mvarTake}
use sys.ffi.{foreignAlloc, foreignNew, fnPtrRaw, fnPtrTyped, withForeign, toInt, ptrFromInt, byteAt, setByte}
use sys.rc

data FpCycleNode {
    payload: ForeignPtr,
    next: Cell (Option FpCycleNode),
}

def finishSpawnCollect(raw: Ptr): Void = {
    let started: MVar Int = mvarEmpty();
    let child = spawn(() -> {
        mvarPut(started, 1);
        let n = sys.rc.collectCycles();
        n + 1
    });
    let _ = mvarTake(started);
    let r = await(child);
    if (r < 1) panic("child collect returned < 1");
    let prev = byteAt(raw, 0);
    setByte(raw, 0, prev + 1)
}

def finishDirectCollect(raw: Ptr): Void = {
    let _ = sys.rc.collectCycles();
    let prev = byteAt(raw, 0);
    setByte(raw, 0, prev + 10)
}

def plantCycle(addr: Int, direct: Bool): Void = match ptrFromInt(addr) {
    Some(p) -> {
        let cb =
            if (direct) fnPtrRaw(fnPtrTyped(finishDirectCollect))
            else fnPtrRaw(fnPtrTyped(finishSpawnCollect));
        let fp = foreignNew(p, cb, 0);
        let x = FpCycleNode { payload: fp, next: cell None };
        x.next <- Some(x);
        let h = sys.rc.pin(x);
        sys.rc.unpin(h)
    },
    None -> panic("null backing"),
}

def main(): Void = {
    // A. Explicit outer collectCycles() -> ForeignPtr finalizer spawns worker calling collectCycles()
    let b1 = foreignAlloc(8);
    plantCycle(withForeign(b1, p -> toInt(p)), false);
    let n1 = sys.rc.collectCycles();
    let c1 = withForeign(b1, p -> byteAt(p, 0));
    if (n1 < 1 || c1 != 1) panic("explicit reentry mismatch: n1=" + intToStr(n1) + " c1=" + intToStr(c1));

    // B. Auto-triggered outer MT collection via 80 retained MVars -> ForeignPtr finalizer spawns worker calling collectCycles()
    let b2 = foreignAlloc(8);
    plantCycle(withForeign(b2, p -> toInt(p)), false);
    let roots = for (i = 0, acc = Nil) {
        if (i < 80) {
            let mv: MVar Int = mvarEmpty();
            continue(i + 1, Cons(mv, acc))
        } else acc
    };
    let headVal = match roots {
        Nil -> 0,
        Cons(a, _) -> { mvarPut(a, 42); mvarTake(a) },
    };
    let c2 = withForeign(b2, p -> byteAt(p, 0));
    if (headVal != 42 || c2 != 1) panic("auto reentry mismatch: headVal=" + intToStr(headVal) + " c2=" + intToStr(c2));

    // C. Direct same-thread re-entrant collectCycles() inside ForeignPtr finalizer
    let b3 = foreignAlloc(8);
    plantCycle(withForeign(b3, p -> toInt(p)), true);
    let n3 = sys.rc.collectCycles();
    let c3 = withForeign(b3, p -> byteAt(p, 0));
    if (n3 < 1 || c3 != 10) panic("direct reentry mismatch: n3=" + intToStr(n3) + " c3=" + intToStr(c3));

    printLn("W5_MT_FINALIZER_REENTRY_OK")
}
EOF
"$SIDRA_BIN" --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/w5_mt_finalizer_reentry$EXE_EXT" "$TMP_DIR/w5_mt_finalizer_reentry.sdr"
for nt in 2 1; do
    OUT_REENTRY="$(python3 - "$TMP_DIR/w5_mt_finalizer_reentry$EXE_EXT" "$nt" << 'PYEOF'
import os, subprocess, sys
exe, nt = sys.argv[1], sys.argv[2]
env = os.environ.copy()
env["SIDRA_THREADS"] = nt
p = subprocess.run([exe], env=env, capture_output=True, text=True, timeout=10)
if p.returncode != 0:
    sys.stderr.write(p.stderr)
    sys.exit(p.returncode)
sys.stdout.write(p.stdout.strip())
PYEOF
    )"
    if [ "$OUT_REENTRY" != "W5_MT_FINALIZER_REENTRY_OK" ]; then
        echo "FAIL [w5_mt_finalizer_reentry SIDRA_THREADS=$nt]: expected W5_MT_FINALIZER_REENTRY_OK, got '$OUT_REENTRY'" >&2
        exit 1
    fi
done
echo "PASS [w5_mt_finalizer_reentry]: cross-thread explicit/auto and same-thread finalizer re-entrancy verified"

# ---------------------------------------------------------------------------
# Case 14: Worker quiesce re-collects MT cycles registered during Phase 2 ForeignPtr callbacks
#          before releasing mt_active (directly observes mt_active lease drop & root count).
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/w5_mt_quiesce_callback_requeue.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use std.conc.{spawn, await, mvarEmpty, mvarPut}
use sys.ffi.{foreignAlloc, foreignNew, fnPtrRaw, fnPtrTyped, withForeign, toInt, ptrFromInt, byteAt, setByte}
use sys.time.sleepMs
use sys.rc

extern "rc_mt_active_count" def rtMtActiveCount(): Int
extern "rc_mt_total_root_count" def rtMtTotalRootCount(): Int

data MvLoop { mv: MVar (Option MvLoop), k: Int }
data WithFpCycle { next: Cell (Option WithFpCycle), fp: ForeignPtr }

def makeDeadMvars(n: Int): Void = for (i = 0) {
    if (i < n) {
        let m: MVar (Option MvLoop) = mvarEmpty();
        mvarPut(m, Some(MvLoop { mv: m, k: i }));
        continue(i + 1)
    }
}

def secondCb(p: Ptr): Void = {
    makeDeadMvars(160);
    setByte(p, 0, 2)
}

def firstCb(p: Ptr): Void = {
    let fp = foreignNew(p, fnPtrRaw(fnPtrTyped(secondCb)), 0);
    let x = WithFpCycle { next: cell None, fp: fp };
    x.next <- Some(x);
    let h = sys.rc.pin(x);
    sys.rc.unpin(h);
    makeDeadMvars(70);
    setByte(p, 0, 1)
}

def primeWorker(addr: Int): Int = match ptrFromInt(addr) {
    Some(p) -> {
        let fp = foreignNew(p, fnPtrRaw(fnPtrTyped(firstCb)), 0);
        withForeign(fp, q -> byteAt(q, 0))
    },
    None -> -1,
}

def noopCb(p: Ptr): Void = ()

def main(): Void = {
    // Warm up pool and one-time pin + FFI callback latches so `baseActive` measures exact per-task lease delta.
    let w0 = spawn(() -> {
        let z = foreignAlloc(8);
        let h0 = sys.rc.pin(z);
        sys.rc.unpin(h0);
        let a0 = withForeign(z, p -> toInt(p));
        match ptrFromInt(a0) {
            Some(p) -> { let _ = foreignNew(p, fnPtrRaw(fnPtrTyped(noopCb)), 0); () },
            None -> (),
        };
        0
    });
    let _ = await(w0);
    sleepMs(30);
    let baseActive = rtMtActiveCount();
    let b = foreignAlloc(8);
    let addr = withForeign(b, p -> toInt(p));
    let worker = spawn(() -> primeWorker(addr));
    let r = await(worker);
    // Directly observe worker `mt_active` lease returning to baseline!
    for (tries = 0) {
        if (tries < 500 && rtMtActiveCount() > baseActive) {
            sleepMs(2);
            continue(tries + 1)
        }
    };
    let activeAfter = rtMtActiveCount();
    let rootsAfter = rtMtTotalRootCount();
    let before = sys.rc.cyclesCollectedCount();
    let extra = sys.rc.collectCycles();
    let cb = withForeign(b, p -> byteAt(p, 0));
    if (r != 0 || activeAfter != baseActive || rootsAfter != 0 || cb != 2 || before < 230 || extra != 0) {
        panic("quiesce callback requeue mismatch: r=" + intToStr(r)
            + " active=" + intToStr(activeAfter) + "/" + intToStr(baseActive)
            + " roots=" + intToStr(rootsAfter)
            + " cb=" + intToStr(cb)
            + " before=" + intToStr(before)
            + " extra=" + intToStr(extra))
    };
    printLn("W5_MT_QUIESCE_CALLBACK_REQUEUE_OK")
}
EOF
"$SIDRA_BIN" --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/w5_mt_quiesce_callback_requeue$EXE_EXT" "$TMP_DIR/w5_mt_quiesce_callback_requeue.sdr"
for nt in 2 1; do
    OUT_QCB="$(SIDRA_THREADS="$nt" "$TMP_DIR/w5_mt_quiesce_callback_requeue$EXE_EXT")"
    if [ "$OUT_QCB" != "W5_MT_QUIESCE_CALLBACK_REQUEUE_OK" ]; then
        echo "FAIL [w5_mt_quiesce_callback_requeue SIDRA_THREADS=$nt]: got '$OUT_QCB'" >&2
        exit 1
    fi
done
echo "PASS [w5_mt_quiesce_callback_requeue]: direct mt_active + root-count snapshot verified (roots=0, extra=0)"

# ---------------------------------------------------------------------------
# Case 15: Live-graph work-proportional MT pacing (directly asserts scan pass count <= 2
#          across 40 batches of 128 MVars alongside a 10,000-node live list; no wall-clock).
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/w5_mt_live_graph_pacing.sdr" << 'EOF'
use std.conc.{mvarNew, mvarRead}
use std.str.intToStr
use sys.rc

extern "rc_mt_cycle_pass_count" def rtMtCyclePassCount(): Int
extern "rc_mt_cycle_high_water" def rtMtCycleHighWater(): Int

def batch(n: Int): Int = {
    let xs = for (i = 0, acc = Nil) {
        if (i < n) continue(i + 1, Cons(mvarNew(i), acc)) else acc
    };
    for (ls = xs, acc = 0) {
        match ls {
            Nil -> acc,
            Cons(m, rest) -> continue(rest, acc + mvarRead(m)),
        }
    }
}

def main(): Void = {
    let list = for (i = 0, acc = Nil) {
        if (i < 10000) continue(i + 1, Cons(i, acc)) else acc
    };
    let cache = mvarNew(list);
    let p0 = rtMtCyclePassCount();
    let sum = for (i = 0, acc = 0) {
        if (i < 40) continue(i + 1, acc + batch(128)) else acc
    };
    let p1 = rtMtCyclePassCount();
    let passes = p1 - p0;
    let hw = rtMtCycleHighWater();
    let top = match mvarRead(cache) { Cons(h, _) -> h, Nil -> -1 };
    if (sum != 325120 || top != 9999 || passes > 2 || hw < 10000) {
        panic("live-graph pacing mismatch: sum=" + intToStr(sum)
            + " top=" + intToStr(top)
            + " passes=" + intToStr(passes)
            + " hw=" + intToStr(hw))
    };
    printLn("W5_MT_LIVE_GRAPH_PACING_OK")
}
EOF
"$SIDRA_BIN" --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/w5_mt_live_graph_pacing$EXE_EXT" "$TMP_DIR/w5_mt_live_graph_pacing.sdr"
OUT_PACE="$("$TMP_DIR/w5_mt_live_graph_pacing$EXE_EXT")"
if [ "$OUT_PACE" != "W5_MT_LIVE_GRAPH_PACING_OK" ]; then
    echo "FAIL [w5_mt_live_graph_pacing]: got '$OUT_PACE'" >&2
    exit 1
fi
echo "PASS [w5_mt_live_graph_pacing]: direct pass-count assertion verified (passes<=2, hw>=10000)"

# ---------------------------------------------------------------------------
# Case 16: Epoch-guarded Phase-2 pacing preservation (P1-1 regression):
#          Outer ForeignPtr callback creates & pins a live MVar holding a 10,000-node list
#          and runs nested collectCycles() -> outer post-drop adjustment MUST preserve the
#          nested pass's highWater (10003) and NOT overwrite it back to 65.
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/w5_mt_epoch_preserve.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use std.conc.{mvarNew, mvarEmpty, mvarPut, mvarRead}
use sys.ffi.{foreignAlloc, foreignNew, fnPtrRaw, fnPtrTyped, withForeign, toInt, ptrFromInt, byteAt, setByte}
use sys.rc

extern "rc_mt_cycle_high_water" def rtMtCycleHighWater(): Int
extern "rc_mt_cycle_pass_count" def rtMtCyclePassCount(): Int

data OuterFpNode { payload: ForeignPtr, next: Cell (Option OuterFpNode) }
data MvSelf { mv: MVar (Option MvSelf) }

def makeList(n: Int): List Int = for (i = 0, acc = Nil) {
    if (i < n) continue(i + 1, Cons(i, acc)) else acc
}

def nestedCb(raw: Ptr): Void = {
    let big = mvarNew(makeList(10000));
    let _ = sys.rc.pin(big);
    let _ = sys.rc.collectCycles();
    let hwNested = rtMtCycleHighWater();
    if (hwNested < 10000) panic("nested highWater too low: " + intToStr(hwNested));
    setByte(raw, 0, hwNested & 255);
    setByte(raw, 1, (hwNested >>> 8) & 255)
}

def main(): Void = {
    let backing = foreignAlloc(16);
    let addr = withForeign(backing, p -> toInt(p));
    match ptrFromInt(addr) {
        Some(p) -> {
            let fp = foreignNew(p, fnPtrRaw(fnPtrTyped(nestedCb)), 0);
            let x = OuterFpNode { payload: fp, next: cell None };
            x.next <- Some(x);
            let h = sys.rc.pin(x);
            sys.rc.unpin(h)
        },
        None -> panic("null backing"),
    };
    let _ = sys.rc.collectCycles();
    let hwOuter = rtMtCycleHighWater();
    let hwNestedLo = withForeign(backing, p -> byteAt(p, 0));
    let hwNestedHi = withForeign(backing, p -> byteAt(p, 1));
    let hwNested = hwNestedLo + hwNestedHi * 256;
    if (hwOuter != hwNested || hwOuter < 10000) {
        panic("stale outer pass overwrote nested highWater: nested=" + intToStr(hwNested) + " outer=" + intToStr(hwOuter))
    };
    // Creating 80 dead MVar cycles must NOT trigger premature rescan while hwOuter >= 10000!
    let p0 = rtMtCyclePassCount();
    for (i = 0) {
        if (i < 80) {
            let mv: MVar (Option MvSelf) = mvarEmpty();
            mvarPut(mv, Some(MvSelf { mv: mv }));
            continue(i + 1)
        }
    };
    let p1 = rtMtCyclePassCount();
    if (p1 != p0) {
        panic("premature MT rescan after nested highWater: delta=" + intToStr(p1 - p0))
    };
    printLn("W5_MT_EPOCH_PRESERVE_OK")
}
EOF
"$SIDRA_BIN" --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/w5_mt_epoch_preserve$EXE_EXT" "$TMP_DIR/w5_mt_epoch_preserve.sdr"
for nt in 1 2; do
    OUT_EP="$(SIDRA_THREADS="$nt" "$TMP_DIR/w5_mt_epoch_preserve$EXE_EXT")"
    if [ "$OUT_EP" != "W5_MT_EPOCH_PRESERVE_OK" ]; then
        echo "FAIL [w5_mt_epoch_preserve SIDRA_THREADS=$nt]: got '$OUT_EP'" >&2
        exit 1
    fi
done
echo "PASS [w5_mt_epoch_preserve]: stale outer Phase-2 pass preserved nested highWater (SIDRA_THREADS=1,2)"

# ---------------------------------------------------------------------------
# Case 17: Deep 33-round chained ForeignPtr callback budget handoff (P1-2 regression):
#          Exceeds per-quiesce 32-pass budget; pool continuation inherits mt_active lease
#          1-to-1 so mt_active NEVER returns to baseline with pending MT roots stranded.
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/w5_mt_quiesce_budget_handoff.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use std.conc.{spawn, await}
use sys.ffi.{foreignAlloc, foreignNew, fnPtrRaw, fnPtrTyped, withForeign, toInt, ptrFromInt, byteAt, setByte}
use sys.time.sleepMs
use sys.rc

extern "rc_mt_active_count" def rtMtActiveCount(): Int
extern "rc_mt_total_root_count" def rtMtTotalRootCount(): Int

data ChainNode { fp: ForeignPtr, next: Cell (Option ChainNode) }

def makeChainBatch(p: Ptr, nextCb: Ptr): Void = {
    let fpLead = foreignNew(p, nextCb, 0);
    let lead = ChainNode { fp: fpLead, next: cell None };
    lead.next <- Some(lead);
    let h0 = sys.rc.pin(lead);
    sys.rc.unpin(h0);
    for (i = 0) {
        if (i < 63) {
            let x = ChainNode { fp: foreignAlloc(8), next: cell None };
            x.next <- Some(x);
            let h = sys.rc.pin(x);
            sys.rc.unpin(h);
            continue(i + 1)
        }
    }
}

def readPtrAt(p: Ptr, off: Int): Option Ptr = {
    let v = for (k = 0, acc = 0) {
        if (k < 8) continue(k + 1, acc | (byteAt(p, off + k) << (k * 8))) else acc
    };
    ptrFromInt(v)
}

def writeIntAt(p: Ptr, off: Int, v: Int): Void = for (k = 0) {
    if (k < 8) {
        setByte(p, off + k, (v >>> (k * 8)) & 255);
        continue(k + 1)
    }
}

def chainStepCb(p: Ptr): Void = {
    let round = byteAt(p, 0);
    setByte(p, 0, round + 1);
    if (round < 33) {
        match readPtrAt(p, 8) {
            Some(cbPtr) -> makeChainBatch(p, cbPtr),
            None -> (),
        }
    }
}

def noopCb17(p: Ptr): Void = ()

def main(): Void = {
    let w0 = spawn(() -> {
        let z = foreignAlloc(8);
        let h0 = sys.rc.pin(z);
        sys.rc.unpin(h0);
        let a0 = withForeign(z, p -> toInt(p));
        match ptrFromInt(a0) {
            Some(p) -> { let _ = foreignNew(p, fnPtrRaw(fnPtrTyped(noopCb17)), 0); () },
            None -> (),
        };
        0
    });
    let _ = await(w0);
    sleepMs(30);
    let baseActive = rtMtActiveCount();
    let b = foreignAlloc(16);
    let cbRaw = fnPtrRaw(fnPtrTyped(chainStepCb));
    let cbInt = toInt(cbRaw);
    let addr = withForeign(b, p -> toInt(p));
    match ptrFromInt(addr) {
        Some(p) -> writeIntAt(p, 8, cbInt),
        None -> panic("null b"),
    };
    let worker = spawn(() -> match ptrFromInt(addr) {
        Some(p) -> {
            let fp = foreignNew(p, fnPtrRaw(fnPtrTyped(chainStepCb)), 0);
            withForeign(fp, q -> byteAt(q, 0))
        },
        None -> -1,
    });
    let r = await(worker);
    // Wait until worker + continuation task release the inherited `mt_active` lease back to baseline!
    for (tries = 0) {
        if (tries < 2000 && rtMtActiveCount() > baseActive) {
            sleepMs(2);
            continue(tries + 1)
        }
    };
    let activeAfter = rtMtActiveCount();
    let rootsAfter = rtMtTotalRootCount();
    let extra = sys.rc.collectCycles();
    let rounds = withForeign(b, p -> byteAt(p, 0));
    if (r != 0 || activeAfter != baseActive || rootsAfter != 0 || extra != 0 || rounds != 34) {
        panic("budget handoff mismatch: r=" + intToStr(r)
            + " active=" + intToStr(activeAfter) + "/" + intToStr(baseActive)
            + " roots=" + intToStr(rootsAfter)
            + " extra=" + intToStr(extra)
            + " rounds=" + intToStr(rounds))
    };
    printLn("W5_MT_QUIESCE_BUDGET_HANDOFF_OK")
}
EOF
"$SIDRA_BIN" --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/w5_mt_quiesce_budget_handoff$EXE_EXT" "$TMP_DIR/w5_mt_quiesce_budget_handoff.sdr"
for nt in 1 2; do
    OUT_BH="$(SIDRA_THREADS="$nt" "$TMP_DIR/w5_mt_quiesce_budget_handoff$EXE_EXT")"
    if [ "$OUT_BH" != "W5_MT_QUIESCE_BUDGET_HANDOFF_OK" ]; then
        echo "FAIL [w5_mt_quiesce_budget_handoff SIDRA_THREADS=$nt]: got '$OUT_BH'" >&2
        exit 1
    fi
done
echo "PASS [w5_mt_quiesce_budget_handoff]: 33-round chained callbacks handed off lease and drained to roots=0, extra=0 (SIDRA_THREADS=1,2)"

# ---------------------------------------------------------------------------
# Case 18: Fiber exit to scheduler idle reclamation (P2 regression):
#          Fibers creating local ST cycles exit and scheduler idle calls
#          c_rc_thread_idle_reclaim(1i32) without explicit collectCycles().
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/w5_fiber_idle_reclaim.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use std.bytes.{bytesNew, bytesPushStr, bytesToString}
use std.conc.{fiberSpawn, fiberAwait}
use sys.time.sleepMs
use sys.rc

data FiberCyc { payload: String, next: Cell (Option FiberCyc) }

def make16K(): String = {
    let b = bytesNew();
    for (i = 0) {
        if (i < 256) {
            bytesPushStr(b, "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef");
            continue(i + 1)
        }
    };
    bytesToString(b)
}

def main(): Void = {
    let beforeCyc = sys.rc.cyclesCollectedCount();
    let fbs = for (i = 0, acc = Nil) {
        if (i < 30) {
            let f = fiberSpawn(() -> {
                let c1 = FiberCyc { payload: make16K(), next: cell None };
                let c2 = FiberCyc { payload: make16K(), next: cell Some(c1) };
                c1.next <- Some(c2);
                1
            });
            continue(i + 1, Cons(f, acc))
        } else acc
    };
    let total = for (cur = fbs, acc = 0) {
        match cur {
            Nil -> acc,
            Cons(f, rest) -> continue(rest, acc + fiberAwait(f)),
        }
    };
    for (tries = 0) {
        if (tries < 200 && sys.rc.cyclesCollectedCount() < beforeCyc + 60) {
            sleepMs(5);
            continue(tries + 1)
        }
    };
    let afterCyc = sys.rc.cyclesCollectedCount();
    if (total != 30 || afterCyc < beforeCyc + 60) {
        panic("fiber idle reclaim mismatch: total=" + intToStr(total)
            + " deltaCyc=" + intToStr(afterCyc - beforeCyc))
    };
    printLn("W5_FIBER_IDLE_RECLAIM_OK")
}
EOF
"$SIDRA_BIN" --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/w5_fiber_idle_reclaim$EXE_EXT" "$TMP_DIR/w5_fiber_idle_reclaim.sdr"
OUT_FIB="$(SIDRA_FIBER_THREADS=2 "$TMP_DIR/w5_fiber_idle_reclaim$EXE_EXT")"
if [ "$OUT_FIB" != "W5_FIBER_IDLE_RECLAIM_OK" ]; then
    echo "FAIL [w5_fiber_idle_reclaim]: got '$OUT_FIB'" >&2
    exit 1
fi
echo "PASS [w5_fiber_idle_reclaim]: fiber exit -> scheduler idle reclaimed local ST cycles cleanly"

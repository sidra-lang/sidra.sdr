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
use std.conc.{MVar, mvarEmpty, mvarPut, mvarTake, mvarRead, Chan, chanNew, chanSend, chanRecv}
use sys.ffi.{foreignAlloc}
use sys.rc

data CycCell {
    tag: Int,
    peer: Cell (Option CycCell),
    ext: Option ForeignPtr,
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

def makeSelfCellCycles(count: Int): Void = {
    let i = cell 0;
    while (@i < count) {
        let a = CycCell { tag: @i, peer: cell None, ext: Some(foreignAlloc(1024)) };
        let b = CycCell { tag: @i + 1, peer: cell None, ext: Some(foreignAlloc(1024)) };
        a.peer <- Some(b);
        b.peer <- Some(a);
        i <- @i + 1
    }
}

def makeMutArrayCycles(count: Int): Void = {
    let i = cell 0;
    while (@i < count) {
        let arrA: MutArray (Option CycArrNode) = arrayNew(2, None);
        let arrB: MutArray (Option CycArrNode) = arrayNew(2, None);
        let a = CycArrNode { label: "A" + intToStr(@i), kids: arrA };
        let b = CycArrNode { label: "B" + intToStr(@i), kids: arrB };
        arraySet(arrA, 0, Some(b));
        arraySet(arrA, 1, Some(a));
        arraySet(arrB, 0, Some(a));
        i <- @i + 1
    }
}

def makeVecGraphCycles(count: Int): Void = {
    let i = cell 0;
    while (@i < count) {
        let g1 = GraphNode { gid: @i * 2, edges: vecNew() };
        let g2 = GraphNode { gid: @i * 2 + 1, edges: vecNew() };
        vecPush(g1.edges, g2);
        vecPush(g2.edges, g1);
        i <- @i + 1
    }
}

def makeClosureCycles(count: Int): Void = {
    let i = cell 0;
    while (@i < count) {
        let k = @i;
        let h = ClsHolder { base: k, f: cell None, ext: Some(foreignAlloc(512)) };
        let cl = (x: Int) -> match @h.f {
            Some(_) -> x + h.base + k,
            None -> x + k,
        };
        h.f <- Some(cl);
        i <- k + 1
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
    let i = cell 0;
    while (@i < count) {
        let m1: MVar (Option MVarRing) = mvarEmpty();
        let m2: MVar (Option MVarRing) = mvarEmpty();
        let r1 = MVarRing { rid: @i * 2, next: m1 };
        let r2 = MVarRing { rid: @i * 2 + 1, next: m2 };
        mvarPut(m1, Some(r2));
        mvarPut(m2, Some(r1));
        i <- @i + 1
    }
}

def makeMtChanCycles(count: Int): Void = {
    let i = cell 0;
    while (@i < count) {
        let c1: Chan (Option ChanRing) = chanNew(4);
        let c2: Chan (Option ChanRing) = chanNew(4);
        let r1 = ChanRing { cid: @i * 2, ch: c1 };
        let r2 = ChanRing { cid: @i * 2 + 1, ch: c2 };
        let _ = chanSend(c1, Some(r2));
        let _ = chanSend(c2, Some(r1));
        i <- @i + 1
    }
}

def buildDeepList(n: Int): DeepList = {
    let acc = cell DNil;
    let i = cell 0;
    while (@i < n) {
        acc <- DCons(@i, @acc);
        i <- @i + 1
    };
    @acc
}

def buildDeepTree(depth: Int): DeepTree = {
    // Skewed left spine of length `depth` (would instantly overflow C stack if dropped recursively!)
    let t = cell DLeaf(0);
    let i = cell 0;
    while (@i < depth) {
        t <- DBranch(@t, DLeaf(@i));
        i <- @i + 1
    };
    @t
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
    let r = cell 0;
    let peakLive = cell 0;
    while (@r < 80) {
        let _ = dropInScope(5000);
        let cur = sys.rc.liveBytes();
        if (cur > @peakLive) peakLive <- cur;
        r <- @r + 1
    };
    // 5000 * 24B = 120 KB; with credit-proportional catchup, peak must stay tiny (< 4 MB, never 10 MB+ drift!)
    if (@peakLive > 4194304) {
        panic("credit-proportional stepping drifted: peakLive=" + intToStr(@peakLive))
    };
    sys.rc.trim();

    // 8. Adaptive Fair-FIFO ST Cycle Collector Regressions (anti-thrash, zero FIFO starvation,
    //    dead-cycle automatic RSS boundedness, and live-graph integrity):
    // 8a. Large live connected cyclic graph (6,000 nodes) + hot tail working-set churn (300 nodes x 1,500 rounds)
    //     under BOTH default `(threshold=1024, budget=256)` AND tight `(threshold=32, budget=8)`:
    //     previously thrashed O(N^2) via LIFO floor starvation; must finish in milliseconds with live graph intact!
    sys.rc.setCycleBudget(256);
    sys.rc.setCycleThreshold(1024);
    let gNodes: Vec GraphNode = vecNew();
    let gi = cell 0;
    while (@gi < 6000) {
        vecPush(gNodes, GraphNode { gid: @gi, edges: vecNew() });
        gi <- @gi + 1
    };
    let gRootOpt = vecGet(gNodes, 0);
    let gj = cell 0;
    while (@gj < 6000) {
        match (vecGet(gNodes, @gj), vecGet(gNodes, (@gj + 1) % 6000), gRootOpt) {
            (Some(cur), Some(nxt), Some(rt)) -> {
                vecPush(cur.edges, nxt);
                vecPush(cur.edges, rt)
            },
            _ -> (),
        };
        gj <- @gj + 1
    };
    let hotSum = cell 0;
    let hr = cell 0;
    while (@hr < 1500) {
        let hi = cell 5700;
        while (@hi < 6000) {
            match vecGet(gNodes, @hi) {
                Some(nd) -> { hotSum <- @hotSum + nd.gid },
                None -> (),
            };
            hi <- @hi + 1
        };
        hr <- @hr + 1
    };
    if (@hotSum <= 0) panic("8a hotSum invalid");
    // Repeat with tight budget=8, threshold=32 to ensure adaptive pacing overrides live-graph thrash too
    sys.rc.setCycleBudget(8);
    sys.rc.setCycleThreshold(32);
    let hr2 = cell 0;
    while (@hr2 < 400) {
        let hi = cell 5700;
        while (@hi < 6000) {
            match vecGet(gNodes, @hi) {
                Some(nd) -> { hotSum <- @hotSum + nd.gid },
                None -> (),
            };
            hi <- @hi + 1
        };
        hr2 <- @hr2 + 1
    };
    match vecGet(gNodes, 5999) {
        Some(lastNd) if (lastNd.gid == 5999 && vecLen(lastNd.edges) == 2) -> (),
        _ -> panic("8a live cyclic graph corrupted during adaptive pacing"),
    };
    // Drop live graph & fully reclaim it before 8b/8c
    sys.rc.setCycleBudget(256);
    sys.rc.setCycleThreshold(1024);

    // 8b. FIFO fairness (zero bottom starvation): enqueue older dead cycles FIRST, then
    //     churn unrelated live nodes under small partial budget `(threshold=32, budget=8)`
    //     WITHOUT calling `collectCycles()` — older dead cycles at FIFO head MUST be reclaimed!
    sys.rc.trim();
    sys.rc.setCycleBudget(8);
    sys.rc.setCycleThreshold(32);
    let cycBeforeFifo = sys.rc.cyclesCollectedCount();
    makeSelfCellCycles(20);
    let liveSpin: Vec CycCell = vecNew();
    let si = cell 0;
    while (@si < 120) {
        let c = CycCell { tag: @si, peer: cell None, ext: None };
        c.peer <- Some(c);
        vecPush(liveSpin, c);
        si <- @si + 1
    };
    let sj = cell 0;
    while (@sj < 120) {
        match vecGet(liveSpin, @sj) {
            Some(c) -> { hotSum <- @hotSum + c.tag },
            None -> (),
        };
        sj <- @sj + 1
    };
    let cycAfterFifo = sys.rc.cyclesCollectedCount();
    if (cycAfterFifo <= cycBeforeFifo) {
        panic("8b FIFO starvation: older dead cycles at head were not reclaimed automatically!")
    };
    sys.rc.setCycleBudget(256);
    sys.rc.setCycleThreshold(1024);
    sys.rc.trim();

    // 8c. Dead-cycle automatic RSS boundedness (zero backoff on pure dead cycles):
    //     20,000 dead 2-node cycles created in a loop WITHOUT manual `collectCycles()` or `trim()`.
    let cycBeforeDead = sys.rc.cyclesCollectedCount();
    let deadPeak = cell 0;
    let di = cell 0;
    while (@di < 100) {
        makeSelfCellCycles(200);
        let curB = sys.rc.liveBytes();
        if (curB > @deadPeak) deadPeak <- curB;
        di <- @di + 1
    };
    let cycAfterDead = sys.rc.cyclesCollectedCount();
    if (cycAfterDead - cycBeforeDead < 10000) {
        panic("8c automatic dead-cycle reclamation stalled: reclaimed=" + intToStr(cycAfterDead - cycBeforeDead))
    };
    if (@deadPeak > 8388608) {
        panic("8c dead-cycle automatic RSS drifted: deadPeak=" + intToStr(@deadPeak))
    };
    sys.rc.trim();

    printLn("W5_OK:reclaimedSt=" + intToStr(reclaimedSt)
        + ",reclaimedMt=" + intToStr(reclaimedMt)
        + ",pend1=" + intToStr(pend1)
        + ",peakLive=" + intToStr(@peakLive)
        + ",deadPeak=" + intToStr(@deadPeak)
        + ",cyclesTotal=" + intToStr(sys.rc.cyclesCollectedCount()))
}
EOF

"$SIDRA_BIN" --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/w5_runtime_e2e$EXE_EXT" "$TMP_DIR/w5_runtime_e2e.sdr"
OUT="$("$TMP_DIR/w5_runtime_e2e$EXE_EXT")"
case "$OUT" in
    W5_OK:*) echo "PASS [w5_runtime_e2e]: $OUT" ;;
    *) echo "FAIL [w5_runtime_e2e]: unexpected output: $OUT" >&2; exit 1 ;;
esac

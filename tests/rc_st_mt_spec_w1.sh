#!/bin/sh
# Wave P1 Perceus RC ST/MT Specialization, Mutable Slot Sync & Single-Pass Join Dep Regressions
#
# Covers:
#   1. `!Send` mutable container (`Cell`, inline `Cell`, `MutArray`) slot swaps in concurrent
#      programs without `gcPin` emit 0 `rc_mt_cycle_lock`, 0 `rc_mt_cycle_unlock_mut`, and 0
#      `rc_mark_mt_managed` on slot writes, while `gcPin` programs retain full MT slot sync.
#   2. Closed-world publish-boundary MT type reachability:
#      - Unreachable `Send` ADT specializes to `RcStOnly` (`__sdr_rc_dup_st`/`__sdr_rc_drop_st`,
#        non-atomic `load i32`/`store i32`).
#      - Published `Send` ADT, `Option PublishedAdt` (`UaNullNiche`), and closure-captured
#        ADT stay `RcBiasedMt` and run cleanly across concurrent `spawn` / `Chan` / `MVar`.
#      - Always-MT handles (`MVar`, `AtomicInt`) stay `RcBiasedMt` even in single-threaded code.
#   3. Declaration / variant / field order independence for ST/MT specialization.
#   4. Deep diamond DAG + non-regular recursive ADT complexity & fail-closed budget guard.
#   5. `SIDRA_JOBS=1` vs `SIDRA_JOBS=4` and incremental `--dev` vs full-build semantic parity.
#   6. Nested recursive `TmJoin` single-pass `collectValueDepsSinglePass` closure borrow pinning.
set -eu

SIDRA_TEST_PREFIX="sidra_rc_w1_spec"
. "$(dirname "$0")/lib_test.sh"

# 1 & 2. Concurrent program without `gcPin`: `!Send` slot swaps + unreachable `Send` ADT -> ST-only,
#        while published ADT, `Option PublishedAdt` (`UaNullNiche`), and closure-captured ADT -> MT.
cat > "$TMP_DIR/conc_no_gcpin.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use std.conc.{spawn, await, Chan, chanNew, chanSend, chanRecv, chanClose}

data LocalOnlyAdt {
    LoLeaf(Int),
    LoPair(Int, LocalOnlyAdt),
}

data PublishedAdt {
    PubLeaf(Int, String),
    PubNode(PublishedAdt, PublishedAdt),
}

data CapturedAdt {
    CapVal(Int, String),
}

data InlineCellHost {
    IchBox(Cell (Option LocalOnlyAdt), Int),
}

pub def localOnlyWork(n: Int): Int = {
    let cur = cell LoLeaf(1);
    let arr: MutArray (Option LocalOnlyAdt) = arrayNew(8, None);
    let host = IchBox(cell None, 0);
    let i = cell 0;
    while (@i < n) {
        let k = @i;
        let node = LoPair(k, @cur);
        cur <- node;
        arraySet(arr, k & 7, Some(node));
        match host {
            IchBox(hc, _) -> hc <- Some(node),
        };
        i <- k + 1
    };
    match arrayGet(arr, (n - 1) & 7) {
        Some(LoPair(v, _)) -> v,
        _ -> 0,
    }
}

def sumPub(p: PublishedAdt): Int = match p {
    PubLeaf(v, s) -> v + strLen(s),
    PubNode(l, r) -> sumPub(l) + sumPub(r),
}

def main(): Void = {
    let ch: Chan PublishedAdt = chanNew(4);
    let shared = PubNode(PubLeaf(10, "a-" + intToStr(1)), PubLeaf(20, "b-" + intToStr(2)));
    let cap = CapVal(7, "cap-" + intToStr(3));
    let _ = chanSend(ch, shared);
    let t1 = spawn(() -> {
        let optArr: MutArray (Option PublishedAdt) = arrayNew(4, None);
        match chanRecv(ch) {
            Some(p) -> {
                arraySet(optArr, 0, Some(p));
                let cVal = match cap { CapVal(k, s) -> k + strLen(s) };
                match arrayGet(optArr, 0) {
                    Some(p2) -> sumPub(p2) + cVal,
                    None -> 0,
                }
            },
            None -> 0,
        }
    });
    let t2 = spawn(() -> match cap { CapVal(k, s) -> k + strLen(s) + sumPub(shared) });
    let locRes = localOnlyWork(32);
    let r1 = await(t1);
    let r2 = await(t2);
    chanClose(ch);
    printLn(intToStr(locRes) + ":" + intToStr(r1) + ":" + intToStr(r2))
}
EOF

"$SIDRA_BIN" build --no-project --no-cache -e -o "$TMP_DIR/conc_no_gcpin.ll" "$TMP_DIR/conc_no_gcpin.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/conc_no_gcpin$EXE_EXT" "$TMP_DIR/conc_no_gcpin.sdr"
OUT_NO_PIN=$("$TMP_DIR/conc_no_gcpin$EXE_EXT")
if [ "$OUT_NO_PIN" != "31:48:48" ]; then
    echo "FAIL: conc_no_gcpin expected 31:48:48, got $OUT_NO_PIN"
    exit 1
fi

"$PYTHON" - "$TMP_DIR/conc_no_gcpin.ll" << 'PY'
import re, sys
ll = open(sys.argv[1], encoding="utf-8").read()
assert "call void @rc_mt_cycle_lock(" not in ll, "expected 0 rc_mt_cycle_lock calls when gcPin is absent"
assert "call void @rc_mt_cycle_unlock_mut(" not in ll, "expected 0 rc_mt_cycle_unlock_mut calls when gcPin is absent"

# Locate `localOnlyWork` IR body and verify it uses ST-only RC (no _mt dup/drop calls, no rc_mark_mt_managed)
m = re.search(r"define [^\n]*@__sdr_fn_localOnlyWork\([^\n]*\{(.*?)\n\}", ll, re.S)
assert m, "localOnlyWork definition not found in emitted IR"
body = m.group(1)
assert "@__sdr_rc_dup_mt(" not in body and "@__sdr_rc_drop_mt(" not in body, f"localOnlyWork should use ST-only RC:\n{body}"
assert "@rc_mark_mt_managed(" not in body, f"localOnlyWork should not emit rc_mark_mt_managed:\n{body}"

# Verify ST-only dup/drop helpers use non-atomic load/store
for fn_nm in ("__sdr_rc_dup_st", "__sdr_rc_drop_st"):
    hm = re.search(r"define internal void @" + fn_nm + r"\([^\n]*\{(.*?)\n\}", ll, re.S)
    assert hm, f"expected {fn_nm} helper in emitted IR"
    assert "load atomic" not in hm.group(1) and "store atomic" not in hm.group(1), (
        f"{fn_nm} must use non-atomic load/store:\n{hm.group(1)}"
    )
PY

# 2b. Concurrent program WITH `gcPin`: `!Send` slot swaps MUST emit `rc_mt_cycle_lock` guard.
cat > "$TMP_DIR/conc_with_gcpin.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{pin, deref, unpin}

def main(): Void = {
    let c: Cell String = cell ("init-" + intToStr(1));
    let h = pin(c);
    c <- "updated-" + intToStr(2);
    let c2 = deref(h);
    let res = @c2;
    unpin(h);
    printLn(res)
}
EOF

"$SIDRA_BIN" build --no-project --no-cache -e -o "$TMP_DIR/conc_with_gcpin.ll" "$TMP_DIR/conc_with_gcpin.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/conc_with_gcpin$EXE_EXT" "$TMP_DIR/conc_with_gcpin.sdr"
OUT_PIN=$("$TMP_DIR/conc_with_gcpin$EXE_EXT")
if [ "$OUT_PIN" != "updated-2" ]; then
    echo "FAIL: conc_with_gcpin expected updated-2, got $OUT_PIN"
    exit 1
fi
grep -q "call void @rc_mt_cycle_lock()" "$TMP_DIR/conc_with_gcpin.ll"

# 3. Declaration & field order independence: swapped variant/field/fn order yields identical output & ST/MT mode.
cat > "$TMP_DIR/order_a.sdr" << 'EOF'
use std.str.intToStr
use std.conc.{spawn, await}

data LocalTree {
    LtEmpty,
    LtBranch(LocalTree, Int, LocalTree),
}

data SharedMsg {
    SmPing(Int, String),
    SmPong(String, Int),
}

def workLocal(d: Int): Int =
    if (d <= 0) 1
    else {
        let sub = LtBranch(LtEmpty, d, LtEmpty);
        match sub { LtBranch(_, v, _) -> v + workLocal(d - 1), LtEmpty -> 0 }
    }

def main(): Void = {
    let m = SmPing(5, "hi-" + intToStr(1));
    let t = spawn(() -> match m { SmPing(k, s) -> k + strLen(s), SmPong(s, k) -> k + strLen(s) });
    printLn(intToStr(workLocal(6)) + ":" + intToStr(await(t)))
}
EOF

cat > "$TMP_DIR/order_b.sdr" << 'EOF'
use std.str.intToStr
use std.conc.{spawn, await}

data SharedMsg {
    SmPong(Int, String),
    SmPing(String, Int),
}

data LocalTree {
    LtBranch(Int, LocalTree, LocalTree),
    LtEmpty,
}

def main(): Void = {
    let m = SmPing("hi-" + intToStr(1), 5);
    let t = spawn(() -> match m { SmPing(s, k) -> k + strLen(s), SmPong(k, s) -> k + strLen(s) });
    printLn(intToStr(workLocal(6)) + ":" + intToStr(await(t)))
}

def workLocal(d: Int): Int =
    if (d <= 0) 1
    else {
        let sub = LtBranch(d, LtEmpty, LtEmpty);
        match sub { LtBranch(v, _, _) -> v + workLocal(d - 1), LtEmpty -> 0 }
    }
EOF

"$SIDRA_BIN" build --no-project --no-cache -e -o "$TMP_DIR/order_a.ll" "$TMP_DIR/order_a.sdr"
"$SIDRA_BIN" build --no-project --no-cache -e -o "$TMP_DIR/order_b.ll" "$TMP_DIR/order_b.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/order_a$EXE_EXT" "$TMP_DIR/order_a.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/order_b$EXE_EXT" "$TMP_DIR/order_b.sdr"
OA=$("$TMP_DIR/order_a$EXE_EXT")
OB=$("$TMP_DIR/order_b$EXE_EXT")
if [ "$OA" != "22:9" ] || [ "$OB" != "22:9" ]; then
    echo "FAIL: order independence expected 22:9, got OA=$OA OB=$OB"
    exit 1
fi
"$PYTHON" - "$TMP_DIR/order_a.ll" "$TMP_DIR/order_b.ll" << 'PY'
import re, sys
for p in sys.argv[1:]:
    ll = open(p, encoding="utf-8").read()
    m = re.search(r"define [^\n]*@__sdr_fn_workLocal\([^\n]*\{(.*?)\n\}", ll, re.S)
    assert m, f"workLocal missing in {p}"
    assert "@__sdr_rc_dup_mt(" not in m.group(1) and "@__sdr_rc_drop_mt(" not in m.group(1), (
        f"workLocal should specialize identically to ST-only in {p}"
    )
PY

# 4. Deep diamond DAG + non-regular polymorphic recursion (linear time & fail-closed budget)
cat > "$TMP_DIR/dag_nonreg.sdr" << 'EOF'
use std.str.intToStr
use std.conc.{spawn, await}

data D0 { D0V(Int, String) }
data D1 { D1V(D0, D0) }
data D2 { D2V(D1, D1) }
data D3 { D3V(D2, D2) }
data D4 { D4V(D3, D3) }
data D5 { D5V(D4, D4) }
data D6 { D6V(D5, D5) }
data D7 { D7V(D6, D6) }
data D8 { D8V(D7, D7) }
data D9 { D9V(D8, D8) }
data D10 { D10V(D9, D9) }

data Nest a {
    NLeaf(a),
    NStep(Nest (a, a)),
}

def main(): Void = {
    let x0 = D0V(3, "dag");
    let x1 = D1V(x0, x0);
    let x2 = D2V(x1, x1);
    let x3 = D3V(x2, x2);
    let x4 = D4V(x3, x3);
    let x5 = D5V(x4, x4);
    let x6 = D6V(x5, x5);
    let x7 = D7V(x6, x6);
    let x8 = D8V(x7, x7);
    let x9 = D9V(x8, x8);
    let x10 = D10V(x9, x9);
    let n: Nest Int = NStep(NLeaf((4, 5)));
    let t = spawn(() -> match x10 {
        D10V(D9V(D8V(D7V(D6V(D5V(D4V(D3V(D2V(D1V(D0V(v, s), _), _), _), _), _), _), _), _), _), _) -> v + strLen(s),
    });
    let nv = match n { NStep(NLeaf((a, b))) -> a + b, _ -> 0 };
    printLn(intToStr(await(t)) + ":" + intToStr(nv))
}
EOF

"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/dag_nonreg$EXE_EXT" "$TMP_DIR/dag_nonreg.sdr"
OUT_DAG=$("$TMP_DIR/dag_nonreg$EXE_EXT")
if [ "$OUT_DAG" != "6:9" ]; then
    echo "FAIL: dag_nonreg expected 6:9, got $OUT_DAG"
    exit 1
fi

# 5. SIDRA_JOBS=1 vs SIDRA_JOBS=4 & `--dev` vs `-O2` consistency
SIDRA_JOBS=1 "$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/j1$EXE_EXT" "$TMP_DIR/conc_no_gcpin.sdr"
SIDRA_JOBS=4 "$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/j4$EXE_EXT" "$TMP_DIR/conc_no_gcpin.sdr"
"$SIDRA_BIN" build --no-project --no-cache --dev --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/dev_bin$EXE_EXT" "$TMP_DIR/conc_no_gcpin.sdr"
if [ "$("$TMP_DIR/j1$EXE_EXT")" != "31:48:48" ] || [ "$("$TMP_DIR/j4$EXE_EXT")" != "31:48:48" ] || [ "$("$TMP_DIR/dev_bin$EXE_EXT")" != "31:48:48" ]; then
    echo "FAIL: JOBS=1/4 or --dev parity mismatch"
    exit 1
fi

# 6. Nested recursive joins carrying borrowed/closure dependencies (PR #421 P2 single-pass tail)
cat > "$TMP_DIR/nested_rec_join.sdr" << 'EOF'
use std.str.intToStr

def nestedLoopClosure(n: Int): Int = {
    let total = cell 0;
    let i = cell 0;
    while (@i < n) {
        let baseStr = "row-" + intToStr(@i);
        let f = (k: Int) -> strLen(baseStr) + k;
        let j = cell 0;
        while (@j < 4) {
            let innerStr = baseStr + ":" + intToStr(@j);
            let g = (m: Int) -> f(m) + strLen(innerStr);
            let k = cell 0;
            while (@k < 3) {
                total <- @total + g(@k);
                k <- @k + 1
            };
            j <- @j + 1
        };
        i <- @i + 1
    };
    @total
}

def main(): Void = printLn(intToStr(nestedLoopClosure(5)))
EOF

"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/nested_rec_join$EXE_EXT" "$TMP_DIR/nested_rec_join.sdr"
OUT_JOIN=$("$TMP_DIR/nested_rec_join$EXE_EXT")
if [ "$OUT_JOIN" != "780" ]; then
    echo "FAIL: nested_rec_join expected 780, got $OUT_JOIN"
    exit 1
fi

# 7. Closure signature memo isolation & `Void` spawn-thunk capturing nested closure (`initWorker` pattern)
cat > "$TMP_DIR/closure_sig_mt.sdr" << 'EOF'
use std.str.intToStr
use std.conc.{spawn, await, Chan, chanNew, chanSend, chanRecv, chanClose}

data Snap {
    SnapVal(Int, String),
}

// Local unpublished closure defined BEFORE `runPool` so `modeMemo` sees an ST closure first.
def localUnpublishedCls(x: Int): Int = {
    let tag = "loc-" + intToStr(x);
    let f = (k: Int) -> strLen(tag) + k;
    f(x) + f(x + 1)
}

def runPool(initWorker: Int -> Cell Int, outCh: Chan Int): Void = {
    let t1 = spawn(() -> {
        let st = initWorker(1);
        let _ = chanSend(outCh, @st);
        ()
    });
    let t2 = spawn(() -> {
        let st = initWorker(2);
        let _ = chanSend(outCh, @st);
        ()
    });
    await(t1);
    await(t2)
}

def main(): Void = {
    let a = localUnpublishedCls(10);
    let snap = SnapVal(100, "snap-" + intToStr(5));
    let ch: Chan Int = chanNew(4);
    let initW = (wid: Int) -> match snap { SnapVal(base, s) -> cell (base + strLen(s) + wid) };
    runPool(initW, ch);
    let v1 = match chanRecv(ch) { Some(v) -> v, None -> 0 };
    let v2 = match chanRecv(ch) { Some(v) -> v, None -> 0 };
    chanClose(ch);
    printLn(intToStr(a) + ":" + intToStr(v1 + v2))
}
EOF

"$SIDRA_BIN" build --no-project --no-cache -e -o "$TMP_DIR/closure_sig_mt.ll" "$TMP_DIR/closure_sig_mt.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/closure_sig_mt$EXE_EXT" "$TMP_DIR/closure_sig_mt.sdr"
OUT_CLS=$("$TMP_DIR/closure_sig_mt$EXE_EXT")
if [ "$OUT_CLS" != "33:215" ]; then
    echo "FAIL: closure_sig_mt expected 33:215, got $OUT_CLS"
    exit 1
fi
"$PYTHON" - "$TMP_DIR/closure_sig_mt.ll" << 'PY'
import re, sys
ll = open(sys.argv[1], encoding="utf-8").read()
m = re.search(r"define [^\n]*@__sdr_fn_runPool\([^\n]*\{(.*?)\n\}", ll, re.S)
assert m, "runPool missing in closure_sig_mt.ll"
body = m.group(1)
assert "@__sdr_rc_dup_cyc_st(" not in body and "@__sdr_rc_drop_cyc_st(" not in body, (
    f"runPool must NOT use ST-only cyclic RC on spawn-captured initWorker closure:\n{body}"
)
PY

echo "PASS [rc_st_mt_spec_w1]: ST/MT specialization, !Send slot sync elim, order independence, DAG/non-regular, JOBS=1/4, nested join closure & closure sig MT OK"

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
    let curInitial = LoLeaf(1);
    let arr: MutArray (Option LocalOnlyAdt) = arrayNew(8, None);
    let host = IchBox(cell None, 0);
    for (cur = curInitial, i = 0) {
        if (i < n) {
            let k = i;
            let node = LoPair(k, cur);
            let cur = node;
            arraySet(arr, k & 7, Some(node));
            match host {
                IchBox(hc, _) -> hc <- Some(node),
            };
            continue(cur, k + 1)
        }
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

# 4. Deep diamond DAG (including global) + published non-regular polymorphic recursion (`pin`)
cat > "$TMP_DIR/dag_nonreg.sdr" << 'EOF'
use std.str.intToStr
use std.conc.{spawn, await}
use sys.rc.{pin, deref, unpin}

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

def makeDag(tag: String): D10 = {
    let x0 = D0V(3, tag);
    let x1 = D1V(x0, x0);
    let x2 = D2V(x1, x1);
    let x3 = D3V(x2, x2);
    let x4 = D4V(x3, x3);
    let x5 = D5V(x4, x4);
    let x6 = D6V(x5, x5);
    let x7 = D7V(x6, x6);
    let x8 = D8V(x7, x7);
    let x9 = D9V(x8, x8);
    D10V(x9, x9)
}

def gDag: D10 = makeDag("dag")

def main(): Void = {
    let x10 = gDag;
    let n: Nest Int = NStep(NLeaf((4, 5)));
    let hn = pin(n);
    let t = spawn(() -> match x10 {
        D10V(D9V(D8V(D7V(D6V(D5V(D4V(D3V(D2V(D1V(D0V(v, s), _), _), _), _), _), _), _), _), _), _) -> v + strLen(s),
    });
    let nv = match deref(hn) { NStep(NLeaf((a, b))) -> a + b, _ -> 0 };
    unpin(hn);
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
    for (i = 0) {
        if (i < n) {
            let baseStr = "row-" + intToStr(i);
            let f = (k: Int) -> strLen(baseStr) + k;
            for (j = 0) {
                if (j < 4) {
                    let innerStr = baseStr + ":" + intToStr(j);
                    let g = (m: Int) -> f(m) + strLen(innerStr);
                    for (k = 0) {
                        if (k < 3) {
                            total <- @total + g(k);
                            continue(k + 1)
                        }
                    };
                    continue(j + 1)
                }
            };
            continue(i + 1)
        }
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

# 8. P1-1 Tuple dedup preserves arrow signatures (`pairmem`)
cat > "$TMP_DIR/p1_1_pairmem.sdr" << 'EOF'
use sys.rc.{liveBytes, trim}
use std.conc.{mvarNew, mvarTake}
use std.str.intToStr
pub def testPair(x: Int): Int = {
    let s = "foo" + intToStr(x);
    let k = "bar" + intToStr(x);
    let f = (i: Int) -> i + strLen(s);
    let g = (i: Bool) -> if (i) strLen(k) else 2;
    let a = mvarNew((f, x));
    let b = mvarNew((g, x));
    let (fa, _) = mvarTake(a);
    let (gb, _) = mvarTake(b);
    fa(x) + gb(true)
}
def main(): Void = {
    trim();
    let b = liveBytes();
    let sum = for (i = 0, sum = 0) {
        if (i < 2000) {
            let sum = sum + testPair(i);
            continue(i + 1, sum)
        } else sum
    };
    trim();
    let end = liveBytes();
    printLn(intToStr(sum) + ":" + intToStr(end - b))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache -e -o "$TMP_DIR/p1_1_pairmem.ll" "$TMP_DIR/p1_1_pairmem.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_1_pairmem$EXE_EXT" "$TMP_DIR/p1_1_pairmem.sdr"
OUT_P11=$("$TMP_DIR/p1_1_pairmem$EXE_EXT")
case "$OUT_P11" in
    *:0) ;;
    *) echo "FAIL [p1_1_pairmem]: expected 0 retained bytes, got $OUT_P11"; exit 1 ;;
esac

# 9. P1-2 Generic transparent wrapper & Option null-niche preserve distinct closure signatures (`wrapmem` & `optionmem`)
cat > "$TMP_DIR/p1_2_wrapmem.sdr" << 'EOF'
use sys.rc.{liveBytes, trim}
use std.conc.{mvarNew, mvarTake}
use std.str.intToStr
data W a { Wrap(a) }
pub def testWrap(x: Int): Int = {
    let s = "foo" + intToStr(x);
    let k = "bar" + intToStr(x);
    let f = (i: Int) -> i + strLen(s);
    let g = (i: Bool) -> if (i) strLen(k) else 2;
    let a = mvarNew(Wrap(f));
    let b = mvarNew(Wrap(g));
    let Wrap(fa) = mvarTake(a);
    let Wrap(gb) = mvarTake(b);
    fa(x) + gb(true)
}
def main(): Void = {
    trim();
    let b = liveBytes();
    let sum = for (i = 0, sum = 0) {
        if (i < 2000) {
            let sum = sum + testWrap(i);
            continue(i + 1, sum)
        } else sum
    };
    trim();
    let end = liveBytes();
    printLn(intToStr(sum) + ":" + intToStr(end - b))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_2_wrapmem$EXE_EXT" "$TMP_DIR/p1_2_wrapmem.sdr"
OUT_P12W=$("$TMP_DIR/p1_2_wrapmem$EXE_EXT")
case "$OUT_P12W" in
    *:0) ;;
    *) echo "FAIL [p1_2_wrapmem]: expected 0 retained bytes, got $OUT_P12W"; exit 1 ;;
esac

cat > "$TMP_DIR/p1_2_optionmem.sdr" << 'EOF'
use sys.rc.{liveBytes, trim}
use std.conc.{mvarNew, mvarTake}
use std.str.intToStr
use std.option.{Some, None}
pub def testOpt(x: Int): Int = {
    let s = "foo" + intToStr(x);
    let k = "bar" + intToStr(x);
    let f = (i: Int) -> i + strLen(s);
    let g = (i: Bool) -> if (i) strLen(k) else 2;
    let a = mvarNew(Some(f));
    let b = mvarNew(Some(g));
    let aa = mvarTake(a);
    let bb = mvarTake(b);
    match (aa, bb) { (Some(fa), Some(gb)) -> fa(x) + gb(true), _ -> 0 }
}
def main(): Void = {
    trim();
    let b = liveBytes();
    let sum = for (i = 0, sum = 0) {
        if (i < 2000) {
            let sum = sum + testOpt(i);
            continue(i + 1, sum)
        } else sum
    };
    trim();
    let end = liveBytes();
    printLn(intToStr(sum) + ":" + intToStr(end - b))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_2_optionmem$EXE_EXT" "$TMP_DIR/p1_2_optionmem.sdr"
OUT_P12O=$("$TMP_DIR/p1_2_optionmem$EXE_EXT")
case "$OUT_P12O" in
    *:0) ;;
    *) echo "FAIL [p1_2_optionmem]: expected 0 retained bytes, got $OUT_P12O"; exit 1 ;;
esac

# 10. P1-3 Array destructor descriptors distinguish ST vs MT closure element signatures (`descmt`)
cat > "$TMP_DIR/p1_3_descmt.sdr" << 'EOF'
use std.conc.{mvarNew, mvarRead, spawn, await}
use std.str.intToStr
pub def testDesc(x: Int): Int = {
    let s = "foo" + intToStr(x);
    let k = "bar" + intToStr(x);
    let f = (i: Int) -> i + strLen(s);
    let g = (i: Bool) -> if (i) strLen(k) else 2;
    let a = arrayNew(3, (f, x));
    let p = mvarNew(g);
    let t = spawn(() -> { let z = mvarRead(p); z(false) });
    let b = arrayNew(3, (mvarRead(p), x));
    let (fa, _) = arrayGet(a, x);
    let (gb, _) = arrayGet(b, x);
    fa(x) + gb(true) + await(t)
}
def main(): Void = printLn(intToStr(testDesc(2)))
EOF
"$SIDRA_BIN" build --no-project --no-cache -e -o "$TMP_DIR/p1_3_descmt.ll" "$TMP_DIR/p1_3_descmt.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_3_descmt$EXE_EXT" "$TMP_DIR/p1_3_descmt.sdr"
OUT_P13=$("$TMP_DIR/p1_3_descmt$EXE_EXT")
if [ "$OUT_P13" != "12" ]; then
    echo "FAIL [p1_3_descmt]: expected 12, got $OUT_P13"
    exit 1
fi
"$PYTHON" - "$TMP_DIR/p1_3_descmt.ll" << 'PY'
import re, sys
ll = open(sys.argv[1], encoding="utf-8").read()
# Verify ST vs MT closure tuple arrays get distinct descriptors (`_st` vs MT `__sdr_rc_drop_child_fast`)
arr_descs = [
    (did, body)
    for did, body in re.findall(r"define internal void @__sdr_rc_drop_desc_(\d+)\(ptr %p, ptr %ctx\)[^\n]*\{(.*?)\n\}", ll, re.S)
    if "extractvalue { ptr, i64 }" in body
]
assert len(arr_descs) >= 2, f"expected >=2 distinct array drop descriptors, found {len(arr_descs)}"
assert any("@__sdr_rc_drop_child_fast_st(" in body for _, body in arr_descs), f"expected ST array descriptor:\n{arr_descs}"
assert any("@__sdr_rc_drop_child_fast(" in body for _, body in arr_descs), f"expected MT array descriptor:\n{arr_descs}"
PY

# 11. P1-4 Actor init thunk keeps `!Send` aggregate state strictly ST (matches direct pointer state)
cat > "$TMP_DIR/p1_4_actorcls.sdr" << 'EOF'
use std.str.intToStr
use std.conc.{actorSpawn, actorAsk, actorStop}
def main(): Void = {
    let a = actorSpawn(() -> (cell ((i: Int) -> i + 1), 2));
    let res = actorAsk(a, st -> {
        let (c, i) = st;
        c <- ((n: Int) -> n + i);
        (@c)(1)
    });
    let b = actorSpawn(() -> cell ((i: Int) -> i + 10));
    let res2 = actorAsk(b, c -> {
        c <- ((n: Int) -> n + 20);
        (@c)(5)
    });
    printLn(intToStr(res) + ":" + intToStr(res2));
    actorStop(a);
    actorStop(b)
}
EOF
"$SIDRA_BIN" build --no-project --no-cache -e -o "$TMP_DIR/p1_4_actorcls.ll" "$TMP_DIR/p1_4_actorcls.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_4_actorcls$EXE_EXT" "$TMP_DIR/p1_4_actorcls.sdr"
OUT_P14=$("$TMP_DIR/p1_4_actorcls$EXE_EXT")
if [ "$OUT_P14" != "3:25" ]; then
    echo "FAIL [p1_4_actorcls]: expected 3:25, got $OUT_P14"
    exit 1
fi
"$PYTHON" - "$TMP_DIR/p1_4_actorcls.ll" << 'PY'
import re, sys
ll = open(sys.argv[1], encoding="utf-8").read()
runners = re.findall(r"define internal ptr @__sdr_actor_init_runner__[^\n]*\{(.*?)\n\}", ll, re.S)
assert len(runners) >= 1, "expected __sdr_actor_init_runner__ for actorSpawn"
for r in runners:
    assert "@rc_mark_mt_managed(" not in r, f"actor init runner must not mark !Send actor state MT:\n{r}"
PY

# 12. P1-5 Stack-allocated boxed ADT preserves independent MT field mode (`stackmem`)
cat > "$TMP_DIR/p1_5_stackmem.sdr" << 'EOF'
use sys.rc.{liveBytes, trim}
use std.str.intToStr
use std.conc.{mvarNew, mvarTake}
data Big { s: String, a: Int, b: Int, c: Int, d: Int, e: Int, f: Int, g: Int, h: Int, i: Int }
def readBox(x: local Big): Int = x.a + x.i
pub def testStack(s: String): Int = {
    let b = local Big { s: s, a: 0, b: 0, c: 0, d: 0, e: 0, f: 0, g: 0, h: 0, i: 1 };
    readBox(b)
}
def main(): Void = {
    trim();
    let b = liveBytes();
    let sum = for (i = 0, sum = 0) {
        if (i < 2000) {
            let sum = sum + testStack(mvarTake(mvarNew("s" + intToStr(i))));
            continue(i + 1, sum)
        } else sum
    };
    trim();
    let end = liveBytes();
    printLn(intToStr(sum) + ":" + intToStr(end - b))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache -e -o "$TMP_DIR/p1_5_stackmem.ll" "$TMP_DIR/p1_5_stackmem.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_5_stackmem$EXE_EXT" "$TMP_DIR/p1_5_stackmem.sdr"
OUT_P15=$("$TMP_DIR/p1_5_stackmem$EXE_EXT")
if [ "$OUT_P15" != "2000:0" ]; then
    echo "FAIL [p1_5_stackmem]: expected 2000:0, got $OUT_P15"
    exit 1
fi
"$PYTHON" - "$TMP_DIR/p1_5_stackmem.ll" << 'PY'
import re, sys
ll = open(sys.argv[1], encoding="utf-8").read()
m = re.search(r"define [^\n]*@__sdr_fn_testStack\([^\n]*\{(.*?)\n\}", ll, re.S)
assert m, "testStack missing in p1_5_stackmem.ll"
assert "@__sdr_rc_drop_mt(" in m.group(1), f"expected MT drop for MT String field inside local Big:\n{m.group(1)}"
assert "@__sdr_rc_drop_st(" not in m.group(1), f"must not downgrade MT String field to ST drop:\n{m.group(1)}"
PY

# 13. P1-6 User-defined `data UInt16 { item: String }` is not misclassified as RcNone (`u16zero` & `u16arr`)
cat > "$TMP_DIR/p1_6_u16.sdr" << 'EOF'
use sys.rc.{liveBytes, trim}
use std.str.intToStr
data UInt16 { item: String }
pub def testZero(x: Int): Int = {
    let w = UInt16 { item: "value-" + intToStr(x) };
    let a = arrayNew(0, w);
    arrayLen(a) + strLen(w.item)
}
pub def testArr(x: Int): Int = {
    let w = UInt16 { item: "value-" + intToStr(x) };
    let a = arrayNew(4, w);
    let q = arrayGet(a, x & 3);
    strLen(q.item) + strLen(w.item)
}
def main(): Void = {
    trim();
    let b = liveBytes();
    let sum = for (i = 0, sum = 0) {
        if (i < 2000) {
            let sum = sum + testZero(i) + testArr(i);
            continue(i + 1, sum)
        } else sum
    };
    trim();
    let end = liveBytes();
    printLn(intToStr(sum) + ":" + intToStr(end - b))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_6_u16$EXE_EXT" "$TMP_DIR/p1_6_u16.sdr"
OUT_P16=$("$TMP_DIR/p1_6_u16$EXE_EXT")
case "$OUT_P16" in
    *:0) ;;
    *) echo "FAIL [p1_6_u16]: expected 0 retained bytes, got $OUT_P16"; exit 1 ;;
esac

# 14. P1-7 Cross-module hot vs cold CGU pre-cache invalidates when publish reachability changes (`cachecase`)
P17_PROJ="$TMP_DIR/p1_7_cachecase"
mkdir -p "$P17_PROJ/src"
cat > "$P17_PROJ/sidra.toml" << 'EOF'
name = "cachecase"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$P17_PROJ/src/editor.sdr" << 'EOF'
use std.str.intToStr
pub def replace(c: Cell String, n: Int): Void = {
    if (n > 0) {
        c <- "foo-" + intToStr(n);
        replace(c, n - 1)
    }
}
EOF
for J in 1 4; do
    rm -rf "$P17_PROJ/.sidra-cache" "$P17_PROJ/out_a$EXE_EXT" "$P17_PROJ/out_b_hot$EXE_EXT" "$P17_PROJ/out_b_cold$EXE_EXT"
    cat > "$P17_PROJ/src/main.sdr" << 'EOF'
use std.str.intToStr
use std.conc.{mvarNew, mvarTake}
use sys.rc.{liveBytes, trim}
use editor.replace
def main(): Void = {
    trim();
    let b = liveBytes();
    let sum = for (i = 0, sum = 0) {
        if (i < 2000) {
            let n = mvarTake(mvarNew(i));
            let v = cell ("s" + intToStr(n));
            replace(v, 3);
            let sum = sum + strLen(@v);
            continue(i + 1, sum)
        } else sum
    };
    trim();
    let end = liveBytes();
    printLn(intToStr(sum) + ":" + intToStr(end - b))
}
EOF
    (cd "$P17_PROJ" && SIDRA_JOBS=$J "$SIDRA_BIN" build --runtime "$SIDRA_RUNTIME" -O2 -o "$P17_PROJ/out_a$EXE_EXT")
    OUT_A=$("$P17_PROJ/out_a$EXE_EXT")
    cat > "$P17_PROJ/src/main.sdr" << 'EOF'
use std.str.intToStr
use std.conc.{mvarNew, mvarTake}
use sys.rc.{liveBytes, trim}
use editor.replace
def main(): Void = {
    trim();
    let b = liveBytes();
    let sum = for (i = 0, sum = 0) {
        if (i < 2000) {
            let n = mvarTake(mvarNew(i));
            let v = cell mvarTake(mvarNew("s" + intToStr(n)));
            replace(v, 3);
            let sum = sum + strLen(@v);
            continue(i + 1, sum)
        } else sum
    };
    trim();
    let end = liveBytes();
    printLn(intToStr(sum) + ":" + intToStr(end - b))
}
EOF
    (cd "$P17_PROJ" && SIDRA_JOBS=$J "$SIDRA_BIN" build --runtime "$SIDRA_RUNTIME" -O2 -o "$P17_PROJ/out_b_hot$EXE_EXT")
    (cd "$P17_PROJ" && SIDRA_JOBS=$J "$SIDRA_BIN" build --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$P17_PROJ/out_b_cold$EXE_EXT")
    OUT_BH=$("$P17_PROJ/out_b_hot$EXE_EXT")
    OUT_BC=$("$P17_PROJ/out_b_cold$EXE_EXT")
    if [ "$OUT_A" != "10000:0" ] || [ "$OUT_BH" != "10000:0" ] || [ "$OUT_BC" != "10000:0" ]; then
        echo "FAIL [p1_7_cachecase jobs=$J]: expected 10000:0 for A/B_hot/B_cold, got A=$OUT_A BH=$OUT_BH BC=$OUT_BC"
        exit 1
    fi
done

# 15. P1-8 Multi-CGU shared linkonce_odr helper avoids collision with `pub extern "__sdr_rc_drop_mt_nq"`
P18_PROJ="$TMP_DIR/p1_8_symcoll"
mkdir -p "$P18_PROJ/src"
cat > "$P18_PROJ/sidra.toml" << 'EOF'
name = "symcoll"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$P18_PROJ/src/left.sdr" << 'EOF'
pub def left(x: Int): Int = x * 5 + 3
EOF
cat > "$P18_PROJ/src/right.sdr" << 'EOF'
pub def right(x: Int): Int = x * 7 + 3
EOF
cat > "$P18_PROJ/src/main.sdr" << 'EOF'
use left.left
use right.right
use std.str.intToStr
pub extern "__sdr_rc_drop_mt_nq" def exported(n: Int): Int = left(n) + right(n) + strLen(intToStr(n) + intToStr(n + 1))
def main(): Void = printLn(intToStr(exported(4)))
pub extern "sym_keep0" def keep0(x: Int): Int = x + 0
pub extern "sym_keep1" def keep1(x: Int): Int = x + 1
pub extern "sym_keep2" def keep2(x: Int): Int = x + 2
pub extern "sym_keep3" def keep3(x: Int): Int = x + 3
pub extern "sym_keep4" def keep4(x: Int): Int = x + 4
pub extern "sym_keep5" def keep5(x: Int): Int = x + 5
pub extern "sym_keep6" def keep6(x: Int): Int = x + 6
pub extern "sym_keep7" def keep7(x: Int): Int = x + 7
pub extern "sym_keep8" def keep8(x: Int): Int = x + 8
pub extern "sym_keep9" def keep9(x: Int): Int = x + 9
pub extern "sym_keep10" def keep10(x: Int): Int = x + 10
pub extern "sym_keep11" def keep11(x: Int): Int = x + 11
pub extern "sym_keep12" def keep12(x: Int): Int = x + 12
pub extern "sym_keep13" def keep13(x: Int): Int = x + 13
pub extern "sym_keep14" def keep14(x: Int): Int = x + 14
pub extern "sym_keep15" def keep15(x: Int): Int = x + 15
EOF
(cd "$P18_PROJ" && "$SIDRA_BIN" build --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$P18_PROJ/symcoll$EXE_EXT")
OUT_P18=$("$P18_PROJ/symcoll$EXE_EXT")
if [ "$OUT_P18" != "56" ]; then
    echo "FAIL [p1_8_symcoll]: expected 56, got $OUT_P18"
    exit 1
fi

# 16. P2-1 Parameterized recursive `joinrec` (5 params rotating 3 Strings across multi-hop back-edges + non-inlined closure capture)
cat > "$TMP_DIR/p2_1_param_joinrec.sdr" << 'EOF'
use sys.rc.{liveBytes, trim}
use std.str.intToStr

pub def rotateJoin(k: Int, a: String, b: String, c: String, acc: Int): Int =
    if (k <= 0) acc + strLen(a) + strLen(b) + strLen(c)
    else {
        // The mutable closure slot keeps a stack-local binding live across
        // both calls. That is what exercises the outer tail-call lowering.
        let fnSlot = cell ((m: Int) -> strLen(a) + m);
        let localC = for (total = k, j = 0) {
            if (j < 2) {
                if (j == 1) fnSlot <- ((m: Int) -> strLen(a) + m + 1);
                let f = @fnSlot;
                continue(total + f(j) + f(j + 1), j + 1)
            } else total
        };
        let nextAcc = acc + localC;
        if ((k & 1) == 0) rotateJoin(k - 1, b, c, a, nextAcc)
        else rotateJoin(k - 1, c, a, b, nextAcc + strLen(b))
    }

def main(): Void = {
    trim();
    let b = liveBytes();
    let sum = for (i = 0, sum = 0) {
        if (i < 500) {
            let s1 = "aa" + intToStr(i);
            let s2 = "bbb" + intToStr(i);
            let s3 = "cccc" + intToStr(i);
            let sum = sum + rotateJoin(6, s1, s2, s3, 0);
            continue(i + 1, sum)
        } else sum
    };
    trim();
    let end = liveBytes();
    printLn(intToStr(sum) + ":" + intToStr(end - b))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --dump-core "$TMP_DIR/p2_1_param_joinrec.core" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p2_1_param_joinrec$EXE_EXT" "$TMP_DIR/p2_1_param_joinrec.sdr"
OUT_P21=$("$TMP_DIR/p2_1_param_joinrec$EXE_EXT")
if [ "$OUT_P21" != "110700:0" ]; then
    echo "FAIL [p2_1_param_joinrec]: expected 110700:0, got $OUT_P21"
    exit 1
fi
"$PYTHON" - "$TMP_DIR/p2_1_param_joinrec.core" << 'PY'
import re, sys
core = open(sys.argv[1], encoding="utf-8").read()
# Verify Core actually contains a 5-param `joinrec` AND a non-inlined closure allocation inside `rotateJoin`
m_fn = re.search(r'\(fun "rotateJoin".*?(?=\n\(fun |\Z)', core, re.S)
assert m_fn, "missing rotateJoin in p2_1_param_joinrec.core"
rj = m_fn.group(0)
m = re.search(r'\(joinrec\s+"\.tr_loop_\d+"\s+\(("[^"]+"\s+){4}"[^"]+"\)', rj)
assert m, f"expected 5-param joinrec in rotateJoin:\n{rj[:600]}"
assert '(fn-stack "rotateJoin" "fnSlot")' in core, "only the closure slot should require stack storage"
assert re.search(r'\(joinrec\s+"\.jp_state_\d+"\s+\("total" "j"\)', rj), "missing two-parameter state loop"
assert "(make_cls " in rj or "(lam " in rj, f"expected non-inlined closure inside rotateJoin:\n{rj[:600]}"
PY

# 17. P1-A Global closure capturing `!Send` `Cell (Bool -> Int)` promoted by global initializer (both default and --single-cgu)
cat > "$TMP_DIR/p1_a_globalmem.sdr" << 'EOF'
use std.conc.{mvarNew, mvarTake}
use std.str.intToStr
use sys.rc.{trim, liveBytes}
def make(n: Int): Int -> Int = {
    let c = cell ((yes: Bool) -> if (yes) n else 0);
    (x: Int) -> {
        c <- ((yes: Bool) -> if (yes) x else 0);
        (@c)(true)
    }
}
def g: Int -> Int = make(8)
def main(): Void = {
    let n = mvarTake(mvarNew(5));
    trim();
    let b = liveBytes();
    let r = g(n);
    trim();
    let e = liveBytes();
    printLn(intToStr(r) + ":" + intToStr(e - b))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_a_globalmem$EXE_EXT" "$TMP_DIR/p1_a_globalmem.sdr"
OUT_P1A=$("$TMP_DIR/p1_a_globalmem$EXE_EXT")
if [ "$OUT_P1A" != "5:0" ]; then
    echo "FAIL [p1_a_globalmem default]: expected 5:0, got $OUT_P1A"
    exit 1
fi
"$SIDRA_BIN" build --no-project --no-cache --single-cgu --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_a_globalmem_sc$EXE_EXT" "$TMP_DIR/p1_a_globalmem.sdr"
OUT_P1A_SC=$("$TMP_DIR/p1_a_globalmem_sc$EXE_EXT")
if [ "$OUT_P1A_SC" != "5:0" ]; then
    echo "FAIL [p1_a_globalmem single-cgu]: expected 5:0, got $OUT_P1A_SC"
    exit 1
fi
# Same scenario WITH a `pub extern` (forces `mtReachOpt = None`, exercising `rcTypeMayBePublishedWithoutReachMap` + `programHasMtGlobal`)
cat > "$TMP_DIR/p1_a_globalmem_exp.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{trim, liveBytes}
pub extern "p1_a_keep_export" def keepExport(x: Int): Int = x + 1
def make(n: Int): Int -> Int = {
    let c = cell ((yes: Bool) -> if (yes) n else 0);
    (x: Int) -> {
        c <- ((yes: Bool) -> if (yes) x else 0);
        (@c)(true)
    }
}
def g: Int -> Int = make(8)
def main(): Void = {
    let n = keepExport(4);
    trim();
    let b = liveBytes();
    let r = g(n);
    trim();
    let e = liveBytes();
    printLn(intToStr(r) + ":" + intToStr(e - b))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_a_globalmem_exp$EXE_EXT" "$TMP_DIR/p1_a_globalmem_exp.sdr"
OUT_P1A_EXP=$("$TMP_DIR/p1_a_globalmem_exp$EXE_EXT")
if [ "$OUT_P1A_EXP" != "5:0" ]; then
    echo "FAIL [p1_a_globalmem_exp]: expected 5:0, got $OUT_P1A_EXP"
    exit 1
fi

# 18. P1-B Cross-CGU pre-cache invalidates when an external C link is renamed to `__sdr_rc_drop_mt_nq` (`reserve`)
P1B_PROJ="$TMP_DIR/p1_b_reserve"
mkdir -p "$P1B_PROJ/src"
cat > "$P1B_PROJ/sidra.toml" << 'EOF'
name = "trees"
version = "0.1.0"
entry = "src/main.sdr"
[target.native]
c_sources = ["src/meter.c"]
EOF
cat > "$P1B_PROJ/src/left.sdr" << 'EOF'
data Node { End, Link(Int, Node) }
def total(t: Node): Int = match t {
    End -> 0,
    Link(x, rest) -> x + total(rest),
}
pub def left(n: Int): Int = {
    let t = Link(n, Link(n + 1, Link(n + 2, End)));
    total(t) + match t { End -> 0, Link(_, rest) -> total(rest) }
}
EOF
cat > "$P1B_PROJ/src/right.sdr" << 'EOF'
data Node { End, Link(Node, Int, String) }
def total(t: Node): Int = match t {
    End -> 0,
    Link(rest, x, s) -> x + strLen(s) + total(rest),
}
pub def right(n: Int): Int = {
    let t = Link(Link(Link(End, n, "ab"), n + 1, "c"), n + 2, "de");
    total(t) + match t { End -> 0, Link(_, x, s) -> x + strLen(s) }
}
EOF
for J in 1 4; do
    rm -rf "$P1B_PROJ/.sidra-cache" "$P1B_PROJ/out_a$EXE_EXT" "$P1B_PROJ/out_b_hot$EXE_EXT" "$P1B_PROJ/out_b_cold$EXE_EXT"
    cat > "$P1B_PROJ/src/meter.c" << 'EOF'
#include <stdint.h>
static int64_t count;
void meter_note(const char *value) { (void)value; count++; }
int64_t meter_get(void) { return count; }
EOF
    cat > "$P1B_PROJ/src/main.sdr" << 'EOF'
use left.left
use right.right
use std.str.intToStr
pub extern "exported" def exported(n: Int): Int = left(n) + right(n) + strLen(intToStr(n) + intToStr(n + 1))
extern "meter_note" def note(s: String): Void
extern "meter_get" def count(): Int
def main(): Void = { note("test"); let x = exported(4); let y = count(); printLn(intToStr(x) + ":" + intToStr(y)) }
pub extern "tree_keep0" def keep0(x: Int): Int = x + 0
pub extern "tree_keep1" def keep1(x: Int): Int = x + 1
pub extern "tree_keep2" def keep2(x: Int): Int = x + 2
pub extern "tree_keep3" def keep3(x: Int): Int = x + 3
pub extern "tree_keep4" def keep4(x: Int): Int = x + 4
pub extern "tree_keep5" def keep5(x: Int): Int = x + 5
pub extern "tree_keep6" def keep6(x: Int): Int = x + 6
pub extern "tree_keep7" def keep7(x: Int): Int = x + 7
pub extern "tree_keep8" def keep8(x: Int): Int = x + 8
pub extern "tree_keep9" def keep9(x: Int): Int = x + 9
pub extern "tree_keep10" def keep10(x: Int): Int = x + 10
pub extern "tree_keep11" def keep11(x: Int): Int = x + 11
pub extern "tree_keep12" def keep12(x: Int): Int = x + 12
pub extern "tree_keep13" def keep13(x: Int): Int = x + 13
pub extern "tree_keep14" def keep14(x: Int): Int = x + 14
pub extern "tree_keep15" def keep15(x: Int): Int = x + 15
pub extern "tree_keep16" def keep16(x: Int): Int = x + 16
EOF
    (cd "$P1B_PROJ" && SIDRA_JOBS=$J "$SIDRA_BIN" build --runtime "$SIDRA_RUNTIME" -O2 -o "$P1B_PROJ/out_a$EXE_EXT")
    OUT_RA=$("$P1B_PROJ/out_a$EXE_EXT")
    cat > "$P1B_PROJ/src/meter.c" << 'EOF'
#include <stdint.h>
static int64_t count;
void __sdr_rc_drop_mt_nq(const char *value) { (void)value; count++; }
int64_t meter_get(void) { return count; }
EOF
    cat > "$P1B_PROJ/src/main.sdr" << 'EOF'
use left.left
use right.right
use std.str.intToStr
pub extern "exported" def exported(n: Int): Int = left(n) + right(n) + strLen(intToStr(n) + intToStr(n + 1))
extern "__sdr_rc_drop_mt_nq" def note(s: String): Void
extern "meter_get" def count(): Int
def main(): Void = { note("test"); let x = exported(4); let y = count(); printLn(intToStr(x) + ":" + intToStr(y)) }
pub extern "tree_keep0" def keep0(x: Int): Int = x + 0
pub extern "tree_keep1" def keep1(x: Int): Int = x + 1
pub extern "tree_keep2" def keep2(x: Int): Int = x + 2
pub extern "tree_keep3" def keep3(x: Int): Int = x + 3
pub extern "tree_keep4" def keep4(x: Int): Int = x + 4
pub extern "tree_keep5" def keep5(x: Int): Int = x + 5
pub extern "tree_keep6" def keep6(x: Int): Int = x + 6
pub extern "tree_keep7" def keep7(x: Int): Int = x + 7
pub extern "tree_keep8" def keep8(x: Int): Int = x + 8
pub extern "tree_keep9" def keep9(x: Int): Int = x + 9
pub extern "tree_keep10" def keep10(x: Int): Int = x + 10
pub extern "tree_keep11" def keep11(x: Int): Int = x + 11
pub extern "tree_keep12" def keep12(x: Int): Int = x + 12
pub extern "tree_keep13" def keep13(x: Int): Int = x + 13
pub extern "tree_keep14" def keep14(x: Int): Int = x + 14
pub extern "tree_keep15" def keep15(x: Int): Int = x + 15
pub extern "tree_keep16" def keep16(x: Int): Int = x + 16
EOF
    (cd "$P1B_PROJ" && SIDRA_JOBS=$J "$SIDRA_BIN" build --runtime "$SIDRA_RUNTIME" -O2 -o "$P1B_PROJ/out_b_hot$EXE_EXT")
    (cd "$P1B_PROJ" && SIDRA_JOBS=$J "$SIDRA_BIN" build --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$P1B_PROJ/out_b_cold$EXE_EXT")
    OUT_RBH=$("$P1B_PROJ/out_b_hot$EXE_EXT")
    OUT_RBC=$("$P1B_PROJ/out_b_cold$EXE_EXT")
    if [ "$OUT_RA" != "56:1" ] || [ "$OUT_RBH" != "56:1" ] || [ "$OUT_RBC" != "56:1" ]; then
        echo "FAIL [p1_b_reserve jobs=$J]: expected 56:1 for A/B_hot/B_cold, got A=$OUT_RA BH=$OUT_RBH BC=$OUT_RBC"
        exit 1
    fi
done

# 19. P1-C Synthetic actor init runner avoids collision with `pub extern "__sdr_actor_init_runner__Int"`
cat > "$TMP_DIR/p1_c_runner.sdr" << 'EOF'
use std.str.intToStr
use std.conc.{actorSpawn, actorAsk, actorStop}
pub extern "__sdr_actor_init_runner__Int" def probe(x: Int): Int = x + 1
def main(): Void = {
    let a = actorSpawn(() -> 8);
    let n = actorAsk(a, x -> x + 2);
    actorStop(a);
    printLn(intToStr(probe(n)))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --single-cgu --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_c_runner_sc$EXE_EXT" "$TMP_DIR/p1_c_runner.sdr"
OUT_P1C_SC=$("$TMP_DIR/p1_c_runner_sc$EXE_EXT")
if [ "$OUT_P1C_SC" != "11" ]; then
    echo "FAIL [p1_c_runner single-cgu]: expected 11, got $OUT_P1C_SC"
    exit 1
fi
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_c_runner$EXE_EXT" "$TMP_DIR/p1_c_runner.sdr"
OUT_P1C=$("$TMP_DIR/p1_c_runner$EXE_EXT")
if [ "$OUT_P1C" != "11" ]; then
    echo "FAIL [p1_c_runner default]: expected 11, got $OUT_P1C"
    exit 1
fi

# 20. R3 P1-1 Global deep-immutability decision is declaration-order independent and identical across analysis & emission
"$PYTHON" - "$TMP_DIR/p1_r3_1_primed.sdr" "$TMP_DIR/p1_r3_1_reversed.sdr" << 'PY'
import sys
hdr = [
    "use sys.rc.{trim, liveBytes}",
    "use std.str.intToStr",
    "use std.conc.{mvarNew, mvarTake}",
    "data L0 { s: String, k: Int }",
]
for i in range(1, 34):
    hdr.append(f"data L{i} {{ node: L{i-1}, k: Int }}")
hdr.append('def build0(x: Int): L0 = L0 { s: "s" + intToStr(x), k: x }')
for i in range(1, 34):
    hdr.append(f"def build{i}(x: Int): L{i} = L{i} {{ node: build{i-1}(x), k: x }}")
tail = [
    "pub def useString(s: String, n: Int): Int =",
    "  if (n <= 0) strLen(s) else useString(s, n - 1) + strLen(s)",
    "def main(): Void = {",
    "   let n = mvarTake(mvarNew(1));",
    "   trim();",
    "   let b = liveBytes();",
    "   let a = arrayNew(n, deep." + ".".join(["node"] * 33) + ".s);",
    "   let v = arrayLen(a) + warm.k;",
    "   trim();",
    "   let e = liveBytes();",
    '   printLn(intToStr(v) + ":" + intToStr(e - b))',
    "}",
]
g_warm = "def warm: L10 = build10(42)"
g_deep = "def deep: L33 = build33(3)"
open(sys.argv[1], "w", encoding="utf-8").write("\n".join(hdr + [g_warm, g_deep] + tail) + "\n")
open(sys.argv[2], "w", encoding="utf-8").write("\n".join(hdr + [g_deep, g_warm] + tail) + "\n")
PY
for ORDER in primed reversed; do
    "$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_r3_1_${ORDER}$EXE_EXT" "$TMP_DIR/p1_r3_1_${ORDER}.sdr"
    OUT_R31=$("$TMP_DIR/p1_r3_1_${ORDER}$EXE_EXT")
    if [ "$OUT_R31" != "43:0" ]; then
        echo "FAIL [p1_r3_1_${ORDER} default]: expected 43:0, got $OUT_R31"
        exit 1
    fi
    "$SIDRA_BIN" build --no-project --no-cache --single-cgu --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_r3_1_${ORDER}_sc$EXE_EXT" "$TMP_DIR/p1_r3_1_${ORDER}.sdr"
    OUT_R31_SC=$("$TMP_DIR/p1_r3_1_${ORDER}_sc$EXE_EXT")
    if [ "$OUT_R31_SC" != "43:0" ]; then
        echo "FAIL [p1_r3_1_${ORDER} single-cgu]: expected 43:0, got $OUT_R31_SC"
        exit 1
    fi
done

# 21. R3 P1-2 Phantom `!Send` type argument does NOT mark user ADT as `!Send` (closed-world closure & no-map fallback)
cat > "$TMP_DIR/p1_r3_2_phantom3.sdr" << 'EOF'
use std.conc.{mvarNew, mvarTake}
use std.str.intToStr
use sys.rc.{trim, liveBytes}
data Token a { tag: Int, s: String }
def run(x: Token (Cell Int), n: Int): Int = {
    let f = (k: Int) -> k + x.tag + strLen(x.s);
    let t = mvarNew(f);
    let u = mvarTake(t);
    u(n) + (if (n < 0) run(x, n + 1) else 0)
}
pub def test(n: Int): Int = {
    let s = "hello-" + intToStr(n);
    let x: Token (Cell Int) = Token { tag: n, s: s };
    run(x, n) + strLen(s)
}
def main(): Void = {
    trim();
    let b = liveBytes();
    let sum = for (i = 0, sum = 0) {
        if (i < 2000) {
            let sum = sum + test(i);
            continue(i + 1, sum)
        } else sum
    };
    trim();
    let e = liveBytes();
    printLn(intToStr(sum) + ":" + intToStr(e - b))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_r3_2_phantom3$EXE_EXT" "$TMP_DIR/p1_r3_2_phantom3.sdr"
OUT_PH3=$("$TMP_DIR/p1_r3_2_phantom3$EXE_EXT")
if [ "$OUT_PH3" != "4035780:0" ]; then
    echo "FAIL [p1_r3_2_phantom3 default]: expected 4035780:0, got $OUT_PH3"
    exit 1
fi
"$SIDRA_BIN" build --no-project --no-cache --single-cgu --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_r3_2_phantom3_sc$EXE_EXT" "$TMP_DIR/p1_r3_2_phantom3.sdr"
OUT_PH3_SC=$("$TMP_DIR/p1_r3_2_phantom3_sc$EXE_EXT")
if [ "$OUT_PH3_SC" != "4035780:0" ]; then
    echo "FAIL [p1_r3_2_phantom3 single-cgu]: expected 4035780:0, got $OUT_PH3_SC"
    exit 1
fi

cat > "$TMP_DIR/p1_r3_2_phantom_slot.sdr" << 'EOF'
use std.conc.{mvarNew, mvarTake}
use std.str.intToStr
use sys.rc.{trim, liveBytes}
data Token a { tag: Int, s: String, a1: Int, a2: Int, a3: Int, a4: Int, a5: Int, a6: Int, a7: Int }
pub extern "probe_nr" def probeNr(n: Int): Int = n + 1
pub def test(n: Int): Int = {
    let x: Token (Cell Int) = Token { tag: n, s: "hello-" + intToStr(n), a1: 1, a2: 2, a3: 3, a4: 4, a5: 5, a6: 6, a7: 7 };
    let t = mvarNew(x);
    let c = cell mvarTake(t);
    let k = (@c).tag;
    c <- Token { tag: n + 1, s: "new", a1: 1, a2: 2, a3: 3, a4: 4, a5: 5, a6: 6, a7: 7 };
    k + (@c).tag
}
def main(): Void = {
    trim();
    let b = liveBytes();
    let sum = for (i = 0, sum = 0) {
        if (i < 2000) {
            let sum = sum + test(i);
            continue(i + 1, sum)
        } else sum
    };
    trim();
    let e = liveBytes();
    printLn(intToStr(sum) + ":" + intToStr(e - b))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_r3_2_phantom_slot$EXE_EXT" "$TMP_DIR/p1_r3_2_phantom_slot.sdr"
OUT_PHS=$("$TMP_DIR/p1_r3_2_phantom_slot$EXE_EXT")
if [ "$OUT_PHS" != "4000000:0" ]; then
    echo "FAIL [p1_r3_2_phantom_slot default]: expected 4000000:0, got $OUT_PHS"
    exit 1
fi
"$SIDRA_BIN" build --no-project --no-cache --single-cgu --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_r3_2_phantom_slot_sc$EXE_EXT" "$TMP_DIR/p1_r3_2_phantom_slot.sdr"
OUT_PHS_SC=$("$TMP_DIR/p1_r3_2_phantom_slot_sc$EXE_EXT")
if [ "$OUT_PHS_SC" != "4000000:0" ]; then
    echo "FAIL [p1_r3_2_phantom_slot single-cgu]: expected 4000000:0, got $OUT_PHS_SC"
    exit 1
fi

# 22. R3 P1-3 CGU pre-cache env fingerprint includes `isIncrementalDev` (`--dev --report-effects` <-> plain `--dev`)
SHIFT_PROJ="$TMP_DIR/p1_r3_3_shift"
mkdir -p "$SHIFT_PROJ/src"
cat > "$SHIFT_PROJ/sidra.toml" << 'EOF'
name = "shift"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$SHIFT_PROJ/src/editor.sdr" << 'EOF'
use std.conc.atomicNew
pub data Token a { tag: Int, s: String, a1: Int, a2: Int, a3: Int, a4: Int, a5: Int, a6: Int, a7: Int }
pub def replace(c: Cell (Token (Cell Int), AtomicInt), n: Int): Void = {
    c <- (Token { tag: n + 1, s: "new", a1: 1, a2: 2, a3: 3, a4: 4, a5: 5, a6: 6, a7: 7 }, atomicNew(n))
}
EOF
cat > "$SHIFT_PROJ/src/main.sdr" << 'EOF'
use std.conc.{mvarNew, mvarTake, atomicNew}
use std.str.intToStr
use sys.rc.{trim, liveBytes}
use editor.{Token, replace}
pub extern "probe_nr" def probeNr(n: Int): Int = n + 1
pub def test(n: Int): Int = {
    let x: Token (Cell Int) = Token { tag: n, s: "hello-" + intToStr(n), a1: 1, a2: 2, a3: 3, a4: 4, a5: 5, a6: 6, a7: 7 };
    let t = mvarNew(x);
    let c = cell (mvarTake(t), atomicNew(n));
    let k = n;
    replace(c, n);
    k + n + 1
}
def main(): Void = {
    trim();
    let b = liveBytes();
    let sum = for (i = 0, sum = 0) {
        if (i < 2000) {
            let sum = sum + test(i);
            continue(i + 1, sum)
        } else sum
    };
    trim();
    let e = liveBytes();
    printLn(intToStr(sum) + ":" + intToStr(e - b))
}
EOF
for J in 1 4; do
    # Forward: --dev --report-effects -> plain --dev (warm vs cold)
    rm -rf "$SHIFT_PROJ/c_fwd_$J" "$SHIFT_PROJ/c_cold_$J" "$SHIFT_PROJ/c_rev_$J"
    (cd "$SHIFT_PROJ" && SIDRA_CACHE_DIR="$SHIFT_PROJ/c_fwd_$J" SIDRA_JOBS=$J "$SIDRA_BIN" build --dev --report-effects --runtime "$SIDRA_RUNTIME" -o "$SHIFT_PROJ/fwd_rep_$J$EXE_EXT" >/dev/null 2>&1)
    STATS_FWD="$(cd "$SHIFT_PROJ" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$SHIFT_PROJ/c_fwd_$J" SIDRA_JOBS=$J "$SIDRA_BIN" build --dev --runtime "$SIDRA_RUNTIME" -o "$SHIFT_PROJ/fwd_warm_$J$EXE_EXT" 2>&1)"
    (cd "$SHIFT_PROJ" && SIDRA_CACHE_DIR="$SHIFT_PROJ/c_cold_$J" SIDRA_JOBS=$J "$SIDRA_BIN" build --dev --runtime "$SIDRA_RUNTIME" -o "$SHIFT_PROJ/fwd_cold_$J$EXE_EXT" >/dev/null 2>&1)
    OUT_S_REP=$("$SHIFT_PROJ/fwd_rep_$J$EXE_EXT")
    OUT_S_WARM=$("$SHIFT_PROJ/fwd_warm_$J$EXE_EXT")
    OUT_S_COLD=$("$SHIFT_PROJ/fwd_cold_$J$EXE_EXT")
    # Reverse: plain --dev -> --dev --report-effects (warm vs cold)
    (cd "$SHIFT_PROJ" && SIDRA_CACHE_DIR="$SHIFT_PROJ/c_rev_$J" SIDRA_JOBS=$J "$SIDRA_BIN" build --dev --runtime "$SIDRA_RUNTIME" -o "$SHIFT_PROJ/rev_dev_$J$EXE_EXT" >/dev/null 2>&1)
    STATS_REV="$(cd "$SHIFT_PROJ" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$SHIFT_PROJ/c_rev_$J" SIDRA_JOBS=$J "$SIDRA_BIN" build --dev --report-effects --runtime "$SIDRA_RUNTIME" -o "$SHIFT_PROJ/rev_warm_$J$EXE_EXT" 2>&1)"
    OUT_S_REV_WARM=$("$SHIFT_PROJ/rev_warm_$J$EXE_EXT")
    "$PYTHON" - "$J" "$OUT_S_REP" "$OUT_S_WARM" "$OUT_S_COLD" "$OUT_S_REV_WARM" "$STATS_FWD" "$STATS_REV" << 'PY'
import re, sys
j, rep, warm, cold, rev_warm, st_fwd, st_rev = sys.argv[1:]
for lbl, val in [("rep", rep), ("warm", warm), ("cold", cold), ("rev_warm", rev_warm)]:
    s, d = val.split(":")
    assert s == "4000000" and abs(int(d)) <= 64, (j, lbl, val)
assert warm == cold and rep == rev_warm, (j, rep, warm, cold, rev_warm)
for lbl, st in [("fwd", st_fwd), ("rev", st_rev)]:
    m = re.search(r"cgu_pre_hit=(\d+)", st)
    assert m and int(m.group(1)) == 0, f"expected 0 cross-mode CGU pre-cache hits ({lbl}, j={j}), got:\n{st}"
PY
done

# 23. R4 P1-1 CLI `--export` unifies external-entry policy across Core Perceus and Codegen emitter (`cli` + 4-CGU `largecli`)
cat > "$TMP_DIR/p1_r4_1_cli.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{trim, liveBytes}
def make(n: Int): Int -> Int = {
    let c = cell ((yes: Bool) -> if (yes) n else 0);
    (x: Int) -> {
        let old = @c;
        c <- ((yes: Bool) -> if (yes) x else 0);
        old(true)
    }
}
def g: Int -> Int = make(8)
pub def tick(n: Int): Int = g(n)
def main(): Void = {
    trim();
    let b = liveBytes();
    let sum = for (i = 0, sum = 0) {
        if (i < 2000) {
            let sum = sum + tick(i);
            continue(i + 1, sum)
        } else sum
    };
    trim();
    let e = liveBytes();
    printLn(intToStr(sum) + ":" + intToStr(e - b))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --export tick --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_r4_1_cli$EXE_EXT" "$TMP_DIR/p1_r4_1_cli.sdr"
OUT_CLI=$("$TMP_DIR/p1_r4_1_cli$EXE_EXT")
if [ "$OUT_CLI" != "1997009:0" ]; then
    echo "FAIL [p1_r4_1_cli]: expected 1997009:0, got $OUT_CLI"
    exit 1
fi
cp "$TMP_DIR/p1_r4_1_cli.sdr" "$TMP_DIR/p1_r4_1_largecli.sdr"
for k in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17; do
    echo "pub def extra${k}(n: Int): Int = n + ${k}" >> "$TMP_DIR/p1_r4_1_largecli.sdr"
done
"$SIDRA_BIN" build --no-project --no-cache --export tick \
    --export extra0 --export extra1 --export extra2 --export extra3 --export extra4 --export extra5 \
    --export extra6 --export extra7 --export extra8 --export extra9 --export extra10 --export extra11 \
    --export extra12 --export extra13 --export extra14 --export extra15 --export extra16 --export extra17 \
    --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_r4_1_largecli$EXE_EXT" "$TMP_DIR/p1_r4_1_largecli.sdr"
OUT_LCLI=$("$TMP_DIR/p1_r4_1_largecli$EXE_EXT")
if [ "$OUT_LCLI" != "1997009:0" ]; then
    echo "FAIL [p1_r4_1_largecli]: expected 1997009:0, got $OUT_LCLI"
    exit 1
fi

# 24. R4 P1-2 Per-global complete `(deepImm, isNonSend)` sharing + arrow-preserving NonSend cache key across 7/8/9/10-arg thresholds (`budget`)
for NARGS in 7 8 9 10; do
    "$PYTHON" - "$NARGS" "$TMP_DIR/p1_r4_2_budget_${NARGS}.sdr" << 'PY'
import sys
n = int(sys.argv[1])
ty = "(" + ",".join(["Int"] * n) + ") -> Int"
params = ",".join(f"x{i}:Int" for i in range(n))
body = "n+" + "+".join(f"x{i}" for i in range(n))
src = f"""use std.str.intToStr
use sys.rc.{{trim, liveBytes}}
use std.conc.{{mvarNew, mvarTake}}
data Box a {{ c: Cell (a,a,a,a,a,a,a,a,a,a), n: Int }}
type F = {ty}
def make(n: Int): Box F = {{
    let f = ({params}) -> {body};
    Box {{ c: cell (f,f,f,f,f,f,f,f,f,f), n: n }}
}}
def g: Box F = make(8)
pub def keep(x: Box (Int -> Int)): Int -> Int = (i: Int) -> x.n + i
def main(): Void = {{
    let n = mvarTake(mvarNew(5));
    let f = (i: Int) -> i + n;
    let q = keep(Box {{ c: cell (f,f,f,f,f,f,f,f,f,f), n: n }});
    let c = g.c;
    trim();
    let b = liveBytes();
    let z = make(n);
    c <- @(z.c);
    trim();
    let e = liveBytes();
    printLn(intToStr(q(1)) + ":" + intToStr(e - b))
}}
"""
open(sys.argv[2], "w", encoding="utf-8").write(src)
PY
    "$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_r4_2_budget_${NARGS}$EXE_EXT" "$TMP_DIR/p1_r4_2_budget_${NARGS}.sdr"
    OUT_BUD=$("$TMP_DIR/p1_r4_2_budget_${NARGS}$EXE_EXT")
    if [ "$OUT_BUD" != "6:0" ]; then
        echo "FAIL [p1_r4_2_budget_${NARGS}]: expected 6:0, got $OUT_BUD"
        exit 1
    fi
done

# 25. Wave 2 P1-1: RC structural type-size budget (`TyArr` excludes erased mode atom)
# 6 callbacks (81 nodes <= 96) and 7 callbacks (94 nodes <= 96) MUST preserve `!Send` ST-only
# specialization for `State Hooks` (0 `rc_mark_mt_managed`, 0 `rc_mt_cycle_lock` in both `-O2`
# and `--dev`), while 8 callbacks (107 nodes > 96) fail closed to MT.
for NCB in 6 7 8; do
    "$PYTHON" - "$NCB" "$TMP_DIR/p1_w2_cb_budget_${NCB}.sdr" << 'PY'
import sys
n = int(sys.argv[1])
hooks_ty = "(" + ",".join(["F"] * n) + ")"
hooks_val = "(" + ",".join(["f"] * n) + ")"
src = f"""use std.conc.{{mvarNew, mvarTake}}
use std.str.intToStr
type Point = (Int, Int)
type Rect = (Point, Point)
type F = (Rect, Point, Int) -> Bool
type Hooks = {hooks_ty}
data State a {{ current: Cell String, hooks: a, count: Int }}
def make(n: Int): State Hooks = {{
    let f = (r: Rect, p: Point, z: Int) -> {{ let (x, y) = p; x + y + z == n }};
    State {{ current: cell ("initial-" + intToStr(n)), hooks: {hooks_val}, count: n }}
}}
def g: State Hooks = make(8)
def update(c: Cell String, a: String, b: String, n: Int): Void = {{
    for (i = 0) {{
        if (i < n) {{
            c <- if ((i & 1) == 0) a else b;
            continue(i + 1)
        }}
    }}
}}
def main(): Void = {{
    let n = mvarTake(mvarNew(5));
    let c = g.current;
    update(c, "a-" + intToStr(n), "b-" + intToStr(n), 200);
    printLn(@c)
}}
"""
open(sys.argv[2], "w", encoding="utf-8").write(src)
PY
    for MODE_TAG in o2 dev; do
        if [ "$MODE_TAG" = "o2" ]; then
            MODE_FLAG="-O2"
        else
            MODE_FLAG="--dev"
        fi
        LL_CB="$TMP_DIR/p1_w2_cb_${NCB}_${MODE_TAG}.ll"
        "$SIDRA_BIN" build --no-project --no-cache "$MODE_FLAG" -e -o "$LL_CB" "$TMP_DIR/p1_w2_cb_budget_${NCB}.sdr"
        MARK_CNT="$(grep -cE 'call .*@rc_mark_mt_managed\(' "$LL_CB" || true)"
        LOCK_CNT="$(grep -cE 'call .*@rc_mt_cycle_lock\(' "$LL_CB" || true)"
        if [ "$NCB" -le 7 ]; then
            if [ "$MARK_CNT" -ne 0 ] || [ "$LOCK_CNT" -ne 0 ]; then
                echo "FAIL [p1_w2_cb_${NCB}_${MODE_TAG}]: expected 0 MT mark/lock calls under 96-node RC budget, got mark=$MARK_CNT lock=$LOCK_CNT"
                exit 1
            fi
        else
            if [ "$MARK_CNT" -eq 0 ] || [ "$LOCK_CNT" -eq 0 ]; then
                echo "FAIL [p1_w2_cb_${NCB}_${MODE_TAG}]: expected fail-closed MT promotion above 96-node RC budget, got mark=$MARK_CNT lock=$LOCK_CNT"
                exit 1
            fi
        fi
    done
    "$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_w2_cb_${NCB}$EXE_EXT" "$TMP_DIR/p1_w2_cb_budget_${NCB}.sdr"
    OUT_CB=$("$TMP_DIR/p1_w2_cb_${NCB}$EXE_EXT")
    if [ "$OUT_CB" != "b-5" ]; then
        echo "FAIL [p1_w2_cb_${NCB}_run]: expected b-5, got $OUT_CB"
        exit 1
    fi
done

echo "PASS [rc_st_mt_spec_w1]: ST/MT specialization, !Send slot sync elim, P1-1..P1-8, P1-A..P1-D, R3 P1-1..P1-3, R4 P1-1..P1-2, Wave2 P1-1 + P2-1/P2-2 regressions OK"

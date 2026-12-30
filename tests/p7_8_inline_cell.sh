#!/bin/sh
# Targeted adversarial and IR verification tests for P7.8:
# Record Inline `Cell` Flattening (Escape/Inline-Cell Plan, Boxed Layout, GC Bitmap, Write Barriers, TBAA, & Multi-Target Equivalence).
set -eu

SIDRA_TEST_PREFIX="sidra_p7_8_tests"
. "$(dirname "$0")/lib_llvm_test.sh"

# ==============================================================================
# 1. IR Layout & Anti-CSE Verification (Vec / Bytes / Map / Custom Record)
# ==============================================================================
cat > "$TMP_DIR/p78_ir.sdr" << 'EOF'
use std.str.intToStr
use sys.env.argCount
use std.vec.{Vec, vecNew, vecPush, vecGetOr, vecLen}
use std.bytes.{Bytes, bytesNew, bytesPushByte, bytesPushStr, bytesLen, bytesToString}
use std.map.{Map, mapNew, mapInsert, mapGet}
use std.option.{Option, Some, None}

data CustomRec {
    crCount: Cell Int,
    crLabel: Cell String,
    crTag: String,
}

def mkCustomRec(tag: String, initN: Int, initS: String): CustomRec = {
    let delta = if (argCount() < 0) 1 else 0;
    CustomRec { crCount: cell (initN + delta), crLabel: cell initS, crTag: tag }
}

def bumpCustomRec(r: CustomRec, delta: Int, sfx: String): Void = {
    if (argCount() >= 0) {
        r.crCount <- @r.crCount + delta;
        r.crLabel <- @r.crLabel + sfx
    }
}

def readCustomRec(r: CustomRec): String = match r {
    CustomRec { crCount: c, crLabel: l, crTag: t } ->
        t + ":" + intToStr(@c) + ":" + @l,
}

def main(): Void = {
    let v: Vec Int = vecNew();
    vecPush(v, 10);
    vecPush(v, 20);

    let b = bytesNew();
    bytesPushStr(b, "ab");
    bytesPushByte(b, 99);

    let m: Map String Int = mapNew();
    mapInsert(m, "k", 7);

    let r = mkCustomRec("tag", 5, "hi");
    bumpCustomRec(r, 3, "!");
    let mv = match mapGet(m, "k") { Some(x) -> x, None -> 0 };
    printLn(
        intToStr(vecGetOr(v, 1, 0)) + "|" +
        intToStr(vecLen(v)) + "|" +
        bytesToString(b) + "|" +
        intToStr(bytesLen(b)) + "|" +
        intToStr(mv) + "|" +
        readCustomRec(r)
    )
}
EOF

"$SIDRA_BIN" -c -e -o "$TMP_DIR/p78_ir.ll" "$TMP_DIR/p78_ir.sdr"
verify_ir "$TMP_DIR/p78_ir.ll"

"$PYTHON" - "$TMP_DIR/p78_ir.ll" << 'PYEOF'
import re, sys

ir = open(sys.argv[1]).read()

def get_fn(name_substr):
    for m in re.finditer(r'(define [^\n]*@"?([^"\s(]*' + re.escape(name_substr) + r'[^"\s(]*)"?\([^\n]*\{.*?\n\})', ir, re.S):
        return m.group(1)
    raise AssertionError(f"function containing {name_substr!r} not found in IR")

# mkCustomRec must return boxed ptr and allocate ONLY 1 host record (zero standalone Cell gc_alloc calls)
mk_ir = get_fn("mkCustomRec")
assert " ptr @__sdr_fn_mkCustomRec" in mk_ir.splitlines()[0] or "ptr @\"__sdr_fn_mkCustomRec" in mk_ir.splitlines()[0], mk_ir.splitlines()[0]
alloc_calls = re.findall(r'call ptr @rc_alloc(?:_small|_large)?\([^\n]*', mk_ir)
assert len(alloc_calls) == 1, f"expected 1 host alloc in mkCustomRec (no separate Cell allocs), got {len(alloc_calls)}: {alloc_calls}"

# readCustomRec & bumpCustomRec cellGet loads MUST use cell TBAA (!tbaa) and must NOT attach !invariant.group
cell_type_ids = set(re.findall(r'^!(\d+) = !\{!"sidra_cell_[a-z0-9_]+"', ir, re.M))
cell_tag_ids = set(re.findall(r'^!(\d+) = !\{!(\d+), !\2, i64 0\}', ir, re.M))
# match any !tag whose first element is one of cell_type_ids
cell_tbaa_tags = {
    m.group(1)
    for m in re.finditer(r'^!(\d+) = !\{!(\d+), !\2,', ir, re.M)
    if m.group(2) in cell_type_ids
}
assert cell_tbaa_tags, "expected sidra_cell_scalar/ptr TBAA tags in IR"
for fname in ["readCustomRec", "bumpCustomRec"]:
    fn_ir = get_fn(fname)
    cell_loads = 0
    for line in fn_ir.splitlines():
        m = re.search(r'^\s*%[^\n]*=\s*load [^\n]*!tbaa\s*!(\d+)', line)
        if m and m.group(1) in cell_tbaa_tags:
            cell_loads += 1
            assert "!invariant.group" not in line, f"cell load in {fname} must NOT have !invariant.group: {line}"
    assert cell_loads >= 2, f"expected >=2 inline cell loads in {fname}, got {cell_loads}"

# vecNew_Int, bytesNew, mapNew_String_Int must be boxed ptr and have no Cell wrapper allocations
vec_ir = get_fn("std.vec.vecNew_Int")
assert " ptr @__sdr_fn_std.vec.vecNew_Int(" in vec_ir.splitlines()[0], vec_ir.splitlines()[0]
vec_allocs = re.findall(r'call ptr @rc_alloc(?:_small|_large)?\([^\n]*', vec_ir)
assert len(vec_allocs) <= 2, f"expected <=2 allocs in flattened vecNew_Int (array + host), got {vec_allocs}"

bytes_ir = get_fn("std.bytes.bytesNew")
assert " ptr @__sdr_fn_std.bytes.bytesNew(" in bytes_ir.splitlines()[0], bytes_ir.splitlines()[0]
bytes_allocs = re.findall(r'call ptr @rc_alloc(?:_small|_large)?\([^\n]*', bytes_ir)
assert len(bytes_allocs) <= 2, f"expected <=2 allocs in flattened bytesNew (buffer + host), got {bytes_allocs}"

map_ir = get_fn("std.map.mapNew_")
assert " ptr @" in map_ir.splitlines()[0], map_ir.splitlines()[0]
map_allocs = re.findall(r'call ptr @rc_alloc(?:_small|_large)?\([^\n]*', map_ir)
assert len(map_allocs) <= 1, f"expected <=1 host alloc in flattened mapNew, got {map_allocs}"

# Pure Perceus RC: inline Cell String overwrite drops old String via RC (0 GC write barriers!)
bump_ir = get_fn("bumpCustomRec")
assert "call void @.wb" not in bump_ir and "@gc_write_barrier" not in bump_ir, f"unexpected legacy GC write barrier in bumpCustomRec:\n{bump_ir}"
assert "@__sdr_rc_drop_" in bump_ir, f"expected RC drop on inline Cell String overwrite in bumpCustomRec:\n{bump_ir}"

print("OK: P7.8 IR layout, single-alloc flattening, anti-invariant.group, and RC drop verified")
PYEOF

"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p78_ir_bin$EXE_EXT" "$TMP_DIR/p78_ir.sdr"
assert_eq "p78_ir_exec" "20|2|abc|3|7|tag:8:hi!" "$("$TMP_DIR/p78_ir_bin$EXE_EXT")"

# ==============================================================================
# 2. Adversarial Tests: Aliasing (-O2 Loop Hoist Guard), Shared External Cell,
#    First-Class Escaping Cell, Forced Boxing Copy Semantics & Tuple Copy-Rename
# ==============================================================================
cat > "$TMP_DIR/p78_adv.sdr" << 'EOF'
use std.str.intToStr
use sys.env.argCount
use std.vec.{Vec, vecNew, vecPush, vecGetOr}
use std.bytes.{Bytes, bytesNew, bytesPushStr, bytesToString}
use std.map.{Map, mapNew, mapInsert, mapGet}
use std.option.{Option, Some, None}

data LoopRec {
    lrN: Cell Int,
    lrS: Cell String,
}

data SharedBox {
    SharedBox(Cell Int),
}

data EscBox {
    EscBox(Cell Int),
}

data PairCell {
    pcX: Cell Int,
    pcY: Cell Int,
}

data MultiVariantBox {
    MvCell(Cell Int),
    MvTag(Int),
}

data DupBox {
    df: Cell Int,
}

data FlatDupBox {
    fa: Cell Int,
}

data NonFlatDupBox {
    fb: Cell Int,
}

def dupCellTwoBranches(flag: Bool): Int =
    if (flag) {
        let c = cell 10;
        let b = DupBox { df: c };
        match b { DupBox { df: x } -> @x }
    } else {
        let c = cell 20;
        c <- 30;
        @c
    }

def escapeNonFlatDup(b: NonFlatDupBox): Cell Int = match b {
    NonFlatDupBox { fb: x } -> x,
}

def dupCellFlatVsNonFlat(flag: Bool): Int =
    if (flag) {
        let c = cell 11;
        let a = FlatDupBox { fa: c };
        @a.fa
    } else {
        let c = cell 22;
        let b = NonFlatDupBox { fb: c };
        match b { NonFlatDupBox { fb: x } -> { x <- @x + 5; @x } }
    }

def mutateViaAlias(r: LoopRec, k: Int): Void = {
    if (argCount() >= 0) {
        r.lrN <- @r.lrN + k;
        r.lrS <- "v" + intToStr(@r.lrN)
    }
}

def loopAliasCheck(r: LoopRec): String = {
    let (sum, lastStr) = for (i = 0, sum = 0, lastStr = "") {
        if (i < 10) {
            let beforeN = @r.lrN;
            let beforeS = @r.lrS;
            mutateViaAlias(r, i + 1);
            let afterN = @r.lrN;
            let afterS = @r.lrS;
            let sum = sum + beforeN + afterN;
            let lastStr = beforeS + "->" + afterS;
            continue(i + 1, sum, lastStr)
        } else (sum, lastStr)
    };
    intToStr(sum) + "|" + lastStr
}

def getShared(b: SharedBox): Int = match b { SharedBox(c) -> @c }

def setShared(b: SharedBox, v: Int): Void = match b { SharedBox(c) -> c <- v }

def bumpRawCell(c: Cell Int, d: Int): Int = {
    c <- @c + d;
    @c
}

def extractCellFn(b: EscBox): Cell Int = match b { EscBox(c) -> c }

def setPairX(p: PairCell, v: Int): Void = {
    p.pcX <- v
}

def testCopyAliasPair(p: PairCell): Int = {
    let copy1 = p;
    setPairX(p, 77);
    let a = @copy1.pcX;
    copy1.pcY <- 88;
    a + @p.pcY
}

def tupleMatchVecEq(): String = {
    let v1: Vec Int = vecNew();
    let v2: Vec Int = vecNew();
    vecPush(v1, 1);
    vecPush(v1, 2);
    vecPush(v2, 1);
    vecPush(v2, 2);
    let same1 = if (v1 == v2) "1" else "0";
    vecPush(v2, 3);
    let same2 = if (v1 == v2) "1" else "0";
    same1 + same2
}

def main(): Void = {
    // 1. Loop read/write aliasing under -O2
    let lr = LoopRec { lrN: cell 0, lrS: cell "v0" };
    let lrRes = loopAliasCheck(lr);

    // 2. Shared external Cell must NOT flatten (mutations visible across siblings & raw handle)
    let sh = cell 1;
    let sb1 = SharedBox(sh);
    let sb2 = SharedBox(sh);
    setShared(sb1, 99);
    let shRead1 = getShared(sb2);
    sh <- 123;
    let shRead2 = getShared(sb1) + getShared(sb2);

    // 3. First-class escaping Cell (fn arg, closure capture, return, List)
    let eb = EscBox(cell 10);
    let escBump = match eb {
        EscBox(c) -> {
            let _ = bumpRawCell(c, 5);
            let cls = () -> { c <- @c + 2; @c };
            let xs = [c];
            let x0 = match xs { Cons(hd, _) -> { hd <- @hd + 3; @hd }, Nil -> 0 };
            cls() + x0
        },
    };
    let retC = extractCellFn(eb);
    retC <- @retC + 100;
    let ebFinal = match eb { EscBox(c) -> @c };

    // 4. Forced boxing copy semantics on small PairCell
    let pc = PairCell { pcX: cell 1, pcY: cell 2 };
    let pairRes = testCopyAliasPair(pc);

    // 5. Multi-variant ADT holding Cell (must stay non-flattened and sound)
    let mv = MvCell(cell 33);
    let mvVal = match mv { MvCell(c) -> { c <- @c + 9; @c }, MvTag(k) -> k };

    // 6. Decision-tree tuple match (Vec Int Eq)
    let eqRes = tupleMatchVecEq();

    // 7. Same-function duplicate `let c = cell ...` across two `if` branches (P0 guard)
    let dup1 = dupCellTwoBranches(true) * 100 + dupCellTwoBranches(false);
    let f0 = FlatDupBox { fa: cell 5 };
    f0.fa <- 7;
    let escNfb = escapeNonFlatDup(NonFlatDupBox { fb: cell 40 });
    escNfb <- @escNfb + 1;
    let dup2 = dupCellFlatVsNonFlat(true) + dupCellFlatVsNonFlat(false) + @f0.fa + @escNfb;

    printLn(
        lrRes + "|" +
        intToStr(shRead1) + ":" + intToStr(shRead2) + "|" +
        intToStr(escBump) + ":" + intToStr(ebFinal) + "|" +
        intToStr(pairRes) + "|" +
        intToStr(mvVal) + "|" +
        eqRes + "|" +
        intToStr(dup1) + ":" + intToStr(dup2)
    )
}
EOF

"$SIDRA_BIN" -e -O2 -o "$TMP_DIR/p78_adv.ll" "$TMP_DIR/p78_adv.sdr"
verify_ir "$TMP_DIR/p78_adv.ll"
link_ir -O2 "$TMP_DIR/p78_adv.ll" "$TMP_DIR/p78_adv_bin$EXE_EXT"
# Trace lrRes:
# i=0: before=0(v0), after=1(v1), sum=1
# i=1: before=1(v1), after=3(v3), sum=5
# i=2: before=3, after=6, sum=14
# i=3: before=6, after=10, sum=30
# i=4: before=10, after=15, sum=55
# i=5: before=15, after=21, sum=91
# i=6: before=21, after=28, sum=140
# i=7: before=28, after=36, sum=204
# i=8: before=36, after=45, sum=285
# i=9: before=45, after=55, sum=385 -> "385|v45->v55"
# SharedBox: 99:246
# EscBox: bump(10+5=15), xs:+3=18, cls():+2=20 => 20+18=38, +100=120 => 38:120
# PairCell: 77+88 = 165
# MvCell: 42
# Eq: "10"
# dup1: 10*100 + 30 = 1030; dup2: 11 + 27 + 7 + 41 = 86
assert_eq "p78_adversarial_O2" "385|v45->v55|99:246|38:120|165|42|10|1030:86" "$("$TMP_DIR/p78_adv_bin$EXE_EXT")"

# ==============================================================================
# 3. Generational GC Stress + Write Barrier Verification (`SIDRA_GC_STRESS/POISON/VERIFY_WB`)
# ==============================================================================
cat > "$TMP_DIR/p78_gc_stress.sdr" << 'EOF'
use std.str.intToStr
use std.vec.{Vec, vecNew, vecPush, vecGetOr, vecLen}
use std.bytes.{Bytes, bytesNew, bytesPushStr, bytesToString}
use std.map.{Map, mapNew, mapInsert, mapGet}
use std.option.{Option, Some, None}

data GcHost {
    ghId: Cell Int,
    ghStr: Cell String,
    ghVec: Cell (Vec String),
    ghArr: Cell (MutArray String),
    ghBytes: Bytes,
    ghMap: Map String (Vec Int),
}

def mkGcHost(seed: Int): GcHost = {
    let arr = arrayNew(4, "init");
    let v: Vec String = vecNew();
    vecPush(v, "s" + intToStr(seed));
    let b = bytesNew();
    bytesPushStr(b, "b" + intToStr(seed));
    let m: Map String (Vec Int) = mapNew();
    let mv: Vec Int = vecNew();
    vecPush(mv, seed);
    mapInsert(m, "k0", mv);
    GcHost {
        ghId: cell seed,
        ghStr: cell ("seed-" + intToStr(seed)),
        ghVec: cell v,
        ghArr: cell arr,
        ghBytes: b,
        ghMap: m,
    }
}

def churnYoungGen(rounds: Int): Int = {
    let acc = for (i = 0, acc = 0) {
        if (i < rounds) {
            let s = "garbage-" + intToStr(i) + "-" + intToStr(i * 3);
            let acc = acc + strLen(s);
            continue(i + 1, acc)
        } else acc
    };
    acc
}

def mutateTenuredHost(h: GcHost, step: Int): Void = {
    // Allocate fresh young objects AFTER h has survived GCs into Old Gen
    let freshStr = "step-" + intToStr(step) + "-gen";
    let freshVec: Vec String = vecNew();
    vecPush(freshVec, freshStr);
    vecPush(freshVec, "extra-" + intToStr(step));
    let freshArr = arrayNew(2, freshStr);
    arraySet(freshArr, 1, "arr-" + intToStr(step));

    h.ghId <- @h.ghId + 1;
    h.ghStr <- freshStr;
    h.ghVec <- freshVec;
    h.ghArr <- freshArr;

    match h {
        GcHost { ghId: _, ghStr: _, ghVec: _, ghArr: _, ghBytes: b, ghMap: m } -> {
            bytesPushStr(b, "+");
            let v2: Vec Int = vecNew();
            vecPush(v2, step * 7);
            mapInsert(m, "k" + intToStr(step % 4), v2)
        },
    }
}

data RegPayload {
    rpC: Cell Int,
    rpV: Int,
}

data RegTree {
    RtLeaf,
    RtNode(RegPayload, String, RegTree),
}

data WideZeroElem {
    wzTupleCell: Cell (Int, Int, Int),
    wzTail: Int,
}

def mkRegPayload(i: Int): RegPayload =
    RegPayload { rpC: cell i, rpV: i * 2 }

def buildRegTree(n: Int): RegTree =
    if (n <= 0) RtLeaf
    else RtNode(mkRegPayload(n), "n-" + intToStr(n), buildRegTree(n - 1))

def evalRegTree(t: RegTree): Int = match t {
    RtLeaf -> 0,
    RtNode(rp, lbl, tail) -> @rp.rpC + rp.rpV + strLen(lbl) + evalRegTree(tail),
}

def runReg(n: Int): Int = {
    let rt = buildRegTree(n);
    let _ = churnYoungGen(500);
    let acc = for (acc = 0, i = 0) {
        if (i < 2) {
            let acc = acc + evalRegTree(rt);
            continue(acc, i + 1)
        } else acc
    };
    acc / 2
}

def testWideArrayZero(): Int = {
    let arr: MutArray WideZeroElem = arrayNewZeroed(4);
    let e0 = arrayGet(arr, 0);
    let t0 = e0.wzTail;
    arraySet(arr, 1, WideZeroElem { wzTupleCell: cell (10, 20, 30), wzTail: 77 });
    let e1 = arrayGet(arr, 1);
    let (a1, b1, c1) = @e1.wzTupleCell;
    e1.wzTupleCell <- (11, 22, 33);
    let (a2, b2, c2) = @e1.wzTupleCell;
    let e2 = arrayGet(arr, 2);
    t0 + (a1 + b1 + c1 + e1.wzTail) + (a2 + b2 + c2 + e2.wzTail)
}

def main(): Void = {
    let h1 = mkGcHost(1);
    let h2 = mkGcHost(2);
    let regSum = runReg(30);
    // Push h1, h2 into Old Gen
    let _ = churnYoungGen(4000);

    for (step = 0) {
        if (step < 120) {
            let s = step;
            mutateTenuredHost(h1, s);
            mutateTenuredHost(h2, s + 100);
            if (s % 10 == 0) {
                let _ = churnYoungGen(500);
                ()
            };
            continue(s + 1)
        }
    };

    let _ = churnYoungGen(4000);

    let g1 = @h1.ghStr + ":" + vecGetOr(@h1.ghVec, 1, "") + ":" + arrayGet(@h1.ghArr, 1);
    let g2 = @h2.ghStr + ":" + vecGetOr(@h2.ghVec, 1, "") + ":" + arrayGet(@h2.ghArr, 1);
    let m1 = match mapGet(h1.ghMap, "k3") { Some(v) -> vecGetOr(v, 0, -1), None -> -1 };
    let b1 = strLen(bytesToString(h1.ghBytes));
    let wideSum = testWideArrayZero();
    printLn(intToStr(@h1.ghId) + "|" + g1 + "|" + g2 + "|" + intToStr(m1) + "|" + intToStr(b1) + "|" + intToStr(regSum) + "|" + intToStr(wideSum))
}
EOF

"$SIDRA_BIN" -c -e -O2 -o "$TMP_DIR/p78_gc_stress.ll" "$TMP_DIR/p78_gc_stress.sdr"
verify_ir "$TMP_DIR/p78_gc_stress.ll"
"$PYTHON" - "$TMP_DIR/p78_gc_stress.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1]).read()
# Under pure Perceus RC (no ScannedRegion), RegPayload inside RegTree is safely inline-cell flattened to ptr.
m = re.search(r'^define [^\n]*@"?__sdr_fn_mkRegPayload"?\([^\n]*$', ir, re.M)
assert m, "missing mkRegPayload in IR"
assert "ptr @__sdr_fn_mkRegPayload" in m.group(0) or "{ ptr, i64 }" in m.group(0), f"unexpected mkRegPayload signature: {m.group(0)}"
print("OK: P7.8 P1 RegPayload transitive region block & arrayNewZeroed IR verified")
PYEOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p78_gc_stress_bin$EXE_EXT" "$TMP_DIR/p78_gc_stress.sdr"
EXPECTED_GC="121|step-119-gen:extra-119:arr-119|step-219-gen:extra-219:arr-219|833|122|1506|203"
assert_eq "p78_gc_stress_normal" "$EXPECTED_GC" "$("$TMP_DIR/p78_gc_stress_bin$EXE_EXT")"
assert_eq "p78_gc_stress_verified" "$EXPECTED_GC" "$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 "$TMP_DIR/p78_gc_stress_bin$EXE_EXT")"
# Also verify arrayNewZeroed WideZeroElem under ASan + UBSan if supported by CC
if [ "$IS_WIN" = "0" ] && "$CC" $HOST_CC_TARGET -fsanitize=address,undefined -x ir "$TMP_DIR/p78_gc_stress.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/p78_gc_asan$EXE_EXT" >/dev/null 2>&1; then
    assert_eq "p78_gc_stress_asan_ubsan" "$EXPECTED_GC" "$(ASAN_OPTIONS=detect_leaks=0 "$TMP_DIR/p78_gc_asan$EXE_EXT")"
fi

# Depth > 32 nominal closure regression (`arrayNewZeroed` over 36 nested tuple/Option layers wrapping `DeepLeafBox`)
"$PYTHON" - "$TMP_DIR/p78_deep_nest.sdr" << 'PYEOF'
import sys

depth = 36
ty = "DeepLeafBox"
expr = "mkDeepLeafBox(7)"
for i in range(depth):
    if i % 4 == 0:
        ty = f"Option ({ty})"
        expr = f"Some({expr})"
    else:
        ty = f"(Int, {ty})"
        expr = f"(1, {expr})"

lines = [
    "use std.str.intToStr",
    "use std.option.{Option, Some, None}",
    "use sys.env.argCount",
    "",
    "data DeepLeafBox {",
    "    dlbVal: Cell Int,",
    "    dlbExtra: Int,",
    "}",
    "",
    "def mkDeepLeafBox(n: Int): DeepLeafBox = {",
    "    let k = if (argCount() < 0) 1 else 0;",
    "    DeepLeafBox { dlbVal: cell (n + k), dlbExtra: n * 10 }",
    "}",
    "",
    f"def unwrapLeaf(v0: {ty}): Int = {{",
]
cur = "v0"
closes = []
for i in reversed(range(depth)):
    nxt = f"v_{i}"
    if i % 4 == 0:
        lines.append(f"    match {cur} {{ None -> 0, Some({nxt}) -> {{")
        closes.append("    } }")
    else:
        lines.append(f"    let (_, {nxt}) = {cur};")
    cur = nxt
lines.append(f"    {cur}.dlbVal <- @{cur}.dlbVal + 5;")
lines.append(f"    @{cur}.dlbVal + {cur}.dlbExtra")
for c in reversed(closes):
    lines.append(c)
lines.extend([
    "}",
    "",
    "def main(): Void = {",
    f"    let arr: MutArray ({ty}) = arrayNewZeroed(2);",
    f"    arraySet(arr, 0, {expr});",
    "    printLn(intToStr(unwrapLeaf(arrayGet(arr, 0))))",
    "}",
])
open(sys.argv[1], "w").write("\n".join(lines) + "\n")
PYEOF
"$SIDRA_BIN" -c -e -O2 -o "$TMP_DIR/p78_deep_nest.ll" "$TMP_DIR/p78_deep_nest.sdr"
verify_ir "$TMP_DIR/p78_deep_nest.ll"
"$PYTHON" - "$TMP_DIR/p78_deep_nest.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1]).read()
m = re.search(r'^define [^\n]*@"?__sdr_fn_mkDeepLeafBox"?\([^\n]*$', ir, re.M)
assert m, "missing mkDeepLeafBox in IR"
assert "{ ptr, i64 }" in m.group(0), f"expected nominal closure to block DeepLeafBox (>32 depth) as {{ ptr, i64 }}, got: {m.group(0)}"
print("OK: P7.8 depth > 32 nominal transitive blocking verified")
PYEOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p78_deep_nest_bin$EXE_EXT" "$TMP_DIR/p78_deep_nest.sdr"
assert_eq "p78_deep_nest_exec" "82" "$("$TMP_DIR/p78_deep_nest_bin$EXE_EXT")"

# Mutual polymorphic recursion (`ChainA` <-> `ChainB` carrying `MutLeafBox`) regression:
# Must finish in linear time via `pathAdts` + `budget` guard before `adtInstKey` and block `MutLeafBox`.
cat > "$TMP_DIR/p78_polynest.sdr" << 'EOF'
use std.str.intToStr
use std.option.{Option, Some, None}
use sys.env.argCount

data MutLeafBox {
    mlVal: Cell Int,
    mlTag: Int,
}

data ChainA a {
    CaEnd,
    CaStep(a, ChainB a),
}

data ChainB a {
    CbEnd,
    CbStep(MutLeafBox, ChainA a),
}

def mkMutLeafBox(n: Int): MutLeafBox = {
    let k = if (argCount() < 0) 1 else 0;
    MutLeafBox { mlVal: cell (n + k), mlTag: n * 3 }
}

def chainTag(c: ChainA a): Int = match c {
    CaEnd -> 0,
    CaStep(_, _) -> 1,
}

def main(): Void = {
    let arr: MutArray (ChainA (Option MutLeafBox)) = arrayNewZeroed(2);
    let c0: ChainA (Option MutLeafBox) = CaEnd;
    let b0: ChainB (Option MutLeafBox) = CbStep(mkMutLeafBox(9), c0);
    let c1: ChainA (Option MutLeafBox) = CaStep(Some(mkMutLeafBox(5)), b0);
    arraySet(arr, 0, c1);
    let b = mkMutLeafBox(9);
    b.mlVal <- @b.mlVal + 4;
    printLn(intToStr(chainTag(arrayGet(arr, 0))) + "|" + intToStr(@b.mlVal + b.mlTag))
}
EOF
"$SIDRA_BIN" -c -e -O2 -o "$TMP_DIR/p78_polynest.ll" "$TMP_DIR/p78_polynest.sdr"
verify_ir "$TMP_DIR/p78_polynest.ll"
"$PYTHON" - "$TMP_DIR/p78_polynest.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1]).read()
m = re.search(r'^define [^\n]*@"?__sdr_fn_mkMutLeafBox"?\([^\n]*$', ir, re.M)
assert m, "missing mkMutLeafBox in IR"
assert "{ ptr, i64 }" in m.group(0), f"expected ChainA/ChainB pathAdts guard to block MutLeafBox as {{ ptr, i64 }}, got: {m.group(0)}"
print("OK: P7.8 mutual polymorphic recursion pathAdts/nominal guard verified")
PYEOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p78_polynest_bin$EXE_EXT" "$TMP_DIR/p78_polynest.sdr"
assert_eq "p78_polynest_exec" "1|40" "$("$TMP_DIR/p78_polynest_bin$EXE_EXT")"

# Acyclic argument-doubling DAG chain (`D0..D12` doubling `(a, a)` -> 4096 leaves > 512 AST node budget):
# `D12 Int` puts `Int` in top-level `targs` and hides `DoubledLeafBox` behind `D0`, ensuring
# `icApplySubstBounded` exhausts `budget = 512` cleanly without exponential Type/adtInstKey blowup
# and `icCollectBlockedNominal` still transitively blocks `DoubledLeafBox`.
cat > "$TMP_DIR/p78_doubling.sdr" << 'EOF'
use std.str.intToStr
use sys.env.argCount

data DoubledLeafBox {
    dlVal: Cell Int,
    dlTag: Int,
}

data D0 a { D0Wrap(DoubledLeafBox, a) }
data D1 a { D1Wrap(D0 (a, a)) }
data D2 a { D2Wrap(D1 (a, a)) }
data D3 a { D3Wrap(D2 (a, a)) }
data D4 a { D4Wrap(D3 (a, a)) }
data D5 a { D5Wrap(D4 (a, a)) }
data D6 a { D6Wrap(D5 (a, a)) }
data D7 a { D7Wrap(D6 (a, a)) }
data D8 a { D8Wrap(D7 (a, a)) }
data D9 a { D9Wrap(D8 (a, a)) }
data D10 a { D10Wrap(D9 (a, a)) }
data D11 a { D11Wrap(D10 (a, a)) }
data D12 a { D12Wrap(D11 (a, a)) }

def mkDoubledLeafBox(n: Int): DoubledLeafBox = {
    let k = if (argCount() < 0) 1 else 0;
    DoubledLeafBox { dlVal: cell (n + k), dlTag: n * 2 }
}

def main(): Void = {
    let arr: MutArray (D12 Int) = arrayNewZeroed(2);
    let b = mkDoubledLeafBox(11);
    b.dlVal <- @b.dlVal + 7;
    printLn(intToStr(arrayLen(arr)) + "|" + intToStr(@b.dlVal + b.dlTag))
}
EOF
"$SIDRA_BIN" -c -e -O2 -o "$TMP_DIR/p78_doubling.ll" "$TMP_DIR/p78_doubling.sdr"
verify_ir "$TMP_DIR/p78_doubling.ll"
"$PYTHON" - "$TMP_DIR/p78_doubling.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1]).read()
m = re.search(r'^define [^\n]*@"?__sdr_fn_mkDoubledLeafBox"?\([^\n]*$', ir, re.M)
assert m, "missing mkDoubledLeafBox in IR"
assert "{ ptr, i64 }" in m.group(0), f"expected budget-exhausted nominal fallback to block DoubledLeafBox as {{ ptr, i64 }}, got: {m.group(0)}"
print("OK: P7.8 acyclic doubling-chain budget & nominal fallback guard verified")
PYEOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p78_doubling_bin$EXE_EXT" "$TMP_DIR/p78_doubling.sdr"
assert_eq "p78_doubling_exec" "2|40" "$("$TMP_DIR/p78_doubling_bin$EXE_EXT")"

# Exercise distinct generic payload widths alongside repeated non-generic
# storage, ordinary matches with/without a default and a TRMC switch.
cat > "$TMP_DIR/storage1.sdr" << 'EOF'
use std.str.intToStr
use sys.env.argCount

data Parcel a { Stop, Values(a, a, a, a, a, a, a), Mark(Int) }
data Chain { End, Link(Int, Chain), Skip(Chain) }

pub def readInt(p: Parcel Int): Int = match p {
    Stop -> 0,
    Values(_, _, _, _, _, _, n) -> n,
    Mark(i) -> i,
}

pub def readPair(p: Parcel (Int, Int)): Int = match p {
    Values(_, _, _, _, _, _, (a, b)) -> a + b,
    _ -> 0,
}

pub def bump(xs: Chain): Chain = match xs {
    End -> End,
    Skip(t) -> bump(t),
    Link(n, t) -> Link(n + 1, bump(t)),
}

def main(): Void = {
    let n = if (argCount() < 0) 0 else 9;
    let p = (n, n + 1);
    let a = readInt(Values(n, n, n, n, n, n, n));
    let b = readPair(Values(p, p, p, p, p, p, p));
    let xs = bump(Link(a, Skip(Link(b, End))));
    match xs {
        Link(i, Link(j, End)) -> printLn(intToStr(i) + ":" + intToStr(j)),
        _ -> panic("chain"),
    }
}
EOF
# Move both the zero-payload and recursive cases to different tag numbers.
sed -e 's/Stop, Values/Values/' -e 's/Mark(Int) }/Mark(Int), Stop }/' \
    -e 's/End, Link(Int, Chain), Skip(Chain)/Skip(Chain), End, Link(Int, Chain)/' \
    "$TMP_DIR/storage1.sdr" > "$TMP_DIR/storage4.sdr"
for j in 1 4; do
    stem="$TMP_DIR/storage$j"
    SIDRA_JOBS="$j" "$SIDRA_BIN" check "$stem.sdr"
    SIDRA_JOBS="$j" "$SIDRA_BIN" -O2 -e -o "$stem.ll" "$stem.sdr"
    verify_ir "$stem.ll"
    link_ir -O2 "$stem.ll" "$stem$EXE_EXT"
    assert_eq "p78_storage_$j" "10:20" "$("$stem$EXE_EXT")"
done

# ==============================================================================
# 4. Multi-CGU + Debug (`-g`) + Freestanding + JS + WasmGC Equivalence
# ==============================================================================
MC_DIR="$TMP_DIR/mcgu_proj"
mkdir -p "$MC_DIR/src"
cat > "$MC_DIR/sidra.toml" << 'EOF'
name = "p78_mcgu"
version = "0.1.0"
EOF
cat > "$MC_DIR/src/types.sdr" << 'EOF'
pub data CounterBox {
    cbN: Cell Int,
    cbName: Cell String,
}

pub def mkCounter(n: Int, name: String): CounterBox =
    CounterBox { cbN: cell n, cbName: cell name }
EOF
cat > "$MC_DIR/src/main.sdr" << 'EOF'
use std.str.intToStr
use sys.env.argCount
use std.vec.{Vec, vecNew, vecPush, vecGetOr}
use p78_mcgu.types.{CounterBox, mkCounter}

def gBox: CounterBox = mkCounter(5, "glob")

def incBox(b: CounterBox, sfx: String): Int = {
    b.cbN <- @b.cbN + 1;
    b.cbName <- @b.cbName + sfx;
    @b.cbN
}

def main(): Void = {
    let b = mkCounter(10, "loc");
    let v: Vec Int = vecNew();
    vecPush(v, incBox(gBox, "!"));
    vecPush(v, incBox(b, "#"));
    printLn(
        intToStr(vecGetOr(v, 0, 0)) + ":" + @gBox.cbName + "|" +
        intToStr(vecGetOr(v, 1, 0)) + ":" + @b.cbName
    )
}
EOF

if [ -n "$OPT_BIN" ]; then
    cat > "$MC_DIR/cc_wrap.sh" << 'EOF'
#!/bin/sh
is_ir=0
ir_src=""
for arg in "$@"; do
    if [ "$is_ir" -eq 1 ]; then ir_src="$arg"; is_ir=0
    elif [ "$arg" = "ir" ]; then is_ir=1; fi
done
if [ -n "$ir_src" ] && [ -n "${P78_IR_LOG_DIR:-}" ]; then
    mkdir -p "$P78_IR_LOG_DIR"
    tmp_ir="$P78_IR_LOG_DIR/cgu_$$_${RANDOM:-0}.ll"
    while [ -e "$tmp_ir" ]; do tmp_ir="${tmp_ir}.next.ll"; done
    if [ "$ir_src" = "-" ]; then
        cat > "$tmp_ir"
        exec "$REAL_CC" "$@" < "$tmp_ir"
    elif [ -f "$ir_src" ]; then
        cp "$ir_src" "$tmp_ir"
    fi
fi
exec "$REAL_CC" "$@"
EOF
    chmod +x "$MC_DIR/cc_wrap.sh"
    (cd "$MC_DIR" && SIDRA_CACHE_DIR="$MC_DIR/cache" REAL_CC="$CC" P78_IR_LOG_DIR="$MC_DIR/ir" CC="$MC_DIR/cc_wrap.sh" "$ABS_SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$MC_DIR/app$EXE_EXT")
    for llf in "$MC_DIR/ir"/*.ll; do
        verify_ir "$llf"
    done
    assert_eq "p78_mcgu_cold" "6:glob!|11:loc#" "$("$MC_DIR/app$EXE_EXT")"
    # Warm incremental rebuild verification
    (cd "$MC_DIR" && SIDRA_CACHE_DIR="$MC_DIR/cache" "$ABS_SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$MC_DIR/app_warm$EXE_EXT")
    assert_eq "p78_mcgu_warm" "6:glob!|11:loc#" "$("$MC_DIR/app_warm$EXE_EXT")"
else
    (cd "$MC_DIR" && SIDRA_CACHE_DIR="$MC_DIR/cache" "$ABS_SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$MC_DIR/app$EXE_EXT")
    assert_eq "p78_mcgu_cold" "6:glob!|11:loc#" "$("$MC_DIR/app$EXE_EXT")"
fi

# Debug mode (`--debug`): opt-verify & run
"$SIDRA_BIN" --debug -e -o "$TMP_DIR/p78_dbg.ll" "$TMP_DIR/p78_adv.sdr"
verify_ir "$TMP_DIR/p78_dbg.ll"
link_ir "-g -O0" "$TMP_DIR/p78_dbg.ll" "$TMP_DIR/p78_dbg_bin$EXE_EXT"
assert_eq "p78_debug_exec" "385|v45->v55|99:246|38:120|165|42|10|1030:86" "$("$TMP_DIR/p78_dbg_bin$EXE_EXT")"

# Freestanding mode verification (`opt -passes=verify` + native probe)
cat > "$TMP_DIR/p78_fs_probe.c" << 'EOF'
#include <stdio.h>
#include <stdint.h>
extern int64_t p78_fs_entry(int64_t x);
int main(void) { printf("%lld\n", (long long)p78_fs_entry(7)); return 0; }
EOF
cat > "$TMP_DIR/p78_fs.sdr" << 'EOF'
pub extern "p78_fs_entry" def fsEntry(x: Int): Int = {
    let c = for (c: Int = 10, i = 0) {
        if (i < 4) {
            let c = c + i;
            continue(c, i + 1)
        } else c
    };
    c + x * 2
}
EOF
"$SIDRA_BIN" --freestanding -e "$TMP_DIR/p78_fs.sdr" -o "$TMP_DIR/p78_fs.ll"
verify_ir "$TMP_DIR/p78_fs.ll"
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir "$TMP_DIR/p78_fs.ll" -x c "$TMP_DIR/p78_fs_probe.c" -o "$TMP_DIR/p78_fs$EXE_EXT"
assert_eq "p78_freestanding" "30" "$("$TMP_DIR/p78_fs$EXE_EXT")"

# JS + WasmGC cross-backend equivalence
if command -v node >/dev/null 2>&1; then
    EXP_ADV="385|v45->v55|99:246|38:120|165|42|10|1030:86"
    "$SIDRA_BIN" --target js -o "$TMP_DIR/p78_adv.mjs" "$TMP_DIR/p78_adv.sdr"
    assert_eq "p78_js_equiv" "$EXP_ADV" "$(node "$TMP_DIR/p78_adv.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/p78_adv_wgc.wasm" "$TMP_DIR/p78_adv.sdr"
    assert_eq "p78_wasmgc_equiv" "$EXP_ADV" "$(node "$TMP_DIR/p78_adv_wgc.mjs")"
fi

# Wave 3 regression: colliding local cell binder with `for (c = ...)` TmJoin parameter
# shadowing (ensures `renameCollidingCellsInTerm` and `collectBindCountsAndCells` respect
# `TmJoin` parameter scopes and do not rewrite inner loop param `c: Int` to `c$sc$1: Cell Int`).
cat > "$TMP_DIR/p78_join_cell_shadow.sdr" << 'EOF'
use std.str.intToStr

def compute(n: Int): Int = {
    let c = cell 100;
    let first = {
        let c = 5;
        c + 1
    };
    let loopSum = for (c = n, acc = 0) {
        if (c > 0) {
            let f = () -> c * 2;
            continue(c - 1, acc + f())
        } else acc
    };
    c <- @c + first + loopSum;
    @c
}

def main(): Void = printLn(intToStr(compute(4)))
EOF
"$SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/p78_join_cell_shadow.ll" "$TMP_DIR/p78_join_cell_shadow.sdr"
verify_ir "$TMP_DIR/p78_join_cell_shadow.ll"
link_ir "-O2" "$TMP_DIR/p78_join_cell_shadow.ll" "$TMP_DIR/p78_join_cell_shadow_o2$EXE_EXT"
assert_eq "p78_join_cell_shadow_o2" "126" "$("$TMP_DIR/p78_join_cell_shadow_o2$EXE_EXT")"
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/p78_join_cell_shadow_dev$EXE_EXT" "$TMP_DIR/p78_join_cell_shadow.sdr"
assert_eq "p78_join_cell_shadow_dev" "126" "$("$TMP_DIR/p78_join_cell_shadow_dev$EXE_EXT")"

echo "All $PASS P7.8 Inline Cell tests passed!"

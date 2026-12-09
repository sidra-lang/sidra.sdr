#!/bin/sh
# Regression & adversarial semantics suite for P8.1 Core IR Stream Fusion & Deforestation
set -eu

CC="${CC:-clang}"
SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
ABS_SIDRA_BIN="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
if [ -f "$SIDRA_RUNTIME" ]; then
    SIDRA_RUNTIME="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
fi
EXE_EXT="${EXE_EXT:-}"
export SIDRA_RUNTIME

PYTHON="${PYTHON:-}"
if [ -z "$PYTHON" ]; then
    if command -v python3 >/dev/null 2>&1 && python3 --version >/dev/null 2>&1; then
        PYTHON="python3"
    else
        PYTHON="python"
    fi
fi

OPT_BIN=""
if command -v opt >/dev/null 2>&1; then OPT_BIN="opt"
elif [ -x /opt/homebrew/Cellar/llvm@20/20.1.8/bin/opt ]; then OPT_BIN="/opt/homebrew/Cellar/llvm@20/20.1.8/bin/opt"
elif [ -x /opt/homebrew/opt/llvm@20/bin/opt ]; then OPT_BIN="/opt/homebrew/opt/llvm@20/bin/opt"
elif [ -x /usr/local/opt/llvm@20/bin/opt ]; then OPT_BIN="/usr/local/opt/llvm@20/bin/opt"
fi

UNAME_S="$(uname -s)"
UNAME_M="$(uname -m)"
IS_WIN=0
HOST_CC_TARGET=""
HOST_CC_LIBS=""
HOST_CC_PTHREAD="-pthread"
if [ "${OS:-}" = "Windows_NT" ] || case "$UNAME_S" in MINGW*|MSYS*|CYGWIN*) true ;; *) false ;; esac; then
    IS_WIN=1
    HOST_CC_LIBS="-lws2_32 -lbcrypt -Wl,/STACK:16777216"
    HOST_CC_PTHREAD=""
    EXE_EXT="${EXE_EXT:-.exe}"
elif [ "$UNAME_S" = "Darwin" ]; then
    export MACOSX_DEPLOYMENT_TARGET=14.0
    case "$UNAME_M" in
        arm64|aarch64) HOST_CC_TARGET="-target arm64-apple-macosx14.0" ;;
        x86_64|amd64)  HOST_CC_TARGET="-target x86_64-apple-macosx14.0" ;;
    esac
else
    HOST_CC_LIBS="-lm -ldl"
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_p8_1_tests.XXXXXX")"
if [ "$IS_WIN" = "1" ] && command -v cygpath >/dev/null 2>&1; then
    TMP_DIR="$(cygpath -m "$TMP_DIR")"
fi
trap 'rm -rf "$TMP_DIR"' EXIT

# ---------------------------------------------------------------------------
# 1. Adversarial Semantic Red-Line Tests (MUST NOT mis-fuse!)
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/adversarial.sdr" << 'EOF'
use std.control.{Foldable, forEach, foldl, any, all}
use std.list.{listMap, listFilter, listLen, listRev}
use std.vec.{Vec, vecNew, vecPush, vecSet, vecLen, vecGetOr, vecToList}
use std.map.{Map, mapNew, mapInsert, mapRemove, mapClear, mapLen, mapKeys}
use std.str.intToStr

// Local shadowing of `listMap` / `forEach` must NOT be confused with `std.list.listMap` / `std.control.forEach`
def customShadowListMap(xs: List Int, f: Int -> Int): List Int = Cons(999, xs)

def testImpureMapOrder(): String = {
    let log = cell "";
    let xs = [1, 2, 3];
    let ys = std.list.listMap(xs, x -> {
        log <- @log + "f:" + intToStr(x) + "|";
        x * 2
    });
    forEach(ys, y -> log <- @log + "g:" + intToStr(y) + "|");
    @log
}

def testVecPushSnapshot(): String = {
    let v: Vec Int = vecNew();
    vecPush(v, 10);
    vecPush(v, 20);
    vecPush(v, 30);
    let seen = cell "";
    forEach(vecToList(v), x -> {
        seen <- @seen + intToStr(x) + ",";
        vecPush(v, x + 1)
    });
    @seen + "len=" + intToStr(vecLen(v))
}

def testVecSetSnapshot(): String = {
    let v: Vec Int = vecNew();
    vecPush(v, 10);
    vecPush(v, 20);
    vecPush(v, 30);
    let seen = cell "";
    forEach(vecToList(v), x -> {
        seen <- @seen + intToStr(x) + ",";
        vecSet(v, 1, 999)
    });
    @seen + "v1=" + intToStr(vecGetOr(v, 1, -1))
}

def testMapMutSnapshot(): String = {
    let m: Map String Int = mapNew();
    mapInsert(m, "a", 1);
    mapInsert(m, "b", 2);
    mapInsert(m, "c", 3);
    let cnt = cell 0;
    forEach(vecToList(mapKeys(m)), k -> {
        let _ = mapRemove(m, k);
        cnt <- @cnt + 1
    });
    "cnt=" + intToStr(@cnt) + ",left=" + intToStr(mapLen(m))
}

def testMultiConsumer(): String = {
    let xs = [1, 2, 3];
    let ys = std.list.listMap(xs, x -> x * 10);
    let n = listLen(ys);
    let s = foldl(ys, 0, (a, b) -> a + b);
    let h = match ys { Cons(v, _) -> v, Nil -> -1 };
    intToStr(n) + ":" + intToStr(s) + ":" + intToStr(h)
}

def testShadowing(): String = {
    let xs = [1, 2];
    let listMap = (ls: List Int, f: Int -> Int) -> Cons(999, ls);
    let forEach = (ls: List Int, f: Int -> Void) -> ();
    let a = listMap(xs, x -> x + 1);
    forEach(a, x -> ());
    let b = customShadowListMap(xs, x -> x + 1);
    let ha = match a { Cons(v, _) -> v, Nil -> -1 };
    let hb = match b { Cons(v, _) -> v, Nil -> -1 };
    intToStr(ha) + ":" + intToStr(hb)
}

def testAnfMutBarrier(): String = {
    let v: Vec Int = vecNew();
    vecPush(v, 1);
    vecPush(v, 2);
    let ys = vecToList(v);
    vecPush(v, 99);
    let sum = cell 0;
    forEach(ys, x -> sum <- @sum + x);
    intToStr(@sum)
}

def testClosureShadowCapture(): String = {
    let k = 10;
    let f = (x: Int) -> x + k;
    let k = 20;
    let sum = cell 0;
    forEach(std.list.listMap([1, 2], f), y -> sum <- @sum + y);
    intToStr(@sum)
}

def testListRevOrder(): String = {
    let out = cell "";
    forEach(listRev([1, 2, 3]), x -> out <- @out + intToStr(x));
    @out
}

def mutB(v: Vec Int, n: Int): Int =
    if (n <= 0) 0 else mutA(v, n - 1)

def mutA(v: Vec Int, n: Int): Int = {
    let r = if (n <= 0) 0 else mutB(v, n - 1);
    vecPush(v, 999);
    r + 1
}

def testArgEvalOrderAndSnap(): String = {
    let log = cell "";
    let v1: Vec Int = vecNew();
    vecPush(v1, 1);
    vecPush(v1, 2);
    let getVec1 = () -> { log <- @log + "src|"; v1 };
    let getInit1 = () -> { log <- @log + "init|"; 10 };
    let getCb1 = () -> { log <- @log + "cb|"; (a: Int, x: Int) -> a + x };
    let s1 = foldl(vecToList(getVec1()), getInit1(), getCb1());
    let s2 = cell 0;
    let getVec2 = () -> { log <- @log + "v2|"; v1 };
    let getCb2 = () -> { log <- @log + "cb2|"; (x: Int) -> s2 <- @s2 + x };
    forEach(vecToList(getVec2()), getCb2());

    let vSnap: Vec Int = vecNew();
    vecPush(vSnap, 1);
    vecPush(vSnap, 2);
    vecPush(vSnap, 3);
    let s3 = foldl(vecToList(vSnap), { vecPush(vSnap, 99); 0 }, (a, x) -> a + x);

    let mSnap1: Map Int Int = mapNew();
    mapInsert(mSnap1, 1, 1);
    mapInsert(mSnap1, 2, 2);
    mapInsert(mSnap1, 3, 3);
    let s4 = foldl(vecToList(mapKeys(mSnap1)), { mapInsert(mSnap1, 99, 99); 0 }, (a, k) -> a + k);

    let mSnap2: Map Int Int = mapNew();
    mapInsert(mSnap2, 1, 1);
    mapInsert(mSnap2, 2, 2);
    mapInsert(mSnap2, 3, 3);
    let s5 = foldl(mapKeys(mSnap2), { mapInsert(mSnap2, 99, 99); 0 }, (a, k) -> a + k);

    @log + intToStr(s1) + ":" + intToStr(@s2) + ":" + intToStr(s3) + ":" + intToStr(s4) + ":" + intToStr(s5)
}

def testAnfShadowAndEffectCls(): String = {
    let xs = [1, 2, 3];
    let tmp = std.list.listMap(xs, x -> x * 10);
    let xs = [100, 200];
    let s1 = cell 0;
    forEach(tmp, y -> s1 <- @s1 + y);

    let v: Vec Int = vecNew();
    vecPush(v, 1);
    vecPush(v, 2);
    let snap = vecToList(v);
    let fnCell = { vecPush(v, 50); (z: Int) -> z };
    let s2 = foldl(snap, fnCell(0), (a, x) -> a + x);
    intToStr(@s1) + ":" + intToStr(s2) + ":lenxs=" + intToStr(listLen(xs))
}

def testMapClearAndMutualRec(): String = {
    let m1: Map Int Int = mapNew();
    mapInsert(m1, 1, 10);
    mapInsert(m1, 2, 20);
    mapInsert(m1, 3, 30);
    let c1 = cell 0;
    forEach(mapKeys(m1), k -> {
        let _ = k;
        c1 <- @c1 + 1;
        mapClear(m1)
    });

    let m2: Map Int Int = mapNew();
    mapInsert(m2, 1, 10);
    mapInsert(m2, 2, 20);
    mapInsert(m2, 3, 30);
    let c2 = cell 0;
    forEach(vecToList(mapKeys(m2)), k -> {
        let _ = k;
        c2 <- @c2 + 1;
        mapClear(m2)
    });

    let va: Vec Int = vecNew();
    vecPush(va, 1);
    vecPush(va, 2);
    let seenA = cell 0;
    forEach(vecToList(va), x -> {
        let _ = mutA(va, 2);
        seenA <- @seenA + x
    });

    let vb: Vec Int = vecNew();
    vecPush(vb, 10);
    vecPush(vb, 20);
    let seenB = cell 0;
    forEach(vecToList(vb), x -> {
        let _ = mutB(vb, 2);
        seenB <- @seenB + x
    });

    intToStr(@c1) + ":" + intToStr(mapLen(m1))
        + ":" + intToStr(@c2) + ":" + intToStr(mapLen(m2))
        + ":" + intToStr(@seenA) + ":" + intToStr(@seenB)
}

def main(): Void = {
    printLn(testImpureMapOrder());
    printLn(testVecPushSnapshot());
    printLn(testVecSetSnapshot());
    printLn(testMapMutSnapshot());
    printLn(testMultiConsumer());
    printLn(testShadowing());
    printLn(testAnfMutBarrier());
    printLn(testClosureShadowCapture());
    printLn(testListRevOrder());
    printLn(testArgEvalOrderAndSnap());
    printLn(testAnfShadowAndEffectCls());
    printLn(testMapClearAndMutualRec())
}
EOF

"$ABS_SIDRA_BIN" -O2 -o "$TMP_DIR/adversarial$EXE_EXT" "$TMP_DIR/adversarial.sdr"
ADV_OUT="$("$TMP_DIR/adversarial$EXE_EXT")"
ADV_EXP="f:1|f:2|f:3|g:2|g:4|g:6|
10,20,30,len=6
10,20,30,v1=999
cnt=3,left=0
3:60:10
999:999
3
23
321
src|init|cb|v2|cb2|13:3:6:6:6
60:3:lenxs=2
3:0:3:0:3:30"
if [ "$ADV_OUT" != "$ADV_EXP" ]; then
    echo "FAIL [p8_1_adversarial_native]: expected:" >&2
    printf '%s\n' "$ADV_EXP" >&2
    echo "got:" >&2
    printf '%s\n' "$ADV_OUT" >&2
    exit 1
fi
echo "PASS [p8_1_adversarial_native]: all red-line non-fusion & snapshot tests passed"

# ---------------------------------------------------------------------------
# 1b. Panic-before-consumer adversarial tests (div-by-zero, bounds, explicit panic)
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/panic_div.sdr" << 'EOF'
use std.control.{Foldable, forEach}
use std.list.listMap
use std.str.intToStr

def main(): Void = {
    let xs = [1, 2, 0];
    forEach(listMap(xs, x -> 10 / x), y -> printLn("G:" + intToStr(y)))
}
EOF
"$ABS_SIDRA_BIN" -O2 -o "$TMP_DIR/panic_div$EXE_EXT" "$TMP_DIR/panic_div.sdr"
PANIC_DIV_OUT="$("$TMP_DIR/panic_div$EXE_EXT" 2>&1 || true)"
if "$TMP_DIR/panic_div$EXE_EXT" >/dev/null 2>&1; then
    echo "FAIL [p8_1_panic_div]: expected division by zero to trap" >&2
    exit 1
fi
if printf '%s\n' "$PANIC_DIV_OUT" | grep -q "G:"; then
    echo "FAIL [p8_1_panic_div]: consumer side effect ran before producer panic! out=$PANIC_DIV_OUT" >&2
    exit 1
fi
echo "PASS [p8_1_panic_div]: consumer never executed before div-by-zero panic"

cat > "$TMP_DIR/panic_bounds.sdr" << 'EOF'
use std.control.{Foldable, forEach}
use std.list.listMap
use std.str.intToStr

def main(): Void = {
    let arr = arrayNewZeroed(2);
    arraySet(arr, 0, 10);
    arraySet(arr, 1, 20);
    forEach(listMap([0, 1, 5], i -> arrayGet(arr, i)), y -> printLn("G:" + intToStr(y)))
}
EOF
"$ABS_SIDRA_BIN" -O2 -o "$TMP_DIR/panic_bounds$EXE_EXT" "$TMP_DIR/panic_bounds.sdr"
PANIC_BND_OUT="$("$TMP_DIR/panic_bounds$EXE_EXT" 2>&1 || true)"
if "$TMP_DIR/panic_bounds$EXE_EXT" >/dev/null 2>&1; then
    echo "FAIL [p8_1_panic_bounds]: expected out-of-bounds arrayGet to trap" >&2
    exit 1
fi
if printf '%s\n' "$PANIC_BND_OUT" | grep -q "G:"; then
    echo "FAIL [p8_1_panic_bounds]: consumer side effect ran before bounds panic! out=$PANIC_BND_OUT" >&2
    exit 1
fi
echo "PASS [p8_1_panic_bounds]: consumer never executed before bounds panic"

cat > "$TMP_DIR/panic_explicit.sdr" << 'EOF'
use std.control.{Foldable, forEach}
use std.list.listMap
use std.str.intToStr

def main(): Void = {
    forEach(listMap([1, 2, 3], x -> if (x == 2) panic("boom") else x), y -> printLn("G:" + intToStr(y)))
}
EOF
"$ABS_SIDRA_BIN" -O2 -o "$TMP_DIR/panic_explicit$EXE_EXT" "$TMP_DIR/panic_explicit.sdr"
PANIC_EXP_OUT="$("$TMP_DIR/panic_explicit$EXE_EXT" 2>&1 || true)"
if "$TMP_DIR/panic_explicit$EXE_EXT" >/dev/null 2>&1; then
    echo "FAIL [p8_1_panic_explicit]: expected explicit panic to trap" >&2
    exit 1
fi
if printf '%s\n' "$PANIC_EXP_OUT" | grep -q "G:"; then
    echo "FAIL [p8_1_panic_explicit]: consumer side effect ran before explicit panic! out=$PANIC_EXP_OUT" >&2
    exit 1
fi
echo "PASS [p8_1_panic_explicit]: consumer never executed before explicit panic"

# ---------------------------------------------------------------------------
# 2. Fusion Showcase, Zero Intermediate Allocation, LLVM IR & Core Verification
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/fusion_ok.sdr" << 'EOF'
use std.control.{Foldable, forEach, foldl, any, all, findMap}
use std.list.{listMap, listFilter, listLen, listRev}
use std.vec.{Vec, vecNew, vecPush, vecLen, vecToList}
use std.map.{Map, mapNew, mapInsert, mapKeys, mapValues}
use std.option.{Option, Some, None}
use std.str.intToStr
use sys.gc.{trim as gcTrim, heapLiveBytes as gcHeapLiveBytes}

def buildList(n: Int): List Int = {
    let i = cell (n - 1);
    let acc = cell Nil;
    while (@i >= 0) {
        acc <- Cons(@i, @acc);
        i <- @i - 1
    };
    @acc
}

def testMapKeysPushOut(): Int = {
    let m: Map Int Int = mapNew();
    mapInsert(m, 10, 1);
    mapInsert(m, 20, 2);
    let out: Vec Int = vecNew();
    forEach(mapKeys(m), k -> vecPush(out, k));
    vecLen(out)
}

def testMapKeysForEach(): Int = {
    let m: Map Int Int = mapNew();
    mapInsert(m, 10, 1);
    mapInsert(m, 20, 2);
    mapInsert(m, 30, 3);
    let sum = cell 0;
    forEach(vecToList(mapKeys(m)), k -> sum <- @sum + k);
    @sum
}

def testPureMapEffectForEach(xs: List Int): Int = {
    let acc = cell 0;
    forEach(listMap(xs, x -> x * 3 + 1), y -> acc <- @acc + y);
    @acc
}

def testMapMapSum(xs: List Int): Int = {
    let ys = listMap(listMap(xs, x -> x + 1), y -> y * 2);
    foldl(ys, 0, (a, b) -> a + b)
}

def testLenFilter(xs: List Int): Int =
    listLen(listFilter(xs, x -> (x & 1) == 0))

def testLenMap(xs: List Int): Int =
    listLen(listMap(xs, x -> intToStr(x)))

def testFoldFilterMapEffect(xs: List Int): Int = {
    let ticks = cell 0;
    let res = foldl(listFilter(listMap(xs, x -> x + 1), y -> y > 2), 0, (acc, z) -> {
        ticks <- @ticks + 1;
        acc + z
    });
    res * 100 + @ticks
}

def testAnyAllFindMap(xs: List Int): String = {
    let a1 = any(listMap(xs, x -> x * 2), y -> y == 6);
    let a2 = all(listFilter(xs, x -> x > 1), y -> y >= 2);
    let fm = findMap(listMap(xs, x -> x + 10), y -> if (y == 13) Some(y) else None);
    let fv = match fm { Some(v) -> v, None -> -1 };
    (if (a1) "1" else "0") + ":" + (if (a2) "1" else "0") + ":" + intToStr(fv)
}

def testAnfSingleUse(xs: List Int): Int = {
    let tmp = listMap(xs, x -> x * 5);
    let sum = cell 0;
    forEach(tmp, y -> sum <- @sum + y);
    @sum
}

def testVecMapFilter(): String = {
    let v: Vec Int = vecNew();
    vecPush(v, 1);
    vecPush(v, 2);
    vecPush(v, 3);
    vecPush(v, 4);
    let ms = foldl(listMap(vecToList(v), x -> x * 10), 0, (a, b) -> a + b);
    let fs = foldl(listFilter(vecToList(v), x -> x >= 3), 0, (a, b) -> a + b);
    intToStr(ms) + ":" + intToStr(fs)
}

def makeMappedList(xs: List Int): List Int =
    listMap(listMap(xs, x -> x + 1), y -> y * 10)

def testListPipeReturn(xs: List Int): String = {
    let ys = makeMappedList(xs);
    let n = listLen(listRev(ys));
    let has40 = any(listRev(ys), x -> x == 40);
    let headVal = match ys { Cons(v, _) -> v, Nil -> -1 };
    intToStr(n) + ":" + (if (has40) "1" else "0") + ":" + intToStr(headVal)
}

def testZeroAllocPipeline(): String = {
    let xs = buildList(200);
    let m: Map Int Int = mapNew();
    let j = cell 0;
    while (@j < 50) {
        mapInsert(m, @j, @j * 2);
        j <- @j + 1
    };
    gcTrim();
    let liveBefore = gcHeapLiveBytes();
    let total = cell 0;
    let r = cell 0;
    while (@r < 200) {
        let s1 = foldl(listFilter(listMap(xs, x -> x + 1), y -> (y & 1) == 0), 0, (a, b) -> a + b);
        let s2 = listLen(listFilter(xs, x -> x < 100));
        let s3 = cell 0;
        forEach(vecToList(mapKeys(m)), k -> s3 <- @s3 + k);
        total <- @total + s1 + s2 + @s3;
        r <- @r + 1
    };
    let liveAfter = gcHeapLiveBytes();
    let delta = liveAfter - liveBefore;
    let zeroGrowth = if (delta >= 0 && delta < 4096) "zero_alloc" else "grew:" + intToStr(delta);
    intToStr(@total) + ":" + zeroGrowth
}

def main(): Void = {
    let xs = [1, 2, 3, 4];
    printLn(intToStr(testMapKeysForEach()));
    printLn(intToStr(testMapKeysPushOut()));
    printLn(intToStr(testPureMapEffectForEach(xs)));
    printLn(intToStr(testMapMapSum(xs)));
    printLn(intToStr(testLenFilter(xs)));
    printLn(intToStr(testLenMap(xs)));
    printLn(intToStr(testFoldFilterMapEffect(xs)));
    printLn(testAnyAllFindMap(xs));
    printLn(intToStr(testAnfSingleUse(xs)));
    printLn(testVecMapFilter());
    printLn(testListPipeReturn(xs));
    printLn(testZeroAllocPipeline())
}
EOF

FUSION_STATS_OUT="$(SIDRA_FUSION_STATS=1 "$ABS_SIDRA_BIN" -O2 -e -o "$TMP_DIR/fusion_ok.ll" "$TMP_DIR/fusion_ok.sdr" 2>&1)"
if ! printf '%s\n' "$FUSION_STATS_OUT" | grep -q '\[sidra-fusion\]'; then
    echo "FAIL [p8_1_fusion_stats]: expected [sidra-fusion] stats output, got: $FUSION_STATS_OUT" >&2
    exit 1
fi
"$PYTHON" - "$FUSION_STATS_OUT" "$TMP_DIR/fusion_ok.ll" << 'PYEOF'
import re, sys

stats_txt = sys.argv[1]
ll_txt = open(sys.argv[2], encoding="utf-8").read()

m = re.search(r"\[sidra-fusion\]\s+(.*)", stats_txt)
assert m, f"missing [sidra-fusion] line in: {stats_txt}"
kv = dict(item.split("=", 1) for item in m.group(1).split())
for k in ["vec_to_list", "map_iter", "list_map", "list_filter", "list_len", "foldl", "any_all", "find_map", "list_rev", "anf_let"]:
    assert int(kv.get(k, 0)) > 0, f"expected {k} > 0, got {kv}"

# Check that dead intermediate stdlib calls do not remain in fused showcase functions!
for fn_name in ["testMapKeysForEach", "testMapKeysPushOut", "testPureMapEffectForEach", "testLenFilter", "testFoldFilterMapEffect", "makeMappedList", "testZeroAllocPipeline"]:
    fn_m = re.search(rf"define [^\n]*@{re.escape(fn_name)}\b.*?\n\}}", ll_txt, flags=re.S)
    assert fn_m, f"missing {fn_name} in emitted LLVM IR"
    fn_ir = fn_m.group(0)
    assert "vecToList" not in fn_ir, f"{fn_name} still calls vecToList!"
    assert "mapKeys" not in fn_ir, f"{fn_name} still calls mapKeys!"
    assert "listMap" not in fn_ir, f"{fn_name} still calls listMap!"
    assert "listFilter" not in fn_ir, f"{fn_name} still calls listFilter!"

print(f"PASS [p8_1_ir_fusion_verified]: {m.group(1)}")
PYEOF

"$ABS_SIDRA_BIN" -O2 --dump-core "$TMP_DIR/fusion_ok.sdrcore" -o "$TMP_DIR/fusion_ok$EXE_EXT" "$TMP_DIR/fusion_ok.sdr"
FOK_OUT="$("$TMP_DIR/fusion_ok$EXE_EXT")"
FOK_EXP="60
2
34
28
2
4
1203
1:1:13
50
100:7
4:1:20
2285000:zero_alloc"
if [ "$FOK_OUT" != "$FOK_EXP" ]; then
    echo "FAIL [p8_1_fusion_ok_native]: expected:" >&2
    printf '%s\n' "$FOK_EXP" >&2
    echo "got:" >&2
    printf '%s\n' "$FOK_OUT" >&2
    exit 1
fi
echo "PASS [p8_1_fusion_ok_native]: all fused pipeline results match"

if [ -x "./formal/.lake/build/bin/sidra-check" ]; then
    ./formal/.lake/build/bin/sidra-check "$TMP_DIR/fusion_ok.sdrcore"
    ./formal/.lake/build/bin/sidra-check "$TMP_DIR/adversarial.sdrcore" 2>/dev/null || {
        "$ABS_SIDRA_BIN" -O2 --dump-core "$TMP_DIR/adversarial.sdrcore" -o "$TMP_DIR/adversarial_chk$EXE_EXT" "$TMP_DIR/adversarial.sdr"
        ./formal/.lake/build/bin/sidra-check "$TMP_DIR/adversarial.sdrcore"
    }
    echo "PASS [p8_1_lean4_core_check]: Lean 4 sidra-check verified fused & adversarial Core IR"
fi

# ---------------------------------------------------------------------------
# 3. Cross-Backend Consistency (Native == JS == WasmGC)
# ---------------------------------------------------------------------------
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" -O2 --target js -o "$TMP_DIR/fusion_ok.mjs" "$TMP_DIR/fusion_ok.sdr"
    FOK_JS="$(node "$TMP_DIR/fusion_ok.mjs")"
    if [ "$FOK_JS" != "$FOK_EXP" ]; then
        echo "FAIL [p8_1_fusion_ok_js]: mismatch vs native" >&2
        exit 1
    fi
    "$ABS_SIDRA_BIN" -O2 --target wasm-gc -o "$TMP_DIR/fusion_ok_wgc.wasm" "$TMP_DIR/fusion_ok.sdr"
    FOK_WGC="$(node "$TMP_DIR/fusion_ok_wgc.mjs")"
    if [ "$FOK_WGC" != "$FOK_EXP" ]; then
        echo "FAIL [p8_1_fusion_ok_wasmgc]: mismatch vs native" >&2
        exit 1
    fi
    "$ABS_SIDRA_BIN" -O2 --target js -o "$TMP_DIR/adversarial.mjs" "$TMP_DIR/adversarial.sdr"
    ADV_JS="$(node "$TMP_DIR/adversarial.mjs")"
    if [ "$ADV_JS" != "$ADV_EXP" ]; then
        echo "FAIL [p8_1_adversarial_js]: mismatch vs native" >&2
        exit 1
    fi
    "$ABS_SIDRA_BIN" -O2 --target wasm-gc -o "$TMP_DIR/adversarial_wgc.wasm" "$TMP_DIR/adversarial.sdr"
    ADV_WGC="$(node "$TMP_DIR/adversarial_wgc.mjs")"
    if [ "$ADV_WGC" != "$ADV_EXP" ]; then
        echo "FAIL [p8_1_adversarial_wasmgc]: mismatch vs native" >&2
        exit 1
    fi
    echo "PASS [p8_1_cross_backend_parity]: Native == JS == WasmGC verified"
fi

# ---------------------------------------------------------------------------
# 4. `$fus$` / `$gs$region$` / C `extLink` Symbol Collision Avoidance Regression
# ---------------------------------------------------------------------------
mkdir -p "$TMP_DIR/ext_clash"
cat > "$TMP_DIR/ext_clash/probe.sdr" << 'EOF'
use std.list.{listMap, listFilter, listLen}
use std.str.intToStr

def sample(xs: List Int): List Int =
    listFilter(listMap(xs, x -> x + 1), x -> x > 1)

extern "ordinaryRegion" def externalValue(): Int

def main(): Void =
    printLn(intToStr(listLen(sample([1, 2, 3])) + externalValue()))
EOF
"$ABS_SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/ext_clash/probe.ll" "$TMP_DIR/ext_clash/probe.sdr"
CLASH_SYMS="$("$PYTHON" - "$TMP_DIR/ext_clash/probe.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
m_fus = re.search(r'^define [^\n]*@"(sample\$fus\$[0-9]+)"\(', ir, re.M)
m_reg = re.search(r'^define [^\n]*@"(\$gs\$region\$[0-9]+\$sample\$fus\$[0-9]+)"\(', ir, re.M)
assert m_fus, "expected synthesized sample$fus helper in probed IR"
assert m_reg, "expected region specialization of sample$fus helper in probed IR"
print(f"{m_fus.group(1)} {m_reg.group(1)}")
PYEOF
)"
for CLASH_SYM in $CLASH_SYMS; do
    CASE_TAG="$(printf '%s' "$CLASH_SYM" | tr '$' '_')"
    "$PYTHON" - "$TMP_DIR/ext_clash/probe.sdr" "$TMP_DIR/ext_clash/${CASE_TAG}.sdr" "$TMP_DIR/ext_clash/${CASE_TAG}.c" "$CLASH_SYM" << 'PYEOF'
import sys
src_path, out_sdr, out_c, link_name = sys.argv[1:5]
src = open(src_path, encoding="utf-8").read().replace('"ordinaryRegion"', f'"{link_name}"')
open(out_sdr, "w", encoding="utf-8").write(src)
open(out_c, "w", encoding="utf-8").write(
    f"#include <stdint.h>\nint64_t {link_name}(void) {{ return 39; }}\n"
)
PYEOF
    "$CC" $HOST_CC_TARGET -O2 -c "$TMP_DIR/ext_clash/${CASE_TAG}.c" -o "$TMP_DIR/ext_clash/${CASE_TAG}.o"
    "$ABS_SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/ext_clash/${CASE_TAG}.ll" "$TMP_DIR/ext_clash/${CASE_TAG}.sdr"
    if [ -n "$OPT_BIN" ]; then
        "$OPT_BIN" -passes=verify -disable-output "$TMP_DIR/ext_clash/${CASE_TAG}.ll"
    fi
    "$PYTHON" - "$TMP_DIR/ext_clash/${CASE_TAG}.ll" "$CLASH_SYM" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
clash_sym = sys.argv[2]
assert re.search(rf'^declare [^\n]*@"{re.escape(clash_sym)}"\(', ir, re.M), f"missing extern declare for {clash_sym}"
assert not re.search(rf'^define [^\n]*@"{re.escape(clash_sym)}"\(', ir, re.M), f"synthesized symbol collided with {clash_sym}!"
assert re.search(r'^define [^\n]*@"sample\$fus\$[0-9]+"\(', ir, re.M), "expected non-colliding sample$fus helper"
assert re.search(r'^define [^\n]*@"\$gs\$region\$[0-9]+\$sample\$fus\$[0-9]+"\(', ir, re.M), "expected non-colliding region clone"
PYEOF
    "$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
        -x ir "$TMP_DIR/ext_clash/${CASE_TAG}.ll" -x none "$TMP_DIR/ext_clash/${CASE_TAG}.o" "$SIDRA_RUNTIME" $HOST_CC_LIBS \
        -o "$TMP_DIR/ext_clash/${CASE_TAG}$EXE_EXT"
    CLASH_OUT="$("$TMP_DIR/ext_clash/${CASE_TAG}$EXE_EXT")"
    if [ "$CLASH_OUT" != "42" ]; then
        echo "FAIL [p8_1_extlink_collision]: for $CLASH_SYM expected 42, got: $CLASH_OUT" >&2
        exit 1
    fi
done
echo "PASS [p8_1_extlink_collision]: fused & region helpers avoided extLink collisions ($CLASH_SYMS -> 42)"

echo "PASS [p8_1_stream_fusion]: all P8.1 stream fusion & deforestation tests passed"

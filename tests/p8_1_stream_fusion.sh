#!/bin/sh
# Regression & adversarial semantics suite for P8.1 Core IR Stream Fusion & Deforestation
set -eu

SIDRA_TEST_PREFIX="sidra_p8_1_tests"
. "$(dirname "$0")/lib_llvm_test.sh"

# ---------------------------------------------------------------------------
# 1. Adversarial Semantic Red-Line Tests (MUST NOT mis-fuse!)
# ---------------------------------------------------------------------------
ADV_SRC="$(dirname "$0")/cases/migrated/p8_1_stream_fusion/adversarial_o2.sdr"

# Migrated adversarial {-O0,-O2,js,wasmgc} to tests/cases/migrated/p8_1_stream_fusion/

# ---------------------------------------------------------------------------
# 1b. Panic-before-consumer adversarial tests (div-by-zero, bounds, explicit panic)
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/panic_div.sdr" << 'EOF'
use std.control.{Foldable, forEach, map}
use std.str.intToStr

def main(): Void = {
    let xs = [1, 2, 0];
    forEach(map(xs, x -> 10 / x), y -> printLn("G:" + intToStr(y)))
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
use std.control.{Foldable, forEach, map}
use std.str.intToStr

def main(): Void = {
    let arr = arrayNewZeroed(2);
    arraySet(arr, 0, 10);
    arraySet(arr, 1, 20);
    forEach(map([0, 1, 5], i -> arrayGet(arr, i)), y -> printLn("G:" + intToStr(y)))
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
use std.control.{Foldable, forEach, map}
use std.str.intToStr

def main(): Void = {
    forEach(map([1, 2, 3], x -> if (x == 2) panic("boom") else x), y -> printLn("G:" + intToStr(y)))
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
use std.control.{Foldable, forEach, foldl, any, all, findMap, map, filter, len}
use std.list.listRev
use std.vec.{Vec, vecNew, vecPush, vecLen, vecToList}
use std.map.{Map, mapNew, mapInsert, mapKeys, mapValues}
use std.option.{Option, Some, None}
use std.str.intToStr
use sys.gc.{trim as gcTrim, heapLiveBytes as gcHeapLiveBytes}

def buildList(n: Int): List Int = {
    let acc = for (i = (n - 1), acc = Nil) {
        if (i >= 0) {
            let acc = Cons(i, acc);
            continue(i - 1, acc)
        } else acc
    };
    acc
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
    forEach(map(xs, x -> x * 3 + 1), y -> acc <- @acc + y);
    @acc
}

def testMapMapSum(xs: List Int): Int = {
    let ys = map(map(xs, x -> x + 1), y -> y * 2);
    foldl(ys, 0, (a, b) -> a + b)
}

def testLenFilter(xs: List Int): Int =
    len(filter(xs, x -> (x & 1) == 0))

def testLenMap(xs: List Int): Int =
    len(map(xs, x -> intToStr(x)))

def testFoldFilterMapEffect(xs: List Int): Int = {
    let ticks = cell 0;
    let res = foldl(filter(map(xs, x -> x + 1), y -> y > 2), 0, (acc, z) -> {
        ticks <- @ticks + 1;
        acc + z
    });
    res * 100 + @ticks
}

def testAnyAllFindMap(xs: List Int): String = {
    let a1 = any(map(xs, x -> x * 2), y -> y == 6);
    let a2 = all(filter(xs, x -> x > 1), y -> y >= 2);
    let fm = findMap(map(xs, x -> x + 10), y -> if (y == 13) Some(y) else None);
    let fv = match fm { Some(v) -> v, None -> -1 };
    (if (a1) "1" else "0") + ":" + (if (a2) "1" else "0") + ":" + intToStr(fv)
}

def testAnfSingleUse(xs: List Int): Int = {
    let tmp = map(xs, x -> x * 5);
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
    let ms = foldl(map(vecToList(v), x -> x * 10), 0, (a, b) -> a + b);
    let fs = foldl(filter(vecToList(v), x -> x >= 3), 0, (a, b) -> a + b);
    intToStr(ms) + ":" + intToStr(fs)
}

def makeMappedList(xs: List Int): List Int =
    map(map(xs, x -> x + 1), y -> y * 10)

def testListPipeReturn(xs: List Int): String = {
    let ys = makeMappedList(xs);
    let n = len(listRev(ys));
    let has40 = any(listRev(ys), x -> x == 40);
    let headVal = match ys { Cons(v, _) -> v, Nil -> -1 };
    intToStr(n) + ":" + (if (has40) "1" else "0") + ":" + intToStr(headVal)
}

def testZeroAllocPipeline(): String = {
    let xs = buildList(200);
    let m: Map Int Int = mapNew();
    for (j = 0) {
        if (j < 50) {
            mapInsert(m, j, j * 2);
            continue(j + 1)
        }
    };
    gcTrim();
    let liveBefore = gcHeapLiveBytes();
    let total = for (total = 0, r = 0) {
        if (r < 200) {
            let s1 = foldl(filter(map(xs, x -> x + 1), y -> (y & 1) == 0), 0, (a, b) -> a + b);
            let s2 = len(filter(xs, x -> x < 100));
            let s3 = cell 0;
            forEach(vecToList(mapKeys(m)), k -> s3 <- @s3 + k);
            let total = total + s1 + s2 + @s3;
            continue(total, r + 1)
        } else total
    };
    let liveAfter = gcHeapLiveBytes();
    let delta = liveAfter - liveBefore;
    let zeroGrowth = if (delta <= 4096) "zero_alloc" else "grew:" + intToStr(delta);
    intToStr(total) + ":" + zeroGrowth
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
    fn_m = re.search(rf'define [^\n]*@"?__sdr_fn_{re.escape(fn_name)}\b.*?\n\}}', ll_txt, flags=re.S)
    assert fn_m, f"missing {fn_name} in emitted LLVM IR"
    fn_ir = fn_m.group(0)
    assert "vecToList" not in fn_ir, f"{fn_name} still calls vecToList!"
    assert "mapKeys" not in fn_ir, f"{fn_name} still calls mapKeys!"
    assert "Mappable_List_std.control.map" not in fn_ir, f"{fn_name} still calls Mappable List map!"
    assert not re.search(r"Filterable_[^(\s]*List[^(\s]*std[._]control[._]filter", fn_ir), f"{fn_name} still calls Filterable List filter!"

print(f"PASS [p8_1_ir_fusion_verified]: {m.group(1)}")
PYEOF

link_ir -O2 "$TMP_DIR/fusion_ok.ll" "$TMP_DIR/fusion_ok$EXE_EXT"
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
assert_eq "p8_1_fusion_ok_native" "$FOK_EXP" "$FOK_OUT"
echo "PASS [p8_1_fusion_ok_native]: all fused pipeline results match"

"$ABS_SIDRA_BIN" -O2 -e --dump-core "$TMP_DIR/fusion_ok.sdrcore" -o "$TMP_DIR/fusion_ok_core.ll" "$TMP_DIR/fusion_ok.sdr"
if [ -x "./formal/.lake/build/bin/sidra-check" ]; then
    ./formal/.lake/build/bin/sidra-check "$TMP_DIR/fusion_ok.sdrcore"
    ./formal/.lake/build/bin/sidra-check "$TMP_DIR/adversarial.sdrcore" 2>/dev/null || {
        "$ABS_SIDRA_BIN" -O2 -e --dump-core "$TMP_DIR/adversarial.sdrcore" -o "$TMP_DIR/adversarial_chk.ll" "$ADV_SRC"
        ./formal/.lake/build/bin/sidra-check "$TMP_DIR/adversarial.sdrcore"
    }
    echo "PASS [p8_1_lean4_core_check]: Lean 4 sidra-check verified fused & adversarial Core IR"
fi

# [3] JS & WasmGC cross-backend parity migrated to tests/cases/migrated/p8_1_stream_fusion/

# ---------------------------------------------------------------------------
# 4. `$fus$` / `$gs$region$` / C `extLink` Symbol Collision Avoidance Regression
# ---------------------------------------------------------------------------
mkdir -p "$TMP_DIR/ext_clash"
cat > "$TMP_DIR/ext_clash/probe.sdr" << 'EOF'
use std.control.{map, filter, len}
use std.str.intToStr

def sample(xs: List Int): List Int =
    filter(map(xs, x -> x + 1), x -> x > 1)

extern "ordinaryRegion" def externalValue(): Int

def main(): Void = {
    let sink: Cell (List Int) = cell [];
    sink <- sample([1, 2, 3]);
    printLn(intToStr(len(sample([1, 2, 3])) + len(@sink) - 3 + externalValue()))
}
EOF
"$ABS_SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/ext_clash/probe.ll" "$TMP_DIR/ext_clash/probe.sdr"
CLASH_SYMS="$("$PYTHON" - "$TMP_DIR/ext_clash/probe.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
m_fus = re.search(r'^define [^\n]*@"(__sdr_fn_sample\$fus\$[0-9]+)"\(', ir, re.M)
m_reg = re.search(r'^define [^\n]*@"(__sdr_fn_\$gs\$region\$[0-9]+\$sample\$fus\$[0-9]+)"\(', ir, re.M)
assert m_fus, "expected synthesized sample$fus helper in probed IR"
assert m_reg, "expected region specialization of sample$fus helper in probed IR"
sys.stdout.buffer.write(f"{m_fus.group(1)} {m_reg.group(1)}".encode("utf-8"))
PYEOF
)"
if [ -z "$CLASH_SYMS" ]; then
    echo "FAIL [p8_1_extlink_collision]: probed CLASH_SYMS is empty" >&2
    exit 1
fi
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
assert re.search(r'^define [^\n]*@"__sdr_fn(?:_|\$[0-9]+\$)sample\$fus\$[0-9]+"\(', ir, re.M), "expected non-colliding sample$fus helper"
assert re.search(r'^define [^\n]*@"__sdr_fn(?:_|\$[0-9]+\$)\$gs\$region\$[0-9]+\$sample\$fus\$[0-9]+"\(', ir, re.M), "expected non-colliding region clone"
PYEOF
    "$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
        -x ir "$TMP_DIR/ext_clash/${CASE_TAG}.ll" -x none "$TMP_DIR/ext_clash/${CASE_TAG}.o" "$SIDRA_RUNTIME" $HOST_CC_LIBS \
        -o "$TMP_DIR/ext_clash/${CASE_TAG}$EXE_EXT"
    CLASH_OUT="$("$TMP_DIR/ext_clash/${CASE_TAG}$EXE_EXT")"
    assert_eq "p8_1_extlink_collision_${CASE_TAG}" "42" "$CLASH_OUT"
done
echo "PASS [p8_1_extlink_collision]: fused & region helpers avoided extLink collisions ($CLASH_SYMS -> 42)"

echo "PASS [p8_1_stream_fusion]: all P8.1 stream fusion & deforestation tests passed"

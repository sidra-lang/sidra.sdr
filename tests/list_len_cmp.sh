#!/bin/sh
set -eu
SIDRA_TEST_PREFIX="sidra_list_len_cmp"
. "$(dirname "$0")/lib_llvm_test.sh"

mkdir -p "$TMP_DIR/p/src"
cd "$TMP_DIR/p"
export SIDRA_CACHE_DIR="$TMP_DIR/cache"
cat > sidra.toml <<'TOML'
name = "list_len_cmp"
version = "0.1.0"
entry = "src/main.sdr"
TOML
cat > src/ops.sdr <<'SDR'
use std.list.listLen
use std.control.len

pub def bit(b: Bool): Int = if (b) 1 else 0
pub def classify(xs: List a): Int =
    bit(listLen(xs) == 0) + 2 * bit(1 == listLen(xs)) + 4 * bit(len(xs) >= 2)
// Each bit represents one predicate, including reversed literal operands.
pub def comparisons(xs: List Int): Int =
    bit(0 != listLen(xs)) + 2 * bit(listLen(xs) != 1)
    + 4 * bit(listLen(xs) < 1) + 8 * bit(listLen(xs) <= 1)
    + 16 * bit(listLen(xs) > 1) + 32 * bit(2 <= listLen(xs))
    + 64 * bit(1 < listLen(xs)) + 128 * bit(2 > listLen(xs))
    + 256 * bit(0 >= listLen(xs))
SDR
cat > src/main.sdr <<'SDR'
use ops.{bit, classify, comparisons}
use std.str.intToStr
use std.list.{listLen, listMap, listFilter}
use std.control.len

data Node { Leaf, Fork(Node, Node) }
instance !Send Node
def diamond(n: Int): Node =
    if (n == 0) Leaf else { let x = diamond(n - 1); Fork(x, x) }

verified def many(xs: List Int): Int
    ensures r -> r == 0 || r == 1
= if (listLen(xs) > 1) 1 else 0

def report(xs: List Int): Void =
    printLn(intToStr(classify(xs)) + ":" + intToStr(comparisons(xs)) + ":" + intToStr(many(xs)))
def main(): Void = {
    report(Nil);
    report([1]);
    report([1, 2]);
    report([1, 2, 3]);
    let node = diamond(28);
    printLn(intToStr(classify([node, node])));
    let log = cell 0;
    let visit = (x: Int) -> { log <- 10 * @log + x; x };
    let source = () -> { let _ = visit(1); [2, 3, 4] };
    let res = listLen(listMap(source(), visit)) == 1;
    let noMatch = 0 == len(listFilter([5, 6, 7], x -> visit(x) == 5));
    let _ = visit(8);
    printLn(intToStr(bit(res)) + ":" + intToStr(bit(noMatch)) + ":" + intToStr(@log))
}
SDR
expected="1:398:0
2:137:0
4:115:1
4:115:1
4
0:0:12345678"

SIDRA_JOBS=1 "$SIDRA_BIN" check
SIDRA_JOBS=1 "$SIDRA_BIN" build -O2 --no-cache -e -o j1.ll
printf '\n// Only the importing module changed.\n' >> src/main.sdr
SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$SIDRA_BIN" check >check.log 2>&1
grep -q 'check=sdri_hit dirty_mods=1' check.log || { cat check.log; exit 1; }
SIDRA_JOBS=4 "$SIDRA_BIN" build -O2 -e -o j4.ll
cmp j1.ll j4.ll
verify_ir j4.ll
link_ir -O2 j4.ll "$TMP_DIR/opt$EXE_EXT"
assert_eq len_cmp "$expected" "$("$TMP_DIR/opt$EXE_EXT")"
if grep -Eq 'std[.]list[.](listLen|lenLoop)_' j4.ll; then
    echo "Short list length comparisons still walk the whole list" >&2
    exit 1
fi
if command -v z3 >/dev/null 2>&1 && [ "${SIDRA_SKIP_VERIFY:-0}" != 1 ]; then
    "$SIDRA_BIN" verify --fn many --json >verify.json
    grep -q '"proved":1' verify.json || { cat verify.json; exit 1; }
fi
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" build --target js -O2 -o "$TMP_DIR/out.mjs"
    assert_eq len_cmp_js "$expected" "$(node "$TMP_DIR/out.mjs")"
    "$SIDRA_BIN" build --target wasm-gc -O2 -o "$TMP_DIR/wgc.wasm"
    assert_eq len_cmp_wgc "$expected" "$(run_wgc "$TMP_DIR/wgc.wasm" "$TMP_DIR/wgc.mjs")"
fi

# Swap declarations and check the unoptimized path as well.
sed '/^pub def bit/d' src/ops.sdr > reordered.tmp
grep '^pub def bit' src/ops.sdr >> reordered.tmp
mv reordered.tmp src/ops.sdr
for opt in 0 2; do
    "$SIDRA_BIN" build -O"$opt" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/reordered$EXE_EXT"
    assert_eq "len_cmp_reordered_O$opt" "$expected" "$("$TMP_DIR/reordered$EXE_EXT")"
done

# User-defined names, exact size two, larger and dynamic bounds, arithmetic
# and a shared function returning the actual length must keep their semantics.
cat > src/main.sdr <<'SDR'
use std.list
use std.str.intToStr
use ops.bit

def listLen(xs: List Int): Int = { let _ = xs; 1 }
def len(xs: List Int): Int = { let _ = xs; 0 }
def checkBounds(xs: List Int, n: Int): Int =
    bit(listLen(xs) == 1) + 2 * bit(0 == len(xs))
    + 4 * bit(std.list.listLen(xs) == 2)
    + 8 * bit(n <= std.list.listLen(xs))
    + 16 * bit(std.list.listLen(xs) > 2)
    + 32 * bit(std.list.listLen(xs) + 1 == n)
def main(): Void = {
    printLn(intToStr(checkBounds(Nil, 1)));
    printLn(intToStr(checkBounds([4, 5], 2)));
    printLn(intToStr(checkBounds([4, 5, 6], 2)));
    let read = (xs: List Int) -> std.list.listLen(xs);
    let share = (xs: List Int) -> read(xs) + bit(read(xs) == 1);
    printLn(intToStr(share([1])) + ":" + intToStr(share([2, 3, 4])))
}
SDR
"$SIDRA_BIN" check
"$SIDRA_BIN" build -O2 --no-cache -e -o other.ll
verify_ir other.ll
grep -q 'std[.]list[.]lenLoop_' other.ll || { echo "Missing full length traversal" >&2; exit 1; }
link_ir -O2 other.ll "$TMP_DIR/other$EXE_EXT"
assert_eq len_cmp_other "35
15
27
2:3" "$("$TMP_DIR/other$EXE_EXT")"

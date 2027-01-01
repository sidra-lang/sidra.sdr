#!/bin/sh
set -eu
SIDRA_TEST_PREFIX="sidra_rev_append"
. "$(dirname "$0")/lib_llvm_test.sh"

mkdir -p "$TMP_DIR/p/src"
cd "$TMP_DIR/p"
export SIDRA_CACHE_DIR="$TMP_DIR/cache"
cat > sidra.toml <<'TOML'
name = "rev_append"
version = "0.1.0"
entry = "src/main.sdr"
TOML
cat > src/ops.sdr <<'SDR'
use std.list.{listAppend, listRev}

pub def direct(xs: List a, ys: List a): List a = listAppend(listRev(xs), ys)
pub def single(xs: List a, ys: List a): List a = {
    let tmp = listRev(xs);
    listAppend(tmp, ys)
}
SDR
cat > src/main.sdr <<'SDR'
use ops.{direct, single}
use std.str.intToStr
use std.list.{listRev, listAppend}
use std.control.foldl

// A shared recursive payload must remain a reference. Reversing the
// outer spine should neither traverse the diamond nor require Send.
data Node { Leaf(Int), Fork(Node, Node) }
instance !Send Node
def diamond(n: Int): Node =
    if (n == 0) Leaf(7) else { let child = diamond(n - 1); Fork(child, child) }
def depth(node: Node): Int = match node {
    Leaf(_) -> 0,
    Fork(left, _) -> 1 + depth(left),
}

verified def nonempty(xs: List Int, ys: List Int): Int
    ensures r -> r == 0 || r == 1
= match listAppend(listRev(xs), ys) { Nil -> 0, Cons(_, _) -> 1 }

def digits(xs: List Int): Int = foldl(xs, 0, (n, x) -> 10 * n + x)
def main(): Void = {
    printLn(intToStr(digits(direct([1, 2, 3], [4, 5]))));
    printLn(intToStr(digits(single([4, 5], [1, 2, 3]))));
    printLn(intToStr(nonempty(Nil, Nil)) + intToStr(nonempty(Nil, [1])));
    let shared = diamond(30);
    let nodes = direct([Leaf(1), shared], [shared]);
    printLn(intToStr(foldl(nodes, 0, (n, node) -> 10 * n + depth(node))))
}
SDR
expected="32145
54123
01
3030"
SIDRA_JOBS=1 "$SIDRA_BIN" check
SIDRA_JOBS=1 "$SIDRA_BIN" build -O2 --no-cache -e -o j1.ll
printf '\n// Edit only the importing module.\n' >> src/main.sdr
SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$SIDRA_BIN" check >check.log 2>&1
grep -q 'check=sdri_hit dirty_mods=1' check.log || { cat check.log; exit 1; }
SIDRA_JOBS=4 "$SIDRA_BIN" build -O2 -e -o j4.ll
cmp j1.ll j4.ll
verify_ir j4.ll
link_ir -O2 j4.ll "$TMP_DIR/opt$EXE_EXT"
assert_eq rev_append "$expected" "$("$TMP_DIR/opt$EXE_EXT")"
if grep -q 'std.list.listAppend_' j4.ll || ! grep -q 'std.list.revLoop_' j4.ll; then
    echo "Expected only the seeded reverse worker for direct and single-use forms" >&2
    exit 1
fi
if command -v z3 >/dev/null 2>&1 && [ "${SIDRA_SKIP_VERIFY:-0}" != 1 ]; then
    "$SIDRA_BIN" verify --fn nonempty --json >verify.json
    grep -q '"proved":1' verify.json || { cat verify.json; exit 1; }
fi

# Reorder declarations without changing the call sites.
sed '/^pub def direct/d' src/ops.sdr > reordered.tmp
grep '^pub def direct' src/ops.sdr >> reordered.tmp
mv reordered.tmp src/ops.sdr
"$SIDRA_BIN" build --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/reordered$EXE_EXT"
assert_eq rev_append_reordered "$expected" "$("$TMP_DIR/reordered$EXE_EXT")"

# Effects in arguments must stay left-to-right. Sharing the reversed list
# prevents the single-use rewrite. The two local names are not stdlib calls.
cat > src/main.sdr <<'SDR'
use std.list
use std.str.intToStr
use std.control.foldl
use std.option.{Option, None, Some}

def listRev(xs: List Int): List Int = Cons(9, xs)
def listAppend(xs: List Int, ys: List Int): List Int = Cons(8, std.list.listAppend(xs, ys))
def digits(xs: List Int): Int = foldl(xs, 0, (n, x) -> 10 * n + x)
def mark(log: Cell Int, n: Int): Void = log <- 10 * @log + n
def recur(n: Int): List Int =
    if (n == 0) Nil else std.list.listAppend(std.list.listRev([n]), recur(n - 1))

def attempt(log: Cell Int, item: Option Int): Option (List Int) = {
    defer mark(log, 4);
    let left = (n: Int) -> { mark(log, 1); [n, n + 1] };
    Some(std.list.listAppend(std.list.listRev(left(1)), {
        defer mark(log, 3);
        mark(log, 2);
        [item?]
    }))
}

effect Ask { def get(): Int }
def main(): Void = {
    let source = cell [1, 2];
    let pick = (n: Int) -> { let prev = @source; source <- [n]; prev };
    printLn(intToStr(digits(std.list.listAppend(std.list.listRev(pick(3)), pick(4)))));
    let log = cell 0;
    let ok = attempt(log, Some(3));
    printLn(intToStr(@log) + ":" + intToStr(match ok { Some(xs) -> digits(xs), None -> -1 }));
    log <- 0;
    let miss = attempt(log, None);
    printLn(intToStr(@log) + ":" + intToStr(match miss { Some(_) -> -1, None -> 0 }));
    let rev = std.list.listRev([1, 2]);
    let both = std.list.listAppend(rev, rev);
    printLn(intToStr(digits(both)) + ":" + intToStr(digits(recur(4))));
    printLn(intToStr(digits(listAppend(std.list.listRev([1, 2]), [3]))) + ":" +
        intToStr(digits(std.list.listAppend(listRev([1, 2]), [3]))));
    let handled = match std.list.listAppend(std.list.listRev([Ask.get(), 2]), [3]) {
        v -> v,
        effect Ask.get() -> resume(7),
    };
    printLn(intToStr(digits(handled)))
}
SDR
expected="213
1234:213
1234:0
2121:4321
8213:9123
273"
"$SIDRA_BIN" check
for opt in 0 2; do
    "$SIDRA_BIN" build --runtime "$SIDRA_RUNTIME" -O"$opt" -o "$TMP_DIR/effects$EXE_EXT"
    assert_eq "rev_append_effects_O$opt" "$expected" "$("$TMP_DIR/effects$EXE_EXT")"
done

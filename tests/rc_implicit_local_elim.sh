#!/bin/sh
# Residual per-function IR & byte-for-byte SIDRA_JOBS=1/4 determinism checks for
# rc_implicit_local_elim (all runtime assertions live in tests/suites/rc_implicit_local_elim.sdr;
# module-level IR checks live in tests/cases/migrated/rc_implicit_local_elim/).
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
PYTHON="${PYTHON:-python3}"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_implicit_local_XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

cat > "$TMP_DIR/l2_stack_positive.sdr" << 'EOF'
use std.option.{Option, Some, None}

effect Abort {
    def abort(code: Int): Never,
}

def tryRun(body: () -> Int / Abort): Option Int =
    match body() {
        v -> Some(v),
        effect Abort.abort(_) -> None,
    }

def runBranch(flag: Bool, k: Int): Option Int = {
    let f1: () -> Int / Abort = () -> if (k % 3 == 0) Abort.abort(k) else k + 1;
    let f2: () -> Int / Abort = () -> if (k % 5 == 0) Abort.abort(k) else k + 2;
    let chosen = if (flag) f1 else f2;
    tryRun(chosen)
}

def runLoop(n: Int): Int = {
    let acc = cell 0;
    for (i = 0) {
        if (i < n) {
            let k = i;
            match runBranch(k % 2 == 0, k) {
                Some(v) -> acc <- @acc + v,
                None -> (),
            };
            continue(k + 1)
        }
    };
    @acc
}

def main(): Void = {
    let r = runLoop(20);
    if (r <= 0) panic("bad")
}
EOF
"$SIDRA_BIN" -e -o "$TMP_DIR/l2_stack_positive.ll" "$TMP_DIR/l2_stack_positive.sdr"
"$PYTHON" - "$TMP_DIR/l2_stack_positive.ll" << 'PY'
import re, sys
text = open(sys.argv[1], encoding="utf-8").read()
fn_re = re.compile(r'^(define [^\n]*@([^\s(]+)\([^\n]*\{)\n(.*?)^\}', re.M | re.S)
checked = 0
for m in fn_re.finditer(text):
    name, body = m.group(2), m.group(3)
    if ("tryRun" in name or "runBranch" in name) and "closure" not in name:
        checked += 1
        assert "@__sdr_rc_alloc_fast(" not in body, f"{name} unexpectedly heap-allocated L2 closure:\n{body}"
        assert "@__sdr_rc_dup_cyc_st(" not in body and "@__sdr_rc_drop_cyc_st(" not in body, f"{name} emitted dead RC ops on stack L2 closure:\n{body}"
assert checked >= 1, "tryRun/runBranch function not found in IR"
PY

cat > "$TMP_DIR/rc_per_fn.sdr" << 'EOF'
use std.str.intToStr
pub data Holder { hCell: Cell String, hTag: Int }
def countWithLocalCell(s: String, n: Int): Int = {
    let acc: Cell (List String) = cell Nil;
    for (i = 0) {
        if (i < n) { acc <- Cons(s, @acc); continue(i + 1) }
    };
    let l = strLen(s);
    acc <- Nil;
    l + n
}
pub def readHolderField(h: Holder): Int = countWithLocalCell(@h.hCell, 3)
pub def cmpPair(a: String, b: String): Bool = a == b
pub def suffixBinDistinct(n: Int): Bool = {
    let c1 = cell ("value" + intToStr(n));
    let c2 = cell ("keep" + intToStr(n));
    @c1 == { c2 <- "changed"; "other" + intToStr(n) }
}
pub def suffixCallDistinct(n: Int): Bool = {
    let c1 = cell ("value" + intToStr(n));
    let c2 = cell ("keep" + intToStr(n));
    cmpPair(@c1, { c2 <- "changed"; "other" + intToStr(n) })
}
def main(): Void = ()
EOF
"$SIDRA_BIN" -c -e -o "$TMP_DIR/rc_per_fn.ll" "$TMP_DIR/rc_per_fn.sdr"
"$PYTHON" - "$TMP_DIR/rc_per_fn.ll" << 'PY'
import re, sys
text = open(sys.argv[1], encoding="utf-8").read()
fn_re = re.compile(r'^(define [^\n]*@([^\s(]+)\([^\n]*\{)\n(.*?)^\}', re.M | re.S)
fns = {m.group(2): m.group(3) for m in fn_re.finditer(text)}
b_rhf = fns["__sdr_fn_readHolderField"]
assert "__sdr_rc_dup_" not in b_rhf and "__sdr_rc_drop_" not in b_rhf, f"readHolderField emitted RC:\n{b_rhf}"
for fn in ("__sdr_fn_suffixBinDistinct", "__sdr_fn_suffixCallDistinct"):
    assert "__sdr_rc_dup_" not in fns[fn], f"{fn} emitted dup:\n{fns[fn]}"
PY

cat > "$TMP_DIR/hof_ab.sdr" << 'EOF'
use std.control.{map, len}
data TagBox { tbTag: String, tbVal: Int }
def applyBox(b: TagBox, f: Int -> TagBox): TagBox = f(b.tbVal)
def runA(prefix: String, xs: List Int): List TagBox = map(xs, x -> TagBox { tbTag: prefix, tbVal: x + 1 })
def runB(prefix: String, b: TagBox): TagBox = applyBox(b, n -> TagBox { tbTag: prefix, tbVal: n * 2 })
def main(): Void = {
    let p = "k" + "ey";
    let p2 = "v" + "al";
    let ys1 = runA(p, [1, 2, 3, 4]);
    let ys2 = runA(p2, [5, 6]);
    let b1 = runB(p, TagBox { tbTag: p, tbVal: 7 });
    let b2 = runB(p2, TagBox { tbTag: p2, tbVal: 9 });
    if (len(ys1) == 4 && len(ys2) == 2 && b1.tbVal == 14 && b2.tbVal == 18 && b1.tbTag == "key") printLn("HOF_STACK_OK")
    else printLn("HOF_STACK_FAIL")
}
EOF
SIDRA_JOBS=1 "$SIDRA_BIN" -e -o "$TMP_DIR/hof_ab_j1.ll" "$TMP_DIR/hof_ab.sdr"
SIDRA_JOBS=4 "$SIDRA_BIN" -e -o "$TMP_DIR/hof_ab_j4.ll" "$TMP_DIR/hof_ab.sdr"
cmp -s "$TMP_DIR/hof_ab_j1.ll" "$TMP_DIR/hof_ab_j4.ll" || {
    echo "FAIL [hof_jobs_determinism]: SIDRA_JOBS=1 and SIDRA_JOBS=4 emitted different IR" >&2
    exit 1
}
echo "PASS [rc_implicit_local_elim_residual]: per-function RC elision + JOBS=1/4 IR determinism OK"

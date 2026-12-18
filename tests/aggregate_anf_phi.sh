#!/bin/sh
set -eu
SIDRA_TEST_PREFIX="sidra_anf_phi"
. "$(dirname "$0")/lib_llvm_test.sh"

# Both a closed literal tree and a tree with sharing, shadowing and effects.
# The checksum is sensitive to element order. Avoid machine-dependent time limits.
mkdir -p "$TMP_DIR/p/src"
cd "$TMP_DIR/p"
export SIDRA_CACHE_DIR="$TMP_DIR/cache"
cat > sidra.toml <<'TOML'
name = "anf_phi"
version = "0.1.0"
entry = "src/main.sdr"
TOML
"$PYTHON" - <<'PY'
with open("src/table.sdr", "w") as f:
    print("pub def table(): List (Int, Int) = [", file=f)
    print(",\n".join("(%d, %d)" % (i, 3*i) for i in range(384)), file=f)
    print("]", file=f)
PY
cat > src/main.sdr <<'SDR'
use table.table
use std.str.intToStr
use std.control.foldl

data Choice { A, B, C }
def trace: Cell Int = cell 0
def tick(n: Int): Void = trace <- @trace * 10 + n
def visit(x: Choice, flag: Bool): Int = {
    match x {
        A -> if (flag) { tick(1); () } else { tick(2); () },
        B -> { tick(3); () },
        C -> { tick(4); () },
    };
    if (flag) { tick(5); 11 } else { tick(6); 22 }
}

verified def fixed(x: Int): Int
    ensures r -> r == 7
= if (x > 0) 7 else 7

def main(): Void = {
    let sum = foldl(table(), 0, (z, p) -> {
        let (a, b) = p;
        (z * 7 + a + b) % 100003
    });
    let anf = (visit(A, true), (visit(B, false), visit(C, true)));
    let (a, (b, c)) = anf;
    let pair = { let anf = anf; (anf, anf) };
    let (left, right) = pair;
    let (d, _) = left;
    let (_, (e, _)) = right;
    printLn(intToStr(sum) + ":" + intToStr(@trace) + ":" + intToStr(a+b+c+d+e+fixed(a)))
}
SDR
expected="$("$PYTHON" - <<'PY'
z = 0
for i in range(384):
    z = (7*z + 4*i) % 100003
print("%d:153645:84" % z)
PY
)"
"$ABS_SIDRA_BIN" check >/dev/null
for jobs in 1 4; do
    SIDRA_JOBS="$jobs" "$ABS_SIDRA_BIN" build -O2 --no-cache -e -o "j$jobs.ll"
done
cmp j1.ll j4.ll
verify_ir j1.ll
link_ir -O0 j1.ll "$TMP_DIR/run$EXE_EXT"
assert_eq anf_phi_optimized "$expected" "$("$TMP_DIR/run$EXE_EXT")"
"$PYTHON" - <<'PY'
import re
ir = open("j1.ll").read()
assert not re.search(r"=\s*phi i8\s*(?:\[\s*0,\s*%[^\]]+\],\s*)+\[\s*0,\s*%[^\]]+\]", ir), "redundant Void phi"
assert any(re.search(r"=\s*phi i64\s*\[", line) and "[11," in line and "[22," in line
           for line in ir.splitlines()), "missing distinct result merge"
PY
# A body-only edit should reuse the table module, then reverse the tag order.
sed 's/fixed(a)/fixed(b)/' src/main.sdr > new.sdr
mv new.sdr src/main.sdr
SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" check >check.log 2>&1
grep -q 'check=sdri_hit' check.log || { cat check.log; exit 1; }
sed 's/data Choice { A, B, C }/data Choice { C, B, A }/' src/main.sdr > new.sdr
mv new.sdr src/main.sdr
"$ABS_SIDRA_BIN" build --runtime "$SIDRA_RUNTIME" -O0 -o "$TMP_DIR/ref$EXE_EXT"
assert_eq anf_phi_reordered "$expected" "$("$TMP_DIR/ref$EXE_EXT")"
if command -v z3 >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" verify --fn fixed --json > verify.json
    grep -q '"proved":1' verify.json || { cat verify.json; exit 1; }
fi

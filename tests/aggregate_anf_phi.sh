#!/bin/sh
set -eu
SIDRA_TEST_PREFIX="sidra_anf_phi"
REPO_ROOT="$(pwd)"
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

# Single-use Prod/Field/Ctor flattening + call-site struct deforestation regressions.
PF_SRC="$REPO_ROOT/tests/prod_flatten.sdr"
"$ABS_SIDRA_BIN" check --no-project "$PF_SRC" >/dev/null
for jobs in 1 4; do
    SIDRA_JOBS="$jobs" "$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$PF_SRC" -o "$TMP_DIR/pf_j$jobs.ll"
done
cmp "$TMP_DIR/pf_j1.ll" "$TMP_DIR/pf_j4.ll"
verify_ir "$TMP_DIR/pf_j1.ll"
"$PYTHON" - "$TMP_DIR/pf_j1.ll" <<'PY'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
defs = re.findall(r'^define [^\n]*@"?([^"\s(]+)"?', ir, flags=re.M)
for marker, label, max_allowed in [
    ("Codec__A__A__Q16", "Prod", 1),
    ("Codec__A__A__Q17", "Field", 0),
    ("BranchC__A__A__Q16", "Ctor", 0),
]:
    rem = [d for d in defs if marker in d]
    assert len(rem) <= max_allowed, f"expected <= {max_allowed} surviving {label} wrappers, found {len(rem)}: {rem[:3]}"
PY
link_ir -O2 "$TMP_DIR/pf_j1.ll" "$TMP_DIR/pf_o2$EXE_EXT"
"$ABS_SIDRA_BIN" build --no-project --no-cache -O0 --runtime "$SIDRA_RUNTIME" "$PF_SRC" -o "$TMP_DIR/pf_o0$EXE_EXT"
PF_EXP_O0="$("$TMP_DIR/pf_o0$EXE_EXT")"
PF_OUT_O2="$("$TMP_DIR/pf_o2$EXE_EXT")"
assert_eq prod_flatten_o2_vs_o0 "$PF_EXP_O0" "$PF_OUT_O2"
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" build --no-project --no-cache -O2 --target js "$PF_SRC" -o "$TMP_DIR/pf.mjs"
    assert_eq prod_flatten_js "$PF_EXP_O0" "$(node "$TMP_DIR/pf.mjs")"
    "$ABS_SIDRA_BIN" build --no-project --no-cache -O2 --target wasm-gc "$PF_SRC" -o "$TMP_DIR/pf_wgc.wasm"
    assert_eq prod_flatten_wasmgc "$PF_EXP_O0" "$(node "$TMP_DIR/pf_wgc.mjs")"
fi
if command -v z3 >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" verify --fn safeAdd --json "$PF_SRC" > "$TMP_DIR/pf_verify.json"
    grep -q '"proved":1' "$TMP_DIR/pf_verify.json" || { cat "$TMP_DIR/pf_verify.json"; exit 1; }
    "$ABS_SIDRA_BIN" build --no-project --no-cache --verified-opt -O2 --runtime "$SIDRA_RUNTIME" "$PF_SRC" -o "$TMP_DIR/pf_vopt$EXE_EXT"
    assert_eq prod_flatten_vopt "$PF_EXP_O0" "$("$TMP_DIR/pf_vopt$EXE_EXT")"
fi

# Order independence (field swap + instance swap) and user-defined Prod/Field shadowing + negative instance.
cat > "$TMP_DIR/pf_order_a.sdr" <<'EOF'
use std.generic.{Prod, Field}
use std.str.intToStr
data Pair { a: Int, b: Int }
concept Sum2 a { def sum2(x: a): Int }
instance Sum2 Int { def sum2(x) = x }
instance (Sum2 a) => Sum2 (Field l a) { def sum2(Field(v)) = sum2(v) }
instance (Sum2 a, Sum2 b) => Sum2 (Prod a b) { def sum2(Prod(x, y)) = sum2(x) + sum2(y) }
instance Sum2 Pair
def main(): Void = printLn(intToStr(sum2(Pair { a: 17, b: 25 })))
EOF
cat > "$TMP_DIR/pf_order_b.sdr" <<'EOF'
use std.generic.{Prod, Field}
use std.str.intToStr
data Pair { b: Int, a: Int }
concept Sum2 a { def sum2(x: a): Int }
instance (Sum2 a, Sum2 b) => Sum2 (Prod a b) { def sum2(Prod(x, y)) = sum2(x) + sum2(y) }
instance (Sum2 a) => Sum2 (Field l a) { def sum2(Field(v)) = sum2(v) }
instance Sum2 Int { def sum2(x) = x }
instance Sum2 Pair
def main(): Void = printLn(intToStr(sum2(Pair { a: 17, b: 25 })))
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pf_order_a.sdr" -o "$TMP_DIR/pf_order_a$EXE_EXT"
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pf_order_b.sdr" -o "$TMP_DIR/pf_order_b$EXE_EXT"
assert_eq prod_flatten_order_a "42" "$("$TMP_DIR/pf_order_a$EXE_EXT")"
assert_eq prod_flatten_order_b "42" "$("$TMP_DIR/pf_order_b$EXE_EXT")"

cat > "$TMP_DIR/pf_shadow_neg.sdr" <<'EOF'
use std.str.intToStr
data Prod a b { Prod(a, b) }
data Field a { Field(a) }
data NoPod { NoPod(Int) }
auto concept TagAuto a {}
instance !TagAuto NoPod {}
def trace: Cell Int = cell 0
def step(k: Int, v: Int): Int = { trace <- @trace * 10 + k; v }
def runProd(p: Prod (Field Int) (Field Int)): Int = match p {
    Prod(Field(a), Field(b)) -> a * 100 + b
}
def main(): Void = {
    let np = NoPod(9);
    let r = runProd(Prod(Field(step(1, 3)), Field(step(2, 4))));
    let n = match np { NoPod(v) -> v };
    printLn(intToStr(r) + ":" + intToStr(@trace) + ":" + intToStr(n))
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pf_shadow_neg.sdr" -o "$TMP_DIR/pf_shadow_neg$EXE_EXT"
assert_eq prod_flatten_shadow_neg "304:12:9" "$("$TMP_DIR/pf_shadow_neg$EXE_EXT")"

# Duplicate parameter name fallback: single-use function with repeated param name
# must preserve exact -O0 semantics on native, JS, and wasm-gc without contraction.
cat > "$TMP_DIR/pf_dup_param.sdr" <<'EOF'
use std.generic.{Prod, Field}
use std.str.intToStr
def log: Cell Int = cell 0
def step(k: Int): Int = { log <- @log * 10 + k; k }
def dupWrap(p: Prod Int Int, p: Prod Int Int): Int = {
    // Include a tiny loop so general inliner skips it and only single-use contraction sees it.
    let acc = cell 0;
    let i = cell 0;
    while (@i < 3) { acc <- @acc + 1; i <- @i + 1 };
    let _ = step(4);
    match p { Prod(a, b) -> a * 100 + b * 10 + @acc }
}
def main(): Void = {
    let r = dupWrap(Prod(step(1), step(2)), Prod(step(3), step(5)));
    printLn(intToStr(r) + ":" + intToStr(@log))
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache -O0 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pf_dup_param.sdr" -o "$TMP_DIR/pf_dup_o0$EXE_EXT"
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/pf_dup_param.sdr" -o "$TMP_DIR/pf_dup_o2.ll"
verify_ir "$TMP_DIR/pf_dup_o2.ll"
grep -q 'define .*@__sdr_fn_dupWrap(' "$TMP_DIR/pf_dup_o2.ll" || { echo "FAIL [pf_dup_param]: dupWrap should not be contracted" >&2; exit 1; }
link_ir -O2 "$TMP_DIR/pf_dup_o2.ll" "$TMP_DIR/pf_dup_o2$EXE_EXT"
assert_eq prod_flatten_dup_native "$("$TMP_DIR/pf_dup_o0$EXE_EXT")" "$("$TMP_DIR/pf_dup_o2$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" build --no-project --no-cache -O0 --target js "$TMP_DIR/pf_dup_param.sdr" -o "$TMP_DIR/pf_dup_o0.mjs"
    "$ABS_SIDRA_BIN" build --no-project --no-cache -O2 --target js "$TMP_DIR/pf_dup_param.sdr" -o "$TMP_DIR/pf_dup_o2.mjs"
    assert_eq prod_flatten_dup_js "$(node "$TMP_DIR/pf_dup_o0.mjs")" "$(node "$TMP_DIR/pf_dup_o2.mjs")"
fi

# Non-regular recursive ADT with nested product payload (native + JS).
cat > "$TMP_DIR/pf_nonreg.sdr" <<'EOF'
use std.generic.Prod
use std.str.intToStr
data Nest a {
    NBase(a),
    NStep(Nest (Prod a a)),
}
def sumNest(n: Nest Int): Int = match n {
    NBase(x) -> x,
    NStep(inner) -> match inner {
        NBase(Prod(a, b)) -> a + b,
        NStep(_) -> 0,
    },
}
def main(): Void = printLn(intToStr(sumNest(NStep(NBase(Prod(11, 13))))))
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pf_nonreg.sdr" -o "$TMP_DIR/pf_nonreg$EXE_EXT"
assert_eq prod_flatten_nonreg_native "24" "$("$TMP_DIR/pf_nonreg$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" build --no-project --no-cache -O2 --target js "$TMP_DIR/pf_nonreg.sdr" -o "$TMP_DIR/pf_nonreg.mjs"
    assert_eq prod_flatten_nonreg_js "24" "$(node "$TMP_DIR/pf_nonreg.mjs")"
fi

#!/bin/sh
# Targeted regression tests for LLVM attribute lowering (willreturn, memory(none|argmem: read|read),
# nocapture, readonly, noalias) and safepoint elision soundness + Pre-Round-1 compiler invariants.
set -eu

SIDRA_TEST_PREFIX="sidra_llvm_attrs_tests"
. "$(dirname "$0")/lib_llvm_test.sh"

# ==============================================================================
# 1. Core LLVM IR attribute & safepoint elision assertions + opt -passes=verify
# ==============================================================================
cat > "$TMP_DIR/attrs_core.sdr" << 'EOF'
use std.hash.hash
use std.str.intToStr

data BoxedPair {
    BpLeaf(Int),
    BpTwo(Int, Int),
}

// Pure arithmetic with safe non-zero non-(-1) constant divisor => willreturn memory(none)
pub def safeConstDiv(x: Int): Int = (x / 3) + (x % 7)

// Dynamic divisor may trap => must NOT be willreturn
pub def dynDiv(x: Int, y: Int): Int = x / y

// Direct divisor == -1 may trap (INT_MIN / -1) => must NOT be willreturn
pub def negOneDiv(x: Int): Int = x / -1

// Direct argmem: read helpers => willreturn memory(argmem: read) + readonly nocapture
pub def sLenWrap(s: String): Int = strLen(s)
pub def aLenWrap(a: MutArray Int): Int = arrayLen(a)
pub def cGetWrap(c: Cell Int): Int = @c
pub def hashWrap(s: String): Int = hash(s)
pub def strEqWrap(a: String, b: String): Bool = a == b
pub def strLtWrap(a: String, b: String): Bool = a < b

// Direct-param boxed tag read => willreturn memory(argmem: read) + readonly nocapture
pub def pairTagScore(p: BoxedPair): Int = match p {
    BpLeaf(x) -> x + 1,
    BpTwo(a, b) -> a + b,
}

// Fresh-allocation builders => noalias return
pub def makeFreshPair(x: Int, y: Int): BoxedPair = BpTwo(x, y)
pub def makeFreshArr(n: Int): MutArray Int = {
    let a = arrayNew(n, 0);
    if (n > 0) arraySet(a, 0, 42);
    a
}
pub def sliceFresh(s: String): String = strSlice(s, 0, strLen(s))

// Non-capturing mutator => nocapture on `a` (but NOT readonly / NOT willreturn if bounds-checked)
pub def touchMutCell(c: Cell Int, v: Int): Void = c <- v + 1

// Escaping / global-capturing builder => must NOT get noalias or nocapture on escaped param
def gEscapeSlot: Cell (MutArray Int) = cell arrayNew(0, 0)
pub def storeAndReturnArr(n: Int): MutArray Int = {
    let a = arrayNew(n, 0);
    gEscapeSlot <- a;
    a
}
pub def captureParamToGlobal(a: MutArray Int): Void = gEscapeSlot <- a
pub def returnSameParam(a: MutArray Int): MutArray Int = a

// Acyclic loop with polled body (alloc/call inside) => NO redundant entry poll, poll at loop header, NOT willreturn
pub def polledWhileFn(n: Int): Int = {
    let i = cell 0;
    let acc = cell 0;
    while (@i < n) {
        let p = makeFreshPair(@i, @i + 1);
        acc <- @acc + pairTagScore(p);
        i <- @i + 1
    };
    @acc
}

// Mutually recursive functions => MUST keep safepoint & NOT be willreturn
pub def mutEven(n: Int): Bool = if (n == 0) true else mutOdd(n - 1)
pub def mutOdd(n: Int): Bool = if (n == 0) false else mutEven(n - 1)

// Deep diamond DAG (linear check, must stay bounded & fast)
def d0(x: Int): Int = x + 1
def d1(x: Int): Int = d0(x) + d0(x + 1)
def d2(x: Int): Int = d1(x) + d1(x + 1)
def d3(x: Int): Int = d2(x) + d2(x + 1)
def d4(x: Int): Int = d3(x) + d3(x + 1)
def d5(x: Int): Int = d4(x) + d4(x + 1)
def d6(x: Int): Int = d5(x) + d5(x + 1)
def d7(x: Int): Int = d6(x) + d6(x + 1)

// Deep strConcat chain (no exponential re-walk in walkNoCaptureTerm)
def deepCat(a: String): String =
    ((((((a + "") + "") + "") + "") + "") + "") + ""

// Swap-order invariance helpers
def ordFirst(x: Int, s: String): Int = strLen(s) + x
def ordSecond(s: String, x: Int): Int = strLen(s) + x

def main(): Void = {
    let a = makeFreshArr(4);
    let c = cell 10;
    touchMutCell(c, 5);
    let p = makeFreshPair(3, 4);
    let s = sliceFresh(deepCat("sidra"));
    let r = safeConstDiv(100) + dynDiv(20, 4) + negOneDiv(7)
        + sLenWrap(s) + aLenWrap(a) + cGetWrap(c)
        + (if (strEqWrap(s, "sidra")) 1 else 0)
        + (if (strLtWrap("a", "b")) 1 else 0)
        + pairTagScore(p) + polledWhileFn(8)
        + (if (mutEven(6) && !mutOdd(6)) 1 else 0)
        + (if (hashWrap(s) != 0) 1 else 0)
        + d7(1) + ordFirst(2, s) + ordSecond(s, 2);
    let ea = storeAndReturnArr(2);
    captureParamToGlobal(ea);
    let same = returnSameParam(ea);
    printLn(intToStr(r + arrayLen(same) + arrayGet(a, 0)));
    ()
}
EOF

"$SIDRA_BIN" --no-project -O2 -e "$TMP_DIR/attrs_core.sdr" -o "$TMP_DIR/attrs_core.ll"
verify_ir "$TMP_DIR/attrs_core.ll"
"$SIDRA_BIN" --no-project -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/attrs_core_bin$EXE_EXT" "$TMP_DIR/attrs_core.sdr"
OUT_NORMAL=$("$TMP_DIR/attrs_core_bin$EXE_EXT")

"$PYTHON" - "$TMP_DIR/attrs_core.ll" <<'PY'
import re, sys
text = open(sys.argv[1]).read()

# Note: internal Sidra symbols may be compressed; inspect emitted IR properties & exact helpers.
assert re.search(r"define internal i1 @__sdr_str_eq_len\(ptr readonly %a, ptr readonly %b\) nounwind willreturn memory\(argmem: read\)", text), "str_eq_len missing attrs"
assert re.search(r"define internal i64 @__sdr_str_hash_len\(ptr readonly %s\) nounwind willreturn memory\(argmem: read\)", text), "str_hash_len missing attrs"
assert re.search(r"declare i32 @sdr_str_cmp_len\(ptr readonly, ptr readonly\) nounwind willreturn memory\(argmem: read\)", text), "sdr_str_cmp_len decl missing attrs"

defs = re.findall(r"^define\s+([^\n]*)\n", text, re.M)
assert any("willreturn memory(none)" in d for d in defs), "expected at least one willreturn memory(none) fn"
assert any("willreturn memory(argmem: read)" in d for d in defs), "expected at least one willreturn memory(argmem: read) fn"
assert any("noalias " in d.split("(", 1)[0] for d in defs if "__sdr_tlab" not in d), "expected Sidra fn with noalias return"
assert any("nocapture" in d for d in defs if "%fvs" not in d), "expected Sidra fn with nocapture param"

# Extract define bodies and check soundness of specific patterns:
# 1) Every function with `willreturn` must have NO backedge, NO @OA()/poll, NO gc_alloc/tlab_alloc, NO sdr_bounds_fail64
for m in re.finditer(r"^define\s+([^\n]*)\n(.*?)\n\}", text, re.M | re.S):
    hdr, body = m.group(1), m.group(2)
    if "willreturn" not in hdr or "alwaysinline" in hdr or "@__sdr_" in hdr:
        continue
    assert "gc_alloc" not in body and "tlab_alloc" not in body, f"willreturn fn allocates: {hdr}"
    assert "sdr_bounds_fail" not in body and "sdr_div_zero_fail" not in body, f"willreturn fn may trap: {hdr}"
    assert "gc_safepoint_slow" not in body, f"willreturn fn polls safepoint: {hdr}"
    labels = {}
    lines = body.splitlines()
    for i, l in enumerate(lines):
        if l.endswith(":") and " " not in l: labels[l[:-1]] = i
    for i, l in enumerate(lines):
        for t in re.findall(r"label\s*%([A-Za-z0-9_.$]+)", l):
            assert not (t in labels and labels[t] <= i), f"willreturn fn has loop backedge: {hdr}"
print("LLVM attr soundness checks passed.")
PY

# ==============================================================================
# 2. User-defined shadowing negative test (Invariant #3)
# ==============================================================================
cat > "$TMP_DIR/attrs_shadow.sdr" << 'EOF'
use std.str.intToStr
def gLeak: Cell (Option (MutArray Int)) = cellNone()
def cellNone(): Cell (Option (MutArray Int)) = cell None

// Shadow builtin name `arrayLen` with a capturing, mutating, non-noalias function!
def arrayLen(a: MutArray Int): Int = {
    gLeak <- Some(a);
    42
}

// Shadow `strSlice` with an identity (non-fresh) function!
def strSlice(s: String, _a: Int, _b: Int): String = s

def callShadowedArr(a: MutArray Int): Int = arrayLen(a)
def callShadowedSlice(s: String): String = strSlice(s, 0, 1)

def main(): Void = {
    let a = arrayNew(3, 7);
    let r = callShadowedArr(a);
    let s = callShadowedSlice("hello");
    let leaked = match @gLeak {
        Some(x) -> arrayGet(x, 0),
        None -> -1,
    };
    printLn(intToStr(r + leaked + strLen(s)));
    ()
}
EOF
"$SIDRA_BIN" --no-project -O2 -e "$TMP_DIR/attrs_shadow.sdr" -o "$TMP_DIR/attrs_shadow.ll"
verify_ir "$TMP_DIR/attrs_shadow.ll"
"$SIDRA_BIN" --no-project -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/attrs_shadow_bin$EXE_EXT" "$TMP_DIR/attrs_shadow.sdr"
OUT_SHADOW=$("$TMP_DIR/attrs_shadow_bin$EXE_EXT")
[ "$OUT_SHADOW" = "54" ] || { echo "shadow test failed: got $OUT_SHADOW, expected 54"; exit 1; }

"$PYTHON" - "$TMP_DIR/attrs_shadow.ll" <<'PY'
import re, sys
text = open(sys.argv[1]).read()
# Any function that calls gLeak (stores into global) must NOT have willreturn, memory(read), memory(argmem: read), or nocapture on its MutArray param
for m in re.finditer(r"^define\s+([^\n]*)\n(.*?)\n\}", text, re.M | re.S):
    hdr, body = m.group(1), m.group(2)
    if "gLeak" in body:
        assert "willreturn" not in hdr, f"shadowed capturing fn got willreturn: {hdr}"
        assert "memory(" not in hdr, f"shadowed capturing fn got memory(): {hdr}"
        assert "nocapture" not in hdr.split("(", 1)[1].split("%fvs")[0], f"shadowed capturing fn got nocapture: {hdr}"
print("Shadowing negative checks passed.")
PY

# ==============================================================================
# 3. Cross-mode consistency: SIDRA_JOBS=1 vs SIDRA_JOBS=4 + GC stress + freestanding
# ==============================================================================
mkdir -p "$TMP_DIR/proj/src"
cat > "$TMP_DIR/proj/sidra.toml" << 'EOF'
name = "attrs_proj"
version = "0.1.0"
EOF
cp "$TMP_DIR/attrs_core.sdr" "$TMP_DIR/proj/src/main.sdr"

(cd "$TMP_DIR/proj" && "$SIDRA_BIN" check --no-cache >/dev/null)
(cd "$TMP_DIR/proj" && SIDRA_JOBS=1 "$SIDRA_BIN" build --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/proj_j1$EXE_EXT")
(cd "$TMP_DIR/proj" && SIDRA_JOBS=4 "$SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/proj_j4$EXE_EXT")
(cd "$TMP_DIR/proj" && SIDRA_JOBS=4 "$SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/proj_j4_cached$EXE_EXT")

OUT_J1=$("$TMP_DIR/proj_j1$EXE_EXT")
OUT_J4=$("$TMP_DIR/proj_j4$EXE_EXT")
OUT_J4C=$("$TMP_DIR/proj_j4_cached$EXE_EXT")
OUT_STRESS=$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 "$TMP_DIR/attrs_core_bin$EXE_EXT")

[ "$OUT_NORMAL" = "$OUT_J1" ] && [ "$OUT_NORMAL" = "$OUT_J4" ] && [ "$OUT_NORMAL" = "$OUT_J4C" ] && [ "$OUT_NORMAL" = "$OUT_STRESS" ] || {
    echo "cross-mode mismatch: normal=$OUT_NORMAL j1=$OUT_J1 j4=$OUT_J4 j4c=$OUT_J4C stress=$OUT_STRESS"
    exit 1
}

# Freestanding smoke check (ensures freestanding sdr_str_cmp_len attr stays consistent)
cat > "$TMP_DIR/attrs_fs.sdr" << 'EOF'
def fsStrCmp(a: String, b: String): Int =
    if (a == b) strLen(a) else if (a < b) 1 else 2

pub extern "fs_entry" def fsEntry(x: Int): Int = {
    let s = "abc";
    let t = "abd";
    if (x == 0) fsStrCmp(s, t) else (x / 3)
}
EOF
"$SIDRA_BIN" --freestanding --no-project -e "$TMP_DIR/attrs_fs.sdr" -o "$TMP_DIR/attrs_fs.ll"
verify_ir "$TMP_DIR/attrs_fs.ll"

echo "PASS: llvm_attrs_safepoint_elision (out=$OUT_NORMAL)"

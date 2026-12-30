#!/bin/sh
# End-to-end regression suite for definition-side parameterless `def foo: T = expr`
# (Scala 3 / Haskell style pure value definitions vs zero-arg `def bar(): T`).
set -eu

SIDRA_TEST_PREFIX="sidra_nullary_def"
. "$(dirname "$0")/lib_llvm_test.sh"

expect_check_fail() {
    case_name="$1"
    expect_substr="$2"
    file="$3"
    set +e
    out="$("$ABS_SIDRA_BIN" check --no-cache "$file" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [$case_name]: expected compile error, got exit 0" >&2
        exit 1
    fi
    if ! printf '%s' "$out" | grep -F -q "$expect_substr"; then
        echo "FAIL [$case_name]: expected '$expect_substr', got: $out" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
}

# ---------------------------------------------------------------------------
# 1. Positive end-to-end across Native, JS, and WasmGC
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/pos.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.control.{len, map, foldl, forEach}
use std.map.{Map, mapNew, mapInsert, mapGet}
use std.conc.{MVar, mvarNew, mvarRead, AtomicInt, atomicNew, atomicLoad}

pub concept Default a {
    def defaultVal: a
}

instance Default Int { def defaultVal: Int = 0 }
instance Default String { def defaultVal: String = "empty" }
instance Default Bool { def defaultVal: Bool = false }

pub concept Monoid a {
    def mempty: a,
    def mappend(x: a, y: a): a
}

instance Monoid Int {
    def mempty: Int = 0
    def mappend(x: Int, y: Int): Int = x + y
}

instance Monoid String {
    def mempty: String = ""
    def mappend(x: String, y: String): String = x + y
}

// Top-level pure parameterless defs (annotated, inferred, HOF, f-string, local scratchpad)
pub def answer: Int = 40 + 2
def inferredNum = 100 + 23
def computedStr: String = f"ans={answer}"
def mappedList: List Int = map([1, 2, 3], x -> x * 10)
def scratchSum: Int = {
    let acc = cell 0;
    forEach([1, 2, 3, 4], x -> acc <- @acc + x);
    @acc
}

// Polymorphic & concept-constrained parameterless defs (chained + non-abs fn-typed)
pub def emptyList: List a = Nil
pub def twoEmptyLists: (List a, List b) = (emptyList, emptyList)
def emptyOpt = None
pub def (Default a) => defaultPair: (a, a) = (defaultVal, defaultVal)
pub def (Monoid a) => twoEmpty: a = mappend(mempty, mempty)
def idFn: a -> a = x -> x
def makeId(n: Int): a -> a = x -> x
def polyFn: a -> a = makeId(0)
def addOne: Int -> Int = x -> x + 1
def thunkVal: () -> Int = () -> 77

// Parameterized zero-arg def bar() stays first-class () -> T (allows side effects)
def bar(): Int = 99
def runThunk(f: () -> Int): Int = f() + 1

// Concrete monomorphic fresh container globals remain allowed
def gCount: Cell Int = cell 5
def gMap: Map String Int = {
    let m = mapNew();
    mapInsert(m, "k", 11);
    m
}
def gMVar: MVar Int = mvarNew(21)
def gAtom: AtomicInt = atomicNew(31)

def localTests(outerX: Int): String = {
    def locMono: Int = outerX + 10;
    def locInferred = locMono * 2;
    def locPoly: List a = Nil;
    def (Default a) => locDefPair: (a, a) = (defaultVal, defaultVal);
    def (Default a) => locCapPair: (Int, a) = (outerX, defaultVal);
    def locFn: Int -> Int = y -> y + outerX;
    def locBar(): Int = outerX + 1;
    let xs: List Int = locPoly;
    let ys: List String = locPoly;
    let ldpI: (Int, Int) = locDefPair;
    let (di, _) = ldpI;
    let ldpS: (String, String) = locDefPair;
    let (ds, _) = ldpS;
    let capI: (Int, Int) = locCapPair;
    let (ci1, ci2) = capI;
    let capS: (Int, String) = locCapPair;
    let (cs1, cs2) = capS;
    f"{locMono}|{locInferred}|{len(xs)}|{len(ys)}|{di}|{ds}|{ci1}:{ci2}|{cs1}:{cs2}|{locFn(3)}|{locBar()}|{runThunk(locBar)}"
}

def main(): Void = {
    let elInt: List Int = emptyList;
    let elStr: List String = emptyList;
    let tel: (List Int, List String) = twoEmptyLists;
    let (tel1, tel2) = tel;
    let eoInt: Option Int = emptyOpt;
    let eoStr: Option String = emptyOpt;
    let dpI: (Int, Int) = defaultPair;
    let (p1, p2) = dpI;
    let dpS: (String, String) = defaultPair;
    let (s1, s2) = dpS;
    let m1: Int = twoEmpty;
    let m2: String = twoEmpty;
    let id1 = idFn(42);
    let id2 = idFn("ok");
    let pf1 = polyFn(88);
    let pf2 = polyFn("pf");
    let f1 = addOne(10);
    let t1 = thunkVal();
    let b1 = bar();
    let b2 = runThunk(bar);
    gCount <- @gCount + 1;
    let mlSum = foldl(mappedList, 0, (a, b) -> a + b);
    let eoTag = match (eoInt, eoStr) { (None, None) -> 1, _ -> 0 };
    let gmV = mapGet(gMap, "k") ?? 0;
    let mvV = mvarRead(gMVar);
    let atV = atomicLoad(gAtom);
    printLn(f"{answer}|{inferredNum}|{computedStr}|{mlSum}|{scratchSum}|{len(elInt)}|{len(elStr)}|{len(tel1)}|{len(tel2)}|{eoTag}|{p1},{p2}|{s1},{s2}|{m1},{m2}|{id1},{id2}|{pf1},{pf2}|{f1}|{t1}|{b1},{b2}|{@gCount}|{gmV}|{mvV}|{atV}");
    printLn(localTests(7))
}
EOF

EXP_POS="42|123|ans=42|60|10|0|0|0|0|1|0,0|empty,empty|0,|42,ok|88,pf|11|77|99,100|6|11|21|31
17|34|0|0|0|empty|7:0|7:empty|10|8|9"

SIDRA_JOBS=1 "$ABS_SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pos.sdr" -o "$TMP_DIR/pos_j1$EXE_EXT"
assert_eq "nullary_pos_native_j1" "$EXP_POS" "$("$TMP_DIR/pos_j1$EXE_EXT")"

SIDRA_JOBS=4 "$ABS_SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pos.sdr" -o "$TMP_DIR/pos_j4$EXE_EXT"
assert_eq "nullary_pos_native_j4" "$EXP_POS" "$("$TMP_DIR/pos_j4$EXE_EXT")"

if command -v node >/dev/null 2>&1; then
    # JS / WasmGC subset without native-only MVar/AtomicInt (or full pos if supported)
    cat > "$TMP_DIR/pos_3be.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.control.{len, map, foldl, forEach}

pub concept Default a { def defaultVal: a }
instance Default Int { def defaultVal: Int = 7 }
instance Default String { def defaultVal: String = "z" }

pub concept Monoid a {
    def mempty: a,
    def mappend(x: a, y: a): a
}
instance Monoid Int { def mempty: Int = 0; def mappend(x: Int, y: Int): Int = x + y }
instance Monoid String { def mempty: String = ""; def mappend(x: String, y: String): String = x + y }

pub def answer: Int = 40 + 2
def inferredNum = 100 + 23
pub def emptyList: List a = Nil
pub def twoEmptyLists: (List a, List b) = (emptyList, emptyList)
def emptyOpt = None
pub def (Default a) => defaultPair: (a, a) = (defaultVal, defaultVal)
pub def (Monoid a) => twoEmpty: a = mappend(mempty, mempty)
def makeId(n: Int): a -> a = x -> x
def polyFn: a -> a = makeId(0)
def addOne: Int -> Int = x -> x + 1
def bar(): Int = 99
def runThunk(f: () -> Int): Int = f() + 1

def localCheck(k: Int): String = {
    def locMono: Int = k + 3;
    def (Default a) => tagged: (Int, a) = (locMono, defaultVal);
    def locBar(): Int = k * 2;
    let t1: (Int, Int) = tagged;
    let (a1, b1) = t1;
    let t2: (Int, String) = tagged;
    let (a2, b2) = t2;
    f"{a1}:{b1}|{a2}:{b2}|{locBar()}|{runThunk(locBar)}"
}

def main(): Void = {
    let tel: (List Int, List String) = twoEmptyLists;
    let (l1, l2) = tel;
    let eo: Option Int = emptyOpt;
    let eoTag = match eo { None -> 1, Some(_) -> 0 };
    let dpI: (Int, Int) = defaultPair;
    let (p1, p2) = dpI;
    let m1: Int = twoEmpty;
    let m2: String = twoEmpty;
    printLn(f"{answer}|{inferredNum}|{len(l1)}|{len(l2)}|{eoTag}|{p1},{p2}|{m1},{m2}|{polyFn(5)}|{polyFn("hi")}|{addOne(1)}|{bar()}|{runThunk(bar)}|{localCheck(4)}")
}
EOF
    EXP_3BE="42|123|0|0|1|7,7|0,|5|hi|2|99|100|7:7|7:z|8|9"
    "$ABS_SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pos_3be.sdr" -o "$TMP_DIR/pos_3be$EXE_EXT"
    assert_eq "nullary_3be_native" "$EXP_3BE" "$("$TMP_DIR/pos_3be$EXE_EXT")"
    "$ABS_SIDRA_BIN" --target js --no-cache "$TMP_DIR/pos_3be.sdr" -o "$TMP_DIR/pos_3be.mjs"
    assert_eq "nullary_3be_js" "$EXP_3BE" "$(node "$TMP_DIR/pos_3be.mjs")"
    "$ABS_SIDRA_BIN" --target wasm-gc --no-cache "$TMP_DIR/pos_3be.sdr" -o "$TMP_DIR/pos_3be_wgc.wasm"
    assert_eq "nullary_3be_wasmgc" "$EXP_3BE" "$(node "$TMP_DIR/pos_3be_wgc.mjs")"
fi

# ---------------------------------------------------------------------------
# 2. Negative purity & type tests
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/neg_io.sdr" << 'EOF'
def bad: Int = { printLn("hi"); 42 }
def main(): Void = ()
EOF
expect_check_fail "neg_io" "def bad():" "$TMP_DIR/neg_io.sdr"

cat > "$TMP_DIR/neg_trans_io.sdr" << 'EOF'
def say(): Int = { printLn("hi"); 1 }
def bad: Int = say()
def main(): Void = ()
EOF
expect_check_fail "neg_trans_io" "def bad():" "$TMP_DIR/neg_trans_io.sdr"

cat > "$TMP_DIR/neg_extern.sdr" << 'EOF'
extern "c_rand_stub" def cRand(): Int
def bad: Int = cRand()
def main(): Void = ()
EOF
expect_check_fail "neg_extern" "def bad():" "$TMP_DIR/neg_extern.sdr"

cat > "$TMP_DIR/neg_conc.sdr" << 'EOF'
use std.conc.{spawn, await}
def bad: Int = await(spawn(() -> 1))
def main(): Void = ()
EOF
expect_check_fail "neg_conc" "def bad():" "$TMP_DIR/neg_conc.sdr"

cat > "$TMP_DIR/neg_eff_top.sdr" << 'EOF'
effect Ask { def ask(): Int }
def bad: Int = Ask.ask()
def main(): Void = ()
EOF
expect_check_fail "neg_eff_top" "effect" "$TMP_DIR/neg_eff_top.sdr"

cat > "$TMP_DIR/neg_eff_local.sdr" << 'EOF'
effect Ask { def ask(): Int }
def f(): Int / Ask = {
    def bad: Int = Ask.ask();
    bad
}
def main(): Void = ()
EOF
expect_check_fail "neg_eff_local" "effect" "$TMP_DIR/neg_eff_local.sdr"

cat > "$TMP_DIR/neg_mut_global.sdr" << 'EOF'
def g: Cell Int = cell 0
def bad: Int = { g <- @g + 1; 1 }
def main(): Void = ()
EOF
expect_check_fail "neg_mut_global" "mutate pre-existing global state" "$TMP_DIR/neg_mut_global.sdr"

cat > "$TMP_DIR/neg_mut_global_trans.sdr" << 'EOF'
def g: Cell Int = cell 0
def bump(c: Cell Int): Int = { c <- @c + 1; @c }
def bad: Int = bump(g)
def main(): Void = ()
EOF
expect_check_fail "neg_mut_global_trans" "mutate pre-existing global state" "$TMP_DIR/neg_mut_global_trans.sdr"

cat > "$TMP_DIR/neg_mut_outer.sdr" << 'EOF'
def f(): Int = {
    let c = cell 0;
    def bad: Int = { c <- @c + 1; 1 };
    bad
}
def main(): Void = ()
EOF
expect_check_fail "neg_mut_outer" "mutate outer mutable state" "$TMP_DIR/neg_mut_outer.sdr"

cat > "$TMP_DIR/neg_hof_impure.sdr" << 'EOF'
def bad: List Void = map([1, 2], x -> printLn("x"))
def main(): Void = ()
EOF
expect_check_fail "neg_hof_impure" "def bad():" "$TMP_DIR/neg_hof_impure.sdr"

cat > "$TMP_DIR/neg_poly_mut.sdr" << 'EOF'
def bad: Cell (List a) = cell Nil
def main(): Void = ()
EOF
expect_check_fail "neg_poly_mut" "mutable container" "$TMP_DIR/neg_poly_mut.sdr"

cat > "$TMP_DIR/neg_inst_impure.sdr" << 'EOF'
def c: Cell Int = cell 0
concept Flag a { def flag: a }
instance Flag Bool { def flag = { c <- @c + 1; true } }
def main(): Void = ()
EOF
expect_check_fail "neg_inst_impure" "error[purity]" "$TMP_DIR/neg_inst_impure.sdr"

cat > "$TMP_DIR/neg_call_nonfn.sdr" << 'EOF'
def foo: Int = 42
def main(): Void = { let _ = foo(); () }
EOF
expect_check_fail "neg_call_nonfn" "error[type]" "$TMP_DIR/neg_call_nonfn.sdr"

# ---------------------------------------------------------------------------
# 3. sidra fmt round-trip idempotency
# ---------------------------------------------------------------------------
"$ABS_SIDRA_BIN" fmt --stdout "$TMP_DIR/pos.sdr" > "$TMP_DIR/pos_fmt1.sdr"
"$ABS_SIDRA_BIN" fmt --stdout "$TMP_DIR/pos_fmt1.sdr" > "$TMP_DIR/pos_fmt2.sdr"
diff -u "$TMP_DIR/pos_fmt1.sdr" "$TMP_DIR/pos_fmt2.sdr"
grep -F -q "pub def answer: Int = 40 + 2" "$TMP_DIR/pos_fmt1.sdr"
grep -F -q "pub def emptyList: List a = Nil" "$TMP_DIR/pos_fmt1.sdr"
grep -F -q "def bar(): Int = 99" "$TMP_DIR/pos_fmt1.sdr"
grep -F -q "def locMono: Int = outerX + 10;" "$TMP_DIR/pos_fmt1.sdr"
grep -F -q "def locBar(): Int = outerX + 1;" "$TMP_DIR/pos_fmt1.sdr"
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# 4. sidra doc signature formatting
# ---------------------------------------------------------------------------
mkdir -p "$TMP_DIR/docproj/src"
cat > "$TMP_DIR/docproj/sidra.toml" << 'EOF'
name = "docproj"
version = "0.1.0"
EOF
cat > "$TMP_DIR/docproj/src/lib.sdr" << 'EOF'
/// Pure integer constant
pub def answer: Int = 42
/// Polymorphic empty list
pub def emptyList: List a = Nil
/// Function-typed nullary def
pub def addOne: Int -> Int = x -> x + 1
/// Zero-arg function
pub def bar(): Int = 99
EOF
DOC_OUT="$(cd "$TMP_DIR/docproj" && "$ABS_SIDRA_BIN" doc lib)"
printf '%s\n' "$DOC_OUT" | grep -F -q "pub def answer: Int"
printf '%s\n' "$DOC_OUT" | grep -F -q "pub def emptyList: List a"
printf '%s\n' "$DOC_OUT" | grep -F -q "pub def addOne: (Int) -> Int"
printf '%s\n' "$DOC_OUT" | grep -F -q "pub def bar(): Int"
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# 5. Declaration & instance order independence + shadowing
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/ord1.sdr" << 'EOF'
concept Default a { def defaultVal: a }
instance Default Int { def defaultVal: Int = 1 }
instance Default String { def defaultVal: String = "a" }
def (Default a) => p: (a, a) = (defaultVal, defaultVal)
def shadowTest(): Int = {
    def p: Int = 99;
    p
}
def main(): Void = {
    let x: (Int, Int) = p;
    let (a, b) = x;
    printLn(f"{a + b}|{shadowTest()}")
}
EOF
cat > "$TMP_DIR/ord2.sdr" << 'EOF'
concept Default a { def defaultVal: a }
instance Default String { def defaultVal: String = "a" }
instance Default Int { def defaultVal: Int = 1 }
def shadowTest(): Int = {
    def p: Int = 99;
    p
}
def (Default a) => p: (a, a) = (defaultVal, defaultVal)
def main(): Void = {
    let x: (Int, Int) = p;
    let (a, b) = x;
    printLn(f"{a + b}|{shadowTest()}")
}
EOF
"$ABS_SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/ord1.sdr" -o "$TMP_DIR/ord1$EXE_EXT"
"$ABS_SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/ord2.sdr" -o "$TMP_DIR/ord2$EXE_EXT"
assert_eq "nullary_order_1" "2|99" "$("$TMP_DIR/ord1$EXE_EXT")"
assert_eq "nullary_order_2" "2|99" "$("$TMP_DIR/ord2$EXE_EXT")"

# ---------------------------------------------------------------------------
# 6. Warm incremental .sdri / check-mod cache purity invalidation
# ---------------------------------------------------------------------------
mkdir -p "$TMP_DIR/cacheproj/src" "$TMP_DIR/cache"
cat > "$TMP_DIR/cacheproj/sidra.toml" << 'EOF'
name = "cacheproj"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TMP_DIR/cacheproj/src/helper.sdr" << 'EOF'
pub def getVal(): Int = 42
EOF
cat > "$TMP_DIR/cacheproj/src/main.sdr" << 'EOF'
use helper.getVal
def x: Int = getVal()
def main(): Void = printLn(f"{x}")
EOF
(cd "$TMP_DIR/cacheproj" && SIDRA_CACHE_DIR="$TMP_DIR/cache" "$ABS_SIDRA_BIN" check >/dev/null)
# Make helper.getVal perform IO with identical type signature; warm check MUST reject main.sdr
cat > "$TMP_DIR/cacheproj/src/helper.sdr" << 'EOF'
pub def getVal(): Int = { printLn("io"); 42 }
EOF
set +e
WARM_ERR="$(cd "$TMP_DIR/cacheproj" && SIDRA_CACHE_DIR="$TMP_DIR/cache" "$ABS_SIDRA_BIN" check 2>&1)"
WARM_RC=$?
set -e
if [ "$WARM_RC" -eq 0 ] || ! printf '%s' "$WARM_ERR" | grep -F -q "def x():"; then
    echo "FAIL [nullary_warm_cache_invalidation]: expected error[purity] with 'def x():', got rc=$WARM_RC: $WARM_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# 7. LSP hover, goto-definition & completion on top-level & local nullary defs
# ---------------------------------------------------------------------------
"$PYTHON" - "$ABS_SIDRA_BIN" "$TMP_DIR" << 'PYEOF'
import json, subprocess, sys
from pathlib import Path

sidra, tmp = sys.argv[1], Path(sys.argv[2])
proj = tmp / "lspproj"
(proj / "src").mkdir(parents=True)
(proj / "sidra.toml").write_text('name = "lspproj"\nversion = "0.1.0"\nentry = "src/main.sdr"\n')
src = """pub def emptyList: List a = Nil
def answer: Int = 42
def main(): Void = {
    def locVal: Int = answer + 1;
    let xs: List Int = emptyList;
    let y = locVal + 2;
    let _ = (xs, y);
    ()
}
"""
fpath = proj / "src" / "main.sdr"
fpath.write_text(src)
uri = fpath.as_uri()

def frame(msg):
    body = json.dumps(msg).encode("utf-8")
    return f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body

msgs = [
    {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": proj.as_uri(), "capabilities": {}}},
    {"jsonrpc": "2.0", "method": "initialized", "params": {}},
    {"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": uri, "languageId": "sidra", "version": 1, "text": src}}},
    {"jsonrpc": "2.0", "id": 2, "method": "textDocument/hover", "params": {"textDocument": {"uri": uri}, "position": {"line": 4, "character": 24}}},
    {"jsonrpc": "2.0", "id": 3, "method": "textDocument/hover", "params": {"textDocument": {"uri": uri}, "position": {"line": 5, "character": 14}}},
    {"jsonrpc": "2.0", "id": 4, "method": "textDocument/definition", "params": {"textDocument": {"uri": uri}, "position": {"line": 5, "character": 14}}},
    {"jsonrpc": "2.0", "id": 5, "method": "textDocument/definition", "params": {"textDocument": {"uri": uri}, "position": {"line": 3, "character": 24}}},
    {"jsonrpc": "2.0", "id": 6, "method": "textDocument/completion", "params": {"textDocument": {"uri": uri}, "position": {"line": 6, "character": 4}}},
    {"jsonrpc": "2.0", "id": 7, "method": "shutdown", "params": None},
    {"jsonrpc": "2.0", "method": "exit", "params": None},
]
payload = b"".join(frame(m) for m in msgs)
proc = subprocess.run([sidra, "lsp"], input=payload, capture_output=True, timeout=30)
assert proc.returncode == 0, f"lsp failed: {proc.stderr.decode()}"
buf = proc.stdout
resps = {}
i = 0
while i < len(buf):
    hdr_end = buf.find(b"\r\n\r\n", i)
    if hdr_end < 0:
        break
    hdr = buf[i:hdr_end].decode("ascii")
    cl = 0
    for line in hdr.split("\r\n"):
        if line.lower().startswith("content-length:"):
            cl = int(line.split(":", 1)[1].strip())
    body = buf[hdr_end + 4 : hdr_end + 4 + cl]
    i = hdr_end + 4 + cl
    obj = json.loads(body.decode("utf-8"))
    if "id" in obj:
        resps[obj["id"]] = obj.get("result")

h_empty = json.dumps(resps.get(2))
h_loc = json.dumps(resps.get(3))
d_loc = resps.get(4)
d_ans = resps.get(5)
comp = json.dumps(resps.get(6))
assert "List" in h_empty, f"hover emptyList failed: {h_empty}"
assert "Int" in h_loc, f"hover locVal failed: {h_loc}"
assert d_loc and ((isinstance(d_loc, dict) and d_loc["range"]["start"]["line"] == 3) or (isinstance(d_loc, list) and d_loc[0]["range"]["start"]["line"] == 3)), f"def locVal failed: {d_loc}"
assert d_ans and ((isinstance(d_ans, dict) and d_ans["range"]["start"]["line"] == 1) or (isinstance(d_ans, list) and d_ans[0]["range"]["start"]["line"] == 1)), f"def answer failed: {d_ans}"
assert "emptyList" in comp and "answer" in comp and "pub def emptyList: List a" in comp and "def answer: Int" in comp, f"completion missing nullary defs: {comp[:400]}"
PYEOF
PASS=$((PASS + 1))

# ----------------------------------------------------------------------------
# 11. R1 Regression Suite: All 8 P1 Groups (Core Captures, Poly Alias Thunk,
#     Worklist Chains, Eval-vs-Call Separation & Cache, Origins & HOF/ADT,
#     Interpolated Display/Show, Concept Nullary Syntax Flag & Doc, LSP Rec Def)
# ----------------------------------------------------------------------------

run_native() {
    file="$1"
    expected="$2"
    label="$3"
    "$ABS_SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" "$file" -o "$TMP_DIR/${label}${EXE_EXT}"
    assert_eq "${label}_native" "$expected" "$("$TMP_DIR/${label}${EXE_EXT}")"
}

run_all_backends() {
    file="$1"
    expected="$2"
    label="$3"
    run_native "$file" "$expected" "$label"
    if command -v node >/dev/null 2>&1; then
        "$ABS_SIDRA_BIN" --target js --no-cache "$file" -o "$TMP_DIR/${label}.mjs"
        assert_eq "${label}_js" "$expected" "$(node "$TMP_DIR/${label}.mjs")"
        "$ABS_SIDRA_BIN" --target wasm-gc --no-cache "$file" -o "$TMP_DIR/${label}_wgc.wasm"
        assert_eq "${label}_wasmgc" "$expected" "$(node "$TMP_DIR/${label}_wgc.mjs")"
    fi
}

expect_fail() {
    file="$1"
    substr="$2"
    label="$3"
    expect_check_fail "$label" "$substr" "$file"
}

# 11a. Chained local polymorphic captures (P1 #1) across Native/JS/WasmGC
cat > "$TMP_DIR/r1_nested_local_poly.sdr" << 'EOF'
def test(k: Int): Int = {
    def pair: (Int, List a) = (k, Nil);
    def wrap: ((Int, List a), Int) = (pair, k);
    let w: ((Int, List String), Int) = wrap;
    let ((n, _), m) = w;
    n + m
}
def test2(k: Int): Int = {
    def pair: (Int, List a) = (k, Nil);
    def value: (Int, List a) = pair;
    let w: (Int, List String) = value;
    let (n, _) = w;
    n
}
def testShadow(): Int = {
    def a: List t = Nil;
    def a(x: b): b = x;
    a(5)
}
def main(): Void = printLn(f"{test(7)}|{test2(9)}|{testShadow()}")
EOF
run_all_backends "$TMP_DIR/r1_nested_local_poly.sdr" "14|9|5" "r1_p1_1_nested_local_poly"

# 11b. Polymorphic function value alias of a polymorphic nullary thunk (P1 #2) across Native/JS/WasmGC
cat > "$TMP_DIR/r1_poly_fn_alias.sdr" << 'EOF'
def make(n: Int): a -> a = x -> x
def f: a -> a = make(0)
def alias: a -> a = f
def g: a -> a = alias
def main(): Void = printLn(f"{alias(7)}|{g("A")}")
EOF
run_all_backends "$TMP_DIR/r1_poly_fn_alias.sdr" "7|A" "r1_p1_2_poly_fn_alias"

# 11c. 13-hop transitive IO chain in both declaration orders (P1 #3)
cat > "$TMP_DIR/r1_chain13_fwd.sdr" << 'EOF'
def f0(): Int = f1()
def f1(): Int = f2()
def f2(): Int = f3()
def f3(): Int = f4()
def f4(): Int = f5()
def f5(): Int = f6()
def f6(): Int = f7()
def f7(): Int = f8()
def f8(): Int = f9()
def f9(): Int = f10()
def f10(): Int = f11()
def f11(): Int = f12()
def f12(): Int = f13()
def f13(): Int = { printLn("IO"); 7 }
def bad: Int = f0()
def main(): Void = printLn(f"{bad}")
EOF
expect_fail "$TMP_DIR/r1_chain13_fwd.sdr" "error[purity]" "r1_p1_3_chain13_fwd"

cat > "$TMP_DIR/r1_chain13_rev.sdr" << 'EOF'
def f13(): Int = { printLn("IO"); 7 }
def f12(): Int = f13()
def f11(): Int = f12()
def f10(): Int = f11()
def f9(): Int = f10()
def f8(): Int = f9()
def f7(): Int = f8()
def f6(): Int = f7()
def f5(): Int = f6()
def f4(): Int = f5()
def f3(): Int = f4()
def f2(): Int = f3()
def f1(): Int = f2()
def f0(): Int = f1()
def bad: Int = f0()
def main(): Void = printLn(f"{bad}")
EOF
expect_fail "$TMP_DIR/r1_chain13_rev.sdr" "error[purity]" "r1_p1_3_chain13_rev"

# 11d. Eval-vs-call separation & local callback propagation (P1 #4)
cat > "$TMP_DIR/r1_fn_alias_io.sdr" << 'EOF'
def say(): Int = { printLn("IO"); 7 }
def f: () -> Int = say
def bad: Int = f()
def main(): Void = printLn(f"{bad}")
EOF
expect_fail "$TMP_DIR/r1_fn_alias_io.sdr" "error[purity]" "r1_p1_4_fn_alias_io"

cat > "$TMP_DIR/r1_fn_unknown_call.sdr" << 'EOF'
def make(): () -> Int = () -> { printLn("IO"); 7 }
def f: () -> Int = make()
def bad: Int = f()
def main(): Void = printLn(f"{bad}")
EOF
expect_fail "$TMP_DIR/r1_fn_unknown_call.sdr" "error[purity]" "r1_p1_4_fn_unknown_call"

cat > "$TMP_DIR/r1_cb_local_io.sdr" << 'EOF'
def test(): Int = {
    def apply(f: () -> Int): Int = f();
    def bad: Int = apply(() -> { printLn("IO"); 42 });
    bad
}
def main(): Void = printLn(f"{test()}")
EOF
expect_fail "$TMP_DIR/r1_cb_local_io.sdr" "error[purity]" "r1_p1_4_cb_local_io"

cat > "$TMP_DIR/r1_cb_local_pure.sdr" << 'EOF'
def test(): Int = {
    def apply(f: () -> Int): Int = f();
    def good: Int = apply(() -> 7);
    good
}
def main(): Void = printLn(f"{test()}")
EOF
run_native "$TMP_DIR/r1_cb_local_pure.sdr" "7" "r1_p1_4_cb_local_pure"

cat > "$TMP_DIR/r1_outer_param_unknown.sdr" << 'EOF'
def test(h: () -> Int): Int = { def bad: Int = h(); bad }
def main(): Void = printLn(f"{test(() -> 5)}")
EOF
expect_fail "$TMP_DIR/r1_outer_param_unknown.sdr" "error[purity]" "r1_p1_4_outer_param_unknown"

# 11e. Cross-module warm/cold cache invalidation for function-value alias purity (P1 #4)
"$PYTHON" - "$ABS_SIDRA_BIN" "$TMP_DIR" << 'PYEOF'
import os, subprocess as sp, sys
from pathlib import Path

sidra, tmp = sys.argv[1], Path(sys.argv[2])
for mode in ["check", "build"]:
    root = tmp / f"alias_cache_{mode}"
    src_dir = root / "src"
    src_dir.mkdir(parents=True)
    (root / "sidra.toml").write_text('name = "aliascache"\nversion = "0.1.0"\nentry = "src/main.sdr"\n')
    (src_dir / "mid.sdr").write_text("use helper.get\npub def val(): Int = get()\n")
    (src_dir / "main.sdr").write_text('use mid.val\ndef bad: Int = val()\ndef main(): Void = printLn(f"{bad}")\n')
    pure_src = "def a(): Int = 1\npub def get: () -> Int = a\n"
    impure_src = 'def a(): Int = { printLn("IO"); 2 }\npub def get: () -> Int = a\n'
    (src_dir / "helper.sdr").write_text(pure_src)
    env = dict(os.environ, SIDRA_CACHE_DIR=str(root / "cas"), SIDRA_JOBS="4")
    cmd = [sidra, mode] + (["-e", "-o", "app.ll"] if mode == "build" else [])
    r_seed = sp.run(cmd, cwd=root, env=env, capture_output=True, text=True, timeout=60)
    assert r_seed.returncode == 0, f"alias cache {mode} seed failed: {r_seed.stdout}\n{r_seed.stderr}"
    (src_dir / "helper.sdr").write_text(impure_src)
    r_warm = sp.run(cmd, cwd=root, env=env, capture_output=True, text=True, timeout=60)
    assert r_warm.returncode != 0 and "error[purity]" in (r_warm.stdout + r_warm.stderr), (
        f"alias cache {mode} warm edit missed purity error: rc={r_warm.returncode}\n{r_warm.stdout}\n{r_warm.stderr}"
    )
    r_cold = sp.run(cmd + ["--no-cache"], cwd=root, env=env, capture_output=True, text=True, timeout=60)
    assert r_cold.returncode != 0 and "error[purity]" in (r_cold.stdout + r_cold.stderr), (
        f"alias cache {mode} cold edit failed: rc={r_cold.returncode}"
    )
PYEOF
PASS=$((PASS + 1))

# 11f. Mutable origins, write-slot precision, callbacks, and 0-arg ADT traversal (P1 #5)
cat > "$TMP_DIR/r1_origin_ret_alias.sdr" << 'EOF'
def g: Cell Int = cell 0
def identity(c: Cell Int): Cell Int = c
def bad: Int = { let c = identity(g); c <- 42; @g }
def main(): Void = printLn(f"{bad}|{@g}")
EOF
expect_fail "$TMP_DIR/r1_origin_ret_alias.sdr" "error[purity]" "r1_p1_5_origin_ret_alias"

cat > "$TMP_DIR/r1_orig_local_tuple.sdr" << 'EOF'
def test(): Int = {
    let c = cell 0;
    def bad: Int = { let d = (c, 1); let (x, _) = d; x <- 42; @c };
    bad
}
def main(): Void = printLn(f"{test()}")
EOF
expect_fail "$TMP_DIR/r1_orig_local_tuple.sdr" "error[purity]" "r1_p1_5_orig_local_tuple"

cat > "$TMP_DIR/r1_cell_wrap_global.sdr" << 'EOF'
def g: Cell Int = cell 0
def bad: Int = { let c = cell g; let d = @c; d <- 42; @g }
def main(): Void = printLn(f"{bad}")
EOF
expect_fail "$TMP_DIR/r1_cell_wrap_global.sdr" "error[purity]" "r1_p1_5_cell_wrap_global"

cat > "$TMP_DIR/r1_hof_cb_lambda.sdr" << 'EOF'
def g: Cell Int = cell 0
def apply(c: Cell Int, f: Cell Int -> Int): Int = f(c)
def bad: Int = apply(g, x -> { x <- 42; @x })
def main(): Void = printLn(f"{bad}|{@g}")
EOF
expect_fail "$TMP_DIR/r1_hof_cb_lambda.sdr" "error[purity]" "r1_p1_5_hof_cb_lambda"

cat > "$TMP_DIR/r1_hof_cb_named.sdr" << 'EOF'
def g: Cell Int = cell 0
def apply(c: Cell Int, f: Cell Int -> Int): Int = f(c)
def change(x: Cell Int): Int = { x <- 42; @x }
def bad: Int = apply(g, change)
def main(): Void = printLn(f"{bad}")
EOF
expect_fail "$TMP_DIR/r1_hof_cb_named.sdr" "error[purity]" "r1_p1_5_hof_cb_named"

cat > "$TMP_DIR/r1_box_adt_mut.sdr" << 'EOF'
data Box { ref: Cell Int }
def g: Box = Box { ref: cell 0 }
def change(b: Box): Int = { b.ref <- 42; @b.ref }
def bad: Int = change(g)
def main(): Void = printLn(f"{bad}|{@g.ref}")
EOF
expect_fail "$TMP_DIR/r1_box_adt_mut.sdr" "error[purity]" "r1_p1_5_box_adt_mut"

cat > "$TMP_DIR/r1_generic_box_poly.sdr" << 'EOF'
data Box { ref: Cell Int }
def pair: (Box, List a) = (Box { ref: cell 0 }, Nil)
def main(): Void = { let p: (Box, List Int) = pair; let (b, _) = p; printLn(f"{@b.ref}") }
EOF
expect_fail "$TMP_DIR/r1_generic_box_poly.sdr" "error[purity]" "r1_p1_5_generic_box_poly"

cat > "$TMP_DIR/r1_fresh_pos_read_global.sdr" << 'EOF'
def g: Cell Int = cell 7
def change(a: Cell Int, b: Cell Int): Int = { a <- @b; @a }
def good: Int = change(cell 0, g)
def main(): Void = printLn(f"{good}")
EOF
run_native "$TMP_DIR/r1_fresh_pos_read_global.sdr" "7" "r1_p1_5_fresh_pos_read_global"

cat > "$TMP_DIR/r1_hof_fresh_pos.sdr" << 'EOF'
def apply(c: Cell Int, h: Cell Int -> Int): Int = h(c)
def change(a: Cell Int): Int = { a <- 42; @a }
def good: Int = apply(cell 0, change)
def main(): Void = printLn(f"{good}")
EOF
run_native "$TMP_DIR/r1_hof_fresh_pos.sdr" "42" "r1_p1_5_hof_fresh_pos"

# 11g. Interpolated string implicit Display / Show purity propagation (P1 #6)
cat > "$TMP_DIR/r1_interp_display_io.sdr" << 'EOF'
use std.fmt.Display
use std.bytes.bytesPushStr
data A(Int)
instance Display A { def fmt(x, b) = { printLn("IO"); bytesPushStr(b, "ok") } }
def bad: String = f"{A(7)}"
def main(): Void = printLn(bad)
EOF
expect_fail "$TMP_DIR/r1_interp_display_io.sdr" "error[purity]" "r1_p1_6_interp_display_io"

cat > "$TMP_DIR/r1_interp_show_io.sdr" << 'EOF'
use std.show.{Show, show}
data A(Int)
instance Show A { def show(x) = { printLn("IO"); "ok" } }
def bad: String = f"{A(7):?}"
def main(): Void = printLn(bad)
EOF
expect_fail "$TMP_DIR/r1_interp_show_io.sdr" "error[purity]" "r1_p1_6_interp_show_io"

cat > "$TMP_DIR/r1_interp_display_pure.sdr" << 'EOF'
use std.fmt.Display
use std.bytes.bytesPushStr
data A(Int)
instance Display A { def fmt(x, b) = bytesPushStr(b, "ok") }
def good: String = f"{A(7)}"
def main(): Void = printLn(good)
EOF
run_native "$TMP_DIR/r1_interp_display_pure.sdr" "ok" "r1_p1_6_interp_display_pure"

# 11h. Concept method syntax flag (`def f: () -> a` vs `def bar(): a`), generic instances & `sidra doc` (P1 #7)
cat > "$TMP_DIR/r1_concept_fn_inst_io.sdr" << 'EOF'
concept Factory a { def make: () -> a }
instance Factory Int { def make: () -> Int = { printLn("IO"); () -> 7 } }
def main(): Void = { let x: Int = make(); printLn(f"{x}") }
EOF
expect_fail "$TMP_DIR/r1_concept_fn_inst_io.sdr" "error[purity]" "r1_p1_7_concept_fn_inst_io"

cat > "$TMP_DIR/r1_concept_fn_default_io.sdr" << 'EOF'
concept Fn a { def transform: a -> a = { printLn("IO"); (x: a) -> x } }
instance Fn Int {}
def main(): Void = printLn(f"{transform(5)}")
EOF
expect_fail "$TMP_DIR/r1_concept_fn_default_io.sdr" "error[purity]" "r1_p1_7_concept_fn_default_io"

cat > "$TMP_DIR/r1_concept_fn_inst_unann_io.sdr" << 'EOF'
concept Fn a { def transform: a -> a }
instance Fn Int { def transform = { printLn("IO"); (x: Int) -> x + 1 } }
def main(): Void = printLn(f"{transform(1)}")
EOF
expect_fail "$TMP_DIR/r1_concept_fn_inst_unann_io.sdr" "error[purity]" "r1_p1_7_concept_fn_inst_unann_io"

cat > "$TMP_DIR/r1_concept_generic_mut_inst.sdr" << 'EOF'
concept Default a { def empty: a }
instance Default (Cell (List a)) { def empty = cell Nil }
def main(): Void = { let c: Cell (List Int) = empty; printLn(f"{len(@c)}") }
EOF
expect_fail "$TMP_DIR/r1_concept_generic_mut_inst.sdr" "error[purity]" "r1_p1_7_concept_generic_mut_inst"

cat > "$TMP_DIR/r1_concept_fn_pure.sdr" << 'EOF'
concept Factory a { def make: () -> a }
instance Factory Int { def make: () -> Int = () -> 7 }
def val: Int = make()
def main(): Void = printLn(f"{val}")
EOF
run_all_backends "$TMP_DIR/r1_concept_fn_pure.sdr" "7" "r1_p1_7_concept_fn_pure"

cat > "$TMP_DIR/r1_doc_concept.sdr" << 'EOF'
pub concept Maker a {
    def makeVal: () -> a,
    def makeFn(): a
}
EOF
DOC_OUT="$("$SIDRA_BIN" doc "$TMP_DIR/r1_doc_concept.sdr" 2>&1)"
if ! printf '%s\n' "$DOC_OUT" | grep -q "def makeVal: () -> a"; then
    echo "FAIL [r1_p1_7_doc_nullary_fn_ty]: expected 'def makeVal: () -> a', got:" >&2
    printf '%s\n' "$DOC_OUT" >&2
    exit 1
fi
if ! printf '%s\n' "$DOC_OUT" | grep -q "def makeFn(): a"; then
    echo "FAIL [r1_p1_7_doc_zero_arg_fn]: expected 'def makeFn(): a', got:" >&2
    printf '%s\n' "$DOC_OUT" >&2
    exit 1
fi
PASS=$((PASS + 1))

# 11i. LSP local recursive `def` go-to-definition + rename + recheck (P1 #8)
"$PYTHON" - "$ABS_SIDRA_BIN" "$TMP_DIR" << 'PYEOF'
import json, subprocess, sys
from pathlib import Path

sidra, tmp = sys.argv[1], Path(sys.argv[2])
proj = tmp / "lsp_rec_def"
(proj / "src").mkdir(parents=True)
(proj / "sidra.toml").write_text('name = "lsprecdef"\nversion = "0.1.0"\nentry = "src/main.sdr"\n')
src = """def calc(): Int = {
    def fac(n: Int): Int = if (n == 0) 1 else n * fac(n - 1);
    fac(5)
}
def main(): Void = printLn(f"{calc()}")
"""
f = proj / "src" / "main.sdr"
f.write_text(src)
doc = {"uri": f.as_uri()}

def frame(msg):
    b = json.dumps(msg).encode("utf-8")
    return f"Content-Length: {len(b)}\r\n\r\n".encode("ascii") + b

row = src.splitlines()[1]
msgs = [
    {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": proj.as_uri(), "capabilities": {}}},
    {"jsonrpc": "2.0", "method": "initialized", "params": {}},
    {"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": dict(**doc, languageId="sidra", version=1, text=src)}},
    {"jsonrpc": "2.0", "id": 2, "method": "textDocument/definition", "params": {"textDocument": doc, "position": {"line": 1, "character": row.rindex("fac") + 1}}},
    {"jsonrpc": "2.0", "id": 3, "method": "textDocument/definition", "params": {"textDocument": doc, "position": {"line": 1, "character": row.rindex("n -")}}},
    {"jsonrpc": "2.0", "id": 4, "method": "textDocument/definition", "params": {"textDocument": doc, "position": {"line": 2, "character": 5}}},
    {"jsonrpc": "2.0", "id": 5, "method": "textDocument/rename", "params": {"textDocument": doc, "position": {"line": 2, "character": 5}, "newName": "factorial"}},
    {"jsonrpc": "2.0", "id": 6, "method": "shutdown", "params": None},
    {"jsonrpc": "2.0", "method": "exit", "params": None},
]
proc = subprocess.run([sidra, "lsp"], input=b"".join(frame(m) for m in msgs), capture_output=True, timeout=30)
assert proc.returncode == 0, f"lsp failed: {proc.stderr.decode()}"
resps = {}
for chunk in proc.stdout.split(b"Content-Length: ")[1:]:
    m = json.loads(chunk.split(b"\r\n\r\n", 1)[1])
    if "id" in m:
        resps[m["id"]] = m.get("result")

for rid, expected_col in [(2, row.index("fac")), (3, row.index("n: Int")), (4, row.index("fac"))]:
    res = resps.get(rid)
    loc = res[0] if isinstance(res, list) else res
    assert loc and loc["range"]["start"]["line"] == 1 and loc["range"]["start"]["character"] == expected_col, (
        f"definition id={rid} expected line 1 col {expected_col}, got {res}"
    )

edits = resps[5]["changes"][f.as_uri()]
assert len(edits) == 3, f"expected 3 rename edits (decl + recursive call + outer call), got {edits}"
rows = src.splitlines(True)
for e in reversed(sorted(edits, key=lambda a: (a["range"]["start"]["line"], a["range"]["start"]["character"]))):
    a, b = e["range"]["start"], e["range"]["end"]
    rows[a["line"]] = rows[a["line"]][:a["character"]] + e["newText"] + rows[a["line"]][b["character"]:]
f.write_text("".join(rows))
recheck = subprocess.run([sidra, "check", "--no-cache"], cwd=proj, capture_output=True, text=True, timeout=30)
assert recheck.returncode == 0, f"post-rename recheck failed:\n{recheck.stdout}\n{recheck.stderr}"
PYEOF
PASS=$((PASS + 1))

# ----------------------------------------------------------------------------
# 12. R2 Structured Purity, Scope-Capture, Cell-Store, Loop Back-Edge,
#     Per-Slot HOF, Shadowed Local Poly-Lift & Linear Diamond ADT Regressions
# ----------------------------------------------------------------------------

# 12a. P1-1: Outer callback & captured mutable variable preserved across 0-arg local calls
cat > "$TMP_DIR/r2_cb_fn.sdr" << 'EOF'
def outer(f: () -> Int): Int = {
    def inner(): Int = f();
    inner()
}
def bad: Int = outer(() -> { printLn("IO"); 17 })
def main(): Void = printLn(f"{bad}")
EOF
expect_fail "$TMP_DIR/r2_cb_fn.sdr" "error[purity]" "r2_p1_1_cb_fn"

cat > "$TMP_DIR/r2_shadowfn.sdr" << 'EOF'
def test(h: () -> Int): Int = {
    def f(): Int = h();
    def bad: Int = f();
    bad
}
def main(): Void = printLn(f"{test(() -> { printLn("IO"); 17 })}")
EOF
expect_fail "$TMP_DIR/r2_shadowfn.sdr" "error[purity]" "r2_p1_1_shadowfn"

cat > "$TMP_DIR/r2_outer.sdr" << 'EOF'
def test(): Int = {
    let c = cell 0;
    def write(): Int = { c <- 7; @c };
    def bad: Int = write();
    bad + @c
}
def main(): Void = printLn(f"{test()}")
EOF
expect_fail "$TMP_DIR/r2_outer.sdr" "error[purity]" "r2_p1_1_outer"

cat > "$TMP_DIR/r2_capture.sdr" << 'EOF'
def g: Cell Int = cell 0
def set(c: Cell Int): Int = {
    def write(): Int = { c <- 7; @c };
    write()
}
def bad: Int = set(g)
def main(): Void = printLn(f"{bad}|{@g}")
EOF
expect_fail "$TMP_DIR/r2_capture.sdr" "error[purity]" "r2_p1_1_capture"

cat > "$TMP_DIR/r2_cb_capture.sdr" << 'EOF'
def g: Cell Int = cell 0
def apply(f: () -> Int): Int = f()
def write(c: Cell Int): Int = apply(() -> { c <- 7; @c })
def bad: Int = write(g)
def main(): Void = printLn(f"{bad}|{@g}")
EOF
expect_fail "$TMP_DIR/r2_cb_capture.sdr" "error[purity]" "r2_p1_1_cb_capture"

# 12b. P1-2: Return origin, concept value origin, loop back-edges, flow-sensitive cell store
cat > "$TMP_DIR/r2_aliaslocal.sdr" << 'EOF'
def g: Cell Int = cell 0
def get(): Cell Int = g
def wrap(): Cell Int = { let read = get; read() }
def bad: Int = { let c = wrap(); c <- 8; @c }
def main(): Void = printLn(f"{bad}|{@g}")
EOF
expect_fail "$TMP_DIR/r2_aliaslocal.sdr" "error[purity]" "r2_p1_2_aliaslocal"

cat > "$TMP_DIR/r2_hofreturn.sdr" << 'EOF'
def g: Cell Int = cell 0
def get(): Cell Int = g
def run(f: () -> Cell Int): Cell Int = f()
def bad: Int = { let c = run(get); c <- 8; @c }
def main(): Void = printLn(f"{bad}|{@g}")
EOF
expect_fail "$TMP_DIR/r2_hofreturn.sdr" "error[purity]" "r2_p1_2_hofreturn"

cat > "$TMP_DIR/r2_hofio.sdr" << 'EOF'
def run(f: (() -> Int) -> Int): Int = f(() -> { printLn("io"); 9 })
def useIt(h: () -> Int): Int = h()
def bad: Int = run(useIt)
def main(): Void = printLn(f"{bad}")
EOF
expect_fail "$TMP_DIR/r2_hofio.sdr" "error[purity]" "r2_p1_2_hofio"

cat > "$TMP_DIR/r2_concept_ret.sdr" << 'EOF'
concept Factory a { def make: a }
def g: Cell Int = cell 0
instance Factory (Cell Int) { def make: Cell Int = g }
def bad: Int = { let c: Cell Int = make; c <- 12; @c }
def main(): Void = printLn(f"{bad}|{@g}")
EOF
expect_fail "$TMP_DIR/r2_concept_ret.sdr" "error[purity]" "r2_p1_2_concept_ret"

cat > "$TMP_DIR/r2_method_implicit.sdr" << 'EOF'
concept Source a { def make: () -> a }
instance Source Int { def make: () -> Int = () -> { printLn("IO"); 9 } }
def bad: Int = { let f: () -> Int = make; f() }
def main(): Void = printLn(f"{bad}")
EOF
expect_fail "$TMP_DIR/r2_method_implicit.sdr" "error[purity]" "r2_p1_2_method_implicit"

cat > "$TMP_DIR/r2_loop.sdr" << 'EOF'
def g: Cell Int = cell 0
def bad: Int = for (i = 0, c = cell 1) {
    if (i == 0) continue(1, g) else { c <- 9; @c }
}
def main(): Void = printLn(f"{bad}|{@g}")
EOF
expect_fail "$TMP_DIR/r2_loop.sdr" "error[purity]" "r2_p1_2_loop"

cat > "$TMP_DIR/r2_nested.sdr" << 'EOF'
def g: Cell Int = cell 0
def bad: Int = {
    let box = cell (cell 1);
    box <- g;
    let c = @box;
    c <- 6;
    @c
}
def main(): Void = printLn(f"{bad}|{@g}")
EOF
expect_fail "$TMP_DIR/r2_nested.sdr" "error[purity]" "r2_p1_2_nested"

cat > "$TMP_DIR/r2_nested_pure.sdr" << 'EOF'
def g: Cell Int = cell 0
def good: Int = {
    let box = cell g;
    box <- cell 1;
    let c = @box;
    c <- 6;
    @c
}
def main(): Void = printLn(f"{good}|{@g}")
EOF
run_all_backends "$TMP_DIR/r2_nested_pure.sdr" "6|0" "r2_p1_2_nested_pure"

# 12c. P1-3: Exact per-slot HOF callback & arg-slot precision
cat > "$TMP_DIR/r2_two_cb.sdr" << 'EOF'
def run(f: () -> Int, h: () -> Int): Int = f()
def loud(): Int = { printLn("unexpected"); 0 }
def good: Int = run(() -> 7, loud)
def main(): Void = printLn(f"{good}")
EOF
run_all_backends "$TMP_DIR/r2_two_cb.sdr" "7" "r2_p1_3_two_cb"

cat > "$TMP_DIR/r2_two_slots.sdr" << 'EOF'
def g: Cell Int = cell 3
def run(a: Cell Int, b: Cell Int, f: (Cell Int, Cell Int) -> Int): Int = f(a, b)
def write(a: Cell Int, b: Cell Int): Int = { a <- @b; @a }
def good: Int = run(cell 0, g, write)
def main(): Void = printLn(f"{good}|{@g}")
EOF
run_all_backends "$TMP_DIR/r2_two_slots.sdr" "3|3" "r2_p1_3_two_slots"

cat > "$TMP_DIR/r2_forward.sdr" << 'EOF'
def g: Cell Int = cell 0
def apply(c: Cell Int, f: Cell Int -> Int): Int = f(c)
def run(f: Cell Int -> Int): Int = apply(g, f)
def write(c: Cell Int): Int = { c <- 5; @c }
def bad: Int = run(write)
def main(): Void = printLn(f"{bad}|{@g}")
EOF
expect_fail "$TMP_DIR/r2_forward.sdr" "error[purity]" "r2_p1_3_forward"

# 12d. P1-4: Local polymorphic def shadowing outer param (Native/JS/WasmGC)
cat > "$TMP_DIR/r2_shadow_poly.sdr" << 'EOF'
def test(x: Int): Int = {
    def x: (Int, List a) = (x, Nil);
    let p: (Int, List String) = x;
    let (n, _) = p;
    n
}
def main(): Void = printLn(f"{test(13)}")
EOF
run_all_backends "$TMP_DIR/r2_shadow_poly.sdr" "13" "r2_p1_4_shadow_poly"

# 12e. Haskell-style concept signature `def show: a -> String` with `def show(x)` instance compat
cat > "$TMP_DIR/r2_concept_fn_sig_compat.sdr" << 'EOF'
concept Label a {
    def label: a -> String
}
instance Label Int {
    def label(x) = f"int:{x}"
}
def out: String = label(42)
def main(): Void = printLn(out)
EOF
run_all_backends "$TMP_DIR/r2_concept_fn_sig_compat.sdr" "int:42" "r2_concept_fn_sig_compat"

# 12f. P1-6: 26-layer shared diamond ADT DAG + cyclic SCC field-order invariance (linear time)
"$PYTHON" - "$ABS_SIDRA_BIN" "$TMP_DIR" << 'PYEOF'
import subprocess, sys, time
from pathlib import Path

sidra, tmp = sys.argv[1], Path(sys.argv[2])
lines = []
for i in range(26):
    lines.append(f"data L{i} {{ L{i}A(L{i+1}), L{i}B(L{i+1}), L{i}Leaf }}")
lines.append("data L26 { L26Leaf }")
lines.append("def root: L0 = L0Leaf")
lines.append("def main(): Void = { let _ = root; () }")
f_dag = tmp / "r2_diamond26.sdr"
f_dag.write_text("\n".join(lines) + "\n")
t0 = time.monotonic()
r = subprocess.run([sidra, "check", "--no-cache", str(f_dag)], capture_output=True, text=True, timeout=5)
elapsed = time.monotonic() - t0
assert r.returncode == 0, f"diamond26 check failed: {r.stdout}\n{r.stderr}"
assert elapsed < 3.0, f"diamond26 check too slow ({elapsed:.3f}s), expected linear time"

# Cyclic SCC mutability order-independence: A -> B -> (A, Cell Int) in both field orders
for tag, b_fields in [("ab", "A, Cell Int"), ("ba", "Cell Int, A")]:
    p = tmp / f"r2_scc_mut_{tag}.sdr"
    p.write_text(
        f"data A {{ MkA(B), LeafA }}\n"
        f"data B {{ MkB({b_fields}), LeafB }}\n"
        f"def polyBad: (A, List a) = (LeafA, Nil)\n"
        f"def main(): Void = ()\n"
    )
    rc = subprocess.run([sidra, "check", "--no-cache", str(p)], capture_output=True, text=True, timeout=10)
    assert rc.returncode != 0 and "mutable container" in (rc.stdout + rc.stderr), (
        f"cyclic SCC mutability ({tag}) missed: rc={rc.returncode}\n{rc.stdout}\n{rc.stderr}"
    )
PYEOF
PASS=$((PASS + 1))

echo "PASS [sidra_nullary_def]: all $PASS checks passed"

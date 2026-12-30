#!/bin/sh
# Regression, adversarial & cross-backend test suite for P8.6:
# Restricted CTFE & `.rodata` Static Data Baking
set -eu

SIDRA_TEST_PREFIX="sidra_p8_6_tests"
. "$(dirname "$0")/lib_llvm_test.sh"

# ---------------------------------------------------------------------------
# 1. Positive CTFE & `.rodata` Baking + IR Verification + GC Stress
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/pos.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.str.{intToStr, i32ToStr, boolToStr}
use sys.gc.{trim as gcTrim}

data Pair { Pair(Int, Int) }

data Tree {
    Leaf,
    Branch(Tree, Int, Tree),
}

data Expr {
    EZero,
    EFlag(Bool, Int),
    ELit(Int),
    EAdd(Expr, Expr),
}

def fact(n: Int): Int =
    if (n <= 1) 1 else n * fact(n - 1)

def fib(n: Int): Int =
    if (n <= 1) n else fib(n - 1) + fib(n - 2)

def buildStaticListLoop(i: Int, n: Int): List Int =
    if (i >= n) Nil
    else Cons(i * 3 + 1, buildStaticListLoop(i + 1, n))

def buildStaticList(n: Int): List Int =
    buildStaticListLoop(0, n)

def evalExpr(e: Expr): Int = match e {
    EZero -> 0,
    EFlag(b, x) if (b) -> x * 10,
    EFlag(_, x) -> x,
    ELit(v) -> v,
    EAdd(a, b) -> evalExpr(a) + evalExpr(b),
}

def sumList(xs: List Int): Int = match xs {
    Nil -> 0,
    Cons(h, t) -> h + sumList(t),
}

def sumTree(t: Tree): Int = match t {
    Leaf -> 0,
    Branch(l, v, r) -> sumTree(l) + v + sumTree(r),
}

// Scalars, wrapping Int32, bitwise, shifts, short-circuit, strings, floats
def cInt: Int = fact(10) + fib(12)
def cInt32Wrap: Int32 = 2147483647i32 + 1i32
def cInt32Ushr: Int32 = (-1i32) >>> 1
def cInt64: Int64 = (1 << 40) + (255 >>> 2)
def cBoolShortAnd: Bool = false && (1 / 0 == 0)
def cBoolShortOr: Bool = true || (1 / 0 == 0)
def cCharCode: Int = charToInt('Z')
def cStrLit: String = strSlice("hello-sidra-ctfe", 0, 11) + "-ok"
def cStrByte: Int = strByteAt(cStrLit, 6)
def cStrCmp: Bool = ("alpha" < "beta") && ("gamma" == "gamma")
def cFloatVal: Float = 1.5 * 4.0 + 0.25
def cFloat32Val: Float32 = 2.5f32 + 1.5f32
def cUnitVal: Void = if (cBoolShortOr) () else ()

// Dependent global, tuples, Option/Result, unboxed struct, nullable boxed List/Tree, regular boxed Expr
def cDep: Int = cInt + strLen(cStrLit) + cStrByte
def cPair: Pair = Pair(fib(8), fact(5))
def cTuple: (Int, String, Option Int) = (cDep, cStrLit, Some(42))
def cOptNone: Option String = None
def cOptSome: Option String = Some("static-" + "opt")
def cOptList: Option (List Int) = Some(buildStaticList(4))
def cResOk: Result Int String = Ok(evalExpr(EAdd(EFlag(true, 3), ELit(7))))
def cResErr: Result Int String = Err("err-" + strSlice("static-fail", 0, 6))
def cStaticList: List Int = buildStaticList(16)
def cStaticTree: Tree = Branch(Branch(Leaf, 10, Leaf), 20, Branch(Leaf, 30, Leaf))
def cStaticExpr: Expr = EAdd(EZero, EAdd(EFlag(false, 9), EFlag(true, 4)))

def main(): Void = {
    let pairSum = match cPair { Pair(a, b) -> a + b };
    let (tupA, tupS, tupOpt) = cTuple;
    let tupOptV = match tupOpt { Some(v) -> v, None -> 0 };
    let optS = match cOptSome { Some(s) -> s, None -> "" };
    let optN = match cOptNone { Some(s) -> s, None -> "none" };
    let optListSum = match cOptList { Some(xs) -> sumList(xs), None -> -1 };
    let resV = match cResOk { Ok(v) -> v, Err(_) -> -1 };
    let errS = match cResErr { Ok(_) -> "", Err(s) -> s };
    let exprV = evalExpr(cStaticExpr);

    // Allocate young-gen objects referencing `.rodata` static list/tree and trigger GCs
    let acc = for (acc = 0, i = 0) {
        if (i < 5000) {
            let ext = Cons(i, cStaticList);
            let tr = Branch(cStaticTree, i % 7, Leaf);
            let acc = acc + sumList(ext) + sumTree(tr) - i;
            if (i % 1000 == 0) gcTrim();
            continue(acc, i + 1)
        } else acc
    };

    let fOk = cFloatVal > 6.2 && cFloatVal < 6.3 && cFloat32Val > 3.9f32 && cFloat32Val < 4.1f32;
    let _ = cUnitVal;
    let _ = cInt64;

    printLn("int=" + intToStr(cInt));
    printLn("i32=" + i32ToStr(cInt32Wrap) + ":" + i32ToStr(cInt32Ushr));
    printLn("bool=" + boolToStr(cBoolShortAnd) + ":" + boolToStr(cBoolShortOr) + ":" + boolToStr(cStrCmp) + ":" + boolToStr(fOk));
    printLn("str=" + cStrLit + ":" + intToStr(cStrByte) + ":" + intToStr(cCharCode));
    printLn("dep=" + intToStr(cDep) + ":" + intToStr(pairSum) + ":" + intToStr(tupA) + ":" + tupS + ":" + intToStr(tupOptV));
    printLn("adt=" + optS + ":" + optN + ":" + intToStr(optListSum) + ":" + intToStr(resV) + ":" + errS + ":" + intToStr(exprV));
    printLn("tree=" + intToStr(sumList(cStaticList)) + ":" + intToStr(sumTree(cStaticTree)) + ":" + intToStr(acc))
}
EOF

CTFE_STATS_LOG="$TMP_DIR/pos_stats.log"
SIDRA_CTFE_STATS=1 "$ABS_SIDRA_BIN" -O2 --no-cache -e "$TMP_DIR/pos.sdr" -o "$TMP_DIR/pos.ll" 2> "$CTFE_STATS_LOG"
verify_ir "$TMP_DIR/pos.ll"

"$PYTHON" - "$TMP_DIR/pos.ll" "$CTFE_STATS_LOG" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
stats = open(sys.argv[2], encoding="utf-8").read()

m_stats = re.search(r'\[sidra-ctfe\] globals_folded=(\d+) rodata_baked=(\d+) const_nodes=(\d+)', stats)
assert m_stats, f"missing [sidra-ctfe] stats line in:\n{stats}"
folded, baked, nodes = map(int, m_stats.groups())
assert folded >= 15, f"expected >= 15 folded globals, got {folded}: {stats}"
assert baked >= 18, f"expected >= 18 rodata baked globals, got {baked}: {stats}"
assert nodes >= 50, f"expected >= 50 const nodes, got {nodes}: {stats}"

# All globals in pos.sdr are pure constants -> ZERO runtime init, ZERO gc_register_root, ZERO internal global @__gval_
assert not re.search(r'@__gval_[^\s=]+\s*=\s*internal global\b', ir), "unexpected mutable internal global in pos.ll!"
assert re.search(r'@__gval_[^\s=]+\s*=\s*internal constant\b', ir), "expected internal constant @__gval_* in pos.ll!"
assert "@.rodata." in ir, "expected @.rodata. nodes in pos.ll!"
assert "@__sdr_init_globals_once" not in ir, "all-baked module must not emit @__sdr_init_globals_once!"
assert "@__sdr_init_globals_body" not in ir, "all-baked module must not emit @__sdr_init_globals_body!"
assert "call void @gc_register_root" not in ir, "all-baked module must not register GC roots!"
# Pure compile-time helpers `fact`, `fib`, `buildStaticList` should not be called in main
main_m = re.search(r'define internal (?:void|i32) @__sidra_main\(\)[^\n]*\{(.*?)\n\}', ir, re.S)
assert main_m, "missing @__sidra_main"
main_body = main_m.group(1)
assert "buildStaticList" not in main_body, "main should not call buildStaticList at runtime!"
assert "@fact" not in main_body, "main should not call fact at runtime!"
assert "@fib" not in main_body, "main should not call fib at runtime!"
PYEOF

"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/pos.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/pos_o2$EXE_EXT"
"$ABS_SIDRA_BIN" -O0 --no-cache "$TMP_DIR/pos.sdr" -o "$TMP_DIR/pos_o0$EXE_EXT"
"$ABS_SIDRA_BIN" -g --no-cache "$TMP_DIR/pos.sdr" -o "$TMP_DIR/pos_dbg$EXE_EXT"

EXP_POS="int=3628944
i32=-2147483648:2147483647
bool=false:true:true:true
str=hello-sidra-ok:115:90
dep=3629073:141:3629073:hello-sidra-ok:42
adt=static-opt:none:22:37:err-static:49
tree=376:60:2194995"

POS_O2="$("$TMP_DIR/pos_o2$EXE_EXT")"
POS_O0="$("$TMP_DIR/pos_o0$EXE_EXT")"
POS_DBG="$("$TMP_DIR/pos_dbg$EXE_EXT")"
POS_STRESS="$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 "$TMP_DIR/pos_o2$EXE_EXT")"

assert_eq "pos_o2" "$EXP_POS" "$POS_O2"
assert_eq "pos_o0" "$EXP_POS" "$POS_O0"
assert_eq "pos_dbg" "$EXP_POS" "$POS_DBG"
assert_eq "pos_gc_stress" "$EXP_POS" "$POS_STRESS"

if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" -O2 --target js -o "$TMP_DIR/pos.mjs" "$TMP_DIR/pos.sdr"
    assert_eq "pos_js" "$EXP_POS" "$(node "$TMP_DIR/pos.mjs")"
    "$ABS_SIDRA_BIN" -O2 --target wasm-gc -o "$TMP_DIR/pos_wgc.wasm" "$TMP_DIR/pos.sdr"
    assert_eq "pos_wasmgc" "$EXP_POS" "$(node "$TMP_DIR/pos_wgc.mjs")"
fi
echo "PASS [p8_6_positive_and_gc_stress]: CTFE, .rodata IR, GC stress & cross-backend parity passed"

# ---------------------------------------------------------------------------
# 2. Negative Safety Red-Lines (Mutable, Side-Effects, Traps, Fuel, strLitPure)
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/neg_safe.sdr" << 'EOF'
use std.str.{intToStr, boolToStr}
use std.vec.{Vec, vecNew, vecPush, vecGet, vecLen}
use std.map.{Map, mapNew, mapInsert, mapGet}

data MutCellBox { MutCellBox(Cell Int) }

def gCell: Cell Int = cell 10
def gArr: MutArray Int = arrayNew(3, 7)
def gVec: Vec Int = {
    let v = vecNew();
    vecPush(v, 11);
    v
}
def gMap: Map String Int = {
    let m = mapNew();
    mapInsert(m, "k", 22);
    m
}
def gMutBox: MutCellBox = MutCellBox(cell 33)

def gSide1: Int = { printLn("side1"); 100 }
def gPureBetween: Int = 6 * 7
def gDepOnSide: Int = gSide1 + 5
def gSide2: Int = { printLn("side2"); 200 }

def sumDeep(n: Int): Int = if (n <= 0) 0 else n + sumDeep(n - 1)
def gOverFuel: Int = sumDeep(5000)

def gIntMinDiv: Int = ((-9223372036854775807) - 1) / (-1)
def gIntMinRem: Int = ((-9223372036854775807) - 1) % (-1)
def gI32MinDiv: Int32 = (-2147483648i32) / (-1i32)
def gI32MinRem: Int32 = (-2147483648i32) % (-1i32)
def gCondSafePanic: Int = if (false) panic("never") else 77

def main(): Void = {
    // Mutating mutable globals must NOT segfault (must stay writable internal global)
    gCell <- @gCell + 5;
    arraySet(gArr, 1, 99);
    vecPush(gVec, 12);
    mapInsert(gMap, "k2", 23);
    match gMutBox { MutCellBox(c) -> c <- @c + 1 };

    let vg1 = match vecGet(gVec, 1) { Some(v) -> v, None -> 0 };
    let m1 = match mapGet(gMap, "k") { Some(v) -> v, None -> 0 };
    let m2 = match mapGet(gMap, "k2") { Some(v) -> v, None -> 0 };
    let b = match gMutBox { MutCellBox(c) -> @c };
    let iMinOk = gIntMinDiv == ((-9223372036854775807) - 1) && gIntMinRem == 0;
    let i32MinOk = i32ToInt(gI32MinDiv) == (-2147483648) && i32ToInt(gI32MinRem) == 0;

    printLn("mut=" + intToStr(@gCell) + ":" + intToStr(arrayGet(gArr, 1)) + ":" + intToStr(vg1) + ":" + intToStr(vecLen(gVec)) + ":" + intToStr(m1 + m2) + ":" + intToStr(b));
    printLn("vals=" + intToStr(gPureBetween) + ":" + intToStr(gDepOnSide) + ":" + intToStr(gSide2) + ":" + intToStr(gOverFuel) + ":" + intToStr(gCondSafePanic));
    printLn("ov=" + boolToStr(iMinOk) + ":" + boolToStr(i32MinOk))
}
EOF

"$ABS_SIDRA_BIN" -O2 --no-cache -e "$TMP_DIR/neg_safe.sdr" -o "$TMP_DIR/neg_safe.ll"
verify_ir "$TMP_DIR/neg_safe.ll"

"$PYTHON" - "$TMP_DIR/neg_safe.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
for name in ["gCell", "gArr", "gVec", "gMap", "gMutBox", "gSide1", "gDepOnSide", "gSide2", "gOverFuel", "gIntMinDiv", "gI32MinDiv"]:
    assert re.search(rf'@__gval_[^\s=]*{name}\s*=\s*(?:internal|hidden)\s+global\b', ir), f"{name} MUST stay writable global!"
for name in ["gPureBetween", "gCondSafePanic"]:
    assert re.search(rf'@__gval_[^\s=]*{name}\s*=\s*(?:internal|hidden)\s+constant\b', ir), f"{name} should be constant!"
PYEOF

"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/neg_safe.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/neg_safe$EXE_EXT"

EXP_NEG="side1
side2
mut=15:99:12:2:45:34
vals=42:105:200:12502500:77
ov=true:true"

assert_eq "neg_safe_o2" "$EXP_NEG" "$("$TMP_DIR/neg_safe$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" -O2 --target js -o "$TMP_DIR/neg_safe.mjs" "$TMP_DIR/neg_safe.sdr"
    assert_eq "neg_safe_js" "$EXP_NEG" "$(node "$TMP_DIR/neg_safe.mjs")"
    "$ABS_SIDRA_BIN" -O2 --target wasm-gc -o "$TMP_DIR/neg_safe_wgc.wasm" "$TMP_DIR/neg_safe.sdr"
    assert_eq "neg_safe_wasmgc" "$EXP_NEG" "$(node "$TMP_DIR/neg_safe_wgc.mjs")"
fi

# 2b. Runtime trap preservation: div-zero, oob strByteAt, panic must trap at runtime (not compile-time fail/fold)
for CASE in divz oob panic; do
    case "$CASE" in
        divz)
            cat > "$TMP_DIR/trap_$CASE.sdr" << 'EOF'
use std.str.intToStr
def gTrap: Int = 10 / 0
def main(): Void = { printLn("ok:" + intToStr(gTrap)) }
EOF
            ;;
        oob)
            cat > "$TMP_DIR/trap_$CASE.sdr" << 'EOF'
use std.str.intToStr
def gTrap: Int = strByteAt("abc", 9)
def main(): Void = { printLn("ok:" + intToStr(gTrap)) }
EOF
            ;;
        panic)
            cat > "$TMP_DIR/trap_$CASE.sdr" << 'EOF'
use std.str.intToStr
def gTrap: Int = if (true) panic("runtime-boom") else 1
def main(): Void = { printLn("ok:" + intToStr(gTrap)) }
EOF
            ;;
    esac
    "$ABS_SIDRA_BIN" -O2 --no-cache "$TMP_DIR/trap_$CASE.sdr" -o "$TMP_DIR/trap_$CASE$EXE_EXT"
    set +e
    TRAP_OUT="$("$TMP_DIR/trap_$CASE$EXE_EXT" 2>&1)"
    TRAP_RC=$?
    set -e
    if [ "$TRAP_RC" -eq 0 ]; then
        echo "FAIL [trap_$CASE]: expected non-zero exit at runtime, got rc=0 out=$TRAP_OUT" >&2
        exit 1
    fi
done

# 2c. Custom `pub extern "memcmp"` (`strLitPure == false`): string comparison global must NOT fold
cat > "$TMP_DIR/memcmp_guard.sdr" << 'EOF'
use std.str.{intToStr, boolToStr}

pub extern "memcmp" def customMemcmp(a: Ptr, b: Ptr, n: Int): Int32 = 1i32

def gStrEq: Bool = "abc" == "abc"
def gStrMatch: Int = match strSlice("xyz!", 0, 3) {
    "xyz" -> 10,
    _ -> 20,
}
def gIntConst: Int = 21 * 2

def main(): Void = {
    printLn(boolToStr(gStrEq) + ":" + intToStr(gStrMatch) + ":" + intToStr(gIntConst))
}
EOF
"$ABS_SIDRA_BIN" -O2 --no-cache -e "$TMP_DIR/memcmp_guard.sdr" -o "$TMP_DIR/memcmp_guard.ll"
verify_ir "$TMP_DIR/memcmp_guard.ll"
"$PYTHON" - "$TMP_DIR/memcmp_guard.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
assert re.search(r'@__gval_[^\s=]*gStrEq\s*=\s*internal global\b', ir), "gStrEq must NOT fold when memcmp is custom!"
assert re.search(r'@__gval_[^\s=]*gStrMatch\s*=\s*internal global\b', ir), "gStrMatch must NOT fold when memcmp is custom!"
assert re.search(r'@__gval_[^\s=]*gIntConst\s*=\s*internal constant\b', ir), "gIntConst should still bake!"
PYEOF
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/memcmp_guard.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/memcmp_guard$EXE_EXT"
assert_eq "memcmp_guard_run" "true:20:42" "$("$TMP_DIR/memcmp_guard$EXE_EXT")"
echo "PASS [p8_6_negative_redlines]: mutable, side-effects, traps, fuel, and memcmp strLitPure guards passed"

# ---------------------------------------------------------------------------
# 3. Multi-CGU (`--jobs 4`) + `-g`
# ---------------------------------------------------------------------------
mkdir -p "$TMP_DIR/mcgu/src"
cat > "$TMP_DIR/mcgu/sidra.toml" << 'EOF'
name = "p86_mcgu"
version = "0.1.0"
entry = "src/main.sdr"
EOF

cat > "$TMP_DIR/mcgu/src/table.sdr" << 'EOF'
use std.option.{Option, Some, None}

def makeNums(n: Int): List Int =
    if (n <= 0) Nil else Cons(n * 10, makeNums(n - 1))

pub def cBakedTable: List Int = makeNums(6)
pub def cBakedPair: (Int, Option String) = (100 + 23, Some("mcgu"))
pub def gMutCounter: Cell Int = cell 5

pub def sumBaked(): Int = {
    let rec = (xs: List Int) -> match xs { Nil -> 0, Cons(h, t) -> h + rec(t) };
    rec(cBakedTable)
}
EOF

# Add extra modules so fnCount > 16 triggers multi-CGU emission cleanly
for K in 1 2 3 4; do
cat > "$TMP_DIR/mcgu/src/mod$K.sdr" << EOF
use table.{cBakedTable, cBakedPair, gMutCounter, sumBaked}
def f${K}_a(x: Int): Int = x + $K
def f${K}_b(x: Int): Int = f${K}_a(x) * 2
def f${K}_c(x: Int): Int = f${K}_b(x) + 1
def f${K}_d(x: Int): Int = f${K}_c(x) - 1
pub def readMod${K}(): Int = {
    let (n, opt) = cBakedPair;
    let s = match opt { Some(_) -> 1, None -> 0 };
    f${K}_d(n) + s + sumBaked() + @gMutCounter
}
EOF
done

cat > "$TMP_DIR/mcgu/src/main.sdr" << 'EOF'
use std.str.intToStr
use table.{cBakedPair, gMutCounter}
use mod1.readMod1
use mod2.readMod2
use mod3.readMod3
use mod4.readMod4

def main(): Void = {
    gMutCounter <- @gMutCounter + 2;
    let (n, _) = cBakedPair;
    printLn(intToStr(n + readMod1() + readMod2() + readMod3() + readMod4()))
}
EOF
# Keep this fixture above the single-CGU cutoff after reachability DCE.
awk 'BEGIN { for (i=1; i<=16; i++) print "pub def api" i "(x: Int): Int = x + " i }' >> "$TMP_DIR/mcgu/src/main.sdr"

cat > "$TMP_DIR/mcgu_cc_wrap.sh" << 'EOF'
#!/bin/sh
is_ir=0
ir_src=""
for arg in "$@"; do
    if [ "$is_ir" -eq 1 ]; then ir_src="$arg"; is_ir=0
    elif [ "$arg" = "ir" ]; then is_ir=1; fi
done
if [ -n "$ir_src" ] && [ -n "${P86_IR_LOG_DIR:-}" ]; then
    mkdir -p "$P86_IR_LOG_DIR"
    tmp_ir="$P86_IR_LOG_DIR/cgu_$$_$(date +%s).ll"
    if [ "$ir_src" = "-" ]; then cat > "$tmp_ir"; exec "$REAL_CC" "$@" < "$tmp_ir"
    elif [ -f "$ir_src" ]; then cp "$ir_src" "$tmp_ir"; fi
fi
exec "$REAL_CC" "$@"
EOF
chmod +x "$TMP_DIR/mcgu_cc_wrap.sh"
mkdir -p "$TMP_DIR/mcgu_irs"

if [ -z "$EXE_EXT" ]; then
    (cd "$TMP_DIR/mcgu" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$TMP_DIR/mcgu_cache" REAL_CC="$CC" P86_IR_LOG_DIR="$TMP_DIR/mcgu_irs" \
        CC="$TMP_DIR/mcgu_cc_wrap.sh" "$ABS_SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/mcgu/app$EXE_EXT")

    "$PYTHON" - "$TMP_DIR/mcgu_irs" "$OPT_BIN" << 'PYEOF'
import glob, os, re, subprocess, sys
ir_dir, opt_bin = sys.argv[1], sys.argv[2]
lls = sorted(glob.glob(os.path.join(ir_dir, "*.ll")))
assert len(lls) >= 2, f"expected multi-CGU IR files, got {lls}"
boot_ll = None
nonboot_lls = []
for p in lls:
    if opt_bin:
        subprocess.check_call([opt_bin, "-passes=verify", "-disable-output", p])
    txt = open(p, encoding="utf-8").read()
    if "__boot" in os.path.basename(p) or "@__sidra_main" in txt:
        boot_ll = txt
    else:
        nonboot_lls.append(txt)

assert boot_ll is not None, "missing boot CGU"
assert re.search(r'@__gval_[^\s=]*cBakedTable\s*=\s*hidden constant\b', boot_ll), "boot CGU must emit hidden constant for cBakedTable"
assert re.search(r'@__gval_[^\s=]*cBakedPair\s*=\s*hidden constant\b', boot_ll), "boot CGU must emit hidden constant for cBakedPair"
assert re.search(r'@__gval_[^\s=]*gMutCounter\s*=\s*hidden global\b', boot_ll), "boot CGU must emit hidden global for gMutCounter"

nonboot_all = "\n".join(nonboot_lls)
assert re.search(r'@__gval_[^\s=]*cBakedPair\s*=\s*external hidden constant\b', nonboot_all), "non-boot CGU must declare external hidden constant for cBakedPair"
assert re.search(r'@__gval_[^\s=]*gMutCounter\s*=\s*external hidden global\b', nonboot_all), "non-boot CGU must declare external hidden global for gMutCounter"
PYEOF
else
    (cd "$TMP_DIR/mcgu" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$TMP_DIR/mcgu_cache" "$ABS_SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/mcgu/app$EXE_EXT")
fi

# Expected:
# cBakedPair.n = 123, sumBaked = 210, @gMutCounter = 7
# fK_d(123) = (123 + K)*2 -> 248, 250, 252, 254
# readModK = fK_d(123) + 1 + 210 + 7 = fK_d(123) + 218 -> 466, 468, 470, 472 (sum = 1876)
# total = 123 + 1876 = 1999
MCGU_OUT="$("$TMP_DIR/mcgu/app$EXE_EXT")"
assert_eq "mcgu_o2" "1999" "$MCGU_OUT"

(cd "$TMP_DIR/mcgu" && SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build -g --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/mcgu/app_dbg$EXE_EXT")
assert_eq "mcgu_dbg" "1999" "$("$TMP_DIR/mcgu/app_dbg$EXE_EXT")"

# ---------------------------------------------------------------------------
# 5. P0 Regression: <8B Boxed `.rodata` Padding (TinyOpt / TinyI32Opt / FiveTiny) + GC Stress + ASan
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/tiny_rodata.sdr" << 'EOF'
use std.str.{intToStr, i32ToStr, boolToStr}
use sys.gc.{trim as gcTrim}

data TinyOpt {
    TNone,
    TSome(Bool),
}

data TinyI32Opt {
    INone,
    ISome(Int32),
}

// 5-variant ADT with a >32B branch guarantees boxed `.rodata` allocation (tag + 1B/4B payload)
data FiveTiny {
    FT0,
    FTBool(Bool),
    FTI32(Int32),
    FT3,
    FTBig(Int, Int, Int, Int),
}

def gTinyNone: TinyOpt = TNone
def gTinyTrue: TinyOpt = TSome(true)
def gTinyFalse: TinyOpt = TSome(false)
def gI32None: TinyI32Opt = INone
def gI32Pos: TinyI32Opt = ISome(42i32)
def gI32Neg: TinyI32Opt = ISome(-7i32)
def gFiveBool: FiveTiny = FTBool(true)
def gFiveI32: FiveTiny = FTI32(42i32)

def readTinyBool(opt: TinyOpt): Int = match opt {
    TNone -> -1,
    TSome(b) -> if (b) 1 else 0,
}

def readTinyI32(opt: TinyI32Opt): Int32 = match opt {
    INone -> -1i32,
    ISome(v) -> v,
}

def readFiveTiny(ft: FiveTiny): Int = match ft {
    FT0 -> 0,
    FTBool(b) -> if (b) 10 else 1,
    FTI32(v) -> i32ToInt(v),
    FT3 -> 3,
    FTBig(a, _, _, _) -> a,
}

def main(): Void = {
    let acc = for (acc = 0, i = 0) {
        if (i < 500) {
            let a = readTinyBool(if (i % 3 == 0) gTinyNone else if (i % 2 == 0) gTinyTrue else gTinyFalse);
            let b = i32ToInt(readTinyI32(if (i % 5 == 0) gI32None else if (i % 2 == 0) gI32Pos else gI2NegFix));
            let c = readFiveTiny(if (i % 2 == 0) gFiveBool else gFiveI32);
            let acc = acc + a + b + c;
            if (i % 100 == 0) gcTrim();
            continue(acc, i + 1)
        } else acc
    };
    printLn(intToStr(readTinyBool(gTinyNone)) + ":" + intToStr(readTinyBool(gTinyTrue)) + ":" + intToStr(readTinyBool(gTinyFalse))
        + "|" + i32ToStr(readTinyI32(gI32None)) + ":" + i32ToStr(readTinyI32(gI32Pos)) + ":" + i32ToStr(readTinyI32(gI32Neg))
        + "|" + intToStr(readFiveTiny(gFiveBool)) + ":" + intToStr(readFiveTiny(gFiveI32))
        + "|" + intToStr(acc))
}
EOF
sed 's/gI2NegFix/gI32Neg/' "$TMP_DIR/tiny_rodata.sdr" > "$TMP_DIR/tiny_rodata_fixed.sdr"
mv "$TMP_DIR/tiny_rodata_fixed.sdr" "$TMP_DIR/tiny_rodata.sdr"

"$ABS_SIDRA_BIN" -O2 --no-cache -e "$TMP_DIR/tiny_rodata.sdr" -o "$TMP_DIR/tiny_rodata.ll"
verify_ir "$TMP_DIR/tiny_rodata.ll"

"$PYTHON" - "$TMP_DIR/tiny_rodata.ll" "$OPT_BIN" << 'PYEOF'
import re, subprocess, sys
ll_path, opt_bin = sys.argv[1], sys.argv[2]
ir = open(ll_path, encoding="utf-8").read()

for name in ["gTinyNone", "gTinyTrue", "gTinyFalse", "gI32None", "gI32Pos", "gI32Neg", "gFiveBool", "gFiveI32"]:
    assert re.search(rf'@__gval_[^\s=]*{name}\s*=\s*(?:internal|hidden)\s+constant\b', ir), f"{name} must bake as constant!"

def extract_first_type(s):
    s = s.lstrip()
    if s.startswith("{"):
        depth, i = 0, 0
        while i < len(s):
            if s[i] == "{": depth += 1
            elif s[i] == "}":
                depth -= 1
                if depth == 0:
                    return s[:i + 1]
            i += 1
    return s.split()[0]

def llvm_scalar_size(t):
    t = t.strip()
    if t in ("i1", "i8"): return (1, 1)
    if t in ("i16",): return (2, 2)
    if t in ("i32", "float"): return (4, 4)
    if t in ("i64", "double", "ptr"): return (8, 8)
    m = re.match(r'^\[(\d+)\s+x\s+(.+)\]$', t)
    if m:
        cnt, elem = int(m.group(1)), m.group(2)
        sz, al = llvm_scalar_size(elem)
        return (cnt * sz, al)
    if t.startswith("{") and t.endswith("}"):
        inner = t[1:-1].strip()
        if not inner: return (0, 1)
        fields, cur, depth = [], [], 0
        for ch in inner:
            if ch in "{[<": depth += 1
            elif ch in "}]>": depth -= 1
            if ch == "," and depth == 0:
                fields.append("".join(cur).strip()); cur = []
            else:
                cur.append(ch)
        fields.append("".join(cur).strip())
        off, max_al = 0, 1
        for f in fields:
            fsz, fal = llvm_scalar_size(f)
            off = (off + fal - 1) // fal * fal + fsz
            if fal > max_al: max_al = fal
        return ((off + max_al - 1) // max_al * max_al, max_al)
    raise AssertionError(f"unexpected llvm type in .rodata: {t}")

rodata_defs = []
for line in ir.splitlines():
    m = re.match(r'^(@\.rodata\.\d+(?:\.raw)?)\s*=\s*private unnamed_addr constant\s+(.+),\s*align\s+8$', line)
    if m:
        rodata_defs.append((m.group(1), extract_first_type(m.group(2))))

assert len(rodata_defs) >= 2, f"expected >= 2 .rodata constants for FiveTiny, got {rodata_defs}"
for sym, ty in rodata_defs:
    sz, _ = llvm_scalar_size(ty)
    assert sz >= 8, f"{sym} has unsafe size {sz} < 8 ({ty})"

# Inject dereferenceable_or_null(8) align 8 on readFiveTiny ptr parameter and verify with opt
deref_ir = re.sub(
    r'(define internal (?:fastcc )?[^\n(]*@[^\n(]*readFiveTiny[^\n(]*\()ptr ([^)]*\))',
    lambda m: m.group(1) + ('ptr readonly dereferenceable_or_null(8) align 8 ' + re.sub(r'\bdereferenceable(?:_or_null)?\(\d+\)\s*', '', m.group(2))),
    ir,
)
with open(ll_path + ".deref.ll", "w", encoding="utf-8") as f:
    f.write(deref_ir)
if opt_bin:
    subprocess.check_call([opt_bin, "-passes=verify", "-disable-output", ll_path + ".deref.ll"])
PYEOF

"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/tiny_rodata.ll.deref.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/tiny_rodata$EXE_EXT"
EXP_TINY="-1:1:0|-1:42:-7|10:42|19899"
TINY_STRESS="$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 "$TMP_DIR/tiny_rodata$EXE_EXT")"
assert_eq "tiny_rodata_gc_stress" "$EXP_TINY" "$TINY_STRESS"

# Run ASan check over dereferenceable_or_null(8) read of baked TinyOpt/TinyI32Opt/FiveTiny
# Align flags & ASAN_OPTIONS with tests/run_sanitizers.sh (no mixed non-ASan runtime fake stack)
if [ "$IS_WIN" -eq 0 ] && [ -f runtime/src/runtime.sdr ] && "$CC" $HOST_CC_TARGET -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fsanitize-address-use-after-return=never -fno-sanitize-recover=all -x c - -o "$TMP_DIR/asan_probe" >/dev/null 2>&1 << 'CEOF'
int main(void) { return 0; }
CEOF
then
    ASAN_CC_FLAGS="$HOST_CC_TARGET -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fsanitize-address-use-after-return=never -fno-sanitize-recover=all"
    ASAN_RT_CFLAGS="$ASAN_CC_FLAGS -Iruntime/include"
    # Emit freestanding runtime IR and compile ASan objects in bounded 2-way batches
    # so we cut serial tail without oversubscribing concurrent test pool workers.
    _p86_build_rt_mod() {
        _rmod="$1"
        "$ABS_SIDRA_BIN" --freestanding --no-project --src-root runtime/src -e "runtime/src/${_rmod}.sdr" -o "$TMP_DIR/p86_rt_${_rmod}.ll"
        sed 's/^\(define .*\) nounwind {/\1 nounwind sanitize_address {/' "$TMP_DIR/p86_rt_${_rmod}.ll" > "$TMP_DIR/p86_rt_${_rmod}_asan.ll"
        "$CC" $ASAN_CC_FLAGS -Wno-override-module -x ir -c "$TMP_DIR/p86_rt_${_rmod}_asan.ll" -o "$TMP_DIR/p86_asan_${_rmod}.o"
    }
    _p86_wait_pair() {
        set +e
        wait "$1"; _rc1=$?
        wait "$2"; _rc2=$?
        set -e
        [ "$_rc1" -eq 0 ] && [ "$_rc2" -eq 0 ]
    }
    _p86_build_rt_mod runtime & _p1=$!
    _p86_build_rt_mod conc & _p2=$!
    _p86_wait_pair "$_p1" "$_p2"
    _p86_build_rt_mod sys_fs
    "$CC" $ASAN_RT_CFLAGS -c runtime/sdr_pal.c -o "$TMP_DIR/p86_asan_sdr_pal.o" & _p1=$!
    "$CC" $ASAN_RT_CFLAGS -c runtime/sdr_os_fs.c -o "$TMP_DIR/p86_asan_sdr_os_fs.o" & _p2=$!
    _p86_wait_pair "$_p1" "$_p2"
    "$CC" $ASAN_RT_CFLAGS -c runtime/sdr_os_net.c -o "$TMP_DIR/p86_asan_sdr_os_net.o" & _p1=$!
    "$CC" $ASAN_RT_CFLAGS -c runtime/sdr_os_poll.c -o "$TMP_DIR/p86_asan_sdr_os_poll.o" & _p2=$!
    _p86_wait_pair "$_p1" "$_p2"
    "$CC" $ASAN_RT_CFLAGS -c runtime/sdr_os_proc.c -o "$TMP_DIR/p86_asan_sdr_os_proc.o"
    ar rcs "$TMP_DIR/p86_libsidra_rt_asan.a" "$TMP_DIR"/p86_asan_*.o

    "$PYTHON" - "$TMP_DIR/tiny_rodata.ll.deref.ll" "$TMP_DIR/tiny_rodata_asan.ll" << 'PYEOF'
import re, sys
txt = open(sys.argv[1], encoding="utf-8").read()
txt = re.sub(r'^(define [^\n]+)\s+\{\s*$', r'\1 sanitize_address {', txt, flags=re.M)
open(sys.argv[2], "w", encoding="utf-8").write(txt)
PYEOF
    "$CC" $ASAN_CC_FLAGS -Wno-override-module $HOST_CC_PTHREAD \
        -x ir "$TMP_DIR/tiny_rodata_asan.ll" -x none "$TMP_DIR/p86_libsidra_rt_asan.a" $HOST_CC_LIBS -o "$TMP_DIR/tiny_rodata_asan$EXE_EXT"
    TINY_ASAN="$(ASAN_OPTIONS="detect_stack_use_after_return=0:detect_leaks=0:halt_on_error=1" UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" "$TMP_DIR/tiny_rodata_asan$EXE_EXT")"
    assert_eq "tiny_rodata_asan" "$EXP_TINY" "$TINY_ASAN"
fi

# ---------------------------------------------------------------------------
# 6. P1 Regression: Nominal Type Immutability (D1..D12 Doubling + Non-Regular NonReg a)
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/poly_nominal.sdr" << 'EOF'
use std.str.intToStr

data D12 a { D12Stop(Int), D12(a) }
data D11 a { D11Stop(Int), D11(D12 (a, a)) }
data D10 a { D10Stop(Int), D10(D11 (a, a)) }
data D9 a  { D9Stop(Int),  D9(D10 (a, a)) }
data D8 a  { D8Stop(Int),  D8(D9 (a, a)) }
data D7 a  { D7Stop(Int),  D7(D8 (a, a)) }
data D6 a  { D6Stop(Int),  D6(D7 (a, a)) }
data D5 a  { D5Stop(Int),  D5(D6 (a, a)) }
data D4 a  { D4Stop(Int),  D4(D5 (a, a)) }
data D3 a  { D3Stop(Int),  D3(D4 (a, a)) }
data D2 a  { D2Stop(Int),  D2(D3 (a, a)) }
data D1 a  { D1Stop(Int),  D1(D2 (a, a)) }

data NonReg a { NR(a, List (NonReg (a, a))) }
data BadPoly a { BLeaf(a), BStep(MutArray Int, BadPoly a) }

def sumNonReg(n: NonReg Int): Int = match n {
    NR(v, Cons(NR((a, b), _), _)) -> v + a + b,
    NR(v, _) -> v,
}

def gD1Val: D1 Int = D1(D2(D3Stop(19)))
def gD12Val: D12 Int = D12(23)
def gNonRegCtfe: Int = sumNonReg(NR(4, Cons(NR((2, 4), Nil), Nil)))
def gBadPoly: BadPoly Int = BLeaf(7)

def main(): Void = {
    let d1v = match gD1Val {
        D1Stop(x) -> x,
        D1(d2) -> match d2 {
            D2Stop(x) -> x,
            D2(d3) -> match d3 { D3Stop(x) -> x, D3(_) -> -1 },
        },
    };
    let d12v = match gD12Val { D12Stop(x) -> x, D12(x) -> x };
    let badv = match gBadPoly { BLeaf(x) -> x, BStep(_, _) -> -1 };
    printLn(intToStr(d1v) + ":" + intToStr(d12v) + ":" + intToStr(gNonRegCtfe) + ":" + intToStr(badv))
}
EOF

"$ABS_SIDRA_BIN" -O2 --no-cache -e "$TMP_DIR/poly_nominal.sdr" -o "$TMP_DIR/poly_nominal.ll"
verify_ir "$TMP_DIR/poly_nominal.ll"

"$PYTHON" - "$TMP_DIR/poly_nominal.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
for name in ["gD1Val", "gD12Val", "gNonRegCtfe"]:
    assert re.search(rf'@__gval_[^\s=]*{name}\s*=\s*(?:internal|hidden)\s+constant\b', ir), f"{name} should be baked as constant!"
assert re.search(r'@__gval_[^\s=]*gBadPoly\s*=\s*(?:internal|hidden)\s+global\b', ir), "gBadPoly reaches MutArray via BadPoly and MUST stay mutable global!"
PYEOF

"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/poly_nominal.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/poly_nominal$EXE_EXT"
EXP_POLY="19:23:10:7"
assert_eq "poly_nominal_o2" "$EXP_POLY" "$("$TMP_DIR/poly_nominal$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" -O2 --target js -o "$TMP_DIR/poly_nominal.mjs" "$TMP_DIR/poly_nominal.sdr"
    assert_eq "poly_nominal_js" "$EXP_POLY" "$(node "$TMP_DIR/poly_nominal.mjs")"
    "$ABS_SIDRA_BIN" -O2 --target wasm-gc -o "$TMP_DIR/poly_nominal_wgc.wasm" "$TMP_DIR/poly_nominal.sdr"
    assert_eq "poly_nominal_wasmgc" "$EXP_POLY" "$(node "$TMP_DIR/poly_nominal_wgc.mjs")"
fi

# ---------------------------------------------------------------------------
# 7. P1 Regression: TmBin / TmUn Fuel Accounting (8192 Budget Enforced)
# ---------------------------------------------------------------------------
"$PYTHON" - "$TMP_DIR/bin_fuel.sdr" << 'PYEOF'
import sys
def mk_bin_tree(depth, neg_toggle=False):
    if depth == 0:
        return "(-x)" if neg_toggle else "x"
    l = mk_bin_tree(depth - 1, False)
    r = mk_bin_tree(depth - 1, not neg_toggle)
    return f"({l} + {r})"

with open(sys.argv[1], "w", encoding="utf-8") as f:
    f.write("use std.str.intToStr\n")
    # Small recursive helper prevents Core copy-prop from folding away TmBin/TmUn before CTFE
    f.write("def ctfeSeed(n: Int): Int = if (n <= 0) 1 else ctfeSeed(n - 1)\n")
    f.write('def mkStrAcc(n: Int, acc: String): String = if (n <= 0) acc else mkStrAcc(n - 1, acc + "0123456789abcdef")\n')
    f.write(f"def gBinFit: Int = {{ let x = ctfeSeed(4); {mk_bin_tree(10)} }}\n")
    f.write(f"def gBinOver: Int = {{ let x = ctfeSeed(4); {mk_bin_tree(14)} }}\n")
    f.write('def gStrBudgetFit: Int = strLen(mkStrAcc(20, ""))\n')
    f.write('def gStrBudgetOver: Int = strLen(mkStrAcc(95, ""))\n')
    f.write('def main(): Void = printLn(intToStr(gBinFit) + ":" + intToStr(gBinOver) + ":" + intToStr(gStrBudgetFit) + ":" + intToStr(gStrBudgetOver))\n')
PYEOF

"$ABS_SIDRA_BIN" -O2 --no-cache -e "$TMP_DIR/bin_fuel.sdr" -o "$TMP_DIR/bin_fuel.ll"
verify_ir "$TMP_DIR/bin_fuel.ll"
"$PYTHON" - "$TMP_DIR/bin_fuel.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
assert re.search(r'@__gval_[^\s=]*gBinFit\s*=\s*(?:internal|hidden)\s+constant\b', ir), "gBinFit should fit in 8192 fuel and fold!"
assert re.search(r'@__gval_[^\s=]*gStrBudgetFit\s*=\s*(?:internal|hidden)\s+constant\b', ir), "gStrBudgetFit should fold cleanly!"
assert re.search(r'@__gval_[^\s=]*gBinOver\s*=\s*(?:internal|hidden)\s+global\b', ir), "gBinOver (>8192 fuel) must exceed fuel and stay global!"
assert re.search(r'@__gval_[^\s=]*gStrBudgetOver\s*=\s*(?:internal|hidden)\s+global\b', ir), "gStrBudgetOver (>65536 intermediate str bytes) must abort live and stay global!"
PYEOF
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/bin_fuel.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/bin_fuel$EXE_EXT"
assert_eq "bin_fuel_o2" "342:5462:320:1520" "$("$TMP_DIR/bin_fuel$EXE_EXT")"

# ---------------------------------------------------------------------------
# 8. P0-1 Regression: Global Init Order Preservation (Earlier Runtime Reader of Later Global)
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/init_order.sdr" << 'EOF'
use std.str.intToStr

def readLater(): Int = later
def observeLater(): Int = {
    let a = readLater();
    printLn(intToStr(a));
    a
}

def gObserve: Int = observeLater()
def later: Int = 42
def gAfterSafe: Int = later + 8

def main(): Void = {
    printLn(intToStr(gObserve) + ":" + intToStr(readLater()) + ":" + intToStr(gAfterSafe))
}
EOF

"$ABS_SIDRA_BIN" -O2 --no-cache -e "$TMP_DIR/init_order.sdr" -o "$TMP_DIR/init_order.ll"
verify_ir "$TMP_DIR/init_order.ll"
"$PYTHON" - "$TMP_DIR/init_order.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
for name in ["gObserve", "later"]:
    assert re.search(rf'@__gval_[^\s=]*{name}\s*=\s*(?:internal|hidden)\s+global\b', ir), f"{name} MUST remain runtime-initialized global!"
assert re.search(r'@__gval_[^\s=]*gAfterSafe\s*=\s*(?:internal|hidden)\s+constant\b', ir), "gAfterSafe (not observed before init) should still bake as constant!"
PYEOF

"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/init_order.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/init_order_o2$EXE_EXT"
"$ABS_SIDRA_BIN" -O0 --no-cache "$TMP_DIR/init_order.sdr" -o "$TMP_DIR/init_order_o0$EXE_EXT"
EXP_ORDER="0
0:42:50"
assert_eq "init_order_o2" "$EXP_ORDER" "$("$TMP_DIR/init_order_o2$EXE_EXT")"
assert_eq "init_order_o0" "$EXP_ORDER" "$("$TMP_DIR/init_order_o0$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" -O2 --target wasm-gc -o "$TMP_DIR/init_order_wgc.wasm" "$TMP_DIR/init_order.sdr"
    assert_eq "init_order_wasmgc" "$EXP_ORDER" "$(node "$TMP_DIR/init_order_wgc.mjs")"
fi

# Boxed List observed before its init position on Native (-O0 & -O2) must evaluate Nil (0), not pre-baked sum
cat > "$TMP_DIR/init_order_boxed.sdr" << 'EOF'
use std.str.intToStr
def sumList(xs: List Int): Int = match xs { Nil -> 0, Cons(h, t) -> h + sumList(t) }
def readList(): Int = sumList(laterList)
def gObs: Int = readList()
def laterList: List Int = [10, 20, 30]
def main(): Void = printLn(intToStr(gObs) + ":" + intToStr(readList()))
EOF
"$ABS_SIDRA_BIN" -O2 --no-cache -e "$TMP_DIR/init_order_boxed.sdr" -o "$TMP_DIR/init_order_boxed.ll"
verify_ir "$TMP_DIR/init_order_boxed.ll"
"$PYTHON" - "$TMP_DIR/init_order_boxed.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
assert re.search(r'@__gval_[^\s=]*laterList\s*=\s*(?:internal|hidden)\s+global\b', ir), "laterList observed before init MUST remain runtime global!"
PYEOF
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/init_order_boxed.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/init_order_boxed_o2$EXE_EXT"
"$ABS_SIDRA_BIN" -O0 --no-cache "$TMP_DIR/init_order_boxed.sdr" -o "$TMP_DIR/init_order_boxed_o0$EXE_EXT"
assert_eq "init_order_boxed_o2" "0:60" "$("$TMP_DIR/init_order_boxed_o2$EXE_EXT")"
assert_eq "init_order_boxed_o0" "0:60" "$("$TMP_DIR/init_order_boxed_o0$EXE_EXT")"

# Also check conservative halt of later constant baking after user extern / closure call
cat > "$TMP_DIR/init_order_extern.sdr" << 'EOF'
use std.str.intToStr
pub extern "p86_ext_cb_check" def extCheck(): Int

pub extern "p86_read_cb_later" def readCbLater(): Int = cbLater

def gExtFirst: Int = extCheck()
def cbLater: Int = 77

def main(): Void = printLn(intToStr(gExtFirst) + ":" + intToStr(cbLater))
EOF
"$ABS_SIDRA_BIN" -O2 --no-cache -e "$TMP_DIR/init_order_extern.sdr" -o "$TMP_DIR/init_order_extern.ll"
verify_ir "$TMP_DIR/init_order_extern.ll"
"$PYTHON" - "$TMP_DIR/init_order_extern.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
assert re.search(r'@__gval_[^\s=]*cbLater\s*=\s*(?:internal|hidden)\s+global\b', ir), "cbLater after user extern + @c_export MUST remain runtime global!"
PYEOF

# Closure passed to spawn (await(spawn(() -> observeLater()))) must trace cls.clsEntry and preserve later init order
cat > "$TMP_DIR/init_order_spawn.sdr" << 'EOF'
use std.str.intToStr
use std.conc.{spawn, await}

def observeLater(): Int = later
def first: Int = await(spawn(() -> observeLater()))
def later: Int = 42

def main(): Void = printLn(intToStr(first) + ":" + intToStr(later))
EOF

"$ABS_SIDRA_BIN" -O2 --no-cache -e "$TMP_DIR/init_order_spawn.sdr" -o "$TMP_DIR/init_order_spawn.ll"
verify_ir "$TMP_DIR/init_order_spawn.ll"
"$PYTHON" - "$TMP_DIR/init_order_spawn.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
assert re.search(r'@__gval_[^\s=]*later\s*=\s*(?:internal|hidden)\s+global\b', ir), "later observed via spawn(cls) MUST remain internal/hidden global!"
PYEOF
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/init_order_spawn.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/init_order_spawn_o2$EXE_EXT"
"$ABS_SIDRA_BIN" -O0 --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/init_order_spawn.sdr" -o "$TMP_DIR/init_order_spawn_o0$EXE_EXT"
assert_eq "init_order_spawn_o2" "0:42" "$("$TMP_DIR/init_order_spawn_o2$EXE_EXT")"
assert_eq "init_order_spawn_o0" "0:42" "$("$TMP_DIR/init_order_spawn_o0$EXE_EXT")"

# ---------------------------------------------------------------------------
# 9. P0-2 Regression: `@.rodata.N` Collision Avoidance with `extern ".rodata.0"`
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/rodata_clash.sdr" << 'EOF'
use std.str.intToStr

pub extern ".rodata.0" def cExtRodataZero(n: Int): Int

data BoxTree {
    BTZero,
    BTNode(Int, BoxTree, BoxTree),
}

def gBoxTree: BoxTree = BTNode(5, BTNode(2, BTZero, BTZero), BTZero)

def sumTree(t: BoxTree): Int = match t {
    BTZero -> 0,
    BTNode(v, l, r) -> v + sumTree(l) + sumTree(r),
}

def main(): Void = printLn(intToStr(cExtRodataZero(sumTree(gBoxTree))))
EOF

cat > "$TMP_DIR/rodata_ext_stub.ll" << 'EOF'
define i64 @.rodata.0(i64 %n) {
  %r = add i64 %n, 100
  ret i64 %r
}
EOF
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir -c "$TMP_DIR/rodata_ext_stub.ll" -o "$TMP_DIR/rodata_ext_stub.o"
"$ABS_SIDRA_BIN" -O2 --no-cache -e "$TMP_DIR/rodata_clash.sdr" -o "$TMP_DIR/rodata_clash.ll"
verify_ir "$TMP_DIR/rodata_clash.ll"
"$PYTHON" - "$TMP_DIR/rodata_clash.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
assert "declare i64 @.rodata.0(" in ir, "missing extern declare @.rodata.0"
assert not re.search(r'^@\.rodata\.0\s*=\s*private unnamed_addr constant', ir, re.M), "@.rodata.0 collided with extern symbol!"
assert re.search(r'^@\.rodata\.[1-9]\d*(?:\.raw)?\s*=\s*private unnamed_addr constant', ir, re.M), "expected non-colliding @.rodata.N (>= 1)"
PYEOF
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/rodata_clash.ll" -x none "$TMP_DIR/rodata_ext_stub.o" "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/rodata_clash$EXE_EXT"
assert_eq "rodata_clash_o2" "107" "$("$TMP_DIR/rodata_clash$EXE_EXT")"

# ---------------------------------------------------------------------------
# 10. P0-3 Regression: JS Bool Bitwise (`&`/`|`/`^`) Parity (`-O0` vs `-O2` vs WasmGC)
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/bool_bit.sdr" << 'EOF'
use std.str.{boolToStr, intToStr}

def gBitAnd: Bool = ((true & true) == true)
def gBitOr: Bool = ((true | false) == true)
def gBitXor: Bool = ((true ^ false) == true)
def gBitXorEq: Bool = ((true ^ true) == false)

def stepEval(log: Cell Int, code: Int, v: Bool): Bool = {
    log <- @log * 10 + code;
    v
}

def runRt(a: Bool, b: Bool): String = {
    let log = cell 0;
    let r1 = (stepEval(log, 1, a) & stepEval(log, 2, b)) == true;
    let r2 = (stepEval(log, 3, a) | stepEval(log, 4, b)) == false;
    let r3 = (stepEval(log, 5, a) ^ stepEval(log, 6, b)) == true;
    boolToStr(r1) + ":" + boolToStr(r2) + ":" + boolToStr(r3) + ":" + intToStr(@log)
}

def main(): Void = {
    printLn(boolToStr(gBitAnd) + ":" + boolToStr(gBitOr) + ":" + boolToStr(gBitXor) + ":" + boolToStr(gBitXorEq)
        + "|" + runRt(true, true) + "|" + runRt(true, false))
}
EOF
EXP_BOOLBIT="true:true:true:true|true:false:false:123456|false:false:true:123456"
"$ABS_SIDRA_BIN" -O2 --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/bool_bit.sdr" -o "$TMP_DIR/bool_bit_o2$EXE_EXT"
"$ABS_SIDRA_BIN" -O0 --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/bool_bit.sdr" -o "$TMP_DIR/bool_bit_o0$EXE_EXT"
assert_eq "bool_bit_o2" "$EXP_BOOLBIT" "$("$TMP_DIR/bool_bit_o2$EXE_EXT")"
assert_eq "bool_bit_o0" "$EXP_BOOLBIT" "$("$TMP_DIR/bool_bit_o0$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" -O2 --target js -o "$TMP_DIR/bool_bit_o2.mjs" "$TMP_DIR/bool_bit.sdr"
    "$ABS_SIDRA_BIN" -O0 --target js -o "$TMP_DIR/bool_bit_o0.mjs" "$TMP_DIR/bool_bit.sdr"
    assert_eq "bool_bit_js_o2" "$EXP_BOOLBIT" "$(node "$TMP_DIR/bool_bit_o2.mjs")"
    assert_eq "bool_bit_js_o0" "$EXP_BOOLBIT" "$(node "$TMP_DIR/bool_bit_o0.mjs")"
    "$ABS_SIDRA_BIN" -O2 --target wasm-gc -o "$TMP_DIR/bool_bit_wgc.wasm" "$TMP_DIR/bool_bit.sdr"
    assert_eq "bool_bit_wasmgc" "$EXP_BOOLBIT" "$(node "$TMP_DIR/bool_bit_wgc.mjs")"
fi

# ---------------------------------------------------------------------------
# 11. P1-1 Regression: Incremental CGU Pre-Cache Invalidation on Global Baked <-> Runtime Flip
# ---------------------------------------------------------------------------
mkdir -p "$TMP_DIR/cgu_flip/src"
cat > "$TMP_DIR/cgu_flip/sidra.toml" << 'EOF'
[package]
name = "cgu_flip"
version = "0.1.0"
EOF
cat > "$TMP_DIR/cgu_flip/src/reader.sdr" << 'EOF'
use defs.{gSharedVal}
pub def readPlus(x: Int): Int = gSharedVal + x
EOF
cat > "$TMP_DIR/cgu_flip/src/defs.sdr" << 'EOF'
pub def gSharedVal: Int = 42
EOF
cat > "$TMP_DIR/cgu_flip/src/main.sdr" << 'EOF'
use std.str.intToStr
use reader.readPlus
def main(): Void = printLn(intToStr(readPlus(8)))
EOF

(cd "$TMP_DIR/cgu_flip" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$TMP_DIR/cgu_flip_cache" "$ABS_SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/cgu_flip/app1$EXE_EXT")
assert_eq "cgu_flip_1" "50" "$("$TMP_DIR/cgu_flip/app1$EXE_EXT")"

# Flip gSharedVal from baked constant (42) to runtime-initialized (same Int type!) without touching reader.sdr
cat > "$TMP_DIR/cgu_flip/src/defs.sdr" << 'EOF'
pub def gSharedVal: Int = {
    printLn("init-rt");
    99
}
EOF
(cd "$TMP_DIR/cgu_flip" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$TMP_DIR/cgu_flip_cache" "$ABS_SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/cgu_flip/app2$EXE_EXT")
EXP_FLIP2="init-rt
107"
assert_eq "cgu_flip_2" "$EXP_FLIP2" "$("$TMP_DIR/cgu_flip/app2$EXE_EXT")"

# ---------------------------------------------------------------------------
# 12. P1-2 Regression: 600-Element Wide Tuple Intermediate -> Scalar Int Aborts (>512 Nodes)
# ---------------------------------------------------------------------------
"$PYTHON" - "$TMP_DIR/wide_tuple_budget.sdr" << 'PYEOF'
import sys
n = 600
ty = "(" + ", ".join(["Int"] * n) + ")"
pat = "(x0, " + ", ".join(["_"] * (n - 2)) + ", xLast)"
vals = "(" + ", ".join(str(i + 1) for i in range(n)) + ")"
with open(sys.argv[1], "w", encoding="utf-8") as f:
    f.write("use std.str.intToStr\n")
    f.write(f"def sumWideEnds(step: Int, t: {ty}): Int = if (step <= 0) match t {{ {pat} -> x0 + xLast }} else sumWideEnds(step - 1, t)\n")
    f.write(f"def gWideTupleScalar: Int = sumWideEnds(1, {vals})\n")
    f.write("def main(): Void = printLn(intToStr(gWideTupleScalar))\n")
PYEOF

"$ABS_SIDRA_BIN" -O2 --no-cache -e "$TMP_DIR/wide_tuple_budget.sdr" -o "$TMP_DIR/wide_tuple_budget.ll"
verify_ir "$TMP_DIR/wide_tuple_budget.ll"
"$PYTHON" - "$TMP_DIR/wide_tuple_budget.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
assert re.search(r'@__gval_[^\s=]*gWideTupleScalar\s*=\s*(?:internal|hidden)\s+global\b', ir), "600-elem intermediate tuple MUST abort >512 node budget and keep global runtime-init!"
PYEOF
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/wide_tuple_budget.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/wide_tuple_budget$EXE_EXT"
assert_eq "wide_tuple_budget_o2" "601" "$("$TMP_DIR/wide_tuple_budget$EXE_EXT")"

# String label decisions in monomorphic functions. Check the optimized
# module, not just runtime output (which is identical before folding).
for jobs in 1 4; do
    SIDRA_JOBS="$jobs" "$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e tests/ctfe_labels.sdr -o "$TMP_DIR/labels.ll"
    verify_ir "$TMP_DIR/labels.ll"
    if grep -Eq '__sdr_fn_classId\(|call i1 @__sdr_str_eq_len\(' "$TMP_DIR/labels.ll"; then
        echo "FAIL [label_ctfe]: static ctorName/withCtor classifier survived" >&2
        exit 1
    fi
    link_ir -O2 "$TMP_DIR/labels.ll" "$TMP_DIR/labels$EXE_EXT"
    assert_eq "label_ctfe_jobs_$jobs" "B0C11E2F3A4D5G6H7" "$("$TMP_DIR/labels$EXE_EXT")"
done

# A dynamic label shadows a literal. An argument expression and a callee
# with a side effect must both run, including in a match guard.
cat > "$TMP_DIR/label_effects.sdr" <<'EOF'
use std.str.intToStr
def log: Cell String = cell ""
def next(): String = { log <- @log + "a"; "B" }
def effect(s: String): Int = if (s == "A") { log <- @log + "b"; 1 } else 2
def classify(s: String): Int =
    if (s == "A") 1 else if (s == "B") 2 else if (s == "C") 3
    else if (s == "D") 4 else if (s == "E") 5 else if (s == "F") 6 else 7
def read(input: Option String): Int = {
    let name = "A";
    let saved = classify(name);
    match input {
        Some(name) if (effect("A") == 1) -> saved + classify(name),
        _ -> 0,
    }
}
def main(): Void = {
    let result = read(Some(next()));
    let value = classify(next());
    printLn(@log + "|" + intToStr(result) + "|" + intToStr(value))
}
EOF
"$ABS_SIDRA_BIN" build --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/label_effects.sdr" -o "$TMP_DIR/label_effects$EXE_EXT"
assert_eq "label_effects" "aba|3|2" "$("$TMP_DIR/label_effects$EXE_EXT")"

# Reuse the same positive source under an overridden string comparator.
{
    echo 'pub extern "memcmp" def customMemcmp(a: Ptr, b: Ptr, n: Int): Int32 = 1i32'
    cat tests/ctfe_labels.sdr
} > "$TMP_DIR/label_shadow.sdr"
"$ABS_SIDRA_BIN" build --no-cache --no-project -O2 -e "$TMP_DIR/label_shadow.sdr" -o "$TMP_DIR/label_shadow.ll"
if ! grep -q 'call .*@__sdr_fn_classId(' "$TMP_DIR/label_shadow.ll"; then
    echo "FAIL [label_shadow]: expected a runtime classifier with custom memcmp" >&2
    exit 1
fi

# Wave 3 unified `typeIsDeeplyImmutable` SSOT invariants:
# (a) declaration/field order independence + 18-level diamond DAG linearity
# (b) user-defined `Simd` ADT shadowing is NOT misclassified as deeply immutable
# (c) `SIDRA_JOBS=1` vs `SIDRA_JOBS=4` and `check`/`-e`/`verify` consistency
"$PYTHON" - "$TMP_DIR/w3_dag_a.sdr" "$TMP_DIR/w3_dag_b.sdr" << 'PYEOF'
import sys

def build_src(swap_order: bool) -> str:
    lines = ["use std.str.intToStr", "data D0 { v0: Int }"]
    for i in range(1, 19):
        if swap_order:
            lines.append(f"data D{i} {{ r{i}: D{i-1}, l{i}: D{i-1} }}")
        else:
            lines.append(f"data D{i} {{ l{i}: D{i-1}, r{i}: D{i-1} }}")
    # User-defined `Simd` ADT carrying a mutable Cell must stay runtime-initialized.
    lines.append("data Simd a { slot: Cell a }")
    lines.append("def mkLeaf(n: Int): D0 = D0 { v0: n }")
    lines.append("def mkDag(): D6 = {")
    lines.append("    let d0 = mkLeaf(7);")
    for i in range(1, 7):
        lines.append(f"    let d{i} = D{i} {{ l{i}: d{i-1}, r{i}: d{i-1} }};")
    lines.append("    d6")
    lines.append("}")
    lines.append("def mkDeepOpt(): Option D18 = None")
    if swap_order:
        lines.append("def gUserSimd: Simd Int = Simd { slot: cell 9 }")
        lines.append("def gDeepOpt: Option D18 = mkDeepOpt()")
        lines.append("def gDag: D6 = mkDag()")
    else:
        lines.append("def gDag: D6 = mkDag()")
        lines.append("def gDeepOpt: Option D18 = mkDeepOpt()")
        lines.append("def gUserSimd: Simd Int = Simd { slot: cell 9 }")
    lines.append("verified def dagCheck(x: Int): Int")
    lines.append("    requires x == 7")
    lines.append("    ensures r -> r == 16")
    lines.append("= x + 9")
    lines.append("def main(): Void = {")
    lines.append("    let leaf = gDag.l6.r5.l4.r3.l2.r1.v0;")
    lines.append("    let optBonus = match gDeepOpt { None -> 0, Some(_) -> 1 };")
    lines.append("    gUserSimd.slot <- @gUserSimd.slot + leaf + optBonus;")
    lines.append('    printLn(intToStr(dagCheck(leaf)) + ":" + intToStr(@gUserSimd.slot))')
    lines.append("}")
    return "\n".join(lines) + "\n"

open(sys.argv[1], "w", encoding="utf-8").write(build_src(False))
open(sys.argv[2], "w", encoding="utf-8").write(build_src(True))
PYEOF

for TAG in a b; do
    "$ABS_SIDRA_BIN" check --no-project "$TMP_DIR/w3_dag_${TAG}.sdr" > /dev/null
    if [ "${SIDRA_SKIP_VERIFY:-0}" != "1" ] && command -v z3 >/dev/null 2>&1; then
        "$ABS_SIDRA_BIN" verify --no-project --fn dagCheck "$TMP_DIR/w3_dag_${TAG}.sdr" > /dev/null
    fi
    for JOBS in 1 4; do
        SIDRA_JOBS="$JOBS" "$ABS_SIDRA_BIN" -O2 --no-cache -e "$TMP_DIR/w3_dag_${TAG}.sdr" -o "$TMP_DIR/w3_dag_${TAG}_j${JOBS}.ll"
        verify_ir "$TMP_DIR/w3_dag_${TAG}_j${JOBS}.ll"
        "$PYTHON" - "$TMP_DIR/w3_dag_${TAG}_j${JOBS}.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
assert re.search(r'@__gval_[^\s=]*gDag\s*=\s*(?:internal|hidden)\s+constant\b', ir), "gDag diamond DAG should bake as constant!"
assert re.search(r'@__gval_[^\s=]*gUserSimd\s*=\s*(?:internal|hidden)\s+global\b', ir), "user-defined Simd with Cell MUST remain runtime global!"
PYEOF
    done
    "$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
        -x ir "$TMP_DIR/w3_dag_${TAG}_j4.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/w3_dag_${TAG}$EXE_EXT"
    assert_eq "w3_dag_${TAG}" "16:16" "$("$TMP_DIR/w3_dag_${TAG}$EXE_EXT")"
done

# Wave 3 Tarjan SCC deep-immutability SSOT regressions:
# (1) Mutual-recursion field-order independence (`Pair(A, B)` vs `Pair(B, A)`) at
#     depth boundaries T29 / T30 / T31 for both CTFE baking and RC mark classification.
"$PYTHON" - "$TMP_DIR" << 'PYEOF'
import os, sys

tmp = sys.argv[1]

def mk_imm_chain(n: int) -> str:
    t = "Int"
    for _ in range(n):
        t = f"ImmArray ({t})"
    return t

for depth in (29, 30, 31):
    t_str = mk_imm_chain(depth)
    for tag, fields in (("ab", "A, B"), ("ba", "B, A")):
        ct_src = (
            "use std.str.intToStr\n"
            f"data Root {{ Leaf(Int), Pair({fields}) }}\n"
            f"data A {{ NodeA(B, {t_str}) }}\n"
            "data B { NodeB(A, Root) }\n"
            "def build(n: Int): Root = if (n <= 0) Leaf(7) else build(n - 1)\n"
            "def g: Root = build(3)\n"
            "def main(): Void = match g { Leaf(x) -> printLn(intToStr(x)), Pair(_, _) -> printLn(\"0\") }\n"
        )
        rc_src = (
            "use std.str.intToStr\n"
            "use std.conc.{mvarNew, mvarTake}\n"
            f"data Root {{ Leaf(Int), Pair({fields}) }}\n"
            f"data A {{ NodeA(B, {t_str}) }}\n"
            "data B { NodeB(A, Root) }\n"
            "def build(n: Int): Root = if (n <= 0) Leaf(7) else build(n - 1)\n"
            "def g: Root = build(mvarTake(mvarNew(3)))\n"
            "def main(): Void = match g { Leaf(x) -> printLn(intToStr(x)), Pair(_, _) -> printLn(\"0\") }\n"
        )
        open(os.path.join(tmp, f"w3_scc_ct_{depth}_{tag}.sdr"), "w", encoding="utf-8").write(ct_src)
        open(os.path.join(tmp, f"w3_scc_rc_{depth}_{tag}.sdr"), "w", encoding="utf-8").write(rc_src)
PYEOF

for DEPTH in 29 30 31; do
    for TAG in ab ba; do
        "$ABS_SIDRA_BIN" -O2 --no-project --no-cache -e "$TMP_DIR/w3_scc_ct_${DEPTH}_${TAG}.sdr" -o "$TMP_DIR/w3_scc_ct_${DEPTH}_${TAG}.ll"
        verify_ir "$TMP_DIR/w3_scc_ct_${DEPTH}_${TAG}.ll"
        "$ABS_SIDRA_BIN" -O2 --no-project --no-cache -e "$TMP_DIR/w3_scc_rc_${DEPTH}_${TAG}.sdr" -o "$TMP_DIR/w3_scc_rc_${DEPTH}_${TAG}.ll"
        verify_ir "$TMP_DIR/w3_scc_rc_${DEPTH}_${TAG}.ll"
    done
    "$PYTHON" - "$TMP_DIR" "$DEPTH" << 'PYEOF'
import os, re, sys

tmp, depth_s = sys.argv[1], sys.argv[2]
depth = int(depth_s)
want_deep = depth <= 30

def ct_baked(path: str) -> bool:
    ir = open(path, encoding="utf-8").read()
    return bool(re.search(r'@__gval_[^\s=]*g\s*=\s*(?:internal|hidden)\s+constant\b', ir))

def rc_marks(path: str):
    ir = open(path, encoding="utf-8").read()
    return sorted(set(re.findall(r'call void @(rc_mark_(?:shell_)?immortal)\(', ir)))

ct_ab = ct_baked(os.path.join(tmp, f"w3_scc_ct_{depth}_ab.ll"))
ct_ba = ct_baked(os.path.join(tmp, f"w3_scc_ct_{depth}_ba.ll"))
assert ct_ab == ct_ba == want_deep, f"CTFE order mismatch at T{depth}: ab={ct_ab} ba={ct_ba} want={want_deep}"

rc_ab = rc_marks(os.path.join(tmp, f"w3_scc_rc_{depth}_ab.ll"))
rc_ba = rc_marks(os.path.join(tmp, f"w3_scc_rc_{depth}_ba.ll"))
assert rc_ab == rc_ba, f"RC mark order mismatch at T{depth}: ab={rc_ab} ba={rc_ba}"
if want_deep:
    assert "rc_mark_immortal" in rc_ab and "rc_mark_shell_immortal" not in rc_ab, f"expected deep immortal at T{depth}: {rc_ab}"
else:
    assert "rc_mark_shell_immortal" in rc_ab and "rc_mark_immortal" not in rc_ab, f"expected shell immortal at T{depth}: {rc_ab}"
PYEOF
done

# (2) 30 overlapping-cycle ADTs: verify strictly linear visit count in production
#     `core.purity.typeIsDeeplyImmutablePureWith` and identical classification in both field orders.
cat > "$TMP_DIR/w3_overlap30_probe.sdr" <<'EOF'
use std.str.intToStr
use std.option.{Some, None}
use std.map.{Map, mapNew, mapInsert}
use ast.{Type, TyCon, ScmMono}
use infer.{AdtInfo, VariantInfo}
use core.purity.typeIsDeeplyImmutablePureWith

def mkOverlapReg(n: Int, swapFwd: Bool): Map String AdtInfo = {
    let reg: Map String AdtInfo = mapNew();
    for (i = 0) {
        if (i >= n) reg
        else {
            let nm = "D" + intToStr(i);
            let f2: List Type = if (i + 2 < n) Cons(TyCon("D" + intToStr(i + 2)), Nil) else Nil;
            let fwd: List Type =
                if (!swapFwd) {
                    if (i + 1 < n) Cons(TyCon("D" + intToStr(i + 1)), f2) else f2
                } else {
                    let f1: List Type = if (i + 1 < n) Cons(TyCon("D" + intToStr(i + 1)), Nil) else Nil;
                    if (i + 2 < n) Cons(TyCon("D" + intToStr(i + 2)), f1) else f1
                };
            let fields: List Type = if (i > 0) Cons(TyCon("D" + intToStr(i - 1)), fwd) else fwd;
            let v = VariantInfo {
                vname: "N" + intToStr(i),
                tag: 0,
                fieldNames: None,
                fieldTypes: fields,
                ctorScm: ScmMono(TyCon(nm)),
            };
            mapInsert(reg, nm, AdtInfo {
                adtName: nm,
                typeParams: Nil,
                variants: Cons(v, Nil),
                isCStruct: false,
                isOpaque: false,
            });
            continue(i + 1)
        }
    }
}

def main(): Void = {
    let regA = mkOverlapReg(30, false);
    let regB = mkOverlapReg(30, true);
    let cA = cell 0;
    let cB = cell 0;
    let rA = typeIsDeeplyImmutablePureWith(regA, Some((t, _) -> { cA <- @cA + 1; t }), TyCon("D0"));
    let rB = typeIsDeeplyImmutablePureWith(regB, Some((t, _) -> { cB <- @cB + 1; t }), TyCon("D0"));
    let ok = rA && rB && @cA <= 200 && @cB <= 200 && @cA == @cB;
    printLn((if (ok) "OK" else "BAD") + ":" + intToStr(@cA) + ":" + intToStr(@cB))
}
EOF
"$PYTHON" - "$TMP_DIR/w3_overlap30_a.sdr" "$TMP_DIR/w3_overlap30_b.sdr" << 'PYEOF'
import sys

def mk_overlap_src(n: int, swap_fwd: bool) -> str:
    lines = ["use std.str.intToStr"]
    for i in range(n):
        fields = []
        if i > 0:
            fields.append(f"D{i - 1}")
        fwd = []
        if i + 1 < n:
            fwd.append(f"D{i + 1}")
        if i + 2 < n:
            fwd.append(f"D{i + 2}")
        if swap_fwd:
            fwd.reverse()
        fields.extend(fwd)
        lines.append(f"data D{i} {{ Z{i}, N{i}({', '.join(fields)}) }}")
    lines.append("pub def f(x: D0): Int = match x { Z0 -> 7, N0(_, _) -> 0 }")
    lines.append("def main(): Void = printLn(intToStr(f(Z0)))")
    return "\n".join(lines) + "\n"

open(sys.argv[1], "w", encoding="utf-8").write(mk_overlap_src(30, False))
open(sys.argv[2], "w", encoding="utf-8").write(mk_overlap_src(30, True))
PYEOF
for TAG in a b; do
    "$ABS_SIDRA_BIN" -O2 --no-project --no-cache -e "$TMP_DIR/w3_overlap30_${TAG}.sdr" -o "$TMP_DIR/w3_overlap30_${TAG}.ll"
    verify_ir "$TMP_DIR/w3_overlap30_${TAG}.ll"
    link_ir -O2 "$TMP_DIR/w3_overlap30_${TAG}.ll" "$TMP_DIR/w3_overlap30_${TAG}$EXE_EXT"
    assert_eq "w3_overlap30_${TAG}" "7" "$("$TMP_DIR/w3_overlap30_${TAG}$EXE_EXT")"
done

W3_REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
W3_PARSEC_SRC="${PARSEC_PKG_SRC:-}"
if [ -z "$W3_PARSEC_SRC" ] && [ -f "$W3_REPO_ROOT/sidra.lock" ]; then
    W3_PARSEC_HASH="$("$PYTHON" - "$W3_REPO_ROOT/sidra.lock" <<'PY'
import sys
cur = None
for line in open(sys.argv[1], encoding="utf-8"):
    s = line.strip()
    if s == "[[pkg]]":
        cur = None
    elif s.startswith("name = "):
        cur = s.split('"', 2)[1]
    elif s.startswith("sha256 = ") and cur == "parsec":
        print(s.split('"', 2)[1][:12])
        break
PY
)"
    for cand in "${SIDRA_HOME:-$HOME/.sidra}"/cache/p/parsec-*"$W3_PARSEC_HASH"/src; do
        if [ -d "$cand" ]; then
            W3_PARSEC_SRC="$cand"
            break
        fi
    done
    if [ "${IS_WIN:-0}" = "1" ] && [ -n "$W3_PARSEC_SRC" ] && command -v cygpath >/dev/null 2>&1; then
        W3_PARSEC_SRC="$(cygpath -m "$W3_PARSEC_SRC")"
    fi
fi
if [ -z "$W3_PARSEC_SRC" ]; then
    echo "FAIL [w3_overlap30_probe]: could not locate cached parsec src" >&2
    exit 1
fi
"$ABS_SIDRA_BIN" build --dev --no-project --no-cache --src-root "$W3_REPO_ROOT/src" --pkg "parsec=$W3_PARSEC_SRC" --runtime "$SIDRA_RUNTIME" "$TMP_DIR/w3_overlap30_probe.sdr" -o "$TMP_DIR/w3_overlap30_probe$EXE_EXT"
OVERLAP_OUT="$("$TMP_DIR/w3_overlap30_probe$EXE_EXT")"
case "$OVERLAP_OUT" in
    OK:*) echo "PASS [w3_overlap30_probe]: $OVERLAP_OUT" ;;
    *) echo "FAIL [w3_overlap30_probe]: expected linear visit count (<=200) and order parity, got: $OVERLAP_OUT" >&2; exit 1 ;;
esac

# (3) Label-folding string-literal comparison budget parity (16384 folds, 16385 stays runtime).
"$PYTHON" - "$TMP_DIR/w3_label_16384.sdr" "$TMP_DIR/w3_label_16385.sdr" << 'PYEOF'
import sys

def mk_label_src(n: int) -> str:
    big = "a" * n
    return (
        "use std.str.intToStr\n"
        f'def classify(s: String): Int = if (s == "{big}") 1 else if (s == "B") 2 else if (s == "C") 3 else if (s == "D") 4 else if (s == "E") 5 else if (s == "F") 6 else 7\n'
        'def main(): Void = printLn(intToStr(classify("C")))\n'
    )

open(sys.argv[1], "w", encoding="utf-8").write(mk_label_src(16384))
open(sys.argv[2], "w", encoding="utf-8").write(mk_label_src(16385))
PYEOF
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/w3_label_16384.sdr" -o "$TMP_DIR/w3_label_16384.ll"
verify_ir "$TMP_DIR/w3_label_16384.ll"
if grep -q '__sdr_fn_classify(' "$TMP_DIR/w3_label_16384.ll"; then
    echo "FAIL [w3_label_16384]: 16384-byte comparison literal should fold" >&2
    exit 1
fi
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/w3_label_16385.sdr" -o "$TMP_DIR/w3_label_16385.ll"
verify_ir "$TMP_DIR/w3_label_16385.ll"
if ! grep -q '__sdr_fn_classify(' "$TMP_DIR/w3_label_16385.ll"; then
    echo "FAIL [w3_label_16385]: 16385-byte comparison literal must exceed ctfeMaxStrBytes and stay runtime" >&2
    exit 1
fi

echo "PASS [p8_6_ctfe_rodata]: all P8.6 CTFE & .rodata static constant baking tests passed"

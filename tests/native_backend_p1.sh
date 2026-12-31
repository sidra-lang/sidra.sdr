#!/usr/bin/env sh
# Differential Oracle test suite for Sidra Pure Native ARM64 Backend Phase 1 (`--backend=native`).
# Compiles and executes each test case with BOTH the reference LLVM backend (`-O0`) and
# `--backend=native`, asserting 100% byte-for-byte parity on exit code AND stdout.
set -eu

SIDRA="${1:-./build/sidra}"
RUNTIME="${2:-build/libsidra_runtime.a}"
if [ ! -f "$RUNTIME" ] && [ -f "$HOME/.sidra/lib/libsidra_runtime.a" ]; then
    RUNTIME="$HOME/.sidra/lib/libsidra_runtime.a"
fi

if [ "$(uname -s)" != "Darwin" ] || [ "$(uname -m)" != "arm64" ]; then
    echo "SKIP: native backend Phase 1 targets macOS arm64 only"
    exit 0
fi

export MACOSX_DEPLOYMENT_TARGET=14.0

TMPDIR_P1=$(mktemp -d "${TMPDIR:-/tmp}/sidra_native_p1.XXXXXX")
trap 'rm -rf "$TMPDIR_P1"' EXIT

PASS=0
FAIL=0

run_oracle() {
    name="$1"
    src="$TMPDIR_P1/${name}.sdr"
    bin_llvm="$TMPDIR_P1/${name}_llvm"
    bin_nat="$TMPDIR_P1/${name}_native"
    out_llvm="$TMPDIR_P1/${name}_llvm.out"
    out_nat="$TMPDIR_P1/${name}_native.out"

    cat > "$src"

    if ! "$SIDRA" build --no-project --no-cache -O0 --runtime "$RUNTIME" -o "$bin_llvm" "$src" >/dev/null 2>"$TMPDIR_P1/${name}_llvm.err"; then
        echo "[FAIL] $name: LLVM oracle build failed:"
        cat "$TMPDIR_P1/${name}_llvm.err"
        FAIL=$((FAIL + 1))
        return
    fi
    if ! "$SIDRA" build --no-project --no-cache --backend=native --runtime "$RUNTIME" -o "$bin_nat" "$src" >/dev/null 2>"$TMPDIR_P1/${name}_nat.err"; then
        echo "[FAIL] $name: native backend build failed:"
        cat "$TMPDIR_P1/${name}_nat.err"
        FAIL=$((FAIL + 1))
        return
    fi

    set +e
    "$bin_llvm" > "$out_llvm" 2>&1
    rc_llvm=$?
    "$bin_nat" > "$out_nat" 2>&1
    rc_nat=$?
    set -e

    if [ "$rc_llvm" -ne "$rc_nat" ]; then
        echo "[FAIL] $name: exit code mismatch (llvm=$rc_llvm native=$rc_nat)"
        echo "--- llvm stdout ---"; cat "$out_llvm"
        echo "--- native stdout ---"; cat "$out_nat"
        FAIL=$((FAIL + 1))
        return
    fi

    if ! cmp -s "$out_llvm" "$out_nat"; then
        echo "[FAIL] $name: stdout mismatch"
        diff -u "$out_llvm" "$out_nat" || true
        FAIL=$((FAIL + 1))
        return
    fi

    echo "[PASS] $name (exit=$rc_nat)"
    PASS=$((PASS + 1))
}

# 1. Integer, Int32, bitwise, shifts, popCount/clz/ctz, short-circuit logic
run_oracle "01_int_bitwise" <<'EOF'
use std.str.intToStr
use std.bits.{popCount, leadingZeros, trailingZeros}

def main(): Void = {
    let a = 123456789;
    let b = -98765;
    printLn(intToStr(a + b));
    printLn(intToStr(a - b));
    printLn(intToStr(a * 3));
    printLn(intToStr(a / b));
    printLn(intToStr(a % b));
    printLn(intToStr((-100) / 7));
    printLn(intToStr((-100) % 7));
    printLn(intToStr((a & 65535) | (b & 255)));
    printLn(intToStr(a ^ b));
    printLn(intToStr(~42));
    printLn(intToStr((1 << 10) + (1024 >> 3) + ((-16) >>> 60)));
    printLn(intToStr(popCount(0x5555555555555555)));
    printLn(intToStr(leadingZeros(1 << 20)));
    printLn(intToStr(trailingZeros(1 << 20)));
    let x32: Int32 = 1000i32;
    let y32: Int32 = -37i32;
    printLn(intToStr(i32ToInt(x32 / y32) * 100 + i32ToInt(x32 % y32)));
    let side = cell 0;
    let bump = () -> { side <- @side + 1; true };
    let _ = false && bump();
    let _ = true || bump();
    let _ = true && bump();
    let _ = false || bump();
    printLn("side=" + intToStr(@side))
}
EOF

# 2. Floating-point (Float & Float32), IEEE-754 NaN comparisons, math, conversions
run_oracle "02_float_ieee" <<'EOF'
use std.str.{intToStr, floatToStr}
use std.math.{sqrt, abs, floor, ceil}

def b2s(b: Bool): String = if (b) "1" else "0"

def main(): Void = {
    let x = 3.5;
    let y = -1.25;
    printLn(floatToStr(x + y));
    printLn(floatToStr(x - y));
    printLn(floatToStr(x * y));
    printLn(floatToStr(x / y));
    printLn(floatToStr(-y));
    printLn(floatToStr(sqrt(2.25)));
    printLn(floatToStr(abs(-9.75)));
    printLn(floatToStr(floor(3.9)));
    printLn(floatToStr(ceil(3.1)));
    printLn(intToStr(floatToInt(42.9)));
    printLn(floatToStr(intToFloat(-17)));
    let f32a: Float32 = floatToF32(1.5);
    let f32b: Float32 = floatToF32(2.25);
    printLn(floatToStr(f32ToFloat(f32a + f32b * floatToF32(2.0))));
    let bits = floatToBits64(3.25);
    printLn(intToStr(bits));
    printLn(floatToStr(bits64ToFloat(bits)));
    let nan = 0.0 / 0.0;
    printLn(b2s(nan == nan) + b2s(nan != nan) + b2s(nan < 1.0) + b2s(nan <= 1.0) + b2s(nan > 1.0) + b2s(nan >= 1.0));
    printLn(b2s(1.0 < 2.0) + b2s(2.0 <= 2.0) + b2s(3.0 > 2.0) + b2s(2.0 >= 3.0))
}
EOF

# 3. Loops (state-loop parallel swap + while), recursion, mutual recursion, >8 args AAPCS64
run_oracle "03_loops_rec_multiarg" <<'EOF'
use std.str.{intToStr, floatToStr}

def fibIter(n: Int): Int =
    for (i = 0, a = 0, b = 1) {
        if (i < n) continue(i + 1, b, a + b)
        else a
    }

def fibRec(n: Int): Int =
    if (n <= 1) n else fibRec(n - 1) + fibRec(n - 2)

def isEven(n: Int): Bool = if (n == 0) true else isOdd(n - 1)
def isOdd(n: Int): Bool = if (n == 0) false else isEven(n - 1)

def sum12Int(a0: Int, a1: Int, a2: Int, a3: Int, a4: Int, a5: Int, a6: Int, a7: Int, a8: Int, a9: Int, a10: Int, a11: Int): Int =
    a0 + a1 * 2 + a2 * 3 + a3 * 4 + a4 * 5 + a5 * 6 + a6 * 7 + a7 * 8 + a8 * 9 + a9 * 10 + a10 * 11 + a11 * 12

def sum10Float(f0: Float, f1: Float, f2: Float, f3: Float, f4: Float, f5: Float, f6: Float, f7: Float, f8: Float, f9: Float): Float =
    f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8 * 2.0 + f9 * 3.0

def main(): Void = {
    printLn(intToStr(fibIter(30)));
    printLn(intToStr(fibRec(15)));
    printLn(if (isEven(24) && isOdd(25) && !isEven(13)) "mutrec_ok" else "mutrec_bad");
    printLn(intToStr(sum12Int(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12)));
    printLn(floatToStr(sum10Float(1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0)));
    let w = cell 0;
    let sum = cell 0;
    while (@w < 20) {
        sum <- @sum + @w * @w;
        w <- @w + 1
    };
    printLn(intToStr(@sum))
}
EOF

# 4. ADTs (enum, transparent, null-niche, nullable-boxed, recursive, record, tuple) + pattern matching
run_oracle "04_adts_match" <<'EOF'
use std.str.intToStr
use std.option.{Option, Some, None}

data Color { Red, Green, Blue }

data Meter { Meter(Int) }

data Point { px: Int, py: Int, label: String }

data Expr {
    Lit(Int),
    Neg(Expr),
    Add(Expr, Expr),
    Mul(Expr, Expr),
}

def colorScore(c: Color): Int = match c {
    Red -> 10,
    Green -> 20,
    Blue -> 30,
}

def evalExpr(e: Expr): Int = match e {
    Lit(n) if (n < 0) -> n * 2,
    Lit(n) -> n,
    Neg(x) -> 0 - evalExpr(x),
    Add(a, b) -> evalExpr(a) + evalExpr(b),
    Mul(a, b) -> evalExpr(a) * evalExpr(b),
}

def sumList(xs: List Int): Int = match xs {
    Nil -> 0,
    Cons(h, t) -> h + sumList(t),
}

def describeOpt(o: Option String): String = match o {
    None -> "none",
    Some(s) -> "some:" + s,
}

def main(): Void = {
    let m = Meter(77);
    let Meter(mv) = m;
    let p = Point { px: 3, py: 4, label: "origin" };
    let Point { px: x, py: _, label: lbl } = p;
    let tup = (x + 1, lbl + "!", mv);
    let (ta, tb, tc) = tup;
    let e = Add(Mul(Lit(6), Lit(7)), Neg(Lit(-5)));
    printLn(intToStr(colorScore(Red) + colorScore(Green) + colorScore(Blue)));
    printLn(intToStr(evalExpr(e)));
    printLn(intToStr(sumList([10, 20, 30, 40, 50])));
    printLn(describeOpt(None) + "|" + describeOpt(Some("sidra")));
    printLn(intToStr(ta) + ":" + tb + ":" + intToStr(tc))
}
EOF

# 5. Closures (static, capturing, escaping, higher-order, self-recursive)
run_oracle "05_closures_hof" <<'EOF'
use std.str.intToStr
use std.control.{map, filter, foldl}

def makeAdder(base: Int, prefix: String): Int -> String =
    (x: Int) -> prefix + "=" + intToStr(base + x)

def applyTwice(f: Int -> Int, x: Int): Int = f(f(x))

def main(): Void = {
    let f = makeAdder(100, "val");
    printLn(f(23));
    printLn(f(77));
    let k = 5;
    let mulAdd = (n: Int) -> n * k + 1;
    printLn(intToStr(applyTwice(mulAdd, 3)));
    let xs = [1, 2, 3, 4, 5, 6, 7, 8];
    let evens = filter(xs, n -> n % 2 == 0);
    let doubled = map(evens, n -> n * 10);
    let total = foldl(doubled, 0, (acc, n) -> acc + n);
    printLn(intToStr(total));
    let fact: Cell (Int -> Int) = cell (n -> n);
    fact <- (n: Int) -> if (n <= 1) 1 else n * (@fact)(n - 1);
    printLn(intToStr((@fact)(7)))
}
EOF

# 6. String, Bytes, MutArray, ImmArray, Cell & Perceus RC stress
run_oracle "06_string_array_rc" <<'EOF'
use std.str.intToStr
use std.bytes.{bytesNew, bytesPushStr, bytesPushByte, bytesToString}

data Node { Leaf(String), Branch(Node, Node) }

def makeTree(depth: Int, tag: String): Node =
    if (depth <= 0) Leaf(tag)
    else Branch(makeTree(depth - 1, tag + "L"), makeTree(depth - 1, tag + "R"))

def countLeaves(t: Node): Int = match t {
    Leaf(s) -> strLen(s),
    Branch(l, r) -> countLeaves(l) + countLeaves(r),
}

def main(): Void = {
    let s = "hello, " + "sidra native!";
    printLn(s);
    printLn(intToStr(strLen(s)) + ":" + intToStr(strByteAt(s, 0)) + ":" + strSlice(s, 7, 12));
    printLn(if ("abc" < "abd" && "xyz" == "xyz" && "a" != "b") "cmp_ok" else "cmp_bad");

    let b = bytesNew();
    bytesPushStr(b, "buf:");
    bytesPushByte(b, 65);
    bytesPushByte(b, 66);
    printLn(bytesToString(b));

    let ia = arrayNew(5, 0);
    for (i = 0) {
        if (i < 5) {
            arraySet(ia, i, (i + 1) * (i + 1));
            continue(i + 1)
        }
    };
    let imm = arrayFreeze(ia);
    let arrSum = for (i = 0, acc = 0) {
        if (i < immArrayLen(imm)) continue(i + 1, acc + immArrayGet(imm, i))
        else acc
    };
    printLn("arrSum=" + intToStr(arrSum));

    let sa = arrayNew(4, "init");
    arraySet(sa, 1, "one_" + intToStr(1));
    arraySet(sa, 2, "two_" + intToStr(2));
    arraySet(sa, 1, "replaced");
    printLn(arrayGet(sa, 0) + "|" + arrayGet(sa, 1) + "|" + arrayGet(sa, 2));

    // RC alloc + drop stress loop (trees + strings + arrays)
    let rcAcc = for (i = 0, acc = 0) {
        if (i < 50) {
            let t = makeTree(5, "n" + intToStr(i));
            continue(i + 1, acc + countLeaves(t))
        } else acc
    };
    printLn("rcAcc=" + intToStr(rcAcc))
}
EOF

# 7. Algebraic Effects (L1 direct-style + L2 abort handler)
run_oracle "07_effects_l1_l2" <<'EOF'
use std.str.intToStr

effect Counter {
    def get(): Int,
    def add(n: Int): Void,
}

effect Abort {
    def fail(code: Int): Never,
}

def compute(x: Int): Int / {Counter, Abort} = {
    Counter.add(x);
    let cur = Counter.get();
    if (cur > 50) Abort.fail(cur * 10)
    else {
        Counter.add(cur);
        Counter.get()
    }
}

def runBoth(seed: Int, x: Int): Int = {
    let st = cell seed;
    match (match compute(x) {
        v -> v,
        effect Abort.fail(code) -> code + 7,
    }) {
        v -> v,
        effect Counter.get() -> resume(@st),
        effect Counter.add(d) -> { st <- @st + d; resume(()) },
    }
}

def main(): Void = {
    printLn(intToStr(runBoth(10, 5)));
    printLn(intToStr(runBoth(10, 45)));
    printLn(intToStr(runBoth(20, 15)))
}
EOF

# 8. C FFI, sys.io, globals, non-zero exit code
run_oracle "08_ffi_globals_exit" <<'EOF'
use std.str.intToStr
use sys.io.{print, writeChar}

extern "strlen" def c_strlen(s: String): Int

def gSeed: Int = 40 + 2
def gBanner: String = "global:" + intToStr(gSeed)

def main(): Int = {
    print(gBanner + "\n");
    printLn("c_strlen=" + intToStr(c_strlen("abcdef")));
    print(intToStr(12345));
    writeChar('\n');
    7
}
EOF

# 9. Verify `-c --backend=native` emits a valid ARM64 Mach-O `.o` inspectable by `file`/`nm`
OBJ_TEST="$TMPDIR_P1/obj_test.o"
if "$SIDRA" build --no-project --no-cache --backend=native -c -o "$OBJ_TEST" "$TMPDIR_P1/01_int_bitwise.sdr"; then
    if file "$OBJ_TEST" | grep -q "Mach-O 64-bit object arm64"; then
        echo "[PASS] 09_macho_object_format (Mach-O 64-bit object arm64)"
        PASS=$((PASS + 1))
    else
        echo "[FAIL] 09_macho_object_format: unexpected file output: $(file "$OBJ_TEST")"
        FAIL=$((FAIL + 1))
    fi
else
    echo "[FAIL] 09_macho_object_format: -c build failed"
    FAIL=$((FAIL + 1))
fi

echo ""
echo "Native Backend Phase 1 Oracle Summary: PASS=$PASS FAIL=$FAIL"
[ "$FAIL" -eq 0 ]

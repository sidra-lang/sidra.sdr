#!/usr/bin/env sh
# Differential Oracle test suite for Sidra Pure Native ARM64 Backend Phase 1 (`--backend=native`).
# Compiles and executes each test case with BOTH the reference LLVM backend (`-O0`) and
# `--backend=native`, asserting 100% byte-for-byte parity on exit code AND stdout.
set -eu

SIDRA_IN="${1:-./build/sidra}"
RUNTIME_IN="${2:-build/libsidra_runtime.a}"
if [ ! -f "$RUNTIME_IN" ] && [ -f "$HOME/.sidra/lib/libsidra_runtime.a" ]; then
    RUNTIME_IN="$HOME/.sidra/lib/libsidra_runtime.a"
fi
SIDRA="$(cd "$(dirname "$SIDRA_IN")" && pwd)/$(basename "$SIDRA_IN")"
RUNTIME="$(cd "$(dirname "$RUNTIME_IN")" && pwd)/$(basename "$RUNTIME_IN")"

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

# 10. Project cache isolation (`--backend=native` must never contaminate default LLVM `project_hit=1`)
CACHE_PROJ="$TMPDIR_P1/cache_proj"
mkdir -p "$CACHE_PROJ/src"
printf '[package]\nname = "cache_iso"\nversion = "0.1.0"\n' > "$CACHE_PROJ/sidra.toml"
printf 'def main(): Int = 7\n' > "$CACHE_PROJ/src/main.sdr"
(
    cd "$CACHE_PROJ"
    "$SIDRA" build -g --runtime "$RUNTIME" --backend=native -o "$CACHE_PROJ/app" >/dev/null 2>&1
    n1=$(nm "$CACHE_PROJ/app" | grep -c ___sdr_nfn_main || true)
    "$SIDRA" build -g --runtime "$RUNTIME" -o "$CACHE_PROJ/app" >/dev/null 2>&1
    n2=$(nm "$CACHE_PROJ/app" | grep -c ___sdr_nfn_main || true)
    "$SIDRA" build -g --runtime "$RUNTIME" --backend=native -o "$CACHE_PROJ/app" >/dev/null 2>&1
    n3=$(nm "$CACHE_PROJ/app" | grep -c ___sdr_nfn_main || true)
    "$SIDRA" build -g --runtime "$RUNTIME" --backend=llvm -o "$CACHE_PROJ/app" >/dev/null 2>&1
    n4=$(nm "$CACHE_PROJ/app" | grep -c ___sdr_nfn_main || true)
    if [ "$n1" -ge 1 ] && [ "$n2" -eq 0 ] && [ "$n3" -ge 1 ] && [ "$n4" -eq 0 ]; then
        exit 0
    else
        echo "cache_iso mismatch: n1=$n1 n2=$n2 n3=$n3 n4=$n4" >&2
        exit 1
    fi
)
if [ $? -eq 0 ]; then
    echo "[PASS] 10_cache_isolation (native <-> llvm project cache isolated)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 10_cache_isolation"
    FAIL=$((FAIL + 1))
fi

# 11. CLI unsupported flag combinations fail-fast
FLAG_FAIL=0
for spec in \
    "bc_out|build --no-project -c --backend=native -o $TMPDIR_P1/bad.bc $TMPDIR_P1/01_int_bitwise.sdr" \
    "emit_bc|build --no-project --emit-bc --backend=native -o $TMPDIR_P1/bad2.bc $TMPDIR_P1/01_int_bitwise.sdr" \
    "emit_llvm|build --no-project --emit-llvm --backend=native $TMPDIR_P1/01_int_bitwise.sdr" \
    "freestanding|build --no-project --freestanding --backend=native $TMPDIR_P1/01_int_bitwise.sdr" \
    "target_js|build --no-project --target js --backend=native $TMPDIR_P1/01_int_bitwise.sdr" \
    "run_script|run --backend=native $TMPDIR_P1/01_int_bitwise.sdr"
do
    fname=${spec%%|*}
    fargs=${spec#*|}
    set +e
    "$SIDRA" $fargs >/dev/null 2>&1
    frc=$?
    set -e
    if [ "$frc" -eq 0 ]; then
        echo "[FAIL] 11_cli_flag_rejection: '$fname' unexpectedly succeeded"
        FLAG_FAIL=1
    fi
done
if [ "$FLAG_FAIL" -eq 0 ]; then
    echo "[PASS] 11_cli_flag_rejection (6 unsupported flag combinations fail-fast)"
    PASS=$((PASS + 1))
else
    FAIL=$((FAIL + 1))
fi

# 12. Darwin ARM64 C ABI FFI: 10-arg Int32/Float32 stack packing, uppercase symbol prefix,
#     `pub extern` export (`T _answer`), and fail-fast on unsupported struct-by-value FFI
cat > "$TMPDIR_P1/aux_abi.c" <<'EOF'
#include <stdint.h>
typedef struct { double x; double y; } Pair;
int32_t tenth_i32(int32_t a, int32_t b, int32_t c, int32_t d, int32_t e,
                  int32_t f, int32_t g, int32_t h, int32_t i, int32_t j) { return j; }
float tenth_f32(float a, float b, float c, float d, float e,
                float f, float g, float h, float i, float j) { return j; }
int32_t LargeName(int32_t x) { return x + 2; }
double sum_pair(Pair p) { return p.x + p.y; }
extern int64_t answer_from_sidra(int32_t a, int32_t b, int32_t c, int32_t d, int32_t e,
                                 int32_t f, int32_t g, int32_t h, int32_t i, int32_t j);
int64_t call_sidra_export(void) { return answer_from_sidra(1,2,3,4,5,6,7,8,9,33); }
EOF
clang -c "$TMPDIR_P1/aux_abi.c" -o "$TMPDIR_P1/aux_abi.o"

cat > "$TMPDIR_P1/12_darwin_abi.sdr" <<'EOF'
use std.str.intToStr
extern "tenth_i32" def tenthI32(a: Int32, b: Int32, c: Int32, d: Int32, e: Int32, f: Int32, g: Int32, h: Int32, i: Int32, j: Int32): Int32
extern "tenth_f32" def tenthF32(a: Float32, b: Float32, c: Float32, d: Float32, e: Float32, f: Float32, g: Float32, h: Float32, i: Float32, j: Float32): Float32
extern "LargeName" def largeName(x: Int32): Int32
extern "call_sidra_export" def callSidraExport(): Int
pub extern "answer_from_sidra" def answerFromSidra(a: Int32, b: Int32, c: Int32, d: Int32, e: Int32, f: Int32, g: Int32, h: Int32, i: Int32, j: Int32): Int =
    i32ToInt(i) + i32ToInt(j)
def main(): Void = {
    let r1 = i32ToInt(tenthI32(1i32, 2i32, 3i32, 4i32, 5i32, 6i32, 7i32, 8i32, 9i32, 10i32));
    let r2 = f32ToInt(tenthF32(1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32, 7.0f32, 8.0f32, 9.0f32, 10.0f32));
    let r3 = i32ToInt(largeName(3i32));
    let r4 = callSidraExport();
    printLn(intToStr(r1) + "," + intToStr(r2) + "," + intToStr(r3) + "," + intToStr(r4))
}
EOF
"$SIDRA" build --no-project --no-cache -O0 -c -o "$TMPDIR_P1/12_llvm.o" "$TMPDIR_P1/12_darwin_abi.sdr"
"$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P1/12_nat.o" "$TMPDIR_P1/12_darwin_abi.sdr"
clang "$TMPDIR_P1/12_llvm.o" "$TMPDIR_P1/aux_abi.o" "$RUNTIME" -lm -o "$TMPDIR_P1/12_llvm"
clang "$TMPDIR_P1/12_nat.o" "$TMPDIR_P1/aux_abi.o" "$RUNTIME" -lm -o "$TMPDIR_P1/12_nat"
"$TMPDIR_P1/12_llvm" > "$TMPDIR_P1/12_llvm.out"
"$TMPDIR_P1/12_nat" > "$TMPDIR_P1/12_nat.out"

cat > "$TMPDIR_P1/12_adt_fail.sdr" <<'EOF'
data BadAdt { A(Int), B(String) }
extern "take_bad" def takeBad(x: BadAdt): Int
def main(): Int = takeBad(A(1))
EOF
set +e
"$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P1/12_adt.o" "$TMPDIR_P1/12_adt_fail.sdr" >/dev/null 2>&1
ADT_RC=$?
set -e

if cmp -s "$TMPDIR_P1/12_llvm.out" "$TMPDIR_P1/12_nat.out" \
   && nm "$TMPDIR_P1/12_nat.o" | grep -q " T _answer_from_sidra" \
   && [ "$ADT_RC" -ne 0 ]; then
    echo "[PASS] 12_darwin_c_abi_ffi ($(cat "$TMPDIR_P1/12_nat.out"), T _answer_from_sidra, unsupported ADT fail-fast)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 12_darwin_c_abi_ffi (llvm='$(cat "$TMPDIR_P1/12_llvm.out")' nat='$(cat "$TMPDIR_P1/12_nat.out")' adt_rc=$ADT_RC)"
    FAIL=$((FAIL + 1))
fi

# 13. Bytes C FFI marshaling + `extern init` constructor ordering
run_oracle "13_bytes_ffi_and_ctor" <<'EOF'
use std.bytes.{Bytes, bytesNew, bytesPushStr}
extern "memcmp" def c_memcmp(a: Bytes, b: String, n: Int): Int32
extern init def initSetup(): Void = printLn("ctor_setup")
def main(): Void = {
    let b = bytesNew();
    bytesPushStr(b, "sidra!");
    printLn(if (c_memcmp(b, "sidra!", 6) == 0i32) "same" else "diff")
}
EOF

# 14. `main()` returning `Result Void String` (`Err`) and `Option Int` (`None`)
run_oracle "14a_main_result_err" <<'EOF'
use std.result.{Result, Ok, Err}
def main(): Result Void String = Err("reason")
EOF

run_oracle "14b_main_option_none" <<'EOF'
use std.option.{Option, Some, None}
def main(): Option Int = None
EOF

# 15. Nested null-niche pattern matching (`Option (List Int)` and `Option (Option String)`)
run_oracle "15_nested_null_niche" <<'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
def showListOpt(o: Option (List Int)): String = match o {
    None -> "none",
    Some(Nil) -> "empty",
    Some(Cons(h, _)) -> intToStr(h),
}
def showOptOpt(x: Option (Option String)): String = match x {
    None -> "outer",
    Some(None) -> "inner",
    Some(Some(s)) -> s,
}
def main(): Void = {
    printLn(showListOpt(None));
    printLn(showListOpt(Some([42])));
    printLn(showListOpt(Some(Nil)));
    printLn(showOptOpt(None));
    printLn(showOptOpt(Some(Some("value"))));
    printLn(showOptOpt(Some(None)))
}
EOF

# 16. Zero RC leak for unboxed tuples, global ForeignPtr drop, and cycle-collected closures
run_oracle "16_rc_zero_leak" <<'EOF'
use sys.gc.{heapLiveBytes, externalLiveBytes, trim}
use sys.ffi.{foreignAlloc, withForeign}
use std.str.intToStr

def tupStep(n: Int): Int = {
    let (a, b) = (n, n + 1);
    a + b
}

data Wrap { Wrap(ForeignPtr) }
def gWrap: Cell Wrap = cell Wrap(foreignAlloc(65536))

data Choice { End(Int), Keep(() -> Int) }
def cycleStep(): Int = {
    let c = cell End(1);
    let fp = foreignAlloc(65536);
    let f = () -> { withForeign(fp, _p -> ()); match @c { End(x) -> x, Keep(_) -> 5 } };
    c <- Keep(f);
    f()
}

def main(): Void = {
    trim();
    let h0 = heapLiveBytes();
    let acc = for (i = 0, s = 0) {
        if (i < 10000) continue(i + 1, s + tupStep(i))
        else s
    };
    trim();
    let h1 = heapLiveBytes();
    printLn(intToStr(acc));
    printLn(intToStr(h1 - h0));

    let e0 = externalLiveBytes();
    gWrap <- Wrap(foreignAlloc(16));
    trim();
    let e1 = externalLiveBytes();
    printLn(if (e1 < e0) "global_freed" else "global_leaked");

    trim();
    let c0 = externalLiveBytes();
    let cv = cycleStep();
    trim(); trim();
    let c1 = externalLiveBytes();
    printLn(intToStr(cv) + ":" + intToStr(c1 - c0))
}
EOF

# 17. Builtin parity: `ptrReadF32Le`/`ptrWriteF32Le`, `pin(0)`, `ptrSliceFromStr`, `INT64_MIN / -1`, `argAt` OOB
run_oracle "17a_builtins_ptr_pin_slice" <<'EOF'
use std.str.intToStr
use sys.gc.{pin, isValid, deref, unpin}
def main(): Void = {
    let p = ptrAllocBytes(8);
    ptrWriteF32Le(p, 0, 1.5);
    printLn(intToStr(ptrReadU32Le(p, 0)));
    ptrWriteU32Le(p, 0, 1069547520);
    printLn(intToStr(floatToBits64(ptrReadF32Le(p, 0))));
    let h = pin(0);
    printLn(if (isValid(h)) "valid" else "invalid");
    if (isValid(h)) { let _ = deref(h); unpin(h) };
    printLn(ptrSliceFromStr("abcd", 1, 2));
    let mn = -9223372036854775807 - 1;
    printLn(intToStr(mn / -1));
    printLn(intToStr(mn % -1))
}
EOF

run_oracle "17b_arg_oob_abort" <<'EOF'
use sys.env.{argAt, argCount}
def main(): Void = printLn(argAt(argCount()))
EOF

# 18. Unified `pin`/`deref`/`tryDeref` handle boxing and unboxing across scalars, strings, tuples, and options
run_oracle "18_gc_try_deref_unbox" <<'EOF'
use sys.gc.{pin, deref, tryDeref, unpin}
use std.option.{Option, Some, None}
use std.str.{intToStr, floatToStr}

def main(): Void = {
    let hi = pin(42);
    let ri = match tryDeref(hi) { Some(x) -> intToStr(x), None -> "none" };
    let di = intToStr(deref(hi));
    unpin(hi);
    let afterI = match tryDeref(hi) { Some(_) -> "live", None -> "gone" };
    printLn(ri + "|" + di + "|" + afterI);

    let hf = pin(3.5);
    let rf = match tryDeref(hf) { Some(x) -> floatToStr(x), None -> "none" };
    unpin(hf);
    printLn(rf);

    let hb = pin(true);
    let rb = match tryDeref(hb) { Some(b) -> if (b) "true" else "false", None -> "none" };
    unpin(hb);
    printLn(rb);

    let hc = pin('Z');
    let rc = match tryDeref(hc) { Some(c) -> intToStr(charToInt(c)), None -> "none" };
    unpin(hc);
    printLn(rc);

    let hs = pin("hello-handle");
    let rs = match tryDeref(hs) { Some(s) -> s, None -> "none" };
    unpin(hs);
    printLn(rs);

    let ht = pin((11, "pair"));
    let rt = match tryDeref(ht) { Some((a, b)) -> intToStr(a) + ":" + b, None -> "none" };
    unpin(ht);
    printLn(rt);

    let ho: GCHandle (Option Int) = pin(Some(99));
    let ro = match tryDeref(ho) { Some(Some(n)) -> intToStr(n), _ -> "bad" };
    unpin(ho);
    printLn(ro)
}
EOF

# 19. Stack-shell `local cell` and `local data` zero heap/external retention (including loop-exit jumps)
run_oracle "19_local_cell_zero_retention" <<'EOF'
use sys.gc.{trim, heapLiveBytes, externalLiveBytes}
use sys.ffi.{foreignAlloc, withForeign}
use std.str.intToStr

data LocalHolder { LocalHolder(ForeignPtr, Int) }

def stepCell(): Int = {
    let x = local cell (foreignAlloc(64));
    withForeign(@x, _p -> 1)
}

def stepLoopCell(n: Int): Int =
    for (i = 0, acc = 0) {
        if (i < n) {
            let x = local cell (foreignAlloc(64));
            let v = withForeign(@x, _p -> 1);
            continue(i + 1, acc + v)
        } else acc
    }

def stepLocalData(): Int = {
    let h = local LocalHolder(foreignAlloc(64), 3);
    match h { LocalHolder(_, n) -> n }
}

def main(): Void = {
    trim();
    let h0 = heapLiveBytes();
    let e0 = externalLiveBytes();
    let s1 = for (i = 0, acc = 0) {
        if (i < 100) continue(i + 1, acc + stepCell())
        else acc
    };
    let s2 = stepLoopCell(100);
    let s3 = for (i = 0, acc = 0) {
        if (i < 100) continue(i + 1, acc + stepLocalData())
        else acc
    };
    trim(); trim();
    let h1 = heapLiveBytes();
    let e1 = externalLiveBytes();
    printLn(intToStr(s1) + "|" + intToStr(s2) + "|" + intToStr(s3));
    printLn(intToStr(h1 - h0));
    printLn(intToStr(e1 - e0))
}
EOF

# 20. Unified C FFI pointer marshaling: `ForeignPtr`, `Bytes`, and `String` passed to `extern` `local Ptr`
cat > "$TMPDIR_P1/aux_borrow.c" <<'EOF'
#include <stdint.h>
#include <string.h>
int64_t same_buffer(const void *p, const void *q) { return p == q ? 0 : 1; }
int64_t check_prefix_buf(const void *p, const char *lit, int64_t n) {
    return memcmp(p, lit, (size_t)n) == 0 ? 0 : 1;
}
EOF
clang -c "$TMPDIR_P1/aux_borrow.c" -o "$TMPDIR_P1/aux_borrow.o"

cat > "$TMPDIR_P1/20_ffi_local_ptr.sdr" <<'EOF'
use sys.ffi.{foreignAlloc, withForeign}
use std.bytes.{Bytes, bytesNew, bytesPushStr}
use std.str.intToStr

extern "same_buffer" def sameBuf(p: local Ptr, q: local Ptr): Int
extern "check_prefix_buf" def checkPrefix(p: Bytes, lit: String, n: Int): Int

def main(): Void = {
    let fp = foreignAlloc(16);
    let r1 = withForeign(fp, p -> sameBuf(p, fp));
    let b = bytesNew();
    bytesPushStr(b, "native!");
    let r2 = checkPrefix(b, "native!", 7);
    printLn(intToStr(r1) + "|" + intToStr(r2))
}
EOF
"$SIDRA" build --no-project --no-cache -O0 -c -o "$TMPDIR_P1/20_llvm.o" "$TMPDIR_P1/20_ffi_local_ptr.sdr"
"$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P1/20_nat.o" "$TMPDIR_P1/20_ffi_local_ptr.sdr"
clang "$TMPDIR_P1/20_llvm.o" "$TMPDIR_P1/aux_borrow.o" "$RUNTIME" -lm -o "$TMPDIR_P1/20_llvm"
clang "$TMPDIR_P1/20_nat.o" "$TMPDIR_P1/aux_borrow.o" "$RUNTIME" -lm -o "$TMPDIR_P1/20_nat"
"$TMPDIR_P1/20_llvm" > "$TMPDIR_P1/20_llvm.out"
"$TMPDIR_P1/20_nat" > "$TMPDIR_P1/20_nat.out"

if cmp -s "$TMPDIR_P1/20_llvm.out" "$TMPDIR_P1/20_nat.out" \
   && [ "$(cat "$TMPDIR_P1/20_nat.out")" = "0|0" ]; then
    echo "[PASS] 20_ffi_local_ptr_marshal ($(cat "$TMPDIR_P1/20_nat.out"))"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 20_ffi_local_ptr_marshal (llvm='$(cat "$TMPDIR_P1/20_llvm.out")' nat='$(cat "$TMPDIR_P1/20_nat.out")')"
    FAIL=$((FAIL + 1))
fi

# 21. Nested single-field transparent wrapper ADT pattern matching (`Outer(Inner(n))`)
run_oracle "21_nested_newtype_match" <<'EOF'
data Inner(Int)
data Outer(Inner)
def readOuter(x: Outer): Int = match x { Outer(Inner(n)) -> n }
def main(): Int = readOuter(Outer(Inner(42)))
EOF

# 22. User-defined `extern data Bytes` is marshaled as an AAPCS64 HFA struct (must not alias `std.bytes.Bytes`)
cat > "$TMPDIR_P1/aux_user_bytes.c" <<'EOF'
typedef struct { double x; double y; } UserBytes;
double sum_bytes(UserBytes b) { return b.x + b.y; }
EOF
clang -c "$TMPDIR_P1/aux_user_bytes.c" -o "$TMPDIR_P1/aux_user_bytes.o"
cat > "$TMPDIR_P1/22_user_bytes.sdr" <<'EOF'
extern data Bytes { x: Float, y: Float }
extern "sum_bytes" def sumBytes(b: Bytes): Float
def main(): Int = floatToInt(sumBytes(Bytes { x: 1.0, y: 2.0 }))
EOF
"$SIDRA" build --no-project --no-cache -O0 -c -o "$TMPDIR_P1/22_llvm.o" "$TMPDIR_P1/22_user_bytes.sdr"
"$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P1/22_nat.o" "$TMPDIR_P1/22_user_bytes.sdr"
clang "$TMPDIR_P1/22_llvm.o" "$TMPDIR_P1/aux_user_bytes.o" "$RUNTIME" -lm -o "$TMPDIR_P1/22_llvm"
clang "$TMPDIR_P1/22_nat.o" "$TMPDIR_P1/aux_user_bytes.o" "$RUNTIME" -lm -o "$TMPDIR_P1/22_nat"
set +e
"$TMPDIR_P1/22_llvm"; RC22_L=$?
"$TMPDIR_P1/22_nat"; RC22_N=$?
set -e
if [ "$RC22_L" -eq 3 ] && [ "$RC22_N" -eq 3 ]; then
    echo "[PASS] 22_user_extern_bytes_hfa (distinct from std.bytes.Bytes, exit=$RC22_N)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 22_user_extern_bytes_hfa (llvm_rc=$RC22_L nat_rc=$RC22_N)"
    FAIL=$((FAIL + 1))
fi

# 23. `std.bytes.Bytes` FFI borrow guard during C callback invoking `bytesFreeze`
cat > "$TMPDIR_P1/aux_freeze.c" <<'EOF'
extern void take_snapshot(void);
void edit_bytes_cb(char *p) { take_snapshot(); p[0] = 'B'; }
EOF
clang -c "$TMPDIR_P1/aux_freeze.c" -o "$TMPDIR_P1/aux_freeze.o"

cat > "$TMPDIR_P1/23_bytes_ffi_freeze.sdr" <<'EOF'
use std.bytes.{Bytes, bytesNew, bytesPushStr, bytesFreeze, immBytesEmpty, immBytesToString}
def buf: Bytes = bytesNew()
def snap = cell immBytesEmpty()
pub extern "take_snapshot" def takeSnapshot(): Void = snap <- bytesFreeze(buf)
extern "edit_bytes_cb" def editBytesCb(b: Bytes): Void
def main(): Void = {
    bytesPushStr(buf, "A");
    editBytesCb(buf);
    printLn(immBytesToString(@snap))
}
EOF
"$SIDRA" build --no-project --no-cache -O0 -c -o "$TMPDIR_P1/23_llvm.o" "$TMPDIR_P1/23_bytes_ffi_freeze.sdr"
"$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P1/23_nat.o" "$TMPDIR_P1/23_bytes_ffi_freeze.sdr"
clang "$TMPDIR_P1/23_llvm.o" "$TMPDIR_P1/aux_freeze.o" "$RUNTIME" -lm -o "$TMPDIR_P1/23_llvm"
clang "$TMPDIR_P1/23_nat.o" "$TMPDIR_P1/aux_freeze.o" "$RUNTIME" -lm -o "$TMPDIR_P1/23_nat"
"$TMPDIR_P1/23_llvm" > "$TMPDIR_P1/23_llvm.out"
"$TMPDIR_P1/23_nat" > "$TMPDIR_P1/23_nat.out"

if cmp -s "$TMPDIR_P1/23_llvm.out" "$TMPDIR_P1/23_nat.out" \
   && [ "$(cat "$TMPDIR_P1/23_nat.out")" = "A" ]; then
    echo "[PASS] 23_bytes_ffi_borrow_guard ($(cat "$TMPDIR_P1/23_nat.out"))"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 23_bytes_ffi_borrow_guard (llvm='$(cat "$TMPDIR_P1/23_llvm.out")' nat='$(cat "$TMPDIR_P1/23_nat.out")')"
    FAIL=$((FAIL + 1))
fi

# 24. Z3 negative mutation checks on ARM64 encoding, ABI, handle-box, FFI, and CLI kernels
MUT_FAIL=0
check_mutant_rejected() {
    mname="$1"
    mfile="$2"
    set +e
    "$SIDRA" verify --no-cache "$mfile" >/dev/null 2>&1
    mrc=$?
    set -e
    if [ "$mrc" -eq 0 ]; then
        echo "[FAIL] 24_verified_mutants: mutant '$mname' was NOT refuted by Z3!"
        MUT_FAIL=1
    fi
}

python3 - "$TMPDIR_P1" <<'PY'
import sys, pathlib
tmp = pathlib.Path(sys.argv[1])
enc_src = pathlib.Path("src/backend/arm64_enc.sdr").read_text()

muts = [
    ("enc_addsub_imm6", "| (11 << 24)", "| (11 << 24 | (1 << 10))"),
    ("enc_logical_imm6", "| (10 << 24)", "| (10 << 24 | (1 << 10))"),
    ("enc_ldur_mode", "| ((simm9 & 511) << 12)", "| ((simm9 & 511) << 12 | (1 << 10))"),
    ("enc_csel_op", "| (212 << 21)", "| (212 << 21 | (1 << 30))"),
]
for name, old, new in muts:
    assert old in enc_src, f"missing anchor {old!r}"
    (tmp / f"{name}.sdr").write_text(enc_src.replace(old, new, 1))

# Standalone mutant for darwinCStackArgStep (wrong 8B stride instead of natural align)
(tmp / "mut_darwin_step.sdr").write_text("""
pub data StackArgStep { sasOff: Int, sasNext: Int }
pub verified def darwinCStackArgStep(curOff: Int, argSize: Int, argAlign: Int): StackArgStep
  requires 0 <= curOff && curOff <= 65536
  requires argAlign == 1 || argAlign == 2 || argAlign == 4 || argAlign == 8
  requires argSize == 1 || argSize == 2 || argSize == 4 || argSize == 8
  requires argAlign <= argSize
  ensures s ->
    s.sasOff >= curOff
    && s.sasOff - curOff < argAlign
    && (s.sasOff & (argAlign - 1)) == 0
    && s.sasNext == s.sasOff + argSize
  = {
    let off = (curOff + 7) & (0 - 8);
    StackArgStep { sasOff: off, sasNext: off + 8 }
  }
""")

# Standalone mutant for selectNicheCheckKind (missing single-sentinel branch)
(tmp / "mut_niche_kind.sdr").write_text("""
pub data NicheCheckKind { NckSingleSentinel, NckZeroBasedRange, NckShiftedRange } : Eq
pub verified def selectNicheCheckKind(sentCount: Int, nicheBase: Int): NicheCheckKind
  requires 1 <= sentCount && sentCount <= 16
  requires 0 <= nicheBase && nicheBase <= 16
  ensures k ->
    ((sentCount == 1) <==> (k == NckSingleSentinel))
    && ((sentCount > 1 && nicheBase == 0) <==> (k == NckZeroBasedRange))
    && ((sentCount > 1 && nicheBase > 0) <==> (k == NckShiftedRange))
  = if (nicheBase == 0) NckZeroBasedRange else NckShiftedRange
""")

# Standalone mutant for gcHandleNeedsBox (omits scalar boxing when !isHeapPtr)
(tmp / "mut_gc_box.sdr").write_text("""
pub verified def gcHandleNeedsBox(isHeapPtr: Bool, isNullable: Bool, isVoid: Bool): Bool
  ensures needsBox ->
  (isVoid ==> needsBox)
  && (isNullable ==> needsBox)
  && (!isHeapPtr ==> needsBox)
  && ((isHeapPtr && !isNullable && !isVoid) ==> !needsBox)
  && (needsBox <==> (!isHeapPtr || isNullable || isVoid))
  = isNullable || isVoid
""")

# Standalone mutant for classifyNativeFfiArgMarshal (omits ForeignPtr -> Ptr unwrap)
(tmp / "mut_ffi_marshal.sdr").write_text("""
pub data NativeCAbiKind { CakVoid, CakInt64, CakInt32, CakBool, CakChar, CakFloat64, CakFloat32, CakPtr, CakOptionPtr, CakString, CakForeignPtr, CakBytes, CakUnsupported } : Eq
pub data NativeFfiArgMarshal { FfmDirect, FfmStrToCStr, FfmForeignPtrRaw, FfmBytesRawBuf, FfmReject } : Eq
pub verified def nativeCAbiKindAllowed(kind: NativeCAbiKind, isParam: Bool): Bool
  ensures ok -> (kind == CakUnsupported ==> !ok) && (kind == CakVoid ==> (ok <==> !isParam)) && (kind == CakBytes ==> (ok <==> isParam)) && ((kind != CakUnsupported && kind != CakVoid && kind != CakBytes) ==> ok)
  = match kind { CakUnsupported -> false, CakVoid -> !isParam, CakBytes -> isParam, _ -> true }
pub verified def classifyNativeFfiArgMarshal(expKind: NativeCAbiKind, actKind: NativeCAbiKind, isForeignBoxLink: Bool): NativeFfiArgMarshal
  ensures m ->
  ((!nativeCAbiKindAllowed(expKind, true) || !nativeCAbiKindAllowed(actKind, true)) ==> m == FfmReject)
  && ((expKind == CakPtr && actKind == CakForeignPtr) ==> m == FfmForeignPtrRaw)
  && ((expKind == CakForeignPtr && actKind == CakForeignPtr && isForeignBoxLink) ==> m == FfmDirect)
  && ((expKind == CakForeignPtr && actKind == CakForeignPtr && !isForeignBoxLink) ==> m == FfmForeignPtrRaw)
  = if (!nativeCAbiKindAllowed(expKind, true) || !nativeCAbiKindAllowed(actKind, true)) FfmReject
  else match (expKind, actKind) {
    (CakForeignPtr, CakForeignPtr) -> if (isForeignBoxLink) FfmDirect else FfmForeignPtrRaw,
    (CakBytes, _) -> FfmBytesRawBuf,
    (CakString, _) -> FfmStrToCStr,
    _ -> FfmDirect,
  }
""")

# Standalone mutant for classifyNativeFfiArgMarshal (wrong Option Ptr marshaling)
(tmp / "mut_ffi_optptr.sdr").write_text("""
pub data NativeCAbiKind { CakVoid, CakInt64, CakInt32, CakBool, CakChar, CakFloat64, CakFloat32, CakPtr, CakOptionPtr, CakString, CakForeignPtr, CakBytes, CakUnsupported } : Eq
pub data NativeFfiArgMarshal { FfmDirect, FfmStrToCStr, FfmForeignPtrRaw, FfmBytesRawBuf, FfmReject } : Eq
pub verified def nativeCAbiKindAllowed(kind: NativeCAbiKind, isParam: Bool): Bool
  ensures ok -> (kind == CakUnsupported ==> !ok) && (kind == CakVoid ==> (ok <==> !isParam)) && (kind == CakBytes ==> (ok <==> isParam)) && ((kind != CakUnsupported && kind != CakVoid && kind != CakBytes) ==> ok)
  = match kind { CakUnsupported -> false, CakVoid -> !isParam, CakBytes -> isParam, _ -> true }
pub verified def classifyNativeFfiArgMarshal(expKind: NativeCAbiKind, actKind: NativeCAbiKind, isForeignBoxLink: Bool): NativeFfiArgMarshal
  ensures m ->
  ((!nativeCAbiKindAllowed(expKind, true) || !nativeCAbiKindAllowed(actKind, true)) ==> m == FfmReject)
  && (((expKind == CakPtr || expKind == CakOptionPtr) && (actKind == CakPtr || actKind == CakOptionPtr)) ==> m == FfmDirect)
  = if (!nativeCAbiKindAllowed(expKind, true) || !nativeCAbiKindAllowed(actKind, true)) FfmReject
  else match (expKind, actKind) {
    (CakOptionPtr, CakOptionPtr) -> FfmBytesRawBuf,
    _ -> FfmDirect,
  }
""")

# Standalone mutant for nativeBackendCliErrorCode (out-of-range error code 6)
(tmp / "mut_cli_code6.sdr").write_text("""
pub verified def nativeBackendCliErrorCode(
  isNativeBackend: Bool, targetIsNative: Bool, emitIr: Bool, emitBc: Bool,
  freestanding: Bool, outIsBc: Bool, isDarwinArm64: Bool, noMain: Bool,
  hasBootSym: Bool, hasExports: Bool, isArchive: Bool, isScriptOrEval: Bool
): Int
  ensures code ->
  (0 <= code && code <= 5)
  && (!isNativeBackend ==> code == 0)
  && ((isNativeBackend && targetIsNative && !(emitIr || emitBc || freestanding || outIsBc) && isDarwinArm64 && !(noMain || hasBootSym || hasExports || isArchive) && isScriptOrEval) ==> code == 5)
  = if (!isNativeBackend) 0
  else if (!targetIsNative) 1
  else if (emitIr || emitBc || freestanding || outIsBc) 2
  else if (!isDarwinArm64) 3
  else if (noMain || hasBootSym || hasExports || isArchive) 4
  else if (isScriptOrEval) 6
  else 0
""")
PY

for m in enc_addsub_imm6 enc_logical_imm6 enc_ldur_mode enc_csel_op mut_darwin_step mut_niche_kind mut_gc_box mut_ffi_marshal mut_ffi_optptr mut_cli_code6; do
    check_mutant_rejected "$m" "$TMPDIR_P1/${m}.sdr"
done

if [ "$MUT_FAIL" -eq 0 ]; then
    echo "[PASS] 24_verified_mutants (10/10 encoding, ABI, handle-box, FFI & CLI mutants refuted by Z3)"
    PASS=$((PASS + 1))
else
    FAIL=$((FAIL + 1))
fi

echo ""
echo "Native Backend Phase 1 Oracle Summary: PASS=$PASS FAIL=$FAIL"
[ "$FAIL" -eq 0 ]

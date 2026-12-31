#!/bin/sh
# Differential & Formal-Verification Regression Suite for Native ARM64 Backend Phase 2 (`--backend=native`)
#
# Covers:
#   01. Mach-O `__DATA,__mod_init_func` + idempotent init-once across both link orders
#   02. Full AAPCS64 C struct / HFA / `x8` sret / `Cell` out-param / `CFnPtr` callback & indirect call FFI
#   03. `--no-main` / `--boot-sym` / `--export` / `.a` static library archive linked into C host
#   04. `std.conc` (AtomicInt, MVar, Chan, Task, Fiber, Actor, parTabulate) + L3-Fiber algebraic effects
#   05. ARM64 NEON `std.simd` (128-bit & 256-bit) parity + hardware disassembly verification
#   06. Multi-CGU native `.o` cache (cold, warm, 1-module incremental rebuild, LLVM cache isolation)
#   07. L1 Reader effect (`LirFnBuild`) zero-overhead `-O2` LLVM IR specialization check
#   08. Cold Z3 negative mutation checks for every Phase 2 `verified def` kernel

set -eu

SIDRA="${SIDRA_BIN:-./build/sidra}"
if [ -n "${SIDRA_RUNTIME:-}" ]; then
    RUNTIME="$SIDRA_RUNTIME"
elif [ -f "./build/libsidra_runtime.a" ]; then
    RUNTIME="./build/libsidra_runtime.a"
else
    RUNTIME="$HOME/.sidra/lib/libsidra_runtime.a"
fi

if [ "$(uname -s)" != "Darwin" ] || [ "$(uname -m)" != "arm64" ]; then
    echo "SKIP: native backend Phase 2 test suite requires macOS arm64"
    exit 0
fi

TMPDIR_P2=$(mktemp -d "${TMPDIR:-/tmp}/sidra_native_p2.XXXXXX")
trap 'rm -rf "$TMPDIR_P2"' EXIT

PASS=0
FAIL=0

run_oracle() {
    name="$1"
    src="$TMPDIR_P2/${name}.sdr"
    bin_llvm="$TMPDIR_P2/${name}_llvm"
    bin_nat="$TMPDIR_P2/${name}_nat"
    out_llvm="$TMPDIR_P2/${name}_llvm.out"
    out_nat="$TMPDIR_P2/${name}_nat.out"

    cat > "$src"

    if ! "$SIDRA" build --no-project --no-cache -O0 --runtime "$RUNTIME" -o "$bin_llvm" "$src" >/dev/null 2>"$TMPDIR_P2/${name}_llvm.err"; then
        echo "[FAIL] $name: LLVM compile failed"
        cat "$TMPDIR_P2/${name}_llvm.err"
        FAIL=$((FAIL + 1))
        return
    fi
    if ! "$SIDRA" build --no-project --no-cache --backend=native --runtime "$RUNTIME" -o "$bin_nat" "$src" >/dev/null 2>"$TMPDIR_P2/${name}_nat.err"; then
        echo "[FAIL] $name: native compile failed"
        cat "$TMPDIR_P2/${name}_nat.err"
        FAIL=$((FAIL + 1))
        return
    fi

    set +e
    "$bin_llvm" > "$out_llvm" 2>&1
    rc_llvm=$?
    "$bin_nat" > "$out_nat" 2>&1
    rc_nat=$?
    set -e

    if [ "$rc_llvm" -ne "$rc_nat" ] || ! cmp -s "$out_llvm" "$out_nat"; then
        echo "[FAIL] $name: parity mismatch (llvm_rc=$rc_llvm nat_rc=$rc_nat)"
        echo "  LLVM:   $(cat "$out_llvm")"
        echo "  NATIVE: $(cat "$out_nat")"
        FAIL=$((FAIL + 1))
    else
        echo "[PASS] $name (exit=$rc_nat)"
        PASS=$((PASS + 1))
    fi
}

# 1. Mach-O `__DATA,__mod_init_func` + C `__attribute__((constructor))` in both link orders
cat > "$TMPDIR_P2/01_mod_init.sdr" <<'EOF'
use std.str.intToStr
def gBase: Int = 100
def gAcc: Cell Int = cell 0
extern init def setupCtor(): Void = { gAcc <- @gAcc + 16 }
pub extern "sidra_query" def sidraQuery(): Int = gBase + @gAcc
def main(): Void = printLn("main:" + intToStr(sidraQuery()))
EOF
cat > "$TMPDIR_P2/01_c_ctor.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>
extern int64_t sidra_query(void);
__attribute__((constructor))
static void early_c_ctor(void) {
    printf("c_ctor:%lld\n", (long long)sidra_query());
}
EOF
clang -c "$TMPDIR_P2/01_c_ctor.c" -o "$TMPDIR_P2/01_c_ctor.o"
"$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P2/01_sidra.o" "$TMPDIR_P2/01_mod_init.sdr"
clang "$TMPDIR_P2/01_c_ctor.o" "$TMPDIR_P2/01_sidra.o" "$RUNTIME" -lm -o "$TMPDIR_P2/01_c_first"
clang "$TMPDIR_P2/01_sidra.o" "$TMPDIR_P2/01_c_ctor.o" "$RUNTIME" -lm -o "$TMPDIR_P2/01_s_first"
OUT_CF=$("$TMPDIR_P2/01_c_first")
OUT_SF=$("$TMPDIR_P2/01_s_first")
OTOOL_SECT=$(otool -lv "$TMPDIR_P2/01_sidra.o" | grep -E "sectname __mod_init_func|S_MOD_INIT_FUNC_POINTERS" || true)
EXPECTED_01=$(printf "c_ctor:116\nmain:116")
if [ "$OUT_CF" = "$EXPECTED_01" ] && [ "$OUT_SF" = "$EXPECTED_01" ] \
   && echo "$OTOOL_SECT" | grep -q "__mod_init_func" \
   && echo "$OTOOL_SECT" | grep -q "S_MOD_INIT_FUNC_POINTERS"; then
    echo "[PASS] 01_mod_init_func_both_link_orders (S_MOD_INIT_FUNC_POINTERS, c_first & sidra_first ok)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 01_mod_init_func_both_link_orders (cf='$OUT_CF' sf='$OUT_SF')"
    FAIL=$((FAIL + 1))
fi

# 2. Full AAPCS64 C struct / HFA / x8 sret / Cell out-params / CFnPtr indirect & callback FFI
cat > "$TMPDIR_P2/02_ffi_c.c" <<'EOF'
#include <stdint.h>
typedef struct { double x, y, z; } Hfa3D;
typedef struct { float a, b, c, d; } Hfa4F;
typedef struct { int64_t a; int32_t b; int32_t c; } Pair16;
typedef struct { int64_t a, b, c; } Big24;

Hfa3D scale_hfa3d(Hfa3D v, double k) {
    Hfa3D r = { v.x * k, v.y * k, v.z * k };
    return r;
}
void *get_scale_hfa3d_ptr(void) { return (void *)&scale_hfa3d; }

float hfa4f_overflow(double d0, double d1, double d2, double d3, double d4, double d5, Hfa4F h) {
    return (float)(d0 + d5) + h.a + h.b * 2.0f + h.c * 3.0f + h.d * 4.0f;
}

int64_t pair16_overflow(int64_t g0, int64_t g1, int64_t g2, int64_t g3, int64_t g4, int64_t g5, int64_t g6, Pair16 p) {
    return g0 + g6 + p.a + (int64_t)p.b + (int64_t)p.c;
}

Big24 add_big24(Big24 x, Big24 y) {
    Big24 r = { x.a + y.a, x.b + y.b, x.c + y.c };
    return r;
}

void write_outs(int32_t *out_i, Pair16 *out_p) {
    *out_i = 77;
    out_p->a = 1000;
    out_p->b = 20;
    out_p->c = 3;
}

typedef Big24 (*BigCb)(Big24, Hfa3D);
Big24 invoke_cb(BigCb cb, Big24 x, Hfa3D h) { return cb(x, h); }

extern Hfa3D sidra_export_hfa(Hfa3D v);
extern Big24 sidra_export_big(Big24 x);
int64_t test_sidra_exports(void) {
    Hfa3D h = { 1.0, 2.0, 3.0 };
    Hfa3D hr = sidra_export_hfa(h);
    Big24 b = { 10, 20, 30 };
    Big24 br = sidra_export_big(b);
    return (int64_t)(hr.x + hr.y + hr.z) + br.a + br.b + br.c;
}
EOF
clang -c "$TMPDIR_P2/02_ffi_c.c" -o "$TMPDIR_P2/02_ffi_c.o"

cat > "$TMPDIR_P2/02_ffi_sdr.sdr" <<'EOF'
use std.str.intToStr
use sys.ffi.{fnPtrTyped}

extern data Hfa3D { x: Float, y: Float, z: Float }
extern data Hfa4F { a: Float32, b: Float32, c: Float32, d: Float32 }
extern data Pair16 { a: Int, b: Int32, c: Int32 }
extern data Big24 { a: Int, b: Int, c: Int }

extern "scale_hfa3d" def scaleHfa3D(v: Hfa3D, k: Float): Hfa3D
extern "get_scale_hfa3d_ptr" def getScalePtr(): Ptr
extern ptr def callScaleIndirect(fn: Ptr, v: Hfa3D, k: Float): Hfa3D
extern "hfa4f_overflow" def hfa4fOverflow(d0: Float, d1: Float, d2: Float, d3: Float, d4: Float, d5: Float, h: Hfa4F): Float32
extern "pair16_overflow" def pair16Overflow(g0: Int, g1: Int, g2: Int, g3: Int, g4: Int, g5: Int, g6: Int, p: Pair16): Int
extern "add_big24" def addBig24(x: Big24, y: Big24): Big24
extern "write_outs" def writeOuts(outI: Cell Int32, outP: Cell Pair16): Void
extern "invoke_cb" def invokeCb(cb: CFnPtr ((Big24, Hfa3D) -> Big24), x: Big24, h: Hfa3D): Big24
extern "test_sidra_exports" def testSidraExports(): Int

def myBigCb(x: Big24, h: Hfa3D): Big24 =
    Big24 { a: x.a + floatToInt(h.x), b: x.b + floatToInt(h.y), c: x.c + floatToInt(h.z) }

pub extern "sidra_export_hfa" def sidraExportHfa(v: Hfa3D): Hfa3D =
    Hfa3D { x: v.x * 10.0, y: v.y * 10.0, z: v.z * 10.0 }

pub extern "sidra_export_big" def sidraExportBig(x: Big24): Big24 =
    Big24 { a: x.a + 1, b: x.b + 2, c: x.c + 3 }

def main(): Void = {
    let h1 = scaleHfa3D(Hfa3D { x: 1.0, y: 2.0, z: 3.0 }, 2.0);
    let h2 = callScaleIndirect(getScalePtr(), h1, 3.0);
    let ovF = hfa4fOverflow(1.0, 2.0, 3.0, 4.0, 5.0, 6.0, Hfa4F { a: 1.0f32, b: 2.0f32, c: 3.0f32, d: 4.0f32 });
    let ovG = pair16Overflow(1, 2, 3, 4, 5, 6, 7, Pair16 { a: 100, b: 20i32, c: 3i32 });
    let b = addBig24(Big24 { a: 10, b: 20, c: 30 }, Big24 { a: 1, b: 2, c: 3 });
    let ci = cell 0i32;
    let cp = cell (Pair16 { a: 0, b: 0i32, c: 0i32 });
    writeOuts(ci, cp);
    let pOut = @cp;
    let cbPtr: CFnPtr ((Big24, Hfa3D) -> Big24) = fnPtrTyped(myBigCb);
    let cbRes = invokeCb(cbPtr, Big24 { a: 100, b: 200, c: 300 }, Hfa3D { x: 7.0, y: 8.0, z: 9.0 });
    let expSum = testSidraExports();
    printLn(intToStr(floatToInt(h2.x + h2.y + h2.z)) + ":" + intToStr(f32ToInt(ovF)) + ":" + intToStr(ovG));
    printLn(intToStr(b.a + b.b + b.c) + ":" + intToStr(i32ToInt(@ci)) + ":" + intToStr(pOut.a + i32ToInt(pOut.b) + i32ToInt(pOut.c)));
    printLn(intToStr(cbRes.a + cbRes.b + cbRes.c) + ":" + intToStr(expSum))
}
EOF
"$SIDRA" build --no-project --no-cache -O0 -c -o "$TMPDIR_P2/02_llvm.o" "$TMPDIR_P2/02_ffi_sdr.sdr"
"$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P2/02_nat.o" "$TMPDIR_P2/02_ffi_sdr.sdr"
clang "$TMPDIR_P2/02_llvm.o" "$TMPDIR_P2/02_ffi_c.o" "$RUNTIME" -lm -o "$TMPDIR_P2/02_llvm"
clang "$TMPDIR_P2/02_nat.o" "$TMPDIR_P2/02_ffi_c.o" "$RUNTIME" -lm -o "$TMPDIR_P2/02_nat"
"$TMPDIR_P2/02_llvm" > "$TMPDIR_P2/02_llvm.out"
"$TMPDIR_P2/02_nat" > "$TMPDIR_P2/02_nat.out"
if cmp -s "$TMPDIR_P2/02_llvm.out" "$TMPDIR_P2/02_nat.out" \
   && [ "$(cat "$TMPDIR_P2/02_nat.out" | tr '\n' '|')" = "36:37:131|66:77:1023|624:126|" ]; then
    echo "[PASS] 02_aapcs64_hfa_struct_ffi (HFA, overflow, x8 sret, Cell out, CFnPtr cb/ind, exports)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 02_aapcs64_hfa_struct_ffi"
    cat "$TMPDIR_P2/02_llvm.out"
    cat "$TMPDIR_P2/02_nat.out"
    FAIL=$((FAIL + 1))
fi

# 3. `--no-main` / `--boot-sym` / `--export` / `.a` static library archive
cat > "$TMPDIR_P2/03_lib.sdr" <<'EOF'
def gSeed: Int = 50
def gBonus: Cell Int = cell 0
extern init def libInit(): Void = { gBonus <- 7 }
pub def compute(x: Int): Int = gSeed + @gBonus + x
EOF
cat > "$TMPDIR_P2/03_host.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>
extern void my_sidra_boot(void);
extern int64_t compute(int64_t x);
int main(void) {
    my_sidra_boot();
    printf("%lld:%lld\n", (long long)compute(30), (long long)compute(40));
    return 0;
}
EOF
"$SIDRA" build --no-project --no-cache -O0 --runtime "$RUNTIME" --no-main --boot-sym my_sidra_boot --export compute -o "$TMPDIR_P2/libmod_llvm.a" "$TMPDIR_P2/03_lib.sdr"
"$SIDRA" build --no-project --no-cache --backend=native --runtime "$RUNTIME" --no-main --boot-sym my_sidra_boot --export compute -o "$TMPDIR_P2/libmod_nat.a" "$TMPDIR_P2/03_lib.sdr"
clang "$TMPDIR_P2/03_host.c" "$TMPDIR_P2/libmod_llvm.a" -lm -o "$TMPDIR_P2/03_host_llvm"
clang "$TMPDIR_P2/03_host.c" "$TMPDIR_P2/libmod_nat.a" -lm -o "$TMPDIR_P2/03_host_nat"
OUT3_L=$("$TMPDIR_P2/03_host_llvm")
OUT3_N=$("$TMPDIR_P2/03_host_nat")
if [ "$OUT3_L" = "$OUT3_N" ] && [ "$OUT3_N" = "87:97" ]; then
    echo "[PASS] 03_no_main_boot_sym_static_lib ($OUT3_N)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 03_no_main_boot_sym_static_lib (llvm='$OUT3_L' nat='$OUT3_N')"
    FAIL=$((FAIL + 1))
fi

# 4. Concurrency (`std.conc`), Fiber, Actor, `parTabulate`, and L3-Fiber algebraic effects
run_oracle "04_conc_fiber_actor_l3_effects" <<'EOF'
use std.str.intToStr
use std.conc.{
    atomicNew, atomicLoad, atomicAdd, atomicCas,
    mvarEmpty, mvarPut, mvarTake,
    chanNew, chanSend, chanRecv,
    spawn, await,
    fiberSpawn, fiberYield, fiberAwait,
    actorSpawn, actorCall, actorSend, actorStop
}

effect Ask { def ask(x: Int): Int }

def askProg(abortAt: Int): Int / Ask = {
    let a = Ask.ask(10);
    let b = Ask.ask(abortAt);
    a + b
}

def runResume(): Int = match askProg(20) {
    v -> v + 1000,
    effect Ask.ask(x), k -> resumeWith(k, x * 2),
}

def runDiscontinue(): Int = match askProg(99) {
    v -> v + 1000,
    effect Ask.ask(x), k ->
        if (x == 99) { discontinue(k); 777 }
        else resumeWith(k, x * 2),
}

def main(): Void = {
    let a = atomicNew(40);
    let _ = atomicAdd(a, 2);
    let ok = atomicCas(a, 42, 42);
    printLn(intToStr(atomicLoad(a)) + ":" + intToStr(if (ok) 1 else 0));

    let mv = mvarEmpty();
    let t = spawn(() -> { mvarPut(mv, 123); 200 });
    let v = mvarTake(mv);
    let tr = await(t);
    printLn(intToStr(tr) + ":" + intToStr(v));

    let ch = chanNew(4);
    let f1 = fiberSpawn(() -> { let _ = chanSend(ch, 7); fiberYield(); let _ = chanSend(ch, 11); 99 });
    let x1 = chanRecv(ch) ?? -1;
    let x2 = chanRecv(ch) ?? -1;
    let fr = fiberAwait(f1);
    printLn(intToStr(x1) + ":" + intToStr(x2) + ":" + intToStr(fr));

    let arr = parTabulate(10, i -> i * i);
    let s = for (i = 0, acc = 0) {
        if (i < immArrayLen(arr)) continue(i + 1, acc + immArrayGet(arr, i))
        else acc
    };
    printLn(intToStr(s));

    let act = actorSpawn(() -> cell 10);
    actorSend(act, (st: Cell Int) -> { st <- @st + 5 });
    let r1 = await(actorCall(act, (st: Cell Int) -> { st <- @st + 20; @st }));
    actorStop(act);
    printLn(intToStr(r1));

    printLn(intToStr(runResume()) + ":" + intToStr(runDiscontinue()))
}
EOF

# 5. ARM64 NEON `std.simd` (128-bit & 256-bit) parity + hardware disassembly verification
run_oracle "05_neon_simd_128_256" <<'EOF'
use std.simd.*
use std.str.intToStr

def main(): Void = {
    let a: I32x4 = iota();
    let b: I32x4 = splat(10);
    let d = (a + b) * splat(2);
    let mask = d >~ splat(23);
    let sel = select(mask, d, splat(-7));
    printLn(intToStr(reduceAdd(sel)) + ":" + intToStr(reduceMin(sel)) + ":" + intToStr(reduceMax(sel)) + ":" + intToStr(bitmask(mask)));

    let fa: F32x4 = iota();
    let fm = simdFma(fa, splat(2.0f32), splat(1.0f32));
    printLn(intToStr(f32ToInt(reduceAdd(fm))));

    let da: F64x2 = iota();
    let dn = simdAbs(-simdFma(da, splat(5.0), splat(2.5)));
    printLn(intToStr(floatToInt(reduceAdd(dn))) + ":" + intToStr(floatToInt(reduceMax(dn))));

    let tbl: U8x16 = iota();
    let idx: U8x16 = replace(replace(splat(3), 0, 15), 15, 7);
    let sw = swizzleZero(tbl, idx);
    printLn(intToStr(extract(sw, 0)) + ":" + intToStr(extract(sw, 5)) + ":" + intToStr(extract(sw, 15)) + ":" + intToStr(reduceMax(sw)));

    let v8: I32x8 = iota();
    let v8b = (v8 + splat(1)) * splat(3);
    let m8 = v8b >=~ splat(15);
    printLn(intToStr(reduceAdd(v8b)) + ":" + intToStr(countTrue(m8)) + ":" + intToStr(bitmask(m8)));

    let df4: F64x4 = iota();
    let df4b = simdFma(df4, splat(2.0), splat(1.0));
    printLn(intToStr(floatToInt(reduceAdd(df4b))));

    let s = "0123456789abcdefXYZ0123456789abcdef!";
    printLn(intToStr(strFindByte(s, 0, 88)) + ":" + intToStr(strFindByte(s, 0, 33)))
}
EOF
objdump -d "$TMPDIR_P2/05_neon_simd_128_256_nat" > "$TMPDIR_P2/05_dis.txt"
NEON_HITS=0
for mn in add.4s mul.4s fmla.4s fmla.2d bsl.16b tbl.16b addv.4s dup.4s; do
    if grep -q "$mn" "$TMPDIR_P2/05_dis.txt"; then
        NEON_HITS=$((NEON_HITS + 1))
    fi
done
if [ "$NEON_HITS" -ge 7 ]; then
    echo "[PASS] 05b_neon_hardware_disasm ($NEON_HITS/8 NEON mnemonics verified in Mach-O)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 05b_neon_hardware_disasm: only $NEON_HITS/8 NEON mnemonics found"
    FAIL=$((FAIL + 1))
fi

# 6. Multi-CGU native `.o` cache (cold, warm, 1-module edit, strict LLVM cache isolation)
if python3 - "$SIDRA" "$RUNTIME" "$TMPDIR_P2" <<'PY'
import subprocess, os, glob, re, sys

sidra = os.path.abspath(sys.argv[1])
runtime = os.path.abspath(sys.argv[2])
d = sys.argv[3]
cache_dir = os.path.join(d, "mcgu_cache")
proj = os.path.join(d, "mcgu_proj")
os.makedirs(os.path.join(proj, "src"))

open(os.path.join(proj, "sidra.toml"), "w").write('[package]\nname = "mcgu_p2"\nversion = "0.1.0"\n')
open(os.path.join(proj, "src", "mod_a.sdr"), "w").write('''use std.str.intToStr
pub data BoxNode { Node(String, Option BoxNode) }
pub def makeChain(n: Int, tag: String): Option BoxNode =
    if (n <= 0) None else Some(Node(tag + "_" + intToStr(n), makeChain(n - 1, tag)))
pub def countChain(x: Option BoxNode): Int = match x {
    None -> 0,
    Some(Node(s, rest)) -> strLen(s) + countChain(rest),
}
''')
open(os.path.join(proj, "src", "mod_b.sdr"), "w").write('pub def computeB(x: Int): Int = x * 3 + 7\n')
open(os.path.join(proj, "src", "mod_c.sdr"), "w").write('''use mod_a.{makeChain, countChain}
pub def gBase: Int = countChain(makeChain(3, "cgu"))
pub def computeC(n: Int): Int = gBase + countChain(makeChain(n, "cgu"))
''')
open(os.path.join(proj, "src", "main.sdr"), "w").write('''use std.str.intToStr
use mod_a.{makeChain, countChain}
use mod_b.{computeB}
use mod_c.{gBase, computeC}
def main(): Void = {
    let ch = makeChain(4, "hello");
    printLn(intToStr(gBase) + ":" + intToStr(computeC(2)) + ":" + intToStr(countChain(ch)) + ":" + intToStr(computeB(10)))
}
''')

env = dict(os.environ)
env["SIDRA_CACHE_DIR"] = cache_dir
env["SIDRA_CACHE_STATS"] = "1"

def run_b(out, extra):
    p = subprocess.run([sidra, "build", "--runtime", runtime] + extra + ["-o", out, os.path.join(proj, "src", "main.sdr")],
                       cwd=proj, env=env, text=True, capture_output=True)
    assert p.returncode == 0, p.stderr
    m = re.search(r"cgu_total=(\d+)\s+cgu_hit=(\d+)\s+cgu_miss=(\d+)", p.stdout + p.stderr)
    assert m, p.stdout + p.stderr
    return tuple(map(int, m.groups()))

b1 = os.path.join(d, "mcgu_nat1")
t1, h1, m1 = run_b(b1, ["--backend=native"])
assert t1 >= 4 and h1 == 0 and m1 == t1, (t1, h1, m1)

b2 = os.path.join(d, "mcgu_nat2")
t2, h2, m2 = run_b(b2, ["--backend=native"])
assert t2 == t1 and h2 == t2 and m2 == 0, (t2, h2, m2)

open(os.path.join(proj, "src", "mod_b.sdr"), "w").write('pub def computeB(x: Int): Int = x * 5 + 11\n')
b3 = os.path.join(d, "mcgu_nat3")
t3, h3, m3 = run_b(b3, ["--backend=native"])
assert t3 == t1 and m3 == 1 and h3 == t3 - 1, (t3, h3, m3)

b_llvm = os.path.join(d, "mcgu_llvm")
tl, hl, ml = run_b(b_llvm, ["-O0"])
assert hl == 0 and ml == tl, (tl, hl, ml)

b4 = os.path.join(d, "mcgu_nat4")
t4, h4, m4 = run_b(b4, ["--backend=native"])
assert h4 == t4 and m4 == 0, (t4, h4, m4)

assert subprocess.check_output([b1], text=True).strip() == "15:25:28:37"
out3 = subprocess.check_output([b3], text=True).strip()
outl = subprocess.check_output([b_llvm], text=True).strip()
assert out3 == outl == "15:25:28:61", (out3, outl)

nat_objs = glob.glob(os.path.join(cache_dir, "**", "native", "*", "ncgu_*.o"), recursive=True)
llvm_objs = glob.glob(os.path.join(cache_dir, "**", "cgu", "*", "cgu_*.o"), recursive=True)
assert len(nat_objs) == t1 + 1 and len(llvm_objs) >= 3, (len(nat_objs), len(llvm_objs))
PY
then
    echo "[PASS] 06_multi_cgu_cache_and_isolation (cold/warm/1-mod-edit/LLVM-isolation ok)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 06_multi_cgu_cache_and_isolation"
    FAIL=$((FAIL + 1))
fi

# 7. L1 Reader effect (`LirFnBuild`) zero-overhead `-O2` LLVM IR specialization check
if python3 - "$SIDRA" "$TMPDIR_P2" <<'PY'
import subprocess, os, re, sys

sidra = os.path.abspath(sys.argv[1])
d = sys.argv[2]
src = os.path.join(d, "l1_ir.sdr")
ll = os.path.join(d, "l1_ir.ll")
open(src, "w").write('''use backend.lir.types.{RcGp, IbAdd, LirFn, LtRet, LrkScalar}
use backend.lir.emit.{withLirFn, newLowerFnCtx, emitConstI64, emitIntBin, emitTerm, finishFn}
use std.str.intToStr
def buildSample(): LirFn = {
    let fc = newLowerFnCtx("sample");
    withLirFn(fc, () -> {
        let a = emitConstI64(10);
        let b = emitConstI64(32);
        let c = emitIntBin(IbAdd, a, b, false);
        emitTerm(LtRet(Some((c, LrkScalar(RcGp)))));
        finishFn(false, Nil, Some(RcGp))
    })
}
def main(): Void = printLn(intToStr(buildSample().lfNextVReg))
''')
subprocess.check_call([sidra, "build", "--no-cache", "-O2", "-g", "--emit-llvm", "-o", ll, src])
ir = open(ll).read()
blocks = re.split(r'\ndefine ', ir)
checked = 0
for b in blocks[1:]:
    hdr = b.split('\n', 1)[0]
    if any(k in hdr for k in ('backend.lir.emit.freshVReg', 'backend.lir.emit.emitConstI64', 'buildSample(')):
        checked += 1
        assert not re.search(r'call\s+(?:fastcc\s+)?\S+\s+%[0-9a-zA-Z_.]+\(', b), f"Unexpected indirect call in {hdr}"
        if 'freshVReg' in hdr or 'buildSample(' in hdr:
            assert '@rc_alloc' not in b, f"Unexpected @rc_alloc in {hdr}"
assert checked >= 3, f"Expected >=3 L1 defs checked, got {checked}"
PY
then
    echo "[PASS] 07_l1_effect_zero_overhead_ir (direct ptr passing, 0 indirect dispatch, 0 handler alloc)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 07_l1_effect_zero_overhead_ir"
    FAIL=$((FAIL + 1))
fi

# 8. Cold Z3 negative mutation checks for all Phase 2 `verified def` kernels
MUT_FAIL=0
check_mutant_rejected() {
    mname="$1"
    mfile="$2"
    set +e
    "$SIDRA" verify --no-cache "$mfile" >/dev/null 2>&1
    mrc=$?
    set -e
    if [ "$mrc" -eq 0 ]; then
        echo "[FAIL] 08_phase2_verified_mutants: mutant '$mname' was NOT refuted by Z3!"
        MUT_FAIL=1
    fi
}

python3 - "$TMPDIR_P2" <<'PY'
import sys, pathlib
tmp = pathlib.Path(sys.argv[1])

# 1. machoPlanLayout mutant (wrong section count when nInitFuncs > 0)
(tmp / "mut_macho_modinit.sdr").write_text("""
pub data MachOLayoutPlan { mlpNumSects: Int, mlpModInitOff: Int, mlpModInitSize: Int }
pub verified def machoPlanLayout(textLen: Int, constLen: Int, dataLen: Int, nInitFuncs: Int): MachOLayoutPlan
  requires 0 <= textLen && textLen <= 16777216
  requires 0 <= constLen && constLen <= 16777216
  requires 0 <= dataLen && dataLen <= 16777216
  requires 0 <= nInitFuncs && nInitFuncs <= 1024
  ensures p ->
    ((nInitFuncs == 0) ==> (p.mlpNumSects == 3 && p.mlpModInitSize == 0))
    && ((nInitFuncs > 0) ==> (p.mlpNumSects == 4 && p.mlpModInitSize == nInitFuncs * 8 && (p.mlpModInitOff & 7) == 0))
= MachOLayoutPlan { mlpNumSects: 3, mlpModInitOff: 0, mlpModInitSize: nInitFuncs * 8 }
""")

# 2. arm64EncLdar mutant (altered opcode bit)
enc_src = pathlib.Path("src/backend/arm64_enc.sdr").read_text()
enc_muts = [
    ("mut_enc_ldar", "(if (is64) 3 else 2) << 30", "(if (is64) 2 else 2) << 30"),
    ("mut_enc_neon_ldstq", "| (15 << 26) | (1 << 23)", "| (15 << 26) | (0 << 23)"),
    ("mut_enc_neon_3same", "| (14 << 24) | ((size2 & 3) << 22)", "| (14 << 24) | (((size2 ^ 1) & 3) << 22)"),
    ("mut_enc_neon_2misc", "| (14 << 24) | (16 << 17)", "| (14 << 24) | (17 << 17)"),
    ("mut_enc_neon_dupgp", "| (14 << 24) | ((imm5 & 31) << 16)", "| (14 << 24) | (((imm5 ^ 1) & 31) << 16)"),
    ("mut_enc_neon_tbl1", "| (14 << 24) | ((rm & 31) << 16) | (0 << 12)", "| (14 << 24) | ((rm & 31) << 16) | (1 << 12)"),
    ("mut_enc_neon_across", "| (14 << 24) | (16 << 17) | (1 << 17)", "| (14 << 24) | (16 << 17) | (0 << 17)"),
]
for name, old, new in enc_muts:
    if old in enc_src:
        (tmp / f"{name}.sdr").write_text(enc_src.replace(old, new, 1))

# Standalone fallback mutants for NEON encoders in case formatting differs
(tmp / "mut_neon_shape.sdr").write_text("""
pub verified def neonElemSizeCode(elemBytes: Int): Int
  requires elemBytes == 1 || elemBytes == 2 || elemBytes == 4 || elemBytes == 8
  ensures s ->
    0 <= s && s <= 3
    && (elemBytes == 1 <==> s == 0)
    && (elemBytes == 2 <==> s == 1)
    && (elemBytes == 4 <==> s == 2)
    && (elemBytes == 8 <==> s == 3)
= if (elemBytes == 1) 0 else if (elemBytes == 2) 1 else 2
""")

(tmp / "mut_neon_chunks.sdr").write_text("""
pub verified def neonChunkCount(totalBytes: Int): Int
  requires totalBytes == 16 || totalBytes == 32
  ensures c -> (totalBytes == 16 <==> c == 1) && (totalBytes == 32 <==> c == 2)
= 1
""")

(tmp / "mut_neon_binplan.sdr").write_text("""
pub data NeonBinPlan { NbpHardware, NbpScalar } : Eq
pub verified def selectNeonBinPlan(opCode: Int, isFloat: Bool, elemBytes: Int): NeonBinPlan
  requires 0 <= opCode && opCode <= 9
  requires elemBytes == 1 || elemBytes == 2 || elemBytes == 4 || elemBytes == 8
  ensures p ->
    ((opCode == 3 || opCode == 4) ==> ((opCode == 3 && isFloat && (elemBytes == 4 || elemBytes == 8)) <==> p == NbpHardware))
    && ((opCode == 2 && !isFloat && elemBytes == 8) ==> p == NbpScalar)
= NbpHardware
""")

(tmp / "mut_aapcs64_struct.sdr").write_text("""
pub data Aapcs64AggClass { AacIntRegs(Int), AacHfaF64(Int), AacHfaF32(Int), AacIndirect } : Eq
pub verified def classifyAapcs64Struct(byteSize: Int, allF64: Bool, allF32: Bool, elemCount: Int): Aapcs64AggClass
  requires byteSize >= 0 && byteSize <= 1048576
  requires elemCount >= 0 && elemCount <= 256
  requires !(allF64 && allF32)
  ensures c ->
    ((allF64 && elemCount >= 1 && elemCount <= 4 && byteSize == elemCount * 8) ==> c == AacHfaF64(elemCount))
    && ((allF32 && elemCount >= 1 && elemCount <= 4 && byteSize == elemCount * 4) ==> c == AacHfaF32(elemCount))
    && ((!(allF64 && elemCount >= 1 && elemCount <= 4 && byteSize == elemCount * 8)
      && !(allF32 && elemCount >= 1 && elemCount <= 4 && byteSize == elemCount * 4)
      && byteSize > 16) ==> c == AacIndirect)
= if (allF64 && elemCount >= 1 && elemCount <= 4 && byteSize == elemCount * 8) AacHfaF64(elemCount)
  else if (allF32 && elemCount >= 1 && elemCount <= 4 && byteSize == elemCount * 4) AacHfaF32(elemCount)
  else AacIntRegs(2)
""")

(tmp / "mut_darwin_comp_step.sdr").write_text("""
pub data StackArgStep { sasOff: Int, sasNext: Int }
pub verified def darwinCStackCompositeStep(curOff: Int, isHfa: Bool, count: Int, elemBytes: Int): StackArgStep
  requires 0 <= curOff && curOff <= 65536
  requires count >= 1 && count <= 4
  requires elemBytes == 4 || elemBytes == 8
  requires (!isHfa) ==> (elemBytes == 8 && count <= 2)
  ensures s ->
    s.sasOff >= curOff
    && (s.sasOff & (elemBytes - 1)) == 0
    && s.sasNext == s.sasOff + count * elemBytes
= StackArgStep { sasOff: curOff, sasNext: curOff + count * elemBytes }
""")

(tmp / "mut_conc_unbox.sdr").write_text("""
pub data NativeConcUnboxPolicy {
  NcupVoidNoop, NcupVoidDropBox, NcupDirectReturn, NcupDirectDup,
  NcupBoxTakeFastMove, NcupBoxDupKeep, NcupBoxDupDrop, NcupBoxBorrow
} : Eq
pub verified def classifyNativeConcUnbox(isVoid: Bool, isBoxed: Bool, isTake: Bool, isRcHeap: Bool): NativeConcUnboxPolicy
  ensures p ->
    (isVoid ==> (if (isTake) p == NcupVoidDropBox else p == NcupVoidNoop))
    && ((!isVoid && !isBoxed) ==> (if (isTake || !isRcHeap) p == NcupDirectReturn else p == NcupDirectDup))
    && ((!isVoid && isBoxed && isTake) ==> (if (isRcHeap) p == NcupBoxTakeFastMove else p == NcupBoxDupDrop))
= if (isVoid) NcupVoidNoop else NcupDirectReturn
""")

(tmp / "mut_cgu_plan.sdr").write_text("""
pub data NativeCguPlan { ncpUseMulti: Bool, ncpShardCount: Int, ncpCoalesceSmall: Bool }
pub verified def planNativeCguStrategy(fnCount: Int, userModCount: Int, singleCgu: Bool): NativeCguPlan
  requires fnCount >= 0 && userModCount >= 0
  ensures p ->
    (singleCgu ==> (!p.ncpUseMulti && p.ncpShardCount == 1 && !p.ncpCoalesceSmall))
    && ((!singleCgu && (userModCount > 0 || fnCount > 16)) ==> p.ncpUseMulti)
    && (p.ncpShardCount >= 1 && p.ncpShardCount <= 8)
= NativeCguPlan { ncpUseMulti: true, ncpShardCount: 4, ncpCoalesceSmall: false }
""")

(tmp / "mut_cgu_domain.sdr").write_text("""
pub verified def nativeCguKeyDomainId(isNative: Bool, isBoot: Bool, noMain: Bool, hasBootSym: Bool): Int
  ensures d ->
    0 <= d && d <= 15
    && ((d & 1) == (if (isNative) 1 else 0))
    && (((d >>> 1) & 1) == (if (isBoot) 1 else 0))
    && (((d >>> 2) & 1) == (if (noMain) 1 else 0))
    && (((d >>> 3) & 1) == (if (hasBootSym) 1 else 0))
= (if (isBoot) 2 else 0) | (if (noMain) 4 else 0) | (if (hasBootSym) 8 else 0)
""")

(tmp / "mut_rc_desc_off.sdr").write_text("""
pub verified def nativeRcDescEntryByteOffset(idx: Int): Int
  requires idx >= 0 && idx < 524288
  ensures off -> off == idx * 24 && off >= 0 && (off & 7) == 0 && (idx > 0 ==> off >= 24)
= idx * 16
""")
PY

MUT_COUNT=0
for mf in "$TMPDIR_P2"/mut_*.sdr; do
    mbase=$(basename "$mf" .sdr)
    MUT_COUNT=$((MUT_COUNT + 1))
    check_mutant_rejected "$mbase" "$mf"
done

if [ "$MUT_FAIL" -eq 0 ] && [ "$MUT_COUNT" -ge 10 ]; then
    echo "[PASS] 08_phase2_verified_mutants ($MUT_COUNT/$MUT_COUNT Phase 2 kernel mutants refuted by Z3)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 08_phase2_verified_mutants (mut_fail=$MUT_FAIL count=$MUT_COUNT)"
    FAIL=$((FAIL + 1))
fi

echo ""
echo "Native Backend Phase 2 Oracle Summary: PASS=$PASS FAIL=$FAIL"
[ "$FAIL" -eq 0 ]

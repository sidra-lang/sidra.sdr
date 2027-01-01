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
#   07. L1 Reader effect (`RoastFn`) zero-overhead `-O2` LLVM IR specialization check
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
t1, h1, m1 = run_b(b1, ["--backend=native", "-O0"])
assert t1 >= 4 and h1 == 0 and m1 == t1, (t1, h1, m1)

b2 = os.path.join(d, "mcgu_nat2")
t2, h2, m2 = run_b(b2, ["--backend=native", "-O0"])
assert t2 == t1 and h2 == t2 and m2 == 0, (t2, h2, m2)

# Same output path warm rebuild must hit whole-project cache (`project_hit=1`)
p_skip = subprocess.run([sidra, "build", "--runtime", runtime, "--backend=native", "-O0", "-o", b2, os.path.join(proj, "src", "main.sdr")],
                        cwd=proj, env=env, text=True, capture_output=True)
assert p_skip.returncode == 0 and "project_hit=1" in (p_skip.stdout + p_skip.stderr), p_skip.stdout + p_skip.stderr

open(os.path.join(proj, "src", "mod_b.sdr"), "w").write('pub def computeB(x: Int): Int = x * 5 + 11\n')
b3 = os.path.join(d, "mcgu_nat3")
t3, h3, m3 = run_b(b3, ["--backend=native", "-O0"])
assert t3 == t1 and m3 == 1 and h3 == t3 - 1, (t3, h3, m3)

b_llvm = os.path.join(d, "mcgu_llvm")
tl, hl, ml = run_b(b_llvm, ["-O0"])
assert hl == 0 and ml == tl, (tl, hl, ml)

b4 = os.path.join(d, "mcgu_nat4")
t4, h4, m4 = run_b(b4, ["--backend=native", "-O0"])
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

# 7. L1 Reader effect (`RoastFn`) zero-overhead `-O2` LLVM IR specialization check
if python3 - "$SIDRA" "$TMPDIR_P2" <<'PY'
import subprocess, os, re, sys

sidra = os.path.abspath(sys.argv[1])
d = sys.argv[2]
src = os.path.join(d, "l1_ir.sdr")
ll = os.path.join(d, "l1_ir.ll")
open(src, "w").write('''use backend.roast.types.{RcGp, IbAdd, Fn, Ret, RetScalar}
use backend.roast.emit.{withRoastFn, newLowerFnCtx, emitConstI64, emitIntBin, emitTerm, finishFn}
use std.str.intToStr
def buildSample(): Fn = {
    let fc = newLowerFnCtx("sample");
    withRoastFn(fc, () -> {
        let a = emitConstI64(10);
        let b = emitConstI64(32);
        let c = emitIntBin(IbAdd, a, b, false);
        emitTerm(Ret(Some((c, RetScalar(RcGp)))));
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
    if any(k in hdr for k in ('backend.roast.emit.freshVReg', 'backend.roast.emit.emitConstI64', 'buildSample(')):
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

# 8. Verbatim production cold Z3 negative mutation checks for all Phase 2 `verified def` kernels
MUT_OUT_FILE="$TMPDIR_P2/mutants_count.txt"
if python3 - "$SIDRA" "$TMPDIR_P2" "$MUT_OUT_FILE" <<'PY'
import sys, pathlib, subprocess, os

sidra = os.path.abspath(sys.argv[1])
tmp = pathlib.Path(sys.argv[2])
count_file = pathlib.Path(sys.argv[3])
total_mutants = 0
total_kernels = set()

def run_verify(fn_name, path):
    p = subprocess.run([sidra, "verify", "--no-cache", "--fn", fn_name, str(path)],
                       text=True, capture_output=True)
    return p.returncode, p.stdout + p.stderr

def slice_between(file_path, start_prefix, end_prefix=None, extra_prefix=""):
    lines = pathlib.Path(file_path).read_text().splitlines()
    s = next(i for i, l in enumerate(lines) if l.startswith(start_prefix))
    e = len(lines) if end_prefix is None else next(i for i, l in enumerate(lines) if i > s and l.startswith(end_prefix))
    return extra_prefix + "\n".join(lines[s:e]) + "\n"

def verify_mutants(group_name, base_src, cases):
    global total_mutants
    # First prove the unmutated verbatim production slice passes cold Z3 for every target kernel!
    base_file = tmp / f"base_{group_name}.sdr"
    base_file.write_text(base_src)
    tested_fns = sorted({fn for _, fn, _, _ in cases})
    for fn in tested_fns:
        rc, out = run_verify(fn, base_file)
        assert rc == 0, f"Unmutated kernel '{fn}' in {group_name} failed cold verify:\n{out}"
        total_kernels.add(fn)
    # Then assert every mutant hits exactly once and triggers the exact kernel postcondition error!
    for mname, fn, old, new in cases:
        cnt = base_src.count(old)
        assert cnt == 1, f"Mutant '{mname}' anchor {old!r} matched {cnt} times (expected 1) in {group_name}"
        mf = tmp / f"mut_{group_name}_{mname}.sdr"
        mf.write_text(base_src.replace(old, new, 1))
        rc, out = run_verify(fn, mf)
        expect = f"postcondition of `{fn}` may not hold"
        assert rc != 0 and "error[verify]" in out and expect in out, (
            f"Mutant '{mname}' for '{fn}' was NOT refuted with '{expect}' (rc={rc}):\n{out}"
        )
        total_mutants += 1

# Group A: arm64_enc.sdr verbatim (LDAR + all 6 NEON encoders + FpBin + IntToFp + FpToIntZero + UMOV)
enc_src = pathlib.Path("src/backend/arm64_enc.sdr").read_text()
verify_mutants("enc", enc_src, [
    ("ldar_size", "arm64EncLdar", "((if (is64) 3 else 2) << 30)", "((if (is64) 2 else 2) << 30)"),
    ("neon_ldstq", "arm64EncNeonLdrStrQ", "| ((if (isLoad) 3 else 2) << 22)", "| ((if (isLoad) 2 else 2) << 22)"),
    ("neon_3same", "arm64EncNeon3Same", "= 1310721024 // 0x4E200400", "= 1310721025 // 0x4E200400"),
    ("neon_2misc", "arm64EncNeon2RegMisc", "= 1310722048 // 0x4E200800", "= 1310722049 // 0x4E200800"),
    ("neon_dupgp", "arm64EncNeonDupGp", "= 1308625920 // 0x4E000C00", "= 1308625921 // 0x4E000C00"),
    ("neon_tbl1", "arm64EncNeonTbl1", "= 1308622848 // 0x4E000000", "= 1308622849 // 0x4E000000"),
    ("neon_across", "arm64EncNeonAcross", "= 1311770624 // 0x4E300800", "= 1311770625 // 0x4E300800"),
    ("fp_bin_fminnm", "arm64EncFpBin", "| (op4 << 12)", "| ((op4 & 6) << 12)"),
    ("ucvtf_unsigned", "arm64EncIntToFp", "| ((if (isUnsigned) 3 else 2) << 16)", "| (2 << 16)"),
    ("fcvtzu_unsigned", "arm64EncFpToIntZero", "| ((if (isUnsigned) 1 else 0) << 16)", "| (0 << 16)"),
    ("umov_width", "arm64EncNeonUmov0", "| (elemBytes << 16)", "| (1 << 16)"),
])

# Group B: macho.sdr verbatim (machoSelectSymAddrPlan + machoRelocProps + machoPlanLayout)
macho_pure = slice_between("src/backend/macho.sdr", "pub def machoRelocUnsigned", "// 2. Object Section")
verify_mutants("macho", macho_pure, [
    ("symaddr_got", "machoSelectSymAddrPlan", "msapHiReloc: 5,", "msapHiReloc: 3,"),
    ("reloc_props", "machoRelocProps", "rType == 2 || rType == 3 || rType == 5", "rType == 2 || rType == 3"),
    ("plan_nsects", "machoPlanLayout", "let nSects = if (initFuncCount > 0) 4 else 3;", "let nSects = 3;"),
])

# Group C: regalloc.sdr verbatim (aapcs64PlaceArg incl. R2 stack mutants + darwinCStackCompositeStep + raSpillSlotCanReuse)
ra_overlap = slice_between("src/backend/regalloc.sdr", "/// Exact closed-interval overlap", "/// Verified pair count")
ra_pure = slice_between("src/backend/regalloc.sdr", "/// Result of one Darwin", "/// Place a `CallArgKind`", extra_prefix=ra_overlap + "\n")
verify_mutants("regalloc", ra_pure, [
    ("aapcs64_fp_boundary", "aapcs64PlaceArg", "if (curFp + count <= 8)", "if (curFp + count < 8)"),
    ("aapcs64_gp_exhaust", "aapcs64PlaceArg", "apStackOff: st.sasOff, apStackSize: count * 8,\n        apNextGp: 8, apNextFp: curFp, apNextStackOff: st.sasNext,", "apStackOff: st.sasOff, apStackSize: count * 8,\n        apNextGp: curGp, apNextFp: curFp, apNextStackOff: st.sasNext,"),
    ("aapcs64_hfa_stack_cnt0", "aapcs64PlaceArg", "apKind: AapStackComposite, apBaseReg: 0, apRegCount: count,\n        apStackOff: st.sasOff, apStackSize: count * elemBytes,", "apKind: AapStackComposite, apBaseReg: 0, apRegCount: 0,\n        apStackOff: st.sasOff, apStackSize: count * elemBytes,"),
    ("aapcs64_gp_stack_cnt1", "aapcs64PlaceArg", "apKind: AapStackComposite, apBaseReg: 0, apRegCount: count,\n        apStackOff: st.sasOff, apStackSize: count * 8,", "apKind: AapStackComposite, apBaseReg: 0, apRegCount: 1,\n        apStackOff: st.sasOff, apStackSize: count * 8,"),
    ("aapcs64_darwin_scalar_plus8", "aapcs64PlaceArg", "apStackOff: st.sasOff, apStackSize: elemBytes,\n        apNextGp: 8, apNextFp: curFp, apNextStackOff: st.sasNext,", "apStackOff: st.sasOff + 8, apStackSize: elemBytes,\n        apNextGp: 8, apNextFp: curFp, apNextStackOff: st.sasNext + 8,"),
    ("comp_step_align", "darwinCStackCompositeStep", "let off = (curOff + aln - 1) & (0 - aln);", "let off = curOff;"),
    ("spill_reuse_ivend", "raSpillSlotCanReuse", "\n  = prevMaxEnd < ivStart", "\n  = prevMaxEnd < ivEnd"),
])

# Group D: roast/abi.sdr verbatim (mergeAapcs64LeafSummary + cStructFieldStep + classifyAapcs64Struct + planCellStorageLayout)
abi_pure = slice_between("src/backend/roast/abi.sdr", "pub data NativeCAbiKind", "/// Pure null-niche runtime check")
verify_mutants("abi", abi_pure, [
    ("hfa_merge_mix", "mergeAapcs64LeafSummary", "else if (accKind == leafKind && leafKind != 3) leafKind", "else if (leafKind != 3) leafKind"),
    ("cstruct_field_step", "cStructFieldStep", "let aligned = (curOff + fieldAlign - 1) & (0 - fieldAlign);", "let aligned = curOff;"),
    ("classify_struct_gt16", "classifyAapcs64Struct", "else AacIndirect(byteSz, align)", "else AacIntRegs(2, byteSz)"),
    ("cell_i32_direct", "planCellStorageLayout", "CakInt32 -> CellStoragePlan { cspMode: CsmScalarI32, cspAllocBytes: 8, cspZeroInit: false, cspDirectCOutPtr: true },", "CakInt32 -> CellStoragePlan { cspMode: CsmSidraInline, cspAllocBytes: 8, cspZeroInit: false, cspDirectCOutPtr: false },"),
    ("cell_struct_zero", "planCellStorageLayout", "CellStoragePlan { cspMode: CsmPackedCStruct, cspAllocBytes: allocSz, cspZeroInit: true, cspDirectCOutPtr: true }", "CellStoragePlan { cspMode: CsmPackedCStruct, cspAllocBytes: allocSz, cspZeroInit: false, cspDirectCOutPtr: true }"),
    ("cell_has_rc_inline", "planCellStorageLayout", "= if (innerHasRc) {", "= if (false) {"),
])

# Group E: roast/conc.sdr verbatim (concConsumerUnboxMode + nativeConcFastMoveSentinels + classifyNativeConcUnbox)
mt_unbox = slice_between("src/core/rc/mt_kernel.sdr", "pub def rcUnboxShouldFastMove", "// 3. Monotonic")
conc_pure = slice_between("src/backend/roast/conc.sdr", "/// Consumer concurrency operation", "// 2. Boxing / Unboxing", extra_prefix=mt_unbox + "\n")
verify_mutants("conc", conc_pure, [
    ("mvar_read_cancel_mode", "concConsumerUnboxMode", "NccoMVarReadCancel -> 2,", "NccoMVarReadCancel -> 1,"),
    ("fast_move_mt_minus2", "nativeConcFastMoveSentinels", "ConcFastMoveSentinels { cfmsStUniqueRc: 1, cfmsMtUniqueRc: -1 }", "ConcFastMoveSentinels { cfmsStUniqueRc: 1, cfmsMtUniqueRc: -2 }"),
    ("mvar_void_read_drop", "classifyNativeConcUnbox", "if (mode == 0 || mode == 2) NcupVoidDropBox else NcupVoidNoop", "if (mode == 0) NcupVoidDropBox else NcupVoidNoop"),
])

# Group F: roast/simd.sdr verbatim (selectNeonBinPlan + selectNeonUnaryPlan + planSimdReduce + planSimdElemCast + planSimdMaskedLoad + planSimdActiveRangeCheck)
simd_pure = slice_between("src/backend/roast/simd.sdr", "/// Verified mapping from SIMD", "// 2. Lane Load / Store")
verify_mutants("simd", simd_pure, [
    ("bin_add", "selectNeonBinPlan", "sz, 16) // ADD", "sz, 17) // ADD"),
    ("bin_min_max", "selectNeonBinPlan", "isUnsigned, sz, 13)", "isUnsigned, sz, 12)"),
    ("bin_sqadd_sqsub", "selectNeonBinPlan", "isUnsigned, sz, 1)", "isUnsigned, sz, 5)"),
    ("bin_fminnm_fmaxnm", "selectNeonBinPlan", "NbpHardware(false, 2 + fBit, 24)", "NbpHardware(false, fBit, 24)"),
    ("unary_frintn", "selectNeonUnaryPlan", "else NupHardware(false, fBit, 24) // FRINTN", "else NupHardware(false, fBit, 25) // FRINTN"),
    ("reduce_u32_ext", "planSimdReduce", "else if (elemBytes == 4) SimdReducePlan { srpKind: SrkIntAddv, srpExt: if (isUnsigned) SreZext32 else SreSext32 }", "else if (elemBytes == 4) SimdReducePlan { srpKind: SrkIntAddv, srpExt: SreSext32 }"),
    ("cast_u64_to_f64", "planSimdElemCast", "else if (!srcFloat && dstFloat) {\n    ScpIntToFp(srcUnsigned, dstBytes == 8)", "else if (!srcFloat && dstFloat) {\n    ScpIntToFp(false, dstBytes == 8)"),
    ("cast_f32_to_i32_sat", "planSimdElemCast", "else (-2147483648, 2147483647);", "else (-2147483648, 0);"),
    ("masked_passthru", "planSimdMaskedLoad", "\n  = if (isTailCount) SmiaZeroDst else SmiaCopyPassthru", "\n  = SmiaZeroDst"),
    ("range_clz_63", "planSimdActiveRangeCheck", "SimdActiveRangePlan { sarpCheckBounds: true, sarpClzSubBase: 64, sarpUnitScale: elemBytes }", "SimdActiveRangePlan { sarpCheckBounds: true, sarpClzSubBase: 63, sarpUnitScale: elemBytes }"),
    ("range_str_scale1", "planSimdActiveRangeCheck", "sarpClzSubBase: 64, sarpUnitScale: elemBytes", "sarpClzSubBase: 64, sarpUnitScale: 1"),
])

# Group G: roast/lower.sdr verbatim (nativeRcDescEntryByteOffset + nativeBootKeyDepsWord + planNativeModInitVisibility + planCallbackTrampolineEmission)
lower_off_pure = slice_between("src/backend/roast/lower.sdr", "/// Verified byte offset of entry", "def emitCguDynRcInitFns")
lower_types_prefix = slice_between("src/backend/roast/types.sdr", "/// Program-level dependency summary", "pub data LowerModCtx")
lower_init_pure = slice_between(
    "src/backend/roast/lower.sdr",
    "/// Verified 7-bit bijective digest word",
    "def collectTermCallbackTargets",
    extra_prefix=lower_types_prefix + "\n"
)
verify_mutants("lower_off", lower_off_pure, [
    ("rc_desc_stride", "nativeRcDescEntryByteOffset", "\n  = idx * 24", "\n  = idx * 16"),
])
verify_mutants("lower_init", lower_init_pure, [
    ("boot_dep_cb_bit", "nativeBootKeyDepsWord", "| (if (dep.nbdsHasAnyCallback) 64 else 0)", "| 0"),
    ("ordinary_no_mod_init", "planNativeModInitVisibility", "nmipRegisterModInit: hasEarly,", "nmipRegisterModInit: needInit,"),
    ("worker_cb_export", "planNativeModInitVisibility", "let exportOnce = needInit && dep.nbdsIsMultiCgu;", "let exportOnce = false;"),
    ("cb_owner_nonlocal", "planCallbackTrampolineEmission", "let emitDef = targetIsCallbackUsed && (!isMultiCgu || targetIsLocalDef);", "let emitDef = targetIsCallbackUsed;"),
])

# Group H: cgu.sdr verbatim (planNativeCguStrategy + nativeCguKeyDomainId)
cgu_pure = slice_between("src/backend/cgu.sdr", "/// Structured partitioning decision", "// 2. Program Partitioning")
verify_mutants("cgu", cgu_pure, [
    ("cgu_single_override", "planNativeCguStrategy", "if (singleCgu || (userModCount == 0 && fnCount <= 16))", "if (userModCount == 0 && fnCount <= 16)"),
    ("cgu_domain_bit0", "nativeCguKeyDomainId", "\n  = (if (isNative) 1 else 0)", "\n  = 0"),
])

# Group I: sidra.sdr verbatim (nativeBackendCliErrorCode)
cli_pure = slice_between("src/sidra.sdr", "/// Pure CLI compatibility decision", "pub data CliTokenAction")
verify_mutants("cli", cli_pure, [
    ("cli_script_err", "nativeBackendCliErrorCode", "else if (isScriptOrEval) 4", "else if (isScriptOrEval) 0"),
])
count_file.write_text(f"{total_mutants} mutants across {len(total_kernels)} kernels")
print(f"VERBATIM_MUTANTS_OK={total_mutants} KERNELS={len(total_kernels)}")
PY
then
    MUT_SUMMARY="$(cat "$MUT_OUT_FILE")"
    echo "[PASS] 08_phase2_verified_mutants ($MUT_SUMMARY proved + refuted cold by Z3)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 08_phase2_verified_mutants"
    FAIL=$((FAIL + 1))
fi

# 9. Multi-CGU worker `fnPtrTyped` callback linking + dynamic library `extern` GOT address loading (`labs`)
if python3 - "$SIDRA" "$RUNTIME" "$TMPDIR_P2" <<'PY'
import subprocess, os, sys

sidra = os.path.abspath(sys.argv[1])
runtime = os.path.abspath(sys.argv[2])
d = sys.argv[3]

# 9a. Dynamic library extern function pointer (`labs`) via GOT_LOAD_PAGE21 / GOT_LOAD_PAGEOFF12
ext_sdr = os.path.join(d, "09_ext.sdr")
ext_o = os.path.join(d, "09_ext_nat.o")
ext_l = os.path.join(d, "09_ext_llvm")
ext_n = os.path.join(d, "09_ext_nat")
open(ext_sdr, "w").write('''use sys.ffi.fnPtrTyped
extern "labs" def labs(x: Int): Int
extern ptr def via(fp: CFnPtr (Int -> Int), x: Int): Int
def main(): Int = via(fnPtrTyped(labs), -42)
''')
subprocess.check_call([sidra, "build", "--no-project", "--no-cache", "-O0", "--runtime", runtime, "-o", ext_l, ext_sdr])
subprocess.check_call([sidra, "build", "--no-project", "--no-cache", "--backend=native", "--runtime", runtime, "-o", ext_n, ext_sdr])
subprocess.check_call([sidra, "build", "--no-project", "--no-cache", "--backend=native", "-c", "-o", ext_o, ext_sdr])
relocs = subprocess.check_output(["otool", "-rv", ext_o], text=True)
assert "GOTLDP" in relocs and "GOTLDPOF" in relocs and "_labs" in relocs, relocs
assert subprocess.run([ext_l]).returncode == 42
assert subprocess.run([ext_n]).returncode == 42

# 9b. Worker CGU callback trampoline resolving global `___sdr_ninit_once` in multi-CGU & single-CGU modes
cb_dir = os.path.join(d, "09_cb")
os.makedirs(os.path.join(cb_dir, "src"))
open(os.path.join(cb_dir, "sidra.toml"), "w").write('[package]\nname = "cb_r1"\nversion = "0.1.0"\n')
open(os.path.join(cb_dir, "src", "worker.sdr"), "w").write('''use sys.ffi.fnPtrTyped
def inc(x: Int): Int = x + 1
extern ptr def callIt(fp: CFnPtr (Int -> Int), x: Int): Int
pub def apply(x: Int): Int = callIt(fnPtrTyped(inc), x)
''')
open(os.path.join(cb_dir, "src", "main.sdr"), "w").write('''use worker.apply
def main(): Int = apply(41)
''')
for tag, extra in [("llvm", ["-O0"]), ("nat_scgu", ["--backend=native", "--single-cgu"]), ("nat_mcgu", ["--backend=native"])]:
    outb = os.path.join(d, f"09_cb_{tag}")
    subprocess.check_call([sidra, "build", "--no-cache", "--runtime", runtime] + extra + ["-o", outb, os.path.join(cb_dir, "src", "main.sdr")], cwd=cb_dir)
    rc = subprocess.run([outb]).returncode
    assert rc == 42, f"{tag} exited {rc}"
PY
then
    echo "[PASS] 09_r1_worker_cb_and_got_extern (multi-CGU worker cb + dylib GOTLDP/GOTLDPOF _labs)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 09_r1_worker_cb_and_got_extern"
    FAIL=$((FAIL + 1))
fi

# 10. `Cell T` out-param runtime aliasing preservation (`Cell Int`, staged `Cell Int32`, staged `Cell Pair16`, dynamic alias)
cat > "$TMPDIR_P2/10_alias.c" <<'EOF'
#include <stdint.h>
typedef struct { int64_t a; int32_t b; int32_t c; } Pair16;
long update_i64(long *x, long *y) { *x = 41; *y += 1; return *x; }
int32_t update_i32(int32_t *x, int32_t *y) { *x = 41; *y += 1; return *x; }
int64_t update_pair(Pair16 *x, Pair16 *y) {
    x->a = 100; x->b = 20; x->c = 3;
    y->a += 5; y->b += 6; y->c += 7;
    return x->a + x->b + x->c;
}
EOF
clang -c "$TMPDIR_P2/10_alias.c" -o "$TMPDIR_P2/10_alias.o"

cat > "$TMPDIR_P2/10_alias.sdr" <<'EOF'
use std.str.intToStr
extern data Pair16 { a: Int, b: Int32, c: Int32 }
extern "update_i64" def updateI64(x: Cell Int, y: Cell Int): Int
extern "update_i32" def updateI32(x: Cell Int32, y: Cell Int32): Int32
extern "update_pair" def updatePair(x: Cell Pair16, y: Cell Pair16): Int

def runDyn(same: Bool): String = {
    let p1 = cell (Pair16 { a: 1, b: 2i32, c: 3i32 });
    let p2 = cell (Pair16 { a: 10, b: 20i32, c: 30i32 });
    let r = updatePair(if (same) p1 else p2, p1);
    let v1 = @p1;
    let v2 = @p2;
    intToStr(r) + ":" + intToStr(v1.a + i32ToInt(v1.b) + i32ToInt(v1.c)) + ":" + intToStr(v2.a + i32ToInt(v2.b) + i32ToInt(v2.c))
}

def main(): Void = {
    let c64 = cell 3;
    let r64 = updateI64(c64, c64);
    let c32 = cell 3i32;
    let r32 = updateI32(c32, c32);
    printLn(intToStr(r64) + ":" + intToStr(@c64) + "|" + intToStr(i32ToInt(r32)) + ":" + intToStr(i32ToInt(@c32)));
    printLn(runDyn(true) + "|" + runDyn(false))
}
EOF
"$SIDRA" build --no-project --no-cache -O0 -c -o "$TMPDIR_P2/10_llvm.o" "$TMPDIR_P2/10_alias.sdr"
"$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P2/10_nat.o" "$TMPDIR_P2/10_alias.sdr"
clang "$TMPDIR_P2/10_llvm.o" "$TMPDIR_P2/10_alias.o" "$RUNTIME" -lm -o "$TMPDIR_P2/10_llvm"
clang "$TMPDIR_P2/10_nat.o" "$TMPDIR_P2/10_alias.o" "$RUNTIME" -lm -o "$TMPDIR_P2/10_nat"
"$TMPDIR_P2/10_llvm" > "$TMPDIR_P2/10_llvm.out"
"$TMPDIR_P2/10_nat" > "$TMPDIR_P2/10_nat.out"
if cmp -s "$TMPDIR_P2/10_llvm.out" "$TMPDIR_P2/10_nat.out" \
   && [ "$(cat "$TMPDIR_P2/10_nat.out" | tr '\n' '/')" = "42:42|42:42/141:141:60|123:24:123/" ]; then
    echo "[PASS] 10_r1_cell_out_aliasing (Cell Int, Cell Int32, Cell Pair16 static & dynamic alias)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 10_r1_cell_out_aliasing"
    cat "$TMPDIR_P2/10_llvm.out"
    cat "$TMPDIR_P2/10_nat.out"
    FAIL=$((FAIL + 1))
fi

# 11. `MVar Void` zero retention on `mvarRead`, `mvarReadCancel`, and cross-thread `spawn(mvarRead)`
run_oracle "11_r1_mvar_void_zero_leak" <<'EOF'
use std.conc.{mvarNew, mvarRead, mvarReadCancel, mvarTake, cancelToken, cancelSourceNew, cancelClose, spawn, await}
use sys.rc.{liveBytes, drainDrops, collectCycles}
use std.str.intToStr

def batchRead(n: Int): Int = {
    for (i = 0) {
        if (i < n) {
            let m = mvarNew(());
            mvarRead(m);
            mvarTake(m);
            continue(i + 1)
        }
    };
    let _ = drainDrops(0);
    let _ = collectCycles();
    liveBytes()
}

def batchCancel(n: Int): Int = {
    for (i = 0) {
        if (i < n) {
            let m = mvarNew(());
            let src = cancelSourceNew();
            let _ = mvarReadCancel(m, cancelToken(src));
            cancelClose(src);
            mvarTake(m);
            continue(i + 1)
        }
    };
    let _ = drainDrops(0);
    let _ = collectCycles();
    liveBytes()
}

def main(): Void = {
    let a1 = batchRead(10);
    let b1 = batchRead(500);
    let c1 = batchRead(500);
    let a2 = batchCancel(10);
    let b2 = batchCancel(500);
    let c2 = batchCancel(500);
    // Also exercise cross-thread MVar Void read
    let ms = mvarNew(());
    let t = spawn(() -> mvarRead(ms));
    await(t);
    mvarTake(ms);
    printLn(intToStr(b1 - a1) + ":" + intToStr(c1 - b1) + "|" + intToStr(b2 - a2) + ":" + intToStr(c2 - b2))
}
EOF

# 12. SIMD masked-load `passthru` & range checks, `U32x8` reduce, pairwise float add, NaN min/max, saturating/unsigned `castSimd`, & 6+2 HFA boundary
run_oracle "12_r1_simd_masked_reduce_cast" <<'EOF'
use std.simd.*
use std.str.intToStr

def main(): Void = {
    // Masked load preserves passthru for inactive lanes and skips access when mask is all-false
    let a: U8x16 = iota();
    let m = a <~ splat(2);
    let b = simdLoadStrMasked("abcdefghijklmnop", 0, m, splat(77));
    printLn(f"{extract(b, 0)} {extract(b, 2)}");
    let mNone = a <~ splat(0);
    let bNone = simdLoadStrMasked("ab", 100, mNone, splat(55));
    printLn(f"{extract(bNone, 0)} {extract(bNone, 15)}");

    // Pairwise F32x4 reduceAdd
    let v: F32x4 = replace(replace(replace(splat(1.0f32), 0, 16777216.0f32), 1, 0.0f32), 3, -16777216.0f32);
    printLn(intToStr(f32ToInt(reduceAdd(v))));

    // U32x8 reduceAdd zero-extended
    let u: U32x8 = splat(536870911);
    printLn(intToStr(reduceAdd(u)));

    // F64x4 single-sided NaN reduceMin / reduceMax
    let q: F64x4 = replace(splat(3.0), 0, 0.0 / 0.0);
    let rMin = reduceMin(q);
    let rMax = reduceMax(q);
    printLn((if (rMin == 3.0) "3" else "other") + ":" + (if (rMax == 3.0) "3" else "other"));

    // Saturating float-to-int & unsigned int-to-float castSimd
    let neg: F32x4 = splat(-1.0f32);
    let uu: U32x4 = castSimd(neg);
    let big: F32x4 = splat(4294967296.0f32);
    let ii: I32x4 = castSimd(big);
    let nanV: F32x4 = splat(0.0f32 / 0.0f32);
    let nanI: I32x4 = castSimd(nanV);
    let w: U64x4 = splat(-1);
    let d: F64x4 = castSimd(w);
    printLn(intToStr(extract(uu, 0)) + ":" + intToStr(extract(ii, 0)) + ":" + intToStr(extract(nanI, 0)) + ":" + (if (extract(d, 3) > 0.0) "positive" else "negative"))
}
EOF

run_oracle "12b_r1_simd_masked_oob_trap" <<'EOF'
use std.simd.*
def main(): Void = {
    let a: U8x16 = iota();
    let m = a <~ splat(4);
    let _ = simdLoadStrMasked("ab", 0, m, splat(99));
    ()
}
EOF

cat > "$TMPDIR_P2/12c_boundary.c" <<'EOF'
typedef struct { float a, b; } H;
long consume(float a, float b, float c, float d, float e, float f, H h) {
    return h.a == 20.0f && h.b == 22.0f ? 42 : 1;
}
EOF
clang -c "$TMPDIR_P2/12c_boundary.c" -o "$TMPDIR_P2/12c_boundary.o"
cat > "$TMPDIR_P2/12c_boundary.sdr" <<'EOF'
extern data H { a: Float32, b: Float32 }
extern "consume" def consume(a: Float32, b: Float32, c: Float32, d: Float32, e: Float32, f: Float32, h: H): Int
def main(): Int = consume(1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32, H { a: 20.0f32, b: 22.0f32 })
EOF
"$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P2/12c_nat.o" "$TMPDIR_P2/12c_boundary.sdr"
clang "$TMPDIR_P2/12c_nat.o" "$TMPDIR_P2/12c_boundary.o" "$RUNTIME" -lm -o "$TMPDIR_P2/12c_nat"
set +e
"$TMPDIR_P2/12c_nat"; RC12C=$?
set -e
if [ "$RC12C" -eq 42 ]; then
    echo "[PASS] 12c_r1_hfa_8reg_exact_boundary (exit=42)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 12c_r1_hfa_8reg_exact_boundary (exit=$RC12C)"
    FAIL=$((FAIL + 1))
fi

# 13. R2 P1-1: Ordinary top-level init runs AFTER `sdr_set_args` (`argCount()` parity), while `extern init` runs before `main`
if python3 - "$SIDRA" "$RUNTIME" "$TMPDIR_P2" <<'PY'
import subprocess, os, sys

sidra = os.path.abspath(sys.argv[1])
runtime = os.path.abspath(sys.argv[2])
d = sys.argv[3]

args_sdr = os.path.join(d, "13_args.sdr")
open(args_sdr, "w").write('''use sys.env.argCount
use std.str.intToStr
def start: Int = argCount()
def main(): Void = printLn(intToStr(start) + ":" + intToStr(argCount()))
''')
ctor_sdr = os.path.join(d, "13_ctor.sdr")
open(ctor_sdr, "w").write('''use sys.env.argCount
use std.str.intToStr
def start: Cell Int = cell 0
extern init def boot(): Void = { start <- argCount() }
def main(): Void = printLn(intToStr(@start) + ":" + intToStr(argCount()))
''')

for name, src, exp0, exp2 in [("args", args_sdr, "1:1", "3:3"), ("ctor", ctor_sdr, "0:1", "0:3")]:
    b_l = os.path.join(d, f"13_{name}_llvm")
    b_n = os.path.join(d, f"13_{name}_nat")
    b_s = os.path.join(d, f"13_{name}_scgu")
    subprocess.check_call([sidra, "build", "--no-project", "--no-cache", "-O0", "--runtime", runtime, "-o", b_l, src])
    subprocess.check_call([sidra, "build", "--no-project", "--no-cache", "--backend=native", "--runtime", runtime, "-o", b_n, src])
    subprocess.check_call([sidra, "build", "--no-project", "--no-cache", "--backend=native", "--single-cgu", "--runtime", runtime, "-o", b_s, src])
    for b in (b_l, b_n, b_s):
        o0 = subprocess.check_output([b], text=True).strip()
        o2 = subprocess.check_output([b, "foo", "bar"], text=True).strip()
        assert o0 == exp0 and o2 == exp2, f"{name} {b}: got {o0!r}/{o2!r}, expected {exp0!r}/{exp2!r}"
PY
then
    echo "[PASS] 13_r2_top_level_args_vs_ctor (ordinary 1:1 & 3:3, extern init 0:1 & 0:3)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 13_r2_top_level_args_vs_ctor"
    FAIL=$((FAIL + 1))
fi

# 14. R2 P1-2: Cross-CGU canonical callback pointer identity (cold + warm) & owning-CGU cache invalidation on toggle
if python3 - "$SIDRA" "$RUNTIME" "$TMPDIR_P2" <<'PY'
import subprocess, os, sys

sidra = os.path.abspath(sys.argv[1])
runtime = os.path.abspath(sys.argv[2])
d = sys.argv[3]

id_dir = os.path.join(d, "14_identity")
os.makedirs(os.path.join(id_dir, "src"))
open(os.path.join(id_dir, "sidra.toml"), "w").write('[package]\nname = "cb_id"\nversion = "0.1.0"\n')
open(os.path.join(id_dir, "src", "worker.sdr"), "w").write('''use sys.ffi.{toInt, fnPtrTyped, fnPtrRaw}
pub def inc(x: Int): Int = x + 1
pub def addrInWorker(): Int = toInt(fnPtrRaw(fnPtrTyped(inc)))
''')
open(os.path.join(id_dir, "src", "main.sdr"), "w").write('''use sys.ffi.{toInt, fnPtrTyped, fnPtrRaw}
use worker.{inc, addrInWorker}
def main(): Int = if (addrInWorker() == toInt(fnPtrRaw(fnPtrTyped(inc)))) 42 else 1
''')
env = dict(os.environ)
env["SIDRA_CACHE_DIR"] = os.path.join(d, "14_cas")
for tag, extra in [("llvm", ["-O0"]), ("scgu", ["--backend=native", "--single-cgu"]), ("mcgu_cold", ["--backend=native"]), ("mcgu_warm", ["--backend=native"])]:
    outb = os.path.join(d, f"14_id_{tag}")
    subprocess.check_call([sidra, "build", "--runtime", runtime] + extra + ["-o", outb, os.path.join(id_dir, "src", "main.sdr")], cwd=id_dir, env=env)
    rc = subprocess.run([outb]).returncode
    assert rc == 42, f"{tag} exited {rc}"
    if tag.startswith("mcgu"):
        nm = subprocess.check_output(["nm", outb], text=True)
        cbs = [l for l in nm.splitlines() if "___sdr_ncb_" in l]
        assert len(cbs) == 1 and " T " in cbs[0], f"Expected 1 global canonical callback in {tag}, got: {cbs}"

# 14b: Owning worker CGU cache invalidation when ONLY main.sdr toggles `fnPtrTyped(worker.inc)`
tog_dir = os.path.join(d, "14_toggle")
os.makedirs(os.path.join(tog_dir, "src"))
open(os.path.join(tog_dir, "sidra.toml"), "w").write('[package]\nname = "cb_tog"\nversion = "0.1.0"\n')
open(os.path.join(tog_dir, "src", "worker.sdr"), "w").write('pub def inc(x: Int): Int = x + 1\n')
main_off = 'use worker.inc\ndef main(): Int = inc(41)\n'
main_on = '''use sys.ffi.fnPtrTyped
use worker.inc
extern ptr def callIt(fp: CFnPtr (Int -> Int), x: Int): Int
def main(): Int = callIt(fnPtrTyped(inc), 41)
'''
for step, src in [("off1", main_off), ("on1", main_on), ("on2", main_on), ("off2", main_off)]:
    open(os.path.join(tog_dir, "src", "main.sdr"), "w").write(src)
    outb = os.path.join(d, f"14_tog_{step}")
    subprocess.check_call([sidra, "build", "--backend=native", "--runtime", runtime, "-o", outb, os.path.join(tog_dir, "src", "main.sdr")], cwd=tog_dir, env=env)
    rc = subprocess.run([outb]).returncode
    assert rc == 42, f"toggle {step} exited {rc}"
PY
then
    echo "[PASS] 14_r2_callback_identity_and_toggle (single global canonical trampoline cold+warm + owning-CGU toggle)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 14_r2_callback_identity_and_toggle"
    FAIL=$((FAIL + 1))
fi

# 15. R2 P1-3: Shared direct-layout `Cell T` FFI out-params (left-to-right arg eval + reentrant C callbacks)
cat > "$TMPDIR_P2/15_cell_live.c" <<'EOF'
#include <stdint.h>
typedef struct { int64_t a; int32_t b; int32_t c; } Pair16;
long check_i32(int32_t *x, long y) { (void)y; return *x; }
long reenter_i32(int32_t *x, long (*k)(void)) { *x = 42; return k(); }
long reenter_pair(Pair16 *p, long (*k)(void)) {
    p->a = 100; p->b = 20; p->c = 3;
    return k();
}
EOF
clang -c "$TMPDIR_P2/15_cell_live.c" -o "$TMPDIR_P2/15_cell_live.o"

cat > "$TMPDIR_P2/15_cell_live.sdr" <<'EOF'
use std.str.intToStr
use sys.ffi.fnPtrTyped
extern data Pair16 { a: Int, b: Int32, c: Int32 }
extern "check_i32" def checkI32(c: Cell Int32, y: Int): Int
extern "reenter_i32" def reenterI32(c: Cell Int32, k: CFnPtr (() -> Int)): Int
extern "reenter_pair" def reenterPair(p: Cell Pair16, k: CFnPtr (() -> Int)): Int

def gI32: Cell Int32 = cell 10i32
def seeI32(): Int = { let x = i32ToInt(@gI32); gI32 <- 66i32; x }

def gPair: Cell Pair16 = cell (Pair16 { a: 1, b: 2i32, c: 3i32 })
def seePair(): Int = {
    let cur = @gPair;
    let sum = cur.a + i32ToInt(cur.b) + i32ToInt(cur.c);
    gPair <- Pair16 { a: 200, b: 30i32, c: 4i32 };
    sum
}

def main(): Void = {
    let c = cell 10i32;
    let n1 = checkI32(c, { c <- 25i32; 0 });
    let n2 = reenterI32(gI32, fnPtrTyped(seeI32));
    let n3 = reenterPair(gPair, fnPtrTyped(seePair));
    let fp = @gPair;
    let pSum = fp.a + i32ToInt(fp.b) + i32ToInt(fp.c);
    printLn(intToStr(n1) + ":" + intToStr(i32ToInt(@c)) + "|" + intToStr(n2) + ":" + intToStr(i32ToInt(@gI32)) + "|" + intToStr(n3) + ":" + intToStr(pSum))
}
EOF
"$SIDRA" build --no-project --no-cache -O0 -c -o "$TMPDIR_P2/15_llvm.o" "$TMPDIR_P2/15_cell_live.sdr"
"$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P2/15_nat.o" "$TMPDIR_P2/15_cell_live.sdr"
clang "$TMPDIR_P2/15_llvm.o" "$TMPDIR_P2/15_cell_live.o" "$RUNTIME" -lm -o "$TMPDIR_P2/15_llvm"
clang "$TMPDIR_P2/15_nat.o" "$TMPDIR_P2/15_cell_live.o" "$RUNTIME" -lm -o "$TMPDIR_P2/15_nat"
"$TMPDIR_P2/15_llvm" > "$TMPDIR_P2/15_llvm.out"
"$TMPDIR_P2/15_nat" > "$TMPDIR_P2/15_nat.out"
if cmp -s "$TMPDIR_P2/15_llvm.out" "$TMPDIR_P2/15_nat.out" \
   && [ "$(cat "$TMPDIR_P2/15_nat.out")" = "25:25|42:66|123:234" ]; then
    echo "[PASS] 15_r2_cell_shared_layout_stage_reentrant (25:25|42:66|123:234)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 15_r2_cell_shared_layout_stage_reentrant"
    cat "$TMPDIR_P2/15_llvm.out"
    cat "$TMPDIR_P2/15_nat.out"
    FAIL=$((FAIL + 1))
fi

# 16. R2 P1-4: Hardware NEON `FRINTN` ties-to-even `simdRound` independent of `FE_DOWNWARD`
cat > "$TMPDIR_P2/16_round.c" <<'EOF'
#include <fenv.h>
void set_fe_downward(void) { fesetround(FE_DOWNWARD); }
void set_fe_nearest(void) { fesetround(FE_TONEAREST); }
EOF
clang -c "$TMPDIR_P2/16_round.c" -o "$TMPDIR_P2/16_round.o"

cat > "$TMPDIR_P2/16_round.sdr" <<'EOF'
use std.simd.*
use std.str.intToStr
extern "set_fe_downward" def setDown(): Void
extern "set_fe_nearest" def setNearest(): Void

def main(): Void = {
    setDown();
    let v1: F64x2 = replace(splat(1.75), 1, -1.5);
    let r1 = simdRound(v1);
    let v2: F64x2 = replace(splat(0.5), 1, 2.5);
    let r2 = simdRound(v2);
    let v3: F32x4 = replace(replace(replace(splat(-2.5f32), 0, 1.5f32), 1, 2.5f32), 2, -0.5f32);
    let r3 = simdRound(v3);
    setNearest();
    printLn(
        intToStr(floatToInt(extract(r1, 0))) + ":" + intToStr(floatToInt(extract(r1, 1)))
        + ":" + intToStr(floatToInt(extract(r2, 0))) + ":" + intToStr(floatToInt(extract(r2, 1)))
        + "|" + intToStr(f32ToInt(extract(r3, 0))) + ":" + intToStr(f32ToInt(extract(r3, 1)))
        + ":" + intToStr(f32ToInt(extract(r3, 2))) + ":" + intToStr(f32ToInt(extract(r3, 3)))
    )
}
EOF
"$SIDRA" build --no-project --no-cache -O0 -c -o "$TMPDIR_P2/16_llvm.o" "$TMPDIR_P2/16_round.sdr"
"$SIDRA" build --no-project --no-cache --backend=native -c -o "$TMPDIR_P2/16_nat.o" "$TMPDIR_P2/16_round.sdr"
clang "$TMPDIR_P2/16_llvm.o" "$TMPDIR_P2/16_round.o" "$RUNTIME" -lm -o "$TMPDIR_P2/16_llvm"
clang "$TMPDIR_P2/16_nat.o" "$TMPDIR_P2/16_round.o" "$RUNTIME" -lm -o "$TMPDIR_P2/16_nat"
"$TMPDIR_P2/16_llvm" > "$TMPDIR_P2/16_llvm.out"
"$TMPDIR_P2/16_nat" > "$TMPDIR_P2/16_nat.out"
objdump -d "$TMPDIR_P2/16_nat.o" > "$TMPDIR_P2/16_nat.disasm"
if cmp -s "$TMPDIR_P2/16_llvm.out" "$TMPDIR_P2/16_nat.out" \
   && [ "$(cat "$TMPDIR_P2/16_nat.out")" = "2:-2:0:2|2:2:0:-2" ] \
   && grep -q "frintn\.2d" "$TMPDIR_P2/16_nat.disasm" \
   && grep -q "frintn\.4s" "$TMPDIR_P2/16_nat.disasm"; then
    echo "[PASS] 16_r2_simd_roundeven_fe_downward (2:-2:0:2|2:2:0:-2, hardware frintn.2d & frintn.4s)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 16_r2_simd_roundeven_fe_downward"
    cat "$TMPDIR_P2/16_llvm.out"
    cat "$TMPDIR_P2/16_nat.out"
    FAIL=$((FAIL + 1))
fi

# 17. Wave N5 R1 P1-1 regression: branch-flipped array lengths inside counted loop must panic on OOB at both -O0 and -O2
cat > "$TMPDIR_P2/17_bound_flip.sdr" <<'EOF'
use std.str.intToStr
def main(): Void = {
    let a = arrayNew(2, 1);
    let b = arrayNew(5, 2);
    let s = cell 0;
    for (i = 0) {
        if (i < 4) {
            let v = if ((i & 1) == 0) arrayGet(a, i) else arrayGet(b, i);
            s <- @s + v;
            continue(i + 1)
        }
    };
    printLn(intToStr(@s))
}
EOF
"$SIDRA" build --no-project --no-cache -O0 --runtime "$RUNTIME" -o "$TMPDIR_P2/17_llvm_o0" "$TMPDIR_P2/17_bound_flip.sdr"
"$SIDRA" build --no-project --no-cache --backend=native -O0 --runtime "$RUNTIME" -o "$TMPDIR_P2/17_nat_o0" "$TMPDIR_P2/17_bound_flip.sdr"
"$SIDRA" build --no-project --no-cache --backend=native -O2 --runtime "$RUNTIME" -o "$TMPDIR_P2/17_nat_o2" "$TMPDIR_P2/17_bound_flip.sdr"
set +e
"$TMPDIR_P2/17_llvm_o0" > "$TMPDIR_P2/17_llvm_o0.out" 2>&1; EC_L0=$?
"$TMPDIR_P2/17_nat_o0" > "$TMPDIR_P2/17_nat_o0.out" 2>&1; EC_N0=$?
"$TMPDIR_P2/17_nat_o2" > "$TMPDIR_P2/17_nat_o2.out" 2>&1; EC_N2=$?
set -e
if [ "$EC_L0" -ne 0 ] && [ "$EC_N0" -eq "$EC_L0" ] && [ "$EC_N2" -eq "$EC_L0" ]; then
    echo "[PASS] 17_n5_bound_flip_oob_trap (O0/O2 parity exit=$EC_L0)"
    PASS=$((PASS + 1))
else
    echo "[FAIL] 17_n5_bound_flip_oob_trap (llvm=$EC_L0 nat_o0=$EC_N0 nat_o2=$EC_N2)"
    FAIL=$((FAIL + 1))
fi

echo ""
echo "Native Backend Phase 2 Oracle Summary: PASS=$PASS FAIL=$FAIL"
[ "$FAIL" -eq 0 ]

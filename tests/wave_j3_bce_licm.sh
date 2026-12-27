#!/bin/sh
set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
PYTHON="${PYTHON:-python3}"
EXE_EXT="${EXE_EXT:-}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_wave_j3.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

case "$(uname -s)" in
    Darwin)
        export MACOSX_DEPLOYMENT_TARGET=14.0
        ;;
esac

cat > "$TMP_DIR/j3_ir_and_run.sdr" << 'EOF'
use std.vec.{Vec, vecNew, vecPush, vecPop, vecLen, vecAt, vecSet}
use std.bytes.{Bytes, bytesNew, bytesPushByte, bytesPushStr, bytesClear, bytesLen, bytesGet, bytesSet}
use std.str.intToStr
use std.bench.blackBox

def sumVecFor(v: Vec Int): Int = {
    let acc = cell 0;
    for x in v {
        acc <- @acc + x
    };
    @acc
}

def sumVecWhile(v: Vec Int): Int = {
    let acc = cell 0;
    let i = cell 0;
    while (@i < vecLen(v)) {
        let idx = @i;
        acc <- @acc + vecAt(v, idx);
        i <- idx + 1
    };
    @acc
}

def sumVecWhileHoisted(v: Vec Int): Int = {
    let n = vecLen(v);
    let acc = cell 0;
    let i = cell 0;
    while (@i < n) {
        let idx = @i;
        acc <- @acc + vecAt(v, idx);
        i <- idx + 1
    };
    @acc
}

def vecScaleInPlace(v: Vec Int): Void = {
    let i = cell 0;
    while (@i < vecLen(v)) {
        let idx = @i;
        vecSet(v, idx, vecAt(v, idx) * 2);
        i <- idx + 1
    }
}

def sumBytesFor(b: Bytes): Int = {
    let acc = cell 0;
    for x in b {
        acc <- @acc + x
    };
    @acc
}

def sumBytesWhile(b: Bytes): Int = {
    let acc = cell 0;
    let i = cell 0;
    while (@i < bytesLen(b)) {
        let idx = @i;
        acc <- @acc + bytesGet(b, idx);
        i <- idx + 1
    };
    @acc
}

def bytesXorInPlace(b: Bytes): Void = {
    let i = cell 0;
    while (@i < bytesLen(b)) {
        let idx = @i;
        bytesSet(b, idx, bytesGet(b, idx) ^ 255);
        i <- idx + 1
    }
}

def sumArrStride2(a: MutArray Int): Int = {
    let acc = cell 0;
    let i = cell 0;
    let n = arrayLen(a);
    while (@i < n - 1) {
        let idx = @i;
        acc <- @acc + arrayGet(a, idx) + arrayGet(a, idx + 1);
        i <- idx + 2
    };
    @acc
}

def sumArrColdPanic(a: MutArray Int): Int = {
    let acc = cell 0;
    let i = cell 0;
    let n = arrayLen(a);
    while (@i < n) {
        let v = arrayGet(a, @i);
        if (v < 0) panic("neg");
        acc <- @acc + v;
        i <- @i + 1
    };
    @acc
}

// Local non-escaping Cell forces `tryLowerTailRecFn` -> SSA `TmJoin(jsIsRec=true)` with `jsParams`
def sumArrSsaJoinRec(a: MutArray Int, i: Int, acc: Int): Int = {
    let scratch = cell (acc + 0);
    if (i >= 0 && i < arrayLen(a)) sumArrSsaJoinRec(a, i + 1, @scratch + arrayGet(a, i))
    else @scratch
}

def sumArrSsaStride2Safe(a: MutArray Int, i: Int, acc: Int): Int = {
    let scratch = cell (acc + 0);
    if (i >= 0 && i < arrayLen(a) - 1) sumArrSsaStride2Safe(a, i + 2, @scratch + arrayGet(a, i) + arrayGet(a, i + 1))
    else @scratch
}

def sumJoinCseAndLicm(a: MutArray Int, x: Int): Int = {
    let k = (x * 7) + 13;
    let acc = cell 0;
    let i = cell 0;
    while (@i < arrayLen(a)) {
        let p = (x * 7) + 13;
        acc <- @acc + arrayGet(a, @i) + p + k;
        i <- @i + 1
    };
    @acc
}

// Negative soundness cases: MUST retain bounds checks / safepoints!
def vecMutatePopInLoop(v: Vec Int): Int = {
    let n = vecLen(v);
    let acc = cell 0;
    let i = cell 0;
    while (@i < n) {
        let _ = vecPop(v);
        acc <- @acc + vecAt(v, @i);
        i <- @i + 1
    };
    @acc
}

def vecMutateAliasInLoop(v: Vec Int): Int = {
    let alias = v;
    let n = vecLen(v);
    let acc = cell 0;
    let i = cell 0;
    while (@i < n) {
        let _ = vecPop(alias);
        acc <- @acc + vecAt(v, @i);
        i <- @i + 1
    };
    @acc
}

def vecMutateClosureInLoop(v: Vec Int, cb: Int -> Void): Int = {
    let n = vecLen(v);
    let acc = cell 0;
    let i = cell 0;
    while (@i < n) {
        cb(@i);
        acc <- @acc + vecAt(v, @i);
        i <- @i + 1
    };
    @acc
}

def bytesMutateClearInLoop(b: Bytes): Int = {
    let alias = b;
    let n = bytesLen(b);
    let acc = cell 0;
    let i = cell 0;
    while (@i < n) {
        bytesClear(alias);
        acc <- @acc + bytesGet(b, @i);
        i <- @i + 1
    };
    @acc
}

def infiniteColdPanic(x: Cell Int): Int = {
    while (@x > 0) {
        if (@x == 999) panic("bad")
    };
    @x
}

def condStepColdPanic(n: Int, flag: Bool): Int = {
    let i = cell 0;
    while (@i < n) {
        if (flag) i <- @i + 1 else ();
        if (@i == 999) panic("bad")
    };
    @i
}

def movingBoundColdPanic(n: Int): Int = {
    let i = cell 0;
    let lim = cell n;
    while (@i < @lim) {
        lim <- @lim + 1;
        i <- @i + 1;
        if (@i == 999) panic("bad")
    };
    @i
}

def allocCountingLoop(n: Int): List Int = {
    let acc = cell Nil;
    let i = cell 0;
    while (@i < n) {
        acc <- Cons(@i, @acc);
        i <- @i + 1
    };
    @acc
}

// P1 regression: fused `bytesPushStr` override + TmLet-floated form MUST invalidate Bytes len facts
def bytesPushStrLenFresh(b: Bytes, s: String, k: Int): String = {
    let n = bytesLen(b);
    bytesPushStr(b, "a" + s + intToStr(k));
    let m = bytesLen(b);
    if (m == n) "STALE" else "ok"
}

def bytesPushStrGetDirect(b: Bytes, s: String): Int = {
    let n = bytesLen(b);
    bytesPushStr(b, "a" + s);
    bytesGet(b, n)
}

def bytesPushStrLenFloated(b: Bytes, s: String): String = {
    let n = bytesLen(b);
    let tmp = "a" + s;
    bytesPushStr(b, tmp);
    let m = bytesLen(b);
    if (m == n) "STALE" else "ok"
}

def bytesPushStrGetFloated(b: Bytes, s: String): Int = {
    let n = bytesLen(b);
    let tmp = "a" + s;
    bytesPushStr(b, tmp);
    bytesGet(b, n)
}

// Integer overflow / Int32 / negative-init / SSA negative BCE cases: MUST retain bounds checks!
def sumArrStride2Unbounded(a: MutArray Int, lim: Int): Int = {
    let acc = cell 0;
    let i = cell 0;
    while (@i < lim) {
        let idx = @i;
        acc <- @acc + arrayGet(a, idx);
        i <- idx + 2
    };
    @acc
}

def sumArrNegInit(a: MutArray Int): Int = {
    let acc = cell 0;
    let i = cell -1;
    while (@i < arrayLen(a)) {
        acc <- @acc + arrayGet(a, @i);
        i <- @i + 1
    };
    @acc
}

def sumArrI32OverflowRisk(a: MutArray Int, lim: Int32): Int = {
    let acc = cell 0;
    let i: Cell Int32 = cell 0i32;
    while (@i < lim) {
        let idx = @i;
        acc <- @acc + arrayGet(a, i32ToInt(idx));
        i <- idx + 2i32
    };
    @acc
}

def sumArrI32LeMaxRisk(a: MutArray Int, lim: Int32): Int = {
    let acc = cell 0;
    let i: Cell Int32 = cell 0i32;
    while (@i <= lim) {
        let idx = @i;
        acc <- @acc + arrayGet(a, i32ToInt(idx));
        i <- idx + 1i32
    };
    @acc
}

def sumArrSsaStride2Unsafe(a: MutArray Int, lim: Int, i: Int, acc: Int): Int = {
    let scratch = cell (acc + 0);
    if (i >= 0 && i < lim) sumArrSsaStride2Unsafe(a, lim, i + 2, @scratch + arrayGet(a, i))
    else @scratch
}

def sumArrSsaNegInit(a: MutArray Int, i: Int, acc: Int): Int = {
    let scratch = cell (acc + 0);
    if (i < arrayLen(a)) sumArrSsaNegInit(a, i + 1, @scratch + arrayGet(a, i))
    else @scratch
}

def main(): Void = {
    let v0 = vecNew();
    vecPush(v0, 10);
    vecPush(v0, 20);
    vecPush(v0, 30);
    vecPush(v0, 40);
    let v = blackBox(v0);
    let b0 = bytesNew();
    bytesPushByte(b0, 1);
    bytesPushByte(b0, 2);
    bytesPushByte(b0, 3);
    bytesPushByte(b0, 4);
    let b = blackBox(b0);
    let a0 = arrayNew(4, 0);
    arraySet(a0, 0, 5);
    arraySet(a0, 1, 15);
    arraySet(a0, 2, 25);
    arraySet(a0, 3, 35);
    let a = blackBox(a0);

    let r1 = sumVecFor(v);
    let r2 = sumVecWhile(v);
    let r3 = sumVecWhileHoisted(v);
    let r4 = sumBytesFor(b);
    let r5 = sumBytesWhile(b);
    let r6 = sumArrStride2(a);
    let r7 = sumArrColdPanic(a);
    let r8 = sumArrSsaJoinRec(a, 0, 0);
    let r8s = sumArrSsaStride2Safe(a, 0, 0);
    let r9 = sumJoinCseAndLicm(a, 3);
    vecScaleInPlace(v);
    let r10 = sumVecFor(v);
    bytesXorInPlace(b);
    let r11 = sumBytesFor(b);

    // P1 fused bytesPushStr regressions
    let pb1 = blackBox(bytesNew());
    let p1s1 = bytesPushStrLenFresh(pb1, blackBox("bc"), blackBox(42));
    let pb2 = blackBox(bytesNew());
    let p1g1 = bytesPushStrGetDirect(pb2, blackBox("xy"));
    let pb3 = blackBox(bytesNew());
    let p1s2 = bytesPushStrLenFloated(pb3, blackBox("bc"));
    let pb4 = blackBox(bytesNew());
    let p1g2 = bytesPushStrGetFloated(pb4, blackBox("xy"));

    // Keep negative functions live in IR without triggering traps on empty/zero inputs
    let ev: Vec Int = blackBox(vecNew());
    let eb: Bytes = blackBox(bytesNew());
    let ea: MutArray Int = blackBox(arrayNew(0, 0));
    let _ = blackBox(vecMutatePopInLoop(ev));
    let _ = blackBox(vecMutateAliasInLoop(ev));
    let _ = blackBox(vecMutateClosureInLoop(ev, blackBox(_ -> ())));
    let _ = blackBox(bytesMutateClearInLoop(eb));
    let _ = blackBox(infiniteColdPanic(blackBox(cell 0)));
    let _ = blackBox(condStepColdPanic(blackBox(0), blackBox(true)));
    let _ = blackBox(movingBoundColdPanic(blackBox(0)));
    let _ = blackBox(allocCountingLoop(blackBox(3)));
    let _ = blackBox(sumArrStride2Unbounded(ea, blackBox(0)));
    let _ = if (blackBox(false)) sumArrNegInit(ea) else 0;
    let _ = blackBox(sumArrI32OverflowRisk(ea, blackBox(0i32)));
    let _ = blackBox(sumArrI32LeMaxRisk(ea, blackBox(-1i32)));
    let _ = blackBox(sumArrSsaStride2Unsafe(ea, blackBox(0), blackBox(0), blackBox(0)));
    let _ = blackBox(sumArrSsaNegInit(ea, blackBox(0), blackBox(0)));

    printLn(
        intToStr(r1) + "," + intToStr(r2) + "," + intToStr(r3) + ","
        + intToStr(r4) + "," + intToStr(r5) + "," + intToStr(r6) + ","
        + intToStr(r7) + "," + intToStr(r8) + "," + intToStr(r8s) + ","
        + intToStr(r9) + "," + intToStr(r10) + "," + intToStr(r11) + ","
        + p1s1 + "," + intToStr(p1g1) + "," + p1s2 + "," + intToStr(p1g2)
    )
}
EOF

"$SIDRA_BIN" -e "$TMP_DIR/j3_ir_and_run.sdr" -o "$TMP_DIR/j3_ir.ll"

"$PYTHON" - "$TMP_DIR/j3_ir.ll" << 'PYEOF'
import re, sys

ir = open(sys.argv[1]).read()

def fn_body(name):
    m = re.search(rf'^define [^\n]*@"?__sdr_fn_{re.escape(name)}"?\([^\n]*\n(.*?^\}})', ir, re.M | re.S)
    assert m, f"function {name} not found in IR"
    return m.group(1)

def loop_section(body):
    m = re.search(r'^joinrec\.\d+:(.*)', body, re.M | re.S)
    assert m, f"expected joinrec loop header in:\n{body}"
    return m.group(1)

# 1. Positive BCE + LICM + Cold-Branch Safepoint Assertions
for nm in ("sumVecFor", "sumVecWhile", "sumVecWhileHoisted", "vecScaleInPlace"):
    b = fn_body(nm)
    assert "@sdr_bounds_fail64" not in b, f"{nm} should have 0 array bounds traps:\n{b}"
    assert "@sdr_panic_len" not in b, f"{nm} should have 0 Vec bounds panics:\n{b}"
    assert "@.poll()" not in b, f"{nm} should have 0 safepoint polls:\n{b}"
    lp = loop_section(b)
    # No Vec.len / Vec.arr reload from %arg0 inside the loop
    assert "%arg0" not in lp, f"{nm} should hoist Vec len/arr out of loop:\n{lp}"

for nm in ("sumBytesFor", "sumBytesWhile", "bytesXorInPlace"):
    b = fn_body(nm)
    assert "@.poll()" not in b, f"{nm} should have 0 safepoint polls:\n{b}"
    if nm == "sumBytesFor":
        assert "@sdr_panic_len" not in b, f"{nm} should have 0 Bytes bounds panics:\n{b}"
        lp = loop_section(b)
        assert "%arg0" not in lp, f"{nm} should hoist Bytes len/raw out of loop:\n{lp}"

# Stride-2 array loop: 0 bounds traps, 0 polls
b_s2 = fn_body("sumArrStride2")
assert "@sdr_bounds_fail64" not in b_s2, f"sumArrStride2 should have 0 bounds traps:\n{b_s2}"
assert "@.poll()" not in b_s2, f"sumArrStride2 should have 0 safepoint polls:\n{b_s2}"

# Cold-panic finite counting loop: 0 bounds traps, 0 polls, retains cold panic
b_cp = fn_body("sumArrColdPanic")
assert "@sdr_bounds_fail64" not in b_cp, f"sumArrColdPanic should have 0 bounds traps:\n{b_cp}"
assert "@.poll()" not in b_cp, f"sumArrColdPanic should have 0 safepoint polls:\n{b_cp}"
assert "@sdr_panic_len" in b_cp, f"sumArrColdPanic must preserve cold panic:\n{b_cp}"

# SSA TmJoin induction variable BCE (stride 1 and stride 2 safe)
b_ssa = fn_body("sumArrSsaJoinRec")
assert "@sdr_bounds_fail64" not in b_ssa, f"sumArrSsaJoinRec should have 0 bounds traps:\n{b_ssa}"

b_ssa2 = fn_body("sumArrSsaStride2Safe")
assert "@sdr_bounds_fail64" not in b_ssa2, f"sumArrSsaStride2Safe should have 0 bounds traps:\n{b_ssa2}"

# CSE across TmJoin: `(x * 7) + 13` computed only ONCE (not duplicated inside loop)
b_cse = fn_body("sumJoinCseAndLicm")
assert b_cse.count("mul i64 ") == 1, f"sumJoinCseAndLicm should CSE `(x * 7) + 13` across TmJoin:\n{b_cse}"
assert "@sdr_bounds_fail64" not in b_cse, f"sumJoinCseAndLicm should have 0 bounds traps:\n{b_cse}"

# 2. Negative Soundness Assertions
for nm in ("vecMutatePopInLoop", "vecMutateAliasInLoop", "vecMutateClosureInLoop"):
    b = fn_body(nm)
    assert "@sdr_panic_len" in b, f"{nm} MUST retain bounds check panic:\n{b}"
    assert "@.poll()" not in b, f"{nm} must have 0 legacy GC safepoint polls under Perceus RC:\n{b}"

b_bmc = fn_body("bytesMutateClearInLoop")
assert "@sdr_panic_len" in b_bmc, f"bytesMutateClearInLoop MUST retain bounds check panic:\n{b_bmc}"
assert "%arg0" in loop_section(b_bmc), f"bytesMutateClearInLoop MUST reload Bytes len inside loop:\n{b_bmc}"

for nm in ("infiniteColdPanic", "condStepColdPanic", "movingBoundColdPanic", "allocCountingLoop"):
    b = fn_body(nm)
    assert "@.poll()" not in b, f"{nm} must have 0 legacy GC safepoint polls under Perceus RC:\n{b}"

for nm in (
    "sumArrStride2Unbounded",
    "sumArrNegInit",
    "sumArrI32OverflowRisk",
    "sumArrI32LeMaxRisk",
    "sumArrSsaStride2Unsafe",
    "sumArrSsaNegInit",
):
    b = fn_body(nm)
    assert "@sdr_bounds_fail64" in b, f"{nm} MUST retain bounds check trap:\n{b}"

print("PASS [wave_j3_ir]: all positive BCE/LICM/CSE/safepoint and negative soundness IR invariants verified")
PYEOF

# 3. Runtime Parity (--release vs --dev, plus SIDRA_JOBS=1 vs SIDRA_JOBS=4 with .sdri cache)
"$SIDRA_BIN" --release --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/j3_ir_and_run.sdr" -o "$TMP_DIR/j3_rel$EXE_EXT"
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/j3_ir_and_run.sdr" -o "$TMP_DIR/j3_dev$EXE_EXT"
SIDRA_CACHE_DIR="$TMP_DIR/cache_j1" SIDRA_JOBS=1 "$SIDRA_BIN" --release --runtime "$SIDRA_RUNTIME" "$TMP_DIR/j3_ir_and_run.sdr" -o "$TMP_DIR/j3_j1$EXE_EXT"
SIDRA_CACHE_DIR="$TMP_DIR/cache_j4" SIDRA_JOBS=4 "$SIDRA_BIN" --release --runtime "$SIDRA_RUNTIME" "$TMP_DIR/j3_ir_and_run.sdr" -o "$TMP_DIR/j3_j4_cold$EXE_EXT"
SIDRA_CACHE_DIR="$TMP_DIR/cache_j4" SIDRA_JOBS=4 "$SIDRA_BIN" --release --runtime "$SIDRA_RUNTIME" "$TMP_DIR/j3_ir_and_run.sdr" -o "$TMP_DIR/j3_j4_warm$EXE_EXT"
SIDRA_CACHE_DIR="$TMP_DIR/cache_j1" SIDRA_JOBS=1 "$SIDRA_BIN" -e "$TMP_DIR/j3_ir_and_run.sdr" -o "$TMP_DIR/j3_ir_j1.ll"
SIDRA_CACHE_DIR="$TMP_DIR/cache_j4" SIDRA_JOBS=4 "$SIDRA_BIN" -e "$TMP_DIR/j3_ir_and_run.sdr" -o "$TMP_DIR/j3_ir_j4.ll"
if ! cmp -s "$TMP_DIR/j3_ir_j1.ll" "$TMP_DIR/j3_ir_j4.ll"; then
    echo "FAIL [wave_j3_jobs_ir]: SIDRA_JOBS=1 and SIDRA_JOBS=4 emitted different IR" >&2
    exit 1
fi
REL_OUT="$("$TMP_DIR/j3_rel$EXE_EXT" | tr -d '\r')"
DEV_OUT="$("$TMP_DIR/j3_dev$EXE_EXT" | tr -d '\r')"
J1_OUT="$("$TMP_DIR/j3_j1$EXE_EXT" | tr -d '\r')"
J4_COLD_OUT="$("$TMP_DIR/j3_j4_cold$EXE_EXT" | tr -d '\r')"
J4_WARM_OUT="$("$TMP_DIR/j3_j4_warm$EXE_EXT" | tr -d '\r')"
EXPECTED="100,100,100,10,10,80,80,80,80,352,200,1010,ok,97,ok,97"
if [ "$REL_OUT" != "$EXPECTED" ] || [ "$DEV_OUT" != "$EXPECTED" ] \
    || [ "$J1_OUT" != "$EXPECTED" ] || [ "$J4_COLD_OUT" != "$EXPECTED" ] || [ "$J4_WARM_OUT" != "$EXPECTED" ]; then
    echo "FAIL [wave_j3_parity]: expected '$EXPECTED', got rel='$REL_OUT' dev='$DEV_OUT' j1='$J1_OUT' j4c='$J4_COLD_OUT' j4w='$J4_WARM_OUT'" >&2
    exit 1
fi

# 4. Negative Runtime Soundness Trap Tests (mutating Vec/Bytes during loop MUST trap accurately!)
run_trap_case() {
    case_name="$1"
    expected_msg="$2"
    src_file="$TMP_DIR/trap_${case_name}.sdr"
    bin_file="$TMP_DIR/trap_${case_name}$EXE_EXT"
    "$SIDRA_BIN" --release --no-cache --runtime "$SIDRA_RUNTIME" "$src_file" -o "$bin_file"
    set +e
    out="$("$bin_file" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [wave_j3_trap_${case_name}]: expected non-zero trap exit, got rc=0 out='$out'" >&2
        exit 1
    fi
    if ! printf "%s" "$out" | grep -q "$expected_msg"; then
        echo "FAIL [wave_j3_trap_${case_name}]: expected '$expected_msg' in output, got '$out'" >&2
        exit 1
    fi
}

cat > "$TMP_DIR/trap_vec_pop.sdr" << 'EOF'
use std.vec.{vecNew, vecPush, vecPop, vecLen, vecAt}
def main(): Void = {
    let v = vecNew();
    vecPush(v, 1);
    vecPush(v, 2);
    let n = vecLen(v);
    let i = cell 0;
    while (@i < n) {
        let _ = vecPop(v);
        let _ = vecAt(v, @i);
        i <- @i + 1
    }
}
EOF
run_trap_case "vec_pop" "Vec index out of bounds"

cat > "$TMP_DIR/trap_vec_alias.sdr" << 'EOF'
use std.vec.{vecNew, vecPush, vecPop, vecLen, vecAt}
def main(): Void = {
    let v = vecNew();
    vecPush(v, 1);
    vecPush(v, 2);
    let alias = v;
    let n = vecLen(v);
    let i = cell 0;
    while (@i < n) {
        let _ = vecPop(alias);
        let _ = vecAt(v, @i);
        i <- @i + 1
    }
}
EOF
run_trap_case "vec_alias" "Vec index out of bounds"

cat > "$TMP_DIR/trap_vec_closure.sdr" << 'EOF'
use std.vec.{Vec, vecNew, vecPush, vecPop, vecLen, vecAt}
def runLoop(v: Vec Int, cb: Int -> Void): Int = {
    let n = vecLen(v);
    let acc = cell 0;
    let i = cell 0;
    while (@i < n) {
        cb(@i);
        acc <- @acc + vecAt(v, @i);
        i <- @i + 1
    };
    @acc
}
def main(): Void = {
    let v = vecNew();
    vecPush(v, 10);
    vecPush(v, 20);
    let _ = runLoop(v, _ -> { let _ = vecPop(v); () });
    ()
}
EOF
run_trap_case "vec_closure" "Vec index out of bounds"

cat > "$TMP_DIR/trap_bytes_clear.sdr" << 'EOF'
use std.bytes.{bytesNew, bytesPushByte, bytesClear, bytesLen, bytesGet}
def main(): Void = {
    let b = bytesNew();
    bytesPushByte(b, 7);
    bytesPushByte(b, 8);
    let alias = b;
    let n = bytesLen(b);
    let i = cell 0;
    while (@i < n) {
        bytesClear(alias);
        let _ = bytesGet(b, @i);
        i <- @i + 1
    }
}
EOF
run_trap_case "bytes_clear" "Bytes index out of bounds"

cat > "$TMP_DIR/trap_cold_panic.sdr" << 'EOF'
def main(): Void = {
    let a = arrayNew(4, 1);
    arraySet(a, 2, -5);
    let acc = cell 0;
    let i = cell 0;
    let n = arrayLen(a);
    while (@i < n) {
        let v = arrayGet(a, @i);
        if (v < 0) panic("neg_elem_trap");
        acc <- @acc + v;
        i <- @i + 1
    }
}
EOF
run_trap_case "cold_panic" "neg_elem_trap"

cat > "$TMP_DIR/trap_neg_init.sdr" << 'EOF'
def main(): Void = {
    let a = arrayNew(4, 1);
    let i = cell -1;
    let acc = cell 0;
    while (@i < arrayLen(a)) {
        acc <- @acc + arrayGet(a, @i);
        i <- @i + 1
    }
}
EOF
run_trap_case "neg_init" "out of bounds"

echo "PASS [wave_j3_bce_licm]: positive IR/BCE/LICM/CSE/safepoint + P1 fused bytesPushStr + overflow/Int32/SSA + SIDRA_JOBS=1/4 + 6 runtime soundness traps verified"

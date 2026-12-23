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
use std.bytes.{Bytes, bytesNew, bytesPushByte, bytesClear, bytesLen, bytesGet, bytesSet}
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
    let r9 = sumJoinCseAndLicm(a, 3);
    vecScaleInPlace(v);
    let r10 = sumVecFor(v);
    bytesXorInPlace(b);
    let r11 = sumBytesFor(b);

    // Keep negative functions live in IR without triggering traps on empty/zero inputs
    let ev: Vec Int = blackBox(vecNew());
    let eb: Bytes = blackBox(bytesNew());
    let _ = blackBox(vecMutatePopInLoop(ev));
    let _ = blackBox(vecMutateAliasInLoop(ev));
    let _ = blackBox(vecMutateClosureInLoop(ev, blackBox(_ -> ())));
    let _ = blackBox(bytesMutateClearInLoop(eb));
    let _ = blackBox(infiniteColdPanic(blackBox(cell 0)));
    let _ = blackBox(condStepColdPanic(blackBox(0), blackBox(true)));
    let _ = blackBox(movingBoundColdPanic(blackBox(0)));
    let _ = blackBox(allocCountingLoop(blackBox(3)));

    printLn(
        intToStr(r1) + "," + intToStr(r2) + "," + intToStr(r3) + ","
        + intToStr(r4) + "," + intToStr(r5) + "," + intToStr(r6) + ","
        + intToStr(r7) + "," + intToStr(r8) + "," + intToStr(r9) + ","
        + intToStr(r10) + "," + intToStr(r11)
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
    assert "@sdr_panic_len" not in b, f"{nm} should have 0 Bytes bounds panics:\n{b}"
    assert "@.poll()" not in b, f"{nm} should have 0 safepoint polls:\n{b}"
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

# SSA TmJoin induction variable BCE
b_ssa = fn_body("sumArrSsaJoinRec")
assert "@sdr_bounds_fail64" not in b_ssa, f"sumArrSsaJoinRec should have 0 bounds traps:\n{b_ssa}"

# CSE across TmJoin: `(x * 7) + 13` computed only ONCE (not duplicated inside loop)
b_cse = fn_body("sumJoinCseAndLicm")
assert b_cse.count("mul i64 ") == 1, f"sumJoinCseAndLicm should CSE `(x * 7) + 13` across TmJoin:\n{b_cse}"
assert "@sdr_bounds_fail64" not in b_cse, f"sumJoinCseAndLicm should have 0 bounds traps:\n{b_cse}"

# 2. Negative Soundness Assertions
for nm in ("vecMutatePopInLoop", "vecMutateAliasInLoop", "vecMutateClosureInLoop"):
    b = fn_body(nm)
    assert "@sdr_panic_len" in b, f"{nm} MUST retain bounds check panic:\n{b}"
    assert "@.poll()" in b, f"{nm} MUST retain safepoint poll:\n{b}"

b_bmc = fn_body("bytesMutateClearInLoop")
assert "@sdr_panic_len" in b_bmc, f"bytesMutateClearInLoop MUST retain bounds check panic:\n{b_bmc}"
assert "%arg0" in loop_section(b_bmc), f"bytesMutateClearInLoop MUST reload Bytes len inside loop:\n{b_bmc}"

for nm in ("infiniteColdPanic", "condStepColdPanic", "movingBoundColdPanic", "allocCountingLoop"):
    b = fn_body(nm)
    assert "@.poll()" in b, f"{nm} MUST retain safepoint poll:\n{b}"

print("PASS [wave_j3_ir]: all positive BCE/LICM/CSE/safepoint and negative soundness IR invariants verified")
PYEOF

# 3. Runtime Parity (--release vs --dev)
"$SIDRA_BIN" --release --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/j3_ir_and_run.sdr" -o "$TMP_DIR/j3_rel$EXE_EXT"
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/j3_ir_and_run.sdr" -o "$TMP_DIR/j3_dev$EXE_EXT"
REL_OUT="$("$TMP_DIR/j3_rel$EXE_EXT" | tr -d '\r')"
DEV_OUT="$("$TMP_DIR/j3_dev$EXE_EXT" | tr -d '\r')"
EXPECTED="100,100,100,10,10,80,80,80,352,200,1010"
if [ "$REL_OUT" != "$EXPECTED" ] || [ "$DEV_OUT" != "$EXPECTED" ]; then
    echo "FAIL [wave_j3_parity]: expected '$EXPECTED', got rel='$REL_OUT' dev='$DEV_OUT'" >&2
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

echo "PASS [wave_j3_bce_licm]: positive IR/BCE/LICM/CSE/safepoint + dev/release parity + 5 runtime soundness traps verified"

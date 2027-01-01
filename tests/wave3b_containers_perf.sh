#!/bin/sh
# Wave 3B: Zero-overhead container representation regressions
#   1. All-Cell `InlineCellAdt` flattening across `arrayNewZeroed` (`Vec (Vec Edge)`, `Vec (Vec Int)`,
#      `Vec (Vec Float)`, `Vec (Vec String)`) and `$cprop$` closure-capture preservation (`Bytes` + `sys.fs.readFile`),
#      while keeping mixed-field records in `arrayNewZeroed` unboxed with readable zero defaults.
#   2. `std.bytes` fast/slow path split (`bytesPushByte`, `bytesPushStr`, `bytesPushInt`, `ensureExtra`)
#      and full 4-field `Bytes` flattening with zero closure captures of internal `Cell`s.
#   3. `std.bytes.bytesPushStr(buf, f"...")` / `bytesPushLine(buf, f"...")` direct-write fusion
#      (zero temp `Bytes`/`String` alloc, left-to-right aliasing/mutation order, custom `Display`/`Show`
#      and user-shadowed `bytesPushStr` non-fusion, L1/L2/L3 effect safety, `SIDRA_JOBS=1` vs `4` parity).
#   4. Local stack-confined `Vec` promotion via `Cell` intrinsic lifetime ranks & LLVM SROA,
#      preserving cross-backend `__arrayClearSlot` zeroing semantics (`vecIsSortedBy` + reentrant `vecPop`)
#      and `BdkZeroNull` `gcPin` boxing (`arrayNewZeroed` + `gcPin` on `Vec Int`).
#   5. Cold Z3 verification & negative mutation testing for all Wave 3B verified kernels.
set -eu

SIDRA_TEST_PREFIX="sidra_wave3b_containers"
. "$(dirname "$0")/lib_llvm_test.sh"

# ==============================================================================
# 1. Core IR + Runtime Verification for All 4 Wave 3B Pillars
# ==============================================================================
cat > "$TMP_DIR/w3b_ir.sdr" << 'EOF'
use std.bytes.{
    Bytes, bytesNew, bytesWithCap, bytesZeroed, bytesLen, bytesGet, bytesSet,
    bytesPushByte, bytesPushChar, bytesPushStr, bytesPushLine, bytesPushInt,
    bytesPushSlice, bytesCopy, bytesSlice, bytesToString, bytesFreeze, bytesWithPtr,
    bytesFillFrom, immBytesToString
}
use std.vec.{Vec, vecNew, vecWithCap, vecLen, vecPush, vecAt, vecSet, vecPop, vecClear}
use std.option.{Option, Some, None}
use std.str.intToStr
use sys.fs.{readFile}
use sys.gc.{pin as gcPin, isValid as gcHandleIsValid, deref as gcDeref, unpin as gcUnpin}

data Edge { to: Int, cost: Int }
data Step { far: Int, at: Int }

data MixedZeroRec {
    mzCell: Cell Int,
    mzTag: Int,
}

def buildGraph(n: Int): Vec (Vec Edge) = {
    let roads = vecWithCap(n);
    for i in range(0, n) {
        let edges = vecWithCap(4);
        edges.vecPush(Edge { to: (i + 1) % n, cost: i * 5 + 1 });
        roads.vecPush(edges)
    };
    roads
}

def popInt(stack: Vec Int): Int = match stack.vecPop() { Some(v) -> v, None -> 0 }
def popStep(h: Vec Step): Step = match h.vecPop() { Some(s) -> s, None -> Step { far: -1, at: -1 } }
pub def popStr(xs: Vec String): String = match xs.vecPop() { Some(s) -> s, None -> "" }

def runLocalVec(n: Int): Int = {
    let mem = arrayNewZeroed(8);
    arraySet(mem, 0, n);
    let stack: Vec Int = vecNew();
    for (i = 0, acc = 0) {
        if (i < n) {
            stack.vecPush(i + arrayGet(mem, 0));
            let v = popInt(stack);
            continue(i + 1, acc + v)
        } else acc
    }
}

def runLocalStepVec(n: Int): Int = {
    let q: Vec Step = vecWithCap(n + 2);
    for i in range(0, n) { q.vecPush(Step { far: i * 2, at: i }) };
    let sum = cell 0;
    for _ in range(0, n) {
        let s = popStep(q);
        sum <- @sum + s.far + s.at
    };
    @sum
}

def fmtLimbsFused(xs: Vec Int): Bytes = {
    let out = bytesWithCap(64);
    out.bytesPushInt(xs.vecAt(0));
    for i in range(1, xs.vecLen()) {
        let limb = xs.vecAt(i);
        out.bytesPushStr(f"{limb:09}")
    };
    out.bytesPushLine(f":{xs.vecLen()}");
    out
}

pub def pushConcatFused(out: Bytes, tag: String, n: Int): Void =
    bytesPushStr(out, "p:" + tag + ":" + intToStr(n))

def checkMixedZero(): Int = {
    let arr: MutArray MixedZeroRec = arrayNewZeroed(3);
    let z = arrayGet(arr, 0);
    arraySet(arr, 1, MixedZeroRec { mzCell: cell 19, mzTag: 23 });
    let e1 = arrayGet(arr, 1);
    e1.mzCell <- @e1.mzCell + 1;
    z.mzTag + @e1.mzCell + e1.mzTag
}

def checkBytesOps(): String = {
    let b = bytesNew();
    for i in range(0, 80) { b.bytesPushByte(65 + (i % 26)) };
    let s1 = bytesToString(bytesSlice(b, 0, 5));
    let b2 = bytesWithCap(8);
    b2.bytesPushInt(0);
    b2.bytesPushChar(',');
    b2.bytesPushInt(-42);
    b2.bytesPushChar(',');
    b2.bytesPushInt(1 << 63);
    let b3 = bytesZeroed(4);
    bytesCopy(b3, 0, b, 0, 4);
    let frozen = bytesWithPtr(b3, (_, n) -> {
        let snap = bytesFreeze(b3);
        intToStr(n) + ":" + immBytesToString(snap)
    });
    s1 + "|" + bytesToString(b2) + "|" + frozen + "|" + intToStr(bytesLen(b))
}

def checkZeroedVecGcPin(): Int = {
    let arr: MutArray (Vec Int) = arrayNewZeroed(2);
    let z = arrayGet(arr, 0);
    let h = gcPin(z);
    let valid = if (gcHandleIsValid(h)) 1 else 0;
    let _ = gcDeref(h);
    gcUnpin(h);
    let realV: Vec Int = vecNew();
    realV.vecPush(31);
    let h2 = gcPin(realV);
    let v2 = if (gcHandleIsValid(h2)) gcDeref(h2).vecAt(0) else 0;
    gcUnpin(h2);
    valid * 100 + v2
}

def main(): Void = {
    let _ = readFile("/nonexistent_wave3b_probe");
    let g = buildGraph(5);
    let gSum = cell 0;
    for i in range(0, g.vecLen()) {
        let es = g.vecAt(i);
        gSum <- @gSum + es.vecAt(0).cost
    };
    let vmRes = runLocalVec(12);
    let stRes = runLocalStepVec(6);
    let xs: Vec Int = vecNew();
    xs.vecPush(7);
    xs.vecPush(42);
    xs.vecPush(999);
    let limbsBuf = fmtLimbsFused(xs);
    pushConcatFused(limbsBuf, "ok", 7);
    let limbsStr = bytesToString(limbsBuf);
    let vs: Vec String = vecNew();
    vs.vecPush("alpha");
    vs.vecPush("beta");
    let pStr = popStr(vs);
    vs.vecClear();
    let mv = checkMixedZero();
    let bo = checkBytesOps();
    let gp = checkZeroedVecGcPin();
    printLn(
        intToStr(@gSum) + "|" + intToStr(vmRes) + "|" + intToStr(stRes)
        + "|" + limbsStr + pStr + ":" + intToStr(vs.vecLen())
        + "|" + intToStr(mv) + "|" + bo + "|" + intToStr(gp)
    )
}
EOF

SIDRA_JOBS=1 "$SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/w3b_ir_j1.ll" "$TMP_DIR/w3b_ir.sdr"
SIDRA_JOBS=4 "$SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/w3b_ir_j4.ll" "$TMP_DIR/w3b_ir.sdr"
verify_ir "$TMP_DIR/w3b_ir_j1.ll"
verify_ir "$TMP_DIR/w3b_ir_j4.ll"
if ! cmp -s "$TMP_DIR/w3b_ir_j1.ll" "$TMP_DIR/w3b_ir_j4.ll"; then
    echo "FAIL [w3b_jobs_1_vs_4_ir]: JOBS=1 and JOBS=4 emitted different IR" >&2
    exit 1
fi

"$PYTHON" - "$TMP_DIR/w3b_ir_j1.ll" << 'PYEOF'
import re, sys

ir = open(sys.argv[1]).read()

def get_fn(substr):
    for m in re.finditer(r'(define [^\n]*@"?([^"\s(]*' + re.escape(substr) + r'[^"\s(]*)"?\([^\n]*\{.*?\n\})', ir, re.S):
        return m.group(1)
    raise AssertionError(f"function containing {substr!r} not found in IR")

# 1. Vec Edge (in Vec (Vec Edge)), Vec Int, and Bytes (across sys.fs.readFile) all flatten to InlineCellAdt ptr
for fname, sz in [
    ("std.vec.vecPushFast_Edge", 16),
    ("std.vec.vecPushFast_Int", 16),
    ("std.vec.vecPush_Int", 16),
    ("std.bytes.bytesPushByte", 32),
    ("std.bytes.bytesPushStr", 32),
]:
    fn_ir = get_fn(fname)
    hdr = fn_ir.splitlines()[0]
    assert f"dereferenceable_or_null({sz})" in hdr, f"{fname} expected InlineCellAdt dereferenceable_or_null({sz}), got:\n{hdr}"

# 2. Container methods returning scalars receive nocapture on Vec Int / Vec Edge
for fname in ["std.vec.vecPushFast_Int", "std.vec.vecPush_Int", "std.vec.vecPushFast_Edge", "popInt"]:
    hdr = get_fn(fname).splitlines()[0]
    assert "nocapture %arg0" in hdr, f"{fname} expected nocapture on %arg0, got:\n{hdr}"

# 3. Bytes fast path does not call growExtraSlow on the in-place path and delegates only on slow path
pb_ir = get_fn("std.bytes.bytesPushByte")
assert "std.bytes.bytesPushByteSlow" in pb_ir, f"bytesPushByte should delegate to bytesPushByteSlow:\n{pb_ir}"
assert "growExtraSlow" not in pb_ir, f"bytesPushByte hot path must not call growExtraSlow directly:\n{pb_ir}"
assert "__sdr_rc_dup_" not in pb_ir and "__sdr_rc_drop_" not in pb_ir, f"bytesPushByte hot path must have zero RC traffic:\n{pb_ir}"

# 4. fmtLimbsFused fuses bytesPushStr(out, f"{limb:09}") & bytesPushLine(out, f":{...}") with 0 temp String/Bytes allocs
fmt_ir = get_fn("fmtLimbsFused")
assert "pushIntRadixZeroPad" in fmt_ir, f"fmtLimbsFused expected direct pushIntRadixZeroPad call:\n{fmt_ir}"
assert fmt_ir.count("rc_foreign_ptr_alloc") == 1, f"fmtLimbsFused should only allocate destination Bytes once, got:\n{fmt_ir}"
assert "@rc_alloc(" not in fmt_ir, f"fmtLimbsFused must not allocate intermediate String:\n{fmt_ir}"

# 4b. pushConcatFused fuses bytesPushStr(out, "p:" + tag + ":" + intToStr(n)) via growExtraSlow (even when ensureExtra is dead-code pruned)
cat_ir = get_fn("pushConcatFused")
assert "@rc_alloc(" not in cat_ir and "@sdr_str_concat" not in cat_ir, f"pushConcatFused must fuse without allocating intermediate String:\n{cat_ir}"
assert "growExtraSlow" in cat_ir or "ensureExtra" in cat_ir, f"pushConcatFused must pre-reserve capacity via built-in helper:\n{cat_ir}"

# 5. Local stack-confined Vec Int & Vec Step promote to stack with zero heap Vec shell allocation and zero launder barrier on Vec
run_vm_ir = get_fn("runLocalVec")
assert "alloca { i64, [2 x i64] }" in run_vm_ir, f"runLocalVec expected stack-allocated InlineCellAdt Vec:\n{run_vm_ir}"
assert "rc_alloc_small" not in run_vm_ir, f"runLocalVec should not heap-allocate local Vec shell:\n{run_vm_ir}"
m_vec = re.search(r'(%[A-Za-z0-9_]+)\s*=\s*getelementptr inbounds \{ i64, \[2 x i64\] \}', run_vm_ir)
assert m_vec is not None, f"runLocalVec expected GEP into stack Vec:\n{run_vm_ir}"
assert f"launder.invariant.group.p0(ptr {m_vec.group(1)})" not in run_vm_ir, f"runLocalVec stack Vec must omit launder.invariant.group for LLVM SROA:\n{run_vm_ir}"
run_step_ir = get_fn("runLocalStepVec")
assert "rc_alloc_small" not in run_step_ir, f"runLocalStepVec should not heap-allocate local Vec shell:\n{run_step_ir}"

# 6. popStr swaps null + RC drops displaced String; popInt preserves zeroing store for cross-backend parity
pop_str_ir = get_fn("popStr")
assert "store ptr null" in pop_str_ir or "store atomic ptr null" in pop_str_ir, f"popStr must still clear String slot with null:\n{pop_str_ir}"
assert "__sdr_rc_drop_" in pop_str_ir, f"popStr must still RC-drop displaced String:\n{pop_str_ir}"
pop_int_ir = get_fn("popInt")
assert "store i64 0" in pop_int_ir, f"popInt must preserve zeroing store for cross-backend __arrayClearSlot parity:\n{pop_int_ir}"

# 7. MixedZeroRec in arrayNewZeroed remains unboxed (not InlineCellAdt)
mz_ir = get_fn("checkMixedZero")
assert "dereferenceable_or_null" not in mz_ir or "{ ptr, i64 }" in mz_ir, f"MixedZeroRec check:\n{mz_ir}"

print("W3B_IR_OK")
PYEOF

EXPECTED_W3B="55|210|45|7000000042000000999:3
p:ok:7beta:0|43|ABCDE|0,-42,-9223372036854775808|4:ABCD|80|131"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/w3b_ir_o2$EXE_EXT" "$TMP_DIR/w3b_ir.sdr"
assert_eq "w3b_ir_o2" "$EXPECTED_W3B" "$("$TMP_DIR/w3b_ir_o2$EXE_EXT")"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" --dev --no-cache -o "$TMP_DIR/w3b_ir_dev$EXE_EXT" "$TMP_DIR/w3b_ir.sdr"
assert_eq "w3b_ir_dev" "$EXPECTED_W3B" "$("$TMP_DIR/w3b_ir_dev$EXE_EXT")"

# ASan + UBSan check on Wave 3B IR (stackified Vec, InlineCellAdt in arrayNewZeroed, Bytes fast/slow growth)
if [ "$IS_WIN" = "0" ] && "$CC" $HOST_CC_TARGET -fsanitize=address,undefined -x ir "$TMP_DIR/w3b_ir_j1.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/w3b_ir_asan$EXE_EXT" >/dev/null 2>&1; then
    assert_eq "w3b_ir_asan_ubsan" "$EXPECTED_W3B" "$(ASAN_OPTIONS=detect_leaks=0 "$TMP_DIR/w3b_ir_asan$EXE_EXT")"
fi

# ==============================================================================
# 2. Semantic Edge Cases for `bytesPushStr(buf, f"...")` Fusion
#    (aliasing/eval order, custom Display inspecting bytesLen(b)==0,
#     custom Show capturing buf, user-shadowed bytesPushStr, L1/L2/L3 effects)
# ==============================================================================
cat > "$TMP_DIR/w3b_interp_sem.sdr" << 'EOF'
use std.bytes.{Bytes, bytesNew, bytesZeroed, bytesClear, bytesReserve, bytesLen, bytesPushStr, bytesPushLine, bytesToString, bytesWithPtr, bytesFillFrom}
use std.vec.{Vec, vecNew, vecPush, vecPop, vecIsSortedBy}
use std.fmt.{Display, fmt}
use std.show.{Show, show}
use std.str.intToStr
use sys.ffi.{byteAt}

data LenProbe { LenProbe(Int) }

instance Display LenProbe {
    def fmt(x, b) = match x {
        LenProbe(k) -> {
            // Must observe `bytesLen(b) == 0` (fresh temp buffer), NOT outer `buf` length!
            bytesPushStr(b, "L=" + intToStr(bytesLen(b)) + ":" + intToStr(k))
        },
    }
}

def gLogBuf: Bytes = bytesNew()

data ShowProbe { ShowProbe(Int) }

instance Show ShowProbe {
    def show(x) = match x {
        ShowProbe(k) -> "S=" + intToStr(bytesLen(gLogBuf)) + ":" + intToStr(k),
    }
}

def mutateAndReport(b: Bytes, tag: String): Int = {
    bytesPushStr(b, tag);
    bytesLen(b)
}

effect Abort {
    def stop(): Int
}

effect StepEff {
    def yieldVal(v: Int): Int
}

def main(): Void = {
    // 1. Aliasing & strict left-to-right evaluation before any fused write
    let b1 = bytesNew();
    bytesPushStr(b1, "[");
    bytesPushStr(b1, f"{mutateAndReport(b1, "A")}-{mutateAndReport(b1, "B")}-{bytesToString(b1)}");
    let b1Ref = bytesNew();
    bytesPushStr(b1Ref, "[");
    let s1Ref = f"{mutateAndReport(b1Ref, "A")}-{mutateAndReport(b1Ref, "B")}-{bytesToString(b1Ref)}";
    bytesPushStr(b1Ref, s1Ref);
    if (bytesToString(b1) != bytesToString(b1Ref)) panic("eval order mismatch");

    // 2. Custom Display inspecting `bytesLen(b)` must NOT fuse into pre-populated outer `b`
    let b2 = bytesNew();
    bytesPushStr(b2, "HEAD:");
    bytesPushStr(b2, f"{LenProbe(7)}!");
    if (bytesToString(b2) != "HEAD:L=0:7!") panic("custom Display len mismatch: " + bytesToString(b2));

    // 3. Debug `{x:?}` with custom Show reading outer `gLogBuf` must NOT see partial prefix writes
    bytesPushStr(gLogBuf, "P:");
    bytesPushStr(gLogBuf, f"PRE-{ShowProbe(9):?}-POST");
    if (bytesToString(gLogBuf) != "P:PRE-S=2:9-POST") panic("custom Show order mismatch: " + bytesToString(gLogBuf));

    // 4. Local shadowing of `bytesPushStr` must NOT fuse
    let shadowLog = bytesNew();
    let shadowRes = {
        let bytesPushStr = (b: Bytes, s: String) -> std.bytes.bytesPushStr(b, "SHADOW(" + s + ")");
        bytesPushStr(shadowLog, f"v={12:04}");
        bytesToString(shadowLog)
    };
    if (shadowRes != "SHADOW(v=0012)") panic("shadowing mismatch: " + shadowRes);

    // 5. Aligned width & radix format specs via fused `bytesPushStr` & `bytesPushLine`
    let b5 = bytesNew();
    bytesPushStr(b5, f"{42:>5}|{255:04X}|{"hi":^6}");
    let b5Ref = bytesNew();
    let s5Ref = f"{42:>5}|{255:04X}|{"hi":^6}";
    bytesPushStr(b5Ref, s5Ref);
    if (bytesToString(b5) != bytesToString(b5Ref)) panic("fmt spec mismatch");

    // 6. L2 abort & L3 one-shot continuation inside interpolated expression:
    //    L2 abort in second `{...}` MUST NOT leave partial prefix bytes in `effOut`;
    //    L3 one-shot handler mutating `effOut` before `k(...)` matches unfused order identically.
    let effAbort = bytesNew();
    bytesPushStr(effAbort, "INIT");
    let _ = match {
        bytesPushStr(effAbort, f"-PRE-{Abort.stop()}-POST");
        0
    } {
        x -> x,
        effect Abort.stop() -> -1,
    };
    if (bytesToString(effAbort) != "INIT") panic("L2 abort left partial write: " + bytesToString(effAbort));

    let effOut = bytesNew();
    let _ = match {
        bytesPushStr(effOut, f"({StepEff.yieldVal(1)},{StepEff.yieldVal(2)})");
        0
    } {
        x -> x,
        effect StepEff.yieldVal(v), k -> {
            bytesPushStr(effOut, "H" + intToStr(v));
            let r = resumeWith(k, v * 10);
            bytesPushStr(effOut, "T" + intToStr(v));
            r
        },
    };
    let effRef = bytesNew();
    let _ = match {
        let s = f"({StepEff.yieldVal(1)},{StepEff.yieldVal(2)})";
        bytesPushStr(effRef, s);
        0
    } {
        x -> x,
        effect StepEff.yieldVal(v), k -> {
            bytesPushStr(effRef, "H" + intToStr(v));
            let r = resumeWith(k, v * 10);
            bytesPushStr(effRef, "T" + intToStr(v));
            r
        },
    };
    if (bytesToString(effOut) != bytesToString(effRef)) panic("L3 one-shot mismatch");

    // 7. Tight-capacity `bytesFillFrom` parity with fused `bytesPushStr`/`bytesPushLine`:
    //    `bytesPushInt` must reserve exact formatted byte count (`bytesIntDecimalLen`), not 20B,
    //    so `bytesPushStr(b, f"v={7}")` inside `bytesFillFrom(b, 8, ...)` stays in-place with
    //    zero buffer replacement, matching unfused `let s = f"v={7}"; bytesPushStr(b, s)`.
    let bf1 = bytesZeroed(8);
    let _ = bytesFillFrom(bf1, 8, (_, _) -> {
        bytesPushStr(bf1, f"v={7}");
        3
    });
    let bf1Ref = bytesZeroed(8);
    let _ = bytesFillFrom(bf1Ref, 8, (_, _) -> {
        let s = f"v={7}";
        bytesPushStr(bf1Ref, s);
        3
    });
    if (bytesToString(bf1) != "v=7" || bytesToString(bf1) != bytesToString(bf1Ref)) panic("bytesFillFrom int7 mismatch");

    let bf2 = bytesZeroed(8);
    let _ = bytesFillFrom(bf2, 8, (_, _) -> {
        bytesPushStr(bf2, f"n={-42}");
        5
    });
    if (bytesToString(bf2) != "n=-42") panic("bytesFillFrom neg42 mismatch");

    let bf3 = bytesZeroed(8);
    let _ = bytesFillFrom(bf3, 8, (_, _) -> {
        bytesPushStr(bf3, f"v={123456}");
        8
    });
    if (bytesToString(bf3) != "v=123456") panic("bytesFillFrom exact8 mismatch");

    let bf4 = bytesZeroed(8);
    let _ = bytesFillFrom(bf4, 8, (_, _) -> {
        bytesPushLine(bf4, f"k={9}");
        4
    });
    if (bytesToString(bf4) != "k=9\n") panic("bytesFillFrom line4 mismatch");

    // 8. `bytesWithPtr` tight-capacity pre-reserve parity:
    //    Growing on `bytesPushStr(b, f"A{42}")` (3B > cap 2) MUST replace the buffer BEFORE
    //    writing `'A'`, leaving the old borrowed buffer's byte 0 at `0` (matching unfused).
    let bw = bytesZeroed(2);
    let oldB0 = bytesWithPtr(bw, (p, _) -> {
        bytesClear(bw);
        bytesPushStr(bw, f"A{42}");
        byteAt(p, 0)
    });
    let bwRef = bytesZeroed(2);
    let oldB0Ref = bytesWithPtr(bwRef, (p, _) -> {
        bytesClear(bwRef);
        let s = f"A{42}";
        bytesPushStr(bwRef, s);
        byteAt(p, 0)
    });
    if (oldB0 != 0 || oldB0 != oldB0Ref || bytesToString(bw) != "A42") panic("bytesWithPtr pre-reserve mismatch");

    // Also verify `bytesPushStr(b, f"{42:04x}")` (4B > cap 2) pre-reserves before writing byte 0
    let bwHex = bytesZeroed(2);
    let oldHex0 = bytesWithPtr(bwHex, (p, _) -> {
        bytesClear(bwHex);
        bytesPushStr(bwHex, f"{42:04x}");
        byteAt(p, 0)
    });
    if (oldHex0 != 0 || bytesToString(bwHex) != "002a") panic("bytesWithPtr hex pre-reserve mismatch");

    // 9. Cross-backend `__arrayClearSlot` zeroing semantics:
    //    `vecIsSortedBy` on `[1, 2, 3]` with reentrant `vecPop` in comparator must observe cleared `0` at slot 2.
    let sv: Vec Int = vecNew();
    sv.vecPush(1);
    sv.vecPush(2);
    sv.vecPush(3);
    let popped = cell false;
    let isSorted = vecIsSortedBy(sv, (a, b) -> {
        if (!@popped) {
            popped <- true;
            let _ = sv.vecPop();
            ()
        };
        if (a < b) -1 else if (a == b) 0 else 1
    });
    if (isSorted) panic("vecIsSortedBy reentrant vecPop must return false");

    // 10. Zero-length fused `bytesPushStr(buf, f"{a}{b}")`, `bytesPushStr(buf, a + b)`,
    //     and `bytesReserve(buf, 0)` on `arrayNewZeroed` `BdkZeroNull` `Bytes`:
    //     must perform zero destination reads (matching unfused `bytesPushStr(buf, "")`).
    let zeroBytesArr: MutArray Bytes = arrayNewZeroed(1);
    let zb = arrayGet(zeroBytesArr, 0);
    let emptyA = bytesToString(bytesNew());
    let emptyB = bytesToString(bytesNew());
    bytesReserve(zb, 0);
    bytesPushStr(zb, f"{emptyA}{emptyB}");
    bytesPushStr(zb, emptyA + emptyB);
    let emptyRef = f"{emptyA}{emptyB}";
    bytesPushStr(zb, emptyRef);
    let bn = bytesNew();
    bytesPushStr(bn, f"{emptyA}{"ok"}");
    let nonEmptyDyn = bytesToString(bn);
    bytesPushStr(bn, emptyA + nonEmptyDyn);
    bytesPushLine(bn, f"{emptyA}{emptyB}");
    if (bytesToString(bn) != "okok\n") panic("zero-len guarded non-empty mismatch");

    printLn(bytesToString(b1) + "|" + bytesToString(b2) + "|" + bytesToString(gLogBuf) + "|" + shadowRes + "|" + bytesToString(b5) + "|" + bytesToString(effAbort) + "|" + bytesToString(effOut) + "|" + bytesToString(bf1) + "," + bytesToString(bf2) + "," + bytesToString(bf3) + "|" + intToStr(oldB0) + ":" + bytesToString(bwHex) + ":" + (if (isSorted) "T" else "F") + "|" + intToStr(bytesLen(bn)))
}
EOF

EXPECTED_SEM="[AB2-3-[AB|HEAD:L=0:7!|P:PRE-S=2:9-POST|SHADOW(v=0012)|   42|00FF|  hi  |INIT|H1H2(10,20)T2T1|v=7,n=-42,v=123456|0:002a:F|5"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/w3b_sem_o2$EXE_EXT" "$TMP_DIR/w3b_interp_sem.sdr"
assert_eq "w3b_sem_o2" "$EXPECTED_SEM" "$("$TMP_DIR/w3b_sem_o2$EXE_EXT")"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" --dev --no-cache -o "$TMP_DIR/w3b_sem_dev$EXE_EXT" "$TMP_DIR/w3b_interp_sem.sdr"
assert_eq "w3b_sem_dev" "$EXPECTED_SEM" "$("$TMP_DIR/w3b_sem_dev$EXE_EXT")"

# Cross-backend parity (JS + WasmGC) for pure semantic test
CROSS_STATUS="SKIP"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/w3b_sem.mjs" "$TMP_DIR/w3b_interp_sem.sdr"
    assert_eq "w3b_sem_js" "$EXPECTED_SEM" "$(node "$TMP_DIR/w3b_sem.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/w3b_sem_wgc.wasm" "$TMP_DIR/w3b_interp_sem.sdr"
    assert_eq "w3b_sem_wasmgc" "$EXPECTED_SEM" "$(node "$TMP_DIR/w3b_sem_wgc.mjs")"
    CROSS_STATUS="PASS"
fi

# ==============================================================================
# 3. Cold Z3 Verification + Negative Mutant Refutation for All Wave 3B Kernels
# ==============================================================================
VERIFY_STATUS="SKIP"
if [ "${SIDRA_SKIP_VERIFY:-0}" != "1" ] && command -v z3 >/dev/null 2>&1; then
    "$PYTHON" - "$SIDRA_BIN" "$TMP_DIR" << 'PYEOF'
import os, pathlib, shutil, subprocess, sys

sidra = sys.argv[1]
tmp_dir = pathlib.Path(sys.argv[2])
repo = pathlib.Path.cwd()

def run_verify(args, cwd=repo):
    return subprocess.run([sidra, "verify", "--no-cache"] + args, cwd=cwd, capture_output=True, text=True)

# 1. Cold verify every Wave 3B kernel
positive_checks = [
    (["--fn", "boxedAdtDefaultDecision", "--fn", "gcPointerIsNonNull", "src/core/layout.sdr"], repo),
    (["--fn", "inlineCellAdtEligible", "src/core/escape/inline_cell.sdr"], repo),
    (["--fn", "interpPartCanFuseDirectToBytes", "--fn", "interpBytesPushCanFuse", "--fn", "interpBytesPushPlan", "src/loader/stdlib_sdri_kernel.sdr"], repo),
    (["--fn", "cellIntrinsicArgEscapeLevel", "src/core/escape.sdr"], repo),
    (["--fn", "coCapturePropDataEligible", "src/core/hof.sdr"], repo),
    (["--fn", "rcBytesPushStrFusionAllowed", "src/core/rc/kernel.sdr"], repo),
    (["--fn", "bytesNextCap", "--fn", "bytesAppendPlan", "--fn", "bytesCanAppendInPlace",
      "--fn", "bytesCheckedAddLen", "--fn", "bytesPosDecimalDigits", "--fn", "bytesIntDecimalLen",
      "--fn", "bytesPosBitWidth", "--fn", "bytesIntRadixLen", "std.bytes"], repo),
]
for args, cwd in positive_checks:
    r = run_verify(args, cwd=cwd)
    assert r.returncode == 0 and "VERIFIED:" in r.stdout and "cached=0" in r.stdout, (
        f"cold verify failed for {args}:\nstdout={r.stdout}\nstderr={r.stderr}"
    )

# 2. Negative body-mutation checks (every mutant MUST be refuted by Z3 with returncode != 0 and no 'unknown')
mutants = [
    ("boxedAdtDefaultDecision_ignore_inline_cell", "src/core/layout.sdr",
     "= if (isInlineCell || (isNullableBoxed && nbNullTag == 0)) BdkZeroNull",
     "= if (isNullableBoxed && nbNullTag == 0) BdkZeroNull",
     ["--fn", "boxedAdtDefaultDecision"]),
    ("gcPointerIsNonNull_ignore_bdk_zero_null", "src/core/layout.sdr",
     "= isGcPtr && !isNullableBoxed && (!hasBoxedAdtDefault || boxedDefaultKind != BdkZeroNull)",
     "= isGcPtr && !isNullableBoxed",
     ["--fn", "gcPointerIsNonNull"]),
    ("inlineCellAdtEligible_allow_mixed_zero_init", "src/core/escape/inline_cell.sdr",
     "= !hardBlocked && flattenedFields > 0 && (!inArrayZeroInit || flattenedFields == totalFields)",
     "= !hardBlocked && flattenedFields > 0",
     ["--fn", "inlineCellAdtEligible"]),
    ("interpPartCanFuseDirectToBytes_allow_align", "src/loader/stdlib_sdri_kernel.sdr",
     "  = if (needsAlign || !isBuiltinPrimTy) false",
     "  = if (!isBuiltinPrimTy) false",
     ["--fn", "interpPartCanFuseDirectToBytes"]),
    ("interpBytesPushCanFuse_ignore_pre_reserve", "src/loader/stdlib_sdri_kernel.sdr",
     "  = isBuiltinPushFn && needsBuf && allPartsSafe && hasPreReserve",
     "  = isBuiltinPushFn && needsBuf && allPartsSafe",
     ["--fn", "interpBytesPushCanFuse"]),
    ("interpBytesPushPlan_ignore_zero_len_guard", "src/loader/stdlib_sdri_kernel.sdr",
     "  else if (guaranteedNonEmpty) IbppDirectPreReserved",
     "  else if (true) IbppDirectPreReserved",
     ["--fn", "interpBytesPushPlan"]),
    ("cellIntrinsicArgEscapeLevel_borrow_cell_set_val", "src/core/escape.sdr",
     "    CioCellSet -> if (argIdx == 0) Borrowed else Unrestricted,",
     "    CioCellSet -> Borrowed,",
     ["--fn", "cellIntrinsicArgEscapeLevel"]),
    ("coCapturePropDataEligible_allow_cell_field", "src/core/hof.sdr",
     "= !hasCellField && !blocksOpt && (fieldCount <= 4 || (isDirectEffRec && fieldCount <= 8))",
     "= !blocksOpt && (fieldCount <= 4 || (isDirectEffRec && fieldCount <= 8))",
     ["--fn", "coCapturePropDataEligible"]),
    ("rcBytesPushStrFusionAllowed_ignore_missing_reserve", "src/core/rc/kernel.sdr",
     "  = isBuiltinPushStr\n  && !pushHasOwnedParam\n  && (nonEmptyPartCount <= 1 || (hasReserveHelper && !reserveHasOwnedParam))",
     "  = isBuiltinPushStr\n  && !pushHasOwnedParam\n  && (nonEmptyPartCount <= 1 || !reserveHasOwnedParam)",
     ["--fn", "rcBytesPushStrFusionAllowed"]),
]

# Copy src/ once into a scratch project for safe mutation without touching worktree
mut_root = tmp_dir / "mut_proj"
shutil.copytree(repo / "src", mut_root / "src")
shutil.copy2(repo / "sidra.toml", mut_root / "sidra.toml")
for name, rel, old, new, fn_args in mutants:
    p = mut_root / rel
    orig = p.read_text()
    assert old in orig, f"mutant {name}: target snippet not found in {rel}"
    p.write_text(orig.replace(old, new, 1))
    try:
        r = run_verify(fn_args + [str(p)], cwd=mut_root)
        combined = r.stdout + "\n" + r.stderr
        assert r.returncode != 0 and "error[verify]" in combined and "0 unknown" in combined, f"mutant {name} was not refuted cleanly:\n{combined}"
    finally:
        p.write_text(orig)

# Mutate production stdlib/std/bytes.sdr directly (strip only `instance Send ImmBytes` for standalone verify)
bytes_prod_src = (repo / "stdlib" / "std" / "bytes.sdr").read_text()
bytes_prod_src = bytes_prod_src.replace("instance Send ImmBytes\n", "// stripped for standalone verify\n", 1)
bytes_mut = tmp_dir / "bytes_prod_mut.sdr"
bytes_mutants = [
    ("bytesAppendPlan_grow_len_off_by_one",
     "    (BaaGrow, bytesNextCap(safeCap, curLen, needed), curLen + needed)",
     "    (BaaGrow, bytesNextCap(safeCap, curLen, needed), curLen + needed - 1)",
     ["--fn", "bytesAppendPlan"]),
    ("bytesCanAppendInPlace_drop_max_cap",
     "  = curLen >= 0 && needed >= 0 && curCap <= 4611686018427387903 && curLen <= curCap && needed <= curCap - curLen",
     "  = curLen >= 0 && needed >= 0 && curLen <= curCap && needed <= curCap - curLen",
     ["--fn", "bytesCanAppendInPlace"]),
    ("bytesCheckedAddLen_drop_overflow_clamp",
     "  if (acc < 0 || delta < 0 || acc > maxCap || delta > maxCap - acc) maxCap + 1",
     "  if (acc < 0 || delta < 0) maxCap + 1",
     ["--fn", "bytesCheckedAddLen"]),
    ("bytesPosDecimalDigits_off_by_one",
     "    if (mag < 100) { if (mag < 10) 1 else 2 }",
     "    if (mag < 100) { if (mag < 11) 1 else 2 }",
     ["--fn", "bytesPosDecimalDigits"]),
    ("bytesIntDecimalLen_drop_neg_sign",
     "  else if (n < 0) 1 + bytesPosDecimalDigits(-n)",
     "  else if (n < 0) bytesPosDecimalDigits(-n)",
     ["--fn", "bytesIntDecimalLen"]),
    ("bytesPosBitWidth_wrong_shift",
     "    let (v4, b4) = if (v3 >= 16) (v3 >>> 4, b3 + 4) else (v3, b3);",
     "    let (v4, b4) = if (v3 >= 16) (v3 >>> 4, b3 + 3) else (v3, b3);",
     ["--fn", "bytesPosBitWidth"]),
    ("bytesIntRadixLen_ignore_zero_pad",
     "  if (zeroPadWidth > rawUsed) zeroPadWidth else rawUsed",
     "  rawUsed",
     ["--fn", "bytesIntRadixLen"]),
    ("bytesIntRadixLen_hex_carry_16",
     "        else (bits + 3) / 4",
     "        else bits / 4",
     ["--fn", "bytesIntRadixLen"]),
    ("bytesIntRadixLen_oct_carry_8",
     "        else if (r == 8) (bits + 2) / 3",
     "        else if (r == 8) bits / 3",
     ["--fn", "bytesIntRadixLen"]),
    ("bytesIntRadixLen_bin_carry_2",
     "        if (r == 2) bits",
     "        if (r == 2) bits - 1",
     ["--fn", "bytesIntRadixLen"]),
    ("bytesIntRadixLen_drop_neg_sign",
     "  let signLen = if (n < 0) 1 else 0;",
     "  let signLen = 0;",
     ["--fn", "bytesIntRadixLen"]),
]
for name, old, new, fn_args in bytes_mutants:
    assert bytes_prod_src.count(old) == 1, f"std.bytes mutant {name}: target count != 1"
    bytes_mut.write_text(bytes_prod_src.replace(old, new, 1))
    r = run_verify(["--no-project"] + fn_args + [str(bytes_mut)], cwd=tmp_dir)
    combined_b = r.stdout + "\n" + r.stderr
    assert r.returncode != 0 and "error[verify]" in combined_b and "0 unknown" in combined_b, f"std.bytes mutant {name} was not refuted:\n{combined_b}"

print(f"Z3_WAVE3B_MUTANTS_OK (16 kernels, {len(mutants) + len(bytes_mutants)} mutants refuted, unknown=0)")
PYEOF
    VERIFY_STATUS="PASS"
fi

echo "PASS [wave3b_containers_perf]: ir=PASS semantic=PASS cross=$CROSS_STATUS verify=$VERIFY_STATUS"

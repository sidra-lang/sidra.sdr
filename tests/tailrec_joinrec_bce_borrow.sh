#!/bin/sh
set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
PYTHON="${PYTHON:-python3}"
EXE_EXT="${EXE_EXT:-}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_tailrec_bce_borrow.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

case "$(uname -s)" in
    Darwin)
        export MACOSX_DEPLOYMENT_TARGET=14.0
        ;;
esac

cat > "$TMP_DIR/tr_bce_borrow.sdr" << 'EOF'
use std.bytes.{ImmBytes, bytesFromString, bytesFreeze, immBytesLen, immBytesGet, immBytesSlice, immBytesToString, immBytesEmpty}
use std.conc.parMap
use std.str.intToStr
use std.bench.blackBox

// 1. Pure self-tail-recursive function with ImmBytes param (no local Cell):
//    Must lower to zero-self-call joinrec at -O2 and run 500k steps in O(1) stack.
pub def countByteTailRec(b: ImmBytes, target: Int, pos: Int, n: Int, acc: Int): Int =
    if (pos >= n) acc
    else countByteTailRec(b, target, pos + 1, n, acc + (if (immBytesGet(b, pos) == target) 1 else 0))

def spinHalfMillion(i: Int, acc: Int): Int =
    if (i <= 0) acc
    else spinHalfMillion(i - 1, acc + (i & 3))

// 2. Joinrec BCE with negated guard, OpShl, and closed-interval bitmask param.
def probeMaskOrderA(slots: MutArray Int, key: Int, slot: Int, steps: Int): Int = {
    let base = slot << 2;
    let cur = arrayGet(slots, base);
    if (cur == key || cur == 0 || steps >= 8) {
        arraySet(slots, base + 1, arrayGet(slots, base + 1) + 1);
        arrayGet(slots, base + 1) + arrayGet(slots, base + 2) + arrayGet(slots, base + 3)
    } else probeMaskOrderA(slots, key, (slot + 1) & 1023, steps + 1)
}

// Parameter-order independence: swapping (slot, steps) must yield identical BCE.
def probeMaskOrderB(slots: MutArray Int, key: Int, steps: Int, slot: Int): Int = {
    let base = slot << 2;
    let cur = arrayGet(slots, base);
    if (cur == key || cur == 0 || steps >= 8) {
        arraySet(slots, base + 1, arrayGet(slots, base + 1) + 1);
        arrayGet(slots, base + 1) + arrayGet(slots, base + 2) + arrayGet(slots, base + 3)
    } else probeMaskOrderB(slots, key, steps + 1, (slot + 1) & 1023)
}

pub def probeCallerA(key: Int, initSlot: Int): Int = {
    let slots = arrayNew(4096, 0);
    probeMaskOrderA(slots, key, initSlot & 1023, 0)
}

pub def probeCallerB(key: Int, initSlot: Int): Int = {
    let slots = arrayNew(4096, 0);
    probeMaskOrderB(slots, key, 0, initSlot & 1023)
}

// 3. Joinrec BCE with negated guard (`if (i >= n) exit else loop`) over ImmBytes length.
def sumImmBytesNegGuard(b: ImmBytes, i: Int, acc: Int): Int =
    if (i >= immBytesLen(b)) acc
    else sumImmBytesNegGuard(b, i + 1, acc + immBytesGet(b, i))

pub def sumImmBytesDriver(b: ImmBytes): Int =
    sumImmBytesNegGuard(b, 0, 0)

// 4. Ephemeral aggregate borrow: `immBytesToString(immBytesSlice(chunk, lo, hi))`
//    must not emit atomic MT RC dup/drop on `chunk.owner`.
pub def sliceToStrEphemeral(chunk: ImmBytes, lo: Int, hi: Int): String =
    immBytesToString(immBytesSlice(chunk, lo, hi))

// Shadowing backing root must still be sound (backing value pinned for slice use).
def sliceShadowedRoot(chunk: ImmBytes): String = {
    let tmp = immBytesSlice(chunk, 1, 5);
    let chunk = immBytesEmpty();
    let _ = immBytesLen(chunk);
    immBytesToString(tmp)
}

// Returned slice must retain ownership independently of caller's ImmBytes.
def makeDetachedSlice(): ImmBytes = {
    let src = bytesFreeze(bytesFromString("hello_sidra_world"));
    immBytesSlice(src, 6, 11)
}

// 5. TRMC constructor-context tail recursion must remain intact.
def buildDesc(n: Int): List Int =
    if (n <= 0) Nil
    else Cons(n, buildDesc(n - 1))

def sumList(xs: List Int, acc: Int): Int = match xs {
    Nil -> acc,
    Cons(h, t) -> sumList(t, acc + h),
}

// 6. Negative BCE case: mask exceeds array capacity -> MUST retain bounds check.
pub def probeMaskOvershoot(slots: MutArray Int, slot: Int): Int = {
    let base = slot << 2;
    let v = arrayGet(slots, base);
    if (v != 0) v else probeMaskOvershoot(slots, (slot + 1) & 15)
}

def main(): Void = {
    let b = blackBox(bytesFreeze(bytesFromString("ab;cd;ef;gh")));
    let c1 = countByteTailRec(b, 59, 0, immBytesLen(b), 0);
    let c2 = spinHalfMillion(blackBox(500000), 0);
    let pA = probeCallerA(blackBox(7), blackBox(12345));
    let pB = probeCallerB(blackBox(7), blackBox(12345));
    let s1 = sumImmBytesDriver(b);
    let e1 = sliceToStrEphemeral(b, 3, 5);
    let e2 = sliceShadowedRoot(b);
    let d1 = immBytesToString(makeDetachedSlice());
    let trmcSum = sumList(buildDesc(blackBox(20)), 0);
    let pm0 = parMap([], (x: Int) -> x + 1);
    let pm1 = parMap([41], (x: Int) -> x + 1);
    let pm3 = parMap([1, 2, 3, 4], (x: Int) -> x * 10);
    let pmSum = sumList(pm0, 0) + sumList(pm1, 0) + sumList(pm3, 0);
    printLn(
        intToStr(c1) + "," + intToStr(c2) + "," + intToStr(pA) + "," + intToStr(pB) + ","
        + intToStr(s1) + "," + e1 + "," + e2 + "," + d1 + ","
        + intToStr(trmcSum) + "," + intToStr(pmSum)
    )
}
EOF

# 1. Emit -O2 LLVM IR and verify tailrec lowering, joinrec BCE, order-independence, and zero-MT-RC borrow
"$SIDRA_BIN" --release --no-cache -e "$TMP_DIR/tr_bce_borrow.sdr" -o "$TMP_DIR/tr_bce_borrow.ll"

"$PYTHON" - "$TMP_DIR/tr_bce_borrow.ll" << 'PY'
import re, sys

ir = open(sys.argv[1], encoding="utf-8").read()

def fn_def(name: str) -> str:
    m = re.search(rf'define [^{{]*@"[^"]*{re.escape(name)}"\([^{{]*\{{.*?\n\}}', ir, re.S)
    if not m:
        m = re.search(rf'define [^{{]*@[\w$.]*{re.escape(name)}\([^{{]*\{{.*?\n\}}', ir, re.S)
    assert m, f"function {name} not found in IR"
    return m.group(0)

# a) Pure tailrec with ImmBytes lowered to zero-self-call loop at -O2
cnt_ir = fn_def("countByteTailRec")
assert "call " not in "\n".join(l for l in cnt_ir.splitlines() if "countByteTailRec" in l and not l.startswith("define")), \
    f"countByteTailRec still has self-call:\n{cnt_ir}"

# b) Post-tailrec inlining + closed-interval bitmask BCE + order independence: 0 bounds checks in joinrec loop for both A and B!
for nm in ("probeCallerA", "probeCallerB"):
    body = fn_def(nm)
    assert "joinrec." in body, f"expected inlined joinrec loop in {nm}:\n{body}"
    loop_part = body.split("joinrec.", 1)[1]
    assert "sdr_bounds_fail" not in loop_part, f"expected 0 loop bounds checks in {nm}:\n{loop_part}"

# c) Negated-guard ImmBytes joinrec BCE: 0 bounds checks in sumImmBytesDriver
sum_ir = fn_def("sumImmBytesDriver")
assert "sdr_bounds_fail" not in sum_ir, f"expected 0 bounds checks in sumImmBytesDriver:\n{sum_ir}"

# d) Ephemeral aggregate borrow: 0 atomic MT RC dup/drop in sliceToStrEphemeral
eph_ir = fn_def("sliceToStrEphemeral")
assert "rc_dup_mt" not in eph_ir and "rc_drop_mt" not in eph_ir, \
    f"expected 0 MT RC ops in sliceToStrEphemeral:\n{eph_ir}"
assert "rc_foreign_ptr_alloc(i64 1)" not in eph_ir, \
    f"expected 0 heap foreignPtrAlloc(1) in sliceToStrEphemeral:\n{eph_ir}"

# e) Negative BCE soundness: probeMaskOvershoot MUST retain bounds check
neg_ir = fn_def("probeMaskOvershoot")
assert "sdr_bounds_fail" in neg_ir, f"expected bounds check retained in probeMaskOvershoot:\n{neg_ir}"
PY

# 2. Cross-mode & concurrency consistency (SIDRA_JOBS=1 vs SIDRA_JOBS=4 + --release vs --dev + warm cache)
SIDRA_CACHE_DIR="$TMP_DIR/cache_j1" SIDRA_JOBS=1 "$SIDRA_BIN" --release --runtime "$SIDRA_RUNTIME" "$TMP_DIR/tr_bce_borrow.sdr" -o "$TMP_DIR/tr_j1$EXE_EXT"
SIDRA_CACHE_DIR="$TMP_DIR/cache_j4" SIDRA_JOBS=4 "$SIDRA_BIN" --release --runtime "$SIDRA_RUNTIME" "$TMP_DIR/tr_bce_borrow.sdr" -o "$TMP_DIR/tr_j4_cold$EXE_EXT"
SIDRA_CACHE_DIR="$TMP_DIR/cache_j4" SIDRA_JOBS=4 "$SIDRA_BIN" --release --runtime "$SIDRA_RUNTIME" "$TMP_DIR/tr_bce_borrow.sdr" -o "$TMP_DIR/tr_j4_warm$EXE_EXT"
SIDRA_CACHE_DIR="$TMP_DIR/cache_dev" "$SIDRA_BIN" --dev --runtime "$SIDRA_RUNTIME" "$TMP_DIR/tr_bce_borrow.sdr" -o "$TMP_DIR/tr_dev$EXE_EXT"
SIDRA_CACHE_DIR="$TMP_DIR/cache_j1" SIDRA_JOBS=1 "$SIDRA_BIN" --release -e "$TMP_DIR/tr_bce_borrow.sdr" -o "$TMP_DIR/tr_ir_j1.ll"
SIDRA_CACHE_DIR="$TMP_DIR/cache_j4" SIDRA_JOBS=4 "$SIDRA_BIN" --release -e "$TMP_DIR/tr_bce_borrow.sdr" -o "$TMP_DIR/tr_ir_j4.ll"

if ! cmp -s "$TMP_DIR/tr_ir_j1.ll" "$TMP_DIR/tr_ir_j4.ll"; then
    echo "FAIL [tailrec_bce_jobs_ir]: SIDRA_JOBS=1 and SIDRA_JOBS=4 emitted different IR" >&2
    exit 1
fi

EXPECTED="3,750000,1,1,981,cd,b;cd,sidra,210,142"
for bin in "$TMP_DIR/tr_j1$EXE_EXT" "$TMP_DIR/tr_j4_cold$EXE_EXT" "$TMP_DIR/tr_j4_warm$EXE_EXT" "$TMP_DIR/tr_dev$EXE_EXT"; do
    GOT="$("$bin" | tr -d '\r')"
    if [ "$GOT" != "$EXPECTED" ]; then
        echo "FAIL [tailrec_bce_parity]: $bin expected '$EXPECTED', got '$GOT'" >&2
        exit 1
    fi
done

# 3. Runtime negative soundness trap tests (MUST trap at runtime!)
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
        echo "FAIL [tailrec_bce_trap_${case_name}]: expected non-zero exit, got rc=0 out='$out'" >&2
        exit 1
    fi
    if ! printf "%s" "$out" | grep -q "$expected_msg"; then
        echo "FAIL [tailrec_bce_trap_${case_name}]: expected '$expected_msg' in output, got '$out'" >&2
        exit 1
    fi
}

cat > "$TMP_DIR/trap_mask_overshoot.sdr" << 'EOF'
def probeBad(slots: MutArray Int, slot: Int): Int = {
    let base = slot << 2;
    let v = arrayGet(slots, base);
    if (v != 0) v else probeBad(slots, (slot + 1) & 15)
}
def main(): Void = {
    let a = arrayNew(8, 0);
    let _ = probeBad(a, 0);
    ()
}
EOF
run_trap_case "mask_overshoot" "out of bounds"

cat > "$TMP_DIR/trap_neg_slot_shl.sdr" << 'EOF'
def probeNeg(slots: MutArray Int, slot: Int): Int = {
    let base = slot << 2;
    let v = arrayGet(slots, base);
    if (v != 0) v else probeNeg(slots, (slot + 1) & 3)
}
def main(): Void = {
    let a = arrayNew(16, 0);
    let _ = probeNeg(a, -1);
    ()
}
EOF
run_trap_case "neg_slot_shl" "out of bounds"

cat > "$TMP_DIR/trap_shadow_imm_len.sdr" << 'EOF'
use std.bytes.{ImmBytes, bytesFromString, bytesFreeze, immBytesGet}
def immBytesLen(_b: ImmBytes): Int = 100
def sumShadow(b: ImmBytes, i: Int, acc: Int): Int =
    if (i >= immBytesLen(b)) acc
    else sumShadow(b, i + 1, acc + immBytesGet(b, i))
def main(): Void = {
    let b = bytesFreeze(bytesFromString("hi"));
    let _ = sumShadow(b, 0, 0);
    ()
}
EOF
run_trap_case "shadow_imm_len" "out of bounds"

echo "PASS [tailrec_joinrec_bce_borrow]: O2 tailrec->joinrec, closed-interval/negated-guard/order-independent BCE, zero-MT-RC ephemeral ImmBytes borrow, JOBS=1/4 parity, and runtime bounds traps verified"

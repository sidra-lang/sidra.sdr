#!/bin/sh
# Targeted positive, adversarial negative, & scale tests for P8.4:
# Contract & Refinement Propagation Beyond Bounds (`core.facts`).
set -eu

SIDRA_TEST_PREFIX="sidra_p8_4_tests"
. "$(dirname "$0")/lib_llvm_test.sh"

assert_trap() {
    name="$1"
    bin="$2"
    shift 2
    trap_err="$TMP_DIR/trap_${name}.err"
    if "$@" "$bin" >/dev/null 2>"$trap_err"; then
        echo "FAIL [$name]: expected non-zero trap exit from $bin" >&2
        exit 1
    fi
    if ! grep -q "Runtime error: integer division or remainder by zero" "$trap_err"; then
        echo "FAIL [$name]: expected integer div-by-zero diagnostic, got: $(cat "$trap_err")" >&2
        exit 1
    fi
    echo "PASS [$name]: trapped as expected"
    PASS=$((PASS + 1))
}

# ==============================================================================
# 1. Zero-Z3 Positive IR Verification & Runtime Correctness
# ==============================================================================
cat > "$TMP_DIR/p84_pos.sdr" << 'EOF'
use std.str.intToStr
use std.bytes.{Bytes, bytesNew, bytesPushByte, bytesLen}
use std.simd.{I32x4, I64x2, splat, extract}

def deadTarget(): Int = {
    printLn("SHOULD_BE_DEAD");
    999
}

pub def constDiv64(x: Int): Int =
    (x / 7) + (x % 8) + (x / (-2))

pub def guardPos64(x: Int, d: Int): Int =
    if (d > 0) (x / d) + (x % d) else -1

pub def guardNeZeroNeg1(x: Int, d: Int): Int =
    if (d != 0 && d != -1) x / d else 0

pub def guardLeNeg2(x: Int, d: Int): Int =
    if (d <= -2) x / d else 0

pub def guardLhsNonNeg(x: Int, d: Int): Int =
    if (x >= 0 && d != 0) x / d else -1

pub def guardLhsGtMin(x: Int, d: Int): Int = {
    let i64Min = (-9223372036854775807) - 1;
    if (x > i64Min && d != 0) x / d else 0
}

pub def guardDisj64(x: Int, d: Int): Int =
    if (d > 0 || d < -1) x / d else 0

pub def guardElseDeMorgan(x: Int, d: Int): Int =
    if (d == 0 || d == -1) 0 else x / d

pub def guardEarlyPanic(x: Int, d: Int): Int = {
    if (d == 0 || d == -1) panic("bad divisor") else ();
    x / d
}

pub def guardShortCircuit(x: Int, d: Int): Int =
    if (d != 0 && d != -1 && (x / d) > 2) 1 else 0

pub def guardLetBoolPred(x: Int, d: Int): Int = {
    let nz = d != 0;
    let safe = nz && d != -1;
    if (safe) x / d else 0
}

pub def divI32Positive(x: Int32, d: Int32): Int = {
    let c = x / intToI32(7);
    let g = if (d > intToI32(0)) x / d else intToI32(0);
    let m = if (x >= intToI32(0) && d != intToI32(0)) x / d else intToI32(0);
    let k = if (x > intToI32(-2147483648) && d != intToI32(0)) x / d else intToI32(0);
    i32ToInt(c) + i32ToInt(g) + i32ToInt(m) + i32ToInt(k)
}

pub def builtinsAndBitops(s: String, a: MutArray Int, b: Bytes, x: Int, d: Int): Int = {
    let sl = strLen(s);
    let al = arrayLen(a);
    let bl = bytesLen(b);
    let masked = x & 255;
    let or1 = x | 1;
    let r1 = if (d != 0) (sl / d) + (al / d) + (bl / d) + (masked / d) + (or1 / d) else 0;
    let r2 = (100 / (sl + 1)) + (100 / (masked + 1)) + (100 / or1);
    r1 + r2
}

pub def bitopsI32(x: Int32, d: Int32): Int = {
    let m = x & intToI32(255);
    let o = x | intToI32(1);
    let r1 = if (d != intToI32(0)) (m / d) + (o / d) else intToI32(0);
    let r2 = intToI32(100) / (m + intToI32(1)) + intToI32(100) / o;
    i32ToInt(r1) + i32ToInt(r2)
}

pub def deadBranchAndMatch(d: Int): Int = {
    let b1 = if (d > 0) {
        if (d < 0) deadTarget() else 42
    } else 10;
    let b2 = if (d == 4) {
        match d {
            0 -> deadTarget(),
            4 -> 77,
            _ -> deadTarget(),
        }
    } else 0;
    let b3 = if (d != 0) {
        match d {
            0 -> deadTarget(),
            _ -> 100 / d,
        }
    } else 0;
    b1 + b2 + b3
}

pub def cellBranchJoin(flag: Bool, x: Int): Int = {
    let d = cell 0;
    if (flag) { d <- 2 } else { d <- 3 };
    x / @d
}

pub def whileIndDiv(): Int = {
    let acc = for (i = 0, acc = 0) {
        if (i < 10) {
            let acc = acc + (i / 3) + (10 / (i + 1));
            continue(i + 1, acc)
        } else acc
    };
    acc
}

pub def simdDivPos(d: Int): Int =
    if (d > 1 && d < 10) {
        let v32: I32x4 = splat(100) / splat(d);
        let v64: I64x2 = splat(100) / splat(d);
        extract(v32, 0) + extract(v64, 1)
    } else 0

def main(): Void = {
    let arr = arrayNew(4, 1);
    let buf = bytesNew();
    bytesPushByte(buf, 65);
    bytesPushByte(buf, 66);
    let i64Min = (-9223372036854775807) - 1;
    let r1 = constDiv64(100) + constDiv64(i64Min);
    let r2 = guardPos64(100, 7) + guardNeZeroNeg1(100, -2) + guardLeNeg2(100, -5);
    let r3 = guardLhsNonNeg(100, -1) + guardLhsGtMin(-100, -1);
    let r4 = guardDisj64(100, -2) + guardElseDeMorgan(100, 4) + guardEarlyPanic(100, 5);
    let r5 = guardShortCircuit(100, 10) + guardLetBoolPred(100, -4);
    let r6 = divI32Positive(intToI32(100), intToI32(5));
    let r7 = builtinsAndBitops("abc", arr, buf, 16, 2);
    let r8 = bitopsI32(intToI32(16), intToI32(2));
    let r9 = deadBranchAndMatch(4);
    let r10 = cellBranchJoin(true, 20) + cellBranchJoin(false, 21) + whileIndDiv();
    let r11 = simdDivPos(5);
    printLn(
        intToStr(r1) + ":" + intToStr(r2) + ":" + intToStr(r3) + ":" + intToStr(r4)
        + ":" + intToStr(r5) + ":" + intToStr(r6) + ":" + intToStr(r7)
        + ":" + intToStr(r8) + ":" + intToStr(r9) + ":" + intToStr(r10) + ":" + intToStr(r11)
    )
}
EOF

SIDRA_REFINEMENT_STATS=1 "$ABS_SIDRA_BIN" -O2 -e -o "$TMP_DIR/p84_pos_o2.ll" "$TMP_DIR/p84_pos.sdr" 2>"$TMP_DIR/pos_stats.err"
verify_ir "$TMP_DIR/p84_pos_o2.ll"

"$PYTHON" - "$TMP_DIR/p84_pos_o2.ll" "$TMP_DIR/pos_stats.err" << 'PYEOF'
import re, sys

ll_path, stats_path = sys.argv[1], sys.argv[2]
txt = open(ll_path).read()
stats = open(stats_path).read().strip()
print("P8.4 positive stats:", stats)

m = re.search(
    r"\[sidra-refinement\] div_zero_elided=(\d+) div_ov_elided=(\d+) branch_folded=(\d+) contract_facts=(\d+) ensures_propagated=(\d+)",
    stats,
)
assert m, f"Missing [sidra-refinement] stats line: {stats}"
assert int(m.group(1)) >= 20, f"Expected >=20 div_zero_elided, got {stats}"
assert int(m.group(2)) >= 20, f"Expected >=20 div_ov_elided, got {stats}"
assert int(m.group(3)) >= 3, f"Expected >=3 branch_folded, got {stats}"

funcs = {}
for block in txt.split("\ndefine ")[1:]:
    hdr, body = block.split("\n", 1)
    nm = re.search(r'@"?([^\s"(]+)"?', hdr).group(1)
    if nm.startswith("__sdr_fn_"):
        nm = nm[len("__sdr_fn_"):]
    funcs[nm] = body.split("\n}", 1)[0]

zero_div_checks = [
    "constDiv64", "guardPos64", "guardNeZeroNeg1", "guardLeNeg2",
    "guardLhsNonNeg", "guardLhsGtMin", "guardDisj64", "guardElseDeMorgan",
    "guardEarlyPanic", "guardShortCircuit", "guardLetBoolPred",
    "divI32Positive", "builtinsAndBitops", "bitopsI32",
    "deadBranchAndMatch", "cellBranchJoin", "whileIndDiv", "simdDivPos",
]
for t in zero_div_checks:
    matched = [k for k in funcs if k == t or k.endswith("." + t)]
    assert matched, f"Missing function {t} in IR"
    for k in matched:
        body = funcs[k]
        dz = body.count("sdr_div_zero_fail")
        ov = body.count("div.ov") + body.count("rem.ov")
        assert dz == 0, f"Expected 0 sdr_div_zero_fail in {k}, got {dz}:\n{body}"
        assert ov == 0, f"Expected 0 div.ov/rem.ov in {k}, got {ov}:\n{body}"

for k in [fn for fn in funcs if fn == "simdDivPos" or fn.endswith(".simdDivPos")]:
    assert "icmp eq <4 x i32>" not in funcs[k] and "icmp eq <2 x i64>" not in funcs[k], f"Unexpected SIMD MIN/-1 check in {k}:\n{funcs[k]}"

for k in [fn for fn in funcs if fn == "deadBranchAndMatch" or fn.endswith(".deadBranchAndMatch")]:
    assert "deadTarget" not in funcs[k], f"Dead branch/match arm was not folded in {k}:\n{funcs[k]}"
PYEOF
PASS=$((PASS + 1))

link_ir -O2 "$TMP_DIR/p84_pos_o2.ll" "$TMP_DIR/p84_pos$EXE_EXT"
# Verify exact runtime output:
# r1 = (14 + 4 - 50) + (-1317624576693539401 + 0 + 4611686018427387904) = 3294061441733848471
# r2 = (14 + 2) + (-50) + (-20) = -54
# r3 = (-100) + 100 = 0
# r4 = (-50) + 25 + 20 = -5
# r5 = 1 + (-25) = -24
# r6 = 14 + 20 + 20 + 20 = 74
# r7 = (1 + 2 + 1 + 8 + 8) + (25 + 5 + 6) = 56
# r8 = (8 + 8) + (5 + 5) = 26
# r9 = 42 + 77 + 25 = 144
# r10 = 10 + 7 + (0+0+0+1+1+1+2+2+2+3 + 10+5+3+2+2+1+1+1+1+1) = 17 + 38 = 55
assert_eq "p84_pos_runtime" "3294061441733848471:-54:0:-5:-24:74:55:26:144:56:40" "$("$TMP_DIR/p84_pos$EXE_EXT")"

# ==============================================================================
# 2. Zero-Z3 Adversarial Negative Tests (Must Preserve Checks & Side Effects)
# ==============================================================================
cat > "$TMP_DIR/p84_neg_ir.sdr" << 'EOF'
use std.str.intToStr
use std.simd.{I32x4, splat, extract}

// Shadowed builtins MUST NOT be trusted
def assert(_b: Bool): Void = ()
def strLen(_s: String): Int = -5

pub def divOnlyNeZero64(x: Int, d: Int): Int =
    if (d != 0) x / d else 0

pub def remOnlyNeZero64(x: Int, d: Int): Int =
    if (d != 0) x % d else 0

pub def divOnlyLtZero64(x: Int, d: Int): Int =
    if (d < 0) x / d else 0

pub def divOnlyNeZero32(x: Int32, d: Int32): Int32 =
    if (d != intToI32(0)) x / d else intToI32(0)

pub def remOnlyNeZero32(x: Int32, d: Int32): Int32 =
    if (d != intToI32(0)) x % d else intToI32(0)

pub def negNotI32MinOnI64(x: Int, d: Int): Int =
    if (x != -2147483648 && d != 0) x / d else 0

pub def negTruncI64ToI32(x: Int, d: Int32): Int32 =
    if (x > 0 && d != intToI32(0)) {
        let y = intToI32(x);
        y / d
    } else intToI32(0)

pub def negWhileMutateZero(n: Int): Int = {
    let d = for (d = 5, i = 0) {
        if (i < n) {
            let d = 0;
            continue(d, i + 1)
        } else d
    };
    100 / d
}

pub def negIfPartialWrite(flag: Bool): Int = {
    let d = cell 0;
    if (flag) { d <- 2 } else { () };
    100 / @d
}

pub def negCondMutateCell(): Int = {
    let c = cell 5;
    if (@c > 0 && { c <- 0; true }) 100 / @c else 0
}

pub def negLhsBeforeRhsMutate(flag: Bool): Int = {
    let i64Min = (-9223372036854775807) - 1;
    let c = cell (if (flag) i64Min else 10);
    @c / { c <- 5; -1 }
}

pub def negShadowedBuiltin(s: String, d: Int): Int = {
    assert(d > 0);
    let n = strLen(s);
    if (d != 0) n / d else 100 / d
}

// Non-verified mode MUST ignore `requires` and `assert`
pub def negUnverifiedReq(d: Int): Int
    requires d > 0
= 100 / d

pub def negUnverifiedAssert(d: Int): Int = {
    assert(d > 0);
    100 / d
}

pub def negImpureCond(x: Int, counter: Cell Int): Int = {
    let bump = () -> { counter <- @counter + 1 };
    if (x >= 0) {
        if ({ bump(); x >= 0 }) 10 else 20
    } else 0
}

pub def negImpureAndRhs(x: Int, counter: Cell Int): Int = {
    let bump = () -> { counter <- @counter + 1 };
    if (x >= 0) {
        if (x >= 0 && { bump(); true }) 1 else 2
    } else 0
}

pub def negMatchSingleDefaultCellMut(x: Int): Int = {
    let d = cell 1;
    if (x == 5) {
        let _ = match x {
            0 -> 0,
            _ -> { d <- 0; 1 },
        };
        100 / @d
    } else 0
}

pub def negMatchImpureScrut(): Int = {
    let c = cell 0;
    match (@c | ({ c <- 1; 0 })) {
        0 -> 100,
        _ -> 200,
    }
}

pub def negAfterGuardCellMut(_v: Int, flag: Bool): Int = {
    let c = cell 5;
    match @c {
        x if ({ c <- 7; flag }) -> x + 99,
        5 -> if (@c == 5) 1 else 2,
        _ -> 3,
    }
}

pub def negAfterGuardZeroCell(flag: Bool): Int = {
    let c = cell 5;
    match @c {
        _ if ({ c <- 0; flag }) -> 99,
        5 -> 100 / @c,
        _ -> 0,
    }
}

pub def simdDivTruncZero(d: Int): Int =
    if (d > 0) {
        let q: I32x4 = splat(100) / splat(d);
        extract(q, 0)
    } else 0

pub def simdDivI32MinNeg1(x: Int): Int =
    if (x >= -2147483648 && x <= 10) {
        let q: I32x4 = splat(x) / splat(-1);
        extract(q, 0)
    } else 0

pub def afterGuardMultiArm(x: Int, flag: Bool): Int = {
    let c = cell x;
    match @c {
        5 if ({ c <- 7; flag }) -> 30,
        6 if (flag) -> 31,
        5 -> if (@c == 5) 1 else 2,
        _ -> x*x + x*x*x + x*x*x*x,
    }
}

def main(): Void = {
    let i64Min = (-9223372036854775807) - 1;
    let i32Min = intToI32(-2147483648);
    let r1 = divOnlyNeZero64(i64Min, -1);
    let r2 = remOnlyNeZero64(i64Min, -1);
    let r3 = divOnlyLtZero64(i64Min, -1);
    let r4 = i32ToInt(divOnlyNeZero32(i32Min, intToI32(-1)));
    let r5 = i32ToInt(remOnlyNeZero32(i32Min, intToI32(-1)));
    let r6 = negNotI32MinOnI64(i64Min, -1);
    let r7 = i32ToInt(negTruncI64ToI32(2147483648, intToI32(-1)));
    let r8 = negLhsBeforeRhsMutate(true);
    let cnt = cell 0;
    let r9 = negImpureCond(5, cnt) + negImpureAndRhs(5, cnt);
    let r10 = negMatchImpureScrut();
    let r11 = negAfterGuardCellMut(5, false);
    let r12 = simdDivI32MinNeg1(-2147483648);
    let r13 = afterGuardMultiArm(5, false);
    printLn(
        intToStr(r1) + ":" + intToStr(r2) + ":" + intToStr(r3) + ":" + intToStr(r4)
        + ":" + intToStr(r5) + ":" + intToStr(r6) + ":" + intToStr(r7)
        + ":" + intToStr(r8) + ":" + intToStr(r9) + ":" + intToStr(@cnt)
        + ":" + intToStr(r10) + ":" + intToStr(r11) + ":" + intToStr(r12) + ":" + intToStr(r13)
    )
}
EOF

"$ABS_SIDRA_BIN" -O2 -e -o "$TMP_DIR/p84_neg_o2.ll" "$TMP_DIR/p84_neg_ir.sdr"
verify_ir "$TMP_DIR/p84_neg_o2.ll"

"$PYTHON" - "$TMP_DIR/p84_neg_o2.ll" << 'PYEOF'
import re, sys

txt = open(sys.argv[1]).read()
funcs = {}
for block in txt.split("\ndefine ")[1:]:
    hdr, body = block.split("\n", 1)
    nm = re.search(r'@"?([^\s"(]+)"?', hdr).group(1)
    if nm.startswith("__sdr_fn_"):
        nm = nm[len("__sdr_fn_"):]
    funcs[nm] = body.split("\n}", 1)[0]

must_keep_ov = [
    "divOnlyNeZero64", "remOnlyNeZero64", "divOnlyLtZero64",
    "divOnlyNeZero32", "remOnlyNeZero32", "negNotI32MinOnI64",
    "negTruncI64ToI32", "negLhsBeforeRhsMutate",
]
for t in must_keep_ov:
    matched = [k for k in funcs if k == t or k.endswith("." + t)]
    assert matched, f"Missing {t}"
    for k in matched:
        body = funcs[k]
        assert ("div.ov" in body or "rem.ov" in body), f"Expected div.ov/rem.ov preserved in {k}:\n{body}"

must_keep_dz = [
    "negWhileMutateZero", "negIfPartialWrite", "negCondMutateCell",
    "negShadowedBuiltin", "negUnverifiedReq", "negUnverifiedAssert",
    "negMatchSingleDefaultCellMut", "negAfterGuardZeroCell", "simdDivTruncZero",
]
for t in must_keep_dz:
    matched = [k for k in funcs if k == t or k.endswith("." + t)]
    assert matched, f"Missing {t}"
    for k in matched:
        assert "sdr_div_zero_fail" in funcs[k], f"Expected sdr_div_zero_fail preserved in {k}:\n{funcs[k]}"
for k in [fn for fn in funcs if fn == "simdDivI32MinNeg1" or fn.endswith(".simdDivI32MinNeg1")]:
    assert "icmp eq <4 x i32>" in funcs[k], f"Expected SIMD MIN/-1 overflow protection preserved in {k}:\n{funcs[k]}"
agm = [funcs[k] for k in funcs if k == "afterGuardMultiArm" or k.endswith(".afterGuardMultiArm")]
assert agm, "Missing afterGuardMultiArm in IR"
for body in agm:
    assert "match.test" in body, f"Expected multi-arm match.test labels in afterGuardMultiArm:\n{body}"
PYEOF
PASS=$((PASS + 1))

"$ABS_SIDRA_BIN" -O0 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/p84_neg_ir_o0$EXE_EXT" "$TMP_DIR/p84_neg_ir.sdr"
link_ir -O2 "$TMP_DIR/p84_neg_o2.ll" "$TMP_DIR/p84_neg_ir$EXE_EXT"
assert_eq "p84_neg_intmin_and_side_effects_o0" \
    "-9223372036854775808:0:-9223372036854775808:-2147483648:0:-9223372036854775808:-2147483648:-9223372036854775808:11:2:100:2:-2147483648:2" \
    "$("$TMP_DIR/p84_neg_ir_o0$EXE_EXT")"
assert_eq "p84_neg_intmin_and_side_effects" \
    "-9223372036854775808:0:-9223372036854775808:-2147483648:0:-9223372036854775808:-2147483648:-9223372036854775808:11:2:100:2:-2147483648:2" \
    "$("$TMP_DIR/p84_neg_ir$EXE_EXT")"

# Runtime trap checks for zero-division cases
for case_idx in 1 2 3 4 5 6 7 8; do
    cat > "$TMP_DIR/p84_trap_${case_idx}.sdr" << EOF
use std.str.intToStr
use std.simd.{I32x4, splat, extract}

def main(): Void = {
    let res =
        if ($case_idx == 1) {
            let d = for (d = 5, i = 0) { if (i < 2) { let d = 0; continue(d, i + 1) } else d };
            100 / d
        } else if ($case_idx == 2) {
            let d = cell 0;
            let flag = false;
            if (flag) { d <- 2 } else { () };
            100 / @d
        } else if ($case_idx == 3) {
            let c = cell 5;
            if (@c > 0 && { c <- 0; true }) 100 / @c else 0
        } else if ($case_idx == 4) {
            let f = (d: Int) -> {
                // Local/unverified assert must never elide div.zero
                assert(d > 0);
                100 / d
            };
            f(0)
        } else if ($case_idx == 5) {
            let x = 4294967296;
            let y = intToI32(x);
            if (x > 0) i32ToInt(intToI32(100) / y) else 0
        } else if ($case_idx == 6) {
            let d = cell 1;
            let x = 5;
            let _ = match x {
                0 -> 0,
                _ -> { d <- 0; 1 },
            };
            100 / @d
        } else if ($case_idx == 7) {
            let c = cell 5;
            match @c {
                _ if ({ c <- 0; false }) -> 99,
                5 -> 100 / @c,
                _ -> 0,
            }
        } else {
            let d = 4294967296;
            if (d > 0) {
                let q: I32x4 = splat(100) / splat(d);
                extract(q, 0)
            } else 0
        };
    printLn(intToStr(res))
}
EOF
    "$ABS_SIDRA_BIN" -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/p84_trap_${case_idx}$EXE_EXT" "$TMP_DIR/p84_trap_${case_idx}.sdr"
    assert_trap "p84_runtime_trap_${case_idx}" "$TMP_DIR/p84_trap_${case_idx}$EXE_EXT"
done

# ==============================================================================
# 3. Scale / Linear Complexity Test (120-term && chain)
# ==============================================================================
"$PYTHON" - "$TMP_DIR/p84_scale.sdr" << 'PYEOF'
import sys
n = 120
params = ", ".join(f"d{i}: Int" for i in range(n))
cond = " && ".join(f"d{i} > 0" for i in range(n))
calls = ", ".join(str(i + 1) for i in range(n))
code = f"""use std.str.intToStr
pub def bigAnd({params}, x: Int): Int =
    if ({cond}) (x / d0) + (x / d119) else 0
def main(): Void = printLn(intToStr(bigAnd({calls}, 240)))
"""
with open(sys.argv[1], "w") as f:
    f.write(code)
PYEOF
"$ABS_SIDRA_BIN" -O2 -e -o "$TMP_DIR/p84_scale.ll" "$TMP_DIR/p84_scale.sdr"
verify_ir "$TMP_DIR/p84_scale.ll"
link_ir -O2 "$TMP_DIR/p84_scale.ll" "$TMP_DIR/p84_scale$EXE_EXT"
assert_eq "p84_120_term_and_chain" "242" "$("$TMP_DIR/p84_scale$EXE_EXT")"

# ==============================================================================
# 5. PR-05 Unified `core.facts` Soundness Regressions:
#    - Compound `cellGet`/`cellSet` target writes inside `while` (`scanWhileTermAcc`)
#    - Same-name `let` shadowing on RHS (`let n = n - 1`, `let ok = ok && ...`)
# ==============================================================================
cat > "$TMP_DIR/p84_facts_soundness.sdr" << 'EOF'
use std.str.intToStr

pub def loopCompoundCellGet32(n: Int): Int = {
    let x: Cell Int32 = cell 1;
    let y = cell 0;
    let sum = for (i = 0, sum = 0) {
        if (i < n) {
            let sum = sum + (if (@x == 1) 10 else 20);
            let k = @({ x <- 2; y });
            continue(i + 1 + k, sum)
        } else sum
    };
    sum
}

pub def loopCompoundCellGet64(n: Int): Int = {
    let x = cell 0; x <- 1;
    let y = cell 0;
    let sum = for (i = 0, sum = 0) {
        if (i < n) {
            let sum = sum + (if (@x == 1) 10 else 20);
            let k = @({ x <- 2; y });
            continue(i + 1 + k, sum)
        } else sum
    };
    sum
}

pub def loopCompoundCellSetTarget(n: Int): Int = {
    let x = cell 0; x <- 1;
    let y = cell 0;
    let sum = for (i = 0, sum = 0) {
        if (i < n) {
            let sum = sum + (if (@x == 1) 10 else 20);
            ({ x <- 2; y }) <- 0;
            continue(i + 1 + @y, sum)
        } else sum
    };
    sum
}

pub def sameNameSubShadow(): Int = {
    let n = arrayGet(arrayNew(1, 5), 0);
    if (n >= 1 && n <= (n & 5)) {
        let n = n - 1;
        if (n == 4) 10 else 20
    } else 30
}

pub def renamedSubShadow(): Int = {
    let n = arrayGet(arrayNew(1, 5), 0);
    if (n >= 1 && n <= (n & 5)) {
        let m = n - 1;
        if (m == 4) 10 else 20
    } else 30
}

pub def sameNameBoolPredShadow(x: Int, d: Int): Int = {
    let ok = d != 0;
    let ok = ok && d != -1;
    if (ok) x / d else 0
}

def main(): Void = printLn(
    intToStr(loopCompoundCellGet32(2)) + ":"
    + intToStr(loopCompoundCellGet64(2)) + ":"
    + intToStr(loopCompoundCellSetTarget(2)) + ":"
    + intToStr(sameNameSubShadow()) + ":"
    + intToStr(renamedSubShadow()) + ":"
    + intToStr(sameNameBoolPredShadow(100, -4))
)
EOF

"$ABS_SIDRA_BIN" -O2 -e -o "$TMP_DIR/p84_facts_soundness_o2.ll" "$TMP_DIR/p84_facts_soundness.sdr"
verify_ir "$TMP_DIR/p84_facts_soundness_o2.ll"
link_ir -O2 "$TMP_DIR/p84_facts_soundness_o2.ll" "$TMP_DIR/p84_facts_soundness_o2$EXE_EXT"
"$ABS_SIDRA_BIN" -O0 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/p84_facts_soundness_o0$EXE_EXT" "$TMP_DIR/p84_facts_soundness.sdr"
OUT_FS_INTERP="$("$ABS_SIDRA_BIN" eval --no-project - < "$TMP_DIR/p84_facts_soundness.sdr")"
OUT_FS_O0="$("$TMP_DIR/p84_facts_soundness_o0$EXE_EXT")"
OUT_FS_O2="$("$TMP_DIR/p84_facts_soundness_o2$EXE_EXT")"
assert_eq "p84_facts_soundness_interp" "30:30:30:10:10:-25" "$OUT_FS_INTERP"
assert_eq "p84_facts_soundness_o0" "$OUT_FS_INTERP" "$OUT_FS_O0"
assert_eq "p84_facts_soundness_o2" "$OUT_FS_INTERP" "$OUT_FS_O2"

# ---------------------------------------------------------------------------
# 6. Track B Static Elimination: Affine/Reverse/Strided/2D BCE, Bounded arrayLen
#    !range, Relational Sub Div, Shift-Mask Elision, StrSlice & ClearSlot BCE
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/p84_static_elim_v2.sdr" << 'EOF'
use std.str.intToStr
use std.vec.{Vec, vecNew, vecPush, vecClear}

pub def windowSum(a: MutArray Int, base: Int, count: Int): Int =
    if (0 <= base && base <= arrayLen(a) && 0 <= count && count <= arrayLen(a) - base) {
        let acc = for (i = 0, acc = 0) {
            if (i < count) {
                let acc = acc + arrayGet(a, base + i);
                continue(i + 1, acc)
            } else acc
        };
        acc
    } else 0

pub def reverseSum(a: MutArray Int, n: Int): Int =
    if (0 <= n && n <= arrayLen(a)) {
        let acc = for (i = 0, acc = 0) {
            if (i < n) {
                let acc = acc + arrayGet(a, (n - 1) - i);
                continue(i + 1, acc)
            } else acc
        };
        acc
    } else 0

pub def strided4Sum(a: MutArray Int): Int = {
    let n = arrayLen(a) / 4;
    let acc = for (i = 0, acc = 0) {
        if (i < n) {
            let idx = i;
            let acc = acc + arrayGet(a, 4 * idx) + arrayGet(a, 4 * idx + 1) + arrayGet(a, 4 * idx + 2) + arrayGet(a, 4 * idx + 3);
            continue(idx + 1, acc)
        } else acc
    };
    acc
}

pub def grid2dSum(a: MutArray Int, rows: Int, cols: Int, stride: Int): Int =
    if (0 <= rows && 0 <= cols && stride > 0 && cols <= stride && rows <= arrayLen(a) / stride) {
        let acc = cell 0;
        for (i = 0) {
            if (i < rows) {
                let rowBase = i * stride;
                for (j = 0) {
                    if (j < cols) {
                        acc <- @acc + arrayGet(a, rowBase + j);
                        continue(j + 1)
                    }
                };
                continue(i + 1)
            }
        };
        @acc
    } else 0

pub def divRelSub(x: Int, lo: Int, hi: Int): Int =
    if (0 <= lo && lo < hi) x / (hi - lo) else 0

pub def shiftInRange64(x: Int, s: Int): Int =
    if (0 <= s && s < 64) x << s else 0

pub def sliceSafe(s: String, a: Int, b: Int): String =
    if (0 <= a && a <= b && b <= strLen(s)) strSlice(s, a, b) else ""

pub def freezeArr(a: MutArray Int): ImmArray Int = arrayFreeze(a)

def main(): Void = {
    let arr: MutArray Int = arrayNew(16, 0);
    for (k = 0) { if (k < 16) { arraySet(arr, k, k + 1); continue(k + 1) } };
    let v: Vec Int = vecNew();
    vecPush(v, 10);
    vecPush(v, 20);
    vecClear(v);
    let imm = freezeArr(arr);
    printLn(
        intToStr(windowSum(arr, 4, 8)) + ":"
        + intToStr(reverseSum(arr, 16)) + ":"
        + intToStr(strided4Sum(arr)) + ":"
        + intToStr(grid2dSum(arr, 4, 4, 4)) + ":"
        + intToStr(divRelSub(100, 10, 20)) + ":"
        + intToStr(shiftInRange64(1, 5)) + ":"
        + intToStr(strLen(sliceSafe("abcdef", 1, 4))) + ":"
        + intToStr(immArrayLen(imm))
    )
}
EOF
"$ABS_SIDRA_BIN" -O2 -e -o "$TMP_DIR/p84_static_elim_v2.ll" "$TMP_DIR/p84_static_elim_v2.sdr"
verify_ir "$TMP_DIR/p84_static_elim_v2.ll"
"$PYTHON" - "$TMP_DIR/p84_static_elim_v2.ll" << 'PYEOF'
import re, sys
txt = open(sys.argv[1]).read()
funcs = {}
for block in txt.split("\ndefine ")[1:]:
    hdr, body = block.split("\n", 1)
    nm = re.search(r'@"?([^\s"(]+)"?', hdr).group(1)
    if nm.startswith("__sdr_fn_"):
        nm = nm[len("__sdr_fn_"):]
    funcs[nm] = body.split("\n}", 1)[0]

for fn in ["windowSum", "reverseSum", "strided4Sum", "grid2dSum"]:
    assert fn in funcs, f"missing {fn}"
    assert "arr.oob_trap" not in funcs[fn], f"expected 0 arr.oob_trap in {fn}:\n{funcs[fn]}"
assert "div.zero" not in funcs["divRelSub"] and "div.ov" not in funcs["divRelSub"], f"expected 0 div traps in divRelSub:\n{funcs['divRelSub']}"
assert "and i64" not in funcs["shiftInRange64"], f"expected shift mask elided in shiftInRange64:\n{funcs['shiftInRange64']}"
assert "sl.oob" not in funcs["sliceSafe"], f"expected sl.oob elided in sliceSafe:\n{funcs['sliceSafe']}"
assert "arr.freeze_ov" not in funcs["freezeArr"], f"expected redundant freeze len check elided:\n{funcs['freezeArr']}"
PYEOF
link_ir -O2 "$TMP_DIR/p84_static_elim_v2.ll" "$TMP_DIR/p84_static_elim_v2$EXE_EXT"
OUT_SE_O2="$("$TMP_DIR/p84_static_elim_v2$EXE_EXT")"
OUT_SE_EVAL="$("$ABS_SIDRA_BIN" eval --no-project - < "$TMP_DIR/p84_static_elim_v2.sdr")"
assert_eq "p84_static_elim_v2_o2" "68:136:136:136:10:32:3:16" "$OUT_SE_O2"
assert_eq "p84_static_elim_v2_eval" "68:136:136:136:10:32:3:16" "$OUT_SE_EVAL"

# R1 P1-1 & P1-2 soundness regressions:
# - P1-1: symbolic window `i < x - base` (direct and `let d = x - base`) MUST keep `arr.oob_trap`
#   when `x` is not proven non-negative (preventing `Int.min - 1` wraparound), while eliding it
#   when `0 <= x <= arrayLen(a)`.
# - P1-2: `strSlice` MUST invalidate dependent facts on arg0/arg1 cell writes, while preserving
#   bounds elision across disjoint cell writes.
cat > "$TMP_DIR/p84_r1_soundness.sdr" << 'EOF'
use std.str.intToStr

pub def windowNegUnsafe(a: MutArray Int, x: Int, base: Int, i: Int): Int =
    if (0 <= base && base <= arrayLen(a) && x <= arrayLen(a) && 0 <= i && i < x - base)
        arrayGet(a, base + i)
    else 0

pub def windowLetNegUnsafe(a: MutArray Int, x: Int, base: Int, i: Int): Int = {
    let d = x - base;
    if (0 <= base && base <= arrayLen(a) && x <= arrayLen(a) && 0 <= i && i < d)
        arrayGet(a, base + i)
    else 0
}

pub def windowNonNegSafe(a: MutArray Int, x: Int, base: Int, i: Int): Int =
    if (0 <= base && base <= arrayLen(a) && 0 <= x && x <= arrayLen(a) && 0 <= i && i < x - base)
        arrayGet(a, base + i)
    else 0

pub def sliceArg0Write(s: String, n: Int, j: Int): String = {
    let i = cell j;
    if (@i >= 0 && @i <= 2) strSlice({ i <- n; s }, @i, 2) else ""
}

pub def sliceArg1Write(s: String, n: Int, j: Int): String = {
    let i = cell j;
    if (@i <= strLen(s)) strSlice(s, { i <- n; 0 }, @i) else ""
}

pub def sliceDisjointWrite(s: String, n: Int, j: Int): String = {
    let i = cell j;
    let other = cell 0;
    if (@i >= 0 && @i <= strLen(s)) strSlice(s, { other <- n; 0 }, @i) else ""
}

def main(): Void = {
    let a = arrayNew(4, 7);
    printLn(
        intToStr(windowNegUnsafe(a, 3, 1, 1)) + ":"
        + intToStr(windowLetNegUnsafe(a, 3, 1, 1)) + ":"
        + intToStr(windowNonNegSafe(a, 3, 1, 1)) + ":"
        + sliceArg0Write("abcd", 1, 0) + ":"
        + sliceArg1Write("abcd", 2, 1) + ":"
        + sliceDisjointWrite("abcd", 9, 2)
    )
}
EOF
"$ABS_SIDRA_BIN" -O2 -e -o "$TMP_DIR/p84_r1_soundness.ll" "$TMP_DIR/p84_r1_soundness.sdr"
verify_ir "$TMP_DIR/p84_r1_soundness.ll"
"$PYTHON" - "$TMP_DIR/p84_r1_soundness.ll" << 'PYEOF'
import re, sys
txt = open(sys.argv[1]).read()
funcs = {}
for block in txt.split("\ndefine ")[1:]:
    hdr, body = block.split("\n", 1)
    nm = re.search(r'@"?([^\s"(]+)"?', hdr).group(1)
    if nm.startswith("__sdr_fn_"):
        nm = nm[len("__sdr_fn_"):]
    funcs[nm] = body.split("\n}", 1)[0]

assert "arr.oob_trap" in funcs["windowNegUnsafe"], f"P1-1: windowNegUnsafe must retain arr.oob_trap:\n{funcs['windowNegUnsafe']}"
assert "arr.oob_trap" in funcs["windowLetNegUnsafe"], f"P1-1: windowLetNegUnsafe must retain arr.oob_trap:\n{funcs['windowLetNegUnsafe']}"
assert "arr.oob_trap" not in funcs["windowNonNegSafe"], f"P1-1: windowNonNegSafe should elide arr.oob_trap:\n{funcs['windowNonNegSafe']}"
assert "sl.oob" in funcs["sliceArg0Write"] and "icmp slt i64" in funcs["sliceArg0Write"], f"P1-2: sliceArg0Write must retain bounds checks:\n{funcs['sliceArg0Write']}"
assert "sl.oob" in funcs["sliceArg1Write"] and "icmp sgt i64" in funcs["sliceArg1Write"], f"P1-2: sliceArg1Write must retain end > len check:\n{funcs['sliceArg1Write']}"
assert "icmp sgt i64" not in funcs["sliceDisjointWrite"], f"P1-2: sliceDisjointWrite should elide end > len across disjoint cell write:\n{funcs['sliceDisjointWrite']}"
PYEOF
link_ir -O2 "$TMP_DIR/p84_r1_soundness.ll" "$TMP_DIR/p84_r1_soundness$EXE_EXT"
OUT_R1_O2="$("$TMP_DIR/p84_r1_soundness$EXE_EXT")"
OUT_R1_EVAL="$("$ABS_SIDRA_BIN" eval --no-project - < "$TMP_DIR/p84_r1_soundness.sdr")"
assert_eq "p84_r1_soundness_o2" "7:7:7:b:ab:ab" "$OUT_R1_O2"
assert_eq "p84_r1_soundness_eval" "7:7:7:b:ab:ab" "$OUT_R1_EVAL"

echo "All $PASS P8.4 refinement & contract propagation tests passed!"

#!/bin/sh
# PR C Lexical Zero-Overhead L2 Boundary (`boundary`/`exit`), Refutable `let ... else`,
# Lazy Null-Coalescing `??`, and `src/core/layout.sdr` Dogfood test suite:
# - All 4 backends / 7 configs (`eval`, Native `--dev`/`-O2`, JS `-O0`/`-O2`, WasmGC `-O0`/`-O2`):
#   * Tier A local `boundary`/`exit` (early exit, Void exit, non-tail eval order, nested, shadowing,
#     `while`/`for`/nested loop exits, `?` inside boundary, LIFO `defer`, 24-deep diamond DAG O(N)).
#   * Tier A LLVM IR zero-`$EffRes` / zero-`$EffSlot` proof (standalone, `--freestanding`, AND
#     dogfood `core.layout.validateTypeLayoutRec` / `validatePartialAdtLayout`).
#   * `sidra verify` proof on `verified def` using Tier A `boundary`/`exit` + `let ... else` + `??`
#     (guarded by `SIDRA_SKIP_VERIFY` and `command -v z3`).
#   * Tier B closure-capturing `boundary`/`exit` (`forEach`/`tryForEach`/`map`/`foldl`, polymorphic
#     multi-instantiation, recursive dynamic prompt isolation, mixed direct+closure exits, nested
#     Tier A/B + `State`/`Fail`, strict LIFO `defer` across closures).
#   * Compile-time escape rejection (return closure, store in `Cell`/`Vec`, strict pure callback,
#     outer `State`, `exit` escaping `defer`, unknown label, contract/verified guards).
#   * Refutable `let Pat = expr else { diverge }` (ctors, tuples, structs, literals, nested pats,
#     outer-var shadowing, all diverging forms, compile-time non-diverging rejection).
#   * Lazy right-associative `??` (short-circuit side-effect count, precedence vs `==`/`<`/`&&`/`+`/`::`,
#     diverging fallback, user-defined `Option`/`Result` shadowing, compile-time non-Option rejection).
#   * Contextual keyword compatibility (`boundary` and `exit` as variables/functions/params/fields/lambdas).
#   * 5 Compiler Invariants: order independence, diamond DAG, shadowing, `SIDRA_JOBS=1` vs `4` +
#     multi-module `.sdri` cache consistency, and cross-mode parity.
set -eu

SIDRA_TEST_PREFIX="sidra_lexical_boundary"
. "$(dirname "$0")/lib_test.sh"

# ============================================================================
# 1. Tier A: Local boundary/exit, nesting, shadowing, loops, non-tail, defer, `?`
# ============================================================================
# Migrated t01..t05 (all 5 modes) to tests/cases/migrated/lexical_boundary_let_else/

# ============================================================================
# 6. Tier A Zero-$EffRes / Zero-$EffSlot LLVM IR + --freestanding + Dogfood layout.sdr IR
# ============================================================================
cat > "$TMP_DIR/t06_freestanding_tier_a.sdr" << 'EOF'
pub def fsLookup(a: Option Int, b: Option Int, n: Int): Int = boundary done {
    let Some(x) = a else { exit done -1 };
    let y = b ?? exit done -2;
    for (i = 0) {
        if (i < n) {
            if (i == x) { exit done (i + y) };
            continue(i + 1)
        }
    };
    x + y
}
EOF
"$ABS_SIDRA_BIN" --freestanding --no-project --no-cache -e "$TMP_DIR/t06_freestanding_tier_a.sdr" -o "$TMP_DIR/t06_fs.ll"
"$PYTHON" - "$TMP_DIR/t06_fs.ll" << 'PY'
import sys
ll = open(sys.argv[1]).read()
assert "EffRes" not in ll, "Tier A freestanding IR unexpectedly contains EffRes"
assert "EffSlot" not in ll, "Tier A freestanding IR unexpectedly contains EffSlot"
assert "sdr_eff_" not in ll, "Tier A freestanding IR unexpectedly calls sdr_eff_*"
print("PASS [t06_freestanding_zero_effres_ir]")
PY
PASS=$((PASS + 1))

# Dogfood check: verify compiled `core.layout.validateTypeLayoutRec` has zero EffRes/EffSlot
LAYOUT_LL=""
if [ -n "${SIDRA_STAGE2_LL:-}" ] && [ -f "$SIDRA_STAGE2_LL" ]; then
    LAYOUT_LL="$SIDRA_STAGE2_LL"
elif [ "${SIDRA_REJECT_STALE_STAGE2_LL:-0}" != "1" ]; then
    if [ -f "build/stage3.ll" ] && [ ! "$ABS_SIDRA_BIN" -nt "build/stage3.ll" ]; then
        LAYOUT_LL="build/stage3.ll"
    elif [ -f "build/stage2.ll" ] && [ ! "$ABS_SIDRA_BIN" -nt "build/stage2.ll" ]; then
        LAYOUT_LL="build/stage2.ll"
    fi
fi
if [ -z "$LAYOUT_LL" ]; then
    LAYOUT_LL="$TMP_DIR/compiler_layout_check.ll"
    "$ABS_SIDRA_BIN" build -e -o "$LAYOUT_LL"
fi
"$PYTHON" - "$LAYOUT_LL" << 'PY'
import re, sys
ll = open(sys.argv[1]).read()
assert not re.search(r'^%[^=\n]*(EffRes|EffSlot)', ll, re.M), "Compiler IR unexpectedly defines EffRes/EffSlot type!"
m_str = re.search(r'(@[A-Za-z0-9_.$]+)\s*=\s*private[^\n]*Freestanding layout validation exceeded concrete expansion limit', ll)
assert m_str is not None, "Could not find validateTypeLayoutRec error string in compiler IR"
sym = m_str.group(1)
fn_matches = [m.group(0) for m in re.finditer(r'^define\b[^\n]*\{.*?\n\}', ll, re.S | re.M) if sym in m.group(0)]
assert len(fn_matches) >= 1, f"Could not find LLVM definition referencing {sym}"
for body in fn_matches:
    assert "EffRes" not in body, "validateTypeLayoutRec LLVM IR unexpectedly mentions EffRes!"
    assert "EffSlot" not in body, "validateTypeLayoutRec LLVM IR unexpectedly mentions EffSlot!"
    assert "sdr_eff_" not in body, "validateTypeLayoutRec LLVM IR unexpectedly calls sdr_eff_*!"
print("PASS [t06_layout_dogfood_zero_effres_ir]")
PY
PASS=$((PASS + 1))

# ============================================================================
# 7. `sidra verify` compatibility on Tier A `boundary`/`exit` + `let ... else` + `??`
# ============================================================================
# Migrated 13 neg_* cases to tests/cases/migrated/lexical_boundary_let_else/; share t07_verify_tier_a.sdr with compiletest (JSON schema check) while asserting text VERIFIED: + 3 proofs here
if [ "${SIDRA_SKIP_VERIFY:-0}" != "1" ] && command -v z3 >/dev/null 2>&1; then
    _LEX_MIG="$(cd "$(dirname "$0")" && pwd)/cases/migrated/lexical_boundary_let_else"
    vout="$("$ABS_SIDRA_BIN" verify --no-project --no-cache "$_LEX_MIG/t07_verify_tier_a.sdr")"
    if ! printf '%s\n' "$vout" | grep -q "VERIFIED:" || ! printf '%s\n' "$vout" | grep -qE '(^|[^0-9])3 obligations proved'; then
        echo "FAIL [t07_verify_tier_a]: expected VERIFIED with 3 obligations proved, got: $vout" >&2
        exit 1
    fi
    echo "PASS [t07_verify_tier_a]"
    PASS=$((PASS + 1))
else
    echo "SKIP [t07_verify_tier_a]: SIDRA_SKIP_VERIFY=1 or z3 not found"
fi

# ============================================================================
# 9. Invariant #4: Multi-module SIDRA_JOBS=1 vs SIDRA_JOBS=4 + .sdri cache consistency
# ============================================================================
PROJ="$TMP_DIR/proj_cache"
mkdir -p "$PROJ/src" "$TMP_DIR/cache1" "$TMP_DIR/cache4"
cat > "$PROJ/sidra.toml" << 'EOF'
[package]
name = "bnd_cache_test"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$PROJ/src/helper.sdr" << 'EOF'
use std.control.forEach

pub def tierAHelper(opt: Option Int): Int = boundary done {
    let Some(x) = opt else { exit done -5 };
    x * 3
}

pub def tierBHelper(xs: List Int): Int = boundary hit {
    forEach(xs, x -> if (x > 5) exit hit (x + 100));
    0
}
EOF
cat > "$PROJ/src/main.sdr" << 'EOF'
use helper.{tierAHelper, tierBHelper}
use std.str.intToStr

def main(): Void = {
    let a = tierAHelper(Some(4)) + tierAHelper(None);
    let b = tierBHelper([1, 2, 9]) + (None ?? 10);
    printLn(intToStr(a) + ":" + intToStr(b))
}
EOF

# Cold & warm check + build under SIDRA_JOBS=1 vs SIDRA_JOBS=4
(cd "$PROJ" && SIDRA_JOBS=1 SIDRA_CACHE_DIR="$TMP_DIR/cache1" "$ABS_SIDRA_BIN" check >/dev/null)
(cd "$PROJ" && SIDRA_JOBS=1 SIDRA_CACHE_DIR="$TMP_DIR/cache1" "$ABS_SIDRA_BIN" check >/dev/null)
(cd "$PROJ" && SIDRA_JOBS=1 SIDRA_CACHE_DIR="$TMP_DIR/cache1" "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/proj_j1$EXE_EXT")
out1="$("$TMP_DIR/proj_j1$EXE_EXT")"
assert_eq "t09_jobs1_out" "7:119" "$out1"

(cd "$PROJ" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$TMP_DIR/cache4" "$ABS_SIDRA_BIN" check >/dev/null)
(cd "$PROJ" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$TMP_DIR/cache4" "$ABS_SIDRA_BIN" check >/dev/null)
(cd "$PROJ" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$TMP_DIR/cache4" "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/proj_j4$EXE_EXT")
out4="$("$TMP_DIR/proj_j4$EXE_EXT")"
assert_eq "t09_jobs4_out" "7:119" "$out4"

# ============================================================================
# 10. R2 Regressions: Hygiene/Shadowing, Void Loop Exit Side Effects, Loop Non-Tail Defer,
#     Outer-in-Inner Tier B Nesting, and O(N) Linear Guarded Match IR
# ============================================================================
# Migrated t10_r2_regressions (all 5 modes) to tests/cases/migrated/lexical_boundary_let_else/

# P1-5 Linearity check: 10-arm guarded match with exit must stay O(N) in dev LLVM IR (zero EffRes/EffSlot)
cat > "$TMP_DIR/t10_guard10_linear.sdr" << 'EOF'
pub def probeGuard10(x: Int, b: Bool): Int = boundary done {
    match x {
        0 if (if (b) exit done 3 else false) -> 0,
        1 if (if (b) exit done 4 else false) -> 1,
        2 if (if (b) exit done 5 else false) -> 2,
        3 if (if (b) exit done 6 else false) -> 3,
        4 if (if (b) exit done 7 else false) -> 4,
        5 if (if (b) exit done 8 else false) -> 5,
        6 if (if (b) exit done 9 else false) -> 6,
        7 if (if (b) exit done 10 else false) -> 7,
        8 if (if (b) exit done 11 else false) -> 8,
        9 if (if (b) exit done 12 else false) -> 9,
        _ -> 42,
    }
}
EOF
"$ABS_SIDRA_BIN" build -c -e --dev --no-project --no-cache "$TMP_DIR/t10_guard10_linear.sdr" -o "$TMP_DIR/t10_guard10.ll"
"$PYTHON" - "$TMP_DIR/t10_guard10.ll" << 'PY'
import re, sys
ll = open(sys.argv[1]).read()
fns = [m.group(0) for m in re.finditer(r'^define [^\n]*probeGuard10[^\n]*\{.*?^\}', ll, re.M | re.S)]
assert len(fns) >= 1, "Could not find probeGuard10 definition in dev LLVM IR"
lines = sum(len(fn.splitlines()) for fn in fns)
assert lines < 1000, f"probeGuard10 dev LLVM IR blew up non-linearly: {lines} lines (expected < 1000)"
for fn in fns:
    assert "EffRes" not in fn, "probeGuard10 IR unexpectedly contains EffRes"
    assert "EffSlot" not in fn, "probeGuard10 IR unexpectedly contains EffSlot"
    assert "sdr_eff_" not in fn, "probeGuard10 IR unexpectedly calls sdr_eff_*"
print(f"PASS [t10_guard10_linear_ir]: {lines} lines (O(N), zero EffRes/EffSlot)")
PY
PASS=$((PASS + 1))

echo "PASS [lexical_boundary_let_else]: all $PASS checks passed!"

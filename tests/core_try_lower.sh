#!/bin/sh
# Typed `ExTry` Inference & Core Tier-A Boundary `?` Lowering Test Suite
# Covers:
# 1. Effect operation guard boundaries (direct `?` rejected; ordinary guard + nested lambda `?` accepted).
# 2. Rule 1 `?` across `ExHandle` / Tier B `boundary` rejected with 1D diagnostic guiding to
#    Direct-Style `/ Fail E` / `/ Missing`; Rule 1 `?` outside `ExHandle` passes all backends.
# 3. Linear O(n) consecutive refutable `?`-guard lowering (ordinary 8-arm, `for`+`break` 8-arm,
#    `for`+`continue` 8-arm, pattern-binding 8-arm: exact Core match & `g` reference counts).
# 4. Typed `ExTry` semantics: multi-hop type aliases, `std.convert.From`, `ExFor.annot` preservation,
#    single-pass script mode, `defer`/contract/`assert`/`assume` boundaries, `sidra verify` parity.
# 5. Multi-module `SIDRA_JOBS=1` vs `SIDRA_JOBS=4` and `.sdri` incremental cache hit consistency.

set -eu

CC="${CC:-clang}"
SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
case "$SIDRA_BIN" in /*) ;; *) SIDRA_BIN="$(pwd)/$SIDRA_BIN" ;; esac
case "$SIDRA_RUNTIME" in /*) ;; *) SIDRA_RUNTIME="$(pwd)/$SIDRA_RUNTIME" ;; esac
EXE_EXT="${EXE_EXT:-}"
PYTHON="${PYTHON:-python3}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_core_try_lower.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

PASS=0

assert_eq() {
    label="$1"
    expected="$2"
    actual="$3"
    if [ "$expected" != "$actual" ]; then
        echo "FAIL [$label]: expected '$expected', got '$actual'" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
}

assert_contains() {
    label="$1"
    needle="$2"
    haystack="$3"
    case "$haystack" in
        *"$needle"*) PASS=$((PASS + 1)) ;;
        *)
            echo "FAIL [$label]: expected output to contain '$needle', got:" >&2
            echo "$haystack" >&2
            exit 1
            ;;
    esac
}

run_all_backends() {
    name="$1"
    src="$2"
    expected="$3"

    # 1. check
    "$SIDRA_BIN" check --no-project --no-cache "$src" >/dev/null
    PASS=$((PASS + 1))

    # 2. eval
    out_eval="$("$SIDRA_BIN" eval --no-project - < "$src")"
    assert_eq "${name}_eval" "$expected" "$out_eval"

    # 3. native -O2
    "$SIDRA_BIN" -O2 --no-project --runtime "$SIDRA_RUNTIME" "$src" -o "$TMP_DIR/${name}_o2$EXE_EXT"
    out_o2="$("$TMP_DIR/${name}_o2$EXE_EXT")"
    assert_eq "${name}_native_o2" "$expected" "$out_o2"

    # 4. native --dev
    "$SIDRA_BIN" --dev --no-project --runtime "$SIDRA_RUNTIME" "$src" -o "$TMP_DIR/${name}_dev$EXE_EXT"
    out_dev="$("$TMP_DIR/${name}_dev$EXE_EXT")"
    assert_eq "${name}_native_dev" "$expected" "$out_dev"

    # 5. JS & WasmGC (when node is available)
    if command -v node >/dev/null 2>&1; then
        "$SIDRA_BIN" --no-project --target js "$src" -o "$TMP_DIR/${name}.mjs"
        out_js="$(node "$TMP_DIR/${name}.mjs")"
        assert_eq "${name}_js" "$expected" "$out_js"

        "$SIDRA_BIN" --no-project --target wasm-gc "$src" -o "$TMP_DIR/${name}_wgc.wasm"
        out_wgc="$(node "$TMP_DIR/${name}_wgc.mjs")"
        assert_eq "${name}_wasmgc" "$expected" "$out_wgc"
    fi
}


assert_reject_try_barrier() {
    name="$1"
    src="$2"
    needle="$3"
    loc="${4:-}"

    set +e
    chk_out="$("$SIDRA_BIN" check --no-project --no-cache "$src" 2>&1)"
    chk_rc=$?
    bld_out="$("$SIDRA_BIN" -O2 --no-project --no-cache --runtime "$SIDRA_RUNTIME" "$src" -o "$TMP_DIR/${name}_bad$EXE_EXT" 2>&1)"
    bld_rc=$?
    evl_out="$("$SIDRA_BIN" eval --no-project --no-cache - < "$src" 2>&1)"
    evl_rc=$?
    vfy_out="$("$SIDRA_BIN" verify --no-project --no-cache "$src" 2>&1)"
    vfy_rc=$?
    set -e

    if [ "$chk_rc" -ne 1 ] || [ "$bld_rc" -ne 1 ] || [ "$evl_rc" -ne 1 ] || [ "$vfy_rc" -ne 1 ]; then
        echo "FAIL [${name}_rc]: expected rc=1 across check/build/eval/verify, got $chk_rc/$bld_rc/$evl_rc/$vfy_rc" >&2
        exit 1
    fi
    for mode in check build eval verify; do
        case "$mode" in
            check) out="$chk_out" ;;
            build) out="$bld_out" ;;
            eval) out="$evl_out" ;;
            verify) out="$vfy_out" ;;
        esac
        assert_contains "${name}_${mode}_kind" "error[control-flow]" "$out"
        assert_contains "${name}_${mode}_msg" "$needle" "$out"
        assert_contains "${name}_${mode}_hint" "hint:" "$out"
        assert_contains "${name}_${mode}_ds" "Direct-Style '/ Fail E' or '/ Missing'" "$out"
        if [ -n "$loc" ]; then
            assert_contains "${name}_${mode}_loc" "$loc" "$out"
        fi
    done
}

echo "--- [core_try_lower] 1. Effect operation guard boundaries ---"

# 1a. Direct `?` in effect operation guard (mixed implicit/explicit arm) rejected
# 1a. Migrated check-fail + build-fail (-O2) to tests/cases/migrated/core_try_lower/; keep eval + verify parity here
_CTL_MIG="$(cd "$(dirname "$0")" && pwd)/cases/migrated/core_try_lower"
assert_reject_eval_and_verify() {
    name="$1"
    src="$2"
    needle="$3"
    set +e
    evl_out="$("$SIDRA_BIN" eval --no-project - < "$src" 2>&1)"
    evl_rc=$?
    vfy_out="$("$SIDRA_BIN" verify --no-project "$src" 2>&1)"
    vfy_rc=$?
    set -e
    if [ "$evl_rc" -eq 0 ]; then
        echo "FAIL [${name}_eval_reject]: expected sidra eval to fail, but it succeeded" >&2
        exit 1
    fi
    if [ "$vfy_rc" -eq 0 ]; then
        echo "FAIL [${name}_verify_reject]: expected sidra verify to fail, but it succeeded" >&2
        exit 1
    fi
    assert_contains "${name}_eval_msg" "$needle" "$evl_out"
    assert_contains "${name}_verify_msg" "$needle" "$vfy_out"
}
# t1a eval-fail migrated to tests/cases/migrated/core_try_lower/; keep verify parity
set +e; _t1a_vo="$("$SIDRA_BIN" verify --no-project "$_CTL_MIG/t1a_eff_guard_try_check.sdr" 2>&1)"; _t1a_vr=$?; set -e
[ "$_t1a_vr" -ne 0 ] || { echo "FAIL [t1a_eff_guard_try_verify_reject]" >&2; exit 1; }
assert_contains "t1a_eff_guard_try_verify_msg" "operation guard" "$_t1a_vo"

# Migrated t1b_eff_guard_reify_and_nested_lam_ok (all 5 modes) to tests/cases/migrated/core_try_lower/

echo "--- [core_try_lower] 2. Rule 1 '?' across ExHandle rejection & Direct-Style reify parity ---"

# Migrated check-fail + build-fail (-O2) to tests/cases/migrated/core_try_lower/; keep full eval/verify & 4-mode barrier assertions here
# t2a-f eval-fail legs migrated to tests/cases/migrated/core_try_lower/; keep verify parity
for _vp in "t2a_rule1_nontail_handle_opt:cannot propagate across a 'match ... effect' handler" \
           "t2b_rule1_nontail_handle_res:cannot propagate across a 'match ... effect' handler" \
           "t2c_rule1_tail_handle_scrut:cannot propagate across a 'match ... effect' handler" \
           "t2d_rule1_handle_val_arm:cannot propagate across a 'match ... effect' handler" \
           "t2e_rule1_handle_eff_arm:cannot propagate across a 'match ... effect' handler" \
           "t2f_rule1_tier_b_boundary:closure-capturing 'boundary'"; do
    _vs="${_vp%%:*}"; _vn="${_vp#*:}"
    set +e; _vo="$("$SIDRA_BIN" verify --no-project "$_CTL_MIG/${_vs}_check.sdr" 2>&1)"; _vr=$?; set -e
    [ "$_vr" -ne 0 ] || { echo "FAIL [${_vs}_verify]" >&2; exit 1; }
    assert_contains "${_vs}_verify_msg" "$_vn" "$_vo"
    if [ "$_vs" = "t2a_rule1_nontail_handle_opt" ] || [ "$_vs" = "t2f_rule1_tier_b_boundary" ]; then
        assert_contains "${_vs}_verify_hint" "Direct-Style '/ Fail E' or '/ Missing'" "$_vo"
    fi
done
assert_reject_try_barrier "t2g_order_indep_a" "$_CTL_MIG/t2g_order_indep_a.sdr" "cannot propagate across a 'match ... effect' handler"
assert_reject_try_barrier "t2g_order_indep_b" "$_CTL_MIG/t2g_order_indep_b.sdr" "cannot propagate across a 'match ... effect' handler"
assert_reject_try_barrier "t2g2_after_exit_handle" "$_CTL_MIG/t2g2_after_exit_handle.sdr" "cannot propagate across a 'match ... effect' handler" ":13:23:"
assert_reject_try_barrier "t2g2_if_true_exit_handle" "$_CTL_MIG/t2g2_if_true_exit_handle.sdr" "cannot propagate across a 'match ... effect' handler" ":13:23:"
assert_reject_try_barrier "t2g2_ctrl_handle" "$_CTL_MIG/t2g2_ctrl_handle.sdr" "cannot propagate across a 'match ... effect' handler" ":12:23:"
assert_reject_try_barrier "t2g2_after_exit_tier_b" "$_CTL_MIG/t2g2_after_exit_tier_b.sdr" "closure-capturing 'boundary'" ":15:7:"
assert_reject_try_barrier "t2g2_if_true_exit_tier_b" "$_CTL_MIG/t2g2_if_true_exit_tier_b.sdr" "closure-capturing 'boundary'" ":15:7:"
assert_reject_try_barrier "t2g2_ctrl_tier_b" "$_CTL_MIG/t2g2_ctrl_tier_b.sdr" "closure-capturing 'boundary'" ":14:7:"
assert_reject_try_barrier "t2g2_after_exit_nested_lam" "$_CTL_MIG/t2g2_after_exit_nested_lam.sdr" "cannot propagate across a 'match ... effect' handler" ":12:48:"

# 2h. (Removed `reify { ... }` crossing `ExHandle` in Wave C1a)

# Migrated t2i, t2j, t2k, t3a-c (all backends & --contracts modes) to tests/cases/migrated/core_try_lower/

# Linearity assertion on minimal 8-arm functions (ordinary, for+break, for+continue) via `--dev --dump-core -e`
cat > "$TMP_DIR/probe_ord8.sdr" << 'EOF'
def f(v: Option Int, g: Option Bool): Option Int = match v {
    None -> Some(0),
    Some(x) if (g? && x == 0) -> Some(0),
    Some(x) if (g? && x == 1) -> Some(1),
    Some(x) if (g? && x == 2) -> Some(2),
    Some(x) if (g? && x == 3) -> Some(3),
    Some(x) if (g? && x == 4) -> Some(4),
    Some(x) if (g? && x == 5) -> Some(5),
    Some(x) if (g? && x == 6) -> Some(6),
    Some(x) if (g? && x == 7) -> Some(7),
    Some(x) -> Some(x),
}
def main(): Void = { let _ = f(Some(0), Some(false)); () }
EOF
cat > "$TMP_DIR/probe_brk8.sdr" << 'EOF'
def f(g: Option Bool): Option Int = {
    for i in [8] {
        match i {
            0 if (g?) -> (),
            1 if (g?) -> (),
            2 if (g?) -> (),
            3 if (g?) -> (),
            4 if (g?) -> (),
            5 if (g?) -> (),
            6 if (g?) -> (),
            7 if (g?) -> (),
            _ -> break,
        }
    };
    Some(0)
}
def main(): Void = { let _ = f(Some(false)); () }
EOF
cat > "$TMP_DIR/probe_cnt8.sdr" << 'EOF'
def f(g: Option Bool): Option Int = {
    for i in [8] {
        match i {
            0 if (g?) -> (),
            1 if (g?) -> (),
            2 if (g?) -> (),
            3 if (g?) -> (),
            4 if (g?) -> (),
            5 if (g?) -> (),
            6 if (g?) -> (),
            7 if (g?) -> (),
            _ -> continue,
        }
    };
    Some(0)
}
def main(): Void = { let _ = f(Some(false)); () }
EOF

"$SIDRA_BIN" --dev --no-project --dump-core "$TMP_DIR/probe_ord8.sdrcore" -e "$TMP_DIR/probe_ord8.sdr" -o "$TMP_DIR/probe_ord8.ll"
"$SIDRA_BIN" --dev --no-project --dump-core "$TMP_DIR/probe_brk8.sdrcore" -e "$TMP_DIR/probe_brk8.sdr" -o "$TMP_DIR/probe_brk8.ll"
"$SIDRA_BIN" --dev --no-project --dump-core "$TMP_DIR/probe_cnt8.sdrcore" -e "$TMP_DIR/probe_cnt8.sdr" -o "$TMP_DIR/probe_cnt8.ll"

"$PYTHON" - "$TMP_DIR/probe_ord8.sdrcore" "$TMP_DIR/probe_brk8.sdrcore" "$TMP_DIR/probe_cnt8.sdrcore" << 'PY'
import re, sys

for path in sys.argv[1:]:
    txt = open(path).read()
    matches = len(re.findall(r'\(match\b', txt))
    g_refs = len(re.findall(r'\(var "g"\)', txt))
    print(f"  [linear-core] {path.split('/')[-1]}: match={matches}, g_refs={g_refs}, bytes={len(txt)}")
    assert g_refs == 8, f"{path}: expected exactly 8 (var \"g\") refs (linear), got {g_refs}"
    assert matches <= 40, f"{path}: expected linear match count <= 40, got {matches}"
PY
PASS=$((PASS + 1))

# Migrated t3d, t4a, t4b_script_opt/res, t4c_defer_nested_lam_ok (+ eval-fail legs for t4b/t4c) to tests/cases/migrated/core_try_lower/
for _vp in "t4b_script_mismatch:cannot return Option" "t4c_defer_try_bad:defer" "t4c_assert_try_bad:assert" "t4c_contract_try_bad:contract"; do
    _vs="${_vp%%:*}"; _vn="${_vp#*:}"
    set +e; _vo="$("$SIDRA_BIN" verify --no-project "$_CTL_MIG/${_vs}_check.sdr" 2>&1)"; _vr=$?; set -e
    [ "$_vr" -ne 0 ] || { echo "FAIL [${_vs}_verify]" >&2; exit 1; }
    assert_contains "${_vs}_verify_msg" "$_vn" "$_vo"
    if [ "$_vs" = "t2a_rule1_nontail_handle_opt" ] || [ "$_vs" = "t2f_rule1_tier_b_boundary" ]; then
        assert_contains "${_vs}_verify_hint" "Direct-Style '/ Fail E' or '/ Missing'" "$_vo"
    fi
done

# Standalone check + verify-ok migrated to tests/cases/migrated/core_try_lower/; keep exact VERIFIED: check + freestanding ir check here
if command -v z3 >/dev/null 2>&1; then
    ver_out="$("$SIDRA_BIN" verify --no-project "$_CTL_MIG/t4d_verify_try.sdr" 2>&1)"
    assert_contains "t4d_verify_try" "VERIFIED:" "$ver_out"
    echo "  [verify-z3] t4d_verify_try verified via Z3"
else
    echo "  [verify-z3] skipped (z3 not on PATH)"
fi

# Migrated t4f & t4g (all backends + -O0 js/wasmgc) to tests/cases/migrated/core_try_lower/

echo "--- [core_try_lower] 5. Concurrency (JOBS=1 vs JOBS=4) & .sdri cache consistency ---"

PROJ_DIR="$TMP_DIR/proj_sdri"
mkdir -p "$PROJ_DIR/src"
cat > "$PROJ_DIR/sidra.toml" << 'EOF'
[package]
name = "try_cache_proj"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$PROJ_DIR/src/types.sdr" << 'EOF'
pub data LowErr(Int)
pub data HighErr(Int)
pub type HighRes a = Result a HighErr
instance From LowErr HighErr {
    def from(e: LowErr): HighErr = match e { LowErr(n) -> HighErr(n + 50) }
}
pub def parseLow(n: Int): Result Int LowErr = if (n < 0) Err(LowErr(-n)) else Ok(n * 2)
pub def stateSum(xs: List Int): HighRes Int =
    for (rest = xs, total: Int = 0) {
        match rest {
            Nil -> Ok(total),
            Cons(x, tail) -> continue(tail, total + parseLow(x)?),
        }
    }
EOF
cat > "$PROJ_DIR/src/main.sdr" << 'EOF'
use std.str.intToStr
use types.{HighRes, HighErr, parseLow, stateSum}

def compute(xs: List Int): HighRes Int = {
    let acc = cell 0;
    for x in xs {
        acc <- @acc + parseLow(x)?
    };
    Ok(@acc + stateSum([])?)
}

def main(): Void = match compute([1, 2, 3, 4]) {
    Ok(v) -> printLn(intToStr(v)),
    Err(HighErr(e)) -> printLn("E:" + intToStr(e)),
}
EOF

CACHE_DIR="$TMP_DIR/cache"
mkdir -p "$CACHE_DIR"

j1_out="$(cd "$PROJ_DIR" && SIDRA_JOBS=1 SIDRA_CACHE_DIR="$CACHE_DIR/j1" "$SIDRA_BIN" run --no-cache --runtime "$SIDRA_RUNTIME")"
j4_out="$(cd "$PROJ_DIR" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$CACHE_DIR/j4" "$SIDRA_BIN" run --no-cache --runtime "$SIDRA_RUNTIME")"
assert_eq "t5_jobs_1_vs_4" "$j1_out" "$j4_out"
assert_eq "t5_jobs_val" "20" "$j1_out"

c1="$(cd "$PROJ_DIR" && SIDRA_CACHE_DIR="$CACHE_DIR/sdri" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" check 2>&1)"
assert_contains "t5_sdri_cold" "check=miss" "$c1"

c2="$(cd "$PROJ_DIR" && SIDRA_CACHE_DIR="$CACHE_DIR/sdri" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" check 2>&1)"
assert_contains "t5_sdri_warm" "check=hit" "$c2"

# Edit only main.sdr so `types.sdr` hits `.sdri` cache while `main.sdr` is dirty
cat > "$PROJ_DIR/src/main.sdr" << 'EOF'
use std.str.intToStr
use types.{HighRes, HighErr, parseLow, stateSum}

def compute(xs: List Int): HighRes Int = {
    let acc = cell 0;
    for x in xs {
        acc <- @acc + parseLow(x)?
    };
    Ok(@acc + stateSum([1, 3])?)
}

def main(): Void = match compute([1, 2, 3, 4]) {
    Ok(v) -> printLn(intToStr(v)),
    Err(HighErr(e)) -> printLn("E:" + intToStr(e)),
}
EOF

c3="$(cd "$PROJ_DIR" && SIDRA_CACHE_DIR="$CACHE_DIR/sdri" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" check 2>&1)"
assert_contains "t5_sdri_inc" "check=sdri_hit" "$c3"
assert_contains "t5_sdri_dirty1" "dirty_mods=1" "$c3"

(cd "$PROJ_DIR" && SIDRA_CACHE_DIR="$CACHE_DIR/sdri" "$SIDRA_BIN" build --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/proj_bin$EXE_EXT")
assert_eq "t5_sdri_native" "28" "$("$TMP_DIR/proj_bin$EXE_EXT")"

echo "All $PASS core_try_lower assertions passed!"

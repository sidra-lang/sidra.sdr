#!/bin/sh
# Wave B (purity SSOT + resumeWith split) regression suite:
# - Single-source-of-truth `builtins.primEffectsOf` purity table (contracts, SMT, pure LICM, codegen)
#   and `NoScoped` doc/comment cleanup.
# - `resume(v)` (1-arg implicit) vs `resumeWith(k, v)` (2-arg first-class) split with zero shadowing.
# - Multi-module `.sdri` `SIDRA_CACHE_STATS=1` warm hit + edit invalidation + `SIDRA_JOBS=1/4` parity.
set -eu

SIDRA_TEST_PREFIX="sidra_core_try_purity_resume"
. "$(dirname "$0")/lib_test.sh"

run_all_modes() {
    prefix="$1"
    src="$2"
    expected="$3"

    out_eval="$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$src")"
    assert_eq "${prefix}_eval" "$expected" "$out_eval"

    "$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 "$src" -o "$TMP_DIR/${prefix}_o2$EXE_EXT"
    assert_eq "${prefix}_native_o2" "$expected" "$("$TMP_DIR/${prefix}_o2$EXE_EXT")"

    "$ABS_SIDRA_BIN" build --no-project --no-cache --dev --runtime "$SIDRA_RUNTIME" "$src" -o "$TMP_DIR/${prefix}_dev$EXE_EXT"
    assert_eq "${prefix}_native_dev" "$expected" "$("$TMP_DIR/${prefix}_dev$EXE_EXT")"

    if command -v node >/dev/null 2>&1; then
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js "$src" -o "$TMP_DIR/${prefix}.mjs"
        assert_eq "${prefix}_js" "$expected" "$(node "$TMP_DIR/${prefix}.mjs")"

        "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc "$src" -o "$TMP_DIR/${prefix}_wgc.wasm"
        assert_eq "${prefix}_wasmgc" "$expected" "$(node "$TMP_DIR/${prefix}_wgc.mjs")"
    fi
}

check_neg() {
    name="$1"
    pat="$2"
    src="$3"
    f="$TMP_DIR/${name}.sdr"
    printf '%s\n' "$src" > "$f"
    set +e
    out="$("$ABS_SIDRA_BIN" check --no-project --no-cache "$f" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -Eq "$pat"; then
        echo "FAIL [$name]: expected error matching '$pat', got rc=$rc out='$out'" >&2
        exit 1
    fi
    echo "PASS [$name]"
}

# ============================================================================
# 1. `resume(v)` vs `resumeWith(k, v)` split & non-shadowing
# ============================================================================
cat > "$TMP_DIR/t04_resume_split.sdr" << 'EOF'
use std.str.intToStr
effect Outer { def out(x: Int): Int }
effect Inner { def inn(y: Int): Int }

// Explicit `, k` outer arm + implicit inner `resume(v)` arm calling BOTH `resume(v)` and `resumeWith(k, ...)`
def nestedNoShadow(): Int =
    match Outer.out(10) + 1 {
        v -> v,
        effect Outer.out(x), k ->
            match Inner.inn(x) {
                w -> resumeWith(k, w),
                effect Inner.inn(y) -> resume(y * 3),
            },
    }

// Direct invocation of outer `resumeWith(k, ...)` inside an implicit inner arm (proves `resume` never shadows `resumeWith`!)
def innerArmCallsOuterResumeWith(): Int =
    match Outer.out(5) + 2 {
        v -> v,
        effect Outer.out(x), k ->
            match Inner.inn(x) {
                w -> w,
                effect Inner.inn(y) -> {
                    let fromOuter = resumeWith(k, y + 10);
                    resume(fromOuter * 2)
                },
            },
    }

// First-class `let f = resumeWith` alias
def firstClassAlias(): Int =
    match Outer.out(4) {
        v -> v,
        effect Outer.out(x), k -> {
            let f = resumeWith;
            f(k, x + 100)
        },
    }

// User shadowing of `resumeWith` in an unrelated function
def shadowResumeWith(): Int = {
    let resumeWith = (a: Int, b: Int) -> a * 10 + b;
    resumeWith(4, 2)
}

def main(): Void =
    printLn(
        intToStr(nestedNoShadow())
        + "|" + intToStr(innerArmCallsOuterResumeWith())
        + "|" + intToStr(firstClassAlias())
        + "|" + intToStr(shadowResumeWith())
    )
EOF
run_all_modes "t04_resume_split" "$TMP_DIR/t04_resume_split.sdr" "31|34|104|42"

check_neg "t04_neg_2arg_resume_in_explicit_k" "undefined name .resume." '
effect Ask { def ask(): Int }
def f(): Int = match Ask.ask() { effect Ask.ask(), k -> resume(k, 1) }
'

check_neg "t04_neg_2arg_resume_top" "undefined name .resume." '
def f(k: Resume Int Int {}): Int = resume(k, 1)
'

check_neg "t04_neg_2arg_resume_in_implicit_arm" "argument|arity|expects 1|expected 1" '
effect Ask { def ask(): Int }
def f(): Int = match Ask.ask() { effect Ask.ask() -> resume(1, 2) }
'

# ============================================================================
# 2. Unified `builtins.primEffectsOf` purity SSOT (contracts & pure LICM)
# ============================================================================
check_neg "t05_neg_resumeWith_in_contract" "impure|pure|contract|effect" '
def bad(k: Resume Int Int {}): Int
    requires resumeWith(k, 1) > 0
= 1
'

check_neg "t05_neg_discontinue_in_contract" "impure|pure|contract|effect" '
def bad(k: Resume Int Int {}): Int
    requires { discontinue(k); true }
= 1
'

check_neg "t05_neg_print_in_contract" "impure|pure|contract|effect" '
def bad(x: Int): Int
    requires { printLn("side"); x > 0 }
= x
'

cat > "$TMP_DIR/t05_pure_contract_and_licm.sdr" << 'EOF'
use std.str.intToStr

def sumScaled(s: String, n: Int): Int
    requires strLen(s) > 0 && n >= 0
    ensures r -> r >= 0
= {
    let acc = for (i = 0, acc = 0) {
        if (i < n) {
            let acc = acc + strLen(s);
            continue(i + 1, acc)
        } else acc
    };
    acc
}

def main(): Void = printLn(intToStr(sumScaled("hello", 6)))
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --contracts=check --runtime "$SIDRA_RUNTIME" -O2 "$TMP_DIR/t05_pure_contract_and_licm.sdr" -o "$TMP_DIR/t05_pure_contract_o2$EXE_EXT"
assert_eq "t05_pure_contract_and_licm" "30" "$("$TMP_DIR/t05_pure_contract_o2$EXE_EXT")"
echo "PASS [t05_pure_contract_and_licm]"

# ============================================================================
# 3. Real multi-module `.sdri` cache hit + edit invalidation + `SIDRA_JOBS` parity
# ============================================================================
mkdir -p "$TMP_DIR/sdri_pkg/src"
cat > "$TMP_DIR/sdri_pkg/sidra.toml" << 'EOF'
[package]
name = "sdri_purity_resume_pkg"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TMP_DIR/sdri_pkg/src/helper.sdr" << 'EOF'
pub effect Ask { def ask(): Int }

pub def compute(x: Int, useTen: Bool): Int = {
    let n = match Ask.ask() + x {
        effect Ask.ask(), k -> {
            let saved = k;
            let f = resumeWith;
            if (useTen) f(saved, 10) else f(saved, 20)
        },
    };
    n + 1
}
EOF
cat > "$TMP_DIR/sdri_pkg/src/main.sdr" << 'EOF'
use std.str.intToStr
use helper.compute

def main(): Void = printLn(intToStr(compute(5, true)))
EOF
SDRI_CACHE="$TMP_DIR/sdri_cache"
J1_OUT="$(cd "$TMP_DIR/sdri_pkg" && SIDRA_JOBS=1 "$ABS_SIDRA_BIN" check --no-cache 2>&1)"
J4_OUT="$(cd "$TMP_DIR/sdri_pkg" && SIDRA_JOBS=4 "$ABS_SIDRA_BIN" check --no-cache 2>&1)"
assert_eq "t06_jobs_determinism" "$J1_OUT" "$J4_OUT"

C_MISS="$(cd "$TMP_DIR/sdri_pkg" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$SDRI_CACHE" SIDRA_JOBS=4 "$ABS_SIDRA_BIN" check 2>&1)"
C_HIT="$(cd "$TMP_DIR/sdri_pkg" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$SDRI_CACHE" SIDRA_JOBS=4 "$ABS_SIDRA_BIN" check 2>&1)"
if ! printf '%s\n' "$C_MISS" | grep -Fq "check=miss" || ! printf '%s\n' "$C_HIT" | grep -Fq "check=hit"; then
    echo "FAIL [t06_sdri_warm_hit]: expected check=miss then check=hit (miss=$C_MISS, hit=$C_HIT)" >&2
    exit 1
fi
cat > "$TMP_DIR/sdri_pkg/src/main.sdr" << 'EOF'
use std.str.intToStr
use helper.compute

def main(): Void = printLn(intToStr(compute(7, false)))
EOF
C_SDRI="$(cd "$TMP_DIR/sdri_pkg" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$SDRI_CACHE" SIDRA_JOBS=4 "$ABS_SIDRA_BIN" check 2>&1)"
if ! printf '%s\n' "$C_SDRI" | grep -Fq "check=sdri_hit"; then
    echo "FAIL [t06_sdri_invalidation]: expected check=sdri_hit after editing main.sdr while helper.sdr stayed cached (out=$C_SDRI)" >&2
    exit 1
fi
(cd "$TMP_DIR/sdri_pkg" && SIDRA_CACHE_DIR="$SDRI_CACHE" "$ABS_SIDRA_BIN" build --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/sdri_pkg_nat$EXE_EXT")
assert_eq "t06_sdri_build_run" "28" "$("$TMP_DIR/sdri_pkg_nat$EXE_EXT")"
echo "PASS [t06_sdri_cache_hit_and_invalidation]"

echo "PASS [core_try_purity_resume]: all purity SSOT & resumeWith tests passed!"

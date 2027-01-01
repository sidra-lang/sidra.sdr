#!/bin/sh
# Wave B (purity SSOT + resumeWith split) regression suite:
# - Single-source-of-truth `builtins.primEffectsOf` purity table (contracts, SMT, pure LICM, codegen)
#   and `NoScoped` doc/comment cleanup.
# - `resume(v)` (1-arg implicit) vs `resumeWith(k, v)` (2-arg first-class) split with zero shadowing.
# - Multi-module `.sdri` `SIDRA_CACHE_STATS=1` warm hit + edit invalidation + `SIDRA_JOBS=1/4` parity.
set -eu

SIDRA_TEST_PREFIX="sidra_core_try_purity_resume"
. "$(dirname "$0")/lib_test.sh"

# Migrated t04_resume_split (eval, native -O2/--dev, js, wasm-gc) to tests/cases/migrated/core_try_purity_resume/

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

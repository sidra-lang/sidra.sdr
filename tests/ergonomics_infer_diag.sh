#!/bin/sh
# Comprehensive regression & diagnostic snapshot suite for:
# 1. Bidirectional type inference (ExAbs, ExApply, Int32/Float32) & deferred .field solving
# 2. Syntax unification (trailing `;`, record shorthand & `..base`, parenthesized `if`/`while`, optional guard parens + fmt)
# 3. Wildcard import conflict diagnostics (`use a.*; use b.*`)
# 4. CLI `sidra build file.sdr` inside a project directory
# 5. Monomorphization recursion depth guard for polymorphic recursion
# 6. Diagnostics: secondary Span provenance (`note:`), Levenshtein "did you mean", Concept derivation chains

set -eu

ORIG_SIDRA_HOME="${SIDRA_HOME:-$HOME/.sidra}"
SIDRA_TEST_PREFIX="sidra_erg_infer_diag"
. "$(dirname "$0")/lib_test.sh"
_lt_parse_part_args 2 "$@"

export SIDRA_NO_COLOR=1
export SIDRA_HOME="$TMP_DIR/sidra_home"
export SIDRA_CACHE_DIR="$TMP_DIR/sidra_cache"
mkdir -p "$SIDRA_HOME" "$SIDRA_CACHE_DIR"

assert_diag() {
    label="$1"
    file="$2"
    shift 2
    set +e
    out="$("$ABS_SIDRA" check --no-cache --no-project "$file" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [$label]: expected non-zero exit from sidra check, got rc=0" >&2
        exit 1
    fi
    for needle in "$@"; do
        if ! printf '%s\n' "$out" | grep -Fq -- "$needle"; then
            echo "FAIL [$label]: expected diagnostic containing:" >&2
            echo "  $needle" >&2
            echo "actual output:" >&2
            printf '%s\n' "$out" >&2
            exit 1
        fi
    done
    echo "PASS [$label]: diagnostic snapshot matched"
}

assert_fmt_invariant() {
    local name="$1"
    local file="$2"
    local expected="$3"
    "$ABS_SIDRA" check --no-project --no-cache "$file" >/dev/null
    "$ABS_SIDRA" build --no-project --no-cache --runtime "$ABS_RT" -O2 "$file" -o "$TMP_DIR/${name}_orig$EXE_EXT"
    local orig_out
    orig_out="$("$TMP_DIR/${name}_orig$EXE_EXT")"
    cp "$file" "$TMP_DIR/${name}_fmt.sdr"
    "$ABS_SIDRA" fmt --write "$TMP_DIR/${name}_fmt.sdr"
    "$ABS_SIDRA" fmt --check "$TMP_DIR/${name}_fmt.sdr"
    "$ABS_SIDRA" check --no-project --no-cache "$TMP_DIR/${name}_fmt.sdr" >/dev/null
    "$ABS_SIDRA" build --no-project --no-cache --runtime "$ABS_RT" -O2 "$TMP_DIR/${name}_fmt.sdr" -o "$TMP_DIR/${name}_fmt$EXE_EXT"
    local fmt_out
    fmt_out="$("$TMP_DIR/${name}_fmt$EXE_EXT")"
    if [ "$orig_out" != "$expected" ] || [ "$fmt_out" != "$expected" ]; then
        echo "FAIL [$name]: expected '$expected', got orig='$orig_out' fmt='$fmt_out'" >&2
        exit 1
    fi
    echo "PASS [$name]: $orig_out -> $fmt_out (fmt semantically invariant)"
}

if _lt_want_part 1; then
# =========================================================================
# Sections 1 & 2 (bidir_and_fields, syntax_ergonomics + fmt) migrated to tests/cases/migrated/ergonomics_infer_diag/

# 3. Wildcard Import Conflict Diagnostics (`use a.*; use b.*`)
# =========================================================================
WILD_DIR="$TMP_DIR/wild_test"
mkdir -p "$WILD_DIR"
cat > "$WILD_DIR/shared.sdr" << 'EOF'
pub def sameSym(): Int = 100
EOF
cat > "$WILD_DIR/a.sdr" << 'EOF'
pub use shared.sameSym
pub def dup(): Int = 1
pub def onlyA(): Int = 10
EOF
cat > "$WILD_DIR/b.sdr" << 'EOF'
pub use shared.sameSym
pub def dup(): Int = 2
pub def onlyB(): Int = 20
EOF

# 3a: Conflicting `use a.*; use b.*` must fail with primary + secondary span + hint
cat > "$WILD_DIR/conflict.sdr" << 'EOF'
use a.*
use b.*
def main(): Int = onlyA() + onlyB()
EOF
set +e
WILD_OUT="$("$ABS_SIDRA" check --no-cache --src-root "$WILD_DIR" "$WILD_DIR/conflict.sdr" 2>&1)"
WILD_RC=$?
set -e
if [ "$WILD_RC" -eq 0 ] \
    || ! printf '%s\n' "$WILD_OUT" | grep -Fq "error[import]: ambiguous wildcard import for \`dup\`: imported from both \`a\` and \`b\`" \
    || ! printf '%s\n' "$WILD_OUT" | grep -Fq "note: first wildcard import of \`dup\` from \`a\`" \
    || ! printf '%s\n' "$WILD_OUT" | grep -Fq "hint: disambiguate with an explicit import"; then
    echo "FAIL [wildcard_conflict]: unexpected output rc=$WILD_RC:" >&2
    printf '%s\n' "$WILD_OUT" >&2
    exit 1
fi
echo "PASS [wildcard_conflict]: diagnostic snapshot matched"

# 3b: Explicit import before or after `use b.*` disambiguates and takes precedence
cat > "$WILD_DIR/disambig_explicit.sdr" << 'EOF'
use std.str.intToStr
use a.dup
use a.*
use b.*
def main(): Void = printLn(intToStr(dup() + onlyA() + onlyB() + sameSym()))
EOF
"$ABS_SIDRA" check --no-cache --src-root "$WILD_DIR" "$WILD_DIR/disambig_explicit.sdr"
"$ABS_SIDRA" --src-root "$WILD_DIR" --runtime "$ABS_RT" -O2 "$WILD_DIR/disambig_explicit.sdr" -o "$WILD_DIR/disambig_explicit$EXE_EXT"
assert_eq "wildcard_disambig_explicit" "131" "$("$WILD_DIR/disambig_explicit$EXE_EXT")"

# 3c: Local definition shadows and disambiguates; wildcard import preserves custom operators like `|>`
cat > "$WILD_DIR/disambig_local.sdr" << 'EOF'
use std.str.intToStr
use std.control.*
use a.*
use b.*
def dup(): Int = 7
def add1(x: Int): Int = x + 1
def main(): Void = printLn(intToStr((dup() + onlyA() + onlyB()) |> add1))
EOF
"$ABS_SIDRA" check --no-cache --src-root "$WILD_DIR" "$WILD_DIR/disambig_local.sdr"
"$ABS_SIDRA" --src-root "$WILD_DIR" --runtime "$ABS_RT" -O2 "$WILD_DIR/disambig_local.sdr" -o "$WILD_DIR/disambig_local$EXE_EXT"
assert_eq "wildcard_disambig_local" "38" "$("$WILD_DIR/disambig_local$EXE_EXT")"

# =========================================================================
# 4. CLI `sidra build file.sdr` inside a project directory
# =========================================================================
CLI_PROJ="$TMP_DIR/cli_build_proj"
mkdir -p "$CLI_PROJ/src"
cat > "$CLI_PROJ/sidra.toml" << 'EOF'
name = "cli_build_proj"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$CLI_PROJ/src/main.sdr" << 'EOF'
def main(): Void = printLn("FROM_PROJECT")
EOF
cat > "$CLI_PROJ/standalone.sdr" << 'EOF'
def main(): Void = printLn("FROM_STANDALONE")
EOF

(cd "$CLI_PROJ" && "$ABS_SIDRA" build standalone.sdr --runtime "$ABS_RT" -o "$TMP_DIR/out_standalone$EXE_EXT")
assert_eq "cli_build_file_in_project" "FROM_STANDALONE" "$("$TMP_DIR/out_standalone$EXE_EXT")"

(cd "$CLI_PROJ" && "$ABS_SIDRA" build --runtime "$ABS_RT" -o "$TMP_DIR/out_project$EXE_EXT")
assert_eq "cli_build_project_default" "FROM_PROJECT" "$("$TMP_DIR/out_project$EXE_EXT")"

set +e
EXTRA_OUT="$(cd "$CLI_PROJ" && "$ABS_SIDRA" build standalone.sdr extra.sdr 2>&1)"
EXTRA_RC=$?
set -e
if [ "$EXTRA_RC" -eq 0 ] || ! printf '%s\n' "$EXTRA_OUT" | grep -Fq "unexpected argument to 'sidra build'"; then
    echo "FAIL [cli_build_extra_arg]: expected error for extra arg, rc=$EXTRA_RC out=$EXTRA_OUT" >&2
    exit 1
fi
echo "PASS [cli_build_extra_arg]: rejected extra positional argument"

# =========================================================================
# Section 5 (poly_rec_direct, poly_rec_mutual) migrated to tests/cases/migrated/ergonomics_infer_diag/

# 6. Diagnostic Snapshot Tests: Secondary Spans, Levenshtein, Concept Chains
# =========================================================================

# 6a. Secondary span provenance on return annotation mismatch
# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (diag_ret_origin)

# 6b. Secondary span provenance on `if` branch mismatch
# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (diag_if_origin)

# 6c. Secondary span provenance on `match` arm mismatch
# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (diag_match_origin)

# 6d. Secondary span provenance on list element mismatch
# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (diag_list_origin)

# 6e. Secondary span provenance on call argument mismatch
# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (diag_call_origin)

# 6f. Levenshtein fuzzy suggestion for unbound local variable
# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (diag_typo_local)

# 6g. Levenshtein fuzzy suggestion for unbound top-level function & prelude
# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (diag_typo_fn)

# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (diag_typo_prelude)

# 6h. Levenshtein fuzzy suggestion for unknown record field (.field, literal, update, pattern)
# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (diag_typo_field_dot)

# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (diag_typo_field_init)

# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (diag_typo_field_update)

# 6i. Concept derivation chain (`Eq (List (Option NoEq))` -> `Eq (Option NoEq)` -> `Eq NoEq`)
# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (diag_concept_chain)

# 6j. Send derivation chain (`Send (List (Cell Int))` -> `Cell Int`)
# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (diag_send_chain)

# =========================================================================
# 7. Round 1 Regression Guards (Blockers 1-7 & Parser/Fmt/Loader Polish)
# =========================================================================

# 7a. Blocker 1: 8- and 9-template mutual recursion rings, type-size guard, finite poly-rec positive
python3 - "$TMP_DIR" "$ABS_SIDRA" << 'PYEOF'
import pathlib, subprocess, sys
tmp = pathlib.Path(sys.argv[1])
sidra = sys.argv[2]
lens = [4, 5, 7]
order = []
for length in lens:
    offset = len(order)
    order.extend([offset + (i + 1) % length for i in range(length)])
names = [chr(97 + i) for i in range(len(order))]
args = ', '.join(f'x{i}: {name}' for i, name in enumerate(names))
cons = ', '.join(f'Eq {name}' for name in names)
seeds = ', '.join(', '.join(['true'] + ['1'] * (length - 1)) for length in lens)
for n in (8, 9):
    lines = []
    for j in range(n):
        actual = ', '.join(f'x{i}' for i in (range(len(order)) if j else order))
        lines.append(f'def ({cons}) => f{j}(z: Int, {args}): Int = if (z == 0) 0 else 1 + f{(j+1)%n}(z - 1, {actual})')
    lines.append(f'def main(): Int = f0(2, {seeds})')
    sdr = tmp / f'rot_{n}.sdr'
    sdr.write_text('\n'.join(lines) + '\n')
    p = subprocess.run([sidra, '-e', '--no-project', '--no-cache', str(sdr), '-o', str(tmp / f'rot_{n}.ll')],
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=15)
    if p.returncode == 0 or 'error[monomorphize]: monomorphization recursion limit (128) exceeded for `f0`' not in p.stdout:
        sys.stderr.write(f'FAIL [mono_rot_{n}]: rc={p.returncode} out={p.stdout}\n')
        sys.exit(1)
    print(f'PASS [mono_rot_{n}]: caught {n}-template mutual recursion ring at depth 128')
PYEOF

# Migrated mono_type_size_bfail & mono_finite_poly_run to tests/cases/migrated/ergonomics_infer_diag/

# 7b. Blocker 2: linear O(N) nested paren-condition parsing + fmt binary/unary minus + struct shorthand in if
python3 - "$TMP_DIR" "$ABS_SIDRA" << 'PYEOF'
import pathlib, subprocess, sys, time
tmp = pathlib.Path(sys.argv[1])
sidra = sys.argv[2]
e = 'true'
for _ in range(12):
    e = f'(if ({e}) -1 else 1) > 0'
fn = tmp / 'nested_cond12.sdr'
fn.write_text(f'def f(): Bool = {e}\ndef main(): Void = ()\n')
t0 = time.monotonic()
p = subprocess.run([sidra, 'check', '--no-project', '--no-cache', str(fn)],
                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=5)
dt = time.monotonic() - t0
if p.returncode != 0 or dt > 1.5:
    sys.stderr.write(f'FAIL [nested_cond12_linear]: rc={p.returncode} dt={dt:.3f}s out={p.stdout}\n')
    sys.exit(1)
print(f'PASS [nested_cond12_linear]: 12-level nested paren-if checked in {dt:.3f}s')
PYEOF

# Migrated fmt_paren_minus, if_struct_shorthand, field_stratified, let_poly_field, deferred_num_lits to tests/cases/migrated/ergonomics_infer_diag/

# 7f. Blocker 6: CLI `sidra build file.sdr` with project modules across targets + Apple bundle guard
CLI_PROJ2="$TMP_DIR/cli_proj_targets"
mkdir -p "$CLI_PROJ2/src"
cat > "$CLI_PROJ2/sidra.toml" << 'EOF'
name = "cli_proj_targets"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$CLI_PROJ2/src/helper.sdr" << 'EOF'
pub def msg(): String = "ALT_HELPER_OK"
EOF
cat > "$CLI_PROJ2/src/main.sdr" << 'EOF'
def main(): Void = printLn("DEFAULT_MAIN")
EOF
cat > "$CLI_PROJ2/alt.sdr" << 'EOF'
use helper.msg
def main(): Void = printLn(msg())
EOF

(cd "$CLI_PROJ2" && "$ABS_SIDRA" build --target js alt.sdr --no-cache -o "$TMP_DIR/alt_proj.mjs")
if [ ! -s "$TMP_DIR/alt_proj.mjs" ]; then
    echo "FAIL [cli_build_file_js_project]: missing JS output" >&2
    exit 1
fi
echo "PASS [cli_build_file_js_project]: resolved src/helper.sdr under --target js"

set +e
NOPROJ_IOS_OUT="$(cd "$CLI_PROJ2" && "$ABS_SIDRA" build --no-project --target ios-app alt.sdr --no-cache -o "$TMP_DIR/should_not_exist.app" 2>&1)"
NOPROJ_IOS_RC=$?
set -e
if [ "$NOPROJ_IOS_RC" -eq 0 ] || [ -e "$TMP_DIR/should_not_exist.app" ] \
    || ! printf '%s\n' "$NOPROJ_IOS_OUT" | grep -Fq "requires a sidra.toml project"; then
    echo "FAIL [cli_build_noproject_ios_app]: expected explicit project error, rc=$NOPROJ_IOS_RC out=$NOPROJ_IOS_OUT" >&2
    exit 1
fi
echo "PASS [cli_build_noproject_ios_app]: rejected --no-project --target ios-app cleanly"

if [ "$(uname -s)" = "Darwin" ]; then
    (cd "$CLI_PROJ2" && "$ABS_SIDRA" build --target macos-app alt.sdr --runtime "$ABS_RT" --no-cache -o "$TMP_DIR/alt_bundle.app")
    if [ ! -d "$TMP_DIR/alt_bundle.app/Contents/MacOS" ]; then
        echo "FAIL [cli_build_macos_app_file]: expected .app bundle directory" >&2
        exit 1
    fi
    assert_eq "cli_build_macos_app_file" "ALT_HELPER_OK" "$("$TMP_DIR/alt_bundle.app/Contents/MacOS/cli_proj_targets")"
fi

# 7g. Blocker 7: wildcard import preserves user `instance_*` functions, detects their conflicts, fixes op hint
GLOB_INST_DIR="$TMP_DIR/glob_inst"
mkdir -p "$GLOB_INST_DIR"
cat > "$GLOB_INST_DIR/lib1.sdr" << 'EOF'
pub data T1 { T1(Int) } : Eq
pub def instance_count(): Int = 7
pub def (|>)(x: Int, y: Int): Int = x + y
EOF
cat > "$GLOB_INST_DIR/lib2.sdr" << 'EOF'
pub data T2 { T2(Int) } : Eq
pub def instance_count(): Int = 9
pub def (|>)(x: Int, y: Int): Int = x * y
EOF
cat > "$GLOB_INST_DIR/lib3.sdr" << 'EOF'
pub data T3 { T3(Int) }
instance Eq T3 {
    def (==)(a: T3, b: T3): Bool = match (a, b) { (T3(x), T3(y)) -> x == y }
}
EOF
cat > "$GLOB_INST_DIR/ok_inst_fn.sdr" << 'EOF'
use std.str.intToStr
use lib1.*
use lib3.*
def main(): Void = {
    let eqOk = T1(1) == T1(1) && T3(2) == T3(2);
    printLn(intToStr(instance_count()) + "|" + (if (eqOk) { "eq" } else { "no" }))
}
EOF
"$ABS_SIDRA" build --no-project --no-cache --src-root "$GLOB_INST_DIR" --runtime "$ABS_RT" "$GLOB_INST_DIR/ok_inst_fn.sdr" -o "$TMP_DIR/ok_inst_fn$EXE_EXT"
assert_eq "glob_user_instance_prefix" "7|eq" "$("$TMP_DIR/ok_inst_fn$EXE_EXT")"

cat > "$GLOB_INST_DIR/conflict_inst_fn.sdr" << 'EOF'
use lib1.*
use lib2.*
def main(): Int = instance_count()
EOF
set +e
INST_CONF_OUT="$("$ABS_SIDRA" check --no-project --no-cache --src-root "$GLOB_INST_DIR" "$GLOB_INST_DIR/conflict_inst_fn.sdr" 2>&1)"
INST_CONF_RC=$?
set -e
if [ "$INST_CONF_RC" -eq 0 ] \
    || ! printf '%s\n' "$INST_CONF_OUT" | grep -Fq "ambiguous wildcard import for \`instance_count\`"; then
    echo "FAIL [glob_instance_prefix_conflict]: expected conflict for instance_count, rc=$INST_CONF_RC out=$INST_CONF_OUT" >&2
    exit 1
fi
echo "PASS [glob_instance_prefix_conflict]: detected ambiguous wildcard import for instance_count"

cat > "$GLOB_INST_DIR/conflict_op.sdr" << 'EOF'
use lib1.*
use lib2.*
use lib1.instance_count
def main(): Int = 2 |> 3
EOF
set +e
OP_CONF_OUT="$("$ABS_SIDRA" check --no-project --no-cache --src-root "$GLOB_INST_DIR" "$GLOB_INST_DIR/conflict_op.sdr" 2>&1)"
OP_CONF_RC=$?
set -e
if [ "$OP_CONF_RC" -eq 0 ] \
    || ! printf '%s\n' "$OP_CONF_OUT" | grep -Fq "use lib1.{(|>)}" \
    || ! printf '%s\n' "$OP_CONF_OUT" | grep -Fq "use lib2.{(|>)}"; then
    echo "FAIL [glob_operator_conflict_hint]: expected valid operator import hint, rc=$OP_CONF_RC out=$OP_CONF_OUT" >&2
    exit 1
fi
echo "PASS [glob_operator_conflict_hint]: suggested valid \`use lib1.{(|>)}\` syntax"

cat > "$GLOB_INST_DIR/disambig_op.sdr" << 'EOF'
use std.str.intToStr
use lib1.*
use lib2.*
use lib1.instance_count
use lib1.{(|>)}
def main(): Void = printLn(intToStr(2 |> 3))
EOF
"$ABS_SIDRA" build --no-project --no-cache --src-root "$GLOB_INST_DIR" --runtime "$ABS_RT" "$GLOB_INST_DIR/disambig_op.sdr" -o "$TMP_DIR/disambig_op$EXE_EXT"
assert_eq "glob_operator_disambig_hint_valid" "5" "$("$TMP_DIR/disambig_op$EXE_EXT")"

# =========================================================================
# 8. Round 2 Regression Guards (P0 Soundness, P1 Then-Branch Linear Parse,
#    P1 Project Static Archive, P2 Op-Section in `if`)
# =========================================================================

# 8a. Blocker A (P0): captured outer variable field must NEVER be over-generalized
# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (capture_overgen_same_body)

# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (capture_overgen_caller_mismatch)

# Migrated capture_mixed_poly_run to tests/cases/migrated/ergonomics_infer_diag/

# 8b. Blocker B (P1): O(N) linear parsing for deeply nested parenthesized/unary then-branches
python3 - "$TMP_DIR" "$ABS_SIDRA" << 'PYEOF'
import pathlib, subprocess, sys, time
tmp = pathlib.Path(sys.argv[1])
sidra = sys.argv[2]
for name, tmpl in [
    ("nested_paren_then22", "if (true) ({e}) else 0"),
    ("nested_minus_then22", "if (true) -({e}) else 0"),
]:
    e = "1"
    for _ in range(22):
        e = tmpl.format(e=e)
    fn = tmp / f"{name}.sdr"
    fn.write_text(f"def f(): Int = {e}\ndef main(): Void = ()\n")
    t0 = time.monotonic()
    p = subprocess.run([sidra, "check", "--no-project", "--no-cache", str(fn)],
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=5)
    dt = time.monotonic() - t0
    if p.returncode != 0 or dt > 1.5:
        sys.stderr.write(f"FAIL [{name}]: rc={p.returncode} dt={dt:.3f}s out={p.stdout}\n")
        sys.exit(1)
    print(f"PASS [{name}]: 22-level nesting checked in {dt:.3f}s")
PYEOF

# Migrated if_opsection_edges_run to tests/cases/migrated/ergonomics_infer_diag/

# 8d. Blocker C (P1): project `--no-main lib.sdr -o lib.a` builds static archive & links with C host;
#     project `owns_main = true` with C host still links executable when not outputting `.a`
CLI_ARC_PROJ="$TMP_DIR/cli_proj_archive"
mkdir -p "$CLI_ARC_PROJ/src"
cat > "$CLI_ARC_PROJ/sidra.toml" << 'EOF'
name = "cli_proj_archive"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$CLI_ARC_PROJ/src/helper.sdr" << 'EOF'
pub def offset(): Int = 1
EOF
cat > "$CLI_ARC_PROJ/src/main.sdr" << 'EOF'
def main(): Void = printLn("MAIN_BIN")
EOF
cat > "$CLI_ARC_PROJ/lib.sdr" << 'EOF'
use helper.offset
extern "entry_fn" def f(n: Int): Int = n + offset()
EOF

(cd "$CLI_ARC_PROJ" && "$ABS_SIDRA" build --no-main --no-cache --runtime "$ABS_RT" lib.sdr -o "$TMP_DIR/proj_lib.a")
if [ ! -s "$TMP_DIR/proj_lib.a" ]; then
    echo "FAIL [cli_proj_static_archive]: missing archive output" >&2
    exit 1
fi
if [ "$(uname -s)" = "Darwin" ] || [ "$(uname -s)" = "Linux" ]; then
    cat > "$TMP_DIR/arc_host.c" << 'EOF'
#include <stdio.h>
#include <stdint.h>
extern void __sidra_init(void);
extern int64_t entry_fn(int64_t);
int main(void) {
    __sidra_init();
    printf("ARC_OK=%lld\n", (long long)entry_fn(41));
    return 0;
}
EOF
    HOST_CC="${CC:-clang}"
    if [ "$(uname -s)" = "Darwin" ]; then
        MACOSX_DEPLOYMENT_TARGET=14.0 "$HOST_CC" -target arm64-apple-macosx14.0 "$TMP_DIR/arc_host.c" "$TMP_DIR/proj_lib.a" -lpthread -lm -o "$TMP_DIR/arc_host$EXE_EXT"
    else
        "$HOST_CC" "$TMP_DIR/arc_host.c" "$TMP_DIR/proj_lib.a" -lpthread -lm -ldl -o "$TMP_DIR/arc_host$EXE_EXT"
    fi
    assert_eq "cli_proj_static_archive_link" "ARC_OK=42" "$("$TMP_DIR/arc_host$EXE_EXT")"
else
    echo "PASS [cli_proj_static_archive]: created project static archive"
fi

# Verify owns_main = true with C host still builds a native executable (not misrouted to archive)
CLI_OWN_PROJ="$TMP_DIR/cli_proj_owns_main"
mkdir -p "$CLI_OWN_PROJ/src"
cat > "$CLI_OWN_PROJ/sidra.toml" << 'EOF'
name = "cli_proj_owns_main"
version = "0.1.0"
entry = "src/main.sdr"

[target.native]
owns_main = true
c_sources = ["src/host_main.c"]
EOF
cat > "$CLI_OWN_PROJ/src/main.sdr" << 'EOF'
extern "sidra_val" def val(): Int = 99
EOF
cat > "$CLI_OWN_PROJ/src/host_main.c" << 'EOF'
#include <stdio.h>
#include <stdint.h>
extern void __sidra_init(void);
extern int64_t sidra_val(void);
int main(void) {
    __sidra_init();
    printf("OWNS_MAIN=%lld\n", (long long)sidra_val());
    return 0;
}
EOF
(cd "$CLI_OWN_PROJ" && "$ABS_SIDRA" build --no-cache --runtime "$ABS_RT" -o "$TMP_DIR/owns_main_bin$EXE_EXT")
assert_eq "cli_proj_owns_main_exe" "OWNS_MAIN=99" "$("$TMP_DIR/owns_main_bin$EXE_EXT")"

# =========================================================================
# 9. Round 3 Regression Guards (P0 Forward-Call Soundness, P1 Chained Unary
#    Prefixes in `if`/`while`, P1 Project `-c --target ios/ios-sim`)
# =========================================================================

# Migrated fwd_overgen_unann_j{1,4} & if_chained_unary_vs_infix_run to tests/cases/migrated/ergonomics_infer_diag/

# 9c. Blocker 3 (P1): project `-c --target ios/ios-sim` emits real iOS/iOS-sim objects & rejects `-c --target js/macos-app`
set +e
BAD_C_JS="$(cd "$CLI_ARC_PROJ" && "$ABS_SIDRA" build --no-cache --target js -c lib.sdr -o "$TMP_DIR/bad_js.o" 2>&1)"
BAD_C_JS_RC=$?
BAD_C_APP="$(cd "$CLI_ARC_PROJ" && "$ABS_SIDRA" build --no-cache --target macos-app -c lib.sdr -o "$TMP_DIR/bad_app.o" 2>&1)"
BAD_C_APP_RC=$?
set -e
if [ "$BAD_C_JS_RC" -eq 0 ] || ! printf '%s\n' "$BAD_C_JS" | grep -Fq "cannot combine '-c' with '--target js'"; then
    echo "FAIL [cli_proj_c_js_rejected]: rc=$BAD_C_JS_RC out=$BAD_C_JS" >&2
    exit 1
fi
if [ "$BAD_C_APP_RC" -eq 0 ] || ! printf '%s\n' "$BAD_C_APP" | grep -Fq "cannot combine '-c' with '--target macos-app'"; then
    echo "FAIL [cli_proj_c_app_rejected]: rc=$BAD_C_APP_RC out=$BAD_C_APP" >&2
    exit 1
fi
echo "PASS [cli_proj_c_unsupported_targets]: rejected -c with js and macos-app"

if [ "$(uname -s)" = "Darwin" ]; then
    (cd "$CLI_ARC_PROJ" && "$ABS_SIDRA" build --no-cache --target ios --no-main -c lib.sdr -o "$TMP_DIR/proj_device.o")
    (cd "$CLI_ARC_PROJ" && "$ABS_SIDRA" build --no-cache --target ios-sim --no-main -c lib.sdr -o "$TMP_DIR/proj_sim.o")
    DEV_PLAT="$(otool -l "$TMP_DIR/proj_device.o" | grep -A3 LC_BUILD_VERSION)"
    SIM_PLAT="$(otool -l "$TMP_DIR/proj_sim.o" | grep -A3 LC_BUILD_VERSION)"
    if ! printf '%s\n' "$DEV_PLAT" | grep -Fq "platform 2"; then
        echo "FAIL [cli_proj_ios_obj_platform]: expected platform 2 (iOS), got: $DEV_PLAT" >&2
        exit 1
    fi
    if ! printf '%s\n' "$SIM_PLAT" | grep -Fq "platform 7"; then
        echo "FAIL [cli_proj_iossim_obj_platform]: expected platform 7 (iOS Simulator), got: $SIM_PLAT" >&2
        exit 1
    fi
    echo "PASS [cli_proj_ios_obj_platforms]: ios=platform 2, ios-sim=platform 7"
fi

# =========================================================================
# Sections 10 & 11 (if_while_newline_infix, if_while_struct_shorthand_unary + fmt) migrated to tests/cases/migrated/ergonomics_infer_diag/
fi

if _lt_want_part 2; then
# =========================================================================
# Section 12 (all 9 r7_* fmt+run cases) migrated to tests/cases/migrated/ergonomics_infer_diag/

# 13. Nested Loop -> Lambda `inLoop` Reset Rejects `break` and `continue`
# =========================================================================

# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (nested_loop_lam_break)

# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (nested_loop_lam_cont)

# =========================================================================
# Migrated cond_paren_positive & for_header_shorthand_edges (+ fmt) to tests/cases/migrated/ergonomics_infer_diag/

# Multi-package `for` iterator vs suffix scope regression (cold & warm build cache)
"$PYTHON" - "$ABS_SIDRA" "$ABS_RT" "$TMP_DIR" "$EXE_EXT" << 'PYEOF'
import os, subprocess, sys
sidra, runtime, tmp, exe_ext = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]

def make_pkg_pair(root_dir, up_src, app_src):
    up = os.path.join(root_dir, "up")
    app = os.path.join(root_dir, "app")
    os.makedirs(os.path.join(up, "src"), exist_ok=True)
    os.makedirs(os.path.join(app, "src"), exist_ok=True)
    with open(os.path.join(up, "sidra.toml"), "w") as f:
        f.write('name = "up"\nversion = "0.1.0"\n')
    with open(os.path.join(app, "sidra.toml"), "w") as f:
        f.write('name = "app"\nversion = "0.1.0"\nentry = "src/main.sdr"\n[deps]\nup = { path = "../up" }\n')
    with open(os.path.join(up, "src", "lib.sdr"), "w") as f:
        f.write(up_src)
    with open(os.path.join(app, "src", "main.sdr"), "w") as f:
        f.write(app_src)

for layout_name, up_src, expected in [
    ("iter_block", """use std.str.intToStr
data Tag { Ready, Done }
data Box { value: Int }
def (<+>)(x: Box, t: Tag): List Int = { printLn(intToStr(x.value)); [x.value] }
def value: Int = 7
pub def test(): Void = for value in (Box { value }) <+> Ready { () }
""", "7"),
    ("iter_proj", """use std.str.intToStr
data Rows { value: List Int }
def value: List Int = [7]
pub def test(): Void = for value in (Rows { value }).value { printLn(intToStr(value)) }
""", "7"),
    ("suffix", """use std.str.intToStr
data Box { value: Int }
def (<+>)(x: Void, y: Box): Void = printLn(intToStr(y.value))
def value: Int = 7
pub def test(tick: Void): Void = for value in Nil { tick } <+> Box { value }
""", "7"),
    ("loop_var_and_outer", """use std.str.intToStr
data Box { value: Int }
def (<+>)(x: Void, y: Box): Void = printLn(intToStr(y.value))
def value: Int = 7
pub def test(): Void = {
    let seen = cell 0;
    let body = (v: Int) -> { seen <- v };
    for value in [99] { body(value) };
    for value in Nil { () } <+> Box { value };
    printLn(intToStr(@seen))
}
""", "7\n99"),
]:
    sdir = os.path.join(tmp, f"for_pkg_{layout_name}")
    scache = os.path.join(sdir, "cache")
    app_call = "test(())" if layout_name == "suffix" else "test()"
    make_pkg_pair(sdir, up_src, f"use up.lib.test\ndef value: Int = 42\ndef main(): Void = {app_call}\n")
    senv = dict(os.environ, SIDRA_JOBS="1", SIDRA_CACHE_DIR=scache)
    for tag, extra in [("cold", ["--no-cache"]), ("warm", [])]:
        exe = os.path.join(sdir, f"{tag}_exe" + exe_ext)
        rs = subprocess.run([sidra, "build", "--release", "--runtime", runtime, "-o", exe] + extra, cwd=os.path.join(sdir, "app"), env=senv, capture_output=True, text=True)
        if rs.returncode != 0:
            sys.stderr.write(f"FAIL [for_pkg_{layout_name}_{tag}]: {rs.stderr}\n")
            sys.exit(1)
        got = subprocess.check_output([exe], text=True).replace("\r\n", "\n").strip()
        if got != expected:
            sys.stderr.write(f"FAIL [for_pkg_{layout_name}_{tag}]: expected {expected!r}, got {got!r}\n")
            sys.exit(1)
print("PASS [for_pkg_scope]: for-header iterator & suffix package scope verified cold & warm")
PYEOF

# Migrated cond_paren_fmt_space to tests/cases/migrated/ergonomics_infer_diag/

# Negative: unparenthesized `if` with block body
# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (neg_if_unparen_block)

# Negative: unparenthesized `if` with `else` blocks
# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (neg_if_unparen_else)

# Negative: unparenthesized `else if`
# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (neg_elseif_unparen)

# Negative: unparenthesized `while` with block body
# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (neg_while_unparen_block)

# Negative: unparenthesized `while` with bare body
# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (neg_while_unparen_bare)

# Negative: unparenthesized `while` with loop contract
# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (neg_while_unparen_contract)

# Negative: binary continuation after parenthesized `if`/`while` condition
# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (neg_if_paren_cont)

# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (neg_while_paren_cont)

# Migrated wl_fundep_num_chain (j1/j4/run) to tests/cases/migrated/ergonomics_infer_diag/

# Migrated 1 case(s) to tests/cases/migrated/ergonomics_infer_diag/ (wl_fundep_num_overflow)
fi

if [ "$SIDRA_TEST_PART" = "all" ]; then
    echo "PASS [ergonomics_infer_diag]: all bidirectional inference, syntax, CLI, mono-depth & diagnostic snapshot tests passed!"
else
    echo "PASS [ergonomics_infer_diag part $SIDRA_TEST_PART/2]: shard passed!"
fi

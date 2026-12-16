#!/bin/sh
# Comprehensive regression & diagnostic snapshot suite for:
# 1. Bidirectional type inference (ExAbs, ExApply, Int32/Float32) & deferred .field solving
# 2. Syntax unification (trailing `;`, record shorthand & `..base`, optional `if`/`while`/guard parens + fmt)
# 3. Wildcard import conflict diagnostics (`use a.*; use b.*`)
# 4. CLI `sidra build file.sdr` inside a project directory
# 5. Monomorphization recursion depth guard for polymorphic recursion
# 6. Diagnostics: secondary Span provenance (`note:`), Levenshtein "did you mean", Concept derivation chains

set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
PYTHON="${PYTHON:-python3}"

case "$(uname -s)" in
    MINGW*|MSYS*|CYGWIN*) EXE_EXT=".exe" ;;
    *) EXE_EXT="" ;;
esac

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_erg_infer_diag.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

# Make absolute paths so subshells `cd`ing into temp project dirs still find SIDRA_BIN / SIDRA_RUNTIME
ABS_SIDRA="$("$PYTHON" -c 'import os,sys; print(os.path.abspath(sys.argv[1]))' "$SIDRA_BIN")"
ABS_RT="$("$PYTHON" -c 'import os,sys; print(os.path.abspath(sys.argv[1]))' "$SIDRA_RUNTIME")"

export SIDRA_NO_COLOR=1
export SIDRA_HOME="$TMP_DIR/sidra_home"
export SIDRA_CACHE_DIR="$TMP_DIR/sidra_cache"
mkdir -p "$SIDRA_HOME" "$SIDRA_CACHE_DIR"

assert_eq() {
    label="$1"
    expected="$2"
    actual="$3"
    if [ "$expected" != "$actual" ]; then
        echo "FAIL [$label]: expected '$expected', got '$actual'" >&2
        exit 1
    fi
    echo "PASS [$label]: $actual"
}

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

# =========================================================================
# 1. Bidirectional Type Inference & Deferred `.field` Solving
# =========================================================================
cat > "$TMP_DIR/bidir_and_fields.sdr" << 'EOF'
use std.list.listMap
use std.control.foldl
use std.str.{intToStr, i32ToStr, strJoin}

data Inner { val: Int }
data User { name: String, age: Int, inner: Inner }
data Org { name: String, age: Int, inner: Inner }

def applyTo(f: a -> b, x: a): b = f(x)
def id(x: a): a = x
def (Eq a) => same(x: a, y: a): Bool = x == y

def testBidirAndFields(): String = {
    let users = [
        User { name: "ada", age: 30, inner: Inner { val: 10 } },
        User { name: "lin", age: 25, inner: Inner { val: 20 } },
    ];
    // Lambda parameter inference + deferred .field with ambiguous `.name` / `.age` across User & Org
    let names = listMap(users, u -> u.name);
    let totalAge = foldl(users, 0, (acc, u) -> acc + u.age);
    // Lambda-first two-wave inference
    let firstOrgName = applyTo(o -> o.name, Org { name: "acme", age: 5, inner: Inner { val: 1 } });
    // Chained deferred field access (`it.inner.val`)
    let innerSum = foldl(listMap(users, it -> it.inner.val), 0, (a, b) -> a + b);
    // Deferred local lambda unified at call site (despite Org also having `.name`)
    let getName = x -> x.name;
    let picked = getName(User { name: "kai", age: 1, inner: Inner { val: 0 } });

    // Int32 / Float32 bidirectional propagation across match, list, polymorphic calls, nested arith, if
    let x32: Int32 = 10i32;
    let m1 = match true { true -> x32, false -> 0 };
    let m2 = match false { true -> 0, false -> x32 };
    let l1 = [x32, 2, 3];
    let l2 = [1, 2, x32];
    let poly32: Int32 = id(42);
    let eq32 = same(x32, 10) && same(10, x32);
    let nested32 = (1 + 2) + x32;
    let negNested32 = -(1 + 2) + x32;
    let if32 = if (false) 1 + 2 else x32;

    let f32: Float32 = 1.5f32;
    let mf1 = match true { true -> f32, false -> 2.5 };
    let mf2 = match false { true -> 2.5, false -> f32 };
    let lf = [2.5, f32];
    let nestedF32 = (1.0 + 2.0) + f32;
    let fOk = mf1 == 1.5f32 && mf2 == 1.5f32 && nestedF32 == 4.5f32 && match lf { Cons(h, _) -> h == 2.5f32, Nil -> false };

    let listSum32 = foldl(l1, 0i32, (a, b) -> a + b) + foldl(l2, 0i32, (a, b) -> a + b);
    strJoin(names, ",")
        + "|" + intToStr(totalAge)
        + "|" + firstOrgName
        + "|" + intToStr(innerSum)
        + "|" + picked
        + "|" + i32ToStr(m1 + m2 + poly32 + nested32 + negNested32 + if32 + listSum32)
        + "|" + (if (eq32 && fOk) "ok" else "bad")
}

def main(): Void = printLn(testBidirAndFields())
EOF

"$ABS_SIDRA" check --no-cache --no-project "$TMP_DIR/bidir_and_fields.sdr"
"$ABS_SIDRA" --no-project --runtime "$ABS_RT" -O2 "$TMP_DIR/bidir_and_fields.sdr" -o "$TMP_DIR/bidir_and_fields$EXE_EXT"
assert_eq "bidir_and_fields_native" "ada,lin|55|acme|30|kai|120|ok" "$("$TMP_DIR/bidir_and_fields$EXE_EXT")"

# =========================================================================
# 2. Syntax Unification: Trailing `;`, Record Shorthand & `..base`, Optional Parens, Formatter
# =========================================================================
cat > "$TMP_DIR/syntax_ergonomics.sdr" << 'EOF'
use std.str.intToStr
use std.control.any

data Pt { x: Int, y: Int }
data Pt3 { x: Int, y: Int, z: Int }
data Box1 { v: Int }
data Flag { On, Off }

def sideVoid(c: Cell Int): Void = {
    c <- @c + 1;
}

def letTrailingSemi(): Void = {
    let tmp = 123;
}

def bump(n: Int): Int = n + 1

def testSyntax(): String = {
    let c = cell 0;
    sideVoid(c);
    letTrailingSemi();

    // Record shorthand & `..base` anywhere
    let x = 10;
    let y = 20;
    let p1 = Pt { x, y };
    let p2 = Pt { x: 99, ..p1 };
    let p3 = Pt { y, ..p2 };
    let p4 = Pt { ..p1, x };
    let base3 = Pt3 { x: 1, y: 2, z: 3 };
    let mid3 = Pt3 { x: 7, ..base3, z: 9 };
    let v = 42;
    let b1 = Box1 { v };

    // Optional parens for `if` / `while` / `match` guard + backward compat
    let a = if p2.x > 50 {
        1
    } else if p2.x == 50 {
        2
    } else {
        3
    };
    let b = if (a == 1 || a == 2) && p1.y == 20 { 10 } else { 0 };
    let d = if (a + b) - 11 == 0 { 5 } else { 0 };
    let compat1 = if (a == 1) -1 else 1;
    let compat2 = if (a == 1) (10 + 5) else 0;
    let compat3 = if (a == 1) @c else 0;

    let i = cell 0;
    let sum = cell 0;
    while @i < 4 {
        sum <- @sum + @i;
        i <- @i + 1;
    };
    let j = cell 0;
    while (@j < 2) && true {
        j <- @j + 1;
    };

    // Disambiguate `Upper { lower }` inside paren-less `if`/`for` headers
    let flagRes = match On {
        On -> if true { v } else { 0 },
        Off -> 0,
    };
    let forRes = cell 0;
    for _ in Nil { forRes <- v };

    // Pattern guards without parens (including lambda inside guard call)
    let xs = [1, 2, 3];
    let g1 = match Some(2) {
        Some(n) if any(xs, k -> k == n) -> n * 10,
        Some(n) if n > 0 -> n,
        Some(n) if (n < 0) -> -n,
        _ -> 0,
    };
    let g2 = match Some(true) {
        Some(fl) if fl -> 7,
        _ -> 0,
    };

    // Unparenthesized `if` with function call and binary `-` (also formatter test target)
    let fTest = if bump(2) - 1 == 2 { 1 } else { 0 };

    intToStr(@c)
        + "|" + intToStr(p2.x + p2.y + p3.x + p3.y + p4.x + p4.y)
        + "|" + intToStr(mid3.x + mid3.y + mid3.z + b1.v)
        + "|" + intToStr(a + b + d + compat1 + compat2 + compat3)
        + "|" + intToStr(@sum + @j + flagRes + @forRes + g1 + g2 + fTest)
}

def main(): Void = printLn(testSyntax())
EOF

"$ABS_SIDRA" check --no-cache --no-project "$TMP_DIR/syntax_ergonomics.sdr"
"$ABS_SIDRA" --no-project --runtime "$ABS_RT" -O2 "$TMP_DIR/syntax_ergonomics.sdr" -o "$TMP_DIR/syntax_ergonomics$EXE_EXT"
assert_eq "syntax_ergonomics_native" "1|268|60|31|78" "$("$TMP_DIR/syntax_ergonomics$EXE_EXT")"

# Verify `sidra fmt --stdout` preserves binary `-` after paren-less `if f(x) - 1`
FMT_OUT="$("$ABS_SIDRA" fmt --stdout "$TMP_DIR/syntax_ergonomics.sdr")"
if ! printf '%s\n' "$FMT_OUT" | grep -Fq "if bump(2) - 1 == 2 {"; then
    echo "FAIL [fmt_parenless_if_minus]: formatter corrupted binary minus in paren-less if:" >&2
    printf '%s\n' "$FMT_OUT" | grep "bump(2)" >&2
    exit 1
fi
echo "PASS [fmt_parenless_if_minus]: formatter preserved binary minus"

# Negative: trailing semicolon on non-Void expression returns clear diagnostic note (never silently returns value)
cat > "$TMP_DIR/neg_trailing_semi.sdr" << 'EOF'
def add(a: Int, b: Int): Int = {
    a + b;
}
def main(): Void = ()
EOF
assert_diag "neg_trailing_semi_nonvoid" "$TMP_DIR/neg_trailing_semi.sdr" \
    "error[type]:" \
    "expected \`Void\`" \
    "note: trailing \`;\` turns this expression into a statement returning \`Void\`; remove \`;\` to return its value"

# Negative: multiple `..base` spreads in one record update
cat > "$TMP_DIR/neg_multi_spread.sdr" << 'EOF'
data Pt { x: Int, y: Int }
def main(): Void = {
    let p = Pt { x: 1, y: 2 };
    let _ = Pt { ..p, x: 3, ..p };
    ()
}
EOF
assert_diag "neg_multi_spread" "$TMP_DIR/neg_multi_spread.sdr" \
    "error[syntax]: multiple '..base' expressions in record update"

# =========================================================================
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
# 5. Monomorphization Recursion Depth Guard (Direct & Mutual Polymorphic Recursion)
# =========================================================================
cat > "$TMP_DIR/poly_rec_direct.sdr" << 'EOF'
def (Eq a) => dive(n: Int, x: a): Int =
    if (n <= 0) 0 else 1 + dive(n - 1, Some(x))

def main(): Void = {
    let _ = dive(2, 1);
    ()
}
EOF
set +e
MONO_DIR_OUT="$("$ABS_SIDRA" --no-project -e "$TMP_DIR/poly_rec_direct.sdr" 2>&1)"
MONO_DIR_RC=$?
set -e
if [ "$MONO_DIR_RC" -eq 0 ] \
    || ! printf '%s\n' "$MONO_DIR_OUT" | grep -Fq "error[monomorphize]: monomorphization recursion limit (128) exceeded for \`dive\`" \
    || ! printf '%s\n' "$MONO_DIR_OUT" | grep -Fq "polymorphic recursion or type expansion exceeded monomorphization limit"; then
    echo "FAIL [mono_poly_rec_direct]: expected monomorphize depth error, rc=$MONO_DIR_RC out=$MONO_DIR_OUT" >&2
    exit 1
fi
echo "PASS [mono_poly_rec_direct]: caught direct polymorphic recursion cleanly without hang"

cat > "$TMP_DIR/poly_rec_mutual.sdr" << 'EOF'
def (Eq a) => ping(n: Int, x: a): Int =
    if (n <= 0) 0 else 1 + pong(n - 1, Some(x))

def (Eq a) => pong(n: Int, x: a): Int =
    if (n <= 0) 0 else 1 + ping(n - 1, Some(x))

def main(): Void = {
    let _ = ping(2, 1);
    ()
}
EOF
set +e
MONO_OUT="$("$ABS_SIDRA" --no-project -e "$TMP_DIR/poly_rec_mutual.sdr" 2>&1)"
MONO_RC=$?
set -e
if [ "$MONO_RC" -eq 0 ] \
    || ! printf '%s\n' "$MONO_OUT" | grep -Fq "error[monomorphize]: monomorphization recursion limit (128) exceeded for \`ping\`" \
    || ! printf '%s\n' "$MONO_OUT" | grep -Fq "polymorphic recursion or type expansion exceeded monomorphization limit"; then
    echo "FAIL [mono_poly_rec_mutual]: expected monomorphize depth error, rc=$MONO_RC out=$MONO_OUT" >&2
    exit 1
fi
echo "PASS [mono_poly_rec_mutual]: caught mutual polymorphic recursion cleanly without hang"

# =========================================================================
# 6. Diagnostic Snapshot Tests: Secondary Spans, Levenshtein, Concept Chains
# =========================================================================

# 6a. Secondary span provenance on return annotation mismatch
cat > "$TMP_DIR/diag_ret_origin.sdr" << 'EOF'
def compute(): Int = {
    let x = 1;
    "oops"
}
def main(): Void = ()
EOF
assert_diag "diag_ret_origin" "$TMP_DIR/diag_ret_origin.sdr" \
    "error[type]: \`\"oops\"\` has type \`String\`, expected \`Int\`" \
    "note: expected \`Int\` because of return type annotation (" \
    "line 1: def compute(): Int = {"

# 6b. Secondary span provenance on `if` branch mismatch
cat > "$TMP_DIR/diag_if_origin.sdr" << 'EOF'
def pick(c: Bool): Int = {
    let v = if (c) {
        42
    } else {
        "nope"
    };
    v
}
def main(): Void = ()
EOF
assert_diag "diag_if_origin" "$TMP_DIR/diag_if_origin.sdr" \
    "error[type]:" \
    "note: \`if\` branches must have compatible types; \`then\` branch has type \`Int\` ("

# 6c. Secondary span provenance on `match` arm mismatch
cat > "$TMP_DIR/diag_match_origin.sdr" << 'EOF'
def pick(x: Int): Int = match x {
    0 -> 1,
    _ -> "bad",
}
def main(): Void = ()
EOF
assert_diag "diag_match_origin" "$TMP_DIR/diag_match_origin.sdr" \
    "error[type]:" \
    "note: \`match\` arms must have compatible types; first arm has type \`Int\` ("

# 6d. Secondary span provenance on list element mismatch
cat > "$TMP_DIR/diag_list_origin.sdr" << 'EOF'
def badList(): Void = {
    let _ = [1, "bad"];
    ()
}
def main(): Void = ()
EOF
assert_diag "diag_list_origin" "$TMP_DIR/diag_list_origin.sdr" \
    "error[type]:" \
    "note: list elements must have the same type; first element has type \`Int\` ("

# 6e. Secondary span provenance on call argument mismatch
cat > "$TMP_DIR/diag_call_origin.sdr" << 'EOF'
def takesInt(n: Int): Int = n + 1
def main(): Void = {
    let _ = takesInt("wrong");
    ()
}
EOF
assert_diag "diag_call_origin" "$TMP_DIR/diag_call_origin.sdr" \
    "error[type]: \`\"wrong\"\` has type \`String\`, expected \`Int\`" \
    "note: argument 1 in call to \`takesInt\` ("

# 6f. Levenshtein fuzzy suggestion for unbound local variable
cat > "$TMP_DIR/diag_typo_local.sdr" << 'EOF'
def main(): Void = {
    let totalCount = 10;
    let _ = totalCoumt + 1;
    ()
}
EOF
assert_diag "diag_typo_local" "$TMP_DIR/diag_typo_local.sdr" \
    "error[type]: undefined name \`totalCoumt\`" \
    "hint: did you mean \`totalCount\`?"

# 6g. Levenshtein fuzzy suggestion for unbound top-level function & prelude
cat > "$TMP_DIR/diag_typo_fn.sdr" << 'EOF'
def computeTotal(x: Int): Int = x + 1
def main(): Void = {
    let _ = computeTotl(1);
    ()
}
EOF
assert_diag "diag_typo_fn" "$TMP_DIR/diag_typo_fn.sdr" \
    "error[type]: undefined name \`computeTotl\`" \
    "hint: did you mean \`computeTotal\`?"

cat > "$TMP_DIR/diag_typo_prelude.sdr" << 'EOF'
def main(): Void = {
    let _ = strln("hi");
    ()
}
EOF
assert_diag "diag_typo_prelude" "$TMP_DIR/diag_typo_prelude.sdr" \
    "error[type]: undefined name \`strln\`" \
    "hint: did you mean \`strLen\`?"

# 6h. Levenshtein fuzzy suggestion for unknown record field (.field, literal, update, pattern)
cat > "$TMP_DIR/diag_typo_field_dot.sdr" << 'EOF'
data Profile { userName: String, userAge: Int }
def get(p: Profile): String = p.usrName
def main(): Void = ()
EOF
assert_diag "diag_typo_field_dot" "$TMP_DIR/diag_typo_field_dot.sdr" \
    "has no field \`usrName\`" \
    "hint: did you mean \`userName\`?"

cat > "$TMP_DIR/diag_typo_field_init.sdr" << 'EOF'
data Profile { userName: String, userAge: Int }
def mk(): Profile = Profile { usrName: "a", userAge: 1 }
def main(): Void = ()
EOF
assert_diag "diag_typo_field_init" "$TMP_DIR/diag_typo_field_init.sdr" \
    "has no field 'usrName'" \
    "hint: did you mean \`userName\`?"

cat > "$TMP_DIR/diag_typo_field_update.sdr" << 'EOF'
data Profile { userName: String, userAge: Int }
def upd(p: Profile): Profile = Profile { usrName: "b", ..p }
def main(): Void = ()
EOF
assert_diag "diag_typo_field_update" "$TMP_DIR/diag_typo_field_update.sdr" \
    "has no field 'usrName'" \
    "hint: did you mean \`userName\`?"

# 6i. Concept derivation chain (`Eq (List (Option NoEq))` -> `Eq (Option NoEq)` -> `Eq NoEq`)
cat > "$TMP_DIR/diag_concept_chain.sdr" << 'EOF'
use std.list.listLen
use std.option.Option
data NoEq { x: Int }
def sameLists(a: List (Option NoEq), b: List (Option NoEq)): Bool = a == b
def main(): Void = ()
EOF
assert_diag "diag_concept_chain" "$TMP_DIR/diag_concept_chain.sdr" \
    "No instance of 'Eq' for (NoEq)" \
    "note: required for \`Eq (std.option.Option NoEq)\`" \
    "note: required for \`Eq (List (std.option.Option NoEq))\`" \
    "hint: consider adding \`: Eq\` to \`data NoEq\`"

# 6j. Send derivation chain (`Send (List (Cell Int))` -> `Cell Int`)
cat > "$TMP_DIR/diag_send_chain.sdr" << 'EOF'
def (Send a) => sendOnly(x: a): Void = ()
def bad(xs: List (Cell Int)): Void = sendOnly(xs)
def main(): Void = ()
EOF
assert_diag "diag_send_chain" "$TMP_DIR/diag_send_chain.sdr" \
    "No instance of 'Send' for non-thread-safe type 'Cell Int'" \
    "note: required for \`Send (List (Cell Int))\`"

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

cat > "$TMP_DIR/mono_type_size.sdr" << 'EOF'
data Pair a b : Eq { Pair(a, b) }
def (Eq a) => dbl(n: Int, x: a): Int =
    if (n <= 0) 0 else 1 + dbl(n - 1, Pair(x, x))
def main(): Int = dbl(20, 1)
EOF
set +e
MONO_SZ_OUT="$("$ABS_SIDRA" --no-project --no-cache -e "$TMP_DIR/mono_type_size.sdr" 2>&1)"
MONO_SZ_RC=$?
set -e
if [ "$MONO_SZ_RC" -eq 0 ] \
    || ! printf '%s\n' "$MONO_SZ_OUT" | grep -Fq "error[monomorphize]: monomorphization type size limit (2048 nodes) exceeded for \`dbl\`"; then
    echo "FAIL [mono_type_size]: expected type-size limit error, rc=$MONO_SZ_RC out=$MONO_SZ_OUT" >&2
    exit 1
fi
echo "PASS [mono_type_size]: caught exponential Pair-doubling type size expansion"

cat > "$TMP_DIR/mono_finite_poly.sdr" << 'EOF'
def (Eq a) => step(n: Int, x: a): String =
    if (n <= 0) "ok"
    else if (x == x) step(n - 1, "done")
    else "bad"
def main(): Void = printLn(step(3, 1))
EOF
"$ABS_SIDRA" build --no-project --no-cache --runtime "$ABS_RT" "$TMP_DIR/mono_finite_poly.sdr" -o "$TMP_DIR/mono_finite_poly$EXE_EXT"
assert_eq "mono_finite_poly" "ok" "$("$TMP_DIR/mono_finite_poly$EXE_EXT")"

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

cat > "$TMP_DIR/fmt_paren_minus.sdr" << 'EOF'
def f(x: Int, flag: Bool): Int = {
    if (x + 2) - 3 > 0 {
        if (flag) -3 else 2
    } else {
        0
    }
}
EOF
FMT_PAREN_OUT="$("$ABS_SIDRA" fmt --stdout "$TMP_DIR/fmt_paren_minus.sdr")"
if ! printf '%s\n' "$FMT_PAREN_OUT" | grep -Fq "if (x + 2) - 3 > 0 {" \
    || ! printf '%s\n' "$FMT_PAREN_OUT" | grep -Fq "if (flag) -3 else 2"; then
    echo "FAIL [fmt_paren_cond_minus]: unexpected fmt output: $FMT_PAREN_OUT" >&2
    exit 1
fi
echo "PASS [fmt_paren_cond_minus]: preserved binary minus after paren condition and unary minus in body"

cat > "$TMP_DIR/if_struct_shorthand.sdr" << 'EOF'
use std.str.intToStr
data P { n: Int }
def test(n: Int): Int = if P { n }.n == 3 { 1 } else { 0 }
def main(): Void = printLn(intToStr(test(3)) + "|" + intToStr(test(2)))
EOF
"$ABS_SIDRA" build --no-project --no-cache --runtime "$ABS_RT" "$TMP_DIR/if_struct_shorthand.sdr" -o "$TMP_DIR/if_struct_shorthand$EXE_EXT"
assert_eq "if_struct_shorthand" "1|0" "$("$TMP_DIR/if_struct_shorthand$EXE_EXT")"

# 7c. Blocker 3: stratified field resolution (chained + same-base both orders + genuine ambiguity)
cat > "$TMP_DIR/field_stratified.sdr" << 'EOF'
use std.str.intToStr
data A { uniqueInner: Int, value: Int }
data B { value: Int }
data Holder { holderInner: A }

def readChain(x) = x.holderInner.value
def readOrder1(x) = x.uniqueInner + x.value
def readOrder2(x) = x.value + x.uniqueInner

def main(): Void = {
    let a = A { uniqueInner: 10, value: 32 };
    let h = Holder { holderInner: a };
    printLn(intToStr(readChain(h)) + "|" + intToStr(readOrder1(a)) + "|" + intToStr(readOrder2(a)))
}
EOF
"$ABS_SIDRA" build --no-project --no-cache --runtime "$ABS_RT" "$TMP_DIR/field_stratified.sdr" -o "$TMP_DIR/field_stratified$EXE_EXT"
assert_eq "field_stratified" "32|42|42" "$("$TMP_DIR/field_stratified$EXE_EXT")"

cat > "$TMP_DIR/field_true_ambig.sdr" << 'EOF'
data A { value: Int }
data B { value: Int }
def bad(x) = x.value
def main(): Void = ()
EOF
assert_diag "field_true_ambig" "$TMP_DIR/field_true_ambig.sdr" \
    "Cannot infer struct type for field '.value'" \
    "multiple structs have field \`value\`"

# 7d. Blocker 4: local let-polymorphism for unique generic struct field + two-struct call-site disambiguation
cat > "$TMP_DIR/let_poly_field.sdr" << 'EOF'
use std.str.intToStr
data Box a { cargo: a }
data Dog { name: String }
data Cat { name: String }

def main(): Void = {
    let get = x -> x.cargo;
    let a: Int = get(Box { cargo: 42 });
    let b: String = get(Box { cargo: "ok" });
    let get2 = x -> x.cargo;
    let c: String = get2(Box { cargo: "first" });
    let d: Int = get2(Box { cargo: 7 });
    let getName = x -> x.name;
    let dn = getName(Dog { name: "rex" });
    let getName2 = x -> x.name;
    let cn = getName2(Cat { name: "mimi" });
    printLn(intToStr(a) + "|" + b + "|" + c + "|" + intToStr(d) + "|" + dn + "|" + cn)
}
EOF
"$ABS_SIDRA" build --no-project --no-cache --runtime "$ABS_RT" "$TMP_DIR/let_poly_field.sdr" -o "$TMP_DIR/let_poly_field$EXE_EXT"
assert_eq "let_poly_field" "42|ok|first|7|rex|mimi" "$("$TMP_DIR/let_poly_field$EXE_EXT")"

# 7e. Blocker 5: deferred numeric literals with Int32/Float32 fields, nested arith, blocks & generic calls
cat > "$TMP_DIR/deferred_num_lits.sdr" << 'EOF'
use std.list.listLen
use std.str.intToStr

data Sample { amount: Int32, rate: Float32 }

def inc(x) = x.amount + 1
def more(x) = 1.0 + x.rate
def nested(x) = (1 + 2) + x.amount
def id(x: a): a = x
def listCount(xs: List a): Int = listLen(xs)

def main(): Void = {
    let s = Sample { amount: 10i32, rate: 2.5f32 };
    let add = x -> x.amount + 1;
    let x32: Int32 = 5i32;
    let f32v: Float32 = 1.5f32;
    let b1 = if true { 0 } else { x32 };
    let b2 = id(if (true) x32 else 0);
    let b3 = id(match true { true -> 0, false -> x32 });
    let b4 = (1 << 2) + x32;
    let cnt = listCount([0, x32]);
    let bf = id(if (true) 0.0 else f32v);
    let r1 = i32ToInt(inc(s));
    let r2 = i32ToInt(add(s));
    let r3 = i32ToInt(nested(s));
    let r4 = i32ToInt(b1 + b2 + b3 + b4);
    let rf = if (more(s) > 3.0f32 && bf < 1.0f32) "f_ok" else "f_bad";
    printLn(intToStr(r1) + "|" + intToStr(r2) + "|" + intToStr(r3) + "|" + intToStr(r4) + "|" + intToStr(cnt) + "|" + rf)
}
EOF
"$ABS_SIDRA" build --no-project --no-cache --runtime "$ABS_RT" "$TMP_DIR/deferred_num_lits.sdr" -o "$TMP_DIR/deferred_num_lits$EXE_EXT"
assert_eq "deferred_num_lits" "11|11|13|14|2|f_ok" "$("$TMP_DIR/deferred_num_lits$EXE_EXT")"

cat > "$TMP_DIR/deferred_num_oob.sdr" << 'EOF'
data Sample { amount: Int32 }
def bad(x) = x.amount + 2147483648
def main(): Void = ()
EOF
assert_diag "deferred_num_oob" "$TMP_DIR/deferred_num_oob.sdr" \
    "out of 32-bit Int32 range"

cat > "$TMP_DIR/deferred_num_i64_no_narrow.sdr" << 'EOF'
data Sample { amount: Int32 }
def bad(x) = x.amount + 1i64
def main(): Void = ()
EOF
assert_diag "deferred_num_i64_no_narrow" "$TMP_DIR/deferred_num_i64_no_narrow.sdr" \
    "No instance of 'Add' for (Int32, Int"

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
pub data T1 : Eq { T1(Int) }
pub def instance_count(): Int = 7
pub def (|>)(x: Int, y: Int): Int = x + y
EOF
cat > "$GLOB_INST_DIR/lib2.sdr" << 'EOF'
pub data T2 : Eq { T2(Int) }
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
    printLn(intToStr(instance_count()) + "|" + (if eqOk { "eq" } else { "no" }))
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
cat > "$TMP_DIR/capture_overgen_1.sdr" << 'EOF'
data Box a { cargo: a }
def bad(x) = {
    let get = () -> x.cargo;
    let a: Int = get();
    let b: String = get();
    (a, b)
}
def main(): Void = { let _ = bad(Box { cargo: 5 }); () }
EOF
assert_diag "capture_overgen_same_body" "$TMP_DIR/capture_overgen_1.sdr" \
    "error[type]: \`get()\` has type \`Int\`, expected \`String\`"

cat > "$TMP_DIR/capture_overgen_2.sdr" << 'EOF'
data Box a { cargo: a }
def bad(x) = {
    let get = () -> x.cargo;
    let a: Int = get();
    a
}
def main(): Void = { let _ = bad(Box { cargo: "s" }); () }
EOF
assert_diag "capture_overgen_caller_mismatch" "$TMP_DIR/capture_overgen_2.sdr" \
    "error[type]:" \
    "has type \`String\`, expected \`Int\`"

cat > "$TMP_DIR/capture_mixed_poly.sdr" << 'EOF'
use std.str.intToStr
data Box a { cargo: a }
def mixedCapture(x) = {
    let g = y -> (x.cargo, y.cargo);
    let p1: (Int, Int) = g(Box { cargo: 10 });
    let p2: (Int, String) = g(Box { cargo: "ok" });
    let (a1, b1) = p1;
    let (a2, b2) = p2;
    intToStr(a1 + a2 + b1) + ":" + b2
}
def main(): Void = printLn(mixedCapture(Box { cargo: 5 }))
EOF
"$ABS_SIDRA" build --no-project --no-cache --runtime "$ABS_RT" "$TMP_DIR/capture_mixed_poly.sdr" -o "$TMP_DIR/capture_mixed_poly$EXE_EXT"
assert_eq "capture_mixed_poly_param" "20:ok" "$("$TMP_DIR/capture_mixed_poly$EXE_EXT")"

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

# 8c. Blocker D (P2): operator section, callee paren, lambda & negative boundary in `if`/`while`
cat > "$TMP_DIR/if_opsection_edges.sdr" << 'EOF'
use std.str.intToStr
def runEdges(flag: Bool, x: Int, y: Int): String = {
    let f = (a: Int) -> a == 3;
    let r1 = if (f)(x) { 1 } else { 0 };
    let r2 = if (==)(x, y) { 1 } else { 0 };
    let fnPick = if (flag) (a: Int) -> a + 1 else (a: Int) -> a - 1;
    let r3 = fnPick(10);
    let r4 = if (flag) (==)(x, y) else false;
    let r5: Int32 = if (flag) -2147483648 else 0;
    let c = cell 0;
    while (@c < 3) (c) <- @c + 1;
    intToStr(r1) + "|" + intToStr(r2) + "|" + intToStr(r3) + "|" + (if r4 { "t" } else { "f" }) + "|" + intToStr(i32ToInt(r5)) + "|" + intToStr(@c)
}
def main(): Void = printLn(runEdges(true, 3, 3))
EOF
"$ABS_SIDRA" build --no-project --no-cache --runtime "$ABS_RT" "$TMP_DIR/if_opsection_edges.sdr" -o "$TMP_DIR/if_opsection_edges$EXE_EXT"
assert_eq "if_opsection_edges" "1|1|11|t|-2147483648|3" "$("$TMP_DIR/if_opsection_edges$EXE_EXT")"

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

# 9a. Blocker 1 (P0): forward-declared function/val `.cargo` inside local `let` must NEVER over-generalize
cat > "$TMP_DIR/fwd_overgen_unann.sdr" << 'EOF'
data Box a { cargo: a }
def bad() = {
    let get = () -> stored().cargo;
    let a: Int = get();
    let b: String = get();
    (a, b)
}
def stored() = Box { cargo: 5 }
def main(): Void = { let _ = bad(); () }
EOF
SIDRA_JOBS=1 assert_diag "fwd_overgen_unann_j1" "$TMP_DIR/fwd_overgen_unann.sdr" \
    "error[type]: \`get()\` has type \`Int\`, expected \`String\`"
SIDRA_JOBS=4 assert_diag "fwd_overgen_unann_j4" "$TMP_DIR/fwd_overgen_unann.sdr" \
    "error[type]: \`get()\` has type \`Int\`, expected \`String\`"

cat > "$TMP_DIR/fwd_overgen_inline_ret.sdr" << 'EOF'
data Box a { cargo: a }
def bad() = {
    let get = () -> stored().cargo;
    let a: Int = get();
    let b: String = get();
    (a, b)
}
def stored(): Box Int = Box { cargo: 5 }
def main(): Void = { let _ = bad(); () }
EOF
assert_diag "fwd_overgen_inline_ret" "$TMP_DIR/fwd_overgen_inline_ret.sdr" \
    "error[type]: \`get()\` has type \`Int\`, expected \`String\`"

cat > "$TMP_DIR/fwd_overgen_inside_let.sdr" << 'EOF'
data Box a { cargo: a }
def bad() = {
    let get = () -> { let v = stored(); v.cargo };
    let a: Int = get();
    let b: String = get();
    (a, b)
}
def stored() = Box { cargo: 5 }
def main(): Void = { let _ = bad(); () }
EOF
assert_diag "fwd_overgen_inside_let" "$TMP_DIR/fwd_overgen_inside_let.sdr" \
    "error[type]: \`get()\` has type \`Int\`, expected \`String\`"

cat > "$TMP_DIR/fwd_overgen_mut_rec.sdr" << 'EOF'
data Box a { cargo: a }
def bad(n: Int) = {
    let get = () -> stored(n).cargo;
    let a: Int = get();
    let b: String = get();
    (a, b)
}
def stored(n: Int) = if (n <= 0) Box { cargo: 5 } else { let _ = bad(n - 1); Box { cargo: 5 } }
def main(): Void = { let _ = bad(0); () }
EOF
assert_diag "fwd_overgen_mut_rec" "$TMP_DIR/fwd_overgen_mut_rec.sdr" \
    "error[type]: \`get()\` has type \`Int\`, expected \`String\`"

cat > "$TMP_DIR/fwd_overgen_global_val.sdr" << 'EOF'
data Box a { cargo: a }
def bad() = {
    let get = () -> gBox.cargo;
    let a: Int = get();
    let b: String = get();
    (a, b)
}
def gBox = Box { cargo: 5 }
def main(): Void = { let _ = bad(); () }
EOF
assert_diag "fwd_overgen_global_val" "$TMP_DIR/fwd_overgen_global_val.sdr" \
    "error[type]: \`get()\` has type \`Int\`, expected \`String\`"

# 9b. Blocker 2 (P1): chained unary prefixes (`-@c`, `!!b`, `!@c`, `~@c`, `--x`, `@@outer <-`) vs custom infix `@@`
cat > "$TMP_DIR/if_chained_unary_vs_infix.sdr" << 'EOF'
use std.str.intToStr
def (@@)(a: Int, b: Int): Bool = a == b
def main(): Void = {
    let c = cell 7;
    let bc = cell false;
    let inner = cell 0;
    let mid = cell inner;
    let outer = cell mid;
    let r1 = if (true) -@c else 5;
    let r2 = if (true) !!true else false;
    let r3 = if (true) !@bc else false;
    let r4 = if (true) ~@c else 0;
    let r5 = if (true) --9 else 0;
    let r6 = if (7) @@ 7 { 1 } else { 0 };
    let r7 = if (true)
        -@c else 0;
    let done = cell false;
    while (!@done) {
        while (@(@(@outer)) < 3) @@outer <- @(@(@outer)) + 1;
        done <- true
    };
    printLn(intToStr(r1) + "|" + (if r2 && r3 { "t" } else { "f" }) + "|" + intToStr(r4) + "|" + intToStr(r5) + "|" + intToStr(r6) + "|" + intToStr(r7) + "|" + intToStr(@inner))
}
EOF
"$ABS_SIDRA" build --no-project --no-cache --runtime "$ABS_RT" "$TMP_DIR/if_chained_unary_vs_infix.sdr" -o "$TMP_DIR/if_chained_unary_vs_infix$EXE_EXT"
assert_eq "if_chained_unary_vs_infix" "-7|t|-8|9|1|-7|3" "$("$TMP_DIR/if_chained_unary_vs_infix$EXE_EXT")"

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
# 10. Round 4 Regression Guards (Cross-Line Custom Infix vs Unary Prefix Chain
#     in `if`/`while`, `fmt` Roundtrip, and Int32 Overflow Diagnostic)
# =========================================================================

cat > "$TMP_DIR/if_while_newline_infix.sdr" << 'EOF'
use std.str.intToStr
def (@@)(a: Int, b: Int): Bool = a == b
def (~~)(a: Int, b: Int): Bool = a == b
def (--)(a: Int, b: Int): Bool = a == b
def (!!)(a: Int, b: Int): Bool = a == b

def main(): Void = {
    let r1 = if (7)
        @@ 7 { 1 } else { 0 };
    let r2 = if (7)
        ~~ 7 { 1 } else { 0 };
    let r3 = if (7)
        -- 7 { 1 } else { 0 };
    let r4 = if (7)
        !! 7 { 1 } else { 0 };
    let r5 = if (5)
        - 2 > 0 { 1 } else { 0 };
    let c = cell 0;
    while (@c)
        @@ 0 { c <- 1 };
    let inner = cell 0;
    let mid = cell inner;
    let outer = cell mid;
    let k = cell 0;
    while (@k < 2) {
        if (true)
            @@outer <- @inner + 1;
        k <- @k + 1
    };
    let r6 = if (true)
        -@c else 9;
    let r7 = if (true)
        @c else 9;
    printLn(intToStr(r1) + "|" + intToStr(r2) + "|" + intToStr(r3) + "|" + intToStr(r4) + "|" + intToStr(r5) + "|" + intToStr(@c) + "|" + intToStr(@inner) + "|" + intToStr(r6) + "|" + intToStr(r7))
}
EOF
"$ABS_SIDRA" build --no-project --no-cache --runtime "$ABS_RT" "$TMP_DIR/if_while_newline_infix.sdr" -o "$TMP_DIR/if_while_newline_infix$EXE_EXT"
assert_eq "if_while_newline_infix" "1|1|1|1|1|1|2|-1|1" "$("$TMP_DIR/if_while_newline_infix$EXE_EXT")"

"$ABS_SIDRA" fmt --stdout "$TMP_DIR/if_while_newline_infix.sdr" > "$TMP_DIR/if_while_newline_infix_fmt1.sdr"
"$ABS_SIDRA" fmt --stdout "$TMP_DIR/if_while_newline_infix_fmt1.sdr" > "$TMP_DIR/if_while_newline_infix_fmt2.sdr"
diff -u "$TMP_DIR/if_while_newline_infix_fmt1.sdr" "$TMP_DIR/if_while_newline_infix_fmt2.sdr"
"$ABS_SIDRA" build --no-project --no-cache --runtime "$ABS_RT" "$TMP_DIR/if_while_newline_infix_fmt1.sdr" -o "$TMP_DIR/if_while_newline_infix_fmt$EXE_EXT"
assert_eq "if_while_newline_infix_fmt" "1|1|1|1|1|1|2|-1|1" "$("$TMP_DIR/if_while_newline_infix_fmt$EXE_EXT")"

cat > "$TMP_DIR/if_chained_unary_i32_oob.sdr" << 'EOF'
def bad(flag: Bool): Int32 = if (flag) ~-2147483649i32 else 0i32
def main(): Void = ()
EOF
assert_diag "if_chained_unary_i32_oob" "$TMP_DIR/if_chained_unary_i32_oob.sdr" \
    "out of 32-bit Int32 range"

# =========================================================================
# 11. Round 5 Regression Guards (Single-Field Struct Shorthand Inside
#     Cross-Line / Same-Line Unary `if`/`while` Branches vs True Block Bodies)
# =========================================================================

cat > "$TMP_DIR/if_while_struct_shorthand_unary.sdr" << 'EOF'
use std.str.intToStr
data Box : Eq { value: Int }
data Tag { Ready, Done }

def (@@)(a: Int, b: Tag): Bool = match b { Ready -> a == 1, Done -> false }

def fNeg(flag: Bool, c: Cell Int, x: Box, value: Int): Bool =
    if (flag)
        -@c == 0 && Box { value } == x else false

def fNotNot(flag: Bool, b: Bool, x: Box, value: Int): Bool =
    if (flag)
        !!b && Box { value } == x else false

def fRhsBox(flag: Bool, c: Cell Int, x: Box, value: Int): Bool =
    if (flag)
        -@c == 0 && x == Box { value } else false

def fUnparenCmp(x: Box, value: Int): Int =
    if Box { value } == x { 1 } else { 0 }

def fTrueBlock(n: Int, value: Int): Int = if (n)
    @@ Ready { value } else 0

def gWhileFlag: Cell Bool = cell true
def gWhileRes: Cell String = cell "bad"
def (<+>)(a: Int, b: Box): Void = {
    gWhileFlag <- false;
    gWhileRes <- if (a == b.value) "ok" else "bad"
}
def runWhileShort(c: Cell Int, value: Int): Void = {
    while (@gWhileFlag)
        -@c <+> Box { value }
}

def main(): Void = {
    let b1 = Box { value: 1 };
    let r1 = if (fNeg(true, cell 0, b1, 1)) "1" else "0";
    let r2 = if (fNotNot(true, true, b1, 1)) "1" else "0";
    let r3 = if (fRhsBox(true, cell 0, b1, 1)) "1" else "0";
    let r4 = intToStr(fUnparenCmp(b1, 1));
    let r5 = intToStr(fTrueBlock(1, 7)) + ":" + intToStr(fTrueBlock(2, 7));
    runWhileShort(cell 2, -2);
    printLn(r1 + "|" + r2 + "|" + r3 + "|" + r4 + "|" + r5 + "|" + @gWhileRes)
}
EOF
"$ABS_SIDRA" build --no-project --no-cache --runtime "$ABS_RT" "$TMP_DIR/if_while_struct_shorthand_unary.sdr" -o "$TMP_DIR/if_while_struct_shorthand_unary$EXE_EXT"
assert_eq "if_while_struct_shorthand_unary" "1|1|1|1|7:0|ok" "$("$TMP_DIR/if_while_struct_shorthand_unary$EXE_EXT")"

"$ABS_SIDRA" fmt --stdout "$TMP_DIR/if_while_struct_shorthand_unary.sdr" > "$TMP_DIR/if_while_struct_shorthand_unary_fmt1.sdr"
"$ABS_SIDRA" fmt --stdout "$TMP_DIR/if_while_struct_shorthand_unary_fmt1.sdr" > "$TMP_DIR/if_while_struct_shorthand_unary_fmt2.sdr"
diff -u "$TMP_DIR/if_while_struct_shorthand_unary_fmt1.sdr" "$TMP_DIR/if_while_struct_shorthand_unary_fmt2.sdr"
"$ABS_SIDRA" build --no-project --no-cache --runtime "$ABS_RT" "$TMP_DIR/if_while_struct_shorthand_unary_fmt1.sdr" -o "$TMP_DIR/if_while_struct_shorthand_unary_fmt$EXE_EXT"
assert_eq "if_while_struct_shorthand_unary_fmt" "1|1|1|1|7:0|ok" "$("$TMP_DIR/if_while_struct_shorthand_unary_fmt$EXE_EXT")"

# =========================================================================
# 12. Round 6 Regression Guards (Whitespace-Independent `fmt` Semantic
#     Invariance & Outer Infix After `for`/`if`/`while` `{ tick }` Blocks)
# =========================================================================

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

cat > "$TMP_DIR/r6_flip_cross.sdr" << 'EOF'
data Box { value: Bool }
def (!!)(a: Bool, b: t): Bool = a
def test(flag: Bool, b: Bool, value: Bool): Bool =
    if (flag)
        !! b !! Box { value } else false
def main(): Void = printLn(if (test(true, true, false)) "true" else "false")
EOF
assert_fmt_invariant "r6_flip_cross" "$TMP_DIR/r6_flip_cross.sdr" "false"

cat > "$TMP_DIR/r6_flip_inline.sdr" << 'EOF'
data Box { value: Bool }
def (!!)(a: Bool, b: t): Bool = a
def test(flag: Bool, b: Bool, value: Bool): Bool =
    if (flag) !!b !! Box { value } else false
def main(): Void = printLn(if (test(true, true, false)) "true" else "false")
EOF
assert_fmt_invariant "r6_flip_inline" "$TMP_DIR/r6_flip_inline.sdr" "false"

cat > "$TMP_DIR/r6_dual_cross.sdr" << 'EOF'
data Box { value: Bool }
def (@@)(a: Bool, b: Cell (Cell Bool)): Bool = a
def (===)(a: Int, b: t): Bool = true
def test(flag: Bool, z: Cell (Cell Bool), value: Bool): Bool =
    if (flag)
        @@ z && 0 === Box { value } else false
def main(): Void = printLn(if (test(true, cell (cell true), false)) "true" else "false")
EOF
assert_fmt_invariant "r6_dual_cross" "$TMP_DIR/r6_dual_cross.sdr" "false"

cat > "$TMP_DIR/r6_minus_spaced.sdr" << 'EOF'
data Tag : Eq { Ready, Done }
def test(n: Int, tag: Tag, value: Int): Int =
    if (n)
        - 1 == 0 && tag == Ready { value } else 0
def main(): Void = printLn(if (test(1, Ready, 7) == 7 && test(2, Ready, 7) == 0) "ok" else "bad")
EOF
assert_fmt_invariant "r6_minus_spaced" "$TMP_DIR/r6_minus_spaced.sdr" "ok"

cat > "$TMP_DIR/r6_minus_tight.sdr" << 'EOF'
data Tag : Eq { Ready, Done }
def test(n: Int, tag: Tag, value: Int): Int =
    if (n)
        -1 == 0 && tag == Ready { value } else 0
def main(): Void = printLn(if (test(1, Ready, 7) == 7 && test(2, Ready, 7) == 0) "ok" else "bad")
EOF
assert_fmt_invariant "r6_minus_tight" "$TMP_DIR/r6_minus_tight.sdr" "ok"

cat > "$TMP_DIR/r6_outer_infix_after_blocks.sdr" << 'EOF'
use std.str.intToStr
data Tag : Eq { Ready, Done }
data Box : Eq { value: Int }
def (<+>)(x: Void, y: Int): Int = y
def fFor(tick: Void): Int = for _ in Nil { tick } <+> 7
def fIf(t: Tag, tick: Void): Int = if t == Ready { tick } <+> 8
def fWhile(t: Tag, tick: Void): Int = while t == Done { tick } <+> 9
def fCondStruct(x: Box, value: Int): Int = if Box { value } == x { 1 } else { 0 }
def main(): Void = printLn(intToStr(fFor(())) + "|" + intToStr(fIf(Ready, ())) + "|" + intToStr(fWhile(Ready, ())) + "|" + intToStr(fCondStruct(Box { value: 5 }, 5)))
EOF
assert_fmt_invariant "r6_outer_infix_after_blocks" "$TMP_DIR/r6_outer_infix_after_blocks.sdr" "7|8|9|1"

# =========================================================================
# 13. Round 7 Regression Guards (Outer Infix with `match`/Shorthand RHS,
#     Branch-End Single-Field Struct Shorthand, Builtin `-` + Bool LHS,
#     and Linear-Time Chained Shorthand Lookahead)
# =========================================================================

cat > "$TMP_DIR/r7_afterfor_match.sdr" << 'EOF'
def (<+>)(x: Void, y: Int): Int = y
def test(tick: Void): Int = for _ in Nil { tick } <+> match true { true -> 7, false -> 0 }
def main(): Void = printLn(if (test(()) == 7) "ok" else "bad")
EOF
assert_fmt_invariant "r7_afterfor_match" "$TMP_DIR/r7_afterfor_match.sdr" "ok"

cat > "$TMP_DIR/r7_after_match.sdr" << 'EOF'
data Tag : Eq { Ready, Done }
def (<+>)(x: Void, y: Int): Int = y
def test(t: Tag, tick: Void): Int = if t == Ready { tick } <+> match true { true -> 7, false -> 0 }
def main(): Void = printLn(if (test(Ready, ()) == 7) "ok" else "bad")
EOF
assert_fmt_invariant "r7_after_match" "$TMP_DIR/r7_after_match.sdr" "ok"

cat > "$TMP_DIR/r7_afterloop_match.sdr" << 'EOF'
data Tag : Eq { Ready, Done }
def (<+>)(x: Void, y: Int): Int = y
def test(t: Tag, tick: Void): Int = while t == Ready { tick } <+> match true { true -> 7, false -> 0 }
def main(): Void = printLn(if (test(Done, ()) == 7) "ok" else "bad")
EOF
assert_fmt_invariant "r7_afterloop_match" "$TMP_DIR/r7_afterloop_match.sdr" "ok"

cat > "$TMP_DIR/r7_afterbox.sdr" << 'EOF'
data Box { value: Int }
def (<+>)(x: Void, y: Box): Int = y.value
def test(tick: Void, value: Int): Int = for _ in Nil { tick } <+> Box { value }
def main(): Void = printLn(if (test((), 7) == 7) "ok" else "bad")
EOF
assert_fmt_invariant "r7_afterbox" "$TMP_DIR/r7_afterbox.sdr" "ok"

cat > "$TMP_DIR/r7_afterfor_mparen.sdr" << 'EOF'
def (<+>)(x: Void, y: Int): Int = y
def test(tick: Void): Int = for _ in Nil { tick } <+> (match true { true -> 7, false -> 0 })
def main(): Void = printLn(if (test(()) == 7) "ok" else "bad")
EOF
assert_fmt_invariant "r7_afterfor_mparen" "$TMP_DIR/r7_afterfor_mparen.sdr" "ok"

cat > "$TMP_DIR/r7_abox_full.sdr" << 'EOF'
data Box { value: Int }
def (<+>)(x: Void, y: Box): Int = y.value
def test(tick: Void, value: Int): Int = for _ in Nil { tick } <+> Box { value: value }
def main(): Void = printLn(if (test((), 7) == 7) "ok" else "bad")
EOF
assert_fmt_invariant "r7_abox_full" "$TMP_DIR/r7_abox_full.sdr" "ok"

cat > "$TMP_DIR/r7_rhs.sdr" << 'EOF'
data Box : Eq { value: Int }
def f(flag: Bool, c: Cell Int, x: Box, value: Int): Bool =
    if (flag)
        -@c == 0 && x == Box { value } else false
def main(): Void = printLn(if (f(true, cell 0, Box { value: 1 }, 1)) "ok" else "bad")
EOF
assert_fmt_invariant "r7_rhs" "$TMP_DIR/r7_rhs.sdr" "ok"

cat > "$TMP_DIR/r7_shortwhile.sdr" << 'EOF'
data Box { value: Int }
def flag: Cell Bool = cell true
def (<+>)(a: Int, b: Box): Void = {
    flag <- false;
    printLn(if (a == b.value) "ok" else "bad")
}
def run(c: Cell Int, value: Int): Void = {
    while (@flag)
        -@c <+> Box { value }
}
def main(): Void = run(cell 2, -2)
EOF
assert_fmt_invariant "r7_shortwhile" "$TMP_DIR/r7_shortwhile.sdr" "ok"

cat > "$TMP_DIR/r7_rhs_paren.sdr" << 'EOF'
data Box : Eq { value: Int }
def f(flag: Bool, c: Cell Int, x: Box, value: Int): Bool =
    if (flag)
        -@c == 0 && x == (Box { value }) else false
def main(): Void = printLn(if (f(true, cell 0, Box { value: 1 }, 1)) "ok" else "bad")
EOF
assert_fmt_invariant "r7_rhs_paren" "$TMP_DIR/r7_rhs_paren.sdr" "ok"

cat > "$TMP_DIR/r7_whilefull.sdr" << 'EOF'
data Box { value: Int }
def flag: Cell Bool = cell true
def (<+>)(a: Int, b: Box): Void = {
    flag <- false;
    printLn(if (a == b.value) "ok" else "bad")
}
def run(c: Cell Int, value: Int): Void = {
    while (@flag)
        -@c <+> Box { value: value }
}
def main(): Void = run(cell 2, -2)
EOF
assert_fmt_invariant "r7_whilefull" "$TMP_DIR/r7_whilefull.sdr" "ok"

cat > "$TMP_DIR/r7_extended_edges.sdr" << 'EOF'
use std.str.intToStr
data Tag : Eq { Ready, Done }
data Box : Eq { value: Int }
data FlagWrap { flag: Bool }

def (<+>)(x: Void, y: Box): Int = y.value
def (<*>)(x: Void, y: Int): Int = y

def fIfBox(t: Tag, tick: Void, value: Int): Int = if t == Ready { tick } <+> Box { value }
def fWhileBox(t: Tag, tick: Void, value: Int): Int = while t == Done { tick } <+> Box { value }
def fForMatchBox(tick: Void, value: Int): Int = for _ in Nil { tick } <*> match Box { value } { Box { value } -> value }
def fForIf(tick: Void): Int = for _ in Nil { tick } <*> if true { 7 } else { 0 }
def fMinusBoolField(w: FlagWrap, n: Int, x: Box, value: Int): Bool =
    if (w.flag)
        -n == -5 && x == Box { value } else false
def fParenCallBool(flag: Bool, x: Box, value: Int): Bool =
    if (flag) (x) == Box { value } else false
def fMinI32Box(flag: Bool, x: Box, value: Int): Bool =
    if (flag)
        -2147483648i32 < 0i32 && x == Box { value } else false
def fChainBoxes(value: Int): Int =
    if Box { value } == Box { value } && Box { value } == Box { value } { 1 } else { 0 }

def main(): Void = {
    let b = Box { value: 7 };
    let r1 = intToStr(fIfBox(Ready, (), 7));
    let r2 = intToStr(fWhileBox(Ready, (), 8));
    let r3 = intToStr(fForMatchBox((), 9));
    let r4 = intToStr(fForIf(()));
    let r5 = if (fMinusBoolField(FlagWrap { flag: true }, 5, b, 7)) "1" else "0";
    let r6 = if (fParenCallBool(true, b, 7)) "1" else "0";
    let r7 = if (fMinI32Box(true, b, 7)) "1" else "0";
    let r8 = intToStr(fChainBoxes(7));
    printLn(r1 + "|" + r2 + "|" + r3 + "|" + r4 + "|" + r5 + "|" + r6 + "|" + r7 + "|" + r8)
}
EOF
assert_fmt_invariant "r7_extended_edges" "$TMP_DIR/r7_extended_edges.sdr" "7|8|9|7|1|1|1|1"

# =========================================================================
# 14. Round 8 Regression Guards (Single-Pass Nested `ExAmbigCond` O(N),
#     `?` Desugaring in `ExAmbigCond`/`ApfTry`, Forward Operator/Predicate
#     Order Invariance, Adjacent Struct + Single-Ident Block, Hex Minus
#     Symmetry, and O(N) Flat Shorthand Chain Lookahead)
# =========================================================================

cat > "$TMP_DIR/r8_try_suite.sdr" << 'EOF'
data Tag : Eq { Ready, Done }
data Box : Eq { value: Int }
def hits: Cell Int = cell 0
def step(n: Int): Option Int = { hits <- @hits + 1; if (n < 0) None else Some(n) }
def stepPos(n: Int): Option Int = { hits <- @hits + 1; if (n <= 0) None else Some(n) }
def stepTag(n: Int): Option Tag = if (n < 0) None else Some(Ready)
def stepRes(n: Int): Result Int String = if (n < 0) Err("neg") else Ok(n)
def (@@)(a: Int, b: Tag): Bool = match b { Ready -> a > 0, Done -> false }

def fPlainTry(n: Int, t: Tag, value: Int): Option Int =
    Some(if (n) - 1 == 0 && t == Ready { value } else step(n)?)

def fTryLhs(n: Int, value: Int): Option Int =
    Some(if (step(n)?) @@ Ready { value } else 0)

def fTryElse(n: Int, value: Int): Option Int =
    Some(if (n) @@ Ready { value } else step(n)?)

def fTryLoop(cnt: Cell Int, tick: Void): Option Int = {
    while (stepPos(@cnt)?) @@ Ready {
        cnt <- @cnt - 1;
        tick
    };
    Some(7)
}

def fTryResult(n: Int, value: Int): Result Int String =
    Ok(if (stepRes(n)?) @@ Ready { value } else 0)

def fTryCallPrimary(n: Int, value: Int): Option Int =
    Some(if (stepTag)(n)? == Ready { value } else 0)

def fTryCallAlt(flag: Bool, n: Int, x: Box, value: Int): Option Bool =
    Some(if (flag) (step(n))? == 0 && x == Box { value } else false)

def main(): Void = {
    hits <- 0;
    let ok1 = match fPlainTry(1, Ready, 7) { Some(7) -> @hits == 0, _ -> false };
    let ok2 = match fPlainTry(-1, Done, 7) { None -> @hits == 1, _ -> false };
    let ok3 = match fTryLhs(1, 7) { Some(7) -> true, _ -> false };
    let ok4 = match fTryLhs(-1, 7) { None -> true, _ -> false };
    let ok5 = match fTryElse(1, 7) { Some(7) -> true, _ -> false };
    let ok6 = match fTryElse(-1, 7) { None -> true, _ -> false };
    hits <- 0;
    let c = cell 2;
    let ok7 = match fTryLoop(c, ()) { None -> @hits == 3, _ -> false };
    let ok8 = match fTryResult(1, 7) { Ok(7) -> true, _ -> false };
    let ok9 = match fTryResult(-1, 7) { Err("neg") -> true, _ -> false };
    let ok10 = match fTryCallPrimary(1, 7) { Some(7) -> true, _ -> false };
    let ok11 = match fTryCallPrimary(-1, 7) { None -> true, _ -> false };
    let ok12 = match fTryCallAlt(true, 0, Box { value: 1 }, 1) { Some(true) -> true, _ -> false };
    let ok13 = match fTryCallAlt(true, -1, Box { value: 1 }, 1) { None -> true, _ -> false };
    let ok14 = match fTryCallAlt(false, -1, Box { value: 1 }, 1) { Some(false) -> true, _ -> false };
    printLn(if (ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7 && ok8 && ok9 && ok10 && ok11 && ok12 && ok13 && ok14) "ok" else "bad")
}
EOF
assert_fmt_invariant "r8_try_suite" "$TMP_DIR/r8_try_suite.sdr" "ok"

cat > "$TMP_DIR/r8_adjacent_struct_block.sdr" << 'EOF'
data Tag : Eq { Ready, Done }
data Box : Eq { value: Tag }
data IBox : Eq { value: Int }

def fWhile(value: Tag, tick: Void): Void =
    while Box { value }.value == Done { tick }

def fIfNoElse(value: Tag, tick: Void): Void =
    if Box { value }.value == Done { tick }

def fDouble(flag: Bool, c: Cell Int, value: Int): Bool =
    if (flag) -@c == 0 && IBox { value } == IBox { value } else false

def main(): Void = {
    fWhile(Ready, ());
    fIfNoElse(Ready, ());
    printLn(if (fDouble(true, cell 0, 1)) "ok" else "bad")
}
EOF
assert_fmt_invariant "r8_adjacent_struct_block" "$TMP_DIR/r8_adjacent_struct_block.sdr" "ok"

cat > "$TMP_DIR/r8_forward_order.sdr" << 'EOF'
data Box : Eq { value: Int }

def fLateOp(flag: Bool, c: Cell Int, x: Box, value: Int): Bool =
    if (flag)
        -@c == 0 && x == Box { value } else false

def fLateBoolMismatch(flag: Bool, c: Cell Int, x: Box, value: Int): Bool =
    if (flag)
        ~@c == -1 && x == Box { value } else false

def fLatePred(n: Int, x: Box, value: Int): Bool =
    if (isOnExplicit()) -n == 0 && x == Box { value } else false

def fLatePredUnann(n: Int, x: Box, value: Int): Bool =
    if (isOnUnann()) -n == 0 && x == Box { value } else false

def fLatePartialOp(flag: Bool, c: Cell Bool, x: Box, value: Int): Bool =
    if (flag)
        !@c == false && x == Box { value } else false

def main(): Void = {
    let b = Box { value: 1 };
    let ok1 = fLateOp(true, cell 0, b, 1);
    let ok2 = fLateBoolMismatch(true, cell 0, b, 1);
    let ok3 = fLatePred(0, b, 1);
    let ok4 = fLatePredUnann(0, b, 1);
    let ok5 = fLatePartialOp(true, cell true, b, 1);
    printLn(if (ok1 && ok2 && ok3 && ok4 && ok5) "ok" else "bad")
}

def (-@)(a: Int, b: Int): Bool = a == b
def (~@)(a: Bool, b: String): Bool = a
def isOnExplicit(): Bool = true
def isOnUnann() = true
def (!@)(a: Int, b: Int) = a == b
EOF
assert_fmt_invariant "r8_forward_order" "$TMP_DIR/r8_forward_order.sdr" "ok"

cat > "$TMP_DIR/r8_hex_minus.sdr" << 'EOF'
data Tag : Eq { Ready, Done }
def test32(n: Int32, tag: Tag, value: Int): Int =
    if (n)
        - 0xffffffffi32 == 0i32 && tag == Ready { value } else 0
def test32Tight(n: Int32, tag: Tag, value: Int): Int =
    if (n)
        -0xffffffffi32 == 0i32 && tag == Ready { value } else 0
def test64(n: Int64, tag: Tag, value: Int): Int =
    if (n)
        - 0xffffffffffffffffi64 == 0i64 && tag == Ready { value } else 0
def test64Tight(n: Int64, tag: Tag, value: Int): Int =
    if (n)
        -0xffffffffffffffffi64 == 0i64 && tag == Ready { value } else 0
def main(): Void = {
    let ok1 = test32(0xffffffffi32, Ready, 7) == 7;
    let ok2 = test32Tight(0xffffffffi32, Ready, 7) == 7;
    let ok3 = test64(0xffffffffffffffffi64, Ready, 7) == 7;
    let ok4 = test64Tight(0xffffffffffffffffi64, Ready, 7) == 7;
    printLn(if (ok1 && ok2 && ok3 && ok4) "ok" else "bad")
}
EOF
assert_fmt_invariant "r8_hex_minus" "$TMP_DIR/r8_hex_minus.sdr" "ok"

# Linear-time performance guards for Round 8 P1 (20-level nested ExAmbigCond:
# AchOp non-Bool, AchOp Bool + `-`, AchCall) and Round 8 P2-5 (640-item flat
# Box { value } == obj chain under both `check` and `fmt --stdout`).
python3 - "$ABS_SIDRA" "$TMP_DIR" << 'PYEOF'
import os, subprocess, sys, time
sidra, tmp = sys.argv[1], sys.argv[2]
env = dict(os.environ, SIDRA_JOBS="1")

def guard(name, src, cmds, max_sec=2.0):
    p = os.path.join(tmp, f"{name}.sdr")
    with open(p, "w") as f:
        f.write(src)
    for tag, args in cmds:
        t0 = time.monotonic()
        r = subprocess.run([sidra, *args, p], env=env, capture_output=True, text=True, timeout=10)
        dt = time.monotonic() - t0
        if r.returncode != 0:
            sys.stderr.write(f"FAIL [{name}_{tag}]: rc={r.returncode} {r.stderr}\n")
            sys.exit(1)
        if dt > max_sec:
            sys.stderr.write(f"FAIL [{name}_{tag}]: took {dt:.3f}s (> {max_sec}s)\n")
            sys.exit(1)
        print(f"PASS [{name}_{tag}]: {dt:.3f}s")

e = "b"
for _ in range(20):
    e = f"if ({e}) - 1 == 0 && 0 === Box {{ value }} else 1"
guard("r8_perf_nested_op20",
      f"data Box : Eq {{ value: Int }}\ndef (===)(a: Int, b: t): Bool = true\ndef f(b: Int, value: Int): Int = {e}\ndef main(): Void = ()\n",
      [("check", ["check", "--no-project", "--no-cache"]), ("fmt", ["fmt", "--stdout"])])

e2 = "flag"
for _ in range(20):
    e2 = f"if ({e2}) -n == 0 && x == Box {{ value }} else false"
guard("r8_perf_nested_bool20",
      f"data Box : Eq {{ value: Int }}\ndef f(flag: Bool, n: Int, x: Box, value: Int): Bool = {e2}\ndef main(): Void = ()\n",
      [("check", ["check", "--no-project", "--no-cache"])])

e3 = "flag"
for _ in range(20):
    e3 = f"if ({e3}) (x) == Box {{ value }} else false"
guard("r8_perf_nested_call20",
      f"data Box : Eq {{ value: Int }}\ndef f(flag: Bool, x: Box, value: Int): Bool = {e3}\ndef main(): Void = ()\n",
      [("check", ["check", "--no-project", "--no-cache"])])

flat = " && ".join(["Box { value } == obj"] * 640)
guard("r8_perf_flat640",
      f"data Box : Eq {{ value: Int }}\ndef f(obj: Box, value: Int): Bool = if {flat} {{ true }} else false\ndef main(): Void = ()\n",
      [("check", ["check", "--no-project", "--no-cache"]), ("fmt", ["fmt", "--stdout"])])

flat_single = " && ".join(["Box { value }.value == Done"] * 640)
guard("r9_perf_flat640_single_ident",
      f"data Tag : Eq {{ Ready, Done }}\ndata Box {{ value: Tag }}\ndef f(value: Tag, tick: Void): Void = while {flat_single} {{ tick }}\ndef main(): Void = ()\n",
      [("check", ["check", "--no-project", "--no-cache"]), ("fmt", ["fmt", "--stdout"])])
PYEOF

# ==============================================================================
# 15. Round 9 Review Regressions: AchHeader Scope/Cache, Forward Generics/Mutual,
#     Deferred `?` in `u1` (Short-Circuit), Multi-Shorthand Single-Ident Block,
#     and Deferred `?` Contract Diagnostics
# ==============================================================================

# 15a. P1-1 & P1-2: AchHeader `for` pattern binding scope & external-ref cache gate
"$PYTHON" - "$ABS_SIDRA" "$ABS_RT" "$TMP_DIR" "$EXE_EXT" << 'PYEOF'
import glob, os, subprocess, sys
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
    return up, app

# P1-1: no own `value` in `up`, entry defines `value` -> `up` must NOT be cached
noown_dir = os.path.join(tmp, "r9_noown")
noown_cache = os.path.join(noown_dir, "cache")
up_noown = """use std.str.intToStr
data Tag { Ready, Done }
data Box { value: Int }
def (<+>)(x: Box, t: Tag): List Int = { printLn(intToStr(x.value)); [x.value] }
pub def test(tick: Void): Void = for value in Box { value } <+> Ready { tick }
"""
app_int = 'use up.lib.test\ndef value: Int = 42\ndef main(): Void = test(())\n'
up, app = make_pkg_pair(noown_dir, up_noown, app_int)
env = dict(os.environ, SIDRA_JOBS="1", SIDRA_CACHE_DIR=noown_cache)

exe1 = os.path.join(noown_dir, "seed_exe" + exe_ext)
r = subprocess.run([sidra, "build", "--release", "--runtime", runtime, "-o", exe1], cwd=app, env=env, capture_output=True, text=True)
if r.returncode != 0:
    sys.stderr.write(f"FAIL [r9_noown_seed]: {r.stderr}\n")
    sys.exit(1)
out1 = subprocess.check_output([exe1], text=True).replace("\r\n", "\n").strip()
if out1 != "42":
    sys.stderr.write(f"FAIL [r9_noown_seed]: expected 42, got {out1!r}\n")
    sys.exit(1)

up_bpkgs = [p for p in glob.glob(os.path.join(noown_cache, "**", "bpkg_*.sdrbuild"), recursive=True) if b"up.lib" in open(p, "rb").read()]
if up_bpkgs:
    sys.stderr.write(f"FAIL [r9_noown_bpkg]: unexpected reusable up bpkg cache files: {up_bpkgs}\n")
    sys.exit(1)

with open(os.path.join(app, "src", "main.sdr"), "w") as f:
    f.write('use up.lib.test\ndef value: String = "s"\ndef main(): Void = test(())\n')
r_edit = subprocess.run([sidra, "build", "--release", "--runtime", runtime, "-o", os.path.join(noown_dir, "edit_exe" + exe_ext)], cwd=app, env=env, capture_output=True, text=True)
if r_edit.returncode == 0 or "String" not in r_edit.stderr or "Int" not in r_edit.stderr:
    sys.stderr.write(f"FAIL [r9_noown_edit]: rc={r_edit.returncode} stderr={r_edit.stderr}\n")
    sys.exit(1)

with open(os.path.join(app, "src", "main.sdr"), "w") as f:
    f.write('use up.lib.test\ndef main(): Void = test(())\n')
r_rem = subprocess.run([sidra, "build", "--release", "--runtime", runtime, "-o", os.path.join(noown_dir, "rem_exe" + exe_ext)], cwd=app, env=env, capture_output=True, text=True)
if r_rem.returncode == 0 or "undefined name `value`" not in r_rem.stderr:
    sys.stderr.write(f"FAIL [r9_noown_removed]: rc={r_rem.returncode} stderr={r_rem.stderr}\n")
    sys.exit(1)
print("PASS [r9_achheader_noown_cache]: external ref in AchHeader iterator prevents stale up cache")

# P1-2: `up` defines `def value: Int = 7`, entry defines `def value: Int = 42`
# Both iterator layout and suffix layout must read `up.lib.value` (7), while loop body still sees `for` var.
for layout_name, up_src, expected in [
    ("iter", """use std.str.intToStr
data Tag { Ready, Done }
data Box { value: Int }
def (<+>)(x: Box, t: Tag): List Int = { printLn(intToStr(x.value)); [x.value] }
def value: Int = 7
pub def test(tick: Void): Void = for value in Box { value } <+> Ready { tick }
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
    sdir = os.path.join(tmp, f"r9_shadow_{layout_name}")
    scache = os.path.join(sdir, "cache")
    app_call = "test()" if layout_name == "loop_var_and_outer" else "test(())"
    up, app = make_pkg_pair(sdir, up_src, f"use up.lib.test\ndef value: Int = 42\ndef main(): Void = {app_call}\n")
    senv = dict(os.environ, SIDRA_JOBS="1", SIDRA_CACHE_DIR=scache)
    for tag, extra in [("cold", ["--no-cache"]), ("warm", [])]:
        exe = os.path.join(sdir, f"{tag}_exe" + exe_ext)
        rs = subprocess.run([sidra, "build", "--release", "--runtime", runtime, "-o", exe] + extra, cwd=app, env=senv, capture_output=True, text=True)
        if rs.returncode != 0:
            sys.stderr.write(f"FAIL [r9_shadow_{layout_name}_{tag}]: {rs.stderr}\n")
            sys.exit(1)
        got = subprocess.check_output([exe], text=True).replace("\r\n", "\n").strip()
        if got != expected:
            sys.stderr.write(f"FAIL [r9_shadow_{layout_name}_{tag}]: expected {expected!r}, got {got!r}\n")
            sys.exit(1)
    # Removing entry `value` must still compile cleanly (warm & cold)
    with open(os.path.join(app, "src", "main.sdr"), "w") as f:
        f.write(f"use up.lib.test\ndef main(): Void = {app_call}\n")
    exe_rm = os.path.join(sdir, "rm_exe" + exe_ext)
    rs_rm = subprocess.run([sidra, "build", "--release", "--runtime", runtime, "-o", exe_rm], cwd=app, env=senv, capture_output=True, text=True)
    if rs_rm.returncode != 0:
        sys.stderr.write(f"FAIL [r9_shadow_{layout_name}_removed]: {rs_rm.stderr}\n")
        sys.exit(1)
    got_rm = subprocess.check_output([exe_rm], text=True).replace("\r\n", "\n").strip()
    if got_rm != expected:
        sys.stderr.write(f"FAIL [r9_shadow_{layout_name}_removed]: expected {expected!r}, got {got_rm!r}\n")
        sys.exit(1)
print("PASS [r9_achheader_for_shadow]: iter & suffix AchHeader preserve module qualification vs loop body scope")
PYEOF

# 15b. P1-3: Forward generic, chained, and mutually-recursive calls in ExAmbigCond
cat > "$TMP_DIR/r9_forward_generic_mutual.sdr" << 'EOF'
data Box : Eq { value: Bool }
data IBox : Eq { value: Int }
instance Sub Bool Int Int { def (-)(a, b) = b }
def (===)(a: Int, b: t): Bool = true

def testDrift(n: Int, value: Bool): Bool =
    if (id(true)) -n == 0 && 0 === Box { value } else false
def id(x: a): a = x

def p(i) = q(i)
def testMutual(n: Int, x: IBox, value: Int): Bool =
    if (p(2)) -n == 0 && x == IBox { value } else false
def q(i) = if (i == 0) true else p(i - 1)

def testChain(n: Int, x: IBox, value: Int): Bool =
    if (c1()) -n == 0 && x == IBox { value } else false
def c1() = c2()
def c2() = c3()
def c3() = true

def testAmbigFwd(n: Int, x: IBox, value: Int): Bool =
    if (ambPred()) -n == 0 && x == IBox { value } else false
def ambPred() = if (true) -0 == 0 && IBox { value: 1 } == IBox { value } else false
def value = 1

def main(): Void = {
    let b = IBox { value: 1 };
    let ok1 = testDrift(0, false);
    let ok2 = testMutual(0, b, 1);
    let ok3 = testChain(0, b, 1);
    let ok4 = testAmbigFwd(0, b, 1);
    printLn(if (ok1 && ok2 && ok3 && ok4) "ok" else "bad")
}
EOF
assert_fmt_invariant "r9_forward_generic_mutual" "$TMP_DIR/r9_forward_generic_mutual.sdr" "ok"

# 15c. P2-1: `u1` with `?` (Option & Result) + short-circuit check when untaken branch is None/Err
cat > "$TMP_DIR/r9_u1_try_shortcircuit.sdr" << 'EOF'
data Box : Eq { value: Int }
def (-@)(a: Bool, b: Int): Bool = a
def getOpt(n: Int): Option (Cell Int) = if (n < 0) None else Some(cell n)
def getRes(n: Int): Result (Cell Int) String = if (n < 0) Err("stop") else Ok(cell n)

def testOpt(flag: Bool, n: Int, x: Box, value: Int): Option Bool =
    Some(if (flag) -@getOpt(n)? == 0 && x == Box { value } else false)

def testRes(flag: Bool, n: Int, x: Box, value: Int): Result Bool String =
    Ok(if (flag) -@getRes(n)? == 0 && x == Box { value } else false)

def main(): Void = {
    let b = Box { value: 1 };
    let o1 = match testOpt(true, 0, b, 1) { Some(true) -> true, _ -> false };
    let o2 = match testOpt(false, -1, b, 1) { Some(false) -> true, _ -> false };
    let o3 = match testOpt(true, -1, b, 1) { None -> true, _ -> false };
    let r1 = match testRes(true, 0, b, 1) { Ok(true) -> true, _ -> false };
    let r2 = match testRes(false, -1, b, 1) { Ok(false) -> true, _ -> false };
    let r3 = match testRes(true, -1, b, 1) { Err("stop") -> true, _ -> false };
    printLn(if (o1 && o2 && o3 && r1 && r2 && r3) "ok" else "bad")
}
EOF
assert_fmt_invariant "r9_u1_try_shortcircuit" "$TMP_DIR/r9_u1_try_shortcircuit.sdr" "ok"

# 15d. P2-2: Multi-shorthand condition followed by single-identifier block (`while` & `if` without `else`)
cat > "$TMP_DIR/r9_multi_shorthand_single_block.sdr" << 'EOF'
data Tag : Eq { Ready, Done }
data Box { value: Tag }
def loop2(value: Tag, tick: Void): Void =
    while Box { value }.value == Done && Box { value }.value == Done { tick }
def loop3(value: Tag, tick: Void): Void =
    while Box { value }.value == Done && Box { value }.value == Done && Box { value }.value == Done { tick }
def branch2(value: Tag, tick: Void): Void =
    if Box { value }.value == Done && Box { value }.value == Done { tick }
def main(): Void = {
    loop2(Ready, ());
    loop3(Ready, ());
    branch2(Ready, ());
    printLn("ok")
}
EOF
assert_fmt_invariant "r9_multi_shorthand_single_block" "$TMP_DIR/r9_multi_shorthand_single_block.sdr" "ok"

# 15e. P3: Deferred `?` desugaring preserves `assert`/`assume` Contract error diagnostics & hint
cat > "$TMP_DIR/r9_badassert.sdr" << 'EOF'
data Tag { Ready, Done }
def (@@)(n: Int, t: Tag): Bool = match t { Ready -> n == 1, Done -> false }
def ok(): Option Bool = Some(true)
def f(n: Int, value: Int): Option Int = Some(if (n) @@ Ready { value } else { assert(ok()?); 0 })
def main(): Void = ()
EOF
assert_diag "r9_deferred_try_assert_diag" "$TMP_DIR/r9_badassert.sdr" \
    "error[Contract error]: '?' operator is not allowed inside \`assert(...)\`" \
    "evaluate the '?' expression in a \`let\` binding before \`assert(...)\`"

cat > "$TMP_DIR/r9_badassume.sdr" << 'EOF'
data Tag { Ready, Done }
def (@@)(n: Int, t: Tag): Bool = match t { Ready -> n == 1, Done -> false }
def ok(): Option Bool = Some(true)
def f(n: Int, value: Int): Option Int = Some(if (n) @@ Ready { value } else { assume(ok()?); 0 })
def main(): Void = ()
EOF
assert_diag "r9_deferred_try_assume_diag" "$TMP_DIR/r9_badassume.sdr" \
    "error[Contract error]: '?' operator is not allowed inside \`assume(...)\`" \
    "evaluate the '?' expression in a \`let\` binding before \`assume(...)\`"

# ==============================================================================
# 16. Round 10 Review Regressions: Disambiguation Query Fingerprint (P1-1),
#     Unannotated Nested ExAmbigCond Linear Time (P1-2), Forward Calls Through
#     Local/Pattern/Cell/`?` Bindings (P1-3), and Dual-Exact AchHeader (P2)
# ==============================================================================

# 16a. P1-1: Unique-instance query deciding ExAmbigCond must invalidate `bpkg` cache
"$PYTHON" - "$ABS_SIDRA" "$ABS_RT" "$TMP_DIR" "$EXE_EXT" << 'PYEOF'
import os, subprocess, sys
sidra, runtime, tmp, exe_ext = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]

root = os.path.join(tmp, "r10_pick")
up = os.path.join(root, "up")
app = os.path.join(root, "app")
cache_dir = os.path.join(root, "cache")
os.makedirs(os.path.join(up, "src"), exist_ok=True)
os.makedirs(os.path.join(app, "src"), exist_ok=True)
with open(os.path.join(up, "sidra.toml"), "w") as f:
    f.write('name = "up"\nversion = "0.1.0"\n')
with open(os.path.join(app, "sidra.toml"), "w") as f:
    f.write('name = "app"\nversion = "0.1.0"\nentry = "src/main.sdr"\n[deps]\nup = { path = "../up" }\n')
with open(os.path.join(up, "src", "lib.sdr"), "w") as f:
    f.write("""pub concept Pick a { def get(x: Int): a }
pub concept Unpack f { def project(x: f a): a }
data Box { value: Bool }
def (===)(a: Int, b: t): Bool = true
pub def test(n: Int, value: Bool): Bool =
    if (project(get(0))) -n == 0 && 0 === Box { value } else false
""")
seed = """use up.lib.{Pick, Unpack, test}
pub data Foo a { key: a }
pub data Bar a { val: a }
instance Unpack Foo { def project(x) = x.key }
instance Unpack Bar { def project(x) = x.val }
instance Pick (Foo Bool) { def get(x) = Foo { key: true } }
def main(): Void = printLn(if (test(0, false)) "yes" else "no")
"""
add_int = "instance Pick (Bar Int) { def get(x) = Bar { val: x } }\n"
add_str = 'instance Pick (Bar String) { def get(x) = Bar { val: "x" } }\n'
env = dict(os.environ, SIDRA_JOBS="1", SIDRA_CACHE_DIR=cache_dir)

def build_and_run(tag, src, expect_rc, expect_sub):
    with open(os.path.join(app, "src", "main.sdr"), "w") as f:
        f.write(src)
    exe = os.path.join(root, f"{tag}" + exe_ext)
    r = subprocess.run([sidra, "build", "--release", "--runtime", runtime, "-o", exe], cwd=app, env=env, capture_output=True, text=True)
    if r.returncode != expect_rc:
        sys.stderr.write(f"FAIL [r10_pick_{tag}]: rc={r.returncode} expected={expect_rc} stderr={r.stderr}\n")
        sys.exit(1)
    if expect_rc == 0:
        got = subprocess.check_output([exe], text=True).replace("\r\n", "\n").strip()
        if got != expect_sub:
            sys.stderr.write(f"FAIL [r10_pick_{tag}]: expected {expect_sub!r}, got {got!r}\n")
            sys.exit(1)
    else:
        if expect_sub not in r.stderr:
            sys.stderr.write(f"FAIL [r10_pick_{tag}]: expected {expect_sub!r} in stderr, got {r.stderr}\n")
            sys.exit(1)

build_and_run("seed", seed, 0, "yes")
build_and_run("hit", seed, 0, "yes")
build_and_run("add_int", seed + add_int, 0, "no")
build_and_run("remove_int", seed, 0, "yes")
build_and_run("add_str", seed + add_str, 1, "Ambiguous constraint 'up.lib.Unpack'")
print("PASS [r10_pick_bpkg_query_invalidation]: HKT unique-instance query invalidates warm bpkg cache cleanly")
PYEOF

# 16b. P1-2: Unannotated 20-level nested ExAmbigCond stays linear O(N)
"$PYTHON" - "$ABS_SIDRA" "$TMP_DIR" << 'PYEOF'
import os, subprocess, sys, time
sidra, tmp = sys.argv[1], sys.argv[2]
env = dict(os.environ, SIDRA_JOBS="1")

for name, wrap_local in [("r10_perf_unann_nested20", False), ("r10_perf_unann_local20", True)]:
    expr = "b"
    for _ in range(20):
        expr = f"if ({expr}) - 1 == 0 && 0 === Box {{ value }} else " + ("z" if wrap_local else "value")
    body = f"{{ let z = value; {expr} }}" if wrap_local else expr
    src = f"data Box {{ value: Int }}\ndef (===)(a: Int, b: t): Bool = true\ndef f(b, value) = {body}\ndef main(): Void = printLn(if (f(1, 1) == 1) \"ok\" else \"bad\")\n"
    p = os.path.join(tmp, f"{name}.sdr")
    with open(p, "w") as f:
        f.write(src)
    t0 = time.monotonic()
    r = subprocess.run([sidra, "check", "--no-project", "--no-cache", p], env=env, capture_output=True, text=True, timeout=10)
    dt = time.monotonic() - t0
    if r.returncode != 0:
        sys.stderr.write(f"FAIL [{name}]: rc={r.returncode} {r.stderr}\n")
        sys.exit(1)
    if dt > 2.0:
        sys.stderr.write(f"FAIL [{name}]: took {dt:.3f}s (> 2.0s)\n")
        sys.exit(1)
    print(f"PASS [{name}]: {dt:.3f}s")
PYEOF

# 16c. P1-3: Forward calls through let, match pattern, cell, mutual rec, Option ?, Result ?
cat > "$TMP_DIR/r10_forward_indirect.sdr" << 'EOF'
data Box { value: Bool }
instance Sub Bool Int Int { def (-)(a, b) = b }
def (===)(a: Int, b: t): Bool = true
concept FC a b | a -> b { def fcheck(x: a): b }
instance FC Int Bool { def fcheck(x) = true }

def tLet(n: Int, value: Bool): Bool = {
    let flag = idPoly(true);
    if (flag) -n == 0 && 0 === Box { value } else false
}
def tPat(n: Int, value: Bool): Bool =
    match idOpt(true) {
        Some(flag) -> if (flag) -n == 0 && 0 === Box { value } else false,
        None -> false,
    }
def tCell(n: Int, value: Bool): Bool = {
    let flag = cell idPoly(true);
    if (@flag) -n == 0 && 0 === Box { value } else false
}
def tMut(n: Int, value: Bool): Bool = {
    let flag = mp(true);
    if (flag) -n == 0 && 0 === Box { value } else false
}
def tOptTry(n: Int, value: Bool): Option Bool =
    Some(if (idMonoOpt(true)?) -n == 0 && 0 === Box { value } else false)
def tResTry(n: Int, value: Bool): Result Bool String =
    Ok(if (idPolyRes(true)?) -n == 0 && 0 === Box { value } else false)
def tMatchFd(n: Int, value: Bool): Bool =
    match fdWrap(0) {
        flag -> if (flag) -n == 0 && 0 === Box { value } else false,
    }

def idPoly(x: a): a = x
def idOpt(x: a): Option a = Some(x)
def idMonoOpt(x: Bool): Option Bool = Some(x)
def idPolyRes(x: a): Result a String = Ok(x)
def mp(x) = mq(x)
def mq(x) = if (x) true else mp(true)
def fdWrap(x) = fcheck(x)

def main(): Void = {
    let b1 = tLet(0, false);
    let b2 = tPat(0, false);
    let b3 = tCell(0, false);
    let b4 = tMut(0, false);
    let b5 = match tOptTry(0, false) { Some(true) -> true, _ -> false };
    let b6 = match tResTry(0, false) { Ok(true) -> true, _ -> false };
    let b7 = tMatchFd(0, false);
    printLn(if (b1 && b2 && b3 && b4 && b5 && b6 && b7) "ok" else "bad")
}
EOF
assert_fmt_invariant "r10_forward_indirect" "$TMP_DIR/r10_forward_indirect.sdr" "ok"

# 16d. P2: Dual-exact AchHeader (`Box { value } === Flag { tick }`, `if`, chained, and reverse early-block)
cat > "$TMP_DIR/r10_achheader_both_exact.sdr" << 'EOF'
data Box { value: Int }
data Flag { tick: Int }
def (===)(a: Box, b: Int -> Flag): Bool = false
def (<+>)(a: Int, b: Int -> Box): Bool = false
def (<++>)(u: Void, f: Flag): Void = ()

def tWhile(value: Int, tick: Void): Void = while Box { value } === Flag { tick }
def tIf(value: Int, tick: Void): Void = if Box { value } === Flag { tick }
def tMixed(value: Int, tick: Void): Void = while Box { value }.value == 0 && Box { value } === Flag { tick }
def tReverse(value: Void, tick: Int): Void = while 1 <+> Box { value } <++> Flag { tick }

def main(): Void = {
    tWhile(1, ());
    tIf(1, ());
    tMixed(1, ());
    tReverse((), 2);
    printLn("ok")
}
EOF
assert_fmt_invariant "r10_achheader_both_exact" "$TMP_DIR/r10_achheader_both_exact.sdr" "ok"

# ---------------------------------------------------------------------------
# 17. Round 11 regressions: P1-1 soundness/91g/mono/badfield, P1-2 AchHeader
#     precedence & short-circuit, P1-3 dual-exact nested O(N) hoisting,
#     P2 un-defaulted Int32/Float32 local disambiguation
# ---------------------------------------------------------------------------
# 17a. P1-1: Pre-inferred failures & non-fn values must not bypass formal env / 91g
cat > "$TMP_DIR/r11_badfield.sdr" << 'EOF'
data Box : Eq { value: Int }
data Rec { flag: Bool }
data Rec2 { flag: Int }
def test(n: Int, x: Box, value: Int): Bool = {
    let y: Bool = read(42);
    if (true) -n == 0 && x == Box { value } else false
}
def regular(): Bool = read(Rec { flag: true })
def read(r) = r.flag
def main(): Void = { let _ = test(0, Box { value: 1 }, 1); () }
EOF
assert_diag "r11_badfield" "$TMP_DIR/r11_badfield.sdr" "error[type]:" "expected \`Int\`"

cat > "$TMP_DIR/r11_mono.sdr" << 'EOF'
data Box : Eq { value: Int }
def store = Nil
def pin(): List Int = store
def test(n: Int, x: Box, value: Int): Bool = {
    let xs: List Bool = store;
    if (true) -n == 0 && x == Box { value } else false
}
def main(): Void = ()
EOF
assert_diag "r11_mono" "$TMP_DIR/r11_mono.sdr" "error[type]:" "expected \`Bool\`"

cat > "$TMP_DIR/r11_t91g.sdr" << 'EOF'
data Box : Eq { value: Int }
def early(): Bool = {
    let value = 1;
    let _ = if (true) -1 == 0 && Box { value: 1 } == Box { value } else false;
    let _ = later(1);
    later(true)
}
def later(x: a): a = x
def main(): Void = printLn(if (early()) "yes" else "no")
EOF
assert_diag "r11_t91g" "$TMP_DIR/r11_t91g.sdr" "error[type]:" "expected \`Int\`"

cat > "$TMP_DIR/r11_chain.sdr" << 'EOF'
data Box : Eq { value: Int }
def early(): Int = {
    let value = 1;
    let _ = if (true) -1 == 0 && Box { value: 1 } == Box { value } else false;
    later(1)
}
def later(x: a): a = x
def evenLater(): Bool = later(true)
def main(): Void = printLn(if (evenLater() && early() == 1) "ok" else "bad")
EOF
assert_diag "r11_chain" "$TMP_DIR/r11_chain.sdr" "error[type]:" "expected \`Int\`"

# 17b. P1-2: AchHeader preserves operator precedence & && short-circuiting
cat > "$TMP_DIR/r11_assoc_shortcircuit.sdr" << 'EOF'
data Box { value: Int }
data Tag { Ready, Done }
data Flag { tick: Int }
def (===)(a: t, b: u): Bool = { printLn("called"); false }
def tSingle(value: Int, tick: Void): Void = if false && 0 === Box { value } === Ready { tick }
def tDual(value: Int, tick: Void): Void = if false && 0 === Box { value } === Flag { tick }
def main(): Void = {
    tSingle(1, ());
    tDual(1, ());
    printLn("end")
}
EOF
assert_fmt_invariant "r11_assoc_shortcircuit" "$TMP_DIR/r11_assoc_shortcircuit.sdr" "end"

cat > "$TMP_DIR/r11_plainchain.sdr" << 'EOF'
data Box { value: Int }
data Flag { tick: Int }
def (===)(a: Box, b: Int -> Flag): Bool = false
def test(value: Int, tick: Void): Void = while false && Box { value } === Flag { tick }
def main(): Void = { test(1, ()); printLn("ok") }
EOF
assert_fmt_invariant "r11_plainchain" "$TMP_DIR/r11_plainchain.sdr" "ok"

# 17c. P1-3: Nested dual-exact AchHeader stays linear O(N) (14 levels < 2.0s)
"$PYTHON" - "$ABS_SIDRA" "$TMP_DIR" << 'PYEOF'
import os, subprocess, sys, time
sidra, tmp = sys.argv[1], sys.argv[2]
env = dict(os.environ, SIDRA_JOBS="1")
pre = """data Box { value: Int }
data Flag { tick: Int }
def (===)(a: Box, b: Int -> Flag): Bool = false
def (<+>)(a: Int, b: Int -> Box): Bool = false
def (<++>)(u: Void, f: Flag): Void = ()
def (*>)(a: Int, b: Box): Box = b
def touch(u: Void): Int = 1
def touchOpt(u: Void): Option Int = Some(1)
def pass(u: Void): Bool = false
"""
for mode in ("early", "late", "chain", "late_try"):
    expr = "()"
    for _ in range(14):
        if mode == "early":
            expr = f"while touch({expr}) <+> Box {{ value }} <++> Flag {{ tick }}"
        elif mode == "late":
            expr = f"while touch({expr}) *> Box {{ value }} === Flag {{ tick }}"
        elif mode == "chain":
            expr = f"while pass({expr}) && Box {{ value }} === Flag {{ tick }}"
        else:
            expr = f"while touchOpt({expr})? *> Box {{ value }} === Flag {{ tick }}"
    if mode == "early":
        sig = "def test(value: Void, tick: Int): Void = " + expr + "\ndef main(): Void = { test((), 1); printLn(\"ok\") }\n"
    elif mode == "late_try":
        sig = "def test(value: Int, tick: Void): Option Void = { " + expr + "; Some(()) }\ndef main(): Void = { let _ = test(1, ()); printLn(\"ok\") }\n"
    else:
        sig = "def test(value: Int, tick: Void): Void = " + expr + "\ndef main(): Void = { test(1, ()); printLn(\"ok\") }\n"
    p = os.path.join(tmp, f"r11_nested14_{mode}.sdr")
    with open(p, "w") as f:
        f.write(pre + sig)
    t0 = time.monotonic()
    r = subprocess.run([sidra, "check", "--no-project", "--no-cache", p], env=env, capture_output=True, text=True, timeout=10)
    dt = time.monotonic() - t0
    if r.returncode != 0:
        sys.stderr.write(f"FAIL [r11_nested14_{mode}]: rc={r.returncode} {r.stderr}\n")
        sys.exit(1)
    if dt > 2.0:
        sys.stderr.write(f"FAIL [r11_nested14_{mode}]: took {dt:.3f}s (> 2.0s)\n")
        sys.exit(1)
    print(f"PASS [r11_nested14_{mode}]: {dt:.3f}s")
PYEOF

# 17d. P2: Local disambiguation does not prematurely default Int32/Float32 literals
cat > "$TMP_DIR/r11_num_float32.sdr" << 'EOF'
data Box { value: Bool }
def (===)(a: Int, b: t): Bool = true
def tInt32(n: Int32, value: Bool): Bool =
    if (0 + 1) - n == 0i32 && 0 === Box { value } else false
def tFloat32(n: Float32, value: Bool): Bool =
    if (0.0 + 1.0) - n == 0.0f32 && 0 === Box { value } else false
def main(): Void = printLn(if (tInt32(1i32, true) && tFloat32(1.0f32, true)) "true" else "false")
EOF
assert_fmt_invariant "r11_num_float32" "$TMP_DIR/r11_num_float32.sdr" "true"

# ---------------------------------------------------------------------------
# 18. Round 12 regressions: P1-1 AchHeader right-edge ordinary `if ... else`
#     (and `&&`/`!`/`cell`/postfixes/`.f(x)`/`?`), P1-2 deterministic O(N)
#     disambiguation call count on nested `if ... else` / lambda dual-exact
# ---------------------------------------------------------------------------
# 18a. P1-1 negative: `while if (c) Box else Box { value } === Ready { tick }` MUST reject undefined `value`
cat > "$TMP_DIR/r12_nested_else_undef.sdr" << 'EOF'
data Box { value: Int }
data Tag { Ready, Done }
def (===)(a: Int -> Box, b: Tag): Bool = false
def test(c: Bool, tick: Void): Void =
    while if (c) Box else Box { value } === Ready { tick }
def main(): Void = test(false, ())
EOF
assert_diag "r12_nested_else_undef" "$TMP_DIR/r12_nested_else_undef.sdr" ":5:33: error[type]:" "undefined name \`value\`"

# 18b. P1-1 positive controls: `if ... else` short-circuit (0 side effects on then),
#      postfixes (`.value`, `.value(1)`, `.value?`), `&&`, `!`, `cell`, and `fmt` invariance
cat > "$TMP_DIR/r12_ifelse_controls.sdr" << 'EOF'
data Box { value: Int }
data FnBox { value: Int -> Int }
data OptBox { value: Option Int }
data Tag { Ready, Done }
def log = cell ""
def emit(s: String): Void = { log <- @log + s }
def (===)(a: Box, b: Tag): Bool = { emit("eqB|"); false }
def (<~>)(a: Int, b: Tag): Bool = { emit("eqI|"); false }
def (<+>)(a: Cell Box, b: Tag): Bool = { emit("eqC|"); false }
def (<=>)(a: Box, b: Tag): Bool = { emit("eqN|"); true }

def tShort(c: Bool, value: Int, tick: Void): Void =
    while if (c) false else Box { value } === Ready { tick }
def tExplicit(c: Bool, value: Int, tick: Void): Void =
    while if (c) false else Box { value: value } === Ready { tick }
def tAnd(c: Bool, value: Int, tick: Void): Void =
    while true && if (c) false else Box { value } === Ready { tick }
def tNot(c: Bool, value: Int, tick: Void): Void =
    while !if (c) true else Box { value } <=> Ready { tick }
def tField(c: Bool, value: Int, tick: Void): Void =
    while if (c) false else Box { value }.value <~> Ready { tick }
def tCall(c: Bool, value: Int -> Int, tick: Void): Void =
    while if (c) false else FnBox { value }.value(1) <~> Ready { tick }
def tCell(c: Bool, value: Int, tick: Void): Void =
    while if (c) false else cell Box { value } <+> Ready { tick }
def tTry(c: Bool, value: Option Int, tick: Void): Option Void = {
    while if (c) false else OptBox { value }.value? <~> Ready { tick };
    Some(())
}

def main(): Void = {
    tShort(true, 1, ());
    tExplicit(true, 1, ());
    tAnd(true, 1, ());
    tNot(true, 1, ());
    tField(true, 1, ());
    tCall(true, x -> x + 1, ());
    tCell(true, 1, ());
    let r1 = tTry(true, None, ());
    emit(match r1 { Some(_) -> "s1|", None -> "n1|" });
    tShort(false, 1, ());
    tNot(false, 1, ());
    tField(false, 1, ());
    tCall(false, x -> x + 1, ());
    tCell(false, 1, ());
    let r2 = tTry(false, None, ());
    emit(match r2 { Some(_) -> "s2|", None -> "n2|" });
    let r3 = tTry(false, Some(7), ());
    emit(match r3 { Some(_) -> "s3", None -> "n3" });
    printLn(@log)
}
EOF
assert_fmt_invariant "r12_ifelse_controls" "$TMP_DIR/r12_ifelse_controls.sdr" "s1|eqB|eqN|eqI|eqI|eqC|n2|eqI|s3"

# 18c. P1-2: Deterministic O(N) disambiguation call-count assertions (calls == 14 at depth 14)
"$PYTHON" - "$ABS_SIDRA" "$TMP_DIR" << 'PYEOF'
import os, subprocess, sys, time
sidra, tmp = sys.argv[1], sys.argv[2]
env = dict(os.environ, SIDRA_JOBS="1", SIDRA_TRACE_AMBIG_COUNT="1")
pre = """data Box { value: Int }
data Flag { tick: Int }
def (===)(a: Box, b: Int -> Flag): Bool = false
def (<+>)(a: Int, b: Int -> Box): Bool = false
def (<++>)(u: Void, f: Flag): Void = ()
def (*>)(a: Int, b: Box): Box = b
def (<#>)(a: Int, f: Int -> (Int -> Box)): Bool = false
def (<*>)(b: Bool, x: t): t = x
def touch(u: Void): Int = 1
def pass(u: Void): Bool = false
"""
cases = [
    ("early", "while touch({e}) <+> Box {{ value }} <++> Flag {{ tick }}", True),
    ("late", "while touch({e}) *> Box {{ value }} === Flag {{ tick }}", False),
    ("chain", "while pass({e}) && Box {{ value }} === Flag {{ tick }}", False),
    ("ifelse_early", "while if (pass({e})) false else 0 <+> Box {{ value }} <++> Flag {{ tick }}", True),
    ("ifelse_then_early", "while if (false) pass({e}) else 0 <+> Box {{ value }} <++> Flag {{ tick }}", True),
    ("and_ifelse_early", "while true && if (pass({e})) false else 0 <+> Box {{ value }} <++> Flag {{ tick }}", True),
    ("ifelse_late", "while if (pass({e})) false else 0 *> Box {{ value }} === Flag {{ tick }}", False),
    ("not_ifelse_early", "while !if (pass({e})) false else 0 <+> Box {{ value }} <++> Flag {{ tick }}", True),
    ("lam_early", "while 0 <#> u -> pass({e}) <*> Box {{ value }} <++> Flag {{ tick }}", True),
]
for name, tmpl, is_early in cases:
    expr = "()"
    for _ in range(14):
        expr = tmpl.format(e=expr)
    sig = (
        f"def test(value: Void, tick: Int): Void = {expr}\ndef main(): Void = {{ test((), 1); printLn(\"ok\") }}\n"
        if is_early else
        f"def test(value: Int, tick: Void): Void = {expr}\ndef main(): Void = {{ test(1, ()); printLn(\"ok\") }}\n"
    )
    p = os.path.join(tmp, f"r12_nest14_{name}.sdr")
    with open(p, "w") as f:
        f.write(pre + sig)
    t0 = time.monotonic()
    r = subprocess.run([sidra, "check", "--no-project", "--no-cache", p], env=env, capture_output=True, text=True, timeout=10)
    dt = time.monotonic() - t0
    if r.returncode != 0:
        sys.stderr.write(f"FAIL [r12_nest14_{name}]: rc={r.returncode} {r.stderr}\n")
        sys.exit(1)
    lines = [ln for ln in r.stderr.splitlines() if ln.startswith("[ambig] calls=")]
    if lines != ["[ambig] calls=14"]:
        sys.stderr.write(f"FAIL [r12_nest14_{name}]: expected calls=14, got {lines} ({r.stderr})\n")
        sys.exit(1)
    if dt > 2.0:
        sys.stderr.write(f"FAIL [r12_nest14_{name}]: took {dt:.3f}s (> 2.0s)\n")
        sys.exit(1)
    print(f"PASS [r12_nest14_{name}]: {dt:.3f}s, {lines[0]}")
PYEOF

# ---------------------------------------------------------------------------
# 19. Round 13 regressions: P1-1 unified second right-edge (`cell Ready` / `cell Flag`),
#     P1-2 captured lambda/pattern param shared hoisting (`calls=4` / `calls=14` / shadowing),
#     P1-3 Candidate A vs B lexical & module scoping for postfixes/infix tail,
#     plus nested-loop lambda `break`/`continue` rejection
# ---------------------------------------------------------------------------
# 19a. P1-1: `cell Ready` (Cand B) + `cell Flag` (Cand A) + `for` / `AchOp` with `cell`
cat > "$TMP_DIR/r13_cell_tail.sdr" << 'EOF'
data Box { value: Int }
data Tag { Ready, Done }
data Flag { tick: Int }
def log = cell ""
def (===)(x: Box, y: Cell Tag): Bool = false
def (<+>)(a: Int, b: Int -> Box): Bool = false
def (<++>)(u: Void, f: Cell Flag): Void = { log <- @log + (if ((@f).tick == 7) "candA|" else "bad|") }
def (<~>)(b: Box, t: Cell Tag): List Int = [b.value]
def (<#>)(a: Int, b: Cell Box): Bool = (@b).value == a

def tExplicit(value: Int, tick: Void): Void =
    while Box { value: value } === cell Ready { tick }
def tShorthand(value: Int, tick: Void): Void =
    while Box { value } === cell Ready { tick }
def tReverseCandA(value: Void, tick: Int): Void =
    while 1 <+> Box { value } <++> cell Flag { tick }
def tForCell(value: Int, tick: Void): Void =
    for _ in Box { value } <~> cell Ready { tick }
def tAchOpCell(value: Int): Bool =
    if (true) -1 == 0 || 7 <#> cell Box { value } else false

def main(): Void = {
    tExplicit(1, ());
    tShorthand(1, ());
    tReverseCandA((), 7);
    tForCell(1, ());
    printLn(@log + (if (tAchOpCell(7)) "ok" else "bad"))
}
EOF
assert_fmt_invariant "r13_cell_tail" "$TMP_DIR/r13_cell_tail.sdr" "candA|ok"

# 19b. P1-2: Captured outer lambda/pattern parameters share inference cleanly (`calls == depth`)
"$PYTHON" - "$ABS_SIDRA" "$TMP_DIR" << 'PYEOF'
import os, subprocess, sys, time
sidra, tmp = sys.argv[1], sys.argv[2]
env = dict(os.environ, SIDRA_JOBS="1", SIDRA_TRACE_AMBIG_COUNT="1")
pre = """data Box { value: Int }
data Flag { tick: Int }
def (<++>)(u: Void, f: Flag): Void = ()
def (<#>)(a: Int, f: Int -> (Int -> Box)): Bool = false
def (<*>)(b: Bool, x: t): t = x
def pass(u: Void): Bool = false
"""

def build_captured(depth, shadow):
    expr = "pass(())"
    for lvl in range(depth, 0, -1):
        lv = "0" if lvl == 1 else ("a" if shadow else f"v{lvl-1}")
        pv = "a" if shadow else f"v{lvl}"
        expr = f"while {lv} <#> {pv} -> {expr} <*> Box {{ value }} <++> Flag {{ tick }}"
        if lvl > 1:
            expr = f"pass({expr})"
    if shadow:
        return pre + f"def test(a: String, value: Void, tick: Int): Void = {expr}\ndef main(): Void = test(\"outer\", (), 1)\n"
    return pre + f"def test(value: Void, tick: Int): Void = {expr}\ndef main(): Void = test((), 1)\n"

def build_pat_captured(depth):
    pre_p = """data Box { value: Int }
data Flag { tick: Int }
def (<++>)(u: Void, f: Flag): Void = ()
def (<#>)(a: Int, f: ((Int, Int)) -> (Int -> Box)): Bool = false
def (<*>)(b: Bool, x: t): t = x
def pass(u: Void): Bool = false
"""
    expr = "pass(())"
    for lvl in range(depth, 0, -1):
        lv = "0" if lvl == 1 else f"a{lvl-1}"
        expr = f"while {lv} <#> ((a{lvl}, b{lvl})) -> {expr} <*> Box {{ value }} <++> Flag {{ tick }}"
        if lvl > 1:
            expr = f"pass({expr})"
    return pre_p + f"def test(value: Void, tick: Int): Void = {expr}\ndef main(): Void = test((), 1)\n"

for name, depth, src in [
    ("cap4", 4, build_captured(4, False)),
    ("cap14", 14, build_captured(14, False)),
    ("cap14_shadow", 14, build_captured(14, True)),
    ("cap8_pat", 8, build_pat_captured(8)),
]:
    p = os.path.join(tmp, f"r13_{name}.sdr")
    with open(p, "w") as f:
        f.write(src)
    t0 = time.monotonic()
    r = subprocess.run([sidra, "check", "--no-project", "--no-cache", p], env=env, capture_output=True, text=True, timeout=10)
    dt = time.monotonic() - t0
    if r.returncode != 0:
        sys.stderr.write(f"FAIL [r13_{name}]: rc={r.returncode} {r.stderr}\n")
        sys.exit(1)
    lines = [ln for ln in r.stderr.splitlines() if ln.startswith("[ambig] calls=")]
    want = f"[ambig] calls={depth}"
    if lines != [want]:
        sys.stderr.write(f"FAIL [r13_{name}]: expected {want}, got {lines} ({r.stderr})\n")
        sys.exit(1)
    if dt > 2.0:
        sys.stderr.write(f"FAIL [r13_{name}]: took {dt:.3f}s (> 2.0s)\n")
        sys.exit(1)
    print(f"PASS [r13_{name}]: {dt:.3f}s, {lines[0]}")
PYEOF

# 19c. P1-3: Postfix call & non-last infix arg scoping (single-file + outer shadow + multi-module)
cat > "$TMP_DIR/r13_candb_scope.sdr" << 'EOF'
data Box { n: Int }
data FnBox { value: (Void) -> Box }
data Flag { tick: Int }
def (<#>)(i: Int, f: Int -> Bool): Bool = false
def (<++>)(i: Int, b: Box): Void = ()
def (<~>)(fb: FnBox, u: Void): Box = fb.value(u)
def (===)(b: Box, f: Int -> Flag): Bool = false
def make(x: Void): Box = Box(1)

def tOrig(value: (Void) -> Box, tick: Void, n: Int): Void =
    while 0 <#> u -> FnBox { value }.value(while (false) (u) <++> Box { n }) === Flag { tick }
def tExplicit(value: (Void) -> Box, tick: Void, n: Int): Void =
    while 0 <#> u -> FnBox { value: value }.value(while (false) (u) <++> Box { n }) === Flag { tick }
def tOuterShadow(u: String, value: (Void) -> Box, tick: Void, n: Int): Void =
    while 0 <#> u -> FnBox { value }.value(while (false) (u) <++> Box { n }) === Flag { tick }
def tNonLastInfix(u: String, value: (Void) -> Box, tick: Void, n: Int): Void =
    while 0 <#> u -> FnBox { value } <~> (while (false) (u) <++> Box { n }) === Flag { tick }

def main(): Void = {
    tOrig(make, (), 1);
    tExplicit(make, (), 1);
    tOuterShadow("outer", make, (), 1);
    tNonLastInfix("outer", make, (), 1);
    printLn("ok")
}
EOF
assert_fmt_invariant "r13_candb_scope" "$TMP_DIR/r13_candb_scope.sdr" "ok"

"$PYTHON" - "$ABS_SIDRA" "$ABS_RT" "$TMP_DIR" "$EXE_EXT" << 'PYEOF'
import os, subprocess, sys
sidra, rt, tmp, exe_ext = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
proj = os.path.join(tmp, "r13_mod_scope")
os.makedirs(os.path.join(proj, "src"), exist_ok=True)
with open(os.path.join(proj, "sidra.toml"), "w") as f:
    f.write('[package]\nname = "r13_mod_scope"\nversion = "0.1.0"\n')
with open(os.path.join(proj, "src", "mod_u.sdr"), "w") as f:
    f.write('pub def u: String = "mod"\n')
with open(os.path.join(proj, "src", "main.sdr"), "w") as f:
    f.write("""use mod_u.u
data Box { n: Int }
data FnBox { value: (Void) -> Box }
data Flag { tick: Int }
def (<#>)(i: Int, f: Int -> Bool): Bool = false
def (<++>)(i: Int, b: Box): Void = ()
def (===)(b: Box, f: Int -> Flag): Bool = false
def (<+>)(i: Int, f: Int -> (((Void) -> Box) -> FnBox)): Bool = false
def (<*>)(v: Void, s: String): Void = printLn(s)
def (<|>)(v: Void, f: Flag): Void = ()
def make(x: Void): Box = Box(1)

def tCandB(value: (Void) -> Box, tick: Void, n: Int): Void =
    while 0 <#> u -> FnBox { value }.value(while (false) (u) <++> Box { n }) === Flag { tick }
def tCandA(value: Void, tick: Int): Void =
    while 0 <+> u -> FnBox { value } <*> u <|> Flag { tick }

def main(): Void = {
    tCandB(make, (), 1);
    tCandA((), 1);
    printLn("done")
}
""")
exe = os.path.join(tmp, "r13_mod_scope_bin" + exe_ext)
r = subprocess.run([sidra, "build", "--no-cache", "--runtime", rt, "-O2", "-o", exe], cwd=proj, capture_output=True, text=True)
if r.returncode != 0:
    sys.stderr.write(f"FAIL [r13_mod_scope]: rc={r.returncode} {r.stderr}\n")
    sys.exit(1)
got = "|".join(subprocess.check_output([exe], text=True).replace("\r\n", "\n").strip().splitlines())
if got != "mod|done":
    sys.stderr.write(f"FAIL [r13_mod_scope]: expected 'mod|done', got {got!r}\n")
    sys.exit(1)
print(f"PASS [r13_mod_scope]: {got}")
PYEOF

# 19d. Nested loop -> lambda `inLoop` reset rejects `break` and `continue`
cat > "$TMP_DIR/r13_nested_loop_lam_break.sdr" << 'EOF'
data Box { value: Int }
data Flag { tick: Int }
def (<++>)(u: Void, f: Flag): Void = ()
def (<#>)(a: Int, f: Int -> (Int -> Box)): Bool = false
def (<*>)(b: Bool, x: t): t = x
def pass(u: Void): Bool = false
def test(value: Void, tick: Int): Void =
    while (true) {
        while 0 <#> a -> pass({ break; while a <#> b -> pass(()) <*> Box { value } <++> Flag { tick } }) <*> Box { value } <++> Flag { tick }
    }
def main(): Void = test((), 1)
EOF
assert_diag "r13_nested_loop_lam_break" "$TMP_DIR/r13_nested_loop_lam_break.sdr" "Control-flow error" "break"

cat > "$TMP_DIR/r13_nested_loop_lam_cont.sdr" << 'EOF'
data Box { value: Int }
data Flag { tick: Int }
def (<++>)(u: Void, f: Flag): Void = ()
def (<#>)(a: Int, f: Int -> (Int -> Box)): Bool = false
def (<*>)(b: Bool, x: t): t = x
def pass(u: Void): Bool = false
def test(value: Void, tick: Int): Void =
    while (true) {
        while 0 <#> a -> pass({ continue; while a <#> b -> pass(()) <*> Box { value } <++> Flag { tick } }) <*> Box { value } <++> Flag { tick }
    }
def main(): Void = test((), 1)
EOF
assert_diag "r13_nested_loop_lam_cont" "$TMP_DIR/r13_nested_loop_lam_cont.sdr" "Control-flow error" "continue"

# ==============================================================================
# 20. Round 14 regressions:
#     20a. P1-1: Real-env spine hoisting for destructured params (Bool, generic, nested, shadow, curried, let, B-wins)
#     20b. P1-2: Dual-scope postfix / non-final infix / poly linear `calls=N` + single-tree linear loader rewrites
#     20c. P1-3: Second right-edge lambda param shadowing module import (`AchHeader`, `AchCall`, `AchOp`, String import, bpkg roundtrip)
#     20d. P2-1: `freshSlotOwnedBefore` & `importTrialType` unit test (boundary n vs n+1, mode bits, isolation, subst linkage)
# ==============================================================================

# 20a. P1-1: Exact `pattern_bool.sdr` + generic, nested destructuring, shadowing, curried, block-let, B-wins
cat > "$TMP_DIR/r14_pattern_bool.sdr" << 'EOF'
data Box { value: Int }
data Flag { tick: Int }
def (<++>)(u: Void, f: Flag): Void = ()
def (<#>)(i: Int, f: ((Bool, Int)) -> (Int -> Box)): Bool = false
def (<*>)(b: Bool, x: t): t = x
def pass(u: Void): Bool = false
def grouped(value: Void, tick: Int): Void =
    while (0 <#> ((a, b)) -> pass(while (a) () <++> Flag { tick }) <*> Box) { value } <++> Flag { tick }
def shorthand(value: Void, tick: Int): Void =
    while 0 <#> ((a, b)) -> pass(while (a) () <++> Flag { tick }) <*> Box { value } <++> Flag { tick }
def main(): Void = { grouped((), 1); shorthand((), 1); printLn("ok") }
EOF
assert_fmt_invariant "r14_pattern_bool" "$TMP_DIR/r14_pattern_bool.sdr" "ok"

cat > "$TMP_DIR/r14_pattern_variants.sdr" << 'EOF'
data Box { value: Int }
data Flag { tick: Int }
data Wrap { inner: Bool }
def (<++>)(u: Void, f: Flag): Void = ()
def (<#>)(i: Int, f: ((Bool, Int)) -> (Int -> Box)): Bool = false
def (<##>)(x: t, f: t -> (Int -> Box)): Bool = false
def (<###>)(i: Int, f: ((Int, (Bool, Wrap))) -> (Int -> Box)): Bool = false
def (<####>)(i: Int, f: Int -> ((Bool, Int)) -> (Int -> Box)): Bool = false
def (<$$>)(i: Int, f: ((Bool, Int)) -> Bool): Bool = false
def (<*>)(b: Bool, x: t): t = x
def (===)(b: Box, f: Int -> Flag): Bool = false
def pass(u: Void): Bool = false

def testGeneric(value: Void, tick: Int): Void =
    while (true, 1) <##> ((a, b)) -> pass(while (a) () <++> Flag { tick }) <*> Box { value } <++> Flag { tick }
def testGenericParam(p: (Bool, u), value: Void, tick: Int): Void =
    while p <##> ((a, b)) -> pass(while (a) () <++> Flag { tick }) <*> Box { value } <++> Flag { tick }
def testLocalTuple(value: Void, tick: Int): Void = {
    let p = (true, "hi");
    while p <##> ((a, b)) -> pass(while (a) () <++> Flag { tick }) <*> Box { value } <++> Flag { tick }
}
def testNestedPat(value: Void, tick: Int): Void =
    while 0 <###> ((x, (a, Wrap { inner: w }))) -> pass(while (a && w) () <++> Flag { tick }) <*> Box { value } <++> Flag { tick }
def testShadow(a: Int, value: Void, tick: Int): Void =
    while 0 <#> ((a, b)) -> pass(while (a) () <++> Flag { tick }) <*> Box { value } <++> Flag { tick }
def testCurried(value: Void, tick: Int): Void =
    while 0 <####> x -> ((a, b)) -> pass(while (a) () <++> Flag { tick }) <*> Box { value } <++> Flag { tick }
def testLetBlock(flag: Int, value: Void, tick: Int): Void =
    while 0 <#> ((x, y)) -> pass({ let flag = x; while (flag) () <++> Flag { tick } }) <*> Box { value } <++> Flag { tick }
def testBWinsBoth(value: Int, tick: Void): Void =
    while 0 <$$> ((a, tick)) -> pass(while (a) () <++> Flag { tick }) <*> Box { value } === Flag { tick }

def main(): Void = {
    testGeneric((), 1);
    testGenericParam((true, "x"), (), 1);
    testLocalTuple((), 1);
    testNestedPat((), 1);
    testShadow(99, (), 1);
    testCurried((), 1);
    testLetBlock(99, (), 1);
    testBWinsBoth(1, ());
    printLn("ok")
}
EOF
assert_fmt_invariant "r14_pattern_variants" "$TMP_DIR/r14_pattern_variants.sdr" "ok"

# 20b. P1-2: Linear `calls=N` + linear `[loader] rewrites` for nested postfix, non-final infix, and poly `<#>`
"$PYTHON" - "$ABS_SIDRA" "$TMP_DIR" << 'PYEOF'
import os, re, subprocess, sys, time
sidra, tmp = sys.argv[1], sys.argv[2]

def check_counts(name, src, expect_calls):
    p = os.path.join(tmp, f"{name}.sdr")
    with open(p, "w") as f:
        f.write(src)
    env = dict(os.environ, SIDRA_JOBS="1", SIDRA_TRACE_AMBIG_COUNT="1", SIDRA_TRACE_LOADER_REWRITE_COUNT="1")
    t0 = time.monotonic()
    r = subprocess.run([sidra, "check", "--no-project", "--no-cache", p], capture_output=True, text=True, env=env, timeout=10)
    dt = time.monotonic() - t0
    if r.returncode != 0:
        sys.stderr.write(f"FAIL [{name}]: rc={r.returncode} {r.stderr}\n")
        sys.exit(1)
    mc = re.search(r"\[ambig\] calls=(\d+)", r.stderr)
    mr = re.search(r"\[loader\] mod= rewrites=(\d+)", r.stderr)
    calls = int(mc.group(1)) if mc else -1
    rw = int(mr.group(1)) if mr else -1
    if calls != expect_calls:
        sys.stderr.write(f"FAIL [{name}]: expected calls={expect_calls}, got {calls}\n")
        sys.exit(1)
    if dt > 2.0:
        sys.stderr.write(f"FAIL [{name}]: exceeded 2s budget ({dt:.3f}s)\n")
        sys.exit(1)
    return calls, rw, dt

def gen_postfix(depth, poly=False):
    op_sig = "def (<#>)(i: Int, f: Int -> t): Bool = false" if poly else "def (<#>)(i: Int, f: Int -> Bool): Bool = false"
    inner = "()"
    for i in range(depth - 1, -1, -1):
        prev = "0" if (poly or i == 0) else f"v{i-1}"
        inner = f"while {prev} <#> v{i} -> FnBox {{ value }}.value({inner}) === Flag {{ tick }}"
    return f"""data Box {{ n: Int }}
data FnBox {{ value: (Void) -> Box }}
data Flag {{ tick: Int }}
{op_sig}
def (===)(b: Box, f: Int -> Flag): Bool = false
def make(x: Void): Box = Box(1)
def test(value: (Void) -> Box, tick: Void): Void =
    {inner}
def main(): Void = test(make, ())
"""

def gen_nonfinal(depth):
    inner = "()"
    for i in range(depth - 1, -1, -1):
        prev = "0" if i == 0 else f"v{i-1}"
        inner = f"while {prev} <#> v{i} -> Box {{ value }} <+> ({inner}) === Flag {{ tick }}"
    return f"""data Box {{ value: Int }}
data Flag {{ tick: Int }}
def (<#>)(i: Int, f: Int -> Bool): Bool = false
def (<+>)(b: Box, u: Void): Box = b
def (===)(b: Box, f: Int -> Flag): Bool = false
def test(value: Int, tick: Void): Void =
    {inner}
def main(): Void = test(1, ())
"""

c4, rw4, dt4 = check_counts("r14_postfix4", gen_postfix(4, False), 4)
c14, rw14, dt14 = check_counts("r14_postfix14", gen_postfix(14, False), 14)
assert rw14 > 0 and rw14 < rw4 * 4, f"non-linear postfix loader rewrites: rw4={rw4}, rw14={rw14}"
print(f"PASS [r14_postfix]: d=4 calls={c4} rw={rw4} ({dt4:.3f}s), d=14 calls={c14} rw={rw14} ({dt14:.3f}s)")

ci4, rwi4, dti4 = check_counts("r14_nonfinal4", gen_nonfinal(4), 4)
ci14, rwi14, dti14 = check_counts("r14_nonfinal14", gen_nonfinal(14), 14)
assert rwi14 > 0 and rwi14 < rwi4 * 4, f"non-linear nonfinal loader rewrites: rwi4={rwi4}, rwi14={rwi14}"
print(f"PASS [r14_nonfinal]: d=4 calls={ci4} rw={rwi4} ({dti4:.3f}s), d=14 calls={ci14} rw={rwi14} ({dti14:.3f}s)")

cp4, rwp4, dtp4 = check_counts("r14_poly_postfix4", gen_postfix(4, True), 4)
cp14, rwp14, dtp14 = check_counts("r14_poly_postfix14", gen_postfix(14, True), 14)
assert rwp14 > 0 and rwp14 < rwp4 * 4, f"non-linear poly postfix loader rewrites: rwp4={rwp4}, rwp14={rwp14}"
print(f"PASS [r14_poly_postfix]: d=4 calls={cp4} rw={rwp4} ({dtp4:.3f}s), d=14 calls={cp14} rw={rwp14} ({dtp14:.3f}s)")
PYEOF

# 20c. P1-3: Second right-edge lambda param shadowing module import + String import + real bpkg roundtrip
"$PYTHON" - "$ABS_SIDRA" "$ABS_RT" "$TMP_DIR" "$EXE_EXT" << 'PYEOF'
import os, subprocess, sys
sidra, rt, tmp, exe_ext = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
root = os.path.join(tmp, "r14_p1_3")
up_dir = os.path.join(root, "up")
app_dir = os.path.join(root, "app")
os.makedirs(os.path.join(up_dir, "src"), exist_ok=True)
os.makedirs(os.path.join(app_dir, "src"), exist_ok=True)
with open(os.path.join(up_dir, "sidra.toml"), "w") as f:
    f.write('[package]\nname = "up"\nversion = "0.1.0"\n')
with open(os.path.join(up_dir, "src", "mod_tick.sdr"), "w") as f:
    f.write('pub def tick: Int = 99\n')
with open(os.path.join(up_dir, "src", "mod_str.sdr"), "w") as f:
    f.write('pub def tick: String = "nope"\n')
with open(os.path.join(up_dir, "src", "mod_u.sdr"), "w") as f:
    f.write('pub def u: Int = 55\n')
with open(os.path.join(up_dir, "src", "mod_alias.sdr"), "w") as f:
    f.write('pub def val: Int = 77\n')
pad = "\n".join(f"pub def pad_{i}(x: Int): Int = x + {i}" for i in range(40))
with open(os.path.join(up_dir, "src", "lib.sdr"), "w") as f:
    f.write("""use up.mod_tick.tick
use up.mod_u.u
use up.mod_alias as a
use std.str.intToStr
data Box { value: Int }
data Flag { tick: Int }
def (<+>)(x: Int, f: Int -> Box): Bool = false
def (<++>)(v: Void, f: Int -> Flag): String =
    if (f(7).tick == 7) "local" else "wrong"
def (<#>)(i: Int, f: Int -> (Int -> Box)): Bool = false
def (<===>)(v: Void, x: Int): String = "u:" + intToStr(x)
def (<~>)(v: Void, x: Int): String = "al2:" + intToStr(x)
def (<|>)(s: String, f: Flag): String = s + ":" + intToStr(f.tick)
def (<->)(i: Int, f: Int -> Flag): String =
    if (f(7).tick == 7) "op_local" else "op_wrong"
pub def runAll(value: Void, flag: Bool, ffn: Int -> Bool): String = {
    let c1 = while 0 <+> Box { value } <++> tick -> Flag { tick };
    let c2 = while 0 <+> Box { value } <++> tick -> Flag { tick: tick };
    let d1 = while 0 <#> u -> Box { value } <===> u;
    let d2 = while 0 <#> a -> Box { value } <===> a.val;
    let d3 = while 0 <#> a -> Box { value } <~> a.val <|> Flag { tick };
    let e1 = if (flag) () <++> tick -> Flag { tick } else "no";
    let e2 = if (flag) - 1 <-> tick -> Flag { tick } else "no";
    let g1 = if (ffn) (1) { tick } else 0;
    c1 + "|" + c2 + "|" + d1 + "|" + d2 + "|" + d3 + "|" + e1 + "|" + e2 + "|" + intToStr(g1)
}
""" + "\n" + pad + "\n")
with open(os.path.join(up_dir, "src", "str_mod.sdr"), "w") as f:
    f.write("""use up.mod_str.tick
data Box { value: Int }
data Flag { tick: Int }
def (<+>)(x: Int, f: Int -> Box): Bool = false
def (<++>)(v: Void, f: Int -> Flag): String =
    if (f(7).tick == 7) "str_local" else "str_wrong"
pub def runStr(value: Void): String =
    while 0 <+> Box { value } <++> tick -> Flag { tick }
""")
up_toml_path = up_dir.replace("\\", "/")
with open(os.path.join(app_dir, "sidra.toml"), "w") as f:
    f.write(f'[package]\nname = "app"\nversion = "0.1.0"\nentry = "src/main.sdr"\n\n[deps]\nup = {{ path = "{up_toml_path}" }}\n')
with open(os.path.join(app_dir, "src", "main.sdr"), "w") as f:
    f.write('use up.lib.runAll\nuse up.str_mod.runStr\ndef main(): Void = printLn(runAll((), true, _ -> true) + "|" + runStr(()))\n')
home_dir = os.path.join(root, "home")
cache_dir = os.path.join(root, "cache")
os.makedirs(cache_dir, exist_ok=True)
env = dict(os.environ, HOME=home_dir, USERPROFILE=home_dir, SIDRA_HOME=os.path.join(home_dir, ".sidra"), SIDRA_CACHE_DIR=cache_dir)
bin1 = os.path.join(root, "app1" + exe_ext)
r1 = subprocess.run([sidra, "build", "--runtime", rt, "-o", bin1], cwd=app_dir, capture_output=True, text=True, env=env)
if r1.returncode != 0:
    sys.stderr.write(f"FAIL [r14_p1_3 cold]: {r1.stderr}\n")
    sys.exit(1)
expected = "local|local|u:55|u:77|al2:77:99|local|op_local|99|str_local"
o1 = subprocess.check_output([bin1], text=True).replace("\r\n", "\n").strip()
if o1 != expected:
    sys.stderr.write(f"FAIL [r14_p1_3 cold]: expected {expected!r}, got {o1!r}\n")
    sys.exit(1)
bpkg_paths = [os.path.join(r, fn) for r, _, fs in os.walk(cache_dir) for fn in fs if fn.startswith("bpkg_")]
up_bpkgs = [p for p in bpkg_paths if b"up.lib" in open(p, "rb").read()]
if not up_bpkgs:
    sys.stderr.write(f"FAIL [r14_p1_3]: expected bpkg_*.sdrbuild containing up.lib, got {bpkg_paths}\n")
    sys.exit(1)
with open(os.path.join(app_dir, "src", "main.sdr"), "w") as f:
    f.write('use up.lib.runAll\nuse up.str_mod.runStr\ndef main(): Void = printLn("warm:" + runAll((), true, _ -> true) + "|" + runStr(()))\n')
bin2 = os.path.join(root, "app2" + exe_ext)
warm_env = dict(env, SIDRA_CACHE_STATS="1")
r2 = subprocess.run([sidra, "build", "--runtime", rt, "-o", bin2], cwd=app_dir, capture_output=True, text=True, env=warm_env)
if r2.returncode != 0:
    sys.stderr.write(f"FAIL [r14_p1_3 warm]: {r2.stderr}\n")
    sys.exit(1)
import re as _re
m_hit = _re.search(r"build_pkg_hit=(\d+)", r2.stderr)
if not m_hit or int(m_hit.group(1)) != 2 or "mod_sig_fallback=1" in r2.stderr:
    sys.stderr.write(f"FAIL [r14_p1_3 warm cache stats]: expected build_pkg_hit=2 without fallback, got:\n{r2.stderr}\n")
    sys.exit(1)
o2 = subprocess.check_output([bin2], text=True).replace("\r\n", "\n").strip()
if o2 != "warm:" + expected:
    sys.stderr.write(f"FAIL [r14_p1_3 warm]: expected {'warm:' + expected!r}, got {o2!r}\n")
    sys.exit(1)
print(f"PASS [r14_p1_3_bpkg]: {o1} (build_pkg_hit={m_hit.group(1)}, up_bpkgs={len(up_bpkgs)})")
PYEOF

# 20d. P2-1: Direct unit test of `freshSlotOwnedBefore` & `importTrialType`
cat > "$TMP_DIR/r14_p2_1_slots.sdr" << 'EOF'
use ast.{Span, Type, TyVoid, TyFresh, TyTuple, TyArr, TyCon, typesEqual}
use infer.unify.{initInferCtx, freshVar, freshModeVar, freshSlotOwnedBefore, importTrialType, unifyTypes, zonkType}
use std.result.{Ok, Err}

def slotOf(t: Type): Int = match t { TyFresh(s) -> s, _ -> -1 }

def main(): Void = {
    let ctx = initInferCtx();
    let i = cell 0;
    let lastTy = cell (TyCon("Void"));
    while (@i < 9) {
        lastTy <- freshVar(ctx);
        i <- @i + 1
    };
    let outerMode = freshModeVar(ctx);
    let baseUnique = @ctx.unique;
    let outerTy = @lastTy;
    if (baseUnique != 10) panic("expected baseUnique=10");
    if (!freshSlotOwnedBefore(slotOf(outerTy), baseUnique)) panic("outerTy n=9 must be owned");
    if (!freshSlotOwnedBefore(slotOf(outerMode), baseUnique)) panic("outerMode n=10 must be owned");
    let privTySlot = (baseUnique + 1) * 2;
    let privModeSlot = (baseUnique + 2) * 2 + 1;
    if (freshSlotOwnedBefore(privTySlot, baseUnique)) panic("privTy n=11 must not be owned");
    if (freshSlotOwnedBefore(privModeSlot, baseUnique)) panic("privMode n=12 must not be owned");
    let trialTy = TyTuple([
        outerTy,
        TyArr(outerMode, TyVoid, [TyFresh(privTySlot)], TyFresh(privTySlot)),
        TyArr(TyFresh(privModeSlot), TyVoid, [outerTy], TyFresh(privModeSlot))
    ]);
    let imp1 = importTrialType(ctx, baseUnique, trialTy);
    let imp2 = importTrialType(ctx, baseUnique, trialTy);
    match (imp1, imp2) {
        (TyTuple(Cons(o1, Cons(TyArr(om1, _, Cons(p1a, Nil), p1b), Cons(TyArr(pm1a, _, Cons(o1b, Nil), pm1b), Nil)))),
         TyTuple(Cons(o2, Cons(TyArr(om2, _, Cons(p2a, Nil), p2b), Cons(TyArr(pm2a, _, Cons(o2b, Nil), pm2b), Nil))))) -> {
            if (!typesEqual(o1, outerTy) || !typesEqual(o1b, outerTy) || !typesEqual(o2, outerTy)) panic("outerTy remapped");
            if (!typesEqual(om1, outerMode) || !typesEqual(om2, outerMode)) panic("outerMode remapped");
            if (!typesEqual(p1a, p1b)) panic("repeated privTy diverged");
            if (!typesEqual(pm1a, pm1b)) panic("repeated privMode diverged");
            if (typesEqual(p1a, p2a)) panic("two trials shared privTy");
            if (typesEqual(pm1a, pm2a)) panic("two trials shared privMode");
            if ((slotOf(p1a) & 1) != 0) panic("remapped normal slot got mode bit");
            if ((slotOf(pm1a) & 1) != 1) panic("remapped mode slot lost mode bit");
            let sp = Span { fileId: 0, start: 0, end: 0 };
            match unifyTypes(ctx.subst, outerTy, TyCon("Bool"), sp) {
                Ok(_) -> (),
                Err(e) -> panic("unify failed: " + e),
            };
            if (!typesEqual(zonkType(ctx.subst, o1), TyCon("Bool"))) panic("imported outerTy lost subst linkage");
            printLn("p2_1_ok")
        },
        _ -> panic("unexpected shape"),
    }
}
EOF
"$ABS_SIDRA" build --no-cache --runtime "$ABS_RT" "$TMP_DIR/r14_p2_1_slots.sdr" -o "$TMP_DIR/r14_p2_1_slots$EXE_EXT"
R14_P2_1_OUT="$("$TMP_DIR/r14_p2_1_slots$EXE_EXT" | tr -d '\r')"
if [ "$R14_P2_1_OUT" != "p2_1_ok" ]; then
    echo "FAIL [r14_p2_1_slots]: expected 'p2_1_ok', got '$R14_P2_1_OUT'" >&2
    exit 1
fi
echo "PASS [r14_p2_1_slots]: $R14_P2_1_OUT"

# ==============================================================================
# 21. Round 15 regressions:
#     21a. P1-1: Suffix/infix loop-control guard (`break`/`continue` outside A rejected at exact line, outer loop & B-cond legal, lambda rejected)
#     21b. P1-2: Late-failing Candidate A linear `calls=N` (4 & 14 layers + alternating types 14 layers + distinct outer vs lambda runtime values)
#     21c. P1-3: Hoisted generic operator LHS propagates type into RHS destructuring (`pair(...) <##> ((a, b)) -> ...`, `let p` control, nested/shadow)
#     21d. P2-1: Single append-only `Vec` undo trail (inner-commit+outer-rollback, inner-rollback+outer-continue, linear trail ops 16 vs 32)
# ==============================================================================

# 21a. P1-1: Suffix `break`/`continue` loop-control checks
cat > "$TMP_DIR/r15_suffix_break.sdr" << 'EOF'
data Box { value: Int }
data Flag { tick: Int }
def (<+>)(a: Int, b: Int -> Box): Bool = false
def (<~>)(a: Void, b: Void): Void = ()
def (<++>)(u: Void, f: Flag): Void = ()
def test(value: Void, tick: Int): Void =
    while 0 <+> Box { value } <~> ({
        break;
        while 0 <+> Box { value } <++> Flag { tick }
    }) <++> Flag { tick }
def main(): Void = test((), 1)
EOF
assert_diag "r15_suffix_break" "$TMP_DIR/r15_suffix_break.sdr" "Control-flow error" ":8:9:"

cat > "$TMP_DIR/r15_suffix_continue.sdr" << 'EOF'
data Box { value: Int }
data Flag { tick: Int }
def (<+>)(a: Int, b: Int -> Box): Bool = false
def (<~>)(a: Void, b: Void): Void = ()
def (<++>)(u: Void, f: Flag): Void = ()
def test(value: Void, tick: Int): Void =
    while 0 <+> Box { value } <~> ({
        continue;
        while 0 <+> Box { value } <++> Flag { tick }
    }) <++> Flag { tick }
def main(): Void = test((), 1)
EOF
assert_diag "r15_suffix_continue" "$TMP_DIR/r15_suffix_continue.sdr" "Control-flow error" ":8:9:"

cat > "$TMP_DIR/r15_suffix_loop_controls.sdr" << 'EOF'
data Box { value: Int }
data Flag { tick: Int }
def (<+>)(a: Int, b: Int -> Box): Bool = false
def (<++>)(a: Int, b: Box): Box = b
def (<~>)(a: Void, b: Void): Void = ()
def (<~~>)(b: Box, u: Void): Box = b
def (<|>)(u: Void, f: Flag): Void = ()
def (===)(b: Box, f: Int -> Flag): Bool = false

def outerLoopOk(value: Void, tick: Int): Void =
    while (true) {
        while 0 <+> Box { value } <~> ({
            break;
            while 0 <+> Box { value } <|> Flag { tick }
        }) <|> Flag { tick }
    }

def candBCondBreakOk(value: Int, tick: Void): Void =
    while 0 <++> Box { value } <~~> ({
        break;
        while 0 <++> Box { value } === Flag { tick }
    }) === Flag { tick }

def main(): Void = { outerLoopOk((), 1); candBCondBreakOk(1, ()); printLn("ok") }
EOF
assert_fmt_invariant "r15_suffix_loop_controls" "$TMP_DIR/r15_suffix_loop_controls.sdr" "ok"

cat > "$TMP_DIR/r15_candb_lam_break.sdr" << 'EOF'
data Box { value: Int }
data Flag { other: Int }
def (<#>)(a: Int, f: Int -> Bool): Bool = false
def (<~>)(b: Box, u: Void): Box = b
def (===)(b: Box, f: Int -> Flag): Bool = false
def test(value: Int, tick: Void): Void =
    while (true) {
        while 0 <#> x -> Box { value } <~> ({
            break;
            ()
        }) === Flag { tick }
    }
def main(): Void = test(1, ())
EOF
set +e
R15_LAM_OUT="$("$ABS_SIDRA" check --no-project --no-cache "$TMP_DIR/r15_candb_lam_break.sdr" 2>&1)"
R15_LAM_RC=$?
set -e
if [ "$R15_LAM_RC" -eq 0 ] || ! echo "$R15_LAM_OUT" | grep -q '9:13: error\[Control-flow error\]: `break` can only be used inside a `for` or `while` loop'; then
    echo "FAIL [r15_candb_lam_break]: expected exact 9:13 Control-flow error for break across lambda, got rc=$R15_LAM_RC: $R15_LAM_OUT" >&2
    exit 1
fi
echo "PASS [r15_candb_lam_break]: rejected break across lambda with exact 9:13 Control-flow error"

# Deferred `?` + suffix `break` outside loop must also report exact Control-flow error
cat > "$TMP_DIR/r15_try_suffix_break.sdr" << 'EOF'
use std.option.{Option, Some}
data Box { value: Int }
data Flag { tick: Int }
def (<+>)(i: Int, f: Int -> Box): Bool = false
def (<~>)(a: Void, b: Void): Void = ()
def (<|>)(u: Void, f: Flag): Void = ()
def optZero(): Option Int = Some(0)
def test(value: Void, tick: Int): Option Void = {
    while optZero()? <+> Box { value } <~> ({
        break;
        while optZero()? <+> Box { value } <|> Flag { tick }
    }) <|> Flag { tick };
    Some(())
}
def main(): Void = { let _ = test((), 1); () }
EOF
set +e
R15_TRY_BRK_OUT="$("$ABS_SIDRA" check --no-project --no-cache "$TMP_DIR/r15_try_suffix_break.sdr" 2>&1)"
R15_TRY_BRK_RC=$?
set -e
if [ "$R15_TRY_BRK_RC" -eq 0 ] || ! echo "$R15_TRY_BRK_OUT" | grep -q '10:9: error\[Control-flow error\]: `break` can only be used inside a `for` or `while` loop'; then
    echo "FAIL [r15_try_suffix_break]: expected exact 10:9 Control-flow error, got rc=$R15_TRY_BRK_RC: $R15_TRY_BRK_OUT" >&2
    exit 1
fi
echo "PASS [r15_try_suffix_break]: rejected deferred-? suffix break with exact 10:9 Control-flow error"

# 21b. P1-2: Late-failing Candidate A linear calls (4 & 14 layers + alternating types 14 layers + distinct runtime values)
"$PYTHON" - "$ABS_SIDRA" "$ABS_RT" "$TMP_DIR" "$EXE_EXT" << 'PYEOF'
import os, re, subprocess, sys, time
sidra, rt, tmp, exe_ext = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]

def check_counts(name, src, expect_calls):
    p = os.path.join(tmp, f"{name}.sdr")
    with open(p, "w") as f:
        f.write(src)
    env = dict(os.environ, SIDRA_JOBS="1", SIDRA_TRACE_AMBIG_COUNT="1", SIDRA_TRACE_LOADER_REWRITE_COUNT="1")
    t0 = time.monotonic()
    r = subprocess.run([sidra, "check", "--no-project", "--no-cache", p], capture_output=True, text=True, env=env, timeout=10)
    dt = time.monotonic() - t0
    if r.returncode != 0:
        sys.stderr.write(f"FAIL [{name}]: rc={r.returncode} {r.stderr}\n")
        sys.exit(1)
    mc = re.search(r"\[ambig\] calls=(\d+)", r.stderr)
    mr = re.search(r"\[loader\] mod= rewrites=(\d+)", r.stderr)
    calls = int(mc.group(1)) if mc else -1
    rw = int(mr.group(1)) if mr else -1
    if calls != expect_calls or dt > 2.0:
        sys.stderr.write(f"FAIL [{name}]: expected calls={expect_calls}, got {calls} ({dt:.3f}s)\n")
        sys.exit(1)
    return calls, rw, dt

def gen_late_fail(depth):
    inner = "()"
    for _ in range(depth):
        inner = f"while u <#> u -> Box {{ value }} <+> ({inner}) === Flag {{ tick }}"
    return f"""data Box {{ value: Void }}
data Flag {{ tick: Int }}
def (<#>)(i: Int, f: Int -> t): Bool = false
def (<+>)(b: t, v: Void): Box = Box(())
def (===)(b: Box, f: Int -> Flag): Bool = false
def test(u: Int, value: Void, tick: Void): Void =
    {inner}
def main(): Void = test(0, (), ())
"""

def gen_late_fail_alt(depth):
    inner = "()"
    for i in range(depth - 1, -1, -1):
        op = "<##>" if (i % 2 == 0) else "<###>"
        inner = f"while u {op} u -> Box {{ value }} <+> ({inner}) === Flag {{ tick }}"
    return f"""data Box {{ value: Void }}
data Flag {{ tick: Int }}
def (<##>)(x: a, f: String -> t): Bool = false
def (<###>)(x: a, f: Int -> t): Bool = false
def (<+>)(b: t, v: Void): Box = Box(())
def (===)(b: Box, f: Int -> Flag): Bool = false
def test(u: Int, value: Void, tick: Void): Void =
    {inner}
def main(): Void = test(0, (), ())
"""

c4, rw4, dt4 = check_counts("r15_late_fail4", gen_late_fail(4), 4)
c14, rw14, dt14 = check_counts("r15_late_fail14", gen_late_fail(14), 14)
assert rw14 < rw4 * 4, (rw4, rw14)
ca14, rwa14, dta14 = check_counts("r15_late_fail_alt14", gen_late_fail_alt(14), 14)
print(f"PASS [r15_late_fail]: d=4 calls={c4} rw={rw4} ({dt4:.3f}s), d=14 calls={c14} rw={rw14} ({dt14:.3f}s), alt14 calls={ca14} ({dta14:.3f}s)")

# Distinct outer vs lambda values for same-named `u`
p_val = os.path.join(tmp, "r15_diff_values.sdr")
b_val = os.path.join(tmp, "r15_diff_values" + exe_ext)
with open(p_val, "w") as f:
    f.write("""use std.str.intToStr
data Box { value: Void }
data Flag { tick: Int }
def (<#>)(i: Int, f: Int -> t): Bool = { let _ = f(77); false }
def (<+>)(b: t, v: Void): Box = Box(())
def (===)(b: Box, f: Int -> Flag): Bool = false
def (<++>)(b: Box, f: Flag): Void = ()
def log(tag: String, x: Int): Void = printLn(tag + ":" + intToStr(x))

def testBWins(u: Int, value: Void, tick: Void): Void =
    while u <#> u -> Box { value } <+> ({
        log("B", u);
        while u <#> u -> Box { value } <+> (log("B2", u)) === Flag { tick }
    }) === Flag { tick }

def testAWins(u: Int, value: Void, tick: Int): Void =
    while u <#> u -> Box { value } <+> ({
        log("A", u);
        while u <#> u -> Box { value } <+> (log("A2", u)) <++> Flag { tick }
    }) <++> Flag { tick }

def main(): Void = {
    testBWins(10, (), ());
    testAWins(10, (), 1)
}
""")
r = subprocess.run([sidra, "build", "--no-project", "--no-cache", "--runtime", rt, p_val, "-o", b_val], capture_output=True, text=True)
if r.returncode != 0:
    sys.stderr.write(f"FAIL [r15_diff_values]: {r.stderr}\n")
    sys.exit(1)
got = "|".join(subprocess.check_output([b_val], text=True).replace("\r\n", "\n").strip().splitlines())
if got != "B:77|B2:77|A:10|A2:10":
    sys.stderr.write(f"FAIL [r15_diff_values]: expected B:77|B2:77|A:10|A2:10, got {got!r}\n")
    sys.exit(1)
print(f"PASS [r15_diff_values]: {got}")
PYEOF

# 21c. P1-3: Hoisted generic operator LHS propagates type into RHS destructuring
cat > "$TMP_DIR/r15_hoisted_lhs_generic.sdr" << 'EOF'
data Box { value: Int }
data Flag { tick: Int }
data Wrap { inner: Bool }
def (<++>)(u: Void, f: Flag): Void = ()
def (<##>)(x: t, f: t -> (Int -> Box)): Bool = false
def (<*>)(b: Bool, x: t): t = x
def pass(u: Void): Bool = false
def pair(u: Void): (Bool, Int) = (true, 1)
def nestedPair(u: Void): (Int, (Bool, Wrap)) = (7, (true, Wrap { inner: false }))

def testDirect(value: Void, tick: Int): Void =
    while pair(while (false) () <++> Flag { tick }) <##> ((a, b)) ->
        pass(while (a) () <++> Flag { tick }) <*> Box { value } <++> Flag { tick }

def testLetControl(value: Void, tick: Int): Void = {
    let p = pair(while (false) () <++> Flag { tick });
    while p <##> ((a, b)) ->
        pass(while (a) () <++> Flag { tick }) <*> Box { value } <++> Flag { tick }
}

def testNestedShadow(a: Int, w: Int, value: Void, tick: Int): Void =
    while nestedPair(while (false) () <++> Flag { tick }) <##> ((x, (a, Wrap { inner: w }))) ->
        pass(while (a && w) () <++> Flag { tick }) <*> Box { value } <++> Flag { tick }

def main(): Void = {
    testDirect((), 1);
    testLetControl((), 1);
    testNestedShadow(99, 88, (), 1);
    printLn("ok")
}
EOF
assert_fmt_invariant "r15_hoisted_lhs_generic" "$TMP_DIR/r15_hoisted_lhs_generic.sdr" "ok"

# 21d. P2-1: Single append-only Vec undo trail unit test (nested commit/rollback & linear ops)
cat > "$TMP_DIR/r15_p2_1_trail.sdr" << 'EOF'
use ast.{Type, TyCon, TyFresh, typesEqual}
use infer.unify.{
    initInferCtx, freshVar, substGetSlot, substInsertSlot,
    tySubstPushTxn, tySubstCommitNestedTxn, tySubstRollbackNestedTxn, tySubstTrailOps
}
use std.option.{Some, None}
use std.str.intToStr

def slotOf(t: Type): Int = match t { TyFresh(s) -> s, _ -> -1 }

def runChain(depth: Int): Int = {
    let ctx = initInferCtx();
    let slots = cell Nil;
    let i = cell 0;
    while (@i < depth) {
        slots <- Cons(slotOf(freshVar(ctx)), @slots);
        i <- @i + 1
    };
    let opsBefore = tySubstTrailOps(ctx.subst);
    let marks = cell Nil;
    let cur = cell (@slots);
    while (match @cur { Nil -> false, _ -> true }) {
        match @cur {
            Cons(sl, rest) -> {
                let m = tySubstPushTxn(ctx.subst);
                marks <- Cons(m, @marks);
                substInsertSlot(ctx.subst, sl, TyCon("Int"));
                cur <- rest
            },
            Nil -> (),
        }
    };
    let cm = cell (@marks);
    while (match @cm { Nil -> false, _ -> true }) {
        match @cm {
            Cons(m, rest) -> {
                tySubstCommitNestedTxn(ctx.subst, m);
                cm <- rest
            },
            Nil -> (),
        }
    };
    tySubstTrailOps(ctx.subst) - opsBefore
}

def main(): Void = {
    let ctx = initInferCtx();
    let s1 = slotOf(freshVar(ctx));
    let s2 = slotOf(freshVar(ctx));
    let s3 = slotOf(freshVar(ctx));

    let mOuter = tySubstPushTxn(ctx.subst);
    substInsertSlot(ctx.subst, s1, TyCon("Int"));
    let mInner = tySubstPushTxn(ctx.subst);
    substInsertSlot(ctx.subst, s2, TyCon("Bool"));
    tySubstCommitNestedTxn(ctx.subst, mInner);
    match substGetSlot(ctx.subst, s2) {
        Some(t) if (typesEqual(t, TyCon("Bool"))) -> (),
        _ -> panic("inner commit did not keep s2"),
    };
    tySubstRollbackNestedTxn(ctx.subst, mOuter);
    match (substGetSlot(ctx.subst, s1), substGetSlot(ctx.subst, s2)) {
        (None, None) -> (),
        _ -> panic("outer rollback did not undo committed inner write"),
    };

    let mOuter2 = tySubstPushTxn(ctx.subst);
    substInsertSlot(ctx.subst, s1, TyCon("String"));
    let mInner2 = tySubstPushTxn(ctx.subst);
    substInsertSlot(ctx.subst, s2, TyCon("Float"));
    substInsertSlot(ctx.subst, s1, TyCon("Bool"));
    tySubstRollbackNestedTxn(ctx.subst, mInner2);
    match (substGetSlot(ctx.subst, s1), substGetSlot(ctx.subst, s2)) {
        (Some(t), None) if (typesEqual(t, TyCon("String"))) -> (),
        _ -> panic("inner rollback failed to restore s1/s2"),
    };
    substInsertSlot(ctx.subst, s3, TyCon("Char"));
    tySubstCommitNestedTxn(ctx.subst, mOuter2);
    match (substGetSlot(ctx.subst, s1), substGetSlot(ctx.subst, s2), substGetSlot(ctx.subst, s3)) {
        (Some(t1), None, Some(t3)) if (typesEqual(t1, TyCon("String")) && typesEqual(t3, TyCon("Char"))) -> (),
        _ -> panic("outer commit after inner rollback failed"),
    };

    let ops16 = runChain(16);
    let ops32 = runChain(32);
    if (ops16 != 16 || ops32 != 32) {
        panic("non-linear trail ops: ops16=" + intToStr(ops16) + " ops32=" + intToStr(ops32))
    };
    printLn("p2_1_trail_ok:" + intToStr(ops16) + ":" + intToStr(ops32))
}
EOF
"$ABS_SIDRA" build --no-cache --runtime "$ABS_RT" "$TMP_DIR/r15_p2_1_trail.sdr" -o "$TMP_DIR/r15_p2_1_trail$EXE_EXT"
R15_TRAIL_OUT="$("$TMP_DIR/r15_p2_1_trail$EXE_EXT" | tr -d '\r')"
if [ "$R15_TRAIL_OUT" != "p2_1_trail_ok:16:32" ]; then
    echo "FAIL [r15_p2_1_trail]: expected 'p2_1_trail_ok:16:32', got '$R15_TRAIL_OUT'" >&2
    exit 1
fi
echo "PASS [r15_p2_1_trail]: $R15_TRAIL_OUT"

# =====================================================================
# 22. Round 16 regressions (P1-1 ExFor/ExAmbigCond free-var scoping,
#     P1-2 constrained poly-slot linear hoisting + soundness guards,
#     P1-3 lexical-scope-preserving placeholder restoration + mod alias)
# =====================================================================

# 22a. P1-1: `for` pattern binder inside hoisted suffix is NOT captured as outer free var
cat > "$TMP_DIR/r16_for_shadow.sdr" << 'EOF'
data Box { value: Int }
data Flag { tick: Int }
def (<#>)(i: Int, f: Int -> (Int -> Box)): Bool = false
def (<~>)(a: Void, b: Void): Void = ()
def (<++>)(u: Void, f: Flag): Void = ()
def take(x: Int): Void = ()
def takeStr(s: String): Void = ()

def grouped(value: Void, tick: Int): Void =
    while (0 <#> u -> Box) { value } <~> ({
        for u in [1] { take(u) };
        while (false) () <++> Flag { tick }
    }) <++> Flag { tick }

def shorthand(value: Void, tick: Int): Void =
    while 0 <#> u -> Box { value } <~> ({
        for u in [1] { take(u) };
        while (false) () <++> Flag { tick }
    }) <++> Flag { tick }

def destrFor(value: Void, tick: Int): Void =
    while 0 <#> u -> Box { value } <~> ({
        for (u, v) in [(1, 2)] { take(u); take(v) };
        while (false) () <++> Flag { tick }
    }) <++> Flag { tick }

def outerDiffType(u: String, value: Void, tick: Int): Void =
    while 0 <#> u -> Box { value } <~> ({
        takeStr(u);
        for u in [1] { take(u) };
        while (false) () <++> Flag { tick }
    }) <++> Flag { tick }

def iterOuterRef(u: List Int, value: Void, tick: Int): Void =
    while 0 <#> u -> Box { value } <~> ({
        for u in u { take(u) };
        while (false) () <++> Flag { tick }
    }) <++> Flag { tick }

def nestedNoOuterU(value: Void, tick: Int): Void =
    while 0 <#> u -> Box { value } <~> (
        while 0 <#> u -> Box { value } <~> ({
            for u in [1] { take(u) };
            while (false) () <++> Flag { tick }
        }) <++> Flag { tick }
    ) <++> Flag { tick }

def main(): Void = {
    grouped((), 1);
    shorthand((), 1);
    destrFor((), 1);
    outerDiffType("ok", (), 1);
    iterOuterRef([1, 2], (), 1);
    nestedNoOuterU((), 1);
    printLn("r16_p1_1_ok")
}
EOF
assert_fmt_invariant "r16_for_shadow" "$TMP_DIR/r16_for_shadow.sdr" "r16_p1_1_ok"

# 22b. P1-2: Heterogeneous capture constrained after/before nested ambig stays O(N),
#      while genuinely type-dependent inner syntax choices still roll back soundly
"$PYTHON" - "$ABS_SIDRA" "$TMP_DIR" << 'PYEOF'
import os, re, subprocess, sys, time
sidra, tmp = sys.argv[1], sys.argv[2]

def check_counts(name, src, expect_calls):
    p = os.path.join(tmp, f"{name}.sdr")
    with open(p, "w") as f:
        f.write(src)
    env = dict(os.environ, SIDRA_JOBS="1", SIDRA_TRACE_AMBIG_COUNT="1", SIDRA_TRACE_LOADER_REWRITE_COUNT="1")
    t0 = time.monotonic()
    r = subprocess.run([sidra, "check", "--no-project", "--no-cache", p], capture_output=True, text=True, env=env, timeout=10)
    dt = time.monotonic() - t0
    if r.returncode != 0:
        sys.stderr.write(f"FAIL [{name}]: rc={r.returncode} {r.stderr}\n")
        sys.exit(1)
    mc = re.search(r"\[ambig\] calls=(\d+)", r.stderr)
    calls = int(mc.group(1)) if mc else -1
    if calls != expect_calls or dt > 2.0:
        sys.stderr.write(f"FAIL [{name}]: expected calls={expect_calls}, got {calls} ({dt:.3f}s)\n")
        sys.exit(1)
    return calls, dt

def gen_constrained(depth, pre=False, swap=False):
    if not swap:
        outer_ty, lam_ty, need, arg = "Int", "String", "needString(u)", "0"
    else:
        outer_ty, lam_ty, need, arg = "String", "Int", "needInt(u)", '"hi"'
    inner = f"while 0 <#> u -> Box {{ value }} <+> ({need}) === Flag {{ tick }}"
    for _ in range(depth - 1):
        if pre:
            inner = f"while 0 <#> u -> Box {{ value }} <+> ({{ {need}; {inner} }}) === Flag {{ tick }}"
        else:
            inner = f"while 0 <#> u -> Box {{ value }} <+> ({{ {inner}; {need} }}) === Flag {{ tick }}"
    return f"""data Box {{ value: Void }}
data Flag {{ tick: Int }}
def (<#>)(i: Int, f: {lam_ty} -> t): Bool = false
def (<+>)(b: t, v: Void): Box = Box(())
def (===)(b: Box, f: Int -> Flag): Bool = false
def needString(s: String): Void = ()
def needInt(x: Int): Void = ()
def test(u: {outer_ty}, value: Void, tick: Void): Void =
    {inner}
def main(): Void = test({arg}, (), ())
"""

c4, dt4 = check_counts("r16_constrained_4", gen_constrained(4), 4)
c14, dt14 = check_counts("r16_constrained_14", gen_constrained(14), 14)
c14_pre, dt14_pre = check_counts("r16_constrained_pre_14", gen_constrained(14, pre=True), 14)
c14_sw, dt14_sw = check_counts("r16_constrained_swap_14", gen_constrained(14, swap=True), 14)
c14_sw_pre, dt14_sw_pre = check_counts("r16_constrained_swap_pre_14", gen_constrained(14, pre=True, swap=True), 14)

inner_c = "while 0 <#> u -> Box { value } <+> (onlyStr(u)) === Flag { tick }"
for _ in range(13):
    inner_c = f"while 0 <#> u -> Box {{ value }} <+> ({{ {inner_c}; onlyStr(u) }}) === Flag {{ tick }}"
c14_concept, dt14_concept = check_counts("r16_constrained_concept_14", f"""concept OnlyStr a {{ def onlyStr(x: a): Void }}
instance OnlyStr String {{ def onlyStr(x: String): Void = () }}
data Box {{ value: Void }}
data Flag {{ tick: Int }}
def (<#>)(i: Int, f: String -> t): Bool = false
def (<+>)(b: t, v: Void): Box = Box(())
def (===)(b: Box, f: Int -> Flag): Bool = false
def test(u: Int, value: Void, tick: Void): Void =
    {inner_c}
def main(): Void = test(0, (), ())
""", 14)

inner_id = "while 0 <#> u -> Box { value } <+> ({ let _ = id(u); () }) === Flag { tick }"
for _ in range(13):
    inner_id = f"while 0 <#> u -> Box {{ value }} <+> ({{ {inner_id}; let _ = id(u); () }}) === Flag {{ tick }}"
c14_id, dt14_id = check_counts("r16_constrained_id_14", f"""def id(x: a): a = x
data Box {{ value: Void }}
data Flag {{ tick: Int }}
def (<#>)(i: Int, f: String -> t): Bool = false
def (<+>)(b: t, v: Void): Box = Box(())
def (===)(b: Box, f: Int -> Flag): Bool = false
def test(u: Int, value: Void, tick: Void): Void =
    {inner_id}
def main(): Void = test(0, (), ())
""", 14)

# Soundness guards: inner AchCall / pending-field depending on heterogeneous `u` must roll back cleanly
for gname, gsrc in [
    ("r16_sound_achcall", """data Box { value: Int }
data Flag { tick: Int }
def (<#>)(i: Int, f: (() -> Bool) -> (Int -> Box)): Bool = false
def (<~>)(v: Void, x: Void): Void = ()
def (<++>)(v: Void, f: Flag): Void = ()
def testA(u: Bool, value: Void, tick: Int): Void =
    while 0 <#> u -> Box { value } <~> (while (u) () <++> Flag { tick }) <++> Flag { tick }
def main(): Void = testA(false, (), 1)
"""),
    ("r16_sound_field", """data Rec { foo: Int }
data Box { value: Int }
data Flag { tick: Int }
def (<#>)(i: Int, f: Int -> (Int -> Box)): Bool = false
def (<~>)(v: Void, x: Int): Void = ()
def (<++>)(v: Void, f: Flag): Void = ()
def (<:>)(v: Void, x: Int): Int = x
def (<*>)(b: Int, f: Flag): Int = b
def testFieldA(u: Rec, value: Void, tick: Int): Void =
    while 0 <#> u -> Box { value } <~> (
        while 0 <#> z -> Box { value } <:> u.foo <*> Flag { tick }
    ) <++> Flag { tick }
def main(): Void = testFieldA(Rec(7), (), 1)
"""),
]:
    gp = os.path.join(tmp, f"{gname}.sdr")
    with open(gp, "w") as f:
        f.write(gsrc)
    r = subprocess.run([sidra, "check", "--no-project", "--no-cache", gp], capture_output=True, text=True, timeout=10)
    if r.returncode != 0:
        sys.stderr.write(f"FAIL [{gname}]: {r.stderr}\n")
        sys.exit(1)

print(f"PASS [r16_p1_2_constrained]: d4={c4} ({dt4:.3f}s), d14={c14} ({dt14:.3f}s), pre14={c14_pre}, swap14={c14_sw}/{c14_sw_pre}, concept14={c14_concept}, id14={c14_id}")
PYEOF

# 22c. P1-3: Placeholder restoration preserves enclosing lexical bindings (2nd lambda / destructuring / let / match / mod alias)
"$PYTHON" - "$ABS_SIDRA" "$ABS_RT" "$TMP_DIR" "$EXE_EXT" << 'PYEOF'
import os, re, subprocess, sys
sidra, rt, tmp, exe_ext = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]

proj = os.path.join(tmp, "r16_p1_3_proj")
os.makedirs(os.path.join(proj, "src"), exist_ok=True)
with open(os.path.join(proj, "sidra.toml"), "w") as f:
    f.write('[package]\nname = "r16_p1_3"\nversion = "0.1.0"\n')
with open(os.path.join(proj, "src", "mod_u.sdr"), "w") as f:
    f.write("pub def u: Int = 99\npub def x: Int = 88\n")
with open(os.path.join(proj, "src", "main.sdr"), "w") as f:
    f.write("""use mod_u.u
use mod_u as m
use std.str.intToStr
data Rec { x: Int }
data Box { value: Int }
data Flag { tick: Int }
def (<#>)(i: Int, f: Int -> (Int -> Box)): Bool = false
def (<#@>)(i: Int, f: Rec -> (Int -> Box)): Bool = false
def (<++>)(v: Void, f: Int -> Flag): String =
    if (f(7).tick == 7) "local" else "wrong"
def (<++%>)(v: Void, f: Int -> Flag): Int = f(7).tick
def (<++$>)(v: Void, f: ((Int, Int)) -> Flag): Int = f((7, 1)).tick
def (<++@>)(v: Void, f: Rec -> Flag): Int = f(Rec(7)).tick
def (<|>)(v: Void, f: Flag): Void = ()
def (<*>)(x: Int, f: Flag): Flag = Flag(x)

def testLam(value: Void, tick: Int): String =
    while 0 <#> u -> Box { value } <++> u -> ({
        while (false) () <|> Flag { tick };
        u
    }) <*> Flag { tick }

def testDestr(value: Void, tick: Int): Int =
    while 0 <#> u -> Box { value } <++$> ((u, _)) -> ({
        while (false) () <|> Flag { tick };
        u
    }) <*> Flag { tick }

def testLetOuter(value: Void, tick: Int): Int =
    while 0 <#> u -> Box { value } <++%> k -> {
        let u = k;
        ({
            while (false) () <|> Flag { tick };
            u
        }) <*> Flag { tick }
    }

def testMatchOuter(value: Void, tick: Int): Int =
    while 0 <#> u -> Box { value } <++%> k -> match (k, 1) {
        (u, _) -> ({
            while (false) () <|> Flag { tick };
            u
        }) <*> Flag { tick },
    }

def testModRead(value: Void, tick: Int): Int =
    while 0 <#> u -> Box { value } <++%> k -> ({
        while (false) () <|> Flag { tick };
        u
    }) <*> Flag { tick }

def testAliasShadow(value: Void, tick: Int): Int =
    while 0 <#@> m -> Box { value } <++@> m -> ({
        while (false) () <|> Flag { tick };
        m.x
    }) <*> Flag { tick }

def testAliasModRead(value: Void, tick: Int): Int =
    while 0 <#@> m -> Box { value } <++%> k -> ({
        while (false) () <|> Flag { tick };
        m.x
    }) <*> Flag { tick }

def main(): Void =
    printLn(
        testLam((), 1)
        + "|" + intToStr(testDestr((), 1))
        + "|" + intToStr(testLetOuter((), 1))
        + "|" + intToStr(testMatchOuter((), 1))
        + "|" + intToStr(testModRead((), 1))
        + "|" + intToStr(testAliasShadow((), 1))
        + "|" + intToStr(testAliasModRead((), 1))
    )
""")
bin_p = os.path.join(tmp, "r16_p1_3_app" + exe_ext)
r = subprocess.run([sidra, "build", "--no-cache", "--runtime", rt, "-o", bin_p], cwd=proj, capture_output=True, text=True, timeout=30)
if r.returncode != 0:
    sys.stderr.write(f"FAIL [r16_p1_3 build]: {r.stderr}\n")
    sys.exit(1)
out = subprocess.check_output([bin_p], text=True, timeout=10).replace("\r\n", "\n").strip()
exp = "local|7|7|7|99|7|88"
if out != exp:
    sys.stderr.write(f"FAIL [r16_p1_3 run]: expected {exp!r}, got {out!r}\n")
    sys.exit(1)

# 14-layer module alias m.x in ExBlock must remain strictly O(N)
proj14 = os.path.join(tmp, "r16_p1_3_alias14")
os.makedirs(os.path.join(proj14, "src"), exist_ok=True)
with open(os.path.join(proj14, "sidra.toml"), "w") as f:
    f.write('[package]\nname = "r16_alias14"\nversion = "0.1.0"\n')
with open(os.path.join(proj14, "src", "mod_u.sdr"), "w") as f:
    f.write("pub def x: Int = 88\n")
inner_blk = "while 0 <#@> m -> Box { value } <+> ({ m.x }) === Flag { tick }"
for _ in range(13):
    inner_blk = f"while 0 <#@> m -> Box {{ value }} <+> ({{ {inner_blk}; m.x }}) === Flag {{ tick }}"
with open(os.path.join(proj14, "src", "main.sdr"), "w") as f:
    f.write(f"""use mod_u as m
data Rec {{ x: Int }}
data Box {{ value: Void }}
data Flag {{ tick: Int }}
def (<#@>)(i: Int, f: Rec -> t): Bool = false
def (<+>)(b: t, v: Int): Box = Box(())
def (===)(b: Box, f: Int -> Flag): Bool = false
def test(value: Void, tick: Void): Void =
    {inner_blk}
def main(): Void = test((), ())
""")
env14 = dict(os.environ, SIDRA_JOBS="1", SIDRA_TRACE_AMBIG_COUNT="1")
r14 = subprocess.run([sidra, "check", "--no-cache"], cwd=proj14, capture_output=True, text=True, env=env14, timeout=10)
if r14.returncode != 0:
    sys.stderr.write(f"FAIL [r16_p1_3_alias14]: {r14.stderr}\n")
    sys.exit(1)
mc = re.search(r"\[ambig\] calls=(\d+)", r14.stderr)
if not mc or int(mc.group(1)) != 14:
    sys.stderr.write(f"FAIL [r16_p1_3_alias14]: expected calls=14, got:\n{r14.stderr}\n")
    sys.exit(1)
print(f"PASS [r16_p1_3_multimodule]: {out} (alias14 calls={mc.group(1)})")
PYEOF

# =====================================================================
# 23. Round 17 regressions (P1-1 derived poly-slot provenance across
#     tuple/record/Option/alias/cell/field projection + no $ambig_sh$
#     diagnostic leak; P1-2 structural candidate-independent subtree
#     hoisting for block/call/tuple/let/mod-alias)
# =====================================================================

# 23a. P1-1: Projected/derived components of captured poly-slots preserve provenance
cat > "$TMP_DIR/r17_projected.sdr" << 'EOF'
use std.option.{Option, Some, None}
data Box { value: Int }
data Flag { tick: Int }
data Item { v: Int }
data Tag { t: Void }
data Wrap a { inner: a }
def id(x: a): a = x
def (<#>)(i: Int, f: String -> a): Bool = false
def (<~>)(a: Void, b: Void): Void = ()
def (<++>)(a: Void, b: Flag): Void = ()
def (<|>)(a: a, b: b): Void = ()

def grouped(u: (Int, Int), value: Void, tick: Int, t: Void): Void =
    while (0 <#> u -> Box) { value } <~> ({
        let (v, _) = u;
        while 0 <#> z -> Item { v } <|> Tag { t }
    }) <++> Flag { tick }

def shorthand(u: (Int, Int), value: Void, tick: Int, t: Void): Void =
    while 0 <#> u -> Box { value } <~> ({
        let (v, _) = u;
        while 0 <#> z -> Item { v } <|> Tag { t }
    }) <++> Flag { tick }

def nestedTuple(u: ((Int, Int), Int), value: Void, tick: Int, t: Void): Void =
    while 0 <#> u -> Box { value } <~> ({
        let ((v, _), _) = u;
        while 0 <#> z -> Item { v } <|> Tag { t }
    }) <++> Flag { tick }

def twoStepTuple(u: ((Int, Int), Int), value: Void, tick: Int, t: Void): Void =
    while 0 <#> u -> Box { value } <~> ({
        let (p1, _) = u;
        let (v, _) = p1;
        while 0 <#> z -> Item { v } <|> Tag { t }
    }) <++> Flag { tick }

def genericRecord(u: Wrap Int, value: Void, tick: Int, t: Void): Void =
    while 0 <#> u -> Box { value } <~> ({
        let Wrap { inner: v } = u;
        while 0 <#> z -> Item { v } <|> Tag { t }
    }) <++> Flag { tick }

def localAliasDestr(u: (Int, Int), value: Void, tick: Int, t: Void): Void =
    while 0 <#> u -> Box { value } <~> ({
        let w = id(u);
        let (v, _) = w;
        while 0 <#> z -> Item { v } <|> Tag { t }
    }) <++> Flag { tick }

def cellIndirect(u: (Int, Int), value: Void, tick: Int, t: Void): Void =
    while 0 <#> u -> Box { value } <~> ({
        let c = cell u;
        let (v, _) = @c;
        while 0 <#> z -> Item { v } <|> Tag { t }
    }) <++> Flag { tick }

def fieldProj(u: Wrap Int, value: Void, tick: Int, t: Void): Void =
    while 0 <#> u -> Box { value } <~> ({
        let v = u.inner;
        while 0 <#> z -> Item { v } <|> Tag { t }
    }) <++> Flag { tick }

def optionMatch(u: Option Int, value: Void, tick: Int, t: Void): Void =
    while 0 <#> u -> Box { value } <~> (match u {
        Some(v) -> while 0 <#> z -> Item { v } <|> Tag { t },
        None -> (),
    }) <++> Flag { tick }

def projAchCall(u: (Bool, Int), value: Void, tick: Int): Void =
    while 0 <#> u -> Box { value } <~> ({
        let (v, _) = u;
        while (v) () <++> Flag { tick }
    }) <++> Flag { tick }

def main(): Void = {
    grouped((1, 2), (), 1, ());
    shorthand((1, 2), (), 1, ());
    nestedTuple(((1, 2), 3), (), 1, ());
    twoStepTuple(((1, 2), 3), (), 1, ());
    genericRecord(Wrap(1), (), 1, ());
    localAliasDestr((1, 2), (), 1, ());
    cellIndirect((1, 2), (), 1, ());
    fieldProj(Wrap(1), (), 1, ());
    optionMatch(Some(1), (), 1, ());
    projAchCall((false, 1), (), 1);
    printLn("r17_p1_1_ok")
}
EOF
assert_fmt_invariant "r17_projected" "$TMP_DIR/r17_projected.sdr" "r17_p1_1_ok"

# Error path hygiene: genuine type error with hoisted suffix must NOT leak synthetic `$ambig_sh$`
cat > "$TMP_DIR/r17_err_no_synth.sdr" << 'EOF'
data Box { value: Int }
data Flag { tick: Int }
def (<#>)(i: Int, f: String -> a): Bool = false
def (<~>)(a: Void, b: Void): Void = ()
def (<++>)(a: Void, b: Flag): Void = ()
def needStr(s: String): Void = ()
def bad(u: Int, value: Void, tick: Int): Void =
    while 0 <#> u -> Box { value } <~> ({
        while (false) () <++> Flag { tick };
        needStr(u)
    }) <++> Flag { tick }
def main(): Void = bad(1, (), 1)
EOF
set +e
R17_ERR_OUT="$("$ABS_SIDRA" check --no-project --no-cache "$TMP_DIR/r17_err_no_synth.sdr" 2>&1)"
R17_ERR_RC=$?
set -e
if [ "$R17_ERR_RC" -eq 0 ] || echo "$R17_ERR_OUT" | grep -q '\$ambig_sh\$'; then
    echo "FAIL [r17_err_no_synth]: expected error without synthetic \$ambig_sh\$, got rc=$R17_ERR_RC: $R17_ERR_OUT" >&2
    exit 1
fi
echo "PASS [r17_err_no_synth]: error diagnostic contains no synthetic \$ambig_sh\$ name"

# 23b. P1-2: Structural candidate-independent subtree hoisting stays strictly O(N)
"$PYTHON" - "$ABS_SIDRA" "$ABS_RT" "$TMP_DIR" "$EXE_EXT" << 'PYEOF'
import os, re, subprocess, sys, time
sidra, rt, tmp, exe_ext = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]

def check_counts(name, src, expect_calls):
    p = os.path.join(tmp, f"{name}.sdr")
    with open(p, "w") as f:
        f.write(src)
    env = dict(os.environ, SIDRA_JOBS="1", SIDRA_TRACE_AMBIG_COUNT="1")
    t0 = time.monotonic()
    r = subprocess.run([sidra, "check", "--no-project", "--no-cache", p], capture_output=True, text=True, env=env, timeout=10)
    dt = time.monotonic() - t0
    if r.returncode != 0:
        sys.stderr.write(f"FAIL [{name}]: rc={r.returncode} {r.stderr}\n")
        sys.exit(1)
    mc = re.search(r"\[ambig\] calls=(\d+)", r.stderr)
    calls = int(mc.group(1)) if mc else -1
    if calls != expect_calls or dt > 2.0:
        sys.stderr.write(f"FAIL [{name}]: expected calls={expect_calls}, got {calls} ({dt:.3f}s)\n")
        sys.exit(1)
    return calls, dt

def gen_iter(depth, mode):
    inner = "while 0 <#> u -> Box { value } <+> ({ for x in u { () } }) === Flag { tick }"
    for _ in range(depth - 1):
        if mode == "after":
            body = f"{{ withInt(u -> {inner}); for x in u {{ () }} }}"
        elif mode == "before":
            body = f"{{ for x in u {{ () }}; withInt(u -> {inner}) }}"
        elif mode == "call_lr":
            body = f"combine(withInt(u -> {inner}), for x in u {{ () }})"
        elif mode == "call_rl":
            body = f"combine(for x in u {{ () }}, withInt(u -> {inner}))"
        elif mode == "call_bare_lam":
            body = f"combineFn(u -> {inner}, for x in u {{ () }})"
        elif mode == "tuple_lr":
            body = f"dropPair((withInt(u -> {inner}), for x in u {{ () }}))"
        elif mode == "let_indep":
            body = f"{{ let k = 0; withInt(u -> {{ let _ = k; {inner} }}); needI32(k); for x in u {{ () }} }}"
        elif mode == "destr_indep":
            body = f"{{ let (k, _) = (0, 1); withInt(u -> {{ let _ = k; {inner} }}); for x in u {{ () }} }}"
        inner = f"while 0 <#> u -> Box {{ value }} <+> ({body}) === Flag {{ tick }}"
    return f"""data Box {{ value: Void }}
data Flag {{ tick: Int }}
def (<#>)(i: Int, f: (List Int) -> t): Bool = false
def (<+>)(b: t, v: Void): Box = Box(())
def (===)(b: Box, f: Int -> Flag): Bool = false
def withInt(f: Int -> Void): Void = f(0)
def combine(a: Void, b: Void): Void = ()
def combineFn(f: Int -> Void, b: Void): Void = f(0)
def dropPair(p: (Void, Void)): Void = ()
def needI32(x: Int32): Void = ()
def test(u: Int, value: Void, tick: Void): Void =
    {inner}
def main(): Void = test(0, (), ())
"""

summary = []
for mode in ["after", "before", "call_lr", "call_rl", "call_bare_lam", "tuple_lr", "let_indep", "destr_indep"]:
    c4, _ = check_counts(f"r17_{mode}_4", gen_iter(4, mode), 4)
    c14, dt14 = check_counts(f"r17_{mode}_14", gen_iter(14, mode), 14)
    summary.append(f"{mode}={c4}/{c14}({dt14:.3f}s)")

# Cross-module alias in same function call (both arg orders): 14-layer O(N) + Candidate A runtime check
for order in ["lr", "rl"]:
    proj = os.path.join(tmp, f"r17_alias_call_{order}")
    os.makedirs(os.path.join(proj, "src"), exist_ok=True)
    with open(os.path.join(proj, "sidra.toml"), "w") as f:
        f.write(f'[package]\nname = "r17_ac_{order}"\nversion = "0.1.0"\n')
    with open(os.path.join(proj, "src", "mod_u.sdr"), "w") as f:
        f.write("pub def x: Int = 88\n")
    inner = "while 0 <#@> m -> Box { value } <+> combine((), m.x) === Flag { tick }"
    for _ in range(13):
        if order == "lr":
            inner = f"while 0 <#@> m -> Box {{ value }} <+> combine({inner}, m.x) === Flag {{ tick }}"
        else:
            inner = f"while 0 <#@> m -> Box {{ value }} <+> combine2(m.x, {inner}) === Flag {{ tick }}"
    with open(os.path.join(proj, "src", "main.sdr"), "w") as f:
        f.write(f"""use mod_u as m
data Rec {{ x: Int }}
data Box {{ value: Void }}
data Flag {{ tick: Int }}
def (<#@>)(i: Int, f: Rec -> t): Bool = false
def (<+>)(b: t, v: Int): Box = Box(())
def (===)(b: Box, f: Int -> Flag): Bool = false
def combine(a: Void, b: Int): Int = b
def combine2(a: Int, b: Void): Int = a
def test(value: Void, tick: Void): Void =
    {inner}
def main(): Void = test((), ())
""")
    env14 = dict(os.environ, SIDRA_JOBS="1", SIDRA_TRACE_AMBIG_COUNT="1")
    r14 = subprocess.run([sidra, "check", "--no-cache"], cwd=proj, capture_output=True, text=True, env=env14, timeout=10)
    if r14.returncode != 0:
        sys.stderr.write(f"FAIL [r17_alias_call_{order}]: {r14.stderr}\n")
        sys.exit(1)
    mc = re.search(r"\[ambig\] calls=(\d+)", r14.stderr)
    if not mc or int(mc.group(1)) != 14:
        sys.stderr.write(f"FAIL [r17_alias_call_{order}]: expected calls=14, got:\n{r14.stderr}\n")
        sys.exit(1)
    summary.append(f"alias_{order}=14")

proj_rt = os.path.join(tmp, "r17_alias_call_rt")
os.makedirs(os.path.join(proj_rt, "src"), exist_ok=True)
with open(os.path.join(proj_rt, "sidra.toml"), "w") as f:
    f.write('[package]\nname = "r17_ac_rt"\nversion = "0.1.0"\n')
with open(os.path.join(proj_rt, "src", "mod_u.sdr"), "w") as f:
    f.write("pub def x: Int = 88\n")
with open(os.path.join(proj_rt, "src", "main.sdr"), "w") as f:
    f.write("""use mod_u as m
use std.str.intToStr
data Rec { x: Int }
data Box { value: Int }
data Flag { tick: Int }
def (<#@>)(i: Int, f: Rec -> (Int -> Box)): Bool = false
def (<++%>)(v: Void, f: Int -> Flag): Int = f(7).tick
def (<|>)(v: Void, f: Flag): Void = ()
def (<*>)(x: Int, f: Flag): Flag = Flag(x)
def combine(a: Void, b: Int): Int = b
def combine2(a: Int, b: Void): Int = a

def testCallLR(value: Void, tick: Int): Int =
    while 0 <#@> m -> Box { value } <++%> k -> combine(while (false) () <|> Flag { tick }, m.x) <*> Flag { tick }

def testCallRL(value: Void, tick: Int): Int =
    while 0 <#@> m -> Box { value } <++%> k -> combine2(m.x, while (false) () <|> Flag { tick }) <*> Flag { tick }

def main(): Void = printLn(intToStr(testCallLR((), 1)) + "|" + intToStr(testCallRL((), 1)))
""")
bin_rt = os.path.join(tmp, "r17_alias_call_rt_app" + exe_ext)
r_rt = subprocess.run([sidra, "build", "--no-cache", "--runtime", rt, "-o", bin_rt], cwd=proj_rt, capture_output=True, text=True, timeout=30)
if r_rt.returncode != 0:
    sys.stderr.write(f"FAIL [r17_alias_call_rt build]: {r_rt.stderr}\n")
    sys.exit(1)
out_rt = subprocess.check_output([bin_rt], text=True, timeout=10).replace("\r\n", "\n").strip()
if out_rt != "88|88":
    sys.stderr.write(f"FAIL [r17_alias_call_rt run]: expected '88|88', got {out_rt!r}\n")
    sys.exit(1)
print("PASS [r17_p1_2_structural_hoist]: " + ", ".join(summary) + f", alias_rt={out_rt}")
PYEOF

# =====================================================================
# 24. Round 18 regressions (P1-1 callee commonality guard before
#     propagating expected arg types; P1-2 container expected-type
#     decomposition for tuple/list/struct/nested containers; exact
#     diagnostic check on forced shared-call mismatch without $ambig_sh$)
# =====================================================================

# 24a. P1-1: Candidate-differing or shadowed callee must NOT leak Candidate A's expected param type
cat > "$TMP_DIR/r18_callee_expected.sdr" << 'EOF'
data Box { value: Void }
data Flag { tick: Int }
data Tag { t: Int }
def (<#>)(i: Int, f: ((Int -> Void) -> Void) -> a): Bool = false
def (<#@>)(i: Int, f: ((String -> Void) -> Void) -> a): Bool = false
def (<+>)(b: a, v: Void): Box = Box(())
def (===)(b: Box, f: Int -> Flag): Bool = false
def (<|>)(v: Void, tag: Tag): Void = ()
def outerStr(f: String -> Void): Void = f("x")
def outerInt(f: Int -> Void): Void = f(1)
def takeInner(cb: ((Int -> Void) -> Void) -> Void): Void = ()
def f(cb: String -> Void): Void = cb("x")

def grouped(u: (String -> Void) -> Void, value: Void, tick: Void, t: Int): Void =
    while (0 <#> u -> Box { value } <+> (u(x -> while (false) () <|> Tag { t })) === Flag) { tick }

def annotated(u: (String -> Void) -> Void, value: Void, tick: Void, t: Int): Void =
    while 0 <#> u -> Box { value } <+> (u((x: Int) -> while (false) () <|> Tag { t })) === Flag { tick }

def shorthand(u: (String -> Void) -> Void, value: Void, tick: Void, t: Int): Void =
    while 0 <#> u -> Box { value } <+> (u(x -> while (false) () <|> Tag { t })) === Flag { tick }

def swapped(u: (Int -> Void) -> Void, value: Void, tick: Void, t: Int): Void =
    while 0 <#@> u -> Box { value } <+> (u(x -> while (false) () <|> Tag { t })) === Flag { tick }

def localLamShadowCallee(f: (String -> Void) -> Void, value: Void, tick: Void, t: Int): Void =
    while 0 <#> u -> Box { value } <+> (takeInner(f -> f(x -> while (false) () <|> Tag { t }))) === Flag { tick }

def localDepLetShadowCallee(u: (String -> Void) -> Void, value: Void, tick: Void, t: Int): Void =
    while 0 <#> u -> Box { value } <+> ({
        let f = u;
        f(x -> while (false) () <|> Tag { t })
    }) === Flag { tick }

def main(): Void = {
    grouped(outerStr, (), (), 1);
    annotated(outerStr, (), (), 1);
    shorthand(outerStr, (), (), 1);
    swapped(outerInt, (), (), 1);
    localLamShadowCallee(outerStr, (), (), 1);
    localDepLetShadowCallee(outerStr, (), (), 1);
    printLn("r18_p1_1_ok")
}
EOF
assert_fmt_invariant "r18_callee_expected" "$TMP_DIR/r18_callee_expected.sdr" "r18_p1_1_ok"

# Forced shared-call arg mismatch: must fall back to unhoisted A and report exact source location without `$ambig_sh$`
cat > "$TMP_DIR/r18_forced_shared_err.sdr" << 'EOF'
data Box { value: Int }
data Flag { tick: Int }
def (<#>)(i: Int, f: String -> (Int -> Box)): Bool = false
def (<~>)(a: Void, b: Void): Void = ()
def (<++>)(a: Void, b: Flag): Void = ()
def needStr(s: String): Void = ()
def bad(u: Int, value: Void, tick: Int): Void =
    while 0 <#> u -> Box { value } <~> (
        while 0 <#> z -> Box { value } <~> needStr(u) <++> Flag { tick }
    ) <++> Flag { tick }
def main(): Void = bad(1, (), 1)
EOF
set +e
R18_ERR_OUT="$("$ABS_SIDRA" check --no-project --no-cache "$TMP_DIR/r18_forced_shared_err.sdr" 2>&1)"
R18_ERR_RC=$?
set -e
if [ "$R18_ERR_RC" -eq 0 ] \
    || echo "$R18_ERR_OUT" | grep -q '\$ambig_sh\$' \
    || ! echo "$R18_ERR_OUT" | grep -q '9:52: error\[type\]: `u` has type `Int`, expected `String`'; then
    echo "FAIL [r18_forced_shared_err]: expected exact 9:52 type error without \$ambig_sh\$, got rc=$R18_ERR_RC: $R18_ERR_OUT" >&2
    exit 1
fi
echo "PASS [r18_forced_shared_err]: exact 9:52 type error without synthetic \$ambig_sh\$"

# 24b. P1-2: Container expected-type decomposition (tuple/alias/list/struct/generic-struct/nested) stays O(N)
"$PYTHON" - "$ABS_SIDRA" "$TMP_DIR" << 'PYEOF'
import os, re, subprocess, sys, time
sidra, tmp = sys.argv[1], sys.argv[2]

def check_counts(name, src, expect_calls):
    p = os.path.join(tmp, f"{name}.sdr")
    with open(p, "w") as f:
        f.write(src)
    env = dict(os.environ, SIDRA_JOBS="1", SIDRA_TRACE_AMBIG_COUNT="1")
    t0 = time.monotonic()
    r = subprocess.run([sidra, "check", "--no-project", "--no-cache", p], capture_output=True, text=True, env=env, timeout=10)
    dt = time.monotonic() - t0
    if r.returncode != 0:
        sys.stderr.write(f"FAIL [{name}]: rc={r.returncode} {r.stderr}\n")
        sys.exit(1)
    mc = re.search(r"\[ambig\] calls=(\d+)", r.stderr)
    calls = int(mc.group(1)) if mc else -1
    if calls != expect_calls or dt > 2.0:
        sys.stderr.write(f"FAIL [{name}]: expected calls={expect_calls}, got {calls} ({dt:.3f}s)\n")
        sys.exit(1)
    return calls, dt

def gen_container(depth, mode):
    inner = "while 0 <#> u -> Box { value } <+> ({ for x in u { () } }) === Flag { tick }"
    for _ in range(depth - 1):
        if mode == "tuple_fn_lr":
            body = f"dropPairFn((u -> {inner}, for x in u {{ () }}))"
        elif mode == "tuple_fn_rl":
            body = f"dropPairFnR((for x in u {{ () }}, u -> {inner}))"
        elif mode == "tuple_alias_lr":
            body = f"dropAliasFn((u -> {inner}, for x in u {{ () }}))"
        elif mode == "list_fn":
            body = f"dropListFn([u -> {inner}, _ -> for x in u {{ () }}])"
        elif mode == "struct_fn":
            body = f"dropHolder(Holder {{ cb: u -> {inner}, rest: for x in u {{ () }} }})"
        elif mode == "gen_struct_fn":
            body = f"dropGenHolder(GenHolder {{ cb: u -> {inner}, rest: for x in u {{ () }} }})"
        elif mode == "poly_concrete":
            body = f"combinePoly(u -> {inner}, for x in u {{ () }})"
        elif mode == "nested_box":
            body = f"dropNested([WrapP {{ p: (u -> {inner}, for x in u {{ () }}) }}])"
        inner = f"while 0 <#> u -> Box {{ value }} <+> ({body}) === Flag {{ tick }}"
    return f"""data Box {{ value: Void }}
data Flag {{ tick: Int }}
data Holder {{ cb: Int -> Void, rest: Void }}
data GenHolder a {{ cb: a -> Void, rest: Void }}
data WrapP {{ p: ((Int -> Void), Void) }}
type PairFn = ((Int -> Void), Void)
def (<#>)(i: Int, f: (List Int) -> t): Bool = false
def (<+>)(b: t, v: Void): Box = Box(())
def (===)(b: Box, f: Int -> Flag): Bool = false
def dropPairFn(p: ((Int -> Void), Void)): Void = ()
def dropPairFnR(p: (Void, (Int -> Void))): Void = ()
def dropAliasFn(p: PairFn): Void = ()
def dropListFn(xs: List (Int -> Void)): Void = ()
def dropHolder(h: Holder): Void = ()
def dropGenHolder(h: GenHolder Int): Void = ()
def combinePoly(f: Int -> Void, b: a): Void = ()
def dropNested(xs: List WrapP): Void = ()
def test(u: Int, value: Void, tick: Void): Void =
    {inner}
def main(): Void = test(0, (), ())
"""

summary = []
for mode in ["tuple_fn_lr", "tuple_fn_rl", "tuple_alias_lr", "list_fn", "struct_fn", "gen_struct_fn", "poly_concrete", "nested_box"]:
    c4, _ = check_counts(f"r18_{mode}_4", gen_container(4, mode), 4)
    c14, dt14 = check_counts(f"r18_{mode}_14", gen_container(14, mode), 14)
    summary.append(f"{mode}={c4}/{c14}({dt14:.3f}s)")
print("PASS [r18_p1_2_container_exp]: " + ", ".join(summary))
PYEOF

# =====================================================================
# 25. Round 19 regressions (P1-1 bidirectional poly-slot pre-unification
#     across ExApply/ExAbs/ExTuple/ExList/ExStructInit + container unann
#     lambda guard; P1-2 deferred quant-var filtering after container
#     decomposition for polymorphic tuples/aliases/records/nested boxes)
# =====================================================================

# 25a. P1-1: Captured callee's callback param (direct, swapped, let, tuple/list/struct/curried/if)
cat > "$TMP_DIR/r19_callee_param.sdr" << 'EOF'
data Box { value: Void }
data Flag { tick: Int }
data ItemInt { x: Int }
data ItemStr { x: String }
data Tag { t: Void }
data Wrap a { inner: a }
type TupCb = ((Int -> Void), Int)
def (<#>)(i: Int, f: ((Int -> Void) -> Void) -> a): Bool = false
def (<#@>)(i: Int, f: ((String -> Void) -> Void) -> a): Bool = false
def (<#$>)(i: Int, f: (TupCb -> Void) -> a): Bool = false
def (<#%>)(i: Int, f: ((List (Int -> Void)) -> Void) -> a): Bool = false
def (<#&>)(i: Int, f: ((Wrap (Int -> Void)) -> Void) -> a): Bool = false
def (<#*>)(i: Int, f: ((Int -> (Int -> Void)) -> Void) -> a): Bool = false
def (<+>)(b: a, v: Void): Box = Box(())
def (===)(b: Box, f: Int -> Flag): Bool = false
def (<|>)(a: a, b: b): Void = ()
def outerStr(f: String -> Void): Void = f("x")
def outerInt(f: Int -> Void): Void = f(1)

def grouped(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while (0 <#> u -> Box { value } <+> (u(x -> while 0 <#> z -> ItemInt { x } <|> Tag { t })) === Flag) { tick }

def annotated(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (u((x: Int) -> while 0 <#> z -> ItemInt { x } <|> Tag { t })) === Flag { tick }

def shorthand(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (u(x -> while 0 <#> z -> ItemInt { x } <|> Tag { t })) === Flag { tick }

def swapped(u: (Int -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#@> u -> Box { value } <+> (u(x -> while 0 <#> z -> ItemStr { x } <|> Tag { t })) === Flag { tick }

def viaLet(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> ({
        let f = u;
        f(x -> while 0 <#> z -> ItemInt { x } <|> Tag { t })
    }) === Flag { tick }

def viaTupleArg(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#$> u -> Box { value } <+> (u((x -> while 0 <#> z -> ItemInt { x } <|> Tag { t }, 1))) === Flag { tick }

def viaListArg(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#%> u -> Box { value } <+> (u([x -> while 0 <#> z -> ItemInt { x } <|> Tag { t }])) === Flag { tick }

def viaStructArg(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#&> u -> Box { value } <+> (u(Wrap { inner: x -> while 0 <#> z -> ItemInt { x } <|> Tag { t } })) === Flag { tick }

def viaCurried(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#*> u -> Box { value } <+> (u(_ -> x -> while 0 <#> z -> ItemInt { x } <|> Tag { t })) === Flag { tick }

def viaIfBranch(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (u(if (true) (x -> while 0 <#> z -> ItemInt { x } <|> Tag { t }) else (_ -> ()))) === Flag { tick }

def main(): Void = {
    grouped(outerStr, (), (), ());
    annotated(outerStr, (), (), ());
    shorthand(outerStr, (), (), ());
    swapped(outerInt, (), (), ());
    viaLet(outerStr, (), (), ());
    viaTupleArg(outerStr, (), (), ());
    viaListArg(outerStr, (), (), ());
    viaStructArg(outerStr, (), (), ());
    viaCurried(outerStr, (), (), ());
    viaIfBranch(outerStr, (), (), ());
    printLn("r19_p1_1_ok")
}
EOF
assert_fmt_invariant "r19_callee_param" "$TMP_DIR/r19_callee_param.sdr" "r19_p1_1_ok"

# 25b. P1-2: Polymorphic tuple/alias/record/nested containers preserve concrete components in O(N)
"$PYTHON" - "$ABS_SIDRA" "$TMP_DIR" << 'PYEOF'
import os, re, subprocess, sys, time
sidra, tmp = sys.argv[1], sys.argv[2]

def check_counts(name, src, expect_calls):
    p = os.path.join(tmp, f"{name}.sdr")
    with open(p, "w") as f:
        f.write(src)
    env = dict(os.environ, SIDRA_JOBS="1", SIDRA_TRACE_AMBIG_COUNT="1")
    t0 = time.monotonic()
    r = subprocess.run([sidra, "check", "--no-project", "--no-cache", p], capture_output=True, text=True, env=env, timeout=10)
    dt = time.monotonic() - t0
    if r.returncode != 0:
        sys.stderr.write(f"FAIL [{name}]: rc={r.returncode} {r.stderr}\n")
        sys.exit(1)
    mc = re.search(r"\[ambig\] calls=(\d+)", r.stderr)
    calls = int(mc.group(1)) if mc else -1
    if calls != expect_calls or dt > 2.0:
        sys.stderr.write(f"FAIL [{name}]: expected calls={expect_calls}, got {calls} ({dt:.3f}s)\n")
        sys.exit(1)
    return calls, dt

def gen_poly(depth, mode):
    inner = "while 0 <#> u -> Box { value } <+> ({ for x in u { () } }) === Flag { tick }"
    for _ in range(depth - 1):
        if mode == "poly_tuple_lr":
            body = f"dropPolyPair((u -> {inner}, for x in u {{ () }}))"
        elif mode == "poly_tuple_rl":
            body = f"dropPolyPairR((for x in u {{ () }}, u -> {inner}))"
        elif mode == "poly_tuple_alias":
            body = f"dropPolyAlias((u -> {inner}, for x in u {{ () }}))"
        elif mode == "poly_tuple_alias_rev":
            body = f"dropPolyAliasR((for x in u {{ () }}, u -> {inner}))"
        elif mode == "poly_rec_unconstrained":
            body = f"dropMix(Mix {{ cb: u -> {inner}, extra: for x in u {{ () }} }})"
        elif mode == "poly_rec_direct":
            body = f"dropAny(Mix {{ cb: u -> {inner}, extra: for x in u {{ () }} }})"
        elif mode == "poly_nested_gen":
            body = f"dropNestedPoly(([Mix {{ cb: u -> {inner}, extra: for x in u {{ () }} }}], for x in u {{ () }}))"
        elif mode == "poly_struct_upd":
            body = f"dropMix(Mix {{ ..Mix {{ cb: _ -> (), extra: for x in u {{ () }} }}, cb: u -> {inner} }})"
        inner = f"while 0 <#> u -> Box {{ value }} <+> ({body}) === Flag {{ tick }}"
    return f"""data Box {{ value: Void }}
data Flag {{ tick: Int }}
data Mix a {{ cb: Int -> Void, extra: a }}
type PolyPair a = ((Int -> Void), a)
type PolyPairR a = (a, (Int -> Void))
def (<#>)(i: Int, f: (List Int) -> t): Bool = false
def (<+>)(b: t, v: Void): Box = Box(())
def (===)(b: Box, f: Int -> Flag): Bool = false
def dropPolyPair(p: ((Int -> Void), a)): Void = ()
def dropPolyPairR(p: (a, (Int -> Void))): Void = ()
def dropPolyAlias(p: PolyPair a): Void = ()
def dropPolyAliasR(p: PolyPairR a): Void = ()
def dropMix(m: Mix a): Void = ()
def dropAny(x: a): Void = ()
def dropNestedPoly(p: (List (Mix a), b)): Void = ()
def test(u: Int, value: Void, tick: Void): Void =
    {inner}
def main(): Void = test(0, (), ())
"""

summary = []
for mode in ["poly_tuple_lr", "poly_tuple_rl", "poly_tuple_alias", "poly_tuple_alias_rev", "poly_rec_unconstrained", "poly_rec_direct", "poly_nested_gen", "poly_struct_upd"]:
    c4, _ = check_counts(f"r19_{mode}_4", gen_poly(4, mode), 4)
    c14, dt14 = check_counts(f"r19_{mode}_14", gen_poly(14, mode), 14)
    summary.append(f"{mode}={c4}/{c14}({dt14:.3f}s)")
print("PASS [r19_p1_2_poly_container]: " + ", ".join(summary))
PYEOF

# ==============================================================================
# 26. Round 20 regressions: generic-forwarding expected-type tracking (P1-1)
#     and component-wise function expected types with polymorphic returns (P1-2)
# ==============================================================================

# 26a. P1-1: Generic forwarding (id, id(id(...)), wrap, mapCb, choose, fst, let g = id,
#      IIFE, higher-order makeId(), swapped signatures, shared-var args) preserves
#      result->arg expected-type dependency and poly-origin propagation
cat > "$TMP_DIR/r20_callee_id.sdr" << 'EOF'
data Box { value: Void }
data Flag { tick: Int }
data Item { x: Int }
data ItemStr { x: String }
data Tag { t: Void }
data Wrap a { cb: a }

def (<#>)(i: Int, f: ((Int -> Void) -> Void) -> a): Bool = false
def (<##>)(i: Int, f: ((String -> Void) -> Void) -> a): Bool = false
def (<**>)(i: Int, f: ((Wrap (Int -> Void)) -> Void) -> a): Bool = false
def (<+>)(b: a, v: Void): Box = Box(())
def (===)(b: Box, f: Int -> Flag): Bool = false
def (<|>)(a: a, b: b): Void = ()
def (<@@>)(i: Int, f: (Int -> Void) -> a): Bool = false

def outerStr(f: String -> Void): Void = f("x")
def outerInt(f: Int -> Void): Void = f(0)
def outerWrapStr(w: Wrap (String -> Void)): Void = ()
def id(v: a): a = v
def wrap(v: a): Wrap a = Wrap { cb: v }
def mapCb(f: a -> Void): a -> Void = f
def choose(c: Bool, a: t, b: t): t = if (c) a else b
def fst(p: (a, b)): a = { let (x, _) = p; x }
def makeId(): a -> a = id
def dropFnArg(f: Int -> b, x: b): Void = ()
def dropFnArgRev(x: b, f: Int -> b): Void = ()

def direct(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (u(x -> while 0 <#> z -> Item { x } <|> Tag { t })) === Flag { tick }

def grouped(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while (0 <#> u -> Box { value } <+> (u(id(x -> while 0 <#> z -> Item { x } <|> Tag { t }))) === Flag) { tick }

def annotated(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (u(id((x: Int) -> while 0 <#> z -> Item { x } <|> Tag { t }))) === Flag { tick }

def shorthand(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (u(id(x -> while 0 <#> z -> Item { x } <|> Tag { t }))) === Flag { tick }

def twoLayerId(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (u(id(id(x -> while 0 <#> z -> Item { x } <|> Tag { t })))) === Flag { tick }

def swapped(u: (Int -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <##> u -> Box { value } <+> (u(id(id(x -> while 0 <#> z -> ItemStr { x } <|> Tag { t })))) === Flag { tick }

def viaWrap(u: Wrap (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <**> u -> Box { value } <+> (u(wrap(x -> while 0 <#> z -> Item { x } <|> Tag { t }))) === Flag { tick }

def viaMapCb(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (u(mapCb(x -> while 0 <#> z -> Item { x } <|> Tag { t }))) === Flag { tick }

def viaChoose(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (u(choose(true, x -> while 0 <#> z -> Item { x } <|> Tag { t }, _ -> ()))) === Flag { tick }

def viaFst(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (u(fst((x -> while 0 <#> z -> Item { x } <|> Tag { t }, 1)))) === Flag { tick }

def viaLetId(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (u({ let g = id; g(x -> while 0 <#> z -> Item { x } <|> Tag { t }) })) === Flag { tick }

def viaIife(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (u((f -> f)(x -> while 0 <#> z -> Item { x } <|> Tag { t }))) === Flag { tick }

def viaMakeId(u: (String -> Void) -> Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (u(makeId()(x -> while 0 <#> z -> Item { x } <|> Tag { t }))) === Flag { tick }

def viaSharedB(u: String -> Void, value: Void, tick: Void, t: Void): Void = {
    while 0 <@@> u -> Box { value } <+> (dropFnArg(_ -> x -> while 0 <#> z -> Item { x } <|> Tag { t }, u)) === Flag { tick };
    while 0 <@@> u -> Box { value } <+> (dropFnArgRev(u, _ -> x -> while 0 <#> z -> Item { x } <|> Tag { t })) === Flag { tick }
}

def main(): Void = {
    direct(outerStr, (), (), ());
    grouped(outerStr, (), (), ());
    annotated(outerStr, (), (), ());
    shorthand(outerStr, (), (), ());
    twoLayerId(outerStr, (), (), ());
    swapped(outerInt, (), (), ());
    viaWrap(outerWrapStr, (), (), ());
    viaMapCb(outerStr, (), (), ());
    viaChoose(outerStr, (), (), ());
    viaFst(outerStr, (), (), ());
    viaLetId(outerStr, (), (), ());
    viaIife(outerStr, (), (), ());
    viaMakeId(outerStr, (), (), ());
    viaSharedB((s: String) -> (), (), (), ());
    printLn("r20_p1_1_ok")
}
EOF
assert_fmt_invariant "r20_callee_id" "$TMP_DIR/r20_callee_id.sdr" "r20_p1_1_ok"

# 26b. P1-2: Component-wise function expected types preserve concrete inputs even when
#      the return type is polymorphic `b` (and ordinary fixed-callback fns still hoist in O(N))
"$PYTHON" - "$ABS_SIDRA" "$TMP_DIR" << 'PYEOF'
import os, re, subprocess, sys, time
sidra, tmp = sys.argv[1], sys.argv[2]

def check_counts(name, src, expect_calls):
    p = os.path.join(tmp, f"{name}.sdr")
    with open(p, "w") as f:
        f.write(src)
    env = dict(os.environ, SIDRA_JOBS="1", SIDRA_TRACE_AMBIG_COUNT="1")
    t0 = time.monotonic()
    r = subprocess.run([sidra, "check", "--no-project", "--no-cache", p], capture_output=True, text=True, env=env, timeout=10)
    dt = time.monotonic() - t0
    if r.returncode != 0:
        sys.stderr.write(f"FAIL [{name}]: rc={r.returncode} {r.stderr}\n")
        sys.exit(1)
    mc = re.search(r"\[ambig\] calls=(\d+)", r.stderr)
    calls = int(mc.group(1)) if mc else -1
    if calls != expect_calls or dt > 2.0:
        sys.stderr.write(f"FAIL [{name}]: expected calls={expect_calls}, got {calls} ({dt:.3f}s)\n")
        sys.exit(1)
    return calls, dt

def gen_poly_ret(depth, mode):
    if mode == "abs_descent":
        inner = "while 0 <#> u -> Box { value } <+> ({ useInt(k); for x in u { () } }) === Flag { tick }"
    else:
        inner = "while 0 <#> u -> Box { value } <+> ({ for x in u { () } }) === Flag { tick }"
    for _ in range(depth - 1):
        if mode == "poly_ret_lr":
            body = f"dropPolyRet((u -> {inner}, for x in u {{ () }}))"
        elif mode == "poly_ret_rl":
            body = f"dropPolyRetR((for x in u {{ () }}, u -> {inner}))"
        elif mode == "poly_ret_alias":
            body = f"dropAlias((u -> {inner}, for x in u {{ () }}))"
        elif mode == "poly_ret_alias_rev":
            body = f"dropAliasR((for x in u {{ () }}, u -> {inner}))"
        elif mode == "poly_ret_cb_alias":
            body = f"dropCbAlias((u -> {inner}, for x in u {{ () }}))"
        elif mode == "poly_ret_rec":
            body = f"dropMixRet(MixRet {{ cb: u -> {inner}, extra: for x in u {{ () }} }})"
        elif mode == "poly_ret_id_wrap":
            body = f"dropPolyRet((id(u -> {inner}), for x in u {{ () }}))"
        elif mode == "poly_ret_curried":
            body = f"dropCurried((u -> s -> {inner}, for x in u {{ () }}))"
        elif mode == "poly_ret_shared_b":
            body = f"dropSameB((u -> {inner}, for x in u {{ () }}))"
        elif mode == "abs_descent":
            body = f"dropPolyRet((k -> {{ let _ = {inner}; for x in u {{ () }} }}, ()))"
        elif mode == "fixed_cb_indep":
            body = f"dropFixedPair((withInt(u -> {inner}), for x in u {{ () }}))"
        inner = f"while 0 <#> u -> Box {{ value }} <+> ({body}) === Flag {{ tick }}"
    sig = "def test(k: Int, u: Int, value: Void, tick: Void): Void =" if mode == "abs_descent" else "def test(u: Int, value: Void, tick: Void): Void ="
    call = "test(0, 0, (), ())" if mode == "abs_descent" else "test(0, (), ())"
    return f"""data Box {{ value: Void }}
data Flag {{ tick: Int }}
data MixRet a b {{ cb: Int -> b, extra: a }}
type PolyRet a b = ((Int -> b), a)
type PolyRetR a b = (a, (Int -> b))
type CbRet b = Int -> b
def (<#>)(i: Int, f: (List Int) -> t): Bool = false
def (<+>)(b: t, v: Void): Box = Box(())
def (===)(b: Box, f: Int -> Flag): Bool = false
def id(v: a): a = v
def useInt(n: Int): Void = ()
def withInt(f: Int -> Void): Void = f(0)
def dropPolyRet(p: ((Int -> b), a)): Void = ()
def dropPolyRetR(p: (a, (Int -> b))): Void = ()
def dropAlias(p: PolyRet a b): Void = ()
def dropAliasR(p: PolyRetR a b): Void = ()
def dropCbAlias(p: (CbRet b, a)): Void = ()
def dropMixRet(m: MixRet a b): Void = ()
def dropCurried(p: ((Int -> (String -> b)), a)): Void = ()
def dropSameB(p: ((Int -> b), b)): Void = ()
def dropFixedPair(p: (Void, a)): Void = ()
{sig}
    {inner}
def main(): Void = {call}
"""

summary = []
for mode in [
    "poly_ret_lr", "poly_ret_rl", "poly_ret_alias", "poly_ret_alias_rev",
    "poly_ret_cb_alias", "poly_ret_rec", "poly_ret_id_wrap", "poly_ret_curried",
    "poly_ret_shared_b", "abs_descent", "fixed_cb_indep"
]:
    c4, _ = check_counts(f"r20_{mode}_4", gen_poly_ret(4, mode), 4)
    c14, dt14 = check_counts(f"r20_{mode}_14", gen_poly_ret(14, mode), 14)
    summary.append(f"{mode}={c4}/{c14}({dt14:.3f}s)")
print("PASS [r20_p1_2_poly_return]: " + ", ".join(summary))
PYEOF

# ==============================================================================
# 27. Round 21 regressions: operator RHS expected-type propagation & universal
#     needsExpected guard (P1-1), and general candidate-common callee probing (P1-2)
# ==============================================================================

# 27a. P1-1: Operator RHS without diffEdge names must still respect operator expected
#      types and `ambigFormNeedsExpected` on all shared submission paths (direct,
#      fallback, left spine, polymorphic op, tighter next op, bare/1-layer/2-layer forwarding)
cat > "$TMP_DIR/r21_operator_cb.sdr" << 'EOF'
data Box { value: Void }
data Flag { tick: Int }
data Item { x: Int }
data ItemBox { x: Box }
data ItemBoxY { y: Box }
data Tag { t: Void }
type CbRet r = Int -> r
type CbPoly a r = a -> r

def (<#>)(i: Int, f: ((Int -> Void) -> Void) -> a): Bool = false
def (<##>)(i: Int, f: (List Int) -> t): Bool = false
def (<#!>)(i: Int, f: Box -> a): Bool = false
def (<#?>)(i: Int, f: ((Box, Int)) -> a): Bool = false
def (<+>)(b: a, f: Int -> Void): Box = Box(())
def (<++>)(b: a, f: a -> Void): Box = Box(())
def (<**>)(f: Int -> Void, g: ((Int -> Void) -> Void) -> a): Bool = false
def (===)(b: Box, f: Int -> Flag): Bool = false
def (==?)(b: Void, f: Int -> Flag): Bool = false
def (<@@>)(f: Int -> Void, g: Int -> Flag): Bool = false
def (==!)(b: Box, c: Bool): Bool = false
def (<=>)(b: a, f: Int -> r): Bool = false
def (<==!>)(b: a, f: Box -> r): Bool = false
def (<-->)(b: a, f: Int -> Bool): Bool = false
def (<$$>)(b: a, f: a -> r): Bool = false
def (<%%>)(b: a, f: CbRet r): Bool = false
def (<&&>)(b: a, f: CbPoly a r): Bool = false
def (<^^>)(b: a, f: ((Int, String)) -> r): Bool = false
def (<~~>)(b: a, f: ((a, String)) -> r): Bool = false
def (<!!>)(b: a, f: Int -> (a -> r)): Bool = false
def (<|>)(a: a, b: b): Void = ()
def id(v: a): a = v
def makeId(): a -> a = id

def grouped(value: Void, tick: Void, t: Void): Void =
    while (0 <#> u -> Box { value } <+> (id(x -> while 0 <#> z -> Item { x } <|> Tag { t })) === Flag) { tick }

def annotated(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (id((x: Int) -> while 0 <#> z -> Item { x } <|> Tag { t })) === Flag { tick }

def shorthand(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (id(x -> while 0 <#> z -> Item { x } <|> Tag { t })) === Flag { tick }

def bareLam(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (x -> while 0 <#> z -> Item { x } <|> Tag { t }) === Flag { tick }

def twoLayerId(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (id(id(x -> while 0 <#> z -> Item { x } <|> Tag { t }))) === Flag { tick }

def viaMakeId(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (makeId()(x -> while 0 <#> z -> Item { x } <|> Tag { t })) === Flag { tick }

def viaIife(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> ((f -> f)(x -> while 0 <#> z -> Item { x } <|> Tag { t })) === Flag { tick }

def polyOpId(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <++> (id(x -> while 0 <#> z -> ItemBox { x } <|> Tag { t })) === Flag { tick }

def polyOpBare(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <++> (x -> while 0 <#> z -> ItemBox { x } <|> Tag { t }) === Flag { tick }

def tighterNextOp(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } ==! (id(x -> while 0 <#> z -> Item { x } <|> Tag { t })) <@@> Flag { tick }

def lhsSpineId(value: Void, tick: Void, t: Void): Void =
    while (id(x -> while 0 <#> z -> Item { x } <|> Tag { t })) <**> u -> Box { value } === Flag { tick }

def lhsSpineId2(value: Void, tick: Void, t: Void): Void =
    while (id(id(x -> while 0 <#> z -> Item { x } <|> Tag { t }))) <**> u -> Box { value } === Flag { tick }

def mixedDiffEdgeOp(u: Int, value: Void, tick: Void, t: Void): Void =
    while 0 <##> u -> Box { value } <+> ({ for x in u { () }; id(x -> while 0 <#> z -> Item { x } <|> Tag { t }) }) === Flag { tick }

// Round 22 P1: terminal unparenthesized lambda with polymorphic return `Int -> r`
// and left-operand-dependent input `a -> r` (plus alias, destructuring, curried, let, shadowing)
def termGrouped(value: Void, tick: Void, t: Void): Void =
    while (0 <#> u -> Box { value } <=> x -> (while 0 <#> z -> Item { x } <|> Tag { t }) ==? Flag) { tick }

def termAnnotated(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <=> (x: Int) -> (while 0 <#> z -> Item { x } <|> Tag { t }) ==? Flag { tick }

def termConcrete(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <--> x -> (while 0 <#> z -> Item { x } <|> Tag { t }) ==? Flag { tick }

def termShorthand(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <=> x -> (while 0 <#> z -> Item { x } <|> Tag { t }) ==? Flag { tick }

def termPolyInput(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <$$> x -> (while 0 <#> z -> ItemBox { x } <|> Tag { t }) ==? Flag { tick }

def termAliasRet(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <%%> x -> (while 0 <#> z -> Item { x } <|> Tag { t }) ==? Flag { tick }

def termAliasPoly(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <&&> x -> (while 0 <#> z -> ItemBox { x } <|> Tag { t }) ==? Flag { tick }

def termDestrConcrete(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <^^> ((x, _)) -> (while 0 <#> z -> Item { x } <|> Tag { t }) ==? Flag { tick }

def termDestrPoly(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <~~> ((x, _)) -> (while 0 <#> z -> ItemBox { x } <|> Tag { t }) ==? Flag { tick }

def termCurriedMixed(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <!!> k -> x -> (while 0 <#> z -> ItemBox { x } <|> Tag { t }) ==? Flag { tick }

def termLetPoly(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <$$> x -> ({ let y = x; while 0 <#> z -> ItemBoxY { y } <|> Tag { t } }) ==? Flag { tick }

def termShadowPoly(x: String, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <$$> x -> (while 0 <#> z -> ItemBox { x } <|> Tag { t }) ==? Flag { tick }

def termShadowConcrete(x: String, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <=> x -> (while 0 <#> z -> Item { x } <|> Tag { t }) ==? Flag { tick }

// Round 23 P1: nested operator / match / let probing on spine must guard against diffEdgeSet & candAQuals
def edgeGrouped(u: Void, value: Void, tick: Void, t: Void): Void =
    while (0 <#!> u -> Box { value } <=> k -> u <$$> x -> (while 0 <#> z -> ItemBox { x } <|> Tag { t }) ==? Flag) { tick }

def edgeAnnotated(u: Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#!> u -> Box { value } <=> k -> u <$$> (x: Box) -> (while 0 <#> z -> ItemBox { x } <|> Tag { t }) ==? Flag { tick }

def edgeRenamed(v: Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#!> u -> Box { value } <=> k -> u <$$> x -> (while 0 <#> z -> ItemBox { x } <|> Tag { t }) ==? Flag { tick }

def edgeShorthand(u: Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#!> u -> Box { value } <=> k -> u <$$> x -> (while 0 <#> z -> ItemBox { x } <|> Tag { t }) ==? Flag { tick }

def edgeCallLhs(u: Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#!> u -> Box { value } <=> k -> id(u) <$$> x -> (while 0 <#> z -> ItemBox { x } <|> Tag { t }) ==? Flag { tick }

def edgeShadowedU(u: Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#!> u -> Box { value } <==!> u -> u <$$> x -> (while 0 <#> z -> ItemBox { x } <|> Tag { t }) ==? Flag { tick }

def edgeFixedRhs(u: Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#!> u -> Box { value } <=> k -> u <=> x -> (while 0 <#> z -> Item { x } <|> Tag { t }) ==? Flag { tick }

def edgeMatchDestr(u: Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#!> u -> Box { value } <=> k -> (match (u, 1) { (x, _) -> while 0 <#> z -> ItemBox { x } <|> Tag { t } }) ==? Flag { tick }

def edgeLetRhs(u: Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#!> u -> Box { value } <=> k -> ({ let x = u; while 0 <#> z -> ItemBox { x } <|> Tag { t } }) ==? Flag { tick }

def edgeLetCallRhs(u: Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#!> u -> Box { value } <=> k -> ({ let x = id(u); while 0 <#> z -> ItemBox { x } <|> Tag { t } }) ==? Flag { tick }

def edgeDestrSpine(u: (Void, Int), value: Void, tick: Void, t: Void): Void =
    while 0 <#?> u -> Box { value } <=> k -> u <$$> ((x, _)) -> (while 0 <#> z -> ItemBox { x } <|> Tag { t }) ==? Flag { tick }

def main(): Void = {
    grouped((), (), ());
    annotated((), (), ());
    shorthand((), (), ());
    bareLam((), (), ());
    twoLayerId((), (), ());
    viaMakeId((), (), ());
    viaIife((), (), ());
    polyOpId((), (), ());
    polyOpBare((), (), ());
    tighterNextOp((), (), ());
    lhsSpineId((), (), ());
    lhsSpineId2((), (), ());
    mixedDiffEdgeOp(0, (), (), ());
    termGrouped((), (), ());
    termAnnotated((), (), ());
    termConcrete((), (), ());
    termShorthand((), (), ());
    termPolyInput((), (), ());
    termAliasRet((), (), ());
    termAliasPoly((), (), ());
    termDestrConcrete((), (), ());
    termDestrPoly((), (), ());
    termCurriedMixed((), (), ());
    termLetPoly((), (), ());
    termShadowPoly("s", (), (), ());
    termShadowConcrete("s", (), (), ());
    edgeGrouped((), (), (), ());
    edgeAnnotated((), (), (), ());
    edgeRenamed((), (), (), ());
    edgeShorthand((), (), (), ());
    edgeCallLhs((), (), (), ());
    edgeShadowedU((), (), (), ());
    edgeFixedRhs((), (), (), ());
    edgeMatchDestr((), (), (), ());
    edgeLetRhs((), (), (), ());
    edgeLetCallRhs((), (), (), ());
    edgeDestrSpine(((), 0), (), (), ());
    printLn("r21_p1_1_ok")
}
EOF
assert_fmt_invariant "r21_operator_cb" "$TMP_DIR/r21_operator_cb.sdr" "r21_p1_1_ok"

# Exact exit-0 + disambiguation count guard for R22 terminal_cb (calls=7) and R23 terminal_edge (calls=8)
"$PYTHON" - "$ABS_SIDRA" "$TMP_DIR" << 'PYEOF'
import os, re, subprocess, sys
sidra, tmp = sys.argv[1], sys.argv[2]

cases = [
    ("r22_terminal_cb", 7, """data Box { value: Void }
data Flag { tick: Int }
data Item { x: Int }
data Tag { t: Void }
def (<#>)(i: Int, f: ((Int -> Void) -> Void) -> a): Bool = false
def (<+>)(b: a, f: Int -> r): Bool = false
def (<++>)(b: a, f: Int -> Bool): Bool = false
def (===)(b: Void, f: Int -> Flag): Bool = false
def (<|>)(a: a, b: b): Void = ()
def grouped(value: Void, tick: Void, t: Void): Void =
    while (0 <#> u -> Box { value } <+> x -> (while 0 <#> z -> Item { x } <|> Tag { t }) === Flag) { tick }
def annotated(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> (x: Int) -> (while 0 <#> z -> Item { x } <|> Tag { t }) === Flag { tick }
def concrete(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <++> x -> (while 0 <#> z -> Item { x } <|> Tag { t }) === Flag { tick }
def shorthand(value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <+> x -> (while 0 <#> z -> Item { x } <|> Tag { t }) === Flag { tick }
def main(): Void = { grouped((), (), ()); annotated((), (), ()); concrete((), (), ()); shorthand((), (), ()) }
"""),
    ("r23_terminal_edge", 8, """data Box { value: Void }
data Flag { tick: Int }
data ItemBox { x: Box }
data Tag { t: Void }
def (<#>)(i: Int, f: Box -> a): Bool = false
def (<=>)(b: a, f: Int -> r): Bool = false
def (<$$>)(b: a, f: a -> r): Bool = false
def (==?)(b: Void, f: Int -> Flag): Bool = false
def (<|>)(a: a, b: b): Void = ()
def grouped(u: Void, value: Void, tick: Void, t: Void): Void =
    while (0 <#> u -> Box { value } <=> k -> u <$$> x -> (while 0 <#> z -> ItemBox { x } <|> Tag { t }) ==? Flag) { tick }
def annotated(u: Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <=> k -> u <$$> (x: Box) -> (while 0 <#> z -> ItemBox { x } <|> Tag { t }) ==? Flag { tick }
def renamed(v: Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <=> k -> u <$$> x -> (while 0 <#> z -> ItemBox { x } <|> Tag { t }) ==? Flag { tick }
def shorthand(u: Void, value: Void, tick: Void, t: Void): Void =
    while 0 <#> u -> Box { value } <=> k -> u <$$> x -> (while 0 <#> z -> ItemBox { x } <|> Tag { t }) ==? Flag { tick }
def main(): Void = { grouped((), (), (), ()); annotated((), (), (), ()); renamed((), (), (), ()); shorthand((), (), (), ()) }
"""),
]
env = dict(os.environ, SIDRA_JOBS="1", SIDRA_TRACE_AMBIG_COUNT="1")
out_parts = []
for name, expect_calls, src in cases:
    p = os.path.join(tmp, f"{name}.sdr")
    with open(p, "w") as f:
        f.write(src)
    r = subprocess.run([sidra, "check", "--no-project", "--no-cache", p], capture_output=True, text=True, env=env, timeout=10)
    if r.returncode != 0:
        sys.stderr.write(f"FAIL [{name}]: rc={r.returncode} {r.stderr}\n")
        sys.exit(1)
    mc = re.search(r"\[ambig\] calls=(\d+)", r.stderr)
    calls = int(mc.group(1)) if mc else -1
    if calls != expect_calls:
        sys.stderr.write(f"FAIL [{name}]: expected calls={expect_calls}, got {calls}\n")
        sys.exit(1)
    out_parts.append(f"{name}=ok(calls={calls})")
print("PASS [r22_r23_terminal_counts]: " + ", ".join(out_parts))
PYEOF

# 27b. P1-2: General candidate-common callee expressions (makeId(), IIFE, alias, field,
#      conditional, nested makeId, let-bound, makeWrap, direct op) propagate expected
#      types in O(N) with exact 4/14 disambiguation counts
"$PYTHON" - "$ABS_SIDRA" "$TMP_DIR" << 'PYEOF'
import os, re, subprocess, sys, time
sidra, tmp = sys.argv[1], sys.argv[2]

def check_counts(name, src, expect_calls):
    p = os.path.join(tmp, f"{name}.sdr")
    with open(p, "w") as f:
        f.write(src)
    env = dict(os.environ, SIDRA_JOBS="1", SIDRA_TRACE_AMBIG_COUNT="1")
    t0 = time.monotonic()
    r = subprocess.run([sidra, "check", "--no-project", "--no-cache", p], capture_output=True, text=True, env=env, timeout=10)
    dt = time.monotonic() - t0
    if r.returncode != 0:
        sys.stderr.write(f"FAIL [{name}]: rc={r.returncode} {r.stderr}\n")
        sys.exit(1)
    mc = re.search(r"\[ambig\] calls=(\d+)", r.stderr)
    calls = int(mc.group(1)) if mc else -1
    if calls != expect_calls or dt > 2.0:
        sys.stderr.write(f"FAIL [{name}]: expected calls={expect_calls}, got {calls} ({dt:.3f}s)\n")
        sys.exit(1)
    return calls, dt

def gen_poly_callee(depth, mode):
    inner = "while 0 <#> u -> Box { value } <+> ({ for x in u { () } }) === Flag { tick }"
    for _ in range(depth - 1):
        if mode == "make_id_lr":
            body = f"dropPairFn((makeId()(u -> {inner}), for x in u {{ () }}))"
        elif mode == "make_id_rl":
            body = f"dropPairRev((for x in u {{ () }}, makeId()(u -> {inner})))"
        elif mode == "iife_lr":
            body = f"dropPairFn(((f -> f)(u -> {inner}), for x in u {{ () }}))"
        elif mode == "iife_rl":
            body = f"dropPairRev((for x in u {{ () }}, (f -> f)(u -> {inner})))"
        elif mode == "iife_eta":
            body = f"dropPairFn(((f -> x -> f(x))(u -> {inner}), for x in u {{ () }}))"
        elif mode == "alias_lr":
            body = f"dropAlias((makeIdAlias()(u -> {inner}), for x in u {{ () }}))"
        elif mode == "alias_rl":
            body = f"dropAliasR((for x in u {{ () }}, makeIdAlias()(u -> {inner})))"
        elif mode == "make_id2":
            body = f"dropPairFn((makeId()(makeId()(u -> {inner})), for x in u {{ () }}))"
        elif mode == "field_callee":
            body = f"dropPairFn(((Ops {{ fwd: id }}).fwd(u -> {inner}), for x in u {{ () }}))"
        elif mode == "if_callee":
            body = f"dropPairFn(((if (true) id else id)(u -> {inner}), for x in u {{ () }}))"
        elif mode == "let_make_id":
            body = f"dropPairFn(({{ let g = makeId(); g(u -> {inner}) }}, for x in u {{ () }}))"
        elif mode == "make_wrap":
            body = f"dropWrapPair((makeWrap()(u -> {inner}), for x in u {{ () }}))"
        elif mode == "op_direct_poly":
            inner = f"while 0 <#> u -> Box {{ value }} <++> (makeId()(u -> {inner})) === Flag {{ tick }}"
            continue
        elif mode == "term_poly_ret":
            inner = f"while 0 <#> u -> Box {{ value }} <**> x -> ({{ useInt(x); {inner} }}) ==? Flag {{ tick }}"
            continue
        inner = f"while 0 <#> u -> Box {{ value }} <+> ({body}) === Flag {{ tick }}"
    return f"""data Box {{ value: Void }}
data Flag {{ tick: Int }}
data Wrap a {{ cb: a }}
data Ops a {{ fwd: a -> a }}
type PolyRet a b = ((Int -> b), a)
type PolyRetR a b = (a, (Int -> b))
type MakeIdTy a = a -> a
def (<#>)(i: Int, f: (List Int) -> t): Bool = false
def (<+>)(b: t, v: Void): Box = Box(())
def (<++>)(b: t, f: Int -> b2): Box = Box(())
def (<**>)(b: t, f: Int -> b2): Bool = false
def (===)(b: Box, f: Int -> Flag): Bool = false
def (==?)(b: Void, f: Int -> Flag): Bool = false
def useInt(n: Int): Void = ()
def id(v: a): a = v
def makeId(): a -> a = id
def makeIdAlias(): MakeIdTy a = id
def wrap(v: a): Wrap a = Wrap {{ cb: v }}
def makeWrap(): a -> Wrap a = wrap
def dropPairFn(p: ((Int -> b), a)): Void = ()
def dropPairRev(p: (a, (Int -> b))): Void = ()
def dropAlias(p: PolyRet a b): Void = ()
def dropAliasR(p: PolyRetR a b): Void = ()
def dropWrapPair(p: (Wrap (Int -> b), a)): Void = ()
def test(u: Int, value: Void, tick: Void): Void =
    {inner}
def main(): Void = test(0, (), ())
"""

summary = []
for mode in [
    "make_id_lr", "make_id_rl", "iife_lr", "iife_rl", "iife_eta",
    "alias_lr", "alias_rl", "make_id2", "field_callee", "if_callee",
    "let_make_id", "make_wrap", "op_direct_poly", "term_poly_ret"
]:
    c4, _ = check_counts(f"r21_{mode}_4", gen_poly_callee(4, mode), 4)
    c14, dt14 = check_counts(f"r21_{mode}_14", gen_poly_callee(14, mode), 14)
    summary.append(f"{mode}={c4}/{c14}({dt14:.3f}s)")
print("PASS [r21_p1_2_poly_callee]: " + ", ".join(summary))
PYEOF

echo "PASS [ergonomics_infer_diag]: all bidirectional inference, syntax, CLI, mono-depth & diagnostic snapshot tests passed!"

#!/bin/sh
set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
EXE_EXT="${EXE_EXT:-}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_ml_syntax_cleanup.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

PASS=0

assert_eq() {
    name="$1"
    exp="$2"
    got="$3"
    if [ "$got" != "$exp" ]; then
        echo "FAIL [$name]: expected '$exp', got '$got'" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
}

expect_check_err() {
    name="$1"
    file="$2"
    pat="$3"
    set +e
    out="$("$SIDRA_BIN" check "$file" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [$name]: expected compile error matching '$pat', but succeeded: $out" >&2
        exit 1
    fi
    if ! printf '%s' "$out" | grep -Eq "$pat"; then
        echo "FAIL [$name]: expected error matching '$pat', got: $out" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
}

# ============================================================================
# 1. Trailing-colon `data` deriving: tuple, record, sum, qualified, phantom, HKT
# ============================================================================
mkdir -p "$TMP_DIR/derive_pkg/src"
cat > "$TMP_DIR/derive_pkg/sidra.toml" << 'EOF'
name = "derive_pkg"
version = "0.1.0"
entry = "src/main.sdr"
EOF

cat > "$TMP_DIR/derive_pkg/src/mytag.sdr" << 'EOF'
use std.generic.{Unit, Prod, Sum, InL, InR, Field, Ctor}

pub concept Tag a {
    def tagStr(x: a): String
}

instance Tag Int { def tagStr(_) = "I" }
instance Tag String { def tagStr(_) = "S" }
instance Tag Unit { def tagStr(_) = "U" }
instance (Tag a) => Tag (Field l a) { def tagStr(Field(x)) = tagStr(x) }
instance (Tag a) => Tag (Ctor l a) { def tagStr(Ctor(x)) = tagStr(x) }
instance (Tag a, Tag b) => Tag (Prod a b) { def tagStr(Prod(a, b)) = tagStr(a) + "+" + tagStr(b) }
instance (Tag a, Tag b) => Tag (Sum a b) {
    def tagStr(s) = match s { InL(a) -> "L:" + tagStr(a), InR(b) -> "R:" + tagStr(b) }
}
EOF

cat > "$TMP_DIR/derive_pkg/src/hktmod.sdr" << 'EOF'
pub data HktBox f {
    inner: f Int,
} : Eq

pub data PassHkt f {
    wrapped: HktBox f,
} : Eq
EOF

cat > "$TMP_DIR/derive_pkg/src/main.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use mytag.tagStr
use hktmod.{HktBox, PassHkt}

// Non-Eq phantom marker type
data NoEq { NoEq }

// Phantom type parameters must not get spurious `Eq tag` constraints
data Tagged tag a {
    val: a,
} : Eq

data PhantomOnly a {
    PhantomOnly,
} : Eq

// HKT type parameters get `Eq (f a)` instead of ill-kinded `Eq f`
data Higher f a {
    boxVal: f a,
} : Eq

data ListHkt f a {
    xs: List (f a),
} : Eq

// Qualified concept name in trailing deriving clause
data RecordQual {
    x: Int,
    s: String,
} : Eq, mytag.Tag

data TupleQual(Int) : Eq, mytag.Tag

// Field order independence
data PairAB a b { a: a, b: b } : Eq
data PairBA a b { b: b, a: a } : Eq

def main(): Void = {
    let t1: Tagged NoEq Int = Tagged { val: 7 };
    let t2: Tagged NoEq Int = Tagged { val: 7 };
    let p1: PhantomOnly NoEq = PhantomOnly;
    let p2: PhantomOnly NoEq = PhantomOnly;
    let h1: Higher Option Int = Higher { boxVal: Some(3) };
    let h2: Higher Option Int = Higher { boxVal: Some(3) };
    let hp1: Higher PhantomOnly NoEq = Higher { boxVal: PhantomOnly };
    let hp2: Higher PhantomOnly NoEq = Higher { boxVal: PhantomOnly };
    let lh1: ListHkt Option Int = ListHkt { xs: [Some(1), None] };
    let lh2: ListHkt Option Int = ListHkt { xs: [Some(1), None] };
    let ph1: PassHkt Option = PassHkt { wrapped: HktBox { inner: Some(9) } };
    let ph2: PassHkt Option = PassHkt { wrapped: HktBox { inner: Some(9) } };
    let rq = RecordQual { x: 1, s: "ok" };
    let tq = TupleQual(5);
    let ab = PairAB { a: 1, b: "x" } == PairAB { a: 1, b: "x" };
    let ba = PairBA { b: "x", a: 1 } == PairBA { b: "x", a: 1 };
    let ok = (t1 == t2) && (p1 == p2) && (h1 == h2) && (hp1 == hp2)
        && (lh1 == lh2) && (ph1 == ph2) && (rq == rq) && (tq == tq) && ab && ba;
    printLn((if (ok) "ok" else "bad") + "|" + tagStr(rq) + "|" + tagStr(tq))
}
EOF

# Verify cold/warm `.sdri` cache consistency and SIDRA_JOBS=1 vs 4
ABS_SIDRA="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
(cd "$TMP_DIR/derive_pkg" && SIDRA_JOBS=1 "$ABS_SIDRA" check --no-cache >/dev/null)
(cd "$TMP_DIR/derive_pkg" && SIDRA_JOBS=4 "$ABS_SIDRA" check >/dev/null)
(cd "$TMP_DIR/derive_pkg" && "$ABS_SIDRA" build --runtime "$ABS_RT" -o "$TMP_DIR/derive_bin$EXE_EXT")
assert_eq "ml_cleanup_derive_native" "ok|I+S|I" "$("$TMP_DIR/derive_bin$EXE_EXT")"

# Cross-mode consistency with LLVM IR emit (`-e`)
(cd "$TMP_DIR/derive_pkg" && SIDRA_JOBS=1 "$ABS_SIDRA" build --no-cache -e -o "$TMP_DIR/derive_j1.ll")
(cd "$TMP_DIR/derive_pkg" && SIDRA_JOBS=4 "$ABS_SIDRA" build -e -o "$TMP_DIR/derive_j4.ll")
if ! diff -u "$TMP_DIR/derive_j1.ll" "$TMP_DIR/derive_j4.ll" >/dev/null; then
    echo "FAIL [ml_cleanup_derive_j1_j4_ir]: SIDRA_JOBS=1 vs 4 diverged on HKT/qualified derive" >&2
    exit 1
fi
PASS=$((PASS + 1))

# Negative: pre-brace and pre-paren deriving rejected
cat > "$TMP_DIR/neg_pre_brace.sdr" << 'EOF'
data Bad : Eq { x: Int }
def main(): Void = ()
EOF
expect_check_err "neg_pre_brace_derive" "$TMP_DIR/neg_pre_brace.sdr" "must appear after the declaration body"

cat > "$TMP_DIR/neg_pre_paren.sdr" << 'EOF'
data Bad : Eq (Int)
def main(): Void = ()
EOF
expect_check_err "neg_pre_paren_derive" "$TMP_DIR/neg_pre_paren.sdr" "must appear after the declaration body"

# ============================================================================
# 2. All 7 retired syntaxes & unified signature negative checks
# ============================================================================
cat > "$TMP_DIR/neg_effect_pat.sdr" << 'EOF'
effect Bad {
    def op((a, b): (Int, Int)): Void
}
def main(): Void = ()
EOF
expect_check_err "neg_effect_op_pattern" "$TMP_DIR/neg_effect_pat.sdr" "pattern parameter is not allowed in effect operation"

cat > "$TMP_DIR/neg_dup_noalloc.sdr" << 'EOF'
extern noalloc noalloc def c_foo(): Void
def main(): Void = ()
EOF
expect_check_err "neg_dup_noalloc" "$TMP_DIR/neg_dup_noalloc.sdr" "duplicate 'noalloc' modifier"

cat > "$TMP_DIR/neg_dup_ptr.sdr" << 'EOF'
extern ptr ptr def c_call(fp: Ptr): Void
def main(): Void = ()
EOF
expect_check_err "neg_dup_ptr" "$TMP_DIR/neg_dup_ptr.sdr" "duplicate 'ptr' modifier"

cat > "$TMP_DIR/neg_extern_export_forall.sdr" << 'EOF'
extern def badExp(x: a): forall a. a = x
def main(): Void = ()
EOF
expect_check_err "neg_extern_export_forall" "$TMP_DIR/neg_extern_export_forall.sdr" "postfix ': forall' signatures are not allowed"

cat > "$TMP_DIR/neg_infix_at_use.sdr" << 'EOF'
def main(): Void = { let _ = 1 @ 2; () }
EOF
expect_check_err "neg_infix_at_use" "$TMP_DIR/neg_infix_at_use.sdr" "error\[syntax\]"

cat > "$TMP_DIR/neg_init_prio_msg.sdr" << 'EOF'
extern init(9999999999) def boot(): Void = ()
def main(): Void = ()
EOF
set +e
PRIO_ERR="$("$SIDRA_BIN" check "$TMP_DIR/neg_init_prio_msg.sdr" 2>&1)"
PRIO_RC=$?
set -e
if [ "$PRIO_RC" -eq 0 ] || ! printf '%s' "$PRIO_ERR" | grep -q "extern init priority" || printf '%s' "$PRIO_ERR" | grep -q "32-bit Int\|append 'i64'"; then
    echo "FAIL [neg_init_prio_msg]: unexpected error message (rc=$PRIO_RC): $PRIO_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/neg_for_dup_decreases.sdr" << 'EOF'
def f(xs: List Int): Void =
    for x in xs
        decreases 1
        decreases 0
    {
        let _ = x
    }
def main(): Void = ()
EOF
expect_check_err "neg_for_dup_decreases" "$TMP_DIR/neg_for_dup_decreases.sdr" "per \`for\` loop"

# ============================================================================
# 3. `Void` demoted to ordinary `TkIdent` (user shadowing + built-in Void)
# ============================================================================
mkdir -p "$TMP_DIR/void_shadow/src"
cat > "$TMP_DIR/void_shadow/sidra.toml" << 'EOF'
name = "void_shadow"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TMP_DIR/void_shadow/src/custom.sdr" << 'EOF'
pub data Void {
    VoidVal(Int),
} : Eq

pub def unwrapVoid(v: Void): Int = match v { VoidVal(n) -> n }
EOF
cat > "$TMP_DIR/void_shadow/src/main.sdr" << 'EOF'
use std.str.intToStr
use custom.{VoidVal, unwrapVoid}

def unitFn(): Void = ()

def main(): Void = {
    unitFn();
    let v: custom.Void = VoidVal(42);
    printLn(intToStr(unwrapVoid(v)))
}
EOF
(cd "$TMP_DIR/void_shadow" && "$ABS_SIDRA" build --runtime "$ABS_RT" -o "$TMP_DIR/void_shadow_bin$EXE_EXT")
assert_eq "ml_cleanup_void_shadow" "42" "$("$TMP_DIR/void_shadow_bin$EXE_EXT")"

# ============================================================================
# 4. Uniform block tail statements (`{ let x = 1 }`, `{ let (a,b) = p }`, `{ defer ... }`)
# ============================================================================
cat > "$TMP_DIR/block_tail_uniform.sdr" << 'EOF'
use std.str.intToStr

def main(): Void = {
    let log = cell "";
    let u1: Void = { let x = 10 };
    let u2: Void = { let (a, b) = (1, 2) };
    let u3: Void = { defer log <- @log + "D" };
    let u4: Void = {
        defer log <- @log + "L";
        let y = 99
    };
    let _ = (u1, u2, u3, u4);
    printLn(@log)
}
EOF
"$SIDRA_BIN" check "$TMP_DIR/block_tail_uniform.sdr" >/dev/null
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/block_tail_bin$EXE_EXT" "$TMP_DIR/block_tail_uniform.sdr"
assert_eq "ml_cleanup_block_tail_native" "DL" "$("$TMP_DIR/block_tail_bin$EXE_EXT")"
assert_eq "ml_cleanup_block_tail_eval" "DL" "$("$SIDRA_BIN" eval "$(cat "$TMP_DIR/block_tail_uniform.sdr")")"

# ============================================================================
# 5. `sidra fmt` trailing deriving & unary `@` formatting idempotency
# ============================================================================
cat > "$TMP_DIR/fmt_trailing.sdr" << 'EOF'
pub data Rec{
x:Int,
y:Int,
}:Eq,Ord

pub data OneLine{a:Int}:Eq

def readCell(c:Cell Int):Int= @c+1
EOF
FMT1="$("$SIDRA_BIN" fmt --stdout "$TMP_DIR/fmt_trailing.sdr")"
printf '%s\n' "$FMT1" > "$TMP_DIR/fmt_trailing_2.sdr"
FMT2="$("$SIDRA_BIN" fmt --stdout "$TMP_DIR/fmt_trailing_2.sdr")"
assert_eq "ml_cleanup_fmt_idempotent" "$FMT1" "$FMT2"
if ! printf '%s' "$FMT1" | grep -q '} : Eq, Ord' || ! printf '%s' "$FMT1" | grep -q 'pub data OneLine { a: Int } : Eq' || ! printf '%s' "$FMT1" | grep -q '@c + 1'; then
    echo "FAIL [ml_cleanup_fmt_output]: unexpected formatted output:\n$FMT1" >&2
    exit 1
fi
PASS=$((PASS + 1))

echo "PASS [ml_syntax_cleanup]: $PASS checks passed"

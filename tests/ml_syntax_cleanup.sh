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
instance Tag (Option (Int ->[m] Int)) { def tagStr(_) = "CFN" }
instance Tag (Option (String -> Int / e)) { def tagStr(_) = "EFN" }
instance Tag (Option (f Int -> Int)) { def tagStr(_) = "HFN" }
EOF

cat > "$TMP_DIR/derive_pkg/src/hktmod.sdr" << 'EOF'
use mytag
// Explicit bodyless instances supply higher-kinded premises `Eq (f Int)` / `Eq (HktBox f)`
pub data HktBox f {
    inner: f Int,
}
instance (Eq (f Int)) => Eq (HktBox f)

pub data PassHkt f {
    wrapped: HktBox f,
}
instance (Eq (HktBox f)) => Eq (PassHkt f)

// Inline deriving on a type with a KArr (`* -> *`) param skips `f` and only adds `Tag a`
pub data HktSkip f a {
    val: a,
    fnOpt: Option (f Int -> Int),
} : mytag.Tag
EOF

cat > "$TMP_DIR/derive_pkg/src/main.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use mytag.tagStr
use hktmod.{HktBox, PassHkt, HktSkip}

// Non-Eq phantom marker type
data NoEq { NoEq }

// Phantom type parameters must not get spurious `Eq tag` constraints
data Tagged tag a {
    val: a,
} : Eq

data PhantomOnly a {
    PhantomOnly,
} : Eq

// Explicit bodyless instances handle higher-kinded premises `Eq (f a)` cleanly
data Higher f a {
    boxVal: f a,
}
instance (Eq (f a)) => Eq (Higher f a)

data ListHkt f a {
    xs: List (f a),
}
instance (Eq (f a)) => Eq (ListHkt f a)

data Chain f a {
    End,
    Link(f a, Chain f a),
}
instance (Eq (f a)) => Eq (Chain f a)

// KCap / KEff parameters must not get ill-kinded `Tag m` / `Tag e` premises
data CapCarrier m a {
    cVal: a,
    cFn: Option (Int ->[m] Int),
} : mytag.Tag

data EffCarrier e a {
    eVal: a,
    eFn: Option (String -> Int / e),
} : mytag.Tag

// Qualified concept name in trailing deriving clause
data RecordQual {
    x: Int,
    s: String,
} : Eq, mytag.Tag

data TupleQual(Int) : Eq, mytag.Tag

// Field order independence
data PairAB a b { a: a, b: b } : Eq
data PairBA a b { b: b, a: a } : Eq

def sameChain(x: Chain List Int, y: Chain List Int): Bool = x == y

def main(): Void = {
    let t1: Tagged NoEq Int = Tagged { val: 7 };
    let t2: Tagged NoEq Int = Tagged { val: 7 };
    let p1: PhantomOnly NoEq = PhantomOnly;
    let p2: PhantomOnly NoEq = PhantomOnly;
    let hsk: HktSkip Option Int = HktSkip { val: 11, fnOpt: None };
    let hskT = tagStr(hsk);
    let h1: Higher Option Int = Higher { boxVal: Some(3) };
    let h2: Higher Option Int = Higher { boxVal: Some(3) };
    let hp1: Higher PhantomOnly NoEq = Higher { boxVal: PhantomOnly };
    let hp2: Higher PhantomOnly NoEq = Higher { boxVal: PhantomOnly };
    let lh1: ListHkt Option Int = ListHkt { xs: [Some(1), None] };
    let lh2: ListHkt Option Int = ListHkt { xs: [Some(1), None] };
    let ph1: PassHkt Option = PassHkt { wrapped: HktBox { inner: Some(9) } };
    let ph2: PassHkt Option = PassHkt { wrapped: HktBox { inner: Some(9) } };
    let c1: Chain List Int = Link([1, 2], Link([3], End));
    let c2: Chain List Int = Link([1, 2], Link([3], End));
    let c3: Chain List Int = End;
    let chainOk = sameChain(c1, c2) && sameChain(c3, End) && !sameChain(c1, c3);
    let capFn: Int ->[Send] Int = (n) -> n;
    let effFn: String -> Int / {} = (_) -> 1;
    let capVal = CapCarrier { cVal: 1, cFn: Some(capFn) };
    let effVal = EffCarrier { eVal: "ok", eFn: Some(effFn) };
    let capT = tagStr(capVal);
    let effT = tagStr(effVal);
    let rq = RecordQual { x: 1, s: "ok" };
    let tq = TupleQual(5);
    let ab = PairAB { a: 1, b: "x" } == PairAB { a: 1, b: "x" };
    let ba = PairBA { b: "x", a: 1 } == PairBA { b: "x", a: 1 };
    let ok = (t1 == t2) && (p1 == p2) && (h1 == h2) && (hp1 == hp2)
        && (lh1 == lh2) && (ph1 == ph2) && chainOk
        && (rq == rq) && (tq == tq) && ab && ba;
    printLn((if (ok) "ok" else "bad") + "|" + tagStr(rq) + "|" + tagStr(tq) + "|" + capT + "|" + effT + "|" + hskT)
}
EOF

# Verify full cross-module derive build + SIDRA_JOBS=1 vs 4 IR determinism
ABS_SIDRA="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
(cd "$TMP_DIR/derive_pkg" && SIDRA_JOBS=1 "$ABS_SIDRA" check --no-cache >/dev/null)
(cd "$TMP_DIR/derive_pkg" && "$ABS_SIDRA" build --runtime "$ABS_RT" -o "$TMP_DIR/derive_bin$EXE_EXT")
assert_eq "ml_cleanup_derive_native" "ok|I+S|I|I+CFN|S+EFN|I+HFN" "$("$TMP_DIR/derive_bin$EXE_EXT")"

# Verify real incremental `.sdri` cache hit (`check=sdri_hit dirty_mods=1`) with `AttrDerived` stubs
mkdir -p "$TMP_DIR/sdri_pkg/src" "$TMP_DIR/sdri_cache"
cat > "$TMP_DIR/sdri_pkg/sidra.toml" << 'EOF'
name = "sdri_pkg"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TMP_DIR/sdri_pkg/src/hktmod.sdr" << 'EOF'
pub data Tagged tag a {
    val: a,
} : Eq

pub data PhantomHkt f {
    tag: Int,
} : Eq

pub def mkTagged(n: Int): Tagged String Int = Tagged { val: n }
EOF
cat > "$TMP_DIR/sdri_pkg/src/main.sdr" << 'EOF'
use hktmod.mkTagged

def main(): Void = {
    let _ = mkTagged(7);
    ()
}
EOF
SDRI_COLD_OUT="$(cd "$TMP_DIR/sdri_pkg" && SIDRA_CACHE_DIR="$TMP_DIR/sdri_cache" SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$ABS_SIDRA" check 2>&1)" || {
    echo "FAIL [ml_cleanup_sdri_cold]: $SDRI_COLD_OUT" >&2
    exit 1
}
printf '\n// dirty entry module to trigger incremental sdri_hit\n' >> "$TMP_DIR/sdri_pkg/src/main.sdr"
SDRI_WARM_OUT="$(cd "$TMP_DIR/sdri_pkg" && SIDRA_CACHE_DIR="$TMP_DIR/sdri_cache" SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$ABS_SIDRA" check 2>&1)"
if ! printf '%s' "$SDRI_WARM_OUT" | grep -Fq "check=sdri_hit dirty_mods=1"; then
    echo "FAIL [ml_cleanup_derive_sdri_hit]: expected check=sdri_hit dirty_mods=1, got: $SDRI_WARM_OUT" >&2
    exit 1
fi
PASS=$((PASS + 1))

# Astra R5 regression: HktBox with callback (implicit mode param) wrapped by inline-derived `Outer a : Eq`
cat > "$TMP_DIR/hkt_cb_outer.sdr" << 'EOF'
instance Eq (Int ->[m] Int) { def (==)(_, _) = true }
data HktBox f { inner: f Int, cb: Option (Int -> Int) }
instance (Eq (f Int)) => Eq (HktBox f)
data HktBoxRev f { cb: Option (Int -> Int), inner: f Int }
instance (Eq (f Int)) => Eq (HktBoxRev f)
data Outer a { wrapped: HktBox (Result a) } : Eq
data OuterRev a { wrapped: HktBoxRev (Result a) } : Eq
def main(): Void = {
    let x: Outer Int = Outer { wrapped: HktBox { inner: Ok(1), cb: None } };
    let y: Outer Int = Outer { wrapped: HktBox { inner: Ok(2), cb: None } };
    let rx: OuterRev Int = OuterRev { wrapped: HktBoxRev { cb: None, inner: Ok(1) } };
    let ry: OuterRev Int = OuterRev { wrapped: HktBoxRev { cb: None, inner: Ok(2) } };
    printLn(if ((x == x) && !(x == y) && (rx == rx) && !(rx == ry)) "hkt_cb_ok" else "hkt_cb_bad")
}
EOF
SIDRA_JOBS=1 "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/hkt_cb_outer_j1$EXE_EXT" "$TMP_DIR/hkt_cb_outer.sdr"
assert_eq "ml_cleanup_hkt_cb_outer_j1" "hkt_cb_ok" "$("$TMP_DIR/hkt_cb_outer_j1$EXE_EXT")"
SIDRA_JOBS=4 "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/hkt_cb_outer_j4$EXE_EXT" "$TMP_DIR/hkt_cb_outer.sdr"
assert_eq "ml_cleanup_hkt_cb_outer_j4" "hkt_cb_ok" "$("$TMP_DIR/hkt_cb_outer_j4$EXE_EXT")"

cat > "$TMP_DIR/neg_hkt_cb_outer_noeq.sdr" << 'EOF'
data NoEq { NoEq }
instance Eq (Int ->[m] Int) { def (==)(_, _) = true }
data HktBox f { inner: f Int, cb: Option (Int -> Int) }
instance (Eq (f Int)) => Eq (HktBox f)
data Outer a { wrapped: HktBox (Result a) } : Eq
def bad(x: Outer NoEq, y: Outer NoEq): Bool = x == y
def main(): Void = ()
EOF
expect_check_err "neg_hkt_cb_outer_noeq" "$TMP_DIR/neg_hkt_cb_outer_noeq.sdr" "No instance of 'Eq'"

# Negative: explicit HKT instance still enforces missing external Eq (f a)
cat > "$TMP_DIR/neg_rec_hkt_missing_eq.sdr" << 'EOF'
data NoEq { NoEq }
data Chain f a { End, Link(f a, Chain f a) }
instance (Eq (f a)) => Eq (Chain f a)
def bad(x: Chain Option NoEq, y: Chain Option NoEq): Bool = x == y
def main(): Void = ()
EOF
expect_check_err "neg_rec_hkt_missing_eq" "$TMP_DIR/neg_rec_hkt_missing_eq.sdr" "No instance of 'Eq'"

# 10-parameter cyclic rotation (must converge via visited set without truncating `j`)
# plus 10-ADT reverse-declaration-order mutual recursion ring
cat > "$TMP_DIR/rot10_pos.sdr" << 'EOF'
data Rot a b c d e f g h i j {
    Stop,
    Item(a),
    Turn(Rot b c d e f g h i j a),
} : Eq

data R10 a { R10End, R10Next(R9 a) } : Eq
data R9  a { R9End,  R9Next(R8 a)  } : Eq
data R8  a { R8End,  R8Next(R7 a)  } : Eq
data R7  a { R7End,  R7Next(R6 a)  } : Eq
data R6  a { R6End,  R6Next(R5 a)  } : Eq
data R5  a { R5End,  R5Next(R4 a)  } : Eq
data R4  a { R4End,  R4Next(R3 a)  } : Eq
data R3  a { R3End,  R3Next(R2 a)  } : Eq
data R2  a { R2End,  R2Next(R1 a)  } : Eq
data R1  a { R1Val(a), R1Wrap(R10 a) } : Eq

def main(): Void = {
    let r1: Rot Int Int Int Int Int Int Int Int Int Int =
        Turn(Turn(Turn(Turn(Turn(Turn(Turn(Turn(Turn(Item(42))))))))));
    let r2: Rot Int Int Int Int Int Int Int Int Int Int =
        Turn(Turn(Turn(Turn(Turn(Turn(Turn(Turn(Turn(Item(42))))))))));
    let r3: Rot Int Int Int Int Int Int Int Int Int Int =
        Turn(Turn(Turn(Turn(Turn(Turn(Turn(Turn(Turn(Item(99))))))))));
    let m1: R10 Int = R10Next(R9Next(R8Next(R7Next(R6Next(R5Next(R4Next(R3Next(R2Next(R1Val(7))))))))));
    let m2: R10 Int = R10Next(R9Next(R8Next(R7Next(R6Next(R5Next(R4Next(R3Next(R2Next(R1Val(7))))))))));
    let m3: R10 Int = R10Next(R9Next(R8Next(R7Next(R6Next(R5Next(R4Next(R3Next(R2Next(R1Val(8))))))))));
    printLn(if ((r1 == r2) && !(r1 == r3) && (m1 == m2) && !(m1 == m3)) "rot10_ok" else "rot10_bad")
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/rot10_pos_bin$EXE_EXT" "$TMP_DIR/rot10_pos.sdr"
assert_eq "ml_cleanup_rot10_and_rev_ring_pos" "rot10_ok" "$("$TMP_DIR/rot10_pos_bin$EXE_EXT")"

cat > "$TMP_DIR/neg_rot10_j_noeq.sdr" << 'EOF'
data NoEq { NoEq }
data Rot a b c d e f g h i j {
    Stop,
    Item(a),
    Turn(Rot b c d e f g h i j a),
} : Eq
def bad(
    x: Rot Int Int Int Int Int Int Int Int Int NoEq,
    y: Rot Int Int Int Int Int Int Int Int Int NoEq
): Bool = x == y
def main(): Void = ()
EOF
expect_check_err "neg_rot10_j_noeq" "$TMP_DIR/neg_rot10_j_noeq.sdr" "No instance of 'Eq'"

cat > "$TMP_DIR/neg_rev_ring10_noeq.sdr" << 'EOF'
data NoEq { NoEq }
data R10 a { R10End, R10Next(R9 a) } : Eq
data R9  a { R9End,  R9Next(R8 a)  } : Eq
data R8  a { R8End,  R8Next(R7 a)  } : Eq
data R7  a { R7End,  R7Next(R6 a)  } : Eq
data R6  a { R6End,  R6Next(R5 a)  } : Eq
data R5  a { R5End,  R5Next(R4 a)  } : Eq
data R4  a { R4End,  R4Next(R3 a)  } : Eq
data R3  a { R3End,  R3Next(R2 a)  } : Eq
data R2  a { R2End,  R2Next(R1 a)  } : Eq
data R1  a { R1Val(a), R1Wrap(R10 a) } : Eq
def bad(x: R10 NoEq, y: R10 NoEq): Bool = x == y
def main(): Void = ()
EOF
expect_check_err "neg_rev_ring10_noeq" "$TMP_DIR/neg_rev_ring10_noeq.sdr" "No instance of 'Eq'"

# Zero-recursion KStar deriving rejects un-Eq effect-row recursion fast in both constructor orders (no hang)
cat > "$TMP_DIR/grow_eff_same_first.sdr" << 'EOF'
effect Flow x { def get(): x }
data Grow a {
    End,
    Same(Grow a),
    More(Grow (() -> Int / Flow (a, a))),
} : Eq
def main(): Void = ()
EOF
expect_check_err "grow_eff_same_first" "$TMP_DIR/grow_eff_same_first.sdr" "Unsatisfied constraint 'Eq'"

cat > "$TMP_DIR/grow_eff_more_first.sdr" << 'EOF'
effect Flow x { def get(): x }
data Grow a {
    End,
    More(Grow (() -> Int / Flow (a, a))),
    Same(Grow a),
} : Eq
def main(): Void = ()
EOF
expect_check_err "grow_eff_more_first" "$TMP_DIR/grow_eff_more_first.sdr" "Unsatisfied constraint 'Eq'"

cat > "$TMP_DIR/neg_kcap_keff_missing_tag.sdr" << 'EOF'
use std.generic.{Unit, Prod, Sum, InL, InR, Field, Ctor}
concept KTag a { def ktag(x: a): String }
instance KTag Unit { def ktag(_) = "U" }
instance (KTag a) => KTag (Field l a) { def ktag(Field(x)) = ktag(x) }
instance (KTag a) => KTag (Ctor l a) { def ktag(Ctor(x)) = ktag(x) }
instance (KTag a, KTag b) => KTag (Prod a b) { def ktag(Prod(a, b)) = ktag(a) + ktag(b) }
instance (KTag a, KTag b) => KTag (Sum a b) { def ktag(s) = match s { InL(a) -> ktag(a), InR(b) -> ktag(b) } }
instance KTag (Option (Int ->[m] Int)) { def ktag(_) = "C" }
data NoTag { NoTag }
data CapHolder m a { v: a, f: Option (Int ->[m] Int) } : KTag
def bad(): String = {
    let g: Int ->[Send] Int = (n) -> n;
    ktag(CapHolder { v: NoTag, f: Some(g) })
}
def main(): Void = ()
EOF
expect_check_err "neg_kcap_missing_star_premise" "$TMP_DIR/neg_kcap_keff_missing_tag.sdr" "No instance of 'KTag'"

cat > "$TMP_DIR/neg_keff_missing_star_premise.sdr" << 'EOF'
use std.generic.{Unit, Prod, Sum, InL, InR, Field, Ctor}
concept KTag a { def ktag(x: a): String }
instance KTag Unit { def ktag(_) = "U" }
instance (KTag a) => KTag (Field l a) { def ktag(Field(x)) = ktag(x) }
instance (KTag a) => KTag (Ctor l a) { def ktag(Ctor(x)) = ktag(x) }
instance (KTag a, KTag b) => KTag (Prod a b) { def ktag(Prod(a, b)) = ktag(a) + ktag(b) }
instance (KTag a, KTag b) => KTag (Sum a b) { def ktag(s) = match s { InL(a) -> ktag(a), InR(b) -> ktag(b) } }
instance KTag (Option (Int -> Int / e)) { def ktag(_) = "E" }
data NoTag { NoTag }
data EffHolder e a { v: a, f: Option (Int -> Int / e) } : KTag
def bad(): String = {
    let g: Int -> Int / {} = (n) -> n;
    ktag(EffHolder { v: NoTag, f: Some(g) })
}
def main(): Void = ()
EOF
expect_check_err "neg_keff_missing_star_premise" "$TMP_DIR/neg_keff_missing_star_premise.sdr" "No instance of 'KTag'"

# Wrapper around record with implicit mode param (callback field) or explicit KCap/KEff param
# must still derive `Eq a` cleanly in both declaration orders and under SIDRA_JOBS=1/4
cat > "$TMP_DIR/mode_wrap_fwd.sdr" << 'EOF'
instance Eq (Int ->[m] Int) { def (==)(_, _) = true }
instance Eq (String -> Int / e) { def (==)(_, _) = true }
data Inner a { v: a, cb: Option (Int -> Int) } : Eq
data Outer a { box: Inner a } : Eq
data CapInner m a { cv: a, ccb: Option (Int ->[m] Int) } : Eq
data CapOuter m a { cbox: CapInner m a } : Eq
data EffInner e a { ev: a, ecb: Option (String -> Int / e) } : Eq
data EffOuter e a { ebox: EffInner e a } : Eq
def main(): Void = {
    let x: Outer Int = Outer { box: Inner { v: 1, cb: None } };
    let y: Outer Int = Outer { box: Inner { v: 2, cb: None } };
    let cf: Int ->[Send] Int = (n) -> n;
    let cx = CapOuter { cbox: CapInner { cv: 3, ccb: Some(cf) } };
    let cy = CapOuter { cbox: CapInner { cv: 4, ccb: Some(cf) } };
    let ef: String -> Int / {} = (_) -> 1;
    let ex = EffOuter { ebox: EffInner { ev: 5, ecb: Some(ef) } };
    let ey = EffOuter { ebox: EffInner { ev: 6, ecb: Some(ef) } };
    let ok = (x == x) && !(x == y) && (cx == cx) && !(cx == cy) && (ex == ex) && !(ex == ey);
    printLn(if (ok) "wrap_ok" else "wrap_bad")
}
EOF
SIDRA_JOBS=1 "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/mode_wrap_fwd_j1$EXE_EXT" "$TMP_DIR/mode_wrap_fwd.sdr"
assert_eq "ml_cleanup_mode_wrap_fwd_j1" "wrap_ok" "$("$TMP_DIR/mode_wrap_fwd_j1$EXE_EXT")"
SIDRA_JOBS=4 "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/mode_wrap_fwd_j4$EXE_EXT" "$TMP_DIR/mode_wrap_fwd.sdr"
assert_eq "ml_cleanup_mode_wrap_fwd_j4" "wrap_ok" "$("$TMP_DIR/mode_wrap_fwd_j4$EXE_EXT")"

cat > "$TMP_DIR/mode_wrap_rev.sdr" << 'EOF'
instance Eq (Int ->[m] Int) { def (==)(_, _) = true }
data Outer a { box: Inner a } : Eq
data Inner a { v: a, cb: Option (Int -> Int) } : Eq
def main(): Void = {
    let x: Outer Int = Outer { box: Inner { v: 1, cb: None } };
    let y: Outer Int = Outer { box: Inner { v: 2, cb: None } };
    printLn(if (x == x && !(x == y)) "wrap_rev_ok" else "wrap_rev_bad")
}
EOF
SIDRA_JOBS=1 "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/mode_wrap_rev_j1$EXE_EXT" "$TMP_DIR/mode_wrap_rev.sdr"
assert_eq "ml_cleanup_mode_wrap_rev_j1" "wrap_rev_ok" "$("$TMP_DIR/mode_wrap_rev_j1$EXE_EXT")"
SIDRA_JOBS=4 "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/mode_wrap_rev_j4$EXE_EXT" "$TMP_DIR/mode_wrap_rev.sdr"
assert_eq "ml_cleanup_mode_wrap_rev_j4" "wrap_rev_ok" "$("$TMP_DIR/mode_wrap_rev_j4$EXE_EXT")"

cat > "$TMP_DIR/neg_mode_wrap_noeq.sdr" << 'EOF'
data NoEq { NoEq }
instance Eq (Int ->[m] Int) { def (==)(_, _) = true }
data Inner a { v: a, cb: Option (Int -> Int) } : Eq
data Outer a { box: Inner a } : Eq
def bad(x: Outer NoEq, y: Outer NoEq): Bool = x == y
def main(): Void = ()
EOF
expect_check_err "neg_mode_wrap_noeq" "$TMP_DIR/neg_mode_wrap_noeq.sdr" "No instance of 'Eq'"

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
# 3. `Void` demoted to ordinary `TkIdent` (bare Void -> T, (Void) -> T, FFI & user shadowing)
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

// Inside a module where `Void` is shadowed, bare `Void -> Int` is 1-arg `(Void) -> Int`,
// while `() -> Int` remains 0-arg.
pub def callShadowBare(f: Void -> Int, v: Void): Int = f(v)
pub def callShadowZero(f: () -> Int): Int = f()
EOF
cat > "$TMP_DIR/void_shadow/src/main.sdr" << 'EOF'
use std.str.intToStr
use sys.ffi.fnPtrTyped
use custom.{VoidVal, unwrapVoid, callShadowBare, callShadowZero}

def unitFn(): Void = ()
def zeroFn(): Int = 7
def oneVoidFn(_u: Void): Int = 9

// Unshadowed bare `Void -> Int` is 0-arg (equivalent to `() -> Int`),
// whereas explicit `(Void) -> Int` and `((Void)) -> Int` take 1 `Void` parameter.
def call0(f: Void -> Int): Int = f()
def call1(f: (Void) -> Int): Int = f(())
def call1Double(f: ((Void)) -> Int): Int = f(())

def main(): Void = {
    unitFn();
    let v: custom.Void = VoidVal(42);
    let a = call0(() -> 7);
    let b = call1((_u: Void) -> 9);
    let b2 = call1Double((_u: Void) -> 8);
    let c = callShadowBare((x) -> unwrapVoid(x), v);
    let d = callShadowZero(() -> 5);
    let _p0: CFnPtr (Void -> Int) = fnPtrTyped(zeroFn);
    let _p1: CFnPtr ((Void) -> Int) = fnPtrTyped(oneVoidFn);
    printLn(intToStr(a) + "|" + intToStr(b) + "|" + intToStr(b2) + "|" + intToStr(c) + "|" + intToStr(d))
}
EOF
(cd "$TMP_DIR/void_shadow" && "$ABS_SIDRA" build --runtime "$ABS_RT" -o "$TMP_DIR/void_shadow_bin$EXE_EXT")
assert_eq "ml_cleanup_void_shadow_and_arrows" "7|9|8|42|5" "$("$TMP_DIR/void_shadow_bin$EXE_EXT")"

# Direct `use custom.Void` makes bare `Void -> Int` 1-arg `(custom.Void) -> Int` while `() -> Int` stays 0-arg
cat > "$TMP_DIR/void_shadow/src/direct_import_void.sdr" << 'EOF'
use std.str.intToStr
use custom.{Void, VoidVal, unwrapVoid}

def callImportedBare(f: Void -> Int, x: Void): Int = f(x)
def callImportedDouble(f: ((Void)) -> Int, x: Void): Int = f(x)
def callImportedNullary(f: () -> Int): Int = f()

def main() = {
    let a = callImportedBare((v) -> unwrapVoid(v), VoidVal(20));
    let b = callImportedDouble((v) -> unwrapVoid(v), VoidVal(21));
    let c = callImportedNullary(() -> 1);
    printLn(intToStr(a + b + c))
}
EOF
(cd "$TMP_DIR/void_shadow" && "$ABS_SIDRA" --src-root src --runtime "$ABS_RT" -o "$TMP_DIR/void_direct_import_bin$EXE_EXT" src/direct_import_void.sdr)
assert_eq "ml_cleanup_void_direct_import_shadow" "42" "$("$TMP_DIR/void_direct_import_bin$EXE_EXT")"

# Local root-module shadowing of `Void` makes bare `Void -> Int` 1-arg while `() -> Int` stays 0-arg
cat > "$TMP_DIR/void_root_shadow.sdr" << 'EOF'
use std.str.intToStr
data Void { LocalVoid(Int) }
def callLocal(f: Void -> Int, x: Void): Int = f(x)
def callNullary(f: () -> Int): Int = f()
def main() = {
    let a = callLocal((v) -> match v { LocalVoid(n) -> n }, LocalVoid(13));
    let b = callNullary(() -> 4);
    printLn(intToStr(a + b))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/void_root_shadow_bin$EXE_EXT" "$TMP_DIR/void_root_shadow.sdr"
assert_eq "ml_cleanup_void_root_shadow" "17" "$("$TMP_DIR/void_root_shadow_bin$EXE_EXT")"

# Negative arity checks for bare `Void -> Int`, explicit `(Void) -> Int`, and `CFnPtr`
cat > "$TMP_DIR/neg_void_bare_arity1.sdr" << 'EOF'
def call0(f: Void -> Int): Int = f()
def main(): Void = { let _ = call0((_u: Void) -> 7); () }
EOF
expect_check_err "neg_void_bare_rejects_1arg" "$TMP_DIR/neg_void_bare_arity1.sdr" "error\[type\]"

cat > "$TMP_DIR/neg_void_paren_arity0.sdr" << 'EOF'
def call1(f: (Void) -> Int): Int = f(())
def main(): Void = { let _ = call1(() -> 9); () }
EOF
expect_check_err "neg_void_paren_rejects_0arg" "$TMP_DIR/neg_void_paren_arity0.sdr" "error\[type\]"

cat > "$TMP_DIR/neg_void_double_paren_arity0.sdr" << 'EOF'
def call1Double(f: ((Void)) -> Int): Int = f(())
def main(): Void = { let _ = call1Double(() -> 9); () }
EOF
expect_check_err "neg_void_double_paren_rejects_0arg" "$TMP_DIR/neg_void_double_paren_arity0.sdr" "error\[type\]"

cat > "$TMP_DIR/neg_cfnptr_bare_void.sdr" << 'EOF'
use sys.ffi.fnPtrTyped
def oneVoidFn(_u: Void): Int = 9
def main(): Void = { let _p: CFnPtr (Void -> Int) = fnPtrTyped(oneVoidFn); () }
EOF
expect_check_err "neg_cfnptr_bare_void_arity" "$TMP_DIR/neg_cfnptr_bare_void.sdr" "error\[type\]"

cat > "$TMP_DIR/neg_cfnptr_paren_void.sdr" << 'EOF'
use sys.ffi.fnPtrTyped
def zeroFn(): Int = 7
def main(): Void = { let _p: CFnPtr ((Void) -> Int) = fnPtrTyped(zeroFn); () }
EOF
expect_check_err "neg_cfnptr_paren_void_arity" "$TMP_DIR/neg_cfnptr_paren_void.sdr" "error\[type\]"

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
# 5. `sidra fmt` trailing deriving (brace, multiline tuple, qualified) & unary `@` idempotency + re-parse
# ============================================================================
cat > "$TMP_DIR/derive_pkg/src/fmt_check.sdr" << 'EOF'
use mytag.tagStr

pub data Rec{
x:Int,
y:Int,
}:Eq,Ord

pub data OneLine{a:Int}:Eq

pub data MultiTuple(
Int,
String,
):Eq,mytag.Tag

pub data SingleTuple(Int):Eq,mytag.Tag

def readCell(c:Cell Int):Int= @c+1

def main():Void={ let _ = tagStr(SingleTuple(1)); () }
EOF
FMT1="$("$SIDRA_BIN" fmt --stdout "$TMP_DIR/derive_pkg/src/fmt_check.sdr")"
printf '%s\n' "$FMT1" > "$TMP_DIR/derive_pkg/src/fmt_check_2.sdr"
FMT2="$("$SIDRA_BIN" fmt --stdout "$TMP_DIR/derive_pkg/src/fmt_check_2.sdr")"
assert_eq "ml_cleanup_fmt_idempotent" "$FMT1" "$FMT2"
if ! printf '%s' "$FMT1" | grep -Fq '} : Eq, Ord' \
    || ! printf '%s' "$FMT1" | grep -Fq 'pub data OneLine { a: Int } : Eq' \
    || ! printf '%s' "$FMT1" | grep -Fq ') : Eq, mytag.Tag' \
    || ! printf '%s' "$FMT1" | grep -Fq 'pub data SingleTuple(Int) : Eq, mytag.Tag' \
    || ! printf '%s' "$FMT1" | grep -Fq '@c + 1'; then
    echo "FAIL [ml_cleanup_fmt_output]: unexpected formatted output:\n$FMT1" >&2
    exit 1
fi
(cd "$TMP_DIR/derive_pkg" && "$ABS_SIDRA" check --src-root src src/fmt_check_2.sdr >/dev/null)
PASS=$((PASS + 1))

# ============================================================================
# 6. `sidra doc` (text + `--json`) & `sidra guide` sync with KStar inline deriving
# ============================================================================
mkdir -p "$TMP_DIR/doc_derive_pkg/src"
cat > "$TMP_DIR/doc_derive_pkg/sidra.toml" << 'EOF'
name = "doc_derive_pkg"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TMP_DIR/doc_derive_pkg/src/inner.sdr" << 'EOF'
instance Eq (Int ->[m] Int) { def (==)(_, _) = true }
instance Eq (String -> Int / e) { def (==)(_, _) = true }

pub effect Flow a { def get(): a }

pub data CapInner m a { cv: a, ccb: Option (Int ->[m] Int) } : Eq
pub data EffInner e a { ev: a, ecb: Option (String -> Int / e) } : Eq
EOF
cat > "$TMP_DIR/doc_derive_pkg/src/main.sdr" << 'EOF'
use inner.{Flow, CapInner, EffInner}

pub data FlowBox a { cb: Option (String -> Int / Flow a) } : Eq
pub data CapOuter m a { cbox: CapInner m a } : Eq
pub data EffOuter e a { ebox: EffInner e a } : Eq
pub data Tagged tag a { val: a } : Eq
pub data PhantomOnly a { PhantomOnly } : Eq

def main(): Void = ()
EOF
(cd "$TMP_DIR/doc_derive_pkg" && "$ABS_SIDRA" check --no-cache >/dev/null)
DOC_TXT="$(cd "$TMP_DIR/doc_derive_pkg" && "$ABS_SIDRA" doc main)"
DOC_JSON="$(cd "$TMP_DIR/doc_derive_pkg" && "$ABS_SIDRA" doc --json --no-stdlib)"
for expected_sig in \
    "instance (Eq a) => Eq (FlowBox a)" \
    "instance (Eq a) => Eq (CapOuter m a)" \
    "instance (Eq a) => Eq (EffOuter e a)" \
    "instance (Eq a) => Eq (Tagged tag a)" \
    "instance Eq (PhantomOnly a)"
do
    if ! printf '%s\n' "$DOC_TXT" | grep -Fq "$expected_sig"; then
        echo "FAIL [ml_cleanup_doc_text_sig]: expected '$expected_sig' in sidra doc output, got:\n$DOC_TXT" >&2
        exit 1
    fi
    if ! printf '%s\n' "$DOC_JSON" | grep -Fq "$expected_sig"; then
        echo "FAIL [ml_cleanup_doc_json_sig]: expected '$expected_sig' in sidra doc --json output" >&2
        exit 1
    fi
done
if printf '%s\n%s\n' "$DOC_TXT" "$DOC_JSON" | grep -Eq "Eq m|Eq e|Eq tag"; then
    echo "FAIL [ml_cleanup_doc_no_nonstar_sig]: unexpected non-KStar/phantom constraint in doc output:\n$DOC_TXT" >&2
    exit 1
fi
PASS=$((PASS + 1))

# Private same-name collision in dependency must NEVER taint local `Box a` (text, JSON, HTML)
mkdir -p "$TMP_DIR/doc_coll_pkg/src" "$TMP_DIR/doc_coll_site"
cat > "$TMP_DIR/doc_coll_pkg/sidra.toml" << 'EOF'
name = "doc_coll_pkg"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TMP_DIR/doc_coll_pkg/src/inner.sdr" << 'EOF'
data Box e { cb: () -> Int / e }
pub def value(): Int = 42
EOF
cat > "$TMP_DIR/doc_coll_pkg/src/main.sdr" << 'EOF'
use inner.value
pub data Box a { val: a } : Eq
def main(): Void = { let b = Box { val: value() }; let _ = b == b; () }
EOF
(cd "$TMP_DIR/doc_coll_pkg" && "$ABS_SIDRA" check --no-cache >/dev/null)
COLL_TXT="$(cd "$TMP_DIR/doc_coll_pkg" && "$ABS_SIDRA" doc main)"
COLL_JSON="$(cd "$TMP_DIR/doc_coll_pkg" && "$ABS_SIDRA" doc --json --no-stdlib)"
(cd "$TMP_DIR/doc_coll_pkg" && "$ABS_SIDRA" doc --html --no-stdlib --out "$TMP_DIR/doc_coll_site" >/dev/null)
COLL_HTML="$(sed 's/<[^>]*>//g' "$TMP_DIR/doc_coll_site/modules/doc_coll_pkg.main.html")"
if ! printf '%s\n' "$COLL_TXT" | grep -Fq "instance (Eq a) => Eq (Box a)" \
    || ! printf '%s\n' "$COLL_JSON" | grep -Fq "instance (Eq a) => Eq (Box a)" \
    || ! printf '%s\n' "$COLL_HTML" | grep -Fq "instance (Eq a) =&gt; Eq (Box a)"; then
    echo "FAIL [ml_cleanup_doc_private_name_collision]: expected Eq a across text/JSON/HTML, got:\n$COLL_TXT" >&2
    exit 1
fi
PASS=$((PASS + 1))

# Module alias (`use inner as lib`), item alias (`CapInner as CI`), type-alias phantom,
# and absolute path invoked from outside the project root must all match Pass 4 (text, JSON, HTML)
mkdir -p "$TMP_DIR/doc_alias_pkg/src" "$TMP_DIR/doc_alias_site"
cat > "$TMP_DIR/doc_alias_pkg/sidra.toml" << 'EOF'
name = "doc_alias_pkg"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TMP_DIR/doc_alias_pkg/src/inner.sdr" << 'EOF'
instance Eq (Int ->[m] Int) { def (==)(_, _) = true }
instance Eq (String -> Int / e) { def (==)(_, _) = true }
pub data CapInner m a { cv: a, ccb: Option (Int ->[m] Int) } : Eq
pub data EffInner e a { ev: a, ecb: Option (String -> Int / e) } : Eq
EOF
cat > "$TMP_DIR/doc_alias_pkg/src/main.sdr" << 'EOF'
use inner as lib
use inner.{CapInner as CI, EffInner as EI}

pub type Ignore t = Int
pub data CapModAlias m a { cbox: lib.CapInner m a } : Eq
pub data EffModAlias e a { ebox: lib.EffInner e a } : Eq
pub data CapItemAlias m a { cbox: CI m a } : Eq
pub data EffItemAlias e a { ebox: EI e a } : Eq
pub data AliasPhantom tag a { ignored: Ignore tag, val: a } : Eq

def main(): Void = ()
EOF
(cd "$TMP_DIR/doc_alias_pkg" && "$ABS_SIDRA" check --no-cache >/dev/null)
ALIAS_TXT="$(cd "$TMP_DIR" && "$ABS_SIDRA" doc "$TMP_DIR/doc_alias_pkg/src/main.sdr")"
ALIAS_JSON="$(cd "$TMP_DIR/doc_alias_pkg" && "$ABS_SIDRA" doc --json --no-stdlib)"
(cd "$TMP_DIR/doc_alias_pkg" && "$ABS_SIDRA" doc --html --no-stdlib --out "$TMP_DIR/doc_alias_site" >/dev/null)
ALIAS_HTML="$(sed 's/<[^>]*>//g' "$TMP_DIR/doc_alias_site/modules/doc_alias_pkg.main.html")"
for expected_sig in \
    "instance (Eq a) => Eq (CapModAlias m a)" \
    "instance (Eq a) => Eq (EffModAlias e a)" \
    "instance (Eq a) => Eq (CapItemAlias m a)" \
    "instance (Eq a) => Eq (EffItemAlias e a)" \
    "instance (Eq a) => Eq (AliasPhantom tag a)"
do
    expected_html="$(printf '%s' "$expected_sig" | sed 's/=>/=\&gt;/g')"
    if ! printf '%s\n' "$ALIAS_TXT" | grep -Fq "$expected_sig" \
        || ! printf '%s\n' "$ALIAS_JSON" | grep -Fq "$expected_sig" \
        || ! printf '%s\n' "$ALIAS_HTML" | grep -Fq "$expected_html"; then
        echo "FAIL [ml_cleanup_doc_alias_sig]: expected '$expected_sig' in text/JSON/HTML, got:\n$ALIAS_TXT" >&2
        exit 1
    fi
done
if printf '%s\n%s\n%s\n' "$ALIAS_TXT" "$ALIAS_JSON" "$ALIAS_HTML" | grep -Eq "Eq m|Eq e|Eq tag"; then
    echo "FAIL [ml_cleanup_doc_alias_no_nonstar]: unexpected Eq m/e/tag in doc text/JSON/HTML:\n$ALIAS_TXT" >&2
    exit 1
fi
PASS=$((PASS + 1))

# 65-layer forward and reverse wrapper chains must still omit Eq e (no arbitrary iteration cap)
{
    printf 'instance Eq (String -> Int / e) { def (==)(_, _) = true }\n'
    i=65
    while [ "$i" -ge 1 ]; do
        prev=$((i - 1))
        printf 'pub data W%d e a { inner: W%d e a } : Eq\n' "$i" "$prev"
        i=$((i - 1))
    done
    printf 'pub data W0 e a { v: a, cb: Option (String -> Int / e) } : Eq\n'
    printf 'def main(): Void = ()\n'
} > "$TMP_DIR/doc_chain65.sdr"
CHAIN65_TXT="$("$SIDRA_BIN" doc "$TMP_DIR/doc_chain65.sdr")"
if ! printf '%s\n' "$CHAIN65_TXT" | grep -Fq "instance (Eq a) => Eq (W65 e a)" || printf '%s\n' "$CHAIN65_TXT" | grep -Fq "Eq e"; then
    echo "FAIL [ml_cleanup_doc_chain65]: expected W65 (reverse decl order) to emit only Eq a without Eq e" >&2
    exit 1
fi
PASS=$((PASS + 1))

# Cross-package `sidra doc dep.lib` from caller `app` must resolve `dep`'s imports inside `dep`
# (even when `app` has an unimported `inner.sdr` with a conflicting type alias) across text/JSON/HTML
mkdir -p "$TMP_DIR/doc_xpkg/dep/src" "$TMP_DIR/doc_xpkg/app/src" "$TMP_DIR/doc_xpkg_site"
cat > "$TMP_DIR/doc_xpkg/dep/sidra.toml" << 'EOF'
name = "dep"
version = "0.1.0"
entry = "src/lib.sdr"
EOF
cat > "$TMP_DIR/doc_xpkg/dep/src/inner.sdr" << 'EOF'
pub type Field t = t
EOF
cat > "$TMP_DIR/doc_xpkg/dep/src/lib.sdr" << 'EOF'
use inner.Field
pub data Box a { val: Field a } : Eq
pub def value(): Int = 1
EOF
cat > "$TMP_DIR/doc_xpkg/app/sidra.toml" << 'EOF'
name = "app"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
dep = { path = "../dep" }
EOF
cat > "$TMP_DIR/doc_xpkg/app/src/inner.sdr" << 'EOF'
pub type Field t = Int
EOF
cat > "$TMP_DIR/doc_xpkg/app/src/main.sdr" << 'EOF'
use dep.lib.value
def main(): Void = { let _ = value(); () }
EOF
(cd "$TMP_DIR/doc_xpkg/app" && "$ABS_SIDRA" check --no-cache >/dev/null)
XPKG_TXT="$(cd "$TMP_DIR/doc_xpkg/app" && "$ABS_SIDRA" doc dep.lib)"
XPKG_JSON="$(cd "$TMP_DIR/doc_xpkg/app" && "$ABS_SIDRA" doc --json --no-stdlib dep.lib)"
(cd "$TMP_DIR/doc_xpkg/app" && "$ABS_SIDRA" doc --html --no-stdlib --out "$TMP_DIR/doc_xpkg_site" dep.lib >/dev/null)
XPKG_HTML="$(sed 's/<[^>]*>//g' "$TMP_DIR/doc_xpkg_site/modules/dep.lib.html")"
XPKG_ABS="$(cd "$TMP_DIR/doc_xpkg/app" && "$ABS_SIDRA" doc "$TMP_DIR/doc_xpkg/dep/src/lib.sdr")"
XPKG_DEP="$(cd "$TMP_DIR/doc_xpkg/dep" && "$ABS_SIDRA" doc lib)"
if ! printf '%s\n' "$XPKG_TXT" | grep -Fq "instance (Eq a) => Eq (Box a)" \
    || ! printf '%s\n' "$XPKG_JSON" | grep -Fq "instance (Eq a) => Eq (Box a)" \
    || ! printf '%s\n' "$XPKG_HTML" | grep -Fq "instance (Eq a) =&gt; Eq (Box a)" \
    || ! printf '%s\n' "$XPKG_ABS" | grep -Fq "instance (Eq a) => Eq (Box a)" \
    || ! printf '%s\n' "$XPKG_DEP" | grep -Fq "instance (Eq a) => Eq (Box a)"; then
    echo "FAIL [ml_cleanup_doc_cross_pkg_dep]: expected Eq a for dep.lib across named/JSON/HTML/abs/in-dep, got:\n$XPKG_TXT" >&2
    exit 1
fi
PASS=$((PASS + 1))

# Also verify single-file `sidra doc` & `sidra doc --json` on FlowBox + CapOuter + EffOuter
cat > "$TMP_DIR/doc_single.sdr" << 'EOF'
instance Eq (Int ->[m] Int) { def (==)(_, _) = true }
instance Eq (String -> Int / e) { def (==)(_, _) = true }
pub effect Flow a { def get(): a }
pub data FlowBox a { cb: Option (String -> Int / Flow a) } : Eq
pub data CapInner m a { cv: a, ccb: Option (Int ->[m] Int) } : Eq
pub data CapOuter m a { cbox: CapInner m a } : Eq
pub data EffInner e a { ev: a, ecb: Option (String -> Int / e) } : Eq
pub data EffOuter e a { ebox: EffInner e a } : Eq
def main(): Void = ()
EOF
SINGLE_DOC_TXT="$("$SIDRA_BIN" doc "$TMP_DIR/doc_single.sdr")"
SINGLE_DOC_JSON="$("$SIDRA_BIN" doc --json --no-stdlib "$TMP_DIR/doc_single.sdr")"
for expected_sig in \
    "instance (Eq a) => Eq (FlowBox a)" \
    "instance (Eq a) => Eq (CapOuter m a)" \
    "instance (Eq a) => Eq (EffOuter e a)"
do
    if ! printf '%s\n' "$SINGLE_DOC_TXT" | grep -Fq "$expected_sig" || ! printf '%s\n' "$SINGLE_DOC_JSON" | grep -Fq "$expected_sig"; then
        echo "FAIL [ml_cleanup_single_doc_sig]: expected '$expected_sig' in single-file doc/json, got:\n$SINGLE_DOC_TXT" >&2
        exit 1
    fi
done
PASS=$((PASS + 1))

# Verify `sidra guide` bundle matches updated KStar inline deriving wording
GUIDE_OUT="$("$SIDRA_BIN" guide)"
if printf '%s\n' "$GUIDE_OUT" | grep -Fq "preserve HKT applications"; then
    echo "FAIL [ml_cleanup_guide_stale]: sidra guide still mentions stale HKT application deriving" >&2
    exit 1
fi
if ! printf '%s\n' "$GUIDE_OUT" | grep -Fq "For a higher-kinded premise, write an explicit instance"; then
    echo "FAIL [ml_cleanup_guide_sync]: sidra guide missing updated inline deriving guidance" >&2
    exit 1
fi
PASS=$((PASS + 1))

echo "PASS [ml_syntax_cleanup]: $PASS checks passed"

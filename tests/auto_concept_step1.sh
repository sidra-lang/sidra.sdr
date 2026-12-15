#!/bin/sh
# End-to-end regression suite for Sidra `auto concept` + `Cap(c, T)` Step 1
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
case "$SIDRA_BIN" in
    /*) ;;
    *) SIDRA_BIN="$PWD/$SIDRA_BIN" ;;
esac
case "$SIDRA_RUNTIME" in
    /*) ;;
    *) SIDRA_RUNTIME="$PWD/$SIDRA_RUNTIME" ;;
esac
EXE_EXT="${EXE_EXT:-}"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_auto_concept_step1.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

PASS=0

assert_eq() {
    local name="$1"
    local expected="$2"
    local actual="$3"
    if [ "$expected" != "$actual" ]; then
        echo "FAIL [$name]: expected '$expected', got '$actual'" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
}

assert_check_ok() {
    local name="$1"
    local file="$2"
    if ! "$SIDRA_BIN" check --no-project --no-cache "$file" >/dev/null 2>&1; then
        echo "FAIL [$name]: expected check to succeed for $file" >&2
        "$SIDRA_BIN" check --no-project --no-cache "$file" >&2 || true
        exit 1
    fi
    PASS=$((PASS + 1))
}

assert_check_err() {
    local name="$1"
    local file="$2"
    local expected="$3"
    set +e
    local out
    out="$("$SIDRA_BIN" check --no-project --no-cache "$file" 2>&1)"
    local rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [$name]: expected check to fail, got OK" >&2
        exit 1
    fi
    if ! printf '%s\n' "$out" | grep -q "$expected"; then
        echo "FAIL [$name]: expected error matching '$expected', got:" >&2
        printf '%s\n' "$out" >&2
        exit 1
    fi
    if printf '%s\n' "$out" | grep -q "at byte "; then
        echo "FAIL [$name]: raw 'at byte N' leaked in diagnostic:" >&2
        printf '%s\n' "$out" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
}

# 1. Core positive E2E: custom auto concepts (Pod, NoTx), superclass implication,
#    coinductive recursive + mutually recursive ADTs, positive override,
#    ->[P], ->[P1, P2], ->[c], expression lambda `x -> [x, 1]`, native run.
cat > "$TMP_DIR/positive_e2e.sdr" << 'EOF'
use std.str.intToStr
use std.conc.{spawn, await}

pub auto concept Pod a {}
instance !Pod String
instance !Pod (List a)

auto concept Base a {}
auto concept (Base a) => Derived a {}

data Vec2 { x: Int, y: Int }
data Tree a { Leaf(a), Node(Tree a, Tree a) }
data Even a { EvenNil, EvenCons(a, Odd a) }
data Odd a { OddCons(a, Even a) }

data OpaqueHandle a { raw: a }
instance Pod (OpaqueHandle a)

data TxHandle { id: Int }
auto concept NoTx a {}
instance !NoTx TxHandle

def (NoTx r) => withTx(f: TxHandle -> r): r = f(TxHandle { id: 42 })

def (Pod a) => podTag(x: a): Int = 1
def (Base a) => needBase(x: a): Int = 1
def (Derived a) => useDerivedAsBase(x: a): Int = needBase(x)

def runPodFn(f: Int ->[Pod] Int, x: Int): Int = f(x)
def runSendFn(f: Int ->[Send, NoScoped] Int, x: Int): Int = f(x)
def (Pod c) => runPolyCap(f: Int ->[c] Int, x: Int): Int = f(x)

def gConst: Int = 7
def readConst(): Int = gConst

def main(): Void = {
    let p1 = podTag(Vec2 { x: 1, y: 2 });
    let t = Node(Leaf(10), Node(Leaf(20), Leaf(30)));
    let p2 = podTag(t);
    let e = EvenCons(1, OddCons(2, EvenNil));
    let p3 = podTag(e);
    let p4 = podTag(OpaqueHandle { raw: "bypassed-by-override" });
    let p5 = useDerivedAsBase(Vec2 { x: 3, y: 4 });
    let txRes = withTx(tx -> tx.id + 1);
    let txClosure = withTx(tx -> {
        let snap = tx.id;
        (k: Int) -> snap + k
    });
    let k = 5;
    let r1 = runPodFn(n -> n + k + readConst(), 10);
    let r2 = runSendFn(n -> n * 2, 11);
    let r3 = runPolyCap(n -> n + k, 20);
    let mkList = x -> [x, x + 1];
    let xs = mkList(3);
    let listSum = match xs {
        Cons(a, Cons(b, Nil)) -> a + b,
        _ -> 0,
    };
    let task = spawn(() -> readConst() + k);
    let spRes = await(task);
    printLn(
        intToStr(p1 + p2 + p3 + p4 + p5) + "|"
        + intToStr(txRes) + "|"
        + intToStr(txClosure(8)) + "|"
        + intToStr(r1) + "|"
        + intToStr(r2) + "|"
        + intToStr(r3) + "|"
        + intToStr(listSum) + "|"
        + intToStr(spRes)
    )
}
EOF
"$SIDRA_BIN" --dev --no-project --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/positive_e2e.sdr" -o "$TMP_DIR/positive_e2e$EXE_EXT"
assert_eq "auto_concept_positive_e2e_run" "5|43|50|22|22|25|7|12" "$("$TMP_DIR/positive_e2e$EXE_EXT")"

# 2. Custom auto concept negative cases: Pod field rejection, coinductive recursive ADT rejection,
#    superclass violation, NoTx handle escape & closure-capture escape.
cat > "$TMP_DIR/neg_pod_field.sdr" << 'EOF'
auto concept Pod a {}
instance !Pod String
data Row { id: Int, name: String }
def (Pod a) => requirePod(x: a): Int = 1
def main(): Void = { let _ = requirePod(Row { id: 1, name: "a" }); () }
EOF
assert_check_err "neg_pod_field" "$TMP_DIR/neg_pod_field.sdr" "does not satisfy auto concept 'Pod'"

cat > "$TMP_DIR/neg_pod_rec_adt.sdr" << 'EOF'
auto concept Pod a {}
instance !Pod String
data Even a { EvenNil, EvenCons(a, Odd a) }
data Odd a { OddCons(a, Even a) }
def (Pod a) => requirePod(x: a): Int = 1
def main(): Void = { let _ = requirePod(EvenCons("x", OddCons("y", EvenNil))); () }
EOF
assert_check_err "neg_pod_rec_adt" "$TMP_DIR/neg_pod_rec_adt.sdr" "does not satisfy auto concept 'Pod'"

cat > "$TMP_DIR/neg_super_violation.sdr" << 'EOF'
auto concept Base a {}
auto concept (Base a) => Derived a {}
data Bad { v: Int }
instance !Base Bad
def (Derived a) => needDerived(x: a): Int = 1
def main(): Void = { let _ = needDerived(Bad { v: 1 }); () }
EOF
assert_check_err "neg_super_violation" "$TMP_DIR/neg_super_violation.sdr" "violates superclass 'Base'"

cat > "$TMP_DIR/neg_notx_escape_val.sdr" << 'EOF'
data TxHandle { id: Int }
auto concept NoTx a {}
instance !NoTx TxHandle
def (NoTx r) => withTx(f: TxHandle -> r): r = f(TxHandle { id: 1 })
def main(): Void = { let _ = withTx(tx -> tx); () }
EOF
assert_check_err "neg_notx_escape_val" "$TMP_DIR/neg_notx_escape_val.sdr" "does not satisfy auto concept 'NoTx'"

cat > "$TMP_DIR/neg_notx_escape_closure.sdr" << 'EOF'
data TxHandle { id: Int }
auto concept NoTx a {}
instance !NoTx TxHandle
def (NoTx r) => withTx(f: TxHandle -> r): r = f(TxHandle { id: 1 })
def main(): Void = { let _ = withTx(tx -> (k: Int) -> tx.id + k); () }
EOF
assert_check_err "neg_notx_escape_closure" "$TMP_DIR/neg_notx_escape_closure.sdr" "does not satisfy auto concept 'NoTx'"

# 3. Closure capture ->[Pod] & depth-0 global capture (direct, transitive, forward, concept instance)
cat > "$TMP_DIR/neg_closure_pod_local.sdr" << 'EOF'
auto concept Pod a {}
instance !Pod String
def runPod(f: Int ->[Pod] Int): Int = f(1)
def main(): Void = {
    let s = "non-pod";
    let _ = runPod(n -> if (s == "") n else n + 1);
    ()
}
EOF
assert_check_err "neg_closure_pod_local" "$TMP_DIR/neg_closure_pod_local.sdr" "does not satisfy auto concept 'Pod'"

cat > "$TMP_DIR/neg_closure_pod_global_transitive.sdr" << 'EOF'
auto concept Pod a {}
instance !Pod String
def gLabel: String = "global-str"
def readLabel(): String = gLabel
def runPod(f: Int ->[Pod] Int): Int = f(1)
def main(): Void = {
    let _ = runPod(n -> if (readLabel() == "") n else n + 1);
    ()
}
EOF
assert_check_err "neg_closure_pod_global_transitive" "$TMP_DIR/neg_closure_pod_global_transitive.sdr" "does not satisfy auto concept 'Pod'"

cat > "$TMP_DIR/neg_closure_send_global_forward.sdr" << 'EOF'
def runSend(f: () ->[Send] Int): Int = f()
def early(): Int = runSend(() -> readLater())
def gCell: Cell Int = cell 9
def readLater(): Int = @gCell
def main(): Void = { let _ = early(); () }
EOF
assert_check_err "neg_closure_send_global_forward" "$TMP_DIR/neg_closure_send_global_forward.sdr" "No instance of 'Send'"

cat > "$TMP_DIR/neg_closure_poly_cap.sdr" << 'EOF'
auto concept Pod a {}
instance !Pod String
def (Pod c) => runPolyCap(f: Int ->[c] Int, x: Int): Int = f(x)
def main(): Void = {
    let s = "bad";
    let _ = runPolyCap(n -> if (s == "") n else n + 1, 2);
    ()
}
EOF
assert_check_err "neg_closure_poly_cap" "$TMP_DIR/neg_closure_poly_cap.sdr" "does not satisfy auto concept 'Pod'"

# 4. `pub opaque data` SemVer encapsulation across modules + explicit opt-in + same-module + prelude Send
mkdir -p "$TMP_DIR/opaque_proj/src"
cat > "$TMP_DIR/opaque_proj/sidra.toml" << 'EOF'
name = "opaque_proj"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TMP_DIR/opaque_proj/src/secret.sdr" << 'EOF'
pub auto concept SameModAuto a {}
pub opaque data Secret { x: Int }
pub opaque data OptInSecret { x: Int }
pub def mkSecret(): Secret = Secret { x: 7 }
pub def mkOptIn(): OptInSecret = OptInSecret { x: 9 }
pub def (SameModAuto a) => checkSameMod(v: a): Int = 1
pub def verifySameMod(): Int = checkSameMod(mkSecret())
EOF
cat > "$TMP_DIR/opaque_proj/src/user_pod.sdr" << 'EOF'
use secret.OptInSecret
pub auto concept Pod a {}
instance Pod OptInSecret
pub def (Pod a) => checkPod(v: a): Int = 1
EOF
cat > "$TMP_DIR/opaque_proj/src/main.sdr" << 'EOF'
use secret.{mkSecret, mkOptIn, verifySameMod}
use user_pod.checkPod
def (Send a) => checkSend(v: a): Int = 1
def main(): Void = {
    let _ = verifySameMod();
    let _ = checkPod(mkOptIn());
    let _ = checkSend(mkSecret());
    ()
}
EOF
(cd "$TMP_DIR/opaque_proj" && "$SIDRA_BIN" check --no-cache >/dev/null)
PASS=$((PASS + 1))

# Cross-module user `auto concept Pod` must NOT penetrate `pub opaque data Secret`
cat > "$TMP_DIR/opaque_proj/src/main.sdr" << 'EOF'
use secret.mkSecret
use user_pod.checkPod
def main(): Void = {
    let _ = checkPod(mkSecret());
    ()
}
EOF
set +e
OPAQUE_ERR="$(cd "$TMP_DIR/opaque_proj" && "$SIDRA_BIN" check --no-cache 2>&1)"
OPAQUE_RC=$?
set -e
if [ "$OPAQUE_RC" -eq 0 ] || ! printf '%s\n' "$OPAQUE_ERR" | grep -q "Opaque type 'secret.Secret' does not automatically implement auto concept 'user_pod.Pod'"; then
    echo "FAIL [opaque_cross_module_auto]: expected opaque auto-concept rejection, rc=$OPAQUE_RC out=$OPAQUE_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

# 5. Cross-package orphan rule on foreign `auto concept` (positive & negative) and `Send`
mkdir -p "$TMP_DIR/orphan_dep/src" "$TMP_DIR/orphan_app/src"
cat > "$TMP_DIR/orphan_dep/sidra.toml" << 'EOF'
name = "orphdep"
version = "0.1.0"
EOF
cat > "$TMP_DIR/orphan_dep/src/lib.sdr" << 'EOF'
pub auto concept ForeignAuto a {}
pub data ForeignType { v: Int }
EOF
cat > "$TMP_DIR/orphan_app/sidra.toml" << 'EOF'
name = "orphan_app"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
orphdep = { path = "../orphan_dep" }
EOF

cat > "$TMP_DIR/orphan_app/src/main.sdr" << 'EOF'
use orphdep.lib.{ForeignAuto, ForeignType}
instance ForeignAuto ForeignType
def main(): Void = ()
EOF
set +e
ORPH_POS_ERR="$(cd "$TMP_DIR/orphan_app" && "$SIDRA_BIN" check --no-cache 2>&1)"
ORPH_POS_RC=$?
set -e
if [ "$ORPH_POS_RC" -eq 0 ] || ! printf '%s\n' "$ORPH_POS_ERR" | grep -q "Orphan instance"; then
    echo "FAIL [orphan_foreign_auto_pos]: expected Orphan instance error, rc=$ORPH_POS_RC out=$ORPH_POS_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/orphan_app/src/main.sdr" << 'EOF'
use orphdep.lib.{ForeignAuto, ForeignType}
instance !ForeignAuto ForeignType
def main(): Void = ()
EOF
set +e
ORPH_NEG_ERR="$(cd "$TMP_DIR/orphan_app" && "$SIDRA_BIN" check --no-cache 2>&1)"
ORPH_NEG_RC=$?
set -e
if [ "$ORPH_NEG_RC" -eq 0 ] || ! printf '%s\n' "$ORPH_NEG_ERR" | grep -q "Orphan instance"; then
    echo "FAIL [orphan_foreign_auto_neg]: expected Orphan instance error, rc=$ORPH_NEG_RC out=$ORPH_NEG_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/orphan_app/src/main.sdr" << 'EOF'
instance Send (Cell Int)
def main(): Void = ()
EOF
set +e
ORPH_SEND_ERR="$(cd "$TMP_DIR/orphan_app" && "$SIDRA_BIN" check --no-cache 2>&1)"
ORPH_SEND_RC=$?
set -e
if [ "$ORPH_SEND_RC" -eq 0 ] || ! printf '%s\n' "$ORPH_SEND_ERR" | grep -q "Orphan instance"; then
    echo "FAIL [orphan_send_cell]: expected Orphan instance error, rc=$ORPH_SEND_RC out=$ORPH_SEND_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

# Owning the type allows implementing foreign auto concept in root app
cat > "$TMP_DIR/orphan_app/src/main.sdr" << 'EOF'
use orphdep.lib.ForeignAuto
data LocalType { v: Int }
instance !ForeignAuto LocalType
def main(): Void = ()
EOF
(cd "$TMP_DIR/orphan_app" && "$SIDRA_BIN" check --no-cache >/dev/null)
PASS=$((PASS + 1))

# 6. Negative syntax / coherence / validation diagnostics
cat > "$TMP_DIR/err_conflict_pos_neg.sdr" << 'EOF'
auto concept Pod a {}
data Box { x: Int }
instance Pod Box
instance !Pod Box
def main(): Void = ()
EOF
assert_check_err "err_conflict_pos_neg" "$TMP_DIR/err_conflict_pos_neg.sdr" "Conflicting positive and negative instance"

cat > "$TMP_DIR/err_auto_methods.sdr" << 'EOF'
auto concept BadAuto a {
    def foo(x: a): Int
}
def main(): Void = ()
EOF
assert_check_err "err_auto_methods" "$TMP_DIR/err_auto_methods.sdr" "cannot declare methods"

cat > "$TMP_DIR/err_auto_arity.sdr" << 'EOF'
auto concept BadArity a b {}
def main(): Void = ()
EOF
assert_check_err "err_auto_arity" "$TMP_DIR/err_auto_arity.sdr" "exactly one type parameter"

cat > "$TMP_DIR/err_auto_fundep.sdr" << 'EOF'
auto concept BadFd a | a -> a {}
def main(): Void = ()
EOF
assert_check_err "err_auto_fundep" "$TMP_DIR/err_auto_fundep.sdr" "cannot declare functional dependencies"

cat > "$TMP_DIR/err_auto_non_auto_super.sdr" << 'EOF'
concept Regular a { def r(x: a): Int }
auto concept (Regular a) => BadSuper a {}
def main(): Void = ()
EOF
assert_check_err "err_auto_non_auto_super" "$TMP_DIR/err_auto_non_auto_super.sdr" "must also be an auto concept"

cat > "$TMP_DIR/err_neg_non_auto.sdr" << 'EOF'
concept Regular a { def r(x: a): Int }
data Box { x: Int }
instance !Regular Box
def main(): Void = ()
EOF
assert_check_err "err_neg_non_auto" "$TMP_DIR/err_neg_non_auto.sdr" "only allowed for auto concepts"

cat > "$TMP_DIR/err_neg_constrained.sdr" << 'EOF'
auto concept Pod a {}
data Box a { x: a }
instance (Pod a) => !Pod (Box a)
def main(): Void = ()
EOF
assert_check_err "err_neg_constrained" "$TMP_DIR/err_neg_constrained.sdr" "cannot have constraints"

cat > "$TMP_DIR/err_arrow_empty_cap.sdr" << 'EOF'
def f(g: Int ->[] Int): Int = g(1)
def main(): Void = ()
EOF
assert_check_err "err_arrow_empty_cap" "$TMP_DIR/err_arrow_empty_cap.sdr" "cannot be empty"

cat > "$TMP_DIR/err_arrow_mixed_cap.sdr" << 'EOF'
def f(g: Int ->[c, Send] Int): Int = g(1)
def main(): Void = ()
EOF
assert_check_err "err_arrow_mixed_cap" "$TMP_DIR/err_arrow_mixed_cap.sdr" "must be either a single capability variable"

# 7. `sidra fmt` idempotency and `sidra doc` rendering
cat > "$TMP_DIR/fmt_sample.sdr" << 'EOF'
/// Plain old data marker.
pub auto concept Pod a {}

/// Derived marker.
pub auto concept (Pod a) => DeepPod a {}

instance !Pod String

pub def applyPod(f: Int ->[Pod] Int, x: Int): Int = f(x)

pub def applyBoth(f: Int ->[Send, NoScoped] Int, x: Int): Int = f(x)

pub def (Pod c) => applyPoly(f: Int ->[c] Int, x: Int): Int = f(x)

pub def mkPairList(x: Int): List Int = {
    let mk = y -> [y, y + 1];
    mk(x)
}
EOF
"$SIDRA_BIN" fmt --stdout "$TMP_DIR/fmt_sample.sdr" > "$TMP_DIR/fmt1.sdr"
"$SIDRA_BIN" fmt --stdout "$TMP_DIR/fmt1.sdr" > "$TMP_DIR/fmt2.sdr"
diff -u "$TMP_DIR/fmt1.sdr" "$TMP_DIR/fmt2.sdr"
if ! grep -q "pub auto concept Pod a {}" "$TMP_DIR/fmt1.sdr"; then
    echo "FAIL [fmt_auto_concept]: missing 'pub auto concept Pod a {}'" >&2
    exit 1
fi
if ! grep -q "instance !Pod String" "$TMP_DIR/fmt1.sdr"; then
    echo "FAIL [fmt_neg_instance]: missing 'instance !Pod String'" >&2
    exit 1
fi
if ! grep -q "Int ->\[Send, NoScoped\] Int" "$TMP_DIR/fmt1.sdr"; then
    echo "FAIL [fmt_arrow_caps]: missing 'Int ->[Send, NoScoped] Int'" >&2
    exit 1
fi
if ! grep -q "y -> \[y, y + 1\]" "$TMP_DIR/fmt1.sdr"; then
    echo "FAIL [fmt_lambda_list_space]: lambda returning list lost space after '->'" >&2
    exit 1
fi
assert_check_ok "fmt_sample_checks_after_fmt" "$TMP_DIR/fmt1.sdr"

DOC_OUT="$("$SIDRA_BIN" doc "$TMP_DIR/fmt_sample.sdr" 2>&1)"
if ! printf '%s\n' "$DOC_OUT" | grep -q "auto concept Pod"; then
    echo "FAIL [doc_auto_concept]: expected 'auto concept Pod' in sidra doc output, got: $DOC_OUT" >&2
    exit 1
fi
PASS=$((PASS + 1))

# 8. Ecosystem regressions: HKT Functor on ModeAdt + NoScoped/ScopedPtr/Send,
#    plain `() -> Bool` param passed to `spawn`, and FunDep `Add` on ModeAdt.
cat > "$TMP_DIR/eco_hkt_mode_adt_ok.sdr" << 'EOF'
concept Functor f {
    def fmap(x: f a, g: a -> b): f b
}
data Widget a { Widget { run: () -> a } }
instance Functor Widget {
    def fmap(w: Widget a, g: a -> b): Widget b = Widget { run: () -> g((w.run)()) }
}
def main(): Void = {
    let w: Widget Int = Widget { run: () -> 1 };
    let mapped = fmap(w, x -> x + 1);
    let slot = cell mapped;
    let _ = ((@slot).run)();
    ()
}
EOF
assert_check_ok "eco_hkt_mode_adt_noscoped_ok" "$TMP_DIR/eco_hkt_mode_adt_ok.sdr"

cat > "$TMP_DIR/eco_hkt_mode_adt_scoped_bad.sdr" << 'EOF'
use sys.ffi.{withStack, readI64Le}
concept Functor f {
    def fmap(x: f a, g: a -> b): f b
}
data Widget a { Widget { run: () -> a } }
instance Functor Widget {
    def fmap(w: Widget a, g: a -> b): Widget b = Widget { run: () -> g((w.run)()) }
}
def main(): Void =
    withStack(8, sp -> {
        let w = Widget { run: () -> readI64Le(sp, 0) };
        let _ = fmap(w, x -> x + 1);
        ()
    })
EOF
assert_check_err "eco_hkt_mode_adt_scoped_bad" "$TMP_DIR/eco_hkt_mode_adt_scoped_bad.sdr" "NoScoped"

cat > "$TMP_DIR/eco_hkt_mode_adt_send_bad.sdr" << 'EOF'
use std.conc.{spawn, await}
concept Functor f {
    def fmap(x: f a, g: a -> b): f b
}
data Widget a { Widget { run: () -> a } }
instance Functor Widget {
    def fmap(w: Widget a, g: a -> b): Widget b = Widget { run: () -> g((w.run)()) }
}
def main(): Void = {
    let w: Widget Int = Widget { run: () -> 1 };
    let mapped = fmap(w, x -> x + 1);
    let t = spawn(() -> (mapped.run)());
    let _ = await(t);
    ()
}
EOF
assert_check_err "eco_hkt_mode_adt_send_bad" "$TMP_DIR/eco_hkt_mode_adt_send_bad.sdr" "does not satisfy 'Send'"

cat > "$TMP_DIR/eco_plain_cb_spawn_ok.sdr" << 'EOF'
use std.conc.{spawn, await}
pub def runWorker(isStopping: () -> Bool): Int = {
    let t = spawn(() -> if (isStopping()) 1 else 0);
    await(t)
}
def main(): Void = {
    let _ = runWorker(() -> true);
    ()
}
EOF
assert_check_ok "eco_plain_cb_spawn_ok" "$TMP_DIR/eco_plain_cb_spawn_ok.sdr"

cat > "$TMP_DIR/eco_plain_cb_spawn_bad.sdr" << 'EOF'
use std.conc.{spawn, await}
pub def runWorker(isStopping: () -> Bool): Int = {
    let t = spawn(() -> if (isStopping()) 1 else 0);
    await(t)
}
def main(): Void = {
    let c = cell true;
    let _ = runWorker(() -> @c);
    ()
}
EOF
assert_check_err "eco_plain_cb_spawn_bad" "$TMP_DIR/eco_plain_cb_spawn_bad.sdr" "No instance of 'Send'"

cat > "$TMP_DIR/eco_explicit_cap_missing_send_bad.sdr" << 'EOF'
use std.conc.{spawn, await}
pub def (NoScoped c) => runWorker(isStopping: () ->[c] Bool): Int = {
    let t = spawn(() -> if (isStopping()) 1 else 0);
    await(t)
}
def main(): Void = ()
EOF
assert_check_err "eco_explicit_cap_missing_send_bad" "$TMP_DIR/eco_explicit_cap_missing_send_bad.sdr" "Unsatisfied constraint 'Send'"

cat > "$TMP_DIR/eco_fundep_mode_adt_add.sdr" << 'EOF'
data Tensor { val: Int, bwd: () -> Int }
instance Add Tensor Tensor Tensor {
    def (+)(a: Tensor, b: Tensor): Tensor = Tensor { val: a.val + b.val, bwd: () -> (a.bwd)() + (b.bwd)() }
}
def mk(x: Int): Tensor = Tensor { val: x, bwd: () -> x }
def main(): Void = {
    let loss = (n: Int) -> {
        let a = mk(n);
        let b = mk(n + 1);
        a + b
    };
    let r = loss(5);
    let _ = r.val;
    ()
}
EOF
assert_check_ok "eco_fundep_mode_adt_add" "$TMP_DIR/eco_fundep_mode_adt_add.sdr"

echo "PASS [auto_concept_step1]: all $PASS checks passed (auto concept, coinductive ADTs, superclasses, pos/neg overrides, opaque SemVer, ->[P]/[c], depth-0 globals, orphan/coherence/syntax diags, fmt, doc & ecosystem regressions)"

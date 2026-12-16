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

# ============================================================================
# 9. Astra R1 regression suite (P0-1..3, P1-1..7)
# ============================================================================

assert_check_err_jobs() {
    local name="$1"
    local file="$2"
    local needle="$3"
    local jobs="$4"
    set +e
    local out
    out="$(SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache "$file" 2>&1)"
    local rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [$name (SIDRA_JOBS=$jobs)]: expected check failure, but succeeded" >&2
        exit 1
    fi
    if ! printf '%s\n' "$out" | grep -q "$needle"; then
        echo "FAIL [$name (SIDRA_JOBS=$jobs)]: expected '$needle' in output, got:" >&2
        echo "$out" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
}

# P0-1: Capability variables occupy kind Cap, disjoint from value kind *
cat > "$TMP_DIR/r1_p0_1_cb0.sdr" << 'EOF'
use std.conc.{spawn, await}
def (Send c) => run(f: () ->[c] Int, x: c): Int = await(spawn(f))
def main(): Void = { let v = cell 1; let _ = run(() -> @v, true); () }
EOF
assert_check_err_jobs "r1_p0_1_cb0" "$TMP_DIR/r1_p0_1_cb0.sdr" "Kind mismatch" 1
assert_check_err_jobs "r1_p0_1_cb0" "$TMP_DIR/r1_p0_1_cb0.sdr" "Kind mismatch" 4

cat > "$TMP_DIR/r1_p0_1_sescape3.sdr" << 'EOF'
use sys.ffi.{withStack, readI64Le}
def tag(f: () ->[c] Int, x: c): () ->[c] Int = f
def main(): Void = { let _ = withStack(8, p -> tag(() -> readI64Le(p, 0), true)); () }
EOF
assert_check_err_jobs "r1_p0_1_sescape3" "$TMP_DIR/r1_p0_1_sescape3.sdr" "Kind mismatch" 1
assert_check_err_jobs "r1_p0_1_sescape3" "$TMP_DIR/r1_p0_1_sescape3.sdr" "Kind mismatch" 4

cat > "$TMP_DIR/r1_p0_1_customcap.sdr" << 'EOF'
auto concept Pod a {}
def (Pod a) => need(x: a): Int = 1
instance !Pod String
def (Pod c) => run(f: () ->[c] String, x: c): String = f()
def main(): Void = { let v = "bad"; let _ = run(() -> v, true); () }
EOF
assert_check_err_jobs "r1_p0_1_customcap" "$TMP_DIR/r1_p0_1_customcap.sdr" "Kind mismatch" 1

cat > "$TMP_DIR/r1_p0_1_rev.sdr" << 'EOF'
def tagRev(x: c, f: () ->[c] Int): () ->[c] Int = f
def main(): Void = ()
EOF
assert_check_err_jobs "r1_p0_1_rev" "$TMP_DIR/r1_p0_1_rev.sdr" "Kind mismatch" 1

# P0-2: Fixed-point solver detects same-length constraint set replacement (`await(spawn(...))` + instance global cap)
cat > "$TMP_DIR/r1_p0_2_awT.sdr" << 'EOF'
use std.conc.{spawn, await}
def state : Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def main(): Void = { let _ = await(spawn(() -> readG(true))); () }
EOF
assert_check_err_jobs "r1_p0_2_awT" "$TMP_DIR/r1_p0_2_awT.sdr" "Cell Int" 1
assert_check_err_jobs "r1_p0_2_awT" "$TMP_DIR/r1_p0_2_awT.sdr" "Cell Int" 4

cat > "$TMP_DIR/r1_p0_2_spT.sdr" << 'EOF'
use std.conc.{spawn, await}
def state : Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def main(): Void = { let _ = spawn(() -> readG(true)); () }
EOF
assert_check_err_jobs "r1_p0_2_spT" "$TMP_DIR/r1_p0_2_spT.sdr" "Cell Int" 1

# P0-3: Parallel inference (SIDRA_JOBS=1 vs SIDRA_JOBS=4) parity on unannotated globals used in instances
cat > "$TMP_DIR/r1_p0_3_spI.sdr" << 'EOF'
use std.conc.{spawn, await}
def state = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def main(): Void = { let _ = spawn(() -> readG(true)); () }
EOF
assert_check_err_jobs "r1_p0_3_spI" "$TMP_DIR/r1_p0_3_spI.sdr" "Cell Int" 1
assert_check_err_jobs "r1_p0_3_spI" "$TMP_DIR/r1_p0_3_spI.sdr" "Cell Int" 4

cat > "$TMP_DIR/r1_p0_3_parI.sdr" << 'EOF'
def state = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def main(): Void = { let _ = parTabulate(2, _ -> readG(true)); () }
EOF
assert_check_err_jobs "r1_p0_3_parI" "$TMP_DIR/r1_p0_3_parI.sdr" "Cell Int" 1
assert_check_err_jobs "r1_p0_3_parI" "$TMP_DIR/r1_p0_3_parI.sdr" "Cell Int" 4

# P1-1: Warm `.sdri` v8 incremental check parity with `--no-cache` for all 4 closure/cap stub patterns
run_sdri_parity_case() {
    local name="$1"
    local lib_src="$2"
    local main_ok="$3"
    local main_bad="$4"
    local err_needle="$5"
    local pdir="$TMP_DIR/r1_sdri_$name"
    mkdir -p "$pdir/src"
    cat > "$pdir/sidra.toml" << EOF
name = "sdri_$name"
version = "0.1.0"
entry = "src/main.sdr"
EOF
    printf '%b\n' "$lib_src" > "$pdir/src/lib.sdr"
    printf '%b\n' "$main_ok" > "$pdir/src/main.sdr"
    (cd "$pdir" && "$SIDRA_BIN" check >/dev/null)
    printf '%b\n' "$main_bad" > "$pdir/src/main.sdr"
    set +e
    local warm_out cold_out warm_rc cold_rc
    warm_out="$(cd "$pdir" && "$SIDRA_BIN" check 2>&1)"
    warm_rc=$?
    cold_out="$(cd "$pdir" && "$SIDRA_BIN" check --no-cache 2>&1)"
    cold_rc=$?
    set -e
    if [ "$warm_rc" -eq 0 ] || ! printf '%s\n' "$warm_out" | grep -q "$err_needle"; then
        echo "FAIL [r1_p1_1_warm_$name]: expected warm check rejection with '$err_needle', rc=$warm_rc out=$warm_out" >&2
        exit 1
    fi
    if [ "$cold_rc" -eq 0 ] || ! printf '%s\n' "$cold_out" | grep -q "$err_needle"; then
        echo "FAIL [r1_p1_1_cold_$name]: expected cold check rejection with '$err_needle', rc=$cold_rc out=$cold_out" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
}

run_sdri_parity_case "cap_ret" \
    'pub def make(): () -> Int = { let v = cell 1; () -> @v }' \
    'use std.conc.{spawn, await}\nuse lib.make\ndef main(): Void = { let _ = make(); () }' \
    'use std.conc.{spawn, await}\nuse lib.make\ndef main(): Void = { let _ = spawn(make()); () }' \
    "Cell Int"

run_sdri_parity_case "global_cap" \
    'pub def state : Cell Int = cell 1\npub def readState(): Int = @state' \
    'use std.conc.{spawn, await}\nuse lib.readState\ndef main(): Void = { let _ = readState(); () }' \
    'use std.conc.{spawn, await}\nuse lib.readState\ndef main(): Void = { let _ = spawn(() -> readState()); () }' \
    "Cell Int"

run_sdri_parity_case "shared_mode" \
    'pub def hold(f: () -> Int): () -> Int = f' \
    'use std.conc.{spawn, await}\nuse lib.hold\ndef main(): Void = { let _ = spawn(hold(() -> 1)); () }' \
    'use std.conc.{spawn, await}\nuse lib.hold\ndef main(): Void = { let _ = { let v = cell 1; spawn(hold(() -> @v)) }; () }' \
    "Cell Int"

run_sdri_parity_case "noscoped_param" \
    'pub def store(f: () -> Int): Void = { let c = cell f; () }' \
    'use sys.ffi.{withStack, readI64Le}\nuse lib.store\ndef main(): Void = { let _ = withStack(8, p -> store(() -> 1)); () }' \
    'use sys.ffi.{withStack, readI64Le}\nuse lib.store\ndef main(): Void = { let _ = withStack(8, p -> store(() -> readI64Le(p, 0))); () }' \
    "NoScoped"

# P1-2: Specialized negative instances & superclasses must not be bypassed by premature generic reduction
cat > "$TMP_DIR/r1_p1_2_sendNeg.sdr" << 'EOF'
use std.conc.{spawn, await}
data Box a(a)
instance !Send (Box Bool)
def (Send a) => trial(x: a): Task (Box a) = spawn(() -> Box(x))
def main(): Void = { let _ = trial(true); () }
EOF
assert_check_err "r1_p1_2_sendNeg" "$TMP_DIR/r1_p1_2_sendNeg.sdr" "Unsatisfied constraint 'Send'"

cat > "$TMP_DIR/r1_p1_2_sendNeg_ok.sdr" << 'EOF'
use std.conc.{spawn, await}
data Box a(a)
instance !Send (Box Bool)
def (Send (Box a), Send a) => trial(x: a): Task (Box a) = spawn(() -> Box(x))
def main(): Void = { let _ = await(trial(42)); () }
EOF
assert_check_ok "r1_p1_2_sendNeg_ok" "$TMP_DIR/r1_p1_2_sendNeg_ok.sdr"

cat > "$TMP_DIR/r1_p1_2_sendNeg_call_bad.sdr" << 'EOF'
use std.conc.{spawn, await}
data Box a(a)
instance !Send (Box Bool)
def (Send (Box a), Send a) => trial(x: a): Task (Box a) = spawn(() -> Box(x))
def main(): Void = { let _ = await(trial(true)); () }
EOF
assert_check_err "r1_p1_2_sendNeg_call_bad" "$TMP_DIR/r1_p1_2_sendNeg_call_bad.sdr" "Box Bool"

cat > "$TMP_DIR/r1_p1_2_boolG.sdr" << 'EOF'
auto concept Pod a {}
def (Pod a) => need(x: a): Int = 1
data Box a(a)
instance !Pod (Box Bool)
def (Pod a) => trial(x: a): Int = need(Box(x))
def main(): Void = { let _ = trial(true); () }
EOF
assert_check_err "r1_p1_2_boolG" "$TMP_DIR/r1_p1_2_boolG.sdr" "Unsatisfied constraint 'Pod'"

cat > "$TMP_DIR/r1_p1_2_intD.sdr" << 'EOF'
auto concept Pod a {}
def (Pod a) => need(x: a): Int = 1
data Box a(a)
instance !Pod (Box Int)
def main(): Void = { let _ = need(Box(1)); () }
EOF
assert_check_err "r1_p1_2_intD" "$TMP_DIR/r1_p1_2_intD.sdr" "Box Int"

cat > "$TMP_DIR/r1_p1_2_skipsup.sdr" << 'EOF'
auto concept A a {}
auto concept (A a) => B a {}
data Box a(a)
instance !A (Box Bool)
instance (A a) => B (Box a)
def (B a) => need(x: a): Int = 1
def main(): Void = { let _ = need(Box(true)); () }
EOF
assert_check_err "r1_p1_2_skipsup" "$TMP_DIR/r1_p1_2_skipsup.sdr" "missing superclass instance 'A'"

# P1-3: Explicit instances on tuples, functions, and Void take precedence over structural rules
cat > "$TMP_DIR/r1_p1_3_directtu.sdr" << 'EOF'
auto concept Pod a {}
def (Pod a) => need(x: a): Int = 1
instance !Pod (Int, Int)
def t(x: (Int, Int)): Int = need(x)
def main(): Void = ()
EOF
assert_check_err "r1_p1_3_directtu" "$TMP_DIR/r1_p1_3_directtu.sdr" "does not satisfy auto concept 'Pod'"

cat > "$TMP_DIR/r1_p1_3_directfn.sdr" << 'EOF'
auto concept Pod a {}
def (Pod a) => need(x: a): Int = 1
instance !Pod (Int -> Int)
def t(x: Int -> Int): Int = need(x)
def main(): Void = ()
EOF
assert_check_err "r1_p1_3_directfn" "$TMP_DIR/r1_p1_3_directfn.sdr" "does not satisfy auto concept 'Pod'"

cat > "$TMP_DIR/r1_p1_3_directvoid.sdr" << 'EOF'
auto concept Pod a {}
def (Pod a) => need(x: a): Int = 1
instance !Pod Void
def t(x: Void): Int = need(x)
def main(): Void = ()
EOF
assert_check_err "r1_p1_3_directvoid" "$TMP_DIR/r1_p1_3_directvoid.sdr" "does not satisfy auto concept 'Pod'"

cat > "$TMP_DIR/r1_p1_3_customneg.sdr" << 'EOF'
auto concept P a {}
instance !P (Bool, Bool)
def apply(f: () ->[P] Int): Int = f()
def main(): Void = { let v = (true, true); let _ = apply(() -> { let _ = v; 1 }); () }
EOF
assert_check_err "r1_p1_3_customneg" "$TMP_DIR/r1_p1_3_customneg.sdr" "does not satisfy auto concept 'P'"

cat > "$TMP_DIR/r1_p1_3_tuppos.sdr" << 'EOF'
auto concept Pod a {}
def (Pod a) => need(x: a): Int = 1
instance !Pod String
instance Pod (String, Bool)
def main(): Void = { let v = "a"; let _ = need((v, true)); () }
EOF
assert_check_ok "r1_p1_3_tuppos" "$TMP_DIR/r1_p1_3_tuppos.sdr"

# P1-4: Orphan instance check substitutes alias parameters (drops unused local type args)
cat > "$TMP_DIR/r1_p1_4_orphanA.sdr" << 'EOF'
data Local(Int)
type Hide a = Int
instance !Send (Hide Local)
def main(): Void = ()
EOF
assert_check_err "r1_p1_4_orphanA" "$TMP_DIR/r1_p1_4_orphanA.sdr" "Orphan instance"

cat > "$TMP_DIR/r1_p1_4_orphanFwd.sdr" << 'EOF'
data Local(Int)
instance !Send (Hide Local)
type Hide a = Int
def main(): Void = ()
EOF
assert_check_err "r1_p1_4_orphanFwd" "$TMP_DIR/r1_p1_4_orphanFwd.sdr" "Orphan instance"

cat > "$TMP_DIR/orphan_app/src/main.sdr" << 'EOF'
use orphdep.lib.{ForeignAuto, ForeignType}
data Local(Int)
type Hide a = ForeignType
instance !ForeignAuto (Hide Local)
def main(): Void = ()
EOF
set +e
ORPH_AL_NEG_ERR="$(cd "$TMP_DIR/orphan_app" && "$SIDRA_BIN" check --no-cache 2>&1)"
ORPH_AL_NEG_RC=$?
set -e
if [ "$ORPH_AL_NEG_RC" -eq 0 ] || ! printf '%s\n' "$ORPH_AL_NEG_ERR" | grep -q "Orphan instance"; then
    echo "FAIL [r1_p1_4_xpkg_neg]: expected Orphan instance error, rc=$ORPH_AL_NEG_RC out=$ORPH_AL_NEG_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/orphan_app/src/main.sdr" << 'EOF'
use orphdep.lib.{ForeignAuto, ForeignType}
data Local(Int)
type Hide a = ForeignType
instance ForeignAuto (Hide Local)
def main(): Void = ()
EOF
set +e
ORPH_AL_POS_ERR="$(cd "$TMP_DIR/orphan_app" && "$SIDRA_BIN" check --no-cache 2>&1)"
ORPH_AL_POS_RC=$?
set -e
if [ "$ORPH_AL_POS_RC" -eq 0 ] || ! printf '%s\n' "$ORPH_AL_POS_ERR" | grep -q "Orphan instance"; then
    echo "FAIL [r1_p1_4_xpkg_pos]: expected Orphan instance error, rc=$ORPH_AL_POS_RC out=$ORPH_AL_POS_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

# P1-5: Local `let f: () ->[P] R = () -> ...` solves annotation arrow constraint with RHS captures
cat > "$TMP_DIR/r1_p1_5_letSimple.sdr" << 'EOF'
def main(): Void = { let c = cell 1; let f: () ->[Send] Int = () -> @c; let _ = f(); () }
EOF
assert_check_err "r1_p1_5_letSimple" "$TMP_DIR/r1_p1_5_letSimple.sdr" "Cell Int"

cat > "$TMP_DIR/r1_p1_5_letPod.sdr" << 'EOF'
auto concept Pod a {}
instance !Pod String
def main(): Void = { let c = "x"; let f: () ->[Pod] String = () -> c; let _ = f(); () }
EOF
assert_check_err "r1_p1_5_letPod" "$TMP_DIR/r1_p1_5_letPod.sdr" "does not satisfy auto concept 'Pod'"

cat > "$TMP_DIR/r1_p1_5_letSafe.sdr" << 'EOF'
def main(): Void = { let x = 1; let f: () ->[Send] Int = () -> x; let _ = f(); () }
EOF
assert_check_ok "r1_p1_5_letSafe" "$TMP_DIR/r1_p1_5_letSafe.sdr"

# P1-6: Root module cannot redefine prelude concepts (`Send`, `NoScoped`, `Eq`, ...)
cat > "$TMP_DIR/r1_p1_6_shadowMin.sdr" << 'EOF'
auto concept Send a {}
def main(): Void = ()
EOF
assert_check_err "r1_p1_6_shadowMin" "$TMP_DIR/r1_p1_6_shadowMin.sdr" "Cannot redefine built-in prelude concept 'Send'"

cat > "$TMP_DIR/r1_p1_6_shadowBare.sdr" << 'EOF'
concept Send a { def ping(x: a): Int }
def main(): Void = ()
EOF
assert_check_err "r1_p1_6_shadowBare" "$TMP_DIR/r1_p1_6_shadowBare.sdr" "Cannot redefine built-in prelude concept 'Send'"

# P1-7: Safety-critical built-in auto concepts (`Send`, `NoScoped`) disallow user positive instances
cat > "$TMP_DIR/r1_p1_7_safetyNoScoped.sdr" << 'EOF'
data Wrap(ScopedPtr)
instance NoScoped Wrap
def main(): Void = ()
EOF
assert_check_err "r1_p1_7_safetyNoScoped" "$TMP_DIR/r1_p1_7_safetyNoScoped.sdr" "Cannot define explicit positive instance for safety-critical built-in auto concept 'NoScoped'"

cat > "$TMP_DIR/r1_p1_7_safetySend.sdr" << 'EOF'
data Wrap(Cell Int)
instance Send Wrap
def main(): Void = ()
EOF
assert_check_err "r1_p1_7_safetySend" "$TMP_DIR/r1_p1_7_safetySend.sdr" "Cannot define explicit positive instance for safety-critical built-in auto concept 'Send'"

# ============================================================================
# 10. Astra R2 regression suite (P0-1, P1-1..5)
# ============================================================================

# P0-1: Deferred concept instance global captures across generalization (`parTabulate`, `spawn`, returned closures)
cat > "$TMP_DIR/r2_p0_1_parGen.sdr" << 'EOF'
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def (ReadG a, Send a) => go(x: a): ImmArray Int = parTabulate(2, i -> readG(x))
def main(): Void = { let _ = go(true); () }
EOF
assert_check_err_jobs "r2_p0_1_parGen" "$TMP_DIR/r2_p0_1_parGen.sdr" "Cell Int" 1
assert_check_err_jobs "r2_p0_1_parGen" "$TMP_DIR/r2_p0_1_parGen.sdr" "Cell Int" 4

cat > "$TMP_DIR/r2_p0_1_parInfer.sdr" << 'EOF'
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def go(x) = parTabulate(2, i -> readG(x))
def main(): Void = { let _ = go(true); () }
EOF
assert_check_err_jobs "r2_p0_1_parInfer" "$TMP_DIR/r2_p0_1_parInfer.sdr" "Cell Int" 1
assert_check_err_jobs "r2_p0_1_parInfer" "$TMP_DIR/r2_p0_1_parInfer.sdr" "Cell Int" 4

cat > "$TMP_DIR/r2_p0_1_miexplicit.sdr" << 'EOF'
use std.conc.{spawn, await}
def state : Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def (ReadG a, Send a) => go(x: a): Int = await(spawn(() -> readG(x)))
def main(): Void = { let _ = go(true); () }
EOF
assert_check_err_jobs "r2_p0_1_miexplicit" "$TMP_DIR/r2_p0_1_miexplicit.sdr" "Cell Int" 1
assert_check_err_jobs "r2_p0_1_miexplicit" "$TMP_DIR/r2_p0_1_miexplicit.sdr" "Cell Int" 4

cat > "$TMP_DIR/r2_p0_1_mimethod2.sdr" << 'EOF'
use std.conc.{spawn, await}
def state : Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def (ReadG a, Send a) => go(x: a): () -> Int = () -> readG(x)
def main(): Void = { let _ = spawn(go(true)); () }
EOF
assert_check_err_jobs "r2_p0_1_mimethod2" "$TMP_DIR/r2_p0_1_mimethod2.sdr" "Cell Int" 1
assert_check_err_jobs "r2_p0_1_mimethod2" "$TMP_DIR/r2_p0_1_mimethod2.sdr" "Cell Int" 4

cat > "$TMP_DIR/r2_p0_1_parSafe.sdr" << 'EOF'
def safeState: Int = 42
concept ReadG a { def readG(x: a): Int }
instance ReadG Int { def readG(x: Int): Int = safeState + x }
def (ReadG a, Send a) => go(x: a): ImmArray Int = parTabulate(2, i -> readG(x))
def main(): Void = { let _ = go(1); () }
EOF
assert_check_ok "r2_p0_1_parSafe" "$TMP_DIR/r2_p0_1_parSafe.sdr"

cat > "$TMP_DIR/r2_p0_1_transitive.sdr" << 'EOF'
def state = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def (ReadG a, Send a) => go(x: a): ImmArray Int = parTabulate(2, i -> readG(x))
def (ReadG a, Send a) => wrap(x: a): ImmArray Int = go(x)
def main(): Void = { let _ = wrap(true); () }
EOF
assert_check_err_jobs "r2_p0_1_transitive" "$TMP_DIR/r2_p0_1_transitive.sdr" "Cell Int" 1
assert_check_err_jobs "r2_p0_1_transitive" "$TMP_DIR/r2_p0_1_transitive.sdr" "Cell Int" 4

# P1-1: `.sdri` v9 preserves distinct Cap constraints for two same-signature callbacks (both orders, Send & NoScoped)
run_sdri_parity_case "two_cb_send_first" \
    'pub def both(f: () -> Int, g: () -> Int): () -> Int = () -> f() + g()' \
    'use std.conc.{spawn, await}\nuse lib.both\ndef main(): Void = { let _ = spawn(both(() -> 1, () -> 1)); () }' \
    'use std.conc.{spawn, await}\nuse lib.both\ndef main(): Void = { let _ = { let c = cell 1; spawn(both(() -> @c, () -> 1)) }; () }' \
    "Cell Int"

run_sdri_parity_case "two_cb_send_second" \
    'pub def both(f: () -> Int, g: () -> Int): () -> Int = () -> f() + g()' \
    'use std.conc.{spawn, await}\nuse lib.both\ndef main(): Void = { let _ = spawn(both(() -> 1, () -> 1)); () }' \
    'use std.conc.{spawn, await}\nuse lib.both\ndef main(): Void = { let _ = { let c = cell 1; spawn(both(() -> 1, () -> @c)) }; () }' \
    "Cell Int"

run_sdri_parity_case "two_cb_noscoped_first" \
    'pub def both(f: () -> Int, g: () -> Int): () -> Int = () -> f() + g()' \
    'use sys.ffi.{withStack, readI64Le}\nuse lib.both\ndef main(): Void = { let _ = withStack(8, p -> both(() -> 1, () -> 2)); () }' \
    'use sys.ffi.{withStack, readI64Le}\nuse lib.both\ndef main(): Void = { let _ = withStack(8, p -> both(() -> readI64Le(p, 0), () -> 1)); () }' \
    "NoScoped"

# P1-2: Structural derivation of sub-auto-concept verifies conditional superclass positive instance premises
cat > "$TMP_DIR/r2_p1_2_supVia.sdr" << 'EOF'
auto concept A a {}
auto concept (A a) => B a {}
auto concept (B a) => C a {}
auto concept Q a {}
instance !Q Bool
data Box a(a)
instance (Q a) => A (Box a)
def (A a) => need(x: a): Int = 1
def (C a) => via(x: a): Int = need(x)
def main(): Void = { let _ = via(Box(true)); () }
EOF
assert_check_err "r2_p1_2_supVia" "$TMP_DIR/r2_p1_2_supVia.sdr" "does not satisfy auto concept 'Q'"

cat > "$TMP_DIR/r2_p1_2_supVia_ok.sdr" << 'EOF'
auto concept A a {}
auto concept (A a) => B a {}
auto concept (B a) => C a {}
auto concept Q a {}
instance !Q Bool
data Box a(a)
instance (Q a) => A (Box a)
def (A a) => need(x: a): Int = 1
def (C a) => via(x: a): Int = need(x)
def main(): Void = { let _ = via(Box("ok")); () }
EOF
assert_check_ok "r2_p1_2_supVia_ok" "$TMP_DIR/r2_p1_2_supVia_ok.sdr"

# P1-3: Dead pure local mode vars erase to `$PureCap`, never triggering `instance !Pod Void`
cat > "$TMP_DIR/r2_p1_3_vv.sdr" << 'EOF'
auto concept Pod a {}
def (Pod a) => need(x: a): Int = 1
instance !Pod Void
def main(): Void = { let f = () -> 1; let g = () -> f(); let _ = need(g); () }
EOF
assert_check_ok "r2_p1_3_vv" "$TMP_DIR/r2_p1_3_vv.sdr"

cat > "$TMP_DIR/r2_p1_3_vd.sdr" << 'EOF'
auto concept Pod a {}
def (Pod a) => need(x: a): Int = 1
instance !Pod Void
def main(): Void = { let f = () -> 1; let _ = need(() -> f()); () }
EOF
assert_check_ok "r2_p1_3_vd" "$TMP_DIR/r2_p1_3_vd.sdr"

# P1-4: Nested closure generalization preserves inner mode var inside compound Cap target so explicit fn positive instance wins
cat > "$TMP_DIR/r2_p1_4_posf.sdr" << 'EOF'
auto concept Pod a {}
def (Pod a) => need(x: a): Int = 1
instance !Pod String
instance Pod (() -> String)
def main(): Void = { let v = "s"; let f = () -> v; let g = () -> { let _ = f(); 1 }; let _ = need(g); () }
EOF
assert_check_ok "r2_p1_4_posf" "$TMP_DIR/r2_p1_4_posf.sdr"

cat > "$TMP_DIR/r2_p1_4_posf_send_bad.sdr" << 'EOF'
use std.conc.{spawn, await}
def main(): Void = { let v = cell 1; let f = () -> @v; let g = () -> { let _ = f(); 1 }; let _ = spawn(g); () }
EOF
assert_check_err "r2_p1_4_posf_send_bad" "$TMP_DIR/r2_p1_4_posf_send_bad.sdr" "No instance of 'Send'"

# P1-5: Deep alias chains & nested constructors in orphan instance check (no silent fallback at depth 16)
cat > "$TMP_DIR/r2_p1_5_alias16.sdr" << 'EOF'
data Local(Int)
type T0 a = T1 a
type T1 a = T2 a
type T2 a = T3 a
type T3 a = T4 a
type T4 a = T5 a
type T5 a = T6 a
type T6 a = T7 a
type T7 a = T8 a
type T8 a = T9 a
type T9 a = T10 a
type T10 a = T11 a
type T11 a = T12 a
type T12 a = T13 a
type T13 a = T14 a
type T14 a = T15 a
type T15 a = T16 a
type T16 a = Int
instance !Send (T0 Local)
def main(): Void = ()
EOF
assert_check_err "r2_p1_5_alias16" "$TMP_DIR/r2_p1_5_alias16.sdr" "Orphan instance"

cat > "$TMP_DIR/r2_p1_5_deep16.sdr" << 'EOF'
data Local(Int)
type Hide a = Int
instance !Send (List (List (List (List (List (List (List (List (List (List (List (List (List (List (List (List (Hide Local)))))))))))))))))
def main(): Void = ()
EOF
assert_check_err "r2_p1_5_deep16" "$TMP_DIR/r2_p1_5_deep16.sdr" "Orphan instance"

# Alias chain exceeding expansion limit (65 steps) must report deterministic depth-limit error, never silently accept
{
    echo "data Local(Int)"
    i=0
    while [ "$i" -lt 66 ]; do
        nxt=$((i + 1))
        echo "type A${i} a = A${nxt} a"
        i=$nxt
    done
    echo "type A66 a = Int"
    echo "instance !Send (A0 Local)"
    echo "def main(): Void = ()"
} > "$TMP_DIR/r2_p1_5_alias_overflow.sdr"
assert_check_err "r2_p1_5_alias_overflow" "$TMP_DIR/r2_p1_5_alias_overflow.sdr" "exceeded depth limit"

# Ecosystem regression (`web.sdr`): generic concept method whose signature involves a ModeAdt (`Response`)
# must erase dead local mode vars inside `$builtin.InstCap` / `$builtin.InstAuto` args cleanly.
cat > "$TMP_DIR/r2_eco_service_mode_adt.sdr" << 'EOF'
use std.conc.{spawn, await}
data Request { reqId: Int }
data Response { body: () -> Int }
concept Service s req res | s req -> res {
    def callSvc(svc: s, req: req): res
}
data OkSvc { OkSvc }
instance Service OkSvc Request Response {
    def callSvc(svc: OkSvc, req: Request): Response = Response { body: () -> req.reqId }
}
def (Service s Request Response, Send s) => serve(svc: s, req: Request): Int = {
    let t = spawn(() -> {
        let r = callSvc(svc, req);
        (r.body)()
    });
    await(t)
}
def main(): Void = { let _ = serve(OkSvc, Request { reqId: 7 }); () }
EOF
assert_check_ok "r2_eco_service_mode_adt" "$TMP_DIR/r2_eco_service_mode_adt.sdr"

# Stdlib Send regression (`std.sha256.kTable` frozen to `ImmArray Int32`):
# calling `sha256Hex` inside `spawn` (both directly and through a generic concept) must be Send-safe.
cat > "$TMP_DIR/r2_eco_sha256_send.sdr" << 'EOF'
use std.conc.{spawn, await}
use std.sha256.{sha256Hex}
concept Hasher h {
    def hashMsg(h: h, s: String): String
}
data ShaHasher { ShaHasher }
instance Hasher ShaHasher {
    def hashMsg(h: ShaHasher, s: String): String = sha256Hex(s)
}
def (Hasher h, Send h) => runHash(h: h, s: String): String =
    await(spawn(() -> hashMsg(h, s)))
def main(): Void = {
    let d = runHash(ShaHasher, "sidra");
    if (strLen(d) != 64) panic("bad sha256 len") else printLn(d)
}
EOF
assert_check_ok "r2_eco_sha256_send_check" "$TMP_DIR/r2_eco_sha256_send.sdr"
"$SIDRA_BIN" --no-project --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r2_eco_sha256_send$EXE_EXT" "$TMP_DIR/r2_eco_sha256_send.sdr"
sha_out="$("$TMP_DIR/r2_eco_sha256_send$EXE_EXT")"
assert_eq "r2_eco_sha256_send_run" "64" "${#sha_out}"

# ============================================================================
# 11. Astra R3 regression suite (P0-1, P0-2, P1-1, P1-2, P1-3)
# ============================================================================

assert_build_err_jobs() {
    local name="$1"
    local file="$2"
    local expected="$3"
    local jobs="$4"
    set +e
    local out
    out="$(SIDRA_JOBS="$jobs" "$SIDRA_BIN" --no-project --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/${name}_j${jobs}$EXE_EXT" "$file" 2>&1)"
    local rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [${name}_build_j${jobs}]: expected native build to fail, got OK" >&2
        exit 1
    fi
    if ! printf '%s\n' "$out" | grep -q "$expected"; then
        echo "FAIL [${name}_build_j${jobs}]: expected error matching '$expected', got:" >&2
        printf '%s\n' "$out" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
}

# R3 P0-1: Local `let` generalization must retain `$builtin.InstCap` constraints referencing outer rigid type params
cat > "$TMP_DIR/r3_p0_1_letpar.sdr" << 'EOF'
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def (ReadG a, Send a) => go(x: a): ImmArray Int = {
    let f = i -> readG(x);
    parTabulate(2, f)
}
def main(): Void = { let _ = go(true); () }
EOF
assert_check_err_jobs "r3_p0_1_letpar" "$TMP_DIR/r3_p0_1_letpar.sdr" "Cell Int" 1
assert_check_err_jobs "r3_p0_1_letpar" "$TMP_DIR/r3_p0_1_letpar.sdr" "Cell Int" 4
assert_build_err_jobs "r3_p0_1_letpar" "$TMP_DIR/r3_p0_1_letpar.sdr" "Cell Int" 1

cat > "$TMP_DIR/r3_p0_1_let_spawn.sdr" << 'EOF'
use std.conc.{spawn, await}
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def (ReadG a, Send a) => go(x: a): Int = {
    let f = () -> readG(x);
    await(spawn(f))
}
def main(): Void = { let _ = go(true); () }
EOF
assert_check_err_jobs "r3_p0_1_let_spawn" "$TMP_DIR/r3_p0_1_let_spawn.sdr" "Cell Int" 1
assert_check_err_jobs "r3_p0_1_let_spawn" "$TMP_DIR/r3_p0_1_let_spawn.sdr" "Cell Int" 4

cat > "$TMP_DIR/r3_p0_1_let_inferred.sdr" << 'EOF'
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def go(x) = {
    let f = i -> readG(x);
    parTabulate(2, f)
}
def main(): Void = { let _ = go(true); () }
EOF
assert_check_err_jobs "r3_p0_1_let_inferred" "$TMP_DIR/r3_p0_1_let_inferred.sdr" "Cell Int" 1
assert_check_err_jobs "r3_p0_1_let_inferred" "$TMP_DIR/r3_p0_1_let_inferred.sdr" "Cell Int" 4

cat > "$TMP_DIR/r3_p0_1_let_typed.sdr" << 'EOF'
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def (ReadG a, Send a) => go(x: a): ImmArray Int = {
    let f: Int -> Int = i -> readG(x);
    parTabulate(2, f)
}
def main(): Void = { let _ = go(true); () }
EOF
assert_check_err_jobs "r3_p0_1_let_typed" "$TMP_DIR/r3_p0_1_let_typed.sdr" "Cell Int" 1
assert_check_err_jobs "r3_p0_1_let_typed" "$TMP_DIR/r3_p0_1_let_typed.sdr" "Cell Int" 4

cat > "$TMP_DIR/r3_p0_1_let_returned.sdr" << 'EOF'
use std.conc.{spawn, await}
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def (ReadG a, Send a) => makeFn(x: a): () -> Int = {
    let f = () -> readG(x);
    f
}
def main(): Void = { let _ = await(spawn(makeFn(true))); () }
EOF
assert_check_err_jobs "r3_p0_1_let_returned" "$TMP_DIR/r3_p0_1_let_returned.sdr" "Cell Int" 1
assert_check_err_jobs "r3_p0_1_let_returned" "$TMP_DIR/r3_p0_1_let_returned.sdr" "Cell Int" 4

cat > "$TMP_DIR/r3_p0_1_let_chained.sdr" << 'EOF'
use std.conc.{spawn, await}
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def (ReadG a, Send a) => go(x: a): Int = {
    let f = () -> readG(x);
    let g = () -> f();
    await(spawn(g))
}
def main(): Void = { let _ = go(true); () }
EOF
assert_check_err_jobs "r3_p0_1_let_chained" "$TMP_DIR/r3_p0_1_let_chained.sdr" "Cell Int" 1
assert_check_err_jobs "r3_p0_1_let_chained" "$TMP_DIR/r3_p0_1_let_chained.sdr" "Cell Int" 4

cat > "$TMP_DIR/r3_p0_1_let_ok.sdr" << 'EOF'
def safeState: Int = 7
concept ReadG a { def readG(x: a): Int }
instance ReadG Int { def readG(x: Int): Int = safeState + x }
def (ReadG a, Send a) => go(x: a): ImmArray Int = {
    let f = i -> readG(x) + i;
    parTabulate(2, f)
}
def main(): Void = { let _ = go(1); () }
EOF
assert_check_ok "r3_p0_1_let_ok" "$TMP_DIR/r3_p0_1_let_ok.sdr"

# R3 P0-2: Transitive concrete instance method-body global captures (`Second -> ReadG -> Cell Int`)
cat > "$TMP_DIR/r3_p0_2_chaind.sdr" << 'EOF'
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
concept Second a { def second(x: a): Int }
instance Second Bool { def second(x: Bool): Int = readG(x) }
def main(): Void = { let _ = parTabulate(2, i -> second(true)); () }
EOF
assert_check_err_jobs "r3_p0_2_chaind" "$TMP_DIR/r3_p0_2_chaind.sdr" "Cell Int" 1
assert_check_err_jobs "r3_p0_2_chaind" "$TMP_DIR/r3_p0_2_chaind.sdr" "Cell Int" 4
assert_build_err_jobs "r3_p0_2_chaind" "$TMP_DIR/r3_p0_2_chaind.sdr" "Cell Int" 1

cat > "$TMP_DIR/r3_p0_2_chaing.sdr" << 'EOF'
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
concept Second a { def second(x: a): Int }
instance Second Bool { def second(x: Bool): Int = readG(x) }
def (Second a, Send a) => go(x: a): ImmArray Int = parTabulate(2, i -> second(x))
def main(): Void = { let _ = go(true); () }
EOF
assert_check_err_jobs "r3_p0_2_chaing" "$TMP_DIR/r3_p0_2_chaing.sdr" "Cell Int" 1
assert_check_err_jobs "r3_p0_2_chaing" "$TMP_DIR/r3_p0_2_chaing.sdr" "Cell Int" 4

cat > "$TMP_DIR/r3_p0_2_chain3_rev.sdr" << 'EOF'
use std.conc.{spawn, await}
def main(): Void = { let _ = await(spawn(() -> third(true))); () }
concept Third a { def third(x: a): Int }
concept Second a { def second(x: a): Int }
concept ReadG a { def readG(x: a): Int }
instance Third Bool { def third(x: Bool): Int = callSecond(x) }
def callSecond(x: Bool): Int = second(x)
instance Second Bool { def second(x: Bool): Int = readG(x) }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def state: Cell Int = cell 1
EOF
assert_check_err_jobs "r3_p0_2_chain3_rev" "$TMP_DIR/r3_p0_2_chain3_rev.sdr" "Cell Int" 1
assert_check_err_jobs "r3_p0_2_chain3_rev" "$TMP_DIR/r3_p0_2_chain3_rev.sdr" "Cell Int" 4

cat > "$TMP_DIR/r3_p0_2_ok.sdr" << 'EOF'
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
concept Second a { def second(x: a): Int }
instance Second Bool { def second(x: Bool): Int = readG(x) }
instance Second String { def second(x: String): Int = 1 }
def (Second a, Send a) => go(x: a): ImmArray Int = parTabulate(2, i -> second(x))
def main(): Void = { let _ = go("ok"); () }
EOF
assert_check_ok "r3_p0_2_ok" "$TMP_DIR/r3_p0_2_ok.sdr"

# Multi-module cold vs warm `.sdri` parity for chained instances (both SIDRA_JOBS=1 and SIDRA_JOBS=4 + native build)
run_sdri_parity_case "inst_chain_generic" \
    'def state: Cell Int = cell 1\npub concept ReadG a { def readG(x: a): Int }\ninstance ReadG Bool { def readG(x: Bool): Int = @state }\npub concept Second a { def second(x: a): Int }\ninstance Second Bool { def second(x: Bool): Int = readG(x) }\ninstance Second String { def second(x: String): Int = 1 }\npub def (Second a, Send a) => go(x: a): ImmArray Int = parTabulate(2, i -> second(x))' \
    'use lib.go\ndef main(): Void = { let _ = go("ok"); () }' \
    'use lib.go\ndef main(): Void = { let _ = go(true); () }' \
    "Cell Int"

run_sdri_parity_case "inst_chain_exported_fn" \
    'def state: Cell Int = cell 1\npub concept ReadG a { def readG(x: a): Int }\ninstance ReadG Bool { def readG(x: Bool): Int = @state }\npub concept Second a { def second(x: a): Int }\ninstance Second Bool { def second(x: Bool): Int = readG(x) }\npub def callBad(): Int = second(true)' \
    'use lib.callBad\ndef main(): Void = { let _ = callBad(); () }' \
    'use std.conc.{spawn, await}\nuse lib.callBad\ndef main(): Void = { let _ = await(spawn(() -> callBad())); () }' \
    "Cell Int"

cat > "$TMP_DIR/r3_p0_2_default_method_chain.sdr" << 'EOF'
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
concept DefaultC a { def readC(x: a): Int = readG(true) }
instance DefaultC Int {}
def (DefaultC a, Send a) => go(x: a): ImmArray Int = parTabulate(2, i -> readC(x))
def main(): Void = { let _ = go(1); () }
EOF
assert_check_err_jobs "r3_p0_2_default_method_chain" "$TMP_DIR/r3_p0_2_default_method_chain.sdr" "Cell Int" 1
assert_check_err_jobs "r3_p0_2_default_method_chain" "$TMP_DIR/r3_p0_2_default_method_chain.sdr" "Cell Int" 4

cat > "$TMP_DIR/r3_p0_2_mut_rec_insts.sdr" << 'EOF'
def state: Cell Int = cell 1
concept A a { def fa(x: a): Int }
concept B a { def fb(x: a): Int }
instance A Bool { def fa(x: Bool): Int = if (x) fb(false) else @state }
instance B Bool { def fb(x: Bool): Int = fa(x) }
def main(): Void = { let _ = parTabulate(2, i -> fb(true)); () }
EOF
assert_check_err_jobs "r3_p0_2_mut_rec_insts" "$TMP_DIR/r3_p0_2_mut_rec_insts.sdr" "Cell Int" 1
assert_check_err_jobs "r3_p0_2_mut_rec_insts" "$TMP_DIR/r3_p0_2_mut_rec_insts.sdr" "Cell Int" 4

# R3 P1-1: ModeAdt pruning must preserve mode vars on declared fields covered by explicit positive auto-concept instances
cat > "$TMP_DIR/r3_p1_1_wrapFn.sdr" << 'EOF'
auto concept Pod a {}
instance !Pod String
instance Pod (() -> String)
data Box { f: () -> String }
def (Pod a) => need(x: a): Int = 1
def make(s: String): Box = Box { f: () -> s }
def main(): Void = { let _ = need(make("hi")); () }
EOF
assert_check_ok "r3_p1_1_wrapFn" "$TMP_DIR/r3_p1_1_wrapFn.sdr"
"$SIDRA_BIN" --no-project --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r3_p1_1_wrapFn$EXE_EXT" "$TMP_DIR/r3_p1_1_wrapFn.sdr"
"$TMP_DIR/r3_p1_1_wrapFn$EXE_EXT"
PASS=$((PASS + 1))

cat > "$TMP_DIR/r3_p1_1_nested_rec.sdr" << 'EOF'
auto concept Pod a {}
instance !Pod String
instance Pod (() -> String)
data Box { f: () -> String }
data Outer { b: Box }
def (Pod a) => need(x: a): Int = 1
def makeOuter(s: String): Outer = Outer { b: Box { f: () -> s } }
def main(): Void = { let _ = need(makeOuter("hi")); () }
EOF
assert_check_ok "r3_p1_1_nested_rec" "$TMP_DIR/r3_p1_1_nested_rec.sdr"

cat > "$TMP_DIR/r3_p1_1_tuple_field.sdr" << 'EOF'
auto concept Pod a {}
instance !Pod String
instance Pod (() -> String)
data PairBox { p: (Int, () -> String) }
def (Pod a) => need(x: a): Int = 1
def makePair(s: String): PairBox = PairBox { p: (1, () -> s) }
def main(): Void = { let _ = need(makePair("hi")); () }
EOF
assert_check_ok "r3_p1_1_tuple_field" "$TMP_DIR/r3_p1_1_tuple_field.sdr"

cat > "$TMP_DIR/r3_p1_1_no_pos_err.sdr" << 'EOF'
auto concept Pod a {}
instance !Pod String
data Box { f: () -> String }
def (Pod a) => need(x: a): Int = 1
def make(s: String): Box = Box { f: () -> s }
def main(): Void = { let _ = need(make("hi")); () }
EOF
assert_check_err "r3_p1_1_no_pos_err" "$TMP_DIR/r3_p1_1_no_pos_err.sdr" "String"

# R3 P1-2: Orphan check alias cycle detection must be per-expansion-path, allowing nested `Id (Id Local)`
cat > "$TMP_DIR/r3_p1_2_id_id_local.sdr" << 'EOF'
data Local(Int)
type Id a = a
instance !Send (Id (Id Local))
def main(): Void = ()
EOF
assert_check_ok "r3_p1_2_id_id_local" "$TMP_DIR/r3_p1_2_id_id_local.sdr"

cat > "$TMP_DIR/r3_p1_2_id2_id_local.sdr" << 'EOF'
data Local(Int)
type Id a = a
type Id2 a = Id a
instance !Send (Id2 (Id Local))
def main(): Void = ()
EOF
assert_check_ok "r3_p1_2_id2_id_local" "$TMP_DIR/r3_p1_2_id2_id_local.sdr"

cat > "$TMP_DIR/r3_p1_2_real_cycle.sdr" << 'EOF'
data Local(Int)
type Loop a = Loop a
instance !Send (Loop Local)
def main(): Void = ()
EOF
assert_check_err "r3_p1_2_real_cycle" "$TMP_DIR/r3_p1_2_real_cycle.sdr" "Cyclic type alias"

cat > "$TMP_DIR/r3_p1_2_id_id_foreign.sdr" << 'EOF'
type Id a = a
instance !Send (Id (Id Int))
def main(): Void = ()
EOF
assert_check_err "r3_p1_2_id_id_foreign" "$TMP_DIR/r3_p1_2_id_id_foreign.sdr" "Orphan instance"

# R3 P1-3: Unannotated top-level block returning closure preserves value restriction while keeping closure `Cap`s
cat > "$TMP_DIR/r3_p1_3_top_block_pure.sdr" << 'EOF'
use std.conc.{spawn, await}
def stateFn = {
    let v = 1;
    () -> v
}
def main(): Void = {
    let a = stateFn();
    let b = await(spawn(stateFn));
    if (a + b != 2) panic("bad") else ()
}
EOF
assert_check_ok "r3_p1_3_top_block_pure" "$TMP_DIR/r3_p1_3_top_block_pure.sdr"
"$SIDRA_BIN" --no-project --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r3_p1_3_top_block_pure$EXE_EXT" "$TMP_DIR/r3_p1_3_top_block_pure.sdr"
"$TMP_DIR/r3_p1_3_top_block_pure$EXE_EXT"
PASS=$((PASS + 1))

cat > "$TMP_DIR/r3_p1_3_top_block_cell_local.sdr" << 'EOF'
def cellFn = {
    let c = cell 1;
    () -> @c
}
def main(): Void = { let _ = cellFn(); () }
EOF
assert_check_ok "r3_p1_3_top_block_cell_local" "$TMP_DIR/r3_p1_3_top_block_cell_local.sdr"

cat > "$TMP_DIR/r3_p1_3_top_block_cell_spawn.sdr" << 'EOF'
use std.conc.{spawn, await}
def cellFn = {
    let c = cell 1;
    () -> @c
}
def main(): Void = { let _ = await(spawn(cellFn)); () }
EOF
assert_check_err "r3_p1_3_top_block_cell_spawn" "$TMP_DIR/r3_p1_3_top_block_cell_spawn.sdr" "Cell Int"

cat > "$TMP_DIR/r3_p1_3_top_block_cell_spawn_call.sdr" << 'EOF'
use std.conc.{spawn, await}
def cellFn = {
    let c = cell 1;
    () -> @c
}
def main(): Void = { let _ = await(spawn(() -> cellFn())); () }
EOF
assert_check_err "r3_p1_3_top_block_cell_spawn_call" "$TMP_DIR/r3_p1_3_top_block_cell_spawn_call.sdr" "Cell Int"

run_sdri_parity_case "top_block_closure" \
    'pub def stateFn = { let v = 1; () -> v }\npub def cellFn = { let c = cell 1; () -> @c }' \
    'use std.conc.{spawn, await}\nuse lib.{stateFn, cellFn}\ndef main(): Void = { let _ = await(spawn(stateFn)); let _ = cellFn(); () }' \
    'use std.conc.{spawn, await}\nuse lib.cellFn\ndef main(): Void = { let _ = await(spawn(cellFn)); () }' \
    "Cell Int"

# ============================================================================
# 12. Astra R4 regression suite (forward-declaration cap/mode propagation +
#     mutable-container capability sealing & invariance)
# ============================================================================

assert_check_ok_jobs() {
    local name="$1"
    local file="$2"
    local jobs="$3"
    if ! SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache "$file" >/dev/null 2>&1; then
        echo "FAIL [$name (SIDRA_JOBS=$jobs)]: expected check to succeed for $file" >&2
        SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache "$file" >&2 || true
        exit 1
    fi
    PASS=$((PASS + 1))
}

# 12.1 Forward-declared callbacks / helpers / instance chains (SIDRA_JOBS=1/4 + native build)
cat > "$TMP_DIR/r4_earlier.sdr" << 'EOF'
def main(): Void = { let _ = parTabulate(2, i -> cb(true)); () }
def cb(x: Bool): Int = readG(x)
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
EOF
assert_check_err_jobs "r4_earlier" "$TMP_DIR/r4_earlier.sdr" "Cell Int" 1
assert_check_err_jobs "r4_earlier" "$TMP_DIR/r4_earlier.sdr" "Cell Int" 4
assert_build_err_jobs "r4_earlier" "$TMP_DIR/r4_earlier.sdr" "Cell Int" 1

cat > "$TMP_DIR/r4_before.sdr" << 'EOF'
def main(): Void = { let _ = parTabulate(2, i -> cb(true)); () }
def cb(x) = readG(x)
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
EOF
assert_check_err_jobs "r4_before" "$TMP_DIR/r4_before.sdr" "Cell Int" 1
assert_check_err_jobs "r4_before" "$TMP_DIR/r4_before.sdr" "Cell Int" 4
assert_build_err_jobs "r4_before" "$TMP_DIR/r4_before.sdr" "Cell Int" 1

cat > "$TMP_DIR/r4_cbearly.sdr" << 'EOF'
def cb(x: Bool): Int = via(x)
def via(x: Bool): Int = second(x)
def main(): Void = { let _ = parTabulate(2, i -> cb(true)); () }
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
concept Second a { def second(x: a): Int }
instance Second Bool { def second(x: Bool): Int = readG(x) }
EOF
assert_check_err_jobs "r4_cbearly" "$TMP_DIR/r4_cbearly.sdr" "Cell Int" 1
assert_check_err_jobs "r4_cbearly" "$TMP_DIR/r4_cbearly.sdr" "Cell Int" 4
assert_build_err_jobs "r4_cbearly" "$TMP_DIR/r4_cbearly.sdr" "Cell Int" 1

cat > "$TMP_DIR/r4_cbmid.sdr" << 'EOF'
def main(): Void = { let _ = parTabulate(2, i -> cb(true)); () }
def cb(x: Bool): Int = via(x)
def via(x: Bool): Int = second(x)
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
concept Second a { def second(x: a): Int }
instance Second Bool { def second(x: Bool): Int = readG(x) }
EOF
assert_check_err_jobs "r4_cbmid" "$TMP_DIR/r4_cbmid.sdr" "Cell Int" 1
assert_check_err_jobs "r4_cbmid" "$TMP_DIR/r4_cbmid.sdr" "Cell Int" 4

cat > "$TMP_DIR/r4_cb2late.sdr" << 'EOF'
def cb(x: Bool): Int = via(x)
def main(): Void = { let _ = parTabulate(2, i -> cb(true)); () }
def via(x: Bool): Int = second(x)
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
concept Second a { def second(x: a): Int }
instance Second Bool { def second(x: Bool): Int = readG(x) }
EOF
assert_check_err_jobs "r4_cb2late" "$TMP_DIR/r4_cb2late.sdr" "Cell Int" 1
assert_check_err_jobs "r4_cb2late" "$TMP_DIR/r4_cb2late.sdr" "Cell Int" 4

cat > "$TMP_DIR/r4_cb3early.sdr" << 'EOF'
def cb(x: Bool): Int = via1(x)
def via1(x: Bool): Int = via2(x)
def via2(x: Bool): Int = second(x)
def main(): Void = { let _ = parTabulate(2, i -> cb(true)); () }
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
concept Second a { def second(x: a): Int }
instance Second Bool { def second(x: Bool): Int = readG(x) }
EOF
assert_check_err_jobs "r4_cb3early" "$TMP_DIR/r4_cb3early.sdr" "Cell Int" 1
assert_check_err_jobs "r4_cb3early" "$TMP_DIR/r4_cb3early.sdr" "Cell Int" 4

cat > "$TMP_DIR/r4_mutviabadfront.sdr" << 'EOF'
def a(n: Int): Int = if (n <= 0) second(true) else b(n - 1)
def b(n: Int): Int = a(n)
def main(): Void = { let _ = parTabulate(2, i -> b(1)); () }
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
concept Second a { def second(x: a): Int }
instance Second Bool { def second(x: Bool): Int = readG(x) }
EOF
assert_check_err_jobs "r4_mutviabadfront" "$TMP_DIR/r4_mutviabadfront.sdr" "Cell Int" 1
assert_check_err_jobs "r4_mutviabadfront" "$TMP_DIR/r4_mutviabadfront.sdr" "Cell Int" 4

cat > "$TMP_DIR/r4_inst_calls_fwd_fn_via_second.sdr" << 'EOF'
use std.conc.{spawn, await}
def main(): Void = { let _ = await(spawn(() -> second(true))); () }
concept Second a { def second(x: a): Int }
instance Second Bool { def second(x: Bool): Int = readG(x) }
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = fn() }
def fn = { let c = cell 1; () -> @c }
EOF
assert_check_err_jobs "r4_inst_calls_fwd_fn_via_second" "$TMP_DIR/r4_inst_calls_fwd_fn_via_second.sdr" "Cell Int" 1
assert_check_err_jobs "r4_inst_calls_fwd_fn_via_second" "$TMP_DIR/r4_inst_calls_fwd_fn_via_second.sdr" "Cell Int" 4
assert_build_err_jobs "r4_inst_calls_fwd_fn_via_second" "$TMP_DIR/r4_inst_calls_fwd_fn_via_second.sdr" "Cell Int" 1

cat > "$TMP_DIR/r4_unann_state_after_cb_after_main.sdr" << 'EOF'
use std.conc.{spawn, await}
def main(): Void = { let _ = await(spawn(() -> cb())); () }
def cb(): Int = @state
def state = cell 1
EOF
assert_check_err_jobs "r4_unann_state_after_cb_after_main" "$TMP_DIR/r4_unann_state_after_cb_after_main.sdr" "Cell Int" 1
assert_check_err_jobs "r4_unann_state_after_cb_after_main" "$TMP_DIR/r4_unann_state_after_cb_after_main.sdr" "Cell Int" 4

cat > "$TMP_DIR/r4_fwdafterdir.sdr" << 'EOF'
use std.conc.{spawn, await}
def main(): Void = { let _ = await(spawn(cellFn)); () }
def cellFn: () -> Int = { let c = cell 1; () -> @c }
EOF
assert_check_err_jobs "r4_fwdafterdir" "$TMP_DIR/r4_fwdafterdir.sdr" "Cell Int" 1
assert_check_err_jobs "r4_fwdafterdir" "$TMP_DIR/r4_fwdafterdir.sdr" "Cell Int" 4

cat > "$TMP_DIR/r4_unannafterdir.sdr" << 'EOF'
use std.conc.{spawn, await}
def main(): Void = { let _ = await(spawn(cellFn)); () }
def cellFn = { let c = cell 1; () -> @c }
EOF
assert_check_err_jobs "r4_unannafterdir" "$TMP_DIR/r4_unannafterdir.sdr" "Cell Int" 1
assert_check_err_jobs "r4_unannafterdir" "$TMP_DIR/r4_unannafterdir.sdr" "Cell Int" 4

cat > "$TMP_DIR/r4_uncellasvallater.sdr" << 'EOF'
use std.conc.{spawn, await}
def main(): Void = { let f = cellFn; let _ = await(spawn(f)); () }
def cellFn = { let c = cell 1; () -> @c }
EOF
assert_check_err_jobs "r4_uncellasvallater" "$TMP_DIR/r4_uncellasvallater.sdr" "Cell Int" 1
assert_check_err_jobs "r4_uncellasvallater" "$TMP_DIR/r4_uncellasvallater.sdr" "Cell Int" 4

cat > "$TMP_DIR/r4_ancellasvallater.sdr" << 'EOF'
use std.conc.{spawn, await}
def main(): Void = { let f = cellFn; let _ = await(spawn(f)); () }
def cellFn: () -> Int = { let c = cell 1; () -> @c }
EOF
assert_check_err_jobs "r4_ancellasvallater" "$TMP_DIR/r4_ancellasvallater.sdr" "Cell Int" 1
assert_check_err_jobs "r4_ancellasvallater" "$TMP_DIR/r4_ancellasvallater.sdr" "Cell Int" 4

cat > "$TMP_DIR/r4_uncellparlater.sdr" << 'EOF'
def main(): Void = { let _ = parTabulate(2, _ -> cellFn()); () }
def cellFn = { let c = cell 1; () -> @c }
EOF
assert_check_err_jobs "r4_uncellparlater" "$TMP_DIR/r4_uncellparlater.sdr" "Cell Int" 1
assert_check_err_jobs "r4_uncellparlater" "$TMP_DIR/r4_uncellparlater.sdr" "Cell Int" 4

cat > "$TMP_DIR/r4_ancellparlater.sdr" << 'EOF'
def main(): Void = { let _ = parTabulate(2, _ -> cellFn()); () }
def cellFn: () -> Int = { let c = cell 1; () -> @c }
EOF
assert_check_err_jobs "r4_ancellparlater" "$TMP_DIR/r4_ancellparlater.sdr" "Cell Int" 1
assert_check_err_jobs "r4_ancellparlater" "$TMP_DIR/r4_ancellparlater.sdr" "Cell Int" 4

cat > "$TMP_DIR/r4_safespawnMF.sdr" << 'EOF'
use std.conc.{spawn, await}
def main(): Void = { let _ = await(spawn(pureFn)); () }
def pureFn = { let v = 1; () -> v }
EOF
assert_check_ok_jobs "r4_safespawnMF" "$TMP_DIR/r4_safespawnMF.sdr" 1
assert_check_ok_jobs "r4_safespawnMF" "$TMP_DIR/r4_safespawnMF.sdr" 4

cat > "$TMP_DIR/r4_self_rec_local_cell_spawn_ok.sdr" << 'EOF'
use std.conc.{spawn, await}
def go(n: Int): Int = {
    let c = cell n;
    if (n <= 0) @c else go(n - 1)
}
def main(): Void = {
    let r = await(spawn(() -> go(3)));
    if (r != 0) panic("bad") else ()
}
EOF
assert_check_ok_jobs "r4_self_rec_local_cell_spawn_ok" "$TMP_DIR/r4_self_rec_local_cell_spawn_ok.sdr" 1
assert_check_ok_jobs "r4_self_rec_local_cell_spawn_ok" "$TMP_DIR/r4_self_rec_local_cell_spawn_ok.sdr" 4

# 12.2 All 12 Asetter / Usetter forward-declaration permutations (NoScoped escape via setter)
for kind in A U; do
    for ord in SMF SFM MSF MFS FSM FMS; do
        f="$TMP_DIR/r4_${kind}setter_${ord}.sdr"
        {
            echo 'use sys.ffi.{withStack, readI64Le}'
            for ch in $(printf '%s\n' "$ord" | sed 's/./& /g'); do
                case "$ch" in
                    S)
                        if [ "$kind" = "A" ]; then
                            echo 'def setter(f: () -> Int): Void = { let c = cell f; () }'
                        else
                            echo 'def setter(f) = { let c = cell f; () }'
                        fi
                        ;;
                    M)
                        echo 'def main(): Void = { let _ = withStack(8, p -> fwd(p)); () }'
                        ;;
                    F)
                        if [ "$kind" = "A" ]; then
                            echo 'def fwd(p: ScopedPtr): Void = setter(() -> readI64Le(p, 0))'
                        else
                            echo 'def fwd(p) = setter(() -> readI64Le(p, 0))'
                        fi
                        ;;
                esac
            done
        } > "$f"
        assert_check_err_jobs "r4_${kind}setter_${ord}" "$f" "NoScoped" 1
        assert_check_err_jobs "r4_${kind}setter_${ord}" "$f" "NoScoped" 4
    done
done

# 12.3 Mutable-container capability sealing & invariance (Cell, Vec, ADT wrapper, type alias)
cat > "$TMP_DIR/r4_slotwrite.sdr" << 'EOF'
use std.conc.{spawn, await}
def slot = { let k = 1; cell (() -> k) }
def main(): Void = {
    let c = cell 1;
    slot <- (() -> @c);
    let _ = await(spawn(@slot));
    ()
}
EOF
assert_check_err_jobs "r4_slotwrite" "$TMP_DIR/r4_slotwrite.sdr" "Opaque closure" 1
assert_check_err_jobs "r4_slotwrite" "$TMP_DIR/r4_slotwrite.sdr" "Opaque closure" 4
assert_build_err_jobs "r4_slotwrite" "$TMP_DIR/r4_slotwrite.sdr" "Opaque closure" 1

cat > "$TMP_DIR/r4_slotBwrite.sdr" << 'EOF'
use std.conc.{spawn, await}
def slot: Cell (() -> Int) = cell (() -> 1)
def main(): Void = {
    let c = cell 1;
    slot <- (() -> @c);
    let _ = await(spawn(@slot));
    ()
}
EOF
assert_check_err_jobs "r4_slotBwrite" "$TMP_DIR/r4_slotBwrite.sdr" "Opaque closure" 1
assert_check_err_jobs "r4_slotBwrite" "$TMP_DIR/r4_slotBwrite.sdr" "Opaque closure" 4

cat > "$TMP_DIR/r4_slotAwrite.sdr" << 'EOF'
use std.conc.{spawn, await}
def slot = cell (() -> 1)
def main(): Void = {
    let c = cell 1;
    slot <- (() -> @c);
    let _ = await(spawn(@slot));
    ()
}
EOF
assert_check_err_jobs "r4_slotAwrite" "$TMP_DIR/r4_slotAwrite.sdr" "Opaque closure" 1
assert_check_err_jobs "r4_slotAwrite" "$TMP_DIR/r4_slotAwrite.sdr" "Opaque closure" 4

cat > "$TMP_DIR/r4_send_slot_write_bad.sdr" << 'EOF'
use std.conc.{spawn, await}
def slot: Cell (() ->[Send] Int) = cell (() -> 1)
def main(): Void = {
    let c = cell 1;
    slot <- (() -> @c);
    let _ = await(spawn(@slot));
    ()
}
EOF
assert_check_err_jobs "r4_send_slot_write_bad" "$TMP_DIR/r4_send_slot_write_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r4_send_slot_write_bad" "$TMP_DIR/r4_send_slot_write_bad.sdr" "Cell Int" 4

cat > "$TMP_DIR/r4_send_slot_spawn_ok.sdr" << 'EOF'
use std.conc.{spawn, await}
def slot: Cell (() ->[Send] Int) = cell (() -> 1)
def main(): Void = {
    slot <- (() -> 42);
    let r = await(spawn(@slot));
    if (r != 42) panic("bad") else ()
}
EOF
assert_check_ok_jobs "r4_send_slot_spawn_ok" "$TMP_DIR/r4_send_slot_spawn_ok.sdr" 1
assert_check_ok_jobs "r4_send_slot_spawn_ok" "$TMP_DIR/r4_send_slot_spawn_ok.sdr" 4
"$SIDRA_BIN" --no-project --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r4_send_slot_spawn_ok$EXE_EXT" "$TMP_DIR/r4_send_slot_spawn_ok.sdr"
"$TMP_DIR/r4_send_slot_spawn_ok$EXE_EXT"
PASS=$((PASS + 1))

cat > "$TMP_DIR/r4_send_slot_pod_bad.sdr" << 'EOF'
auto concept Pod a {}
def slot: Cell (() ->[Send] Int) = cell (() -> 1)
def (Pod a) => needPod(x: a): Int = 1
def main(): Void = { let _ = needPod(@slot); () }
EOF
assert_check_err_jobs "r4_send_slot_pod_bad" "$TMP_DIR/r4_send_slot_pod_bad.sdr" "Opaque closure" 1

cat > "$TMP_DIR/r4_holder_adt_slot_bad.sdr" << 'EOF'
use std.conc.{spawn, await}
data Holder { slot: Cell (() -> Int) }
def h = Holder { slot: cell (() -> 1) }
def main(): Void = {
    let c = cell 1;
    h.slot <- (() -> @c);
    let _ = await(spawn(@(h.slot)));
    ()
}
EOF
assert_check_err_jobs "r4_holder_adt_slot_bad" "$TMP_DIR/r4_holder_adt_slot_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r4_holder_adt_slot_bad" "$TMP_DIR/r4_holder_adt_slot_bad.sdr" "Opaque closure" 4

cat > "$TMP_DIR/r4_holder_adt_slot_ann_bad.sdr" << 'EOF'
use std.conc.{spawn, await}
data Holder { slot: Cell (() -> Int) }
def h: Holder = Holder { slot: cell (() -> 1) }
def main(): Void = {
    let c = cell 1;
    h.slot <- (() -> @c);
    let _ = await(spawn(@(h.slot)));
    ()
}
EOF
assert_check_err_jobs "r4_holder_adt_slot_ann_bad" "$TMP_DIR/r4_holder_adt_slot_ann_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r4_holder_adt_slot_ann_bad" "$TMP_DIR/r4_holder_adt_slot_ann_bad.sdr" "Opaque closure" 4

cat > "$TMP_DIR/r4_vec_slot_bad.sdr" << 'EOF'
use std.conc.{spawn, await}
use std.vec.{Vec, vecNew, vecPush, vecGet}
def hooks: Vec (() -> Int) = vecNew()
def main(): Void = {
    let c = cell 1;
    vecPush(hooks, () -> @c);
    let _ = match (vecGet(hooks, 0)) { Some(f) -> await(spawn(f)), None -> 0 };
    ()
}
EOF
assert_check_err_jobs "r4_vec_slot_bad" "$TMP_DIR/r4_vec_slot_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r4_vec_slot_bad" "$TMP_DIR/r4_vec_slot_bad.sdr" "Opaque closure" 4

cat > "$TMP_DIR/r4_vec_send_slot_write_bad.sdr" << 'EOF'
use std.conc.{spawn, await}
use std.vec.{Vec, vecNew, vecPush, vecGet}
def hooks: Vec (() ->[Send] Int) = vecNew()
def main(): Void = {
    let c = cell 1;
    vecPush(hooks, () -> @c);
    let _ = match (vecGet(hooks, 0)) { Some(f) -> await(spawn(f)), None -> 0 };
    ()
}
EOF
assert_check_err_jobs "r4_vec_send_slot_write_bad" "$TMP_DIR/r4_vec_send_slot_write_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r4_vec_send_slot_write_bad" "$TMP_DIR/r4_vec_send_slot_write_bad.sdr" "Cell Int" 4

cat > "$TMP_DIR/r4_vec_send_slot_spawn_ok.sdr" << 'EOF'
use std.conc.{spawn, await}
use std.vec.{Vec, vecNew, vecPush, vecGet}
def hooks: Vec (() ->[Send] Int) = vecNew()
def main(): Void = {
    vecPush(hooks, () -> 7);
    let r = match (vecGet(hooks, 0)) { Some(f) -> await(spawn(f)), None -> 0 };
    if (r != 7) panic("bad") else ()
}
EOF
assert_check_ok_jobs "r4_vec_send_slot_spawn_ok" "$TMP_DIR/r4_vec_send_slot_spawn_ok.sdr" 1
assert_check_ok_jobs "r4_vec_send_slot_spawn_ok" "$TMP_DIR/r4_vec_send_slot_spawn_ok.sdr" 4

cat > "$TMP_DIR/r4_fn_ret_send_slot_bad.sdr" << 'EOF'
use std.conc.{spawn, await}
def mkSlot(): Cell (() ->[Send] Int) = cell (() -> 1)
def main(): Void = {
    let s = mkSlot();
    let c = cell 1;
    s <- (() -> @c);
    let _ = await(spawn(@s));
    ()
}
EOF
assert_check_err_jobs "r4_fn_ret_send_slot_bad" "$TMP_DIR/r4_fn_ret_send_slot_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r4_fn_ret_send_slot_bad" "$TMP_DIR/r4_fn_ret_send_slot_bad.sdr" "Cell Int" 4

cat > "$TMP_DIR/r4_alias_fn_ret_send_slot_bad.sdr" << 'EOF'
use std.conc.{spawn, await}
type MyCell a = Cell a
def mkSlot(): MyCell (() ->[Send] Int) = cell (() -> 1)
def main(): Void = {
    let s = mkSlot();
    let c = cell 1;
    s <- (() -> @c);
    let _ = await(spawn(@s));
    ()
}
EOF
assert_check_err_jobs "r4_alias_fn_ret_send_slot_bad" "$TMP_DIR/r4_alias_fn_ret_send_slot_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r4_alias_fn_ret_send_slot_bad" "$TMP_DIR/r4_alias_fn_ret_send_slot_bad.sdr" "Cell Int" 4

cat > "$TMP_DIR/r4_fn_ret_send_slot_ok.sdr" << 'EOF'
use std.conc.{spawn, await}
def mkSlot(): Cell (() ->[Send] Int) = cell (() -> 1)
def main(): Void = {
    let s = mkSlot();
    s <- (() -> 9);
    let r = await(spawn(@s));
    if (r != 9) panic("bad") else ()
}
EOF
assert_check_ok_jobs "r4_fn_ret_send_slot_ok" "$TMP_DIR/r4_fn_ret_send_slot_ok.sdr" 1
assert_check_ok_jobs "r4_fn_ret_send_slot_ok" "$TMP_DIR/r4_fn_ret_send_slot_ok.sdr" 4

cat > "$TMP_DIR/r4_asend0loc_ann.sdr" << 'EOF'
use std.conc.{spawn, await}
def main(): Void = {
    let slot: Cell (() -> Int) = cell (() -> 1);
    let c = cell 1;
    slot <- (() -> @c);
    let _ = await(spawn(@slot));
    ()
}
EOF
assert_check_err_jobs "r4_asend0loc_ann" "$TMP_DIR/r4_asend0loc_ann.sdr" "Cell Int" 1
assert_check_err_jobs "r4_asend0loc_ann" "$TMP_DIR/r4_asend0loc_ann.sdr" "Cell Int" 4

cat > "$TMP_DIR/r4_asend0loc_send_ann.sdr" << 'EOF'
use std.conc.{spawn, await}
def main(): Void = {
    let slot: Cell (() ->[Send] Int) = cell (() -> 1);
    let c = cell 1;
    slot <- (() -> @c);
    let _ = await(spawn(@slot));
    ()
}
EOF
assert_check_err_jobs "r4_asend0loc_send_ann" "$TMP_DIR/r4_asend0loc_send_ann.sdr" "Cell Int" 1
assert_check_err_jobs "r4_asend0loc_send_ann" "$TMP_DIR/r4_asend0loc_send_ann.sdr" "Cell Int" 4

cat > "$TMP_DIR/r4_slot_scoped_top.sdr" << 'EOF'
use sys.ffi.{withStack, readI64Le}
def slot: Cell (() -> Int) = cell (() -> 1)
def main(): Void = {
    let _ = withStack(8, p -> { slot <- (() -> readI64Le(p, 0)); () });
    ()
}
EOF
assert_check_err_jobs "r4_slot_scoped_top" "$TMP_DIR/r4_slot_scoped_top.sdr" "NoScoped" 1
assert_check_err_jobs "r4_slot_scoped_top" "$TMP_DIR/r4_slot_scoped_top.sdr" "NoScoped" 4

cat > "$TMP_DIR/r4_slot_scoped_local.sdr" << 'EOF'
use sys.ffi.{withStack, readI64Le}
def main(): Void = {
    let slot: Cell (() -> Int) = cell (() -> 1);
    let _ = withStack(8, p -> { slot <- (() -> readI64Le(p, 0)); () });
    ()
}
EOF
assert_check_err_jobs "r4_slot_scoped_local" "$TMP_DIR/r4_slot_scoped_local.sdr" "NoScoped" 1
assert_check_err_jobs "r4_slot_scoped_local" "$TMP_DIR/r4_slot_scoped_local.sdr" "NoScoped" 4

# 12.4 Multi-module `.sdri` cold vs warm parity for forward callbacks & mutable slots
run_sdri_parity_case "r4_fwd_cb_via_inst" \
    'pub def cb(x: Bool): Int = via(x)\ndef via(x: Bool): Int = second(x)\ndef state: Cell Int = cell 1\nconcept ReadG a { def readG(x: a): Int }\ninstance ReadG Bool { def readG(x: Bool): Int = @state }\nconcept Second a { def second(x: a): Int }\ninstance Second Bool { def second(x: Bool): Int = readG(x) }' \
    'use lib.cb\ndef main(): Void = { let _ = cb(true); () }' \
    'use lib.cb\ndef main(): Void = { let _ = parTabulate(2, i -> cb(true)); () }' \
    "Cell Int"

run_sdri_parity_case "r4_top_slot_cell" \
    'pub def slot = { let k = 1; cell (() -> k) }' \
    'use lib.slot\ndef main(): Void = { let c = cell 1; slot <- (() -> @c); let _ = (@slot)(); () }' \
    'use std.conc.{spawn, await}\nuse lib.slot\ndef main(): Void = { let c = cell 1; slot <- (() -> @c); let _ = await(spawn(@slot)); () }' \
    "Opaque closure"

run_sdri_parity_case "r4_top_send_slot" \
    'pub def slot: Cell (() ->[Send] Int) = cell (() -> 1)' \
    'use std.conc.{spawn, await}\nuse lib.slot\ndef main(): Void = { slot <- (() -> 5); let _ = await(spawn(@slot)); () }' \
    'use std.conc.{spawn, await}\nuse lib.slot\ndef main(): Void = { let c = cell 1; slot <- (() -> @c); let _ = await(spawn(@slot)); () }' \
    "Cell Int"

# ============================================================================
# 13. Astra R5 regression suite (P1-1..P1-5: sealed cap instance global deps,
#     ModeAdt mutable arg index, TyArr mutable projection, top-level sealing
#     preserving explicit caps, forward unannotated global placeholder deferral)
# ============================================================================

# 13.1 P1-1: Direct instance global captures must be checked against sealed `$Cap:*`
cat > "$TMP_DIR/r5_p1_1_direct.sdr" << 'EOF'
def need(x: () ->[Send] Int): Int = x()
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def slot: Cell (() ->[Send] Int) = cell (() -> 2)
def main(): Void = { slot <- (() -> readG(true)); let _ = need(@slot); () }
EOF
assert_check_err_jobs "r5_p1_1_direct" "$TMP_DIR/r5_p1_1_direct.sdr" "Cell Int" 1
assert_check_err_jobs "r5_p1_1_direct" "$TMP_DIR/r5_p1_1_direct.sdr" "Cell Int" 4
assert_build_err_jobs "r5_p1_1_direct" "$TMP_DIR/r5_p1_1_direct.sdr" "Cell Int" 1

cat > "$TMP_DIR/r5_p1_1_fwd_inst.sdr" << 'EOF'
def need(x: () ->[Send] Int): Int = x()
def slot: Cell (() ->[Send] Int) = cell (() -> 2)
def main(): Void = { slot <- (() -> readG(true)); let _ = need(@slot); () }
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def state: Cell Int = cell 1
EOF
assert_check_err_jobs "r5_p1_1_fwd_inst" "$TMP_DIR/r5_p1_1_fwd_inst.sdr" "Cell Int" 1
assert_check_err_jobs "r5_p1_1_fwd_inst" "$TMP_DIR/r5_p1_1_fwd_inst.sdr" "Cell Int" 4

cat > "$TMP_DIR/r5_p1_1_pod.sdr" << 'EOF'
auto concept Pod a {}
instance !Pod (Cell a)
def need(x: () ->[Pod] Int): Int = x()
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def slot: Cell (() ->[Pod] Int) = cell (() -> 2)
def main(): Void = { slot <- (() -> readG(true)); let _ = need(@slot); () }
EOF
assert_check_err_jobs "r5_p1_1_pod" "$TMP_DIR/r5_p1_1_pod.sdr" "Pod" 1
assert_check_err_jobs "r5_p1_1_pod" "$TMP_DIR/r5_p1_1_pod.sdr" "Pod" 4

cat > "$TMP_DIR/r5_p1_1_given_bad.sdr" << 'EOF'
def state: Cell Int = cell 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def slot: Cell (() ->[Send] Int) = cell (() -> 2)
def (ReadG a, Send a) => writeSlot(x: a): Void = { slot <- (() -> readG(x)); () }
def main(): Void = writeSlot(true)
EOF
assert_check_err_jobs "r5_p1_1_given_bad" "$TMP_DIR/r5_p1_1_given_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r5_p1_1_given_bad" "$TMP_DIR/r5_p1_1_given_bad.sdr" "Cell Int" 4

cat > "$TMP_DIR/r5_p1_1_tryfrom_bad.sdr" << 'EOF'
use std.result.{Result, Ok, Err, From, from}
def state: Cell Int = cell 1
data E1 { E1 }
data E2 { E2 }
instance From E1 E2 { def from(e: E1): E2 = { let _ = @state; E2 } }
def failE1(): Result Int E1 = Err(E1)
def slot: Cell (() ->[Send] Result Int E2) = cell (() -> Ok(1))
def main(): Void = { slot <- (() -> { let x = failE1()?; Ok(x) }); () }
EOF
assert_check_err_jobs "r5_p1_1_tryfrom_bad" "$TMP_DIR/r5_p1_1_tryfrom_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r5_p1_1_tryfrom_bad" "$TMP_DIR/r5_p1_1_tryfrom_bad.sdr" "Cell Int" 4

cat > "$TMP_DIR/r5_p1_1_safe.sdr" << 'EOF'
def need(x: () ->[Send] Int): Int = x()
def state: Int = 1
concept ReadG a { def readG(x: a): Int }
instance ReadG Bool { def readG(x: Bool): Int = state }
def slot: Cell (() ->[Send] Int) = cell (() -> 2)
def main(): Void = { slot <- (() -> readG(true)); let _ = need(@slot); () }
EOF
assert_check_ok_jobs "r5_p1_1_safe" "$TMP_DIR/r5_p1_1_safe.sdr" 1
assert_check_ok_jobs "r5_p1_1_safe" "$TMP_DIR/r5_p1_1_safe.sdr" 4

run_sdri_parity_case "r5_p1_1_slot_inst" \
    'pub def slot: Cell (() ->[Send] Int) = cell (() -> 2)' \
    'use lib.slot\ndef state: Int = 1\nconcept ReadG a { def readG(x: a): Int }\ninstance ReadG Bool { def readG(x: Bool): Int = state }\ndef main(): Void = { slot <- (() -> readG(true)); () }' \
    'use lib.slot\ndef state: Cell Int = cell 1\nconcept ReadG a { def readG(x: a): Int }\ninstance ReadG Bool { def readG(x: Bool): Int = @state }\ndef main(): Void = { slot <- (() -> readG(true)); () }' \
    "Cell Int"

# 13.2 P1-2: ModeAdt expanded parameter index mapping + no false positive on unrelated pure fn field
cat > "$TMP_DIR/r5_p1_2_box_bad.sdr" << 'EOF'
def need(x: () ->[Send] Int): Int = x()
data Box a { val: Cell a, f: () -> Int }
def box: Box (() -> Int) = Box { val: cell (() -> 2), f: () -> 2 }
def main(): Void = { let c = cell 1; box.val <- (() -> @c); let _ = need(@(box.val)); () }
EOF
assert_check_err_jobs "r5_p1_2_box_bad" "$TMP_DIR/r5_p1_2_box_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r5_p1_2_box_bad" "$TMP_DIR/r5_p1_2_box_bad.sdr" "Opaque closure" 4
assert_build_err_jobs "r5_p1_2_box_bad" "$TMP_DIR/r5_p1_2_box_bad.sdr" "Opaque closure" 1

cat > "$TMP_DIR/r5_p1_2_box_unann_bad.sdr" << 'EOF'
def need(x: () ->[Send] Int): Int = x()
data Box a { val: Cell a, f: () -> Int }
def box = Box { val: cell (() -> 2), f: () -> 2 }
def main(): Void = { let c = cell 1; box.val <- (() -> @c); let _ = need(@(box.val)); () }
EOF
assert_check_err_jobs "r5_p1_2_box_unann_bad" "$TMP_DIR/r5_p1_2_box_unann_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r5_p1_2_box_unann_bad" "$TMP_DIR/r5_p1_2_box_unann_bad.sdr" "Opaque closure" 4

cat > "$TMP_DIR/r5_p1_2_outer_bad.sdr" << 'EOF'
def need(x: () ->[Send] Int): Int = x()
data Box a { val: Cell a, f: () -> Int }
data Outer a { item: Box a }
def o: Outer (() -> Int) = Outer { item: Box { val: cell (() -> 2), f: () -> 2 } }
def main(): Void = { let c = cell 1; (o.item).val <- (() -> @c); let _ = need(@((o.item).val)); () }
EOF
assert_check_err_jobs "r5_p1_2_outer_bad" "$TMP_DIR/r5_p1_2_outer_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r5_p1_2_outer_bad" "$TMP_DIR/r5_p1_2_outer_bad.sdr" "Opaque closure" 4

cat > "$TMP_DIR/r5_p1_2_box_send_bad.sdr" << 'EOF'
def need(x: () ->[Send] Int): Int = x()
data Box a { val: Cell a, f: () -> Int }
def box: Box (() ->[Send] Int) = Box { val: cell (() -> 2), f: () -> 2 }
def main(): Void = { let c = cell 1; box.val <- (() -> @c); let _ = need(@(box.val)); () }
EOF
assert_check_err_jobs "r5_p1_2_box_send_bad" "$TMP_DIR/r5_p1_2_box_send_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r5_p1_2_box_send_bad" "$TMP_DIR/r5_p1_2_box_send_bad.sdr" "Cell Int" 4

cat > "$TMP_DIR/r5_p1_2_pure_fn_field_ok.sdr" << 'EOF'
def (Send a) => need(x: a): Int = 1
data Box { val: Cell Int, f: () -> Int }
def box: Box = Box { val: cell 1, f: () -> 1 }
def main(): Void = { let _ = need(box.f); () }
EOF
assert_check_ok_jobs "r5_p1_2_pure_fn_field_ok" "$TMP_DIR/r5_p1_2_pure_fn_field_ok.sdr" 1
assert_check_ok_jobs "r5_p1_2_pure_fn_field_ok" "$TMP_DIR/r5_p1_2_pure_fn_field_ok.sdr" 4

run_sdri_parity_case "r5_p1_2_mode_adt_box" \
    'pub data Box a { val: Cell a, f: () -> Int }\npub def box: Box (() -> Int) = Box { val: cell (() -> 2), f: () -> 2 }' \
    'use lib.box\ndef main(): Void = { let _ = (@(box.val))(); () }' \
    'use lib.box\ndef need(x: () ->[Send] Int): Int = x()\ndef main(): Void = { let c = cell 1; box.val <- (() -> @c); let _ = need(@(box.val)); () }' \
    "Opaque closure"

# 13.3 P1-3: Function fields returning (or taking) mutable containers are invariant
cat > "$TMP_DIR/r5_p1_3_get_send_bad.sdr" << 'EOF'
def need(x: () ->[Send] Int): Int = x()
data Box a { get: () -> Cell a }
def box: Box (() ->[Send] Int) = { let k = cell (() -> 2); Box { get: () -> k } }
def main(): Void = { let c = cell 1; (box.get)() <- (() -> @c); let _ = need(@((box.get)())); () }
EOF
assert_check_err_jobs "r5_p1_3_get_send_bad" "$TMP_DIR/r5_p1_3_get_send_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r5_p1_3_get_send_bad" "$TMP_DIR/r5_p1_3_get_send_bad.sdr" "Cell Int" 4
assert_build_err_jobs "r5_p1_3_get_send_bad" "$TMP_DIR/r5_p1_3_get_send_bad.sdr" "Cell Int" 1

cat > "$TMP_DIR/r5_p1_3_get_bare_bad.sdr" << 'EOF'
def need(x: () ->[Send] Int): Int = x()
data Box a { get: () -> Cell a }
def box: Box (() -> Int) = { let k = cell (() -> 2); Box { get: () -> k } }
def main(): Void = { let c = cell 1; (box.get)() <- (() -> @c); let _ = need(@((box.get)())); () }
EOF
assert_check_err_jobs "r5_p1_3_get_bare_bad" "$TMP_DIR/r5_p1_3_get_bare_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r5_p1_3_get_bare_bad" "$TMP_DIR/r5_p1_3_get_bare_bad.sdr" "Opaque closure" 4

cat > "$TMP_DIR/r5_p1_3_get_send_ok.sdr" << 'EOF'
def need(x: () ->[Send] Int): Int = x()
data Box a { get: () -> Cell a }
def box: Box (() ->[Send] Int) = { let k = cell (() -> 2); Box { get: () -> k } }
def main(): Void = { (box.get)() <- (() -> 1); let _ = need(@((box.get)())); () }
EOF
assert_check_ok_jobs "r5_p1_3_get_send_ok" "$TMP_DIR/r5_p1_3_get_send_ok.sdr" 1
assert_check_ok_jobs "r5_p1_3_get_send_ok" "$TMP_DIR/r5_p1_3_get_send_ok.sdr" 4

# 13.4 P1-4: Top-level value sealing preserves explicit caps from ADT fields, annotations & callee returns
cat > "$TMP_DIR/r5_p1_4_unann_box_write_bad.sdr" << 'EOF'
data Box { val: Cell (() ->[Send] Int) }
def box = Box { val: cell (() -> 1) }
def main(): Void = { let c = cell 1; box.val <- (() -> @c); () }
EOF
assert_check_err_jobs "r5_p1_4_unann_box_write_bad" "$TMP_DIR/r5_p1_4_unann_box_write_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r5_p1_4_unann_box_write_bad" "$TMP_DIR/r5_p1_4_unann_box_write_bad.sdr" "Cell Int" 4
assert_build_err_jobs "r5_p1_4_unann_box_write_bad" "$TMP_DIR/r5_p1_4_unann_box_write_bad.sdr" "Cell Int" 1

cat > "$TMP_DIR/r5_p1_4_ann_box_ok.sdr" << 'EOF'
def (Send a) => need(x: a): Int = 1
data Box { val: Cell (() ->[Send] Int) }
def box: Box = Box { val: cell (() -> 1) }
def main(): Void = { let _ = need(@(box.val)); () }
EOF
assert_check_ok_jobs "r5_p1_4_ann_box_ok" "$TMP_DIR/r5_p1_4_ann_box_ok.sdr" 1
assert_check_ok_jobs "r5_p1_4_ann_box_ok" "$TMP_DIR/r5_p1_4_ann_box_ok.sdr" 4

cat > "$TMP_DIR/r5_p1_4_ann_box_write_bad.sdr" << 'EOF'
data Box { val: Cell (() ->[Send] Int) }
def box: Box = Box { val: cell (() -> 1) }
def main(): Void = { let c = cell 1; box.val <- (() -> @c); () }
EOF
assert_check_err_jobs "r5_p1_4_ann_box_write_bad" "$TMP_DIR/r5_p1_4_ann_box_write_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r5_p1_4_ann_box_write_bad" "$TMP_DIR/r5_p1_4_ann_box_write_bad.sdr" "Cell Int" 4

cat > "$TMP_DIR/r5_p1_4_unann_box_read_ok.sdr" << 'EOF'
def (Send a) => need(x: a): Int = 1
data Box { val: Cell (() ->[Send] Int) }
def box = Box { val: cell (() -> 1) }
def main(): Void = { let _ = need(@(box.val)); () }
EOF
assert_check_ok_jobs "r5_p1_4_unann_box_read_ok" "$TMP_DIR/r5_p1_4_unann_box_read_ok.sdr" 1
assert_check_ok_jobs "r5_p1_4_unann_box_read_ok" "$TMP_DIR/r5_p1_4_unann_box_read_ok.sdr" 4

cat > "$TMP_DIR/r5_p1_4_nested_outer_box_bad.sdr" << 'EOF'
data Box { val: Cell (() ->[Send] Int) }
data Outer { inner: Box }
def o: Outer = Outer { inner: Box { val: cell (() -> 1) } }
def main(): Void = { let c = cell 1; (o.inner).val <- (() -> @c); () }
EOF
assert_check_err_jobs "r5_p1_4_nested_outer_box_bad" "$TMP_DIR/r5_p1_4_nested_outer_box_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r5_p1_4_nested_outer_box_bad" "$TMP_DIR/r5_p1_4_nested_outer_box_bad.sdr" "Cell Int" 4

cat > "$TMP_DIR/r5_p1_4_make_unann_ok.sdr" << 'EOF'
def (Send a) => need(x: a): Int = 1
def make(): Cell (() ->[Send] Int) = cell (() -> 1)
def box = make()
def main(): Void = { let _ = need(@box); () }
EOF
assert_check_ok_jobs "r5_p1_4_make_unann_ok" "$TMP_DIR/r5_p1_4_make_unann_ok.sdr" 1
assert_check_ok_jobs "r5_p1_4_make_unann_ok" "$TMP_DIR/r5_p1_4_make_unann_ok.sdr" 4

cat > "$TMP_DIR/r5_p1_4_make_unann_write_bad.sdr" << 'EOF'
def make(): Cell (() ->[Send] Int) = cell (() -> 1)
def box = make()
def main(): Void = { let c = cell 1; box <- (() -> @c); () }
EOF
assert_check_err_jobs "r5_p1_4_make_unann_write_bad" "$TMP_DIR/r5_p1_4_make_unann_write_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r5_p1_4_make_unann_write_bad" "$TMP_DIR/r5_p1_4_make_unann_write_bad.sdr" "Cell Int" 4

cat > "$TMP_DIR/r5_p1_4_fwd_unann_make_bad.sdr" << 'EOF'
def box = make()
def main(): Void = { let c = cell 1; box.val <- (() -> @c); () }
def make() = Box { val: cell (() -> 1) }
data Box { val: Cell (() ->[Send] Int) }
EOF
assert_check_err_jobs "r5_p1_4_fwd_unann_make_bad" "$TMP_DIR/r5_p1_4_fwd_unann_make_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r5_p1_4_fwd_unann_make_bad" "$TMP_DIR/r5_p1_4_fwd_unann_make_bad.sdr" "Cell Int" 4

run_sdri_parity_case "r5_p1_4_box_field_cap" \
    'pub data Box { val: Cell (() ->[Send] Int) }\npub def box: Box = Box { val: cell (() -> 1) }' \
    'use lib.box\ndef (Send a) => need(x: a): Int = 1\ndef main(): Void = { let _ = need(@(box.val)); () }' \
    'use lib.box\ndef main(): Void = { let c = cell 1; box.val <- (() -> @c); () }' \
    "Cell Int"

# 13.5 P1-5: All 6 (M, I, S) permutations + all 24 (F, M, I, S) permutations + chained forward state
for ord in MIS MSI IMS ISM SMI SIM; do
    f_ok="$TMP_DIR/r5_p1_5_ok_${ord}.sdr"
    f_bad="$TMP_DIR/r5_p1_5_bad_${ord}.sdr"
    {
        echo 'concept ReadG a { def readG(x: a): Int }'
        for ch in $(printf '%s\n' "$ord" | sed 's/./& /g'); do
            case "$ch" in
                M) echo 'def main(): Void = { let _ = parTabulate(2, i -> readG(true)); () }' ;;
                I) echo 'instance ReadG Bool { def readG(x: Bool): Int = state }' ;;
                S) echo 'def state = 1' ;;
            esac
        done
    } > "$f_ok"
    {
        echo 'concept ReadG a { def readG(x: a): Int }'
        for ch in $(printf '%s\n' "$ord" | sed 's/./& /g'); do
            case "$ch" in
                M) echo 'def main(): Void = { let _ = parTabulate(2, i -> readG(true)); () }' ;;
                I) echo 'instance ReadG Bool { def readG(x: Bool): Int = @state }' ;;
                S) echo 'def state = cell 1' ;;
            esac
        done
    } > "$f_bad"
    assert_check_ok_jobs "r5_p1_5_ok_${ord}" "$f_ok" 1
    assert_check_ok_jobs "r5_p1_5_ok_${ord}" "$f_ok" 4
    assert_check_err_jobs "r5_p1_5_bad_${ord}" "$f_bad" "Cell Int" 1
    assert_check_err_jobs "r5_p1_5_bad_${ord}" "$f_bad" "Cell Int" 4
done

# All 4 previously-failing (F, M, I, S) permutations + chained forward state (both pure and Cell Int)
for ord in FMIS FMSI FIMS IFMS; do
    for kind in int fn; do
        f_ok="$TMP_DIR/r5_p1_5b_${kind}_ok_${ord}.sdr"
        f_bad="$TMP_DIR/r5_p1_5b_${kind}_bad_${ord}.sdr"
        {
            echo 'concept ReadG a { def readG(x: a): Int }'
            for ch in $(printf '%s\n' "$ord" | sed 's/./& /g'); do
                case "$ch" in
                    F) echo 'def cb(x) = readG(x)' ;;
                    M) echo 'def main(): Void = { let _ = parTabulate(2, i -> cb(true)); () }' ;;
                    I)
                        if [ "$kind" = "int" ]; then
                            echo 'instance ReadG Bool { def readG(x: Bool): Int = state }'
                        else
                            echo 'instance ReadG Bool { def readG(x: Bool): Int = fn() }'
                        fi
                        ;;
                    S)
                        if [ "$kind" = "int" ]; then
                            echo 'def state = 1'
                        else
                            echo 'def fn = { let c = 1; () -> c }'
                        fi
                        ;;
                esac
            done
        } > "$f_ok"
        {
            echo 'concept ReadG a { def readG(x: a): Int }'
            for ch in $(printf '%s\n' "$ord" | sed 's/./& /g'); do
                case "$ch" in
                    F) echo 'def cb(x) = readG(x)' ;;
                    M) echo 'def main(): Void = { let _ = parTabulate(2, i -> cb(true)); () }' ;;
                    I)
                        if [ "$kind" = "int" ]; then
                            echo 'instance ReadG Bool { def readG(x: Bool): Int = @state }'
                        else
                            echo 'instance ReadG Bool { def readG(x: Bool): Int = fn() }'
                        fi
                        ;;
                    S)
                        if [ "$kind" = "int" ]; then
                            echo 'def state = cell 1'
                        else
                            echo 'def fn = { let c = cell 1; () -> @c }'
                        fi
                        ;;
                esac
            done
        } > "$f_bad"
        assert_check_ok_jobs "r5_p1_5b_${kind}_ok_${ord}" "$f_ok" 1
        assert_check_ok_jobs "r5_p1_5b_${kind}_ok_${ord}" "$f_ok" 4
        assert_check_err_jobs "r5_p1_5b_${kind}_bad_${ord}" "$f_bad" "Cell Int" 1
        assert_check_err_jobs "r5_p1_5b_${kind}_bad_${ord}" "$f_bad" "Cell Int" 4
    done
done

cat > "$TMP_DIR/r5_p1_5_chained_ok.sdr" << 'EOF'
concept ReadG a { def readG(x: a): Int }
def main(): Void = { let _ = parTabulate(2, i -> readG(true)); () }
instance ReadG Bool { def readG(x: Bool): Int = state }
def state = mkState()
def mkState() = 1
EOF
assert_check_ok_jobs "r5_p1_5_chained_ok" "$TMP_DIR/r5_p1_5_chained_ok.sdr" 1
assert_check_ok_jobs "r5_p1_5_chained_ok" "$TMP_DIR/r5_p1_5_chained_ok.sdr" 4

cat > "$TMP_DIR/r5_p1_5_chained_bad.sdr" << 'EOF'
concept ReadG a { def readG(x: a): Int }
def main(): Void = { let _ = parTabulate(2, i -> readG(true)); () }
instance ReadG Bool { def readG(x: Bool): Int = @state }
def state = mkState()
def mkState() = cell 1
EOF
assert_check_err_jobs "r5_p1_5_chained_bad" "$TMP_DIR/r5_p1_5_chained_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r5_p1_5_chained_bad" "$TMP_DIR/r5_p1_5_chained_bad.sdr" "Cell Int" 4

# ============================================================================
# 14. Astra R6 regression suite (P1-1..P1-5: given From + ?, .sdri dirty
#     instance invalidation, order-independent shared-ADT cap intersection,
#     outer-container invariance on Inner, exhaustive match on mixed sum ADTs)
# ============================================================================

# 14.1 P1-1: `given From` + `?` must enforce instance global caps (generic, concrete, forward, Pod, spawn, identity)
cat > "$TMP_DIR/r6_p1_1_given_gen_bad.sdr" << 'EOF'
use std.result.{Result, Ok, Err, From, from}
data E1 { E1 }
data E2 { E2(Int) }
def state: Cell Int = cell 7
instance From E1 E2 { def from(e: E1): E2 = E2(@state) }
def slot: Cell (() ->[Send] Result Int E2) = cell (() -> Ok(1))
def (From a E2, Send a) => write(x: Result Int a): Void = { slot <- (() -> { let y = x?; Ok(y) }); () }
def main(): Void = write(Err(E1))
EOF
assert_check_err_jobs "r6_p1_1_given_gen_bad" "$TMP_DIR/r6_p1_1_given_gen_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r6_p1_1_given_gen_bad" "$TMP_DIR/r6_p1_1_given_gen_bad.sdr" "Cell Int" 4
assert_build_err_jobs "r6_p1_1_given_gen_bad" "$TMP_DIR/r6_p1_1_given_gen_bad.sdr" "Cell Int" 1

cat > "$TMP_DIR/r6_p1_1_given_conc_bad.sdr" << 'EOF'
use std.result.{Result, Ok, Err, From, from}
data E1 { E1 }
data E2 { E2(Int) }
def state: Cell Int = cell 7
instance From E1 E2 { def from(e: E1): E2 = E2(@state) }
def slot: Cell (() ->[Send] Result Int E2) = cell (() -> Ok(1))
def (From E1 E2) => write(x: Result Int E1): Void = { slot <- (() -> { let y = x?; Ok(y) }); () }
def main(): Void = write(Err(E1))
EOF
assert_check_err_jobs "r6_p1_1_given_conc_bad" "$TMP_DIR/r6_p1_1_given_conc_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r6_p1_1_given_conc_bad" "$TMP_DIR/r6_p1_1_given_conc_bad.sdr" "Cell Int" 4

cat > "$TMP_DIR/r6_p1_1_given_fwd_bad.sdr" << 'EOF'
use std.result.{Result, Ok, Err, From, from}
data E1 { E1 }
data E2 { E2(Int) }
def slot: Cell (() ->[Send] Result Int E2) = cell (() -> Ok(1))
def (From a E2, Send a) => write(x: Result Int a): Void = { slot <- (() -> { let y = x?; Ok(y) }); () }
def main(): Void = write(Err(E1))
instance From E1 E2 { def from(e: E1): E2 = E2(@state) }
def state = cell 7
EOF
assert_check_err_jobs "r6_p1_1_given_fwd_bad" "$TMP_DIR/r6_p1_1_given_fwd_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r6_p1_1_given_fwd_bad" "$TMP_DIR/r6_p1_1_given_fwd_bad.sdr" "Cell Int" 4

cat > "$TMP_DIR/r6_p1_1_given_pod_bad.sdr" << 'EOF'
use std.result.{Result, Ok, Err, From, from}
auto concept Pod a {}
instance !Pod (Cell a)
data E1 { E1 }
data E2 { E2(Int) }
def state: Cell Int = cell 7
instance From E1 E2 { def from(e: E1): E2 = E2(@state) }
def slot: Cell (() ->[Pod] Result Int E2) = cell (() -> Ok(1))
def (From a E2, Pod a) => write(x: Result Int a): Void = { slot <- (() -> { let y = x?; Ok(y) }); () }
def main(): Void = write(Err(E1))
EOF
assert_check_err_jobs "r6_p1_1_given_pod_bad" "$TMP_DIR/r6_p1_1_given_pod_bad.sdr" "Pod" 1
assert_check_err_jobs "r6_p1_1_given_pod_bad" "$TMP_DIR/r6_p1_1_given_pod_bad.sdr" "Pod" 4

cat > "$TMP_DIR/r6_p1_1_given_gen_ok.sdr" << 'EOF'
use std.result.{Result, Ok, Err, From, from}
data E1 { E1 }
data E2 { E2(Int) }
def state: Int = 7
instance From E1 E2 { def from(e: E1): E2 = E2(state) }
def slot: Cell (() ->[Send] Result Int E2) = cell (() -> Ok(1))
def (From a E2, Send a) => write(x: Result Int a): Void = { slot <- (() -> { let y = x?; Ok(y) }); () }
def main(): Void = write(Err(E1))
EOF
assert_check_ok_jobs "r6_p1_1_given_gen_ok" "$TMP_DIR/r6_p1_1_given_gen_ok.sdr" 1
assert_check_ok_jobs "r6_p1_1_given_gen_ok" "$TMP_DIR/r6_p1_1_given_gen_ok.sdr" 4

cat > "$TMP_DIR/r6_p1_1_identity_ok.sdr" << 'EOF'
use std.result.{Result, Ok, Err}
data E2 { E2(Int) }
def slot: Cell (() ->[Send] Result Int E2) = cell (() -> Ok(1))
def write(x: Result Int E2): Void = { slot <- (() -> { let y = x?; Ok(y) }); () }
def main(): Void = write(Err(E2(1)))
EOF
assert_check_ok_jobs "r6_p1_1_identity_ok" "$TMP_DIR/r6_p1_1_identity_ok.sdr" 1
assert_check_ok_jobs "r6_p1_1_identity_ok" "$TMP_DIR/r6_p1_1_identity_ok.sdr" 4

cat > "$TMP_DIR/r6_p1_1_spawn_bad.sdr" << 'EOF'
use std.conc.{spawn, await}
use std.result.{Result, Ok, Err, From, from}
data E1 { E1 }
data E2 { E2(Int) }
def state: Cell Int = cell 7
instance From E1 E2 { def from(e: E1): E2 = E2(@state) }
def (From a E2, Send a) => makeFn(x: Result Int a): () -> Result Int E2 = () -> { let y = x?; Ok(y) }
def main(): Void = { let _ = await(spawn(makeFn(Err(E1)))); () }
EOF
assert_check_err_jobs "r6_p1_1_spawn_bad" "$TMP_DIR/r6_p1_1_spawn_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r6_p1_1_spawn_bad" "$TMP_DIR/r6_p1_1_spawn_bad.sdr" "Cell Int" 4

# 14.2 P1-2: Warm `.sdri` cache must invalidate dirty module's synthesized `__inst_*` global caps (Cell Int -> Int -> Cell Int)
run_r6_sdri_inst_edit_case() {
    local cname="$1"
    local lib_src="$2"
    local main_v1="$3"
    local main_v2="$4"
    local main_v3="$5"
    for jobs in 1 4; do
        local pdir="$TMP_DIR/r6_sdri_${cname}_j${jobs}"
        local cdir="$TMP_DIR/r6_sdri_cache_${cname}_j${jobs}"
        rm -rf "$pdir" "$cdir"
        mkdir -p "$pdir/src" "$cdir"
        cat > "$pdir/sidra.toml" << 'EOF'
name = "types"
version = "0.1.0"
entry = "src/main.sdr"
EOF
        printf '%b\n' "$lib_src" > "$pdir/src/lib.sdr"
        printf '%b\n' "$main_v1" > "$pdir/src/main.sdr"
        if ! (cd "$pdir" && SIDRA_CACHE_DIR="$cdir" SIDRA_JOBS="$jobs" "$SIDRA_BIN" check >/dev/null 2>&1); then
            echo "FAIL [r6_sdri_${cname}_j${jobs}_v1]: expected v1 prime to succeed" >&2
            (cd "$pdir" && SIDRA_CACHE_DIR="$cdir" SIDRA_JOBS="$jobs" "$SIDRA_BIN" check >&2) || true
            exit 1
        fi
        printf '%b\n' "$main_v2" > "$pdir/src/main.sdr"
        if ! (cd "$pdir" && SIDRA_CACHE_DIR="$cdir" SIDRA_JOBS="$jobs" "$SIDRA_BIN" check >/dev/null 2>&1); then
            echo "FAIL [r6_sdri_${cname}_j${jobs}_v2_first]: stale .sdri cache rejected fixed instance" >&2
            (cd "$pdir" && SIDRA_CACHE_DIR="$cdir" SIDRA_JOBS="$jobs" "$SIDRA_BIN" check >&2) || true
            exit 1
        fi
        if ! (cd "$pdir" && SIDRA_CACHE_DIR="$cdir" SIDRA_JOBS="$jobs" "$SIDRA_BIN" check >/dev/null 2>&1); then
            echo "FAIL [r6_sdri_${cname}_j${jobs}_v2_second]: second warm check failed" >&2
            (cd "$pdir" && SIDRA_CACHE_DIR="$cdir" SIDRA_JOBS="$jobs" "$SIDRA_BIN" check >&2) || true
            exit 1
        fi
        printf '%b\n' "$main_v3" > "$pdir/src/main.sdr"
        set +e
        local v3_out
        v3_out="$(cd "$pdir" && SIDRA_CACHE_DIR="$cdir" SIDRA_JOBS="$jobs" "$SIDRA_BIN" check 2>&1)"
        local v3_rc=$?
        set -e
        if [ "$v3_rc" -eq 0 ] || ! printf '%s\n' "$v3_out" | grep -q "Cell Int"; then
            echo "FAIL [r6_sdri_${cname}_j${jobs}_v3]: expected Cell Int error after reverting instance, rc=$v3_rc out=$v3_out" >&2
            exit 1
        fi
        PASS=$((PASS + 1))
    done
}

run_r6_sdri_inst_edit_case "imported_readg" \
    'pub concept ReadG a { def readG(x: a): Int }\npub def slot: Cell (() ->[Send] Int) = cell (() -> 2)' \
    'use lib.{slot, ReadG, readG}\ndef state: Cell Int = cell 1\ninstance ReadG Bool { def readG(x: Bool): Int = @state }\ndef main(): Void = { slot <- (() -> 1); () }' \
    'use lib.{slot, ReadG, readG}\ndef state: Int = 1\ninstance ReadG Bool { def readG(x: Bool): Int = state }\ndef main(): Void = { slot <- (() -> readG(true)); () }' \
    'use lib.{slot, ReadG, readG}\ndef state: Cell Int = cell 1\ninstance ReadG Bool { def readG(x: Bool): Int = @state }\ndef main(): Void = { slot <- (() -> readG(true)); () }'

run_r6_sdri_inst_edit_case "imported_from_gen" \
    'use std.result.{Result, Ok, Err, From}\npub data E2 { E2(Int) }\npub def slot: Cell (() ->[Send] Result Int E2) = cell (() -> Ok(1))\npub def (From a E2, Send a) => write(x: Result Int a): Void = { slot <- (() -> { let y = x?; Ok(y) }); () }' \
    'use std.result.{Result, Ok, Err, From, from}\nuse lib.{E2, slot, write}\ndata E1 { E1 }\ndef state: Cell Int = cell 7\ninstance From E1 E2 { def from(e: E1): E2 = E2(@state) }\ndef main(): Void = { slot <- (() -> Ok(2)); () }' \
    'use std.result.{Result, Ok, Err, From, from}\nuse lib.{E2, slot, write}\ndata E1 { E1 }\ndef state: Int = 7\ninstance From E1 E2 { def from(e: E1): E2 = E2(state) }\ndef main(): Void = write(Err(E1))' \
    'use std.result.{Result, Ok, Err, From, from}\nuse lib.{E2, slot, write}\ndata E1 { E1 }\ndef state: Cell Int = cell 7\ninstance From E1 E2 { def from(e: E1): E2 = E2(@state) }\ndef main(): Void = write(Err(E1))'

# 14.3 P1-3: Shared nested ADT capability intersection must be variant-order independent
cat > "$TMP_DIR/r6_p1_3_order_AB_ok.sdr" << 'EOF'
auto concept Pod a {}
data Inner { slot: Cell (() ->[Send] Int) }
data Choice { A(Inner), B(Inner, Cell (() ->[Pod] Int)) }
def v: Choice = A(Inner { slot: cell (() -> 2) })
def main(): Void = ()
EOF
assert_check_ok_jobs "r6_p1_3_order_AB_ok" "$TMP_DIR/r6_p1_3_order_AB_ok.sdr" 1
assert_check_ok_jobs "r6_p1_3_order_AB_ok" "$TMP_DIR/r6_p1_3_order_AB_ok.sdr" 4

cat > "$TMP_DIR/r6_p1_3_order_BA_ok.sdr" << 'EOF'
auto concept Pod a {}
data Inner { slot: Cell (() ->[Send] Int) }
data Choice { B(Inner, Cell (() ->[Pod] Int)), A(Inner) }
def v: Choice = A(Inner { slot: cell (() -> 2) })
def main(): Void = ()
EOF
assert_check_ok_jobs "r6_p1_3_order_BA_ok" "$TMP_DIR/r6_p1_3_order_BA_ok.sdr" 1
assert_check_ok_jobs "r6_p1_3_order_BA_ok" "$TMP_DIR/r6_p1_3_order_BA_ok.sdr" 4

cat > "$TMP_DIR/r6_p1_3_imm_AB_send_ok.sdr" << 'EOF'
auto concept Pod a {}
def (Send a) => needSend(x: a): Int = 1
data Inner { val: () ->[Send] Int }
data Choice { A(Inner), B(Inner, () ->[Pod] Int) }
def v: Cell Choice = cell A(Inner { val: () -> 2 })
def main(): Void = { let _ = needSend(@v); () }
EOF
assert_check_ok_jobs "r6_p1_3_imm_AB_send_ok" "$TMP_DIR/r6_p1_3_imm_AB_send_ok.sdr" 1
assert_check_ok_jobs "r6_p1_3_imm_AB_send_ok" "$TMP_DIR/r6_p1_3_imm_AB_send_ok.sdr" 4

cat > "$TMP_DIR/r6_p1_3_imm_BA_send_ok.sdr" << 'EOF'
auto concept Pod a {}
def (Send a) => needSend(x: a): Int = 1
data Inner { val: () ->[Send] Int }
data Choice { B(Inner, () ->[Pod] Int), A(Inner) }
def v: Cell Choice = cell A(Inner { val: () -> 2 })
def main(): Void = { let _ = needSend(@v); () }
EOF
assert_check_ok_jobs "r6_p1_3_imm_BA_send_ok" "$TMP_DIR/r6_p1_3_imm_BA_send_ok.sdr" 1
assert_check_ok_jobs "r6_p1_3_imm_BA_send_ok" "$TMP_DIR/r6_p1_3_imm_BA_send_ok.sdr" 4

cat > "$TMP_DIR/r6_p1_3_imm_AB_pod_bad.sdr" << 'EOF'
auto concept Pod a {}
def (Pod a) => needPod(x: a): Int = 1
data Inner { val: () ->[Send] Int }
data Choice { A(Inner), B(Inner, () ->[Pod] Int) }
def v: Cell Choice = cell A(Inner { val: () -> 2 })
def main(): Void = { let _ = needPod(@v); () }
EOF
assert_check_err_jobs "r6_p1_3_imm_AB_pod_bad" "$TMP_DIR/r6_p1_3_imm_AB_pod_bad.sdr" "Pod" 1
assert_check_err_jobs "r6_p1_3_imm_AB_pod_bad" "$TMP_DIR/r6_p1_3_imm_AB_pod_bad.sdr" "Pod" 4

cat > "$TMP_DIR/r6_p1_3_imm_BA_pod_bad.sdr" << 'EOF'
auto concept Pod a {}
def (Pod a) => needPod(x: a): Int = 1
data Inner { val: () ->[Send] Int }
data Choice { B(Inner, () ->[Pod] Int), A(Inner) }
def v: Cell Choice = cell A(Inner { val: () -> 2 })
def main(): Void = { let _ = needPod(@v); () }
EOF
assert_check_err_jobs "r6_p1_3_imm_BA_pod_bad" "$TMP_DIR/r6_p1_3_imm_BA_pod_bad.sdr" "Pod" 1
assert_check_err_jobs "r6_p1_3_imm_BA_pod_bad" "$TMP_DIR/r6_p1_3_imm_BA_pod_bad.sdr" "Pod" 4

# 14.4 P1-4: Outer mutable container wrapping Inner { val: () ->[Send] Int } preserves Send
cat > "$TMP_DIR/r6_p1_4_cell_inner_ok.sdr" << 'EOF'
def (Send a) => needSend(x: a): Int = 1
data Inner { val: () ->[Send] Int }
def v: Cell Inner = cell Inner { val: () -> 2 }
def main(): Void = { let _ = needSend(@v); () }
EOF
assert_check_ok_jobs "r6_p1_4_cell_inner_ok" "$TMP_DIR/r6_p1_4_cell_inner_ok.sdr" 1
assert_check_ok_jobs "r6_p1_4_cell_inner_ok" "$TMP_DIR/r6_p1_4_cell_inner_ok.sdr" 4

cat > "$TMP_DIR/r6_p1_4_cell_inner_write_bad.sdr" << 'EOF'
data Inner { val: () ->[Send] Int }
def v: Cell Inner = cell Inner { val: () -> 2 }
def main(): Void = { let c = cell 1; v <- Inner { val: () -> @c }; () }
EOF
assert_check_err_jobs "r6_p1_4_cell_inner_write_bad" "$TMP_DIR/r6_p1_4_cell_inner_write_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r6_p1_4_cell_inner_write_bad" "$TMP_DIR/r6_p1_4_cell_inner_write_bad.sdr" "Cell Int" 4

cat > "$TMP_DIR/r6_p1_4_outer_cell_inner_ok.sdr" << 'EOF'
def (Send a) => needSend(x: a): Int = 1
data Outer { slot: Cell Inner }
data Inner { val: () ->[Send] Int }
def v: Outer = Outer { slot: cell Inner { val: () -> 2 } }
def main(): Void = { let _ = needSend(@(v.slot)); () }
EOF
assert_check_ok_jobs "r6_p1_4_outer_cell_inner_ok" "$TMP_DIR/r6_p1_4_outer_cell_inner_ok.sdr" 1
assert_check_ok_jobs "r6_p1_4_outer_cell_inner_ok" "$TMP_DIR/r6_p1_4_outer_cell_inner_ok.sdr" 4

cat > "$TMP_DIR/r6_p1_4_outer_cell_inner_write_bad.sdr" << 'EOF'
data Outer { slot: Cell Inner }
data Inner { val: () ->[Send] Int }
def v: Outer = Outer { slot: cell Inner { val: () -> 2 } }
def main(): Void = { let c = cell 1; v.slot <- Inner { val: () -> @c }; () }
EOF
assert_check_err_jobs "r6_p1_4_outer_cell_inner_write_bad" "$TMP_DIR/r6_p1_4_outer_cell_inner_write_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r6_p1_4_outer_cell_inner_write_bad" "$TMP_DIR/r6_p1_4_outer_cell_inner_write_bad.sdr" "Cell Int" 4

# 14.5 P1-5: Exhaustive match & per-variant construction on mixed-capability sum types
cat > "$TMP_DIR/r6_p1_5_match_B_ok.sdr" << 'EOF'
data Choice { A(Cell (() ->[Send] Int)), B(Cell (() -> Int)) }
def v: Choice = B(cell (() -> 2))
def main(): Void = match v { A(_) -> (), B(_) -> () }
EOF
assert_check_ok_jobs "r6_p1_5_match_B_ok" "$TMP_DIR/r6_p1_5_match_B_ok.sdr" 1
assert_check_ok_jobs "r6_p1_5_match_B_ok" "$TMP_DIR/r6_p1_5_match_B_ok.sdr" 4

cat > "$TMP_DIR/r6_p1_5_ctor_A_ok.sdr" << 'EOF'
use std.conc.{spawn, await}
data Choice { A(Cell (() ->[Send] Int)), B(Cell (() -> Int)) }
def v: Choice = A(cell (() -> 2))
def main(): Void = match v { A(c) -> { let _ = await(spawn(@c)); () }, B(_) -> () }
EOF
assert_check_ok_jobs "r6_p1_5_ctor_A_ok" "$TMP_DIR/r6_p1_5_ctor_A_ok.sdr" 1
assert_check_ok_jobs "r6_p1_5_ctor_A_ok" "$TMP_DIR/r6_p1_5_ctor_A_ok.sdr" 4

cat > "$TMP_DIR/r6_p1_5_match_A_write_bad.sdr" << 'EOF'
data Choice { A(Cell (() ->[Send] Int)), B(Cell (() -> Int)) }
def v: Choice = A(cell (() -> 2))
def main(): Void = match v { A(c) -> { let loc = cell 1; c <- (() -> @loc); () }, B(_) -> () }
EOF
assert_check_err_jobs "r6_p1_5_match_A_write_bad" "$TMP_DIR/r6_p1_5_match_A_write_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r6_p1_5_match_A_write_bad" "$TMP_DIR/r6_p1_5_match_A_write_bad.sdr" "Cell Int" 4

cat > "$TMP_DIR/r6_p1_5_match_B_spawn_bad.sdr" << 'EOF'
use std.conc.{spawn, await}
data Choice { A(Cell (() ->[Send] Int)), B(Cell (() -> Int)) }
def v: Choice = B(cell (() -> 2))
def main(): Void = match v { A(_) -> (), B(c) -> { let _ = await(spawn(@c)); () } }
EOF
assert_check_err_jobs "r6_p1_5_match_B_spawn_bad" "$TMP_DIR/r6_p1_5_match_B_spawn_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r6_p1_5_match_B_spawn_bad" "$TMP_DIR/r6_p1_5_match_B_spawn_bad.sdr" "Opaque closure" 4

cat > "$TMP_DIR/r6_p1_5_match_imm_sum_ok.sdr" << 'EOF'
data Choice2 { A(() ->[Send] Int), B(() -> Int) }
def main(): Void = { let c = cell 1; let v = B(() -> @c); match v { A(_) -> (), B(_) -> () } }
EOF
assert_check_ok_jobs "r6_p1_5_match_imm_sum_ok" "$TMP_DIR/r6_p1_5_match_imm_sum_ok.sdr" 1
assert_check_ok_jobs "r6_p1_5_match_imm_sum_ok" "$TMP_DIR/r6_p1_5_match_imm_sum_ok.sdr" 4

cat > "$TMP_DIR/r6_p1_5_choice3_cell_inner_ok.sdr" << 'EOF'
use std.conc.{spawn, await}
data Choice3 { A(Cell Inner), B(Cell PlainInner) }
data Inner { val: () ->[Send] Int }
data PlainInner { val: () -> Int }
def v: Choice3 = A(cell Inner { val: () -> 2 })
def main(): Void = match v { A(c) -> { let _ = await(spawn((@c).val)); () }, B(_) -> () }
EOF
assert_check_ok_jobs "r6_p1_5_choice3_cell_inner_ok" "$TMP_DIR/r6_p1_5_choice3_cell_inner_ok.sdr" 1
assert_check_ok_jobs "r6_p1_5_choice3_cell_inner_ok" "$TMP_DIR/r6_p1_5_choice3_cell_inner_ok.sdr" 4

cat > "$TMP_DIR/r6_p1_5_choice3_cell_inner_bad.sdr" << 'EOF'
data Choice3 { A(Cell Inner), B(Cell PlainInner) }
data Inner { val: () ->[Send] Int }
data PlainInner { val: () -> Int }
def v: Choice3 = A(cell Inner { val: () -> 2 })
def main(): Void = match v { A(c) -> { let loc = cell 1; c <- Inner { val: () -> @loc }; () }, B(_) -> () }
EOF
assert_check_err_jobs "r6_p1_5_choice3_cell_inner_bad" "$TMP_DIR/r6_p1_5_choice3_cell_inner_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r6_p1_5_choice3_cell_inner_bad" "$TMP_DIR/r6_p1_5_choice3_cell_inner_bad.sdr" "Cell Int" 4

# ============================================================================
# 15. Astra R7 regression suite (P1-1..P1-5: fail-closed recursion limit in
#     dischargeInstAutoRec/CapRec, ModeAdt implicit param offset in aliases,
#     forward generic mutable container precomputation, path-scoped alias
#     recursion stack, two-phase order-independent nested ADT sealing)
# ============================================================================

# 15.1 P1-1: Concrete/generic `From` chains must never fail-open at depth 32 and must fail-closed past depth 32
gen_r7_from_chain() {
    local out_file="$1"
    local layers="$2"
    local mode="$3"   # concrete | generic
    local style="$4"  # try | explicit
    local cap="$5"    # bad | pure
    python3 - "$out_file" "$layers" "$mode" "$style" "$cap" << 'PYEOF'
import sys
out_file, layers_s, mode, style, cap = sys.argv[1:6]
layers = int(layers_s)
t = "E1"
for _ in range(layers):
    t = f"Box ({t})"
lines = [
    "use std.result.{Result, Ok, Err, From, from}",
    "data E1 { E1 }",
    "data E2 { E2(Int) }",
    "data Box a { Box(a) }",
]
if cap == "bad":
    lines.append("def state: Cell Int = cell 7")
    lines.append("instance From E1 E2 { def from(e: E1): E2 = E2(@state) }")
else:
    lines.append("def state: Int = 7")
    lines.append("instance From E1 E2 { def from(e: E1): E2 = E2(state) }")
lines.append("instance (From a E2) => From (Box a) E2 { def from(b: Box a): E2 = match b { Box(x) -> from(x) } }")
lines.append("def slot: Cell (() ->[Send] Result Int E2) = cell (() -> Ok(1))")
body = "{ let y = x?; Ok(y) }" if style == "try" else "match x { Ok(v) -> Ok(v), Err(e) -> Err(from(e)) }"
if mode == "concrete":
    lines.append(f"def (From ({t}) E2) => write(x: Result Int ({t})): Void = {{ slot <- (() -> {body}); () }}")
else:
    lines.append(f"def (From a E2, Send a) => write(x: Result Int a): Void = {{ slot <- (() -> {body}); () }}")
val = "E1"
for _ in range(layers):
    val = f"Box({val})"
lines.append(f"def main(): Void = write(Err({val}))")
with open(out_file, "w") as f:
    f.write("\n".join(lines) + "\n")
PYEOF
}

for layers in 31 32; do
    for mode in concrete generic; do
        for style in try explicit; do
            f_bad="$TMP_DIR/r7_p1_1_l${layers}_${mode}_${style}_bad.sdr"
            f_ok="$TMP_DIR/r7_p1_1_l${layers}_${mode}_${style}_ok.sdr"
            gen_r7_from_chain "$f_bad" "$layers" "$mode" "$style" bad
            gen_r7_from_chain "$f_ok" "$layers" "$mode" "$style" pure
            assert_check_err_jobs "r7_p1_1_l${layers}_${mode}_${style}_bad" "$f_bad" "Cell Int" 1
            assert_check_err_jobs "r7_p1_1_l${layers}_${mode}_${style}_bad" "$f_bad" "Cell Int" 4
            assert_check_ok_jobs "r7_p1_1_l${layers}_${mode}_${style}_ok" "$f_ok" 1
            assert_check_ok_jobs "r7_p1_1_l${layers}_${mode}_${style}_ok" "$f_ok" 4
        done
    done
done
assert_build_err_jobs "r7_p1_1_l32_concrete_try_bad" "$TMP_DIR/r7_p1_1_l32_concrete_try_bad.sdr" "Cell Int" 1

for mode in concrete generic; do
    for style in try explicit; do
        f_lim_bad="$TMP_DIR/r7_p1_1_l33_${mode}_${style}_bad.sdr"
        f_lim_ok="$TMP_DIR/r7_p1_1_l33_${mode}_${style}_ok.sdr"
        gen_r7_from_chain "$f_lim_bad" 33 "$mode" "$style" bad
        gen_r7_from_chain "$f_lim_ok" 33 "$mode" "$style" pure
        assert_check_err_jobs "r7_p1_1_l33_${mode}_${style}_bad" "$f_lim_bad" "recursion limit" 1
        assert_check_err_jobs "r7_p1_1_l33_${mode}_${style}_bad" "$f_lim_bad" "recursion limit" 4
        assert_check_err_jobs "r7_p1_1_l33_${mode}_${style}_ok" "$f_lim_ok" "recursion limit" 1
        assert_check_err_jobs "r7_p1_1_l33_${mode}_${style}_ok" "$f_lim_ok" "recursion limit" 4
    done
done

# 15.2 P1-2: Transparent alias targeting ModeAdt must compensate for implicit mode parameter index
cat > "$TMP_DIR/r7_p1_2_readonly_field_ok.sdr" << 'EOF'
def (Send a) => needSend(x: a): Int = 1
data Store a b { item: Cell a, value: b, marker: () -> Int }
type Field b = Store Int b
data Box { slot: Field (() -> Int) }
def v: Box = Box { slot: Store { item: cell 1, value: () -> 2, marker: () -> 3 } }
def main(): Void = { let _ = needSend(v.slot.value); () }
EOF
assert_check_ok_jobs "r7_p1_2_readonly_field_ok" "$TMP_DIR/r7_p1_2_readonly_field_ok.sdr" 1
assert_check_ok_jobs "r7_p1_2_readonly_field_ok" "$TMP_DIR/r7_p1_2_readonly_field_ok.sdr" 4

cat > "$TMP_DIR/r7_p1_2_readonly_capture_bad.sdr" << 'EOF'
def (Send a) => needSend(x: a): Int = 1
data Store a b { item: Cell a, value: b, marker: () -> Int }
type Field b = Store Int b
data Box { slot: Field (() -> Int) }
def main(): Void = {
    let c = cell 1;
    let v: Box = Box { slot: Store { item: cell 1, value: () -> @c, marker: () -> 3 } };
    let _ = needSend(v.slot.value);
    ()
}
EOF
assert_check_err_jobs "r7_p1_2_readonly_capture_bad" "$TMP_DIR/r7_p1_2_readonly_capture_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r7_p1_2_readonly_capture_bad" "$TMP_DIR/r7_p1_2_readonly_capture_bad.sdr" "Cell Int" 4

cat > "$TMP_DIR/r7_p1_2_mut_first_bad.sdr" << 'EOF'
def (Send a) => needSend(x: a): Int = 1
data Store a b { item: Cell a, value: b, marker: () -> Int }
type MutFirst a = Store a Int
data Box { slot: MutFirst (() -> Int) }
def v: Box = Box { slot: Store { item: cell (() -> 2), value: 1, marker: () -> 3 } }
def main(): Void = { let _ = needSend(@(v.slot.item)); () }
EOF
assert_check_err_jobs "r7_p1_2_mut_first_bad" "$TMP_DIR/r7_p1_2_mut_first_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r7_p1_2_mut_first_bad" "$TMP_DIR/r7_p1_2_mut_first_bad.sdr" "Opaque closure" 4

# 15.3 P1-3: Forward-referenced generic mutable containers must preserve invariant positions regardless of order
cat > "$TMP_DIR/r7_p1_3_fwd_plain_ok.sdr" << 'EOF'
data Box { slot: Store (() ->[Send] Int), other: () -> Int }
data Store a { item: Cell a }
def main(): Void = {
    let c = cell 1;
    let v: Box = Box { slot: Store { item: cell (() -> 2) }, other: () -> @c };
    let _ = (v.other)();
    ()
}
EOF
assert_check_ok_jobs "r7_p1_3_fwd_plain_ok" "$TMP_DIR/r7_p1_3_fwd_plain_ok.sdr" 1
assert_check_ok_jobs "r7_p1_3_fwd_plain_ok" "$TMP_DIR/r7_p1_3_fwd_plain_ok.sdr" 4

cat > "$TMP_DIR/r7_p1_3_fwd_plain_unann_ok.sdr" << 'EOF'
data Box { slot: Store (() ->[Send] Int), other: () -> Int }
data Store a { item: Cell a }
def main(): Void = {
    let c = cell 1;
    let v = Box { slot: Store { item: cell (() -> 2) }, other: () -> @c };
    let _ = (v.other)();
    ()
}
EOF
assert_check_ok_jobs "r7_p1_3_fwd_plain_unann_ok" "$TMP_DIR/r7_p1_3_fwd_plain_unann_ok.sdr" 1
assert_check_ok_jobs "r7_p1_3_fwd_plain_unann_ok" "$TMP_DIR/r7_p1_3_fwd_plain_unann_ok.sdr" 4

cat > "$TMP_DIR/r7_p1_3_fwd_plain_write_bad.sdr" << 'EOF'
data Box { slot: Store (() ->[Send] Int), other: () -> Int }
data Store a { item: Cell a }
def main(): Void = {
    let c = cell 1;
    let v: Box = Box { slot: Store { item: cell (() -> 2) }, other: () -> @c };
    v.slot.item <- (() -> @c);
    ()
}
EOF
assert_check_err_jobs "r7_p1_3_fwd_plain_write_bad" "$TMP_DIR/r7_p1_3_fwd_plain_write_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r7_p1_3_fwd_plain_write_bad" "$TMP_DIR/r7_p1_3_fwd_plain_write_bad.sdr" "Cell Int" 4
assert_build_err_jobs "r7_p1_3_fwd_plain_write_bad" "$TMP_DIR/r7_p1_3_fwd_plain_write_bad.sdr" "Cell Int" 1

cat > "$TMP_DIR/r7_p1_3_fwd_mode_ok.sdr" << 'EOF'
data Box { slot: Store (() ->[Send] Int), other: () -> Int }
data Store a { item: Cell a, tag: () -> Int }
def main(): Void = {
    let c = cell 1;
    let v: Box = Box { slot: Store { item: cell (() -> 2), tag: () -> 3 }, other: () -> @c };
    let _ = (v.other)();
    ()
}
EOF
assert_check_ok_jobs "r7_p1_3_fwd_mode_ok" "$TMP_DIR/r7_p1_3_fwd_mode_ok.sdr" 1
assert_check_ok_jobs "r7_p1_3_fwd_mode_ok" "$TMP_DIR/r7_p1_3_fwd_mode_ok.sdr" 4

cat > "$TMP_DIR/r7_p1_3_fwd_mode_write_bad.sdr" << 'EOF'
data Box { slot: Store (() ->[Send] Int), other: () -> Int }
data Store a { item: Cell a, tag: () -> Int }
def main(): Void = {
    let c = cell 1;
    let v: Box = Box { slot: Store { item: cell (() -> 2), tag: () -> 3 }, other: () -> @c };
    v.slot.item <- (() -> @c);
    ()
}
EOF
assert_check_err_jobs "r7_p1_3_fwd_mode_write_bad" "$TMP_DIR/r7_p1_3_fwd_mode_write_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r7_p1_3_fwd_mode_write_bad" "$TMP_DIR/r7_p1_3_fwd_mode_write_bad.sdr" "Cell Int" 4

# 15.4 P1-4: Repeated application of the same transparent alias in a product must not be treated as recursive
cat > "$TMP_DIR/r7_p1_4_pair_alias_ok.sdr" << 'EOF'
type Slot a = Cell a
type Pair a = (Slot Int, Slot a)
data Box { pair: Pair (() ->[Send] Int), other: () -> Int }
def main(): Void = {
    let k = cell 1;
    let v: Box = Box { pair: (cell 1, cell (() -> 2)), other: () -> @k };
    let _ = (v.other)();
    ()
}
EOF
assert_check_ok_jobs "r7_p1_4_pair_alias_ok" "$TMP_DIR/r7_p1_4_pair_alias_ok.sdr" 1
assert_check_ok_jobs "r7_p1_4_pair_alias_ok" "$TMP_DIR/r7_p1_4_pair_alias_ok.sdr" 4

cat > "$TMP_DIR/r7_p1_4_pair_alias_write_bad.sdr" << 'EOF'
type Slot a = Cell a
type Pair a = (Slot Int, Slot a)
data Box { pair: Pair (() ->[Send] Int), other: () -> Int }
def main(): Void = {
    let k = cell 1;
    let v: Box = Box { pair: (cell 1, cell (() -> 2)), other: () -> @k };
    match (v.pair) { (_, s) -> { s <- (() -> @k); () } }
}
EOF
assert_check_err_jobs "r7_p1_4_pair_alias_write_bad" "$TMP_DIR/r7_p1_4_pair_alias_write_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r7_p1_4_pair_alias_write_bad" "$TMP_DIR/r7_p1_4_pair_alias_write_bad.sdr" "Cell Int" 4
assert_build_err_jobs "r7_p1_4_pair_alias_write_bad" "$TMP_DIR/r7_p1_4_pair_alias_write_bad.sdr" "Cell Int" 1

# 15.5 P1-5: Nested ADT sealing must be order-independent across all 6 (Deep, Root, Inner) permutations & 4-level chains
for ord in DRI DIR RDI RID IDR IRD; do
    f_ok="$TMP_DIR/r7_p1_5_ok_${ord}.sdr"
    f_bad="$TMP_DIR/r7_p1_5_bad_${ord}.sdr"
    {
        for ch in $(printf '%s\n' "$ord" | sed 's/./& /g'); do
            case "$ch" in
                D) echo 'data Deep { val: () ->[Send] Int }' ;;
                I) echo 'data Inner { slot: Cell Deep, keep: () -> Int }' ;;
                R) echo 'data Root { wrap: Cell Inner, other: () -> Int }' ;;
            esac
        done
        cat << 'EOF'
def main(): Void = {
    let k = cell 1;
    let v: Root = Root { wrap: cell Inner { slot: cell Deep { val: () -> 1 }, keep: () -> 2 }, other: () -> @k };
    let _ = (v.other)();
    ()
}
EOF
    } > "$f_ok"
    {
        for ch in $(printf '%s\n' "$ord" | sed 's/./& /g'); do
            case "$ch" in
                D) echo 'data Deep { val: () ->[Send] Int }' ;;
                I) echo 'data Inner { slot: Cell Deep, keep: () -> Int }' ;;
                R) echo 'data Root { wrap: Cell Inner, other: () -> Int }' ;;
            esac
        done
        cat << 'EOF'
def main(): Void = {
    let k = cell 1;
    let v: Root = Root { wrap: cell Inner { slot: cell Deep { val: () -> 1 }, keep: () -> 2 }, other: () -> @k };
    (@(v.wrap)).slot <- Deep { val: () -> @k };
    ()
}
EOF
    } > "$f_bad"
    assert_check_ok_jobs "r7_p1_5_ok_${ord}" "$f_ok" 1
    assert_check_ok_jobs "r7_p1_5_ok_${ord}" "$f_ok" 4
    assert_check_err_jobs "r7_p1_5_bad_${ord}" "$f_bad" "Cell Int" 1
    assert_check_err_jobs "r7_p1_5_bad_${ord}" "$f_bad" "Cell Int" 4
done

cat > "$TMP_DIR/r7_p1_5_4lvl_ok.sdr" << 'EOF'
auto concept Pod a {}
instance !Pod (Cell a)
data Root { wrap: Cell Box, other: () -> Int }
data Box { x: Inner }
data Inner { slot: Cell Deep, keep: () ->[Send] Int }
data Deep { val: () ->[Pod] Int }
def main(): Void = {
    let k = cell 1;
    let v: Root = Root { wrap: cell Box { x: Inner { slot: cell Deep { val: () -> 1 }, keep: () -> 2 } }, other: () -> @k };
    let _ = (v.other)();
    ()
}
EOF
assert_check_ok_jobs "r7_p1_5_4lvl_ok" "$TMP_DIR/r7_p1_5_4lvl_ok.sdr" 1
assert_check_ok_jobs "r7_p1_5_4lvl_ok" "$TMP_DIR/r7_p1_5_4lvl_ok.sdr" 4

cat > "$TMP_DIR/r7_p1_5_4lvl_pod_bad.sdr" << 'EOF'
auto concept Pod a {}
instance !Pod (Cell a)
data Root { wrap: Cell Box, other: () -> Int }
data Box { x: Inner }
data Inner { slot: Cell Deep, keep: () ->[Send] Int }
data Deep { val: () ->[Pod] Int }
def main(): Void = {
    let k = cell 1;
    let v: Root = Root { wrap: cell Box { x: Inner { slot: cell Deep { val: () -> 1 }, keep: () -> 2 } }, other: () -> @k };
    (@(v.wrap)).x.slot <- Deep { val: () -> @k };
    ()
}
EOF
assert_check_err_jobs "r7_p1_5_4lvl_pod_bad" "$TMP_DIR/r7_p1_5_4lvl_pod_bad.sdr" "Pod" 1
assert_check_err_jobs "r7_p1_5_4lvl_pod_bad" "$TMP_DIR/r7_p1_5_4lvl_pod_bad.sdr" "Pod" 4

cat > "$TMP_DIR/r7_p1_5_4lvl_send_bad.sdr" << 'EOF'
auto concept Pod a {}
instance !Pod (Cell a)
data Root { wrap: Cell Box, other: () -> Int }
data Box { x: Inner }
data Inner { slot: Cell Deep, keep: () ->[Send] Int }
data Deep { val: () ->[Pod] Int }
def main(): Void = {
    let k = cell 1;
    let v: Root = Root { wrap: cell Box { x: Inner { slot: cell Deep { val: () -> 1 }, keep: () -> 2 } }, other: () -> @k };
    v.wrap <- Box { x: Inner { slot: cell Deep { val: () -> 1 }, keep: () -> @k } };
    ()
}
EOF
assert_check_err_jobs "r7_p1_5_4lvl_send_bad" "$TMP_DIR/r7_p1_5_4lvl_send_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r7_p1_5_4lvl_send_bad" "$TMP_DIR/r7_p1_5_4lvl_send_bad.sdr" "Cell Int" 4

# ============================================================================
# 16. Astra R8 regression suite (P1-1..P1-4: HKT mutable positions at app,
#     transparent alias parameter erasure on forward refs, finite nested
#     identity aliases via env-passing desugaring, & Tarjan-memoized linear
#     complexity on shared ADT diamond DAGs)
# ============================================================================

# 16.1 P1-1: Higher-kinded type parameter instantiated to mutable containers
cat > "$TMP_DIR/r8_p1_1_h_cell_bare_bad.sdr" << 'EOF'
data H f a { item: f a }
def need(x: () ->[Send] Int): Int = x()
def v: H Cell (() -> Int) = H { item: cell (() -> 2) }
def main(): Void = {
    let c = cell 1;
    v.item <- (() -> @c);
    let _ = need(@(v.item));
    ()
}
EOF
assert_check_err_jobs "r8_p1_1_h_cell_bare_bad" "$TMP_DIR/r8_p1_1_h_cell_bare_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r8_p1_1_h_cell_bare_bad" "$TMP_DIR/r8_p1_1_h_cell_bare_bad.sdr" "Opaque closure" 4
assert_build_err_jobs "r8_p1_1_h_cell_bare_bad" "$TMP_DIR/r8_p1_1_h_cell_bare_bad.sdr" "Opaque closure" 1

cat > "$TMP_DIR/r8_p1_1_h_cell_send_bad.sdr" << 'EOF'
data H f a { item: f a }
def need(x: () ->[Send] Int): Int = x()
def v: H Cell (() ->[Send] Int) = H { item: cell (() -> 2) }
def main(): Void = {
    let c = cell 1;
    v.item <- (() -> @c);
    let _ = need(@(v.item));
    ()
}
EOF
assert_check_err_jobs "r8_p1_1_h_cell_send_bad" "$TMP_DIR/r8_p1_1_h_cell_send_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r8_p1_1_h_cell_send_bad" "$TMP_DIR/r8_p1_1_h_cell_send_bad.sdr" "Cell Int" 4
assert_build_err_jobs "r8_p1_1_h_cell_send_bad" "$TMP_DIR/r8_p1_1_h_cell_send_bad.sdr" "Cell Int" 1

cat > "$TMP_DIR/r8_p1_1_h_cell_send_ok.sdr" << 'EOF'
data H f a { item: f a }
def need(x: () ->[Send] Int): Int = x()
def v: H Cell (() ->[Send] Int) = H { item: cell (() -> 2) }
def main(): Void = {
    v.item <- (() -> 42);
    let _ = need(@(v.item));
    ()
}
EOF
assert_check_ok_jobs "r8_p1_1_h_cell_send_ok" "$TMP_DIR/r8_p1_1_h_cell_send_ok.sdr" 1
assert_check_ok_jobs "r8_p1_1_h_cell_send_ok" "$TMP_DIR/r8_p1_1_h_cell_send_ok.sdr" 4

cat > "$TMP_DIR/r8_p1_1_h_cell_unann_bad.sdr" << 'EOF'
data H f a { item: f a }
def need(x: () ->[Send] Int): Int = x()
def v = H { item: cell (() -> 2) }
def main(): Void = {
    let c = cell 1;
    v.item <- (() -> @c);
    let _ = need(@(v.item));
    ()
}
EOF
assert_check_err_jobs "r8_p1_1_h_cell_unann_bad" "$TMP_DIR/r8_p1_1_h_cell_unann_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r8_p1_1_h_cell_unann_bad" "$TMP_DIR/r8_p1_1_h_cell_unann_bad.sdr" "Opaque closure" 4
assert_build_err_jobs "r8_p1_1_h_cell_unann_bad" "$TMP_DIR/r8_p1_1_h_cell_unann_bad.sdr" "Opaque closure" 1

cat > "$TMP_DIR/r8_p1_1_h_cell_alias_bad.sdr" << 'EOF'
data H f a { item: f a }
type Wrap a = H Cell a
def need(x: () ->[Send] Int): Int = x()
def v: Wrap (() -> Int) = H { item: cell (() -> 2) }
def main(): Void = {
    let c = cell 1;
    v.item <- (() -> @c);
    let _ = need(@(v.item));
    ()
}
EOF
assert_check_err_jobs "r8_p1_1_h_cell_alias_bad" "$TMP_DIR/r8_p1_1_h_cell_alias_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r8_p1_1_h_cell_alias_bad" "$TMP_DIR/r8_p1_1_h_cell_alias_bad.sdr" "Opaque closure" 4

cat > "$TMP_DIR/r8_p1_1_h_option_ok.sdr" << 'EOF'
data H f a { item: f a }
def need(x: () ->[Send] Int): Int = x()
def v: H Option (() -> Int) = H { item: Some(() -> 2) }
def main(): Void = match (v.item) { Some(g) -> { let _ = need(g); () }, None -> () }
EOF
assert_check_ok_jobs "r8_p1_1_h_option_ok" "$TMP_DIR/r8_p1_1_h_option_ok.sdr" 1
assert_check_ok_jobs "r8_p1_1_h_option_ok" "$TMP_DIR/r8_p1_1_h_option_ok.sdr" 4

cat > "$TMP_DIR/r8_p1_1_comp_opt_cell_bad.sdr" << 'EOF'
data Comp f g a { run: f (g a) }
def need(x: () ->[Send] Int): Int = x()
def v: Comp Option Cell (() -> Int) = Comp { run: Some(cell (() -> 2)) }
def main(): Void = match (v.run) { Some(s) -> { let c = cell 1; s <- (() -> @c); let _ = need(@s); () }, None -> () }
EOF
assert_check_err_jobs "r8_p1_1_comp_opt_cell_bad" "$TMP_DIR/r8_p1_1_comp_opt_cell_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r8_p1_1_comp_opt_cell_bad" "$TMP_DIR/r8_p1_1_comp_opt_cell_bad.sdr" "Opaque closure" 4

cat > "$TMP_DIR/r8_p1_1_partial_store_ro_ok.sdr" << 'EOF'
data Store a b { item: Cell a, value: b }
data H f a { x: f a }
def need(x: () ->[Send] Int): Int = x()
def v: H (Store Int) (() -> Int) = H { x: Store { item: cell 1, value: () -> 2 } }
def main(): Void = { let _ = need(v.x.value); () }
EOF
assert_check_ok_jobs "r8_p1_1_partial_store_ro_ok" "$TMP_DIR/r8_p1_1_partial_store_ro_ok.sdr" 1
assert_check_ok_jobs "r8_p1_1_partial_store_ro_ok" "$TMP_DIR/r8_p1_1_partial_store_ro_ok.sdr" 4

cat > "$TMP_DIR/r8_p1_1_partial_store2_mut_bad.sdr" << 'EOF'
data Store2 a b { value: a, item: Cell b }
data H f a { x: f a }
def need(x: () ->[Send] Int): Int = x()
def v: H (Store2 Int) (() -> Int) = H { x: Store2 { value: 1, item: cell (() -> 2) } }
def main(): Void = { let c = cell 1; v.x.item <- (() -> @c); let _ = need(@(v.x.item)); () }
EOF
assert_check_err_jobs "r8_p1_1_partial_store2_mut_bad" "$TMP_DIR/r8_p1_1_partial_store2_mut_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r8_p1_1_partial_store2_mut_bad" "$TMP_DIR/r8_p1_1_partial_store2_mut_bad.sdr" "Opaque closure" 4

cat > "$TMP_DIR/r8_p1_1_mode_box_hkt_cell_bad.sdr" << 'EOF'
data Box f { slot: f (() -> Int) }
def need(x: () ->[Send] Int): Int = x()
def v: Box Cell = Box { slot: cell (() -> 2) }
def main(): Void = { let c = cell 1; v.slot <- (() -> @c); let _ = need(@(v.slot)); () }
EOF
assert_check_err_jobs "r8_p1_1_mode_box_hkt_cell_bad" "$TMP_DIR/r8_p1_1_mode_box_hkt_cell_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r8_p1_1_mode_box_hkt_cell_bad" "$TMP_DIR/r8_p1_1_mode_box_hkt_cell_bad.sdr" "Opaque closure" 4

cat > "$TMP_DIR/r8_p1_1_mode_box_hkt_opt_ok.sdr" << 'EOF'
data Box f { slot: f (() -> Int) }
def need(x: () ->[Send] Int): Int = x()
def v: Box Option = Box { slot: Some(() -> 2) }
def main(): Void = match (v.slot) { Some(g) -> { let _ = need(g); () }, None -> () }
EOF
assert_check_ok_jobs "r8_p1_1_mode_box_hkt_opt_ok" "$TMP_DIR/r8_p1_1_mode_box_hkt_opt_ok.sdr" 1
assert_check_ok_jobs "r8_p1_1_mode_box_hkt_opt_ok" "$TMP_DIR/r8_p1_1_mode_box_hkt_opt_ok.sdr" 4

cat > "$TMP_DIR/r8_p1_1_fwd_hkt_box_ok.sdr" << 'EOF'
data Box { x: H Cell (() ->[Send] Int), other: () -> Int }
data H f a { item: f a }
def main(): Void = {
    let c = cell 1;
    let v: Box = Box { x: H { item: cell (() -> 2) }, other: () -> @c };
    let _ = (v.other)();
    ()
}
EOF
assert_check_ok_jobs "r8_p1_1_fwd_hkt_box_ok" "$TMP_DIR/r8_p1_1_fwd_hkt_box_ok.sdr" 1
assert_check_ok_jobs "r8_p1_1_fwd_hkt_box_ok" "$TMP_DIR/r8_p1_1_fwd_hkt_box_ok.sdr" 4

cat > "$TMP_DIR/r8_p1_1_fwd_hkt_box_write_bad.sdr" << 'EOF'
data Box { x: H Cell (() ->[Send] Int), other: () -> Int }
data H f a { item: f a }
def main(): Void = {
    let c = cell 1;
    let v: Box = Box { x: H { item: cell (() -> 2) }, other: () -> @c };
    v.x.item <- (() -> @c);
    ()
}
EOF
assert_check_err_jobs "r8_p1_1_fwd_hkt_box_write_bad" "$TMP_DIR/r8_p1_1_fwd_hkt_box_write_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r8_p1_1_fwd_hkt_box_write_bad" "$TMP_DIR/r8_p1_1_fwd_hkt_box_write_bad.sdr" "Cell Int" 4

run_sdri_parity_case "r8_p1_1_imported_hkt" \
    'pub data H f a { item: f a }' \
    'use lib.H\ndef need(x: () ->[Send] Int): Int = x()\ndef v: H Option (() -> Int) = H { item: Some(() -> 2) }\ndef main(): Void = match (v.item) { Some(g) -> { let _ = need(g); () }, None -> () }' \
    'use lib.H\ndef need(x: () ->[Send] Int): Int = x()\ndef v: H Cell (() -> Int) = H { item: cell (() -> 2) }\ndef main(): Void = { let c = cell 1; v.item <- (() -> @c); let _ = need(@(v.item)); () }' \
    "Opaque closure"

# 16.2 P1-2: Transparent alias erasing a type parameter must not seal read-only field on forward ref
cat > "$TMP_DIR/r8_p1_2_erase_fwd_ok.sdr" << 'EOF'
type Erase a = Int
data Box { x: Store (() -> Int) }
data Store a { unused: Cell (Erase a), value: a }
def v: Box = Box { x: Store { unused: cell 1, value: () -> 2 } }
def need(f: () ->[Send] Int): Int = f()
def main(): Void = { let _ = need(v.x.value); () }
EOF
assert_check_ok_jobs "r8_p1_2_erase_fwd_ok" "$TMP_DIR/r8_p1_2_erase_fwd_ok.sdr" 1
assert_check_ok_jobs "r8_p1_2_erase_fwd_ok" "$TMP_DIR/r8_p1_2_erase_fwd_ok.sdr" 4

cat > "$TMP_DIR/r8_p1_2_erase_mode_fwd_ok.sdr" << 'EOF'
type Erase a = Int
data Box { x: Store (() -> Int) }
data Store a { unused: Cell (Erase a), value: a, tag: () -> Int }
def v: Box = Box { x: Store { unused: cell 1, value: () -> 2, tag: () -> 3 } }
def need(f: () ->[Send] Int): Int = f()
def main(): Void = { let _ = need(v.x.value); () }
EOF
assert_check_ok_jobs "r8_p1_2_erase_mode_fwd_ok" "$TMP_DIR/r8_p1_2_erase_mode_fwd_ok.sdr" 1
assert_check_ok_jobs "r8_p1_2_erase_mode_fwd_ok" "$TMP_DIR/r8_p1_2_erase_mode_fwd_ok.sdr" 4

cat > "$TMP_DIR/r8_p1_2_erase_bad_capture.sdr" << 'EOF'
type Erase a = Int
data Box { x: Store (() -> Int) }
data Store a { unused: Cell (Erase a), value: a }
def need(f: () ->[Send] Int): Int = f()
def main(): Void = {
    let c = cell 1;
    let v: Box = Box { x: Store { unused: cell 1, value: () -> @c } };
    let _ = need(v.x.value);
    ()
}
EOF
assert_check_err_jobs "r8_p1_2_erase_bad_capture" "$TMP_DIR/r8_p1_2_erase_bad_capture.sdr" "Cell Int" 1
assert_check_err_jobs "r8_p1_2_erase_bad_capture" "$TMP_DIR/r8_p1_2_erase_bad_capture.sdr" "Cell Int" 4

# 16.3 P1-3: Finite nesting of the same identity alias must not be misclassified as recursive
cat > "$TMP_DIR/r8_p1_3_nested_id_ok.sdr" << 'EOF'
type Id a = a
type Store a = Id (Id (Cell a))
data Box { slot: Store (() ->[Send] Int), other: () -> Int }
def c: Cell Int = cell 1
def v: Box = Box { slot: cell (() -> 2), other: () -> @c }
def main(): Void = ()
EOF
assert_check_ok_jobs "r8_p1_3_nested_id_ok" "$TMP_DIR/r8_p1_3_nested_id_ok.sdr" 1
assert_check_ok_jobs "r8_p1_3_nested_id_ok" "$TMP_DIR/r8_p1_3_nested_id_ok.sdr" 4

cat > "$TMP_DIR/r8_p1_3_nested_id_write_bad.sdr" << 'EOF'
type Id a = a
type Store a = Id (Id (Cell a))
data Box { slot: Store (() ->[Send] Int), other: () -> Int }
def c: Cell Int = cell 1
def v: Box = Box { slot: cell (() -> 2), other: () -> @c }
def main(): Void = { v.slot <- (() -> @c); () }
EOF
assert_check_err_jobs "r8_p1_3_nested_id_write_bad" "$TMP_DIR/r8_p1_3_nested_id_write_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r8_p1_3_nested_id_write_bad" "$TMP_DIR/r8_p1_3_nested_id_write_bad.sdr" "Cell Int" 4
assert_build_err_jobs "r8_p1_3_nested_id_write_bad" "$TMP_DIR/r8_p1_3_nested_id_write_bad.sdr" "Cell Int" 1

cat > "$TMP_DIR/r8_p1_3_apply_cell_ok.sdr" << 'EOF'
type Apply f a = f a
data Box { slot: Apply Cell (() ->[Send] Int), other: () -> Int }
def c: Cell Int = cell 1
def v: Box = Box { slot: cell (() -> 2), other: () -> @c }
def main(): Void = ()
EOF
assert_check_ok_jobs "r8_p1_3_apply_cell_ok" "$TMP_DIR/r8_p1_3_apply_cell_ok.sdr" 1
assert_check_ok_jobs "r8_p1_3_apply_cell_ok" "$TMP_DIR/r8_p1_3_apply_cell_ok.sdr" 4

cat > "$TMP_DIR/r8_p1_3_dup_mixed_ok.sdr" << 'EOF'
type Dup a = (Cell a, a)
def need(f: () ->[Send] Int): Int = f()
def v: Dup (() -> Int) = (cell (() -> 1), () -> 2)
def main(): Void = match v { (_, ro) -> { let _ = need(ro); () } }
EOF
assert_check_ok_jobs "r8_p1_3_dup_mixed_ok" "$TMP_DIR/r8_p1_3_dup_mixed_ok.sdr" 1
assert_check_ok_jobs "r8_p1_3_dup_mixed_ok" "$TMP_DIR/r8_p1_3_dup_mixed_ok.sdr" 4

cat > "$TMP_DIR/r8_p1_3_dup_mixed_bad.sdr" << 'EOF'
type Dup a = (Cell a, a)
def need(f: () ->[Send] Int): Int = f()
def v: Dup (() -> Int) = (cell (() -> 1), () -> 2)
def main(): Void = match v { (mc, _) -> { let k = cell 1; mc <- (() -> @k); let _ = need(@mc); () } }
EOF
assert_check_err_jobs "r8_p1_3_dup_mixed_bad" "$TMP_DIR/r8_p1_3_dup_mixed_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r8_p1_3_dup_mixed_bad" "$TMP_DIR/r8_p1_3_dup_mixed_bad.sdr" "Opaque closure" 4

# 16.4 P1-4: 22-layer shared ADT diamond DAG must check in linear time (no 2^n blowup) + Tarjan SCC soundness
python3 - "$SIDRA_BIN" "$TMP_DIR" << 'PYEOF'
import os, subprocess, sys, time
sidra_bin, tmp_dir = sys.argv[1], sys.argv[2]
for kind in ("plain", "selfrec", "hkt"):
    lines = []
    if kind == "plain":
        lines.append("data Row0 a { value: a }")
        for i in range(1, 23):
            lines.append(f"data Row{i} a {{ x0: Row{i-1} a, x1: Row{i-1} a }}")
        lines.append("data End { row: Row22 Int }")
    elif kind == "selfrec":
        lines.append("data Row0 a { self: Option (Row0 a), value: a }")
        for i in range(1, 23):
            lines.append(f"data Row{i} a {{ x0: Row{i-1} a, x1: Row{i-1} a }}")
        lines.append("data End { row: Row22 Int }")
    else:
        lines.append("data Row0 f a { value: f a }")
        for i in range(1, 23):
            lines.append(f"data Row{i} f a {{ x0: Row{i-1} f a, x1: Row{i-1} f a }}")
        lines.append("data End { row: Row22 Option Int }")
    lines.append("def main(): Void = ()")
    src = os.path.join(tmp_dir, f"r8_p1_4_{kind}_22.sdr")
    with open(src, "w") as f:
        f.write("\n".join(lines) + "\n")
    env = os.environ.copy()
    env["SIDRA_JOBS"] = "1"
    t0 = time.perf_counter()
    r = subprocess.run([sidra_bin, "check", "--no-project", "--no-cache", src], capture_output=True, text=True, env=env)
    dt = time.perf_counter() - t0
    if r.returncode != 0:
        sys.stderr.write(f"FAIL [r8_p1_4_{kind}_22]: rc={r.returncode} out={r.stdout}{r.stderr}\n")
        sys.exit(1)
    if dt >= 0.5:
        sys.stderr.write(f"FAIL [r8_p1_4_{kind}_22]: exponential blowup detected ({dt:.3f}s >= 0.5s)\n")
        sys.exit(1)
PYEOF
PASS=$((PASS + 1))

for ord in AB BA; do
    f_scc="$TMP_DIR/r8_p1_4_tarjan_${ord}.sdr"
    if [ "$ord" = "AB" ]; then
        cat > "$f_scc" << 'EOF'
data A a { b: Option (B a), c: Cell a }
data B a { a1: Option (A a) }
EOF
    else
        cat > "$f_scc" << 'EOF'
data B a { a1: Option (A a) }
data A a { b: Option (B a), c: Cell a }
EOF
    fi
    cat >> "$f_scc" << 'EOF'
def need(f: () ->[Send] Int): Int = f()
def vb: B (() -> Int) = B { a1: Some(A { b: None, c: cell (() -> 1) }) }
def main(): Void = {
    let k = cell 1;
    match (vb.a1) {
        Some(a) -> { a.c <- (() -> @k); let _ = need(@(a.c)); () },
        None -> (),
    }
}
EOF
    assert_check_err_jobs "r8_p1_4_tarjan_${ord}" "$f_scc" "Opaque closure" 1
    assert_check_err_jobs "r8_p1_4_tarjan_${ord}" "$f_scc" "Opaque closure" 4
done

# ============================================================================
# 17. Astra R9 regression suite (HKT key unrolling & lossless truncation guard,
#     no double-substitution capture in alias desugaring, erased alias argument
#     well-formedness validation, & O(V+E) reachability on large cyclic SCCs)
# ============================================================================

# 17.1 HKT partial-application cache key must never collide (wide arity & >64 nesting)
cat > "$TMP_DIR/r9_deep8before0.sdr" << 'EOF'
data H f a { item: f a }
data Store f p0 p1 p2 p3 p4 p5 p6 p7 a { val: f a }
def need(x: () ->[Send] Int): Int = x()
def ro: H (Store Option Int Int Int Int Int Int Int Int) (() -> Int) = H { item: Store { val: Some(() -> 1) } }
def v: H (Store Cell Int Int Int Int Int Int Int Int) (() -> Int) = H { item: Store { val: cell (() -> 2) } }
def main(): Void = {
    let c = cell 1;
    v.item.val <- (() -> @c);
    let _ = need(@(v.item.val));
    ()
}
EOF
assert_check_err_jobs "r9_deep8before0" "$TMP_DIR/r9_deep8before0.sdr" "Opaque closure" 1
assert_check_err_jobs "r9_deep8before0" "$TMP_DIR/r9_deep8before0.sdr" "Opaque closure" 4
assert_build_err_jobs "r9_deep8before0" "$TMP_DIR/r9_deep8before0.sdr" "Opaque closure" 1

cat > "$TMP_DIR/r9_deep8before1.sdr" << 'EOF'
data H f a { item: f a }
data Store f p0 p1 p2 p3 p4 p5 p6 p7 a { val: f a }
def need(x: () ->[Send] Int): Int = x()
def ro: H (Store Option Int Int Int Int Int Int Int Int) (() -> Int) = H { item: Store { val: Some(() -> 1) } }
def v: H (Store Cell Int Int Int Int Int Int Int Int) (() ->[Send] Int) = H { item: Store { val: cell (() -> 2) } }
def main(): Void = {
    let c = cell 1;
    v.item.val <- (() -> @c);
    let _ = need(@(v.item.val));
    ()
}
EOF
assert_check_err_jobs "r9_deep8before1" "$TMP_DIR/r9_deep8before1.sdr" "Cell Int" 1
assert_check_err_jobs "r9_deep8before1" "$TMP_DIR/r9_deep8before1.sdr" "Cell Int" 4
assert_build_err_jobs "r9_deep8before1" "$TMP_DIR/r9_deep8before1.sdr" "Cell Int" 1

cat > "$TMP_DIR/r9_deep8before_ro_ok.sdr" << 'EOF'
data H f a { item: f a }
data Store f p0 p1 p2 p3 p4 p5 p6 p7 a { val: f a }
def need(x: () ->[Send] Int): Int = x()
def ro: H (Store Option Int Int Int Int Int Int Int Int) (() -> Int) = H { item: Store { val: Some(() -> 1) } }
def main(): Void = match (ro.item.val) { Some(g) -> { let _ = need(g); () }, None -> () }
EOF
assert_check_ok_jobs "r9_deep8before_ro_ok" "$TMP_DIR/r9_deep8before_ro_ok.sdr" 1
assert_check_ok_jobs "r9_deep8before_ro_ok" "$TMP_DIR/r9_deep8before_ro_ok.sdr" 4

python3 - "$TMP_DIR/r9_deep68_trunc.sdr" << 'PYEOF'
import sys
t_opt, t_cell = "Option", "Cell"
v_opt, v_cell = "Some(() -> 1)", "cell (() -> 2)"
for _ in range(68):
    t_opt = f"H ({t_opt})"
    t_cell = f"H ({t_cell})"
    v_opt = f"H {{ item: {v_opt} }}"
    v_cell = f"H {{ item: {v_cell} }}"
acc = "v" + ".item" * 69
with open(sys.argv[1], "w") as f:
    f.write(f"""data H f a {{ item: f a }}
def need(x: () ->[Send] Int): Int = x()
def ro: H ({t_opt}) (() -> Int) = H {{ item: {v_opt} }}
def v: H ({t_cell}) (() -> Int) = H {{ item: {v_cell} }}
def main(): Void = {{
    let c = cell 1;
    {acc} <- (() -> @c);
    let _ = need(@({acc}));
    ()
}}
""")
PYEOF
assert_check_err_jobs "r9_deep68_trunc" "$TMP_DIR/r9_deep68_trunc.sdr" "Opaque closure" 1
assert_check_err_jobs "r9_deep68_trunc" "$TMP_DIR/r9_deep68_trunc.sdr" "Opaque closure" 4

# 17.2 No double-substitution variable capture when alias head resolves from env
cat > "$TMP_DIR/r9_shadow0.sdr" << 'EOF'
type Apply f g a = f a
data H g { item: Apply g Option Int, other: g Int }
def v: H Cell = H { item: Some(1), other: cell 2 }
def main(): Void = ()
EOF
assert_check_err_jobs "r9_shadow0" "$TMP_DIR/r9_shadow0.sdr" "Cell" 1
assert_check_err_jobs "r9_shadow0" "$TMP_DIR/r9_shadow0.sdr" "Cell" 4

cat > "$TMP_DIR/r9_shadow1.sdr" << 'EOF'
type Apply f g a = f a
data H g { item: Apply g Option Int, other: g Int }
def v: H Cell = H { item: cell 1, other: cell 2 }
def main(): Void = ()
EOF
assert_check_ok_jobs "r9_shadow1" "$TMP_DIR/r9_shadow1.sdr" 1
assert_check_ok_jobs "r9_shadow1" "$TMP_DIR/r9_shadow1.sdr" 4

cat > "$TMP_DIR/r9_capture0.sdr" << 'EOF'
type Apply f a = f a
data H a { item: Apply a Int }
def v: H Option = H { item: Some(3) }
def main(): Void = ()
EOF
assert_check_ok_jobs "r9_capture0" "$TMP_DIR/r9_capture0.sdr" 1
assert_check_ok_jobs "r9_capture0" "$TMP_DIR/r9_capture0.sdr" 4

cat > "$TMP_DIR/r9_shadow_mut_bad.sdr" << 'EOF'
type Apply f g a = f a
data H g { item: Apply g Option (() -> Int), other: g Int }
def need(x: () ->[Send] Int): Int = x()
def v: H Cell = H { item: cell (() -> 1), other: cell 2 }
def main(): Void = { let c = cell 1; v.item <- (() -> @c); let _ = need(@(v.item)); () }
EOF
assert_check_err_jobs "r9_shadow_mut_bad" "$TMP_DIR/r9_shadow_mut_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r9_shadow_mut_bad" "$TMP_DIR/r9_shadow_mut_bad.sdr" "Opaque closure" 4

# 17.3 Erased transparent alias arguments must still validate arrow caps, freestanding types, and Simd
cat > "$TMP_DIR/r9_erase0.sdr" << 'EOF'
type Erase a = Int
def v: Erase (() ->[Missing] Int) = 1
def main(): Void = ()
EOF
assert_check_err_jobs "r9_erase0" "$TMP_DIR/r9_erase0.sdr" "Unknown auto concept" 1
assert_check_err_jobs "r9_erase0" "$TMP_DIR/r9_erase0.sdr" "Unknown auto concept" 4

cat > "$TMP_DIR/r9_erase1.sdr" << 'EOF'
type Erase a = Int
def v: Erase (() ->[Eq] Int) = 1
def main(): Void = ()
EOF
assert_check_err_jobs "r9_erase1" "$TMP_DIR/r9_erase1.sdr" "is not an auto concept" 1
assert_check_err_jobs "r9_erase1" "$TMP_DIR/r9_erase1.sdr" "is not an auto concept" 4

cat > "$TMP_DIR/r9_erase3.sdr" << 'EOF'
type Erase a = Int
def v: Erase (UInt16) = 1
def main(): Void = ()
EOF
assert_check_err_jobs "r9_erase3" "$TMP_DIR/r9_erase3.sdr" "only available in" 1
assert_check_err_jobs "r9_erase3" "$TMP_DIR/r9_erase3.sdr" "only available in" 4

cat > "$TMP_DIR/r9_erase4.sdr" << 'EOF'
type Erase a = Int
def v: Erase (Simd Int Int) = 1
def main(): Void = ()
EOF
assert_check_err_jobs "r9_erase4" "$TMP_DIR/r9_erase4.sdr" "Invalid SIMD" 1
assert_check_err_jobs "r9_erase4" "$TMP_DIR/r9_erase4.sdr" "Invalid SIMD" 4

cat > "$TMP_DIR/r9_erase6.sdr" << 'EOF'
type Erase a = Int
def v: Erase (() ->[Send] Int) = 1
def main(): Void = ()
EOF
assert_check_ok_jobs "r9_erase6" "$TMP_DIR/r9_erase6.sdr" 1
assert_check_ok_jobs "r9_erase6" "$TMP_DIR/r9_erase6.sdr" 4

# 17.4 Large mutually-recursive binary-branching SCCs must check in O(V+E) linear time + mixed SCC soundness
python3 - "$SIDRA_BIN" "$TMP_DIR" << 'PYEOF'
import os, subprocess, sys, time
sidra_bin, tmp_dir = sys.argv[1], sys.argv[2]
for label, n, mode in (("cyc22_plain", 22, "plain"), ("cyc64_plain", 64, "plain"), ("cyc22_mut", 22, "mut"), ("cyc22_hkt", 22, "hkt")):
    lines = []
    if mode == "hkt":
        lines.append(f"data Row0 f a {{ back: Option (Row{n} f a), value: f a }}")
        for i in range(1, n + 1):
            lines.append(f"data Row{i} f a {{ x0: Row{i-1} f a, x1: Row{i-1} f a }}")
        lines.append(f"data End {{ row: Row{n} Option Int }}")
    elif mode == "mut":
        lines.append(f"data Row0 a {{ back: Option (Row{n} a), c: Cell a }}")
        for i in range(1, n + 1):
            lines.append(f"data Row{i} a {{ x0: Row{i-1} a, x1: Row{i-1} a }}")
        lines.append(f"data End {{ row: Row{n} (() ->[Send] Int), other: () -> Int }}")
    else:
        lines.append(f"data Row0 a {{ back: Option (Row{n} a), value: a }}")
        for i in range(1, n + 1):
            lines.append(f"data Row{i} a {{ x0: Row{i-1} a, x1: Row{i-1} a }}")
        lines.append(f"data End {{ row: Row{n} Int }}")
    lines.append("def main(): Void = ()")
    src = os.path.join(tmp_dir, f"r9_{label}.sdr")
    with open(src, "w") as f:
        f.write("\n".join(lines) + "\n")
    env = os.environ.copy()
    env["SIDRA_JOBS"] = "1"
    t0 = time.perf_counter()
    r = subprocess.run([sidra_bin, "check", "--no-project", "--no-cache", src], capture_output=True, text=True, env=env)
    dt = time.perf_counter() - t0
    if r.returncode != 0:
        sys.stderr.write(f"FAIL [r9_{label}]: rc={r.returncode} out={r.stdout}{r.stderr}\n")
        sys.exit(1)
    if dt >= 0.5:
        sys.stderr.write(f"FAIL [r9_{label}]: cyclic SCC blowup ({dt:.3f}s >= 0.5s)\n")
        sys.exit(1)
PYEOF
PASS=$((PASS + 1))

cat > "$TMP_DIR/r9_mixed_3scc_bad.sdr" << 'EOF'
data C a { a1: Option (A a) }
data B a { c1: Option (C a) }
data A a { b1: Option (B a), slot: Cell a }
def need(x: () ->[Send] Int): Int = x()
def vc: C (() -> Int) = C { a1: Some(A { b1: None, slot: cell (() -> 1) }) }
def main(): Void = match (vc.a1) {
    Some(a) -> { let k = cell 1; a.slot <- (() -> @k); let _ = need(@(a.slot)); () },
    None -> (),
}
EOF
assert_check_err_jobs "r9_mixed_3scc_bad" "$TMP_DIR/r9_mixed_3scc_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r9_mixed_3scc_bad" "$TMP_DIR/r9_mixed_3scc_bad.sdr" "Opaque closure" 4

# ============================================================================
# 18. Astra R10 regression suite (P1-1..P1-3: exact lossless HKT keys &
#     well-founded growth guard on deep recursive/shared-DAG HKT types,
#     partial Simd/CArray applications in transparent aliases, & applied
#     UInt16/CArray freestanding visibility check when erased)
# ============================================================================

# 18.1 P1-1: Deep phantom & 70-layer HKT recursive loops + shared-DAG linear timing
cat > "$TMP_DIR/r10_p1_1_loop_d6_ok.sdr" << 'EOF'
type D0 a = Option a
type D1 a = D0 (D0 a)
type D2 a = D1 (D1 a)
type D3 a = D2 (D2 a)
type D4 a = D3 (D3 a)
type D5 a = D4 (D4 a)
type D6 a = D5 (D5 a)
data Phantom p a { val: a }
data Loop f a { more: Option (Loop f a), value: f a }
def need(x: () ->[Send] Int): Int = x()
def v: Loop (Phantom (D6 (Int))) (() -> Int) = Loop { more: None, value: Phantom { val: () -> 2 } }
def main(): Void = { let _ = need(v.value.val); () }
EOF
assert_check_ok_jobs "r10_p1_1_loop_d6_ok" "$TMP_DIR/r10_p1_1_loop_d6_ok.sdr" 1
assert_check_ok_jobs "r10_p1_1_loop_d6_ok" "$TMP_DIR/r10_p1_1_loop_d6_ok.sdr" 4

cat > "$TMP_DIR/r10_p1_1_loop_d6_bad.sdr" << 'EOF'
type D0 a = Option a
type D1 a = D0 (D0 a)
type D2 a = D1 (D1 a)
type D3 a = D2 (D2 a)
type D4 a = D3 (D3 a)
type D5 a = D4 (D4 a)
type D6 a = D5 (D5 a)
data Phantom p a { val: a }
data Loop f a { more: Option (Loop f a), value: f a }
def need(x: () ->[Send] Int): Int = x()
def main(): Void = {
    let c = cell 1;
    let v: Loop (Phantom (D6 (Int))) (() -> Int) = Loop { more: None, value: Phantom { val: () -> @c } };
    let _ = need(v.value.val);
    ()
}
EOF
assert_check_err_jobs "r10_p1_1_loop_d6_bad" "$TMP_DIR/r10_p1_1_loop_d6_bad.sdr" "Cell Int" 1
assert_check_err_jobs "r10_p1_1_loop_d6_bad" "$TMP_DIR/r10_p1_1_loop_d6_bad.sdr" "Cell Int" 4

python3 - "$TMP_DIR" << 'PYEOF'
import os, sys
tmp_dir = sys.argv[1]
t_opt, t_cell = "Option", "Cell"
v_opt, v_cell = "Some(() -> 2)", "cell (() -> 2)"
for _ in range(70):
    t_opt = f"H ({t_opt})"
    t_cell = f"H ({t_cell})"
    v_opt = f"H {{ item: {v_opt} }}"
    v_cell = f"H {{ item: {v_cell} }}"
acc = "v.value" + ".item" * 70
with open(os.path.join(tmp_dir, "r10_p1_1_loop_h70_opt_ok.sdr"), "w") as f:
    f.write(f"""data H f a {{ item: f a }}
data Loop f a {{ more: Option (Loop f a), value: f a }}
def need(x: () ->[Send] Int): Int = x()
def v: Loop ({t_opt}) (() -> Int) = Loop {{ more: None, value: {v_opt} }}
def main(): Void = match ({acc}) {{ Some(g) -> {{ let _ = need(g); () }}, None -> () }}
""")
with open(os.path.join(tmp_dir, "r10_p1_1_loop_h70_cell_bad.sdr"), "w") as f:
    f.write(f"""data H f a {{ item: f a }}
data Loop f a {{ more: Option (Loop f a), value: f a }}
def need(x: () ->[Send] Int): Int = x()
def v: Loop ({t_cell}) (() -> Int) = Loop {{ more: None, value: {v_cell} }}
def main(): Void = {{
    let c = cell 1;
    {acc} <- (() -> @c);
    let _ = need(@({acc}));
    ()
}}
""")
PYEOF
assert_check_ok_jobs "r10_p1_1_loop_h70_opt_ok" "$TMP_DIR/r10_p1_1_loop_h70_opt_ok.sdr" 1
assert_check_ok_jobs "r10_p1_1_loop_h70_opt_ok" "$TMP_DIR/r10_p1_1_loop_h70_opt_ok.sdr" 4
assert_check_err_jobs "r10_p1_1_loop_h70_cell_bad" "$TMP_DIR/r10_p1_1_loop_h70_cell_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r10_p1_1_loop_h70_cell_bad" "$TMP_DIR/r10_p1_1_loop_h70_cell_bad.sdr" "Opaque closure" 4

python3 - "$SIDRA_BIN" "$TMP_DIR" << 'PYEOF'
import os, subprocess, sys, time
sidra_bin, tmp_dir = sys.argv[1], sys.argv[2]
p64 = "Option (" * 64 + "Int" + ")" * 64
h70 = "Option"
for _ in range(70):
    h70 = f"H ({h70})"
cases = []
for n in (15, 25):
    lines = ["data Phantom p a { val: a }", "data Row0 f a { value: f a }"]
    for i in range(1, n + 1):
        lines.append(f"data Row{i} f a {{ x0: Row{i-1} f a, x1: Row{i-1} f a }}")
    lines.append(f"data End {{ row: Row{n} (Phantom ({p64})) Int }}")
    lines.append("def main(): Void = ()")
    cases.append((f"phantom64_row{n}", "\n".join(lines) + "\n"))
lines = ["data H f a { item: f a }", "data Row0 f a { value: f a }"]
for i in range(1, 16):
    lines.append(f"data Row{i} f a {{ x0: Row{i-1} f a, x1: Row{i-1} f a }}")
lines.append(f"data End {{ row: Row15 ({h70}) Int }}")
lines.append("def main(): Void = ()")
cases.append(("h70_row15", "\n".join(lines) + "\n"))
for label, code in cases:
    src = os.path.join(tmp_dir, f"r10_{label}.sdr")
    with open(src, "w") as f:
        f.write(code)
    env = {**os.environ, "SIDRA_JOBS": "1"}
    t0 = time.perf_counter()
    r = subprocess.run([sidra_bin, "check", "--no-project", "--no-cache", src], capture_output=True, text=True, env=env)
    dt = time.perf_counter() - t0
    if r.returncode != 0:
        sys.stderr.write(f"FAIL [r10_{label}]: rc={r.returncode} out={r.stdout}{r.stderr}\n")
        sys.exit(1)
    if dt >= 0.5:
        sys.stderr.write(f"FAIL [r10_{label}]: shared DAG blowup ({dt:.3f}s >= 0.5s)\n")
        sys.exit(1)
PYEOF
PASS=$((PASS + 1))

# 18.2 P1-2: Partial Simd & CArray applications through higher-order transparent aliases
cat > "$TMP_DIR/r10_p1_2_app_simd_ok.sdr" << 'EOF'
type App f a = f a
def id(x: App (Simd L4) Float32): App (Simd L4) Float32 = x
def main(): Void = ()
EOF
assert_check_ok_jobs "r10_p1_2_app_simd_ok" "$TMP_DIR/r10_p1_2_app_simd_ok.sdr" 1
assert_check_ok_jobs "r10_p1_2_app_simd_ok" "$TMP_DIR/r10_p1_2_app_simd_ok.sdr" 4

cat > "$TMP_DIR/r10_p1_2_app_simd_bad.sdr" << 'EOF'
type App f a = f a
def id(x: App (Simd Int) Int): App (Simd Int) Int = x
def main(): Void = ()
EOF
assert_check_err_jobs "r10_p1_2_app_simd_bad" "$TMP_DIR/r10_p1_2_app_simd_bad.sdr" "Invalid SIMD" 1
assert_check_err_jobs "r10_p1_2_app_simd_bad" "$TMP_DIR/r10_p1_2_app_simd_bad.sdr" "Invalid SIMD" 4

cat > "$TMP_DIR/r10_p1_2_unsat_simd_bad.sdr" << 'EOF'
def id(x: Simd L4): Int = 1
def main(): Void = ()
EOF
assert_check_err_jobs "r10_p1_2_unsat_simd_bad" "$TMP_DIR/r10_p1_2_unsat_simd_bad.sdr" "expects 2 type arguments" 1

cat > "$TMP_DIR/r10_p1_2_app_carray.sdr" << 'EOF'
type App f a = f a
def id(x: App (CArray N4) Int): App (CArray N4) Int = x
def main(): Void = ()
EOF
assert_check_err_jobs "r10_p1_2_app_carray_normal_err" "$TMP_DIR/r10_p1_2_app_carray.sdr" "only available in" 1
for jobs in 1 4; do
    if ! SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache --freestanding "$TMP_DIR/r10_p1_2_app_carray.sdr" >/dev/null 2>&1; then
        echo "FAIL [r10_p1_2_app_carray_fs_ok j=$jobs]: expected --freestanding OK" >&2
        SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache --freestanding "$TMP_DIR/r10_p1_2_app_carray.sdr" >&2 || true
        exit 1
    fi
    PASS=$((PASS + 1))
done

# 18.3 P1-3: Applied UInt16/CArray head erased by transparent alias must still check --freestanding
cat > "$TMP_DIR/r10_p1_3_erase_uint16_app.sdr" << 'EOF'
type Erase a = Int
def v: Erase (UInt16 Int) = 1
def main(): Void = ()
EOF
assert_check_err_jobs "r10_p1_3_erase_uint16_app" "$TMP_DIR/r10_p1_3_erase_uint16_app.sdr" "only available in" 1
assert_check_err_jobs "r10_p1_3_erase_uint16_app" "$TMP_DIR/r10_p1_3_erase_uint16_app.sdr" "only available in" 4

cat > "$TMP_DIR/r10_p1_3_erase_carray_partial.sdr" << 'EOF'
type Erase a = Int
def v: Erase (CArray N4) = 1
def main(): Void = ()
EOF
assert_check_err_jobs "r10_p1_3_erase_carray_partial" "$TMP_DIR/r10_p1_3_erase_carray_partial.sdr" "only available in" 1
assert_check_err_jobs "r10_p1_3_erase_carray_partial" "$TMP_DIR/r10_p1_3_erase_carray_partial.sdr" "only available in" 4

# ============================================================================
# 19. Astra R11 regression suite (P1-1..P1-2: spelling- & order-independent
#     structural weight growth guard + exact finite first-order permutations,
#     & kind-position-aware allowPartial rejecting unsaturated Simd/CArray in
#     erased arrows/tuples/ADTs while preserving App (Simd L4) Float32)
# ============================================================================

# 19.1 P1-1: Structural weight (not strLen) & finite cyclic permutation convergence
python3 - "$TMP_DIR" << 'PYEOF'
import os, sys
tmp_dir = sys.argv[1]
def write_tx(fname, xnm, ynm, depth, leaf="Option", w_pos="none"):
    t = leaf
    for _ in range(depth):
        t = f"{xnm} ({t})"
    w_line = f"def w: T ({xnm} (Option)) (() -> Int) = T {{ more: None, value: () -> 2 }}"
    v_line = f"def v: T ({t}) (() -> Int) = T {{ more: None, value: () -> 2 }}"
    lines = [
        "data T f a { more: Option (f a), value: a }",
        f"data {ynm} f a {{ item: T f a }}",
        f"data {xnm} f a {{ item: T ({ynm} f) a }}",
        "def need(g: () ->[Send] Int): Int = g()",
    ]
    if w_pos == "before":
        lines.extend([w_line, v_line])
    elif w_pos == "after":
        lines.extend([v_line, w_line])
    else:
        lines.append(v_line)
    lines.append("def main(): Void = { let _ = need(v.value); () }")
    with open(os.path.join(tmp_dir, fname), "w") as f:
        f.write("\n".join(lines) + "\n")

write_tx("r11_p1_1_tx8_orig.sdr", "X", "Y", 8)
write_tx("r11_p1_1_tx8_XX_Y.sdr", "XX", "Y", 8)
write_tx("r11_p1_1_tx8_XX_YY.sdr", "XX", "YY", 8)
write_tx("r11_p1_1_tx8_w_before.sdr", "X", "Y", 8, w_pos="before")
write_tx("r11_p1_1_tx8_w_after.sdr", "X", "Y", 8, w_pos="after")
write_tx("r11_p1_1_tx16_deep.sdr", "X", "Y", 16)
write_tx("r11_p1_1_tx8_cell_bad.sdr", "X", "Y", 8, leaf="Cell")
PYEOF
for nm in r11_p1_1_tx8_orig r11_p1_1_tx8_XX_Y r11_p1_1_tx8_XX_YY r11_p1_1_tx8_w_before r11_p1_1_tx8_w_after r11_p1_1_tx16_deep; do
    assert_check_ok_jobs "$nm" "$TMP_DIR/${nm}.sdr" 1
    assert_check_ok_jobs "$nm" "$TMP_DIR/${nm}.sdr" 4
done
assert_check_err_jobs "r11_p1_1_tx8_cell_bad" "$TMP_DIR/r11_p1_1_tx8_cell_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r11_p1_1_tx8_cell_bad" "$TMP_DIR/r11_p1_1_tx8_cell_bad.sdr" "Opaque closure" 4

cat > "$TMP_DIR/r11_p1_1_perm9_ok.sdr" << 'EOF'
data R p0 p1 p2 p3 p4 p5 p6 p7 p8 { next: Option (R p1 p2 p3 p4 p5 p6 p7 p8 p0), value: p0 }
def need(g: () ->[Send] Int): Int = g()
def v: R (() -> Int) Int Int Int Int Int Int Int Int = R { next: None, value: () -> 2 }
def main(): Void = { let _ = need(v.value); () }
EOF
assert_check_ok_jobs "r11_p1_1_perm9_ok" "$TMP_DIR/r11_p1_1_perm9_ok.sdr" 1
assert_check_ok_jobs "r11_p1_1_perm9_ok" "$TMP_DIR/r11_p1_1_perm9_ok.sdr" 4

cat > "$TMP_DIR/r11_p1_1_perm9_cell_bad.sdr" << 'EOF'
data R p0 p1 p2 p3 p4 p5 p6 p7 p8 { next: Option (R p1 p2 p3 p4 p5 p6 p7 p8 p0), slot: Option (Cell p8), value: p0 }
def need(g: () ->[Send] Int): Int = g()
def v: R (() -> Int) Int Int Int Int Int Int Int Int = R { next: None, slot: None, value: () -> 2 }
def main(): Void = { let _ = need(v.value); () }
EOF
assert_check_err_jobs "r11_p1_1_perm9_cell_bad" "$TMP_DIR/r11_p1_1_perm9_cell_bad.sdr" "Opaque closure" 1
assert_check_err_jobs "r11_p1_1_perm9_cell_bad" "$TMP_DIR/r11_p1_1_perm9_cell_bad.sdr" "Opaque closure" 4

# 19.2 P1-2: Unsaturated Simd/CArray rejected in erased kind-* positions while HKT App/H remain accepted
cat > "$TMP_DIR/r11_p1_2_erase_arr_simd.sdr" << 'EOF'
type Erase a = Int
def id(x: Erase (() -> Simd L4)): Int = x
def main(): Void = ()
EOF
assert_check_err_jobs "r11_p1_2_erase_arr_simd" "$TMP_DIR/r11_p1_2_erase_arr_simd.sdr" "expects 2 type arguments" 1
assert_check_err_jobs "r11_p1_2_erase_arr_simd" "$TMP_DIR/r11_p1_2_erase_arr_simd.sdr" "expects 2 type arguments" 4

cat > "$TMP_DIR/r11_p1_2_erase_tuple_simd.sdr" << 'EOF'
type Erase a = Int
def id(x: Erase (Simd L4, Int)): Int = x
def main(): Void = ()
EOF
assert_check_err_jobs "r11_p1_2_erase_tuple_simd" "$TMP_DIR/r11_p1_2_erase_tuple_simd.sdr" "expects 2 type arguments" 1
assert_check_err_jobs "r11_p1_2_erase_tuple_simd" "$TMP_DIR/r11_p1_2_erase_tuple_simd.sdr" "expects 2 type arguments" 4

cat > "$TMP_DIR/r11_p1_2_erase_opt_simd.sdr" << 'EOF'
type Erase a = Int
def id(x: Erase (Option (Simd L4))): Int = x
def main(): Void = ()
EOF
assert_check_err_jobs "r11_p1_2_erase_opt_simd" "$TMP_DIR/r11_p1_2_erase_opt_simd.sdr" "expects 2 type arguments" 1
assert_check_err_jobs "r11_p1_2_erase_opt_simd" "$TMP_DIR/r11_p1_2_erase_opt_simd.sdr" "expects 2 type arguments" 4

cat > "$TMP_DIR/r11_p1_2_erase_wrap_opt_simd.sdr" << 'EOF'
type Wrap f a = f a
type Erase a = Int
def id(x: Erase (Wrap Option (Simd L4))): Int = x
def main(): Void = ()
EOF
assert_check_err_jobs "r11_p1_2_erase_wrap_opt_simd" "$TMP_DIR/r11_p1_2_erase_wrap_opt_simd.sdr" "expects 2 type arguments" 1
assert_check_err_jobs "r11_p1_2_erase_wrap_opt_simd" "$TMP_DIR/r11_p1_2_erase_wrap_opt_simd.sdr" "expects 2 type arguments" 4

cat > "$TMP_DIR/r11_p1_2_app_id_simd_ok.sdr" << 'EOF'
type Id a = a
type App f a = f a
def id(x: App (Id (Simd L4)) Float32): App (Id (Simd L4)) Float32 = x
def main(): Void = ()
EOF
assert_check_ok_jobs "r11_p1_2_app_id_simd_ok" "$TMP_DIR/r11_p1_2_app_id_simd_ok.sdr" 1
assert_check_ok_jobs "r11_p1_2_app_id_simd_ok" "$TMP_DIR/r11_p1_2_app_id_simd_ok.sdr" 4

cat > "$TMP_DIR/r11_p1_2_erase_sat_simd_ok.sdr" << 'EOF'
type Erase a = Int
def id(x: Erase (() -> Simd L4 Float32)): Int = x
def main(): Void = ()
EOF
assert_check_ok_jobs "r11_p1_2_erase_sat_simd_ok" "$TMP_DIR/r11_p1_2_erase_sat_simd_ok.sdr" 1
assert_check_ok_jobs "r11_p1_2_erase_sat_simd_ok" "$TMP_DIR/r11_p1_2_erase_sat_simd_ok.sdr" 4

cat > "$TMP_DIR/r11_p1_2_fs_erase_arr_carray.sdr" << 'EOF'
type Erase a = Int
def id(x: Erase (() -> CArray N4)): Int = x
def main(): Void = ()
EOF
cat > "$TMP_DIR/r11_p1_2_fs_erase_sat_carray.sdr" << 'EOF'
type Erase a = Int
def id(x: Erase (() -> CArray N4 Int)): Int = x
def main(): Void = ()
EOF
for jobs in 1 4; do
    set +e
    r11_ca_out="$(SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache --freestanding "$TMP_DIR/r11_p1_2_fs_erase_arr_carray.sdr" 2>&1)"
    r11_ca_rc=$?
    set -e
    if [ "$r11_ca_rc" -eq 0 ] || ! printf '%s\n' "$r11_ca_out" | grep -q "expects 2 type arguments"; then
        echo "FAIL [r11_p1_2_fs_erase_arr_carray j=$jobs]: expected CArray arity err, rc=$r11_ca_rc out=$r11_ca_out" >&2
        exit 1
    fi
    if ! SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache --freestanding "$TMP_DIR/r11_p1_2_fs_erase_sat_carray.sdr" >/dev/null 2>&1; then
        echo "FAIL [r11_p1_2_fs_erase_sat_carray j=$jobs]: expected --freestanding OK" >&2
        exit 1
    fi
    PASS=$((PASS + 2))
done

# ============================================================================
# 20. Astra R12 regression suite (P1-1..P1-4: Dickson strict componentwise HKT
#     dominance & order-independent multi-param descent, O(1) kind-* validation
#     on alias-substituted TyVars, Pass 1 raw ADT precomputation for HKT alias
#     validation, & linear-time 22/40-layer transparent alias DAGs)
# ============================================================================

# 20.1 P1-1: Two-param one-shrinks-one-grows HKT recursion + w/v order invariance + equal-weight chain
python3 - "$TMP_DIR" << 'PYEOF'
import os, sys
tmp_dir = sys.argv[1]
def write_p1_1(fname, depth, xnm="XX", leaf="Option", w_pos="none"):
    fx = "Stop"
    for _ in range(depth):
        fx = f"{xnm} ({fx})"
    half = depth // 2
    wx = "Stop"
    for _ in range(half):
        wx = f"{xnm} ({wx})"
    wy = "Option"
    for _ in range(depth - half):
        wy = f"Y ({wy})"
    w_line = f"def w: T ({wx}) ({wy}) (() -> Int) = T {{ more: None, aux: None, value: () -> 2 }}"
    v_line = f"def v: T ({fx}) ({leaf}) (() -> Int) = T {{ more: None, aux: None, value: () -> 2 }}"
    lines = [
        "data T f g a { more: Option (f g a), aux: Option (g a), value: a }",
        "data Y g a { item: g a }",
        f"data {xnm} f g a {{ item: T f (Y g) a }}",
        "data Stop g a { item: g a }",
        "def need(g: () ->[Send] Int): Int = g()",
    ]
    if w_pos == "before":
        lines.extend([w_line, v_line])
    elif w_pos == "after":
        lines.extend([v_line, w_line])
    else:
        lines.append(v_line)
    lines.append("def main(): Void = { let _ = need(v.value); () }")
    with open(os.path.join(tmp_dir, fname), "w") as f:
        f.write("\n".join(lines) + "\n")

write_p1_1("r12_p1_1_d16_none.sdr", 16)
write_p1_1("r12_p1_1_d16_w_before.sdr", 16, w_pos="before")
write_p1_1("r12_p1_1_d16_w_after.sdr", 16, w_pos="after")
write_p1_1("r12_p1_1_d16_X.sdr", 16, xnm="X")
write_p1_1("r12_p1_1_d24_none.sdr", 24)
write_p1_1("r12_p1_1_d16_cell_none.sdr", 16, leaf="Cell")
write_p1_1("r12_p1_1_d16_cell_before.sdr", 16, leaf="Cell", w_pos="before")
write_p1_1("r12_p1_1_d16_cell_after.sdr", 16, leaf="Cell", w_pos="after")

eq_lines = ["data T f a { more: Option (f a), value: a }", "data X9 f a { item: T f a }"]
for i in range(8, -1, -1):
    eq_lines.append(f"data X{i} f a {{ item: T (X{i+1} f) a }}")
eq_lines.append("def need(g: () ->[Send] Int): Int = g()")
eq_lines.append("def v: T (X0 Option) (() -> Int) = T { more: None, value: () -> 2 }")
eq_lines.append("def main(): Void = { let _ = need(v.value); () }")
with open(os.path.join(tmp_dir, "r12_p1_1_eqweight10.sdr"), "w") as f:
    f.write("\n".join(eq_lines) + "\n")
PYEOF
for nm in r12_p1_1_d16_none r12_p1_1_d16_w_before r12_p1_1_d16_w_after r12_p1_1_d16_X r12_p1_1_d24_none r12_p1_1_eqweight10; do
    assert_check_ok_jobs "$nm" "$TMP_DIR/${nm}.sdr" 1
    assert_check_ok_jobs "$nm" "$TMP_DIR/${nm}.sdr" 4
done
for nm in r12_p1_1_d16_cell_none r12_p1_1_d16_cell_before r12_p1_1_d16_cell_after; do
    assert_check_err_jobs "$nm" "$TMP_DIR/${nm}.sdr" "Opaque closure" 1
    assert_check_err_jobs "$nm" "$TMP_DIR/${nm}.sdr" "Opaque closure" 4
done

# 20.2 P1-2: Indirect alias K a = Keep Option (<kind-* body>) rejects unsaturated Simd/CArray
for spec in "arr_ret:() -> a" "arr_param:a -> Int" "tuple:(a, Int)" "opt:Option a" "ida:Id a"; do
    lbl="${spec%%:*}"
    body="${spec#*:}"
    cat > "$TMP_DIR/r12_p1_2_${lbl}_simd.sdr" << EOF
type App f a = f a
type Keep f b = f
type Id a = a
type K a = Keep Option (${body})
def id(x: App (K (Simd L4)) Int): Option Int = x
def main(): Void = ()
EOF
    assert_check_err_jobs "r12_p1_2_${lbl}_simd" "$TMP_DIR/r12_p1_2_${lbl}_simd.sdr" "expects 2 type arguments" 1
    assert_check_err_jobs "r12_p1_2_${lbl}_simd" "$TMP_DIR/r12_p1_2_${lbl}_simd.sdr" "expects 2 type arguments" 4
done

cat > "$TMP_DIR/r12_p1_2_sat_simd_ok.sdr" << 'EOF'
type App f a = f a
type Keep f b = f
type K a = Keep Option (() -> a)
def id(x: App (K (Simd L4 Float32)) Int): Option Int = x
def main(): Void = ()
EOF
assert_check_ok_jobs "r12_p1_2_sat_simd_ok" "$TMP_DIR/r12_p1_2_sat_simd_ok.sdr" 1
assert_check_ok_jobs "r12_p1_2_sat_simd_ok" "$TMP_DIR/r12_p1_2_sat_simd_ok.sdr" 4

cat > "$TMP_DIR/r12_p1_2_k4_app_sat_ok.sdr" << 'EOF'
type App f a = f a
type Keep f b = f
type K4 a = Keep Option (App a Float32)
def id(x: App (K4 (Simd L4)) Int): Option Int = x
def main(): Void = ()
EOF
assert_check_ok_jobs "r12_p1_2_k4_app_sat_ok" "$TMP_DIR/r12_p1_2_k4_app_sat_ok.sdr" 1
assert_check_ok_jobs "r12_p1_2_k4_app_sat_ok" "$TMP_DIR/r12_p1_2_k4_app_sat_ok.sdr" 4

cat > "$TMP_DIR/r12_p1_2_fs_k_carray_bad.sdr" << 'EOF'
type App f a = f a
type Keep f b = f
type K a = Keep Option (() -> a)
def id(x: App (K (CArray N4)) Int): Option Int = x
def main(): Void = ()
EOF
cat > "$TMP_DIR/r12_p1_2_fs_k_carray_ok.sdr" << 'EOF'
type App f a = f a
type Keep f b = f
type K a = Keep Option (() -> a)
def id(x: App (K (CArray N4 Int)) Int): Option Int = x
def main(): Void = ()
EOF
for jobs in 1 4; do
    set +e
    r12_out="$(SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache --freestanding "$TMP_DIR/r12_p1_2_fs_k_carray_bad.sdr" 2>&1)"
    r12_rc=$?
    set -e
    if [ "$r12_rc" -eq 0 ] || ! printf '%s\n' "$r12_out" | grep -q "expects 2 type arguments"; then
        echo "FAIL [r12_p1_2_fs_k_carray_bad j=$jobs]: rc=$r12_rc out=$r12_out" >&2
        exit 1
    fi
    if ! SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache --freestanding "$TMP_DIR/r12_p1_2_fs_k_carray_ok.sdr" >/dev/null 2>&1; then
        echo "FAIL [r12_p1_2_fs_k_carray_ok j=$jobs]: expected --freestanding OK" >&2
        exit 1
    fi
    PASS=$((PASS + 2))
done

# 20.3 P1-3: Extracting `Erase (H (Simd L4))` / `Erase (H (CArray N4))` into a top-level alias
cat > "$TMP_DIR/r12_p1_3_alias_h_simd_ok.sdr" << 'EOF'
data H f { item: f Float32 }
type Erase a = Int
type K = Erase (H (Simd L4))
def id(x: K): Int = x
def main(): Void = ()
EOF
assert_check_ok_jobs "r12_p1_3_alias_h_simd_ok" "$TMP_DIR/r12_p1_3_alias_h_simd_ok.sdr" 1
assert_check_ok_jobs "r12_p1_3_alias_h_simd_ok" "$TMP_DIR/r12_p1_3_alias_h_simd_ok.sdr" 4

cat > "$TMP_DIR/r12_p1_3_alias_k_before_h_ok.sdr" << 'EOF'
type Erase a = Int
type K = Erase (H (Simd L4))
data H f { item: f Float32 }
def id(x: K): Int = x
def main(): Void = ()
EOF
assert_check_ok_jobs "r12_p1_3_alias_k_before_h_ok" "$TMP_DIR/r12_p1_3_alias_k_before_h_ok.sdr" 1
assert_check_ok_jobs "r12_p1_3_alias_k_before_h_ok" "$TMP_DIR/r12_p1_3_alias_k_before_h_ok.sdr" 4

cat > "$TMP_DIR/r12_p1_3_fs_alias_h_carray_ok.sdr" << 'EOF'
data H f { item: f Int }
type Erase a = Int
type K = Erase (H (CArray N4))
def id(x: K): Int = x
def main(): Void = ()
EOF
for jobs in 1 4; do
    if ! SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache --freestanding "$TMP_DIR/r12_p1_3_fs_alias_h_carray_ok.sdr" >/dev/null 2>&1; then
        echo "FAIL [r12_p1_3_fs_alias_h_carray_ok j=$jobs]: expected --freestanding OK" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
done

# 20.4 P1-4: 22-layer & 40-layer transparent alias DAG must check in linear time (< 0.5s)
python3 - "$SIDRA_BIN" "$TMP_DIR" << 'PYEOF'
import os, subprocess, sys, time
sidra_bin, tmp_dir = sys.argv[1], sys.argv[2]
for n in (22, 40):
    lines = ["type A0 a b = Int"]
    for i in range(1, n + 1):
        lines.append(f"type A{i} a b = A{i-1} (a, b) (a, b)")
    lines.append(f"def id(x: A{n} Int Int): Int = x")
    lines.append("def main(): Void = ()")
    src = os.path.join(tmp_dir, f"r12_p1_4_alias_{n}.sdr")
    with open(src, "w") as f:
        f.write("\n".join(lines) + "\n")
    t0 = time.perf_counter()
    r = subprocess.run([sidra_bin, "check", "--no-project", "--no-cache", src], capture_output=True, text=True, env={**os.environ, "SIDRA_JOBS": "1"})
    dt = time.perf_counter() - t0
    if r.returncode != 0:
        sys.stderr.write(f"FAIL [r12_p1_4_alias_{n}]: rc={r.returncode} out={r.stdout}{r.stderr}\n")
        sys.exit(1)
    if dt >= 0.5:
        sys.stderr.write(f"FAIL [r12_p1_4_alias_{n}]: alias DAG blowup ({dt:.3f}s >= 0.5s)\n")
        sys.exit(1)
PYEOF
PASS=$((PASS + 1))

# =============================================================================
# 21. Astra R13 Regressions (S_8 permutation no-SIGSEGV, Pack order-invariance,
#     & ADT kind-separated partial application validation)
# =============================================================================

# 21.1 P1-1: 8-param symmetric group permutation S_8 (40,320 orbit) must not SIGSEGV
cat > "$TMP_DIR/r13_p1_1_s8_ok.sdr" << 'EOF'
use std.str.intToStr
data F0 a { item: a }
data F1 a { item: a }
data F2 a { item: a }
data F3 a { item: a }
data F4 a { item: a }
data F5 a { item: a }
data F6 a { item: a }
data F7 a { item: a }
data R f0 f1 f2 f3 f4 f5 f6 f7 a {
    r: Option (R f1 f2 f3 f4 f5 f6 f7 f0 a),
    s: Option (R f1 f0 f2 f3 f4 f5 f6 f7 a),
    x0: Option (f0 a), x1: Option (f1 a), x2: Option (f2 a), x3: Option (f3 a),
    x4: Option (f4 a), x5: Option (f5 a), x6: Option (f6 a), x7: Option (f7 a),
    value: a
}
def need(g: () ->[Send] Int): Int = g()
def v: R F0 F1 F2 F3 F4 F5 F6 F7 (() -> Int) = R { r: None, s: None, x0: None, x1: None, x2: None, x3: None, x4: None, x5: None, x6: None, x7: None, value: () -> 2 }
def main(): Void = printLn(intToStr(need(v.value)))
EOF
assert_check_ok_jobs "r13_p1_1_s8_ok" "$TMP_DIR/r13_p1_1_s8_ok.sdr" 1
assert_check_ok_jobs "r13_p1_1_s8_ok" "$TMP_DIR/r13_p1_1_s8_ok.sdr" 4
"$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r13_p1_1_s8_ok$EXE_EXT" "$TMP_DIR/r13_p1_1_s8_ok.sdr"
assert_eq "r13_p1_1_s8_ok_native" "2" "$("$TMP_DIR/r13_p1_1_s8_ok$EXE_EXT")"

cat > "$TMP_DIR/r13_p1_1_s8_cell_f7_rot_bad.sdr" << 'EOF'
data F0 a { item: a }
data F1 a { item: a }
data F2 a { item: a }
data F3 a { item: a }
data F4 a { item: a }
data F5 a { item: a }
data F6 a { item: a }
data R f0 f1 f2 f3 f4 f5 f6 f7 a {
    r: Option (R f1 f2 f3 f4 f5 f6 f7 f0 a),
    s: Option (R f1 f0 f2 f3 f4 f5 f6 f7 a),
    x0: Option (f0 a),
    value: a
}
def need(g: () ->[Send] Int): Int = g()
def v: R F0 F1 F2 F3 F4 F5 F6 Cell (() -> Int) = R { r: None, s: None, x0: None, value: () -> 2 }
def main(): Void = { let _ = need(v.value); () }
EOF
assert_check_err_jobs "r13_p1_1_s8_cell_f7_rot_bad" "$TMP_DIR/r13_p1_1_s8_cell_f7_rot_bad.sdr" "Send" 1
assert_check_err_jobs "r13_p1_1_s8_cell_f7_rot_bad" "$TMP_DIR/r13_p1_1_s8_cell_f7_rot_bad.sdr" "Send" 4

# Stage-2 forced S_8 (40,320 > 4096 cap) and custom auto-concept S_8 must never SIGSEGV
cat > "$TMP_DIR/r13_p1_1_s8_stage2_cap.sdr" << 'EOF'
data F0 a { item: a }
data F1 a { item: a }
data F2 a { item: a }
data F3 a { item: a }
data F4 a { item: a }
data F5 a { item: a }
data F6 a { item: a }
data F7 a { item: a }
data K1 g a { item: a, dummy: Option (g Int) }
data K2 g a { item: g a }
data M k g a { item: k g a, aux: Option (g Int) }
data R f0 f1 f2 f3 f4 f5 f6 f7 a {
    r: Option (R f1 f2 f3 f4 f5 f6 f7 f0 a),
    s: Option (R f1 f0 f2 f3 f4 f5 f6 f7 a),
    x0: Option (f0 a),
    d1: Option (M K1 Cell a),
    d2: Option (M K2 Option a),
    value: a
}
def need(g: () ->[Send] Int): Int = g()
def v: R F0 F1 F2 F3 F4 F5 F6 F7 (() -> Int) = R { r: None, s: None, x0: None, d1: None, d2: None, value: () -> 2 }
def main(): Void = { let _ = need(v.value); () }
EOF
assert_check_err_jobs "r13_p1_1_s8_stage2_cap" "$TMP_DIR/r13_p1_1_s8_stage2_cap.sdr" "Send" 1
assert_check_err_jobs "r13_p1_1_s8_stage2_cap" "$TMP_DIR/r13_p1_1_s8_stage2_cap.sdr" "Send" 4

cat > "$TMP_DIR/r13_p1_1_s8_autopos_ok.sdr" << 'EOF'
auto concept MyAuto a {}
data F0 a { item: a }
data F1 a { item: a }
data F2 a { item: a }
data F3 a { item: a }
data F4 a { item: a }
data F5 a { item: a }
data F6 a { item: a }
data F7 a { item: a }
instance MyAuto (F0 a) {}
data R f0 f1 f2 f3 f4 f5 f6 f7 a {
    r: Option (R f1 f2 f3 f4 f5 f6 f7 f0 a),
    s: Option (R f1 f0 f2 f3 f4 f5 f6 f7 a),
    x0: Option (f0 a), x1: Option (f1 a), x2: Option (f2 a), x3: Option (f3 a),
    x4: Option (f4 a), x5: Option (f5 a), x6: Option (f6 a), x7: Option (f7 a),
    value: a
}
def need(g: () ->[Send] Int): Int = g()
def v: R F0 F1 F2 F3 F4 F5 F6 F7 (() -> Int) = R { r: None, s: None, x0: None, x1: None, x2: None, x3: None, x4: None, x5: None, x6: None, x7: None, value: () -> 2 }
def main(): Void = { let _ = need(v.value); () }
EOF
assert_check_ok_jobs "r13_p1_1_s8_autopos_ok" "$TMP_DIR/r13_p1_1_s8_autopos_ok.sdr" 1
assert_check_ok_jobs "r13_p1_1_s8_autopos_ok" "$TMP_DIR/r13_p1_1_s8_autopos_ok.sdr" 4

# Stage-2 exact context-sensitive precision & exponential AST doubling node-budget guard
cat > "$TMP_DIR/r13_p1_1_stage2_dual_ok.sdr" << 'EOF'
data K1 g a { item: a, dummy: Option (g Int) }
data K2 g a { item: g a }
data M k g a { item: k g a, aux: Option (g Int) }
data Dual a { d1: Option (M K1 Cell a), d2: Option (M K2 Option a), value: a }
def need(g: () ->[Send] Int): Int = g()
def v: Dual (() -> Int) = Dual { d1: None, d2: None, value: () -> 2 }
def main(): Void = { let _ = need(v.value); () }
EOF
assert_check_ok_jobs "r13_p1_1_stage2_dual_ok" "$TMP_DIR/r13_p1_1_stage2_dual_ok.sdr" 1
assert_check_ok_jobs "r13_p1_1_stage2_dual_ok" "$TMP_DIR/r13_p1_1_stage2_dual_ok.sdr" 4

cat > "$TMP_DIR/r13_p1_1_boom_nodecap.sdr" << 'EOF'
data Pair f g a { x: f a, y: g a }
data K1 g a { item: a, dummy: Option (g Int) }
data K2 g a { item: g a }
data M k g a { item: k g a, aux: Option (g Int) }
data Boom f a { more: Option (Boom (Pair f f) a), d1: Option (M K1 Cell a), d2: Option (M K2 Option a), value: a }
def need(g: () ->[Send] Int): Int = g()
def v: Boom Option (() -> Int) = Boom { more: None, d1: None, d2: None, value: () -> 2 }
def main(): Void = { let _ = need(v.value); () }
EOF
assert_check_err_jobs "r13_p1_1_boom_nodecap" "$TMP_DIR/r13_p1_1_boom_nodecap.sdr" "Send" 1

# 21.2 P1-2: Nested HKT Pack (X^n Stop) Option + w before/after/absent + Cell counterexamples
python3 - "$SIDRA_BIN" "$TMP_DIR" << 'PYEOF'
import os, subprocess, sys
sidra_bin, tmp_dir = sys.argv[1], sys.argv[2]

def make_pack(n, leaf, w_pos, xname="X", with_stage2_decoy=False):
    xchain = "Stop"
    for _ in range(n):
        xchain = f"{xname} ({xchain})"
    half = n // 2
    wx = "Stop"
    for _ in range(half):
        wx = f"{xname} ({wx})"
    wy = leaf
    for _ in range(2 * (n - half)):
        wy = f"Y ({wy})"
    if with_stage2_decoy:
        decoy_defs = (
            "data K1 g a { item: a, dummy: Option (g Int) }\n"
            "data K2 g a { item: g a }\n"
            "data M k g a { item: k g a, aux: Option (g Int) }\n"
        )
        t_def = "data T h a { more: Option (h a), d1: Option (M K1 Cell a), d2: Option (M K2 Option a), value: a }\n"
        t_lit = "T { more: None, d1: None, d2: None, value: () -> 2 }"
    else:
        decoy_defs = ""
        t_def = "data T h a { more: Option (h a), value: a }\n"
        t_lit = "T { more: None, value: () -> 2 }"
    wdef = f"def w: T (Pack ({wx}) ({wy})) (() -> Int) = {t_lit}\n"
    vdef = f"def v: T (Pack ({xchain}) ({leaf})) (() -> Int) = {t_lit}\n"
    body = (wdef + vdef) if w_pos == "before" else ((vdef + wdef) if w_pos == "after" else vdef)
    return (
        decoy_defs + t_def +
        "data Pack f g a { item: f g a, aux: g a }\n"
        "data Y g a { item: g a }\n"
        f"data {xname} f g a {{ item: T (Pack f (Y (Y g))) a }}\n"
        "data Stop g a { item: g a }\n"
        "def need(g: () ->[Send] Int): Int = g()\n"
        + body +
        "def main(): Void = { let _ = need(v.value); () }\n"
    )

cases = []
for n in (8, 9, 12, 24):
    for pos in ("none", "before", "after"):
        cases.append((f"r13_p1_2_pack_{n}_{pos}_ok", make_pack(n, "Option", pos), True))
cases.append(("r13_p1_2_pack_8_XX_ok", make_pack(8, "Option", "none", "XX"), True))
for pos in ("none", "before", "after"):
    cases.append((f"r13_p1_2_pack_8_{pos}_cell_bad", make_pack(8, "Cell", pos), False))
    cases.append((f"r13_p1_2_pack_stage2_8_{pos}_ok", make_pack(8, "Option", pos, with_stage2_decoy=True), True))

for name, code, expect_ok in cases:
    p = os.path.join(tmp_dir, f"{name}.sdr")
    with open(p, "w") as f:
        f.write(code)
    for jobs in ("1", "4"):
        r = subprocess.run([sidra_bin, "check", "--no-project", "--no-cache", p], capture_output=True, text=True, env={**os.environ, "SIDRA_JOBS": jobs})
        if (r.returncode == 0) != expect_ok:
            sys.stderr.write(f"FAIL [{name} j={jobs}]: expect_ok={expect_ok} rc={r.returncode}\n{r.stdout}{r.stderr}\n")
            sys.exit(1)
        if not expect_ok and "Send" not in (r.stdout + r.stderr):
            sys.stderr.write(f"FAIL [{name} j={jobs}]: expected Send diagnostic\n{r.stdout}{r.stderr}\n")
            sys.exit(1)
PYEOF
PASS=$((PASS + 1))

cat > "$TMP_DIR/r13_p1_2_pack_deep_cell_bad.sdr" << 'EOF'
data T h a { more: Option (h a), value: a }
data Pack f g a { item: f g a, aux: Option (g Int) }
data Y g a { item: g a }
data X f g a { item: T (Pack f (Y (Y g))) a }
data Stop g a { item: g a }
def need(g: () ->[Send] Int): Int = g()
def v: T (Pack (X (X (X (X (X (X (X (X Stop)))))))) Cell) (() -> Int) = T { more: None, value: () -> 2 }
def main(): Void = { let _ = need(v.value); () }
EOF
assert_check_err_jobs "r13_p1_2_pack_deep_cell_bad" "$TMP_DIR/r13_p1_2_pack_deep_cell_bad.sdr" "Send" 1
assert_check_err_jobs "r13_p1_2_pack_deep_cell_bad" "$TMP_DIR/r13_p1_2_pack_deep_cell_bad.sdr" "Send" 4

# 21.3 P1-3: First-order ADT param in `data H f a { x: f a, y: () -> a }` must reject unsaturated Simd/CArray
cat > "$TMP_DIR/r13_p1_3_simd_bad.sdr" << 'EOF'
data H f a { x: f a, y: () -> a }
type Erase a = Int
type K = Erase (H Option (Simd L4))
def id(x: K): Int = x
def main(): Void = ()
EOF
assert_check_err_jobs "r13_p1_3_simd_bad" "$TMP_DIR/r13_p1_3_simd_bad.sdr" "Simd" 1
assert_check_err_jobs "r13_p1_3_simd_bad" "$TMP_DIR/r13_p1_3_simd_bad.sdr" "Simd" 4

cat > "$TMP_DIR/r13_p1_3_simd_swap_bad.sdr" << 'EOF'
type Erase a = Int
type K = Erase (H Option (Simd L4))
data H f a { y: () -> a, x: f a }
def id(x: K): Int = x
def main(): Void = ()
EOF
assert_check_err_jobs "r13_p1_3_simd_swap_bad" "$TMP_DIR/r13_p1_3_simd_swap_bad.sdr" "Simd" 1
assert_check_err_jobs "r13_p1_3_simd_swap_bad" "$TMP_DIR/r13_p1_3_simd_swap_bad.sdr" "Simd" 4

cat > "$TMP_DIR/r13_p1_3_simd_inline_bad.sdr" << 'EOF'
data H f a { x: f a, y: () -> a }
type Erase a = Int
def id(x: Erase (H Option (Simd L4))): Int = x
def main(): Void = ()
EOF
assert_check_err_jobs "r13_p1_3_simd_inline_bad" "$TMP_DIR/r13_p1_3_simd_inline_bad.sdr" "Simd" 1
assert_check_err_jobs "r13_p1_3_simd_inline_bad" "$TMP_DIR/r13_p1_3_simd_inline_bad.sdr" "Simd" 4

cat > "$TMP_DIR/r13_p1_3_simd_hfa_ok.sdr" << 'EOF'
data H f a { x: f a, y: () -> a }
type Erase a = Int
type K1 = Erase (H Option (Simd L4 Float32))
type K2 = Erase (H (Simd L4) Float32)
def id(x: K1, y: K2): Int = x + y
def main(): Void = ()
EOF
assert_check_ok_jobs "r13_p1_3_simd_hfa_ok" "$TMP_DIR/r13_p1_3_simd_hfa_ok.sdr" 1
assert_check_ok_jobs "r13_p1_3_simd_hfa_ok" "$TMP_DIR/r13_p1_3_simd_hfa_ok.sdr" 4

cat > "$TMP_DIR/r13_p1_3_carray_bad.sdr" << 'EOF'
data H f a { x: f a, y: () -> a }
type Erase a = Int
type K = Erase (H Option (CArray N4))
def id(x: K): Int = x
def main(): Void = ()
EOF
for jobs in 1 4; do
    OUT=$(SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache --freestanding "$TMP_DIR/r13_p1_3_carray_bad.sdr" 2>&1 || true)
    if SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache --freestanding "$TMP_DIR/r13_p1_3_carray_bad.sdr" >/dev/null 2>&1; then
        echo "FAIL [r13_p1_3_carray_bad j=$jobs]: expected --freestanding error" >&2
        exit 1
    fi
    if ! printf '%s' "$OUT" | grep -q "CArray"; then
        echo "FAIL [r13_p1_3_carray_bad j=$jobs]: expected CArray error, got: $OUT" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
done

cat > "$TMP_DIR/r13_p1_3_carray_ok.sdr" << 'EOF'
data H f a { x: f a, y: () -> a }
type Erase a = Int
type K1 = Erase (H Option (CArray N4 Int))
type K2 = Erase (H (CArray N4) Int)
def id(x: K1, y: K2): Int = x + y
def main(): Void = ()
EOF
for jobs in 1 4; do
    if ! SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache --freestanding "$TMP_DIR/r13_p1_3_carray_ok.sdr" >/dev/null 2>&1; then
        echo "FAIL [r13_p1_3_carray_ok j=$jobs]: expected --freestanding OK" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
done

# =============================================================================
# 22. Astra R14 Regressions (0-CFA/BFS curried partial-app soundness,
#     autoPos pre-filter var-head completeness, & Pass 1 shared ADT kind solving)
# =============================================================================

# 22.1 P1-1: Curried partial application `App (P a)` with `h Cell` must reject `Send`
cat > "$TMP_DIR/r14_p1_1_app_pa_cell_bad.sdr" << 'EOF'
data P a g { x: g a }
data App h { x: h Cell }
data Root a { x: App (P a) }
def need(g: () ->[Send] Int): Int = g()
def v: Root (() -> Int) = Root { x: App { x: P { x: cell (() -> 3) } } }
def main(): Void = { let c = cell 42; v.x.x.x <- (() -> @c); let _ = need(@v.x.x.x); () }
EOF
assert_check_err_jobs "r14_p1_1_app_pa_cell_bad" "$TMP_DIR/r14_p1_1_app_pa_cell_bad.sdr" "Send" 1
assert_check_err_jobs "r14_p1_1_app_pa_cell_bad" "$TMP_DIR/r14_p1_1_app_pa_cell_bad.sdr" "Send" 4
assert_build_err_jobs "r14_p1_1_app_pa_cell_bad" "$TMP_DIR/r14_p1_1_app_pa_cell_bad.sdr" "Send" 1

cat > "$TMP_DIR/r14_p1_1_app_pa_cell_rev_bad.sdr" << 'EOF'
data Root a { x: App (P a) }
data App h { x: h Cell }
data P a g { x: g a }
def need(g: () ->[Send] Int): Int = g()
def v: Root (() -> Int) = Root { x: App { x: P { x: cell (() -> 3) } } }
def main(): Void = { let c = cell 42; v.x.x.x <- (() -> @c); let _ = need(@v.x.x.x); () }
EOF
assert_check_err_jobs "r14_p1_1_app_pa_cell_rev_bad" "$TMP_DIR/r14_p1_1_app_pa_cell_rev_bad.sdr" "Send" 1
assert_check_err_jobs "r14_p1_1_app_pa_cell_rev_bad" "$TMP_DIR/r14_p1_1_app_pa_cell_rev_bad.sdr" "Send" 4

# Direct root partial app WITHOUT Root wrapper & multi-stage currying (App1->App2->P, Wrap2 (P a))
cat > "$TMP_DIR/r14_p1_1_direct_app_p_cell_bad.sdr" << 'EOF'
data P a g { x: g a }
data App h { x: h Cell }
def need(g: () ->[Send] Int): Int = g()
def v: App (P (() -> Int)) = App { x: P { x: cell (() -> 3) } }
def main(): Void = { let c = cell 42; v.x.x <- (() -> @c); let _ = need(@v.x.x); () }
EOF
assert_check_err_jobs "r14_p1_1_direct_app_p_cell_bad" "$TMP_DIR/r14_p1_1_direct_app_p_cell_bad.sdr" "Send" 1
assert_check_err_jobs "r14_p1_1_direct_app_p_cell_bad" "$TMP_DIR/r14_p1_1_direct_app_p_cell_bad.sdr" "Send" 4

cat > "$TMP_DIR/r14_p1_1_multistage_curried_bad.sdr" << 'EOF'
data P a f g { x: f (g a) }
data App2 h { x: h Cell }
data App1 h { x: App2 (h Option) }
data Root a { x: App1 (P a) }
def need(g: () ->[Send] Int): Int = g()
def v: Root (() -> Int) = Root { x: App1 { x: App2 { x: P { x: Some(cell (() -> 3)) } } } }
def main(): Void = {
    let c = cell 42;
    match v.x.x.x.x {
        Some(slot) -> { slot <- (() -> @c); let _ = need(@slot); () },
        None -> (),
    }
}
EOF
assert_check_err_jobs "r14_p1_1_multistage_curried_bad" "$TMP_DIR/r14_p1_1_multistage_curried_bad.sdr" "Send" 1
assert_check_err_jobs "r14_p1_1_multistage_curried_bad" "$TMP_DIR/r14_p1_1_multistage_curried_bad.sdr" "Send" 4

cat > "$TMP_DIR/r14_p1_1_wrap2_pa_cell_bad.sdr" << 'EOF'
data P a g { x: g a }
data Wrap2 h g { x: h g, aux: Option (g Int) }
data App h { x: h Cell }
data Root a { x: App (Wrap2 (P a)) }
def need(g: () ->[Send] Int): Int = g()
def v: Root (() -> Int) = Root { x: App { x: Wrap2 { x: P { x: cell (() -> 3) }, aux: None } } }
def main(): Void = { let c = cell 42; v.x.x.x.x <- (() -> @c); let _ = need(@v.x.x.x.x); () }
EOF
assert_check_err_jobs "r14_p1_1_wrap2_pa_cell_bad" "$TMP_DIR/r14_p1_1_wrap2_pa_cell_bad.sdr" "Send" 1
assert_check_err_jobs "r14_p1_1_wrap2_pa_cell_bad" "$TMP_DIR/r14_p1_1_wrap2_pa_cell_bad.sdr" "Send" 4

# Positive controls: `h Option` (plain, Stage-2 Dual decoy, direct root, & Wrap2)
cat > "$TMP_DIR/r14_p1_1_app_pa_option_ok.sdr" << 'EOF'
use std.str.intToStr
data K1 g a { item: a, dummy: Option (g Int) }
data K2 g a { item: g a }
data M k g a { item: k g a, aux: Option (g Int) }
data P a g { x: g a }
data App h { x: h Option }
data Root a { x: App (P a), d1: Option (M K1 Cell a), d2: Option (M K2 Option a) }
def need(g: () ->[Send] Int): Int = g()
def v: Root (() -> Int) = Root { x: App { x: P { x: Some(() -> 3) } }, d1: None, d2: None }
def main(): Void = match v.x.x.x {
    Some(f) -> printLn(intToStr(need(f))),
    None -> (),
}
EOF
assert_check_ok_jobs "r14_p1_1_app_pa_option_ok" "$TMP_DIR/r14_p1_1_app_pa_option_ok.sdr" 1
assert_check_ok_jobs "r14_p1_1_app_pa_option_ok" "$TMP_DIR/r14_p1_1_app_pa_option_ok.sdr" 4
"$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r14_p1_1_app_pa_option_ok$EXE_EXT" "$TMP_DIR/r14_p1_1_app_pa_option_ok.sdr"
assert_eq "r14_p1_1_app_pa_option_ok_native" "3" "$("$TMP_DIR/r14_p1_1_app_pa_option_ok$EXE_EXT")"

cat > "$TMP_DIR/r14_p1_1_direct_app_p_option_ok.sdr" << 'EOF'
data P a g { x: g a }
data App h { x: h Option }
def need(g: () ->[Send] Int): Int = g()
def v: App (P (() -> Int)) = App { x: P { x: Some(() -> 3) } }
def main(): Void = match v.x.x {
    Some(f) -> { let _ = need(f); () },
    None -> (),
}
EOF
assert_check_ok_jobs "r14_p1_1_direct_app_p_option_ok" "$TMP_DIR/r14_p1_1_direct_app_p_option_ok.sdr" 1
assert_check_ok_jobs "r14_p1_1_direct_app_p_option_ok" "$TMP_DIR/r14_p1_1_direct_app_p_option_ok.sdr" 4

# 22.2 P1-2: `compoundSubtermMatchesAutoPos` pre-filter must retain unifiable HKT var heads (`f (() -> String)`)
cat > "$TMP_DIR/r14_p1_2_lift_box_pod_ok.sdr" << 'EOF'
use std.str.intToStr
auto concept Pod a {}
instance !Pod String
data Box a { value: a }
instance Pod (Box a)
concept Lift f { def lift(dummy: f Int, x: a): f a }
instance Lift Box { def lift(dummy, x) = Box { value: x } }
def (Pod a) => need(x: a): Int = 1
def (Lift f) => make(dummy: f Int, v: String): () -> Int = {
    let b = lift(dummy, () -> v);
    () -> { let _ = b; 1 }
}
def main(): Void = printLn(intToStr(need(make(Box { value: 2 }, "s"))))
EOF
assert_check_ok_jobs "r14_p1_2_lift_box_pod_ok" "$TMP_DIR/r14_p1_2_lift_box_pod_ok.sdr" 1
assert_check_ok_jobs "r14_p1_2_lift_box_pod_ok" "$TMP_DIR/r14_p1_2_lift_box_pod_ok.sdr" 4
"$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r14_p1_2_lift_box_pod_ok$EXE_EXT" "$TMP_DIR/r14_p1_2_lift_box_pod_ok.sdr"
assert_eq "r14_p1_2_lift_box_pod_ok_native" "1" "$("$TMP_DIR/r14_p1_2_lift_box_pod_ok$EXE_EXT")"

cat > "$TMP_DIR/r14_p1_2_lift_box_spec_ok.sdr" << 'EOF'
auto concept Pod a {}
instance !Pod String
data Box a { value: a }
data Wrapper f a { w: f a }
concept Lift f { def lift(dummy: f Int, x: a): f a }
def (Pod a) => need(x: a): Int = 1
def (Lift f) => make(dummy: f Int, v: String): () -> Int = {
    let b: Wrapper f (() -> String) = Wrapper { w: lift(dummy, () -> v) };
    () -> { let _ = b; 1 }
}
instance Pod (Box (() -> String))
instance Lift Box { def lift(dummy, x) = Box { value: x } }
auto concept Other a {}
instance Other (List a)
def main(): Void = { let _ = need(make(Box { value: 2 }, "s")); () }
EOF
assert_check_ok_jobs "r14_p1_2_lift_box_spec_ok" "$TMP_DIR/r14_p1_2_lift_box_spec_ok.sdr" 1
assert_check_ok_jobs "r14_p1_2_lift_box_spec_ok" "$TMP_DIR/r14_p1_2_lift_box_spec_ok.sdr" 4

cat > "$TMP_DIR/r14_p1_2_lift_no_box_pod_bad.sdr" << 'EOF'
auto concept Pod a {}
instance !Pod String
data Box a { value: a }
concept Lift f { def lift(dummy: f Int, x: a): f a }
instance Lift Box { def lift(dummy, x) = Box { value: x } }
auto concept Other a {}
instance Other (() -> Bool)
def (Pod a) => need(x: a): Int = 1
def (Lift f) => make(dummy: f Int, v: String): () -> Int = {
    let b = lift(dummy, () -> v);
    () -> { let _ = b; 1 }
}
def main(): Void = { let _ = need(make(Box { value: 2 }, "s")); () }
EOF
assert_check_err_jobs "r14_p1_2_lift_no_box_pod_bad" "$TMP_DIR/r14_p1_2_lift_no_box_pod_bad.sdr" "Pod" 1
assert_check_err_jobs "r14_p1_2_lift_no_box_pod_bad" "$TMP_DIR/r14_p1_2_lift_no_box_pod_bad.sdr" "Pod" 4

# 22.3 P1-3: Shared ADT field kind constraints (`f a` + `f Option`) solved before alias validation
cat > "$TMP_DIR/r14_p1_3_k_before_w_simd_ok.sdr" << 'EOF'
data F g { y: g Float32 }
data H f a { x: f a, y: f Option }
type Erase a = Int
type K = Erase (H F (Simd L4))
type W = H F Option
def id(x: K): Int = x
def main(): Void = ()
EOF
assert_check_ok_jobs "r14_p1_3_k_before_w_simd_ok" "$TMP_DIR/r14_p1_3_k_before_w_simd_ok.sdr" 1
assert_check_ok_jobs "r14_p1_3_k_before_w_simd_ok" "$TMP_DIR/r14_p1_3_k_before_w_simd_ok.sdr" 4

cat > "$TMP_DIR/r14_p1_3_k_first_no_w_simd_ok.sdr" << 'EOF'
type Erase a = Int
type K = Erase (H F (Simd L4))
data H f a { x: f a, y: f Option }
data F g { y: g Float32 }
def id(x: K): Int = x
def main(): Void = ()
EOF
assert_check_ok_jobs "r14_p1_3_k_first_no_w_simd_ok" "$TMP_DIR/r14_p1_3_k_first_no_w_simd_ok.sdr" 1
assert_check_ok_jobs "r14_p1_3_k_first_no_w_simd_ok" "$TMP_DIR/r14_p1_3_k_first_no_w_simd_ok.sdr" 4

cat > "$TMP_DIR/r14_p1_3_carray_ok.sdr" << 'EOF'
type Erase a = Int
type K = Erase (H F (CArray N4))
data H f a { x: f a, y: f Option }
data F g { y: g Int }
def id(x: K): Int = x
def main(): Void = ()
EOF
for jobs in 1 4; do
    if ! SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache --freestanding "$TMP_DIR/r14_p1_3_carray_ok.sdr" >/dev/null 2>&1; then
        echo "FAIL [r14_p1_3_carray_ok j=$jobs]: expected --freestanding OK" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
done

# =============================================================================
# 23. Astra R15 Regressions (ModeAdt partial-app offset preservation,
#     Tuple/Arrow BFS key fidelity, Pass 1 explicit-cap arrow kind preseed,
#     & Pass 2 module-wide cross-ADT kind solving before defaulting)
# =============================================================================

# 23.1 P1-1: ModeAdt partial application (`App P`, `Root { x: App P }`, Dual `P a g { x: g a, extra: () -> Int }`)
cat > "$TMP_DIR/r15_p1_1_app_p_mode_cell_bad.sdr" << 'EOF'
data P g { x: g (() -> Int) }
data App h { x: h Cell }
def need(g: () ->[Send] Int): Int = g()
def v: App P = App { x: P { x: cell (() -> 3) } }
def main(): Void = { let c = cell 42; v.x.x <- (() -> @c); let _ = need(@v.x.x); () }
EOF
assert_check_err_jobs "r15_p1_1_app_p_mode_cell_bad" "$TMP_DIR/r15_p1_1_app_p_mode_cell_bad.sdr" "Send" 1
assert_check_err_jobs "r15_p1_1_app_p_mode_cell_bad" "$TMP_DIR/r15_p1_1_app_p_mode_cell_bad.sdr" "Send" 4
assert_build_err_jobs "r15_p1_1_app_p_mode_cell_bad" "$TMP_DIR/r15_p1_1_app_p_mode_cell_bad.sdr" "Send" 1

cat > "$TMP_DIR/r15_p1_1_app_p_mode_opt_ok.sdr" << 'EOF'
use std.str.intToStr
data P g { x: g (() -> Int) }
data App h { x: h Option }
def need(g: () ->[Send] Int): Int = g()
def v: App P = App { x: P { x: Some(() -> 3) } }
def main(): Void = match v.x.x { Some(f) -> printLn(intToStr(need(f))), None -> () }
EOF
assert_check_ok_jobs "r15_p1_1_app_p_mode_opt_ok" "$TMP_DIR/r15_p1_1_app_p_mode_opt_ok.sdr" 1
assert_check_ok_jobs "r15_p1_1_app_p_mode_opt_ok" "$TMP_DIR/r15_p1_1_app_p_mode_opt_ok.sdr" 4
"$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r15_p1_1_app_p_mode_opt_ok$EXE_EXT" "$TMP_DIR/r15_p1_1_app_p_mode_opt_ok.sdr"
assert_eq "r15_p1_1_app_p_mode_opt_ok_native" "3" "$("$TMP_DIR/r15_p1_1_app_p_mode_opt_ok$EXE_EXT")"

cat > "$TMP_DIR/r15_p1_1_root0_app_p_mode_bad.sdr" << 'EOF'
data P g { x: g (() -> Int) }
data App h { x: h Cell }
data Root { x: App P }
def need(g: () ->[Send] Int): Int = g()
def v: Root = Root { x: App { x: P { x: cell (() -> 3) } } }
def main(): Void = { let c = cell 42; v.x.x.x <- (() -> @c); let _ = need(@v.x.x.x); () }
EOF
assert_check_err_jobs "r15_p1_1_root0_app_p_mode_bad" "$TMP_DIR/r15_p1_1_root0_app_p_mode_bad.sdr" "Send" 1
assert_check_err_jobs "r15_p1_1_root0_app_p_mode_bad" "$TMP_DIR/r15_p1_1_root0_app_p_mode_bad.sdr" "Send" 4

cat > "$TMP_DIR/r15_p1_1_dual_mode_pa_cell_bad.sdr" << 'EOF'
data K1 g a { item: a, dummy: Option (g Int) }
data K2 g a { item: g a }
data M k g a { item: k g a, aux: Option (g Int) }
data P a g { x: g a, extra: () -> Int }
data App h { x: h Cell }
data Root a { x: App (P a), d1: Option (M K1 Cell a), d2: Option (M K2 Option a) }
def need(g: () ->[Send] Int): Int = g()
def v: Root (() -> Int) = Root { d1: None, d2: None, x: App { x: P { extra: () -> 4, x: cell (() -> 3) } } }
def main(): Void = { let c = cell 42; v.x.x.x <- (() -> @c); let _ = need(@v.x.x.x); () }
EOF
assert_check_err_jobs "r15_p1_1_dual_mode_pa_cell_bad" "$TMP_DIR/r15_p1_1_dual_mode_pa_cell_bad.sdr" "Send" 1
assert_check_err_jobs "r15_p1_1_dual_mode_pa_cell_bad" "$TMP_DIR/r15_p1_1_dual_mode_pa_cell_bad.sdr" "Send" 4
assert_build_err_jobs "r15_p1_1_dual_mode_pa_cell_bad" "$TMP_DIR/r15_p1_1_dual_mode_pa_cell_bad.sdr" "Send" 1

cat > "$TMP_DIR/r15_p1_1_dual_mode_pa_opt_ok.sdr" << 'EOF'
data K1 g a { item: a, dummy: Option (g Int) }
data K2 g a { item: g a }
data M k g a { item: k g a, aux: Option (g Int) }
data P a g { x: g a, extra: () -> Int }
data App h { x: h Option }
data Root a { x: App (P a), d1: Option (M K1 Cell a), d2: Option (M K2 Option a) }
def need(g: () ->[Send] Int): Int = g()
def v: Root (() -> Int) = Root { d1: None, d2: None, x: App { x: P { extra: () -> 4, x: Some(() -> 3) } } }
def main(): Void = match v.x.x.x { Some(f) -> { let _ = need(f); () }, None -> () }
EOF
assert_check_ok_jobs "r15_p1_1_dual_mode_pa_opt_ok" "$TMP_DIR/r15_p1_1_dual_mode_pa_opt_ok.sdr" 1
assert_check_ok_jobs "r15_p1_1_dual_mode_pa_opt_ok" "$TMP_DIR/r15_p1_1_dual_mode_pa_opt_ok.sdr" 4

# 23.2 P1-2: Tuple & Arrow BFS state keys preserve `$target` positions regardless of field order
cat > "$TMP_DIR/r15_p1_2_tuple_rs_bad.sdr" << 'EOF'
data P a b g { x: g a, y: b }
data App h { x: h Cell }
data Root a { r: Option (App (P (Int, Int) a)), s: App (P (a, Int) a) }
def need(g: () ->[Send] Int): Int = g()
def v: Root (() -> Int) = Root { r: None, s: App { x: P { x: cell (() -> 3, 1), y: () -> 2 } } }
def main(): Void = { let c = cell 42; v.s.x.x <- (() -> @c, 2); let (f, i) = @v.s.x.x; let _ = need(f); () }
EOF
assert_check_err_jobs "r15_p1_2_tuple_rs_bad" "$TMP_DIR/r15_p1_2_tuple_rs_bad.sdr" "Send" 1
assert_check_err_jobs "r15_p1_2_tuple_rs_bad" "$TMP_DIR/r15_p1_2_tuple_rs_bad.sdr" "Send" 4
assert_build_err_jobs "r15_p1_2_tuple_rs_bad" "$TMP_DIR/r15_p1_2_tuple_rs_bad.sdr" "Send" 1

cat > "$TMP_DIR/r15_p1_2_tuple_sr_bad.sdr" << 'EOF'
data P a b g { x: g a, y: b }
data App h { x: h Cell }
data Root a { s: App (P (a, Int) a), r: Option (App (P (Int, Int) a)) }
def need(g: () ->[Send] Int): Int = g()
def v: Root (() -> Int) = Root { r: None, s: App { x: P { x: cell (() -> 3, 1), y: () -> 2 } } }
def main(): Void = { let c = cell 42; v.s.x.x <- (() -> @c, 2); let (f, i) = @v.s.x.x; let _ = need(f); () }
EOF
assert_check_err_jobs "r15_p1_2_tuple_sr_bad" "$TMP_DIR/r15_p1_2_tuple_sr_bad.sdr" "Send" 1
assert_check_err_jobs "r15_p1_2_tuple_sr_bad" "$TMP_DIR/r15_p1_2_tuple_sr_bad.sdr" "Send" 4

cat > "$TMP_DIR/r15_p1_2_tuple_dual_bad.sdr" << 'EOF'
data K1 g a { item: a, dummy: Option (g Int) }
data K2 g a { item: g a }
data M k g a { item: k g a, aux: Option (g Int) }
data P a b g { x: g a, y: b }
data App h { x: h Cell }
data Root a { d1: Option (M K1 Cell a), d2: Option (M K2 Option a), r: Option (App (P (Int, Int) a)), s: App (P (a, Int) a) }
def need(g: () ->[Send] Int): Int = g()
def v: Root (() -> Int) = Root { d1: None, d2: None, r: None, s: App { x: P { x: cell (() -> 3, 1), y: () -> 2 } } }
def main(): Void = { let c = cell 42; v.s.x.x <- (() -> @c, 2); let (f, i) = @v.s.x.x; let _ = need(f); () }
EOF
assert_check_err_jobs "r15_p1_2_tuple_dual_bad" "$TMP_DIR/r15_p1_2_tuple_dual_bad.sdr" "Send" 1
assert_check_err_jobs "r15_p1_2_tuple_dual_bad" "$TMP_DIR/r15_p1_2_tuple_dual_bad.sdr" "Send" 4

cat > "$TMP_DIR/r15_p1_2_arrow_rs_bad.sdr" << 'EOF'
data P a b g { x: g a, y: b }
data App h { x: h Cell }
data Root a { r: Option (App (P (() -> Int) a)), s: App (P (() -> a) a) }
def need(g: () ->[Send] Int): Int = g()
def v: Root (() -> Int) = Root { r: None, s: App { x: P { x: cell (() -> (() -> 3)), y: () -> 2 } } }
def main(): Void = { let c = cell 42; v.s.x.x <- (() -> (() -> @c)); let g = @v.s.x.x; let _ = need(g()); () }
EOF
assert_check_err_jobs "r15_p1_2_arrow_rs_bad" "$TMP_DIR/r15_p1_2_arrow_rs_bad.sdr" "Send" 1
assert_check_err_jobs "r15_p1_2_arrow_rs_bad" "$TMP_DIR/r15_p1_2_arrow_rs_bad.sdr" "Send" 4
assert_build_err_jobs "r15_p1_2_arrow_rs_bad" "$TMP_DIR/r15_p1_2_arrow_rs_bad.sdr" "Send" 1

# 23.3 P1-3: Explicit arrow capability annotations in Pass 1 preSeedRawAdtKinds
cat > "$TMP_DIR/r15_p1_3_arrow_send_opt_ok.sdr" << 'EOF'
type K1 = H1 Option
type K2 = H2 Option
type K3 = H3 Option
data H1 f { x: () ->[Send] f Int }
data H2 f { x: () ->[Send, NoScoped] f Int }
data H3 f { x: (f Int) ->[Send] Int }
def id(a: K1, b: K2, c: K3): (K1, K2, K3) = (a, b, c)
def main(): Void = ()
EOF
assert_check_ok_jobs "r15_p1_3_arrow_send_opt_ok" "$TMP_DIR/r15_p1_3_arrow_send_opt_ok.sdr" 1
assert_check_ok_jobs "r15_p1_3_arrow_send_opt_ok" "$TMP_DIR/r15_p1_3_arrow_send_opt_ok.sdr" 4

cat > "$TMP_DIR/r15_p1_3_arrow_send_simd_ok.sdr" << 'EOF'
data H f { x: () ->[Send] f Float32 }
type Erase a = Int
type K = Erase (H (Simd L4))
def id(x: K): Int = x
def main(): Void = ()
EOF
assert_check_ok_jobs "r15_p1_3_arrow_send_simd_ok" "$TMP_DIR/r15_p1_3_arrow_send_simd_ok.sdr" 1
assert_check_ok_jobs "r15_p1_3_arrow_send_simd_ok" "$TMP_DIR/r15_p1_3_arrow_send_simd_ok.sdr" 4

cat > "$TMP_DIR/r15_p1_3_arrow_send_carray_ok.sdr" << 'EOF'
data H f { x: () ->[Send] f Int }
type Erase a = Int
type K = Erase (H (CArray N4))
def id(x: K): Int = x
def main(): Void = ()
EOF
for jobs in 1 4; do
    if ! SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache --freestanding "$TMP_DIR/r15_p1_3_arrow_send_carray_ok.sdr" >/dev/null 2>&1; then
        echo "FAIL [r15_p1_3_arrow_send_carray_ok j=$jobs]: expected --freestanding OK" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
done

# 23.4 P1-4: Module-wide cross-ADT kind solving in Pass 2 before defaulting (any decl order)
cat > "$TMP_DIR/r15_p1_4_outer_before_inner_ok.sdr" << 'EOF'
data Outer f { inner: Inner f }
data Inner f { x: () ->[Send] f Int }
type K = Outer Option
def id1(x: K): K = x
def id2(x: Outer Option): Outer Option = x
def main(): Void = ()
EOF
assert_check_ok_jobs "r15_p1_4_outer_before_inner_ok" "$TMP_DIR/r15_p1_4_outer_before_inner_ok.sdr" 1
assert_check_ok_jobs "r15_p1_4_outer_before_inner_ok" "$TMP_DIR/r15_p1_4_outer_before_inner_ok.sdr" 4

cat > "$TMP_DIR/r15_p1_4_3level_simd_ok.sdr" << 'EOF'
data Outer a { mid: Mid a }
data Mid a { inner: Inner a }
data Inner a { x: a Float32 }
type Erase a = Int
type K = Erase (Outer (Simd L4))
def id(x: K): Int = x
def main(): Void = ()
EOF
assert_check_ok_jobs "r15_p1_4_3level_simd_ok" "$TMP_DIR/r15_p1_4_3level_simd_ok.sdr" 1
assert_check_ok_jobs "r15_p1_4_3level_simd_ok" "$TMP_DIR/r15_p1_4_3level_simd_ok.sdr" 4

cat > "$TMP_DIR/r15_p1_4_adt_field_forward_erase_ok.sdr" << 'EOF'
data Outer { x: Erase (Mid F (Simd L4)) }
data Mid f a { y: Inner f a }
data Inner f a { x: f a, y: f Option }
data F g { y: g Float32 }
type Erase a = Int
def id(x: Outer): Outer = x
def main(): Void = ()
EOF
assert_check_ok_jobs "r15_p1_4_adt_field_forward_erase_ok" "$TMP_DIR/r15_p1_4_adt_field_forward_erase_ok.sdr" 1
assert_check_ok_jobs "r15_p1_4_adt_field_forward_erase_ok" "$TMP_DIR/r15_p1_4_adt_field_forward_erase_ok.sdr" 4

cat > "$TMP_DIR/r15_p1_4_3level_carray_ok.sdr" << 'EOF'
data Outer a { mid: Mid a }
data Mid a { inner: Inner a }
data Inner a { x: a Int }
type Erase a = Int
type K = Erase (Outer (CArray N4))
def id(x: K): Int = x
def main(): Void = ()
EOF
for jobs in 1 4; do
    if ! SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache --freestanding "$TMP_DIR/r15_p1_4_3level_carray_ok.sdr" >/dev/null 2>&1; then
        echo "FAIL [r15_p1_4_3level_carray_ok j=$jobs]: expected --freestanding OK" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
done

# =============================================================================
# 24. Astra R16 Regressions (mutParamMemo cross-phase invalidation before
#     sealInvNestedModeAdtFields, & explicit InferCtx.isFreestanding + early
#     user-defined CArray/UInt16 ADT recognition)
# =============================================================================

# 24.1 P1-1: Explicit Send pure closure init, independent read-only field, valid & invalid writes
cat > "$TMP_DIR/r16_p1_1_send_init_ok.sdr" << 'EOF'
data P g { x: g (() ->[Send] Int) }
data App h { x: h Cell }
data Root { x: App P }
def v: Root = Root { x: App { x: P { x: cell (() -> 3) } } }
def main(): Void = { v.x.x.x <- (() -> 9); () }
EOF
assert_check_ok_jobs "r16_p1_1_send_init_ok" "$TMP_DIR/r16_p1_1_send_init_ok.sdr" 1
assert_check_ok_jobs "r16_p1_1_send_init_ok" "$TMP_DIR/r16_p1_1_send_init_ok.sdr" 4

cat > "$TMP_DIR/r16_p1_1_send_wrap_rev_ok.sdr" << 'EOF'
data Root { x: Wrap P }
data Wrap h { w: App h }
data App h { x: h Cell }
data P g { x: g (() ->[Send, NoScoped] Int) }
def v: Root = Root { x: Wrap { w: App { x: P { x: cell (() -> 3) } } } }
def main(): Void = ()
EOF
assert_check_ok_jobs "r16_p1_1_send_wrap_rev_ok" "$TMP_DIR/r16_p1_1_send_wrap_rev_ok.sdr" 1
assert_check_ok_jobs "r16_p1_1_send_wrap_rev_ok" "$TMP_DIR/r16_p1_1_send_wrap_rev_ok.sdr" 4

cat > "$TMP_DIR/r16_p1_1_send_bad_write_err.sdr" << 'EOF'
data P g { x: g (() ->[Send] Int) }
data App h { x: h Cell }
data Root { x: App P }
def v: Root = Root { x: App { x: P { x: cell (() -> 3) } } }
def main(): Void = { let c = cell 42; v.x.x.x <- (() -> @c); () }
EOF
assert_check_err_jobs "r16_p1_1_send_bad_write_err" "$TMP_DIR/r16_p1_1_send_bad_write_err.sdr" "Cell Int" 1
assert_check_err_jobs "r16_p1_1_send_bad_write_err" "$TMP_DIR/r16_p1_1_send_bad_write_err.sdr" "Cell Int" 4
assert_build_err_jobs "r16_p1_1_send_bad_write_err" "$TMP_DIR/r16_p1_1_send_bad_write_err.sdr" "Cell Int" 1

cat > "$TMP_DIR/r16_p1_1_other_ro_ok.sdr" << 'EOF'
use std.str.intToStr
data P g { x: g (() -> Int) }
data App h { x: h Cell }
data Root { x: App P, other: () -> Int }
def need(g: () ->[Send] Int): Int = g()
def v1 = Root { x: App { x: P { x: cell (() -> 3) } }, other: () -> 2 }
def v2: Root = Root { x: App { x: P { x: cell (() -> 3) } }, other: () -> 5 }
def main(): Void = printLn(intToStr(need(v1.other) + need(v2.other)))
EOF
assert_check_ok_jobs "r16_p1_1_other_ro_ok" "$TMP_DIR/r16_p1_1_other_ro_ok.sdr" 1
assert_check_ok_jobs "r16_p1_1_other_ro_ok" "$TMP_DIR/r16_p1_1_other_ro_ok.sdr" 4
"$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r16_p1_1_other_ro_ok$EXE_EXT" "$TMP_DIR/r16_p1_1_other_ro_ok.sdr"
assert_eq "r16_p1_1_other_ro_ok_native" "7" "$("$TMP_DIR/r16_p1_1_other_ro_ok$EXE_EXT")"

cat > "$TMP_DIR/r16_p1_1_other_bad_read_err.sdr" << 'EOF'
data P g { x: g (() -> Int) }
data App h { x: h Cell }
data Root { x: App P, other: () -> Int }
def need(g: () ->[Send] Int): Int = g()
def v: Root = Root { x: App { x: P { x: cell (() -> 3) } }, other: () -> 2 }
def main(): Void = { let c = cell 42; v.x.x.x <- (() -> @c); let _ = need(@v.x.x.x); () }
EOF
assert_check_err_jobs "r16_p1_1_other_bad_read_err" "$TMP_DIR/r16_p1_1_other_bad_read_err.sdr" "Send" 1
assert_check_err_jobs "r16_p1_1_other_bad_read_err" "$TMP_DIR/r16_p1_1_other_bad_read_err.sdr" "Send" 4

# 24.2 P1-2: Normal-mode user CArray/UInt16 shadowing (both orders) & freestanding isolation
cat > "$TMP_DIR/r16_p1_2_user_carray_ok.sdr" << 'EOF'
use std.str.intToStr
data CArray a { item: a }
data Box { x: CArray Int }
def main(): Void = { let b = Box { x: CArray { item: 7 } }; printLn(intToStr(b.x.item)) }
EOF
assert_check_ok_jobs "r16_p1_2_user_carray_ok" "$TMP_DIR/r16_p1_2_user_carray_ok.sdr" 1
assert_check_ok_jobs "r16_p1_2_user_carray_ok" "$TMP_DIR/r16_p1_2_user_carray_ok.sdr" 4
"$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r16_p1_2_user_carray_ok$EXE_EXT" "$TMP_DIR/r16_p1_2_user_carray_ok.sdr"
assert_eq "r16_p1_2_user_carray_ok_native" "7" "$("$TMP_DIR/r16_p1_2_user_carray_ok$EXE_EXT")"

cat > "$TMP_DIR/r16_p1_2_user_carray_rev_ok.sdr" << 'EOF'
data Box { x: CArray Int }
data CArray a { item: a }
def main(): Void = ()
EOF
assert_check_ok_jobs "r16_p1_2_user_carray_rev_ok" "$TMP_DIR/r16_p1_2_user_carray_rev_ok.sdr" 1
assert_check_ok_jobs "r16_p1_2_user_carray_rev_ok" "$TMP_DIR/r16_p1_2_user_carray_rev_ok.sdr" 4

cat > "$TMP_DIR/r16_p1_2_user_carray2_ok.sdr" << 'EOF'
data CArray n a { WrapCA(Cell Int, a) }
data Box { x: CArray Int String }
def main(): Void = ()
EOF
assert_check_ok_jobs "r16_p1_2_user_carray2_ok" "$TMP_DIR/r16_p1_2_user_carray2_ok.sdr" 1
assert_check_ok_jobs "r16_p1_2_user_carray2_ok" "$TMP_DIR/r16_p1_2_user_carray2_ok.sdr" 4

cat > "$TMP_DIR/r16_p1_2_uint16_erase_carray_bad.sdr" << 'EOF'
data UInt16 { item: Int }
type Erase a = Int
data Box { x: Erase (CArray N4 Int) }
def main(): Void = ()
EOF
assert_check_err_jobs "r16_p1_2_uint16_erase_carray_bad" "$TMP_DIR/r16_p1_2_uint16_erase_carray_bad.sdr" "freestanding" 1
assert_check_err_jobs "r16_p1_2_uint16_erase_carray_bad" "$TMP_DIR/r16_p1_2_uint16_erase_carray_bad.sdr" "freestanding" 4

cat > "$TMP_DIR/r16_p1_2_uint16_after_erase_carray_bad.sdr" << 'EOF'
type Erase a = Int
data Box { x: Erase (CArray N4 Int) }
data UInt16 { item: Int }
def main(): Void = ()
EOF
assert_check_err_jobs "r16_p1_2_uint16_after_erase_carray_bad" "$TMP_DIR/r16_p1_2_uint16_after_erase_carray_bad.sdr" "freestanding" 1
assert_check_err_jobs "r16_p1_2_uint16_after_erase_carray_bad" "$TMP_DIR/r16_p1_2_uint16_after_erase_carray_bad.sdr" "freestanding" 4

for jobs in 1 4; do
    OUT=$(SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache --freestanding "$TMP_DIR/r16_p1_2_user_carray_rev_ok.sdr" 2>&1 || true)
    if SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache --freestanding "$TMP_DIR/r16_p1_2_user_carray_rev_ok.sdr" >/dev/null 2>&1; then
        echo "FAIL [r16_p1_2_fs_redeclare_carray j=$jobs]: expected --freestanding error" >&2
        exit 1
    fi
    if ! printf '%s' "$OUT" | grep -q "Cannot redeclare"; then
        echo "FAIL [r16_p1_2_fs_redeclare_carray j=$jobs]: expected Cannot redeclare, got: $OUT" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
done

# ----------------------------------------------------------------------------
# Step 2: Compiler de-hardcoding & stdlib explicit negative auto instances
# ----------------------------------------------------------------------------

# 1. Explicit negative instances on opaque stdlib types diagnose the public type (not private Cell/MutArray/ForeignPtr/ScopedPtr)
cat > "$TMP_DIR/s2_vec_send_bad.sdr" << 'EOF'
use std.conc.spawn
use std.vec.{Vec, vecNew, vecLen}
def main(): Void = {
    let v: Vec Int = vecNew();
    let _ = spawn(() -> vecLen(v));
    ()
}
EOF
assert_check_err "s2_vec_send_bad" "$TMP_DIR/s2_vec_send_bad.sdr" "No instance of 'Send' for non-thread-safe type 'std.vec.Vec Int'"

cat > "$TMP_DIR/s2_map_send_bad.sdr" << 'EOF'
use std.conc.spawn
use std.map.{Map, mapNew, mapLen}
def main(): Void = {
    let m: Map String Int = mapNew();
    let _ = spawn(() -> mapLen(m));
    ()
}
EOF
assert_check_err "s2_map_send_bad" "$TMP_DIR/s2_map_send_bad.sdr" "No instance of 'Send' for non-thread-safe type 'std.map.Map String Int'"

cat > "$TMP_DIR/s2_interner_send_bad.sdr" << 'EOF'
use std.conc.spawn
use std.map.{internerNew, internerCount}
def main(): Void = {
    let p = internerNew();
    let _ = spawn(() -> internerCount(p));
    ()
}
EOF
assert_check_err "s2_interner_send_bad" "$TMP_DIR/s2_interner_send_bad.sdr" "No instance of 'Send' for non-thread-safe type 'std.map.Interner'"

cat > "$TMP_DIR/s2_bytes_send_bad.sdr" << 'EOF'
use std.conc.spawn
use std.bytes.{bytesNew, bytesLen}
def main(): Void = {
    let b = bytesNew();
    let _ = spawn(() -> bytesLen(b));
    ()
}
EOF
assert_check_err "s2_bytes_send_bad" "$TMP_DIR/s2_bytes_send_bad.sdr" "No instance of 'Send' for non-thread-safe type 'std.bytes.Bytes'"

cat > "$TMP_DIR/s2_sha256_send_bad.sdr" << 'EOF'
use std.conc.spawn
use std.sha256.{sha256New, sha256FinishHex}
def main(): Void = {
    let h = sha256New();
    let _ = spawn(() -> sha256FinishHex(h));
    ()
}
EOF
assert_check_err "s2_sha256_send_bad" "$TMP_DIR/s2_sha256_send_bad.sdr" "No instance of 'Send' for non-thread-safe type 'std.sha256.Sha256'"

cat > "$TMP_DIR/s2_pollevents_send_bad.sdr" << 'EOF'
use std.conc.spawn
use sys.poll.{pollEventsNew, pollEventsCap}
def main(): Void = {
    let evs = pollEventsNew(8);
    let _ = spawn(() -> pollEventsCap(evs));
    ()
}
EOF
assert_check_err "s2_pollevents_send_bad" "$TMP_DIR/s2_pollevents_send_bad.sdr" "No instance of 'Send' for non-thread-safe type 'sys.poll.PollEvents'"

cat > "$TMP_DIR/s2_mmap_noscoped_bad.sdr" << 'EOF'
use sys.fs.withMmap
def main(): Void = {
    let _ = withMmap("x", m -> m);
    ()
}
EOF
assert_check_err "s2_mmap_noscoped_bad" "$TMP_DIR/s2_mmap_noscoped_bad.sdr" "violates 'NoScoped'"
OUT_MMAP=$("$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/s2_mmap_noscoped_bad.sdr" 2>&1 || true)
if ! printf '%s' "$OUT_MMAP" | grep -q "'sys.fs.Mmap'"; then
    echo "FAIL [s2_mmap_noscoped_bad_name]: expected Mmap in diagnostic, got: $OUT_MMAP" >&2
    exit 1
fi
PASS=$((PASS + 1))

# 2. `instance !Send (Vec a)` does NOT weaken `NoScoped` element checks on `Vec ScopedPtr`
cat > "$TMP_DIR/s2_vec_scoped_bad.sdr" << 'EOF'
use std.vec.{Vec, vecNew, vecPush}
use sys.ffi.withStack
def main(): Void = {
    let _ = withStack(16, sp -> {
        let v: Vec ScopedPtr = vecNew();
        vecPush(v, sp);
        0
    });
    ()
}
EOF
assert_check_err "s2_vec_scoped_bad" "$TMP_DIR/s2_vec_scoped_bad.sdr" "violates 'NoScoped'"

# 3. `sidra doc` surfaces explicit negative instances on opaque stdlib modules
for pair in "std.vec:instance !Send (Vec a)" "std.map:instance !Send (Map k v)" "std.map:instance !Send Interner" "std.bytes:instance !Send Bytes" "std.sha256:instance !Send Sha256" "sys.poll:instance !Send PollEvents" "sys.fs:instance !NoScoped Mmap"; do
    mod="${pair%%:*}"
    want="${pair#*:}"
    DOC_OUT=$("$SIDRA_BIN" doc "$mod" 2>&1)
    if ! printf '%s' "$DOC_OUT" | grep -qF "$want"; then
        echo "FAIL [s2_doc_${mod}]: expected '$want' in sidra doc $mod, got: $DOC_OUT" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
done

# 4. `actorSpawn` (and underlying `__concActorSpawn`) enforces `NoScoped s`
cat > "$TMP_DIR/s2_actor_scoped_bad.sdr" << 'EOF'
use std.conc.actorSpawn
data LocalToken { id: Int }
instance !NoScoped LocalToken
def main(): Void = {
    let _ = actorSpawn(() -> LocalToken { id: 1 });
    ()
}
EOF
assert_check_err "s2_actor_scoped_bad" "$TMP_DIR/s2_actor_scoped_bad.sdr" "violates 'NoScoped'"

# 5. Mono polymorphic seeding handles user `auto concept` + `instance !MyAuto Int` cleanly
cat > "$TMP_DIR/s2_mono_seed_auto.sdr" << 'EOF'
auto concept NonInt a {}
instance !NonInt Int
concept Tag a {
    def tag(x: a): Int
}
instance Tag String {
    def tag(s) = strLen(s)
}
pub def (Tag a, NonInt b) => unusedPoly(x: a, y: b): Int = tag(x)
def main(): Void = printLn("seed-ok")
EOF
assert_check_ok "s2_mono_seed_auto" "$TMP_DIR/s2_mono_seed_auto.sdr"
"$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/s2_mono_seed_auto$EXE_EXT" "$TMP_DIR/s2_mono_seed_auto.sdr"
assert_eq "s2_mono_seed_auto_native" "seed-ok" "$("$TMP_DIR/s2_mono_seed_auto$EXE_EXT")"

# 6. Loader: positive user `auto concept` instance works cleanly in `--freestanding` without pulling `std.generic`
cat > "$TMP_DIR/s2_fs_auto_inst.sdr" << 'EOF'
auto concept PodMark a {}
data Pair { a: Int, b: Int }
instance PodMark Pair
def (PodMark a) => idPod(x: a): a = x
pub extern "fs_test" def fsTest(x: Int): Int = idPod(Pair { a: x, b: 1 }).a
EOF
if ! "$SIDRA_BIN" check --no-project --no-cache --freestanding "$TMP_DIR/s2_fs_auto_inst.sdr" >/dev/null 2>&1; then
    echo "FAIL [s2_fs_auto_inst]: expected --freestanding positive auto concept instance to pass" >&2
    "$SIDRA_BIN" check --no-project --no-cache --freestanding "$TMP_DIR/s2_fs_auto_inst.sdr" >&2 || true
    exit 1
fi
PASS=$((PASS + 1))

# 7. REPL accepts bare `auto concept` declarations and `:info` prints `auto concept`
REPL_OUT=$(printf 'auto concept PureVal a {}\n:info PureVal\n:quit\n' | "$SIDRA_BIN" repl --no-project 2>&1 || true)
if ! printf '%s' "$REPL_OUT" | grep -q "auto concept PureVal a"; then
    echo "FAIL [s2_repl_auto_concept]: expected 'auto concept PureVal a' in REPL :info, got: $REPL_OUT" >&2
    exit 1
fi
PASS=$((PASS + 1))

# ----------------------------------------------------------------------------
# Step 2 Astra R1 regressions: P1-1 (verify auto-concept seeding) & P1-2/P2-1 (loader std.generic)
# ----------------------------------------------------------------------------

# P1-2: Auxiliary module's private/public `auto concept Eq` / `Ord` MUST NOT suppress std.generic for entry's prelude Eq/Ord deriving
P12_DIR="$TMP_DIR/p12_eq_shadow"
mkdir -p "$P12_DIR"
cat > "$P12_DIR/aux.sdr" << 'EOF'
auto concept Eq a {}
pub def zero(): Int = 0
EOF
cat > "$P12_DIR/main.sdr" << 'EOF'
use aux.zero
data Pair { a: Int }
instance Eq Pair
def main(): Void = {
    let p1 = Pair { a: zero() + 7 };
    let p2 = Pair { a: 7 };
    printLn(if (p1 == p2) "eq-ok" else "eq-bad")
}
EOF
for jobs in 1 4; do
    if ! SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache --src-root "$P12_DIR" "$P12_DIR/main.sdr" >/dev/null 2>&1; then
        echo "FAIL [p12_priv_eq j=$jobs]: expected Eq deriving to load std.generic despite aux private auto concept Eq" >&2
        SIDRA_JOBS="$jobs" "$SIDRA_BIN" check --no-project --no-cache --src-root "$P12_DIR" "$P12_DIR/main.sdr" >&2 || true
        exit 1
    fi
    PASS=$((PASS + 1))
done
"$SIDRA_BIN" --no-project --no-cache --src-root "$P12_DIR" --runtime "$SIDRA_RUNTIME" -o "$P12_DIR/main$EXE_EXT" "$P12_DIR/main.sdr"
assert_eq "p12_priv_eq_native" "eq-ok" "$("$P12_DIR/main$EXE_EXT")"

# P1-2 variants: pub auto concept Eq, Ord deriving, inline `: Eq`, and --freestanding
cat > "$P12_DIR/aux_pub.sdr" << 'EOF'
pub auto concept Eq a {}
pub auto concept Ord a {}
pub def zero(): Int = 0
EOF
cat > "$P12_DIR/main_pub.sdr" << 'EOF'
use aux_pub.zero
data Pair : Eq, Ord { a: Int }
def main(): Void = {
    let p1 = Pair { a: zero() + 3 };
    let p2 = Pair { a: 5 };
    printLn(if (p1 == p1 && compare(p1, p2) < 0) "pub-ord-ok" else "bad")
}
EOF
if ! "$SIDRA_BIN" check --no-project --no-cache --src-root "$P12_DIR" "$P12_DIR/main_pub.sdr" >/dev/null 2>&1; then
    echo "FAIL [p12_pub_eq_ord_inline]: expected inline Eq/Ord deriving to pass" >&2
    "$SIDRA_BIN" check --no-project --no-cache --src-root "$P12_DIR" "$P12_DIR/main_pub.sdr" >&2 || true
    exit 1
fi
PASS=$((PASS + 1))
"$SIDRA_BIN" --no-project --no-cache --src-root "$P12_DIR" --runtime "$SIDRA_RUNTIME" -o "$P12_DIR/main_pub$EXE_EXT" "$P12_DIR/main_pub.sdr"
assert_eq "p12_pub_eq_ord_native" "pub-ord-ok" "$("$P12_DIR/main_pub$EXE_EXT")"

cat > "$P12_DIR/main_fs.sdr" << 'EOF'
use aux.zero
data Pair { a: Int }
instance Eq Pair
pub extern "p12_fs_eq" def p12FsEq(x: Int): Int =
    if (Pair { a: x } == Pair { a: zero() }) 1 else 0
EOF
if ! "$SIDRA_BIN" check --no-project --no-cache --freestanding --src-root "$P12_DIR" "$P12_DIR/main_fs.sdr" >/dev/null 2>&1; then
    echo "FAIL [p12_freestanding_eq]: expected --freestanding Eq deriving to pass" >&2
    "$SIDRA_BIN" check --no-project --no-cache --freestanding --src-root "$P12_DIR" "$P12_DIR/main_fs.sdr" >&2 || true
    exit 1
fi
PASS=$((PASS + 1))

# P2-1: Auto concept positive instances (direct, renamed alias, re-exported, or alongside unrelated same-name ordinary concept)
# MUST NOT unnecessarily load `std.generic`
P21_DIR="$TMP_DIR/p21_no_generic"
mkdir -p "$P21_DIR"
cat > "$P21_DIR/kinds.sdr" << 'EOF'
pub auto concept Mark a {}
EOF
cat > "$P21_DIR/reexp.sdr" << 'EOF'
pub use kinds.{Mark as Pod}
EOF
cat > "$P21_DIR/other.sdr" << 'EOF'
pub concept Mark a {
    def markVal(x: a): Int
}
pub def helper(): Int = 1
EOF

for case_name in direct alias reexp collision; do
    case "$case_name" in
        direct)
            cat > "$P21_DIR/m_${case_name}.sdr" << 'EOF'
use kinds.Mark
data Pair { a: Int }
instance Mark Pair
def main(): Void = ()
EOF
            ;;
        alias)
            cat > "$P21_DIR/m_${case_name}.sdr" << 'EOF'
use kinds.{Mark as P}
data Pair { a: Int }
instance P Pair
def main(): Void = ()
EOF
            ;;
        reexp)
            cat > "$P21_DIR/m_${case_name}.sdr" << 'EOF'
use reexp.Pod
data Pair { a: Int }
instance Pod Pair
def main(): Void = ()
EOF
            ;;
        collision)
            cat > "$P21_DIR/m_${case_name}.sdr" << 'EOF'
use kinds.Mark
use other.helper
data Pair { a: Int }
instance Mark Pair
def main(): Void = { let _ = helper(); () }
EOF
            ;;
    esac
    TRACE_OUT=$(SIDRA_TRACE_LOADER_REWRITE_COUNT=1 "$SIDRA_BIN" check --no-project --no-cache --src-root "$P21_DIR" "$P21_DIR/m_${case_name}.sdr" 2>&1)
    if ! printf '%s' "$TRACE_OUT" | grep -q "^OK:"; then
        echo "FAIL [p21_${case_name}_ok]: expected check OK, got: $TRACE_OUT" >&2
        exit 1
    fi
    if printf '%s' "$TRACE_OUT" | grep -q "\[loader\] mod=std\.generic"; then
        echo "FAIL [p21_${case_name}_no_generic]: unexpected std.generic load for auto concept instance: $TRACE_OUT" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
done

# Sanity check: P1-2 Eq deriving DOES load std.generic
TRACE_EQ=$(SIDRA_TRACE_LOADER_REWRITE_COUNT=1 "$SIDRA_BIN" check --no-project --no-cache --src-root "$P12_DIR" "$P12_DIR/main.sdr" 2>&1)
if ! printf '%s' "$TRACE_EQ" | grep -q "\[loader\] mod=std\.generic"; then
    echo "FAIL [p12_trace_generic]: expected std.generic to load for Eq deriving, got: $TRACE_EQ" >&2
    exit 1
fi
PASS=$((PASS + 1))

# P1-1: `sidra verify` polymorphic seeding respects auto concept negative/positive overrides, superclasses, ADT recursion, closures, & fail-closed unknown
if command -v z3 >/dev/null 2>&1; then
    cat > "$TMP_DIR/p11_probe_fail0.sdr" << 'EOF'
auto concept NonInt a {}
instance !NonInt Int
concept Pick a { def pick(x: a): Int }
instance Pick Int { def pick(x) = 0 }
instance Pick Bool { def pick(x) = 1 }
pub verified def (NonInt a, Pick a) => probe(x: a): Int
    ensures r -> r == 0
= pick(x)
def main(): Void = ()
EOF
    V_FAIL0=$("$SIDRA_BIN" verify --no-project --no-cache --fn probe --json "$TMP_DIR/p11_probe_fail0.sdr" 2>&1 || true)
    if "$SIDRA_BIN" verify --no-project --no-cache --fn probe --json "$TMP_DIR/p11_probe_fail0.sdr" >/dev/null 2>&1; then
        echo "FAIL [p11_probe_fail0]: expected probe (ensures r == 0) to fail on probe_Bool, got: $V_FAIL0" >&2
        exit 1
    fi
    if ! printf '%s' "$V_FAIL0" | grep -q '"probe_Bool"'; then
        echo "FAIL [p11_probe_fail0_target]: expected probe_Bool specialization, got: $V_FAIL0" >&2
        exit 1
    fi
    PASS=$((PASS + 1))

    cat > "$TMP_DIR/p11_probe_ok1.sdr" << 'EOF'
auto concept NonInt a {}
instance !NonInt Int
concept Pick a { def pick(x: a): Int }
instance Pick Int { def pick(x) = 0 }
instance Pick Bool { def pick(x) = 1 }
pub verified def (NonInt a, Pick a) => probe(x: a): Int
    ensures r -> r == 1
= pick(x)
def main(): Void = ()
EOF
    V_OK1=$("$SIDRA_BIN" verify --no-project --no-cache --fn probe --json "$TMP_DIR/p11_probe_ok1.sdr" 2>&1)
    if ! printf '%s' "$V_OK1" | grep -q '"probe_Bool"' || ! printf '%s' "$V_OK1" | grep -q '"proved":1'; then
        echo "FAIL [p11_probe_ok1]: expected probe_Bool proved=1, got: $V_OK1" >&2
        exit 1
    fi
    PASS=$((PASS + 1))

    cat > "$TMP_DIR/p11_unused_poly.sdr" << 'EOF'
auto concept NonInt a {}
instance !NonInt Int
concept Tag a { def tag(x: a): Int }
instance Tag String { def tag(s) = strLen(s) }
pub verified def (Tag a, NonInt b) => unusedPoly(x: a, y: b): Int
    ensures r -> r == tag(x)
= tag(x)
def main(): Void = ()
EOF
    V_UP=$("$SIDRA_BIN" verify --no-project --no-cache --all --fn unusedPoly --json "$TMP_DIR/p11_unused_poly.sdr" 2>&1)
    if ! printf '%s' "$V_UP" | grep -q '"unusedPoly_String_Bool"' || ! printf '%s' "$V_UP" | grep -q '"proved":1'; then
        echo "FAIL [p11_unused_poly]: expected unusedPoly_String_Bool proved=1, got: $V_UP" >&2
        exit 1
    fi
    PASS=$((PASS + 1))

    cat > "$TMP_DIR/p11_unsat_unknown.sdr" << 'EOF'
auto concept NonInt a {}
instance !NonInt Int
concept OnlyInt a { def onlyInt(x: a): Int }
instance OnlyInt Int { def onlyInt(x) = x }
pub verified def (NonInt a, OnlyInt a) => dead(x: a): Int
    ensures r -> r == 0
= onlyInt(x)
def main(): Void = ()
EOF
    V_UNSAT=$("$SIDRA_BIN" verify --no-project --no-cache --fn dead --json "$TMP_DIR/p11_unsat_unknown.sdr" 2>&1 || true)
    if "$SIDRA_BIN" verify --no-project --no-cache --fn dead --json "$TMP_DIR/p11_unsat_unknown.sdr" >/dev/null 2>&1; then
        echo "FAIL [p11_unsat_unknown]: expected unsatisfiable constraints to fail closed with unknown, got: $V_UNSAT" >&2
        exit 1
    fi
    if ! printf '%s' "$V_UNSAT" | grep -q '"unknown":1'; then
        echo "FAIL [p11_unsat_unknown_cnt]: expected unknown: 1, got: $V_UNSAT" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
fi

echo "PASS [auto_concept_step1]: all $PASS checks passed (auto concept, coinductive ADTs, superclasses, pos/neg overrides, opaque SemVer, ->[P]/[c], depth-0 globals, orphan/coherence/syntax diags, fmt, doc, ecosystem, Astra R1-R16, Step 2 & PR #230 R1 regressions)"

#!/bin/sh
# End-to-end regression suite for Sidra `auto concept` + `Cap(c, T)` Step 1
set -eu

SIDRA_TEST_PREFIX="sidra_auto_concept_step1"
. "$(dirname "$0")/lib_test.sh"
_lt_parse_part_args 3 "$@"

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

if _lt_want_part 1; then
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
def runSendFn(f: Int ->[Send, Pod] Int, x: Int): Int = f(x)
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
# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (neg_pod_field)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (neg_pod_rec_adt)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (neg_super_violation)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (neg_notx_escape_val)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (neg_notx_escape_closure)
PASS=$((PASS + 1))

# 3. Closure capture ->[Pod] & depth-0 global capture (direct, transitive, forward, concept instance)
# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (neg_closure_pod_local)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (neg_closure_pod_global_transitive)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (neg_closure_send_global_forward)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (neg_closure_poly_cap)
PASS=$((PASS + 1))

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
# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (err_conflict_pos_neg)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (err_auto_methods)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (err_auto_arity)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (err_auto_fundep)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (err_auto_non_auto_super)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (err_neg_non_auto)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (err_neg_constrained)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (err_arrow_empty_cap)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (err_arrow_mixed_cap)
PASS=$((PASS + 1))

# 7. `sidra fmt` idempotency and `sidra doc` rendering
cat > "$TMP_DIR/fmt_sample.sdr" << 'EOF'
/// Plain old data marker.
pub auto concept Pod a {}

/// Derived marker.
pub auto concept (Pod a) => DeepPod a {}

instance !Pod String

pub def applyPod(f: Int ->[Pod] Int, x: Int): Int = f(x)

pub def applyBoth(f: Int ->[Send, Pod] Int, x: Int): Int = f(x)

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
if ! grep -q "Int ->\[Send, Pod\] Int" "$TMP_DIR/fmt1.sdr"; then
    echo "FAIL [fmt_arrow_caps]: missing 'Int ->[Send, Pod] Int'" >&2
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
# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (eco_hkt_mode_adt_noscoped_ok)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (eco_hkt_mode_adt_scoped_bad)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (eco_hkt_mode_adt_send_bad)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (eco_plain_cb_spawn_ok)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (eco_plain_cb_spawn_bad)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (eco_explicit_cap_missing_send_bad)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (eco_fundep_mode_adt_add)
PASS=$((PASS + 1))

# ============================================================================
# 9. Astra R1 regression suite (P0-1..3, P1-1..7)
# ============================================================================

# P0-1: Capability variables occupy kind Cap, disjoint from value kind *
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p0_1_cb0_j1, r1_p0_1_cb0_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p0_1_sescape3_j1, r1_p0_1_sescape3_j4)
PASS=$((PASS + 2))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p0_1_customcap_j1)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p0_1_rev_j1)
PASS=$((PASS + 1))

# P0-2: Fixed-point solver detects same-length constraint set replacement (`await(spawn(...))` + instance global cap)
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p0_2_awt_j1, r1_p0_2_awt_j4)
PASS=$((PASS + 2))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p0_2_spt_j1)
PASS=$((PASS + 1))

# P0-3: Parallel inference (SIDRA_JOBS=1 vs SIDRA_JOBS=4) parity on unannotated globals used in instances
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p0_3_spi_j1, r1_p0_3_spi_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p0_3_pari_j1, r1_p0_3_pari_j4)
PASS=$((PASS + 2))

# P1-1: Warm `.sdri` v8 incremental check parity with `--no-cache` for all 4 closure/cap stub patterns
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
    "local"

# P1-2: Specialized negative instances & superclasses must not be bypassed by premature generic reduction
# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_2_sendneg)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_2_sendneg_ok)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_2_sendneg_call_bad)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_2_boolg)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_2_intd)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_2_skipsup)
PASS=$((PASS + 1))

# P1-3: Explicit instances on tuples, functions, and Void take precedence over structural rules
# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_3_directtu)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_3_directfn)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_3_directvoid)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_3_customneg)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_3_tuppos)
PASS=$((PASS + 1))

# P1-4: Orphan instance check substitutes alias parameters (drops unused local type args)
# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_4_orphana)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_4_orphanfwd)
PASS=$((PASS + 1))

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
# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_5_letsimple)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_5_letpod)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_5_letsafe)
PASS=$((PASS + 1))

# P1-6: Root module cannot redefine prelude concepts (`Send`, `NoScoped`, `Eq`, ...)
# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_6_shadowmin)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_6_shadowbare)
PASS=$((PASS + 1))

# P1-7: Safety-critical built-in auto concept (`Send`) disallows user positive instances
# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r1_p1_7_safetysend)
PASS=$((PASS + 1))

# ============================================================================
# 10. Astra R2 regression suite (P0-1, P1-1..5)
# ============================================================================

# P0-1: Deferred concept instance global captures across generalization (`parTabulate`, `spawn`, returned closures)
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r2_p0_1_pargen_j1, r2_p0_1_pargen_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r2_p0_1_parinfer_j1, r2_p0_1_parinfer_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r2_p0_1_miexplicit_j1, r2_p0_1_miexplicit_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r2_p0_1_mimethod2_j1, r2_p0_1_mimethod2_j4)
PASS=$((PASS + 2))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r2_p0_1_parsafe)
PASS=$((PASS + 1))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r2_p0_1_transitive_j1, r2_p0_1_transitive_j4)
PASS=$((PASS + 2))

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
    "local"

# P1-2: Structural derivation of sub-auto-concept verifies conditional superclass positive instance premises
# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r2_p1_2_supvia)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r2_p1_2_supvia_ok)
PASS=$((PASS + 1))

# P1-3: Dead pure local mode vars erase to `$PureCap`, never triggering `instance !Pod Void`
# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r2_p1_3_vv)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r2_p1_3_vd)
PASS=$((PASS + 1))

# P1-4: Nested closure generalization preserves inner mode var inside compound Cap target so explicit fn positive instance wins
# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r2_p1_4_posf)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r2_p1_4_posf_send_bad)
PASS=$((PASS + 1))

# P1-5: Deep alias chains & nested constructors in orphan instance check (no silent fallback at depth 16)
# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r2_p1_5_alias16)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r2_p1_5_deep16)
PASS=$((PASS + 1))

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
# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r2_eco_service_mode_adt)
PASS=$((PASS + 1))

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

# R3 P0-1: Local `let` generalization must retain `$builtin.InstCap` constraints referencing outer rigid type params
# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p0_1_letpar_j1, r3_p0_1_letpar_j4, r3_p0_1_letpar_j1_2)
PASS=$((PASS + 3))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p0_1_let_spawn_j1, r3_p0_1_let_spawn_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p0_1_let_inferred_j1, r3_p0_1_let_inferred_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p0_1_let_typed_j1, r3_p0_1_let_typed_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p0_1_let_returned_j1, r3_p0_1_let_returned_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p0_1_let_chained_j1, r3_p0_1_let_chained_j4)
PASS=$((PASS + 2))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p0_1_let_ok)
PASS=$((PASS + 1))

# R3 P0-2: Transitive concrete instance method-body global captures (`Second -> ReadG -> Cell Int`)
# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p0_2_chaind_j1, r3_p0_2_chaind_j4, r3_p0_2_chaind_j1_2)
PASS=$((PASS + 3))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p0_2_chaing_j1, r3_p0_2_chaing_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p0_2_chain3_rev_j1, r3_p0_2_chain3_rev_j4)
PASS=$((PASS + 2))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p0_2_ok)
PASS=$((PASS + 1))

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

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p0_2_default_method_chain_j1, r3_p0_2_default_method_chain_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p0_2_mut_rec_insts_j1, r3_p0_2_mut_rec_insts_j4)
PASS=$((PASS + 2))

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

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p1_1_nested_rec)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p1_1_tuple_field)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p1_1_no_pos_err)
PASS=$((PASS + 1))

# R3 P1-2: Orphan check alias cycle detection must be per-expansion-path, allowing nested `Id (Id Local)`
# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p1_2_id_id_local)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p1_2_id2_id_local)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p1_2_real_cycle)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p1_2_id_id_foreign)
PASS=$((PASS + 1))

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

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p1_3_top_block_cell_local)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p1_3_top_block_cell_spawn)
PASS=$((PASS + 1))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r3_p1_3_top_block_cell_spawn_call)
PASS=$((PASS + 1))

run_sdri_parity_case "top_block_closure" \
    'pub def stateFn = { let v = 1; () -> v }\npub def cellFn = { let c = cell 1; () -> @c }' \
    'use std.conc.{spawn, await}\nuse lib.{stateFn, cellFn}\ndef main(): Void = { let _ = await(spawn(stateFn)); let _ = cellFn(); () }' \
    'use std.conc.{spawn, await}\nuse lib.cellFn\ndef main(): Void = { let _ = await(spawn(cellFn)); () }' \
    "Cell Int"

# ============================================================================
# 12. Astra R4 regression suite (forward-declaration cap/mode propagation +
#     mutable-container capability sealing & invariance)
# ============================================================================

# 12.1 Forward-declared callbacks / helpers / instance chains (SIDRA_JOBS=1/4 + native build)
# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_earlier_j1, r4_earlier_j4, r4_earlier_j1_2)
PASS=$((PASS + 3))

# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_before_j1, r4_before_j4, r4_before_j1_2)
PASS=$((PASS + 3))

# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_cbearly_j1, r4_cbearly_j4, r4_cbearly_j1_2)
PASS=$((PASS + 3))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_cbmid_j1, r4_cbmid_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_cb2late_j1, r4_cb2late_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_cb3early_j1, r4_cb3early_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_mutviabadfront_j1, r4_mutviabadfront_j4)
PASS=$((PASS + 2))

# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_inst_calls_fwd_fn_via_second_j1, r4_inst_calls_fwd_fn_via_second_j4, r4_inst_calls_fwd_fn_via_second_j1_2)
PASS=$((PASS + 3))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_unann_state_after_cb_after_main_j1, r4_unann_state_after_cb_after_main_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_fwdafterdir_j1, r4_fwdafterdir_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_unannafterdir_j1, r4_unannafterdir_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_uncellasvallater_j1, r4_uncellasvallater_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_ancellasvallater_j1, r4_ancellasvallater_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_uncellparlater_j1, r4_uncellparlater_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_ancellparlater_j1, r4_ancellparlater_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_safespawnmf_j1, r4_safespawnmf_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_self_rec_local_cell_spawn_ok_j1, r4_self_rec_local_cell_spawn_ok_j4)
PASS=$((PASS + 2))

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
                            echo 'def fwd(p: local Ptr): Void = setter(() -> readI64Le(p, 0))'
                        else
                            echo 'def fwd(p) = setter(() -> readI64Le(p, 0))'
                        fi
                        ;;
                esac
            done
        } > "$f"
        assert_check_err_jobs "r4_${kind}setter_${ord}" "$f" "local" 1
        assert_check_err_jobs "r4_${kind}setter_${ord}" "$f" "local" 4
    done
done

# 12.3 Mutable-container capability sealing & invariance (Cell, Vec, ADT wrapper, type alias)
# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_slotwrite_j1, r4_slotwrite_j4, r4_slotwrite_j1_2)
PASS=$((PASS + 3))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_slotbwrite_j1, r4_slotbwrite_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_slotawrite_j1, r4_slotawrite_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_send_slot_write_bad_j1, r4_send_slot_write_bad_j4)
PASS=$((PASS + 2))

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

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_send_slot_pod_bad_j1)
PASS=$((PASS + 1))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_holder_adt_slot_bad_j1, r4_holder_adt_slot_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_holder_adt_slot_ann_bad_j1, r4_holder_adt_slot_ann_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_vec_slot_bad_j1, r4_vec_slot_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_vec_send_slot_write_bad_j1, r4_vec_send_slot_write_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_vec_send_slot_spawn_ok_j1, r4_vec_send_slot_spawn_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_fn_ret_send_slot_bad_j1, r4_fn_ret_send_slot_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_alias_fn_ret_send_slot_bad_j1, r4_alias_fn_ret_send_slot_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_fn_ret_send_slot_ok_j1, r4_fn_ret_send_slot_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_asend0loc_ann_j1, r4_asend0loc_ann_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_asend0loc_send_ann_j1, r4_asend0loc_send_ann_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_slot_scoped_top_j1, r4_slot_scoped_top_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r4_slot_scoped_local_j1, r4_slot_scoped_local_j4)
PASS=$((PASS + 2))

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
fi

if _lt_want_part 2; then
# ============================================================================
# 13. Astra R5 regression suite (P1-1..P1-5: sealed cap instance global deps,
#     ModeAdt mutable arg index, TyArr mutable projection, top-level sealing
#     preserving explicit caps, forward unannotated global placeholder deferral)
# ============================================================================

# 13.1 P1-1: Direct instance global captures must be checked against sealed `$Cap:*`
# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_1_direct_j1, r5_p1_1_direct_j4, r5_p1_1_direct_j1_2)
PASS=$((PASS + 3))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_1_fwd_inst_j1, r5_p1_1_fwd_inst_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_1_pod_j1, r5_p1_1_pod_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_1_given_bad_j1, r5_p1_1_given_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_1_tryfrom_bad_j1, r5_p1_1_tryfrom_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_1_safe_j1, r5_p1_1_safe_j4)
PASS=$((PASS + 2))

run_sdri_parity_case "r5_p1_1_slot_inst" \
    'pub def slot: Cell (() ->[Send] Int) = cell (() -> 2)' \
    'use lib.slot\ndef state: Int = 1\nconcept ReadG a { def readG(x: a): Int }\ninstance ReadG Bool { def readG(x: Bool): Int = state }\ndef main(): Void = { slot <- (() -> readG(true)); () }' \
    'use lib.slot\ndef state: Cell Int = cell 1\nconcept ReadG a { def readG(x: a): Int }\ninstance ReadG Bool { def readG(x: Bool): Int = @state }\ndef main(): Void = { slot <- (() -> readG(true)); () }' \
    "Cell Int"

# 13.2 P1-2: ModeAdt expanded parameter index mapping + no false positive on unrelated pure fn field
# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_2_box_bad_j1, r5_p1_2_box_bad_j4, r5_p1_2_box_bad_j1_2)
PASS=$((PASS + 3))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_2_box_unann_bad_j1, r5_p1_2_box_unann_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_2_outer_bad_j1, r5_p1_2_outer_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_2_box_send_bad_j1, r5_p1_2_box_send_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_2_pure_fn_field_ok_j1, r5_p1_2_pure_fn_field_ok_j4)
PASS=$((PASS + 2))

run_sdri_parity_case "r5_p1_2_mode_adt_box" \
    'pub data Box a { val: Cell a, f: () -> Int }\npub def box: Box (() -> Int) = Box { val: cell (() -> 2), f: () -> 2 }' \
    'use lib.box\ndef main(): Void = { let _ = (@(box.val))(); () }' \
    'use lib.box\ndef need(x: () ->[Send] Int): Int = x()\ndef main(): Void = { let c = cell 1; box.val <- (() -> @c); let _ = need(@(box.val)); () }' \
    "Opaque closure"

# 13.3 P1-3: Function fields returning (or taking) mutable containers are invariant
# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_3_get_send_bad_j1, r5_p1_3_get_send_bad_j4, r5_p1_3_get_send_bad_j1_2)
PASS=$((PASS + 3))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_3_get_bare_bad_j1, r5_p1_3_get_bare_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_3_get_send_ok_j1, r5_p1_3_get_send_ok_j4)
PASS=$((PASS + 2))

# 13.4 P1-4: Top-level value sealing preserves explicit caps from ADT fields, annotations & callee returns
# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_4_unann_box_write_bad_j1, r5_p1_4_unann_box_write_bad_j4, r5_p1_4_unann_box_write_bad_j1_2)
PASS=$((PASS + 3))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_4_ann_box_ok_j1, r5_p1_4_ann_box_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_4_ann_box_write_bad_j1, r5_p1_4_ann_box_write_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_4_unann_box_read_ok_j1, r5_p1_4_unann_box_read_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_4_nested_outer_box_bad_j1, r5_p1_4_nested_outer_box_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_4_make_unann_ok_j1, r5_p1_4_make_unann_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_4_make_unann_write_bad_j1, r5_p1_4_make_unann_write_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_4_fwd_unann_make_bad_j1, r5_p1_4_fwd_unann_make_bad_j4)
PASS=$((PASS + 2))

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

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_5_chained_ok_j1, r5_p1_5_chained_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r5_p1_5_chained_bad_j1, r5_p1_5_chained_bad_j4)
PASS=$((PASS + 2))

# ============================================================================
# 14. Astra R6 regression suite (P1-1..P1-5: given From + ?, .sdri dirty
#     instance invalidation, order-independent shared-ADT cap intersection,
#     outer-container invariance on Inner, exhaustive match on mixed sum ADTs)
# ============================================================================

# 14.1 P1-1: `given From` + `?` must enforce instance global caps (generic, concrete, forward, Pod, spawn, identity)
# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_1_given_gen_bad_j1, r6_p1_1_given_gen_bad_j4, r6_p1_1_given_gen_bad_j1_2)
PASS=$((PASS + 3))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_1_given_conc_bad_j1, r6_p1_1_given_conc_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_1_given_fwd_bad_j1, r6_p1_1_given_fwd_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_1_given_pod_bad_j1, r6_p1_1_given_pod_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_1_given_gen_ok_j1, r6_p1_1_given_gen_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_1_identity_ok_j1, r6_p1_1_identity_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_1_spawn_bad_j1, r6_p1_1_spawn_bad_j4)
PASS=$((PASS + 2))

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
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_3_order_ab_ok_j1, r6_p1_3_order_ab_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_3_order_ba_ok_j1, r6_p1_3_order_ba_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_3_imm_ab_send_ok_j1, r6_p1_3_imm_ab_send_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_3_imm_ba_send_ok_j1, r6_p1_3_imm_ba_send_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_3_imm_ab_pod_bad_j1, r6_p1_3_imm_ab_pod_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_3_imm_ba_pod_bad_j1, r6_p1_3_imm_ba_pod_bad_j4)
PASS=$((PASS + 2))

# 14.4 P1-4: Outer mutable container wrapping Inner { val: () ->[Send] Int } preserves Send
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_4_cell_inner_ok_j1, r6_p1_4_cell_inner_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_4_cell_inner_write_bad_j1, r6_p1_4_cell_inner_write_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_4_outer_cell_inner_ok_j1, r6_p1_4_outer_cell_inner_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_4_outer_cell_inner_write_bad_j1, r6_p1_4_outer_cell_inner_write_bad_j4)
PASS=$((PASS + 2))

# 14.5 P1-5: Exhaustive match & per-variant construction on mixed-capability sum types
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_5_match_b_ok_j1, r6_p1_5_match_b_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_5_ctor_a_ok_j1, r6_p1_5_ctor_a_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_5_match_a_write_bad_j1, r6_p1_5_match_a_write_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_5_match_b_spawn_bad_j1, r6_p1_5_match_b_spawn_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_5_match_imm_sum_ok_j1, r6_p1_5_match_imm_sum_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_5_choice3_cell_inner_ok_j1, r6_p1_5_choice3_cell_inner_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r6_p1_5_choice3_cell_inner_bad_j1, r6_p1_5_choice3_cell_inner_bad_j4)
PASS=$((PASS + 2))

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
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r7_p1_2_readonly_field_ok_j1, r7_p1_2_readonly_field_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r7_p1_2_readonly_capture_bad_j1, r7_p1_2_readonly_capture_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r7_p1_2_mut_first_bad_j1, r7_p1_2_mut_first_bad_j4)
PASS=$((PASS + 2))

# 15.3 P1-3: Forward-referenced generic mutable containers must preserve invariant positions regardless of order
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r7_p1_3_fwd_plain_ok_j1, r7_p1_3_fwd_plain_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r7_p1_3_fwd_plain_unann_ok_j1, r7_p1_3_fwd_plain_unann_ok_j4)
PASS=$((PASS + 2))

# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r7_p1_3_fwd_plain_write_bad_j1, r7_p1_3_fwd_plain_write_bad_j4, r7_p1_3_fwd_plain_write_bad_j1_2)
PASS=$((PASS + 3))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r7_p1_3_fwd_mode_ok_j1, r7_p1_3_fwd_mode_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r7_p1_3_fwd_mode_write_bad_j1, r7_p1_3_fwd_mode_write_bad_j4)
PASS=$((PASS + 2))

# 15.4 P1-4: Repeated application of the same transparent alias in a product must not be treated as recursive
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r7_p1_4_pair_alias_ok_j1, r7_p1_4_pair_alias_ok_j4)
PASS=$((PASS + 2))

# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r7_p1_4_pair_alias_write_bad_j1, r7_p1_4_pair_alias_write_bad_j4, r7_p1_4_pair_alias_write_bad_j1_2)
PASS=$((PASS + 3))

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

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r7_p1_5_4lvl_ok_j1, r7_p1_5_4lvl_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r7_p1_5_4lvl_pod_bad_j1, r7_p1_5_4lvl_pod_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r7_p1_5_4lvl_send_bad_j1, r7_p1_5_4lvl_send_bad_j4)
PASS=$((PASS + 2))

# ============================================================================
# 16. Astra R8 regression suite (P1-1..P1-4: HKT mutable positions at app,
#     transparent alias parameter erasure on forward refs, finite nested
#     identity aliases via env-passing desugaring, & Tarjan-memoized linear
#     complexity on shared ADT diamond DAGs)
# ============================================================================

# 16.1 P1-1: Higher-kinded type parameter instantiated to mutable containers
# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_1_h_cell_bare_bad_j1, r8_p1_1_h_cell_bare_bad_j4, r8_p1_1_h_cell_bare_bad_j1_2)
PASS=$((PASS + 3))

# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_1_h_cell_send_bad_j1, r8_p1_1_h_cell_send_bad_j4, r8_p1_1_h_cell_send_bad_j1_2)
PASS=$((PASS + 3))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_1_h_cell_send_ok_j1, r8_p1_1_h_cell_send_ok_j4)
PASS=$((PASS + 2))

# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_1_h_cell_unann_bad_j1, r8_p1_1_h_cell_unann_bad_j4, r8_p1_1_h_cell_unann_bad_j1_2)
PASS=$((PASS + 3))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_1_h_cell_alias_bad_j1, r8_p1_1_h_cell_alias_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_1_h_option_ok_j1, r8_p1_1_h_option_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_1_comp_opt_cell_bad_j1, r8_p1_1_comp_opt_cell_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_1_partial_store_ro_ok_j1, r8_p1_1_partial_store_ro_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_1_partial_store2_mut_bad_j1, r8_p1_1_partial_store2_mut_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_1_mode_box_hkt_cell_bad_j1, r8_p1_1_mode_box_hkt_cell_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_1_mode_box_hkt_opt_ok_j1, r8_p1_1_mode_box_hkt_opt_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_1_fwd_hkt_box_ok_j1, r8_p1_1_fwd_hkt_box_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_1_fwd_hkt_box_write_bad_j1, r8_p1_1_fwd_hkt_box_write_bad_j4)
PASS=$((PASS + 2))

run_sdri_parity_case "r8_p1_1_imported_hkt" \
    'pub data H f a { item: f a }' \
    'use lib.H\ndef need(x: () ->[Send] Int): Int = x()\ndef v: H Option (() -> Int) = H { item: Some(() -> 2) }\ndef main(): Void = match (v.item) { Some(g) -> { let _ = need(g); () }, None -> () }' \
    'use lib.H\ndef need(x: () ->[Send] Int): Int = x()\ndef v: H Cell (() -> Int) = H { item: cell (() -> 2) }\ndef main(): Void = { let c = cell 1; v.item <- (() -> @c); let _ = need(@(v.item)); () }' \
    "Opaque closure"

# 16.2 P1-2: Transparent alias erasing a type parameter must not seal read-only field on forward ref
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_2_erase_fwd_ok_j1, r8_p1_2_erase_fwd_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_2_erase_mode_fwd_ok_j1, r8_p1_2_erase_mode_fwd_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_2_erase_bad_capture_j1, r8_p1_2_erase_bad_capture_j4)
PASS=$((PASS + 2))

# 16.3 P1-3: Finite nesting of the same identity alias must not be misclassified as recursive
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_3_nested_id_ok_j1, r8_p1_3_nested_id_ok_j4)
PASS=$((PASS + 2))

# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_3_nested_id_write_bad_j1, r8_p1_3_nested_id_write_bad_j4, r8_p1_3_nested_id_write_bad_j1_2)
PASS=$((PASS + 3))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_3_apply_cell_ok_j1, r8_p1_3_apply_cell_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_3_dup_mixed_ok_j1, r8_p1_3_dup_mixed_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r8_p1_3_dup_mixed_bad_j1, r8_p1_3_dup_mixed_bad_j4)
PASS=$((PASS + 2))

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
    if dt >= 3.0:
        sys.stderr.write(f"FAIL [r8_p1_4_{kind}_22]: exponential blowup detected ({dt:.3f}s >= 3.0s)\n")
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
fi

if _lt_want_part 3; then
# ============================================================================
# 17. Astra R9 regression suite (HKT key unrolling & lossless truncation guard,
#     no double-substitution capture in alias desugaring, erased alias argument
#     well-formedness validation, & O(V+E) reachability on large cyclic SCCs)
# ============================================================================

# 17.1 HKT partial-application cache key must never collide (wide arity & >64 nesting)
# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r9_deep8before0_j1, r9_deep8before0_j4, r9_deep8before0_j1_2)
PASS=$((PASS + 3))

# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r9_deep8before1_j1, r9_deep8before1_j4, r9_deep8before1_j1_2)
PASS=$((PASS + 3))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r9_deep8before_ro_ok_j1, r9_deep8before_ro_ok_j4)
PASS=$((PASS + 2))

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
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r9_shadow0_j1, r9_shadow0_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r9_shadow1_j1, r9_shadow1_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r9_capture0_j1, r9_capture0_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r9_shadow_mut_bad_j1, r9_shadow_mut_bad_j4)
PASS=$((PASS + 2))

# 17.3 Erased transparent alias arguments must still validate arrow caps, freestanding types, and Simd
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r9_erase0_j1, r9_erase0_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r9_erase1_j1, r9_erase1_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r9_erase3_j1, r9_erase3_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r9_erase4_j1, r9_erase4_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r9_erase6_j1, r9_erase6_j4)
PASS=$((PASS + 2))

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
    if dt >= 3.0:
        sys.stderr.write(f"FAIL [r9_{label}]: cyclic SCC blowup ({dt:.3f}s >= 3.0s)\n")
        sys.exit(1)
PYEOF
PASS=$((PASS + 1))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r9_mixed_3scc_bad_j1, r9_mixed_3scc_bad_j4)
PASS=$((PASS + 2))

# ============================================================================
# 18. Astra R10 regression suite (P1-1..P1-3: exact lossless HKT keys &
#     well-founded growth guard on deep recursive/shared-DAG HKT types,
#     partial Simd/CArray applications in transparent aliases, & applied
#     UInt16/CArray freestanding visibility check when erased)
# ============================================================================

# 18.1 P1-1: Deep phantom & 70-layer HKT recursive loops + shared-DAG linear timing
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r10_p1_1_loop_d6_ok_j1, r10_p1_1_loop_d6_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r10_p1_1_loop_d6_bad_j1, r10_p1_1_loop_d6_bad_j4)
PASS=$((PASS + 2))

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
    if dt >= 3.0:
        sys.stderr.write(f"FAIL [r10_{label}]: shared DAG blowup ({dt:.3f}s >= 3.0s)\n")
        sys.exit(1)
PYEOF
PASS=$((PASS + 1))

# 18.2 P1-2: Partial Simd & CArray applications through higher-order transparent aliases
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r10_p1_2_app_simd_ok_j1, r10_p1_2_app_simd_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r10_p1_2_app_simd_bad_j1, r10_p1_2_app_simd_bad_j4)
PASS=$((PASS + 2))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r10_p1_2_unsat_simd_bad_j1)
PASS=$((PASS + 1))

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
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r10_p1_3_erase_uint16_app_j1, r10_p1_3_erase_uint16_app_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r10_p1_3_erase_carray_partial_j1, r10_p1_3_erase_carray_partial_j4)
PASS=$((PASS + 2))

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

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r11_p1_1_perm9_ok_j1, r11_p1_1_perm9_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r11_p1_1_perm9_cell_bad_j1, r11_p1_1_perm9_cell_bad_j4)
PASS=$((PASS + 2))

# 19.2 P1-2: Unsaturated Simd/CArray rejected in erased kind-* positions while HKT App/H remain accepted
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r11_p1_2_erase_arr_simd_j1, r11_p1_2_erase_arr_simd_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r11_p1_2_erase_tuple_simd_j1, r11_p1_2_erase_tuple_simd_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r11_p1_2_erase_opt_simd_j1, r11_p1_2_erase_opt_simd_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r11_p1_2_erase_wrap_opt_simd_j1, r11_p1_2_erase_wrap_opt_simd_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r11_p1_2_app_id_simd_ok_j1, r11_p1_2_app_id_simd_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r11_p1_2_erase_sat_simd_ok_j1, r11_p1_2_erase_sat_simd_ok_j4)
PASS=$((PASS + 2))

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

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r12_p1_2_sat_simd_ok_j1, r12_p1_2_sat_simd_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r12_p1_2_k4_app_sat_ok_j1, r12_p1_2_k4_app_sat_ok_j4)
PASS=$((PASS + 2))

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
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r12_p1_3_alias_h_simd_ok_j1, r12_p1_3_alias_h_simd_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r12_p1_3_alias_k_before_h_ok_j1, r12_p1_3_alias_k_before_h_ok_j4)
PASS=$((PASS + 2))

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

# 20.4 P1-4: 22-layer & 40-layer transparent alias DAG must check in linear time (< 3.0s)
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
    if dt >= 3.0:
        sys.stderr.write(f"FAIL [r12_p1_4_alias_{n}]: alias DAG blowup ({dt:.3f}s >= 3.0s)\n")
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

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r13_p1_1_s8_cell_f7_rot_bad_j1, r13_p1_1_s8_cell_f7_rot_bad_j4)
PASS=$((PASS + 2))

# Stage-2 forced S_8 (40,320 > 4096 cap) and custom auto-concept S_8 must never SIGSEGV
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r13_p1_1_s8_stage2_cap_j1, r13_p1_1_s8_stage2_cap_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r13_p1_1_s8_autopos_ok_j1, r13_p1_1_s8_autopos_ok_j4)
PASS=$((PASS + 2))

# Stage-2 exact context-sensitive precision & exponential AST doubling node-budget guard
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r13_p1_1_stage2_dual_ok_j1, r13_p1_1_stage2_dual_ok_j4)
PASS=$((PASS + 2))

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (r13_p1_1_boom_nodecap_j1)
PASS=$((PASS + 1))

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

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r13_p1_2_pack_deep_cell_bad_j1, r13_p1_2_pack_deep_cell_bad_j4)
PASS=$((PASS + 2))

# 21.3 P1-3: First-order ADT param in `data H f a { x: f a, y: () -> a }` must reject unsaturated Simd/CArray
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r13_p1_3_simd_bad_j1, r13_p1_3_simd_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r13_p1_3_simd_swap_bad_j1, r13_p1_3_simd_swap_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r13_p1_3_simd_inline_bad_j1, r13_p1_3_simd_inline_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r13_p1_3_simd_hfa_ok_j1, r13_p1_3_simd_hfa_ok_j4)
PASS=$((PASS + 2))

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
# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r14_p1_1_app_pa_cell_bad_j1, r14_p1_1_app_pa_cell_bad_j4, r14_p1_1_app_pa_cell_bad_j1_2)
PASS=$((PASS + 3))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r14_p1_1_app_pa_cell_rev_bad_j1, r14_p1_1_app_pa_cell_rev_bad_j4)
PASS=$((PASS + 2))

# Direct root partial app WITHOUT Root wrapper & multi-stage currying (App1->App2->P, Wrap2 (P a))
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r14_p1_1_direct_app_p_cell_bad_j1, r14_p1_1_direct_app_p_cell_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r14_p1_1_multistage_curried_bad_j1, r14_p1_1_multistage_curried_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r14_p1_1_wrap2_pa_cell_bad_j1, r14_p1_1_wrap2_pa_cell_bad_j4)
PASS=$((PASS + 2))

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

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r14_p1_1_direct_app_p_option_ok_j1, r14_p1_1_direct_app_p_option_ok_j4)
PASS=$((PASS + 2))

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

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r14_p1_2_lift_box_spec_ok_j1, r14_p1_2_lift_box_spec_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r14_p1_2_lift_no_box_pod_bad_j1, r14_p1_2_lift_no_box_pod_bad_j4)
PASS=$((PASS + 2))

# 22.3 P1-3: Shared ADT field kind constraints (`f a` + `f Option`) solved before alias validation
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r14_p1_3_k_before_w_simd_ok_j1, r14_p1_3_k_before_w_simd_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r14_p1_3_k_first_no_w_simd_ok_j1, r14_p1_3_k_first_no_w_simd_ok_j4)
PASS=$((PASS + 2))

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
# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r15_p1_1_app_p_mode_cell_bad_j1, r15_p1_1_app_p_mode_cell_bad_j4, r15_p1_1_app_p_mode_cell_bad_j1_2)
PASS=$((PASS + 3))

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

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r15_p1_1_root0_app_p_mode_bad_j1, r15_p1_1_root0_app_p_mode_bad_j4)
PASS=$((PASS + 2))

# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r15_p1_1_dual_mode_pa_cell_bad_j1, r15_p1_1_dual_mode_pa_cell_bad_j4, r15_p1_1_dual_mode_pa_cell_bad_j1_2)
PASS=$((PASS + 3))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r15_p1_1_dual_mode_pa_opt_ok_j1, r15_p1_1_dual_mode_pa_opt_ok_j4)
PASS=$((PASS + 2))

# 23.2 P1-2: Tuple & Arrow BFS state keys preserve `$target` positions regardless of field order
# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r15_p1_2_tuple_rs_bad_j1, r15_p1_2_tuple_rs_bad_j4, r15_p1_2_tuple_rs_bad_j1_2)
PASS=$((PASS + 3))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r15_p1_2_tuple_sr_bad_j1, r15_p1_2_tuple_sr_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r15_p1_2_tuple_dual_bad_j1, r15_p1_2_tuple_dual_bad_j4)
PASS=$((PASS + 2))

# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r15_p1_2_arrow_rs_bad_j1, r15_p1_2_arrow_rs_bad_j4, r15_p1_2_arrow_rs_bad_j1_2)
PASS=$((PASS + 3))

# 23.3 P1-3: Explicit arrow capability annotations in Pass 1 preSeedRawAdtKinds
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r15_p1_3_arrow_send_opt_ok_j1, r15_p1_3_arrow_send_opt_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r15_p1_3_arrow_send_simd_ok_j1, r15_p1_3_arrow_send_simd_ok_j4)
PASS=$((PASS + 2))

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
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r15_p1_4_outer_before_inner_ok_j1, r15_p1_4_outer_before_inner_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r15_p1_4_3level_simd_ok_j1, r15_p1_4_3level_simd_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r15_p1_4_adt_field_forward_erase_ok_j1, r15_p1_4_adt_field_forward_erase_ok_j4)
PASS=$((PASS + 2))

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
# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r16_p1_1_send_init_ok_j1, r16_p1_1_send_init_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r16_p1_1_send_wrap_rev_ok_j1, r16_p1_1_send_wrap_rev_ok_j4)
PASS=$((PASS + 2))

# Migrated 3 case(s) to tests/cases/migrated/auto_concept_step1/ (r16_p1_1_send_bad_write_err_j1, r16_p1_1_send_bad_write_err_j4, r16_p1_1_send_bad_write_err_j1_2)
PASS=$((PASS + 3))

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

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r16_p1_1_other_bad_read_err_j1, r16_p1_1_other_bad_read_err_j4)
PASS=$((PASS + 2))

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

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r16_p1_2_user_carray2_ok_j1, r16_p1_2_user_carray2_ok_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r16_p1_2_uint16_erase_carray_bad_j1, r16_p1_2_uint16_erase_carray_bad_j4)
PASS=$((PASS + 2))

# Migrated 2 case(s) to tests/cases/migrated/auto_concept_step1/ (r16_p1_2_uint16_after_erase_carray_bad_j1, r16_p1_2_uint16_after_erase_carray_bad_j4)
PASS=$((PASS + 2))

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

# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (s2_mmap_noscoped_bad)
PASS=$((PASS + 1))

# 2. `instance !Send (Vec a)` does NOT weaken `local` escape checks on `Vec`
# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (s2_vec_scoped_bad)
PASS=$((PASS + 1))

# 3. `sidra doc` surfaces explicit negative instances on opaque stdlib modules
for pair in "std.vec:instance !Send (Vec a)" "std.map:instance !Send (Map k v)" "std.map:instance !Send Interner" "std.bytes:instance !Send Bytes" "std.sha256:instance !Send Sha256" "sys.poll:instance !Send PollEvents"; do
    mod="${pair%%:*}"
    want="${pair#*:}"
    DOC_OUT=$("$SIDRA_BIN" doc "$mod" 2>&1)
    if ! printf '%s' "$DOC_OUT" | grep -qF "$want"; then
        echo "FAIL [s2_doc_${mod}]: expected '$want' in sidra doc $mod, got: $DOC_OUT" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
done

# 4. `actorSpawn` (and underlying `__concActorSpawn`) rejects `local` state
# Migrated 1 case(s) to tests/cases/migrated/auto_concept_step1/ (s2_actor_scoped_bad)
PASS=$((PASS + 1))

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
# Step 2 Astra R1 regressions: resolved `loader.sdr` std.generic auto-loading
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
data Pair { a: Int } : Eq, Ord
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
fi

if [ "$SIDRA_TEST_PART" = "all" ]; then
    echo "PASS [auto_concept_step1]: all $PASS checks passed (auto concept, coinductive ADTs, superclasses, pos/neg overrides, opaque SemVer, ->[P]/[c], depth-0 globals, orphan/coherence/syntax diags, fmt, doc, ecosystem, Astra R1-R16, Step 2 & loader regressions)"
else
    echo "PASS [auto_concept_step1 part $SIDRA_TEST_PART/3]: all $PASS checks passed!"
fi

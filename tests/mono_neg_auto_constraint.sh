#!/bin/sh
# Regression tests for SSOT concrete constraint satisfaction in `core/mono.sdr`:
# negative auto-concept instances, transitive/superclass/opaque/DAG/non-regular
# auto-concept semantics, order independence, shadowing, concurrency determinism,
# and cross-mode consistency (`check`, `verify --dump-core`, `verify`, `repl`).
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
case "$SIDRA_BIN" in
    /*) ABS_SIDRA_BIN="$SIDRA_BIN" ;;
    *) ABS_SIDRA_BIN="$(pwd)/$SIDRA_BIN" ;;
esac
TMPDIR_TEST=$(mktemp -d "${TMPDIR:-/tmp}/sidra_mono_neg_auto.XXXXXX")
trap 'rm -rf "$TMPDIR_TEST"' EXIT

HAS_Z3=0
if command -v z3 >/dev/null 2>&1; then
    HAS_Z3=1
fi

fail() {
    echo "FAIL: $1" >&2
    exit 1
}

assert_contains() {
    file="$1"
    pat="$2"
    msg="$3"
    if ! grep -F -q "$pat" "$file"; then
        echo "Expected pattern '$pat' in $file" >&2
        cat "$file" >&2
        fail "$msg"
    fi
}

assert_not_contains() {
    file="$1"
    pat="$2"
    msg="$3"
    if grep -F -q "$pat" "$file"; then
        echo "Unexpected pattern '$pat' in $file" >&2
        cat "$file" >&2
        fail "$msg"
    fi
}

# `sidra verify --dump-core` runs `inferProgram` + `lowerToCoreMode(inf, "keep")` and writes
# the Core S-expression IR BEFORE invoking Z3, so it works on all CI platforms regardless of Z3.
dump_keep_core() {
    src="$1"
    out="$2"
    shift 2
    rm -f "$out"
    "$ABS_SIDRA_BIN" verify --no-project --dump-core "$out" --solver __sidra_no_solver__ "$@" "$src" >"$out.log" 2>&1 || true
    if [ ! -s "$out" ]; then
        cat "$out.log" >&2
        fail "dump_keep_core did not produce Core IR for $src"
    fi
}

# ---------------------------------------------------------------------------
# T1 & T9a & T9b: Negative auto instance + instance order + constraint order
# ---------------------------------------------------------------------------
cat <<'EOF' > "$TMPDIR_TEST/t1_order_ab.sdr"
auto concept MyAuto a {}
concept Tag a { def tag(x: a): Int }
data Bad { v: Bool }
data Good { v: Bool }
instance !MyAuto Int {}
instance !MyAuto Bad {}
instance Tag Good { def tag(x: Good): Int = 0 }
instance Tag Bad { def tag(x: Bad): Int = 42 }

verified def (Tag a, MyAuto a) => checkPos(x: a): Int
    ensures r -> r > 0
= tag(x)

def main(): Int = 0
EOF

cat <<'EOF' > "$TMPDIR_TEST/t1_order_ba.sdr"
auto concept MyAuto a {}
concept Tag a { def tag(x: a): Int }
data Bad { v: Bool }
data Good { v: Bool }
instance !MyAuto Int {}
instance !MyAuto Bad {}
instance Tag Bad { def tag(x: Bad): Int = 42 }
instance Tag Good { def tag(x: Good): Int = 0 }

verified def (Tag a, MyAuto a) => checkPos(x: a): Int
    ensures r -> r > 0
= tag(x)

def main(): Int = 0
EOF

cat <<'EOF' > "$TMPDIR_TEST/t1_cs_swap.sdr"
auto concept MyAuto a {}
concept Tag a { def tag(x: a): Int }
data Bad { v: Bool }
data Good { v: Bool }
instance !MyAuto Int {}
instance !MyAuto Bad {}
instance Tag Good { def tag(x: Good): Int = 0 }
instance Tag Bad { def tag(x: Bad): Int = 42 }

verified def (MyAuto a, Tag a) => checkPos(x: a): Int
    ensures r -> r > 0
= tag(x)

def main(): Int = 0
EOF

for f in t1_order_ab t1_order_ba t1_cs_swap; do
    dump_keep_core "$TMPDIR_TEST/$f.sdr" "$TMPDIR_TEST/$f.core"
    assert_contains "$TMPDIR_TEST/$f.core" '(fun "checkPos_Good"' "$f must seed checkPos_Good"
    assert_not_contains "$TMPDIR_TEST/$f.core" '(fun "checkPos_Bad"' "$f must not seed checkPos_Bad"
    if [ "$HAS_Z3" -eq 1 ]; then
        if "$ABS_SIDRA_BIN" verify --no-project "$TMPDIR_TEST/$f.sdr" >"$TMPDIR_TEST/$f.ver" 2>&1; then
            cat "$TMPDIR_TEST/$f.ver" >&2
            fail "$f verify must fail on checkPos_Good, not falsely succeed"
        fi
        assert_contains "$TMPDIR_TEST/$f.ver" "checkPos_Good" "$f verify must report failure on checkPos_Good"
    fi
done
echo "PASS [T1/T9a/T9b: negative auto instance + instance/constraint order independence]"

# ---------------------------------------------------------------------------
# T2 & T9c: Transitive builtin !Send via Cell field + field order independence
# ---------------------------------------------------------------------------
cat <<'EOF' > "$TMPDIR_TEST/t2_send_ab.sdr"
data Holder { ok: Int, c: Cell Int }
concept Tag a { def tag(x: a): Int }
instance Tag Holder { def tag(x: Holder): Int = 42 }

verified def (Tag a, Send a) => sendOnly(x: a): Int
    ensures r -> r > 0
= tag(x)

def main(): Int = 0
EOF

cat <<'EOF' > "$TMPDIR_TEST/t2_send_ba.sdr"
data Holder { c: Cell Int, ok: Int }
concept Tag a { def tag(x: a): Int }
instance Tag Holder { def tag(x: Holder): Int = 42 }

verified def (Send a, Tag a) => sendOnly(x: a): Int
    ensures r -> r > 0
= tag(x)

def main(): Int = 0
EOF

for f in t2_send_ab t2_send_ba; do
    dump_keep_core "$TMPDIR_TEST/$f.sdr" "$TMPDIR_TEST/$f.core"
    assert_not_contains "$TMPDIR_TEST/$f.core" '(fun "sendOnly_Holder"' "$f must not seed non-Send Holder"
    if [ "$HAS_Z3" -eq 1 ]; then
        if "$ABS_SIDRA_BIN" verify --no-project "$TMPDIR_TEST/$f.sdr" >"$TMPDIR_TEST/$f.ver" 2>&1; then
            cat "$TMPDIR_TEST/$f.ver" >&2
            fail "$f verify must fail closed with unknown, not VERIFIED"
        fi
        assert_contains "$TMPDIR_TEST/$f.ver" "1 unknown" "$f verify must report 1 unknown"
    fi
done
echo "PASS [T2/T9c: transitive builtin !Send via Cell field + field order independence]"

# ---------------------------------------------------------------------------
# T3: Transitive user negative auto instance through ADT field
# ---------------------------------------------------------------------------
cat <<'EOF' > "$TMPDIR_TEST/t3_trans_user.sdr"
auto concept NoInt a {}
instance !NoInt Int {}
data WrapInt { x: Int }
concept Tag a { def tag(x: a): Int }
instance Tag WrapInt { def tag(x: WrapInt): Int = 42 }

verified def (Tag a, NoInt a) => noIntFn(x: a): Int
    ensures r -> r > 0
= tag(x)

def main(): Int = 0
EOF
dump_keep_core "$TMPDIR_TEST/t3_trans_user.sdr" "$TMPDIR_TEST/t3_trans_user.core"
assert_not_contains "$TMPDIR_TEST/t3_trans_user.core" '(fun "noIntFn_WrapInt"' "T3 must reject transitive !NoInt through Int field"
echo "PASS [T3: transitive user !NoInt through ADT field]"

# ---------------------------------------------------------------------------
# T4: Parameterized negative auto instance & conditional positive auto instance
# ---------------------------------------------------------------------------
cat <<'EOF' > "$TMPDIR_TEST/t4_param_cond.sdr"
auto concept GoodWrap a {}
data Wrap a { w: a }
instance !GoodWrap (Wrap Int) {}
concept Tag a { def tag(x: a): Int }
instance Tag (Wrap Int) { def tag(x: Wrap Int): Int = 1 }
instance Tag (Wrap Bool) { def tag(x: Wrap Bool): Int = 2 }

verified def (Tag a, GoodWrap a) => pickWrap(x: a): Int
    ensures r -> r > 0
= tag(x)

concept ActTag a { def atag(x: a): Int }
instance ActTag (Actor (Int ->[local] Int)) { def atag(x: Actor (Int ->[local] Int)): Int = 1 }
instance ActTag (Actor (Cell Int)) { def atag(x: Actor (Cell Int)): Int = 2 }

verified def (ActTag a, Send a) => pickActor(x: a): Int
    ensures r -> r > 0
= atag(x)

def main(): Int = 0
EOF
dump_keep_core "$TMPDIR_TEST/t4_param_cond.sdr" "$TMPDIR_TEST/t4_param_cond.core"
assert_contains "$TMPDIR_TEST/t4_param_cond.core" '(fun "pickWrap_$A$Wrap$B$Bool$E"' "T4 must seed Wrap Bool"
assert_not_contains "$TMPDIR_TEST/t4_param_cond.core" '(fun "pickWrap_$A$Wrap$B$Int$E"' "T4 must reject !GoodWrap (Wrap Int)"
assert_contains "$TMPDIR_TEST/t4_param_cond.core" '(fun "pickActor_$A$Actor$B$$A$Cell$B$Int$E$E"' "T4 must seed Send (Actor (Cell Int))"
assert_not_contains "$TMPDIR_TEST/t4_param_cond.core" '(fun "pickActor_$A$Actor$B$$F$' "T4 must reject Send (Actor (Int ->[local] Int))"
echo "PASS [T4: parameterized negative & conditional positive auto instances]"

# ---------------------------------------------------------------------------
# T5: Auto-concept superclass negation
# ---------------------------------------------------------------------------
cat <<'EOF' > "$TMPDIR_TEST/t5_super.sdr"
auto concept SuperAuto a {}
auto concept (SuperAuto a) => SubAuto a {}
data Bad { v: Bool }
data Good { v: Bool }
instance !SuperAuto Bad {}
concept Tag a { def tag(x: a): Int }
instance Tag Bad { def tag(x: Bad): Int = 1 }
instance Tag Good { def tag(x: Good): Int = 2 }

verified def (Tag a, SubAuto a) => subOnly(x: a): Int
    ensures r -> r > 0
= tag(x)

def main(): Int = 0
EOF
dump_keep_core "$TMPDIR_TEST/t5_super.sdr" "$TMPDIR_TEST/t5_super.core"
assert_contains "$TMPDIR_TEST/t5_super.core" '(fun "subOnly_Good"' "T5 must seed Good"
assert_not_contains "$TMPDIR_TEST/t5_super.core" '(fun "subOnly_Bad"' "T5 must enforce !SuperAuto Bad on SubAuto"
echo "PASS [T5: auto-concept superclass negation]"

# ---------------------------------------------------------------------------
# T6: Regular concept instance with auto-concept prerequisite
# ---------------------------------------------------------------------------
cat <<'EOF' > "$TMPDIR_TEST/t6_inst_prereq.sdr"
auto concept MyAuto a {}
data Box a { v: a }
data Bad { b: Bool }
data Good { g: Bool }
instance !MyAuto Int {}
instance !MyAuto Bad {}
concept Tag a { def tag(x: a): Int }
concept Elem a { def elemVal(x: a): Int }
instance Elem Bad { def elemVal(x: Bad): Int = 1 }
instance Elem Good { def elemVal(x: Good): Int = 2 }
instance (Elem a, MyAuto a) => Tag (Box a) {
    def tag(x: Box a): Int = elemVal(x.v)
}

verified def (Tag a) => boxOnly(x: a): Int
    ensures r -> r > 0
= tag(x)

def main(): Int = 0
EOF
dump_keep_core "$TMPDIR_TEST/t6_inst_prereq.sdr" "$TMPDIR_TEST/t6_inst_prereq.core"
assert_contains "$TMPDIR_TEST/t6_inst_prereq.core" '(fun "boxOnly_$A$Box$B$Good$E"' "T6 must seed Box Good"
assert_not_contains "$TMPDIR_TEST/t6_inst_prereq.core" '(fun "boxOnly_$A$Box$B$Bad$E"' "T6 must reject Box Bad via instance prerequisite MyAuto"
echo "PASS [T6: regular concept instance auto-concept prerequisite]"

# ---------------------------------------------------------------------------
# T7: Cross-module `pub opaque data` boundary
# ---------------------------------------------------------------------------
mkdir -p "$TMPDIR_TEST/t7_pkg/src"
cat <<'EOF' > "$TMPDIR_TEST/t7_pkg/sidra.toml"
name = "t7_pkg"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat <<'EOF' > "$TMPDIR_TEST/t7_pkg/src/secret.sdr"
pub opaque data Secret { x: Int }
pub concept Tag a { def tag(x: a): Int }
instance Tag Secret { def tag(x: Secret): Int = x.x }
EOF
cat <<'EOF' > "$TMPDIR_TEST/t7_pkg/src/main.sdr"
use secret.{Secret, Tag, tag}

auto concept UserAuto a {}

verified def (Tag a, UserAuto a) => userAutoFn(x: a): Int = tag(x)
verified def (Tag a, Send a) => builtinSendFn(x: a): Int = tag(x)

def main(): Int = 0
EOF
rm -f "$TMPDIR_TEST/t7.core"
(cd "$TMPDIR_TEST/t7_pkg" && "$ABS_SIDRA_BIN" verify --dump-core "$TMPDIR_TEST/t7.core" --solver __sidra_no_solver__ >"$TMPDIR_TEST/t7.log" 2>&1 || true)
if [ ! -s "$TMPDIR_TEST/t7.core" ]; then
    cat "$TMPDIR_TEST/t7.log" >&2
    fail "T7 dump-core did not produce Core IR"
fi
assert_not_contains "$TMPDIR_TEST/t7.core" '(fun "userAutoFn_' "T7 must not seed cross-module opaque Secret for UserAuto"
assert_contains "$TMPDIR_TEST/t7.core" '(fun "builtinSendFn_' "T7 must seed Secret for builtin-transparent Send"
echo "PASS [T7: cross-module pub opaque data encapsulation]"

# ---------------------------------------------------------------------------
# T8: Auto-only constraint with !MyAuto Int and unsatisfiable Send (Cell a)
# ---------------------------------------------------------------------------
cat <<'EOF' > "$TMPDIR_TEST/t8_auto_only.sdr"
auto concept NoIntAuto a {}
instance !NoIntAuto Int {}

verified def (NoIntAuto a) => autoOnly(x: a): Int
    ensures r -> r > 0
= 1

verified def (Send (Cell a)) => impossibleCell(c: Cell a): Int
    ensures r -> r > 0
= 1

def main(): Int = 0
EOF
dump_keep_core "$TMPDIR_TEST/t8_auto_only.sdr" "$TMPDIR_TEST/t8_auto_only.core"
assert_contains "$TMPDIR_TEST/t8_auto_only.core" '(fun "autoOnly_Bool"' "T8 must seed autoOnly_Bool when !NoIntAuto Int"
assert_not_contains "$TMPDIR_TEST/t8_auto_only.core" '(fun "autoOnly_Int"' "T8 must not seed autoOnly_Int"
assert_not_contains "$TMPDIR_TEST/t8_auto_only.core" '(fun "impossibleCell_' "T8 must not seed unsatisfiable Send (Cell a)"
echo "PASS [T8: auto-only fallback & unsatisfiable Send (Cell a)]"

# ---------------------------------------------------------------------------
# T10a & T10b: Deep diamond DAG (linear) + regular/non-regular recursion
# ---------------------------------------------------------------------------
{
    echo "data D0Ok { x: Int }"
    echo "data D0Bad { x: Cell Int }"
    i=1
    while [ "$i" -le 24 ]; do
        prev=$((i - 1))
        echo "data D${i}Ok { l: D${prev}Ok, r: D${prev}Ok }"
        echo "data D${i}Bad { l: D${prev}Bad, r: D${prev}Bad }"
        i=$((i + 1))
    done
    cat <<'EOF'
data Tree a { Leaf(a), Node(Tree a, Tree a) }
data Nested a { NLeaf(a), NWrap(Nested (a, a)) }

concept TagOk a { def tok(x: a): Int }
instance TagOk D24Ok { def tok(x: D24Ok): Int = 1 }
concept TagBad a { def tbad(x: a): Int }
instance TagBad D24Bad { def tbad(x: D24Bad): Int = 1 }
concept TagTreeOk a { def tto(x: a): Int }
instance TagTreeOk (Tree Int) { def tto(x: Tree Int): Int = 1 }
concept TagTreeBad a { def ttb(x: a): Int }
instance TagTreeBad (Tree (Cell Int)) { def ttb(x: Tree (Cell Int)): Int = 1 }
concept TagNested a { def tn(x: a): Int }
instance TagNested (Nested Int) { def tn(x: Nested Int): Int = 1 }

verified def (TagOk a, Send a) => dagOk(x: a): Int = tok(x)
verified def (TagBad a, Send a) => dagBad(x: a): Int = tbad(x)
verified def (TagTreeOk a, Send a) => treeOk(x: a): Int = tto(x)
verified def (TagTreeBad a, Send a) => treeBad(x: a): Int = ttb(x)
verified def (TagNested a, Send a) => nestedFn(x: a): Int = tn(x)

def main(): Int = 0
EOF
} > "$TMPDIR_TEST/t10_dag_rec.sdr"
dump_keep_core "$TMPDIR_TEST/t10_dag_rec.sdr" "$TMPDIR_TEST/t10_dag_rec.core"
assert_contains "$TMPDIR_TEST/t10_dag_rec.core" '(fun "dagOk_D24Ok"' "T10a must seed D24Ok in linear time"
assert_not_contains "$TMPDIR_TEST/t10_dag_rec.core" '(fun "dagBad_D24Bad"' "T10a must reject D24Bad"
assert_contains "$TMPDIR_TEST/t10_dag_rec.core" '(fun "treeOk_$A$Tree$B$Int$E"' "T10b must coinductively accept Tree Int"
assert_not_contains "$TMPDIR_TEST/t10_dag_rec.core" '(fun "treeBad_$A$Tree$B$$A$Cell$B$Int$E$E"' "T10b must reject Tree (Cell Int)"
assert_not_contains "$TMPDIR_TEST/t10_dag_rec.core" '(fun "nestedFn_$A$Nested$B$Int$E"' "T10b must fail closed on non-regular Nested Int"
echo "PASS [T10a/T10b: diamond DAG sharing + regular/non-regular recursion]"

# ---------------------------------------------------------------------------
# T11: User-defined shadowing of Cell & Send in a user module
# ---------------------------------------------------------------------------
mkdir -p "$TMPDIR_TEST/t11_pkg/src"
cat <<'EOF' > "$TMPDIR_TEST/t11_pkg/sidra.toml"
name = "t11_pkg"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat <<'EOF' > "$TMPDIR_TEST/t11_pkg/src/shadow.sdr"
pub data Cell { v: Int }
pub auto concept Send a {}
pub data Blocked { v: Bool }
instance !Send Blocked {}
EOF
cat <<'EOF' > "$TMPDIR_TEST/t11_pkg/src/main.sdr"
use shadow

concept TagUserCell a { def tuc(x: a): Int }
instance TagUserCell shadow.Cell { def tuc(x: shadow.Cell): Int = x.v }

concept TagBlocked a { def tb(x: a): Int }
instance TagBlocked shadow.Blocked { def tb(x: shadow.Blocked): Int = 1 }

verified def (TagUserCell a, Send a) => preludeSendUserCell(x: a): Int = tuc(x)
verified def (TagBlocked a, shadow.Send a) => shadowSendBlocked(x: a): Int = tb(x)

def main(): Int = 0
EOF
rm -f "$TMPDIR_TEST/t11.core"
(cd "$TMPDIR_TEST/t11_pkg" && "$ABS_SIDRA_BIN" verify --dump-core "$TMPDIR_TEST/t11.core" --solver __sidra_no_solver__ >"$TMPDIR_TEST/t11.log" 2>&1 || true)
if [ ! -s "$TMPDIR_TEST/t11.core" ]; then
    cat "$TMPDIR_TEST/t11.log" >&2
    fail "T11 dump-core did not produce Core IR"
fi
assert_contains "$TMPDIR_TEST/t11.core" '(fun "preludeSendUserCell_' "T11 prelude Send must accept user-defined shadow.Cell"
assert_not_contains "$TMPDIR_TEST/t11.core" '(fun "shadowSendBlocked_' "T11 shadow.Send must reject !shadow.Send Blocked"
echo "PASS [T11: user-defined Cell and Send shadowing]"

# ---------------------------------------------------------------------------
# T12: Concurrency determinism (`SIDRA_JOBS=1` vs `SIDRA_JOBS=4`)
# ---------------------------------------------------------------------------
SIDRA_JOBS=1 dump_keep_core "$TMPDIR_TEST/t10_dag_rec.sdr" "$TMPDIR_TEST/t12_j1.core"
SIDRA_JOBS=4 dump_keep_core "$TMPDIR_TEST/t10_dag_rec.sdr" "$TMPDIR_TEST/t12_j4.core"
diff -u "$TMPDIR_TEST/t12_j1.core" "$TMPDIR_TEST/t12_j4.core" || fail "T12 SIDRA_JOBS=1 vs 4 mismatch"
echo "PASS [T12: SIDRA_JOBS=1 vs SIDRA_JOBS=4 determinism]"

# ---------------------------------------------------------------------------
# T13: Cross-mode consistency (`check` vs `repl` vs `verify`)
# ---------------------------------------------------------------------------
cat <<'EOF' > "$TMPDIR_TEST/t13_check_bad.sdr"
auto concept MyAuto a {}
concept Tag a { def tag(x: a): Int }
data Bad { v: Bool }
instance !MyAuto Bad {}
instance Tag Bad { def tag(x: Bad): Int = 42 }
def (Tag a, MyAuto a) => checkPos(x: a): Int = tag(x)
def main(): Int = checkPos(Bad { v: true })
EOF
if "$ABS_SIDRA_BIN" check --no-cache "$TMPDIR_TEST/t13_check_bad.sdr" >"$TMPDIR_TEST/t13_check.out" 2>&1; then
    fail "T13 sidra check must reject checkPos(Bad)"
fi
assert_contains "$TMPDIR_TEST/t13_check.out" "MyAuto" "T13 sidra check diagnostic must mention MyAuto"

cat <<'EOF' > "$TMPDIR_TEST/t13_repl.in"
auto concept MyAuto a {}
concept Tag a { def tag(x: a): Int }
data Bad { v: Bool }
data Good { v: Bool }
instance !MyAuto Bad {}
instance Tag Bad { def tag(x: Bad): Int = 42 }
instance Tag Good { def tag(x: Good): Int = 7 }
def (Tag a, MyAuto a) => mk(): (a -> Int) = (x) -> tag(x)
let f = mk()
f(Good { v: true })
f(Bad { v: true })
:quit
EOF
"$ABS_SIDRA_BIN" repl --no-project < "$TMPDIR_TEST/t13_repl.in" >"$TMPDIR_TEST/t13_repl.out" 2>&1
assert_contains "$TMPDIR_TEST/t13_repl.out" "=> 7 : Int" "T13 REPL must evaluate valid Good specialization"
assert_contains "$TMPDIR_TEST/t13_repl.out" "unsatisfied constraint 'MyAuto' for (Bad)" "T13 REPL must report explicit MyAuto constraint rejection for Bad"
assert_not_contains "$TMPDIR_TEST/t13_repl.out" "=> 42 : Int" "T13 REPL must not specialize closure for !MyAuto Bad"
assert_not_contains "$TMPDIR_TEST/t13_repl.out" "unknown function in interpreter" "T13 REPL must not fall back to unspecialized closure"

# T13b: REPL negative auto constraint with available `Tag Void` (must NOT fall back to Void closure)
# plus interleaved valid/rejected/valid calls & unrelated same-signature closure under SIDRA_JOBS=1 and 4.
cat <<'EOF' > "$TMPDIR_TEST/t13_void_fallback.in"
auto concept P a {}
instance !P Int {}
concept Tag a { def tag(x: a): Int }
instance Tag Int { def tag(x: Int): Int = 42 }
instance Tag Void { def tag(x: Void): Int = 98 }
instance Tag Bool { def tag(x: Bool): Int = 7 }
def (Tag a, P a) => mk(): (a -> Int) = (x) -> tag(x)
let f = mk()
def appInt(h: Int -> Int): Int = h(1)
f(true)
f(1)
f(false)
appInt((x: Int) -> x + 1)
:quit
EOF
for jobs in 1 4; do
    SIDRA_JOBS="$jobs" "$ABS_SIDRA_BIN" repl --no-project < "$TMPDIR_TEST/t13_void_fallback.in" >"$TMPDIR_TEST/t13_void_j${jobs}.out" 2>&1
    assert_contains "$TMPDIR_TEST/t13_void_j${jobs}.out" "unsatisfied constraint 'P' for (Int)" "T13b (jobs=$jobs) must report explicit P Int rejection"
    assert_not_contains "$TMPDIR_TEST/t13_void_j${jobs}.out" "=> 42 : Int" "T13b (jobs=$jobs) must not return Tag Int (42)"
    assert_not_contains "$TMPDIR_TEST/t13_void_j${jobs}.out" "=> 98 : Int" "T13b (jobs=$jobs) must not fall back to Tag Void (98)"
    assert_not_contains "$TMPDIR_TEST/t13_void_j${jobs}.out" "unknown function in interpreter" "T13b (jobs=$jobs) must not fall back to unspecialized closure"
    assert_contains "$TMPDIR_TEST/t13_void_j${jobs}.out" "=> 2 : Int" "T13b (jobs=$jobs) unrelated (Int)->Int closure must still evaluate cleanly"
    ok_count=$(grep -c -F "=> 7 : Int" "$TMPDIR_TEST/t13_void_j${jobs}.out" || true)
    if [ "$ok_count" -ne 2 ]; then
        cat "$TMPDIR_TEST/t13_void_j${jobs}.out" >&2
        fail "T13b (jobs=$jobs) expected 2 valid Bool calls returning 7, got $ok_count"
    fi
done
echo "PASS [T13: cross-mode consistency across check, keep-Core, verify, and repl (incl. Void fallback guard)]"

echo "All mono negative auto-concept SSOT tests passed!"

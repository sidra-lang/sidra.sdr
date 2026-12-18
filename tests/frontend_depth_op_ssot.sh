#!/bin/sh
# Regression tests for frontend constraint-depth decoupling (S-1),
# operator-concept SSOT (`ast.{binOpConceptMethod,binOpConceptConstraint,unOpConceptMethod,unOpConceptConstraint}`),
# and shared lexical bound-map helpers (`ast.{boundMapPush,boundMapPop,boundMapIsBound}`).
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
EXE_EXT="${EXE_EXT:-}"
PYTHON_BIN="${PYTHON:-python3}"

case "$SIDRA_BIN" in
    /*) ABS_SIDRA_BIN="$SIDRA_BIN" ;;
    *) ABS_SIDRA_BIN="$(pwd)/$SIDRA_BIN" ;;
esac
case "$SIDRA_RUNTIME" in
    /*) ABS_SIDRA_RUNTIME="$SIDRA_RUNTIME" ;;
    *) ABS_SIDRA_RUNTIME="$(pwd)/$SIDRA_RUNTIME" ;;
esac
REPO_ROOT="$(pwd)"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_frontend_depth_op.XXXXXX")"
if [ "${IS_WIN:-0}" = "1" ] && command -v cygpath >/dev/null 2>&1; then
    TMP_DIR="$(cygpath -m "$TMP_DIR")"
fi
trap 'rm -rf "$TMP_DIR"' EXIT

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

# ---------------------------------------------------------------------------
# T1: S-1 Core Decoupling — outer `constraintDepth = 20` + inner `instAutoDepth = 16`
#     inside `spawn` (`$OpaqueCap:Send`), combined sum 36 > 32:
#     - Pure chain accepts across check / -e / native run / jobs=1 vs 4 / decl order
#     - Impure leaf (non-Send Cell Int global) rejects with Send/Cell diagnostic (NOT false recursion limit)
#     - Explicit negative `instance !Send BadLeaf` rejects with negative instance diagnostic
# ---------------------------------------------------------------------------
"$PYTHON_BIN" - "$TMP_DIR" <<'PY'
import sys
from pathlib import Path

d = Path(sys.argv[1])

def make_s1_program(c_depth: int, d_depth: int, leaf_mode: str, reverse_order: bool = False) -> str:
    lines = [
        "use std.conc.{spawn, await}",
        "use std.str.intToStr",
        "pub data Box a { v: a }",
    ]
    if leaf_mode == "impure_cell":
        lines.append("def badCell: Cell Int = cell 99")
    elif leaf_mode == "neg_send":
        lines.append("pub data BadLeaf { tag: Int }")
        lines.append("instance !Send BadLeaf {}")
        lines.append("def badLeafVal: BadLeaf = BadLeaf { tag: 7 }")

    c_decls = [f"pub concept C{i} a {{ def c{i}(x: a): Int }}" for i in range(c_depth + 1)]
    d_decls = [f"pub concept D{i} a {{ def d{i}(x: a): Int }}" for i in range(d_depth + 1)]
    c_insts = [
        f"instance (C{i+1} a) => C{i} a {{ def c{i}(x: a): Int = c{i+1}(x) + 1 }}"
        for i in range(c_depth)
    ]
    bridge_inst = f"instance (D0 a) => C{c_depth} (Box a) {{ def c{c_depth}(b: Box a): Int = d0(b.v) }}"
    d_insts = [
        f"instance (D{i+1} a) => D{i} a {{ def d{i}(x: a): Int = d{i+1}(x) + 1 }}"
        for i in range(d_depth)
    ]
    if leaf_mode == "pure":
        leaf_inst = f"instance D{d_depth} Int {{ def d{d_depth}(x: Int): Int = x }}"
    elif leaf_mode == "impure_cell":
        leaf_inst = f"instance D{d_depth} Int {{ def d{d_depth}(x: Int): Int = x + @badCell }}"
    elif leaf_mode == "neg_send":
        leaf_inst = f"instance D{d_depth} Int {{ def d{d_depth}(x: Int): Int = x + badLeafVal.tag }}"
    else:
        raise ValueError(leaf_mode)

    if reverse_order:
        c_decls = list(reversed(c_decls))
        d_decls = list(reversed(d_decls))
        c_insts = list(reversed(c_insts))
        d_insts = list(reversed(d_insts))
        blocks = [d_decls, c_decls, [leaf_inst], d_insts, [bridge_inst], c_insts]
    else:
        blocks = [c_decls, d_decls, c_insts, [bridge_inst], d_insts, [leaf_inst]]

    for blk in blocks:
        lines.extend(blk)

    lines.extend([
        f"pub def (C{c_depth} (Box a), Send a) => runInSpawn(b: Box a): Int = await(spawn(() -> c0(b)))",
        "def main(): Void = printLn(intToStr(runInSpawn(Box { v: 6 })))",
    ])
    return "\n".join(lines) + "\n"

# T1a/T1c: pure 20 + 16 = 36 > 32 in both declaration/instance orders
(d / "t1_pure_ord0.sdr").write_text(make_s1_program(20, 15, "pure", False), encoding="utf-8")
(d / "t1_pure_ord1.sdr").write_text(make_s1_program(20, 15, "pure", True), encoding="utf-8")
# T1b: impure Cell Int leaf at depth 20 + 16
(d / "t1_impure_ord0.sdr").write_text(make_s1_program(20, 15, "impure_cell", False), encoding="utf-8")
(d / "t1_impure_ord1.sdr").write_text(make_s1_program(20, 15, "impure_cell", True), encoding="utf-8")
# T1e: explicit negative `!Send BadLeaf` at depth 20 + 16
(d / "t1_negsend_ord0.sdr").write_text(make_s1_program(20, 15, "neg_send", False), encoding="utf-8")
(d / "t1_negsend_ord1.sdr").write_text(make_s1_program(20, 15, "neg_send", True), encoding="utf-8")
# T2a: true outer constraintDepth > 32 (34 levels) must still reject
(d / "t2_outer_overflow.sdr").write_text(make_s1_program(34, 1, "pure", False), encoding="utf-8")
# T2b: true inner instAutoDepth > 32 (34 levels) must still reject
(d / "t2_inner_overflow.sdr").write_text(make_s1_program(2, 34, "pure", False), encoding="utf-8")
PY

for ord in ord0 ord1; do
    for jobs in 1 4; do
        if ! SIDRA_JOBS="$jobs" "$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/t1_pure_${ord}.sdr" >"$TMP_DIR/t1_pure_${ord}_j${jobs}.log" 2>&1; then
            cat "$TMP_DIR/t1_pure_${ord}_j${jobs}.log" >&2
            fail "T1 pure ($ord, jobs=$jobs) should pass with decoupled constraintDepth=20 + instAutoDepth=16"
        fi
        if ! SIDRA_JOBS="$jobs" "$ABS_SIDRA_BIN" --no-project --no-cache -e -o "$TMP_DIR/t1_pure_${ord}_j${jobs}.ll" "$TMP_DIR/t1_pure_${ord}.sdr" >"$TMP_DIR/t1_pure_e_${ord}_j${jobs}.log" 2>&1; then
            cat "$TMP_DIR/t1_pure_e_${ord}_j${jobs}.log" >&2
            fail "T1 pure -e ($ord, jobs=$jobs) should succeed"
        fi
    done
done
"$ABS_SIDRA_BIN" --no-project --no-cache --runtime "$ABS_SIDRA_RUNTIME" -o "$TMP_DIR/t1_pure_bin$EXE_EXT" "$TMP_DIR/t1_pure_ord0.sdr"
T1_OUT="$("$TMP_DIR/t1_pure_bin$EXE_EXT" | tr -d '\r')"
if [ "$T1_OUT" != "41" ]; then
    fail "T1 pure runtime output expected 41 (6 + 20 + 15), got '$T1_OUT'"
fi

for ord in ord0 ord1; do
    for jobs in 1 4; do
        if SIDRA_JOBS="$jobs" "$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/t1_impure_${ord}.sdr" >"$TMP_DIR/t1_impure_${ord}_j${jobs}.log" 2>&1; then
            fail "T1 impure Cell Int ($ord, jobs=$jobs) must reject"
        fi
        assert_contains "$TMP_DIR/t1_impure_${ord}_j${jobs}.log" "Send" "T1 impure ($ord, jobs=$jobs) must report Send error"
        assert_not_contains "$TMP_DIR/t1_impure_${ord}_j${jobs}.log" "exceeded recursion limit" "T1 impure ($ord, jobs=$jobs) must NOT report false recursion limit"

        if SIDRA_JOBS="$jobs" "$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/t1_negsend_${ord}.sdr" >"$TMP_DIR/t1_negsend_${ord}_j${jobs}.log" 2>&1; then
            fail "T1 !Send BadLeaf ($ord, jobs=$jobs) must reject"
        fi
        assert_contains "$TMP_DIR/t1_negsend_${ord}_j${jobs}.log" "Send" "T1 !Send BadLeaf ($ord, jobs=$jobs) must report Send error"
        assert_not_contains "$TMP_DIR/t1_negsend_${ord}_j${jobs}.log" "exceeded recursion limit" "T1 !Send BadLeaf ($ord, jobs=$jobs) must NOT report false recursion limit"
    done
done
echo "PASS [T1: S-1 decoupled constraintDepth=20 + instAutoDepth=16 (pure/impure/!Send, ord0/ord1, jobs=1/4)]"

# ---------------------------------------------------------------------------
# T2: True >32 guards preserved + deep nominal chain & 22-level diamond DAG via global cap
# ---------------------------------------------------------------------------
if "$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/t2_outer_overflow.sdr" >"$TMP_DIR/t2_outer.log" 2>&1; then
    fail "T2a outer constraintDepth=34 must still reject"
fi
assert_contains "$TMP_DIR/t2_outer.log" "exceeded recursion limit" "T2a outer constraintDepth=34 must report recursion limit"

if "$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/t2_inner_overflow.sdr" >"$TMP_DIR/t2_inner.log" 2>&1; then
    fail "T2b inner instAutoDepth=34 must still reject"
fi
assert_contains "$TMP_DIR/t2_inner.log" "exceeded recursion limit" "T2b inner instAutoDepth=34 must report recursion limit"

# T2c/T2e: Deep 40-level nominal chain + 22-level diamond DAG checked through
# `dischargeConstraint(depth=25)` -> `emitInstanceGlobalCaps` -> `dischargeCapConstraint` -> `dischargeAutoConcept`
"$PYTHON_BIN" - "$TMP_DIR" <<'PY'
import sys
from pathlib import Path

d = Path(sys.argv[1])

def make_cap_dag_program(swap_fields: bool, bad_leaf: bool) -> str:
    lines = [
        "use std.conc.{spawn, await}",
        "use std.str.intToStr",
    ]
    if bad_leaf:
        lines.append("pub data Leaf { bad: Cell Int }")
        lines.append("def mkLeaf(): Leaf = Leaf { bad: cell 1 }")
    else:
        lines.append("pub data Leaf { ok: Int }")
        lines.append("def mkLeaf(): Leaf = Leaf { ok: 1 }")

    lines.append("pub data Dag0 { a: Leaf, b: Leaf }")
    for i in range(1, 23):
        if swap_fields:
            lines.append(f"pub data Dag{i} {{ r: Dag{i-1}, l: Dag{i-1} }}")
        else:
            lines.append(f"pub data Dag{i} {{ l: Dag{i-1}, r: Dag{i-1} }}")

    lines.append("pub data Nom0 { d: Dag22 }")
    for i in range(1, 41):
        lines.append(f"pub data Nom{i} {{ inner: Nom{i-1} }}")

    lines.append("def gDeep: Option Nom40 = None")
    for i in range(26):
        lines.append(f"pub concept K{i} a {{ def k{i}(x: a): Int }}")
    for i in range(25):
        lines.append(f"instance (K{i+1} a) => K{i} a {{ def k{i}(x: a): Int = k{i+1}(x) }}")
    lines.append("instance K25 Int { def k25(x: Int): Int = match gDeep { Some(_) -> x + 1, None -> x } }")
    lines.append("def main(): Void = printLn(intToStr(await(spawn(() -> k0(42)))))")
    return "\n".join(lines) + "\n"

(d / "t2_cap_dag_ok0.sdr").write_text(make_cap_dag_program(False, False), encoding="utf-8")
(d / "t2_cap_dag_ok1.sdr").write_text(make_cap_dag_program(True, False), encoding="utf-8")
(d / "t2_cap_dag_bad.sdr").write_text(make_cap_dag_program(False, True), encoding="utf-8")
PY

for name in t2_cap_dag_ok0 t2_cap_dag_ok1; do
    if ! "$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/${name}.sdr" >"$TMP_DIR/${name}.log" 2>&1; then
        cat "$TMP_DIR/${name}.log" >&2
        fail "T2c/T2e ($name) deep 40-level nominal + 22-level diamond DAG via global cap at depth=25 must pass linearly"
    fi
done
if "$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/t2_cap_dag_bad.sdr" >"$TMP_DIR/t2_cap_dag_bad.log" 2>&1; then
    fail "T2c/T2e (bad leaf) must reject non-Send Cell Int through 40-level nominal + 22-level diamond DAG"
fi
assert_contains "$TMP_DIR/t2_cap_dag_bad.log" "Send" "T2c/T2e (bad leaf) must report Send error"
assert_not_contains "$TMP_DIR/t2_cap_dag_bad.log" "exceeded recursion limit" "T2c/T2e (bad leaf) must NOT report false recursion limit"
echo "PASS [T2: >32 guards preserved + deep 40-level nominal & 22-level diamond DAG global cap linear & sound]"

# ---------------------------------------------------------------------------
# T3: Cross-module `.sdri` cache consistency (cold vs warm, jobs=1 vs 4) for S-1
# ---------------------------------------------------------------------------
mkdir -p "$TMP_DIR/sdri_proj/src"
cat <<'EOF' > "$TMP_DIR/sdri_proj/sidra.toml"
name = "sdri_s1_proj"
version = "0.1.0"
EOF
"$PYTHON_BIN" - "$TMP_DIR/sdri_proj/src" <<'PY'
import sys
from pathlib import Path

src = Path(sys.argv[1])
lib_lines = [
    "pub data Box a { v: a }",
]
for i in range(21):
    lib_lines.append(f"pub concept C{i} a {{ def c{i}(x: a): Int }}")
for i in range(16):
    lib_lines.append(f"pub concept D{i} a {{ def d{i}(x: a): Int }}")
for i in range(20):
    lib_lines.append(f"instance (C{i+1} a) => C{i} a {{ def c{i}(x: a): Int = c{i+1}(x) + 1 }}")
lib_lines.append("instance (D0 a) => C20 (Box a) { def c20(b: Box a): Int = d0(b.v) }")
for i in range(15):
    lib_lines.append(f"instance (D{i+1} a) => D{i} a {{ def d{i}(x: a): Int = d{i+1}(x) + 1 }}")
lib_lines.append("instance D15 Int { def d15(x: Int): Int = x }")
(src / "chain.sdr").write_text("\n".join(lib_lines) + "\n", encoding="utf-8")

main_lines = [
    "use std.conc.{spawn, await}",
    "use std.str.intToStr",
    "use chain.{Box, C0, C20, c0}",
    "pub def (C20 (Box a), Send a) => runInSpawn(b: Box a): Int = await(spawn(() -> c0(b)))",
    "def main(): Void = printLn(intToStr(runInSpawn(Box { v: 10 })))",
]
(src / "main.sdr").write_text("\n".join(main_lines) + "\n", encoding="utf-8")
PY

for jobs in 1 4; do
    # Cold check (populates .sdri cache)
    (cd "$TMP_DIR/sdri_proj" && SIDRA_HOME="$TMP_DIR/sdri_home_j${jobs}" SIDRA_JOBS="$jobs" "$ABS_SIDRA_BIN" check >"$TMP_DIR/sdri_cold_j${jobs}.log" 2>&1) \
        || { cat "$TMP_DIR/sdri_cold_j${jobs}.log" >&2; fail "T3 cold .sdri check (jobs=$jobs) failed"; }
    # Warm check (hits .sdri cache)
    (cd "$TMP_DIR/sdri_proj" && SIDRA_HOME="$TMP_DIR/sdri_home_j${jobs}" SIDRA_JOBS="$jobs" "$ABS_SIDRA_BIN" check >"$TMP_DIR/sdri_warm_j${jobs}.log" 2>&1) \
        || { cat "$TMP_DIR/sdri_warm_j${jobs}.log" >&2; fail "T3 warm .sdri check (jobs=$jobs) failed"; }
done
echo "PASS [T3: cross-module .sdri cache cold/warm & SIDRA_JOBS=1/4 consistency]"

# ---------------------------------------------------------------------------
# T4: Direct compiler-module unit test for `ast` operator-concept SSOT & `boundMap*`
# ---------------------------------------------------------------------------
mkdir -p "$TMP_DIR/ast_unit"
cat <<'EOF' > "$TMP_DIR/ast_unit/test_ast_ssot.sdr"
use std.option.{Option, Some, None}
use std.map.{Map, mapNew}
use std.str.intToStr
use ast.{
    Type, TyCon, ConstraintSpec,
    BinOp, OpAdd, OpSub, OpMul, OpDiv, OpRem, OpAnd, OpOr,
    OpBitAnd, OpBitOr, OpBitXor, OpShl, OpShr, OpUshr,
    OpEq, OpNe, OpLt, OpLe, OpGt, OpGe,
    UnOp, UnNot, UnNeg, UnBitNot,
    binOpConceptMethod, binOpConceptConstraint,
    unOpConceptMethod, unOpConceptConstraint,
    boundMapPush, boundMapPop, boundMapIsBound
}

def checkBin(op: BinOp, expCn: String, expM: String, expArity: Int): Bool = {
    let lTy = TyCon("L");
    let rTy = TyCon("R");
    let resTy = TyCon("Res");
    let mOk = match binOpConceptMethod(op) {
        Some((cn, m)) -> cn == expCn && m == expM,
        None -> expArity == 0,
    };
    let cOk = match binOpConceptConstraint(op, lTy, rTy, resTy) {
        Some((spec, m)) -> {
            let arityOk = match spec.typeArgs {
                Cons(TyCon("L"), Cons(TyCon("R"), Cons(TyCon("Res"), Nil))) -> expArity == 3,
                Cons(TyCon("L"), Nil) -> expArity == 1,
                _ -> false,
            };
            spec.conceptName == expCn && m == expM && arityOk
        },
        None -> expArity == 0,
    };
    mOk && cOk
}

def checkUn(op: UnOp, expCn: String, expM: String, expArity: Int): Bool = {
    let eTy = TyCon("E");
    let mOk = match unOpConceptMethod(op) {
        Some((cn, m)) -> cn == expCn && m == expM,
        None -> expArity == 0,
    };
    let cOk = match unOpConceptConstraint(op, eTy) {
        Some((spec, m)) -> {
            let arityOk = match spec.typeArgs {
                Cons(TyCon("E"), Nil) -> expArity == 1,
                _ -> false,
            };
            spec.conceptName == expCn && m == expM && arityOk
        },
        None -> expArity == 0,
    };
    mOk && cOk
}

def testBoundMap(): Bool = {
    let b: Map String Int = mapNew();
    let ok0 = !boundMapIsBound(b, "x") && !boundMapIsBound(b, "y");
    // Extra pop on unbound key clamps cleanly at 0
    boundMapPop(b, "x");
    let ok1 = !boundMapIsBound(b, "x");
    boundMapPush(b, "x");
    let ok2 = boundMapIsBound(b, "x") && !boundMapIsBound(b, "y");
    boundMapPush(b, "x");
    boundMapPush(b, "y");
    let ok3 = boundMapIsBound(b, "x") && boundMapIsBound(b, "y");
    boundMapPop(b, "x");
    let ok4 = boundMapIsBound(b, "x") && boundMapIsBound(b, "y");
    boundMapPop(b, "x");
    let ok5 = !boundMapIsBound(b, "x") && boundMapIsBound(b, "y");
    // Extra pop does not go negative
    boundMapPop(b, "x");
    boundMapPush(b, "x");
    let ok6 = boundMapIsBound(b, "x") && boundMapIsBound(b, "y");
    boundMapPop(b, "x");
    boundMapPop(b, "y");
    let ok7 = !boundMapIsBound(b, "x") && !boundMapIsBound(b, "y");
    ok0 && ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7
}

def main(): Void = {
    let opsOk =
        checkBin(OpAdd, "Add", "$op$plus", 3)
        && checkBin(OpSub, "Sub", "$op$minus", 3)
        && checkBin(OpMul, "Mul", "$op$star", 3)
        && checkBin(OpDiv, "Div", "$op$slash", 3)
        && checkBin(OpRem, "Rem", "$op$rem", 1)
        && checkBin(OpBitAnd, "BitAnd", "$op$amp", 1)
        && checkBin(OpBitOr, "BitOr", "$op$bar", 1)
        && checkBin(OpBitXor, "BitXor", "$op$caret", 1)
        && checkBin(OpShl, "Shl", "$op$lt_lt", 1)
        && checkBin(OpShr, "Shr", "$op$gt_gt", 1)
        && checkBin(OpUshr, "Ushr", "$op$gt_gt_gt", 1)
        && checkBin(OpEq, "Eq", "$op$eq_eq", 1)
        && checkBin(OpNe, "Eq", "$op$eq_eq", 1)
        && checkBin(OpLt, "Ord", "compare", 1)
        && checkBin(OpLe, "Ord", "compare", 1)
        && checkBin(OpGt, "Ord", "compare", 1)
        && checkBin(OpGe, "Ord", "compare", 1)
        && checkBin(OpAnd, "", "", 0)
        && checkBin(OpOr, "", "", 0)
        && checkUn(UnNeg, "Neg", "neg", 1)
        && checkUn(UnBitNot, "BitNot", "$op$tilde", 1)
        && checkUn(UnNot, "", "", 0);
    let bOk = testBoundMap();
    printLn((if (opsOk) "ops-ok" else "ops-bad") + "|" + (if (bOk) "bound-ok" else "bound-bad"))
}
EOF

"$ABS_SIDRA_BIN" build --dev --no-cache --runtime "$ABS_SIDRA_RUNTIME" \
    -o "$TMP_DIR/test_ast_ssot$EXE_EXT" "$TMP_DIR/ast_unit/test_ast_ssot.sdr"
T4_OUT="$("$TMP_DIR/test_ast_ssot$EXE_EXT" | tr -d '\r')"
if [ "$T4_OUT" != "ops-ok|bound-ok" ]; then
    fail "T4 ast SSOT unit test expected 'ops-ok|bound-ok', got '$T4_OUT'"
fi
echo "PASS [T4: direct ast SSOT unit test (all 19 BinOp + 3 UnOp + boundMapPush/Pop/IsBound)]"

# ---------------------------------------------------------------------------
# T5: End-to-end operator SSOT parity across `core/mono` (native), `infer` (purity/contracts),
#     `verify` (when Z3 available), `repl` (abstract eval + exec), and user shadowing
# ---------------------------------------------------------------------------
cat <<'EOF' > "$TMP_DIR/t5_ops_pure.sdr"
use std.str.intToStr

pub data Num { n: Int }

instance Add Num Num Num { def (+)(a: Num, b: Num): Num = Num { n: a.n + b.n } }
instance Sub Num Num Num { def (-)(a: Num, b: Num): Num = Num { n: a.n - b.n } }
instance Mul Num Num Num { def (*)(a: Num, b: Num): Num = Num { n: a.n * b.n } }
instance Div Num Num Num { def (/)(a: Num, b: Num): Num = Num { n: a.n / b.n } }
instance Rem Num { def (%)(a: Num, b: Num): Num = Num { n: a.n % b.n } }
instance BitAnd Num { def (&)(a: Num, b: Num): Num = Num { n: a.n & b.n } }
instance BitOr Num { def (|)(a: Num, b: Num): Num = Num { n: a.n | b.n } }
instance BitXor Num { def (^)(a: Num, b: Num): Num = Num { n: a.n ^ b.n } }
instance Shl Num { def (<<)(a: Num, k: Int): Num = Num { n: a.n << k } }
instance Shr Num { def (>>)(a: Num, k: Int): Num = Num { n: a.n >> k } }
instance Ushr Num { def (>>>)(a: Num, k: Int): Num = Num { n: a.n >>> k } }
instance Eq Num { def (==)(a: Num, b: Num): Bool = a.n == b.n }
instance Ord Num { def compare(a: Num, b: Num): Int = if (a.n < b.n) -1 else if (a.n > b.n) 1 else 0 }
instance Neg Num { def neg(a: Num): Num = Num { n: -a.n } }
instance BitNot Num { def (~)(a: Num): Num = Num { n: ~a.n } }

// Shadow local variable names matching operator method names (`neg`, `compare`) inside lexical scopes
def shadowCheck(x: Num): Int = {
    let neg = 100;
    let compare = 200;
    let y = -x;
    let z = ~x;
    neg + compare + y.n + z.n + (if (x != y && y < x && y <= x && x > y && x >= y) 1 else 0)
}

verified def pureOpContract(x: Int): Int
    requires x >= 0 && x < 1000
    ensures r -> r == x + 1
= {
    let a = Num { n: x };
    let b = Num { n: 1 };
    let c = a + b;
    c.n
}

def main(): Void = {
    let a = Num { n: 12 };
    let b = Num { n: 5 };
    let s1 = (a + b).n + (a - b).n + (a * b).n + (a / b).n + (a % b).n;
    let s2 = (a & b).n + (a | b).n + (a ^ b).n + (b << 2).n + (a >> 1).n + (a >>> 1).n;
    let s3 = shadowCheck(Num { n: 3 });
    let s4 = pureOpContract(9);
    let b1 = if ((a == a) && (a != b) && (b < a) && (b <= a) && (a > b) && (a >= b) && !(a == b)) 1 else 0;
    printLn(intToStr(s1) + "|" + intToStr(s2) + "|" + intToStr(s3) + "|" + intToStr(s4) + "|" + intToStr(b1))
}
EOF

"$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/t5_ops_pure.sdr"
"$ABS_SIDRA_BIN" --no-project --no-cache --runtime "$ABS_SIDRA_RUNTIME" -o "$TMP_DIR/t5_ops_pure$EXE_EXT" "$TMP_DIR/t5_ops_pure.sdr"
T5_OUT="$("$TMP_DIR/t5_ops_pure$EXE_EXT" | tr -d '\r')"
# s1 = 17 + 7 + 60 + 2 + 2 = 88
# s2 = 4 + 13 + 9 + 20 + 6 + 6 = 58
# s3 = 100 + 200 + (-3) + (-4) + 1 = 294
# s4 = 10
# b1 = 1
if [ "$T5_OUT" != "88|58|294|10|1" ]; then
    fail "T5 native operator SSOT output expected '88|58|294|10|1', got '$T5_OUT'"
fi

# Verify mode parity (`--dump-core` always; full Z3 proof when available)
"$ABS_SIDRA_BIN" verify --no-project --dump-core "$TMP_DIR/t5_ops.core" --solver __sidra_no_solver__ "$TMP_DIR/t5_ops_pure.sdr" >"$TMP_DIR/t5_dump.log" 2>&1 || true
if [ ! -s "$TMP_DIR/t5_ops.core" ]; then
    cat "$TMP_DIR/t5_dump.log" >&2
    fail "T5 verify --dump-core did not emit Core IR"
fi
if [ "$HAS_Z3" -eq 1 ]; then
    if ! "$ABS_SIDRA_BIN" verify --no-project "$TMP_DIR/t5_ops_pure.sdr" >"$TMP_DIR/t5_verify.log" 2>&1; then
        cat "$TMP_DIR/t5_verify.log" >&2
        fail "T5 sidra verify failed on pureOpContract"
    fi
fi

# T5b: Impure unary (`~`) and binary (`+`) operator inside contract specification MUST be rejected by `infer` purity check
cat <<'EOF' > "$TMP_DIR/t5_impure_bin_contract.sdr"
def counter: Cell Int = cell 0
pub data Dirty { v: Int }
instance Add Dirty Dirty Dirty {
    def (+)(a: Dirty, b: Dirty): Dirty = {
        counter <- @counter + 1;
        Dirty { v: a.v + b.v }
    }
}
def badSpec(x: Dirty): Int
    requires (x + x).v >= 0
= x.v
def main(): Void = ()
EOF
if "$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/t5_impure_bin_contract.sdr" >"$TMP_DIR/t5_impure_bin.log" 2>&1; then
    fail "T5b impure Add operator in requires must fail purity check"
fi
assert_contains "$TMP_DIR/t5_impure_bin.log" "Purity error" "T5b impure Add operator must emit Purity error"

cat <<'EOF' > "$TMP_DIR/t5_impure_un_contract.sdr"
def counter: Cell Int = cell 0
pub data Dirty { v: Int }
instance BitNot Dirty {
    def (~)(a: Dirty): Dirty = {
        counter <- @counter + 1;
        Dirty { v: ~a.v }
    }
}
def badSpec(x: Dirty): Int
    requires (~x).v <= 0
= x.v
def main(): Void = ()
EOF
if "$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/t5_impure_un_contract.sdr" >"$TMP_DIR/t5_impure_un.log" 2>&1; then
    fail "T5b impure BitNot operator in requires must fail purity check"
fi
assert_contains "$TMP_DIR/t5_impure_un.log" "Purity error" "T5b impure BitNot operator must emit Purity error"

# T5c: REPL parity via `ast.{binOpConceptConstraint, unOpConceptConstraint}`
cat <<'EOF' > "$TMP_DIR/t5_repl.in"
data Num { n: Int }
instance Add Num Num Num { def (+)(a: Num, b: Num): Num = Num { n: a.n + b.n } }
instance Neg Num { def neg(a: Num): Num = Num { n: -a.n } }
instance BitNot Num { def (~)(a: Num): Num = Num { n: ~a.n } }
instance Eq Num { def (==)(a: Num, b: Num): Bool = a.n == b.n }
instance Ord Num { def compare(a: Num, b: Num): Int = if (a.n < b.n) -1 else if (a.n > b.n) 1 else 0 }
let a = Num { n: 10 }
let b = Num { n: 3 }
(a + b).n
(-b).n
(~b).n
a != b && b < a
:quit
EOF
"$ABS_SIDRA_BIN" repl --no-project < "$TMP_DIR/t5_repl.in" >"$TMP_DIR/t5_repl.out" 2>&1
assert_contains "$TMP_DIR/t5_repl.out" "=> 13 : Int" "T5c REPL Add must evaluate to 13"
assert_contains "$TMP_DIR/t5_repl.out" "=> -3 : Int" "T5c REPL Neg must evaluate to -3"
assert_contains "$TMP_DIR/t5_repl.out" "=> -4 : Int" "T5c REPL BitNot must evaluate to -4"
assert_contains "$TMP_DIR/t5_repl.out" "=> true : Bool" "T5c REPL Eq/Ord must evaluate to true"
echo "PASS [T5: operator SSOT parity across core/mono, infer purity/contracts, verify, repl, and shadowing]"

# ---------------------------------------------------------------------------
# T6: Direct `infer.concepts.dischargeWantedFixedPoint` S-1 unit test with
#     pre-sealed `$OpaqueCap:Send` in `wcEnclosingCaps`:
#     outer `constraintDepth = 20` + inner `instAutoDepth = 16` (sum 36 > 32):
#     - pure leaf passes in forward & reverse instance registration order
#     - non-Send `Cell Int` global cap on D15 rejects with Send error (not recursion limit)
#     - true >32 inner instAutoDepth (D0..D34) still rejects with recursion limit
# ---------------------------------------------------------------------------
mkdir -p "$TMP_DIR/s1_unit"
cat <<'EOF' > "$TMP_DIR/s1_unit/test_s1_direct.sdr"
use std.result.{Result, Ok, Err}
use std.map.mapNew
use std.str.{intToStr, strContains}
use ast.{Type, TyCon, TyVar, TyComp, ConstraintSpec, emptySpan, mkOpaqueCapType}
use infer.unify.{InferCtx, InstanceInfo, initInferCtx, registerInstanceAppend, mkWantedWithCaps}
use infer.concepts.dischargeWantedFixedPoint

def buildS1Ctx(cDepth: Int, dDepth: Int, impureLeaf: Bool, reverseOrder: Bool): InferCtx = {
    let ctx = initInferCtx();
    let tvA = TyVar("a");
    let intTy = TyCon("Int");
    let cellIntTy = TyComp(TyCon("Cell"), intTy);

    let addC = (i: Int) -> registerInstanceAppend(ctx, InstanceInfo {
        conceptName: "C" + intToStr(i),
        typeParams: ["a"],
        constraints: [ConstraintSpec { conceptName: "C" + intToStr(i + 1), typeArgs: [tvA] }],
        targetTypes: [tvA],
        methodImpls: mapNew(),
        isNegative: false,
        instGlobalDeps: Nil,
        instExtraGlobalCaps: Nil,
        instHasLocalImpl: false,
    });
    let addBridge = () -> registerInstanceAppend(ctx, InstanceInfo {
        conceptName: "C" + intToStr(cDepth),
        typeParams: ["a"],
        constraints: [ConstraintSpec { conceptName: "D0", typeArgs: [tvA] }],
        targetTypes: [tvA],
        methodImpls: mapNew(),
        isNegative: false,
        instGlobalDeps: Nil,
        instExtraGlobalCaps: Nil,
        instHasLocalImpl: false,
    });
    let addD = (i: Int) -> registerInstanceAppend(ctx, InstanceInfo {
        conceptName: "D" + intToStr(i),
        typeParams: ["a"],
        constraints: [ConstraintSpec { conceptName: "D" + intToStr(i + 1), typeArgs: [tvA] }],
        targetTypes: [tvA],
        methodImpls: mapNew(),
        isNegative: false,
        instGlobalDeps: Nil,
        instExtraGlobalCaps: Nil,
        instHasLocalImpl: false,
    });
    let addLeaf = () -> registerInstanceAppend(ctx, InstanceInfo {
        conceptName: "D" + intToStr(dDepth),
        typeParams: Nil,
        constraints: Nil,
        targetTypes: [intTy],
        methodImpls: mapNew(),
        isNegative: false,
        instGlobalDeps: Nil,
        instExtraGlobalCaps: if (impureLeaf) [("badCell", cellIntTy)] else Nil,
        instHasLocalImpl: false,
    });

    if (reverseOrder) {
        addLeaf();
        let di = cell (dDepth - 1);
        while (@di >= 0) { addD(@di); di <- @di - 1 };
        addBridge();
        let ci = cell (cDepth - 1);
        while (@ci >= 0) { addC(@ci); ci <- @ci - 1 }
    } else {
        let ci = cell 0;
        while (@ci < cDepth) { addC(@ci); ci <- @ci + 1 };
        addBridge();
        let di = cell 0;
        while (@di < dDepth) { addD(@di); di <- @di + 1 };
        addLeaf()
    };
    ctx
}

def runCase(cDepth: Int, dDepth: Int, impureLeaf: Bool, reverseOrder: Bool): Result Void String = {
    let ctx = buildS1Ctx(cDepth, dDepth, impureLeaf, reverseOrder);
    let intTy = TyCon("Int");
    let opaqueSend = mkOpaqueCapType(["Send"]);
    let wc = mkWantedWithCaps("C0", [intTy], emptySpan(), [opaqueSend]);
    let given = [ConstraintSpec { conceptName: "C" + intToStr(cDepth), typeArgs: [intTy] }];
    match dischargeWantedFixedPoint(ctx, [wc], given, Nil) {
        Ok(_) -> Ok(()),
        Err(e) -> Err(e),
    }
}

def main(): Void = {
    let ok0 = match runCase(20, 15, false, false) { Ok(()) -> true, Err(_) -> false };
    let ok1 = match runCase(20, 15, false, true) { Ok(()) -> true, Err(_) -> false };
    let bad0 = match runCase(20, 15, true, false) {
        Ok(()) -> false,
        Err(e) -> strContains(e, "Send") && !strContains(e, "exceeded recursion limit"),
    };
    let bad1 = match runCase(20, 15, true, true) {
        Ok(()) -> false,
        Err(e) -> strContains(e, "Send") && !strContains(e, "exceeded recursion limit"),
    };
    let ovf = match runCase(20, 34, false, false) {
        Ok(()) -> false,
        Err(e) -> strContains(e, "exceeded recursion limit"),
    };
    printLn(
        (if (ok0 && ok1) "pure-ok" else "pure-bad")
        + "|" + (if (bad0 && bad1) "impure-ok" else "impure-bad")
        + "|" + (if (ovf) "ovf-ok" else "ovf-bad")
    )
}
EOF

"$ABS_SIDRA_BIN" build --dev --no-cache --runtime "$ABS_SIDRA_RUNTIME" \
    -o "$TMP_DIR/test_s1_direct$EXE_EXT" "$TMP_DIR/s1_unit/test_s1_direct.sdr"
T6_OUT="$("$TMP_DIR/test_s1_direct$EXE_EXT" | tr -d '\r')"
if [ "$T6_OUT" != "pure-ok|impure-ok|ovf-ok" ]; then
    fail "T6 direct S-1 dischargeWantedFixedPoint test expected 'pure-ok|impure-ok|ovf-ok', got '$T6_OUT'"
fi
echo "PASS [T6: direct dischargeWantedFixedPoint S-1 opaque-cap decoupling (pure/impure/overflow, fwd/rev order)]"

echo "All frontend depth-decoupling & operator/bound SSOT tests passed!"

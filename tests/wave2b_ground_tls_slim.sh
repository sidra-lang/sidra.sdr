#!/bin/sh
# Wave 2B regression test:
# 1. `TySubst` closed-type ground-bit caching preserves speculative trial rollback semantics
#    (failing trial unifications / FunDep / concept probes never leave stale ground bits behind)
#    and yields byte-identical IR across `SIDRA_JOBS=1` and `SIDRA_JOBS=4`.
# 2. Outlined pointer drops inside functions that already loaded `%__rc_tls` reuse `%__rc_tls`
#    via `*_tls` / `*_t{2,3,4}` helpers, and cold `visit_desc` / `init_descs` carry `cold minsize`.
set -eu

SIDRA_TEST_PREFIX="sidra_wave2b_ground_tls_slim"
. "$(dirname "$0")/lib_test.sh"

cat > "$TMP_DIR/w2b_test.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.list.{listLen, listMap}
use std.map.{Map, mapNew, mapInsert, mapGet}
use std.str.intToStr
use sys.io.print

data Node {
    NLeaf(String, Int),
    NBranch(Node, Node, Option String),
}

concept Score a {
    def score(x: a): Int
}

instance Score Int {
    def score(x) = x * 2
}

instance Score String {
    def score(s) = strLen(s)
}

instance (Score a) => Score (Option a) {
    def score(o) = match o { Some(v) -> score(v) + 1, None -> 0 }
}

instance (Score a, Score b) => Score (a, b) {
    def score(p) = { let (a, b) = p; score(a) + score(b) }
}

def (Score a) => totalScore(xs: List a): Int = match xs {
    Nil -> 0,
    Cons(h, t) -> score(h) + totalScore(t),
}

// Loop inside a heap-allocating function (`out <- NLeaf(...)` loads `%__rc_tls`) exhausts
// the 6-site loop inline budget across two 4-tuple aggregate overwrites so the remaining
// tuple fields outline directly via a batched `*_t2` caller-TLS drop call site.
def dropPairLoop(n: Int): Int = {
    let out = cell NLeaf("init", 0);
    let c1 = cell ("a0", "a1", "a2", "a3");
    let c2 = cell ("b0", "b1", "b2", "b3");
    let sink = cell 0;
    for (i = 0) {
        if (i < 2) {
            out <- NLeaf("node_" + intToStr(n + i), i);
            c1 <- ("p1_" + intToStr(n + i), "p2_" + intToStr(n + i), "p3_" + intToStr(n + i), "p4_" + intToStr(n + i));
            c2 <- ("q1_" + intToStr(n + i), "q2_" + intToStr(n + i), "q3_" + intToStr(n + i), "q4_" + intToStr(n + i));
            let (u1, u2, u3, u4) = @c1;
            let (v1, v2, v3, v4) = @c2;
            // Second overwrite after the 6-site loop inline budget is exhausted emits `*_t4(..., %__rc_tls)`.
            c2 <- ("r1_" + intToStr(n + i), "r2_" + intToStr(n + i), "r3_" + intToStr(n + i), "r4_" + intToStr(n + i));
            let x = strByteAt(u1, 0) + strByteAt(u2, 0) + strByteAt(u3, 0) + strByteAt(u4, 0)
                + strByteAt(v1, 0) + strByteAt(v2, 0) + strByteAt(v3, 0) + strByteAt(v4, 0);
            sink <- @sink + (x - x);
            continue(i + 1)
        }
    };
    let nl = match @out { NLeaf(_, v) -> v - v, _ -> 0 };
    @sink + nl
}

// Multiple allocations + many outlined drops in one non-loop function to exercise both
// single-pointer (`*_tls`) and batched (`*_t{2,3,4}`) caller-TLS drop reuse.
def makeAndDropMany(n: Int): Int = {
    let a = NLeaf("alpha_" + intToStr(n), n);
    let b = NLeaf("beta_" + intToStr(n + 1), n + 1);
    let c = NLeaf("gamma_" + intToStr(n + 2), n + 2);
    let d = NLeaf("delta_" + intToStr(n + 3), n + 3);
    let e = NBranch(a, b, Some("e_" + intToStr(n)));
    let f = NBranch(c, d, Some("f_" + intToStr(n)));
    let g = NLeaf("eps_" + intToStr(n + 4), n + 4);
    let h = NLeaf("zeta_" + intToStr(n + 5), n + 5);
    let m: Map String Int = mapNew();
    mapInsert(m, "k1", n);
    mapInsert(m, "k2", n + 1);
    let s1 = match e { NBranch(NLeaf(x, v1), _, _) -> strLen(x) + v1, _ -> 0 };
    let s2 = match f { NBranch(_, NLeaf(y, v2), _) -> strLen(y) + v2, _ -> 0 };
    let s3 = dropPairLoop(n)
        + match (g, h) { (NLeaf(u, _), NLeaf(w, _)) -> strLen(u) - strLen(u) + strLen(w) - strLen(w), _ -> 0 };
    let v3 = (mapGet(m, "k1") ?? 0) + (mapGet(m, "k2") ?? 0);
    s1 + s2 + s3 + v3
}

def main(): Void = {
    let pairs: List (Option Int, String) = [
        (Some(3), "hi"),
        (None, "world"),
        (Some(10), "sidra")
    ];
    let sc = totalScore(pairs);
    let md = makeAndDropMany(7);
    let ok: Result Int String = Ok(sc + md);
    match ok {
        Ok(v) -> print("W2B_OK:" + intToStr(v)),
        Err(e) -> print("W2B_ERR:" + e),
    }
}
EOF

SIDRA_JOBS=1 "$SIDRA_BIN" --no-cache -e "$TMP_DIR/w2b_test.sdr" -o "$TMP_DIR/w2b_j1.ll"
SIDRA_JOBS=4 "$SIDRA_BIN" --no-cache -e "$TMP_DIR/w2b_test.sdr" -o "$TMP_DIR/w2b_j4.ll"
SIDRA_JOBS=1 "$SIDRA_BIN" --no-cache -g -e "$TMP_DIR/w2b_test.sdr" -o "$TMP_DIR/w2b_dbg.ll"

if ! diff -u "$TMP_DIR/w2b_j1.ll" "$TMP_DIR/w2b_j4.ll" > "$TMP_DIR/w2b.diff"; then
    echo "FAIL [wave2b_determinism]: JOBS=1 vs JOBS=4 differed:" >&2
    head -n 40 "$TMP_DIR/w2b.diff" >&2
    exit 1
fi

"$PYTHON" - "$TMP_DIR/w2b_j1.ll" "$TMP_DIR/w2b_dbg.ll" << 'PYEOF'
import re, sys

ir = open(sys.argv[1], encoding="utf-8").read()
dbg_ir = open(sys.argv[2], encoding="utf-8").read()

desc_defs = re.findall(r"^define\s+.*@(?:__sdr_rc_init_descs|__sdr_rc_visit_desc\w*)\([^)]*\).*$", ir, re.M)
assert len(desc_defs) >= 2, f"expected >=2 cold descriptor definitions, got {len(desc_defs)}"
for dd in desc_defs:
    assert "cold minsize" in dd, f"descriptor definition missing cold minsize: {dd}"

assert re.search(r"call\s+void\s+@__sdr_rc_drop_(?:st|mt|mt_nq|cyc_st|cyc_mt|cyc_mt_nq)_tls\(", ir), \
    "expected actual single-pointer caller-TLS drop call site (*_tls)"
assert re.search(r"call\s+void\s+@__sdr_rc_drop_(?:st|mt|mt_nq|cyc_st|cyc_mt|cyc_mt_nq)_t[234]\(", ir), \
    "expected actual batched caller-TLS drop call site (*_t{2,3,4})"
assert not re.search(r"call\s+void\s+@__sdr_rc_drop_(?:st|mt|mt_nq|cyc_st|cyc_mt|cyc_mt_nq)_(?:tls|tls_inl|t[234])\(", dbg_ir), \
    "debug (-g) IR must not emit caller-TLS drop calls"
assert "%__rc_tls" not in dbg_ir, "debug (-g) IR must not load %__rc_tls"
PYEOF

"$CC" $HOST_CC_TARGET -O1 -Wno-override-module -x ir "$TMP_DIR/w2b_j1.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/w2b_bin$EXE_EXT"
OUT="$("$TMP_DIR/w2b_bin$EXE_EXT")"
if [ "$OUT" != "W2B_OK:87" ]; then
    echo "FAIL [wave2b_runtime]: expected W2B_OK:87, got '$OUT'" >&2
    exit 1
fi

# 2. Whitebox `TySubst` fixed-point & rollback regression:
#    - Partial `$Mode $Global` applied via fresh constructor `x = f Int; f = $Mode $Global`
#      must normalize identically on flat & sparse (both bare and wrapped inside tuple/arrow)
#      so `typesEqual(next, zonkTypeReadOnly(s, x)) == true` and `!hasExplicitMode(next)`.
#    - Unbound fresh variable inside `List (.4)` must NOT be cached as fixed-point across
#      speculative trail rollback and subsequent binding `.4 = Int`.
W2B_UNIT="$TMP_DIR/w2b_tysubst_unit"
mkdir -p "$W2B_UNIT/src/ast" "$W2B_UNIT/src/infer"
cp src/ast.sdr "$W2B_UNIT/src/ast.sdr"
cp src/ast/walk.sdr "$W2B_UNIT/src/ast/walk.sdr"
cp src/host_ffi.sdr "$W2B_UNIT/src/host_ffi.sdr"
cp src/host_path.sdr "$W2B_UNIT/src/host_path.sdr"
cp src/diag.sdr "$W2B_UNIT/src/diag.sdr"
cp src/sym.sdr "$W2B_UNIT/src/sym.sdr"
cp src/builtins.sdr "$W2B_UNIT/src/builtins.sdr"
cp src/infer/kernel.sdr "$W2B_UNIT/src/infer/kernel.sdr"
cp src/infer/pass6_kernel.sdr "$W2B_UNIT/src/infer/pass6_kernel.sdr"
cp src/infer/unify.sdr "$W2B_UNIT/src/infer/unify.sdr"
cat > "$W2B_UNIT/src/parser.sdr" << 'EOF'
use ast.{Scheme, ScmMono, TyVoid}
pub def parseTypeSchemeFromStr(_: String): Scheme = ScmMono(TyVoid)
EOF
cat > "$W2B_UNIT/sidra.toml" << 'EOF'
name = "w2b_tysubst_unit"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$W2B_UNIT/src/main.sdr" << 'EOF'
use std.option.{Some, None}
use std.result.{Ok, Err}
use std.map.{Map, mapNew, mapInsert}
use sys.io.print
use ast.{Type, TyVoid, TyCon, TyFresh, TyVar, TyComp, TyTuple, TyArr, emptySpan, hasExplicitMode, typesEqual}
use infer.unify.{
    TySubst, tySubstNew, tySubstWithCap, unifyTypes, zonkType, zonkTypeReadOnly,
    applyExplicitSubst, tySubstBeginTxn, tySubstRollbackTxn, tySubstCommitTxn
}

def checkModeNorm(isFlat: Bool): Bool = {
    let s = if (isFlat) tySubstWithCap(32) else tySubstNew();
    let x = TyFresh(4);
    let f = TyFresh(8);
    let w = TyFresh(12);
    let a = TyFresh(16);
    let ok1 = match unifyTypes(s, x, TyComp(f, TyCon("Int")), emptySpan()) { Ok(_) -> true, Err(_) -> false };
    let ok2 = match unifyTypes(s, f, TyComp(TyCon("$Mode"), TyCon("$Global")), emptySpan()) { Ok(_) -> true, Err(_) -> false };
    let ok3 = match unifyTypes(s, w, TyTuple([x, TyCon("Bool")]), emptySpan()) { Ok(_) -> true, Err(_) -> false };
    let ok4 = match unifyTypes(s, a, TyArr(TyVoid, TyVoid, [x], x), emptySpan()) { Ok(_) -> true, Err(_) -> false };
    let _first = zonkType(s, x);
    let spec = zonkTypeReadOnly(s, x);
    let next = zonkType(s, x);
    let next2 = zonkType(s, x);
    let _w1 = zonkType(s, w);
    let wSpec = zonkTypeReadOnly(s, w);
    let wNext = zonkType(s, w);
    let _a1 = zonkType(s, a);
    let aSpec = zonkTypeReadOnly(s, a);
    let aNext = zonkType(s, a);
    ok1 && ok2 && ok3 && ok4
        && typesEqual(next, spec)
        && typesEqual(next2, spec)
        && !hasExplicitMode(next)
        && typesEqual(wNext, wSpec)
        && typesEqual(aNext, aSpec)
}

def checkFreshRollback(isFlat: Bool): Bool = {
    let s = if (isFlat) tySubstWithCap(32) else tySubstNew();
    let listOf4 = TyComp(TyCon("List"), TyFresh(4));
    let ok1 = match unifyTypes(s, TyFresh(2), listOf4, emptySpan()) { Ok(_) -> true, Err(_) -> false };
    let _z0 = zonkType(s, TyFresh(2));
    // Speculative trial binds .4 -> String, zonks .2 (caching List String), then rolls back!
    let mk = tySubstBeginTxn(s);
    let okTrial = match unifyTypes(s, TyFresh(4), TyCon("String"), emptySpan()) { Ok(_) -> true, Err(_) -> false };
    let zTrial = zonkType(s, TyFresh(2));
    tySubstRollbackTxn(s, mk);
    let zAfterRb = zonkType(s, TyFresh(2));
    // Now commit .4 -> Int and verify .2 resolves to List Int (not stale List String or List (.4)).
    let _mk2 = tySubstBeginTxn(s);
    let ok2 = match unifyTypes(s, TyFresh(4), TyCon("Int"), emptySpan()) { Ok(_) -> true, Err(_) -> false };
    tySubstCommitTxn(s);
    let zFinal = zonkType(s, TyFresh(2));
    let m: Map String Type = mapNew();
    mapInsert(m, "a", TyCon("Bool"));
    let exp1 = applyExplicitSubst(TyComp(TyCon("List"), TyCon("Int")), m);
    let exp2 = applyExplicitSubst(TyComp(TyCon("List"), TyVar("a")), m);
    ok1 && okTrial && ok2
        && typesEqual(zTrial, TyComp(TyCon("List"), TyCon("String")))
        && typesEqual(zAfterRb, listOf4)
        && typesEqual(zFinal, TyComp(TyCon("List"), TyCon("Int")))
        && typesEqual(exp1, TyComp(TyCon("List"), TyCon("Int")))
        && typesEqual(exp2, TyComp(TyCon("List"), TyCon("Bool")))
}

def main(): Void =
    if (checkModeNorm(true) && checkModeNorm(false) && checkFreshRollback(true) && checkFreshRollback(false)) {
        print("W2B_TYSUBST_OK")
    } else {
        print("W2B_TYSUBST_FAIL")
    }
EOF
ABS_SIDRA_W2B="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_W2B="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
W2B_UNIT_OUT="$(cd "$W2B_UNIT" && "$ABS_SIDRA_W2B" run --dev --no-cache --runtime "$ABS_RT_W2B")"
if [ "$W2B_UNIT_OUT" != "W2B_TYSUBST_OK" ]; then
    echo "FAIL [wave2b_tysubst_whitebox]: expected W2B_TYSUBST_OK, got '$W2B_UNIT_OUT'" >&2
    exit 1
fi
echo "PASS [wave2b_ground_tls_slim]: $OUT + $W2B_UNIT_OUT (fixed-point TySubst + mode norm + rollback + caller-TLS single/batch drops + -g zero-TLS + cold minsize + JOBS=1==JOBS=4)"

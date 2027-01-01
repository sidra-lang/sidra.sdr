#!/bin/sh
set -eu
SIDRA_TEST_PREFIX="sidra_anf_phi"
REPO_ROOT="$(pwd)"
. "$(dirname "$0")/lib_llvm_test.sh"

# Both a closed literal tree and a tree with sharing, shadowing and effects.
# The checksum is sensitive to element order. Avoid machine-dependent time limits.
mkdir -p "$TMP_DIR/p/src"
cd "$TMP_DIR/p"
export SIDRA_CACHE_DIR="$TMP_DIR/cache"
cat > sidra.toml <<'TOML'
name = "anf_phi"
version = "0.1.0"
entry = "src/main.sdr"
TOML
"$PYTHON" - <<'PY'
with open("src/table.sdr", "w") as f:
    print("pub def table(): List (Int, Int) = [", file=f)
    print(",\n".join("(%d, %d)" % (i, 3*i) for i in range(384)), file=f)
    print("]", file=f)
PY
cat > src/main.sdr <<'SDR'
use table.table
use std.str.intToStr
use std.control.foldl

data Choice { A, B, C }
def trace: Cell Int = cell 0
def tick(n: Int): Void = trace <- @trace * 10 + n
def visit(x: Choice, flag: Bool): Int = {
    match x {
        A -> if (flag) { tick(1); () } else { tick(2); () },
        B -> { tick(3); () },
        C -> { tick(4); () },
    };
    if (flag) { tick(5); 11 } else { tick(6); 22 }
}

verified def fixed(x: Int): Int
    ensures r -> r == 7
= if (x > 0) 7 else 7

def main(): Void = {
    let sum = foldl(table(), 0, (z, p) -> {
        let (a, b) = p;
        (z * 7 + a + b) % 100003
    });
    let anf = (visit(A, true), (visit(B, false), visit(C, true)));
    let (a, (b, c)) = anf;
    let pair = { let anf = anf; (anf, anf) };
    let (left, right) = pair;
    let (d, _) = left;
    let (_, (e, _)) = right;
    printLn(intToStr(sum) + ":" + intToStr(@trace) + ":" + intToStr(a+b+c+d+e+fixed(a)))
}
SDR
expected="$("$PYTHON" - <<'PY'
z = 0
for i in range(384):
    z = (7*z + 4*i) % 100003
print("%d:153645:84" % z)
PY
)"
"$ABS_SIDRA_BIN" check >/dev/null
for jobs in 1 4; do
    SIDRA_JOBS="$jobs" "$ABS_SIDRA_BIN" build -O2 --no-cache -e -o "j$jobs.ll"
done
cmp j1.ll j4.ll
verify_ir j1.ll
link_ir -O0 j1.ll "$TMP_DIR/run$EXE_EXT"
assert_eq anf_phi_optimized "$expected" "$("$TMP_DIR/run$EXE_EXT")"
"$PYTHON" - <<'PY'
import re
ir = open("j1.ll").read()
assert not re.search(r"=\s*phi i8\s*(?:\[\s*0,\s*%[^\]]+\],\s*)+\[\s*0,\s*%[^\]]+\]", ir), "redundant Void phi"
assert any(re.search(r"=\s*phi i64\s*\[", line) and "[11," in line and "[22," in line
           for line in ir.splitlines()), "missing distinct result merge"
PY
# A body-only edit should reuse the table module, then reverse the tag order.
sed 's/fixed(a)/fixed(b)/' src/main.sdr > new.sdr
mv new.sdr src/main.sdr
SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" check >check.log 2>&1
grep -q 'check=sdri_hit' check.log || { cat check.log; exit 1; }
sed 's/data Choice { A, B, C }/data Choice { C, B, A }/' src/main.sdr > new.sdr
mv new.sdr src/main.sdr
"$ABS_SIDRA_BIN" build --runtime "$SIDRA_RUNTIME" -O0 -o "$TMP_DIR/ref$EXE_EXT"
assert_eq anf_phi_reordered "$expected" "$("$TMP_DIR/ref$EXE_EXT")"
if command -v z3 >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" verify --fn fixed --json > verify.json
    grep -q '"proved":1' verify.json || { cat verify.json; exit 1; }
fi

# Single-use Prod/Field/Ctor flattening + call-site struct deforestation regressions.
PF_SRC="$REPO_ROOT/tests/prod_flatten.sdr"
"$ABS_SIDRA_BIN" check --no-project "$PF_SRC" >/dev/null
for jobs in 1 4; do
    SIDRA_JOBS="$jobs" "$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$PF_SRC" -o "$TMP_DIR/pf_j$jobs.ll"
done
cmp "$TMP_DIR/pf_j1.ll" "$TMP_DIR/pf_j4.ll"
verify_ir "$TMP_DIR/pf_j1.ll"
"$PYTHON" - "$TMP_DIR/pf_j1.ll" <<'PY'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
defs = re.findall(r'^define [^\n]*@"?([^"\s(]+)"?', ir, flags=re.M)
for marker, label, max_allowed in [
    ("Codec__A__A__Q16", "Prod", 1),
    ("Codec__A__A__Q17", "Field", 0),
    ("BranchC__A__A__Q16", "Ctor", 0),
]:
    rem = [d for d in defs if marker in d]
    assert len(rem) <= max_allowed, f"expected <= {max_allowed} surviving {label} wrappers, found {len(rem)}: {rem[:3]}"
PY
link_ir -O2 "$TMP_DIR/pf_j1.ll" "$TMP_DIR/pf_o2$EXE_EXT"
"$ABS_SIDRA_BIN" build --no-project --no-cache -O0 --runtime "$SIDRA_RUNTIME" "$PF_SRC" -o "$TMP_DIR/pf_o0$EXE_EXT"
PF_EXP_O0="$("$TMP_DIR/pf_o0$EXE_EXT")"
PF_OUT_O2="$("$TMP_DIR/pf_o2$EXE_EXT")"
assert_eq prod_flatten_o2_vs_o0 "$PF_EXP_O0" "$PF_OUT_O2"
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" build --no-project --no-cache -O2 --target js "$PF_SRC" -o "$TMP_DIR/pf.mjs"
    assert_eq prod_flatten_js "$PF_EXP_O0" "$(node "$TMP_DIR/pf.mjs")"
    "$ABS_SIDRA_BIN" build --no-project --no-cache -O2 --target wasm-gc "$PF_SRC" -o "$TMP_DIR/pf_wgc.wasm"
    assert_eq prod_flatten_wasmgc "$PF_EXP_O0" "$(node "$TMP_DIR/pf_wgc.mjs")"
fi
if command -v z3 >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" verify --fn safeAdd --json "$PF_SRC" > "$TMP_DIR/pf_verify.json"
    grep -q '"proved":1' "$TMP_DIR/pf_verify.json" || { cat "$TMP_DIR/pf_verify.json"; exit 1; }
fi

# Order independence (field swap + instance swap with asymmetric label weights) and user-defined Prod/Field shadowing + negative instance.
cat > "$TMP_DIR/pf_order_a.sdr" <<'EOF'
use std.generic.{Prod, Field, fieldName}
use std.str.intToStr
data Pair { a: Int, b: Int }
concept Sum2 a { def sum2(x: a): Int }
instance Sum2 Int { def sum2(x) = x }
instance (KnownLabel l, Sum2 a) => Sum2 (Field l a) {
    def sum2(f) = match f { Field(v) -> (if (fieldName(f) == "a") 100 else 1) * sum2(v) }
}
instance (Sum2 a, Sum2 b) => Sum2 (Prod a b) { def sum2(Prod(x, y)) = sum2(x) + sum2(y) }
instance Sum2 Pair
def main(): Void = printLn(intToStr(sum2(Pair { a: 17, b: 25 })))
EOF
cat > "$TMP_DIR/pf_order_b.sdr" <<'EOF'
use std.generic.{Prod, Field, fieldName}
use std.str.intToStr
data Pair { b: Int, a: Int }
concept Sum2 a { def sum2(x: a): Int }
instance (Sum2 a, Sum2 b) => Sum2 (Prod a b) { def sum2(Prod(x, y)) = sum2(x) + sum2(y) }
instance (KnownLabel l, Sum2 a) => Sum2 (Field l a) {
    def sum2(f) = match f { Field(v) -> (if (fieldName(f) == "a") 100 else 1) * sum2(v) }
}
instance Sum2 Int { def sum2(x) = x }
instance Sum2 Pair
def main(): Void = printLn(intToStr(sum2(Pair { a: 17, b: 25 })))
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pf_order_a.sdr" -o "$TMP_DIR/pf_order_a$EXE_EXT"
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pf_order_b.sdr" -o "$TMP_DIR/pf_order_b$EXE_EXT"
assert_eq prod_flatten_order_a "1725" "$("$TMP_DIR/pf_order_a$EXE_EXT")"
assert_eq prod_flatten_order_b "1725" "$("$TMP_DIR/pf_order_b$EXE_EXT")"

cat > "$TMP_DIR/pf_shadow_neg.sdr" <<'EOF'
use std.str.intToStr
data Prod a b { Prod(a, b) }
data Field a { Field(a) }
data NoPod { NoPod(Int) }
auto concept TagAuto a {}
instance !TagAuto NoPod {}
def trace: Cell Int = cell 0
def step(k: Int, v: Int): Int = { trace <- @trace * 10 + k; v }
def runProd(p: Prod (Field Int) (Field Int)): Int = match p {
    Prod(Field(a), Field(b)) -> a * 100 + b
}
def main(): Void = {
    let np = NoPod(9);
    let r = runProd(Prod(Field(step(1, 3)), Field(step(2, 4))));
    let n = match np { NoPod(v) -> v };
    printLn(intToStr(r) + ":" + intToStr(@trace) + ":" + intToStr(n))
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pf_shadow_neg.sdr" -o "$TMP_DIR/pf_shadow_neg$EXE_EXT"
assert_eq prod_flatten_shadow_neg "304:12:9" "$("$TMP_DIR/pf_shadow_neg$EXE_EXT")"

# Duplicate parameter name fallback: single-use function with repeated param name
# must preserve exact -O0 semantics on native and JS without contraction.
cat > "$TMP_DIR/pf_dup_param.sdr" <<'EOF'
use std.generic.{Prod, Field}
use std.str.intToStr
def log: Cell Int = cell 0
def step(k: Int): Int = { log <- @log * 10 + k; k }
def dupWrap(p: Prod Int Int, p: Prod Int Int): Int = {
    // Include a tiny loop so general inliner skips it and only single-use contraction sees it.
    let acc = for (acc = 0, i = 0) {
        if (i < 3) { let acc = acc + 1; continue(acc, i + 1) } else acc
    };
    let _ = step(4);
    match p { Prod(a, b) -> a * 100 + b * 10 + acc }
}
def main(): Void = {
    let r = dupWrap(Prod(step(1), step(2)), Prod(step(3), step(5)));
    printLn(intToStr(r) + ":" + intToStr(@log))
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache -O0 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pf_dup_param.sdr" -o "$TMP_DIR/pf_dup_o0$EXE_EXT"
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/pf_dup_param.sdr" -o "$TMP_DIR/pf_dup_o2.ll"
verify_ir "$TMP_DIR/pf_dup_o2.ll"
grep -q 'define .*@__sdr_fn_dupWrap(' "$TMP_DIR/pf_dup_o2.ll" || { echo "FAIL [pf_dup_param]: dupWrap should not be contracted" >&2; exit 1; }
link_ir -O2 "$TMP_DIR/pf_dup_o2.ll" "$TMP_DIR/pf_dup_o2$EXE_EXT"
assert_eq prod_flatten_dup_native "$("$TMP_DIR/pf_dup_o0$EXE_EXT")" "$("$TMP_DIR/pf_dup_o2$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" build --no-project --no-cache -O0 --target js "$TMP_DIR/pf_dup_param.sdr" -o "$TMP_DIR/pf_dup_o0.mjs"
    "$ABS_SIDRA_BIN" build --no-project --no-cache -O2 --target js "$TMP_DIR/pf_dup_param.sdr" -o "$TMP_DIR/pf_dup_o2.mjs"
    assert_eq prod_flatten_dup_js "$(node "$TMP_DIR/pf_dup_o0.mjs")" "$(node "$TMP_DIR/pf_dup_o2.mjs")"
fi

# Non-regular recursive ADT with nested product payload (native + JS).
cat > "$TMP_DIR/pf_nonreg.sdr" <<'EOF'
use std.generic.Prod
use std.str.intToStr
data Nest a {
    NBase(a),
    NStep(Nest (Prod a a)),
}
def sumNest(n: Nest Int): Int = match n {
    NBase(x) -> x,
    NStep(inner) -> match inner {
        NBase(Prod(a, b)) -> a + b,
        NStep(_) -> 0,
    },
}
def main(): Void = printLn(intToStr(sumNest(NStep(NBase(Prod(11, 13))))))
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pf_nonreg.sdr" -o "$TMP_DIR/pf_nonreg$EXE_EXT"
assert_eq prod_flatten_nonreg_native "24" "$("$TMP_DIR/pf_nonreg$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" build --no-project --no-cache -O2 --target js "$TMP_DIR/pf_nonreg.sdr" -o "$TMP_DIR/pf_nonreg.mjs"
    assert_eq prod_flatten_nonreg_js "24" "$(node "$TMP_DIR/pf_nonreg.mjs")"
fi

# Direct Core-level transaction consistency test for product flattening:
# 1) Declined round (pfInlined == 0) with single-arm peel cloning a capturing
#    closure must roll back $icls$ from fns, outNames, reservedSyms, and nextBinderId,
#    leaving direct call counts (used by rec_opt) completely unchanged.
# 2) Committed rounds (pfInlined > 0) across consecutive callers must keep
#    distinct resolvable $icls$ entries with no binder/function-name collision.
cat > "$TMP_DIR/pf_rollback_core.sdr" <<'EOF'
use std.control.{forEach, all, len}
use std.map.{Map, mapNew, mapInsert, mapGet, mapContains, mapKeys}
use std.option.{Option, Some, None}
use std.str.{intToStr, strContains}
use std.vec.{vecLen, vecGet}
use ast.{
    emptySpan, Type, TyVoid, TyCon, TyArr, TyTuple, Scheme, ScmMono,
    VarDecl, LitInt, LitBool, LitUnit, BinOp, OpAdd,
    Pattern, PatVar, PatWild, PatTuple, PatCtor, eachChild, listContainsStr
}
use infer.VariantInfo
use core.ir.{
    FunDef, TaggedTerm, Term, CoreArm, ClosureSpec, JoinSpec,
    TmLit, TmVar, TmBin, TmLet, TmJoin, TmJump, TmTuple, TmMakeData, TmMatch, TmMakeCls, TmApplyDir
}
use core.hof.optimizeCoreCombinators

def sp = emptySpan()
def intTy = TyCon("Int")
def boolTy = TyCon("Bool")
def wrapTy = TyCon("Wrap")
def prodTy = TyCon("std.generic.Prod")
def clsFnTy = TyArr(TyVoid, TyVoid, [intTy], intTy)

def mkTm(ty: Type, nd: Term): TaggedTerm =
    TaggedTerm { tspan: sp, tscm: ScmMono(ty), tnode: nd }

def countDirCalls(tm: TaggedTerm, target: String, acc: Cell Int): Void = {
    match tm.tnode {
        TmApplyDir(vd, _) if (vd.vname == target) -> acc <- @acc + 1,
        _ -> (),
    };
    eachChild(tm, c -> countDirCalls(c, target, acc))
}

def collectClsEntries(tm: TaggedTerm, out: Cell (List String)): Void = {
    match tm.tnode {
        TmMakeCls(_, cls, _) -> out <- Cons(cls.clsEntry, @out),
        _ -> (),
    };
    eachChild(tm, c -> collectClsEntries(c, out))
}

def buildCtorMap(): Map String (String, VariantInfo) = {
    let cm: Map String (String, VariantInfo) = mapNew();
    mapInsert(cm, "Wrap", ("Wrap", VariantInfo {
        vname: "Wrap", tag: 0, fieldNames: None, fieldTypes: [intTy],
        ctorScm: ScmMono(TyArr(TyVoid, TyVoid, [intTy], wrapTy)),
    }));
    mapInsert(cm, "std.generic.Prod", ("std.generic.Prod", VariantInfo {
        vname: "std.generic.Prod", tag: 0, fieldNames: None, fieldTypes: [intTy, intTy],
        ctorScm: ScmMono(TyArr(TyVoid, TyVoid, [intTy, intTy], prodTy)),
    }));
    cm
}

def mkRecAndSink(fns: Map String FunDef, skip: Map String Bool): Void = {
    let recBScm = ScmMono(TyArr(TyVoid, TyVoid, [intTy], intTy));
    mapInsert(fns, "recB", FunDef {
        fnName: "recB", fnSpan: sp, fnScm: recBScm,
        fnParams: [VarDecl { vname: "z", vscm: ScmMono(intTy) }],
        fnFvs: Nil, fnBody: mkTm(intTy, TmVar("z")),
    });
    mapInsert(skip, "recB", true);

    let sinkScm = ScmMono(TyArr(TyVoid, TyVoid, [clsFnTy], intTy));
    mapInsert(fns, "sink", FunDef {
        fnName: "sink", fnSpan: sp, fnScm: sinkScm,
        fnParams: [VarDecl { vname: "f", vscm: ScmMono(clsFnTy) }],
        fnFvs: Nil, fnBody: mkTm(intTy, TmLit(LitInt(0))),
    });
    mapInsert(skip, "sink", true);

    mapInsert(fns, "cls_body", FunDef {
        fnName: "cls_body", fnSpan: sp, fnScm: ScmMono(clsFnTy),
        fnParams: [VarDecl { vname: "n", vscm: ScmMono(intTy) }],
        fnFvs: [VarDecl { vname: "x", vscm: ScmMono(intTy) }],
        fnBody: mkTm(intTy, TmApplyDir(
            VarDecl { vname: "recB", vscm: recBScm },
            [mkTm(intTy, TmBin(OpAdd, mkTm(intTy, TmVar("x")), mkTm(intTy, TmVar("n"))))]
        )),
    });
    mapInsert(skip, "cls_body", true)
}

def mkPeelClosureMatch(): TaggedTerm = {
    let sinkScm = ScmMono(TyArr(TyVoid, TyVoid, [clsFnTy], intTy));
    let tupTy = TyTuple([wrapTy, intTy]);
    let scrut = mkTm(tupTy, TmTuple([mkTm(wrapTy, TmVar("w")), mkTm(intTy, TmLit(LitInt(0)))]));
    let armBody = mkTm(intTy, TmMakeCls(
        VarDecl { vname: "k", vscm: ScmMono(clsFnTy) },
        ClosureSpec { clsEntry: "cls_body", clsFvs: ["x"], clsLocalAlloc: false },
        mkTm(intTy, TmApplyDir(VarDecl { vname: "sink", vscm: sinkScm }, [mkTm(clsFnTy, TmVar("k"))]))
    ));
    mkTm(intTy, TmMatch(scrut, [CoreArm {
        caPat: PatTuple([PatCtor("Wrap", [PatVar("x", sp)]), PatWild]),
        caGuard: None,
        caBody: armBody,
    }]))
}

def testZeroInlineRollback(): String = {
    let fns: Map String FunDef = mapNew();
    let skip: Map String Bool = mapNew();
    mkRecAndSink(fns, skip);

    let dupScm = ScmMono(TyArr(TyVoid, TyVoid, [prodTy, prodTy], intTy));
    let dupBody = mkTm(intTy, TmLet(
        VarDecl { vname: "_loop", vscm: ScmMono(TyVoid) },
        mkTm(TyVoid, TmJoin(JoinSpec { jsName: "lp", jsParams: Nil, jsBody: mkTm(TyVoid, TmLit(LitUnit)), jsIsRec: true, jsContract: None }, mkTm(TyVoid, TmJump("lp", Nil)))),
        mkTm(intTy, TmLit(LitInt(0)))
    ));
    mapInsert(fns, "dupWrap", FunDef {
        fnName: "dupWrap", fnSpan: sp, fnScm: dupScm,
        fnParams: [
            VarDecl { vname: "p", vscm: ScmMono(prodTy) },
            VarDecl { vname: "p", vscm: ScmMono(prodTy) },
        ],
        fnFvs: Nil, fnBody: dupBody,
    });

    let callerScm = ScmMono(TyArr(TyVoid, TyVoid, [wrapTy, prodTy], intTy));
    let callerBody = mkTm(intTy, TmLet(
        VarDecl { vname: "_d", vscm: ScmMono(intTy) },
        mkTm(intTy, TmApplyDir(
            VarDecl { vname: "dupWrap", vscm: dupScm },
            [mkTm(prodTy, TmVar("p")), mkTm(prodTy, TmVar("p"))]
        )),
        mkPeelClosureMatch()
    ));
    mapInsert(fns, "caller", FunDef {
        fnName: "caller", fnSpan: sp, fnScm: callerScm,
        fnParams: [
            VarDecl { vname: "w", vscm: ScmMono(wrapTy) },
            VarDecl { vname: "p", vscm: ScmMono(prodTy) },
        ],
        fnFvs: Nil, fnBody: callerBody,
    });

    let inNames = ["recB", "sink", "cls_body", "dupWrap", "caller"];
    let nextId = cell 100;
    let (outNames, _) = optimizeCoreCombinators(fns, inNames, Nil, mapNew(), buildCtorMap(), Nil, skip, nextId);

    let noIclsOut = all(outNames, nm -> !strContains(nm, "$icls$"));
    let keys = mapKeys(fns);
    let keyCnt = vecLen(keys);
    let recBCalls = cell 0;
    for (i = 0) {
        if (i < keyCnt) {
            forEach(vecGet(keys, i), k -> forEach(mapGet(fns, k), (fd: FunDef) ->
                countDirCalls(fd.fnBody, "recB", recBCalls)
            ));
            continue(i + 1)
        }
    };
    assert(len(outNames) == len(inNames));
    assert(noIclsOut);
    assert(keyCnt == len(inNames));
    assert(@nextId == 100);
    assert(@recBCalls == 1);
    intToStr(len(outNames)) + ":" + intToStr(keyCnt) + ":" + intToStr(@nextId) + ":" + intToStr(@recBCalls)
}

def mkInstProdFn(name: String): FunDef = {
    let instScm = ScmMono(TyArr(TyVoid, TyVoid, [prodTy], intTy));
    let body = mkTm(intTy, TmMatch(mkTm(prodTy, TmVar("q")), [CoreArm {
        caPat: PatCtor("std.generic.Prod", [PatVar("a", sp), PatWild]),
        caGuard: None,
        caBody: mkTm(intTy, TmLet(
            VarDecl { vname: "_w", vscm: ScmMono(TyVoid) },
            mkTm(TyVoid, TmJoin(JoinSpec { jsName: "lp", jsParams: Nil, jsBody: mkTm(TyVoid, TmLit(LitUnit)), jsIsRec: true, jsContract: None }, mkTm(TyVoid, TmJump("lp", Nil)))),
            mkTm(intTy, TmVar("a"))
        )),
    }]));
    FunDef {
        fnName: name, fnSpan: sp, fnScm: instScm,
        fnParams: [VarDecl { vname: "q", vscm: ScmMono(prodTy) }],
        fnFvs: Nil, fnBody: body,
    }
}

def mkCommitCaller(name: String, instName: String, kLit: Int): FunDef = {
    let instScm = ScmMono(TyArr(TyVoid, TyVoid, [prodTy], intTy));
    let callerScm = ScmMono(TyArr(TyVoid, TyVoid, [wrapTy, intTy], intTy));
    let prodArg = mkTm(prodTy, TmMakeData(
        "std.generic.Prod", 0,
        [mkTm(intTy, TmVar("x0")), mkTm(intTy, TmLit(LitInt(kLit)))],
        [intTy, intTy], [intTy, intTy]
    ));
    let body = mkTm(intTy, TmLet(
        VarDecl { vname: "_u", vscm: ScmMono(intTy) },
        mkTm(intTy, TmApplyDir(VarDecl { vname: instName, vscm: instScm }, [prodArg])),
        mkPeelClosureMatch()
    ));
    FunDef {
        fnName: name, fnSpan: sp, fnScm: callerScm,
        fnParams: [
            VarDecl { vname: "w", vscm: ScmMono(wrapTy) },
            VarDecl { vname: "x0", vscm: ScmMono(intTy) },
        ],
        fnFvs: Nil, fnBody: body,
    }
}

def testCommitDistinctIcls(): String = {
    let fns: Map String FunDef = mapNew();
    let skip: Map String Bool = mapNew();
    mkRecAndSink(fns, skip);
    mapInsert(fns, "__inst_u1", mkInstProdFn("__inst_u1"));
    mapInsert(fns, "__inst_u2", mkInstProdFn("__inst_u2"));
    mapInsert(fns, "callerA", mkCommitCaller("callerA", "__inst_u1", 1));
    mapInsert(fns, "callerB", mkCommitCaller("callerB", "__inst_u2", 2));

    let inNames = ["recB", "sink", "cls_body", "__inst_u1", "__inst_u2", "callerA", "callerB"];
    let nextId = cell 100;
    let (outNames, _) = optimizeCoreCombinators(fns, inNames, Nil, mapNew(), buildCtorMap(), Nil, skip, nextId);

    let entriesA: Cell (List String) = cell Nil;
    let entriesB: Cell (List String) = cell Nil;
    forEach(mapGet(fns, "callerA"), (fd: FunDef) -> collectClsEntries(fd.fnBody, entriesA));
    forEach(mapGet(fns, "callerB"), (fd: FunDef) -> collectClsEntries(fd.fnBody, entriesB));
    let eA = match @entriesA { Cons(e, Nil) -> e, _ -> "" };
    let eB = match @entriesB { Cons(e, Nil) -> e, _ -> "" };
    assert(strContains(eA, "$icls$"));
    assert(strContains(eB, "$icls$"));
    assert(eA != eB);
    assert(mapContains(fns, eA) && mapContains(fns, eB));
    assert(listContainsStr(outNames, eA) && listContainsStr(outNames, eB));
    assert(@nextId > 100);
    "distinct_icls_ok"
}

def main(): Void =
    printLn(testZeroInlineRollback() + "|" + testCommitDistinctIcls())
EOF
PF_PARSEC_SRC="${PARSEC_PKG_SRC:-}"
if [ -z "$PF_PARSEC_SRC" ] && [ -f "$REPO_ROOT/sidra.lock" ]; then
    PF_PARSEC_HASH="$("$PYTHON" - "$REPO_ROOT/sidra.lock" <<'PY'
import sys
cur = None
for line in open(sys.argv[1], encoding="utf-8"):
    s = line.strip()
    if s == "[[pkg]]":
        cur = None
    elif s.startswith("name = "):
        cur = s.split('"', 2)[1]
    elif s.startswith("sha256 = ") and cur == "parsec":
        print(s.split('"', 2)[1][:12])
        break
PY
)"
    for cand in "${SIDRA_HOME:-$HOME/.sidra}"/cache/p/parsec-*"$PF_PARSEC_HASH"/src; do
        if [ -d "$cand" ]; then
            PF_PARSEC_SRC="$cand"
            break
        fi
    done
    if [ "${IS_WIN:-0}" = "1" ] && [ -n "$PF_PARSEC_SRC" ] && command -v cygpath >/dev/null 2>&1; then
        PF_PARSEC_SRC="$(cygpath -m "$PF_PARSEC_SRC")"
    fi
fi
if [ -z "$PF_PARSEC_SRC" ]; then
    echo "FAIL [pf_rollback_core]: could not locate cached parsec src" >&2
    exit 1
fi
"$ABS_SIDRA_BIN" build --dev --no-project --no-cache --src-root "$REPO_ROOT/src" --pkg "parsec=$PF_PARSEC_SRC" --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pf_rollback_core.sdr" -o "$TMP_DIR/pf_rollback_core$EXE_EXT"
assert_eq prod_flatten_rollback_core "5:5:100:1|distinct_icls_ok" "$("$TMP_DIR/pf_rollback_core$EXE_EXT")"

# End-to-end surface Sidra test for Astra R1 shape (dup-param + peel + capturing closure).
cat > "$TMP_DIR/pf_rollback_e2e.sdr" <<'EOF'
use std.generic.Prod
use std.str.intToStr
data Wrap { Wrap(Int) }
def recA(n: Int): Int = if (n <= 0) 1 else recB(n - 1) + 2
def recB(n: Int): Int = if (n <= 0) 3 else recA(n - 1) + 4
def dupWrap(p: Prod Int Int, p: Prod Int Int): Int = {
    let i = for (i = 0) { if (i < 2) continue(i + 1) else i };
    match p { Prod(a, b) -> a + b + i }
}
def applyK(f: Int -> Int, v: Int): Int = {
    let i = for (i = 0) { if (i < 2) continue(i + 1) else i };
    f(v) + i
}
def caller(w: Wrap, p: Prod Int Int): Int = {
    let d = dupWrap(p, p);
    let k = match (w, 0) {
        (Wrap(x), _) -> (n: Int) -> recB(x + n),
    };
    d + applyK(k, 3)
}
def main(): Void =
    printLn(intToStr(caller(Wrap(2), Prod(4, 5))))
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache -O0 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pf_rollback_e2e.sdr" -o "$TMP_DIR/pf_rb_o0$EXE_EXT"
"$ABS_SIDRA_BIN" build --no-project --no-cache -O2 --dump-core "$TMP_DIR/pf_rb_o2.core" --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pf_rollback_e2e.sdr" -o "$TMP_DIR/pf_rb_o2$EXE_EXT"
assert_eq prod_flatten_rollback_e2e "$("$TMP_DIR/pf_rb_o0$EXE_EXT")" "$("$TMP_DIR/pf_rb_o2$EXE_EXT")"
if grep -v 'std\.bytes\.' "$TMP_DIR/pf_rb_o2.core" | grep -q '\$icls\$'; then
    echo "FAIL [pf_rollback_e2e]: unexpected orphan \$icls\$ in Core dump" >&2
    exit 1
fi

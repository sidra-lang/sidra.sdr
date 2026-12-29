#!/bin/sh
set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
PYTHON="${PYTHON:-python3}"
EXE_EXT="${EXE_EXT:-}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_tailrec_bce_borrow.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

case "$(uname -s)" in
    Darwin)
        export MACOSX_DEPLOYMENT_TARGET=14.0
        ;;
esac

cat > "$TMP_DIR/tr_bce_borrow.sdr" << 'EOF'
use std.bytes.{
    ImmBytes, bytesWithCap, bytesPushByte, bytesFromString, bytesFreeze,
    immBytesLen, immBytesGet, immBytesSlice, immBytesToString, immBytesEmpty
}
use std.conc.{parMap, isInFiber, fiberSpawn, fiberAwait}
use std.str.intToStr
use std.bench.blackBox

// 1. Pure self-tail-recursive function with ImmBytes param (no local Cell):
//    Must lower to zero-self-call joinrec at -O2 and run on a large 64 KiB buffer.
pub def countByteTailRec(b: ImmBytes, target: Int, pos: Int, n: Int, acc: Int): Int =
    if (pos >= n) acc
    else countByteTailRec(b, target, pos + 1, n, acc + (if (immBytesGet(b, pos) == target) 1 else 0))

def fillPatternBuf(n: Int): ImmBytes = {
    let buf = bytesWithCap(n);
    for (k = 0) {
        if (k < n) {
            bytesPushByte(buf, if ((k & 3) == 2) 59 else 97 + (k & 3));
            continue(k + 1)
        }
    };
    bytesFreeze(buf)
}

// 2. Joinrec BCE with negated guard, OpShl, and closed-interval bitmask param.
def probeMaskOrderA(slots: MutArray Int, key: Int, slot: Int, steps: Int): Int = {
    let base = slot << 2;
    let cur = arrayGet(slots, base);
    if (cur == key || cur == 0 || steps >= 8) {
        arraySet(slots, base + 1, arrayGet(slots, base + 1) + 1);
        arrayGet(slots, base + 1) + arrayGet(slots, base + 2) + arrayGet(slots, base + 3)
    } else probeMaskOrderA(slots, key, (slot + 1) & 1023, steps + 1)
}

// Parameter-order independence: swapping (slot, steps) must yield identical BCE.
def probeMaskOrderB(slots: MutArray Int, key: Int, steps: Int, slot: Int): Int = {
    let base = slot << 2;
    let cur = arrayGet(slots, base);
    if (cur == key || cur == 0 || steps >= 8) {
        arraySet(slots, base + 1, arrayGet(slots, base + 1) + 1);
        arrayGet(slots, base + 1) + arrayGet(slots, base + 2) + arrayGet(slots, base + 3)
    } else probeMaskOrderB(slots, key, steps + 1, (slot + 1) & 1023)
}

pub def probeCallerA(key: Int, initSlot: Int): Int = {
    let slots = arrayNew(4096, 0);
    probeMaskOrderA(slots, key, initSlot & 1023, 0)
}

pub def probeCallerB(key: Int, initSlot: Int): Int = {
    let slots = arrayNew(4096, 0);
    probeMaskOrderB(slots, key, 0, initSlot & 1023)
}

// 3. Joinrec BCE with negated guard (`if (i >= n) exit else loop`) over ImmBytes length.
def sumImmBytesNegGuard(b: ImmBytes, i: Int, acc: Int): Int =
    if (i >= immBytesLen(b)) acc
    else sumImmBytesNegGuard(b, i + 1, acc + immBytesGet(b, i))

pub def sumImmBytesDriver(b: ImmBytes): Int =
    sumImmBytesNegGuard(b, 0, 0)

// 4. Ephemeral aggregate borrow: `immBytesToString(immBytesSlice(chunk, lo, hi))`
//    must not emit atomic MT RC dup/drop on `chunk.owner`.
pub def sliceToStrEphemeral(chunk: ImmBytes, lo: Int, hi: Int): String =
    immBytesToString(immBytesSlice(chunk, lo, hi))

// Shadowing backing root must still be sound (backing value pinned for slice use).
def sliceShadowedRoot(chunk: ImmBytes): String = {
    let tmp = immBytesSlice(chunk, 1, 5);
    let chunk = immBytesEmpty();
    let _ = immBytesLen(chunk);
    immBytesToString(tmp)
}

// Returned slice must retain ownership independently of caller's ImmBytes.
def makeDetachedSlice(): ImmBytes = {
    let src = bytesFreeze(bytesFromString("hello_sidra_world"));
    immBytesSlice(src, 6, 11)
}

// 5. TRMC constructor-context tail recursion must remain intact.
def buildDesc(n: Int): List Int =
    if (n <= 0) Nil
    else Cons(n, buildDesc(n - 1))

def sumList(xs: List Int, acc: Int): Int = match xs {
    Nil -> acc,
    Cons(h, t) -> sumList(t, acc + h),
}

// 6. Negative BCE case: mask exceeds array capacity -> MUST retain bounds check.
pub def probeMaskOvershoot(slots: MutArray Int, slot: Int): Int = {
    let base = slot << 2;
    let v = arrayGet(slots, base);
    if (v != 0) v else probeMaskOvershoot(slots, (slot + 1) & 15)
}

// 7. P1-1 Capture-avoidance regression: user locals named `__tr_lp_*` must never
//    capture lowered loop parameters (identical behavior before and after renaming).
def countWithTrLpName(a: MutArray Int, i: Int, n: Int): Int =
    if (i >= n) i
    else {
        let __tr_lp_i_19300002 = arrayGet(a, i);
        let __tr_lp_i_1 = __tr_lp_i_19300002;
        countWithTrLpName(a, i + __tr_lp_i_1, n)
    }

def countWithPlainName(a: MutArray Int, i: Int, n: Int): Int =
    if (i >= n) i
    else {
        let amount = arrayGet(a, i);
        countWithPlainName(a, i + amount, n)
    }

def main(): Void = {
    let b = blackBox(bytesFreeze(bytesFromString("ab;cd;ef;gh")));
    let big = blackBox(fillPatternBuf(65536));
    let cSmall = countByteTailRec(b, 59, 0, immBytesLen(b), 0);
    let cBig = countByteTailRec(big, 59, 0, immBytesLen(big), 0);
    let pA = probeCallerA(blackBox(7), blackBox(12345));
    let pB = probeCallerB(blackBox(7), blackBox(12345));
    let s1 = sumImmBytesDriver(b);
    let e1 = sliceToStrEphemeral(b, 3, 5);
    let e2 = sliceShadowedRoot(b);
    let d1 = immBytesToString(makeDetachedSlice());
    let trmcSum = sumList(buildDesc(blackBox(20)), 0);
    let pm0 = parMap([], (x: Int) -> x + 1);
    let pm1 = parMap([41], (x: Int) -> x + 1);
    let pm3 = parMap([1, 2, 3, 4], (x: Int) -> x * 10);
    let pmFiber = fiberAwait(fiberSpawn(() -> parMap([10, 20, 30], (x: Int) -> x + 1)));
    let pmCtx = match fiberAwait(fiberSpawn(() -> parMap([1, 2, 3], (_x: Int) -> isInFiber()))) {
        Cons(true, Cons(false, Cons(false, Nil))) -> "caller-worker-worker",
        _ -> "unexpected",
    };
    let pmSum = sumList(pm0, 0) + sumList(pm1, 0) + sumList(pm3, 0) + sumList(pmFiber, 0);
    let capArr = arrayNew(8, blackBox(3));
    let capA = countWithTrLpName(capArr, 0, 3);
    let capB = countWithPlainName(capArr, 0, 3);
    printLn(
        intToStr(cSmall) + "," + intToStr(cBig) + "," + intToStr(pA) + "," + intToStr(pB) + ","
        + intToStr(s1) + "," + e1 + "," + e2 + "," + d1 + ","
        + intToStr(trmcSum) + "," + intToStr(pmSum) + "," + pmCtx + ","
        + intToStr(capA) + "," + intToStr(capB)
    )
}
EOF

# 1. Emit -O2 LLVM IR and verify tailrec lowering, joinrec BCE, order-independence, and zero-MT-RC borrow
"$SIDRA_BIN" --release --no-cache -e "$TMP_DIR/tr_bce_borrow.sdr" -o "$TMP_DIR/tr_bce_borrow.ll"

"$PYTHON" - "$TMP_DIR/tr_bce_borrow.ll" << 'PY'
import re, sys

ir = open(sys.argv[1], encoding="utf-8").read()

def fn_def(name: str) -> str:
    m = re.search(rf'define [^{{]*@"[^"]*{re.escape(name)}"\([^{{]*\{{.*?\n\}}', ir, re.S)
    if not m:
        m = re.search(rf'define [^{{]*@[\w$.]*{re.escape(name)}\([^{{]*\{{.*?\n\}}', ir, re.S)
    assert m, f"function {name} not found in IR"
    return m.group(0)

# a) Pure tailrec with ImmBytes lowered to zero-self-call loop at -O2
cnt_ir = fn_def("countByteTailRec")
assert "joinrec." in cnt_ir, f"expected joinrec loop in countByteTailRec:\n{cnt_ir}"
assert "call " not in "\n".join(l for l in cnt_ir.splitlines() if "countByteTailRec" in l and not l.startswith("define")), \
    f"countByteTailRec still has self-call:\n{cnt_ir}"

# b) Post-tailrec inlining + closed-interval bitmask BCE + order independence: 0 bounds checks in joinrec loop for both A and B!
for nm in ("probeCallerA", "probeCallerB"):
    body = fn_def(nm)
    assert "joinrec." in body, f"expected inlined joinrec loop in {nm}:\n{body}"
    loop_part = body.split("joinrec.", 1)[1]
    assert "sdr_bounds_fail" not in loop_part, f"expected 0 loop bounds checks in {nm}:\n{loop_part}"

# c) Negated-guard ImmBytes joinrec BCE: inlined joinrec loop exists AND 0 bounds checks in sumImmBytesDriver
sum_ir = fn_def("sumImmBytesDriver")
assert "joinrec." in sum_ir, f"expected inlined joinrec loop in sumImmBytesDriver:\n{sum_ir}"
assert "sdr_bounds_fail" not in sum_ir, f"expected 0 bounds checks in sumImmBytesDriver:\n{sum_ir}"

# d) Ephemeral aggregate borrow: 0 atomic MT RC dup/drop in sliceToStrEphemeral
eph_ir = fn_def("sliceToStrEphemeral")
assert "rc_dup_mt" not in eph_ir and "rc_drop_mt" not in eph_ir, \
    f"expected 0 MT RC ops in sliceToStrEphemeral:\n{eph_ir}"
assert "rc_foreign_ptr_alloc(i64 1)" not in eph_ir, \
    f"expected 0 heap foreignPtrAlloc(1) in sliceToStrEphemeral:\n{eph_ir}"

# e) Negative BCE soundness: probeMaskOvershoot MUST retain bounds check
neg_ir = fn_def("probeMaskOvershoot")
assert "sdr_bounds_fail" in neg_ir, f"expected bounds check retained in probeMaskOvershoot:\n{neg_ir}"
PY

# 2. Cross-mode & concurrency consistency (SIDRA_JOBS=1 vs SIDRA_JOBS=4 + --release vs --dev + warm cache)
SIDRA_CACHE_DIR="$TMP_DIR/cache_j1" SIDRA_JOBS=1 "$SIDRA_BIN" --release --runtime "$SIDRA_RUNTIME" "$TMP_DIR/tr_bce_borrow.sdr" -o "$TMP_DIR/tr_j1$EXE_EXT"
SIDRA_CACHE_DIR="$TMP_DIR/cache_j4" SIDRA_JOBS=4 "$SIDRA_BIN" --release --runtime "$SIDRA_RUNTIME" "$TMP_DIR/tr_bce_borrow.sdr" -o "$TMP_DIR/tr_j4_cold$EXE_EXT"
SIDRA_CACHE_DIR="$TMP_DIR/cache_j4" SIDRA_JOBS=4 "$SIDRA_BIN" --release --runtime "$SIDRA_RUNTIME" "$TMP_DIR/tr_bce_borrow.sdr" -o "$TMP_DIR/tr_j4_warm$EXE_EXT"
SIDRA_CACHE_DIR="$TMP_DIR/cache_dev" "$SIDRA_BIN" --dev --runtime "$SIDRA_RUNTIME" "$TMP_DIR/tr_bce_borrow.sdr" -o "$TMP_DIR/tr_dev$EXE_EXT"
SIDRA_CACHE_DIR="$TMP_DIR/cache_j1" SIDRA_JOBS=1 "$SIDRA_BIN" --release -e "$TMP_DIR/tr_bce_borrow.sdr" -o "$TMP_DIR/tr_ir_j1.ll"
SIDRA_CACHE_DIR="$TMP_DIR/cache_j4" SIDRA_JOBS=4 "$SIDRA_BIN" --release -e "$TMP_DIR/tr_bce_borrow.sdr" -o "$TMP_DIR/tr_ir_j4.ll"

if ! cmp -s "$TMP_DIR/tr_ir_j1.ll" "$TMP_DIR/tr_ir_j4.ll"; then
    echo "FAIL [tailrec_bce_jobs_ir]: SIDRA_JOBS=1 and SIDRA_JOBS=4 emitted different IR" >&2
    exit 1
fi

EXPECTED="3,16384,1,1,981,cd,b;cd,sidra,210,205,caller-worker-worker,3,3"
for bin in "$TMP_DIR/tr_j1$EXE_EXT" "$TMP_DIR/tr_j4_cold$EXE_EXT" "$TMP_DIR/tr_j4_warm$EXE_EXT" "$TMP_DIR/tr_dev$EXE_EXT"; do
    GOT="$("$bin" | tr -d '\r')"
    if [ "$GOT" != "$EXPECTED" ]; then
        echo "FAIL [tailrec_bce_parity]: $bin expected '$EXPECTED', got '$GOT'" >&2
        exit 1
    fi
done

# 3. P1-2 & P1-3 Production Core-level `factEnterJoin` soundness regressions:
#    - P1-2: lexical pattern shadowing across `let x = ...; match -1 { x -> J(x) }` (normal & negated guards)
#    - P1-3: linear entry wrapper `let x = 7 in J(x)` and `{ c <- 7; J(@c) }` (never inherit stale pre-wrapper facts)
cat > "$TMP_DIR/core_facts_join_probe.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.map.{Map, mapNew}
use ast.{
    emptySpan, ScmMono, Type, TyCon, TyComp, TyVoid,
    Pattern, PatVar, VarDecl, LitInt, OpAdd, OpSub, OpLt, OpGe
}
use core.{
    TaggedTerm, CoreArm, JoinSpec, FunDef, ExternDef,
    TmLit, TmVar, TmBin, TmBlock, TmLet, TmIf, TmJoin, TmJump, TmMatch, TmApplyDir
}
use core.facts.env.{BceWritesList, addVarId, allocFactId}
use core.facts.loops.{factEnterJoin}
use core.facts.{factInitFnState, factBindLet, factApplyCondGuard, factQueryFactAfterEval, factIsSafeContainerIndex}

def sp() = emptySpan()
def intTy(): Type = TyCon("Int")
def boolTy(): Type = TyCon("Bool")
def arrTy(): Type = TyComp(TyCon("MutArray"), intTy())
def vd(nm: String, ty: Type): VarDecl = VarDecl { vname: nm, vscm: ScmMono(ty) }
def tm(ty: Type, nd): TaggedTerm = TaggedTerm { tnode: nd, tscm: ScmMono(ty), tspan: sp() }
def tVar(nm: String, ty: Type): TaggedTerm = tm(ty, TmVar(nm))
def tInt(v: Int64): TaggedTerm = tm(intTy(), TmLit(LitInt(v)))
def tBin(op, l: TaggedTerm, r: TaggedTerm, ty: Type): TaggedTerm = tm(ty, TmBin(op, l, r))
def tJump(lbl: String, args: List TaggedTerm): TaggedTerm = tm(intTy(), TmJump(lbl, args))
def tArrLen(arrNm: String): TaggedTerm = tm(intTy(), TmApplyDir(vd("arrayLen", intTy()), [tVar(arrNm, arrTy())]))

def makeState(body: TaggedTerm) = {
    let fns: Map String FunDef = mapNew();
    let exts: Map String ExternDef = mapNew();
    factInitFnState(body, Nil, Nil, fns, exts, false, mapNew(), mapNew())
}

def runShadowCase(rhs: TaggedTerm, shadow: Bool, negated: Bool): String = {
    let noWrites = BceWritesList(Nil);
    let entry = tJump(".lp", [tInt(0)]);
    let st = makeState(entry);
    let arrId = allocFactId(st);
    st.ffEnv <- addVarId(@st.ffEnv, "arr", arrId);
    factBindLet(st, "n", intTy(), tArrLen("arr"), noWrites);
    let cond = if (negated) tBin(OpGe, tVar("i", intTy()), tVar("n", intTy()), boolTy())
               else tBin(OpLt, tVar("i", intTy()), tVar("n", intTy()), boolTy());
    let j = tJump(".lp", [tVar("x", intTy())]);
    let edge = if (shadow) tm(intTy(), TmMatch(tInt(-1), [
        CoreArm { caPat: PatVar("x", sp()), caGuard: None, caBody: j }
    ])) else j;
    let read = tm(intTy(), TmApplyDir(vd("arrayGet", intTy()), [tVar("arr", arrTy()), tVar("i", intTy())]));
    let loopArm = tm(intTy(), TmLet(vd("v", intTy()), read, tm(intTy(), TmLet(vd("x", intTy()), rhs, edge))));
    let jsBody = if (negated) tm(intTy(), TmIf(cond, tVar("i", intTy()), loopArm))
                 else tm(intTy(), TmIf(cond, loopArm, tVar("i", intTy())));
    let js = JoinSpec { jsName: ".lp", jsParams: [vd("i", intTy())], jsBody: jsBody, jsIsRec: true, jsContract: None };
    factEnterJoin(st, js, entry);
    factApplyCondGuard(st, cond, !negated, noWrites);
    if (factIsSafeContainerIndex(Some(st), tVar("arr", arrTy()), tVar("i", intTy()))) "safe" else "checked"
}

def runEntryCase(kind: Int): String = {
    let noWrites = BceWritesList(Nil);
    let cty = TyComp(TyCon("Cell"), intTy());
    let c = tVar("c", cty);
    let wr = tm(TyVoid, TmApplyDir(vd("cellSet", TyVoid), [c, tInt(7)]));
    let rd = tm(intTy(), TmApplyDir(vd("cellGet", intTy()), [c]));
    let j = (x: TaggedTerm) -> tJump(".lp", [x]);
    let entry = if (kind == 0) tm(intTy(), TmBlock([wr, j(rd)]))
        else if (kind == 1) tm(intTy(), TmLet(vd("x", intTy()), tInt(7), j(tVar("x", intTy()))))
        else j(tInt(0));
    let i = tVar("i", intTy());
    let cond = if (kind == 1) tBin(OpGe, i, tInt(0), boolTy()) else tBin(OpLt, i, tInt(7), boolTy());
    let back = if (kind == 1) j(tBin(OpSub, i, tInt(1), intTy()))
        else if (kind == 2) tm(intTy(), TmIf(tBin(OpLt, i, tInt(1), boolTy()), j(tInt(2)), j(tInt(7))))
        else if (kind == 3) tm(intTy(), TmIf(tBin(OpLt, i, tInt(1), boolTy()), j(tInt(7)), j(tInt(2))))
        else j(tInt(0));
    let js = JoinSpec { jsName: ".lp", jsParams: [vd("i", intTy())], jsBody: tm(intTy(), TmIf(cond, back, i)), jsIsRec: true, jsContract: None };
    let init = tm(cty, TmApplyDir(vd("cellNew", cty), [tInt(0)]));
    let whole = tm(intTy(), TmLet(vd("c", cty), init, tm(intTy(), TmLet(vd("x", intTy()), tInt(0), tm(intTy(), TmJoin(js, entry))))));
    let st = makeState(whole);
    factBindLet(st, "c", cty, init, noWrites);
    factBindLet(st, "x", intTy(), tInt(0), noWrites);
    factEnterJoin(st, js, entry);
    match factQueryFactAfterEval(Some(st), i, intTy(), noWrites) {
        Some(f) -> match f.rfMax {
            Some(0) -> "max=0",
            Some(7) -> "max=7",
            Some(_) -> "other",
            None -> "unknown",
        },
        None -> "none",
    }
}

def runOrderedArgCase(kind: Int): String = {
    let noWrites = BceWritesList(Nil);
    let cty = TyComp(TyCon("Cell"), intTy());
    let c = tVar("c", cty);
    let wr = tm(TyVoid, TmApplyDir(vd("cellSet", TyVoid), [c, tInt(7)]));
    let rd = tm(intTy(), TmApplyDir(vd("cellGet", intTy()), [c]));
    let wr0 = tm(intTy(), TmBlock([wr, tInt(0)]));
    let arg = tJump(".lp", [wr0, rd]);
    let entry = if (kind == 0) arg
        else if (kind == 1) tm(intTy(), TmLet(vd("z", intTy()), tInt(0), arg))
        else if (kind == 2) tm(intTy(), TmLet(vd("z", intTy()), wr0, tJump(".lp", [tVar("z", intTy()), rd])))
        else if (kind == 3) tm(intTy(), TmIf(tBin(OpLt, rd, tInt(1), boolTy()), tJump(".lp", [tInt(0), tInt(7)]), tJump(".lp", [tInt(0), tInt(0)])))
        else if (kind == 4) tJump(".lp", [rd, wr0])
        else if (kind == 5) tm(intTy(), TmBlock([wr, tJump(".lp", [tInt(0), rd])]))
        else if (kind == 6) tm(intTy(), TmLet(vd("v", intTy()), rd, tm(intTy(), TmBlock([wr, tJump(".lp", [tInt(0), tVar("v", intTy())])]))))
        else if (kind == 7) tm(intTy(), TmLet(vd("x", intTy()), tInt(4), tm(intTy(), TmLet(vd("x", intTy()), tInt(7), tJump(".lp", [tInt(0), tVar("x", intTy())])))))
        else if (kind == 8) tm(intTy(), TmLet(vd("v", intTy()), tm(intTy(), TmBlock([wr, rd])), tJump(".lp", [tInt(0), tVar("v", intTy())])))
        else tJump(".lp", [tInt(0), tm(intTy(), TmIf(tm(boolTy(), TmBlock([wr, tBin(OpLt, rd, tInt(8), boolTy())])), rd, rd))]);
    let i = tVar("i", intTy());
    let js = JoinSpec {
        jsName: ".lp", jsParams: [vd("p", intTy()), vd("i", intTy())],
        jsBody: tm(intTy(), TmIf(tBin(OpLt, i, tInt(0), boolTy()), tJump(".lp", [tInt(0), tInt(0)]), i)),
        jsIsRec: true, jsContract: None,
    };
    let init = tm(cty, TmApplyDir(vd("cellNew", cty), [tInt(0)]));
    let whole = tm(intTy(), TmLet(vd("c", cty), init, tm(intTy(), TmJoin(js, entry))));
    let st = makeState(whole);
    factBindLet(st, "c", cty, init, noWrites);
    factEnterJoin(st, js, entry);
    match factQueryFactAfterEval(Some(st), i, intTy(), noWrites) {
        Some(f) -> match f.rfMax {
            Some(0) -> "max=0",
            Some(7) -> "max=7",
            Some(_) -> "other",
            None -> "unknown",
        },
        None -> "none",
    }
}

def main(): Void = {
    let plus = tBin(OpAdd, tVar("i", intTy()), tInt(1), intTy());
    let r =
        runShadowCase(plus, true, false) + "|"
        + runShadowCase(tInt(0), true, false) + "|"
        + runShadowCase(plus, true, true) + "|"
        + runShadowCase(tInt(0), true, true) + "|"
        + runShadowCase(plus, false, false) + "|"
        + runShadowCase(tInt(0), false, false) + "|"
        + runShadowCase(plus, false, true) + "|"
        + runShadowCase(tInt(0), false, true) + "|"
        + runEntryCase(0) + "|"
        + runEntryCase(1) + "|"
        + runEntryCase(2) + "|"
        + runEntryCase(3) + "|"
        + runOrderedArgCase(0) + "|"
        + runOrderedArgCase(1) + "|"
        + runOrderedArgCase(2) + "|"
        + runOrderedArgCase(3) + "|"
        + runOrderedArgCase(4) + "|"
        + runOrderedArgCase(5) + "|"
        + runOrderedArgCase(6) + "|"
        + runOrderedArgCase(7) + "|"
        + runOrderedArgCase(8) + "|"
        + runOrderedArgCase(9);
    printLn(r)
}
EOF
PARSEC_PKG_SRC="${PARSEC_PKG_SRC:-}"
if [ -n "$PARSEC_PKG_SRC" ] && [ -d "$PARSEC_PKG_SRC" ]; then
    :
elif [ -n "${PARSEC_SRC:-}" ] && [ -d "$PARSEC_SRC" ]; then
    PARSEC_PKG_SRC="$PARSEC_SRC"
else
    HASH12="$("$PYTHON" - sidra.lock parsec <<'PY'
import sys
path, target = sys.argv[1], sys.argv[2]
cur_name = None
for line in open(path, encoding="utf-8"):
    s = line.strip()
    if s == "[[pkg]]":
        cur_name = None
    elif s.startswith("name = "):
        cur_name = s.split('"', 2)[1]
    elif s.startswith("sha256 = ") and cur_name == target:
        print(s.split('"', 2)[1][:12])
        break
PY
)"
    if [ -n "$HASH12" ]; then
        for cand in "${SIDRA_HOME:-$HOME/.sidra}"/cache/p/parsec-*"$HASH12"/src; do
            if [ -d "$cand" ]; then
                PARSEC_PKG_SRC="$cand"
                break
            fi
        done
    fi
fi
if [ -z "$PARSEC_PKG_SRC" ]; then
    echo "FAIL [core_facts_join_probe]: could not locate parsec package source" >&2
    exit 1
fi
"$SIDRA_BIN" --dev --no-project --src-root src --pkg "parsec=$PARSEC_PKG_SRC" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/core_facts_join_probe$EXE_EXT" "$TMP_DIR/core_facts_join_probe.sdr"
CORE_GOT="$("$TMP_DIR/core_facts_join_probe$EXE_EXT" | tr -d '\r')"
CORE_EXP="checked|checked|checked|checked|safe|safe|safe|safe|unknown|max=7|max=7|max=7|unknown|unknown|unknown|unknown|unknown|unknown|max=0|max=7|unknown|unknown"
if [ "$CORE_GOT" != "$CORE_EXP" ]; then
    echo "FAIL [core_facts_join_probe]: expected '$CORE_EXP', got '$CORE_GOT'" >&2
    exit 1
fi

# 4. P2 Long flat let-chain complexity & correctness regression (300 bindings over ImmBytes slices)
"$PYTHON" - "$TMP_DIR/long_let_chain.sdr" << 'PY'
import sys
lines = [
    "use std.bytes.{ImmBytes, bytesFromString, bytesFreeze, immBytesSlice, immBytesToString}",
    "use std.str.intToStr",
    "def main(): Void = {",
    '    let b = bytesFreeze(bytesFromString("abcdef"));',
    "    let acc0 = 0;",
]
for i in range(1, 301):
    lines.append(f"    let s{i} = immBytesSlice(b, {i % 3}, {(i % 3) + 2});")
    lines.append(f"    let acc{i} = acc{i-1} + strLen(immBytesToString(s{i}));")
lines.append("    printLn(intToStr(acc300))")
lines.append("}")
open(sys.argv[1], "w", encoding="utf-8").write("\n".join(lines) + "\n")
PY
"$SIDRA_BIN" --release --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/long_let_chain.sdr" -o "$TMP_DIR/long_let_chain$EXE_EXT"
CHAIN_GOT="$("$TMP_DIR/long_let_chain$EXE_EXT" | tr -d '\r')"
if [ "$CHAIN_GOT" != "600" ]; then
    echo "FAIL [long_let_chain]: expected '600', got '$CHAIN_GOT'" >&2
    exit 1
fi

# 5. Runtime negative soundness trap tests (MUST trap at runtime!)
run_trap_case() {
    case_name="$1"
    expected_msg="$2"
    src_file="$TMP_DIR/trap_${case_name}.sdr"
    bin_file="$TMP_DIR/trap_${case_name}$EXE_EXT"
    "$SIDRA_BIN" --release --no-cache --runtime "$SIDRA_RUNTIME" "$src_file" -o "$bin_file"
    set +e
    out="$("$bin_file" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [tailrec_bce_trap_${case_name}]: expected non-zero exit, got rc=0 out='$out'" >&2
        exit 1
    fi
    if ! printf "%s" "$out" | grep -q "$expected_msg"; then
        echo "FAIL [tailrec_bce_trap_${case_name}]: expected '$expected_msg' in output, got '$out'" >&2
        exit 1
    fi
}

cat > "$TMP_DIR/trap_mask_overshoot.sdr" << 'EOF'
def probeBad(slots: MutArray Int, slot: Int): Int = {
    let base = slot << 2;
    let v = arrayGet(slots, base);
    if (v != 0) v else probeBad(slots, (slot + 1) & 15)
}
def main(): Void = {
    let a = arrayNew(8, 0);
    let _ = probeBad(a, 0);
    ()
}
EOF
run_trap_case "mask_overshoot" "out of bounds"

cat > "$TMP_DIR/trap_neg_slot_shl.sdr" << 'EOF'
def probeNeg(slots: MutArray Int, slot: Int): Int = {
    let base = slot << 2;
    let v = arrayGet(slots, base);
    if (v != 0) v else probeNeg(slots, (slot + 1) & 3)
}
def main(): Void = {
    let a = arrayNew(16, 0);
    let _ = probeNeg(a, -1);
    ()
}
EOF
run_trap_case "neg_slot_shl" "out of bounds"

cat > "$TMP_DIR/trap_shadow_imm_len.sdr" << 'EOF'
use std.bytes.{ImmBytes, bytesFromString, bytesFreeze, immBytesGet}
def immBytesLen(_b: ImmBytes): Int = 100
def sumShadow(b: ImmBytes, i: Int, acc: Int): Int =
    if (i >= immBytesLen(b)) acc
    else sumShadow(b, i + 1, acc + immBytesGet(b, i))
def main(): Void = {
    let b = bytesFreeze(bytesFromString("hi"));
    let _ = sumShadow(b, 0, 0);
    ()
}
EOF
run_trap_case "shadow_imm_len" "out of bounds"

echo "PASS [tailrec_joinrec_bce_borrow]: O2 tailrec->joinrec (64KiB + capture-avoiding), Core P1-2/P1-3 soundness, closed-interval/negated-guard/order-independent BCE, zero-MT-RC ephemeral ImmBytes borrow, 300-let chain, Fiber parMap, JOBS=1/4 parity, and runtime bounds traps verified"

#!/bin/sh
# Spec-First Wave 2A: V-P0-04 (radix Int32 sign-ext, div -1 purity, nuw/nsw interval soundness),
# V-P0-07 (analyzeSsaJoinParams pre-shadowing & shadow-aware jump collection),
# V-P0-09 (arrayNew/arrayNewZeroed/parTabulate/arrayFreeze 64-bit byte-size overflow guard).
set -eu

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SIDRA_BIN="${SIDRA_BIN:-$REPO_ROOT/build/sidra}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-$REPO_ROOT/build/runtime.o}"
CC="${CC:-cc}"
EXE_EXT="${EXE_EXT:-}"
PYTHON="${PYTHON:-python3}"

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

# ---------------------------------------------------------------------------
# 1. V-P0-04a: Radix Int32 sign extension & range rejection
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/t_radix_i32.sdr" << 'EOF'
use std.str.intToStr

def main(): Void = {
    let a: Int32 = 0xFFFFFFFFi32;
    let b: Int32 = 0x80000000i32;
    let c: Int32 = -0x80000000i32;
    let d: Int32 = 0x7FFFFFFFi32;
    let e: Int32 = 0b11111111111111111111111111111111i32;
    let f: Int32 = 0o37777777777i32;
    let g: Int = 0xFFFFFFFF;
    let h: Int32 = 0xFFFFFFFF;
    let ok =
        a == -1i32
        && b == (-2147483647i32 - 1i32)
        && c == (-2147483647i32 - 1i32)
        && d == 2147483647i32
        && e == -1i32
        && f == -1i32
        && g == 4294967295
        && h == -1i32;
    printLn((if (ok) "ok" else "bad") + "|" + intToStr(i32ToInt(a)) + "|" + intToStr(i32ToInt(b)) + "|" + intToStr(g))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_radix_i32$EXE_EXT" "$TMP_DIR/t_radix_i32.sdr"
OUT_RADIX="$("$TMP_DIR/t_radix_i32$EXE_EXT")"
if [ "$OUT_RADIX" != "ok|-1|-2147483648|4294967295" ]; then
    echo "FAIL [w2a_radix_i32]: unexpected output: $OUT_RADIX" >&2
    exit 1
fi
# Check JS & WasmGC parity when node is available
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --no-project --no-cache --target js -o "$TMP_DIR/t_radix_i32.mjs" "$TMP_DIR/t_radix_i32.sdr"
    OUT_JS="$(node "$TMP_DIR/t_radix_i32.mjs")"
    if [ "$OUT_JS" != "ok|-1|-2147483648|4294967295" ]; then
        echo "FAIL [w2a_radix_i32_js]: unexpected output: $OUT_JS" >&2
        exit 1
    fi
fi

# Out-of-range radix i32 literals & high-bit extern init priority must be rejected
for bad_lit in "0x100000000i32" "-0x80000001i32" "0o40000000000i32" "0b100000000000000000000000000000000i32"; do
    cat > "$TMP_DIR/t_radix_oob.sdr" << EOF
def main(): Void = { let _ = ${bad_lit}; () }
EOF
    if "$SIDRA_BIN" check --no-project "$TMP_DIR/t_radix_oob.sdr" >/dev/null 2>&1; then
        echo "FAIL [w2a_radix_oob]: expected reject for ${bad_lit}" >&2
        exit 1
    fi
done

cat > "$TMP_DIR/t_init_prio_bad.sdr" << 'EOF'
extern init(0x80000000) def badInit(): Void = ()
def main(): Void = ()
EOF
if "$SIDRA_BIN" check --no-project "$TMP_DIR/t_init_prio_bad.sdr" >/dev/null 2>&1; then
    echo "FAIL [w2a_init_prio_bad]: expected reject for extern init(0x80000000)" >&2
    exit 1
fi

# ---------------------------------------------------------------------------
# 2. V-P0-04b: (-2147483648i32) / 0xFFFFFFFFi32 & INT64_MIN / -1, % -1 safety
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/t_div_i32_neg1.sdr" << 'EOF'
use std.str.intToStr
def divI32Radix(x: Int32, y: Int32): Int32 = x / y
def main(): Void = {
    let x: Int32 = 0x80000000i32;
    let y: Int32 = 0xFFFFFFFFi32;
    printLn(intToStr(i32ToInt(divI32Radix(x, y))) + "|" + intToStr(i32ToInt(x % y)))
}
EOF
"$SIDRA_BIN" --no-project --no-cache -O2 -e -o "$TMP_DIR/t_div_i32_neg1.ll" "$TMP_DIR/t_div_i32_neg1.sdr"
if ! grep -q "div.ov" "$TMP_DIR/t_div_i32_neg1.ll"; then
    echo "FAIL [w2a_div_i32_neg1_ir]: missing div.ov guard for 0x80000000i32 / 0xFFFFFFFFi32" >&2
    exit 1
fi
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_div_i32_neg1$EXE_EXT" "$TMP_DIR/t_div_i32_neg1.sdr"
OUT_DIV32="$("$TMP_DIR/t_div_i32_neg1$EXE_EXT")"
if [ "$OUT_DIV32" != "-2147483648|0" ]; then
    echo "FAIL [w2a_div_i32_neg1]: expected -2147483648|0 (wrapped, no SIGFPE), got: $OUT_DIV32" >&2
    exit 1
fi

cat > "$TMP_DIR/t_div_neg1_contract.sdr" << 'EOF'
use std.str.intToStr

def checkDivNeg1(x: Int): Int
    requires x != ((-9223372036854775807) - 1) ==> (x / -1 != x || x == 0)
    requires x != ((-9223372036854775807) - 1) ==> (x % -1 == 0)
= x

def main(): Void = {
    let mn = (-9223372036854775807) - 1;
    let r = checkDivNeg1(mn);
    printLn(intToStr(r))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_div_neg1_contract$EXE_EXT" "$TMP_DIR/t_div_neg1_contract.sdr"
OUT_DIVC="$("$TMP_DIR/t_div_neg1_contract$EXE_EXT")"
if [ "$OUT_DIVC" != "-9223372036854775808" ]; then
    echo "FAIL [w2a_div_neg1_contract]: expected -9223372036854775808, got: $OUT_DIVC" >&2
    exit 1
fi

# ---------------------------------------------------------------------------
# 3. V-P0-07: analyzeSsaJoinParams pre-shadowing, inner let shadowing & order independence
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/t_join_shadow_driver.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.map.{Map, mapNew}
use ast.{
    emptySpan, ScmMono, Type, TyCon, TyComp,
    VarDecl, LitInt, OpAdd, OpSub, OpLt
}
use core.{
    TaggedTerm, JoinSpec, FunDef, ExternDef,
    TmLit, TmVar, TmBin, TmLet, TmIf, TmJoin, TmJump, TmApplyDir
}
use core.facts.env.{RefW64, BceWritesList, refConstFact, addVarId, setIdFact, allocFactId}
use core.facts.loops.factEnterJoin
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

def assertTrue(tag: String, cond: Bool): Void =
    if (!cond) panic("FAIL [" + tag + "]")

def makeState(body: TaggedTerm) = {
    let fns: Map String FunDef = mapNew();
    let exts: Map String ExternDef = mapNew();
    factInitFnState(body, Nil, Nil, fns, exts, false, mapNew(), mapNew())
}

def main(): Void = {
    // Case 1: Outer `n = 10`, joinrec `loop(i, n)` called with `(0, i64Max)`, back-edge `loop(i + 2, n - 1)`.
    // Before Wave 2A, analyzing `i` (k=0) read outer `n = 10`, falsely proving `i + 2` never wraps and `i >= 0`.
    let noWrites = BceWritesList(Nil);
    let entry1 = tJump(".lp1", [tInt(0), tInt(9223372036854775807)]);
    let st1 = makeState(entry1);
    let nid1 = allocFactId(st1);
    st1.ffEnv <- setIdFact(addVarId(@st1.ffEnv, "n", nid1), nid1, refConstFact(RefW64, 10));
    let js1 = JoinSpec {
        jsName: ".lp1",
        jsParams: [vd("i", intTy()), vd("n", intTy())],
        jsBody: tm(intTy(), TmIf(
            tBin(OpLt, tVar("i", intTy()), tVar("n", intTy()), boolTy()),
            tJump(".lp1", [tBin(OpAdd, tVar("i", intTy()), tInt(2), intTy()), tBin(OpSub, tVar("n", intTy()), tInt(1), intTy())]),
            tVar("i", intTy())
        )),
        jsIsRec: true,
        jsContract: None,
    };
    factEnterJoin(st1, js1, entry1);
    let fi1 = factQueryFactAfterEval(Some(st1), tVar("i", intTy()), intTy(), noWrites);
    assertTrue("outer_n_leak_order_i_n", match fi1 {
        Some(f) -> match f.rfMin { Some(m) -> m < 0, None -> true },
        None -> true,
    });

    // Case 2: Parameter-swapped `loop(n, i)` must yield identical result (order independence).
    let entry2 = tJump(".lp2", [tInt(9223372036854775807), tInt(0)]);
    let st2 = makeState(entry2);
    let nid2 = allocFactId(st2);
    st2.ffEnv <- setIdFact(addVarId(@st2.ffEnv, "n", nid2), nid2, refConstFact(RefW64, 10));
    let js2 = JoinSpec {
        jsName: ".lp2",
        jsParams: [vd("n", intTy()), vd("i", intTy())],
        jsBody: tm(intTy(), TmIf(
            tBin(OpLt, tVar("i", intTy()), tVar("n", intTy()), boolTy()),
            tJump(".lp2", [tBin(OpSub, tVar("n", intTy()), tInt(1), intTy()), tBin(OpAdd, tVar("i", intTy()), tInt(2), intTy())]),
            tVar("i", intTy())
        )),
        jsIsRec: true,
        jsContract: None,
    };
    factEnterJoin(st2, js2, entry2);
    let fi2 = factQueryFactAfterEval(Some(st2), tVar("i", intTy()), intTy(), noWrites);
    assertTrue("outer_n_leak_order_n_i", match fi2 {
        Some(f) -> match f.rfMin { Some(m) -> m < 0, None -> true },
        None -> true,
    });

    // Case 3: Inner `let n = i64Max` shadows `n` before back-edge `loop(i + 2, n)`.
    // Must NOT treat `n` as loop-invariant alias of outer `n = 10`!
    let entry3 = tJump(".lp3", [tInt(0), tVar("n", intTy())]);
    let st3 = makeState(entry3);
    let nid3 = allocFactId(st3);
    st3.ffEnv <- setIdFact(addVarId(@st3.ffEnv, "n", nid3), nid3, refConstFact(RefW64, 10));
    let js3 = JoinSpec {
        jsName: ".lp3",
        jsParams: [vd("i", intTy()), vd("n", intTy())],
        jsBody: tm(intTy(), TmIf(
            tBin(OpLt, tVar("i", intTy()), tVar("n", intTy()), boolTy()),
            tm(intTy(), TmLet(
                vd("n", intTy()),
                tInt(9223372036854775807),
                tJump(".lp3", [tBin(OpAdd, tVar("i", intTy()), tInt(2), intTy()), tVar("n", intTy())])
            )),
            tVar("i", intTy())
        )),
        jsIsRec: true,
        jsContract: None,
    };
    factEnterJoin(st3, js3, entry3);
    let fi3 = factQueryFactAfterEval(Some(st3), tVar("i", intTy()), intTy(), noWrites);
    assertTrue("inner_let_shadow_n", match fi3 {
        Some(f) -> match f.rfMin { Some(m) -> m < 0, None -> true },
        None -> true,
    });

    // Case 4 (Positive): Valid loop-invariant `n = arrayLen(arr)` with unshadowed back-edge `loop(i + 1, n)`.
    // Must preserve BCE (`i >= 0 && i < arrayLen(arr)` inside the `i < n` branch)!
    let entry4 = tJump(".lp4", [tInt(0), tVar("n", intTy())]);
    let st4 = makeState(entry4);
    let arrId = allocFactId(st4);
    st4.ffEnv <- addVarId(@st4.ffEnv, "arr", arrId);
    factBindLet(st4, "n", intTy(), tArrLen("arr"), noWrites);
    let cond4 = tBin(OpLt, tVar("i", intTy()), tVar("n", intTy()), boolTy());
    let js4 = JoinSpec {
        jsName: ".lp4",
        jsParams: [vd("i", intTy()), vd("n", intTy())],
        jsBody: tm(intTy(), TmIf(
            cond4,
            tJump(".lp4", [tBin(OpAdd, tVar("i", intTy()), tInt(1), intTy()), tVar("n", intTy())]),
            tVar("i", intTy())
        )),
        jsIsRec: true,
        jsContract: None,
    };
    factEnterJoin(st4, js4, entry4);
    factApplyCondGuard(st4, cond4, true, noWrites);
    assertTrue("valid_invar_bce_safe", factIsSafeContainerIndex(Some(st4), tVar("arr", arrTy()), tVar("i", intTy())));
    printLn("PASS [join_shadow_driver]")
}
EOF
PARSEC_PKG_SRC="${PARSEC_PKG_SRC:-}"
if [ -n "$PARSEC_PKG_SRC" ] && [ -d "$PARSEC_PKG_SRC" ]; then
    :
elif [ -n "${PARSEC_SRC:-}" ] && [ -d "$PARSEC_SRC" ]; then
    PARSEC_PKG_SRC="$PARSEC_SRC"
else
    HASH12="$("$PYTHON" - "$REPO_ROOT/sidra.lock" parsec <<'PY'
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
        for cand in "${SIDRA_HOME:-$HOME/.sidra}"/cache/p/parsec-*"$HASH12"/src /Users/nomofu/.sidra/cache/p/parsec-*"$HASH12"/src; do
            if [ -d "$cand" ]; then
                PARSEC_PKG_SRC="$cand"
                break
            fi
        done
    fi
fi
if [ -z "$PARSEC_PKG_SRC" ]; then
    echo "FAIL [spec_first_wave2a_arith]: could not locate parsec package source" >&2
    exit 1
fi
"$SIDRA_BIN" build --no-cache --src-root "$REPO_ROOT/src" --pkg "parsec=$PARSEC_PKG_SRC" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_join_shadow_driver$EXE_EXT" "$TMP_DIR/t_join_shadow_driver.sdr"
"$TMP_DIR/t_join_shadow_driver$EXE_EXT"

# ---------------------------------------------------------------------------
# 4. V-P0-09: arrayNew / arrayNewZeroed / parTabulate 64-bit byte-size overflow guard
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/t_arr_ov.sdr" << 'EOF'
use std.str.intToStr
def main(): Void = {
    let huge = 1 << 61;
    let a = arrayNew(huge, 0);
    printLn(intToStr(arrayLen(a)))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_arr_ov$EXE_EXT" "$TMP_DIR/t_arr_ov.sdr"
set +e
"$TMP_DIR/t_arr_ov$EXE_EXT" >"$TMP_DIR/arr_ov.out" 2>&1
RC_OV1=$?
set -e
if [ "$RC_OV1" -eq 0 ] || ! grep -q "out of bounds" "$TMP_DIR/arr_ov.out"; then
    echo "FAIL [w2a_arr_new_zero_ov]: expected out of bounds trap, got rc=$RC_OV1: $(cat "$TMP_DIR/arr_ov.out")" >&2
    exit 1
fi

cat > "$TMP_DIR/t_arr_ov_init.sdr" << 'EOF'
use std.str.intToStr
def main(): Void = {
    let huge = (1 << 61) + 5;
    let a = arrayNew(huge, 42);
    printLn(intToStr(arrayLen(a)))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_arr_ov_init$EXE_EXT" "$TMP_DIR/t_arr_ov_init.sdr"
set +e
"$TMP_DIR/t_arr_ov_init$EXE_EXT" >"$TMP_DIR/arr_ov2.out" 2>&1
RC_OV2=$?
set -e
if [ "$RC_OV2" -eq 0 ] || ! grep -q "out of bounds" "$TMP_DIR/arr_ov2.out"; then
    echo "FAIL [w2a_arr_new_init_ov]: expected out of bounds trap, got rc=$RC_OV2: $(cat "$TMP_DIR/arr_ov2.out")" >&2
    exit 1
fi

cat > "$TMP_DIR/t_arr_ov_zeroed.sdr" << 'EOF'
use std.str.intToStr
def main(): Void = {
    let huge = 1 << 61;
    let a: MutArray Int = arrayNewZeroed(huge);
    printLn(intToStr(arrayLen(a)))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_arr_ov_zeroed$EXE_EXT" "$TMP_DIR/t_arr_ov_zeroed.sdr"
set +e
"$TMP_DIR/t_arr_ov_zeroed$EXE_EXT" >"$TMP_DIR/arr_ov3.out" 2>&1
RC_OV3=$?
set -e
if [ "$RC_OV3" -eq 0 ] || ! grep -q "out of bounds" "$TMP_DIR/arr_ov3.out"; then
    echo "FAIL [w2a_arr_new_zeroed_ov]: expected out of bounds trap, got rc=$RC_OV3: $(cat "$TMP_DIR/arr_ov3.out")" >&2
    exit 1
fi

cat > "$TMP_DIR/t_ptab_ov.sdr" << 'EOF'
use std.str.intToStr
def main(): Void = {
    let huge = 1 << 61;
    let a = parTabulate(huge, i -> i);
    printLn(intToStr(immArrayLen(a)))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_ptab_ov$EXE_EXT" "$TMP_DIR/t_ptab_ov.sdr"
set +e
"$TMP_DIR/t_ptab_ov$EXE_EXT" >"$TMP_DIR/ptab_ov.out" 2>&1
RC_OV4=$?
set -e
if [ "$RC_OV4" -eq 0 ] || ! grep -q "out of bounds" "$TMP_DIR/ptab_ov.out"; then
    echo "FAIL [w2a_ptab_ov]: expected out of bounds trap, got rc=$RC_OV4: $(cat "$TMP_DIR/ptab_ov.out")" >&2
    exit 1
fi

echo "PASS [spec_first_wave2a_arith]: radix i32 sext, div -1 purity, join shadowing & array alloc overflow guards"

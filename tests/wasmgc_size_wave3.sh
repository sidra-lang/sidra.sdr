#!/bin/sh
# End-to-end regression suite for WasmGC Size Optimization Wave 3:
#   1. GC reference type erasure & canonical structural heap types (`$AdtBase`, `$CellAny`, `$ArrAny`,
#      tag-keyed variant RTTs, erased closure signatures & envs, bare `WTDStruct`, 1-byte `anyref` block types)
#   2. Cross-type isomorphic function merging (Dedup v2) across polymorphic containers (`List`/`Vec`/`Map`/`Option`/`Result`)
#   3. Mutually recursive ADTs, nested `Option`/`Result`, closures & `call_ref`, TRMC (uniform + heterogeneous),
#      null-preserving `ref.cast null` (`Ptr` / `Option Ptr`), `pub extern` exports, `MutArray String` host interop
#   4. Declaration/field order independence, user shadowing, `SIDRA_JOBS=1` vs `4`, and cache vs `--no-cache` determinism

set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
ABS_SIDRA_BIN="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
EXE_EXT="${EXE_EXT:-}"
PYTHON="${PYTHON:-python3}"

if ! command -v node >/dev/null 2>&1; then
    echo "SKIP [wasmgc_size_wave3]: node not found on PATH"
    exit 0
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_wgc_wave3.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

PASS=0

assert_eq() {
    name="$1"
    expected="$2"
    actual="$3"
    if [ "$expected" != "$actual" ]; then
        echo "FAIL [$name]: expected '$expected', got '$actual'" >&2
        exit 1
    fi
    echo "PASS [$name]"
    PASS=$((PASS + 1))
}

# 1. Polymorphic containers + cross-type isomorphic merging + mutually recursive ADTs +
#    closures/call_ref + TRMC (uniform & heterogeneous) + Option/Result nesting + null Ptr + pub extern
cat > "$TMP_DIR/wave3_poly_a.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.list.{listLen, listRev, listMap, listAppend, listFilter}
use std.vec.{Vec, vecNew, vecPush, vecLen, vecGetOr, vecSet}
use std.map.{Map, mapNew, mapInsert, mapGet}
use std.str.{intToStr}
use sys.ffi.{allocBytes, setByte, sliceToString}

data Color { Red, Green, Blue } : Eq

data User { uId: Int, uName: String }
data Item { iCode: Int, iLabel: String }
data TagBox { tbTag: String, tbUser: User }
data PairBox a b { PairBox(a, b) }

// Mutually recursive ADTs
data Expr {
    ELit(Int),
    EStr(String),
    EStmt(Stmt, Expr),
}

data Stmt {
    SNoop,
    SLet(String, Expr),
}

// Heterogeneous 2-hole TRMC ADT
data Path {
    PEnd(String),
    PLeft(String, Path),
    PRight(Int, Path),
}

// Non-regular / nested container stress
data Rose a { Rose(a, List (Rose a)) }

def buildPath(n: Int): Path =
    if (n <= 0) PEnd("end")
    else if ((n & 1) == 0) PLeft("L", buildPath(n - 1))
    else PRight(n, buildPath(n - 1))

def pathScore(p: Path): Int = match p {
    PEnd(s) -> strLen(s),
    PLeft(s, rest) -> strLen(s) + pathScore(rest),
    PRight(k, rest) -> k + pathScore(rest),
}

def evalExpr(e: Expr): Int = match e {
    ELit(n) -> n,
    EStr(s) -> strLen(s),
    EStmt(st, next) -> {
        let a = match st {
            SNoop -> 0,
            SLet(nm, rhs) -> strLen(nm) + evalExpr(rhs),
        };
        a + evalExpr(next)
    },
}

def roseCount(r: Rose a): Int = match r {
    Rose(_, kids) -> {
        let sum = cell 1;
        let cur = cell kids;
        while (true) {
            match @cur {
                Nil -> break,
                Cons(k, rest) -> {
                    sum <- @sum + roseCount(k);
                    cur <- rest
                },
            }
        };
        @sum
    },
}

// Higher-order closure combinators across multiple concrete GC-ref types
def applyTwice(f: a -> a, x: a): a = f(f(x))
def composeRef(f: b -> c, g: a -> b, x: a): c = f(g(x))
def wrapOpt(x: a): Option a = Some(x)
def unwrapOr(o: Option a, fallback: a): a = match o { Some(v) -> v, None -> fallback }
def mapResult(r: Result a e, f: a -> b): Result b e = match r {
    Ok(v) -> Ok(f(v)),
    Err(err) -> Err(err),
}

def bumpUser(u: User): User = User { uId: u.uId + 1, uName: u.uName + "!" }
def bumpItem(it: Item): Item = Item { iCode: it.iCode + 10, iLabel: it.iLabel + "+" }
def userToItem(u: User): Item = Item { iCode: u.uId * 2, iLabel: u.uName }
def itemToTag(it: Item): TagBox = TagBox { tbTag: it.iLabel, tbUser: User { uId: it.iCode, uName: it.iLabel } }

// Recursive self-capturing closure with multiple captured GC refs
def makeAccClosure(prefix: String, baseUser: User): Int -> String = {
    let rec = (n: Int) ->
        if (n <= 0) prefix + ":" + baseUser.uName
        else rec(n - 1) + "." + intToStr(n);
    rec
}

// Multi-field access on single-struct parameters (exercises entry-hoisted param narrowing)
def scoreUserMulti(u: User): Int =
    u.uId + strLen(u.uName) + u.uId + strLen(u.uName) + u.uId

def scoreItemMulti(it: Item): Int =
    it.iCode + strLen(it.iLabel) + it.iCode + strLen(it.iLabel) + it.iCode

pub def runWave3Suite(): String = {
    // 1. Polymorphic List/Vec/Map/Option/Result across 5+ GC-ref types
    let u1 = User { uId: 3, uName: "ada" };
    let u2 = User { uId: 5, uName: "bob" };
    let i1 = Item { iCode: 7, iLabel: "pen" };
    let i2 = Item { iCode: 9, iLabel: "cup" };
    let t1 = TagBox { tbTag: "t1", tbUser: u1 };
    let t2 = TagBox { tbTag: "t2", tbUser: u2 };

    let vs: Vec String = vecNew();
    vecPush(vs, "a"); vecPush(vs, "bb"); vecPush(vs, "ccc");
    let vu: Vec User = vecNew();
    vecPush(vu, u1); vecPush(vu, u2);
    let vi: Vec Item = vecNew();
    vecPush(vi, i1); vecPush(vi, i2);
    let vt: Vec TagBox = vecNew();
    vecPush(vt, t1); vecPush(vt, t2);
    let vp: Vec (PairBox User Item) = vecNew();
    vecPush(vp, PairBox(u1, i1)); vecPush(vp, PairBox(u2, i2));
    vecSet(vu, 0, bumpUser(vecGetOr(vu, 0, u2)));

    let ls = Cons("x", Cons("yy", Cons("zzz", Nil)));
    let lu = Cons(u1, Cons(u2, Nil));
    let li = Cons(i1, Cons(i2, Nil));
    let lt = Cons(t1, Cons(t2, Nil));
    let lLenSum = listLen(ls) + listLen(lu) + listLen(li) + listLen(lt);
    let luRev = listRev(lu);
    let liRev = listRev(li);
    let luMapped = listMap(luRev, bumpUser);
    let liMapped = listMap(liRev, bumpItem);
    let luApp = listAppend(luMapped, lu);
    let luFilt = listFilter(luApp, (u: User) -> u.uId >= 5);

    let mu: Map String User = mapNew();
    mapInsert(mu, "k1", u1);
    mapInsert(mu, "k2", u2);
    let mi: Map String Item = mapNew();
    mapInsert(mi, "k1", i1);
    mapInsert(mi, "k2", i2);
    let mt: Map String TagBox = mapNew();
    mapInsert(mt, "k1", t1);

    let uGot = unwrapOr(mapGet(mu, "k2"), u1);
    let iGot = unwrapOr(mapGet(mi, "k1"), i2);
    let tGot = unwrapOr(mapGet(mt, "k1"), t2);

    // 2. Nested Option / Result with identical payload shapes (Ok vs Err tag RTT disjointness!)
    let rOk: Result User String = Ok(u1);
    let rErr: Result User String = Err("boom");
    let rOk2 = mapResult(rOk, userToItem);
    let rErr2 = mapResult(rErr, userToItem);
    let resSum =
        (match rOk2 { Ok(it) -> it.iCode, Err(s) -> -strLen(s) })
        + (match rErr2 { Ok(it) -> it.iCode, Err(s) -> -strLen(s) });
    let optNested: Option (Option (Result String User)) = wrapOpt(wrapOpt(Err(u2)));
    let nestedScore = match optNested {
        Some(Some(Err(u))) -> u.uId,
        Some(Some(Ok(s))) -> strLen(s),
        _ -> -99,
    };

    // 3. Closures & higher-order call_ref across distinct concrete GC types
    let uTwice = applyTwice(bumpUser, u1);
    let iTwice = applyTwice(bumpItem, i1);
    let tbComp = composeRef(itemToTag, userToItem, u2);
    let recCls = makeAccClosure("go", u1);
    let clsOut = recCls(3);

    // 4. Deep TRMC (uniform listMap on 4000 nodes + heterogeneous 200-step Path)
    let big: Cell (List String) = cell Nil;
    let k = cell 0;
    while (@k < 4000) {
        big <- Cons("a", @big);
        k <- @k + 1
    };
    let bigMapped = listMap(@big, (s: String) -> s);
    let bigLen = listLen(bigMapped);
    let pScore = pathScore(buildPath(20));

    // 5. Mutually recursive ADT + Rose tree + unit enum i31ref
    let expr = EStmt(SLet("xy", ELit(10)), EStmt(SNoop, EStr("hello")));
    let eScore = evalExpr(expr);
    let rose = Rose(u1, Cons(Rose(u2, Nil), Cons(Rose(u1, Cons(Rose(u2, Nil), Nil)), Nil)));
    let rCnt = roseCount(rose);
    let colOk = if (Red == Red && Green != Blue) 1 else 0;

    // 6. Null-preserving Ptr & Option Ptr niche
    let nullP: Option Ptr = None;
    let someP: Option Ptr = Some(allocBytes(8));
    let ptrScore =
        (match nullP { None -> 1, Some(_) -> 0 })
        + (match someP {
            None -> 0,
            Some(p) -> {
                setByte(p, 0, 65);
                setByte(p, 1, 66);
                let s = sliceToString(p, 2);
                if (s == "AB") 10 else 0
            },
        });

    // 7. Entry-narrowed multi-field reads & let-narrowed reads
    let multiScore = scoreUserMulti(uGot) + scoreItemMulti(iGot) + scoreUserMulti(tGot.tbUser);
    let vSum = vecLen(vs) + vecLen(vu) + vecLen(vi) + vecLen(vt) + vecLen(vp) + listLen(luFilt);

    intToStr(lLenSum) + "|"
        + intToStr(vSum) + "|"
        + intToStr(resSum) + "|"
        + intToStr(nestedScore) + "|"
        + intToStr(uTwice.uId) + ":" + uTwice.uName + "|"
        + intToStr(iTwice.iCode) + ":" + iTwice.iLabel + "|"
        + tbComp.tbTag + ":" + intToStr(tbComp.tbUser.uId) + "|"
        + clsOut + "|"
        + intToStr(bigLen) + "|"
        + intToStr(pScore) + "|"
        + intToStr(eScore) + "|"
        + intToStr(rCnt) + "|"
        + intToStr(colOk) + "|"
        + intToStr(ptrScore) + "|"
        + intToStr(multiScore) + "|"
        + intToStr(listLen(liMapped))
}

def main(): Void = printLn(runWave3Suite())
EOF

# Swapped declaration / field order variant for order-independence verification
cat > "$TMP_DIR/wave3_poly_b.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.list.{listLen, listRev, listMap, listAppend, listFilter}
use std.vec.{Vec, vecNew, vecPush, vecLen, vecGetOr, vecSet}
use std.map.{Map, mapNew, mapInsert, mapGet}
use std.str.{intToStr}
use sys.ffi.{allocBytes, setByte, sliceToString}

data PairBox a b { PairBox(a, b) }
data TagBox { tbUser: User, tbTag: String }
data Item { iLabel: String, iCode: Int }
data User { uName: String, uId: Int }
data Color { Blue, Green, Red } : Eq

data Stmt {
    SLet(String, Expr),
    SNoop,
}

data Expr {
    EStmt(Stmt, Expr),
    EStr(String),
    ELit(Int),
}

data Path {
    PRight(Int, Path),
    PLeft(String, Path),
    PEnd(String),
}

data Rose a { Rose(a, List (Rose a)) }

def scoreItemMulti(it: Item): Int =
    it.iCode + strLen(it.iLabel) + it.iCode + strLen(it.iLabel) + it.iCode

def scoreUserMulti(u: User): Int =
    u.uId + strLen(u.uName) + u.uId + strLen(u.uName) + u.uId

def makeAccClosure(prefix: String, baseUser: User): Int -> String = {
    let rec = (n: Int) ->
        if (n <= 0) prefix + ":" + baseUser.uName
        else rec(n - 1) + "." + intToStr(n);
    rec
}

def itemToTag(it: Item): TagBox = TagBox { tbTag: it.iLabel, tbUser: User { uId: it.iCode, uName: it.iLabel } }
def userToItem(u: User): Item = Item { iCode: u.uId * 2, iLabel: u.uName }
def bumpItem(it: Item): Item = Item { iCode: it.iCode + 10, iLabel: it.iLabel + "+" }
def bumpUser(u: User): User = User { uId: u.uId + 1, uName: u.uName + "!" }

def mapResult(r: Result a e, f: a -> b): Result b e = match r {
    Ok(v) -> Ok(f(v)),
    Err(err) -> Err(err),
}
def unwrapOr(o: Option a, fallback: a): a = match o { Some(v) -> v, None -> fallback }
def wrapOpt(x: a): Option a = Some(x)
def composeRef(f: b -> c, g: a -> b, x: a): c = f(g(x))
def applyTwice(f: a -> a, x: a): a = f(f(x))

def roseCount(r: Rose a): Int = match r {
    Rose(_, kids) -> {
        let sum = cell 1;
        let cur = cell kids;
        while (true) {
            match @cur {
                Nil -> break,
                Cons(k, rest) -> {
                    sum <- @sum + roseCount(k);
                    cur <- rest
                },
            }
        };
        @sum
    },
}

def evalExpr(e: Expr): Int = match e {
    ELit(n) -> n,
    EStr(s) -> strLen(s),
    EStmt(st, next) -> {
        let a = match st {
            SNoop -> 0,
            SLet(nm, rhs) -> strLen(nm) + evalExpr(rhs),
        };
        a + evalExpr(next)
    },
}

def pathScore(p: Path): Int = match p {
    PEnd(s) -> strLen(s),
    PLeft(s, rest) -> strLen(s) + pathScore(rest),
    PRight(k, rest) -> k + pathScore(rest),
}

def buildPath(n: Int): Path =
    if (n <= 0) PEnd("end")
    else if ((n & 1) == 0) PLeft("L", buildPath(n - 1))
    else PRight(n, buildPath(n - 1))

pub def runWave3Suite(): String = {
    let u1 = User { uId: 3, uName: "ada" };
    let u2 = User { uId: 5, uName: "bob" };
    let i1 = Item { iCode: 7, iLabel: "pen" };
    let i2 = Item { iCode: 9, iLabel: "cup" };
    let t1 = TagBox { tbTag: "t1", tbUser: u1 };
    let t2 = TagBox { tbTag: "t2", tbUser: u2 };

    let vs: Vec String = vecNew();
    vecPush(vs, "a"); vecPush(vs, "bb"); vecPush(vs, "ccc");
    let vu: Vec User = vecNew();
    vecPush(vu, u1); vecPush(vu, u2);
    let vi: Vec Item = vecNew();
    vecPush(vi, i1); vecPush(vi, i2);
    let vt: Vec TagBox = vecNew();
    vecPush(vt, t1); vecPush(vt, t2);
    let vp: Vec (PairBox User Item) = vecNew();
    vecPush(vp, PairBox(u1, i1)); vecPush(vp, PairBox(u2, i2));
    vecSet(vu, 0, bumpUser(vecGetOr(vu, 0, u2)));

    let ls = Cons("x", Cons("yy", Cons("zzz", Nil)));
    let lu = Cons(u1, Cons(u2, Nil));
    let li = Cons(i1, Cons(i2, Nil));
    let lt = Cons(t1, Cons(t2, Nil));
    let lLenSum = listLen(ls) + listLen(lu) + listLen(li) + listLen(lt);
    let luRev = listRev(lu);
    let liRev = listRev(li);
    let luMapped = listMap(luRev, bumpUser);
    let liMapped = listMap(liRev, bumpItem);
    let luApp = listAppend(luMapped, lu);
    let luFilt = listFilter(luApp, (u: User) -> u.uId >= 5);

    let mu: Map String User = mapNew();
    mapInsert(mu, "k1", u1);
    mapInsert(mu, "k2", u2);
    let mi: Map String Item = mapNew();
    mapInsert(mi, "k1", i1);
    mapInsert(mi, "k2", i2);
    let mt: Map String TagBox = mapNew();
    mapInsert(mt, "k1", t1);

    let uGot = unwrapOr(mapGet(mu, "k2"), u1);
    let iGot = unwrapOr(mapGet(mi, "k1"), i2);
    let tGot = unwrapOr(mapGet(mt, "k1"), t2);

    let rOk: Result User String = Ok(u1);
    let rErr: Result User String = Err("boom");
    let rOk2 = mapResult(rOk, userToItem);
    let rErr2 = mapResult(rErr, userToItem);
    let resSum =
        (match rOk2 { Ok(it) -> it.iCode, Err(s) -> -strLen(s) })
        + (match rErr2 { Ok(it) -> it.iCode, Err(s) -> -strLen(s) });
    let optNested: Option (Option (Result String User)) = wrapOpt(wrapOpt(Err(u2)));
    let nestedScore = match optNested {
        Some(Some(Err(u))) -> u.uId,
        Some(Some(Ok(s))) -> strLen(s),
        _ -> -99,
    };

    let uTwice = applyTwice(bumpUser, u1);
    let iTwice = applyTwice(bumpItem, i1);
    let tbComp = composeRef(itemToTag, userToItem, u2);
    let recCls = makeAccClosure("go", u1);
    let clsOut = recCls(3);

    let big: Cell (List String) = cell Nil;
    let k = cell 0;
    while (@k < 4000) {
        big <- Cons("a", @big);
        k <- @k + 1
    };
    let bigMapped = listMap(@big, (s: String) -> s);
    let bigLen = listLen(bigMapped);
    let pScore = pathScore(buildPath(20));

    let expr = EStmt(SLet("xy", ELit(10)), EStmt(SNoop, EStr("hello")));
    let eScore = evalExpr(expr);
    let rose = Rose(u1, Cons(Rose(u2, Nil), Cons(Rose(u1, Cons(Rose(u2, Nil), Nil)), Nil)));
    let rCnt = roseCount(rose);
    let colOk = if (Red == Red && Green != Blue) 1 else 0;

    let nullP: Option Ptr = None;
    let someP: Option Ptr = Some(allocBytes(8));
    let ptrScore =
        (match nullP { None -> 1, Some(_) -> 0 })
        + (match someP {
            None -> 0,
            Some(p) -> {
                setByte(p, 0, 65);
                setByte(p, 1, 66);
                let s = sliceToString(p, 2);
                if (s == "AB") 10 else 0
            },
        });

    let multiScore = scoreUserMulti(uGot) + scoreItemMulti(iGot) + scoreUserMulti(tGot.tbUser);
    let vSum = vecLen(vs) + vecLen(vu) + vecLen(vi) + vecLen(vt) + vecLen(vp) + listLen(luFilt);

    intToStr(lLenSum) + "|"
        + intToStr(vSum) + "|"
        + intToStr(resSum) + "|"
        + intToStr(nestedScore) + "|"
        + intToStr(uTwice.uId) + ":" + uTwice.uName + "|"
        + intToStr(iTwice.iCode) + ":" + iTwice.iLabel + "|"
        + tbComp.tbTag + ":" + intToStr(tbComp.tbUser.uId) + "|"
        + clsOut + "|"
        + intToStr(bigLen) + "|"
        + intToStr(pScore) + "|"
        + intToStr(eScore) + "|"
        + intToStr(rCnt) + "|"
        + intToStr(colOk) + "|"
        + intToStr(ptrScore) + "|"
        + intToStr(multiScore) + "|"
        + intToStr(listLen(liMapped))
}

def main(): Void = printLn(runWave3Suite())
EOF

# Native reference output
"$SIDRA_BIN" check --no-project "$TMP_DIR/wave3_poly_a.sdr"
"$SIDRA_BIN" check --no-project "$TMP_DIR/wave3_poly_b.sdr"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/wave3_native$EXE_EXT" "$TMP_DIR/wave3_poly_a.sdr"
NAT_OUT="$("$TMP_DIR/wave3_native$EXE_EXT")"
EXPECTED="9|13|2|5|5:ada!!|27:pen++|bob:10|go:ada.1.2.3|4000|113|17|4|1|11|63|2"
assert_eq "wave3_native_ref" "$EXPECTED" "$NAT_OUT"

# Compile WasmGC (-O0, -O2, -Oz) for A and B and verify dedup stats + WebAssembly.validate + Node 24 output
for opt in O0 O2 Oz; do
    DEDUP_LOG="$TMP_DIR/dedup_a_${opt}.log"
    SIDRA_WGC_DEDUP_STATS=1 "$SIDRA_BIN" build --no-project --no-cache --no-main --target wasm-gc "-${opt}" --export runWave3Suite -o "$TMP_DIR/w3_a_${opt}.wasm" "$TMP_DIR/wave3_poly_a.sdr" 2>"$DEDUP_LOG"
    "$SIDRA_BIN" build --no-project --no-cache --no-main --target wasm-gc "-${opt}" --export runWave3Suite -o "$TMP_DIR/w3_b_${opt}.wasm" "$TMP_DIR/wave3_poly_b.sdr"

    WGC_OUT_A="$(node -e '
const fs = require("fs");
const { pathToFileURL } = require("url");
(async () => {
  const bytes = fs.readFileSync(process.argv[1]);
  if (!WebAssembly.validate(bytes)) { console.error("INVALID WASM"); process.exit(1); }
  const mod = await import(pathToFileURL(process.argv[2]).href);
  await mod.instantiate(bytes);
  console.log(mod.runWave3Suite());
})();
' "$TMP_DIR/w3_a_${opt}.wasm" "$TMP_DIR/w3_a_${opt}.mjs")"
    assert_eq "wave3_wgc_a_${opt}" "$EXPECTED" "$WGC_OUT_A"

    WGC_OUT_B="$(node -e '
const fs = require("fs");
const { pathToFileURL } = require("url");
(async () => {
  const bytes = fs.readFileSync(process.argv[1]);
  if (!WebAssembly.validate(bytes)) { console.error("INVALID WASM"); process.exit(1); }
  const mod = await import(pathToFileURL(process.argv[2]).href);
  await mod.instantiate(bytes);
  console.log(mod.runWave3Suite());
})();
' "$TMP_DIR/w3_b_${opt}.wasm" "$TMP_DIR/w3_b_${opt}.mjs")"
    assert_eq "wave3_wgc_b_${opt}" "$EXPECTED" "$WGC_OUT_B"

    # Verify cross-type isomorphic merging actually fired (merged >= 15 on polymorphic List/Vec/Map/Option/Result!)
    "$PYTHON" - "$DEDUP_LOG" "$TMP_DIR/w3_a_${opt}.wasm" "$TMP_DIR/w3_b_${opt}.wasm" "$opt" << 'PY'
import re, sys
from pathlib import Path

log_txt = Path(sys.argv[1]).read_text()
m = re.search(r"init_fns=(\d+) final_fns=(\d+) merged=(\d+)", log_txt)
assert m, f"missing dedup stats in {log_txt!r}"
init_fns, final_fns, merged = int(m.group(1)), int(m.group(2)), int(m.group(3))
assert merged >= 15, f"expected >= 15 cross-type isomorphic merges in {sys.argv[4]}, got {merged} ({log_txt.strip()})"

def read_uleb(buf, pos):
    v = sh = 0
    while True:
        b = buf[pos]; pos += 1
        v |= (b & 0x7F) << sh
        if (b & 0x80) == 0:
            return v, pos
        sh += 7

def read_sleb(buf, pos):
    v = sh = 0
    while True:
        b = buf[pos]; pos += 1
        v |= (b & 0x7F) << sh
        sh += 7
        if (b & 0x80) == 0:
            if b & 0x40:
                v |= -(1 << sh)
            return v, pos

def read_vt(buf, pos):
    b = buf[pos]; pos += 1
    if b in (0x63, 0x64):
        idx, pos = read_sleb(buf, pos)
        return (b, idx), pos
    return (b,), pos

def read_st(buf, pos):
    b = buf[pos]
    if b in (0x78, 0x77):
        return (b,), pos + 1
    return read_vt(buf, pos)

def read_type_def(buf, pos):
    tag = buf[pos]
    supers = []
    is_final = True
    if tag in (0x4F, 0x50):
        is_final = (tag == 0x4F)
        pos += 1
        nsup, pos = read_uleb(buf, pos)
        for _ in range(nsup):
            sidx, pos = read_uleb(buf, pos)
            supers.append(sidx)
        tag = buf[pos]
    pos += 1
    if tag == 0x5E:  # array
        st, pos = read_st(buf, pos)
        mut = buf[pos]; pos += 1
        return ("array", is_final, tuple(supers), (st, mut)), pos
    if tag == 0x5F:  # struct
        nf, pos = read_uleb(buf, pos)
        fields = []
        for _ in range(nf):
            st, pos = read_st(buf, pos)
            mut = buf[pos]; pos += 1
            fields.append((st, mut))
        return ("struct", is_final, tuple(supers), tuple(fields)), pos
    if tag == 0x60:  # func
        np, pos = read_uleb(buf, pos)
        params = []
        for _ in range(np):
            vt, pos = read_vt(buf, pos)
            params.append(vt)
        nr, pos = read_uleb(buf, pos)
        rets = []
        for _ in range(nr):
            vt, pos = read_vt(buf, pos)
            rets.append(vt)
        return ("func", is_final, tuple(supers), (tuple(params), tuple(rets))), pos
    raise AssertionError(f"unexpected type tag 0x{tag:02x}")

def check_wasm_invariants(path):
    data = Path(path).read_bytes()
    pos = 8
    secs = {}
    while pos < len(data):
        sid = data[pos]; pos += 1
        slen, pos = read_uleb(data, pos)
        secs[sid] = data[pos:pos+slen]
        pos += slen
    # Check Type section: single rec group, exact preallocated core types 0..6, unique func sigs
    ts = secs[1]
    p = 0
    ng, p = read_uleb(ts, p)
    assert ng == 1 and ts[p] == 0x4E
    p += 1
    nt, p = read_uleb(ts, p)
    assert nt >= 7, f"expected preallocated core types 0..6, got {nt}"
    types = []
    for _ in range(nt):
        td, p = read_type_def(ts, p)
        types.append(td)
    assert p == len(ts), f"{path}: trailing bytes in type section: {p} != {len(ts)}"
    assert types[0] == ("array", True, (), (((0x78,), 1))), f"slot 0 (String) mismatch: {types[0]}"
    assert types[1] == ("struct", True, (), ((((0x63, 0), 1), ((0x7F,), 1)))), f"slot 1 (Ptr) mismatch: {types[1]}"
    assert types[2] == ("struct", True, (), ((((0x7E,), 1),))), f"slot 2 (CellI64) mismatch: {types[2]}"
    assert types[3] == ("array", True, (), (((0x7E,), 1))), f"slot 3 (ArrI64) mismatch: {types[3]}"
    assert types[4] == ("struct", False, (), ((((0x7F,), 0),))), f"slot 4 (AdtBase) mismatch: {types[4]}"
    assert types[5] == ("struct", True, (), ((((0x6E,), 1),))), f"slot 5 (CellAny) mismatch: {types[5]}"
    assert types[6] == ("array", True, (), (((0x6E,), 1))), f"slot 6 (ArrAny) mismatch: {types[6]}"
    func_sigs = [td[3] for td in types if td[0] == "func"]
    assert len(func_sigs) == len(set(func_sigs)), f"{path}: duplicate func signatures in type section"
    # Check Code section: no duplicate local type runs
    cs = secs[10]
    p = 0
    nf, p = read_uleb(cs, p)
    for fi in range(nf):
        blen, p = read_uleb(cs, p)
        body = cs[p:p+blen]
        p += blen
        bp = 0
        nloc, bp = read_uleb(body, bp)
        seen = set()
        for _ in range(nloc):
            _, bp = read_uleb(body, bp)
            vt, bp = read_vt(body, bp)
            assert vt not in seen, f"{path}: fn {fi} duplicate local run {vt}"
            seen.add(vt)
    return nt, nf

nt_a, nf_a = check_wasm_invariants(sys.argv[2])
nt_b, nf_b = check_wasm_invariants(sys.argv[3])
assert nt_a < 100 and nt_b < 100, f"expected compact erased type section (<100 types), got A={nt_a}, B={nt_b}"
assert abs(nf_a - nf_b) <= 2, f"order independence drift too large: nf_a={nf_a}, nf_b={nf_b}"
PY
    echo "PASS [wave3_invariants_${opt}]"
    PASS=$((PASS + 1))
done

# 2. Host interop with `MutArray String` (`__sidra_arr_str_pack` / `__sidra_arr_str_get`) + user shadowing
mkdir -p "$TMP_DIR/host_proj/src"
cat > "$TMP_DIR/host_proj/sidra.toml" << 'EOF'
name = "w3_host"
version = "0.1.0"
entry = "src/main.sdr"
src_dir = "src"

[target.wasm-gc]
exports = ["runHost"]
owns_main = true
dts = false
EOF

cat > "$TMP_DIR/host_proj/src/main.sdr" << 'EOF'
use std.str.intToStr

extern "host_join" def hostJoin(xs: MutArray String): String
extern "host_echo" def hostEcho(s: String): String

// User-defined shadowing of common names
data Box { boxVal: String }
def len(b: Box): Int = strLen(b.boxVal)

pub extern "ext_compute" def extCompute(s: String, n: Int): String =
    s + ":" + intToStr(n * 2)

pub def runHost(): String = {
    let arr: MutArray String = arrayNew(3, "");
    arraySet(arr, 0, "alpha");
    arraySet(arr, 1, "beta");
    arraySet(arr, 2, hostEcho("gamma"));
    let joined = hostJoin(arr);
    let b = Box { boxVal: joined };
    if (len(b) == strLen(joined)) joined else "bad"
}

def main(): Void = ()
EOF

(cd "$TMP_DIR/host_proj" && SIDRA_JOBS=1 "$ABS_SIDRA_BIN" build --target wasm-gc -Oz --no-cache -o "$TMP_DIR/host_j1.wasm")
(cd "$TMP_DIR/host_proj" && SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --target wasm-gc -Oz -o "$TMP_DIR/host_j4.wasm")
(cd "$TMP_DIR/host_proj" && SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --target wasm-gc -Oz -o "$TMP_DIR/host_j4_cached.wasm")
cmp "$TMP_DIR/host_j1.wasm" "$TMP_DIR/host_j4.wasm"
cmp "$TMP_DIR/host_j4.wasm" "$TMP_DIR/host_j4_cached.wasm"
echo "PASS [wave3_jobs_and_cache_determinism]"
PASS=$((PASS + 1))

HOST_OUT="$(node -e '
const fs = require("fs");
const { pathToFileURL } = require("url");
(async () => {
  const bytes = fs.readFileSync(process.argv[1]);
  if (!WebAssembly.validate(bytes)) { console.error("INVALID HOST WASM"); process.exit(1); }
  const mod = await import(pathToFileURL(process.argv[2]).href);
  await mod.instantiate(bytes, {
    env: {
      host_join: (arr) => arr.join("+"),
      host_echo: (s) => s.toUpperCase(),
    },
  });
  console.log(mod.runHost() + "|" + mod.ext_compute("ok", 21n));
})();
' "$TMP_DIR/host_j4.wasm" "$TMP_DIR/host_j4.mjs")"
assert_eq "wave3_host_str_array_and_pub_extern" "alpha+beta+GAMMA|ok:42" "$HOST_OUT"

# 3. P1 regression: distinct public exports with identical post-erasure signatures/bodies
#    MUST retain distinct Wasm function indices & JS function identities across -O0/-O2/-Oz,
#    while identical internal helpers STILL merge cleanly without collapsing exports.
cat > "$TMP_DIR/export_identity.sdr" << 'EOF'
pub extern "ptr_entry" def ptrEntry(p: Ptr): Int = 7
pub def textEntry(s: String): Int = 7

def internalDupArr(xs: MutArray Int): Int = 7
def internalDupStr(s: String): Int = 7

pub def callInternals(s: String): Int =
    internalDupStr(s) + internalDupArr(arrayNew(1, 0))

def main(): Void = ()
EOF

for opt in O0 O2 Oz; do
    EXP_LOG="$TMP_DIR/exp_id_${opt}.log"
    SIDRA_WGC_DEDUP_STATS=1 "$SIDRA_BIN" build --no-project --no-cache --no-main --target wasm-gc "-${opt}" \
        --export textEntry --export callInternals \
        -o "$TMP_DIR/exp_id_${opt}.wasm" "$TMP_DIR/export_identity.sdr" 2>"$EXP_LOG"

    "$PYTHON" - "$TMP_DIR/exp_id_${opt}.wasm" "$EXP_LOG" "$opt" << 'PY'
import re, sys
from pathlib import Path

data = Path(sys.argv[1]).read_bytes()
def read_uleb(buf, pos):
    v = sh = 0
    while True:
        b = buf[pos]; pos += 1
        v |= (b & 0x7F) << sh
        if (b & 0x80) == 0:
            return v, pos
        sh += 7

pos = 8
secs = {}
while pos < len(data):
    sid = data[pos]; pos += 1
    slen, pos = read_uleb(data, pos)
    secs[sid] = data[pos:pos+slen]
    pos += slen

es = secs[7]
p = 0
ne, p = read_uleb(es, p)
exps = {}
for _ in range(ne):
    nlen, p = read_uleb(es, p)
    nm = es[p:p+nlen].decode("utf-8"); p += nlen
    kind = es[p]; p += 1
    idx, p = read_uleb(es, p)
    if kind == 0:
        exps[nm] = idx

assert "ptr_entry" in exps and "textEntry" in exps, f"missing exports in {exps}"
assert exps["ptr_entry"] != exps["textEntry"], (
    f"P1 regression ({sys.argv[3]}): ptr_entry and textEntry merged to same func index {exps}"
)
# At -O0, internalDupPtr and internalDupStr are not inlined and must still merge (merged >= 1)
if sys.argv[3] == "O0":
    log_txt = Path(sys.argv[2]).read_text()
    m = re.search(r"merged=(\d+)", log_txt)
    assert m and int(m.group(1)) >= 1, f"expected internal duplicates to merge at O0, got {log_txt!r}"
PY

    EXP_OUT="$(node -e '
const fs = require("fs");
const { pathToFileURL } = require("url");
(async () => {
  const bytes = fs.readFileSync(process.argv[1]);
  if (!WebAssembly.validate(bytes)) { console.error("INVALID EXPORT WASM"); process.exit(1); }
  const mod = await import(pathToFileURL(process.argv[2]).href);
  const inst = await mod.instantiate(bytes);
  if (inst.exports.ptr_entry === inst.exports.textEntry) {
    console.error("EXPORT IDENTITY COLLAPSED");
    process.exit(1);
  }
  const rPtr = Number(inst.exports.ptr_entry(null));
  const rTxt = Number(mod.textEntry("hello"));
  const rInt = Number(mod.callInternals("world"));
  console.log(`${rPtr}|${rTxt}|${rInt}|distinct=${inst.exports.ptr_entry !== inst.exports.textEntry}`);
})();
' "$TMP_DIR/exp_id_${opt}.wasm" "$TMP_DIR/exp_id_${opt}.mjs")"
    assert_eq "wave3_export_identity_${opt}" "7|7|14|distinct=true" "$EXP_OUT"
done

# 4. Round 2 P1 regression: N vs 2N identical public `pub extern` exports MUST NOT enter
#    dedup candidate buckets (verify_slots == 0, O(N) scaling instead of O(N^2) bucket scans)
#    while every export retains a distinct Wasm function index and valid runtime behavior.
for n_exp in 32 64; do
    N_SDR="$TMP_DIR/exp_bucket_${n_exp}.sdr"
    N_WASM="$TMP_DIR/exp_bucket_${n_exp}.wasm"
    N_LOG="$TMP_DIR/exp_bucket_${n_exp}.log"
    "$PYTHON" - "$N_SDR" "$n_exp" << 'PY'
import sys
from pathlib import Path
n = int(sys.argv[2])
lines = [
    'extern "same_host" def sameHost(x: Int): Int',
    'def hostPlus(x: Int): Int = sameHost(x) + 1',
]
for i in range(n):
    lines.append(f'pub extern "entry_{i}" def entry{i}(x: Int): Int = hostPlus(x) + 1')
lines.append('def main(): Void = ()')
Path(sys.argv[1]).write_text("\n".join(lines) + "\n")
PY
    SIDRA_WGC_DEDUP_STATS=1 "$SIDRA_BIN" build --no-project --no-cache --no-main --target wasm-gc -O0 \
        -o "$N_WASM" "$N_SDR" 2>"$N_LOG"
    "$PYTHON" - "$N_WASM" "$N_LOG" "$n_exp" << 'PY'
import re, sys
from pathlib import Path

data = Path(sys.argv[1]).read_bytes()
log_txt = Path(sys.argv[2]).read_text()
n = int(sys.argv[3])
m = re.search(
    r"init_fns=(\d+)\s+final_fns=(\d+)\s+merged=(\d+)\s+visits=(\d+)\s+edge_walks=(\d+)\s+slot_updates=(\d+)\s+verify_slots=(\d+)\s+rehash_bytes=(\d+)",
    log_txt,
)
assert m, f"missing dedup stats for N={n}: {log_txt!r}"
init_fns, final_fns, merged, visits, edge_walks, slot_updates, verify_slots, rehash_bytes = map(int, m.groups())
assert verify_slots == 0, f"expected verify_slots == 0 for {n} identical exports (O(N), no bucket scan), got {verify_slots} ({log_txt.strip()})"
assert merged == 0 and final_fns == init_fns, f"unexpected merge among {n} distinct exports: {log_txt.strip()}"
assert rehash_bytes == 0 and edge_walks == 0 and slot_updates == 0, f"unexpected dedup work for {n} exports: {log_txt.strip()}"

def read_uleb(buf, pos):
    v = sh = 0
    while True:
        b = buf[pos]; pos += 1
        v |= (b & 0x7F) << sh
        if (b & 0x80) == 0:
            return v, pos
        sh += 7

pos = 8
secs = {}
while pos < len(data):
    sid = data[pos]; pos += 1
    slen, pos = read_uleb(data, pos)
    secs[sid] = data[pos:pos+slen]
    pos += slen
es = secs[7]
p = 0
ne, p = read_uleb(es, p)
exp_idxs = {}
for _ in range(ne):
    nlen, p = read_uleb(es, p)
    nm = es[p:p+nlen].decode("utf-8"); p += nlen
    kind = es[p]; p += 1
    idx, p = read_uleb(es, p)
    if kind == 0 and nm.startswith("entry_"):
        exp_idxs[nm] = idx
assert len(exp_idxs) == n, f"expected {n} entry_* exports, got {len(exp_idxs)}"
assert len(set(exp_idxs.values())) == n, f"expected {n} distinct function indices, got {len(set(exp_idxs.values()))}"
PY
    N_OUT="$(node -e '
const fs = require("fs");
const { pathToFileURL } = require("url");
(async () => {
  const bytes = fs.readFileSync(process.argv[1]);
  if (!WebAssembly.validate(bytes)) { console.error("INVALID N_EXP WASM"); process.exit(1); }
  const mod = await import(pathToFileURL(process.argv[2]).href);
  const inst = await mod.instantiate(bytes, { env: { same_host: (x) => x * 2n } });
  const last = Number(process.argv[3]) - 1;
  const f0 = inst.exports["entry_0"];
  const fn = inst.exports["entry_" + last];
  console.log(`${f0 !== fn}|${f0(10n)}|${fn(10n)}`);
})();
' "$N_WASM" "$TMP_DIR/exp_bucket_${n_exp}.mjs" "$n_exp")"
    assert_eq "wave3_export_bucket_linear_${n_exp}" "true|22|22" "$N_OUT"
done

# 7. Wave 4 regressions: global init with lets/closures, self-recursive & 1-fv closures,
#    TmApplyCls concrete-local reuse, multi-field TmMatch aliasing, side-effecting unused TmLet,
#    and bytecode invariant (0 dead local.tee across all compiled functions).
cat > "$TMP_DIR/wave4_locals.sdr" << 'EOF'
use std.option.{Option, Some, None}

data Triple { a: Int, b: Int, c: Int }

def gCounter: Cell Int = cell 0
def gInitFn: Int -> Int = {
    let base = { gCounter <- @gCounter + 10; @gCounter };
    let unused = { gCounter <- @gCounter + 5; 999 };
    (x: Int) -> x + base
}

def applyTwice(f: Int -> Int, x: Int): Int = f(f(x))

def selfRecPass(f: Int -> Int, n: Int): Int = if (n <= 0) 0 else f(n)

def selfRecValueCapture(n: Int, base: Int): Int = {
    let rec = (k: Int) -> if (k <= 0) base else k + selfRecPass(rec, k - 1);
    rec(n)
}

def singleFvClosure(k: Int): Int -> Int = (x: Int) -> x + k

def matchAliasSum(t: Triple): Int = match t {
    Triple { a: x, b: y, c: z } -> x + y * 2 + z * 3,
}

def directSingleUseCls(n: Int): Int = {
    let f = if (n > 0) ((x: Int) -> x + n) else ((x: Int) -> x * 2);
    f(7)
}

def bumpWide(x: Int): Int = x + 1

def wideUlebBoundary(n: Int): Int = {
    // Force >128 live locals across ULEB128 1-byte -> 2-byte boundary with interleaved calls.
    let a0 = bumpWide(n); let a1 = bumpWide(a0); let a2 = bumpWide(a1); let a3 = bumpWide(a2);
    let a4 = bumpWide(a3); let a5 = bumpWide(a4); let a6 = bumpWide(a5); let a7 = bumpWide(a6);
    let a8 = bumpWide(a7); let a9 = bumpWide(a8); let a10 = bumpWide(a9); let a11 = bumpWide(a10);
    let a12 = bumpWide(a11); let a13 = bumpWide(a12); let a14 = bumpWide(a13); let a15 = bumpWide(a14);
    let a16 = bumpWide(a15); let a17 = bumpWide(a16); let a18 = bumpWide(a17); let a19 = bumpWide(a18);
    let a20 = bumpWide(a19); let a21 = bumpWide(a20); let a22 = bumpWide(a21); let a23 = bumpWide(a22);
    let a24 = bumpWide(a23); let a25 = bumpWide(a24); let a26 = bumpWide(a25); let a27 = bumpWide(a26);
    let a28 = bumpWide(a27); let a29 = bumpWide(a28); let a30 = bumpWide(a29); let a31 = bumpWide(a30);
    let b0 = a0 + a1; let b1 = a2 + a3; let b2 = a4 + a5; let b3 = a6 + a7;
    let b4 = a8 + a9; let b5 = a10 + a11; let b6 = a12 + a13; let b7 = a14 + a15;
    let b8 = a16 + a17; let b9 = a18 + a19; let b10 = a20 + a21; let b11 = a22 + a23;
    let b12 = a24 + a25; let b13 = a26 + a27; let b14 = a28 + a29; let b15 = a30 + a31;
    let c0 = bumpWide(b0); let c1 = bumpWide(b1); let c2 = bumpWide(b2); let c3 = bumpWide(b3);
    let c4 = bumpWide(b4); let c5 = bumpWide(b5); let c6 = bumpWide(b6); let c7 = bumpWide(b7);
    let c8 = bumpWide(b8); let c9 = bumpWide(b9); let c10 = bumpWide(b10); let c11 = bumpWide(b11);
    let c12 = bumpWide(b12); let c13 = bumpWide(b13); let c14 = bumpWide(b14); let c15 = bumpWide(b15);
    let d0 = bumpWide(c0); let d1 = bumpWide(c1); let d2 = bumpWide(c2); let d3 = bumpWide(c3);
    let d4 = bumpWide(c4); let d5 = bumpWide(c5); let d6 = bumpWide(c6); let d7 = bumpWide(c7);
    let d8 = bumpWide(c8); let d9 = bumpWide(c9); let d10 = bumpWide(c10); let d11 = bumpWide(c11);
    let d12 = bumpWide(c12); let d13 = bumpWide(c13); let d14 = bumpWide(c14); let d15 = bumpWide(c15);
    let e0 = bumpWide(d0); let e1 = bumpWide(d1); let e2 = bumpWide(d2); let e3 = bumpWide(d3);
    let e4 = bumpWide(d4); let e5 = bumpWide(d5); let e6 = bumpWide(d6); let e7 = bumpWide(d7);
    let e8 = bumpWide(d8); let e9 = bumpWide(d9); let e10 = bumpWide(d10); let e11 = bumpWide(d11);
    let e12 = bumpWide(d12); let e13 = bumpWide(d13); let e14 = bumpWide(d14); let e15 = bumpWide(d15);
    let f0 = bumpWide(e0); let f1 = bumpWide(e1); let f2 = bumpWide(e2); let f3 = bumpWide(e3);
    let f4 = bumpWide(e4); let f5 = bumpWide(e5); let f6 = bumpWide(e6); let f7 = bumpWide(e7);
    let f8 = bumpWide(e8); let f9 = bumpWide(e9); let f10 = bumpWide(e10); let f11 = bumpWide(e11);
    let f12 = bumpWide(e12); let f13 = bumpWide(e13); let f14 = bumpWide(e14); let f15 = bumpWide(e15);
    let g0 = bumpWide(f0); let g1 = bumpWide(f1); let g2 = bumpWide(f2); let g3 = bumpWide(f3);
    let g4 = bumpWide(f4); let g5 = bumpWide(f5); let g6 = bumpWide(f6); let g7 = bumpWide(f7);
    let g8 = bumpWide(f8); let g9 = bumpWide(f9); let g10 = bumpWide(f10); let g11 = bumpWide(f11);
    let g12 = bumpWide(f12); let g13 = bumpWide(f13); let g14 = bumpWide(f14); let g15 = bumpWide(f15);
    let h0 = bumpWide(g0); let h1 = bumpWide(g1); let h2 = bumpWide(g2); let h3 = bumpWide(g3);
    let h4 = bumpWide(g4); let h5 = bumpWide(g5); let h6 = bumpWide(g6); let h7 = bumpWide(g7);
    let h8 = bumpWide(g8); let h9 = bumpWide(g9); let h10 = bumpWide(g10); let h11 = bumpWide(g11);
    let h12 = bumpWide(g12); let h13 = bumpWide(g13); let h14 = bumpWide(g14); let h15 = bumpWide(g15);
    (a0 + a31 + b0 + b15 + c0 + c15 + d0 + d15 + e0 + e15 + f0 + f15 + g0 + g15 + h0 + h15) % 97
}

pub extern "wave4_run" def wave4Run(n: Int): Int = {
    let side = { gCounter <- @gCounter + 1; 42 };
    let addK = singleFvClosure(n);
    let r1 = applyTwice(addK, 3);
    let r2 = selfRecValueCapture(n, 2);
    let r3 = matchAliasSum(Triple { a: 1, b: 2, c: 3 });
    let r4 = gInitFn(n);
    let r5 = directSingleUseCls(n);
    let r6 = wideUlebBoundary(n);
    r1 + r2 + r3 + r4 + r5 + r6 + @gCounter
}

def main(): Void = ()
EOF

"$SIDRA_BIN" build --no-project --no-cache --no-main --target wasm-gc -O2 \
    -o "$TMP_DIR/wave4_locals.wasm" "$TMP_DIR/wave4_locals.sdr"
"$PYTHON" - "$TMP_DIR/wave4_locals.wasm" << 'PY'
import sys
from pathlib import Path
buf = Path(sys.argv[1]).read_bytes()
def uleb(b, p):
    r = s = 0
    while True:
        x = b[p]; p += 1
        r |= (x & 0x7f) << s
        if not (x & 0x80): return r, p
        s += 7
def sleb(b, p):
    r = s = 0
    while True:
        x = b[p]; p += 1
        r |= (x & 0x7f) << s; s += 7
        if not (x & 0x80):
            if x & 0x40: r |= -(1 << s)
            return r, p
def skip_vt(b, p):
    t = b[p]; p += 1
    if t in (0x63, 0x64): _, p = sleb(b, p)
    return p
def skip_st(b, p):
    if b[p] in (0x78, 0x77): return p + 1
    return skip_vt(b, p)
def skip_bt(b, pos):
    t = b[pos]
    if t in (0x40, 0x7f, 0x7e, 0x7d, 0x7c, 0x7b, 0x6c, 0x6e): return pos + 1
    if t in (0x63, 0x64): _, pos = sleb(b, pos + 1); return pos
    _, pos = sleb(b, pos); return pos
def parse_type_def(b, p):
    if b[p] in (0x4f, 0x50):
        p += 1; ns, p = uleb(b, p)
        for _ in range(ns): _, p = uleb(b, p)
    tag = b[p]; p += 1
    if tag == 0x60:
        np, p = uleb(b, p)
        for _ in range(np): p = skip_vt(b, p)
        nr, p = uleb(b, p)
        for _ in range(nr): p = skip_vt(b, p)
        return np, p
    elif tag == 0x5f:
        nf, p = uleb(b, p)
        for _ in range(nf): p = skip_st(b, p); p += 1
        return -1, p
    elif tag == 0x5e:
        p = skip_st(b, p); p += 1
        return -1, p
    raise AssertionError(f"unexpected type tag {tag:#x}")

p = 8; secs = {}
while p < len(buf):
    sid = buf[p]; p += 1; sz, p = uleb(buf, p)
    secs[sid] = buf[p:p+sz]; p += sz

# Parse function param counts from Type (1) + Function (3) sections so param slots are excluded.
type_params = []
if 1 in secs:
    ts = secs[1]; q = 0; ng, q = uleb(ts, q)
    for _ in range(ng):
        if ts[q] == 0x4e:
            q += 1; nc, q = uleb(ts, q)
            for _ in range(nc): np, q = parse_type_def(ts, q); type_params.append(np)
        else:
            np, q = parse_type_def(ts, q); type_params.append(np)
fn_tidxs = []
if 3 in secs:
    fs = secs[3]; q = 0; nf, q = uleb(fs, q)
    for _ in range(nf): ti, q = uleb(fs, q); fn_tidxs.append(ti)

code = secs[10]; q = 0; nf, q = uleb(code, q)
assert nf == len(fn_tidxs)
dead_tees = 0
dead_sets = 0
max_extra_locals = 0
struct_sets_in_non_cell = 0
for fi in range(nf):
    nparams = type_params[fn_tidxs[fi]]
    fsz, q = uleb(code, q); end = q + fsz
    nl, q = uleb(code, q); extra_cnt = 0
    for _ in range(nl): c, q = uleb(code, q); extra_cnt += c; q = skip_vt(code, q)
    if extra_cnt > max_extra_locals: max_extra_locals = extra_cnt
    gets = {}; sets = {}; tees = {}
    while q < end:
        op = code[q]; q += 1
        if op in (0x02, 0x03, 0x04): q = skip_bt(code, q)
        elif op == 0x20: idx, q = uleb(code, q); gets[idx] = gets.get(idx, 0) + 1
        elif op == 0x21: idx, q = uleb(code, q); sets[idx] = sets.get(idx, 0) + 1
        elif op == 0x22: idx, q = uleb(code, q); tees[idx] = tees.get(idx, 0) + 1
        elif op in (0x0c, 0x0d, 0x10, 0x12, 0x14, 0x15, 0x23, 0x24, 0xd2): _, q = uleb(code, q)
        elif op == 0x0e:
            nt, q = uleb(code, q)
            for _ in range(nt + 1): _, q = uleb(code, q)
        elif op in (0x11, 0x13): _, q = uleb(code, q); _, q = uleb(code, q)
        elif op == 0x1c:
            nt, q = uleb(code, q)
            for _ in range(nt): q = skip_vt(code, q)
        elif 0x28 <= op <= 0x3e: _, q = uleb(code, q); _, q = uleb(code, q)
        elif op in (0x3f, 0x40): _, q = uleb(code, q)
        elif op in (0x41, 0x42): _, q = sleb(code, q)
        elif op == 0x43: q += 4
        elif op == 0x44: q += 8
        elif op == 0xd0: _, q = sleb(code, q)
        elif op in (0xd5, 0xd6): _, q = uleb(code, q)
        elif op == 0xfb:
            sub, q = uleb(code, q)
            if sub in (0,1,6,7,11,12,13,14,16): _, q = uleb(code, q)
            elif sub in (2,3,4,5,8,9,10,17):
                tidx, q = uleb(code, q); fidx, q = uleb(code, q)
                if sub == 5 and fidx >= 1: struct_sets_in_non_cell += 1
            elif sub in (20,21,22,23): _, q = sleb(code, q)
            elif sub in (24,25): q += 1; _, q = uleb(code, q); _, q = sleb(code, q); _, q = sleb(code, q)
        elif op == 0xfc:
            sub, q = uleb(code, q)
            if sub in (8,10,12,14): _, q = uleb(code, q); _, q = uleb(code, q)
            elif sub in (9,11,13,15,16,17): _, q = uleb(code, q)
        elif op == 0xfd:
            sub, q = uleb(code, q)
            if sub in (12, 13): q += 16
            elif sub in (0,1,2,3,4,5,6,7,8,9,10,11,92,93): _, q = uleb(code, q); _, q = uleb(code, q)
            elif 21 <= sub <= 34: q += 1
    for loc, cnt in tees.items():
        if loc >= nparams and gets.get(loc, 0) == 0: dead_tees += cnt
    for loc, cnt in sets.items():
        if loc >= nparams and gets.get(loc, 0) == 0: dead_sets += cnt
assert dead_tees == 0, f"expected 0 dead extra-local local.tee in Wave 4 output, got {dead_tees}"
assert dead_sets == 0, f"expected 0 dead extra-local local.set in Wave 4 output, got {dead_sets}"
assert struct_sets_in_non_cell >= 1, "expected >=1 self-recursive closure env struct.set back-patch at field >= 1"
assert max_extra_locals >= 128, f"expected wideUlebBoundary to exceed 128 live locals, got {max_extra_locals}"
PY
W4_OUT="$(node -e '
const fs = require("fs");
const { pathToFileURL } = require("url");
(async () => {
  const bytes = fs.readFileSync(process.argv[1]);
  if (!WebAssembly.validate(bytes)) { console.error("INVALID WAVE4 WASM"); process.exit(1); }
  const mod = await import(pathToFileURL(process.argv[2]).href);
  const inst = await mod.instantiate(bytes);
  // n=4: r1=11, r2=4+3+2+1+2=12, r3=14, r4=14, r5=11, r6=wideUlebBoundary(4), gCounter=16
  console.log(String(inst.exports.wave4_run(4n)));
})();
' "$TMP_DIR/wave4_locals.wasm" "$TMP_DIR/wave4_locals.mjs")"
cat > "$TMP_DIR/wave4_nat.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.{intToStr}
data Triple { a: Int, b: Int, c: Int }
def gCounter: Cell Int = cell 0
def gInitFn: Int -> Int = {
    let base = { gCounter <- @gCounter + 10; @gCounter };
    let unused = { gCounter <- @gCounter + 5; 999 };
    (x: Int) -> x + base
}
def applyTwice(f: Int -> Int, x: Int): Int = f(f(x))
def selfRecPass(f: Int -> Int, n: Int): Int = if (n <= 0) 0 else f(n)
def selfRecValueCapture(n: Int, base: Int): Int = {
    let rec = (k: Int) -> if (k <= 0) base else k + selfRecPass(rec, k - 1);
    rec(n)
}
def singleFvClosure(k: Int): Int -> Int = (x: Int) -> x + k
def matchAliasSum(t: Triple): Int = match t { Triple { a: x, b: y, c: z } -> x + y * 2 + z * 3 }
def directSingleUseCls(n: Int): Int = { let f = if (n > 0) ((x: Int) -> x + n) else ((x: Int) -> x * 2); f(7) }
def bumpWide(x: Int): Int = x + 1
def wideUlebBoundary(n: Int): Int = {
    let a0 = bumpWide(n); let a1 = bumpWide(a0); let a2 = bumpWide(a1); let a3 = bumpWide(a2);
    let a4 = bumpWide(a3); let a5 = bumpWide(a4); let a6 = bumpWide(a5); let a7 = bumpWide(a6);
    let a8 = bumpWide(a7); let a9 = bumpWide(a8); let a10 = bumpWide(a9); let a11 = bumpWide(a10);
    let a12 = bumpWide(a11); let a13 = bumpWide(a12); let a14 = bumpWide(a13); let a15 = bumpWide(a14);
    let a16 = bumpWide(a15); let a17 = bumpWide(a16); let a18 = bumpWide(a17); let a19 = bumpWide(a18);
    let a20 = bumpWide(a19); let a21 = bumpWide(a20); let a22 = bumpWide(a21); let a23 = bumpWide(a22);
    let a24 = bumpWide(a23); let a25 = bumpWide(a24); let a26 = bumpWide(a25); let a27 = bumpWide(a26);
    let a28 = bumpWide(a27); let a29 = bumpWide(a28); let a30 = bumpWide(a29); let a31 = bumpWide(a30);
    let b0 = a0 + a1; let b1 = a2 + a3; let b2 = a4 + a5; let b3 = a6 + a7;
    let b4 = a8 + a9; let b5 = a10 + a11; let b6 = a12 + a13; let b7 = a14 + a15;
    let b8 = a16 + a17; let b9 = a18 + a19; let b10 = a20 + a21; let b11 = a22 + a23;
    let b12 = a24 + a25; let b13 = a26 + a27; let b14 = a28 + a29; let b15 = a30 + a31;
    let c0 = bumpWide(b0); let c1 = bumpWide(b1); let c2 = bumpWide(b2); let c3 = bumpWide(b3);
    let c4 = bumpWide(b4); let c5 = bumpWide(b5); let c6 = bumpWide(b6); let c7 = bumpWide(b7);
    let c8 = bumpWide(b8); let c9 = bumpWide(b9); let c10 = bumpWide(b10); let c11 = bumpWide(b11);
    let c12 = bumpWide(b12); let c13 = bumpWide(b13); let c14 = bumpWide(b14); let c15 = bumpWide(b15);
    let d0 = bumpWide(c0); let d1 = bumpWide(c1); let d2 = bumpWide(c2); let d3 = bumpWide(c3);
    let d4 = bumpWide(c4); let d5 = bumpWide(c5); let d6 = bumpWide(c6); let d7 = bumpWide(c7);
    let d8 = bumpWide(c8); let d9 = bumpWide(c9); let d10 = bumpWide(c10); let d11 = bumpWide(c11);
    let d12 = bumpWide(c12); let d13 = bumpWide(c13); let d14 = bumpWide(c14); let d15 = bumpWide(c15);
    let e0 = bumpWide(d0); let e1 = bumpWide(d1); let e2 = bumpWide(d2); let e3 = bumpWide(d3);
    let e4 = bumpWide(d4); let e5 = bumpWide(d5); let e6 = bumpWide(d6); let e7 = bumpWide(d7);
    let e8 = bumpWide(d8); let e9 = bumpWide(d9); let e10 = bumpWide(d10); let e11 = bumpWide(d11);
    let e12 = bumpWide(d12); let e13 = bumpWide(d13); let e14 = bumpWide(d14); let e15 = bumpWide(d15);
    let f0 = bumpWide(e0); let f1 = bumpWide(e1); let f2 = bumpWide(e2); let f3 = bumpWide(e3);
    let f4 = bumpWide(e4); let f5 = bumpWide(e5); let f6 = bumpWide(e6); let f7 = bumpWide(e7);
    let f8 = bumpWide(e8); let f9 = bumpWide(e9); let f10 = bumpWide(e10); let f11 = bumpWide(e11);
    let f12 = bumpWide(e12); let f13 = bumpWide(e13); let f14 = bumpWide(e14); let f15 = bumpWide(e15);
    let g0 = bumpWide(f0); let g1 = bumpWide(f1); let g2 = bumpWide(f2); let g3 = bumpWide(f3);
    let g4 = bumpWide(f4); let g5 = bumpWide(f5); let g6 = bumpWide(f6); let g7 = bumpWide(f7);
    let g8 = bumpWide(f8); let g9 = bumpWide(f9); let g10 = bumpWide(f10); let g11 = bumpWide(f11);
    let g12 = bumpWide(f12); let g13 = bumpWide(f13); let g14 = bumpWide(f14); let g15 = bumpWide(f15);
    let h0 = bumpWide(g0); let h1 = bumpWide(g1); let h2 = bumpWide(g2); let h3 = bumpWide(g3);
    let h4 = bumpWide(g4); let h5 = bumpWide(g5); let h6 = bumpWide(g6); let h7 = bumpWide(g7);
    let h8 = bumpWide(g8); let h9 = bumpWide(g9); let h10 = bumpWide(g10); let h11 = bumpWide(g11);
    let h12 = bumpWide(g12); let h13 = bumpWide(g13); let h14 = bumpWide(g14); let h15 = bumpWide(g15);
    (a0 + a31 + b0 + b15 + c0 + c15 + d0 + d15 + e0 + e15 + f0 + f15 + g0 + g15 + h0 + h15) % 97
}
def main(): Void = {
    let side = { gCounter <- @gCounter + 1; 42 };
    let addK = singleFvClosure(4);
    let r1 = applyTwice(addK, 3);
    let r2 = selfRecValueCapture(4, 2);
    let r3 = matchAliasSum(Triple { a: 1, b: 2, c: 3 });
    let r4 = gInitFn(4);
    let r5 = directSingleUseCls(4);
    let r6 = wideUlebBoundary(4);
    printLn(intToStr(r1 + r2 + r3 + r4 + r5 + r6 + @gCounter))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/wave4_nat$EXE_EXT" "$TMP_DIR/wave4_nat.sdr"
W4_NAT="$("$TMP_DIR/wave4_nat$EXE_EXT")"
assert_eq "wave4_locals_and_zero_dead_tee" "$W4_NAT" "$W4_OUT"

echo "All $PASS WasmGC Wave 3+4 tests passed!"

#!/bin/sh
set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
CC="${CC:-clang}"
PYTHON="${PYTHON:-python3}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_tagged_union_zst.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

HOST_CC_TARGET=""
IS_WIN=0
if [ "${OS:-}" = "Windows_NT" ] || case "$(uname -s)" in MINGW*|MSYS*|CYGWIN*) true ;; *) false ;; esac; then
    IS_WIN=1
fi
case "$(uname -s)" in
    Darwin)
        export MACOSX_DEPLOYMENT_TARGET=14.0
        case "$(uname -m)" in
            arm64|aarch64) HOST_CC_TARGET="-target arm64-apple-macosx14.0" ;;
            x86_64|amd64)  HOST_CC_TARGET="-target x86_64-apple-macosx14.0" ;;
        esac
        ;;
esac

cmp_out() {
    expected_file="$1"
    actual_file="$2"
    tr -d '\r' < "$actual_file" > "$actual_file.lf"
    diff -u "$expected_file" "$actual_file.lf"
}

echo "[1/8] Checking LLVM IR layout, zero-alloc, newtype transparency, ZST, 1B enum, tagless boxed ADT & rodata..."
cat > "$TMP_DIR/tu_layout.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.str.{intToStr, floatToStr}
use std.generic.Unit
use std.simd.{L4, F32, splat, extract}

pub data Marker { Marker }

pub data Color6 { Red, Green, Blue, Cyan, Magenta, Yellow }

pub data UserId(Int)
pub data WrapStr(String)
pub data BigBoxed {
    b0: Int, b1: Int, b2: Int, b3: Int, b4: Int,
    b5: Int, b6: Int, b7: Int, b8: Int, b9: Int,
}
pub data WrapBox(BigBoxed)
pub extern data BigCStruct {
    c0: Int, c1: Int, c2: Int, c3: Int, c4: Int,
    c5: Int, c6: Int, c7: Int, c8: Int,
}
pub data WrapBigC(BigCStruct)
pub extern data ExtSingle { v: Int }
pub data WrapSimd(Simd L4 F32)
pub data HostZst { m: Marker, x: Int }
pub data Loop(Loop)

pub data Token {
    TokEof,
    TokInt(Int),
    TokFloat(Float),
    TokIdent(String),
    TokStr(String),
    TokPair(String, Int),
}

pub data HugeSum {
    HsEmpty,
    HsA(Int, Int, Int, Int),
    HsB(Int, Int, Int, Int),
}

pub data InlineCellHost {
    cnt: Cell Int,
    tag0: Int,
    tag1: Int,
    tag2: Int,
    tag3: Int,
    tag4: Int,
    tag5: Int,
    tag6: Int,
    tag7: Int,
}

effect AbortInt {
    def abortInt(code: Int): Never,
}

effect AbortTri {
    def abortTri(code: Int): Never,
}

effect MultiChoice {
    def pick(): Bool,
}

pub def mkResII(b: Bool, x: Int): Result Int Int =
    if (b) Ok(x) else Err(x + 1)

pub def mkResSS(b: Bool, s: String): Result String String =
    if (b) Ok(s) else Err(s)

pub def mkResSI(b: Bool, s: String, n: Int): Result String Int =
    if (b) Ok(s) else Err(n)

pub def mkToken(k: Int, s: String, n: Int, f: Float): Token =
    if (k == 0) TokEof
    else if (k == 1) TokInt(n)
    else if (k == 2) TokFloat(f)
    else if (k == 3) TokIdent(s)
    else if (k == 4) TokStr(s)
    else TokPair(s, n)

pub def scoreToken(t: Token): Int = match t {
    TokEof -> 0,
    TokInt(n) -> n,
    TokFloat(f) -> floatToInt(f),
    TokIdent(s) -> strLen(s),
    TokStr(s) -> strLen(s) + 10,
    TokPair(s, n) -> strLen(s) + n,
}

pub def idUserId(u: UserId): UserId = match u { UserId(n) -> UserId(n + 1) }

pub def lenWrapStr(w: WrapStr): Int = match w { WrapStr(s) -> strLen(s) }

pub def mkOptWrapStr(b: Bool, s: String): Option WrapStr =
    if (b) Some(WrapStr(s)) else None

pub def readWrapBox(w: WrapBox): Int = match w { WrapBox(b) -> b.b0 + b.b9 }

pub def mkBigBoxed(x: Int): BigBoxed =
    BigBoxed { b0: x, b1: x + 1, b2: x + 2, b3: x + 3, b4: x + 4, b5: x + 5, b6: x + 6, b7: x + 7, b8: x + 8, b9: x + 9 }

pub def readBigCStruct(w: WrapBigC): Int = match w { WrapBigC(c) -> c.c0 + c.c8 }

pub def readExtSingle(e: ExtSingle): Int = e.v

pub def mkMarker(): Marker = Marker

pub def mkUnit(): Unit = Unit

pub def mkColor(k: Int): Color6 =
    if (k == 0) Red else if (k == 1) Green else if (k == 2) Blue
    else if (k == 3) Cyan else if (k == 4) Magenta else Yellow

pub def mkOptColor(b: Bool, c: Color6): Option Color6 =
    if (b) Some(c) else None

pub def mkMarkerArr(n: Int): MutArray Marker = arrayNew(n, Marker)

pub def mkHostZstArr(n: Int): MutArray HostZst = arrayNew(n, HostZst { m: Marker, x: 7 })

pub def mkHugeSum(b: Bool, x: Int): HugeSum =
    if (b) HsA(x, x + 1, x + 2, x + 3) else HsB(x + 4, x + 5, x + 6, x + 7)

pub def runAbortInt(x: Int): Int / AbortInt =
    if (x < 0) AbortInt.abortInt(-x) else x + 10

pub def runAbortTri(x: Int): (Int, Int, Int) / AbortTri =
    if (x < 0) AbortTri.abortTri(-x) else (x, x + 1, x + 2)

pub def sumWrapSimd(p: (WrapSimd, Int)): Int = {
    let (WrapSimd(v), k) = p;
    let one: Simd L4 F32 = splat(floatToF32(1.0));
    let v2 = v + one;
    floatToInt(f32ToFloat(extract(v2, 0))) + k
}

// Static .rodata constants with overlapping tagged unions (Float, Float32, Int32, Bool, String, nested)
pub data MixedConst {
    McZero,
    McF64(Float),
    McF32(Float32, Int32),
    McBoolStr(Bool, String),
    McNested(Result String Int, Option Color6),
}

def gTokPair: Token = TokPair("rodata", 42)
def gTokFlt: Token = TokFloat(3.5)
def gMcF64: MixedConst = McF64(6.25)
def gMcF32: MixedConst = McF32(floatToF32(2.5), intToI32(19))
def gMcBs: MixedConst = McBoolStr(true, "hello")
def gMcNest: MixedConst = McNested(Err(77), Some(Magenta))

def fmtMixed(m: MixedConst): String = match m {
    McZero -> "z",
    McF64(f) -> "f64:" + intToStr(floatToInt(f * 4.0)),
    McF32(f, i) -> "f32:" + intToStr(floatToInt(f32ToFloat(f) * 2.0)) + ":" + intToStr(i32ToInt(i)),
    McBoolStr(b, s) -> "bs:" + (if (b) "1" else "0") + ":" + s,
    McNested(r, oc) -> {
        let rs = match r { Ok(s) -> s, Err(n) -> intToStr(n) };
        let cs = match oc { Some(Magenta) -> "M", Some(_) -> "O", None -> "N" };
        "nest:" + rs + ":" + cs
    },
}

def main(): Void = {
    let r1 = mkResII(true, 41);
    let r2 = mkResSS(false, "abc");
    let r3 = mkResSI(true, "xy", 9);
    let t = mkToken(5, "hi", 10, 2.0);
    let u = idUserId(UserId(99));
    let ws = lenWrapStr(WrapStr("sidra"));
    let ows = match mkOptWrapStr(true, "ok") { Some(WrapStr(s)) -> strLen(s), None -> -1 };
    let wb = readWrapBox(WrapBox(mkBigBoxed(10)));
    let wbc = readBigCStruct(WrapBigC(BigCStruct { c0: 1, c1: 2, c2: 3, c3: 4, c4: 5, c5: 6, c6: 7, c7: 8, c8: 9 }));
    let es = readExtSingle(ExtSingle { v: 13 });
    let _ = mkMarker();
    let _ = mkUnit();
    let oc = match mkOptColor(true, mkColor(4)) { Some(Magenta) -> 1, _ -> 0 };
    let ma = mkMarkerArr(8);
    let ha = mkHostZstArr(4);
    let hs = match mkHugeSum(true, 5) { HsA(a, b, c, d) -> a + b + c + d, _ -> 0 };
    let ai = match runAbortInt(7) { v -> v, effect AbortInt.abortInt(c) -> c };
    let at = match runAbortTri(3) { (a, b, c) -> a + b + c, effect AbortTri.abortTri(c) -> c };
    let sws = sumWrapSimd((WrapSimd(splat(floatToF32(4.0))), 3));
    let host = InlineCellHost { cnt: cell 10, tag0: 1, tag1: 2, tag2: 3, tag3: 4, tag4: 5, tag5: 6, tag6: 7, tag7: 8 };
    host.cnt <- @host.cnt + 32;
    let tokArr = arrayNew(3, TokEof);
    arraySet(tokArr, 1, gTokPair);
    arraySet(tokArr, 2, gTokFlt);
    let s1 = match r1 { Ok(n) -> n, Err(n) -> n };
    let s2 = match r2 { Ok(s) -> strLen(s), Err(s) -> strLen(s) };
    let s3 = match r3 { Ok(s) -> strLen(s), Err(n) -> n };
    let su = match u { UserId(n) -> n };
    let out = intToStr(s1) + "|" + intToStr(s2) + "|" + intToStr(s3)
        + "|" + intToStr(scoreToken(t)) + "|" + intToStr(su) + "|" + intToStr(ws)
        + "|" + intToStr(ows) + "|" + intToStr(wb) + "|" + intToStr(wbc)
        + "|" + intToStr(es) + "|" + intToStr(oc) + "|" + intToStr(arrayLen(ma))
        + "|" + intToStr(arrayLen(ha)) + "|" + intToStr(hs) + "|" + intToStr(ai)
        + "|" + intToStr(at) + "|" + intToStr(sws)
        + "|" + intToStr(@host.cnt + host.tag7)
        + "|" + intToStr(scoreToken(arrayGet(tokArr, 1)) + scoreToken(arrayGet(tokArr, 2)))
        + "|" + fmtMixed(gMcF64) + "|" + fmtMixed(gMcF32)
        + "|" + fmtMixed(gMcBs) + "|" + fmtMixed(gMcNest);
    printLn(out)
}
EOF

"$SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/tu_layout.ll" "$TMP_DIR/tu_layout.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/tu_layout_bin" "$TMP_DIR/tu_layout.sdr"
"$TMP_DIR/tu_layout_bin" > "$TMP_DIR/tu_layout.out"
cat > "$TMP_DIR/tu_layout.exp" << 'EOF'
41|3|2|12|100|5|2|29|10|13|1|8|4|26|17|12|8|50|51|f64:25|f32:5:19|bs:1:hello|nest:77:M
EOF
cmp_out "$TMP_DIR/tu_layout.exp" "$TMP_DIR/tu_layout.out"

"$PYTHON" - "$TMP_DIR/tu_layout.ll" << 'PY'
import re, sys

ir = open(sys.argv[1], encoding="utf-8").read()

def fn_sig(name):
    m = re.search(rf"^define .*@\"?[^\s\"(]*{re.escape(name)}\"?\(([^)]*)\)", ir, re.M)
    assert m, f"missing function {name} in IR"
    return m.group(0)

def fn_body(name):
    m = re.search(rf"^define .*@\"?[^\s\"(]*{re.escape(name)}\"?\([^\n]*\n(.*?)^\}}", ir, re.M | re.S)
    assert m, f"missing function body {name} in IR"
    return m.group(1)

# 1. Overlapping tagged union unboxed sums
sig_res_ii = fn_sig("mkResII")
assert "{ i8, i64 }" in sig_res_ii, f"Result Int Int should be {{ i8, i64 }}, got: {sig_res_ii}"
assert "rc_alloc" not in fn_body("mkResII"), "mkResII should not allocate"

sig_res_ss = fn_sig("mkResSS")
assert "{ i8, ptr }" in sig_res_ss, f"Result String String should be {{ i8, ptr }}, got: {sig_res_ss}"
assert "rc_alloc" not in fn_body("mkResSS"), "mkResSS should not allocate"

sig_res_si = fn_sig("mkResSI")
assert "{ i8, ptr, i64 }" in sig_res_si, f"Result String Int should be {{ i8, ptr, i64 }}, got: {sig_res_si}"
assert "rc_alloc" not in fn_body("mkResSI"), "mkResSI should not allocate"

sig_tok = fn_sig("mkToken")
assert "{ i8, ptr, i64 }" in sig_tok, f"6-variant Token should be {{ i8, ptr, i64 }}, got: {sig_tok}"
assert "rc_alloc" not in fn_body("mkToken"), "mkToken should not allocate"
assert "rc_alloc" not in fn_body("scoreToken"), "scoreToken should not allocate"

# 2. L2 $EffRes Int (16B) & $EffRes (Int, Int, Int) (32B unboxed, zero alloc!)
sig_ai = fn_sig("runAbortInt")
assert "{ i8, i64 }" in sig_ai, f"$EffRes Int should be {{ i8, i64 }}, got: {sig_ai}"
assert "rc_alloc" not in fn_body("runAbortInt"), "runAbortInt should not allocate"

sig_at = fn_sig("runAbortTri")
assert "{ i8, i64, i64, i64 }" in sig_at, f"$EffRes (Int,Int,Int) should be {{ i8, i64, i64, i64 }}, got: {sig_at}"
assert "rc_alloc" not in fn_body("runAbortTri"), "runAbortTri should not allocate"

# 3. Unboxed 24B layout `{ i8, ptr, i64 }` (multi-shot `multi k` removed in Wave C1a; one-shot L3 covered in tu_gc_stress/tu_parity)
assert "{ i8, ptr, i64 }" in ir, "expected { i8, ptr, i64 } for unboxed Token / Result String Int"

# 4. Transparent Newtypes
sig_uid = fn_sig("idUserId")
assert re.search(r"\bi64\s+@", sig_uid) and re.search(r"\(i64\b", sig_uid) and "{ i64 }" not in sig_uid, f"UserId(Int) should erase to i64, got: {sig_uid}"

sig_ws = fn_sig("lenWrapStr")
assert "ptr " in sig_ws and "{ ptr }" not in sig_ws, f"WrapStr(String) should erase to bare ptr, got: {sig_ws}"

sig_ows = fn_sig("mkOptWrapStr")
assert re.search(r"\bptr\s+@", sig_ows) and "{" not in sig_ows.split("@")[0], f"Option WrapStr must preserve null-niche bare ptr, got: {sig_ows}"

sig_wb = fn_sig("readWrapBox")
assert "nonnull" in sig_wb and "dereferenceable(80)" in sig_wb, f"WrapBox(BigBoxed) should preserve nonnull dereferenceable(80) (tagless!), got: {sig_wb}"

sig_wbc = fn_sig("readBigCStruct")
assert "{ i64, i64, i64, i64, i64, i64, i64, i64, i64 }" in sig_wbc, f"WrapBigC should unwrap >64B extern struct by value, got: {sig_wbc}"

sig_ext = fn_sig("readExtSingle")
assert "{ i64 }" in sig_ext, f"extern data ExtSingle must NOT be transparently erased, got: {sig_ext}"

# 5. ZST & 1B Pure Enum
sig_mk = fn_sig("mkMarker")
assert re.search(r"\bi8\s+@", sig_mk), f"ZST Marker should lower to i8, got: {sig_mk}"
assert "ret i8 0" in fn_body("mkMarker"), f"mkMarker should return i8 0, got:\n{fn_body('mkMarker')}"

sig_unit = fn_sig("mkUnit")
assert re.search(r"\bi8\s+@", sig_unit) and "ret i8 0" in fn_body("mkUnit"), f"std.generic.Unit should lower to i8 0, got: {sig_unit}"

sig_col = fn_sig("mkColor")
assert re.search(r"\bi8\s+@", sig_col), f"Color6 pure enum should lower to i8, got: {sig_col}"

sig_ocol = fn_sig("mkOptColor")
assert re.search(r"\bi8\s+@", sig_ocol) and "{" not in sig_ocol.split("@")[0], f"Option Color6 should be 1B i8 scalar niche, got: {sig_ocol}"

# ZST & HostZst arrays must use noscan (`desc_id == 0`, header `i64 1` in `@rc_alloc(..., i64 1)`)
body_ma = fn_body("mkMarkerArr")
assert "rc_alloc(" in body_ma and ", i64 1)" in body_ma, f"MutArray Marker must be noscan (desc_id=0), got:\n{body_ma}"
body_ha = fn_body("mkHostZstArr")
assert "rc_alloc(" in body_ha and ", i64 1)" in body_ha, f"MutArray HostZst must be noscan (desc_id=0), got:\n{body_ha}"

# 6. Single-constructor boxed ADT tagless layout (BigBoxed = 80B -> class 8 = 96B slot, not 88B -> class 9 = 112B!)
body_bb = fn_body("mkBigBoxed")
assert "@rc_alloc_small(i64 8," in body_bb and "@rc_alloc_small(i64 9," not in body_bb, f"BigBoxed should allocate 80B tagless (class 8), got:\n{body_bb}"

# 7. >32B 2+ payload sum stays boxed (returns ptr)
sig_hs = fn_sig("mkHugeSum")
assert re.search(r"\bptr\s+@", sig_hs), f"HugeSum (>32B) should stay boxed ptr, got: {sig_hs}"

print("PASS [tu_ir_layout_and_zero_alloc]")
PY

echo "[2/8] Running mixed pointer+scalar GC stress & evacuating soundness test..."
cat > "$TMP_DIR/tu_gc_stress.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.str.{intToStr}

pub data Marker { Marker }
pub data Color6 { Red, Green, Blue, Cyan, Magenta, Yellow }
pub data WrapStr(String)

pub data Token {
    TokEof,
    TokInt(Int),
    TokFloat(Float),
    TokIdent(String),
    TokStr(String),
    TokPair(String, Int),
}

pub data BoxedHolder {
    h0: Token,
    h1: Result String Int,
    h2: Option WrapStr,
    h3: Color6,
    h4: Marker,
    h5: Int,
    h6: Int,
    h7: Int,
    h8: Int,
}

effect AbortMix {
    def abortMix(t: Token): Never,
}

effect ChoiceMix {
    def pick(): Bool,
}

def gCell: Cell Token = cell TokPair("global_init", 0x100004000)

def mkFreshStr(prefix: String, i: Int): String =
    prefix + "_" + intToStr(i) + "_" + intToStr(i * 17 + 3)

def churnHeap(n: Int): Int = {
    let acc = for (i = 0, acc = 0) {
        if (i < n) {
            let s = "garbage_" + intToStr(i) + "_padding_text_to_trigger_evac";
            let acc = acc + strLen(s);
            continue(i + 1, acc)
        } else acc
    };
    acc
}

def evalAbort(k: Int): Token / AbortMix = {
    let s = mkFreshStr("ab", k);
    if (k % 3 == 0) AbortMix.abortMix(TokPair(s, 0x100008000 + k))
    else if (k % 3 == 1) TokInt(0x1234567890 + k)
    else TokIdent(s)
}

def evalMulti(base: Int): Token / ChoiceMix = {
    let tag = mkFreshStr("mc", base);
    if (ChoiceMix.pick()) {
        if (ChoiceMix.pick()) TokPair(tag, 0x100000000 + base)
        else TokInt(0 - 1 - base)
    } else {
        TokStr(tag + "_alt")
    }
}

def checkToken(t: Token, expectedInt: Int, expectedStr: String): Bool = match t {
    TokEof -> expectedInt == 0 && expectedStr == "",
    TokInt(n) -> n == expectedInt,
    TokFloat(f) -> floatToInt(f) == expectedInt,
    TokIdent(s) -> s == expectedStr,
    TokStr(s) -> s == expectedStr,
    TokPair(s, n) -> s == expectedStr && n == expectedInt,
}

def main(): Void = {
    let n = 256;
    let arr: MutArray Token = arrayNew(n, TokEof);
    let resArr: MutArray (Result String Int) = arrayNew(n, Err(0));
    let optArr: MutArray (Option WrapStr) = arrayNew(n, None);

    // Populate with pointer-like integer patterns interleaved with fresh heap strings
    for (i = 0) {
        if (i < n) {
            let idx = i;
            let ptrLike1 = 0x100000000 + idx * 8;
            let ptrLike2 = 0x1234567890 + idx * 16;
            let s = mkFreshStr("tok", idx);
            let tok = if (idx % 6 == 0) TokInt(ptrLike1)
                else if (idx % 6 == 1) TokPair(s, ptrLike2)
                else if (idx % 6 == 2) TokIdent(s)
                else if (idx % 6 == 3) TokInt(0 - 1 - idx)
                else if (idx % 6 == 4) TokStr(s)
                else TokEof;
            arraySet(arr, idx, tok);

            let r = if (idx % 2 == 0) Ok(mkFreshStr("res", idx)) else Err(ptrLike1);
            arraySet(resArr, idx, r);

            let o = if (idx % 2 == 0) Some(WrapStr(mkFreshStr("opt", idx))) else None;
            arraySet(optArr, idx, o);

            if (idx % 32 == 0) {
                gCell <- TokPair(mkFreshStr("glob", idx), ptrLike2)
            };
            continue(idx + 1)
        }
    };

    // Capture overlapping sum inside a boxed ADT and a closure
    let holder = BoxedHolder {
        h0: TokPair(mkFreshStr("hold", 7), 0x100004000),
        h1: Ok(mkFreshStr("hres", 9)),
        h2: Some(WrapStr(mkFreshStr("hopt", 11))),
        h3: Cyan,
        h4: Marker,
        h5: 1, h6: 2, h7: 3, h8: 4,
    };
    let capturedTok = TokPair(mkFreshStr("cap", 5), 0x10000C000);
    let capturedInt = TokInt(0x10000E000);
    let cl = () -> (capturedTok, capturedInt);

    // Force heavy GC evacuation cycles
    let _ = churnHeap(2000);

    // Verify all array elements, globals, boxed holders, closures, and effects survived bit-exact!
    let ok = cell true;
    for (j = 0) {
        if (j < n) {
            let idx = j;
            let ptrLike1 = 0x100000000 + idx * 8;
            let ptrLike2 = 0x1234567890 + idx * 16;
            let s = mkFreshStr("tok", idx);
            let t = arrayGet(arr, idx);
            let tOk = if (idx % 6 == 0) checkToken(t, ptrLike1, "")
                else if (idx % 6 == 1) checkToken(t, ptrLike2, s)
                else if (idx % 6 == 2) checkToken(t, 0, s)
                else if (idx % 6 == 3) checkToken(t, 0 - 1 - idx, "")
                else if (idx % 6 == 4) checkToken(t, 0, s)
                else checkToken(t, 0, "");
            if (!tOk) { ok <- false };

            let rOk = match arrayGet(resArr, idx) {
                Ok(rs) -> idx % 2 == 0 && rs == mkFreshStr("res", idx),
                Err(rn) -> idx % 2 == 1 && rn == ptrLike1,
            };
            if (!rOk) { ok <- false };

            let oOk = match arrayGet(optArr, idx) {
                Some(WrapStr(os)) -> idx % 2 == 0 && os == mkFreshStr("opt", idx),
                None -> idx % 2 == 1,
            };
            if (!oOk) { ok <- false };
            continue(idx + 1)
        }
    };

    // Check global cell
    if (!checkToken(@gCell, 0x1234567890 + 224 * 16, mkFreshStr("glob", 224))) {
        ok <- false
    };
    // Check boxed holder
    if (!checkToken(holder.h0, 0x100004000, mkFreshStr("hold", 7))) { ok <- false };
    let _ = match holder.h1 {
        Ok(s) -> if (s != mkFreshStr("hres", 9)) { ok <- false },
        Err(_) -> { ok <- false },
    };
    let _ = match holder.h2 {
        Some(WrapStr(s)) -> if (s != mkFreshStr("hopt", 11)) { ok <- false },
        None -> { ok <- false },
    };
    // Check closure captures
    let (ct1, ct2) = cl();
    if (!checkToken(ct1, 0x10000C000, mkFreshStr("cap", 5))) { ok <- false };
    if (!checkToken(ct2, 0x10000E000, "")) { ok <- false };

    // Check L2 abortive and L3 multi-shot effects under GC pressure
    for (k = 0) {
        if (k < 30) {
            let cur = k;
            let rAb = match evalAbort(cur) { v -> v, effect AbortMix.abortMix(t) -> t };
            let abOk = if (cur % 3 == 0) checkToken(rAb, 0x100008000 + cur, mkFreshStr("ab", cur))
                else if (cur % 3 == 1) checkToken(rAb, 0x1234567890 + cur, "")
                else checkToken(rAb, 0, mkFreshStr("ab", cur));
            if (!abOk) { ok <- false };

            let mSum = match evalMulti(cur) {
                v -> match v {
                    TokPair(s, n) -> if (s == mkFreshStr("mc", cur) && n == 0x100000000 + cur) 1 else 0,
                    TokInt(n) -> if (n == 0 - 1 - cur) 10 else 0,
                    TokStr(s) -> if (s == mkFreshStr("mc", cur) + "_alt") 100 else 0,
                    _ -> 0,
                },
                effect ChoiceMix.pick(), cont -> resumeWith(cont, true),
            };
            if (mSum != 1) { ok <- false };
            continue(cur + 1)
        }
    };

    printLn(if (@ok) "GC_STRESS_OK" else "GC_STRESS_FAIL")
}
EOF

"$SIDRA_BIN" build --no-project --no-cache -O2 --gc-verify --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/tu_gc_stress_bin" "$TMP_DIR/tu_gc_stress.sdr"
GC_OUT="$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 SIDRA_GC_EVAC_ALWAYS=1 "$TMP_DIR/tu_gc_stress_bin")"
test "$GC_OUT" = "GC_STRESS_OK"
echo "PASS [tu_gc_stress_evac_soundness]"

echo "[3/8] Running 4-backend & opt-level parity (Native -O2/-O0/-g, Eval, JS, WasmGC)..."
cat > "$TMP_DIR/tu_parity.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.str.{intToStr}
use std.generic.Unit

pub data Marker { Marker }
pub data Color6 { Red, Green, Blue, Cyan, Magenta, Yellow }
pub data UserId(Int)
pub data WrapStr(String)
pub data Token {
    TokEof,
    TokInt(Int),
    TokFloat(Float),
    TokIdent(String),
    TokStr(String),
    TokPair(String, Int),
}

effect AbortP {
    def fail(msg: String): Never,
}

effect ChoiceP {
    def pick(): Bool,
}

def sumToks(ts: List Token): Int = match ts {
    Nil -> 0,
    Cons(h, t) -> {
        let v = match h {
            TokEof -> 0,
            TokInt(a) -> a,
            TokFloat(b) -> floatToInt(b * 2.0),
            TokIdent(c) -> strLen(c),
            TokStr(d) -> strLen(d),
            TokPair(e, f) -> strLen(e) + f,
        };
        v + sumToks(t)
    },
}

def doAbort(): Int / AbortP =
    if (true) AbortP.fail("boom") else 0

def doChoice(): Int / ChoiceP = {
    let a = if (ChoiceP.pick()) 10 else 20;
    let b = if (ChoiceP.pick()) 1 else 2;
    a + b
}

def runAll(): String = {
    let ts: List Token = [TokEof, TokInt(42), TokFloat(3.5), TokIdent("abc"), TokStr("xyz"), TokPair("k", 7)];
    let s1 = intToStr(sumToks(ts));
    let UserId(uid) = UserId(123);
    let o1: Option WrapStr = Some(WrapStr("wrap"));
    let o2: Option WrapStr = None;
    let s2 = match (o1, o2) {
        (Some(WrapStr(a)), None) -> a + ":" + intToStr(uid),
        _ -> "bad",
    };
    let c: Option Color6 = Some(Cyan);
    let s3 = match (Marker, Unit, c) {
        (Marker, Unit, Some(Cyan)) -> "zst-cyan",
        _ -> "bad",
    };
    let r1: Result String Int = Ok("hi");
    let r2: Result String Int = Err(-99);
    let s4 = match (r1, r2) {
        (Ok(a), Err(b)) -> a + ":" + intToStr(b),
        _ -> "bad",
    };
    let ab = match doAbort() {
        v -> intToStr(v),
        effect AbortP.fail(m) -> m,
    };
    let mc = match doChoice() {
        v -> v,
        effect ChoiceP.pick(), k -> resumeWith(k, true),
    };
    s1 + "|" + s2 + "|" + s3 + "|" + s4 + "|" + ab + "|" + intToStr(mc)
}

def main(): Void = printLn(runAll())
EOF

cat > "$TMP_DIR/tu_parity.exp" << 'EOF'
63|wrap:123|zst-cyan|hi:-99|boom|11
EOF

"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/tu_p_o2" "$TMP_DIR/tu_parity.sdr"
"$TMP_DIR/tu_p_o2" > "$TMP_DIR/tu_p_o2.out"
cmp_out "$TMP_DIR/tu_parity.exp" "$TMP_DIR/tu_p_o2.out"

"$SIDRA_BIN" build --no-project --no-cache -O0 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/tu_p_o0" "$TMP_DIR/tu_parity.sdr"
"$TMP_DIR/tu_p_o0" > "$TMP_DIR/tu_p_o0.out"
cmp_out "$TMP_DIR/tu_parity.exp" "$TMP_DIR/tu_p_o0.out"

"$SIDRA_BIN" build --no-project --no-cache -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/tu_p_dbg" "$TMP_DIR/tu_parity.sdr"
"$TMP_DIR/tu_p_dbg" > "$TMP_DIR/tu_p_dbg.out"
cmp_out "$TMP_DIR/tu_parity.exp" "$TMP_DIR/tu_p_dbg.out"

"$SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/tu_parity.sdr" > "$TMP_DIR/tu_p_eval.out"
cmp_out "$TMP_DIR/tu_parity.exp" "$TMP_DIR/tu_p_eval.out"

if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" build --no-project --no-cache --target js -O2 -o "$TMP_DIR/tu_p_js.mjs" "$TMP_DIR/tu_parity.sdr"
    (cd "$TMP_DIR" && node tu_p_js.mjs > tu_p_js.out)
    cmp_out "$TMP_DIR/tu_parity.exp" "$TMP_DIR/tu_p_js.out"

    "$SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 -o "$TMP_DIR/tu_p_wgc.wasm" "$TMP_DIR/tu_parity.sdr"
    (cd "$TMP_DIR" && node tu_p_wgc.mjs > tu_p_wgc.out)
    cmp_out "$TMP_DIR/tu_parity.exp" "$TMP_DIR/tu_p_wgc.out"
    echo "PASS [tu_4backend_and_opt_parity]: Native(-O2/-O0/-g) + Eval + JS + WasmGC"
else
    echo "PASS [tu_native_and_eval_parity]: Native(-O2/-O0/-g) + Eval (node not found)"
fi

echo "[4/8] Checking compiler invariants (order independence, DAG sharing, JOBS=1 vs JOBS=4)..."
# 4a. Declaration/variant/field order independence
cat > "$TMP_DIR/tu_ord_a.sdr" << 'EOF'
use std.str.intToStr
data Payload { a: Int, s: String }
data Tok { T0, T1(Int), T2(String), T3(Payload) }
pub def mk(k: Int): Tok =
    if (k == 0) T0 else if (k == 1) T1(7) else if (k == 2) T2("hi") else T3(Payload { a: 9, s: "ok" })
pub def evalTok(t: Tok): Int = match t {
    T0 -> 0,
    T1(n) -> n,
    T2(s) -> strLen(s),
    T3(p) -> p.a + strLen(p.s),
}
def main(): Void = printLn(intToStr(evalTok(mk(0)) + evalTok(mk(1)) + evalTok(mk(2)) + evalTok(mk(3))))
EOF

cat > "$TMP_DIR/tu_ord_b.sdr" << 'EOF'
use std.str.intToStr
data Tok { T3(Payload), T2(String), T1(Int), T0 }
data Payload { s: String, a: Int }
pub def mk(k: Int): Tok =
    if (k == 0) T0 else if (k == 1) T1(7) else if (k == 2) T2("hi") else T3(Payload { a: 9, s: "ok" })
pub def evalTok(t: Tok): Int = match t {
    T0 -> 0,
    T1(n) -> n,
    T2(s) -> strLen(s),
    T3(p) -> p.a + strLen(p.s),
}
def main(): Void = printLn(intToStr(evalTok(mk(0)) + evalTok(mk(1)) + evalTok(mk(2)) + evalTok(mk(3))))
EOF

"$SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/tu_ord_a.ll" "$TMP_DIR/tu_ord_a.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/tu_ord_b.ll" "$TMP_DIR/tu_ord_b.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/tu_ord_a" "$TMP_DIR/tu_ord_a.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/tu_ord_b" "$TMP_DIR/tu_ord_b.sdr"
test "$("$TMP_DIR/tu_ord_a")" = "20"
test "$("$TMP_DIR/tu_ord_b")" = "20"
"$PYTHON" - "$TMP_DIR/tu_ord_a.ll" "$TMP_DIR/tu_ord_b.ll" << 'PY'
import re, sys
def mk_ret(path):
    ir = open(path, encoding="utf-8").read()
    m = re.search(r"^define .*fastcc (?:noundef )?(\{[^}]+\})\s+@[^\s(]*mk\(", ir, re.M)
    assert m, f"missing mk in {path}"
    return m.group(1).strip()
ra, rb = mk_ret(sys.argv[1]), mk_ret(sys.argv[2])
assert ra == "{ i8, ptr, i64 }" and rb == "{ i8, ptr, i64 }", f"order dependence: {ra} vs {rb}"
print("PASS [tu_order_independence]")
PY

# 4b. Deep diamond DAG sharing (must stay linear, zero exponential blowup)
"$PYTHON" - "$TMP_DIR/tu_dag.sdr" << 'PY'
import sys
with open(sys.argv[1], "w", encoding="utf-8") as f:
    f.write("use std.str.intToStr\n")
    f.write("data N0(Int)\n")
    for i in range(1, 21):
        f.write(f"data N{i}(N{i-1})\n")
    f.write("data Pair0 { l: Int, r: Int }\n")
    for i in range(1, 15):
        f.write(f"data D{i} {{ L{i}(N20), R{i}(Int) }}\n")
    f.write("def main(): Void = {\n")
    f.write("    let x = N0(42);\n")
    for i in range(1, 21):
        f.write(f"    let x = N{i}(x);\n")
    f.write("    let d = L14(x);\n")
    f.write("    match d { L14(_) -> printLn(\"dag_ok\"), R14(_) -> printLn(\"bad\") }\n}\n")
PY
"$PYTHON" - "$SIDRA_BIN" "$TMP_DIR/tu_dag.sdr" "$TMP_DIR/tu_dag.ll" << 'PY'
import subprocess, sys, time
t0 = time.monotonic()
r = subprocess.run([sys.argv[1], "build", "--no-project", "--no-cache", "-O2", "-e", "-o", sys.argv[3], sys.argv[2]], capture_output=True, text=True)
dt = time.monotonic() - t0
assert r.returncode == 0, r.stderr
assert dt < 5.0, f"DAG layout compilation too slow: {dt:.2f}s"
print(f"PASS [tu_dag_linear]: {dt:.2f}s")
PY

# 4c. SIDRA_JOBS=1 vs SIDRA_JOBS=4 determinism
SIDRA_JOBS=1 "$SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/tu_j1.ll" "$TMP_DIR/tu_layout.sdr"
SIDRA_JOBS=4 "$SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/tu_j4.ll" "$TMP_DIR/tu_layout.sdr"
diff -u "$TMP_DIR/tu_j1.ll" "$TMP_DIR/tu_j4.ll"
echo "PASS [tu_jobs_1_vs_4_determinism]"

echo "[5/8] Checking cross-mode consistency (sidra check + --dump-core + Lean sidra-check)..."
"$SIDRA_BIN" check --no-project "$TMP_DIR/tu_layout.sdr" >/dev/null
"$SIDRA_BIN" check --no-project "$TMP_DIR/tu_gc_stress.sdr" >/dev/null
"$SIDRA_BIN" build --no-project --no-cache --dump-core "$TMP_DIR/tu_layout.sdrcore" -e -o "$TMP_DIR/tu_layout_dc.ll" "$TMP_DIR/tu_layout.sdr"
if [ -x "formal/.lake/build/bin/sidra-check" ]; then
    formal/.lake/build/bin/sidra-check "$TMP_DIR/tu_layout.sdrcore" >/dev/null
    echo "PASS [tu_lean_sidra_check]"
else
    echo "PASS [tu_dump_core_ok] (formal sidra-check binary not present)"
fi

echo "[6/8] Checking freestanding P1-1 (4B C ABI pure enum in extern data) & P1-2 (CArray Ptr in UaTaggedOverlap)..."
cat > "$TMP_DIR/fs_enum_carray.sdr" << 'EOF'
pub data Mode { M0, M1, M2 }
pub extern data Pair { m: Mode, c: Char }
pub data ArrPtrUnion { AuPtrs(CArray N2 Ptr), AuInt(Int) }
pub data ArrMixUnion { AmMix(CArray N2 (Int32, Ptr)), AmInt(Int) }

extern "c_bump_pair" def cBumpPair(p: Pair): Pair

pub extern "sdr_test_enum_cabi" def testEnumCAbi(mRaw: Int32, cIn: Char): Pair = {
    let m = if (mRaw == 0i32) M0 else if (mRaw == 1i32) M1 else M2;
    let p = Pair { m: m, c: cIn };
    cBumpPair(p)
}

pub extern "sdr_test_atomic_enum_and_int" def testAtomicEnumAndInt(): Int = {
    let cm: Cell Mode = __rtAlloca();
    __rtAtomicStore(cm, M0, 0);
    let loaded0 = __rtAtomicLoad(cm, 1);
    let okCas1 = __rtAtomicCas(cm, M0, M2, 4, 1);
    let okCas2 = __rtAtomicCas(cm, M0, M1, 4, 1);
    let loaded1 = __rtAtomicLoad(cm, 4);
    let mCode = match (loaded0, loaded1) {
        (M0, M2) -> if (okCas1 && !okCas2) 10 else 0,
        _ -> 0,
    };
    let ci: Cell Int = __rtAlloca();
    __rtAtomicStore(ci, 100, 0);
    let prevI = __rtAtomicFetchAdd(ci, 23, 4);
    let curI = __rtAtomicLoad(ci, 1);
    let c32: Cell Int32 = __rtAlloca();
    __rtAtomicStore(c32, 5i32, 0);
    let prev32 = __rtAtomicFetchAdd(c32, 7i32, 4);
    let cur32 = __rtAtomicLoad(c32, 1);
    mCode + prevI + curI + i32ToInt(prev32) + i32ToInt(cur32)
}

pub extern "sdr_test_carray_overlap" def testCArrayOverlap(useArr: Bool, p0: Ptr, p1: Ptr, n: Int): Int = {
    let u1: ArrPtrUnion = if (useArr) {
        let a: Cell (CArray N2 Ptr) = __rtAlloca();
        __rtArrayElem(a, 0) <- p0;
        __rtArrayElem(a, 1) <- p1;
        AuPtrs(@a)
    } else AuInt(n);
    let r1 = match u1 {
        AuPtrs(arr) -> {
            let ca: Cell (CArray N2 Ptr) = __rtAlloca();
            ca <- arr;
            let q0: Cell Int = __rtPtrToCell(@__rtArrayElem(ca, 0));
            let q1: Cell Int = __rtPtrToCell(@__rtArrayElem(ca, 1));
            @q0 + @q1
        },
        AuInt(k) -> k * 10,
    };
    let u2: ArrMixUnion = if (useArr) {
        let a: Cell (CArray N2 (Int32, Ptr)) = __rtAlloca();
        __rtArrayElem(a, 0) <- (100i32, p0);
        __rtArrayElem(a, 1) <- (200i32, p1);
        AmMix(@a)
    } else AmInt(n);
    let r2 = match u2 {
        AmMix(arr) -> {
            let ca: Cell (CArray N2 (Int32, Ptr)) = __rtAlloca();
            ca <- arr;
            let (k0, raw0) = @__rtArrayElem(ca, 0);
            let (k1, raw1) = @__rtArrayElem(ca, 1);
            let q0: Cell Int = __rtPtrToCell(raw0);
            let q1: Cell Int = __rtPtrToCell(raw1);
            i32ToInt(k0) + i32ToInt(k1) + @q0 + @q1
        },
        AmInt(k) -> k * 20,
    };
    r1 + r2
}
EOF

cat > "$TMP_DIR/fs_enum_carray_probe.c" << 'EOF'
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum Mode { M0 = 0, M1 = 1, M2 = 2 };
struct Pair { enum Mode m; unsigned char c; };

struct Pair c_bump_pair(struct Pair p) {
    struct Pair out;
    out.m = (enum Mode)((p.m + 1) % 3);
    out.c = (unsigned char)(p.c + 1);
    return out;
}

extern struct Pair sdr_test_enum_cabi(int32_t mRaw, unsigned char cIn);
extern int64_t sdr_test_atomic_enum_and_int(void);
extern int64_t sdr_test_carray_overlap(uint8_t useArr, void *p0, void *p1, int64_t n);

int main(void) {
    if (sizeof(struct Pair) != 8 || offsetof(struct Pair, c) != 4) {
        fprintf(stderr, "unexpected C Pair layout: sz=%zu off=%zu\n", sizeof(struct Pair), offsetof(struct Pair, c));
        return 1;
    }
    struct Pair p = sdr_test_enum_cabi(1, 'A');
    int64_t rAtom = sdr_test_atomic_enum_and_int();
    int64_t a = 11, b = 22;
    int64_t rArr = sdr_test_carray_overlap(1, &a, &b, 7);
    int64_t rInt = sdr_test_carray_overlap(0, &a, &b, 7);
    printf("%d:%c|%lld|%lld|%lld\n", (int)p.m, (char)p.c, (long long)rAtom, (long long)rArr, (long long)rInt);
    return 0;
}
EOF

"$SIDRA_BIN" --freestanding --no-project -e "$TMP_DIR/fs_enum_carray.sdr" -o "$TMP_DIR/fs_enum_carray.ll"
"$PYTHON" - "$TMP_DIR/fs_enum_carray.ll" << 'PY'
import sys
ir = open(sys.argv[1], encoding="utf-8").read()
assert "{ i32, i8 }" in ir, "freestanding Pair { m: Mode, c: Char } must lower to { i32, i8 } (8B, align 4)"
print("PASS [tu_fs_enum_ir_4b]")
PY
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir "$TMP_DIR/fs_enum_carray.ll" -x c "$TMP_DIR/fs_enum_carray_probe.c" -o "$TMP_DIR/fs_enum_carray_bin"
FS_OUT="$("$TMP_DIR/fs_enum_carray_bin")"
test "$FS_OUT" = "2:B|250|366|210"
echo "PASS [tu_fs_enum_cabi_atomic_and_carray_overlap]: $FS_OUT"

# Negative P1-2 checks: __rtAtomicFetchAdd must reject pure enum and transparent newtype wrapping pure enum
cat > "$TMP_DIR/fs_atomic_enum_bad.sdr" << 'EOF'
pub data Mode { M0, M1 }
pub extern "bad_enum_add" def badEnumAdd(c: Cell Mode): Mode = __rtAtomicFetchAdd(c, M1, 4)
EOF
if "$SIDRA_BIN" --freestanding --no-project -e "$TMP_DIR/fs_atomic_enum_bad.sdr" -o "$TMP_DIR/fs_atomic_enum_bad.ll" >"$TMP_DIR/fs_atomic_enum_bad.out" 2>&1; then
    echo "FAIL [tu_fs_atomic_enum_fetch_add_rejected]: expected __rtAtomicFetchAdd on pure enum to fail" >&2
    exit 1
fi
grep -q "invalid '__rtAtomicFetchAdd'" "$TMP_DIR/fs_atomic_enum_bad.out"

cat > "$TMP_DIR/fs_atomic_wrap_enum_bad.sdr" << 'EOF'
pub data Mode { M0, M1 }
pub data WrapMode(Mode)
pub extern "bad_wrap_enum_add" def badWrapEnumAdd(c: Cell WrapMode): WrapMode = __rtAtomicFetchAdd(c, WrapMode(M1), 4)
EOF
if "$SIDRA_BIN" --freestanding --no-project -e "$TMP_DIR/fs_atomic_wrap_enum_bad.sdr" -o "$TMP_DIR/fs_atomic_wrap_enum_bad.ll" >"$TMP_DIR/fs_atomic_wrap_enum_bad.out" 2>&1; then
    echo "FAIL [tu_fs_atomic_wrap_enum_fetch_add_rejected]: expected __rtAtomicFetchAdd on WrapMode(Mode) to fail" >&2
    exit 1
fi
grep -q "invalid '__rtAtomicFetchAdd'" "$TMP_DIR/fs_atomic_wrap_enum_bad.out"
echo "PASS [tu_fs_atomic_enum_fetch_add_rejected]"

echo "[7/8] Checking P1-4 (Lean GC.lean rejects forged >64B tuple newtype) & P2-1 (tagless BigBoxed DWARF/LLDB)..."
cat > "$TMP_DIR/tu_p14_p21.sdr" << 'EOF'
use std.str.intToStr

pub extern data BigCStruct {
    c0: Int, c1: Int, c2: Int, c3: Int, c4: Int,
    c5: Int, c6: Int, c7: Int, c8: Int,
}
pub data WrapBigC(BigCStruct)
pub data WrapBigTuple((Int, Int, Int, Int, Int, Int, Int, Int, Int))
pub data BigBoxed {
    b0: Int, b1: Int, b2: Int, b3: Int, b4: Int,
    b5: Int, b6: Int, b7: Int, b8: Int, b9: Int,
}

pub def useTypes(x: Int): Int = {
    let wc = WrapBigC(BigCStruct { c0: x, c1: 1, c2: 2, c3: 3, c4: 4, c5: 5, c6: 6, c7: 7, c8: 8 });
    let wt = WrapBigTuple((x, 1, 2, 3, 4, 5, 6, 7, 8));
    let bb = BigBoxed { b0: 42, b1: 43, b2: 44, b3: 45, b4: 46, b5: 47, b6: 48, b7: 49, b8: 50, b9: 51 };
    let v1 = match wc { WrapBigC(c) -> c.c0 + c.c8 };
    let v2 = match wt { WrapBigTuple((a, _, _, _, _, _, _, _, z)) -> a + z };
    v1 + v2 + bb.b0 + bb.b9
}

def main(): Void = printLn(intToStr(useTypes(10)))
EOF

"$SIDRA_BIN" build --no-project --no-cache --dump-core "$TMP_DIR/tu_p14_p21.sdrcore" -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/tu_p14_p21_dbg" "$TMP_DIR/tu_p14_p21.sdr"
"$SIDRA_BIN" build --no-project --no-cache -g -e -o "$TMP_DIR/tu_p14_p21_dbg.ll" "$TMP_DIR/tu_p14_p21.sdr"
test "$("$TMP_DIR/tu_p14_p21_dbg")" = "129"
grep -q 'sdr_tagless_adt<BigBoxed>' "$TMP_DIR/tu_p14_p21_dbg.ll"

if [ -x "formal/.lake/build/bin/sidra-check" ]; then
    formal/.lake/build/bin/sidra-check "$TMP_DIR/tu_p14_p21.sdrcore" >/dev/null
    "$PYTHON" - "$TMP_DIR/tu_p14_p21.sdrcore" "$TMP_DIR/tu_p14_forged.sdrcore" << 'PY'
from pathlib import Path
import re, sys
core = Path(sys.argv[1]).read_text()
assert '(adt-masks "WrapBigC" (vmask 0 unboxed))' in core, f"WrapBigC should be unboxed:\n{core}"
forged = re.sub(r'\(adt-masks "WrapBigTuple"\s+\(vmask 0 \(tagless-mask 0\)\)\)', '(adt-masks "WrapBigTuple" (vmask 0 unboxed))', core, count=1)
assert forged != core, f"expected WrapBigTuple boxed tagless-mask 0:\n{core}"
Path(sys.argv[2]).write_text(forged)
PY
    if formal/.lake/build/bin/sidra-check "$TMP_DIR/tu_p14_forged.sdrcore" >"$TMP_DIR/tu_p14_forged.log" 2>&1; then
        echo "FAIL [tu_p14_forged_tuple_newtype]: Lean sidra-check accepted forged unboxed 72B WrapBigTuple!" >&2
        exit 1
    fi
    grep -q 'exceeds unboxed ABI limit' "$TMP_DIR/tu_p14_forged.log"
    echo "PASS [tu_p14_lean_cstruct_vs_tuple_newtype]"
fi

if [ "$IS_WIN" = "0" ] && command -v lldb >/dev/null 2>&1; then
    LLDB_SCRIPT="$(pwd)/tools/sidra_lldb.py"
    LLDB_P21="$(lldb -b \
        -o "command script import $LLDB_SCRIPT" \
        -o "b tu_p14_p21.sdr:19" \
        -o "run" \
        -o "frame variable bb" \
        "$TMP_DIR/tu_p14_p21_dbg" 2>&1 || true)"
    if ! printf '%s' "$LLDB_P21" | grep -Fq 'b0=42'; then
        echo "FAIL [tu_p21_lldb_tagless_bigboxed]: expected b0=42 in LLDB output:" >&2
        printf '%s\n' "$LLDB_P21" >&2
        exit 1
    fi
    if printf '%s' "$LLDB_P21" | grep -Fq 'tag=42'; then
        echo "FAIL [tu_p21_lldb_tagless_bigboxed]: BigBoxed offset 0 misread as tag=42:" >&2
        printf '%s\n' "$LLDB_P21" >&2
        exit 1
    fi
    echo "PASS [tu_p21_lldb_tagless_bigboxed]: BigBoxed(b0=42, ...) verified"
else
    echo "PASS [tu_p21_dwarf_tagless_ir]: sdr_tagless_adt<BigBoxed> verified (lldb skipped on Windows or not installed)"
fi

echo "[8/8] Checking P2-2 (dynamic global union root, arrayNewZeroed, ImmArray, Vec/Map & tag 255)..."
"$PYTHON" - "$TMP_DIR/tu_p22.sdr" << 'PY'
import sys
with open(sys.argv[1], "w", encoding="utf-8") as f:
    f.write('''use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.str.intToStr
use std.vec.{Vec, vecNew, vecPush, vecGet, vecLen}
use std.map.{Map, mapNew, mapInsert, mapGet}

pub data Marker { Marker }
pub data Color6 { Red, Green, Blue, Cyan, Magenta, Yellow }
pub data WrapStr(String)
pub data BigBoxed {
    b0: Int, b1: Int, b2: Int, b3: Int, b4: Int,
    b5: Int, b6: Int, b7: Int, b8: Int, b9: Int,
}
pub data Token {
    TokEof,
    TokInt(Int),
    TokFloat(Float),
    TokIdent(String),
    TokStr(String),
    TokPair(String, Int),
}
''')
    # 256-variant pure enum (tags 0..255)
    enum_ctors = ", ".join(f"E{i}" for i in range(256))
    f.write(f"pub data Enum256 {{ {enum_ctors} }}\n")
    # 256-variant overlapping tagged union (tags 0..255, with payloads on 0, 127, 128, 254, 255)
    u_ctors = []
    for i in range(256):
        if i == 0: u_ctors.append("U0")
        elif i == 127: u_ctors.append("U127(Int)")
        elif i == 128: u_ctors.append("U128(String)")
        elif i == 254: u_ctors.append("U254(String, Int)")
        elif i == 255: u_ctors.append("U255(String, Int)")
        else: u_ctors.append(f"U{i}")
    f.write("pub data Union256 { " + ", ".join(u_ctors) + " }\n")
    f.write('''
def mkDynTok(): Token = TokPair("dyn_global_" + intToStr(999), 0x10000A000)
def gDynTok: Token = mkDynTok()

def churn(n: Int): Int = {
    let s = for (i = 0, s = 0) {
        if (i < n) {
            let t = "churn_" + intToStr(i) + "_evac_pad";
            let s = s + strLen(t);
            continue(i + 1, s)
        } else s
    };
    s
}

def evalE256(e: Enum256): Int = match e {
    E0 -> 0,
    E127 -> 127,
    E128 -> 128,
    E254 -> 254,
    E255 -> 255,
    _ -> -1,
}

def evalU256(u: Union256): String = match u {
    U0 -> "u0",
    U127(n) -> "u127:" + intToStr(n),
    U128(s) -> "u128:" + s,
    U254(s, n) -> "u254:" + s + ":" + intToStr(n),
    U255(s, n) -> "u255:" + s + ":" + intToStr(n),
    _ -> "other",
}

def main(): Void = {
    let ok = cell true;

    // 1. arrayNewZeroed on Token (all-zero tag 0), Result BigBoxed Int (non-zero default llvmZeroOverlapConst!),
    //    and Result String Int (scanned pointer array, write-before-read String slot)
    let zTok: MutArray Token = arrayNewZeroed(8);
    let zBox: MutArray (Result BigBoxed Int) = arrayNewZeroed(8);
    let zRes: MutArray (Result String Int) = arrayNewZeroed(8);
    let _ = match arrayGet(zTok, 3) { TokEof -> (), _ -> { ok <- false } };
    let _ = match arrayGet(zBox, 5) { Ok(bb) -> if (bb.b0 != 0 || bb.b9 != 0) { ok <- false }, Err(_) -> { ok <- false } };
    arraySet(zRes, 5, Ok("zres_" + intToStr(55)));
    arraySet(zRes, 6, Err(0x100007000));

    // 2. ImmArray copy via arrayFreeze
    let mArr: MutArray Token = arrayNew(64, TokEof);
    for (i = 0) {
        if (i < 64) {
            let idx = i;
            let tok = if (idx % 2 == 0) TokPair("imm_" + intToStr(idx), 0x100004000 + idx) else TokInt(0x1234560000 + idx);
            arraySet(mArr, idx, tok);
            continue(idx + 1)
        }
    };
    let imm: ImmArray Token = arrayFreeze(mArr);

    // 3. Vec & Map storing overlapping unions, newtypes, ZST, enums
    let vTok: Vec Token = vecNew();
    let mTok: Map String Token = mapNew();
    let mOpt: Map String (Option WrapStr) = mapNew();
    let vZst: Vec Marker = vecNew();
    let vCol: Vec Color6 = vecNew();
    for (j = 0) {
        if (j < 64) {
            let idx = j;
            let key = "k_" + intToStr(idx);
            let tok = if (idx % 3 == 0) TokPair("v_" + intToStr(idx), 0x100008000 + idx)
                else if (idx % 3 == 1) TokInt(0x10000B000 + idx)
                else TokIdent("id_" + intToStr(idx));
            vecPush(vTok, tok);
            mapInsert(mTok, key, tok);
            mapInsert(mOpt, key, if (idx % 2 == 0) Some(WrapStr("ws_" + intToStr(idx))) else None);
            vecPush(vZst, Marker);
            vecPush(vCol, if (idx % 2 == 0) Cyan else Yellow);
            continue(idx + 1)
        }
    };

    // 4. Tag 255 (256-variant pure enum & overlapping union)
    let e255: Enum256 = E255;
    let u255: Union256 = U255("max_tag_" + intToStr(255), 0x10000F000);
    let u128: Union256 = U128("mid_tag_" + intToStr(128));
    let u127: Union256 = U127(12700);

    // Force heavy evacuating GC cycles
    let _ = churn(2000);

    // Verify dynamic top-level global union root & arrayNewZeroed slots survived GC evacuation
    let _ = match arrayGet(zRes, 5) { Ok(s) -> if (s != "zres_55") { ok <- false }, Err(_) -> { ok <- false } };
    let _ = match arrayGet(zRes, 6) { Err(n) -> if (n != 0x100007000) { ok <- false }, Ok(_) -> { ok <- false } };
    let _ = match arrayGet(zBox, 5) { Ok(bb) -> if (bb.b0 != 0 || bb.b9 != 0) { ok <- false }, Err(_) -> { ok <- false } };
    let _ = match gDynTok {
        TokPair(s, n) -> if (s != "dyn_global_999" || n != 0x10000A000) { ok <- false },
        _ -> { ok <- false },
    };

    // Verify ImmArray survived GC evacuation
    if (immArrayLen(imm) != 64) { ok <- false };
    for (k = 0) {
        if (k < 64) {
            let idx = k;
            let _ = match immArrayGet(imm, idx) {
                TokPair(s, n) -> if (idx % 2 != 0 || s != "imm_" + intToStr(idx) || n != 0x100004000 + idx) { ok <- false },
                TokInt(n) -> if (idx % 2 != 1 || n != 0x1234560000 + idx) { ok <- false },
                _ -> { ok <- false },
            };
            continue(idx + 1)
        }
    };

    // Verify Vec & Map survived GC evacuation
    if (vecLen(vTok) != 64 || vecLen(vZst) != 64 || vecLen(vCol) != 64) { ok <- false };
    for (m = 0) {
        if (m < 64) {
            let idx = m;
            let key = "k_" + intToStr(idx);
            let checkTok = (t: Token) -> match t {
                TokPair(s, n) -> idx % 3 == 0 && s == "v_" + intToStr(idx) && n == 0x100008000 + idx,
                TokInt(n) -> idx % 3 == 1 && n == 0x10000B000 + idx,
                TokIdent(s) -> idx % 3 == 2 && s == "id_" + intToStr(idx),
                _ -> false,
            };
            let _ = match vecGet(vTok, idx) {
                Some(t) -> if (!checkTok(t)) { ok <- false },
                None -> { ok <- false },
            };
            let _ = match mapGet(mTok, key) {
                Some(t) -> if (!checkTok(t)) { ok <- false },
                None -> { ok <- false },
            };
            let _ = match mapGet(mOpt, key) {
                Some(Some(WrapStr(s))) -> if (idx % 2 != 0 || s != "ws_" + intToStr(idx)) { ok <- false },
                Some(None) -> if (idx % 2 != 1) { ok <- false },
                None -> { ok <- false },
            };
            continue(idx + 1)
        }
    };

    // Verify tag 255 / 128 / 127
    if (evalE256(E0) != 0 || evalE256(E127) != 127 || evalE256(E128) != 128 || evalE256(e255) != 255) { ok <- false };
    if (evalU256(u255) != "u255:max_tag_255:4295028736") { ok <- false };
    if (evalU256(u128) != "u128:mid_tag_128") { ok <- false };
    if (evalU256(u127) != "u127:12700") { ok <- false };

    printLn(if (@ok) "P22_ALL_OK" else "P22_FAIL")
}
''')
PY
"$SIDRA_BIN" build --no-project --no-cache -O2 --gc-verify --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/tu_p22_bin" "$TMP_DIR/tu_p22.sdr"
P22_OUT="$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 SIDRA_GC_EVAC_ALWAYS=1 "$TMP_DIR/tu_p22_bin" | tr -d '\r')"
test "$P22_OUT" = "P22_ALL_OK"
echo "PASS [tu_p22_dyn_global_zeroed_imm_vec_map_tag255]"

echo "[9/9] Checking Track B niche elimination (ZST-variant collapse, multi-sentinel 1..15, UaScalarNiche, UaFieldNiche, order-independence & RC stress)..."
cat > "$TMP_DIR/tu_niche_v2.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.map.{Map, mapNew, mapInsert, mapGet}
use std.str.intToStr

pub data ZMarker { ZMarker }
pub data Dir3 { North, South, East } : Eq
pub data FlagWrap(Bool)

pub data FetchState {
    FsIdle,
    FsLoading,
    FsCancelled,
    FsReady(String),
}

// Reversed variant declaration order vs FetchState
pub data FetchStateRev {
    FsrReady(String),
    FsrCancelled,
    FsrLoading,
    FsrIdle,
}

pub data MaybePair {
    MpNone,
    MpSome(String, Int),
}

pub data MaybePairRev {
    MprSome(Int, String),
    MprNone,
}

pub data Big80 {
    b0: Int, b1: Int, b2: Int, b3: Int, b4: Int,
    b5: Int, b6: Int, b7: Int, b8: Int, b9: Int,
}

// Nested in UaTaggedOverlap (Result of FieldNiche and ScalarNiche)
pub data MixNiche {
    MnPair(Option (String, Int)),
    MnBool(Option Bool),
    MnOpt2(Option (Option String)),
}

pub def gConstResVoid: Result String Void = Err(())
pub def gConstOptOpt: Option (Option String) = None
pub def gConstOptBool: Option Bool = None
pub def gConstOptPair: Option (String, Int) = None

pub def mkResStrVoid(ok: Bool, s: String): Result String Void = if (ok) Ok(s) else Err(())
pub def mkResVoidStr(ok: Bool, s: String): Result Void String = if (ok) Ok(()) else Err(s)
pub def mkResStrZst(ok: Bool, s: String): Result String ZMarker = if (ok) Ok(s) else Err(ZMarker)
pub def mkResIntVoid(ok: Bool, x: Int): Result Int Void = if (ok) Ok(x) else Err(())
pub def mkOptOptStr(k: Int, s: String): Option (Option String) =
    if (k == 0) None else if (k == 1) Some(None) else Some(Some(s))
pub def mkFetch(k: Int, s: String): FetchState =
    if (k == 0) FsIdle else if (k == 1) FsLoading else if (k == 2) FsCancelled else FsReady(s)
pub def mkFetchRev(k: Int, s: String): FetchStateRev =
    if (k == 0) FsrIdle else if (k == 1) FsrLoading else if (k == 2) FsrCancelled else FsrReady(s)
pub def mkOptBool(k: Int): Option Bool =
    if (k == 0) None else if (k == 1) Some(false) else Some(true)
pub def mkOptOptBool(k: Int): Option (Option Bool) =
    if (k == 0) None else if (k == 1) Some(None) else if (k == 2) Some(Some(false)) else Some(Some(true))
pub def mkOptFlag(k: Int): Option FlagWrap =
    if (k == 0) None else if (k == 1) Some(FlagWrap(false)) else Some(FlagWrap(true))
pub def mkOptDir(k: Int): Option Dir3 =
    if (k == 0) None else if (k == 1) Some(North) else if (k == 2) Some(South) else Some(East)
pub def mkOptPair(ok: Bool, s: String, n: Int): Option (String, Int) =
    if (ok) Some((s, n)) else None
pub def mkOptOptPair(k: Int, s: String, n: Int): Option (Option (String, Int)) =
    if (k == 0) None else if (k == 1) Some(None) else Some(Some((s, n)))
pub def mkMaybePair(ok: Bool, s: String, n: Int): MaybePair =
    if (ok) MpSome(s, n) else MpNone
pub def mkMaybePairRev(ok: Bool, s: String, n: Int): MaybePairRev =
    if (ok) MprSome(n, s) else MprNone
pub def mkResBigVoid(ok: Bool, x: Int): Result Big80 Void =
    if (ok) Ok(Big80 { b0: x, b1: 1, b2: 2, b3: 3, b4: 4, b5: 5, b6: 6, b7: 7, b8: 8, b9: x + 9 })
    else Err(())

pub def main(): Void = {
    let ok = cell true;
    // 1. ZST side-effect preservation
    let hits = cell 0;
    let bump = () -> { hits <- @hits + 1 };
    let rSide: Result String Void = Err(bump());
    let rBigSide: Result Big80 Void = Err(bump());
    if (@hits != 2) { ok <- false };
    match rSide { Ok(_) -> { ok <- false }, Err(u) -> { let _ = u; () } };
    match rBigSide { Ok(_) -> { ok <- false }, Err(u) -> { let _ = u; () } };

    // 2. ZST-variant collapse (both orders) + rodata globals
    match gConstResVoid { Err(_) -> (), Ok(_) -> { ok <- false } };
    match gConstOptOpt { None -> (), Some(_) -> { ok <- false } };
    match gConstOptBool { None -> (), Some(_) -> { ok <- false } };
    match gConstOptPair { None -> (), Some(_) -> { ok <- false } };
    match mkResStrVoid(true, "abc") { Ok(s) -> if (s != "abc") { ok <- false }, Err(_) -> { ok <- false } };
    match mkResVoidStr(true, "err") { Ok(u) -> { let _ = u; () }, Err(_) -> { ok <- false } };
    match mkResVoidStr(false, "err") { Ok(_) -> { ok <- false }, Err(s) -> if (s != "err") { ok <- false } };
    match mkResStrZst(false, "z") { Err(ZMarker) -> (), Ok(_) -> { ok <- false } };
    match mkResIntVoid(true, 77) { Ok(n) -> if (n != 77) { ok <- false }, Err(_) -> { ok <- false } };
    match mkResIntVoid(false, 77) { Err(u) -> { let _ = u; () }, Ok(_) -> { ok <- false } };
    match mkResBigVoid(true, 10) { Ok(b) -> if (b.b0 != 10 || b.b9 != 19) { ok <- false }, Err(_) -> { ok <- false } };

    // 3. Multi-sentinel pointer niche & nested Option (Option String) + order independence
    match (mkOptOptStr(0, "x"), mkOptOptStr(1, "x"), mkOptOptStr(2, "x")) {
        (None, Some(None), Some(Some(s))) -> if (s != "x") { ok <- false },
        _ -> { ok <- false },
    };
    let checkFetch = (k: Int) -> {
        let a = match mkFetch(k, "hello") { FsIdle -> 0, FsLoading -> 1, FsCancelled -> 2, FsReady(s) -> strLen(s) };
        let b = match mkFetchRev(k, "hello") { FsrIdle -> 0, FsrLoading -> 1, FsrCancelled -> 2, FsrReady(s) -> strLen(s) };
        a == b
    };
    if (!checkFetch(0) || !checkFetch(1) || !checkFetch(2) || !checkFetch(3)) { ok <- false };

    // 4. Scalar niche (`Option Bool`, `Option (Option Bool)`, `Option FlagWrap`, `Option Dir3`)
    match (mkOptBool(0), mkOptBool(1), mkOptBool(2)) {
        (None, Some(false), Some(true)) -> (),
        _ -> { ok <- false },
    };
    match (mkOptOptBool(0), mkOptOptBool(1), mkOptOptBool(2), mkOptOptBool(3)) {
        (None, Some(None), Some(Some(false)), Some(Some(true))) -> (),
        _ -> { ok <- false },
    };
    match (mkOptFlag(0), mkOptFlag(1), mkOptFlag(2)) {
        (None, Some(FlagWrap(false)), Some(FlagWrap(true))) -> (),
        _ -> { ok <- false },
    };
    match (mkOptDir(0), mkOptDir(1), mkOptDir(2), mkOptDir(3)) {
        (None, Some(North), Some(South), Some(East)) -> (),
        _ -> { ok <- false },
    };

    // 5. Inner-field pointer niche (`Option (String, Int)`, nested `Option (Option (String, Int))`, `MaybePair` + reversed)
    match (mkOptPair(false, "p", 9), mkOptPair(true, "p", 9)) {
        (None, Some((s, n))) -> if (s != "p" || n != 9) { ok <- false },
        _ -> { ok <- false },
    };
    match (mkOptOptPair(0, "q", 5), mkOptOptPair(1, "q", 5), mkOptOptPair(2, "q", 5)) {
        (None, Some(None), Some(Some((s, n)))) -> if (s != "q" || n != 5) { ok <- false },
        _ -> { ok <- false },
    };
    match (mkMaybePair(false, "m", 4), mkMaybePair(true, "m", 4)) {
        (MpNone, MpSome(s, n)) -> if (s != "m" || n != 4) { ok <- false },
        _ -> { ok <- false },
    };
    match (mkMaybePairRev(false, "m", 4), mkMaybePairRev(true, "m", 4)) {
        (MprNone, MprSome(n, s)) -> if (s != "m" || n != 4) { ok <- false },
        _ -> { ok <- false },
    };

    // 6. `arrayNewZeroed` non-zero default verification (tag 0 is sentinel != 0 or payload)
    let zBool: MutArray (Option Bool) = arrayNewZeroed(8);
    let zPair: MutArray (Option (String, Int)) = arrayNewZeroed(8);
    let zOpt2: MutArray (Option (Option String)) = arrayNewZeroed(8);
    let zResV: MutArray (Result Void String) = arrayNewZeroed(8);
    let zMix: MutArray MixNiche = arrayNewZeroed(8);
    arraySet(zPair, 3, Some(("slot3", 33)));
    arraySet(zMix, 1, MnPair(Some(("mix1", 11))));
    arraySet(zMix, 2, MnPair(None));
    arraySet(zMix, 3, MnBool(Some(true)));
    arraySet(zMix, 4, MnBool(None));
    arraySet(zMix, 5, MnOpt2(Some(None)));
    match arrayGet(zBool, 0) { None -> (), _ -> { ok <- false } };
    match arrayGet(zPair, 0) { None -> (), _ -> { ok <- false } };
    match arrayGet(zPair, 3) { Some((s, n)) -> if (s != "slot3" || n != 33) { ok <- false }, _ -> { ok <- false } };
    match arrayGet(zOpt2, 0) { None -> (), _ -> { ok <- false } };
    match arrayGet(zResV, 0) { Ok(_) -> (), _ -> { ok <- false } };
    match arrayGet(zMix, 1) { MnPair(Some((s, n))) -> if (s != "mix1" || n != 11) { ok <- false }, _ -> { ok <- false } };
    match arrayGet(zMix, 2) { MnPair(None) -> (), _ -> { ok <- false } };
    match arrayGet(zMix, 3) { MnBool(Some(true)) -> (), _ -> { ok <- false } };
    match arrayGet(zMix, 4) { MnBool(None) -> (), _ -> { ok <- false } };
    match arrayGet(zMix, 5) { MnOpt2(Some(None)) -> (), _ -> { ok <- false } };

    // 7. std.map.Map (`Option (Table k v)` FieldNiche) RC stress
    let mp: Map String (Option (String, Int)) = mapNew();
    for (i = 0) {
        if (i < 128) {
            let idx = i;
            let v = if (idx % 2 == 0) Some(("v_" + intToStr(idx), idx)) else None;
            mapInsert(mp, "k_" + intToStr(idx), v);
            continue(idx + 1)
        }
    };
    for (j = 0) {
        if (j < 128) {
            let idx = j;
            match mapGet(mp, "k_" + intToStr(idx)) {
                Some(Some((s, n))) -> if (idx % 2 != 0 || s != "v_" + intToStr(idx) || n != idx) { ok <- false },
                Some(None) -> if (idx % 2 != 1) { ok <- false },
                None -> { ok <- false },
            };
            continue(idx + 1)
        }
    };
    printLn(if (@ok) "NICHE_V2_OK" else "NICHE_V2_FAIL")
}
EOF
"$SIDRA_BIN" build --no-project --no-cache -O2 -e -o "$TMP_DIR/tu_niche_v2.ll" "$TMP_DIR/tu_niche_v2.sdr"
"$PYTHON" - "$TMP_DIR/tu_niche_v2.ll" << 'PY'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
def fn_sig(name):
    m = re.search(rf"^define .*@\"?[^\s\"(]*{re.escape(name)}\"?\(([^)]*)\)", ir, re.M)
    assert m, f"missing {name}"
    return m.group(0).split("@")[0]

for fn in ["mkResStrVoid", "mkResVoidStr", "mkResStrZst", "mkOptOptStr", "mkFetch", "mkFetchRev"]:
    sig = fn_sig(fn)
    assert re.search(r"\bptr\s+$", sig) and "{" not in sig, f"{fn} should lower to 8B ptr niche, got: {sig}"
assert "{ i8, i64 }" in fn_sig("mkResIntVoid"), f"Result Int Void should be UaTaggedFlat {{ i8, i64 }}, got: {fn_sig('mkResIntVoid')}"
for fn in ["mkOptBool", "mkOptOptBool", "mkOptFlag", "mkOptDir"]:
    sig = fn_sig(fn)
    assert re.search(r"\bi8\s+$", sig) and "{" not in sig, f"{fn} should lower to 1B i8 scalar niche, got: {sig}"
for fn in ["mkOptPair", "mkOptOptPair", "mkMaybePair"]:
    sig = fn_sig(fn)
    assert "{ ptr, i64 }" in sig and "{ i8," not in sig, f"{fn} should lower to 16B {{ ptr, i64 }} field niche, got: {sig}"
assert "{ i64, ptr }" in fn_sig("mkMaybePairRev") and "{ i8," not in fn_sig("mkMaybePairRev"), f"mkMaybePairRev should lower to {{ i64, ptr }}, got: {fn_sig('mkMaybePairRev')}"
PY
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/tu_niche_v2_bin" "$TMP_DIR/tu_niche_v2.sdr"
test "$("$TMP_DIR/tu_niche_v2_bin" | tr -d '\r')" = "NICHE_V2_OK"
"$SIDRA_BIN" build --no-project --no-cache -O0 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/tu_niche_v2_o0_bin" "$TMP_DIR/tu_niche_v2.sdr"
test "$("$TMP_DIR/tu_niche_v2_o0_bin" | tr -d '\r')" = "NICHE_V2_OK"
test "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/tu_niche_v2.sdr" | tr -d '\r')" = "NICHE_V2_OK"
if [ -x "formal/.lake/build/bin/sidra-check" ]; then
    "$SIDRA_BIN" build --no-project --no-cache --dump-core "$TMP_DIR/tu_niche_v2.sdrcore" -e -o "$TMP_DIR/tu_niche_v2_tv.ll" "$TMP_DIR/tu_niche_v2.sdr"
    formal/.lake/build/bin/sidra-check "$TMP_DIR/tu_niche_v2.sdrcore" >/dev/null
    echo "PASS [tu_niche_v2_lean_sidra_check]"
fi

# R1 P1-3 / P1-4 / P1-5 regressions (-O0 / -O2 / eval parity):
# - P1-3: arrayNew(n, None) for Option Bool / Option Dir3 must NOT use rc_alloc_zeroed (None != 0)
# - P1-4: nested scalar niche inside UaTaggedOverlap (`Mix { First(Inner), Second(Int) }`) via arrayNewZeroed
# - P1-5: nullable boxed ZST tag-0 variant (`Big { No(Void), Yes(7xInt) }`, transparent ZST & swapped order)
cat > "$TMP_DIR/tu_niche_r1_zero_boxed.sdr" << 'EOF'
use std.option.{Option, Some, None}

pub data UnitZ { UnitZ }
pub data Dir3 { North, South, East }
pub data InnerScalar { IsVal(Option Bool), IsEmpty }
pub data WrapOptBool { WrapOptBool(Option Bool) }
pub data MixNested { MnFirst(InnerScalar), MnSecond(Int) }
pub data MixWrap { MwFirst(WrapOptBool), MwSecond(Int) }
pub data BigVoid { BvNo(Void), BvYes(Int, Int, Int, Int, Int, Int, Int) }
pub data BigZst { BzNo(UnitZ), BzYes(Int, Int, Int, Int, Int, Int, Int) }
pub data BigSwap { BsYes(Int, Int, Int, Int, Int, Int, Int), BsNo(Void) }

pub def checkP13(n: Int): String = {
    let aNone: MutArray (Option Bool) = arrayNew(n, None);
    let aFalse: MutArray (Option Bool) = arrayNew(n, Some(false));
    let aTrue: MutArray (Option Bool) = arrayNew(n, Some(true));
    let aDir: MutArray (Option Dir3) = arrayNew(n, None);
    let s1 = match arrayGet(aNone, 0) { None -> "N", Some(false) -> "F", Some(true) -> "T" };
    let s2 = match arrayGet(aFalse, 0) { None -> "N", Some(false) -> "F", Some(true) -> "T" };
    let s3 = match arrayGet(aTrue, 0) { None -> "N", Some(false) -> "F", Some(true) -> "T" };
    let s4 = match arrayGet(aDir, 0) { None -> "N", Some(_) -> "D" };
    s1 + s2 + s3 + s4
}

pub def checkP14(n: Int): String = {
    let aMix: MutArray MixNested = arrayNewZeroed(n);
    let aWrap: MutArray MixWrap = arrayNewZeroed(n);
    let s1 = match arrayGet(aMix, 0) {
        MnFirst(IsVal(None)) -> "N",
        MnFirst(IsVal(Some(false))) -> "F",
        _ -> "?",
    };
    let s2 = match arrayGet(aWrap, 0) {
        MwFirst(WrapOptBool(None)) -> "N",
        MwFirst(WrapOptBool(Some(false))) -> "F",
        _ -> "?",
    };
    s1 + s2
}

pub def checkP15(n: Int): String = {
    let aBv: MutArray BigVoid = arrayNewZeroed(n);
    let aBz: MutArray BigZst = arrayNewZeroed(n);
    let aBs: MutArray BigSwap = arrayNewZeroed(n);
    let r1 = match BvNo(()) { BvNo(_) -> "N", BvYes(_,_,_,_,_,_,_) -> "Y" };
    let r2 = match arrayGet(aBv, 0) { BvNo(_) -> "N", BvYes(_,_,_,_,_,_,_) -> "Y" };
    let r3 = match BzNo(UnitZ) { BzNo(_) -> "N", BzYes(_,_,_,_,_,_,_) -> "Y" };
    let r4 = match arrayGet(aBz, 0) { BzNo(_) -> "N", BzYes(_,_,_,_,_,_,_) -> "Y" };
    let r5 = match BsNo(()) { BsNo(_) -> "N", BsYes(_,_,_,_,_,_,_) -> "Y" };
    let r6 = match arrayGet(aBs, 0) { BsNo(_) -> "N", BsYes(a,_,_,_,_,_,g) -> if (a == 0 && g == 0) "Y" else "E" };
    r1 + r2 + r3 + r4 + r5 + r6
}

def main(): Void = printLn(checkP13(3) + "|" + checkP14(3) + "|" + checkP15(2))
EOF
"$SIDRA_BIN" build --no-project --no-cache -O0 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/tu_r1_o0" "$TMP_DIR/tu_niche_r1_zero_boxed.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/tu_r1_o2" "$TMP_DIR/tu_niche_r1_zero_boxed.sdr"
test "$("$TMP_DIR/tu_r1_o0" | tr -d '\r')" = "NFTN|NN|NNNNNY"
test "$("$TMP_DIR/tu_r1_o2" | tr -d '\r')" = "NFTN|NN|NNNNNY"
test "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/tu_niche_r1_zero_boxed.sdr" | tr -d '\r')" = "NFTN|NN|NNNNNY"
echo "PASS [tu_niche_v2_ir_runtime_eval_parity]"

echo "All tagged-union + newtype/ZST/enum/tagless-ADT tests passed!"

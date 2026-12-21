#!/bin/sh
# PR D Direct-Style Monad Reflection (`Reflect` / `Reify`, Dual-Mode `?`,
# Contextual `reify { ... }` + `reify(fn)`, Lexical L2 Fusion, and `oi-827b`
# Cross-Package Warm `.sdrmeta` Cache Root Fix) test suite.
set -eu

SIDRA_TEST_PREFIX="sidra_monad_reflection"
. "$(dirname "$0")/lib_test.sh"

run_all_modes() {
    prefix="$1"
    src="$2"
    expected="$3"

    out="$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$src")"
    assert_eq "${prefix}_eval" "$expected" "$out"

    "$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$src" -o "$TMP_DIR/${prefix}_o2$EXE_EXT"
    out="$("$TMP_DIR/${prefix}_o2$EXE_EXT")"
    assert_eq "${prefix}_native_o2" "$expected" "$out"

    "$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" --dev "$src" -o "$TMP_DIR/${prefix}_dev$EXE_EXT"
    out="$("$TMP_DIR/${prefix}_dev$EXE_EXT")"
    assert_eq "${prefix}_native_dev" "$expected" "$out"

    if command -v node >/dev/null 2>&1; then
        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O2 "$src" -o "$TMP_DIR/${prefix}_js_o2.mjs"
        out="$(node "$TMP_DIR/${prefix}_js_o2.mjs")"
        assert_eq "${prefix}_js_o2" "$expected" "$out"

        "$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O0 "$src" -o "$TMP_DIR/${prefix}_js_o0.mjs"
        out="$(node "$TMP_DIR/${prefix}_js_o0.mjs")"
        assert_eq "${prefix}_js_o0" "$expected" "$out"

        "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 "$src" -o "$TMP_DIR/${prefix}_wgc_o2.wasm"
        out="$(run_wgc "$TMP_DIR/${prefix}_wgc_o2.wasm" "$TMP_DIR/${prefix}_wgc_o2.mjs")"
        assert_eq "${prefix}_wgc_o2" "$expected" "$out"

        "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O0 "$src" -o "$TMP_DIR/${prefix}_wgc_o0.wasm"
        out="$(run_wgc "$TMP_DIR/${prefix}_wgc_o0.wasm" "$TMP_DIR/${prefix}_wgc_o0.mjs")"
        assert_eq "${prefix}_wgc_o0" "$expected" "$out"
    fi
}

expect_check_fail() {
    name="$1"
    src="$2"
    pattern="$3"
    set +e
    out="$("$ABS_SIDRA_BIN" check --no-project --no-cache "$src" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
        echo "FAIL [${name}]: expected compile failure matching '$pattern', got rc=$rc out=$out" >&2
        exit 1
    fi
    echo "PASS [${name}]"
    PASS=$((PASS + 1))
}

# ============================================================================
# 1. Result + Option Direct-Style Reflection, From conversion, HOF / e,
#    reify { ... }, reify(fn), late return inference, and polymorphic Reify
# ============================================================================
cat > "$TMP_DIR/t01_result_option_from.sdr" << 'EOF'
use std.eff.{Fail, Missing, Ask, runAsk, runFail, runMissing}
use std.str.{intToStr, parseInt}
use std.show.show

data IoErr { path: String }
data ParseErr { raw: String }
data AppErr {
    AppIo(String),
    AppParse(String),
}

instance From IoErr AppErr {
    def from(e) = AppIo(e.path)
}

instance From ParseErr AppErr {
    def from(e) = AppParse(e.raw)
}

def readMock(path: String): Result String IoErr =
    if (path == "/cfg/bad") Err(IoErr { path: path })
    else if (path == "/cfg/nan") Ok("xyz")
    else if (path == "/cfg/a") Ok("8080")
    else Ok("9090")

def parsePort(s: String): Result Int ParseErr = match parseInt(s) {
    Ok(n) -> Ok(n),
    Err(_) -> Err(ParseErr { raw: s }),
}

def loadAllPorts(paths: List String): List Int / {Fail AppErr, Ask String} = {
    let root = Ask.ask();
    map(paths, p -> {
        let raw = readMock(root + "/" + p)?;
        let port = parsePort(raw)?;
        port
    })
}

def tryLoadAllPorts(paths: List String): Result (List Int) AppErr / Ask String =
    reify { loadAllPorts(paths) }

def optDouble(a: Option Int, b: Option Int): Option Int = reify {
    let x = a?;
    let y = b?;
    x * 10 + y
}

def optBottomUp(a: Option Int, b: Option Int) = reify {
    let x = a?;
    let y = b?;
    x + y
}

def lateInfer(): Result Int String = {
    let r = reify { 42 };
    r
}

def (Reify t a eff) => runGeneric(f: () -> a / {eff | e}): t / e = reify(f)

def (Reify t a eff) => roundTrip(x: t): t = reify { reflect(x) }

def fmtAppRes(r: Result (List Int) AppErr): String = match r {
    Ok(xs) -> show(xs),
    Err(AppIo(p)) -> "io:" + p,
    Err(AppParse(s)) -> "parse:" + s,
}

def main(): Void = {
    let r1 = runAsk("/cfg", () -> tryLoadAllPorts(["a", "b"]));
    let r2 = runAsk("/cfg", () -> tryLoadAllPorts(["a", "bad"]));
    let r3 = runAsk("/cfg", () -> tryLoadAllPorts(["a", "nan"]));
    let o1 = optDouble(Some(3), Some(4));
    let o2 = optDouble(Some(3), None);
    let o3 = optBottomUp(Some(7), Some(8));
    let l1 = lateInfer();
    let g1: Result Int String = runGeneric(() -> {
        let a = Ok(20)?;
        let b = Ok(22)?;
        a + b
    });
    let g2: Option Int = roundTrip(Some(99));
    let g3: Option Int = roundTrip(None);
    printLn(
        fmtAppRes(r1)
        + "|" + fmtAppRes(r2)
        + "|" + fmtAppRes(r3)
        + "|" + show(o1)
        + "|" + show(o2)
        + "|" + show(o3)
        + "|" + show(l1)
        + "|" + show(g1)
        + "|" + show(g2)
        + "|" + show(g3)
    )
}
EOF
run_all_modes "t01_result_option_from" "$TMP_DIR/t01_result_option_from.sdr" "[8080, 9090]|io:/cfg/bad|parse:xyz|Some(34)|None|Some(15)|Ok(42)|Ok(42)|Some(99)|None"

# ============================================================================
# 2. List Nondeterministic Search (L3 Multi-Shot CPS), Heterogeneous List Int
#    + List String Reflection, Outer Effects & LIFO defer
# ============================================================================
cat > "$TMP_DIR/t02_list_choice_multishot.sdr" << 'EOF'
use std.eff.{Choice, Ask, Emit, runAsk, collectEmit}
use std.str.intToStr
use std.show.show

def rangeList(lo: Int, hi: Int): List Int =
    if (lo > hi) Nil else Cons(lo, rangeList(lo + 1, hi))

def pythagorean(n: Int): List (Int, Int, Int) = reify {
    let a = rangeList(1, n)?;
    let b = rangeList(a, n)?;
    let c = rangeList(b, n)?;
    if (a * a + b * b != c * c) Choice.empty();
    (a, b, c)
}

def heteroBottomUp() = reify {
    let n = [1, 2]?;
    let tag = ["a", "b"]?;
    tag + intToStr(n)
}

def listWithOuterAsk(): List Int / Ask Int = reify {
    let k = Ask.ask();
    let x = [10, 20]?;
    let y = [1, 2]?;
    x + y + k
}

def listWithDefer(): (List Int, List String) = collectEmit(() -> reify {
    defer Emit.emit("outer");
    let x = [1, 2, 3]?;
    if (x == 2) Choice.empty();
    defer Emit.emit("inner:" + intToStr(x));
    x * 10
})

def main(): Void = {
    let ps = pythagorean(13);
    let psStr = foldl(ps, "", (acc, t) -> {
        let (a, b, c) = t;
        acc + "(" + intToStr(a) + "," + intToStr(b) + "," + intToStr(c) + ")"
    });
    let hs = heteroBottomUp();
    let ws = runAsk(100, () -> listWithOuterAsk());
    let (ds, log) = listWithDefer();
    printLn(psStr + "|" + show(hs) + "|" + show(ws) + "|" + show(ds) + "|" + show(log))
}
EOF
run_all_modes "t02_list_choice_multishot" "$TMP_DIR/t02_list_choice_multishot.sdr" "(3,4,5)(5,12,13)(6,8,10)|[a1, b1, a2, b2]|[111, 112, 121, 122]|[10, 30]|[inner:1, outer, outer, inner:3, outer]"

# ============================================================================
# 3. std.codec Direct-Style `Decode` Effect (L1+L2, zero L3) + Functional Decoder API
# ============================================================================
cat > "$TMP_DIR/t03_codec_decoder.sdr" << 'EOF'
use std.codec
use std.codec.{
    Value, VObj, VArr, VStr, VInt, VBool, VNull,
    Decode, DecodeErr, runDecode, toDecoder,
    failAt, withValue, withPath, decodeWith,
    field, fieldOpt, atField, atFieldOpt,
    asBool, asInt, asFloat, asStr, asList
}
use std.str.intToStr

data Addr {
    city: String,
    zip: Int,
}

data User {
    name: String,
    age: Int,
    city: String,
    tagCount: Int,
}

def decodeAddr(): Addr / Decode = {
    let v = Decode.current();
    let city = asStr(field(v, "city"));
    let zip = atField("zip", () -> asInt(Decode.current()));
    Addr { city: city, zip: zip }
}

def decodeUser(): User / Decode = {
    let name = codec.at("name", codec.str)?;
    let age = codec.at("age", codec.int)?;
    if (age < 0) failAt("$.age", "must be non-negative");
    let city = match atFieldOpt("addr", () -> decodeAddr()) {
        Some(a) -> a.city + "#" + intToStr(a.zip),
        None -> "none",
    };
    let tags = match fieldOpt(Decode.current(), "tags") {
        Some(tv) -> {
            let xs = withPath("$.tags", () -> asList(tv));
            len(xs)
        },
        None -> 0,
    };
    User { name: name, age: age, city: city, tagCount: tags }
}

def fmtUserRes(r: Result User DecodeErr): String = match r {
    Ok(u) -> u.name + ":" + intToStr(u.age) + ":" + u.city + ":" + intToStr(u.tagCount),
    Err(e) -> "err:" + codec.formatErr(e),
}

def main(): Void = {
    let good = VObj([
        ("name", VStr("ada")),
        ("age", VInt(36)),
        ("addr", VObj([("city", VStr("ldn")), ("zip", VInt(10))])),
        ("tags", VArr([VStr("a"), VStr("b")]))
    ]);
    let neg = VObj([("name", VStr("bob")), ("age", VInt(-5))]);
    let bad = VObj([("name", VStr("cal"))]);
    let badNested = VObj([
        ("name", VStr("dan")),
        ("age", VInt(22)),
        ("addr", VObj([("city", VStr("nyc")), ("zip", VBool(true))]))
    ]);
    let r1 = runDecode(good, () -> decodeUser());
    let r2 = runDecode(neg, () -> decodeUser());
    let dec = toDecoder(() -> decodeUser());
    let r3 = codec.run(dec, good);
    let r4 = codec.run(dec, bad);
    let rBadNested = runDecode(badNested, () -> decodeUser());
    let rDirect = runDecode(VObj([("k", VInt(9))]), () -> {
        let kv = field(Decode.current(), "k");
        let n = decodeWith(kv, codec.int);
        let okB = withValue(VBool(true), () -> asBool(Decode.current()));
        let f = asFloat(VInt(n));
        if (okB && f > 8.5) n else 0
    });
    // Plain functional Decoder pipeline still works unchanged
    let pureDec = codec.map((n: Int) -> n * 2, codec.at("age", codec.int));
    let r5 = match codec.run(pureDec, good) { Ok(n) -> intToStr(n), Err(_) -> "err" };
    let r6 = match rDirect { Ok(n) -> intToStr(n), Err(e) -> "err:" + codec.formatErr(e) };
    printLn(fmtUserRes(r1) + "|" + fmtUserRes(r2) + "|" + fmtUserRes(r3) + "|" + fmtUserRes(r4) + "|" + fmtUserRes(rBadNested) + "|" + r5 + "|" + r6)
}
EOF
run_all_modes "t03_codec_decoder" "$TMP_DIR/t03_codec_decoder.sdr" "ada:36:ldn#10:2|err:$.age: must be non-negative|ada:36:ldn#10:2|err:$.age: missing required field|err:$.addr.zip: expected int, got bool|72|9"
# Verify Decode stays strictly L1+L2 (zero L3) in --report-effects=json
T03_EFF_JSON="$("$ABS_SIDRA_BIN" build --no-project --no-cache --report-effects=json -e "$TMP_DIR/t03_codec_decoder.sdr" -o "$TMP_DIR/t03_codec_decoder.ll" 2>&1)"
if printf '%s' "$T03_EFF_JSON" | grep -q 'L3'; then
    echo "FAIL [t03_codec_decoder_no_l3]: std.codec.Decode unexpectedly promoted to L3:\n$T03_EFF_JSON" >&2
    exit 1
fi
echo "PASS [t03_codec_decoder_no_l3]"
PASS=$((PASS + 1))

# ============================================================================
# 4. Custom Reflect/Reify (Single-Effect + Multi-Effect Parser {State, Fail}
#    and Order Independence of Effect Row & Instance Order)
# ============================================================================
cat > "$TMP_DIR/t04_custom_reflect_reify.sdr" << 'EOF'
use std.eff.{State, Fail, runState, runFail}
use std.str.intToStr

// Custom single-effect container
data MaybeErr a {
    MEOk(a),
    MEFail(Int),
}

effect CodeFail {
    def abort(code: Int): Never,
}

instance Reflect (MaybeErr a) a CodeFail {
    def reflect(m) = match m {
        MEOk(v) -> v,
        MEFail(c) -> CodeFail.abort(c),
    }
}

instance Reify (MaybeErr a) a CodeFail {
    def reify(body) = match body() {
        v -> MEOk(v),
        effect CodeFail.abort(c) -> MEFail(c),
    }
}

// Custom multi-effect Parser (L1 State + L2 Fail, zero L3)
data Parser a (Int -> Result (a, Int) String)

def runP(p: Parser a, pos: Int): Result (a, Int) String = match p {
    Parser(f) -> f(pos),
}

// Intentionally list Fail before State to verify canonical row order-independence
instance Reflect (Parser a) a {Fail String, State Int} {
    def reflect(p) = match runP(p, State.get()) {
        Ok((v, nextPos)) -> { State.put(nextPos); v },
        Err(msg) -> Fail.fail(msg),
    }
}

def runParser(init: Int, body: () -> a / {State Int, Fail String | e}): Result (a, Int) String / e =
    runFail(() -> runState(init, () -> body()))

def takeStep(delta: Int): Parser Int =
    Parser(pos -> if (delta < 0) Err("neg") else Ok((pos + delta, pos + delta)))

def main(): Void = {
    let m1 = reify {
        let a = MEOk(10)?;
        let b = MEOk(32)?;
        a + b
    };
    let m2: MaybeErr Int = reify {
        let a = MEOk(10)?;
        let b: Int = MEFail(404)?;
        a + b
    };
    let s1 = match m1 { MEOk(v) -> "ok:" + intToStr(v), MEFail(c) -> "err:" + intToStr(c) };
    let s2 = match m2 { MEOk(v) -> "ok:" + intToStr(v), MEFail(c) -> "err:" + intToStr(c) };
    let p1 = runParser(0, () -> {
        let x = takeStep(3)?;
        let y = takeStep(4)?;
        x + y
    });
    let p2 = runParser(0, () -> {
        let x = takeStep(3)?;
        let y = takeStep(-1)?;
        x + y
    });
    let sp1 = match p1 { Ok((v, pos)) -> intToStr(v) + "@" + intToStr(pos), Err(m) -> "err:" + m };
    let sp2 = match p2 { Ok((v, pos)) -> intToStr(v) + "@" + intToStr(pos), Err(m) -> "err:" + m };
    printLn(s1 + "|" + s2 + "|" + sp1 + "|" + sp2)
}
EOF
run_all_modes "t04_custom_reflect_reify" "$TMP_DIR/t04_custom_reflect_reify.sdr" "ok:42|err:404|10@7|err:neg"

# ============================================================================
# 5. Lexical L2 Fusion for reify on Result/Option: Zero $EffRes / $EffSlot IR
#    + LIFO defer + verify (Z3-guarded)
# ============================================================================
cat > "$TMP_DIR/t05_lexical_fusion.sdr" << 'EOF'
use std.eff.{Fail, Missing}
use std.str.intToStr
use std.show.show

data E1 { v: Int }
data E2 { code: Int }

instance From E1 E2 {
    def from(e) = E2 { code: e.v + 100 }
}

def lexicalResult(a: Result Int E1, b: Result Int E2): Result Int E2 = reify {
    let x = a?;
    let y = b?;
    if (x + y < 0) Fail.fail(E2 { code: 999 });
    x + y
}

def lexicalOption(a: Option Int, b: Option Int): Option Int = reify {
    let x = a?;
    let y = b?;
    if (x == 0) Missing.missing();
    x + y
}

def lexicalDefer(a: Result Int Int, log: Cell String): Result Int Int = reify {
    defer { log <- @log + "A" };
    let x = a?;
    defer { log <- @log + "B" };
    x + 1
}

def main(): Void = {
    let r1 = match lexicalResult(Ok(10), Ok(20)) { Ok(v) -> "ok:" + intToStr(v), Err(e) -> "err:" + intToStr(e.code) };
    let r2 = match lexicalResult(Err(E1 { v: 7 }), Ok(20)) { Ok(v) -> "ok:" + intToStr(v), Err(e) -> "err:" + intToStr(e.code) };
    let r3 = match lexicalResult(Ok(-5), Ok(-1)) { Ok(v) -> "ok:" + intToStr(v), Err(e) -> "err:" + intToStr(e.code) };
    let o1 = show(lexicalOption(Some(3), Some(4)));
    let o2 = show(lexicalOption(Some(0), Some(4)));
    let o3 = show(lexicalOption(None, Some(4)));
    let l1 = cell "";
    let d1 = show(lexicalDefer(Ok(5), l1));
    let l2 = cell "";
    let d2 = show(lexicalDefer(Err(9), l2));
    printLn(r1 + "|" + r2 + "|" + r3 + "|" + o1 + "|" + o2 + "|" + o3 + "|" + d1 + ":" + @l1 + "|" + d2 + ":" + @l2)
}
EOF
run_all_modes "t05_lexical_fusion" "$TMP_DIR/t05_lexical_fusion.sdr" "ok:30|err:107|err:999|Some(7)|None|None|Ok(6):BA|Err(9):A"

"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" --emit-llvm -O2 "$TMP_DIR/t05_lexical_fusion.sdr" -o "$TMP_DIR/t05_lexical_fusion.ll"
if grep -Eq 'EffRes|EffSlot|runFail|runMissing' "$TMP_DIR/t05_lexical_fusion.ll"; then
    echo "FAIL [t05_lexical_fusion_zero_effres_ir]: expected lexical reify to emit zero EffRes/EffSlot/runFail/runMissing" >&2
    grep -En 'EffRes|EffSlot|runFail|runMissing' "$TMP_DIR/t05_lexical_fusion.ll" | head -n 20 >&2
    exit 1
fi
echo "PASS [t05_lexical_fusion_zero_effres_ir]"
PASS=$((PASS + 1))

cat > "$TMP_DIR/t05b_verify_lexical_reify.sdr" << 'EOF'
pub verified def addReifiedOpt(a: Option Int, b: Option Int): Option Int
    ensures r -> match (a, b, r) {
        (Some(x), Some(y), Some(z)) -> z == x + y,
        (None, _, None) -> true,
        (_, None, None) -> true,
        _ -> false,
    }
= reify {
    let x = a?;
    let y = b?;
    x + y
}

pub verified def addReifiedRes(a: Result Int Int, b: Result Int Int): Result Int Int
    ensures r -> match (a, b, r) {
        (Ok(x), Ok(y), Ok(z)) -> z == x + y,
        (Err(e1), _, Err(e2)) -> e1 == e2,
        (Ok(_), Err(e1), Err(e2)) -> e1 == e2,
        _ -> false,
    }
= reify {
    let x = a?;
    let y = b?;
    x + y
}

def main(): Void = ()
EOF
if [ "${SIDRA_SKIP_VERIFY:-0}" != "1" ] && command -v z3 >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" verify --no-project --no-cache "$TMP_DIR/t05b_verify_lexical_reify.sdr"
    echo "PASS [t05b_verify_lexical_reify]"
    PASS=$((PASS + 1))
else
    "$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/t05b_verify_lexical_reify.sdr"
    echo "PASS [t05b_verify_lexical_reify_check_only]"
    PASS=$((PASS + 1))
fi

# ============================================================================
# 6. Contextual `reify` Identifier Compatibility & Shadowing
# ============================================================================
cat > "$TMP_DIR/t06_reify_ident_compat.sdr" << 'EOF'
use std.str.intToStr

def reify(x: Int): Int = x + 1

def sumList(reify: List Int): Int = {
    let acc = cell 0;
    for x in reify {
        acc <- @acc + x
    };
    @acc
}

def matchVar(reify: Option Int): Int = match reify {
    Some(v) -> v,
    None -> -1,
}

def matchReifyBlock(opt: Option Int): Int = match reify {
    let v = opt?;
    v * 3
} {
    Some(n) -> n,
    None -> 0,
}

def main(): Void = {
    let a = reify(41);
    let b = {
        let reify = 100;
        reify + 23
    };
    let c = sumList([1, 2, 3, 4]);
    let d = matchVar(Some(77));
    let e = matchReifyBlock(Some(9));
    let f = matchReifyBlock(None);
    printLn(intToStr(a) + "|" + intToStr(b) + "|" + intToStr(c) + "|" + intToStr(d) + "|" + intToStr(e) + "|" + intToStr(f))
}
EOF
run_all_modes "t06_reify_ident_compat" "$TMP_DIR/t06_reify_ident_compat.sdr" "42|123|10|77|27|0"

# ============================================================================
# 7. Crisp 1D Diagnostics (Negative Tests)
# ============================================================================
cat > "$TMP_DIR/n01_non_reflectable.sdr" << 'EOF'
def bad(): Int = 42?
def main(): Void = ()
EOF
expect_check_fail "n01_non_reflectable" "$TMP_DIR/n01_non_reflectable.sdr" "error\[try\].*cannot apply '\?' to value of type 'Int'"

cat > "$TMP_DIR/n02_unhandled_choice.sdr" << 'EOF'
def bad(): Int = [1, 2]? + 1
def main(): Void = ()
EOF
expect_check_fail "n02_unhandled_choice" "$TMP_DIR/n02_unhandled_choice.sdr" "error\[effect\].*'\?' reflects 'List Int' into unhandled effect 'Choice'"

cat > "$TMP_DIR/n03_missing_from.sdr" << 'EOF'
use std.eff.Fail
data E1 { a: Int }
data E2 { b: Int }
def bad(r: Result Int E1): Int / Fail E2 = r? + 1
def main(): Void = ()
EOF
expect_check_fail "n03_missing_from" "$TMP_DIR/n03_missing_from.sdr" "error\[try\].*cannot convert error type 'E1' to 'E2' via '\?'"

cat > "$TMP_DIR/n04_opt_in_result.sdr" << 'EOF'
def bad(o: Option Int): Result Int String = Ok(o?)
def main(): Void = ()
EOF
expect_check_fail "n04_opt_in_result" "$TMP_DIR/n04_opt_in_result.sdr" "error\[try\].*cannot use '\?' on 'Option' inside a function returning '(std\.result\.)?Result Int String'"

cat > "$TMP_DIR/n05_unconstrained_reify.sdr" << 'EOF'
def main(): Void = {
    let _ = reify { 42 };
    ()
}
EOF
expect_check_fail "n05_unconstrained_reify" "$TMP_DIR/n05_unconstrained_reify.sdr" "error\[type\].*cannot infer target container type for 'reify'"

cat > "$TMP_DIR/n06_ambiguous_reify.sdr" << 'EOF'
def main(): Void = {
    let _ = reify {
        let a = [1, 2]?;
        let b = Some(3)?;
        a + b
    };
    ()
}
EOF
expect_check_fail "n06_ambiguous_reify" "$TMP_DIR/n06_ambiguous_reify.sdr" "error\[type\].*ambiguous target container type for 'reify'"

# ============================================================================
# 8. Invariant 2 (20-Deep Diamond DAG) & Invariant 4 (`oi-827b` Cross-Package
#    Callback `?` under Cold Cache, Warm `.sdrmeta` Cache, SIDRA_JOBS=1 vs 4)
# ============================================================================
cat > "$TMP_DIR/t07_diamond_dag.sdr" << 'EOF'
use std.str.intToStr

def d0(x: Result Int String): Result Int String = reify { x? + 1 }
def d1(x: Result Int String): Result Int String = reify { d0(x)? + d0(x)? }
def d2(x: Result Int String): Result Int String = reify { d1(x)? + d1(x)? }
def d3(x: Result Int String): Result Int String = reify { d2(x)? + d2(x)? }
def d4(x: Result Int String): Result Int String = reify { d3(x)? + d3(x)? }
def d5(x: Result Int String): Result Int String = reify { d4(x)? + d4(x)? }
def d6(x: Result Int String): Result Int String = reify { d5(x)? + d5(x)? }

def main(): Void = {
    let a = match d6(Ok(1)) { Ok(v) -> intToStr(v), Err(e) -> e };
    let b = match d6(Err("e")) { Ok(v) -> intToStr(v), Err(e) -> e };
    printLn(a + "|" + b)
}
EOF
run_all_modes "t07_diamond_dag" "$TMP_DIR/t07_diamond_dag.sdr" "128|e"

# `oi-827b`: Cross-package callback `?` (Rule 1 & Rule 2) under warm `.sdrmeta` cache
PKG_ROOT="$TMP_DIR/oi827b_proj"
CACHE_DIR="$TMP_DIR/oi827b_cache"
mkdir -p "$PKG_ROOT/lib/dep_box/src" "$PKG_ROOT/src" "$CACHE_DIR"

cat > "$PKG_ROOT/lib/dep_box/sidra.toml" << 'EOF'
name = "dep_box"
version = "0.1.0"
src_dir = "src"
EOF

cat > "$PKG_ROOT/lib/dep_box/src/dep_box.sdr" << 'EOF'
use std.eff.Fail

def withCtx(x: Int, f: Int -> a / e): a / e = f(x + 1)

def checkVal(n: Int): Result Int String =
    if (n < 0) Err("neg") else Ok(n * 2)

// Rule 1 callback `?` inside a dependency package (exact `crypto_box.sdr:266` shape)
pub def digestRule1(n: Int): Result Int String =
    withCtx(n, ctx -> {
        let ok = checkVal(ctx)?;
        Ok(ok + 10)
    })

// Rule 2 direct-style callback `?` inside `reify` in a dependency package
pub def digestRule2(xs: List Int): Result (List Int) String =
    reify {
        map(xs, x -> checkVal(x)? + 1)
    }
EOF

cat > "$PKG_ROOT/sidra.toml" << 'EOF'
name = "app_root"
version = "0.1.0"
entry = "src/main.sdr"
src_dir = "src"

[deps]
dep_box = { path = "lib/dep_box" }
EOF

cat > "$PKG_ROOT/src/main.sdr" << 'EOF'
use dep_box.{digestRule1, digestRule2}
use std.show.show

def main(): Void = {
    let r1 = digestRule1(5);
    let r2 = digestRule2([1, 2, 3]);
    printLn(show(r1) + "|" + show(r2))
}
EOF

# 1) Cold cache check (SIDRA_JOBS=1) populates dep_box `.sdrmeta`
(cd "$PKG_ROOT" && SIDRA_CACHE_DIR="$CACHE_DIR" SIDRA_JOBS=1 "$ABS_SIDRA_BIN" check)
# 2) Warm `.sdrmeta` hit with modified root (exact oi-827b trigger!) under SIDRA_JOBS=1 and SIDRA_JOBS=4
cat > "$PKG_ROOT/src/main.sdr" << 'EOF'
use dep_box.{digestRule1, digestRule2}
use std.show.show

def main(): Void = {
    let r1 = digestRule1(5);
    let r2 = digestRule2([1, 2, 3]);
    let r3 = digestRule1(-5);
    printLn(show(r1) + "|" + show(r2) + "|" + show(r3))
}
EOF
(cd "$PKG_ROOT" && SIDRA_CACHE_DIR="$CACHE_DIR" SIDRA_JOBS=1 "$ABS_SIDRA_BIN" check)
(cd "$PKG_ROOT" && SIDRA_CACHE_DIR="$CACHE_DIR" SIDRA_JOBS=4 "$ABS_SIDRA_BIN" check)

# 3) Build & run parity for SIDRA_JOBS=1 vs SIDRA_JOBS=4
(cd "$PKG_ROOT" && SIDRA_CACHE_DIR="$CACHE_DIR" SIDRA_JOBS=1 "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -o "$TMP_DIR/oi827b_j1$EXE_EXT")
(cd "$PKG_ROOT" && SIDRA_CACHE_DIR="$CACHE_DIR" SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -o "$TMP_DIR/oi827b_j4$EXE_EXT")
out_j1="$("$TMP_DIR/oi827b_j1$EXE_EXT")"
out_j4="$("$TMP_DIR/oi827b_j4$EXE_EXT")"
assert_eq "oi827b_j1" "Ok(22)|Ok([3, 5, 7])|Err(neg)" "$out_j1"
assert_eq "oi827b_j4" "Ok(22)|Ok([3, 5, 7])|Err(neg)" "$out_j4"

echo "PASS [oi827b_warm_sdrmeta_cache_j1_j4]"
PASS=$((PASS + 1))

# ============================================================================
# 9. R1 Review Regressions (P1-1 Rule 1 priority in HOF/local lambdas under / Fail,
#    P1-2 pure/named/nested/custom Reify.reify specialization, P1-3 parenthesized &
#    call-arg reify inside match scrutinees, and P2 multi-effect reify ambiguity)
# ============================================================================
cat > "$TMP_DIR/t08_r1_rule1_priority.sdr" << 'EOF'
use std.eff.{Fail, runFail}
use std.show.show

def done(x: Int): Result Int String = Ok(x + 1)
def runHof(f: () -> a / e): a / e = f()

def recoverHint(x: Result Int String): Int / Fail String = {
    let r = runHof(() -> { let y = x?; Ok(y + 1) });
    match r { Ok(n) -> n, Err(_) -> 17 }
}

def recoverNoHint(x: Result Int String): Int / Fail String = {
    let r = runHof(() -> { let y = x?; done(y) });
    match r { Ok(n) -> n, Err(_) -> 17 }
}

def recoverIdent(x: Result Int String): Int / Fail String = {
    let r = runHof(() -> { let y = x?; let z = done(y); z });
    match r { Ok(n) -> n, Err(_) -> 17 }
}

def recoverLocal(x: Result Int String): Int / Fail String = {
    let f = () -> { let y = x?; done(y) };
    let r = f();
    match r { Ok(n) -> n, Err(_) -> 17 }
}

def recoverLocalRes(x: Result Int String): Result Int String / Fail String = {
    let f = () -> { let y = x?; done(y) };
    f()
}

def main(): Void = {
    let a = runFail(() -> recoverHint(Err("bad")));
    let b = runFail(() -> recoverHint(Ok(9)));
    let c = runFail(() -> recoverNoHint(Err("bad")));
    let d = runFail(() -> recoverIdent(Err("bad")));
    let e = runFail(() -> recoverLocal(Err("bad")));
    let f = runFail(() -> recoverLocalRes(Err("bad")));
    printLn(show(a) + "|" + show(b) + "|" + show(c) + "|" + show(d) + "|" + show(e) + "|" + show(f))
}
EOF
run_all_modes "t08_r1_rule1_priority" "$TMP_DIR/t08_r1_rule1_priority.sdr" "Ok(17)|Ok(10)|Ok(17)|Ok(17)|Ok(17)|Ok(Err(bad))"

cat > "$TMP_DIR/t09_r1_pure_and_nested_reify.sdr" << 'EOF'
use std.show.show
use std.str.intToStr

effect Ping { def ping(): Int }
effect BoxAbort { def fail(): Never }
data BoxVal a { BoxOk(a), BoxEmpty }

instance Reflect (BoxVal a) a BoxAbort {
    def reflect(b) = match b { BoxOk(v) -> v, BoxEmpty -> BoxAbort.fail() }
}
instance Reify (BoxVal a) a BoxAbort {
    def reify(body) = match body() { v -> BoxOk(v), effect BoxAbort.fail() -> BoxEmpty }
}

def answer(): Int = 42

def nestedOpt(x: Option Int): Option (Option Int) =
    reify { let y = x?; Some(y + 1) }

def nestedRes(x: Result Int String): Result (Result Int String) String =
    reify { let y = x?; Ok(y + 1) }

def idOpt(x: Option Int): Option Int = x

def matchParenAndArg(x: Option Int): Int = {
    let a = match (reify { x? + 1 }) { Some(n) -> n, None -> 0 };
    let b = match idOpt(reify { x? + 2 }) { Some(n) -> n, None -> 0 };
    a * 10 + b
}

def main(): Void = {
    let l: List Int = reify { 42 };
    let rFn: Result Int String = reify(answer);
    let localAns = () -> 42;
    let rLoc: Result Int String = reify(localAns);
    let rH: Result Int String = reify { match Ping.ping() + 2 { effect Ping.ping() -> resume(40) } };
    let bPure: BoxVal Int = reify { 42 };
    let bStr = match bPure { BoxOk(v) -> intToStr(v), BoxEmpty -> "empty" };
    let no1 = nestedOpt(Some(3));
    let no2 = nestedOpt(None);
    let nr1 = nestedRes(Ok(3));
    let nr2 = nestedRes(Err("x"));
    let mp = matchParenAndArg(Some(4));
    let mp0 = matchParenAndArg(None);
    printLn(
        show(l) + "|" + show(rFn) + "|" + show(rLoc) + "|" + show(rH) + "|" + bStr
        + "|" + show(no1) + "|" + show(no2) + "|" + show(nr1) + "|" + show(nr2)
        + "|" + intToStr(mp) + "|" + intToStr(mp0)
    )
}
EOF
run_all_modes "t09_r1_pure_and_nested_reify" "$TMP_DIR/t09_r1_pure_and_nested_reify.sdr" "[42]|Ok(42)|Ok(42)|Ok(42)|42|Some(Some(4))|Some(None)|Ok(Ok(4))|Ok(Err(x))|56|0"

cat > "$TMP_DIR/n07_r1_multi_effect_reify_ambig.sdr" << 'EOF'
use std.eff.{State, Fail, runState, runFail}

data Pack a { Packed(a), Bad(String) }

instance Reflect (Pack a) a {Fail String, State Int} {
    def reflect(p) = match p {
        Packed(v) -> { State.put(State.get() + 1); v },
        Bad(e) -> Fail.fail(e),
    }
}

instance Reify (Pack a) a {State Int, Fail String} {
    def reify(body) = match runFail(() -> runState(0, body)) {
        Ok((v, _)) -> Packed(v),
        Err(e) -> Bad(e),
    }
}

def calc(p: Pack Int) = reify {
    let x = p?;
    x + State.get()
}

def main(): Void = ()
EOF
expect_check_fail "n07_r1_multi_effect_reify_ambig" "$TMP_DIR/n07_r1_multi_effect_reify_ambig.sdr" "error\[type\].*ambiguous target container type for 'reify'"

# ============================================================================
# 10. R2 Review Regressions (deferred '?' resolution for unannotated operand
#     and late call-site return types: Rule 1 compatibility across unannotated,
#     param-annotated, and full-signature forms, plus direct-style Rule 2)
# ============================================================================
cat > "$TMP_DIR/t10_r2_deferred_try_resolution.sdr" << 'EOF'
use std.eff.{Fail, runFail}
use std.show.show

def doneRes(x: Int): Result Int String = Ok(x + 1)
def doneOpt(x: Int): Option Int = Some(x + 1)
def feed(f: a -> b / e, x: a): b / e = f(x)

def implicitOperand(x: Result Int String): Int / Fail String = {
    let f = y -> { let n = y?; Ok(n + 1) };
    match f(x) { Ok(n) -> n, Err(_) -> 17 }
}

def annotatedOperand(x: Result Int String): Int / Fail String = {
    let f = (y: Result Int String) -> { let n = y?; Ok(n + 1) };
    match f(x) { Ok(n) -> n, Err(_) -> 17 }
}

def implicitOperandDone(x: Result Int String): Int / Fail String = {
    let f = y -> { let n = y?; doneRes(n) };
    match f(x) { Ok(n) -> n, Err(_) -> 17 }
}

def feedOperand(x: Result Int String): Int / Fail String = {
    let r = feed(y -> { let n = y?; Ok(n + 1) }, x);
    match r { Ok(n) -> n, Err(_) -> 17 }
}

def lateRetUnann(x: Result Int String): Int / Fail String = {
    let f = z -> { let _ = x?; z };
    match f(Ok(1)) { Ok(n) -> n, Err(_) -> 17 }
}

def lateRetAnn(x: Result Int String): Int / Fail String = {
    let f = (z: Result Int String) -> { let _ = x?; z };
    match f(Ok(1)) { Ok(n) -> n, Err(_) -> 17 }
}

def optDoneUnann(x: Option Int): Option Int = reify {
    let a = { let f = y -> { let n = y?; doneOpt(n) }; f(x) };
    match a { Some(n) -> n, None -> 17 }
}

def optRetUnann(x: Option Int): Option Int = reify {
    let a = { let f = z -> { let _ = x?; z }; f(Some(1)) };
    match a { Some(n) -> n, None -> 17 }
}

def rule2LateNum(x: Result Int String): Int / Fail String = {
    let f = (z: Int) -> { let _ = x?; z };
    f(42)
}

def rule2Unwrap(x: Result Int String): Int / Fail String = {
    let f = y -> y?;
    f(x)
}

def rule2ReifyUnannNum(x: Option Int) = reify {
    let f = () -> { let _ = x?; 42 };
    f()
}

def rule2ListUnwrap(): List Int = reify {
    let f = y -> y?;
    f([1, 2, 3])
}

def mapOkRigid(xs: List (Result a e)): List a / Fail e = map(xs, y -> y?)

def polyLateSi(x: Result Int String): Int / Fail String = {
    let f = z -> { let _ = x?; z };
    let s: Result String String = f(Ok("a"));
    let i: Result Int String = f(Ok(1));
    match s { Ok(v) -> if (v == "a") match i { Ok(n) -> n, Err(_) -> 23 } else 0, Err(_) -> 17 }
}

def polyLateIs(x: Result Int String): Int / Fail String = {
    let f = z -> { let _ = x?; z };
    let i: Result Int String = f(Ok(1));
    let s: Result String String = f(Ok("a"));
    match s { Ok(v) -> if (v == "a") match i { Ok(n) -> n, Err(_) -> 23 } else 0, Err(_) -> 17 }
}

def polyOperandSi(x: Result Int String): Int / Fail String = {
    let f = y -> { let n = y?; Ok(n) };
    let s: Result String String = f(Ok("a"));
    let i: Result Int String = f(Ok(1));
    match s { Ok(v) -> if (v == "a") match i { Ok(n) -> n, Err(_) -> 23 } else 0, Err(_) -> 17 }
}

def polyOperandIs(x: Result Int String): Int / Fail String = {
    let f = y -> { let n = y?; Ok(n) };
    let i: Result Int String = f(Ok(1));
    let s: Result String String = f(Ok("a"));
    match s { Ok(v) -> if (v == "a") match i { Ok(n) -> n, Err(_) -> 23 } else 0, Err(_) -> 17 }
}

def nestedDeferredRes(x: Result Int String): Int / Fail String = {
    let outer = y -> {
        let inner = z -> { let _ = y?; z };
        inner(Ok(1))
    };
    match outer(x) { Ok(n) -> n, Err(_) -> 17 }
}

def nestedDeferredOpt(x: Option Int): Option Int = reify {
    let a = { let f = y -> { let g = z -> { let _ = y?; z }; g(Some(1)) }; f(x) };
    match a { Some(n) -> n, None -> 17 }
}

def main(): Void = {
    let r1 = runFail(() -> implicitOperand(Err("bad")));
    let r2 = runFail(() -> annotatedOperand(Err("bad")));
    let r3 = runFail(() -> implicitOperandDone(Err("bad")));
    let r4 = runFail(() -> feedOperand(Err("bad")));
    let r5 = runFail(() -> lateRetUnann(Err("bad")));
    let r6 = runFail(() -> lateRetAnn(Err("bad")));
    let o1 = optDoneUnann(None);
    let o2 = optRetUnann(None);
    let d1 = runFail(() -> rule2LateNum(Err("e")));
    let d2 = runFail(() -> rule2LateNum(Ok(1)));
    let d3 = runFail(() -> rule2Unwrap(Err("e")));
    let d4 = runFail(() -> rule2Unwrap(Ok(9)));
    let d5 = rule2ReifyUnannNum(None);
    let d6 = rule2ReifyUnannNum(Some(7));
    let d7 = rule2ListUnwrap();
    let xsOk: List (Result Int String) = [Ok(1), Ok(2)];
    let d8 = runFail(() -> mapOkRigid(xsOk));
    let p1 = runFail(() -> polyLateSi(Err("bad")));
    let p2 = runFail(() -> polyLateSi(Ok(9)));
    let p3 = runFail(() -> polyLateIs(Err("bad")));
    let p4 = runFail(() -> polyLateIs(Ok(9)));
    let p5 = runFail(() -> polyOperandSi(Err("bad")));
    let p6 = runFail(() -> polyOperandIs(Ok(9)));
    let n1 = runFail(() -> nestedDeferredRes(Err("bad")));
    let n2 = runFail(() -> nestedDeferredRes(Ok(9)));
    let n3 = nestedDeferredOpt(None);
    let n4 = nestedDeferredOpt(Some(9));
    printLn(
        show(r1) + "|" + show(r2) + "|" + show(r3) + "|" + show(r4)
        + "|" + show(r5) + "|" + show(r6) + "|" + show(o1) + "|" + show(o2)
        + "|" + show(d1) + "|" + show(d2) + "|" + show(d3) + "|" + show(d4)
        + "|" + show(d5) + "|" + show(d6) + "|" + show(d7)
        + "|" + show(d8) + "|" + show(p1) + "|" + show(p2) + "|" + show(p3)
        + "|" + show(p4) + "|" + show(p5) + "|" + show(p6)
        + "|" + show(n1) + "|" + show(n2) + "|" + show(n3) + "|" + show(n4)
    )
}
EOF
run_all_modes "t10_r2_deferred_try_resolution" "$TMP_DIR/t10_r2_deferred_try_resolution.sdr" "Ok(17)|Ok(17)|Ok(17)|Ok(17)|Ok(17)|Ok(17)|Some(17)|Some(17)|Err(e)|Ok(42)|Err(e)|Ok(9)|None|Some(42)|[1, 2, 3]|Ok([1, 2])|Ok(17)|Ok(1)|Ok(17)|Ok(1)|Ok(1)|Ok(1)|Ok(17)|Ok(1)|Some(17)|Some(1)"

echo "All $PASS monad reflection tests passed!"

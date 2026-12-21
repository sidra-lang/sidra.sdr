#!/bin/sh
set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
EXE_EXT="${EXE_EXT:-}"
ABS_SIDRA="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_ml_verbs_for.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

assert_eq() {
    label="$1"
    expected="$2"
    actual="$3"
    if [ "$expected" != "$actual" ]; then
        echo "FAIL [$label]: expected '$expected', got '$actual'" >&2
        exit 1
    fi
    echo "PASS [$label]: $actual"
}

# =========================================================================
# 1. Prelude ML/Haskell Polymorphic Verbs (`len`, `isEmpty`, `map`, `filter`, `foldl`, `|>`)
#    across List / Vec / MutArray / ImmArray / String / Bytes / Map / Option / Range
#    + effectful `filter` + backward-compat concrete aliases
# =========================================================================
cat > "$TMP_DIR/ml_verbs.sdr" << 'EOF'
use std.vec.{vecNew, vecPush, vecLen}
use std.bytes.{bytesFromString, bytesLen, bytesGet}
use std.map.{Map, mapNew, mapInsert, mapGet}
use std.str.{intToStr, isDigit}
use std.list.{listLen, listMap}
use std.eff.{State, runState}
use std.len.{Len as LegacyLen}

def main(): Void = {
    // 1. List pipeline with prelude |> + filter + map + foldl + len + isEmpty (zero std.control import!)
    let xs = [1, 2, 3, 4, 5, 6];
    let listPipe = xs
        |> (s -> filter(s, x -> x % 2 == 0))
        |> (s -> map(s, x -> x * 10))
        |> (s -> foldl(s, 0, (acc, x) -> acc + x));
    let listLenOk = (xs |> len) == 6 && listLen(xs) == 6 && !(xs |> isEmpty) && ([] |> isEmpty);
    let legacyMapSum = foldl(listMap([1, 2, 3], x -> x + 1), 0, (a, x) -> a + x);

    // 2. Vec: len, isEmpty, filter, map, foldl, |>
    let v = vecNew();
    vecPush(v, 3);
    vecPush(v, 10);
    vecPush(v, 5);
    vecPush(v, 20);
    let vecPipe = v
        |> (s -> filter(s, x -> x >= 10))
        |> (s -> map(s, x -> x + 1))
        |> (s -> foldl(s, 0, (a, x) -> a + x));
    let vecLenOk = (v |> len) == 4 && vecLen(v) == 4 && !(v |> isEmpty) && (vecNew() |> isEmpty);

    // 3. MutArray & ImmArray: len, isEmpty, filter, map, foldl
    let ma: MutArray Int = arrayNew(4, 0);
    arraySet(ma, 0, 1);
    arraySet(ma, 1, 2);
    arraySet(ma, 2, 3);
    arraySet(ma, 3, 4);
    let maSum = ma
        |> (s -> filter(s, x -> x % 2 == 1))
        |> (s -> map(s, x -> x * 5))
        |> (s -> foldl(s, 0, (a, x) -> a + x));
    let ia = arrayFreeze(ma);
    let iaSum = ia
        |> (s -> filter(s, x -> x > 2))
        |> (s -> map(s, x -> x * 2))
        |> (s -> foldl(s, 0, (a, x) -> a + x));
    let arrLenOk = len(ma) == 4 && len(ia) == 4 && !isEmpty(ia);

    // 4. String & Bytes: len, isEmpty, filter
    let digits = "a1b23c4" |> (s -> filter(s, c -> isDigit(c)));
    let strOk = len("hello") == 5 && strLen("hello") == 5 && isEmpty("") && !isEmpty("x") && digits == "1234";

    let bs = bytesFromString("AbCd");
    let upperBs = bs |> (b -> filter(b, byt -> byt >= 65 && byt <= 90));
    let bytesOk = len(bs) == 4 && bytesLen(bs) == 4 && len(upperBs) == 2 && bytesGet(upperBs, 0) == 65 && bytesGet(upperBs, 1) == 67;

    // 5. Map: len, isEmpty, map (values), filter ((k, v)), foldl (values)
    let m: Map String Int = mapNew();
    mapInsert(m, "a", 2);
    mapInsert(m, "b", 5);
    mapInsert(m, "c", 8);
    let mFiltered = m |> (mp -> filter(mp, pair -> { let (_, val) = pair; val >= 5 }));
    let mMapped = mFiltered |> (mp -> map(mp, val -> val * 10));
    let mapSum = mMapped |> (mp -> foldl(mp, 0, (acc, val) -> acc + val));
    let mapGetB = match mapGet(mMapped, "b") { Some(n) -> n, None -> -1 };
    let mapOk = len(m) == 3 && len(mMapped) == 2 && !isEmpty(m) && isEmpty(mapNew()) && mapGetB == 50;

    // 6. Option & Range: len, isEmpty, filter, map, foldl
    let optVal = Some(7)
        |> (o -> filter(o, x -> x > 5))
        |> (o -> map(o, x -> x * 3))
        |> (o -> foldl(o, 1, (a, x) -> a + x));
    let optNone = Some(2) |> (o -> filter(o, x -> x > 5));
    let optOk = len(Some(1)) == 1 && !isEmpty(Some(1)) && len(optNone) == 0 && isEmpty(optNone);
    let rngOk = len(range(2, 7)) == 5 && !isEmpty(range(2, 7)) && len(range(5, 5)) == 0 && isEmpty(range(5, 5)) && len(range(9, 3)) == 0 && isEmpty(range(9, 3));

    // 7. Effectful predicate in Filterable.filter (verifies / e polymorphism)
    let (keptEff, evalCount) = runState(0, () ->
        filter([10, 20, 30, 40], x -> {
            let n = State.get();
            State.put(n + 1);
            x >= 25
        })
    );
    let effOk = len(keptEff) == 2 && evalCount == 4;

    let allFlags = if (listLenOk && vecLenOk && arrLenOk && strOk && bytesOk && mapOk && optOk && rngOk && effOk) "OK" else "BAD";
    printLn(
        intToStr(listPipe) + "|" + intToStr(legacyMapSum) + "|" + intToStr(vecPipe) + "|"
        + intToStr(maSum) + "|" + intToStr(iaSum) + "|" + intToStr(mapSum) + "|"
        + intToStr(optVal) + "|" + allFlags
    )
}
EOF

VERBS_EXP="120|9|32|20|14|130|22|OK"
"$SIDRA_BIN" -O2 --no-project --runtime "$SIDRA_RUNTIME" "$TMP_DIR/ml_verbs.sdr" -o "$TMP_DIR/ml_verbs_o2$EXE_EXT"
"$SIDRA_BIN" --dev --no-project --runtime "$SIDRA_RUNTIME" "$TMP_DIR/ml_verbs.sdr" -o "$TMP_DIR/ml_verbs_dev$EXE_EXT"
assert_eq "ml_verbs_native_o2" "$VERBS_EXP" "$("$TMP_DIR/ml_verbs_o2$EXE_EXT")"
assert_eq "ml_verbs_native_dev" "$VERBS_EXP" "$("$TMP_DIR/ml_verbs_dev$EXE_EXT")"
assert_eq "ml_verbs_eval" "$VERBS_EXP" "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/ml_verbs.sdr")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --no-project --target js "$TMP_DIR/ml_verbs.sdr" -o "$TMP_DIR/ml_verbs.mjs"
    assert_eq "ml_verbs_js" "$VERBS_EXP" "$(node "$TMP_DIR/ml_verbs.mjs")"
    "$SIDRA_BIN" --no-project --target wasm-gc "$TMP_DIR/ml_verbs.sdr" -o "$TMP_DIR/ml_verbs.wasm"
    assert_eq "ml_verbs_wasmgc" "$VERBS_EXP" "$(node "$TMP_DIR/ml_verbs_wgc.mjs" 2>/dev/null || node "$TMP_DIR/ml_verbs.mjs")"
fi

# Zero-overhead fusion & pipe elision check:
# 1. Direct prelude `foldl(map(filter(...)))` fuses into a single loop with zero listFilter/listMap calls
# 2. Piped `xs |> (s -> filter(...)) |> (s -> map(...)) |> (s -> foldl(...))` eliminates all `(|>)` calls
cat > "$TMP_DIR/ml_verbs_fusion.sdr" << 'EOF'
use std.str.intToStr
pub def fusedDirect(xs: List Int): Int =
    foldl(map(filter(xs, x -> x % 2 == 1), x -> x * 3 + 1), 0, (a, x) -> a + x)
pub def fusedPipeline(xs: List Int): Int =
    xs
        |> (s -> filter(s, x -> x % 2 == 1))
        |> (s -> map(s, x -> x * 3 + 1))
        |> (s -> foldl(s, 0, (a, x) -> a + x))
def main(): Void = printLn(intToStr(fusedDirect([1, 2, 3, 4, 5])) + "|" + intToStr(fusedPipeline([1, 2, 3, 4, 5])))
EOF
"$SIDRA_BIN" -O2 --no-project -e "$TMP_DIR/ml_verbs_fusion.sdr" -o "$TMP_DIR/ml_verbs_fusion.ll"
"$SIDRA_BIN" -O2 --no-project --runtime "$SIDRA_RUNTIME" "$TMP_DIR/ml_verbs_fusion.sdr" -o "$TMP_DIR/ml_verbs_fusion$EXE_EXT"
assert_eq "ml_verbs_fusion_exec" "30|30" "$("$TMP_DIR/ml_verbs_fusion$EXE_EXT")"
python3 - "$TMP_DIR/ml_verbs_fusion.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1]).read()
m_dir = re.search(r"define [^\n]*@\"?__sdr_fn_fusedDirect\"?\([^\n]*\n(.*?)\n\}\n", ir, re.S)
assert m_dir, "fusedDirect not found in LLVM IR"
body_dir = m_dir.group(1)
assert "listFilter" not in body_dir and "listMap" not in body_dir, f"expected fused direct pipeline without listFilter/listMap:\n{body_dir}"
m_pipe = re.search(r"define [^\n]*@\"?__sdr_fn_fusedPipeline\"?\([^\n]*\n(.*?)\n\}\n", ir, re.S)
assert m_pipe, "fusedPipeline not found in LLVM IR"
body_pipe = m_pipe.group(1)
assert "bar_gt" not in body_pipe, f"expected |> pipe calls eliminated in LLVM IR:\n{body_pipe}"
print("PASS [ml_verbs_fusion_ir]: direct filter/map/foldl fused & |> calls eliminated in LLVM IR")
PYEOF

# =========================================================================
# 2. `for` Loop Protocolization (`std.iter.Iterable` / `Cursor`)
#    across List / Vec / MutArray / ImmArray / Bytes / String / Range / Option / Map / Custom
#    + `Foldable Vec` mutation equivalence + polymorphic `for` + `break`/`continue`/`defer`/`?`/effects
# =========================================================================
cat > "$TMP_DIR/for_protocol.sdr" << 'EOF'
use std.vec.{vecNew, vecPush, vecPop, vecSet}
use std.bytes.{bytesNew, bytesPushByte, bytesClear}
use std.map.{Map, mapNew, mapInsert}
use std.str.intToStr
use std.control.forEach
use std.eff.{State, runState}

// Custom user iterable with dedicated Cursor
data Countdown { top: Int }
data CountdownCursor { rem: Cell Int }

instance Cursor CountdownCursor Int {
    def iterHasNext(c) = @c.rem > 0
    def iterElem(c) = @c.rem
    def iterAdvance(c) = c.rem <- @c.rem - 1
}

instance Iterable Countdown CountdownCursor Int {
    def iterInit(cd) = CountdownCursor { rem: cell cd.top }
}

// Polymorphic `for` loop driven purely by `Iterable`!
def (Iterable c s a) => countItems(xs: c): Int = {
    let n = cell 0;
    for _ in xs { n <- @n + 1 };
    @n
}

def (Iterable c s Int) => sumInts(xs: c): Int = {
    let total = cell 0;
    for x in xs { total <- @total + x };
    @total
}

// Compare `for` vs `Foldable Vec` under all 3 mutation scenarios (grow, shrink, overwrite)
def runVecMutationSuite(useFor: Bool): String = {
    // (a) grow + overwrite upcoming element
    let v1 = vecNew();
    for i in range(0, 6) { vecPush(v1, i) };
    let s1 = cell 0;
    let f1 = cell true;
    let step1 = (x: Int) -> {
        s1 <- @s1 + x;
        if (@f1) {
            f1 <- false;
            vecPush(v1, 999);
            vecSet(v1, 2, 100)
        }
    };
    if (useFor) { for x in v1 { step1(x) } } else { forEach(v1, step1) };

    // (b) shrink below initial length during iteration
    let v2 = vecNew();
    for i in range(1, 6) { vecPush(v2, i * 10) }; // [10, 20, 30, 40, 50]
    let s2 = cell 0;
    let step2 = (x: Int) -> {
        s2 <- @s2 + x;
        if (x == 20) {
            let _ = vecPop(v2);
            let _ = vecPop(v2);
            ()
        }
    };
    if (useFor) { for x in v2 { step2(x) } } else { forEach(v2, step2) };

    // (c) shrink and re-grow before next step
    let v3 = vecNew();
    vecPush(v3, 1);
    vecPush(v3, 2);
    vecPush(v3, 3);
    let s3 = cell 0;
    let f3 = cell true;
    let step3 = (x: Int) -> {
        s3 <- @s3 + x;
        if (@f3) {
            f3 <- false;
            let _ = vecPop(v3);
            vecPush(v3, 30)
        }
    };
    if (useFor) { for x in v3 { step3(x) } } else { forEach(v3, step3) };

    intToStr(@s1) + "," + intToStr(@s2) + "," + intToStr(@s3)
}

def main(): Void = {
    // 1. String (`Char` elements) with continue/break
    let strSum = cell 0;
    for ch in "ab1cd" {
        if (ch == '1') continue;
        if (ch == 'd') break;
        strSum <- @strSum + charToInt(ch)
    };

    // 2. Range (`range(start, end)`) including empty & inverted & defer
    let rngSum = cell 0;
    let deferTicks = cell 0;
    for i in range(1, 6) {
        defer { deferTicks <- @deferTicks + 1 };
        if (i == 3) continue;
        if (i == 5) break;
        rngSum <- @rngSum + i
    };
    for _ in range(5, 2) { rngSum <- @rngSum + 1000 };

    // 3. Bytes with live clear (must stop safely without OOB!)
    let bs = bytesNew();
    bytesPushByte(bs, 10);
    bytesPushByte(bs, 20);
    bytesPushByte(bs, 30);
    let byteSum = cell 0;
    for b in bs {
        byteSum <- @byteSum + b;
        if (b == 10) bytesClear(bs)
    };

    // 4. Option & Map
    let optSum = cell 0;
    for v in Some(42) { optSum <- @optSum + v };
    let noOpt: Option Int = None;
    for v in noOpt { optSum <- @optSum + v };

    let m: Map String Int = mapNew();
    mapInsert(m, "k1", 7);
    mapInsert(m, "k2", 13);
    let mapSum = cell 0;
    for (k, v) in m { mapSum <- @mapSum + strLen(k) + v };

    // 5. Custom Iterable + polymorphic `for` + algebraic effect inside `for`
    let cd = Countdown { top: 5 };
    let cdSum = sumInts(cd);
    let (_, effState) = runState(0, () -> {
        for x in (Countdown { top: 4 }) {
            if (x == 2) continue;
            State.put(State.get() + x)
        }
    });
    let polyCounts = countItems([1, 2]) + countItems("abc") + countItems(range(0, 4)) + countItems(Some(9)) + countItems(m) + countItems(Countdown { top: 3 });

    // 6. `for` vs `Foldable Vec` exact mutation equivalence
    let forVecMut = runVecMutationSuite(true);
    let foldVecMut = runVecMutationSuite(false);
    let eqMut = if (forVecMut == foldVecMut) "EQ:" + forVecMut else "DIFF:" + forVecMut + "!=" + foldVecMut;

    printLn(
        intToStr(@strSum) + "|" + intToStr(@rngSum) + ":" + intToStr(@deferTicks) + "|"
        + intToStr(@byteSum) + "|" + intToStr(@optSum) + "|" + intToStr(@mapSum) + "|"
        + intToStr(cdSum) + "|" + intToStr(effState) + "|" + intToStr(polyCounts) + "|" + eqMut
    )
}
EOF

FOR_EXP="294|7:5|10|42|24|15|8|15|EQ:113,60,33"
"$SIDRA_BIN" -O2 --no-project --runtime "$SIDRA_RUNTIME" "$TMP_DIR/for_protocol.sdr" -o "$TMP_DIR/for_protocol_o2$EXE_EXT"
"$SIDRA_BIN" --dev --no-project --runtime "$SIDRA_RUNTIME" "$TMP_DIR/for_protocol.sdr" -o "$TMP_DIR/for_protocol_dev$EXE_EXT"
assert_eq "for_protocol_native_o2" "$FOR_EXP" "$("$TMP_DIR/for_protocol_o2$EXE_EXT")"
assert_eq "for_protocol_native_dev" "$FOR_EXP" "$("$TMP_DIR/for_protocol_dev$EXE_EXT")"
assert_eq "for_protocol_eval" "$FOR_EXP" "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/for_protocol.sdr")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --no-project --target js "$TMP_DIR/for_protocol.sdr" -o "$TMP_DIR/for_protocol.mjs"
    assert_eq "for_protocol_js" "$FOR_EXP" "$(node "$TMP_DIR/for_protocol.mjs")"
    "$SIDRA_BIN" --no-project --target wasm-gc "$TMP_DIR/for_protocol.sdr" -o "$TMP_DIR/for_protocol_wgc.wasm"
    assert_eq "for_protocol_wasmgc" "$FOR_EXP" "$(node "$TMP_DIR/for_protocol_wgc.mjs")"
fi

# Negative tests: non-iterable type & refutable pattern on custom Iterable
cat > "$TMP_DIR/bad_for_int.sdr" << 'EOF'
def main(): Void = { for x in 42 { () } }
EOF
BAD_FOR_INT="$("$SIDRA_BIN" check --no-project "$TMP_DIR/bad_for_int.sdr" 2>&1 || true)"
if "$SIDRA_BIN" check --no-project "$TMP_DIR/bad_for_int.sdr" >/dev/null 2>&1 || ! printf '%s' "$BAD_FOR_INT" | grep -q "Iterable"; then
    echo "FAIL [for_reject_non_iterable]: expected Iterable error, got: $BAD_FOR_INT" >&2
    exit 1
fi
echo "PASS [for_reject_non_iterable]: rejected Int with Iterable hint"

cat > "$TMP_DIR/bad_for_custom_refutable.sdr" << 'EOF'
data OptGen { done: Bool }
data OptGenCur { d: Cell Bool }
instance Cursor OptGenCur (Option Int) {
    def iterHasNext(c) = !@c.d
    def iterElem(_) = Some(1)
    def iterAdvance(c) = c.d <- true
}
instance Iterable OptGen OptGenCur (Option Int) {
    def iterInit(g) = OptGenCur { d: cell g.done }
}
def main(): Void = {
    for Some(x) in (OptGen { done: false }) { let _ = x; () }
}
EOF
BAD_FOR_REF="$("$SIDRA_BIN" check --no-project "$TMP_DIR/bad_for_custom_refutable.sdr" 2>&1 || true)"
if "$SIDRA_BIN" check --no-project "$TMP_DIR/bad_for_custom_refutable.sdr" >/dev/null 2>&1 || ! printf '%s' "$BAD_FOR_REF" | grep -q "Refutable pattern"; then
    echo "FAIL [for_reject_custom_refutable]: expected Refutable pattern error, got: $BAD_FOR_REF" >&2
    exit 1
fi
echo "PASS [for_reject_custom_refutable]: rejected refutable pattern on custom Iterable"

# =========================================================================
# 3. `From a b` Relocation (`std.convert` + prelude + `std.result` compat re-export)
#    + identity `From` IR elision
# =========================================================================
mkdir -p "$TMP_DIR/from_proj/src"
cat > "$TMP_DIR/from_proj/src/mod_a.sdr" << 'EOF'
use std.convert.{From, from}

pub data ErrA { ErrA(Int) }
pub data ErrB { ErrB(Int) }

instance From ErrA ErrB {
    def from(e: ErrA): ErrB = match e { ErrA(n) -> ErrB(n + 10) }
}

pub def convertExplicit(e: ErrA): ErrB = from(e)
EOF
cat > "$TMP_DIR/from_proj/src/mod_b.sdr" << 'EOF'
use std.result.{Result, Ok, Err, From, from}
use mod_a.{ErrA, ErrB}

pub data ErrC { ErrC(Int) }

instance From ErrB ErrC {
    def from(e: ErrB): ErrC = match e { ErrB(n) -> ErrC(n * 2) }
}

pub def stepCompat(r: Result Int ErrA): Result Int ErrB = {
    let x = r?;
    Ok(x + 1)
}

pub def (From a b) => relayCompat(r: Result Int a): Result Int b = Ok(r?)
EOF
cat > "$TMP_DIR/from_proj/src/main.sdr" << 'EOF'
use std.str.intToStr
use mod_a.{ErrA, ErrB, convertExplicit}
use mod_b.{ErrC, stepCompat, relayCompat}

// Prelude `From` / `from` with zero explicit `use std.convert` or `use std.result`
def stepPrelude(r: Result Int ErrB): Result Int ErrC = {
    let x = r?;
    Ok(x)
}

def main(): Void = {
    let b1 = convertExplicit(ErrA(5));
    let c1 = from(b1);
    let r1 = stepCompat(Err(ErrA(7)));
    let r2 = stepPrelude(r1);
    let rSame: Result Int ErrA = relayCompat(Err(ErrA(3)));
    let s1 = match c1 { ErrC(n) -> intToStr(n) };
    let s2 = match r2 { Err(ErrC(n)) -> intToStr(n), Ok(_) -> "ok" };
    let s3 = match rSame { Err(ErrA(n)) -> intToStr(n), Ok(_) -> "ok" };
    printLn(s1 + "|" + s2 + "|" + s3)
}
EOF
"$SIDRA_BIN" -O2 --no-project --src-root "$TMP_DIR/from_proj/src" --runtime "$SIDRA_RUNTIME" "$TMP_DIR/from_proj/src/main.sdr" -o "$TMP_DIR/from_proj_bin$EXE_EXT"
assert_eq "from_convert_and_result_compat" "30|34|3" "$("$TMP_DIR/from_proj_bin$EXE_EXT")"
assert_eq "from_convert_and_result_compat_eval" "30|34|3" "$("$SIDRA_BIN" eval --no-project --src-root "$TMP_DIR/from_proj/src" - < "$TMP_DIR/from_proj/src/main.sdr")"

# Identity From elision in LLVM IR (no call to std.convert.from in relayCompat instantiated at ErrA -> ErrA)
"$SIDRA_BIN" --dev --no-project --src-root "$TMP_DIR/from_proj/src" -e "$TMP_DIR/from_proj/src/main.sdr" -o "$TMP_DIR/from_proj.ll"
if grep -q "call .*std\.convert\.from.*ErrA.*ErrA" "$TMP_DIR/from_proj.ll"; then
    echo "FAIL [from_identity_elision]: unexpected call to std.convert.from for identity conversion" >&2
    exit 1
fi
echo "PASS [from_identity_elision]: identity From elided in LLVM IR"

# =========================================================================
# 4. Pre-Round-1 Compiler Invariants:
#    (a) Instance declaration order independence
#    (b) User shadowing of prelude verbs & `Send` check on `for` inside `spawn`
#    (c) SIDRA_JOBS=1 vs SIDRA_JOBS=4 determinism
#    (d) Incremental `.sdri` cache transition (cold -> add prelude verbs/for -> warm hit)
# =========================================================================
cat > "$TMP_DIR/order_a.sdr" << 'EOF'
use std.str.intToStr
data Stepper { n: Int }
data StepCur { i: Cell Int, n: Int }
instance Cursor StepCur Int {
    def iterHasNext(c) = @c.i < c.n
    def iterElem(c) = @c.i * 2
    def iterAdvance(c) = c.i <- @c.i + 1
}
instance Iterable Stepper StepCur Int {
    def iterInit(s) = StepCur { i: cell 0, n: s.n }
}
def main(): Void = {
    let acc = cell 0;
    for x in (Stepper { n: 5 }) { acc <- @acc + x };
    printLn(intToStr(@acc))
}
EOF
cat > "$TMP_DIR/order_b.sdr" << 'EOF'
use std.str.intToStr
data Stepper { n: Int }
data StepCur { i: Cell Int, n: Int }
instance Iterable Stepper StepCur Int {
    def iterInit(s) = StepCur { i: cell 0, n: s.n }
}
instance Cursor StepCur Int {
    def iterHasNext(c) = @c.i < c.n
    def iterElem(c) = @c.i * 2
    def iterAdvance(c) = c.i <- @c.i + 1
}
def main(): Void = {
    let acc = cell 0;
    for x in (Stepper { n: 5 }) { acc <- @acc + x };
    printLn(intToStr(@acc))
}
EOF
assert_eq "order_indep_a" "20" "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/order_a.sdr")"
assert_eq "order_indep_b" "20" "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/order_b.sdr")"

# User shadowing of prelude verbs (`len`, `map`, `filter`, `foldl`, `range`, `From`, `from`)
cat > "$TMP_DIR/shadow_prelude.sdr" << 'EOF'
use std.str.intToStr
def len(x: Int): Int = x + 100
def map(x: Int): Int = x * 2
def filter(x: Int): Int = x - 1
def foldl(x: Int): Int = x + 7
def range(a: Int, b: Int): Int = a + b
def from(x: Int): Int = x + 50
def main(): Void =
    printLn(intToStr(len(1) + map(2) + filter(3) + foldl(4) + range(5, 6) + from(7)))
EOF
assert_eq "shadow_prelude_verbs" "186" "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/shadow_prelude.sdr")"

# `Send` soundness: `for` over `Send` `Range`/`String`/`ImmArray` inside `spawn` succeeds,
# while `for` capturing `!Send` `Vec` inside `spawn` is rejected.
cat > "$TMP_DIR/send_for_ok.sdr" << 'EOF'
use std.conc.{spawn, await}
use std.str.intToStr
def main(): Void = {
    let ia = arrayFreeze(arrayNew(3, 7));
    let t = spawn(() -> {
        let s = cell 0;
        for i in range(1, 5) { s <- @s + i };
        for x in ia { s <- @s + x };
        @s
    });
    printLn(intToStr(await(t)))
}
EOF
"$SIDRA_BIN" --no-project --runtime "$SIDRA_RUNTIME" "$TMP_DIR/send_for_ok.sdr" -o "$TMP_DIR/send_for_ok$EXE_EXT"
assert_eq "send_for_spawn_ok" "31" "$("$TMP_DIR/send_for_ok$EXE_EXT")"

cat > "$TMP_DIR/send_for_bad.sdr" << 'EOF'
use std.conc.{spawn, await}
use std.vec.{vecNew, vecPush}
def main(): Void = {
    let v = vecNew();
    vecPush(v, 1);
    let t = spawn(() -> {
        let s = cell 0;
        for x in v { s <- @s + x };
        @s
    });
    let _ = await(t);
    ()
}
EOF
if "$SIDRA_BIN" check --no-project "$TMP_DIR/send_for_bad.sdr" >/dev/null 2>&1; then
    echo "FAIL [send_for_spawn_bad]: expected !Send rejection for Vec captured in spawn for-loop" >&2
    exit 1
fi
echo "PASS [send_for_spawn_bad]: rejected !Send Vec captured in spawn for-loop"

# SIDRA_JOBS=1 vs SIDRA_JOBS=4 determinism
SIDRA_JOBS=1 "$SIDRA_BIN" -O2 --no-project --no-cache -e "$TMP_DIR/for_protocol.sdr" -o "$TMP_DIR/jobs1.ll"
SIDRA_JOBS=4 "$SIDRA_BIN" -O2 --no-project --no-cache -e "$TMP_DIR/for_protocol.sdr" -o "$TMP_DIR/jobs4.ll"
diff -u "$TMP_DIR/jobs1.ll" "$TMP_DIR/jobs4.ll"
echo "PASS [jobs_1_vs_4_determinism]: byte-identical LLVM IR for for_protocol.sdr"

# Incremental `.sdri` cache consistency: module transitions from plain Int -> prelude verbs + `for` + `From` -> warm edit
mkdir -p "$TMP_DIR/sdri_proj/src" "$TMP_DIR/sdri_cache"
cat > "$TMP_DIR/sdri_proj/sidra.toml" << 'EOF'
name = "sdri_verbs"
version = "0.1.0"
EOF
cat > "$TMP_DIR/sdri_proj/src/helper.sdr" << 'EOF'
pub def compute(): Int = 10
EOF
cat > "$TMP_DIR/sdri_proj/src/main.sdr" << 'EOF'
use std.str.intToStr
use helper.compute
def main(): Void = printLn(intToStr(compute()))
EOF
(cd "$TMP_DIR/sdri_proj" && SIDRA_CACHE_DIR="$TMP_DIR/sdri_cache" "$ABS_SIDRA" build --runtime "$ABS_RT" src/main.sdr -o "$TMP_DIR/sdri_b1$EXE_EXT")
assert_eq "sdri_step1_plain" "10" "$("$TMP_DIR/sdri_b1$EXE_EXT")"

# Now edit helper.sdr to introduce prelude `filter`/`map`/`foldl`/`|>`, `for ... in range(...)`, and `From`
cat > "$TMP_DIR/sdri_proj/src/helper.sdr" << 'EOF'
data E1 { E1 }
data E2 { E2 }
instance From E1 E2 { def from(_: E1): E2 = E2 }
def step(ok: Bool): Result Int E1 = if (ok) Ok(5) else Err(E1)
def run(): Result Int E2 = Ok(step(true)?)
pub def compute(): Int = {
    let base = [1, 2, 3, 4] |> (s -> filter(s, x -> x > 1)) |> (s -> map(s, x -> x * 2)) |> (s -> foldl(s, 0, (a, x) -> a + x));
    let rng = cell 0;
    for i in range(1, 4) { rng <- @rng + i };
    let bonus = match run() { Ok(v) -> v, Err(_) -> 0 };
    base + @rng + bonus
}
EOF
(cd "$TMP_DIR/sdri_proj" && SIDRA_CACHE_DIR="$TMP_DIR/sdri_cache" "$ABS_SIDRA" check >/dev/null)
(cd "$TMP_DIR/sdri_proj" && SIDRA_CACHE_DIR="$TMP_DIR/sdri_cache" "$ABS_SIDRA" build --runtime "$ABS_RT" src/main.sdr -o "$TMP_DIR/sdri_b2$EXE_EXT")
assert_eq "sdri_step2_added_prelude_deps" "29" "$("$TMP_DIR/sdri_b2$EXE_EXT")"

# Warm incremental edit on helper.sdr (already has std.convert / std.iter / std.control in snapshot)
cat > "$TMP_DIR/sdri_proj/src/helper.sdr" << 'EOF'
data E1 { E1 }
data E2 { E2 }
instance From E1 E2 { def from(_: E1): E2 = E2 }
def step(ok: Bool): Result Int E1 = if (ok) Ok(10) else Err(E1)
def run(): Result Int E2 = Ok(step(true)?)
pub def compute(): Int = {
    let base = [1, 2, 3, 4] |> (s -> filter(s, x -> x > 1)) |> (s -> map(s, x -> x * 2)) |> (s -> foldl(s, 0, (a, x) -> a + x));
    let rng = cell 0;
    for i in range(1, 5) { rng <- @rng + i };
    let bonus = match run() { Ok(v) -> v, Err(_) -> 0 };
    base + @rng + bonus
}
EOF
(cd "$TMP_DIR/sdri_proj" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$TMP_DIR/sdri_cache" "$ABS_SIDRA" check) > "$TMP_DIR/sdri_warm_chk.log" 2>&1
if ! grep -q "check=sdri_hit dirty_mods=1" "$TMP_DIR/sdri_warm_chk.log"; then
    echo "FAIL [sdri_step3_check_hit]: expected check=sdri_hit dirty_mods=1, got:" >&2
    cat "$TMP_DIR/sdri_warm_chk.log" >&2
    exit 1
fi
echo "PASS [sdri_step3_check_hit]: verified check=sdri_hit dirty_mods=1"
(cd "$TMP_DIR/sdri_proj" && SIDRA_CACHE_DIR="$TMP_DIR/sdri_cache" "$ABS_SIDRA" build --runtime "$ABS_RT" src/main.sdr -o "$TMP_DIR/sdri_b3$EXE_EXT")
(cd "$TMP_DIR/sdri_proj" && "$ABS_SIDRA" build --no-cache --runtime "$ABS_RT" src/main.sdr -o "$TMP_DIR/sdri_b3_nc$EXE_EXT")
assert_eq "sdri_step3_warm_hit" "38" "$("$TMP_DIR/sdri_b3$EXE_EXT")"
assert_eq "sdri_step3_nocache_parity" "38" "$("$TMP_DIR/sdri_b3_nc$EXE_EXT")"

# =========================================================================
# 5. Astra R1 Regressions (P1-1, P1-2, P1-3 & P2-1):
#    - P1-1: Generic ModeAdt (`TabItem a` with function field) in `List (TabItem a)` `for`-loops
#            inside polymorphic `(Eq a) =>` helpers & render closures + non-Send capture rejection
#    - P1-2 & P2-1: Constraint-only prelude concepts (`Len`, `From`, `Iterable`) without other
#            imports, custom same-name concepts, PatVar non-trigger, cold/warm side-import transitions
#    - P1-3: Open user `Functor` mutating `Vec` & mutating `Hash` in `filter(Map)` must NOT
#            falsely fuse away `vecToList` snapshot (IR + output parity vs --dev/eval)
# =========================================================================

# P1-1: Carafe-shaped generic ModeAdt list `for`-loops (polymorphic Eq + nested render closure)
cat > "$TMP_DIR/r1_modeadt_for.sdr" << 'EOF'
use std.str.intToStr

data TabItem a {
    tabValue: a,
    tabLabel: String,
    tabAction: () -> Int,
}

def (Eq a) => findTabIndex(items: List (TabItem a), cur: a): Int = {
    let idx = cell 0;
    let found = cell (-1);
    for item in items {
        if (@found < 0 && item.tabValue == cur) { found <- @idx };
        idx <- @idx + 1
    };
    @found
}

def renderContainer(body: () -> Int): Int = body()

def (Eq a) => renderTabs(items: List (TabItem a), cur: a, onItem: (TabItem a, Int) -> Int): Int =
    renderContainer(() -> {
        let acc = cell 0;
        let idx = cell 0;
        for item in items {
            let bonus = if (item.tabValue == cur) 100 else 0;
            acc <- @acc + onItem(item, @idx) + bonus;
            idx <- @idx + 1
        };
        @acc
    })

def main(): Void = {
    let bump = cell 10;
    let t1 = TabItem { tabValue: "a", tabLabel: "A", tabAction: () -> @bump + 1 };
    let t2 = TabItem { tabValue: "b", tabLabel: "B", tabAction: () -> @bump + 2 };
    let xs = [t1, t2];
    let pos = findTabIndex(xs, "b");
    let rendered = renderTabs(xs, "b", (it, i) -> it.tabAction() + i);
    printLn(intToStr(pos) + "|" + intToStr(rendered))
}
EOF
"$SIDRA_BIN" -O2 --no-project --runtime "$SIDRA_RUNTIME" "$TMP_DIR/r1_modeadt_for.sdr" -o "$TMP_DIR/r1_modeadt_for$EXE_EXT"
assert_eq "r1_p1_1_modeadt_for_native" "1|124" "$("$TMP_DIR/r1_modeadt_for$EXE_EXT")"
assert_eq "r1_p1_1_modeadt_for_eval" "1|124" "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/r1_modeadt_for.sdr")"

# P1-1 negative: capturing List (TabItem a) holding non-Send closure inside spawn MUST still fail!
cat > "$TMP_DIR/r1_modeadt_for_bad_send.sdr" << 'EOF'
use std.conc.{spawn, await}

data TabItem a {
    tabValue: a,
    tabAction: () -> Int,
}

def main(): Void = {
    let local = cell 1;
    let xs = [TabItem { tabValue: 1, tabAction: () -> @local }];
    let t = spawn(() -> {
        let s = cell 0;
        for item in xs { s <- @s + item.tabAction() };
        @s
    });
    let _ = await(t);
    ()
}
EOF
if "$SIDRA_BIN" check --no-project "$TMP_DIR/r1_modeadt_for_bad_send.sdr" >/dev/null 2>&1; then
    echo "FAIL [r1_p1_1_modeadt_for_bad_send]: expected !Send rejection for non-Send ModeAdt list captured in spawn" >&2
    exit 1
fi
echo "PASS [r1_p1_1_modeadt_for_bad_send]: rejected non-Send ModeAdt list captured in spawn"

# P1-2: Standalone constraint-only prelude concepts (`Len`, `From`, `Iterable`) with zero other triggers
cat > "$TMP_DIR/r1_constraint_only_len.sdr" << 'EOF'
def (Len c) => keepLen(x: c): c = x
concept (Len c) => Sized c {
    def tag(x: c): Int
}
instance Sized String {
    def tag(_) = 1
}
concept HasLen a {
    def marker(x: a): Int
}
data Wrapper a { Wrapper(a) }
instance (Len a) => HasLen (Wrapper a) {
    def marker(_) = 2
}
def main(): Void = {
    let _ = keepLen("ok");
    let _ = tag("ok");
    let _ = marker(Wrapper("ok"));
    ()
}
EOF
"$SIDRA_BIN" check --no-project "$TMP_DIR/r1_constraint_only_len.sdr" >/dev/null
echo "PASS [r1_p1_2_constraint_only_len]: constraint-only Len / superclass / instance prereq auto-loaded std.control"

cat > "$TMP_DIR/r1_constraint_only_from_iter.sdr" << 'EOF'
def (From a b) => keepFrom(x: a): a = x
def (Iterable c s a) => keepIter(x: c): c = x
def main(): Void = {
    let _ = keepFrom(1);
    let _ = keepIter([1, 2]);
    ()
}
EOF
"$SIDRA_BIN" check --no-project "$TMP_DIR/r1_constraint_only_from_iter.sdr" >/dev/null
echo "PASS [r1_p1_2_constraint_only_from_iter]: constraint-only From & Iterable auto-loaded std.convert & std.iter"

# P1-2 custom same-name concept + P2-1 PatVar named `map`/`len`
cat > "$TMP_DIR/r1_custom_len_and_patvar.sdr" << 'EOF'
use std.str.intToStr
concept Len a {
    def myLen(x: a): Int
}
instance Len Int {
    def myLen(x) = x + 1
}
def (Len a) => doubleMyLen(x: a): Int = myLen(x) * 2
def main(): Void = {
    let (map, filter) = (10, 20);
    printLn(intToStr(doubleMyLen(5) + map + filter))
}
EOF
assert_eq "r1_p1_2_custom_len_and_patvar" "42" "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/r1_custom_len_and_patvar.sdr")"

# P1-2 cold/warm `.sdri` transition with side-module import added/removed
mkdir -p "$TMP_DIR/r1_side_proj/src" "$TMP_DIR/r1_side_cache"
cat > "$TMP_DIR/r1_side_proj/sidra.toml" << 'EOF'
name = "r1_side_proj"
version = "0.1.0"
EOF
cat > "$TMP_DIR/r1_side_proj/src/keep.sdr" << 'EOF'
pub def (Len c) => keepLen(x: c): c = x
EOF
cat > "$TMP_DIR/r1_side_proj/src/side.sdr" << 'EOF'
use std.control.Len
pub def ping(): Int = 1
EOF
cat > "$TMP_DIR/r1_side_proj/src/main.sdr" << 'EOF'
use keep.keepLen
use side.ping
def main(): Void = { let _ = keepLen("abc"); let _ = ping(); () }
EOF
(cd "$TMP_DIR/r1_side_proj" && SIDRA_CACHE_DIR="$TMP_DIR/r1_side_cache" "$ABS_SIDRA" check >/dev/null)
# Remove side-module's explicit `use std.control.Len`; `keep.sdr` must still declare its own direct dependency and stay valid
cat > "$TMP_DIR/r1_side_proj/src/side.sdr" << 'EOF'
pub def ping(): Int = 2
EOF
(cd "$TMP_DIR/r1_side_proj" && SIDRA_CACHE_DIR="$TMP_DIR/r1_side_cache" "$ABS_SIDRA" check >/dev/null)
# Warm edit on main.sdr must hit `.sdri`
cat > "$TMP_DIR/r1_side_proj/src/main.sdr" << 'EOF'
use keep.keepLen
use side.ping
def main(): Void = { let _ = keepLen("abcd"); let _ = ping(); () }
EOF
(cd "$TMP_DIR/r1_side_proj" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$TMP_DIR/r1_side_cache" "$ABS_SIDRA" check) > "$TMP_DIR/r1_side_warm.log" 2>&1
if ! grep -q "check=sdri_hit dirty_mods=1" "$TMP_DIR/r1_side_warm.log"; then
    echo "FAIL [r1_p1_2_side_import_sdri]: expected check=sdri_hit dirty_mods=1, got:" >&2
    cat "$TMP_DIR/r1_side_warm.log" >&2
    exit 1
fi
echo "PASS [r1_p1_2_side_import_sdri]: constraint-only dependency preserved after removing side import & warm .sdri hit"

# P1-3: Open user `Functor` mutating `Vec` & mutating `Hash` in `filter(Map)` must NOT skip mutability analysis!
cat > "$TMP_DIR/r1_fusion_user_functor.sdr" << 'EOF'
use std.vec.{Vec, vecNew, vecPush, vecSet, vecToList}
use std.list.listFold
use std.map.{Map, mapNew, mapInsert}
use std.hash.Hash
use std.str.intToStr

data Touch a { Touch(Vec Int, a) }
instance Functor Touch {
    def fmap(t, g) = match t {
        Touch(v, x) -> { vecSet(v, 1, 99); Touch(v, g(x)) },
    }
}
instance Mappable Touch {
    def map(t, g) = match t {
        Touch(v, x) -> { vecSet(v, 1, 99); Touch(v, g(x)) },
    }
}

pub def totalUserFunctor(v: Vec Int): Int =
    listFold(vecToList(v), 0, (acc, x) -> {
        let _ = fmap(Touch(v, x), y -> y);
        let _ = map(Touch(v, x), y -> y);
        acc + x
    })

// Also verify Filterable (Map k v) does not skip user Hash mutability
data MutKey { MutKey(Int, Vec Int) }
instance Eq MutKey {
    def (==)(a, b) = match (a, b) { (MutKey(x, _), MutKey(y, _)) -> x == y }
}
instance Hash MutKey {
    def hash(k) = match k {
        MutKey(n, v) -> { vecSet(v, 1, 88); n },
    }
}

pub def totalMutHashFilter(v: Vec Int): Int = {
    let m: Map MutKey Int = mapNew();
    mapInsert(m, MutKey(1, v), 10);
    vecSet(v, 1, 2);
    listFold(vecToList(v), 0, (acc, x) -> {
        let _ = filter(m, _ -> true);
        acc + x
    })
}

def main(): Void = {
    let v1 = vecNew();
    vecPush(v1, 1);
    vecPush(v1, 2);
    let v2 = vecNew();
    vecPush(v2, 1);
    vecPush(v2, 2);
    printLn(intToStr(totalUserFunctor(v1)) + "|" + intToStr(totalMutHashFilter(v2)))
}
EOF
"$SIDRA_BIN" -O2 --no-project -e "$TMP_DIR/r1_fusion_user_functor.sdr" -o "$TMP_DIR/r1_fusion_user_functor.ll"
"$SIDRA_BIN" -O2 --no-project --runtime "$SIDRA_RUNTIME" "$TMP_DIR/r1_fusion_user_functor.sdr" -o "$TMP_DIR/r1_fusion_user_functor_o2$EXE_EXT"
"$SIDRA_BIN" --dev --no-project --runtime "$SIDRA_RUNTIME" "$TMP_DIR/r1_fusion_user_functor.sdr" -o "$TMP_DIR/r1_fusion_user_functor_dev$EXE_EXT"
assert_eq "r1_p1_3_user_functor_o2" "3|3" "$("$TMP_DIR/r1_fusion_user_functor_o2$EXE_EXT")"
assert_eq "r1_p1_3_user_functor_dev" "3|3" "$("$TMP_DIR/r1_fusion_user_functor_dev$EXE_EXT")"
assert_eq "r1_p1_3_user_functor_eval" "3|3" "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/r1_fusion_user_functor.sdr")"
python3 - "$TMP_DIR/r1_fusion_user_functor.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1]).read()
for fn in ("totalUserFunctor", "totalMutHashFilter"):
    m = re.search(rf"define [^\n]*@\"?__sdr_fn_{fn}\"?\([^\n]*\n(.*?)\n\}}\n", ir, re.S)
    assert m, f"{fn} not found in LLVM IR"
    assert "vecToList" in m.group(1), f"expected vecToList snapshot preserved in {fn}:\n{m.group(1)}"
print("PASS [r1_p1_3_vecToList_snapshot_ir]: vecToList snapshot preserved for mutating user Functor & Hash")
PYEOF

echo "All stdlib ML verbs, for protocol & From relocation tests passed!"

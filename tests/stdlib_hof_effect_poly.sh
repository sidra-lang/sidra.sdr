#!/bin/sh
# PR B: Comprehensive Stdlib HOF Effect Polymorphism (`/ e`) & Resource `defer` Hardening Suite
# Covers:
# 1. `Foldable` (all 6 methods + `tryForEach`/`tryMap`) & eager `Mappable.map` across all containers & all 4 effect tiers (L1/L2/L3-Fiber/L3-CPS) on all 4 targets (`eval`, Native `-O2`/`--dev`, JS `-O2`/`-O0`, WasmGC `-O2`/`-O0`).
# 2. Explicit `/ e` across stdlib `def` HOFs (`std.list`, `std.option`, `std.result`, `std.map`, `std.bench`, `std.bytes`, `std.generic`, `std.control.(|>)`).
# 3. `sys.ffi.withForeign` (`withForeignPtr`) `/ e` across L1/L2/L3-Fiber/L3-CPS + STW GC stress; `sys.ffi.withStack` (`withAlloca`) L1/L2 + L2 abort stack-restore loop + fail-closed L3 Fiber/CPS rejection.
# 4. Pure `Functor`/`Applicative`/`Monad` & `std.codec.Decoder` (`<$>`/`<*>`/`>>=`) zero-breakage regression.
# 5. `Send` (`spawn`/`fiberSpawn`) & `sys.ffi.fnPtrTyped` fail-closed boundaries (plus pure instantiation of `/ e` trampoline).
# 6. Resource `defer` hardening: `sys.poll.withPoller` deterministic close (`IoClosed`) on L2 abort & L3 discontinue, `std.bytes.bytesWithPtr` across L2/L3-Fiber/L3-CPS + GC stress, `sys.fs.withMmap` on L2 abort.
# 7. Zero-overhead `e = {}` LLVM IR check & 5 Pre-Round-1 Compiler Invariants (order independence, diamond DAG, shadowing/negative instances, `SIDRA_JOBS=1` vs `4` + `.sdri` cache, cross-mode & `verify` consistency).
set -eu

SIDRA_TEST_PREFIX="sidra_stdlib_hof_eff_poly"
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

run_compiled_modes() {
    prefix="$1"
    src="$2"
    expected="$3"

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

        "$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 "$src" -o "$TMP_DIR/${prefix}_wgc_o2.wasm"
        out="$(run_wgc "$TMP_DIR/${prefix}_wgc_o2.wasm" "$TMP_DIR/${prefix}_wgc_o2.mjs")"
        assert_eq "${prefix}_wgc_o2" "$expected" "$out"
    fi
}

expect_build_err_all_targets() {
    name="$1"
    src="$2"
    pattern="$3"

    set +e
    out="$("$ABS_SIDRA_BIN" eval --no-project --no-cache - < "$src" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
        echo "FAIL [${name}_eval]: expected error matching '$pattern', got rc=$rc out=$out" >&2
        exit 1
    fi

    set +e
    out="$("$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$src" -o "$TMP_DIR/${name}_o2$EXE_EXT" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
        echo "FAIL [${name}_native]: expected error matching '$pattern', got rc=$rc out=$out" >&2
        exit 1
    fi

    if command -v node >/dev/null 2>&1; then
        set +e
        out="$("$ABS_SIDRA_BIN" build --no-project --no-cache --target js -O2 "$src" -o "$TMP_DIR/${name}_js.mjs" 2>&1)"
        rc=$?
        set -e
        if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
            echo "FAIL [${name}_js]: expected error matching '$pattern', got rc=$rc out=$out" >&2
            exit 1
        fi

        set +e
        out="$("$ABS_SIDRA_BIN" build --no-project --no-cache --target wasm-gc -O2 "$src" -o "$TMP_DIR/${name}_wgc.wasm" 2>&1)"
        rc=$?
        set -e
        if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
            echo "FAIL [${name}_wgc]: expected error matching '$pattern', got rc=$rc out=$out" >&2
            exit 1
        fi
    fi
    echo "PASS [${name}_rejected_all_targets]"
    PASS=$((PASS + 1))
}

expect_check_err() {
    name="$1"
    src="$2"
    pattern="$3"

    set +e
    out="$("$ABS_SIDRA_BIN" check --no-project --no-cache "$src" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -Eq "$pattern"; then
        echo "FAIL [${name}_check]: expected error matching '$pattern', got rc=$rc out=$out" >&2
        exit 1
    fi
    echo "PASS [${name}_check_rejected]"
    PASS=$((PASS + 1))
}

# 1. All 4 effect tiers (L1 State/Ask, L2 Fail/?, L3-Fiber Yield, L3-CPS Choice) inside listMap, foldl, forEach, map, Foldable, Option, Result, Map
cat > "$TMP_DIR/t01_four_tiers_hofs.sdr" << 'EOF'
use std.eff.{
    State, runState, evalState,
    Ask, runAsk,
    Fail, runFail,
    Yield, takeYield, collectYield,
    Choice, runChoice
}
use std.list.{listMap, listFilter, listFold, listAny, listAll, listLen}
use std.option.{Option, Some, None, mapOption, andThenOption}
use std.result.{Result, Ok, Err, mapResult, mapErr}
use std.map.{Map, mapNew, mapInsert, mapGet, mapMapValues, mapFilter, mapLen}
use std.vec.{Vec, vecNew, vecPush, vecToList}
use std.control.{
    Foldable, Mappable, Filterable,
    foldl, tryFoldl, forEach, any, all, findMap,
    tryForEach, tryMap, map, filter, (|>)
}
use std.str.intToStr

def checkPositive(x: Int): Result Int String / State Int = {
    State.put(State.get() + 1);
    if (x < 0) Err("neg") else Ok(x * 10)
}

def main(): Void = {
    // L1 (State + Ask) across listMap, Mappable.map, Foldable (all 6 + tryForEach/tryMap), Option/Result/Map/Vec/Arrays
    let (l1Sum, l1Count) = runState(0, () -> runAsk(10, () -> {
        let base = [1, 2, 3];
        let m1 = listMap(base, x -> { State.put(State.get() + 1); x + Ask.ask() });
        let m2 = map(m1, x -> { State.put(State.get() + 1); x * 2 });
        let fSum = foldl(m2, 0, (acc, x) -> { State.put(State.get() + 1); acc + x });
        let feCell = cell 0;
        forEach(m2, x -> { State.put(State.get() + 1); feCell <- @feCell + x });
        let hasBig = any(m2, x -> { State.put(State.get() + 1); x > 24 });
        let allPos = all(m2, x -> { State.put(State.get() + 1); x > 0 });
        let fm = findMap(m2, x -> { State.put(State.get() + 1); if (x == 24) Some(x) else None });
        let tf = tryFoldl([1, 2], 0, (acc, x) -> { let v = checkPositive(x)?; Ok(acc + v) });
        let tfe = tryForEach([1, 2], x -> { let _ = checkPositive(x)?; Ok(()) });
        let tm = tryMap([1, 2], x -> checkPositive(x));
        let v = vecNew();
        vecPush(v, 3);
        vecPush(v, 4);
        let vm = map(v, x -> { State.put(State.get() + 1); x + Ask.ask() });
        let vSum = foldl(vm, 0, (a, x) -> a + x);
        let ma = arrayNew(2, 5);
        let ma2 = map(ma, x -> { State.put(State.get() + 1); x + 1 });
        let ia = arrayFreeze(ma2);
        let ia2 = map(ia, x -> { State.put(State.get() + 1); x + 1 });
        let iaSum = foldl(ia2, 0, (a, x) -> a + x);
        let mp: Map String Int = mapNew();
        mapInsert(mp, "a", 2);
        mapInsert(mp, "b", 5);
        let mp2 = map(mp, x -> { State.put(State.get() + 1); x * 3 });
        let mp3 = mapFilter(mp2, (_, val) -> { State.put(State.get() + 1); val > 10 });
        let optV = mapOption(Some(7), x -> { State.put(State.get() + 1); x + Ask.ask() });
        let optV2 = andThenOption(optV, x -> { State.put(State.get() + 1); Some(x + 1) });
        let resV: Result Int String = mapResult(Ok(4), x -> { State.put(State.get() + 1); x + 1 });
        let resV2: Result Int String = reify { let x = resV?; State.put(State.get() + 1); x * 2 };
        let errV: Result Int Int = mapErr(Err(3), e -> { State.put(State.get() + 1); e + 4 });
        let piped = 5 |> (x -> { State.put(State.get() + 1); x + Ask.ask() });
        let extra =
            (if (hasBig && allPos) 1 else 0)
            + (match fm { Some(x) -> x, None -> 0 })
            + (match tf { Ok(x) -> x, Err(_) -> 0 })
            + (match tfe { Ok(()) -> 1, Err(_) -> 0 })
            + (match tm { Ok(xs) -> listLen(xs), Err(_) -> 0 })
            + (match optV2 { Some(x) -> x, None -> 0 })
            + (match resV2 { Ok(x) -> x, Err(_) -> 0 })
            + (match errV { Err(x) -> x, Ok(_) -> 0 })
            + mapLen(mp3)
            + piped;
        fSum + @feCell + vSum + iaSum + extra
    }));

    // L2 (Fail) inside map / foldl / forEach / listMap / tryMap
    let l2Map = runFail(() -> map([1, 2, 0, 4], x -> if (x == 0) Fail.fail("zero-map") else 10 / x));
    let l2Fold = runFail(() -> foldl([1, 2, 3, 4], 0, (acc, x) -> if (x == 3) Fail.fail("hit-3") else acc + x));
    let l2ForEachVisited = cell 0;
    let l2ForEach = runFail(() -> forEach([10, 20, 30], x -> {
        l2ForEachVisited <- @l2ForEachVisited + 1;
        if (x == 20) Fail.fail("stop-20")
    }));
    let l2Str =
        (match l2Map { Err(s) -> s, Ok(_) -> "ok" }) + ","
        + (match l2Fold { Err(s) -> s, Ok(_) -> "ok" }) + ","
        + (match l2ForEach { Err(s) -> s, Ok(_) -> "ok" }) + ","
        + intToStr(@l2ForEachVisited);

    // L3-Fiber (Yield) inside forEach / listMap / foldl / map
    let y1 = takeYield(2, () -> forEach([10, 20, 30, 40], x -> Yield.yield(x)));
    let y2 = collectYield(() -> {
        let ys = map([1, 2, 3], x -> { Yield.yield(x * 10); x + 1 });
        let s = foldl(ys, 0, (acc, x) -> { Yield.yield(acc + x); acc + x });
        Yield.yield(s)
    });
    let l3FiberStr = intToStr(listFold(y1, 0, (a, x) -> a + x)) + "," + intToStr(listFold(y2, 0, (a, x) -> a + x));

    // L3-CPS (Choice multi-shot) inside listMap, map, foldl, forEach
    let cMap = runChoice(() -> map([1, 2], x -> if (Choice.flip()) x else -x));
    let cListMap = runChoice(() -> listMap([10, 20], x -> if (Choice.flip()) x else 0));
    let cFold = runChoice(() -> foldl([1, 2, 4], 0, (acc, x) -> if (Choice.flip()) acc + x else acc));
    let cSum = listFold(cFold, 0, (a, x) -> a + x);
    let cMapLen = listLen(cMap);
    let cListMapLen = listLen(cListMap);

    printLn(
        intToStr(l1Sum) + "|" + intToStr(l1Count) + "|"
        + l2Str + "|"
        + l3FiberStr + "|"
        + intToStr(cMapLen) + "," + intToStr(cListMapLen) + "," + intToStr(cSum)
    )
}
EOF
run_all_modes "t01_four_tiers_hofs" "$TMP_DIR/t01_four_tiers_hofs.sdr" "294|42|zero-map,hit-3,stop-20,2|30,85|4,4,28"

# 2. Effectful HOF mutating Vec via Emit handler (verifies fusion.sdr does NOT skip mutability analysis!)
cat > "$TMP_DIR/t02_fusion_eff_mut.sdr" << 'EOF'
use std.eff.{Emit, forEachEmit}
use std.vec.{Vec, vecNew, vecPush, vecSet, vecToList}
use std.control.{Foldable, foldl, forEach}
use std.str.intToStr

pub def sumWithEffMut(v: Vec Int): Int =
    forEachEmit(
        () -> foldl(vecToList(v), 0, (acc, x) -> { Emit.emit(x); acc + x }),
        _ -> vecSet(v, 1, 999)
    )

def main(): Void = {
    let v = vecNew();
    vecPush(v, 1);
    vecPush(v, 2);
    vecPush(v, 3);
    printLn(intToStr(sumWithEffMut(v)))
}
EOF
run_all_modes "t02_fusion_eff_mut" "$TMP_DIR/t02_fusion_eff_mut.sdr" "6"

# 3. std.generic.{withField, withCtor} & std.bench.measure with explicit `/ e`
cat > "$TMP_DIR/t03_generic_bench_eff.sdr" << 'EOF'
use std.eff.{State, runState, Fail, runFail}
use std.generic.{Unit, Prod, Sum, InL, InR, Field, Ctor, withField, withCtor}
use std.bench.{BenchConfig, measure}
use std.str.intToStr

concept EffBuild a {
    def effBuild(): a / {State Int, Fail String}
}
instance EffBuild Unit {
    def effBuild() = Unit
}
instance EffBuild Int {
    def effBuild() = {
        let v = State.get();
        State.put(v + 1);
        v
    }
}
instance (KnownLabel l, EffBuild a) => EffBuild (Field l a) {
    def effBuild() = withField((nm, wrap) -> {
        if (strLen(nm) == 0) Fail.fail("empty-field");
        wrap(effBuild())
    })
}
instance (KnownLabel l, EffBuild a) => EffBuild (Ctor l a) {
    def effBuild() = withCtor((nm, wrap) -> {
        if (strLen(nm) == 0) Fail.fail("empty-ctor");
        wrap(effBuild())
    })
}
instance (EffBuild a, EffBuild b) => EffBuild (Prod a b) {
    def effBuild() = {
        let a = effBuild();
        let b = effBuild();
        Prod(a, b)
    }
}
instance (EffBuild a, EffBuild b) => EffBuild (Sum a b) {
    def effBuild() = InL(effBuild())
}

data Pair { x: Int, y: Int } : EffBuild
data ChoiceTag { TagA(Int), TagB(Int) } : EffBuild

def main(): Void = {
    let (pr, st1) = runState(10, () -> runFail(() -> {
        let p: Pair = effBuild();
        let t: ChoiceTag = effBuild();
        let tv = match t { TagA(v) -> v, TagB(v) -> v };
        p.x * 100 + p.y * 10 + tv
    }));
    let pStr = match pr { Ok(v) -> intToStr(v), Err(e) -> e };
    let cfg = BenchConfig { warmupIters: 1, sampleIters: 3, rounds: 2 };
    let (bs, bCount) = runState(0, () -> measure("eff_bench", cfg, () -> State.put(State.get() + 1)));
    printLn(pStr + "|" + intToStr(st1) + "|" + intToStr(bCount) + "|" + intToStr(bs.rounds))
}
EOF
run_all_modes "t03_generic_bench_eff" "$TMP_DIR/t03_generic_bench_eff.sdr" "1122|13|7|2"

# 4. std.codec.Decoder & Functor/Applicative/Monad (`<$>`, `<*>`, `>>=`) pure pipeline zero-breakage regression
cat > "$TMP_DIR/t04_codec_decoder_pure.sdr" << 'EOF'
use std.codec.{
    Value, VInt, VStr, VObj, VArr, VNull,
    Decoder, run, succeed, int, str, list, req, opt, withDefault, at,
    (|>), (<$>), (<*>), (>>=)
}
use std.control.{Functor, Applicative, Monad, fmap, pure}
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.list.listLen
use std.str.intToStr

data User {
    name: String,
    age: Int,
    nick: Option String,
    role: String,
}

def userDecoder(): Decoder User =
    succeed((n: String) -> (a: Int) -> (nk: Option String) -> (r: String) -> User { name: n, age: a, nick: nk, role: r })
        |> req("name", str)
        |> req("age", int)
        |> opt("nick", str)
        |> withDefault("role", str, "member")

def pairDecoder(): Decoder Int =
    ((a: Int) -> (b: Int) -> a * 10 + b) <$> at("a", int) <*> at("b", int)

def monadDecoder(): Decoder Int =
    at("a", int) >>= (x -> fmap(at("b", int), y -> x + y))

def main(): Void = {
    let v1 = VObj([("name", VStr("ada")), ("age", VInt(36)), ("nick", VNull)]);
    let v2 = VObj([("a", VInt(4)), ("b", VInt(7))]);
    let s1 = match run(userDecoder(), v1) {
        Ok(u) -> u.name + ":" + intToStr(u.age) + ":" + u.role,
        Err(_) -> "err",
    };
    let s2 = match run(pairDecoder(), v2) { Ok(n) -> intToStr(n), Err(_) -> "err" };
    let s3 = match run(monadDecoder(), v2) { Ok(n) -> intToStr(n), Err(_) -> "err" };
    let s4 = match run(list(int), VArr([VInt(1), VInt(2), VInt(3)])) {
        Ok(xs) -> intToStr(listLen(xs)),
        Err(_) -> "err",
    };
    printLn(s1 + "|" + s2 + "|" + s3 + "|" + s4)
}
EOF
run_all_modes "t04_codec_decoder_pure" "$TMP_DIR/t04_codec_decoder_pure.sdr" "ada:36:member|47|11|3"

# 5. sys.ffi.withForeign across L1, L2, L3-Fiber, L3-CPS + sys.ffi.withStack across L1, L2 (abort stack-restore loop) + nested in runChoice
cat > "$TMP_DIR/t05_ffi_with_foreign_stack.sdr" << 'EOF'
use std.eff.{
    State, runState, evalState,
    Fail, runFail,
    Yield, collectYield, takeYield,
    Choice, runChoice
}
use sys.ffi.{foreignAlloc, withForeign, withStack, writeI64Le, readI64Le}
use std.list.{listFold, listLen}
use std.result.{Result, Ok, Err}
use std.str.intToStr

def main(): Void = {
    let fp = foreignAlloc(16);
    // withForeign + L1 (State)
    let (v1, st1) = runState(5, () -> withForeign(fp, p -> {
        writeI64Le(p, 0, State.get() * 10);
        State.put(State.get() + 2);
        readI64Le(p, 0) + State.get()
    }));

    // withForeign + L2 (Fail abort)
    let r2 = runFail(() -> withForeign(fp, p -> {
        writeI64Le(p, 8, 99);
        if (readI64Le(p, 8) == 99) Fail.fail("fp-abort");
        0
    }));
    let s2 = match r2 { Err(e) -> e, Ok(_) -> "ok" };

    // withForeign + L3-Fiber (Yield)
    let ys = collectYield(() -> withForeign(fp, p -> {
        writeI64Le(p, 0, 11);
        Yield.yield(readI64Le(p, 0));
        writeI64Le(p, 0, 22);
        Yield.yield(readI64Le(p, 0));
        ()
    }));
    let ySum = listFold(ys, 0, (a, x) -> a + x);

    // withForeign + L3-CPS (Choice multi-shot)
    let cs = runChoice(() -> withForeign(fp, p -> {
        writeI64Le(p, 0, 100);
        let delta = if (Choice.flip()) 1 else 2;
        let mult = if (Choice.flip()) 10 else 20;
        readI64Le(p, 0) + delta * mult
    }));
    let cSum = listFold(cs, 0, (a, x) -> a + x);

    // withStack + L1 (State)
    let (ws1, wst1) = runState(3, () -> withStack(16, p -> {
        writeI64Le(p, 0, State.get() + 7);
        State.put(State.get() + 1);
        readI64Le(p, 0)
    }));

    // withStack + L2 (Fail abort) in a 2000-iteration dynamic alloca loop (would blow stack if stackrestore didn't run on abort!)
    let aborts = cell 0;
    let i = cell 0;
    while (@i < 2000) {
        let dynSz = 4096 + (@i % 64);
        let rr = runFail(() -> withStack(dynSz, p -> {
            writeI64Le(p, 0, @i);
            if (readI64Le(p, 0) >= 0) Fail.fail("ab");
            0
        }));
        match rr { Err(_) -> aborts <- @aborts + 1, Ok(_) -> () };
        i <- @i + 1
    };

    // withStack with L1 callback nested INSIDE runChoice (allowed because withStack's own callback is strictly L1!)
    let nested = runChoice(() -> {
        let b = Choice.flip();
        evalState(if (b) 10 else 20, () -> withStack(16, p -> {
            writeI64Le(p, 0, State.get() + 5);
            readI64Le(p, 0)
        }))
    });
    let nestedSum = listFold(nested, 0, (a, x) -> a + x);

    printLn(
        intToStr(v1) + "," + intToStr(st1) + "|"
        + s2 + "|"
        + intToStr(ySum) + "|"
        + intToStr(listLen(cs)) + "," + intToStr(cSum) + "|"
        + intToStr(ws1) + "," + intToStr(wst1) + "|"
        + intToStr(@aborts) + "|"
        + intToStr(nestedSum)
    )
}
EOF
run_compiled_modes "t05_ffi_with_foreign_stack" "$TMP_DIR/t05_ffi_with_foreign_stack.sdr" "57,7|fp-abort|33|4,490|10,4|2000|40"
# Also run native binary under evacuating/poisoning STW GC stress!
out="$(SIDRA_GC_EVAC_ALWAYS=1 SIDRA_GC_POISON=1 "$TMP_DIR/t05_ffi_with_foreign_stack_o2$EXE_EXT")"
assert_eq "t05_ffi_gc_stress" "57,7|fp-abort|33|4,490|10,4|2000|40" "$out"

# 6. Negative fail-closed tests: withStack / withAlloca MUST reject L3-Fiber and L3-CPS across ALL targets
cat > "$TMP_DIR/t06a_withstack_reject_fiber.sdr" << 'EOF'
use std.eff.{Yield, takeYield}
use sys.ffi.withStack

def main(): Void = {
    let _ = takeYield(1, () -> withStack(16, _ -> { Yield.yield(1); () }));
    ()
}
EOF
expect_build_err_all_targets "t06a_withstack_reject_fiber" "$TMP_DIR/t06a_withstack_reject_fiber.sdr" "withAlloca / sys\.ffi\.withStack cannot run callbacks with Layer 3"

cat > "$TMP_DIR/t06b_withstack_reject_cps.sdr" << 'EOF'
use std.eff.{Choice, runChoice}
use sys.ffi.withStack

def main(): Void = {
    let _ = runChoice(() -> withStack(16, _ -> if (Choice.flip()) 1 else 2));
    ()
}
EOF
expect_build_err_all_targets "t06b_withstack_reject_cps" "$TMP_DIR/t06b_withstack_reject_cps.sdr" "withAlloca / sys\.ffi\.withStack cannot run callbacks with Layer 3"

cat > "$TMP_DIR/t06c_withstack_reject_poly_wrapper.sdr" << 'EOF'
use std.eff.{Choice, runChoice}
use sys.ffi.withStack

def runS(cb: ScopedPtr -> Int / e): Int / e = withStack(16, cb)

def main(): Void = {
    let _ = runChoice(() -> runS(_ -> if (Choice.flip()) 10 else 20));
    ()
}
EOF
expect_build_err_all_targets "t06c_withstack_reject_poly_wrapper" "$TMP_DIR/t06c_withstack_reject_poly_wrapper.sdr" "withAlloca / sys\.ffi\.withStack cannot run callbacks with Layer 3"

# Shadowing invariant (#3): user-defined `withAlloca` is NOT rejected as builtin
cat > "$TMP_DIR/t06d_shadow_withalloca.sdr" << 'EOF'
use std.eff.{Choice, runChoice}
use std.list.listFold
use std.str.intToStr

def withAlloca(n: Int, cb: Int -> Int / e): Int / e = cb(n)

def main(): Void = {
    let xs = runChoice(() -> withAlloca(10, x -> if (Choice.flip()) x + 1 else x + 2));
    printLn(intToStr(listFold(xs, 0, (a, b) -> a + b)))
}
EOF
run_all_modes "t06d_shadow_withalloca" "$TMP_DIR/t06d_shadow_withalloca.sdr" "23"

# 7. Send & sys.ffi.fnPtrTyped fail-closed boundaries (plus pure instantiation of `/ e` trampoline)
cat > "$TMP_DIR/t07a_send_reject_eff_hof.sdr" << 'EOF'
use std.eff.{State, evalState}
use std.conc.{spawn, await}
use std.control.map

def main(): Void = {
    let _ = evalState(0, () -> {
        let t = spawn(() -> map([1, 2], x -> { State.put(State.get() + x); x }));
        await(t)
    });
    ()
}
EOF
expect_check_err "t07a_send_reject_eff_hof" "$TMP_DIR/t07a_send_reject_eff_hof.sdr" "error\[effect\]"

cat > "$TMP_DIR/t07b_fnptr_reject_eff.sdr" << 'EOF'
use std.eff.State
use sys.ffi.fnPtrTyped
use std.control.foldl

def badCb(x: Int): Int / State Int = foldl([x, 1], 0, (a, b) -> { State.put(a + b); State.get() })

def main(): Void = {
    let _ = fnPtrTyped(badCb);
    ()
}
EOF
expect_check_err "t07b_fnptr_reject_eff" "$TMP_DIR/t07b_fnptr_reject_eff.sdr" "error\[effect\]"

cat > "$TMP_DIR/t07c_fnptr_accept_pure_poly_hof.sdr" << 'EOF'
use sys.ffi.{fnPtrTyped, fnPtrRaw}
use std.control.{Foldable, foldl, map}
use std.str.intToStr

def pureCb(x: Int): Int = foldl(map([x, x + 1], y -> y * 2), 0, (a, b) -> a + b)

def main(): Void = {
    let fp = fnPtrTyped(pureCb);
    let _ = fnPtrRaw(fp);
    printLn(intToStr(pureCb(3)))
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t07c_fnptr_accept_pure_poly_hof.sdr" -o "$TMP_DIR/t07c$EXE_EXT"
assert_eq "t07c_fnptr_pure_poly_hof" "14" "$("$TMP_DIR/t07c$EXE_EXT")"

# 8. Resource `defer` hardening: sys.poll.withPoller deterministic close on L2 abort & L3 discontinue, std.bytes.bytesWithPtr, sys.fs.withMmap
cat > "$TMP_DIR/t08_defer_resources.sdr" << 'EOF'
use std.eff.{Fail, runFail, Yield, takeYield, Choice, runChoice}
use sys.poll.{Poller, withPoller, pollEventsNew, pollWait, NonBlocking}
use sys.io.{IoError, IoClosed}
use std.bytes.{bytesFromString, bytesWithPtr}
use sys.ffi.{byteAt}
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.list.{listFold, listLen}
use std.str.intToStr

def main(): Void = {
    // 1. withPoller L2 abort: verify `defer pollerClose(p)` ran (subsequent pollWait returns Err(IoClosed))
    let leakedPoller: Cell (Option Poller) = cell None;
    let rAbort = runFail(() -> withPoller(p -> {
        leakedPoller <- Some(p);
        Fail.fail("abort-poller")
    }));
    let abortTag = match rAbort { Err(s) -> s, Ok(_) -> "ok" };
    let evs = pollEventsNew(4);
    let closedAfterAbort = match @leakedPoller {
        Some(p) -> match pollWait(p, evs, NonBlocking) {
            Err(IoClosed) -> "closed",
            _ -> "still-open",
        },
        None -> "missing",
    };

    // 2. withPoller L3-Fiber discontinue (takeYield(1) drops continuation after 1st yield)
    let discPoller: Cell (Option Poller) = cell None;
    let ys = takeYield(1, () -> {
        let _ = withPoller(p -> {
            discPoller <- Some(p);
            Yield.yield(7);
            Yield.yield(8);
            Ok(())
        });
        ()
    });
    let closedAfterDisc = match @discPoller {
        Some(p) -> match pollWait(p, evs, NonBlocking) {
            Err(IoClosed) -> "closed",
            _ -> "still-open",
        },
        None -> "missing",
    };

    // 3. Repeated withPoller L2 aborts (200 iterations — would leak fds without defer)
    let loopCount = cell 0;
    let i = cell 0;
    while (@i < 200) {
        let rr = runFail(() -> withPoller(_ -> Fail.fail("loop-abort")));
        match rr { Err(_) -> loopCount <- @loopCount + 1, Ok(_) -> () };
        i <- @i + 1
    };

    // 4. bytesWithPtr across L2 abort, L3-Fiber, and L3-CPS multi-shot
    let b = bytesFromString("ABCD");
    let bAbort = runFail(() -> bytesWithPtr(b, (p, n) -> {
        if (n == 4 && byteAt(p, 0) == 65) Fail.fail("bytes-ab");
        0
    }));
    let bFiber = takeYield(2, () -> bytesWithPtr(b, (p, _) -> {
        Yield.yield(byteAt(p, 0));
        Yield.yield(byteAt(p, 1));
        Yield.yield(byteAt(p, 2));
        ()
    }));
    let bChoice = runChoice(() -> bytesWithPtr(b, (p, _) ->
        if (Choice.flip()) byteAt(p, 2) else byteAt(p, 3)
    ));

    printLn(
        abortTag + ":" + closedAfterAbort + "|"
        + intToStr(listLen(ys)) + ":" + closedAfterDisc + "|"
        + intToStr(@loopCount) + "|"
        + (match bAbort { Err(s) -> s, Ok(_) -> "ok" }) + "|"
        + intToStr(listFold(bFiber, 0, (a, x) -> a + x)) + "|"
        + intToStr(listFold(bChoice, 0, (a, x) -> a + x))
    )
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t08_defer_resources.sdr" -o "$TMP_DIR/t08_o2$EXE_EXT"
assert_eq "t08_defer_resources_o2" "abort-poller:closed|1:closed|200|bytes-ab|131|135" "$("$TMP_DIR/t08_o2$EXE_EXT")"
out="$(SIDRA_GC_EVAC_ALWAYS=1 SIDRA_GC_POISON=1 "$TMP_DIR/t08_o2$EXE_EXT")"
assert_eq "t08_defer_resources_gc_stress" "abort-poller:closed|1:closed|200|bytes-ab|131|135" "$out"

# 9. Zero-overhead `e = {}` LLVM IR check (no effect evidence/res/cps/fiber artifacts on pure HOFs)
cat > "$TMP_DIR/t09_pure_zero_overhead.sdr" << 'EOF'
use std.list.{listLen, listMap, listFold}
use std.control.{Foldable, Mappable, foldl, forEach, map}
use std.vec.{Vec, vecNew, vecPush}
use std.str.intToStr

pub def pureListMap(xs: List Int): List Int = listMap(xs, x -> x * 2 + 1)
pub def pureFoldl(xs: List Int): Int = foldl(xs, 0, (a, x) -> a + x)
pub def pureForEach(xs: List Int): Int = { let s = cell 0; forEach(xs, x -> s <- @s + x); @s }
pub def pureMapList(xs: List Int): List Int = map(xs, x -> x + 3)
pub def pureMapVec(v: Vec Int): Vec Int = map(v, x -> x * 3)

def main(): Void = {
    let xs = [1, 2, 3, 4];
    let ys = pureListMap(xs);
    let zs = pureMapList(ys);
    let v = vecNew();
    vecPush(v, 5);
    vecPush(v, 6);
    let v2 = pureMapVec(v);
    printLn(intToStr(pureFoldl(zs) + pureForEach(zs) + foldl(v2, 0, (a, x) -> a + x)))
}
EOF
"$ABS_SIDRA_BIN" -O2 --no-project --no-cache -e "$TMP_DIR/t09_pure_zero_overhead.sdr" -o "$TMP_DIR/t09_pure.ll"
python3 - "$TMP_DIR/t09_pure.ll" << 'PYEOF'
import sys
lines = open(sys.argv[1]).read().splitlines()
non_decl = "\n".join(ln for ln in lines if not ln.startswith("declare "))
for forbidden in ("$EffRec", "$EffRes", "$EffCpsStep", "$ev$", "@sdr_eff_run", "@sdr_eff_suspend"):
    assert forbidden not in non_decl, f"unexpected effect artifact '{forbidden}' in pure e={{}} LLVM IR"
print("PASS [t09_pure_zero_overhead_ir]: zero effect evidence/runtime artifacts in pure e={} LLVM IR")
PYEOF
PASS=$((PASS + 1))

# 10. Compiler Invariants: Declaration/Instance Order Independence + Multi-Module `.sdri` Cache (`SIDRA_JOBS=1` vs `4`)
mkdir -p "$TMP_DIR/t10_proj_a/src" "$TMP_DIR/t10_proj_b/src" "$TMP_DIR/t10_cache_1" "$TMP_DIR/t10_cache_4"
cat > "$TMP_DIR/t10_proj_a/sidra.toml" << 'EOF'
name = "t10_eff_poly"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TMP_DIR/t10_proj_a/src/boxes.sdr" << 'EOF'
use std.control.{Mappable, Foldable, map, foldl}

pub data BoxA a { BoxA(a) }
pub data BoxB a { BoxB(a, a) }

instance Mappable BoxA {
    def map(b, g) = match b { BoxA(x) -> BoxA(g(x)) }
}
instance Foldable BoxA {
    def foldl(b, init, step) = match b { BoxA(x) -> step(init, x) }
}
instance Mappable BoxB {
    def map(b, g) = match b { BoxB(x, y) -> { let a = g(x); let c = g(y); BoxB(a, c) } }
}
instance Foldable BoxB {
    def foldl(b, init, step) = match b { BoxB(x, y) -> step(step(init, x), y) }
}
EOF
cat > "$TMP_DIR/t10_proj_a/src/main.sdr" << 'EOF'
use std.eff.{State, runState, Choice, runChoice}
use std.control.{Mappable, Foldable, map, foldl, forEach}
use std.list.listFold
use std.str.intToStr
use boxes.{BoxA, BoxB}

def main(): Void = {
    let (s1, st) = runState(0, () -> {
        let a = map(BoxA(5), x -> { State.put(State.get() + 1); x * 2 });
        let b = map(BoxB(3, 4), x -> { State.put(State.get() + 1); x + 10 });
        foldl(a, 0, (acc, x) -> acc + x) + foldl(b, 0, (acc, x) -> acc + x)
    });
    let cs = runChoice(() -> {
        let b = map(BoxB(1, 2), x -> if (Choice.flip()) x else -x);
        foldl(b, 0, (acc, x) -> acc + x)
    });
    printLn(intToStr(s1) + "|" + intToStr(st) + "|" + intToStr(listFold(cs, 0, (a, x) -> a + x)))
}
EOF
# Swap instance declaration order in proj_b
cp "$TMP_DIR/t10_proj_a/sidra.toml" "$TMP_DIR/t10_proj_b/sidra.toml"
cp "$TMP_DIR/t10_proj_a/src/main.sdr" "$TMP_DIR/t10_proj_b/src/main.sdr"
cat > "$TMP_DIR/t10_proj_b/src/boxes.sdr" << 'EOF'
use std.control.{Mappable, Foldable, map, foldl}

pub data BoxB a { BoxB(a, a) }
pub data BoxA a { BoxA(a) }

instance Foldable BoxB {
    def foldl(b, init, step) = match b { BoxB(x, y) -> step(step(init, x), y) }
}
instance Mappable BoxB {
    def map(b, g) = match b { BoxB(x, y) -> { let a = g(x); let c = g(y); BoxB(a, c) } }
}
instance Foldable BoxA {
    def foldl(b, init, step) = match b { BoxA(x) -> step(init, x) }
}
instance Mappable BoxA {
    def map(b, g) = match b { BoxA(x) -> BoxA(g(x)) }
}
EOF

(cd "$TMP_DIR/t10_proj_a" && SIDRA_JOBS=1 SIDRA_CACHE_DIR="$TMP_DIR/t10_cache_1" "$ABS_SIDRA_BIN" check)
(cd "$TMP_DIR/t10_proj_a" && SIDRA_JOBS=1 SIDRA_CACHE_DIR="$TMP_DIR/t10_cache_1" "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/t10_a_j1$EXE_EXT")
(cd "$TMP_DIR/t10_proj_a" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$TMP_DIR/t10_cache_4" "$ABS_SIDRA_BIN" check)
(cd "$TMP_DIR/t10_proj_a" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$TMP_DIR/t10_cache_4" "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/t10_a_j4$EXE_EXT")
# Warm .sdri cache check & build
(cd "$TMP_DIR/t10_proj_a" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$TMP_DIR/t10_cache_4" "$ABS_SIDRA_BIN" check)
(cd "$TMP_DIR/t10_proj_b" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$TMP_DIR/t10_cache_4" "$ABS_SIDRA_BIN" build --runtime "$ABS_RUNTIME" -O2 -o "$TMP_DIR/t10_b$EXE_EXT")
assert_eq "t10_jobs1" "37|3|0" "$("$TMP_DIR/t10_a_j1$EXE_EXT")"
assert_eq "t10_jobs4" "37|3|0" "$("$TMP_DIR/t10_a_j4$EXE_EXT")"
assert_eq "t10_order_indep" "37|3|0" "$("$TMP_DIR/t10_b$EXE_EXT")"

# 11. Invariant #2 (Diamond DAG / e chain) & Invariant #5 (verified def HOF callers pass sidra verify)
cat > "$TMP_DIR/t11_dag_and_verify.sdr" << 'EOF'
use std.list.{listLen, listMap, listFold}
use std.option.{Option, Some, None, isSome, mapOption}
use std.result.{Result, Ok, Err, isOk, mapResult}
use std.control.{(|>)}
use std.str.intToStr

pub verified def pipeCheck(x: Int): Int
    requires x >= 0 && x < 1000
= x |> (v -> v * 2)

pub verified def optCheck(x: Int): Bool =
    isSome(mapOption(Some(x), v -> v + 1))

pub verified def resCheck(x: Int): Bool =
    isOk(mapResult(Ok(x), v -> v + 2))

pub verified def listCheck(xs: List Int): Int
    ensures r -> r >= 0
= {
    let ys = listMap(xs, v -> v + 1);
    listLen(ys)
}

def dagStep(x: Int, f: Int -> Int / e): Int / e = f(x) + f(x)
def dag1(x: Int, f: Int -> Int / e): Int / e = dagStep(x, y -> f(y) + 1)
def dag2(x: Int, f: Int -> Int / e): Int / e = dag1(x, y -> dag1(y, f))
def dag3(x: Int, f: Int -> Int / e): Int / e = dag2(x, y -> dag2(y, f))

def main(): Void = {
    let a = pipeCheck(5) + (if (optCheck(5)) 1 else 0) + (if (resCheck(5)) 1 else 0) + listCheck([1, 2, 3]);
    let b = dag3(1, x -> x);
    let c = listFold(listMap([1, 2, 3], x -> x + 1), 0, (acc, x) -> acc + x);
    printLn(intToStr(a) + "|" + intToStr(b) + "|" + intToStr(c))
}
EOF
if command -v z3 >/dev/null 2>&1 && [ "${SIDRA_SKIP_VERIFY:-0}" != "1" ]; then
    "$ABS_SIDRA_BIN" verify --no-project --no-cache "$TMP_DIR/t11_dag_and_verify.sdr"
    PASS=$((PASS + 1))
fi
run_all_modes "t11_dag_and_verify" "$TMP_DIR/t11_dag_and_verify.sdr" "15|46|9"

# 12. Multi-shot CPS (Choice.flip) isolation across persistent List & Option HOFs + live-Vec & Functor migration (4-backend parity)
cat > "$TMP_DIR/t12_multishot_collections.sdr" << 'EOF'
use std.eff.{Choice, runChoice}
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.list.{listFold, listMap}
use std.vec.{Vec, vecNew, vecPush, vecSet}
use std.control.{
    Functor, fmap, Mappable, map, Filterable, filter,
    Foldable, foldl, tryFoldl, forEach, any, all, findMap, tryForEach, tryMap
}
use std.str.intToStr

def joinInts(xs: List Int): String =
    listFold(xs, "", (s, n) -> if (strLen(s) == 0) intToStr(n) else s + "," + intToStr(n))

def joinBools(xs: List Bool): String =
    listFold(xs, "", (s, b) -> s + (if (b) "T" else "F"))

def packList(xs: List Int): Int = listFold(xs, 0, (a, x) -> a * 10 + x)
def packVec(v: Vec Int): Int = foldl(v, 0, (a, x) -> a * 10 + x)

data PureBox a { PureBox(a) }
instance Functor PureBox {
    def fmap(b, g) = match b { PureBox(x) -> PureBox(g(x)) }
}
def (Functor f) => incFunctor(fa: f Int): f Int = fmap(fa, x -> x + 1)

def main(): Void = {
    // Persistent List & Option multi-shot isolation across Mappable/Filterable/Foldable
    let xs2 = [1, 2];
    let rListMap = joinInts(listMap(runChoice(() -> map(xs2, x -> if (Choice.flip()) x else x + 4)), packList));
    let rListFilt = joinInts(listMap(runChoice(() -> filter(xs2, _ -> Choice.flip())), packList));
    let rOptMap = joinInts(listMap(runChoice(() -> map(Some(1), x -> if (Choice.flip()) x else x + 4)), o -> match o { Some(v) -> v, None -> 0 }));
    let rOptFilt = joinInts(listMap(runChoice(() -> filter(Some(7), _ -> Choice.flip())), o -> match o { Some(v) -> v, None -> 0 }));

    let rFoldL = joinInts(runChoice(() -> foldl(xs2, 0, (a, x) -> a * 10 + (if (Choice.flip()) x else x + 4))));
    let rFoldO = joinInts(runChoice(() -> foldl(Some(2), 1, (a, x) -> a * 10 + (if (Choice.flip()) x else x + 4))));
    let rTryL = joinInts(runChoice(() -> match tryFoldl(xs2, 0, (a, x) -> if (Choice.flip()) Ok(a * 10 + x) else Err(x)) {
        Ok(z) -> z,
        Err(e) -> 90 + e,
    }));
    let rEachL = joinInts(runChoice(() -> { forEach(xs2, _ -> { let _ = Choice.flip(); () }); 1 }));
    let rAnyL = joinBools(runChoice(() -> any(xs2, _ -> Choice.flip())));
    let rAllL = joinBools(runChoice(() -> all(xs2, _ -> Choice.flip())));
    let rFindL = joinInts(runChoice(() -> match findMap(xs2, x -> if (Choice.flip()) Some(x) else None) {
        Some(z) -> z,
        None -> 0,
    }));
    let rTfeL = joinInts(runChoice(() -> match tryForEach(xs2, x -> if (Choice.flip()) Ok(()) else Err(x)) {
        Ok(_) -> 0,
        Err(e) -> e,
    }));
    let rTmL = joinInts(runChoice(() -> match tryMap(xs2, x -> if (Choice.flip()) Ok(x) else Err(x)) {
        Ok(xs) -> packList(xs),
        Err(e) -> 80 + e,
    }));

    // Live Vec upcoming-index read semantics preserved (pure/L1/L2)
    let vLive = vecNew(); vecPush(vLive, 1); vecPush(vLive, 2);
    let liveMapped = map(vLive, x -> { if (x == 1) vecSet(vLive, 1, 9); x });
    let rLive = packVec(liveMapped);

    // Functor-only pure migration check (`fmap` works on `Functor`-only type without `Mappable`)
    let rPureBox = match incFunctor(PureBox(41)) { PureBox(n) -> n };

    printLn(
        rListMap + "|" + rListFilt + "|" + rOptMap + "|" + rOptFilt
        + "|" + rFoldL + "|" + rFoldO + "|" + rTryL + "|" + rEachL
        + "|" + rAnyL + "|" + rAllL + "|" + rFindL + "|" + rTfeL + "|" + rTmL
        + "|" + intToStr(rLive) + "|" + intToStr(rPureBox)
    )
}
EOF
EXPECTED_T12="12,16,52,56|12,1,2,0|1,5|7,0|12,16,52,56|12,16|12,92,91|1,1,1,1|TTF|TFF|1,2,0|0,2,1|12,82,81|19|42"
run_all_modes "t12_multishot_collections" "$TMP_DIR/t12_multishot_collections.sdr" "$EXPECTED_T12"

# 13. Constant-stack O(1) deep traversals across Pure, L2 (runFail), and L3-Fiber (Yield)
# (3,000 items across all 7 modes incl. eval + 100,000 items on Native --dev with 1 MiB stack and -O2)
cat > "$TMP_DIR/t13_deep_const_stack_eval.sdr" << 'EOF'
use std.control.{Foldable, foldl, tryFoldl, forEach, any, all, findMap, tryForEach, tryMap}
use std.eff.{Fail, runFail, Yield, collectYield}
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.list.listLen
use std.vec.{Vec, vecWithCap, vecPush}
use std.str.intToStr

data HoldAcc { HoldAcc(Int) }

def makeVec(n: Int, v: Int): Vec Int = {
    let out = vecWithCap(n);
    let i = cell 0;
    while (@i < n) { vecPush(out, v); i <- @i + 1 };
    out
}

def (Foldable f) => l2AllConsumers(xs: f Int, n: Int): Int = {
    let r1 = match runFail(() -> foldl(xs, 0, (s, x) -> if (x == 0) Fail.fail(1) else s + x)) { Ok(v) -> v, Err(e) -> -e };
    let r2 = match runFail(() -> match tryFoldl(xs, 0, (s, x) -> if (x == 0) Fail.fail(1) else Ok(s + x)) { Ok(v) -> v, Err(e) -> -e }) { Ok(v) -> v, Err(e) -> -e };
    let r3 = match runFail(() -> { let c = cell 0; forEach(xs, x -> if (x == 0) Fail.fail(1) else c <- @c + x); @c }) { Ok(v) -> v, Err(e) -> -e };
    let r4 = match runFail(() -> if (any(xs, x -> if (x == 0) Fail.fail(1) else false)) 0 else n) { Ok(v) -> v, Err(e) -> -e };
    let r5 = match runFail(() -> if (all(xs, x -> if (x == 0) Fail.fail(1) else true)) n else 0) { Ok(v) -> v, Err(e) -> -e };
    let r6 = match runFail(() -> match findMap(xs, x -> if (x == 0) Fail.fail(1) else None) { Some(v) -> v, None -> n }) { Ok(v) -> v, Err(e) -> -e };
    let r7 = match runFail(() -> match tryForEach(xs, x -> if (x == 0) Fail.fail(1) else Ok(())) { Ok(_) -> n, Err(e) -> -e }) { Ok(v) -> v, Err(e) -> -e };
    let r8 = match runFail(() -> match tryMap(xs, x -> if (x == 0) Fail.fail(1) else Ok(x)) { Ok(ys) -> listLen(ys), Err(e) -> -e }) { Ok(v) -> v, Err(e) -> -e };
    r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8
}

def main(): Void = {
    let n = 3000;
    let ma = arrayNew(n, 1);
    let ia = arrayFreeze(arrayNew(n, 1));
    let v = makeVec(n, 1);
    let maZero = arrayNew(n, 0);
    let maLastZero = arrayNew(n, 1);
    arraySet(maLastZero, n - 1, 0);

    // Pure deep tryFoldl/tryForEach/tryMap + non-nullary HoldAcc foldl
    let rPureMa = match tryFoldl(ma, 0, (s, x) -> if (x == 0) Err(1) else Ok(s + x)) { Ok(s) -> s, Err(e) -> e };
    let rPureIa = match tryFoldl(ia, 0, (s, x) -> if (x == 0) Err(1) else Ok(s + x)) { Ok(s) -> s, Err(e) -> e };
    let rPureV = match tryFoldl(v, 0, (s, x) -> if (x == 0) Err(1) else Ok(s + x)) { Ok(s) -> s, Err(e) -> e };
    let rEarly = match tryFoldl(maZero, 0, (s, x) -> if (x == 0) Err(7) else Ok(s + x)) { Ok(s) -> s, Err(e) -> e };
    let rAccV = match foldl(v, HoldAcc(0), (s, x) -> match s { HoldAcc(k) -> HoldAcc(k + x) }) { HoldAcc(k) -> k };

    // L2 runFail across all 8 Foldable consumers on MutArray, ImmArray, Vec + first/last abort
    let rL2Ma = l2AllConsumers(ma, n);
    let rL2Ia = l2AllConsumers(ia, n);
    let rL2V = l2AllConsumers(v, n);
    let rL2First = match runFail(() -> foldl(maZero, 0, (s, x) -> if (x == 0) Fail.fail(11) else s + x)) { Ok(k) -> k, Err(e) -> e };
    let rL2Last = match runFail(() -> foldl(maLastZero, 0, (s, x) -> if (x == 0) Fail.fail(22) else s + x)) { Ok(k) -> k, Err(e) -> e };

    // L3-Fiber Yield delayed to final item across 3,000 items
    let fibSum = cell 0;
    let ys = collectYield(() -> {
        fibSum <- foldl(ma, 0, (s, x) -> { let next = s + x; if (next == n) Yield.yield(next); next });
        ()
    });

    printLn(
        intToStr(rPureMa) + "|" + intToStr(rPureIa) + "|" + intToStr(rPureV)
        + "|" + intToStr(rEarly) + "|" + intToStr(rAccV)
        + "|" + intToStr(rL2Ma) + "|" + intToStr(rL2Ia) + "|" + intToStr(rL2V)
        + "|" + intToStr(rL2First) + "|" + intToStr(rL2Last)
        + "|" + intToStr(listLen(ys)) + ":" + intToStr(@fibSum)
    )
}
EOF
run_all_modes "t13_deep_const_stack_3k" "$TMP_DIR/t13_deep_const_stack_eval.sdr" "3000|3000|3000|7|3000|24000|24000|24000|11|22|1:3000"

cat > "$TMP_DIR/t13_deep_const_stack_100k.sdr" << 'EOF'
use std.control.{Foldable, foldl, tryFoldl, forEach, any, all, findMap, tryForEach}
use std.eff.{Fail, runFail}
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.vec.{Vec, vecWithCap, vecPush}
use std.str.intToStr

data HoldAcc { HoldAcc(Int) }

def makeVec(n: Int, v: Int): Vec Int = {
    let out = vecWithCap(n);
    let i = cell 0;
    while (@i < n) { vecPush(out, v); i <- @i + 1 };
    out
}

def (Foldable f) => l2Seven(xs: f Int, n: Int): Int = {
    let r1 = match runFail(() -> foldl(xs, 0, (s, x) -> if (x == 0) Fail.fail(1) else s + x)) { Ok(v) -> v, Err(e) -> -e };
    let r2 = match runFail(() -> match tryFoldl(xs, 0, (s, x) -> if (x == 0) Fail.fail(1) else Ok(s + x)) { Ok(v) -> v, Err(e) -> -e }) { Ok(v) -> v, Err(e) -> -e };
    let r3 = match runFail(() -> { let c = cell 0; forEach(xs, x -> if (x == 0) Fail.fail(1) else c <- @c + x); @c }) { Ok(v) -> v, Err(e) -> -e };
    let r4 = match runFail(() -> if (any(xs, x -> if (x == 0) Fail.fail(1) else false)) 0 else n) { Ok(v) -> v, Err(e) -> -e };
    let r5 = match runFail(() -> if (all(xs, x -> if (x == 0) Fail.fail(1) else true)) n else 0) { Ok(v) -> v, Err(e) -> -e };
    let r6 = match runFail(() -> match findMap(xs, x -> if (x == 0) Fail.fail(1) else None) { Some(v) -> v, None -> n }) { Ok(v) -> v, Err(e) -> -e };
    let r7 = match runFail(() -> match tryForEach(xs, x -> if (x == 0) Fail.fail(1) else Ok(())) { Ok(_) -> n, Err(e) -> -e }) { Ok(v) -> v, Err(e) -> -e };
    r1 + r2 + r3 + r4 + r5 + r6 + r7
}

def main(): Void = {
    let n = 100000;
    let ma = arrayNew(n, 1);
    let ia = arrayFreeze(arrayNew(n, 1));
    let v = makeVec(n, 1);
    let rPure = match tryFoldl(ma, 0, (s, x) -> if (x == 0) Err(1) else Ok(s + x)) { Ok(s) -> s, Err(e) -> e };
    let rAcc = match foldl(v, HoldAcc(0), (s, x) -> match s { HoldAcc(k) -> HoldAcc(k + x) }) { HoldAcc(k) -> k };
    let rL2Ma = l2Seven(ma, n);
    let rL2Ia = l2Seven(ia, n);
    let rL2V = l2Seven(v, n);
    printLn(intToStr(rPure) + "|" + intToStr(rAcc) + "|" + intToStr(rL2Ma) + "|" + intToStr(rL2Ia) + "|" + intToStr(rL2V))
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" --dev "$TMP_DIR/t13_deep_const_stack_100k.sdr" -o "$TMP_DIR/t13_100k_dev$EXE_EXT"
OUT_100K_DEV="$( (ulimit -s 1024 2>/dev/null || true; "$TMP_DIR/t13_100k_dev$EXE_EXT") )"
assert_eq "t13_deep_100k_native_dev" "100000|100000|700000|700000|700000" "$OUT_100K_DEV"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t13_deep_const_stack_100k.sdr" -o "$TMP_DIR/t13_100k_o2$EXE_EXT"
assert_eq "t13_deep_100k_native_o2" "100000|100000|700000|700000|700000" "$("$TMP_DIR/t13_100k_o2$EXE_EXT")"

# 14. S1 Direct-Style Slimming Regressions:
#     (a) warning[deprecated] on legacy combinators & monadic operators, while user-defined shadows stay silent
#     (b) Removed zero-usage APIs (`std.result.unwrapResultOr`, `std.result.andThenResult`) rejected
#     (c) Prelude constraint-only `(Mappable f) => ...` works without explicit `use std.control`
cat > "$TMP_DIR/t14a_dep_warnings.sdr" << 'EOF'
use std.option.{Option, Some, None, unwrapOr, andThenOption}
use std.result.{Result, Ok, Err}
use std.control.{Foldable, Monad, Applicative, pure, tryFoldl, tryForEach, tryMap, (>>=), (<$>), (<*>), (>>) as seqM}

def main(): Void = {
    let a = unwrapOr(Some(1), 0);
    let b = andThenOption(Some(a), x -> Some(x + 1));
    let _ = tryFoldl([1, 2], 0, (s, x) -> Ok(s + x));
    let _ = tryForEach([1, 2], _ -> Ok(()));
    let _ = tryMap([1, 2], x -> Ok(x));
    let _ = b >>= (x -> pure(x + 1));
    let _ = ((x: Int) -> x + 1) <$> Some(2);
    let _ = pure((x: Int) -> x + 1) <*> Some(2);
    let _ = seqM(Some(1), Some(2));
    ()
}
EOF
dep_out="$("$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/t14a_dep_warnings.sdr" 2>&1)"
for sym in \
    "'std.option.unwrapOr' is deprecated" \
    "'std.option.andThenOption' is deprecated" \
    "'std.control.tryFoldl' is deprecated" \
    "'std.control.tryForEach' is deprecated" \
    "'std.control.tryMap' is deprecated" \
    "'std.control.(>>=)' is deprecated" \
    "'std.control.(<\$>)' is deprecated" \
    "'std.control.(<*>)' is deprecated" \
    "'std.control.(>>)' is deprecated"
do
    if ! printf '%s\n' "$dep_out" | grep -Fq "$sym"; then
        echo "FAIL [t14a_dep_warnings]: missing deprecation warning '$sym' in:\n$dep_out" >&2
        exit 1
    fi
done
echo "PASS [t14a_dep_warnings]"
PASS=$((PASS + 1))

cat > "$TMP_DIR/t14b_user_shadow_no_warn.sdr" << 'EOF'
def unwrapOr(x: Int, y: Int): Int = x + y
def tryForEach(x: Int): Int = x * 2
def main(): Void = {
    let _ = unwrapOr(1, tryForEach(2));
    ()
}
EOF
shadow_out="$("$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/t14b_user_shadow_no_warn.sdr" 2>&1)"
if printf '%s\n' "$shadow_out" | grep -q "warning\[deprecated\]"; then
    echo "FAIL [t14b_user_shadow_no_warn]: unexpected deprecation warning for user shadow:\n$shadow_out" >&2
    exit 1
fi
echo "PASS [t14b_user_shadow_no_warn]"
PASS=$((PASS + 1))

cat > "$TMP_DIR/t14c_removed_unwrap_res_or.sdr" << 'EOF'
use std.result.unwrapResultOr
def main(): Void = ()
EOF
expect_check_err "t14c_removed_unwrap_res_or" "$TMP_DIR/t14c_removed_unwrap_res_or.sdr" "not found in module 'std\.result'"

cat > "$TMP_DIR/t14d_removed_and_then_res.sdr" << 'EOF'
use std.result.andThenResult
def main(): Void = ()
EOF
expect_check_err "t14d_removed_and_then_res" "$TMP_DIR/t14d_removed_and_then_res.sdr" "not found in module 'std\.result'"

cat > "$TMP_DIR/t14e_prelude_mappable_constraint.sdr" << 'EOF'
use std.str.intToStr
def (Mappable f) => bumpAll(xs: f Int): f Int = map(xs, x -> x + 1)
def main(): Void = {
    let ys = bumpAll([10, 20, 30]);
    printLn(intToStr(foldl(ys, 0, (a, b) -> a + b)))
}
EOF
run_all_modes "t14e_prelude_mappable_constraint" "$TMP_DIR/t14e_prelude_mappable_constraint.sdr" "63"

echo "PASS [stdlib_hof_effect_poly]: all $PASS checks passed!"

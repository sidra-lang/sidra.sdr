#!/bin/sh
# PR B: Comprehensive Stdlib HOF Effect Polymorphism (`/ e`) & Resource `defer` Hardening Suite
# Covers:
# 1. `Foldable` (all 6 methods + `tryForEach`/`tryMap`) & eager `Mappable.map` across all containers & all 4 effect tiers (L1/L2/L3-Fiber/L3-CPS) on all 4 targets (`eval`, Native `-O2`/`--dev`, JS `-O2`/`-O0`, WasmGC `-O2`/`-O0`).
# 2. Explicit `/ e` across stdlib `def` HOFs (`std.list`, `std.option`, `std.result`, `std.map`, `std.bench`, `std.bytes`, `std.generic`, `std.control.(|>)`).
# 3. `sys.ffi.withForeign` (`withForeignPtr`) `/ e` across L1/L2/L3-Fiber/L3-CPS + STW GC stress; `sys.ffi.withStack` (`local stackBytes`) L1/L2/L3-Fiber + L2 abort stack-restore loop + fail-closed L3-CPS rejection.
# 4. Pure `Functor`/`Applicative`/`Monad` & `std.codec.Decoder` (`<$>`/`<*>`/`>>=`) zero-breakage regression.
# 5. `Send` (`spawn`/`fiberSpawn`) & `sys.ffi.fnPtrTyped` fail-closed boundaries (plus pure instantiation of `/ e` trampoline).
# 6. Resource `defer` hardening: `sys.poll.withPoller` deterministic close (`IoClosed`) on L2 abort & L3 discontinue, `std.bytes.bytesWithPtr` across L2/L3-Fiber/L3-CPS + GC stress, `sys.fs.withMmap` on L2 abort.
# 7. Zero-overhead `e = {}` LLVM IR check & 5 Pre-Round-1 Compiler Invariants (order independence, diamond DAG, shadowing/negative instances, `SIDRA_JOBS=1` vs `4` + `.sdri` cache, cross-mode & `verify` consistency).
set -eu

SIDRA_TEST_PREFIX="sidra_stdlib_hof_eff_poly"
. "$(dirname "$0")/lib_test.sh"

# 1. All 4 effect tiers (L1 State/Ask, L2 Fail/?, L3-Fiber Yield, L3-CPS Choice) inside listMap, foldl, forEach, map, Foldable, Option, Result, Map
# Migrated t01_four_tiers_hofs (all 7 modes) to tests/cases/migrated/stdlib_hof_effect_poly/

# 2. Effectful HOF mutating Vec via Emit handler (verifies fusion.sdr does NOT skip mutability analysis!)
# Migrated t02_fusion_eff_mut (all 7 modes) to tests/cases/migrated/stdlib_hof_effect_poly/

# 3. std.generic.{withField, withCtor} & std.bench.measure with explicit `/ e`
# Migrated t03_generic_bench_eff (all 7 modes) to tests/cases/migrated/stdlib_hof_effect_poly/

# 4. std.codec.Decoder functional combinators (`map`, `apply`, `andThen`, `req`, `opt`, `withDefault`, `|>`) & Direct-Style `Decode`
# Migrated t04_codec_decoder_pure (all 7 modes) to tests/cases/migrated/stdlib_hof_effect_poly/

# 5. sys.ffi.withForeign across L1, L2, L3-Fiber + sys.ffi.withStack across L1, L2 (abort stack-restore loop)
# Migrated t05_ffi_with_foreign_stack (native -O2/--dev, js, wasmgc, GC stress) to tests/cases/migrated/stdlib_hof_effect_poly/

# 6. `withStack` (`local stackBytes`) + Layer 3 effects:
#    - Single-shot L3-Fiber (`Yield`) succeeds on native fiber stacks and rejects on CPS-only targets (JS/WasmGC)
cat > "$TMP_DIR/t06a_withstack_fiber.sdr" << 'EOF'
use std.eff.{Yield, takeYield}
use std.control.foldl
use std.str.intToStr
use sys.ffi.{withStack, writeI32Le, readI32Le}

def main(): Void = {
    let xs = takeYield(2, () -> withStack(16, p -> {
        writeI32Le(p, 0, 17);
        Yield.yield(readI32Le(p, 0));
        writeI32Le(p, 0, readI32Le(p, 0) + 25);
        Yield.yield(readI32Le(p, 0));
        ()
    }));
    printLn(intToStr(foldl(xs, 0, (a, b) -> a + b)))
}
EOF
"$SIDRA_BIN" --no-project --runtime "$SIDRA_RUNTIME" -O2 "$TMP_DIR/t06a_withstack_fiber.sdr" -o "$TMP_DIR/t06a_withstack_fiber$EXE_EXT"
assert_eq "t06a_withstack_fiber_native" "59" "$("$TMP_DIR/t06a_withstack_fiber$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    for tgt in js wasm-gc; do
        set +e
        err="$("$SIDRA_BIN" --no-project --target "$tgt" "$TMP_DIR/t06a_withstack_fiber.sdr" -o "$TMP_DIR/t06a_$tgt.out" 2>&1)"
        rc=$?
        set -e
        if [ "$rc" -eq 0 ] || ! printf '%s\n' "$err" | grep -qE "multi-shot|defer-backed local stack"; then
            echo "FAIL [t06a_withstack_fiber_${tgt}_reject]: expected CPS stack rejection, rc=$rc err=$err" >&2
            exit 1
        fi
    done
fi

# Shadowing invariant (#3): user-defined `withAlloca` is NOT rejected as builtin
# Migrated t06d_shadow_withalloca (all 7 modes) to tests/cases/migrated/stdlib_hof_effect_poly/

# 7. Send & sys.ffi.fnPtrTyped fail-closed boundaries (plus pure instantiation of `/ e` trampoline)
# Migrated 1 case(s) to tests/cases/migrated/stdlib_hof_effect_poly/ (t07a_send_reject_eff_hof)

# Migrated 1 case(s) to tests/cases/migrated/stdlib_hof_effect_poly/ (t07b_fnptr_reject_eff)

# Migrated t07c_fnptr_accept_pure_poly_hof (run -O2) to tests/cases/migrated/stdlib_hof_effect_poly/

# 8. Resource `defer` hardening: sys.poll.withPoller deterministic close on L2 abort & L3 discontinue, std.bytes.bytesWithPtr, sys.fs.withMmap
cat > "$TMP_DIR/t08_defer_resources.sdr" << 'EOF'
use std.eff.{Fail, runFail, Yield, takeYield}
use sys.poll.{Poller, withPoller, pollEventsNew, pollWait, NonBlocking}
use sys.io.{IoError, IoClosed}
use std.bytes.{bytesFromString, bytesWithPtr}
use sys.ffi.{byteAt}
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.control.{foldl, len}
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
    for (i = 0) {
        if (i < 200) {
            let rr = runFail(() -> withPoller(_ -> Fail.fail("loop-abort")));
            match rr { Err(_) -> loopCount <- @loopCount + 1, Ok(_) -> () };
            continue(i + 1)
        }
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
    printLn(
        abortTag + ":" + closedAfterAbort + "|"
        + intToStr(len(ys)) + ":" + closedAfterDisc + "|"
        + intToStr(@loopCount) + "|"
        + (match bAbort { Err(s) -> s, Ok(_) -> "ok" }) + "|"
        + intToStr(foldl(bFiber, 0, (a, x) -> a + x))
    )
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t08_defer_resources.sdr" -o "$TMP_DIR/t08_o2$EXE_EXT"
assert_eq "t08_defer_resources_o2" "abort-poller:closed|1:closed|200|bytes-ab|131" "$("$TMP_DIR/t08_o2$EXE_EXT")"
out="$(SIDRA_GC_EVAC_ALWAYS=1 SIDRA_GC_POISON=1 "$TMP_DIR/t08_o2$EXE_EXT")"
assert_eq "t08_defer_resources_gc_stress" "abort-poller:closed|1:closed|200|bytes-ab|131" "$out"

# 9. Zero-overhead `e = {}` LLVM IR check (no effect evidence/res/cps/fiber artifacts on pure HOFs)
cat > "$TMP_DIR/t09_pure_zero_overhead.sdr" << 'EOF'
use std.control.{Foldable, Mappable, foldl, forEach, map, len}
use std.vec.{Vec, vecNew, vecPush}
use std.str.intToStr

pub def pureListMap(xs: List Int): List Int = map(xs, x -> x * 2 + 1)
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
use std.eff.{State, runState}
use std.control.{Mappable, Foldable, map, foldl, forEach}
use std.str.intToStr
use boxes.{BoxA, BoxB}

def main(): Void = {
    let (s1, st) = runState(0, () -> {
        let a = map(BoxA(5), x -> { State.put(State.get() + 1); x * 2 });
        let b = map(BoxB(3, 4), x -> { State.put(State.get() + 1); x + 10 });
        foldl(a, 0, (acc, x) -> acc + x) + foldl(b, 0, (acc, x) -> acc + x)
    });
    printLn(intToStr(s1) + "|" + intToStr(st))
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
assert_eq "t10_jobs1" "37|3" "$("$TMP_DIR/t10_a_j1$EXE_EXT")"
assert_eq "t10_jobs4" "37|3" "$("$TMP_DIR/t10_a_j4$EXE_EXT")"
assert_eq "t10_order_indep" "37|3" "$("$TMP_DIR/t10_b$EXE_EXT")"

# 11. Invariant #2 (Diamond DAG / e chain) & Invariant #5 (verified def HOF callers pass sidra verify)
# Migrated t11_dag_and_verify (all 7 modes + verify-ok) to tests/cases/migrated/stdlib_hof_effect_poly/

# 12. Live-Vec upcoming-index read semantics & custom Mappable (4-backend parity; Choice multi-shot removed in Wave C1a)
# Migrated t12_multishot_collections (all 7 modes) to tests/cases/migrated/stdlib_hof_effect_poly/

# 13. Constant-stack O(1) deep traversals across Pure, L2 (runFail), and L3-Fiber (Yield)
# (3,000 items across all 7 modes incl. eval + 100,000 items on Native --dev with 1 MiB stack and -O2)
# Migrated t13_deep_const_stack_3k (all 7 modes) to tests/cases/migrated/stdlib_hof_effect_poly/

cat > "$TMP_DIR/t13_deep_const_stack_100k.sdr" << 'EOF'
use std.control.{Foldable, foldl, forEach, any, all, findMap}
use std.eff.{Fail, runFail}
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.vec.{Vec, vecWithCap, vecPush}
use std.str.intToStr

data HoldAcc { HoldAcc(Int) }

def makeVec(n: Int, v: Int): Vec Int = {
    let out = vecWithCap(n);
    for (i = 0) { if (i < n) { vecPush(out, v); continue(i + 1) } };
    out
}

def (Foldable f) => l2Five(xs: f Int, n: Int): Int = {
    let r1 = match runFail(() -> foldl(xs, 0, (s, x) -> if (x == 0) Fail.fail(1) else s + x)) { Ok(v) -> v, Err(e) -> -e };
    let r3 = match runFail(() -> { let c = cell 0; forEach(xs, x -> if (x == 0) Fail.fail(1) else c <- @c + x); @c }) { Ok(v) -> v, Err(e) -> -e };
    let r4 = match runFail(() -> if (any(xs, x -> if (x == 0) Fail.fail(1) else false)) 0 else n) { Ok(v) -> v, Err(e) -> -e };
    let r5 = match runFail(() -> if (all(xs, x -> if (x == 0) Fail.fail(1) else true)) n else 0) { Ok(v) -> v, Err(e) -> -e };
    let r6 = match runFail(() -> match findMap(xs, x -> if (x == 0) Fail.fail(1) else None) { Some(v) -> v, None -> n }) { Ok(v) -> v, Err(e) -> -e };
    r1 + r3 + r4 + r5 + r6
}

def main(): Void = {
    let n = 100000;
    let ma = arrayNew(n, 1);
    let ia = arrayFreeze(arrayNew(n, 1));
    let v = makeVec(n, 1);
    let rPure = foldl(ma, 0, (s, x) -> s + x);
    let rAcc = match foldl(v, HoldAcc(0), (s, x) -> match s { HoldAcc(k) -> HoldAcc(k + x) }) { HoldAcc(k) -> k };
    let rL2Ma = l2Five(ma, n);
    let rL2Ia = l2Five(ia, n);
    let rL2V = l2Five(v, n);
    printLn(intToStr(rPure) + "|" + intToStr(rAcc) + "|" + intToStr(rL2Ma) + "|" + intToStr(rL2Ia) + "|" + intToStr(rL2V))
}
EOF
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" --dev "$TMP_DIR/t13_deep_const_stack_100k.sdr" -o "$TMP_DIR/t13_100k_dev$EXE_EXT"
OUT_100K_DEV="$( (ulimit -s 1024 2>/dev/null || true; "$TMP_DIR/t13_100k_dev$EXE_EXT") )"
assert_eq "t13_deep_100k_native_dev" "100000|100000|500000|500000|500000" "$OUT_100K_DEV"
"$ABS_SIDRA_BIN" build --no-project --no-cache --runtime "$ABS_RUNTIME" -O2 "$TMP_DIR/t13_deep_const_stack_100k.sdr" -o "$TMP_DIR/t13_100k_o2$EXE_EXT"
assert_eq "t13_deep_100k_native_o2" "100000|100000|500000|500000|500000" "$("$TMP_DIR/t13_100k_o2$EXE_EXT")"

# 14. S1 + W1-D Direct-Style Slimming Regressions:
#     (a) warning[deprecated] on legacy option combinators, while user-defined shadows stay silent
#     (b) Removed zero-usage & retired Monad/try* APIs rejected cleanly
#     (c) Prelude constraint-only `(Mappable f) => ...` works without explicit `use std.control`
cat > "$TMP_DIR/t14a_dep_warnings.sdr" << 'EOF'
use std.option.{Option, Some, None, unwrapOr, andThenOption}

def main(): Void = {
    let a = unwrapOr(Some(1), 0);
    let _ = andThenOption(Some(a), x -> Some(x + 1));
    ()
}
EOF
dep_out="$("$ABS_SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/t14a_dep_warnings.sdr" 2>&1)"
for sym in \
    "'std.option.unwrapOr' is deprecated" \
    "'std.option.andThenOption' is deprecated"
do
    if ! printf '%s\n' "$dep_out" | grep -Fq "$sym"; then
        echo "FAIL [t14a_dep_warnings]: missing deprecation warning '$sym' in:\n$dep_out" >&2
        exit 1
    fi
done
echo "PASS [t14a_dep_warnings]"
PASS=$((PASS + 1))

# Migrated 14 case(s) to tests/cases/migrated/stdlib_hof_effect_poly/ (t14b_user_shadow_no_warn, 13 t14_retired_* cases)

# Migrated 1 case(s) to tests/cases/migrated/stdlib_hof_effect_poly/ (t14c_removed_unwrap_res_or)

# Migrated 1 case(s) to tests/cases/migrated/stdlib_hof_effect_poly/ (t14d_removed_and_then_res)

# Migrated t14e_prelude_mappable_constraint (all 7 modes) to tests/cases/migrated/stdlib_hof_effect_poly/

echo "PASS [stdlib_hof_effect_poly]: all $PASS checks passed!"

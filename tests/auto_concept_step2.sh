#!/bin/sh
# End-to-end regression suite for Sidra `auto concept` + `Cap(c, T)` Step 2:
# Directional capability flow `flow(actual, expected)` + ADT parameter variance.
set -eu

SIDRA_TEST_PREFIX="sidra_auto_concept_step2"
. "$(dirname "$0")/lib_test.sh"
_lt_parse_part_args 3 "$@"

# Step 2 tests always verify SIDRA_JOBS=1 and SIDRA_JOBS=4 parity by default.
assert_check_ok() {
    assert_check_ok_jobs "$1" "$2" 1
    assert_check_ok_jobs "$1" "$2" 4
}

assert_check_err() {
    assert_check_err_jobs "$1" "$2" "$3" 1
    assert_check_err_jobs "$1" "$2" "$3" 4
}

if _lt_want_part 1; then
# ============================================================================
# 1. Core positive E2E (compile + run native):
#    Strong -> weak flow across if/match/List/Option/Result/Tuple/ImmArray/Task,
#    ModeAdt struct init & update, slot <- sendFn, cell sendFn + overwrite,
#    polymorphic pick, unannotated HOF, contravariant HOF & ADT, custom auto concepts.
# ============================================================================
cat > "$TMP_DIR/positive_e2e.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.list.listMap
use std.str.intToStr
use std.conc.{spawn, await}

pub auto concept Base a {}
pub auto concept (Base a) => Derived a {}
pub auto concept Pod a {}

instance !Pod String
instance !Base String

pub data Handler {
    run: () -> Int,
    aux: () -> Int,
}

pub data Contra a {
    consume: a -> Int,
}

def pick(cond: Bool, a: t, b: t): t = if (cond) a else b

def runLocal(f: () -> Int): Int = f()

def callWithSend(hof: (() ->[Send] Int) -> Int): Int = hof(() -> 10)
def takesAny(f: () -> Int): Int = f()

def useContra(c: Contra (() ->[Send] Int)): Int = (c.consume)(() -> 7)

def testParam(cond: Bool, sendFn: () ->[Send] Int): Int = {
    let c = cell 100;
    let localFn = () -> @c;

    // 1. Both branch orders of `if` without polluting `sendFn`
    let f1 = if (cond) sendFn else localFn;
    let f2 = if (!cond) localFn else sendFn;

    // 2. `match` arms mixing strong & weak (both orders)
    let f3 = match cond {
        true -> sendFn,
        false -> localFn,
    };
    let f4 = match cond {
        true -> localFn,
        false -> sendFn,
    };

    // 3. List literals (both orders)
    let xs1 = [sendFn, localFn];
    let xs2 = [localFn, sendFn];
    let ys = listMap(xs1, g -> g());
    let _ = listMap(xs2, g -> g());

    // 4. Option / Result / Tuple
    let opt = if (cond) Some(sendFn) else Some(localFn);
    let oVal = match opt {
        Some(g) -> g(),
        None -> 0,
    };
    let res: Result (() -> Int) String = if (cond) Ok(sendFn) else Ok(localFn);
    let rVal = match res {
        Ok(g) -> g(),
        Err(_) -> 0,
    };
    let tup = if (cond) (sendFn, 1) else (localFn, 2);
    let (tf, _) = tup;

    // 5. `let` weakening & `slot <- sendFn` & `let slot = cell sendFn; slot <- localFn`
    let weak: () -> Int = sendFn;
    let slot = cell localFn;
    slot <- sendFn;
    let s2 = cell sendFn;
    s2 <- localFn;

    // 6. Polymorphic `pick` & higher-order `runLocal` & unannotated HOF
    let p = pick(cond, sendFn, localFn);
    let rl = runLocal(sendFn);
    let applyBoth = h -> h(sendFn) + h(localFn);
    let ab = applyBoth(g -> g());

    // 7. Covariant `ModeAdt` construction, `if`, and record update
    let sendH = Handler { run: sendFn, aux: () -> 1 };
    let localH = Handler { run: localFn, aux: () -> 2 };
    let mixedH = if (cond) sendH else localH;
    let updH = Handler { ..sendH, aux: localFn };
    let hVal = (mixedH.run)() + (updH.aux)();

    // 8. `sendFn` and `sendH` remain unpolluted `Send`!
    let t1 = spawn(sendFn);
    let t2 = spawn(() -> (sendH.run)());
    let headY = match ys {
        Cons(h, _) -> h,
        Nil -> 0,
    };
    f1() + f2() + f3() + f4() + headY + oVal + rVal + tf() + weak() + (@slot)() + (@s2)() + p() + rl + ab + hVal + await(t1) + await(t2)
}

def testFreshSymmetry(cond: Bool, x) = {
    let c = cell 5;
    let localFn = () -> @c;
    let g = if (cond) x else localFn;
    await(spawn(x)) + g()
}

def testPendingField(cond: Bool, f: Handler -> Int): Int = f(Handler { run: () -> 9, aux: () -> 1 })

def testCustomAuto(cond: Bool, dFn: () ->[Derived] Int): Int = {
    let s = "non-base";
    let weakFn = () -> strLen(s);
    let chosen = if (cond) dFn else weakFn;
    let asBase: () ->[Base] Int = dFn;
    chosen() + asBase()
}

def main(): Void = {
    let r1 = testParam(true, () -> 1);
    let r2 = testFreshSymmetry(true, () -> 3);
    let cLocal = cell 2;
    let localFn = () -> @cLocal;
    let r3 = testPendingField(true, h -> {
        let g = if (true) h.run else localFn;
        g() + await(spawn(h.run))
    });
    let r4 = callWithSend(takesAny);
    let anyContra: Contra (() -> Int) = Contra { consume: f -> f() + 1 };
    let r5 = useContra(anyContra);
    let r6 = testCustomAuto(true, () -> 4);
    printLn(intToStr(r1) + ":" + intToStr(r2) + ":" + intToStr(r3) + ":" + intToStr(r4) + ":" + intToStr(r5) + ":" + intToStr(r6))
}
EOF
assert_check_ok "positive_e2e" "$TMP_DIR/positive_e2e.sdr"
"$SIDRA_BIN" --no-project --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/positive_e2e$EXE_EXT" "$TMP_DIR/positive_e2e.sdr"
out="$("$TMP_DIR/positive_e2e$EXE_EXT")"
assert_eq "positive_e2e_run" "415:6:18:10:8:8" "$out"

# ============================================================================
# 2. Weak -> Strong Soundness Rejection (MUST FAIL!)
# ============================================================================

# 2.1 spawn(if (cond) sendFn else localFn)
cat > "$TMP_DIR/neg_if_spawn_1.sdr" << 'EOF'
use std.conc.{spawn, await}
def bad(cond: Bool, sendFn: () ->[Send] Int): Int = {
    let c = cell 0;
    let localFn = () -> @c;
    let chosen = if (cond) sendFn else localFn;
    await(spawn(chosen))
}
def main(): Void = ()
EOF
assert_check_err "neg_if_spawn_1" "$TMP_DIR/neg_if_spawn_1.sdr" "No instance of 'Send'"

# 2.2 spawn(if (cond) localFn else sendFn)
cat > "$TMP_DIR/neg_if_spawn_2.sdr" << 'EOF'
use std.conc.{spawn, await}
def bad(cond: Bool, sendFn: () ->[Send] Int): Int = {
    let c = cell 0;
    let localFn = () -> @c;
    let chosen = if (cond) localFn else sendFn;
    await(spawn(chosen))
}
def main(): Void = ()
EOF
assert_check_err "neg_if_spawn_2" "$TMP_DIR/neg_if_spawn_2.sdr" "No instance of 'Send'"

# 2.3 match joining sendFn and localFn, then spawn
cat > "$TMP_DIR/neg_match_spawn.sdr" << 'EOF'
use std.conc.{spawn, await}
def bad(x: Int, sendFn: () ->[Send] Int): Int = {
    let c = cell 0;
    let chosen = match x {
        0 -> sendFn,
        _ -> () -> @c,
    };
    await(spawn(chosen))
}
def main(): Void = ()
EOF
assert_check_err "neg_match_spawn" "$TMP_DIR/neg_match_spawn.sdr" "No instance of 'Send'"

# 2.4 [sendFn, localFn] passed where Send list is required
cat > "$TMP_DIR/neg_list_send.sdr" << 'EOF'
def (Send a) => needSend(x: a): Void = ()
def bad(sendFn: () ->[Send] Int): Void = {
    let c = cell 0;
    let xs = [sendFn, () -> @c];
    needSend(xs)
}
def main(): Void = ()
EOF
assert_check_err "neg_list_send" "$TMP_DIR/neg_list_send.sdr" "No instance of 'Send'"

# 2.5 Option joining Some(sendFn) and Some(localFn), unpacked and spawned
cat > "$TMP_DIR/neg_option_spawn.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.conc.{spawn, await}
def bad(cond: Bool, sendFn: () ->[Send] Int): Int = {
    let c = cell 0;
    let opt = if (cond) Some(sendFn) else Some(() -> @c);
    match opt {
        Some(f) -> await(spawn(f)),
        None -> 0,
    }
}
def main(): Void = ()
EOF
assert_check_err "neg_option_spawn" "$TMP_DIR/neg_option_spawn.sdr" "No instance of 'Send'"

# 2.6 Returning weak join from ->[Send] annotated def
cat > "$TMP_DIR/neg_ret_send.sdr" << 'EOF'
def bad(cond: Bool, sendFn: () ->[Send] Int): () ->[Send] Int = {
    let c = cell 0;
    if (cond) sendFn else () -> @c
}
def main(): Void = ()
EOF
assert_check_err "neg_ret_send" "$TMP_DIR/neg_ret_send.sdr" "No instance of 'Send'"

# 2.7 cell sendFn overwritten with localFn, then spawn(@slot)
cat > "$TMP_DIR/neg_cell_overwrite_spawn.sdr" << 'EOF'
use std.conc.{spawn, await}
def bad(sendFn: () ->[Send] Int): Int = {
    let c = cell 0;
    let slot = cell sendFn;
    slot <- () -> @c;
    await(spawn(@slot))
}
def main(): Void = ()
EOF
assert_check_err "neg_cell_overwrite_spawn" "$TMP_DIR/neg_cell_overwrite_spawn.sdr" "No instance of 'Send'"

# 2.8 Writing localFn into Cell (() ->[Send] Int)
cat > "$TMP_DIR/neg_send_cell_write_local.sdr" << 'EOF'
def mkSendSlot(): Cell (() ->[Send] Int) = cell (() -> 42)
def bad(): Void = {
    let c = cell 0;
    let s = mkSendSlot();
    s <- () -> @c;
    ()
}
def main(): Void = ()
EOF
assert_check_err "neg_send_cell_write_local" "$TMP_DIR/neg_send_cell_write_local.sdr" "No instance of 'Send'"

# 2.9 Explicit constrained rigid capability c cannot flow to ->[Send]
cat > "$TMP_DIR/neg_rigid_cap_to_send.sdr" << 'EOF'
def (NoScoped c) => bad(f: () ->[c] Int): () ->[Send] Int = f
def main(): Void = ()
EOF
assert_check_err "neg_rigid_cap_to_send" "$TMP_DIR/neg_rigid_cap_to_send.sdr" "Unsatisfied constraint 'Send'"

# 2.10 Distinct rigid capabilities with Send on target
cat > "$TMP_DIR/neg_two_rigid_cap_send.sdr" << 'EOF'
def (Send c2) => bad(f: () ->[c1] Int): () ->[c2] Int = f
def main(): Void = ()
EOF
assert_check_err "neg_two_rigid_cap_send" "$TMP_DIR/neg_two_rigid_cap_send.sdr" "Unsatisfied constraint 'Send'"

# ============================================================================
# 3. Invariant Containers, Mixed-Polarity ADTs, Contravariance & HKT Soundness
# ============================================================================

# 3.1 Cell invariance: if (cond) sendSlot else localSlot
cat > "$TMP_DIR/neg_cell_inv_if.sdr" << 'EOF'
def mkSendSlot(): Cell (() ->[Send] Int) = cell (() -> 42)
def mkLocalSlot(): Cell (() -> Int) = {
    let c = cell 0;
    cell (() -> @c)
}
def bad(cond: Bool): Void = {
    let s = if (cond) mkSendSlot() else mkLocalSlot();
    let _ = @s;
    ()
}
def main(): Void = ()
EOF
assert_check_err "neg_cell_inv_if" "$TMP_DIR/neg_cell_inv_if.sdr" "No instance of 'Send'"

# 3.2 Cell invariance: passing Cell (() ->[Send] Int) to Cell (() -> Int)
cat > "$TMP_DIR/neg_cell_inv_param.sdr" << 'EOF'
def takeWeak(s: Cell (() -> Int)): Void = {
    let c = cell 0;
    s <- () -> @c
}
def mkSendSlot(): Cell (() ->[Send] Int) = cell (() -> 42)
def bad(): Void = takeWeak(mkSendSlot())
def main(): Void = ()
EOF
assert_check_err "neg_cell_inv_param" "$TMP_DIR/neg_cell_inv_param.sdr" "No instance of 'Send'"

# 3.3 Cell invariance (unsealed local slots): aliasing sendSlot and writing localFn
cat > "$TMP_DIR/neg_cell_inv_alias.sdr" << 'EOF'
use std.conc.{spawn, await}
def bad(cond: Bool, sendFn: () ->[Send] Int): Int = {
    let c = cell 0;
    let sendSlot = cell sendFn;
    let localSlot = cell (() -> @c);
    let chosen = if (cond) sendSlot else localSlot;
    chosen <- () -> @c;
    await(spawn(@sendSlot))
}
def main(): Void = ()
EOF
assert_check_err "neg_cell_inv_alias" "$TMP_DIR/neg_cell_inv_alias.sdr" "No instance of 'Send'"

# 3.4 MutArray invariance
cat > "$TMP_DIR/neg_mutarray_inv.sdr" << 'EOF'
use std.conc.{spawn, await}
def bad(cond: Bool, sendFn: () ->[Send] Int): Int = {
    let c = cell 0;
    let a1 = arrayNew(1, sendFn);
    let a2 = arrayNew(1, () -> @c);
    let a = if (cond) a1 else a2;
    arraySet(a, 0, () -> @c);
    await(spawn(arrayGet(a1, 0)))
}
def main(): Void = ()
EOF
assert_check_err "neg_mutarray_inv" "$TMP_DIR/neg_mutarray_inv.sdr" "No instance of 'Send'"

# 3.5 Vec invariance (ADT wrapping Cell (MutArray a))
cat > "$TMP_DIR/neg_vec_inv.sdr" << 'EOF'
use std.vec.{Vec, vecNew, vecPush, vecGetOr}
use std.conc.{spawn, await}
def bad(cond: Bool, sendFn: () ->[Send] Int): Int = {
    let c = cell 0;
    let v1: Vec (() ->[Send] Int) = vecNew();
    vecPush(v1, sendFn);
    let v2: Vec (() -> Int) = vecNew();
    vecPush(v2, () -> @c);
    let v = if (cond) v1 else v2;
    let f = vecGetOr(v, 0, () -> 0);
    f()
}
def main(): Void = ()
EOF
assert_check_err "neg_vec_inv" "$TMP_DIR/neg_vec_inv.sdr" "No instance of 'Send'"

# 3.6 User mutable wrapper invariance
cat > "$TMP_DIR/neg_mutwrap_inv.sdr" << 'EOF'
use std.conc.{spawn, await}
data MutBox a { inner: Cell a }
def bad(cond: Bool, sendFn: () ->[Send] Int): Int = {
    let c = cell 0;
    let b1 = MutBox { inner: cell sendFn };
    let b2 = MutBox { inner: cell (() -> @c) };
    let b = if (cond) b1 else b2;
    b.inner <- () -> @c;
    await(spawn(@(b1.inner)))
}
def main(): Void = ()
EOF
assert_check_err "neg_mutwrap_inv" "$TMP_DIR/neg_mutwrap_inv.sdr" "No instance of 'Send'"

# 3.7 Immutable mixed-polarity ADT (`data Both a { f: a -> a }`) is invariant
cat > "$TMP_DIR/neg_both_inv.sdr" << 'EOF'
use std.conc.{spawn, await}
data Both a { transform: a -> a }
def bad(cond: Bool): Int = {
    let c = cell 0;
    let bSend: Both (() ->[Send] Int) = Both { transform: f -> { let _ = spawn(f); f } };
    let bLocal: Both (() -> Int) = Both { transform: f -> f };
    let b = if (cond) bSend else bLocal;
    ((b.transform)(() -> @c))()
}
def main(): Void = ()
EOF
assert_check_err "neg_both_inv" "$TMP_DIR/neg_both_inv.sdr" "No instance of 'Send'"

# 3.8 Invariant ModeAdt (`data ConsumerM { g: (() -> Int) -> Int }`) cannot weaken contravariant param
cat > "$TMP_DIR/neg_inv_modeadt.sdr" << 'EOF'
use std.conc.{spawn, await}
data ConsumerM { g: (() -> Int) -> Int }
def bad(cond: Bool): Int = {
    let c = cell 0;
    let cmSend = ConsumerM { g: cb -> await(spawn(cb)) };
    let cmLocal = ConsumerM { g: cb -> cb() };
    let cm = if (cond) cmSend else cmLocal;
    (cm.g)(() -> @c)
}
def main(): Void = ()
EOF
assert_check_err "neg_inv_modeadt" "$TMP_DIR/neg_inv_modeadt.sdr" "No instance of 'Send'"

# 3.9 Contravariant ADT wrong direction: Contra (() ->[Send] Int) cannot flow into Contra (() -> Int)
cat > "$TMP_DIR/neg_contra_wrong_dir.sdr" << 'EOF'
use std.conc.{spawn, await}
data Contra a { run: a -> Int }
def feedLocal(c: Contra (() -> Int)): Int = {
    let x = cell 0;
    (c.run)(() -> @x)
}
def bad(): Int = {
    let cSend: Contra (() ->[Send] Int) = Contra { run: cb -> await(spawn(cb)) };
    feedLocal(cSend)
}
def main(): Void = ()
EOF
assert_check_err "neg_contra_wrong_dir" "$TMP_DIR/neg_contra_wrong_dir.sdr" "No instance of 'Send'"

# 3.10 Higher-order contravariance: callWithLocal(takesSend) MUST FAIL
cat > "$TMP_DIR/neg_hof_contra.sdr" << 'EOF'
use std.conc.{spawn, await}
def callWithLocal(hof: (() -> Int) -> Int): Int = {
    let c = cell 0;
    hof(() -> @c)
}
def takesSend(f: () ->[Send] Int): Int = await(spawn(f))
def bad(): Int = callWithLocal(takesSend)
def main(): Void = ()
EOF
assert_check_err "neg_hof_contra" "$TMP_DIR/neg_hof_contra.sdr" "No instance of 'Send'"

# 3.11 Higher-order `if`: if (cond) hofSend else hofLocal called with localFn MUST FAIL
cat > "$TMP_DIR/neg_hof_if_local.sdr" << 'EOF'
use std.conc.{spawn, await}
def hofSend(cb: () ->[Send] Int): Int = await(spawn(cb))
def hofLocal(cb: () -> Int): Int = cb()
def bad(cond: Bool): Int = {
    let c = cell 0;
    let h = if (cond) hofSend else hofLocal;
    h(() -> @c)
}
def main(): Void = ()
EOF
assert_check_err "neg_hof_if_local" "$TMP_DIR/neg_hof_if_local.sdr" "No instance of 'Send'"

# 3.12 Unknown HKT constructor stays invariant (cannot weaken Cell via generic f)
cat > "$TMP_DIR/neg_hkt_inv.sdr" << 'EOF'
use std.conc.{spawn, await}
def coerceHkt(x: f (() ->[Send] Int)): f (() -> Int) = x
def main(): Void = {
    let c = cell 0;
    let sendSlot: Cell (() ->[Send] Int) = cell (() -> 42);
    let weakSlot = coerceHkt(sendSlot);
    weakSlot <- () -> @c;
    let _ = await(spawn(@sendSlot));
    ()
}
EOF
assert_check_err "neg_hkt_inv" "$TMP_DIR/neg_hkt_inv.sdr" "No instance of 'Send'"

# 3.13 Unused phantom type parameter stays invariant (cannot weaken/forge witness)
cat > "$TMP_DIR/neg_phantom_inv.sdr" << 'EOF'
data Phantom a { Phantom }
def (Send a) => needSendP(p: Phantom a): Void = ()
def mkP(_: a): Phantom a = Phantom
def bad(): Void = {
    let c = cell 0;
    let localFn = () -> @c;
    let p2 = mkP(localFn);
    needSendP(p2)
}
def main(): Void = ()
EOF
assert_check_err "neg_phantom_inv" "$TMP_DIR/neg_phantom_inv.sdr" "No instance of 'Send'"

# 3.14 MVar and Chan invariance (using Pod so Send holds on both; only invariance catches the alias!)
cat > "$TMP_DIR/neg_mvar_inv.sdr" << 'EOF'
use std.conc.{MVar, mvarNew, mvarPut, mvarTake}
auto concept Pod a {}
instance !Pod String
def bad(cond: Bool, s: String): Int = {
    let m1: MVar (() ->[Send, Pod] Int) = mvarNew(() -> 1);
    let m2: MVar (() ->[Send] Int) = mvarNew(() -> strLen(s));
    let m = if (cond) m1 else m2;
    let _ = mvarTake(m);
    mvarPut(m, () -> strLen(s));
    let f: () ->[Pod] Int = mvarTake(m1);
    f()
}
def main(): Void = ()
EOF
assert_check_err "neg_mvar_inv" "$TMP_DIR/neg_mvar_inv.sdr" "does not satisfy auto concept 'Pod'"

cat > "$TMP_DIR/neg_chan_inv.sdr" << 'EOF'
use std.conc.{Chan, chanNew, chanSend, chanRecv}
use std.option.{Option, Some, None}
auto concept Pod a {}
instance !Pod String
def bad(cond: Bool, s: String): Int = {
    let ch1: Chan (() ->[Send, Pod] Int) = chanNew(4);
    let ch2: Chan (() ->[Send] Int) = chanNew(4);
    let ch = if (cond) ch1 else ch2;
    let _ = chanSend(ch, () -> strLen(s));
    match chanRecv(ch1) {
        Some(f) -> { let g: () ->[Pod] Int = f; g() },
        None -> 0,
    }
}
def main(): Void = ()
EOF
assert_check_err "neg_chan_inv" "$TMP_DIR/neg_chan_inv.sdr" "does not satisfy auto concept 'Pod'"

# 3.15 ImmArray, Task, GCHandle covariance + monomorphic makeSendFn()
cat > "$TMP_DIR/pos_cov_builtins_mono.sdr" << 'EOF'
use std.conc.{Task, spawn, await}
use sys.gc.{pin, deref, unpin}

def makeSendFn(): () ->[Send] Int = () -> 17

def test(cond: Bool): Int = {
    let c = cell 3;
    let localFn = () -> @c;
    let sendFn = makeSendFn();
    let f = if (cond) sendFn else localFn;
    let aSend: ImmArray (() ->[Send] Int) = arrayFreeze(arrayNew(1, sendFn));
    let aLocal: ImmArray (() -> Int) = arrayFreeze(arrayNew(1, localFn));
    let aMix = if (cond) aSend else aLocal;
    let hSend = pin(sendFn);
    let hLocal = pin(localFn);
    let hMix = if (cond) hSend else hLocal;
    let v = f() + (immArrayGet(aMix, 0))() + (deref(hMix))() + await(spawn(sendFn)) + await(spawn(immArrayGet(aSend, 0)));
    unpin(hSend);
    unpin(hLocal);
    v
}
def main(): Void = {
    if (test(true) != 85) panic("bad cov builtins") else ()
}
EOF
assert_check_ok "pos_cov_builtins_mono" "$TMP_DIR/pos_cov_builtins_mono.sdr"
"$SIDRA_BIN" --no-project --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/pos_cov_builtins_mono$EXE_EXT" "$TMP_DIR/pos_cov_builtins_mono.sdr"
"$TMP_DIR/pos_cov_builtins_mono$EXE_EXT"
PASS=$((PASS + 1))

# 3.16 ImmArray / Task weak -> strong MUST FAIL
cat > "$TMP_DIR/neg_immarray_weak_to_strong.sdr" << 'EOF'
use std.conc.{spawn, await}
def bad(cond: Bool, sendFn: () ->[Send] Int): Int = {
    let c = cell 0;
    let aSend: ImmArray (() ->[Send] Int) = arrayFreeze(arrayNew(1, sendFn));
    let aLocal: ImmArray (() -> Int) = arrayFreeze(arrayNew(1, () -> @c));
    let aMix = if (cond) aSend else aLocal;
    await(spawn(immArrayGet(aMix, 0)))
}
def main(): Void = ()
EOF
assert_check_err "neg_immarray_weak_to_strong" "$TMP_DIR/neg_immarray_weak_to_strong.sdr" "No instance of 'Send'"

# ============================================================================
# 4. ScopedPtr Escape Rejection through Directional Flow
# ============================================================================
cat > "$TMP_DIR/neg_scoped_if.sdr" << 'EOF'
use sys.ffi.{withStack, readI64Le}
def bad(cond: Bool, sendFn: () ->[Send] Int): () -> Int =
    withStack(8, p -> if (cond) sendFn else () -> readI64Le(p, 0))
def main(): Void = ()
EOF
assert_check_err "neg_scoped_if" "$TMP_DIR/neg_scoped_if.sdr" "NoScoped"

cat > "$TMP_DIR/neg_scoped_slot.sdr" << 'EOF'
use sys.ffi.{withStack, readI64Le}
def bad(): Void = {
    let slot = cell (() -> 0);
    withStack(8, p -> {
        slot <- () -> readI64Le(p, 0);
        ()
    })
}
def main(): Void = ()
EOF
assert_check_err "neg_scoped_slot" "$TMP_DIR/neg_scoped_slot.sdr" "NoScoped"

cat > "$TMP_DIR/neg_scoped_modeadt.sdr" << 'EOF'
use sys.ffi.{withStack, readI64Le}
data Handler { run: () -> Int, aux: () -> Int }
def bad(): Handler =
    withStack(8, p -> Handler { run: () -> readI64Le(p, 0), aux: () -> 1 })
def main(): Void = ()
EOF
assert_check_err "neg_scoped_modeadt" "$TMP_DIR/neg_scoped_modeadt.sdr" "NoScoped"

# ============================================================================
# 5. Declaration-Order Independence (forward ADT references in both orders)
# ============================================================================
for order in fwd rev; do
    f="$TMP_DIR/decl_order_${order}.sdr"
    if [ "$order" = "fwd" ]; then
        cat > "$f" << 'EOF'
use std.conc.{spawn, await}
data Outer a { inner: MutWrap a }
data MutWrap a { c: Cell a }
def bad(cond: Bool, sendFn: () ->[Send] Int): Int = {
    let x = cell 0;
    let o1 = Outer { inner: MutWrap { c: cell sendFn } };
    let o2 = Outer { inner: MutWrap { c: cell (() -> @x) } };
    let o = if (cond) o1 else o2;
    o.inner.c <- () -> @x;
    await(spawn(@(o1.inner.c)))
}
def main(): Void = ()
EOF
    else
        cat > "$f" << 'EOF'
use std.conc.{spawn, await}
data MutWrap a { c: Cell a }
data Outer a { inner: MutWrap a }
def bad(cond: Bool, sendFn: () ->[Send] Int): Int = {
    let x = cell 0;
    let o1 = Outer { inner: MutWrap { c: cell sendFn } };
    let o2 = Outer { inner: MutWrap { c: cell (() -> @x) } };
    let o = if (cond) o1 else o2;
    o.inner.c <- () -> @x;
    await(spawn(@(o1.inner.c)))
}
def main(): Void = ()
EOF
    fi
    assert_check_err "decl_order_${order}" "$f" "No instance of 'Send'"
done

# ============================================================================
# 6. Cross-Module + `.sdri` Cache + `SIDRA_JOBS=1` vs `SIDRA_JOBS=4` Parity
# ============================================================================
PKG_DIR="$TMP_DIR/xmod_pkg"
mkdir -p "$PKG_DIR/src/lib"
cat > "$PKG_DIR/sidra.toml" << 'EOF'
name = "xmod_step2"
version = "0.1.0"
EOF

cat > "$PKG_DIR/src/lib/flowlib.sdr" << 'EOF'
use std.conc.{spawn, await}

pub data Handler {
    run: () -> Int,
    aux: () -> Int,
}

pub data Contra a {
    consume: a -> Int,
}

pub data MutWrap a {
    slot: Cell a,
}

pub def callWithLocal(hof: (() -> Int) -> Int): Int = {
    let c = cell 0;
    hof(() -> @c)
}

pub def callWithSend(hof: (() ->[Send] Int) -> Int): Int = hof(() -> 11)

pub def useContra(c: Contra (() ->[Send] Int)): Int = (c.consume)(() -> 5)

pub def takesSend(f: () ->[Send] Int): Int = await(spawn(f))

pub def chooseWeak(cond: Bool, sendFn: () ->[Send] Int): () -> Int = {
    let c = cell 7;
    if (cond) sendFn else () -> @c
}
EOF

cat > "$PKG_DIR/src/main.sdr" << 'EOF'
use lib.flowlib.{Handler, Contra, callWithSend, useContra, chooseWeak}
use std.conc.{spawn, await}

def main(): Void = {
    let c = cell 3;
    let localFn = () -> @c;
    let sendFn: () ->[Send] Int = () -> 9;
    let h1 = Handler { run: sendFn, aux: () -> 1 };
    let h2 = Handler { run: localFn, aux: () -> 2 };
    let hm = if (true) h1 else h2;
    let w = chooseWeak(true, sendFn);
    let r1 = callWithSend(f -> f());
    let anyC: Contra (() -> Int) = Contra { consume: f -> f() };
    let r2 = useContra(anyC);
    let r3 = await(spawn(sendFn)) + await(spawn(h1.run)) + (hm.run)() + w() + r1 + r2;
    if (r3 != 43) panic("bad xmod result") else ()
}
EOF

# Check cold (--no-cache) & warm (.sdri) under SIDRA_JOBS=1 and SIDRA_JOBS=4
(cd "$PKG_DIR" && SIDRA_JOBS=1 "$SIDRA_BIN" check --no-cache >/dev/null 2>&1) || { echo "FAIL [xmod_ok_cold_j1]" >&2; exit 1; }
PASS=$((PASS + 1))
(cd "$PKG_DIR" && SIDRA_JOBS=4 "$SIDRA_BIN" check --no-cache >/dev/null 2>&1) || { echo "FAIL [xmod_ok_cold_j4]" >&2; exit 1; }
PASS=$((PASS + 1))
(cd "$PKG_DIR" && SIDRA_JOBS=1 "$SIDRA_BIN" check >/dev/null 2>&1) || { echo "FAIL [xmod_ok_warm_j1]" >&2; exit 1; }
PASS=$((PASS + 1))
(cd "$PKG_DIR" && SIDRA_JOBS=4 "$SIDRA_BIN" check >/dev/null 2>&1) || { echo "FAIL [xmod_ok_warm_j4]" >&2; exit 1; }
PASS=$((PASS + 1))

# Negative cross-module check (must fail identically cold & warm under jobs=1 & jobs=4!)
cat > "$PKG_DIR/src/main.sdr" << 'EOF'
use lib.flowlib.{callWithLocal, takesSend}
def main(): Void = {
    let _ = callWithLocal(takesSend);
    ()
}
EOF
for mode in nocache warm; do
    for j in 1 4; do
        set +e
        if [ "$mode" = "nocache" ]; then
            out="$(cd "$PKG_DIR" && SIDRA_JOBS="$j" "$SIDRA_BIN" check --no-cache 2>&1)"
        else
            out="$(cd "$PKG_DIR" && SIDRA_JOBS="$j" "$SIDRA_BIN" check 2>&1)"
        fi
        rc=$?
        set -e
        if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -q "No instance of 'Send'"; then
            echo "FAIL [xmod_neg_hof_${mode}_j${j}]: expected Send error, rc=$rc out=$out" >&2
            exit 1
        fi
        PASS=$((PASS + 1))
    done
done

# Negative cross-module MutWrap invariance check (warm & cold)
cat > "$PKG_DIR/src/main.sdr" << 'EOF'
use lib.flowlib.MutWrap
use std.conc.{spawn, await}
def bad(cond: Bool, sendFn: () ->[Send] Int): Int = {
    let c = cell 0;
    let m1 = MutWrap { slot: cell sendFn };
    let m2 = MutWrap { slot: cell (() -> @c) };
    let m = if (cond) m1 else m2;
    m.slot <- () -> @c;
    await(spawn(@(m1.slot)))
}
def main(): Void = ()
EOF
for mode in nocache warm; do
    for j in 1 4; do
        set +e
        if [ "$mode" = "nocache" ]; then
            out="$(cd "$PKG_DIR" && SIDRA_JOBS="$j" "$SIDRA_BIN" check --no-cache 2>&1)"
        else
            out="$(cd "$PKG_DIR" && SIDRA_JOBS="$j" "$SIDRA_BIN" check 2>&1)"
        fi
        rc=$?
        set -e
        if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -q "No instance of 'Send'"; then
            echo "FAIL [xmod_neg_mutwrap_${mode}_j${j}]: expected Send error, rc=$rc out=$out" >&2
            exit 1
        fi
        PASS=$((PASS + 1))
    done
done

# ============================================================================
# 7. Astra R1 Regressions (P1-1 Phantom+Contra, P1-2 Explicit KCap Box c, P1-3 Branching Given DAG)
# ============================================================================

# 7.1 P1-1: Outer contravariant ADT holding Phantom witness cannot bypass Send
cat > "$TMP_DIR/r1_p1_1_witness.sdr" << 'EOF'
data Phantom a { Phantom }
data Wrap a { tag: Phantom a, consume: a -> Int }
def mkP(_: a): Phantom a = Phantom
def (Send a) => need(p: Phantom a): Void = ()
def accept(w: Wrap (() ->[Send] Int)): Void = need(w.tag)
def main(): Void = {
    let x = cell 0;
    let p = mkP(() -> @x);
    let w = Wrap { tag: p, consume: f -> f() };
    accept(w)
}
EOF
assert_check_err "r1_p1_1_witness" "$TMP_DIR/r1_p1_1_witness.sdr" "No instance of 'Send'"

cat > "$TMP_DIR/r1_p1_1_witness_direct.sdr" << 'EOF'
data Phantom a { Phantom }
data Wrap a { tag: Phantom a, consume: a -> Int }
def mkP(_: a): Phantom a = Phantom
def (Send a) => need(p: Phantom a): Void = ()
def main(): Void = {
    let x = cell 0;
    let p = mkP(() -> @x);
    let w = Wrap { tag: p, consume: f -> f() };
    need(w.tag)
}
EOF
assert_check_err "r1_p1_1_witness_direct" "$TMP_DIR/r1_p1_1_witness_direct.sdr" "No instance of 'Send'"

# Multi-layer nested phantom inside contravariant wrapper
cat > "$TMP_DIR/r1_p1_1_witness_nested.sdr" << 'EOF'
data Phantom a { Phantom }
data Inner a { tag: Phantom a }
data Outer a { inner: Inner a, consume: a -> Int }
def mkP(_: a): Phantom a = Phantom
def (Send a) => need(p: Phantom a): Void = ()
def accept(o: Outer (() ->[Send] Int)): Void = need(o.inner.tag)
def main(): Void = {
    let x = cell 0;
    let p = mkP(() -> @x);
    let o = Outer { inner: Inner { tag: p }, consume: f -> f() };
    accept(o)
}
EOF
assert_check_err "r1_p1_1_witness_nested" "$TMP_DIR/r1_p1_1_witness_nested.sdr" "No instance of 'Send'"

# Vacuous recursive phantom parameter inside contravariant wrapper
cat > "$TMP_DIR/r1_p1_1_witness_vacuous.sdr" << 'EOF'
data Vac a { Step(Vac a), End }
data WrapVac a { v: Vac a, consume: a -> Int }
def mkV(_: a): Vac a = End
def (Send a) => needV(v: Vac a): Void = ()
def acceptV(w: WrapVac (() ->[Send] Int)): Void = needV(w.v)
def main(): Void = {
    let x = cell 0;
    let v = mkV(() -> @x);
    let w = WrapVac { v: v, consume: f -> f() };
    acceptV(w)
}
EOF
assert_check_err "r1_p1_1_witness_vacuous" "$TMP_DIR/r1_p1_1_witness_vacuous.sdr" "No instance of 'Send'"

# 7.2 P1-2: Explicit KCap ADT `data Box c { fn: () ->[c] Int }` is branch-order independent
cat > "$TMP_DIR/r1_p1_2_expcov.sdr" << 'EOF'
use std.conc.{spawn, await}
data Box c { fn: () ->[c] Int }
def test(cond: Bool, strong: () ->[Send] Int): Int = {
    let x = cell 0;
    let a = Box { fn: strong };
    let b = Box { fn: () -> @x };
    let y = if (cond) a else b;
    (y.fn)() + await(spawn(a.fn))
}
def main(): Void = { if (test(true, () -> 1) != 2) panic("bad") else () }
EOF
assert_check_ok "r1_p1_2_expcov" "$TMP_DIR/r1_p1_2_expcov.sdr"

cat > "$TMP_DIR/r1_p1_2_expcov_rev.sdr" << 'EOF'
use std.conc.{spawn, await}
data Box c { fn: () ->[c] Int }
def test(cond: Bool, strong: () ->[Send] Int): Int = {
    let x = cell 0;
    let a = Box { fn: strong };
    let b = Box { fn: () -> @x };
    let y = if (cond) b else a;
    (y.fn)() + await(spawn(a.fn))
}
def main(): Void = { if (test(false, () -> 1) != 2) panic("bad") else () }
EOF
assert_check_ok "r1_p1_2_expcov_rev" "$TMP_DIR/r1_p1_2_expcov_rev.sdr"

cat > "$TMP_DIR/r1_p1_2_expcov_bad1.sdr" << 'EOF'
use std.conc.{spawn, await}
data Box c { fn: () ->[c] Int }
def test(cond: Bool, strong: () ->[Send] Int): Int = {
    let x = cell 0;
    let a = Box { fn: strong };
    let b = Box { fn: () -> @x };
    let y = if (cond) a else b;
    (y.fn)() + await(spawn(y.fn))
}
def main(): Void = ()
EOF
assert_check_err "r1_p1_2_expcov_bad1" "$TMP_DIR/r1_p1_2_expcov_bad1.sdr" "No instance of 'Send'"

cat > "$TMP_DIR/r1_p1_2_expcov_bad2.sdr" << 'EOF'
use std.conc.{spawn, await}
data Box c { fn: () ->[c] Int }
def test(cond: Bool, strong: () ->[Send] Int): Int = {
    let x = cell 0;
    let a = Box { fn: strong };
    let b = Box { fn: () -> @x };
    let y = if (cond) b else a;
    (y.fn)() + await(spawn(y.fn))
}
def main(): Void = ()
EOF
assert_check_err "r1_p1_2_expcov_bad2" "$TMP_DIR/r1_p1_2_expcov_bad2.sdr" "No instance of 'Send'"

cat > "$TMP_DIR/r1_p1_2_onlyc_ok.sdr" << 'EOF'
use std.conc.{spawn, await}
data Box c { fn: () ->[c] Int }
def join1(cond: Bool, a: Box c1, b: Box c2): Int = {
    let y = if (cond) a else b;
    (y.fn)() + await(spawn(a.fn))
}
def join2(cond: Bool, a: Box c1, b: Box c2): Int = {
    let y = if (cond) b else a;
    (y.fn)() + await(spawn(a.fn))
}
def main(): Void = {
    let x = cell 5;
    let r1 = join1(true, Box { fn: () -> 2 }, Box { fn: () -> @x });
    let r2 = join2(false, Box { fn: () -> 2 }, Box { fn: () -> @x });
    if (r1 + r2 != 8) panic("bad onlyc") else ()
}
EOF
assert_check_ok "r1_p1_2_onlyc_ok" "$TMP_DIR/r1_p1_2_onlyc_ok.sdr"
"$SIDRA_BIN" --no-project --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r1_p1_2_onlyc_ok$EXE_EXT" "$TMP_DIR/r1_p1_2_onlyc_ok.sdr"
"$TMP_DIR/r1_p1_2_onlyc_ok$EXE_EXT"
PASS=$((PASS + 1))

cat > "$TMP_DIR/r1_p1_2_onlyc_bad.sdr" << 'EOF'
use std.conc.{spawn, await}
data Box c { fn: () ->[c] Int }
def join(cond: Bool, a: Box c1, b: Box c2): Int = {
    let y = if (cond) a else b;
    (y.fn)() + await(spawn(a.fn))
}
def main(): Void = {
    let x = cell 0;
    let _ = join(true, Box { fn: () -> @x }, Box { fn: () -> 2 });
    ()
}
EOF
assert_check_err "r1_p1_2_onlyc_bad" "$TMP_DIR/r1_p1_2_onlyc_bad.sdr" "No instance of 'Send'"

# Contravariant explicit KCap ADT (`ContraBox c`)
cat > "$TMP_DIR/r1_p1_2_contrabox_bad.sdr" << 'EOF'
use std.conc.{spawn, await}
data ContraBox c { run: (() ->[c] Int) -> Int }
def feedLocal(cb: ContraBox c): Int = {
    let x = cell 0;
    (cb.run)(() -> @x)
}
def main(): Void = {
    let cSend = ContraBox { run: (f: () ->[Send] Int) -> await(spawn(f)) };
    let _ = feedLocal(cSend);
    ()
}
EOF
assert_check_err "r1_p1_2_contrabox_bad" "$TMP_DIR/r1_p1_2_contrabox_bad.sdr" "No instance of 'Send'"

# 7.3 P1-3: Branching recursive `given` auto-concept DAG (exact within budget, fast explicit overflow on 2^24)
python3 - "$TMP_DIR" << 'PY'
import sys
from pathlib import Path
d = Path(sys.argv[1])
def make_dag(n):
    return "".join(
        f"data Nest{i} a {{ L{i}(Nest{i-1} (List a)), R{i}(Nest{i-1} (Option a)) }}\n"
        for i in range(1, n + 1)
    )
h24 = make_dag(24)
(d / "r1_p1_3_dag24_ok.sdr").write_text(
    "use std.option.{Option, Some, None}\n"
    "data Nest0 a { End }\n" + h24 +
    "def (Send (Nest24 a)) => demo(x: Nest24 a): Nest24 a = x\n"
    "def main(): Void = ()\n"
)
(d / "r1_p1_3_dag24_overflow.sdr").write_text(
    "use std.option.{Option, Some, None}\n"
    "data Nest0 a { End, Val(a) }\n" + h24 +
    "def (Send (Nest24 (() ->[c] Int))) => bad(x: Nest24 (() ->[c] Int)): () ->[c] Int = {\n"
    "    let k = cell 0;\n"
    "    () -> @k\n"
    "}\n"
    "def main(): Void = ()\n"
)
h6 = make_dag(6)
(d / "r1_p1_3_dag6_forced_bad.sdr").write_text(
    "use std.option.{Option, Some, None}\n"
    "data Nest0 a { End, Val(a) }\n" + h6 +
    "def (Send (Nest6 (() ->[c] Int))) => bad(x: Nest6 (() ->[c] Int)): () ->[c] Int = {\n"
    "    let k = cell 0;\n"
    "    () -> @k\n"
    "}\n"
    "def main(): Void = ()\n"
)
(d / "r1_p1_3_dag6_unforced_ok.sdr").write_text(
    "use std.option.{Option, Some, None}\n"
    "data Nest0 a { End }\n" + h6 +
    "def (Send (Nest6 (() ->[c] Int))) => ok(x: Nest6 (() ->[c] Int)): () ->[c] Int = {\n"
    "    let k = cell 0;\n"
    "    () -> @k\n"
    "}\n"
    "def main(): Void = ()\n"
)
PY
assert_check_ok "r1_p1_3_dag24_ok" "$TMP_DIR/r1_p1_3_dag24_ok.sdr"
assert_check_err "r1_p1_3_dag24_overflow" "$TMP_DIR/r1_p1_3_dag24_overflow.sdr" "exceeded expansion limit"
assert_check_err "r1_p1_3_dag6_forced_bad" "$TMP_DIR/r1_p1_3_dag6_forced_bad.sdr" "No instance of 'Send'"
assert_check_ok "r1_p1_3_dag6_unforced_ok" "$TMP_DIR/r1_p1_3_dag6_unforced_ok.sdr"
fi

if _lt_want_part 2; then
# ---------------------------------------------------------------------------
# 8. Astra Round 2 regressions (instantiation-aware abstract structural entailment)
# ---------------------------------------------------------------------------

# 8.1 Case A: Instantiated higher-kinded constructor in `given` auto-concept constraint
cat > "$TMP_DIR/r2_p1_a_apply_list_bad.sdr" << 'EOF'
pub data Apply f a { item: f a }
pub def (Send (Apply List (() ->[c] Int))) => demo(x: Apply List (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r2_p1_a_apply_list_bad" "$TMP_DIR/r2_p1_a_apply_list_bad.sdr" "No instance of 'Send'"
if SIDRA_JOBS=1 "$SIDRA_BIN" --no-project --no-cache -e -o "$TMP_DIR/r2_p1_a_apply_list_bad.ll" "$TMP_DIR/r2_p1_a_apply_list_bad.sdr" >/dev/null 2>&1; then
    echo "FAIL [r2_p1_a_apply_list_bad_ir]: expected -e to reject contradictory pub def" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/r2_p1_a_apply_list_pure_ok.sdr" << 'EOF'
pub data Apply f a { item: f a }
pub def (Send (Apply List (() ->[c] Int))) => demo(x: Apply List (() ->[c] Int)): () ->[c] Int = () -> 1
def main(): Void = ()
EOF
assert_check_ok "r2_p1_a_apply_list_pure_ok" "$TMP_DIR/r2_p1_a_apply_list_pure_ok.sdr"

cat > "$TMP_DIR/r2_p1_a_apply_option_bad.sdr" << 'EOF'
use std.option.{Option, Some, None}
pub data Apply f a { item: f a }
pub def (Send (Apply Option (() ->[c] Int))) => demo(x: Apply Option (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r2_p1_a_apply_option_bad" "$TMP_DIR/r2_p1_a_apply_option_bad.sdr" "No instance of 'Send'"

cat > "$TMP_DIR/r2_p1_a_apply_id_bad.sdr" << 'EOF'
pub data Id a { val: a }
pub data Apply f a { item: f a }
pub def (Send (Apply Id (() ->[c] Int))) => demo(x: Apply Id (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r2_p1_a_apply_id_bad" "$TMP_DIR/r2_p1_a_apply_id_bad.sdr" "No instance of 'Send'"

cat > "$TMP_DIR/r2_p1_a_apply_phantom_ok.sdr" << 'EOF'
pub data Phantom a { Phantom }
pub data Apply f a { item: f a }
pub def (Send (Apply Phantom (() ->[c] Int))) => demo(x: Apply Phantom (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_ok "r2_p1_a_apply_phantom_ok" "$TMP_DIR/r2_p1_a_apply_phantom_ok.sdr"

cat > "$TMP_DIR/r2_p1_a_apply_unknown_hkt_ok.sdr" << 'EOF'
pub data Apply f a { item: f a }
pub def (Send (Apply g (() ->[c] Int))) => demo(x: Apply g (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_ok "r2_p1_a_apply_unknown_hkt_ok" "$TMP_DIR/r2_p1_a_apply_unknown_hkt_ok.sdr"

cat > "$TMP_DIR/r2_p1_a_comp_list_option_bad.sdr" << 'EOF'
use std.option.{Option, Some, None}
pub data Comp f g a { run: f (g a) }
pub data Apply f a { item: f a }
pub def (Send (Apply (Comp List Option) (() ->[c] Int))) => bad(x: Apply (Comp List Option) (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r2_p1_a_comp_list_option_bad" "$TMP_DIR/r2_p1_a_comp_list_option_bad.sdr" "No instance of 'Send'"

cat > "$TMP_DIR/r2_p1_a_comp_phantom_ok.sdr" << 'EOF'
pub data Phantom a { Phantom }
pub data Comp f g a { run: f (g a) }
pub data Apply f a { item: f a }
pub def (Send (Apply (Comp List Phantom) (() ->[c] Int))) => ok1(x: Apply (Comp List Phantom) (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
pub def (Send (Apply (Comp Phantom List) (() ->[c] Int))) => ok2(x: Apply (Comp Phantom List) (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_ok "r2_p1_a_comp_phantom_ok" "$TMP_DIR/r2_p1_a_comp_phantom_ok.sdr"

cat > "$TMP_DIR/r2_p1_a_partial_hkt_cap_bad.sdr" << 'EOF'
pub data Either a b { Left(a), Right(b) }
pub data Apply f a { item: f a }
pub def (Send (Apply (Either (() ->[c] Int)) Int)) => bad(x: Apply (Either (() ->[c] Int)) Int): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r2_p1_a_partial_hkt_cap_bad" "$TMP_DIR/r2_p1_a_partial_hkt_cap_bad.sdr" "No instance of 'Send'"

# 8.2 Case B: Specialized positive instance that cannot unify with instantiated field
cat > "$TMP_DIR/r2_p1_b_spec_pos_inst_bad.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Inner a { item: a }
instance Pod (Inner Int)
pub data Outer a { inner: Inner a }
pub def (Pod (Outer (() ->[c] Int))) => demo(x: Outer (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r2_p1_b_spec_pos_inst_bad" "$TMP_DIR/r2_p1_b_spec_pos_inst_bad.sdr" "excluded by 'instance !Pod'"
if SIDRA_JOBS=1 "$SIDRA_BIN" --no-project --no-cache -e -o "$TMP_DIR/r2_p1_b_spec_pos_inst_bad.ll" "$TMP_DIR/r2_p1_b_spec_pos_inst_bad.sdr" >/dev/null 2>&1; then
    echo "FAIL [r2_p1_b_spec_pos_inst_bad_ir]: expected -e to reject contradictory pub def" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/r2_p1_b_spec_pos_inst_pure_ok.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Inner a { item: a }
instance Pod (Inner Int)
pub data Outer a { inner: Inner a }
pub def (Pod (Outer (() ->[c] Int))) => demo(x: Outer (() ->[c] Int)): () ->[c] Int = () -> 1
def main(): Void = ()
EOF
assert_check_ok "r2_p1_b_spec_pos_inst_pure_ok" "$TMP_DIR/r2_p1_b_spec_pos_inst_pure_ok.sdr"

cat > "$TMP_DIR/r2_p1_b_matching_pos_inst_ok.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Inner a { item: a }
instance Pod (Inner a)
pub data Outer a { inner: Inner a }
pub def (Pod (Outer (() ->[c] Int))) => demo(x: Outer (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_ok "r2_p1_b_matching_pos_inst_ok" "$TMP_DIR/r2_p1_b_matching_pos_inst_ok.sdr"

cat > "$TMP_DIR/r2_p1_b_matching_arr_inst_ok.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Inner a { item: a }
instance Pod (Inner (() ->[Send] Int))
pub data Outer a { inner: Inner a }
pub def (Pod (Outer (() ->[c] Int))) => ok(x: Outer (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_ok "r2_p1_b_matching_arr_inst_ok" "$TMP_DIR/r2_p1_b_matching_arr_inst_ok.sdr"

cat > "$TMP_DIR/r2_p1_b_nonmatching_arr_inst_bad.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Inner a { item: a }
instance Pod (Inner (() ->[Send] Int))
pub data Outer a { inner: Inner a }
pub def (Pod (Outer (() ->[c] Bool))) => bad(x: Outer (() ->[c] Bool)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r2_p1_b_nonmatching_arr_inst_bad" "$TMP_DIR/r2_p1_b_nonmatching_arr_inst_bad.sdr" "excluded by 'instance !Pod'"

cat > "$TMP_DIR/r2_p1_b_partial_hkt_pos_ok.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Pair a b { fst: a, snd: b }
instance Pod (Pair Int a)
pub data Apply f a { item: f a }
pub def (Pod (Apply (Pair Int) (() ->[c] Int))) => ok(x: Apply (Pair Int) (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_ok "r2_p1_b_partial_hkt_pos_ok" "$TMP_DIR/r2_p1_b_partial_hkt_pos_ok.sdr"

cat > "$TMP_DIR/r2_p1_b_partial_hkt_pos_bad.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Pair a b { fst: a, snd: b }
instance Pod (Pair Int a)
pub data Apply f a { item: f a }
pub def (Pod (Apply (Pair Bool) (() ->[c] Int))) => bad(x: Apply (Pair Bool) (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r2_p1_b_partial_hkt_pos_bad" "$TMP_DIR/r2_p1_b_partial_hkt_pos_bad.sdr" "excluded by 'instance !Pod'"

cat > "$TMP_DIR/r2_p1_b_hkt_pos_override_ok.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Apply f a { item: f a }
instance Pod (Apply List a)
pub data Outer f a { ap: Apply f a }
pub def (Pod (Outer List (() ->[c] Int))) => ok(x: Outer List (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_ok "r2_p1_b_hkt_pos_override_ok" "$TMP_DIR/r2_p1_b_hkt_pos_override_ok.sdr"

cat > "$TMP_DIR/r2_p1_b_hkt_pos_override_bad.sdr" << 'EOF'
use std.option.{Option, Some, None}
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Apply f a { item: f a }
instance Pod (Apply List a)
pub data Outer f a { ap: Apply f a }
pub def (Pod (Outer Option (() ->[c] Int))) => bad(x: Outer Option (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r2_p1_b_hkt_pos_override_bad" "$TMP_DIR/r2_p1_b_hkt_pos_override_bad.sdr" "excluded by 'instance !Pod'"

cat > "$TMP_DIR/r2_p1_b_selective_branch_bad.sdr" << 'EOF'
use std.option.{Option, Some, None}
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Inner a { item: a }
instance Pod (Inner (List a))
pub data Nest0 a { End, V(Inner a) }
pub data Nest1 a { L1(Nest0 (List a)), R1(Nest0 (Option a)) }
pub def (Pod (Nest1 (() ->[c] Int))) => bad(x: Nest1 (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r2_p1_b_selective_branch_bad" "$TMP_DIR/r2_p1_b_selective_branch_bad.sdr" "excluded by 'instance !Pod'"

cat > "$TMP_DIR/r2_p1_b_selective_branch_ok.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Inner a { item: a }
instance Pod (Inner (List a))
pub data Nest0 a { End, V(Inner a) }
pub data Nest1 a { L1(Nest0 (List a)) }
pub def (Pod (Nest1 (() ->[c] Int))) => ok(x: Nest1 (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_ok "r2_p1_b_selective_branch_ok" "$TMP_DIR/r2_p1_b_selective_branch_ok.sdr"

cat > "$TMP_DIR/r2_p1_mutual_rec_bad.sdr" << 'EOF'
pub data A a { ToB(B a), EndA(a) }
pub data B a { ToA(A a) }
pub data C a { ToB2(B a) }
pub def (Send (C (() ->[c] Int))) => bad(x: C (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r2_p1_mutual_rec_bad" "$TMP_DIR/r2_p1_mutual_rec_bad.sdr" "No instance of 'Send'"

cat > "$TMP_DIR/r2_p1_mutual_rec_empty_ok.sdr" << 'EOF'
pub data A a { ToB(B a) }
pub data B a { ToA(A a) }
pub def (Send (B (() ->[c] Int))) => ok(x: B (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_ok "r2_p1_mutual_rec_empty_ok" "$TMP_DIR/r2_p1_mutual_rec_empty_ok.sdr"

# 8.3 Branching DAGs combining HKT leaves & specialized positive instances (exact at depth 6, explicit overflow at depth 32)
python3 - "$TMP_DIR" << 'PY'
import sys
from pathlib import Path
d = Path(sys.argv[1])
def make_dag(n):
    return "".join(
        f"data Nest{i} a {{ L{i}(Nest{i-1} (List a)), R{i}(Nest{i-1} (Option a)) }}\n"
        for i in range(1, n + 1)
    )
def make_hdag(n):
    return "".join(
        f"data H{i} f a {{ L{i}(H{i-1} f (List a)), R{i}(H{i-1} f (Option a)) }}\n"
        for i in range(1, n + 1)
    )
h6 = make_dag(6)
hh6 = make_hdag(6)
(d / "r2_dag6_apply_list_bad.sdr").write_text(
    "use std.option.{Option, Some, None}\n"
    "pub data Apply f a { item: f a }\n"
    "data Nest0 a { End, V(Apply List a) }\n" + h6 +
    "pub def (Send (Nest6 (() ->[c] Int))) => bad(x: Nest6 (() ->[c] Int)): () ->[c] Int = { let k = cell 0; () -> @k }\n"
    "def main(): Void = ()\n"
)
(d / "r2_dag6_apply_phantom_ok.sdr").write_text(
    "use std.option.{Option, Some, None}\n"
    "pub data Phantom a { Phantom }\n"
    "pub data Apply f a { item: f a }\n"
    "data Nest0 a { End, V(Apply Phantom a) }\n" + h6 +
    "pub def (Send (Nest6 (() ->[c] Int))) => ok(x: Nest6 (() ->[c] Int)): () ->[c] Int = { let k = cell 0; () -> @k }\n"
    "def main(): Void = ()\n"
)
(d / "r2_dag6_inner_spec_bad.sdr").write_text(
    "use std.option.{Option, Some, None}\n"
    "pub auto concept Pod a {}\n"
    "instance !Pod (Cell a)\n"
    "pub data Inner a { item: a }\n"
    "instance Pod (Inner Int)\n"
    "data Nest0 a { End, V(Inner a) }\n" + h6 +
    "pub def (Pod (Nest6 (() ->[c] Int))) => bad(x: Nest6 (() ->[c] Int)): () ->[c] Int = { let k = cell 0; () -> @k }\n"
    "def main(): Void = ()\n"
)
(d / "r2_dag6_hkt_threaded_bad.sdr").write_text(
    "use std.option.{Option, Some, None}\n"
    "pub data Apply f a { item: f a }\n"
    "data H0 f a { End, V(Apply f a) }\n" + hh6 +
    "pub def (Send (H6 List (() ->[c] Int))) => bad(x: H6 List (() ->[c] Int)): () ->[c] Int = { let k = cell 0; () -> @k }\n"
    "def main(): Void = ()\n"
)
(d / "r2_dag6_hkt_threaded_phantom_ok.sdr").write_text(
    "use std.option.{Option, Some, None}\n"
    "pub data Phantom a { Phantom }\n"
    "pub data Apply f a { item: f a }\n"
    "data H0 f a { End, V(Apply f a) }\n" + hh6 +
    "pub def (Send (H6 Phantom (() ->[c] Int))) => ok(x: H6 Phantom (() ->[c] Int)): () ->[c] Int = { let k = cell 0; () -> @k }\n"
    "def main(): Void = ()\n"
)
h32 = make_dag(32)
(d / "r2_dag32_apply_list_overflow.sdr").write_text(
    "use std.option.{Option, Some, None}\n"
    "pub data Apply f a { item: f a }\n"
    "data Nest0 a { End, V(Apply List a) }\n" + h32 +
    "pub def (Send (Nest32 (() ->[c] Int))) => bad(x: Nest32 (() ->[c] Int)): () ->[c] Int = { let k = cell 0; () -> @k }\n"
    "def main(): Void = ()\n"
)
PY
assert_check_err "r2_dag6_apply_list_bad" "$TMP_DIR/r2_dag6_apply_list_bad.sdr" "No instance of 'Send'"
assert_check_ok "r2_dag6_apply_phantom_ok" "$TMP_DIR/r2_dag6_apply_phantom_ok.sdr"
assert_check_err "r2_dag6_inner_spec_bad" "$TMP_DIR/r2_dag6_inner_spec_bad.sdr" "excluded by 'instance !Pod'"
assert_check_err "r2_dag6_hkt_threaded_bad" "$TMP_DIR/r2_dag6_hkt_threaded_bad.sdr" "No instance of 'Send'"
assert_check_ok "r2_dag6_hkt_threaded_phantom_ok" "$TMP_DIR/r2_dag6_hkt_threaded_phantom_ok.sdr"
assert_check_err "r2_dag32_apply_list_overflow" "$TMP_DIR/r2_dag32_apply_list_overflow.sdr" "exceeded expansion limit"

# ---------------------------------------------------------------------------
# 9. Astra Round 3 regressions (non-linear positive instances, zero cutoffs,
#    field-order invariance, multi-arity HKT sharing & cross-module .sdri)
# ---------------------------------------------------------------------------

# 9.1 P1-1: Non-linear positive instance (`Pair a a`) must not falsely match disjoint types
cat > "$TMP_DIR/r3_p1_1_nl_pair_int_bad.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Pair a b { fst: a, snd: b }
instance Pod (Pair a a)
pub data Outer a { field: Pair a Int }
pub def (Pod (Outer (() ->[c] Int))) => demo(x: Outer (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r3_p1_1_nl_pair_int_bad" "$TMP_DIR/r3_p1_1_nl_pair_int_bad.sdr" "excluded by 'instance !Pod'"
if SIDRA_JOBS=1 "$SIDRA_BIN" --no-project --no-cache -e -o "$TMP_DIR/r3_p1_1_nl_pair_int_bad.ll" "$TMP_DIR/r3_p1_1_nl_pair_int_bad.sdr" >/dev/null 2>&1; then
    echo "FAIL [r3_p1_1_nl_pair_int_bad_ir]: expected -e to reject" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/r3_p1_1_nl_pair_list_bool_bad.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Pair a b { fst: a, snd: b }
instance Pod (Pair a a)
pub data Outer a { field: Pair (List a) (List Bool) }
pub def (Pod (Outer (() ->[c] Int))) => demo(x: Outer (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r3_p1_1_nl_pair_list_bool_bad" "$TMP_DIR/r3_p1_1_nl_pair_list_bool_bad.sdr" "excluded by 'instance !Pod'"

cat > "$TMP_DIR/r3_p1_1_nl_mid_list_option_bad.sdr" << 'EOF'
use std.option.{Option, Some, None}
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Pair a b { fst: a, snd: b }
instance Pod (Pair a a)
pub data Mid a b { m: Pair a b }
pub data Outer a { o: Mid (List a) (Option Bool) }
pub def (Pod (Outer (() ->[c] Int))) => demo(x: Outer (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r3_p1_1_nl_mid_list_option_bad" "$TMP_DIR/r3_p1_1_nl_mid_list_option_bad.sdr" "excluded by 'instance !Pod'"

cat > "$TMP_DIR/r3_p1_1_nl_pair_same_ok.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Pair a b { fst: a, snd: b }
instance Pod (Pair a a)
pub data Outer a { field: Pair a a }
pub def (Pod (Outer (() ->[c] Int))) => demo(x: Outer (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_ok "r3_p1_1_nl_pair_same_ok" "$TMP_DIR/r3_p1_1_nl_pair_same_ok.sdr"

cat > "$TMP_DIR/r3_p1_1_nl_pair_list_match_ok.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Pair a b { fst: a, snd: b }
instance Pod (Pair a a)
pub data Outer a b { field: Pair a (List b) }
pub def (Pod (Outer (List (() ->[c] Int)) (() ->[c] Int))) => demo(x: Outer (List (() ->[c] Int)) (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_ok "r3_p1_1_nl_pair_list_match_ok" "$TMP_DIR/r3_p1_1_nl_pair_list_match_ok.sdr"

cat > "$TMP_DIR/r3_p1_1_nl_pair_diff_ret_bad.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Pair a b { fst: a, snd: b }
instance Pod (Pair a a)
pub data Outer a b { field: Pair a b }
pub def (Pod (Outer (() ->[c] Int) (() ->[d] Bool))) => demo(x: Outer (() ->[c] Int) (() ->[d] Bool)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r3_p1_1_nl_pair_diff_ret_bad" "$TMP_DIR/r3_p1_1_nl_pair_diff_ret_bad.sdr" "excluded by 'instance !Pod'"

# 9.2 P1-2: Zero depth/state/iteration cutoffs & 100% field-order invariance
python3 - "$TMP_DIR" << 'PY'
import sys
from pathlib import Path
d = Path(sys.argv[1])
cap = "(() ->[c] Int)"
def emit(name, defs, ty):
    body = (f"pub def (Send ({ty})) => demo(x: {ty}): () ->[c] Int = {{\n"
            "    let k = cell 0;\n    () -> @k\n}\ndef main(): Void = ()\n")
    (d / f"{name}.sdr").write_text(defs.strip() + "\n" + body)

for n in (9, 16, 32):
    emit(f"r3_p1_2_depth{n}_bad", "pub data Apply f a { item: f a }",
         "Apply " + "(Apply " * n + "List" + ")" * n + " " + cap)

for n in (6, 11, 13):
    ps = " ".join(f"t{i}" for i in range(n))
    rest = " ".join(f"t{i}" for i in range(n - 1))
    defs = f"data D0 a {ps} {{ End }}\n"
    for i in range(1, n + 1):
        defs += f"data D{i} a {ps} {{ L{i}(D{i-1} a a {rest}), R{i}(D{i-1} a Int {rest}) }}\n"
    fs = [f"junk: D{n} a" + " Int" * n, "item: List a"]
    for j, order in enumerate((fs, fs[::-1])):
        emit(f"r3_p1_2_limit{n}_{j}_bad", defs + "data Outer a { " + ", ".join(order) + " }", "Outer " + cap)
    emit(f"r3_p1_2_limit{n}_noitem", defs + f"data Outer a {{ junk: D{n} a" + " Int" * n + " }", "Outer " + cap)

for n in (64,):
    defs = "data Phantom a { Phantom }\n"
    for i in range(n):
        prev = f"B{i-1} a" if i else "a"
        defs += f"data A{i} a {{ F{i}(B{i} a), E{i}({prev}) }}\ndata B{i} a {{ b: A{i} a }}\n"
    fs = [f"w{i}: Phantom (A{i} a)" for i in range(n)] + [f"item: B{n-1} a"]
    for j, order in enumerate((fs, fs[::-1])):
        emit(f"r3_p1_2_iter{n}_{j}_bad", defs + "data Root a { " + ", ".join(order) + " }", "Root " + cap)

# Non-linear + branching DAG (exact at depth 6, explicit overflow at depth 24)
h6 = "".join(f"data Nest{i} a {{ L{i}(Nest{i-1} (List a)), R{i}(Nest{i-1} (Option a)) }}\n" for i in range(1, 7))
(d / "r3_p1_1_nl_nest6_bad.sdr").write_text(
    "use std.option.{Option, Some, None}\n"
    "pub auto concept Pod a {}\ninstance !Pod (Cell a)\n"
    "pub data Pair a b { fst: a, snd: b }\ninstance Pod (Pair a a)\n"
    "data Nest0 a { V(Pair a Int) }\n" + h6 +
    "pub def (Pod (Nest6 (() ->[c] Int))) => bad(x: Nest6 (() ->[c] Int)): () ->[c] Int = { let k = cell 0; () -> @k }\n"
    "def main(): Void = ()\n"
)
PY
assert_check_err "r3_p1_1_nl_nest6_bad" "$TMP_DIR/r3_p1_1_nl_nest6_bad.sdr" "excluded by 'instance !Pod'"
assert_check_err "r3_p1_2_depth9_bad" "$TMP_DIR/r3_p1_2_depth9_bad.sdr" "No instance of 'Send'"
assert_check_err "r3_p1_2_depth16_bad" "$TMP_DIR/r3_p1_2_depth16_bad.sdr" "No instance of 'Send'"
assert_check_err "r3_p1_2_depth32_bad" "$TMP_DIR/r3_p1_2_depth32_bad.sdr" "No instance of 'Send'"
assert_check_ok "r3_p1_2_limit6_noitem_ok" "$TMP_DIR/r3_p1_2_limit6_noitem.sdr"
assert_check_err "r3_p1_2_limit11_0_bad" "$TMP_DIR/r3_p1_2_limit11_0_bad.sdr" "No instance of 'Send'"
assert_check_err "r3_p1_2_limit11_1_bad" "$TMP_DIR/r3_p1_2_limit11_1_bad.sdr" "No instance of 'Send'"
assert_check_ok "r3_p1_2_limit11_noitem_ok" "$TMP_DIR/r3_p1_2_limit11_noitem.sdr"
assert_check_err "r3_p1_2_limit13_0_bad" "$TMP_DIR/r3_p1_2_limit13_0_bad.sdr" "No instance of 'Send'"
assert_check_err "r3_p1_2_limit13_1_bad" "$TMP_DIR/r3_p1_2_limit13_1_bad.sdr" "No instance of 'Send'"
assert_check_ok "r3_p1_2_limit13_noitem_ok" "$TMP_DIR/r3_p1_2_limit13_noitem.sdr"
assert_check_err "r3_p1_2_iter64_0_bad" "$TMP_DIR/r3_p1_2_iter64_0_bad.sdr" "No instance of 'Send'"
assert_check_err "r3_p1_2_iter64_1_bad" "$TMP_DIR/r3_p1_2_iter64_1_bad.sdr" "No instance of 'Send'"
for rf in r3_p1_2_depth9_bad r3_p1_2_limit11_0_bad r3_p1_2_iter64_0_bad; do
    if SIDRA_JOBS=1 "$SIDRA_BIN" --no-project --no-cache -e -o "$TMP_DIR/${rf}.ll" "$TMP_DIR/${rf}.sdr" >/dev/null 2>&1; then
        echo "FAIL [${rf}_ir]: expected -e to reject" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
done

# 9.3 P2-1: Non-regular recursive HKT (`Grow (Comp f f f f) a` + `Flip`) fails fast with explicit overflow or hits shallow Via(f a)
cat > "$TMP_DIR/r3_p2_1_grow4_overflow.sdr" << 'EOF'
data Comp f0 f1 f2 f3 a { val: f3 (f2 (f1 (f0 (a)))) }
data Grow f a { Stop, Next(Grow (Comp f f f f) a), Via(f Int) }
pub def (Send (Grow List (() ->[c] Int))) => demo(x: Grow List (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r3_p2_1_grow4_overflow" "$TMP_DIR/r3_p2_1_grow4_overflow.sdr" "exceeded expansion limit"

cat > "$TMP_DIR/r3_p2_1_grow4_via_after_bad.sdr" << 'EOF'
data Comp f0 f1 f2 f3 a { val: f3 (f2 (f1 (f0 (a)))) }
data Grow f a { Stop, Next(Grow (Comp f f f f) a), Via(f a) }
pub def (Send (Grow List (() ->[c] Int))) => demo(x: Grow List (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r3_p2_1_grow4_via_after_bad" "$TMP_DIR/r3_p2_1_grow4_via_after_bad.sdr" "No instance of 'Send'"

cat > "$TMP_DIR/r3_p2_1_grow4_via_before_bad.sdr" << 'EOF'
data Comp f0 f1 f2 f3 a { val: f3 (f2 (f1 (f0 (a)))) }
data Grow f a { Stop, Via(f a), Next(Grow (Comp f f f f) a) }
pub def (Send (Grow List (() ->[c] Int))) => demo(x: Grow List (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r3_p2_1_grow4_via_before_bad" "$TMP_DIR/r3_p2_1_grow4_via_before_bad.sdr" "No instance of 'Send'"

# Multi-arity HKT recursion (`Flip : (* -> * -> *) -> * -> * -> *`)
cat > "$TMP_DIR/r3_p2_1_flip_bad.sdr" << 'EOF'
data FirstOnly a b { OnlyA(a) }
data Flip f a b { unFlip: f b a }
data Grow2 f a { Stop, Next(Grow2 (Flip f) a), Via(f Int a) }
pub def (Send (Grow2 FirstOnly (() ->[c] Int))) => demo(x: Grow2 FirstOnly (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r3_p2_1_flip_bad" "$TMP_DIR/r3_p2_1_flip_bad.sdr" "No instance of 'Send'"

cat > "$TMP_DIR/r3_p2_1_flip_overflow.sdr" << 'EOF'
data Phantom2 a b { P2 }
data Flip f a b { unFlip: f b a }
data Grow2 f a { Stop, Next(Grow2 (Flip f) a), Via(f a Int) }
pub def (Send (Grow2 Phantom2 (() ->[c] Int))) => demo(x: Grow2 Phantom2 (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r3_p2_1_flip_overflow" "$TMP_DIR/r3_p2_1_flip_overflow.sdr" "exceeded expansion limit"

# Guardrail: P2-1 `Grow (Comp f f f f)` must stay well under 3.0s even on shared CI runners (catches exponential blowup without flaking on cold-start jitter)
python3 - "$SIDRA_BIN" "$TMP_DIR/r3_p2_1_grow4_overflow.sdr" "$TMP_DIR/r3_p2_1_grow4_via_after_bad.sdr" << 'PY'
import subprocess, sys, time
bin_path, ov_f, bad_f = sys.argv[1], sys.argv[2], sys.argv[3]
for f, expect_msg in ((ov_f, "exceeded expansion limit"), (bad_f, "No instance of 'Send'")):
    t0 = time.perf_counter()
    r = subprocess.run([bin_path, "check", "--no-project", "--no-cache", f], capture_output=True, text=True, timeout=10)
    dt = time.perf_counter() - t0
    out = r.stdout + r.stderr
    if r.returncode == 0 or expect_msg not in out:
        print(f"FAIL [r3_p2_1_perf]: {f} rc={r.returncode} expected '{expect_msg}'\n{out}", file=sys.stderr)
        sys.exit(1)
    if dt > 3.0:
        print(f"FAIL [r3_p2_1_perf]: {f} took {dt:.3f}s > 3.0s", file=sys.stderr)
        sys.exit(1)
PY
PASS=$((PASS + 1))

# 9.4 Cross-module `.sdri` incremental parity for P1-1 & P1-2
R3_PROJ="$TMP_DIR/r3_sdri_proj"
mkdir -p "$R3_PROJ/src/lib"
cat > "$R3_PROJ/sidra.toml" << 'EOF'
name = "r3_sdri_proj"
version = "0.1.0"
EOF
cat > "$R3_PROJ/src/lib/types.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Pair a b { fst: a, snd: b }
instance Pod (Pair a a)
pub data Outer a { field: Pair a Int }
pub data Apply f a { item: f a }
EOF
cat > "$R3_PROJ/src/main.sdr" << 'EOF'
use lib.types.{Pod, Outer, Apply}
pub def (Pod (Outer (() ->[c] Int))) => ok1(x: Outer (() ->[c] Int)): () ->[c] Int = () -> 1
pub def (Send (Apply (Apply (Apply (Apply (Apply (Apply (Apply (Apply (Apply (Apply List))))))))) (() ->[c] Int))) => ok2(x: Apply (Apply (Apply (Apply (Apply (Apply (Apply (Apply (Apply (Apply List))))))))) (() ->[c] Int)): () ->[c] Int = () -> 1
def main(): Void = ()
EOF
if ! (cd "$R3_PROJ" && SIDRA_JOBS=4 "$SIDRA_BIN" check >/dev/null 2>&1); then
    echo "FAIL [r3_sdri_warm]: expected initial project check to succeed" >&2
    (cd "$R3_PROJ" && SIDRA_JOBS=4 "$SIDRA_BIN" check >&2 || true)
    exit 1
fi
PASS=$((PASS + 1))
cat > "$R3_PROJ/src/main.sdr" << 'EOF'
use lib.types.{Pod, Outer}
pub def (Pod (Outer (() ->[c] Int))) => bad1(x: Outer (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
for j in 1 4; do
    if (cd "$R3_PROJ" && SIDRA_JOBS="$j" "$SIDRA_BIN" check >/dev/null 2>&1); then
        echo "FAIL [r3_sdri_nl_j$j]: expected incremental .sdri check to reject P1-1" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
done
cat > "$R3_PROJ/src/main.sdr" << 'EOF'
use lib.types.{Apply}
pub def (Send (Apply (Apply (Apply (Apply (Apply (Apply (Apply (Apply (Apply (Apply List))))))))) (() ->[c] Int))) => bad2(x: Apply (Apply (Apply (Apply (Apply (Apply (Apply (Apply (Apply (Apply List))))))))) (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
for j in 1 4; do
    if (cd "$R3_PROJ" && SIDRA_JOBS="$j" "$SIDRA_BIN" check >/dev/null 2>&1); then
        echo "FAIL [r3_sdri_depth9_j$j]: expected incremental .sdri check to reject P1-2 depth9" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
done
fi

if _lt_want_part 3; then
# ---------------------------------------------------------------------------
# 10. Astra Round 4 regressions (exact structural BFS evaluator + explicit overflow)
# ---------------------------------------------------------------------------

# 10.1 P1-1 A: Non-linear Pair a a & cross-variable Quad a b b a forwarded via Mid
cat > "$TMP_DIR/r4_p1_1_a_pair_bad.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Pair a b { fst: a, snd: b }
instance Pod (Pair a a)
pub data Mid a b { m: Pair a b }
pub data Outer a b { o: Mid (List a) (List b) }
pub def (Pod (Outer (() ->[c] Int) Int)) => demo(x: Outer (() ->[c] Int) Int): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r4_p1_1_a_pair_bad" "$TMP_DIR/r4_p1_1_a_pair_bad.sdr" "excluded by 'instance !Pod'"

cat > "$TMP_DIR/r4_p1_1_a_quad_bad.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Quad a b c d { f1: a, f2: b, f3: c, f4: d }
instance Pod (Quad a b b a)
pub data Mid a b { m: Quad a b a b }
pub data Outer a b { o: Mid (List a) (List b) }
pub def (Pod (Outer (() ->[c] Int) Int)) => demo(x: Outer (() ->[c] Int) Int): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r4_p1_1_a_quad_bad" "$TMP_DIR/r4_p1_1_a_quad_bad.sdr" "excluded by 'instance !Pod'"

# 10.2 P1-1 B & P1-2: Valid programs with exact positive instance match must compile & run
cat > "$TMP_DIR/r4_p1_1_b_valid.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Pair a b { fst: a, snd: b }
instance Pod (Pair a a)
pub data Mid a b { m: Pair a (List b) }
pub data Outer a { o: Mid (List a) a }
pub def (Pod (Outer (() ->[c] Int))) => demo(x: Outer (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = { let _ = demo(Outer { o: Mid { m: Pair { fst: [() -> 1], snd: [() -> 1] } } }); () }
EOF
assert_check_ok "r4_p1_1_b_valid" "$TMP_DIR/r4_p1_1_b_valid.sdr"
"$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r4_p1_1_b_valid$EXE_EXT" "$TMP_DIR/r4_p1_1_b_valid.sdr"
"$TMP_DIR/r4_p1_1_b_valid$EXE_EXT"
PASS=$((PASS + 1))

cat > "$TMP_DIR/r4_p1_2_valid.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Inner a { item: a }
instance Pod (Inner (List a))
pub data Wrap a { inner: Inner a }
pub data Apply f a { item: f a }
pub def (Pod (Apply Wrap (List (() ->[c] Int)))) => demo(x: Apply Wrap (List (() ->[c] Int))): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = { let _ = demo(Apply { item: Wrap { inner: Inner { item: [() -> 1] } } }); () }
EOF
assert_check_ok "r4_p1_2_valid" "$TMP_DIR/r4_p1_2_valid.sdr"
"$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r4_p1_2_valid$EXE_EXT" "$TMP_DIR/r4_p1_2_valid.sdr"
"$TMP_DIR/r4_p1_2_valid$EXE_EXT"
PASS=$((PASS + 1))

# 10.3 P1-3: 1/2/4-layer nested partial Apply around Pair T with non-matching vs matching instance
cat > "$TMP_DIR/r4_p1_3_nested1_bad.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Pair a b { fst: a, snd: b }
pub data Apply f a { item: f a }
instance Pod (Pair Int a)
pub def (Pod (Apply (Apply (Pair (() ->[c] Int))) Int)) => demo(x: Apply (Apply (Pair (() ->[c] Int))) Int): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r4_p1_3_nested1_bad" "$TMP_DIR/r4_p1_3_nested1_bad.sdr" "excluded by 'instance !Pod'"

cat > "$TMP_DIR/r4_p1_3_nested2_bad.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Pair a b { fst: a, snd: b }
pub data Apply f a { item: f a }
instance Pod (Pair Int a)
pub def (Pod (Apply (Apply (Apply (Pair (() ->[c] Int)))) Int)) => demo(x: Apply (Apply (Apply (Pair (() ->[c] Int)))) Int): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r4_p1_3_nested2_bad" "$TMP_DIR/r4_p1_3_nested2_bad.sdr" "excluded by 'instance !Pod'"

cat > "$TMP_DIR/r4_p1_3_nested4_bad.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Pair a b { fst: a, snd: b }
pub data Apply f a { item: f a }
instance Pod (Pair Int a)
pub def (Pod (Apply (Apply (Apply (Apply (Apply (Pair (() ->[c] Int)))))) Int)) => demo(x: Apply (Apply (Apply (Apply (Apply (Pair (() ->[c] Int)))))) Int): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r4_p1_3_nested4_bad" "$TMP_DIR/r4_p1_3_nested4_bad.sdr" "excluded by 'instance !Pod'"

cat > "$TMP_DIR/r4_p1_3_matching_valid.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Pair a b { fst: a, snd: b }
pub data Apply f a { item: f a }
instance Pod (Pair a Int)
pub def (Pod (Apply (Apply (Pair (() ->[c] Int))) Int)) => demo(x: Apply (Apply (Pair (() ->[c] Int))) Int): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = { let _ = demo(Apply { item: Apply { item: Pair { fst: () -> 1, snd: 1 } } }); () }
EOF
assert_check_ok "r4_p1_3_matching_valid" "$TMP_DIR/r4_p1_3_matching_valid.sdr"
"$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r4_p1_3_matching_valid$EXE_EXT" "$TMP_DIR/r4_p1_3_matching_valid.sdr"
"$TMP_DIR/r4_p1_3_matching_valid$EXE_EXT"
PASS=$((PASS + 1))

# 10.4 P1-4: Non-regular infinite HKT growth emits fast explicit overflow diagnostic; shallow Via(f a) in both orders rejects normally
cat > "$TMP_DIR/r4_p1_4_grow_lift_h_overflow.sdr" << 'EOF'
pub data Apply f a { item: f a }
pub data Lift h f a { val: h f a }
pub data Grow h a { Stop, Next(Grow (Lift h) a), Via(h List Int) }
pub def (Send (Grow Apply (() ->[c] Int))) => demo(x: Grow Apply (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r4_p1_4_grow_lift_h_overflow" "$TMP_DIR/r4_p1_4_grow_lift_h_overflow.sdr" "exceeded expansion limit"

cat > "$TMP_DIR/r4_p1_4_grow_lift_h_via_after.sdr" << 'EOF'
pub data Apply f a { item: f a }
pub data Lift h f a { val: h f a }
pub data Grow h a { Stop, Next(Grow (Lift h) a), Via(h List a) }
pub def (Send (Grow Apply (() ->[c] Int))) => demo(x: Grow Apply (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r4_p1_4_grow_lift_h_via_after" "$TMP_DIR/r4_p1_4_grow_lift_h_via_after.sdr" "No instance of 'Send'"

cat > "$TMP_DIR/r4_p1_4_grow_lift_h_via_before.sdr" << 'EOF'
pub data Apply f a { item: f a }
pub data Lift h f a { val: h f a }
pub data Grow h a { Stop, Via(h List a), Next(Grow (Lift h) a) }
pub def (Send (Grow Apply (() ->[c] Int))) => demo(x: Grow Apply (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r4_p1_4_grow_lift_h_via_before" "$TMP_DIR/r4_p1_4_grow_lift_h_via_before.sdr" "No instance of 'Send'"

cat > "$TMP_DIR/r4_p1_4_grow_lift_f_nl_overflow.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Pair a b { fst: a, snd: b }
instance Pod (Pair a a)
pub data Lift f a { val: f a }
pub data Grow f a { Stop, Next(Grow (Lift f) a), Via(f Int) }
pub def (Pod (Grow List (() ->[c] Int))) => demo(x: Grow List (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r4_p1_4_grow_lift_f_nl_overflow" "$TMP_DIR/r4_p1_4_grow_lift_f_nl_overflow.sdr" "exceeded expansion limit"

cat > "$TMP_DIR/r4_p1_4_grow_lift_f_inst_overflow.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Lift f a { val: f a }
instance Pod (Lift List Int)
pub data Grow f a { Stop, Next(Grow (Lift f) a), Via(f Int) }
pub def (Pod (Grow List (() ->[c] Int))) => demo(x: Grow List (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r4_p1_4_grow_lift_f_inst_overflow" "$TMP_DIR/r4_p1_4_grow_lift_f_inst_overflow.sdr" "exceeded expansion limit"

cat > "$TMP_DIR/r4_p1_4_grow_comp4_valid_send_ok.sdr" << 'EOF'
data Comp f0 f1 f2 f3 a { val: f3 (f2 (f1 (f0 (a)))) }
data Grow f a { Stop, Next(Grow (Comp f f f f) a), Via(f a) }
pub def (Send (Grow List (() ->[c] Int))) => ok(x: Grow List (() ->[c] Int)): () ->[c] Int = {
    let k = 42;
    () -> k
}
def main(): Void = ()
EOF
assert_check_ok "r4_p1_4_grow_comp4_valid_send_ok" "$TMP_DIR/r4_p1_4_grow_comp4_valid_send_ok.sdr"

# IR-emission (`-e`) and fast-exit (< 3.0s wall-clock ceiling for shared parallel CI runners) guardrail for all Round 4 rejections/overflows
python3 - "$SIDRA_BIN" "$TMP_DIR" << 'PY'
import subprocess, sys, time
from pathlib import Path
bin_path, d = sys.argv[1], Path(sys.argv[2])
checks = [
    ("r4_p1_1_a_pair_bad", "excluded by 'instance !Pod'"),
    ("r4_p1_1_a_quad_bad", "excluded by 'instance !Pod'"),
    ("r4_p1_3_nested1_bad", "excluded by 'instance !Pod'"),
    ("r4_p1_3_nested4_bad", "excluded by 'instance !Pod'"),
    ("r4_p1_4_grow_lift_h_overflow", "exceeded expansion limit"),
    ("r4_p1_4_grow_lift_f_nl_overflow", "exceeded expansion limit"),
    ("r4_p1_4_grow_lift_f_inst_overflow", "exceeded expansion limit"),
]
for name, msg in checks:
    f = d / f"{name}.sdr"
    t0 = time.perf_counter()
    r = subprocess.run([bin_path, "--no-project", "--no-cache", "-e", "-o", str(d / f"{name}.ll"), str(f)],
                       capture_output=True, text=True, timeout=10)
    dt = time.perf_counter() - t0
    out = r.stdout + r.stderr
    if r.returncode == 0 or msg not in out:
        print(f"FAIL [r4_ir_{name}]: rc={r.returncode} expected '{msg}'\n{out}", file=sys.stderr)
        sys.exit(1)
    if dt > 3.0:
        print(f"FAIL [r4_perf_{name}]: took {dt:.3f}s > 3.0s", file=sys.stderr)
        sys.exit(1)
PY
PASS=$((PASS + 1))

# 10.5 Cross-module `.sdri` incremental parity for Round 4 P1-1..P1-4
R4_PROJ="$TMP_DIR/r4_sdri_proj"
mkdir -p "$R4_PROJ/src/lib"
cat > "$R4_PROJ/sidra.toml" << 'EOF'
name = "r4_sdri_proj"
version = "0.1.0"
EOF
cat > "$R4_PROJ/src/lib/types.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod (Cell a)
pub data Pair a b { fst: a, snd: b }
instance Pod (Pair a a)
pub data MidEq a b { m: Pair a (List b) }
pub data OuterEq a { o: MidEq (List a) a }
pub data MidNeq a b { m: Pair a b }
pub data OuterNeq a b { o: MidNeq (List a) (List b) }
pub data Inner a { item: a }
instance Pod (Inner (List a))
pub data Wrap a { inner: Inner a }
pub data Apply f a { item: f a }
pub data Lift h f a { val: h f a }
pub data Grow h a { Stop, Next(Grow (Lift h) a), Via(h List Int) }
EOF
cat > "$R4_PROJ/src/main.sdr" << 'EOF'
use lib.types.{Pod, OuterEq, Wrap, Apply}
pub def (Pod (OuterEq (() ->[c] Int))) => ok1(x: OuterEq (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
pub def (Pod (Apply Wrap (List (() ->[c] Int)))) => ok2(x: Apply Wrap (List (() ->[c] Int))): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
for j in 1 4; do
    if ! (cd "$R4_PROJ" && SIDRA_JOBS="$j" "$SIDRA_BIN" check >/dev/null 2>&1); then
        echo "FAIL [r4_sdri_valid_j$j]: expected valid P1-1B/P1-2 cross-module check to pass" >&2
        (cd "$R4_PROJ" && SIDRA_JOBS="$j" "$SIDRA_BIN" check >&2 || true)
        exit 1
    fi
    PASS=$((PASS + 1))
done
cat > "$R4_PROJ/src/main.sdr" << 'EOF'
use lib.types.{Pod, OuterNeq}
pub def (Pod (OuterNeq (() ->[c] Int) Int)) => bad(x: OuterNeq (() ->[c] Int) Int): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
for j in 1 4; do
    if (cd "$R4_PROJ" && SIDRA_JOBS="$j" "$SIDRA_BIN" check >/dev/null 2>&1); then
        echo "FAIL [r4_sdri_p1_1a_j$j]: expected incremental .sdri check to reject P1-1 A" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
done
cat > "$R4_PROJ/src/main.sdr" << 'EOF'
use lib.types.{Apply, Grow}
pub def (Send (Grow Apply (() ->[c] Int))) => ov(x: Grow Apply (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
for j in 1 4; do
    if (cd "$R4_PROJ" && SIDRA_JOBS="$j" "$SIDRA_BIN" check >/dev/null 2>&1); then
        echo "FAIL [r4_sdri_p1_4_j$j]: expected incremental .sdri check to report overflow" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
done

# ---------------------------------------------------------------------------
# 11. Astra Round 5 regressions (irrelevant-field pruning, field-order invariance,
#     pure-capture pre-pruning, and accurate overflow diagnostics)
# ---------------------------------------------------------------------------

# 11.1 P1-1: Large irrelevant constant fields and fields referencing only irrelevant params must not overflow
cat > "$TMP_DIR/r5_p1_1_const_field_ok.sdr" << 'EOF'
type T0 = Int
type T1 = (T0, T0)
type T2 = (T1, T1)
type T3 = (T2, T2)
type T4 = (T3, T3)
type T5 = (T4, T4)
type T6 = (T5, T5)
type T7 = (T6, T6)
type T8 = (T7, T7)
type T9 = (T8, T8)
type T10 = (T9, T9)
pub data Box a { Empty, Hold((T10, Int)) }
pub def (Send (Box (() ->[c] Int))) => demo(x: Box (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = { let _ = demo(Empty); () }
EOF
assert_check_ok "r5_p1_1_const_field_ok" "$TMP_DIR/r5_p1_1_const_field_ok.sdr"
"$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r5_p1_1_const_field_ok$EXE_EXT" "$TMP_DIR/r5_p1_1_const_field_ok.sdr"
"$TMP_DIR/r5_p1_1_const_field_ok$EXE_EXT"
PASS=$((PASS + 1))

cat > "$TMP_DIR/r5_p1_1_phantom_and_const_ok.sdr" << 'EOF'
type T0 = Int
type T1 = (T0, T0)
type T2 = (T1, T1)
type T3 = (T2, T2)
type T4 = (T3, T3)
type T5 = (T4, T4)
type T6 = (T5, T5)
type T7 = (T6, T6)
type T8 = (T7, T7)
type T9 = (T8, T8)
type T10 = (T9, T9)
pub data Phantom a { Phantom }
pub data Box a { Empty, Y(Phantom a), Hold((T10, Int)) }
pub def (Send (Box (() ->[c] Int))) => demo(x: Box (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = { let _ = demo(Empty); () }
EOF
assert_check_ok "r5_p1_1_phantom_and_const_ok" "$TMP_DIR/r5_p1_1_phantom_and_const_ok.sdr"

cat > "$TMP_DIR/r5_p1_1_used_and_const_bad.sdr" << 'EOF'
type T0 = Int
type T1 = (T0, T0)
type T2 = (T1, T1)
type T3 = (T2, T2)
type T4 = (T3, T3)
type T5 = (T4, T4)
type T6 = (T5, T5)
type T7 = (T6, T6)
type T8 = (T7, T7)
type T9 = (T8, T8)
type T10 = (T9, T9)
pub data Box a { Empty, Y(a), Hold((T10, Int)) }
pub def (Send (Box (() ->[c] Int))) => demo(x: Box (() ->[c] Int)): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = ()
EOF
assert_check_err "r5_p1_1_used_and_const_bad" "$TMP_DIR/r5_p1_1_used_and_const_bad.sdr" "No instance of 'Send'"

cat > "$TMP_DIR/r5_p1_1_irrel_param_ok.sdr" << 'EOF'
type T0 = Int
type T1 = (T0, T0)
type T2 = (T1, T1)
type T3 = (T2, T2)
type T4 = (T3, T3)
type T5 = (T4, T4)
type T6 = (T5, T5)
type T7 = (T6, T6)
type T8 = (T7, T7)
type T9 = (T8, T8)
pub data Box a b { Empty, Hold((b, b, Int, Int)) }
pub def (Send (Box (() ->[c] Int) T9)) => demo(x: Box (() ->[c] Int) T9): () ->[c] Int = {
    let k = cell 0;
    () -> @k
}
def main(): Void = { let _ = demo(Empty); () }
EOF
assert_check_ok "r5_p1_1_irrel_param_ok" "$TMP_DIR/r5_p1_1_irrel_param_ok.sdr"
"$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r5_p1_1_irrel_param_ok$EXE_EXT" "$TMP_DIR/r5_p1_1_irrel_param_ok.sdr"
"$TMP_DIR/r5_p1_1_irrel_param_ok$EXE_EXT"
PASS=$((PASS + 1))

# 11.2 P1-2: Field-order invariance on finite non-recursive ADTs (31 & 32 variants × both orders × pure & Cell)
python3 - "$TMP_DIR" << 'PY'
import sys
from pathlib import Path
d = Path(sys.argv[1])
ts = "type T0 = Int\n" + "".join(f"type T{i} = (T{i-1}, T{i-1})\n" for i in range(1, 10))
for n in (31, 32):
    fields = []
    for i in range(n):
        bits = ["Bool" if (i >> j) & 1 else "Int" for j in range(5)]
        fields.append(f"P{i}(Pad a (T9, " + ", ".join(bits) + "))")
    defs = ts + "data Pad a b { Tag }\ndata Noise a { " + ", ".join(fields) + " }\n"
    for j, fs in enumerate(("noise: Noise a, hit: a", "hit: a, noise: Noise a")):
        (d / f"r5_p1_2_order{n}_{j}_pure.sdr").write_text(
            defs + f"data Outer a {{ {fs} }}\n"
            "pub def (Send (Outer (() ->[c] Int))) => demo(x: Outer (() ->[c] Int)): () ->[c] Int = {\n"
            "    let k = 42;\n    () -> k\n}\n"
            "def main(): Void = { let _ = demo(Outer { noise: P0(Tag), hit: () -> 1 }); () }\n"
        )
        (d / f"r5_p1_2_order{n}_{j}_cell.sdr").write_text(
            defs + f"data Outer a {{ {fs} }}\n"
            "pub def (Send (Outer (() ->[c] Int))) => demo(x: Outer (() ->[c] Int)): () ->[c] Int = {\n"
            "    let k = cell 0;\n    () -> @k\n}\n"
            "def main(): Void = ()\n"
        )
# Also test Pad1 holding field `b` (1-field ADT not using `a`) with 32 variants
fields32 = []
for i in range(32):
    bits = ["Bool" if (i >> j) & 1 else "Int" for j in range(5)]
    fields32.append(f"P{i}(Pad1 a (T9, " + ", ".join(bits) + "))")
defs_pad1 = ts + "data Pad1 a b { Tag1(b) }\ndata Noise a { " + ", ".join(fields32) + " }\n"
for j, fs in enumerate(("noise: Noise a, hit: a", "hit: a, noise: Noise a")):
    (d / f"r5_p1_2_pad1_32_{j}_cell.sdr").write_text(
        defs_pad1 + f"data Outer a {{ {fs} }}\n"
        "pub def (Send (Outer (() ->[c] Int))) => demo(x: Outer (() ->[c] Int)): () ->[c] Int = {\n"
        "    let k = cell 0;\n    () -> @k\n}\n"
        "def main(): Void = ()\n"
    )
PY
for n in 31 32; do
    for j in 0 1; do
        assert_check_ok "r5_p1_2_order${n}_${j}_pure" "$TMP_DIR/r5_p1_2_order${n}_${j}_pure.sdr"
        assert_check_err "r5_p1_2_order${n}_${j}_cell" "$TMP_DIR/r5_p1_2_order${n}_${j}_cell.sdr" "No instance of 'Send' for non-thread-safe type 'Cell Int'"
    done
done
"$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r5_p1_2_order32_0_pure$EXE_EXT" "$TMP_DIR/r5_p1_2_order32_0_pure.sdr"
"$TMP_DIR/r5_p1_2_order32_0_pure$EXE_EXT"
PASS=$((PASS + 1))
"$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r5_p1_2_order32_1_pure$EXE_EXT" "$TMP_DIR/r5_p1_2_order32_1_pure.sdr"
"$TMP_DIR/r5_p1_2_order32_1_pure$EXE_EXT"
PASS=$((PASS + 1))
assert_check_err "r5_p1_2_pad1_32_0_cell" "$TMP_DIR/r5_p1_2_pad1_32_0_cell.sdr" "No instance of 'Send' for non-thread-safe type 'Cell Int'"
assert_check_err "r5_p1_2_pad1_32_1_cell" "$TMP_DIR/r5_p1_2_pad1_32_1_cell.sdr" "No instance of 'Send' for non-thread-safe type 'Cell Int'"

# 11.3 P2-1: Overflow diagnostic reports exact budget item/counts and omits illegal positive-instance hint for builtin Send
python3 - "$SIDRA_BIN" "$TMP_DIR/r4_p1_4_grow_lift_h_overflow.sdr" "$TMP_DIR/r4_p1_4_grow_lift_f_nl_overflow.sdr" << 'PY'
import subprocess, sys
bin_path, send_f, pod_f = sys.argv[1], sys.argv[2], sys.argv[3]
r_send = subprocess.run([bin_path, "check", "--no-project", "--no-cache", send_f], capture_output=True, text=True)
out_send = r_send.stdout + r_send.stderr
if r_send.returncode == 0 or "exceeded expansion limit" not in out_send:
    print(f"FAIL [r5_p2_1_send_diag]: expected overflow diagnostic:\n{out_send}", file=sys.stderr)
    sys.exit(1)
if "work budget" not in out_send and "reached limit" not in out_send and "node limit" not in out_send:
    print(f"FAIL [r5_p2_1_send_reason]: expected specific budget item & count:\n{out_send}", file=sys.stderr)
    sys.exit(1)
if "add an explicit instance" in out_send:
    print(f"FAIL [r5_p2_1_send_hint]: builtin Send must not suggest adding an explicit instance:\n{out_send}", file=sys.stderr)
    sys.exit(1)
if "non-regular or exponentially branching recursive type" in out_send:
    print(f"FAIL [r5_p2_1_send_blame]: must not unconditionally blame recursion:\n{out_send}", file=sys.stderr)
    sys.exit(1)
r_pod = subprocess.run([bin_path, "check", "--no-project", "--no-cache", pod_f], capture_output=True, text=True)
out_pod = r_pod.stdout + r_pod.stderr
if r_pod.returncode == 0 or "add an explicit instance for 'Pod'" not in out_pod:
    print(f"FAIL [r5_p2_1_pod_hint]: user auto concept Pod should allow explicit instance hint:\n{out_pod}", file=sys.stderr)
    sys.exit(1)
PY
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# 12. Astra Round 6 regressions (!Pod Void negative instance, Tree (a, a)
#     non-regular capture, nested WrapPad -> Pad + parameter closure +
#     strict level-by-level canonical field-order invariance)
# ---------------------------------------------------------------------------

# 12.1 Explicit `instance !Pod Void` must never be bypassed for closures capturing Void/()
cat > "$TMP_DIR/r6_neg_pod_void_direct_bad.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod Void
pub def (Pod (() ->[c] Int)) => bad(): () ->[c] Int = {
    let u = ();
    () -> { let _ = u; 0 }
}
def main(): Void = ()
EOF
assert_check_err "r6_neg_pod_void_direct_bad" "$TMP_DIR/r6_neg_pod_void_direct_bad.sdr" "excluded by 'instance !Pod'"

cat > "$TMP_DIR/r6_neg_pod_void_wrap_bad.sdr" << 'EOF'
pub auto concept Pod a {}
instance !Pod Void
pub data Wrap a { item: a }
pub def (Pod (Wrap (() ->[c] Int))) => bad(x: Wrap (() ->[c] Int), u: Void): () ->[c] Int =
    () -> { let _ = u; 0 }
def main(): Void = ()
EOF
assert_check_err "r6_neg_pod_void_wrap_bad" "$TMP_DIR/r6_neg_pod_void_wrap_bad.sdr" "excluded by 'instance !Pod'"

cat > "$TMP_DIR/r6_pos_pod_void_ok.sdr" << 'EOF'
pub auto concept Pod a {}
pub data Wrap a { item: a }
pub def (Pod (Wrap (() ->[c] Int))) => ok(x: Wrap (() ->[c] Int), u: Void): () ->[c] Int =
    () -> { let _ = u; 42 }
def main(): Void = {
    let f = ok(Wrap { item: () -> 1 }, ());
    let _ = f();
    ()
}
EOF
assert_check_ok "r6_pos_pod_void_ok" "$TMP_DIR/r6_pos_pod_void_ok.sdr"
"$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r6_pos_pod_void_ok$EXE_EXT" "$TMP_DIR/r6_pos_pod_void_ok.sdr"
"$TMP_DIR/r6_pos_pod_void_ok$EXE_EXT"
PASS=$((PASS + 1))

# 12.2 Capturing non-regular exponential `Tree (a, a)` must terminate in milliseconds (no pre-budget blowup)
cat > "$TMP_DIR/r6_tree_phantom_ok.sdr" << 'EOF'
pub data Tree a { Leaf(a), Node(Tree (a, a)) }
pub data Box a { Empty }
pub def (Send (Box (() ->[c] Int))) => ok(x: Box (() ->[c] Int), t: Tree Int): () ->[c] Int =
    () -> { let _ = t; 7 }
def main(): Void = {
    let f = ok(Empty, Leaf(1));
    let _ = f();
    ()
}
EOF
cat > "$TMP_DIR/r6_tree_grow_overflow.sdr" << 'EOF'
pub data Tree a { Leaf(a), Node(Tree (a, a)) }
pub data Apply f a { item: f a }
pub data Lift h f a { val: h f a }
pub data Grow h a { Stop, Next(Grow (Lift h) a), Via(h List Int) }
pub def (Send (Grow Apply (() ->[c] Int))) => ov(x: Grow Apply (() ->[c] Int), t: Tree Int): () ->[c] Int =
    () -> { let _ = t; 7 }
def main(): Void = ()
EOF
cat > "$TMP_DIR/r6_tree_used_bounded_err.sdr" << 'EOF'
pub data Tree a { Leaf(a), Node(Tree (a, a)) }
pub data Box a { item: a }
pub def (Send (Box (() ->[c] Int))) => bad(x: Box (() ->[c] Int), t: Tree Int): () ->[c] Int =
    () -> { let _ = t; 7 }
def main(): Void = ()
EOF
python3 - "$SIDRA_BIN" "$TMP_DIR" << 'PY'
import subprocess, sys, time
from pathlib import Path
bin_path, d = sys.argv[1], Path(sys.argv[2])
cases = [
    ("r6_tree_phantom_ok", 0, ""),
    ("r6_tree_grow_overflow", 1, "exceeded expansion limit"),
    ("r6_tree_used_bounded_err", 1, "exceeded type size limit"),
]
for name, want_rc, msg in cases:
    f = d / f"{name}.sdr"
    t0 = time.perf_counter()
    r = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(f)], capture_output=True, text=True, timeout=10)
    dt = time.perf_counter() - t0
    out = r.stdout + r.stderr
    if (r.returncode == 0) != (want_rc == 0) or (msg and msg not in out):
        print(f"FAIL [{name}]: rc={r.returncode} expected_rc={want_rc} msg='{msg}'\n{out}", file=sys.stderr)
        sys.exit(1)
    if dt > 3.0:
        print(f"FAIL [{name}_perf]: took {dt:.3f}s > 3.0s", file=sys.stderr)
        sys.exit(1)
PY
PASS=$((PASS + 1))
"$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r6_tree_phantom_ok$EXE_EXT" "$TMP_DIR/r6_tree_phantom_ok.sdr"
"$TMP_DIR/r6_tree_phantom_ok$EXE_EXT"
PASS=$((PASS + 1))

# 12.3 Nested no-payload `WrapPad -> Pad` + parameter closure + recursive `RecPad` field-order invariance
python3 - "$TMP_DIR" << 'PY'
import sys
from pathlib import Path
d = Path(sys.argv[1])
ts = "type T0 = Int\n" + "".join(f"type T{i} = (T{i-1}, T{i-1})\n" for i in range(1, 10))
# Variant A: WrapPad -> Pad inside 32-variant Noise, Outer { noise, hit } vs { hit, noise }, with param closures
fields_wp = []
for i in range(32):
    bits = ["Bool" if (i >> j) & 1 else "Int" for j in range(5)]
    fields_wp.append(f"P{i}(WrapPad a (T9, " + ", ".join(bits) + "))")
defs_wp = (
    ts
    + "data Pad a b { Tag }\n"
    + "data WrapPad a b { p: Pad a b }\n"
    + "data Noise a { " + ", ".join(fields_wp) + " }\n"
)
for j, fs in enumerate(("noise: Noise a, hit: a", "hit: a, noise: Noise a")):
    (d / f"r6_wrappad_param_ok_{j}.sdr").write_text(
        defs_wp + f"data Outer a {{ {fs} }}\n"
        "pub def (Send (Outer (() ->[c] Int)), Send d) => demo(x: Outer (() ->[c] Int), g: () ->[d] Int): () ->[c] Int =\n"
        "    () -> g()\n"
        "def main(): Void = {\n"
        "    let f = demo(Outer { noise: P0(WrapPad { p: Tag }), hit: () -> 1 }, () -> 42);\n"
        "    let _ = f();\n"
        "    ()\n"
        "}\n"
    )
    (d / f"r6_wrappad_param_bad_{j}.sdr").write_text(
        defs_wp + f"data Outer a {{ {fs} }}\n"
        "pub def (Send (Outer (() ->[c] Int))) => demo(x: Outer (() ->[c] Int), g: () ->[d] Int): () ->[c] Int =\n"
        "    () -> g()\n"
        "def main(): Void = ()\n"
    )
    (d / f"r6_wrappad_cell_bad_{j}.sdr").write_text(
        defs_wp + f"data Outer a {{ {fs} }}\n"
        "pub def (Send (Outer (() ->[c] Int))) => demo(x: Outer (() ->[c] Int)): () ->[c] Int = {\n"
        "    let k = cell 0;\n    () -> @k\n}\n"
        "def main(): Void = ()\n"
    )

# Variant B: 32 direct fields of nested WrapPad2 -> WrapPad -> Pad + depth-2 Hit a on Outer (both orders)
rec_fields_wp2 = []
for i in range(32):
    bits = ["Bool" if (i >> j) & 1 else "Int" for j in range(5)]
    rec_fields_wp2.append(f"p{i}: WrapPad2 a (T9, " + ", ".join(bits) + ")")
defs_wp2 = (
    ts
    + "data Pad a b { Tag }\n"
    + "data WrapPad a b { p: Pad a b }\n"
    + "data WrapPad2 a b { w: WrapPad a b }\n"
    + "data Hit a { h: a }\n"
)
wp2_init = ", ".join(f"p{i}: WrapPad2 {{ w: WrapPad {{ p: Tag }} }}" for i in range(32))
for j, flist in enumerate((rec_fields_wp2 + ["hit: Hit a"], ["hit: Hit a"] + rec_fields_wp2)):
    (d / f"r6_wp2_direct_param_ok_{j}.sdr").write_text(
        defs_wp2 + "data Outer a { " + ", ".join(flist) + " }\n"
        "pub def (Send (Outer (() ->[c] Int)), Send d) => demo(x: Outer (() ->[c] Int), g: () ->[d] Int): () ->[c] Int =\n"
        "    () -> g()\n"
        "def main(): Void = {\n"
        f"    let f = demo(Outer {{ {wp2_init}, hit: Hit {{ h: () -> 1 }} }}, () -> 99);\n"
        "    let _ = f();\n"
        "    ()\n"
        "}\n"
    )
    (d / f"r6_wp2_direct_param_bad_{j}.sdr").write_text(
        defs_wp2 + "data Outer a { " + ", ".join(flist) + " }\n"
        "pub def (Send (Outer (() ->[c] Int))) => demo(x: Outer (() ->[c] Int), g: () ->[d] Int): () ->[c] Int =\n"
        "    () -> g()\n"
        "def main(): Void = ()\n"
    )

# Variant C: Recursive RecPad (not skipped by acyclic check) × 32 direct fields + depth-2 Hit a (canonical size-sorted level BFS)
rec_fields_rp = []
for i in range(32):
    bits = ["Bool" if (i >> j) & 1 else "Int" for j in range(5)]
    rec_fields_rp.append(f"p{i}: RecPad a (T9, " + ", ".join(bits) + ")")
defs_rp = (
    ts
    + "data RecPad a b { Tag, Loop(RecPad a b) }\n"
    + "data Hit a { h: a }\n"
)
rp_init = ", ".join(f"p{i}: Tag" for i in range(32))
for j, flist in enumerate((rec_fields_rp + ["hit: Hit a"], ["hit: Hit a"] + rec_fields_rp)):
    (d / f"r6_recpad_direct_param_ok_{j}.sdr").write_text(
        defs_rp + "data Outer a { " + ", ".join(flist) + " }\n"
        "pub def (Send (Outer (() ->[c] Int)), Send d) => demo(x: Outer (() ->[c] Int), g: () ->[d] Int): () ->[c] Int =\n"
        "    () -> g()\n"
        "def main(): Void = {\n"
        f"    let f = demo(Outer {{ {rp_init}, hit: Hit {{ h: () -> 1 }} }}, () -> 99);\n"
        "    let _ = f();\n"
        "    ()\n"
        "}\n"
    )
    (d / f"r6_recpad_direct_cell_bad_{j}.sdr").write_text(
        defs_rp + "data Outer a { " + ", ".join(flist) + " }\n"
        "pub def (Send (Outer (() ->[c] Int))) => demo(x: Outer (() ->[c] Int)): () ->[c] Int = {\n"
        "    let k = cell 0;\n    () -> @k\n}\n"
        "def main(): Void = ()\n"
    )

# Variant D: 24-level binary DAG of dead WrapPad (must stay O(depth) via relMemo, never 2^24)
dag_lines = ["data Pad a b { Tag }", "data W0 a b { p: Pad a b }"]
for k in range(1, 25):
    dag_lines.append(f"data W{k} a b {{ x: W{k-1} a b, y: W{k-1} a b }}")
dag_lines.append("pub def (Send (W24 (() ->[c] Int) Int)) => ok(w: W24 (() ->[c] Int) Int): () ->[c] Int = { let k = cell 0; () -> @k }")
dag_lines.append("def main(): Void = ()")
(d / "r6_dead_dag24_ok.sdr").write_text("\n".join(dag_lines) + "\n")
PY
for j in 0 1; do
    assert_check_ok "r6_wrappad_param_ok_$j" "$TMP_DIR/r6_wrappad_param_ok_$j.sdr"
    "$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r6_wrappad_param_ok_$j$EXE_EXT" "$TMP_DIR/r6_wrappad_param_ok_$j.sdr"
    "$TMP_DIR/r6_wrappad_param_ok_$j$EXE_EXT"
    PASS=$((PASS + 1))
    assert_check_err "r6_wrappad_param_bad_$j" "$TMP_DIR/r6_wrappad_param_bad_$j.sdr" "Unsatisfied constraint 'Send'"
    assert_check_err "r6_wrappad_cell_bad_$j" "$TMP_DIR/r6_wrappad_cell_bad_$j.sdr" "No instance of 'Send' for non-thread-safe type 'Cell Int'"
    assert_check_ok "r6_wp2_direct_param_ok_$j" "$TMP_DIR/r6_wp2_direct_param_ok_$j.sdr"
    "$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r6_wp2_direct_param_ok_$j$EXE_EXT" "$TMP_DIR/r6_wp2_direct_param_ok_$j.sdr"
    "$TMP_DIR/r6_wp2_direct_param_ok_$j$EXE_EXT"
    PASS=$((PASS + 1))
    assert_check_err "r6_wp2_direct_param_bad_$j" "$TMP_DIR/r6_wp2_direct_param_bad_$j.sdr" "Unsatisfied constraint 'Send'"
    assert_check_ok "r6_recpad_direct_param_ok_$j" "$TMP_DIR/r6_recpad_direct_param_ok_$j.sdr"
    "$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r6_recpad_direct_param_ok_$j$EXE_EXT" "$TMP_DIR/r6_recpad_direct_param_ok_$j.sdr"
    "$TMP_DIR/r6_recpad_direct_param_ok_$j$EXE_EXT"
    PASS=$((PASS + 1))
    assert_check_err "r6_recpad_direct_cell_bad_$j" "$TMP_DIR/r6_recpad_direct_cell_bad_$j.sdr" "No instance of 'Send' for non-thread-safe type 'Cell Int'"
done
python3 - "$SIDRA_BIN" "$TMP_DIR/r6_dead_dag24_ok.sdr" << 'PY'
import subprocess, sys, time
bin_path, f = sys.argv[1], sys.argv[2]
t0 = time.perf_counter()
r = subprocess.run([bin_path, "check", "--no-project", "--no-cache", f], capture_output=True, text=True, timeout=10)
dt = time.perf_counter() - t0
if r.returncode != 0 or dt > 3.0:
    print(f"FAIL [r6_dead_dag24_ok]: rc={r.returncode} dt={dt:.3f}s (limit 3.0s)\n{r.stdout}{r.stderr}", file=sys.stderr)
    sys.exit(1)
PY
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# 13. Astra Round 7 regressions: per-(ADT, paramIdx) linear reachability
#     (no 2^k parameter-bitmask blowup on recursive distinct-edge D or
#     non-recursive distinct-edge DAG W0..Wn; field-order, param-closure,
#     Cell negative, and single-reachable-leaf parity)
# ---------------------------------------------------------------------------
python3 - "$TMP_DIR" << 'PY'
import sys
from pathlib import Path
d = Path(sys.argv[1])

def make_rec_d(n: int, distinct_edges: bool, leaf: str = "") -> str:
    v = [f"p{i}" for i in range(2 * n)]
    right = v[1:] + ["Int"]
    left = right.copy()
    if distinct_edges:
        left[n - 1] = "Int"
    leaf_part = f", {leaf}" if leaf else ""
    return f"data D {' '.join(v)} {{ End{leaf_part}, L(D {' '.join(left)}), R(D {' '.join(right)}) }}\n"

# 13.1 18-layer recursive distinct-edge vs same-edge D (both field orders, pure/param/cell)
for kind, distinct in (("diff", True), ("same", False)):
    d_def = make_rec_d(18, distinct)
    d_args = " ".join(["Int"] * 18 + ["a"] * 18)
    for j, fs in enumerate((f"hit: a, noise: D {d_args}", f"noise: D {d_args}, hit: a")):
        (d / f"r7_rec18_{kind}_ok_{j}.sdr").write_text(
            d_def
            + f"data Outer a {{ {fs} }}\n"
            + "pub def (Send (Outer (() ->[c] Int))) => ok(w: Outer (() ->[c] Int)): () ->[c] Int = { let k = 1; () -> k }\n"
            + "def main(): Void = ()\n"
        )
        (d / f"r7_rec18_{kind}_param_ok_{j}.sdr").write_text(
            d_def
            + f"data Outer a {{ {fs} }}\n"
            + "pub def (Send (Outer (() ->[c] Int)), Send d) => ok(w: Outer (() ->[c] Int), g: () ->[d] Int): () ->[c] Int = () -> g()\n"
            + "def main(): Void = ()\n"
        )
        (d / f"r7_rec18_{kind}_param_bad_{j}.sdr").write_text(
            d_def
            + f"data Outer a {{ {fs} }}\n"
            + "pub def (Send (Outer (() ->[c] Int))) => bad(w: Outer (() ->[c] Int), g: () ->[d] Int): () ->[c] Int = () -> g()\n"
            + "def main(): Void = ()\n"
        )
        (d / f"r7_rec18_{kind}_cell_bad_{j}.sdr").write_text(
            d_def
            + f"data Outer a {{ {fs} }}\n"
            + "pub def (Send (Outer (() ->[c] Int))) => bad(w: Outer (() ->[c] Int)): () ->[c] Int = { let k = cell 1; () -> @k }\n"
            + "def main(): Void = ()\n"
        )

# 13.2 18-layer recursive distinct-edge D with NO `hit` (all params dropped in <=36 steps -> valid!)
d18_only = make_rec_d(18, True)
d18_args = " ".join(["Int"] * 18 + ["a"] * 18)
(d / "r7_rec18_nohit_ok.sdr").write_text(
    d18_only
    + f"data Outer a {{ noise: D {d18_args} }}\n"
    + "pub def (Send (Outer (() ->[c] Int))) => ok(w: Outer (() ->[c] Int)): () ->[c] Int = { let k = cell 1; () -> @k }\n"
    + "def main(): Void = ()\n"
)
d6_only = make_rec_d(6, True)
d6_only_args = " ".join(["Int"] * 6 + ["a"] * 6)
(d / "r7_rec6_nohit_ok.sdr").write_text(
    d6_only
    + f"data Outer a {{ noise: D {d6_only_args} }}\n"
    + "pub def (Send (Outer (() ->[c] Int))) => ok(w: Outer (() ->[c] Int)): () ->[c] Int = { let k = cell 1; () -> @k }\n"
    + "def main(): Void = { let _ = ok(Outer { noise: End }); () }\n"
)

# 13.3 Single reachable leaf on recursive D (n=6 without hit, and n=18 with hit in both orders)
d6_leaf = make_rec_d(6, True, "Hit(p0)")
d6_args = " ".join(["Int"] * 6 + ["a"] * 6)
(d / "r7_rec6_single_leaf_bad.sdr").write_text(
    d6_leaf
    + f"data Outer a {{ noise: D {d6_args} }}\n"
    + "pub def (Send (Outer (() ->[c] Int))) => bad(w: Outer (() ->[c] Int)): () ->[c] Int = { let k = cell 1; () -> @k }\n"
    + "def main(): Void = ()\n"
)
d18_leaf = make_rec_d(18, True, "Hit(p0)")
for j, fs in enumerate((f"hit: a, noise: D {d18_args}", f"noise: D {d18_args}, hit: a")):
    (d / f"r7_rec18_leaf_cell_bad_{j}.sdr").write_text(
        d18_leaf
        + f"data Outer a {{ {fs} }}\n"
        + "pub def (Send (Outer (() ->[c] Int))) => bad(w: Outer (() ->[c] Int)): () ->[c] Int = { let k = cell 1; () -> @k }\n"
        + "def main(): Void = ()\n"
    )

# 13.4 18-layer non-recursive distinct-edge vs same-edge DAG W0..W18 (no payload -> valid, <0.2s!)
def make_dag_w(n: int, distinct_edges: bool, leaf: str = "Tag") -> str:
    ps = [f"p{i}" for i in range(n)]
    lines = [f"data W0 {' '.join(ps)} {{ {leaf} }}"]
    for i in range(1, n + 1):
        alt = ps.copy()
        if distinct_edges:
            alt[i - 1] = "Int"
        lines.append(f"data W{i} {' '.join(ps)} {{ l: W{i-1} {' '.join(ps)}, r: W{i-1} {' '.join(alt)} }}")
    return "\n".join(lines) + "\n"

for kind, distinct in (("diff", True), ("same", False)):
    w_def = make_dag_w(18, distinct)
    w_args = " ".join(["a"] * 18)
    (d / f"r7_dag18_{kind}_ok.sdr").write_text(
        w_def
        + f"data Outer a {{ w: W18 {w_args} }}\n"
        + "pub def (Send (Outer (() ->[c] Int))) => ok(x: Outer (() ->[c] Int)): () ->[c] Int = { let k = cell 1; () -> @k }\n"
        + "def main(): Void = ()\n"
    )

# Single reachable leaf on non-recursive distinct-edge DAG W0..W6 (Leaf(p0) -> rejects Cell Int)
w6_leaf = make_dag_w(6, True, "Leaf(p0)")
w6_args = " ".join(["a"] * 6)
(d / "r7_dag6_single_leaf_bad.sdr").write_text(
    w6_leaf
    + f"data Outer a {{ w: W6 {w6_args} }}\n"
    + "pub def (Send (Outer (() ->[c] Int))) => bad(x: Outer (() ->[c] Int)): () ->[c] Int = { let k = cell 1; () -> @k }\n"
    + "def main(): Void = ()\n"
)
PY

# Timing + semantic verification for Round 7 cases at both SIDRA_JOBS=1 and SIDRA_JOBS=4
python3 - "$SIDRA_BIN" "$TMP_DIR" << 'PY'
import os, subprocess, sys, time
from pathlib import Path
bin_path, d = sys.argv[1], Path(sys.argv[2])
cases = [
    ("r7_rec18_diff_ok_0", 0, "", 2.0),
    ("r7_rec18_diff_ok_1", 0, "", 2.0),
    ("r7_rec18_same_ok_0", 0, "", 2.0),
    ("r7_rec18_same_ok_1", 0, "", 2.0),
    ("r7_rec18_diff_param_ok_0", 0, "", 2.0),
    ("r7_rec18_diff_param_ok_1", 0, "", 2.0),
    ("r7_rec18_same_param_ok_0", 0, "", 2.0),
    ("r7_rec18_same_param_ok_1", 0, "", 2.0),
    ("r7_rec18_diff_param_bad_0", 1, "Unsatisfied constraint 'Send'", 2.0),
    ("r7_rec18_diff_param_bad_1", 1, "Unsatisfied constraint 'Send'", 2.0),
    ("r7_rec18_same_param_bad_0", 1, "Unsatisfied constraint 'Send'", 2.0),
    ("r7_rec18_same_param_bad_1", 1, "Unsatisfied constraint 'Send'", 2.0),
    ("r7_rec18_diff_cell_bad_0", 1, "No instance of 'Send' for non-thread-safe type 'Cell Int'", 2.0),
    ("r7_rec18_diff_cell_bad_1", 1, "No instance of 'Send' for non-thread-safe type 'Cell Int'", 2.0),
    ("r7_rec18_same_cell_bad_0", 1, "No instance of 'Send' for non-thread-safe type 'Cell Int'", 2.0),
    ("r7_rec18_same_cell_bad_1", 1, "No instance of 'Send' for non-thread-safe type 'Cell Int'", 2.0),
    ("r7_rec18_nohit_ok", 0, "", 2.0),
    ("r7_rec6_single_leaf_bad", 1, "No instance of 'Send' for non-thread-safe type 'Cell Int'", 2.0),
    ("r7_rec18_leaf_cell_bad_0", 1, "No instance of 'Send' for non-thread-safe type 'Cell Int'", 2.0),
    ("r7_rec18_leaf_cell_bad_1", 1, "No instance of 'Send' for non-thread-safe type 'Cell Int'", 2.0),
    ("r7_dag18_diff_ok", 0, "", 2.0),
    ("r7_dag18_same_ok", 0, "", 2.0),
    ("r7_dag6_single_leaf_bad", 1, "No instance of 'Send' for non-thread-safe type 'Cell Int'", 2.0),
]
for jobs in ("1", "4"):
    env = dict(os.environ)
    env["SIDRA_JOBS"] = jobs
    for name, want_rc, msg, max_s in cases:
        f = d / f"{name}.sdr"
        t0 = time.perf_counter()
        r = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(f)],
                           capture_output=True, text=True, env=env, timeout=5)
        dt = time.perf_counter() - t0
        out = r.stdout + r.stderr
        if (r.returncode == 0) != (want_rc == 0) or (msg and msg not in out):
            print(f"FAIL [{name} jobs={jobs}]: rc={r.returncode} want_rc={want_rc} msg='{msg}'\n{out}", file=sys.stderr)
            sys.exit(1)
        if dt > max_s:
            print(f"FAIL [{name} jobs={jobs} perf]: took {dt:.3f}s > {max_s}s", file=sys.stderr)
            sys.exit(1)
PY
PASS=$((PASS + 1))
"$SIDRA_BIN" --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r7_rec6_nohit_ok$EXE_EXT" "$TMP_DIR/r7_rec6_nohit_ok.sdr"
"$TMP_DIR/r7_rec6_nohit_ok$EXE_EXT"
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# 14. Astra Round 8 regressions: cache-before-budget + canonical field order
#     (Burn a with T14 a + noise: T10 b must pass in both orders, jobs=1/4, check & -e)
# ---------------------------------------------------------------------------
python3 - "$TMP_DIR" << 'PY'
import sys
from pathlib import Path
d = Path(sys.argv[1])
ts = "data Pad a { Tag }\ntype T0 a = Pad a\n" + "".join(
    f"type T{i} a = (T{i-1} a, T{i-1} a)\n" for i in range(1, 15)
)
body = (
    "pub def (Send (Outer (() ->[c] Int) (() ->[d] Int))) => demo(w: Outer (() ->[c] Int) (() ->[d] Int)): (() ->[c] Int, () ->[d] Int) = {\n"
    "    let k = 1;\n"
    "    let m = cell 1;\n"
    "    (() -> k, () -> @m)\n"
    "}\n"
    "def main(): Void = ()\n"
)
(d / "r8_burn_warm_first_ok.sdr").write_text(
    ts + "data Burn a { dry: T14 a }\ndata Outer a b { hit: a, warm: Burn a, noise: T10 b }\n" + body
)
(d / "r8_burn_noise_first_ok.sdr").write_text(
    ts + "data Burn a { dry: T14 a }\ndata Outer a b { hit: a, noise: T10 b, warm: Burn a }\n" + body
)
# Distinct Pad1/Pad2 order-invariance parity (both orders must yield identical verdict)
ts2 = (
    "data Pad1 a { Tag1 }\ndata Pad2 a { Tag2 }\n"
    "type A0 a = Pad1 a\n" + "".join(f"type A{i} a = (A{i-1} a, A{i-1} a)\n" for i in range(1, 15))
    + "type B0 a = Pad2 a\n" + "".join(f"type B{i} a = (B{i-1} a, B{i-1} a)\n" for i in range(1, 11))
)
(d / "r8_distinct_pad_order0.sdr").write_text(
    ts2 + "data Burn a { dry: A14 a }\ndata Outer a b { hit: a, warm: Burn a, noise: B10 b }\n" + body
)
(d / "r8_distinct_pad_order1.sdr").write_text(
    ts2 + "data Burn a { dry: A14 a }\ndata Outer a b { hit: a, noise: B10 b, warm: Burn a }\n" + body
)
PY
python3 - "$SIDRA_BIN" "$TMP_DIR" << 'PY'
import os, subprocess, sys, time
from pathlib import Path
bin_path, d = sys.argv[1], Path(sys.argv[2])
for jobs in ("1", "4"):
    env = dict(os.environ, SIDRA_JOBS=jobs)
    for name in ("r8_burn_warm_first_ok", "r8_burn_noise_first_ok"):
        f = d / f"{name}.sdr"
        t0 = time.perf_counter()
        rc_chk = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(f)],
                                capture_output=True, text=True, env=env, timeout=5)
        dt = time.perf_counter() - t0
        if rc_chk.returncode != 0 or dt > 2.0:
            print(f"FAIL [{name} check jobs={jobs}]: rc={rc_chk.returncode} dt={dt:.3f}s\n{rc_chk.stdout}{rc_chk.stderr}", file=sys.stderr)
            sys.exit(1)
        rc_ir = subprocess.run([bin_path, "--no-project", "--no-cache", "-e", "-o", str(d / f"{name}_j{jobs}.ll"), str(f)],
                               capture_output=True, text=True, env=env, timeout=5)
        if rc_ir.returncode != 0:
            print(f"FAIL [{name} -e jobs={jobs}]: rc={rc_ir.returncode}\n{rc_ir.stdout}{rc_ir.stderr}", file=sys.stderr)
            sys.exit(1)
    r0 = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(d / "r8_distinct_pad_order0.sdr")],
                        capture_output=True, text=True, env=env, timeout=5)
    r1 = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(d / "r8_distinct_pad_order1.sdr")],
                        capture_output=True, text=True, env=env, timeout=5)
    if r0.returncode != r1.returncode:
        print(f"FAIL [r8_distinct_pad_order_parity jobs={jobs}]: order0 rc={r0.returncode} vs order1 rc={r1.returncode}\n{r0.stderr}\n---\n{r1.stderr}", file=sys.stderr)
        sys.exit(1)
PY
PASS=$((PASS + 1))

# ============================================================================
# Pass 6/7 O(N^2) Cleanup Regressions:
#   - `deferredTopTailRev` O(1) tail accumulation + `listRev` splice preserves
#     exact FIFO diagnostic order (`String` before `Bool`) across SIDRA_JOBS=1/4
#     and rolls back cleanly on Pass 6 def errors.
#   - `ensureCallersMap` shared across Pass 7 letFwd + forward-cap rechecks
#     with `parFreeRefsArrOpt` reuse preserves forward caller propagation.
# ============================================================================
python3 - "$SIDRA_BIN" "$TMP_DIR" << 'PY'
import os, subprocess, sys
from pathlib import Path

bin_path, d = sys.argv[1], Path(sys.argv[2])

# 1. FIFO diagnostic order on deferredTopWanted (`String` before `Bool`)
fifo_fp = d / "p6_deferred_fifo.sdr"
fifo_fp.write_text(
    "pub auto concept Pod a {}\n"
    "instance !Pod String\n"
    "instance !Pod Bool\n"
    "pub def (Pod a) => need(x: a): Int = 1\n"
    "def f1(x) = need(mkStr(x))\n"
    "def f2(x) = need(mkBool(x))\n"
    "def mkStr(x) = \"hi\"\n"
    "def mkBool(x) = true\n"
    "def main(): Void = { let _ = f1(0) + f2(0); () }\n"
)
for jobs in ("1", "4"):
    env = dict(os.environ, SIDRA_JOBS=jobs)
    for mode_args in (["check", "--no-project", "--no-cache", str(fifo_fp)],
                      ["--no-project", "--no-cache", "-e", "-o", str(d / f"p6_fifo_j{jobs}.ll"), str(fifo_fp)]):
        r = subprocess.run([bin_path] + mode_args, capture_output=True, text=True, env=env, timeout=15)
        if r.returncode == 0 or "String" not in r.stderr:
            print(f"FAIL [p6_deferred_fifo jobs={jobs} mode={mode_args[0]}]: expected first deferred error on String, got:\n{r.stderr}", file=sys.stderr)
            sys.exit(1)

# 2. Shared ensureCallersMap across letFwd + forward-cap recheck (both declaration orders, jobs=1/4)
fwd_body_a = (
    "def caller(x) = mid(x)\n"
    "def mid(x) = { let f = y -> leaf(y); f(x) }\n"
    "def leaf(x: Int): Int = {\n"
    "    let c = cell x;\n"
    "    @c\n"
    "}\n"
    "def main(): Void = { let _ = caller(1); () }\n"
)
fwd_body_b = (
    "def leaf(x: Int): Int = {\n"
    "    let c = cell x;\n"
    "    @c\n"
    "}\n"
    "def mid(x) = { let f = y -> leaf(y); f(x) }\n"
    "def caller(x) = mid(x)\n"
    "def main(): Void = { let _ = caller(1); () }\n"
)
for name, src in [("p7_callers_fwd", fwd_body_a), ("p7_callers_rev", fwd_body_b)]:
    fp = d / f"{name}.sdr"
    fp.write_text(src)
    for jobs in ("1", "4"):
        env = dict(os.environ, SIDRA_JOBS=jobs)
        r = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(fp)],
                           capture_output=True, text=True, env=env, timeout=15)
        if r.returncode != 0:
            print(f"FAIL [{name} jobs={jobs}]: {r.stderr}", file=sys.stderr)
            sys.exit(1)
PY
PASS=$((PASS + 1))
fi

if [ "$SIDRA_TEST_PART" = "all" ]; then
    echo "PASS [auto_concept_step2]: all $PASS checks passed (directional capability flow, ADT variance, strong->weak E2E, weak->strong rejection, invariant containers, contravariance, ScopedPtr escape, decl-order independence, cross-module .sdri, SIDRA_JOBS=1/4 parity & Astra R1/R2/R3/R4/R5/R6/R7/R8 regressions)"
else
    echo "PASS [auto_concept_step2 part $SIDRA_TEST_PART/3]: all $PASS checks passed!"
fi

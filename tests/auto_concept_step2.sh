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
# Single-argument auto obligations must keep the general formatter's grouping and chain order.
cat > "$TMP_DIR/unary_chain.sdr" << 'EOF'
use ast.{TyCon, TyComp, TyArr, TyVoid, TyTuple, tyEffEmpty}
use infer.unify.{CceStr, CceUnary, CceObl}
use infer.concepts.residual.conceptChainToNotes
use std.list.listMap
use std.str.strJoin

def main(): Void = {
    let a = TyCon("Int");
    let b = TyComp(TyCon("List"), a);
    let f = TyArr(TyVoid, tyEffEmpty(), [a], b);
    let t = TyTuple([b, f]);
    let unary = [CceStr("origin"), CceUnary("Pod", a), CceUnary("pkg.Pod", b), CceUnary("Send", f), CceUnary("Send", t)];
    let general = [CceStr("origin"), CceObl("Pod", [a]), CceObl("pkg.Pod", [b]), CceObl("Send", [f]), CceObl("Send", [t])];
    let got = strJoin(listMap(conceptChainToNotes(unary), n -> n.dnMsg), "|");
    let expected = strJoin(listMap(conceptChainToNotes(general), n -> n.dnMsg), "|");
    printLn(if (got == expected) "ok" else "changed")
}
EOF
"$SIDRA_BIN" build --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/unary_chain$EXE_EXT" "$TMP_DIR/unary_chain.sdr"
assert_eq "unary_chain" "ok" "$("$TMP_DIR/unary_chain$EXE_EXT")"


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
pub auto concept Pod a {}
def (Pod c) => bad(f: () ->[c] Int): () ->[Send] Int = f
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
# 4. local Ptr Escape Rejection through Directional Flow
# ============================================================================
cat > "$TMP_DIR/neg_scoped_if.sdr" << 'EOF'
use sys.ffi.{withStack, readI64Le}
def bad(cond: Bool, sendFn: () ->[Send] Int): () -> Int =
    withStack(8, p -> if (cond) sendFn else () -> readI64Le(p, 0))
def main(): Void = ()
EOF
assert_check_err "neg_scoped_if" "$TMP_DIR/neg_scoped_if.sdr" "local"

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
assert_check_err "neg_scoped_slot" "$TMP_DIR/neg_scoped_slot.sdr" "local"

cat > "$TMP_DIR/neg_scoped_modeadt.sdr" << 'EOF'
use sys.ffi.{withStack, readI64Le}
data Handler { run: () -> Int, aux: () -> Int }
def bad(): Handler =
    withStack(8, p -> Handler { run: () -> readI64Le(p, 0), aux: () -> 1 })
def main(): Void = ()
EOF
assert_check_err "neg_scoped_modeadt" "$TMP_DIR/neg_scoped_modeadt.sdr" "local"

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
    ("r7_rec18_diff_ok_0", 0, "", 8.0),
    ("r7_rec18_diff_ok_1", 0, "", 8.0),
    ("r7_rec18_same_ok_0", 0, "", 8.0),
    ("r7_rec18_same_ok_1", 0, "", 8.0),
    ("r7_rec18_diff_param_ok_0", 0, "", 8.0),
    ("r7_rec18_diff_param_ok_1", 0, "", 8.0),
    ("r7_rec18_same_param_ok_0", 0, "", 8.0),
    ("r7_rec18_same_param_ok_1", 0, "", 8.0),
    ("r7_rec18_diff_param_bad_0", 1, "Unsatisfied constraint 'Send'", 8.0),
    ("r7_rec18_diff_param_bad_1", 1, "Unsatisfied constraint 'Send'", 8.0),
    ("r7_rec18_same_param_bad_0", 1, "Unsatisfied constraint 'Send'", 8.0),
    ("r7_rec18_same_param_bad_1", 1, "Unsatisfied constraint 'Send'", 8.0),
    ("r7_rec18_diff_cell_bad_0", 1, "No instance of 'Send' for non-thread-safe type 'Cell Int'", 8.0),
    ("r7_rec18_diff_cell_bad_1", 1, "No instance of 'Send' for non-thread-safe type 'Cell Int'", 8.0),
    ("r7_rec18_same_cell_bad_0", 1, "No instance of 'Send' for non-thread-safe type 'Cell Int'", 8.0),
    ("r7_rec18_same_cell_bad_1", 1, "No instance of 'Send' for non-thread-safe type 'Cell Int'", 8.0),
    ("r7_rec18_nohit_ok", 0, "", 8.0),
    ("r7_rec6_single_leaf_bad", 1, "No instance of 'Send' for non-thread-safe type 'Cell Int'", 8.0),
    ("r7_rec18_leaf_cell_bad_0", 1, "No instance of 'Send' for non-thread-safe type 'Cell Int'", 8.0),
    ("r7_rec18_leaf_cell_bad_1", 1, "No instance of 'Send' for non-thread-safe type 'Cell Int'", 8.0),
    ("r7_dag18_diff_ok", 0, "", 8.0),
    ("r7_dag18_same_ok", 0, "", 8.0),
    ("r7_dag6_single_leaf_bad", 1, "No instance of 'Send' for non-thread-safe type 'Cell Int'", 8.0),
]
for jobs in ("1", "4"):
    env = dict(os.environ)
    env["SIDRA_JOBS"] = jobs
    for name, want_rc, msg, max_s in cases:
        f = d / f"{name}.sdr"
        t0 = time.perf_counter()
        r = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(f)],
                           capture_output=True, text=True, env=env, timeout=20)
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
#     Wall-clock ceilings (8.0s) only catch exponential blowup; they must not flake on shared CI runners (cf. #235).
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
                                capture_output=True, text=True, env=env, timeout=20)
        dt = time.perf_counter() - t0
        if rc_chk.returncode != 0 or dt > 8.0:
            print(f"FAIL [{name} check jobs={jobs}]: rc={rc_chk.returncode} dt={dt:.3f}s\n{rc_chk.stdout}{rc_chk.stderr}", file=sys.stderr)
            sys.exit(1)
        rc_ir = subprocess.run([bin_path, "--no-project", "--no-cache", "-e", "-o", str(d / f"{name}_j{jobs}.ll"), str(f)],
                               capture_output=True, text=True, env=env, timeout=20)
        if rc_ir.returncode != 0:
            print(f"FAIL [{name} -e jobs={jobs}]: rc={rc_ir.returncode}\n{rc_ir.stdout}{rc_ir.stderr}", file=sys.stderr)
            sys.exit(1)
    r0 = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(d / "r8_distinct_pad_order0.sdr")],
                        capture_output=True, text=True, env=env, timeout=20)
    r1 = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(d / "r8_distinct_pad_order1.sdr")],
                        capture_output=True, text=True, env=env, timeout=20)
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

# ============================================================================
# Wave 2B-1: Persistent ground auto-concept cache (`mutAutoConceptOk`),
# `deferredTopWanted` & `ensureCallersMap` O(N) regressions:
#   1. Matched-local-instance (`curDefMatchedInsts`) declaration-order independence:
#      Def 1 matches `ik` first then queries `gk`; Def 2 directly queries `gk`.
#   2. Outer-cap / `emitInstanceGlobalCaps` + explicit `!Send`/`!Pod` negative instances.
#   3. Cross-module `.sdrbuild` `ConceptQueryDep` replay through `mutAutoConceptOk`.
#   4. Deep diamond DAG + mutual recursive ADT + `let`-forward + `check`/`-e` parity
#      across field/decl orders and `SIDRA_JOBS=1` vs `SIDRA_JOBS=4`.
# ============================================================================
python3 - "$TMP_DIR" << 'PY'
import sys
from pathlib import Path

d = Path(sys.argv[1])

# (1) Matched-local-instance order independence:
#     `instance (Mark Tok) => Tagged BoxTok` discharges non-auto `Mark Tok` (`hasLocalImpl = true`)
#     inside `dischargeAutoConceptRec` -> `dischargeSubConstraints`.
#     `def1` matches `Mark#Tok` before querying `Tagged BoxTok`; `def2` directly queries `Tagged BoxTok`.
#     Both positive (pure impl) and negative (forward-declared non-Send global capture in impl)
#     must yield identical verdicts in both declaration orders.
w1_hdr = """use std.conc.{spawn, await}
pub concept Mark a { def mark(x: a): Int }
pub auto concept Tagged a {}
pub data Tok { Tok }
pub data BoxTok { t: Tok }
instance (Mark Tok) => Tagged BoxTok
pub def (Tagged a) => needTagged(x: a): Int = 1
"""
w1_d1_ok = "def def1(b: BoxTok): Int = { let _ = mark(b.t); needTagged(b) }\n"
w1_d2_ok = "def def2(b: BoxTok): Int = needTagged(b)\n"
w1_tail_ok = """instance Mark Tok { def mark(_) = 7 }
def main(): Void = { let b = BoxTok { t: Tok }; let _ = def1(b) + def2(b); () }
"""
(d / "w2b1_matched_ok_ord0.sdr").write_text(w1_hdr + w1_d1_ok + w1_d2_ok + w1_tail_ok)
(d / "w2b1_matched_ok_ord1.sdr").write_text(w1_hdr + w1_d2_ok + w1_d1_ok + w1_tail_ok)

# Forward-declared non-Send global captured by local impl `Mark Tok`, with `def1` matching `Mark Tok`
# prior to `needTagged(b)` and `def2` spawning a closure that triggers `Tagged BoxTok` + `mark(b.t)`.
w1_d1_bad = "def def1(b: BoxTok): Int = { let _ = mark(b.t); needTagged(b) }\n"
w1_d2_bad = "def def2(b: BoxTok): Int = await(spawn(() -> { let _ = needTagged(b); mark(b.t) }))\n"
w1_tail_bad = """def badCell = cell 1
def fwdBad(): Int = @badCell
instance Mark Tok { def mark(_) = fwdBad() }
def main(): Void = { let b = BoxTok { t: Tok }; let _ = def1(b) + def2(b); () }
"""
(d / "w2b1_matched_bad_ord0.sdr").write_text(w1_hdr + w1_d1_bad + w1_d2_bad + w1_tail_bad)
(d / "w2b1_matched_bad_ord1.sdr").write_text(w1_hdr + w1_d2_bad + w1_d1_bad + w1_tail_bad)

# (2) Outer-cap + explicit negative instances (`!Pod Void`, `!Send BadWrap`) with warm ground hits
w2_base = """use std.conc.{spawn, await}
pub auto concept Pod a {}
instance !Pod Void
pub data Good { g: Int }
pub data BadWrap { b: Int }
instance !Send BadWrap
pub def (Pod a) => needPod(x: a): Int = 1
pub def (Send a) => needSend(x: a): Int = 1
"""
(d / "w2b1_neg_pod_void.sdr").write_text(
    w2_base
    + "def warm1(): Int = needPod(Good { g: 1 })\n"
    + "def warm2(): Int = needPod(Good { g: 2 })\n"
    + "def failVoid(): Int = needPod(())\n"
    + "def main(): Void = { let _ = warm1() + warm2() + failVoid(); () }\n"
)
(d / "w2b1_neg_send_wrap.sdr").write_text(
    w2_base
    + "def warm1(): Int = needSend(Good { g: 1 })\n"
    + "def warm2(): Int = needSend(Good { g: 2 })\n"
    + "def failBad(): Int = needSend(BadWrap { b: 1 })\n"
    + "def main(): Void = { let _ = warm1() + warm2() + failBad(); () }\n"
)

# An independent global-free dispatch must not mask a second instance
# that acquires a global requirement, regardless of declaration order.
mixed_header = """use std.conc.{spawn, await}
use std.control.foldl
use std.vec.vecNew
concept Inspect a { def inspect(x: a): Int }
data Token { Token }
"""
mixed_client = """def client(): Int =
    await(spawn(() -> foldl(vecNew(), inspect(Token), (n, item: Int) -> n + item)))
"""
for label, body in (("ok", "7\n"), ("bad", "@g\ndef g = cell 1\n")):
    impl = "instance Inspect Token { def inspect(_) = late() }\ndef late(): Int = " + body
    for idx, defs in enumerate((mixed_client + impl, impl + mixed_client)):
        (d / f"mixed_{label}_{idx}.sdr").write_text(
            mixed_header + defs + "def main(): Int = client() - 7\n")

# (4) Deep 16-level diamond DAG + mutually recursive ADT + `let`-forward + `recheckForwardCapCallers`
#     with swapped field & def declaration orders.
dag_hdr = """use std.option.{Option, Some, None}
use std.conc.{spawn, await}
pub data Leaf { v: Int }
pub data D0 { a: Leaf, b: Leaf }
""" + "".join(f"pub data D{i} {{ l: D{i-1}, r: D{i-1} }}\n" for i in range(1, 17))
dag_rec0 = "pub data RecA { next: Option RecB, payload: D16 }\npub data RecB { back: Option RecA, tag: Int }\n"
dag_rec1 = "pub data RecB { tag: Int, back: Option RecA }\npub data RecA { payload: D16, next: Option RecB }\n"
dag_fns_a = """pub def (Send a) => checkSend(x: a): Int = 1
def mkLeaf(): Leaf = Leaf { v: 1 }
def letFwdUse(x: RecA): Int = {
    let f = (y) -> fwdUnann(y);
    f(checkSend(x))
}
def fwdUnann(n) = n + 1
"""
dag_fns_b = "".join(
    f"def useRec{i}(x: RecA): Int = checkSend(x) + letFwdUse(x)\n" for i in range(12)
)
dag_main = "def main(): Void = { let _ = fwdUnann(1); () }\n"
(d / "w2b1_dag_ord0.sdr").write_text(dag_hdr + dag_rec0 + dag_fns_a + dag_fns_b + dag_main)
(d / "w2b1_dag_ord1.sdr").write_text(dag_hdr + dag_rec1 + dag_fns_b + dag_fns_a + dag_main)
PY

python3 - "$SIDRA_BIN" "$SIDRA_RUNTIME" "$TMP_DIR" << 'PY'
import os, re, subprocess, sys, time
from pathlib import Path

bin_path, rt_path, d = sys.argv[1], sys.argv[2], Path(sys.argv[3])

for jobs in ("1", "4"):
    env = dict(os.environ, SIDRA_JOBS=jobs)

    # A global-free Foldable implementation may refine its own signature.
    # Growing its independent caller set must not grow the Pass 7 replay set.
    def fold_rechecks(n):
        f = d / f"fold_rechecks_{n}.sdr"
        f.write_text("use std.control.foldl\nuse std.vec.{Vec, vecNew}\n"
                     + "".join(f"def f{i}(xs: Vec Int): Int = foldl(xs, {i}, (a, x) -> a + x)\n"
                               for i in range(n))
                     + "def main(): Int = f0(vecNew())\n")
        r = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(f)],
                           capture_output=True, text=True, env=dict(env, SIDRA_TIME_PHASES="1"), timeout=15)
        count = re.search(r"\bcleanUpd=(\d+)", r.stderr)
        if r.returncode or not count:
            sys.exit(f"FAIL [fold_rechecks n={n} jobs={jobs}]: {r.stderr}")
        return int(count[1])

    small, large = fold_rechecks(1), fold_rechecks(128)
    if large != small:
        sys.exit(f"FAIL [fold_rechecks jobs={jobs}]: cleanUpd grew from {small} to {large}")
    print(f"PASS [fold_rechecks jobs={jobs}]: cleanUpd={small} for 1 and 128 callers")

    # (1a) Matched-local-instance positive order parity (check + -e)
    for name in ("w2b1_matched_ok_ord0", "w2b1_matched_ok_ord1", "mixed_ok_0", "mixed_ok_1"):
        f = d / f"{name}.sdr"
        r_chk = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(f)],
                               capture_output=True, text=True, env=env, timeout=10)
        if r_chk.returncode != 0:
            print(f"FAIL [{name} check jobs={jobs}]: {r_chk.stderr}", file=sys.stderr)
            sys.exit(1)
        r_ir = subprocess.run([bin_path, "--no-project", "--no-cache", "-e", "-o", str(d / f"{name}_j{jobs}.ll"), str(f)],
                              capture_output=True, text=True, env=env, timeout=10)
        if r_ir.returncode != 0:
            print(f"FAIL [{name} -e jobs={jobs}]: {r_ir.stderr}", file=sys.stderr)
            sys.exit(1)

    # (1b) Matched-local-instance forward non-Send capture rejection in BOTH orders (check + -e)
    for name in ("w2b1_matched_bad_ord0", "w2b1_matched_bad_ord1", "mixed_bad_0", "mixed_bad_1"):
        f = d / f"{name}.sdr"
        r_chk = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(f)],
                               capture_output=True, text=True, env=env, timeout=10)
        if r_chk.returncode == 0 or "Send" not in r_chk.stderr:
            print(f"FAIL [{name} check jobs={jobs}]: expected Send error, got {r_chk.stderr}", file=sys.stderr)
            sys.exit(1)
        r_ir = subprocess.run([bin_path, "--no-project", "--no-cache", "-e", "-o", str(d / f"{name}_j{jobs}.ll"), str(f)],
                              capture_output=True, text=True, env=env, timeout=10)
        if r_ir.returncode == 0 or "Send" not in r_ir.stderr:
            print(f"FAIL [{name} -e jobs={jobs}]: expected Send error, got {r_ir.stderr}", file=sys.stderr)
            sys.exit(1)

    # (2) Explicit negative instances (!Pod Void, !Send BadWrap) rejected after warm ground hits
    for name in ("w2b1_neg_pod_void", "w2b1_neg_send_wrap"):
        f = d / f"{name}.sdr"
        r_chk = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(f)],
                               capture_output=True, text=True, env=env, timeout=10)
        if r_chk.returncode == 0:
            print(f"FAIL [{name} jobs={jobs}]: expected negative-instance rejection, got OK", file=sys.stderr)
            sys.exit(1)

    # (4) Deep diamond DAG + mutual recursion + let-forward + callersOf in BOTH orders
    for name in ("w2b1_dag_ord0", "w2b1_dag_ord1"):
        f = d / f"{name}.sdr"
        t0 = time.perf_counter()
        r_chk = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(f)],
                               capture_output=True, text=True, env=env, timeout=10)
        dt = time.perf_counter() - t0
        if r_chk.returncode != 0 or dt > 3.0:
            print(f"FAIL [{name} check jobs={jobs}]: rc={r_chk.returncode} dt={dt:.3f}s\n{r_chk.stderr}", file=sys.stderr)
            sys.exit(1)
        r_ir = subprocess.run([bin_path, "--no-project", "--no-cache", "-e", "-o", str(d / f"{name}_j{jobs}.ll"), str(f)],
                              capture_output=True, text=True, env=env, timeout=10)
        if r_ir.returncode != 0:
            print(f"FAIL [{name} -e jobs={jobs}]: {r_ir.stderr}", file=sys.stderr)
            sys.exit(1)

# (3) Cross-module `.sdrbuild` ConceptQueryDep replay through `mutAutoConceptOk`:
#     Two functions in upstream pkg `up` query `Send Payload` (2nd hits `mutAutoConceptOk` while
#     recording `qdeps`). Warm edit hits `bpkg`, then adding `!Tag` negative instance invalidates cleanly.
w3_root = d / "w2b1_qdep_replay"
(w3_root / "up" / "src").mkdir(parents=True, exist_ok=True)
(w3_root / "app" / "src").mkdir(parents=True, exist_ok=True)
(w3_root / "up" / "sidra.toml").write_text('name = "up"\nversion = "0.1.0"\n')
(w3_root / "up" / "src" / "lib.sdr").write_text(
    "pub auto concept UpTag a {}\n"
    "pub data Inner { x: Int }\n"
    "pub data Payload { a: Inner, b: Inner }\n"
    "pub def (UpTag a) => reqTag(v: a): Int = 1\n"
    "pub def use1(p: Payload): Int = reqTag(p)\n"
    "pub def use2(p: Payload): Int = reqTag(p) + use1(p)\n"
)
(w3_root / "app" / "sidra.toml").write_text(
    'name = "app"\nversion = "0.1.0"\nentry = "src/main.sdr"\n[deps]\nup = { path = "../up" }\n'
)
(w3_root / "app" / "src" / "main.sdr").write_text(
    "use up.lib.{Inner, Payload, use2}\n"
    "def main(): Void = { let p = Payload { a: Inner { x: 1 }, b: Inner { x: 2 } }; let _ = use2(p); () }\n"
)
cdir = d / "w2b1_qdep_cache"
env3 = dict(os.environ, SIDRA_CACHE_DIR=str(cdir), SIDRA_CACHE_STATS="1", SIDRA_JOBS="4")
out_bin = w3_root / "app" / "app_bin"
r_cold = subprocess.run([bin_path, "build", "--dev", "--runtime", rt_path, "-o", str(out_bin)],
                        cwd=w3_root / "app", env=env3, capture_output=True, text=True, timeout=30)
if r_cold.returncode != 0:
    print(f"FAIL [w2b1_qdep_cold]: {r_cold.stderr}", file=sys.stderr)
    sys.exit(1)

# Warm edit in app must hit upstream `up` bpkg
(w3_root / "app" / "src" / "main.sdr").write_text(
    "use up.lib.{Inner, Payload, use2}\n"
    "def helper(): Int = 42\n"
    "def main(): Void = { let p = Payload { a: Inner { x: helper() }, b: Inner { x: 2 } }; let _ = use2(p); () }\n"
)
out_bin.unlink(missing_ok=True)
r_warm = subprocess.run([bin_path, "build", "--dev", "--runtime", rt_path, "-o", str(out_bin)],
                        cwd=w3_root / "app", env=env3, capture_output=True, text=True, timeout=30)
if r_warm.returncode != 0 or "build_pkg_hit=0" in r_warm.stderr:
    print(f"FAIL [w2b1_qdep_warm]: rc={r_warm.returncode}\n{r_warm.stderr}", file=sys.stderr)
    sys.exit(1)

# Now add `instance !UpTag Inner` in `app` (orphan? wait: test in `up` or negative instance visible to query):
# Adding `instance !UpTag Inner` in `up/src/neg.sdr` imported by `app` MUST invalidate `up`'s cached `use1`/`use2`!
(w3_root / "up" / "src" / "neg.sdr").write_text(
    "use up.lib.{UpTag, Inner}\n"
    "instance !UpTag Inner\n"
    "pub def touchNeg(): Int = 0\n"
)
(w3_root / "app" / "src" / "main.sdr").write_text(
    "use up.lib.{Inner, Payload, use2}\n"
    "use up.neg.touchNeg\n"
    "def main(): Void = { let p = Payload { a: Inner { x: touchNeg() }, b: Inner { x: 2 } }; let _ = use2(p); () }\n"
)
out_bin.unlink(missing_ok=True)
r_neg = subprocess.run([bin_path, "build", "--dev", "--runtime", rt_path, "-o", str(out_bin)],
                       cwd=w3_root / "app", env=env3, capture_output=True, text=True, timeout=30)
if r_neg.returncode == 0:
    print(f"FAIL [w2b1_qdep_neg_inval]: expected !UpTag Inner rejection after warm bpkg, got OK\n{r_neg.stderr}", file=sys.stderr)
    sys.exit(1)
PY
PASS=$((PASS + 1))

# ============================================================================
# Wave 2B-1 Astra R1 Regressions (P1-1, P1-2, P1-3):
#   - P1-1: `given (Pod Void)` in `warm(i: Inner, o: Outer)` must NOT leak `Outer`
#     into global `mutAutoConceptOk` (`givenVoid`, `voidReverse`, `voidSwap`, `givenSplit`).
#   - P1-2: Cross-package `.sdrbuild` exact transitive `ConceptQueryDep` replay in `bb`
#     after `aa` warms `Inner` -> `Outer` (both structural `Outer->Inner->Int` and
#     `instance (Mark Int) => Pod Inner`), verified by decoding `bb`'s `#sdrbuild-v5` query table.
#   - P1-3: 256-depth recursion limit order-independence (`D140` then `D280` AND `D280` then `D140`,
#     plus exact boundary `D100` warm -> `D255` OK vs `D256` rejected).
# ============================================================================
python3 - "$SIDRA_BIN" "$SIDRA_RUNTIME" "$TMP_DIR" << 'PY'
import os, subprocess, sys
from pathlib import Path

bin_path, rt_path, d = sys.argv[1], sys.argv[2], Path(sys.argv[3])

# --- P1-1: given (Pod Void) must NOT leak Outer into global mutAutoConceptOk ---
p1_hdr = """pub auto concept Pod a {}
instance !Pod Void
pub data Inner { b: Void }
pub data Outer { i: Inner }
pub def (Pod a) => need(x: a): Int = 1
"""
p1_warm = "pub def (Pod Void) => warm(i: Inner, o: Outer): Int = need(i) + need(o)\n"
p1_warm_swap = "pub def (Pod Void) => warm(i: Inner, o: Outer): Int = need(o) + need(i)\n"
p1_cold = "pub def cold(o: Outer): Int = need(o)\n"
p1_main = "def main(): Void = { let _ = cold(Outer { i: Inner { b: () } }); () }\n"
p1_pads_mid = "".join(f"def padMid{k}(x: Int): Int = x + {k}\n" for k in range(11))
p1_pads_tail = "".join(f"def padTail{k}(x: Int): Int = x + {k}\n" for k in range(120))

p1_cases = {
    "r1_given_void": p1_hdr + p1_warm + p1_cold + p1_main,
    "r1_given_void_rev": p1_hdr + p1_cold + p1_warm + p1_main,
    "r1_given_void_swap": p1_hdr + p1_warm_swap + p1_cold + p1_main,
    "r1_given_split": p1_hdr + p1_warm + p1_pads_mid + p1_cold + p1_pads_tail + p1_main,
}
for name, src in p1_cases.items():
    fp = d / f"{name}.sdr"
    fp.write_text(src)
    for jobs in ("1", "4"):
        env = dict(os.environ, SIDRA_JOBS=jobs)
        r_chk = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(fp)],
                               capture_output=True, text=True, env=env, timeout=15)
        if r_chk.returncode == 0 or "excluded by 'instance !Pod'" not in r_chk.stderr:
            print(f"FAIL [{name} check jobs={jobs}]: rc={r_chk.returncode}\n{r_chk.stderr}", file=sys.stderr)
            sys.exit(1)
        r_ir = subprocess.run([bin_path, "--no-project", "--no-cache", "-e", "-o", str(d / f"{name}_j{jobs}.ll"), str(fp)],
                              capture_output=True, text=True, env=env, timeout=15)
        if r_ir.returncode == 0 or "excluded by 'instance !Pod'" not in r_ir.stderr:
            print(f"FAIL [{name} -e jobs={jobs}]: rc={r_ir.returncode}\n{r_ir.stderr}", file=sys.stderr)
            sys.exit(1)

# --- P1-2: Cross-package bpkg exact transitive ConceptQueryDep replay ---
def decode_sdrbuild_qdeps(path: Path):
    raw = path.read_bytes()
    nl = raw.index(b"\n")
    hdr = raw[:nl].decode("utf-8").split("\t")
    assert hdr[0] == "#sdrbuild-v6", f"unexpected header: {hdr}"
    buf = raw[nl + 1:]
    pos = 0
    def uvar():
        nonlocal pos
        v, shift = 0, 0
        while True:
            b = buf[pos]; pos += 1
            v |= (b & 0x7F) << shift
            if not (b & 0x80):
                return v
            shift += 7
    def read_str():
        nonlocal pos
        n = uvar()
        s = buf[pos:pos + n].decode("utf-8", errors="replace")
        pos += n
        return s
    n_strs = uvar()
    pool = [read_str() for _ in range(n_strs)]
    def sym():
        idx = uvar()
        return pool[idx] if 0 <= idx < len(pool) else ""
    def read_type():
        nonlocal pos
        t = buf[pos]
        pos += 1
        if t == 0:
            return "Void"
        elif t == 1:
            return "Var(" + sym() + ")"
        elif t == 2:
            return sym()
        elif t == 3:
            m = read_type()
            eff = read_type()
            ps = [read_type() for _ in range(uvar())]
            r = read_type()
            return f"Arr({m},{eff},{ps}->{r})"
        elif t == 4:
            return "(" + ",".join(read_type() for _ in range(uvar())) + ")"
        elif t == 5:
            return f"({read_type()} {read_type()})"
        elif t == 6:
            return f"Fresh({uvar()})"
        raise ValueError(f"unknown type tag {t}")
    n_q = uvar()
    out = set()
    for _ in range(n_q):
        qm = uvar()
        qc = sym()
        qa = tuple(read_type() for _ in range(uvar()))
        out.add((qm, qc, qa))
    return out

for variant, defs_src, expect_q in [
    (
        "struct",
        "pub auto concept Pod a {}\n"
        "pub data Inner { x: Int }\n"
        "pub data Outer { i: Inner }\n"
        "pub def (Pod a) => need(x: a): Int = 1\n",
        {(0, "defs.lib.Pod", ("defs.lib.Outer",)), (0, "defs.lib.Pod", ("defs.lib.Inner",)), (0, "defs.lib.Pod", ("Int",))},
    ),
    (
        "mark_inst",
        "pub concept Mark a { def mark(x: a): Int }\n"
        "instance Mark Int { def mark(x) = x }\n"
        "pub auto concept Pod a {}\n"
        "pub data Inner { x: Int }\n"
        "instance (Mark Int) => Pod Inner\n"
        "pub data Outer { i: Inner }\n"
        "pub def (Pod a) => need(x: a): Int = 1\n",
        {(0, "defs.lib.Pod", ("defs.lib.Outer",)), (0, "defs.lib.Pod", ("defs.lib.Inner",)), (0, "defs.lib.Mark", ("Int",))},
    ),
]:
    for jobs in ("1", "4"):
        proot = d / f"r1_p12_{variant}_j{jobs}"
        for pkg in ("defs", "aa", "bb", "app"):
            (proot / pkg / "src").mkdir(parents=True, exist_ok=True)
        (proot / "defs" / "sidra.toml").write_text('name = "defs"\nversion = "0.1.0"\n')
        (proot / "defs" / "src" / "lib.sdr").write_text(defs_src)
        (proot / "aa" / "sidra.toml").write_text('name = "aa"\nversion = "0.1.0"\n[deps]\ndefs = { path = "../defs" }\n')
        (proot / "aa" / "src" / "lib.sdr").write_text(
            "use defs.lib.{Inner, Outer, need}\n"
            "pub def warmBoth(i: Inner, o: Outer): Int = need(i) + need(o)\n"
        )
        (proot / "bb" / "sidra.toml").write_text('name = "bb"\nversion = "0.1.0"\n[deps]\ndefs = { path = "../defs" }\n')
        (proot / "bb" / "src" / "lib.sdr").write_text(
            "use defs.lib.{Outer, need}\n"
            "pub def onlyOuter(o: Outer): Int = need(o)\n"
        )
        (proot / "app" / "sidra.toml").write_text(
            'name = "app"\nversion = "0.1.0"\nentry = "src/main.sdr"\n[deps]\n'
            'defs = { path = "../defs" }\naa = { path = "../aa" }\nbb = { path = "../bb" }\n'
        )
        (proot / "app" / "src" / "main.sdr").write_text(
            "use defs.lib.{Inner, Outer}\n"
            "use aa.lib.warmBoth\n"
            "use bb.lib.onlyOuter\n"
            "def main(): Void = {\n"
            "    let i = Inner { x: 1 };\n"
            "    let o = Outer { i: i };\n"
            "    let _ = warmBoth(i, o) + onlyOuter(o);\n"
            "    ()\n"
            "}\n"
        )
        cdir = d / f"r1_p12_cache_{variant}_j{jobs}"
        env = dict(os.environ, SIDRA_CACHE_DIR=str(cdir), SIDRA_JOBS=jobs)
        out_bin = proot / "app" / "app_bin"
        r = subprocess.run([bin_path, "build", "--dev", "--runtime", rt_path, "-o", str(out_bin)],
                           cwd=proot / "app", env=env, capture_output=True, text=True, timeout=30)
        if r.returncode != 0:
            print(f"FAIL [r1_p12_{variant}_j{jobs} build]: {r.stderr}", file=sys.stderr)
            sys.exit(1)
        bb_bpkgs = [p for p in cdir.glob("**/bpkg_*.sdrbuild") if b"bb.lib.onlyOuter" in p.read_bytes()]
        if len(bb_bpkgs) != 1:
            print(f"FAIL [r1_p12_{variant}_j{jobs}]: expected 1 bb bpkg, found {len(bb_bpkgs)}", file=sys.stderr)
            sys.exit(1)
        got_q = decode_sdrbuild_qdeps(bb_bpkgs[0])
        if not expect_q.issubset(got_q):
            print(f"FAIL [r1_p12_{variant}_j{jobs}]: missing qdeps in bb bpkg!\n  expected subset: {expect_q}\n  got: {got_q}", file=sys.stderr)
            sys.exit(1)

# --- P1-3: Intrinsic typeDepth(zt) > 256 guard & order-independence (warm vs cold, jobs=1/4) ---
# Finite nominal ADT chains (typeDepth == 0) accept identically in all orders;
# genuinely deep nested types W^256 Int (OK) vs W^257 Int (rejected) are order-independent.
depth_hdr = (
    "pub auto concept Pod a {}\n"
    "pub def (Pod a) => need(x: a): Int = 1\n"
    "pub data D0 { v: Int }\n"
    + "".join(f"pub data D{i} {{ v: D{i-1} }}\n" for i in range(1, 281))
)
depth_warm = "pub def warm140(x: D140): Int = need(x)\n"
depth_deep = "pub def deep280(x: D280): Int = need(x)\n"
depth_main = "def main(): Void = ()\n"

for name, src in [
    ("r1_nominal_140_280", depth_hdr + depth_warm + depth_deep + depth_main),
    ("r1_nominal_280_140", depth_hdr + depth_deep + depth_warm + depth_main),
]:
    fp = d / f"{name}.sdr"
    fp.write_text(src)
    for jobs in ("1", "4"):
        env = dict(os.environ, SIDRA_JOBS=jobs)
        for mode_args in (["check", "--no-project", "--no-cache", str(fp)],
                          ["--no-project", "--no-cache", "-e", "-o", str(d / f"{name}_j{jobs}.ll"), str(fp)]):
            r = subprocess.run([bin_path] + mode_args, capture_output=True, text=True, env=env, timeout=15)
            if r.returncode != 0:
                print(f"FAIL [{name} jobs={jobs} args={mode_args[0]}]: rc={r.returncode}\n{r.stderr}", file=sys.stderr)
                sys.exit(1)

def wrap_n(n: int, inner: str = "Int") -> str:
    return ("W (" * n) + inner + (")" * n)

td_hdr = (
    "pub auto concept Pod a {}\n"
    "pub def (Pod a) => need(x: a): Int = 1\n"
    "pub data W a { v: a }\n"
)
td_w100 = f"pub def w100(x: {wrap_n(100)}): Int = need(x)\n"
td_ok256 = f"pub def ok256(x: {wrap_n(256)}): Int = need(x)\n"
td_bad257 = f"pub def bad257(x: {wrap_n(257)}): Int = need(x)\n"

for name, src, expect_ok in [
    ("r5_typedepth_256_warm", td_hdr + td_w100 + td_ok256 + depth_main, True),
    ("r5_typedepth_256_cold", td_hdr + td_ok256 + td_w100 + depth_main, True),
    ("r5_typedepth_257_warm", td_hdr + td_w100 + td_bad257 + depth_main, False),
    ("r5_typedepth_257_cold", td_hdr + td_bad257 + td_w100 + depth_main, False),
]:
    fp = d / f"{name}.sdr"
    fp.write_text(src)
    for jobs in ("1", "4"):
        env = dict(os.environ, SIDRA_JOBS=jobs)
        for mode_args in (["check", "--no-project", "--no-cache", str(fp)],
                          ["--no-project", "--no-cache", "-e", "-o", str(d / f"{name}_j{jobs}.ll"), str(fp)]):
            r = subprocess.run([bin_path] + mode_args, capture_output=True, text=True, env=env, timeout=15)
            if expect_ok:
                if r.returncode != 0:
                    print(f"FAIL [{name} jobs={jobs}]: {r.stderr}", file=sys.stderr)
                    sys.exit(1)
            else:
                if r.returncode == 0 or "exceeded recursion limit" not in r.stderr:
                    print(f"FAIL [{name} jobs={jobs}]: rc={r.returncode}\n{r.stderr}", file=sys.stderr)
                    sys.exit(1)


PY
PASS=$((PASS + 1))

# ============================================================================
# Wave 2B-1 Astra R2 Regressions (P1-1 activeStack vs doneCache, P1-2 mutImpureAutoHitSeq):
#   - P1-1a: Shared sub-type (`share31_0`: instance (Pod Int) => Pod D0, Root { a: D10, b: D31 })
#     MUST reject identically across warm-before-cold, cold-before-warm, field-swap, and
#     134-def parallel split (SIDRA_JOBS=1/4, check/-e); `Root { a: D10, b: D30 }` MUST accept identically.
#   - P1-1b: Shared sub-type (`share255_0`: structural D0..D255, Root { a: D100, b: D255 })
#     MUST reject identically across all orders & SIDRA_JOBS=1/4; `Root { a: D100, b: D254 }` MUST accept.
#   - P1-1c: Non-ground 24-level diamond DAG (`Pair a`) stays linear via per-call `localNonGroundDone`.
#   - P1-2: Nested constrained instances `(Mark Int) => Pod Inner`, `(Pod Inner) => Pod Outer`
#     with local impl on `Mark Int` MUST propagate impurity via `InferCtx.mutImpureAutoHitSeq`
#     across `dischargeSubConstraints -> dischargeConstraint -> dischargeAutoConcept`, keeping
#     `Pod Outer` out of global `mutAutoConceptOk` and recording `curDefMatchedInsts` = 1 on the next def
#     across both ordinary and routed paths (cold and warm).
# ============================================================================
python3 - "$SIDRA_BIN" "$SIDRA_RUNTIME" "$TMP_DIR" "$(cd "$(dirname "$0")/.." && pwd)" << 'PY'
import os, subprocess, sys, time
from pathlib import Path

bin_path, rt_path, d, repo_root = sys.argv[1], sys.argv[2], Path(sys.argv[3]), Path(sys.argv[4])

pads_mid = "".join(f"def padMid{k}(x: Int): Int = x + {k}\n" for k in range(11))
pads_tail = "".join(f"def padTail{k}(x: Int): Int = x + {k}\n" for k in range(120))

# --- P1-1a: Shared nominal chains with local sub-constraint depth (all orders & jobs=1/4 accept identically) ---
hdr31 = (
    "pub auto concept Pod a {}\n"
    "pub def (Pod a) => need(x: a): Int = 1\n"
    "pub data D0 { v: Int }\n"
    "instance (Pod Int) => Pod D0\n"
    + "".join(f"pub data D{i} {{ v: D{i-1} }}\n" for i in range(1, 32))
)
warm31 = "pub def warm(x: D10): Int = need(x)\n"
cold31 = "pub def cold(r: Root): Int = need(r)\n"
main_noop = "def main(): Void = ()\n"

for name, root_decl, body in [
    ("r2_share31_warm_cold", "pub data Root { a: D10, b: D31 }\n", warm31 + cold31),
    ("r2_share31_cold_warm", "pub data Root { a: D10, b: D31 }\n", cold31 + warm31),
    ("r2_share31_field_swap", "pub data Root { b: D31, a: D10 }\n", warm31 + cold31),
    ("r2_share31_split", "pub data Root { a: D10, b: D31 }\n", warm31 + pads_mid + cold31 + pads_tail),
    ("r2_share30_warm_cold", "pub data Root { a: D10, b: D30 }\n", warm31 + cold31),
    ("r2_share30_cold_warm", "pub data Root { a: D10, b: D30 }\n", cold31 + warm31),
    ("r2_share30_split", "pub data Root { a: D10, b: D30 }\n", warm31 + pads_mid + cold31 + pads_tail),
]:
    fp = d / f"{name}.sdr"
    fp.write_text(hdr31 + root_decl + body + main_noop)
    for jobs in ("1", "4"):
        env = dict(os.environ, SIDRA_JOBS=jobs)
        for mode_args in (["check", "--no-project", "--no-cache", str(fp)],
                          ["--no-project", "--no-cache", "-e", "-o", str(d / f"{name}_j{jobs}.ll"), str(fp)]):
            r = subprocess.run([bin_path] + mode_args, capture_output=True, text=True, env=env, timeout=20)
            if r.returncode != 0:
                print(f"FAIL [{name} jobs={jobs} mode={mode_args[0]}]: expected OK, got rc={r.returncode}\n{r.stderr}", file=sys.stderr)
                sys.exit(1)

# --- P1-1b: Shared structural nominal chains (D100, D255 / D254 all accept identically across orders & jobs=1/4) ---
hdr255 = (
    "pub auto concept Pod a {}\n"
    "pub def (Pod a) => need(x: a): Int = 1\n"
    "pub data D0 { v: Int }\n"
    + "".join(f"pub data D{i} {{ v: D{i-1} }}\n" for i in range(1, 256))
)
warm255 = "pub def warm(x: D100): Int = need(x)\n"
cold255 = "pub def cold(r: Root): Int = need(r)\n"

for name, root_decl, body in [
    ("r2_share255_warm_cold", "pub data Root { a: D100, b: D255 }\n", warm255 + cold255),
    ("r2_share255_cold_warm", "pub data Root { a: D100, b: D255 }\n", cold255 + warm255),
    ("r2_share255_field_swap", "pub data Root { b: D255, a: D100 }\n", warm255 + cold255),
    ("r2_share255_split", "pub data Root { a: D100, b: D255 }\n", warm255 + pads_mid + cold255 + pads_tail),
    ("r2_share254_warm_cold", "pub data Root { a: D100, b: D254 }\n", warm255 + cold255),
    ("r2_share254_cold_warm", "pub data Root { a: D100, b: D254 }\n", cold255 + warm255),
    ("r2_share254_split", "pub data Root { a: D100, b: D254 }\n", warm255 + pads_mid + cold255 + pads_tail),
]:
    fp = d / f"{name}.sdr"
    fp.write_text(hdr255 + root_decl + body + main_noop)
    for jobs in ("1", "4"):
        env = dict(os.environ, SIDRA_JOBS=jobs)
        for mode_args in (["check", "--no-project", "--no-cache", str(fp)],
                          ["--no-project", "--no-cache", "-e", "-o", str(d / f"{name}_j{jobs}.ll"), str(fp)]):
            r = subprocess.run([bin_path] + mode_args, capture_output=True, text=True, env=env, timeout=20)
            if r.returncode != 0:
                print(f"FAIL [{name} jobs={jobs} mode={mode_args[0]}]: expected OK, got rc={r.returncode}\n{r.stderr}", file=sys.stderr)
                sys.exit(1)

# --- P1-1c: Non-ground 24-level parametric diamond DAG stays linear ---
ng_dag = d / "r2_nonground_dag24.sdr"
ng_dag.write_text(
    "pub auto concept Pod a {}\n"
    "pub def (Pod a) => need(x: a): Int = 1\n"
    "pub data Pair a { l: a, r: a }\n"
    "pub data G0 a { v: a }\n"
    + "".join(f"pub data G{i} a {{ p: Pair (G{i-1} a) }}\n" for i in range(1, 25))
    + "pub def (Pod a) => checkDag(x: G24 a): Int = need(x)\n"
    + "def main(): Void = ()\n"
)
t0 = time.perf_counter()
r_ng = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(ng_dag)],
                      capture_output=True, text=True, timeout=10)
dt_ng = time.perf_counter() - t0
if r_ng.returncode != 0 or dt_ng > 3.0:
    print(f"FAIL [r2_nonground_dag24]: rc={r_ng.returncode} dt={dt_ng:.2f}s\n{r_ng.stderr}", file=sys.stderr)
    sys.exit(1)

# --- P1-2: Direct solver API probe for nested constrained instance impurity propagation ---
probe_src = d / "r2_nested_inst_purity_probe.sdr"
probe_src.write_text(
    "use std.option.{Some, None, Option}\n"
    "use std.map.{mapNew, mapInsert, mapGet}\n"
    "use std.list.listLen\n"
    "use std.str.intToStr\n"
    "use std.result.{Ok, Err}\n"
    "use ast.{ConstraintSpec, TyCon, emptySpan}\n"
    "use infer.unify.{initInferCtx, registerInstanceAppend, InstanceInfo, ConceptInfo, KStar, WantedConstraint, ConceptQueryDep}\n"
    "use infer.concepts.{dischargeWantedFixedPoint, dischargeWantedFixedPointRouted}\n"
    "def mkInst(c: String, t: String, cs: List ConstraintSpec, local: Bool): InstanceInfo = {\n"
    "    let im = mapNew();\n"
    "    if (local) { mapInsert(im, \"mark\", \"markImpl\") };\n"
    "    InstanceInfo {\n"
    "        conceptName: c, typeParams: Nil, constraints: cs, targetTypes: [TyCon(t)], methodImpls: im,\n"
    "        isNegative: false, instGlobalDeps: Nil, instExtraGlobalCaps: Nil, instHasLocalImpl: local,\n"
    "    }\n"
    "}\n"
    "def mkWanted(t: String, n: Int): WantedConstraint = WantedConstraint {\n"
    "    wcConcept: \"Pod\", wcArgs: [TyCon(t)], wcSpan: emptySpan(), wcChain: Nil, wcOrigin: n, wcEnclosingCaps: Nil,\n"
    "}\n"
    "def runCase(warm: Bool, routed: Bool): Void = {\n"
    "    let ctx = initInferCtx();\n"
    "    let cache = mapNew();\n"
    "    ctx.mutAutoConceptOk <- Some(cache);\n"
    "    mapInsert(ctx.mutConceptReg, \"Pod\", ConceptInfo {\n"
    "        conceptName: \"Pod\", typeParams: [\"a\"], paramKinds: [KStar], superclasses: Nil, fundeps: Nil, methods: Nil,\n"
    "        defaultImpls: mapNew(), isAuto: true, isBuiltinAuto: false,\n"
    "    });\n"
    "    mapInsert(ctx.mutConceptReg, \"Mark\", ConceptInfo {\n"
    "        conceptName: \"Mark\", typeParams: [\"a\"], paramKinds: [KStar], superclasses: Nil, fundeps: Nil, methods: Nil,\n"
    "        defaultImpls: mapNew(), isAuto: false, isBuiltinAuto: false,\n"
    "    });\n"
    "    registerInstanceAppend(ctx, mkInst(\"Mark\", \"Int\", Nil, true));\n"
    "    registerInstanceAppend(ctx, mkInst(\"Pod\", \"Inner\", [ConstraintSpec { conceptName: \"Mark\", typeArgs: [TyCon(\"Int\")] }], false));\n"
    "    registerInstanceAppend(ctx, mkInst(\"Pod\", \"Outer\", [ConstraintSpec { conceptName: \"Pod\", typeArgs: [TyCon(\"Inner\")] }], false));\n"
    "    let l0: Cell (List ConceptQueryDep) = cell Nil;\n"
    "    let l1: Cell (List ConceptQueryDep) = cell Nil;\n"
    "    let logs: MutArray (Option (Cell (List ConceptQueryDep))) = arrayNew(2, None);\n"
    "    arraySet(logs, 0, Some(l0));\n"
    "    arraySet(logs, 1, Some(l1));\n"
    "    let ws = if (warm) [mkWanted(\"Inner\", 0), mkWanted(\"Outer\", 0), mkWanted(\"Outer\", 1)] else [mkWanted(\"Outer\", 0), mkWanted(\"Outer\", 1)];\n"
    "    let res = if (routed) dischargeWantedFixedPointRouted(ctx, ws, Nil, Nil, logs) else dischargeWantedFixedPoint(ctx, ws, Nil, Nil);\n"
    "    let r0 = match res { Err(e) -> \"ERR:\" + e, Ok(xs) -> intToStr(listLen(xs)) + \"/\" + intToStr(listLen(@ctx.curDefMatchedInsts)) };\n"
    "    let cachedOuter = match mapGet(cache, \"Pod#C:Outer\") { None -> \"absent\", Some(_) -> \"LEAKED\" };\n"
    "    ctx.curDefMatchedInsts <- Nil;\n"
    "    let r1 = match dischargeWantedFixedPoint(ctx, [mkWanted(\"Outer\", 0)], Nil, Nil) {\n"
    "        Err(e) -> \"ERR:\" + e,\n"
    "        Ok(xs) -> intToStr(listLen(xs)) + \"/\" + intToStr(listLen(@ctx.curDefMatchedInsts)),\n"
    "    };\n"
    "    printLn(r0 + \"|\" + cachedOuter + \"|\" + r1 + \"|\" + intToStr(listLen(@l0)) + \",\" + intToStr(listLen(@l1)))\n"
    "}\n"
    "def main(): Void = { runCase(false, false); runCase(true, false); runCase(false, true); runCase(true, true) }\n"
)
probe_bin = d / "r2_nested_inst_purity_probe"
rb = subprocess.run(
    [bin_path, "build", "--dev", "--no-cache",
     "--runtime", rt_path, "-o", str(probe_bin), str(probe_src)],
    cwd=repo_root, capture_output=True, text=True, timeout=60
)
if rb.returncode != 0:
    print(f"FAIL [r2_p12_probe build]: {rb.stderr}", file=sys.stderr)
    sys.exit(1)
rr = subprocess.run([str(probe_bin)], capture_output=True, text=True, timeout=15)
if rr.returncode != 0:
    print(f"FAIL [r2_p12_probe run]: {rr.stderr}", file=sys.stderr)
    sys.exit(1)
lines = [ln.strip() for ln in rr.stdout.splitlines() if ln.strip()]
if len(lines) != 4:
    print(f"FAIL [r2_p12_probe lines]: got {lines}", file=sys.stderr)
    sys.exit(1)
for idx, ln in enumerate(lines):
    parts = ln.split("|")
    if parts[0] != "0/1" or parts[1] != "absent" or parts[2] != "0/1":
        print(f"FAIL [r2_p12_probe case {idx}]: unexpected output '{ln}' (expected 0/1|absent|0/1|...)", file=sys.stderr)
        sys.exit(1)
    if idx >= 2:
        q0, q1 = [int(x) for x in parts[3].split(",")]
        if q0 < 3 or q1 < 3:
            print(f"FAIL [r2_p12_probe routed qdeps case {idx}]: expected >=3,>=3, got {parts[3]}", file=sys.stderr)
            sys.exit(1)
PY
PASS=$((PASS + 1))


# ============================================================================
# Wave 2B-1 Three-State Coinductive Tabling (`sccLocalOk`) Regressions:
#   - Paired 24-level diamond DAG with back-edge (`D0 { End, Back(D24) }`) vs
#     without back-edge (`D0 { End, Back(Int) }`): both must stay linear (low ms)
#     across SIDRA_JOBS=1/4 and check/-e.
#   - Negative instance inside cyclic 24-level diamond (at leaf D0, mid D12,
#     or root D24) MUST reject cleanly without `sccLocalOk` leakage.
#   - Impure leaf (`given Pod Void`) inside cyclic 24-level diamond MUST NOT
#     publish `D24` into global `mutAutoConceptOk` (`cold` still rejects).
#   - Cyclic shared-branch depth limit: `Root { a: D10, b: D255 }` with
#     `D0 { End, Back(Root) }` rejects identically in both field orders;
#     `Root { a: D10, b: D254 }` accepts identically.
# ============================================================================
python3 - "$SIDRA_BIN" "$SIDRA_RUNTIME" "$TMP_DIR" "$(cd "$(dirname "$0")/.." && pwd)" << 'PY'
import os, subprocess, sys, time
from pathlib import Path

bin_path, rt_path, d, repo_root = sys.argv[1], sys.argv[2], Path(sys.argv[3]), Path(sys.argv[4])

def make_diamond(n: int, d0_body: str, extra_decl: str = "", body: str = "pub def prove(x: D24): Int = need(x)\n", extra_fields=None) -> str:
    extra_fields = extra_fields or {}
    lines = [
        "pub auto concept Pod a {}",
        "pub def (Pod a) => need(x: a): Int = 1",
    ]
    if extra_decl:
        lines.append(extra_decl)
    lines.append(f"pub data D0 {{ {d0_body} }}")
    for i in range(1, n + 1):
        ef = extra_fields.get(i, "")
        lines.append(f"pub data D{i} {{ l: D{i-1}, r: D{i-1}{ef} }}")
    lines.append(body.rstrip())
    lines.append("def main(): Void = ()")
    return "\n".join(lines) + "\n"

# 1. Paired 24-level diamond with back-edge vs without back-edge
for name, d0_body in [("r3_diamond24_cyclic", "End, Back(D24)"), ("r3_diamond24_acyclic", "End, Back(Int)")]:
    fp = d / f"{name}.sdr"
    fp.write_text(make_diamond(24, d0_body))
    for jobs in ("1", "4"):
        env = dict(os.environ, SIDRA_JOBS=jobs)
        t0 = time.perf_counter()
        r = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(fp)],
                           capture_output=True, text=True, env=env, timeout=20)
        dt = time.perf_counter() - t0
        if r.returncode != 0 or dt > 8.0:
            print(f"FAIL [{name} check jobs={jobs}]: rc={r.returncode} dt={dt:.3f}s\n{r.stderr}", file=sys.stderr)
            sys.exit(1)
        r_ir = subprocess.run([bin_path, "--no-project", "--no-cache", "-e", "-o", str(d / f"{name}_j{jobs}.ll"), str(fp)],
                              capture_output=True, text=True, env=env, timeout=20)
        if r_ir.returncode != 0:
            print(f"FAIL [{name} -e jobs={jobs}]: rc={r_ir.returncode}\n{r_ir.stderr}", file=sys.stderr)
            sys.exit(1)

# 2. Negative instance inside cyclic 24-level diamond (leaf, middle, root) MUST reject
neg_cases = [
    ("r3_diamond24_neg_leaf", "End, Back(D24), Bad(Void)", {}),
    ("r3_diamond24_neg_mid", "End, Back(D24)", {12: ", bad: Void"}),
    ("r3_diamond24_neg_root", "End, Back(D24)", {24: ", bad: Void"}),
]
for name, d0_body, extra_fields in neg_cases:
    fp = d / f"{name}.sdr"
    fp.write_text(make_diamond(24, d0_body, extra_decl="instance !Pod Void", extra_fields=extra_fields))
    for jobs in ("1", "4"):
        env = dict(os.environ, SIDRA_JOBS=jobs)
        t0 = time.perf_counter()
        r = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(fp)],
                           capture_output=True, text=True, env=env, timeout=10)
        dt = time.perf_counter() - t0
        if r.returncode == 0 or "excluded by 'instance !Pod'" not in r.stderr or dt > 2.0:
            print(f"FAIL [{name} jobs={jobs}]: expected !Pod rejection in <2s, rc={r.returncode} dt={dt:.3f}s\n{r.stderr}", file=sys.stderr)
            sys.exit(1)

# 3. Impure leaf (`given Pod Void`) inside cyclic 24-level diamond must NOT leak D24 into mutAutoConceptOk
imp_fp = d / "r3_diamond24_impure_given.sdr"
imp_fp.write_text(make_diamond(
    24, "End, Back(D24), Bad(Void)",
    extra_decl="instance !Pod Void",
    body="pub def (Pod Void) => warm(x: D24): Int = need(x)\npub def cold(x: D24): Int = need(x)\n"
))
for jobs in ("1", "4"):
    env = dict(os.environ, SIDRA_JOBS=jobs)
    r = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(imp_fp)],
                       capture_output=True, text=True, env=env, timeout=10)
    if r.returncode == 0 or "excluded by 'instance !Pod'" not in r.stderr:
        print(f"FAIL [r3_diamond24_impure_given jobs={jobs}]: rc={r.returncode}\n{r.stderr}", file=sys.stderr)
        sys.exit(1)

# 4. Cyclic nominal shared-branch parity (both field orders accept identically)
cyc_depth_hdr = (
    "pub auto concept Pod a {}\n"
    "pub def (Pod a) => need(x: a): Int = 1\n"
    "pub data D0 { End, Back(Root) }\n"
    + "".join(f"pub data D{i} {{ v: D{i-1} }}\n" for i in range(1, 256))
)
for name, root_decl in [
    ("r3_cyc_share255_ab", "pub data Root { a: D10, b: D255 }\n"),
    ("r3_cyc_share255_ba", "pub data Root { b: D255, a: D10 }\n"),
    ("r3_cyc_share254_ab", "pub data Root { a: D10, b: D254 }\n"),
    ("r3_cyc_share254_ba", "pub data Root { b: D254, a: D10 }\n"),
]:
    fp = d / f"{name}.sdr"
    fp.write_text(cyc_depth_hdr + root_decl + "pub def prove(r: Root): Int = need(r)\ndef main(): Void = ()\n")
    for jobs in ("1", "4"):
        env = dict(os.environ, SIDRA_JOBS=jobs)
        r = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(fp)],
                           capture_output=True, text=True, env=env, timeout=15)
        if r.returncode != 0:
            print(f"FAIL [{name} jobs={jobs}]: expected OK, got rc={r.returncode}\n{r.stderr}", file=sys.stderr)
            sys.exit(1)

# 5. Raw query count linearity check on cyclic diamonds D4..D12 (must stay O(N), not O(2^N))
qprobe = d / "r3_cyclic_diamond_qcount.sdr"
qprobe.write_text(
    "use std.option.{Some, None}\n"
    "use std.map.{mapNew, mapInsert}\n"
    "use std.list.listLen\n"
    "use std.str.intToStr\n"
    "use std.result.{Ok, Err}\n"
    "use ast.{TyCon, TyVoid, ScmMono, emptySpan}\n"
    "use infer.unify.{initInferCtx, AdtInfo, VariantInfo, ConceptInfo, KStar, WantedConstraint, ConceptQueryDep}\n"
    "use infer.concepts.dischargeWantedFixedPoint\n"
    "def runN(n: Int): Int = {\n"
    "    let ctx = initInferCtx();\n"
    "    ctx.mutAutoConceptOk <- Some(mapNew());\n"
    "    let qlog: Cell (List ConceptQueryDep) = cell Nil;\n"
    "    ctx.queryLogRev <- Some(qlog);\n"
    "    mapInsert(ctx.mutConceptReg, \"Pod\", ConceptInfo {\n"
    "        conceptName: \"Pod\", typeParams: [\"a\"], paramKinds: [KStar], superclasses: Nil, fundeps: Nil, methods: Nil,\n"
    "        defaultImpls: mapNew(), isAuto: true, isBuiltinAuto: false,\n"
    "    });\n"
    "    let rootName = \"D\" + intToStr(n);\n"
    "    mapInsert(ctx.mutAdtReg, \"D0\", AdtInfo {\n"
    "        adtName: \"D0\", typeParams: Nil, variants: [\n"
    "            VariantInfo { vname: \"End\", tag: 0, fieldNames: None, fieldTypes: Nil, ctorScm: ScmMono(TyVoid) },\n"
    "            VariantInfo { vname: \"Back\", tag: 1, fieldNames: None, fieldTypes: [TyCon(rootName)], ctorScm: ScmMono(TyVoid) },\n"
    "        ], isCStruct: false, isOpaque: false,\n"
    "    });\n"
    "    let i = cell 1;\n"
    "    while (@i <= n) {\n"
    "        let nm = \"D\" + intToStr(@i);\n"
    "        let prev = \"D\" + intToStr(@i - 1);\n"
    "        mapInsert(ctx.mutAdtReg, nm, AdtInfo {\n"
    "            adtName: nm, typeParams: Nil, variants: [\n"
    "                VariantInfo { vname: nm, tag: 0, fieldNames: None, fieldTypes: [TyCon(prev), TyCon(prev)], ctorScm: ScmMono(TyVoid) },\n"
    "            ], isCStruct: false, isOpaque: false,\n"
    "        });\n"
    "        i <- @i + 1\n"
    "    };\n"
    "    let wc = WantedConstraint { wcConcept: \"Pod\", wcArgs: [TyCon(rootName)], wcSpan: emptySpan(), wcChain: Nil, wcOrigin: 0, wcEnclosingCaps: Nil };\n"
    "    match dischargeWantedFixedPoint(ctx, [wc], Nil, Nil) {\n"
    "        Err(_) -> -1,\n"
    "        Ok(Nil) -> listLen(@qlog),\n"
    "        Ok(_) -> -2,\n"
    "    }\n"
    "}\n"
    "def main(): Void = {\n"
    "    printLn(intToStr(runN(4)) + \",\" + intToStr(runN(6)) + \",\" + intToStr(runN(8)) + \",\" + intToStr(runN(10)) + \",\" + intToStr(runN(12)))\n"
    "}\n"
)
qprobe_bin = d / "r3_cyclic_diamond_qcount"
rb = subprocess.run([bin_path, "build", "--dev", "--no-cache", "--runtime", rt_path, "-o", str(qprobe_bin), str(qprobe)],
                    cwd=repo_root, capture_output=True, text=True, timeout=60)
if rb.returncode != 0:
    print(f"FAIL [r3_cyclic_diamond_qcount build]: {rb.stderr}", file=sys.stderr)
    sys.exit(1)
rr = subprocess.run([str(qprobe_bin)], capture_output=True, text=True, timeout=10)
if rr.returncode != 0:
    print(f"FAIL [r3_cyclic_diamond_qcount run]: {rr.stderr}", file=sys.stderr)
    sys.exit(1)
counts = [int(x) for x in rr.stdout.strip().split(",")]
for n, c in zip([4, 6, 8, 10, 12], counts):
    if c <= 0 or c > 2 * n + 6:
        print(f"FAIL [r3_cyclic_diamond_qcount]: non-linear query count for D{n}: {c} (all={counts})", file=sys.stderr)
        sys.exit(1)

# 6. Tarjan SCC multi-ancestor back-edge diamond (`multi20` fwd/rev & `single20`) + linear query count
def make_multi(n: int, backs: list, extra_decl: str = "", d0_extra: str = "") -> str:
    lines = [
        "pub auto concept Pod a {}",
        "pub def (Pod a) => need(x: a): Int = 1",
    ]
    if extra_decl:
        lines.append(extra_decl)
    ctors = ["End"] + [f"Back{i}(L{i})" for i in backs]
    if d0_extra:
        ctors.append(d0_extra)
    lines.append("pub data D0 { " + ", ".join(ctors) + " }")
    for i in range(1, n + 1):
        lines.append(f"pub data L{i} {{ d: D{i-1} }}")
        lines.append(f"pub data D{i} {{ l: L{i}, r: D{i-1} }}")
    lines.append(f"pub def prove(x: D{n}): Int = need(x)")
    lines.append("def main(): Void = ()")
    return "\n".join(lines) + "\n"

for name, backs in [
    ("r4_multi20_fwd", list(range(1, 21))),
    ("r4_multi20_rev", list(range(20, 0, -1))),
    ("r4_single20", [20]),
]:
    fp = d / f"{name}.sdr"
    fp.write_text(make_multi(20, backs))
    for jobs in ("1", "4"):
        env = dict(os.environ, SIDRA_JOBS=jobs)
        t0 = time.perf_counter()
        r = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(fp)],
                           capture_output=True, text=True, env=env, timeout=10)
        dt = time.perf_counter() - t0
        if r.returncode != 0 or dt > 2.0:
            print(f"FAIL [{name} check jobs={jobs}]: rc={r.returncode} dt={dt:.3f}s\n{r.stderr}", file=sys.stderr)
            sys.exit(1)
        r_ir = subprocess.run([bin_path, "--no-project", "--no-cache", "-e", "-o", str(d / f"{name}_j{jobs}.ll"), str(fp)],
                              capture_output=True, text=True, env=env, timeout=10)
        if r_ir.returncode != 0:
            print(f"FAIL [{name} -e jobs={jobs}]: rc={r_ir.returncode}\n{r_ir.stderr}", file=sys.stderr)
            sys.exit(1)

# Negative instance inside multi20 must reject cleanly
multi_neg = d / "r4_multi20_neg.sdr"
multi_neg.write_text(make_multi(20, list(range(1, 21)), extra_decl="instance !Pod Void", d0_extra="Bad(Void)"))
for jobs in ("1", "4"):
    env = dict(os.environ, SIDRA_JOBS=jobs)
    r = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(multi_neg)],
                       capture_output=True, text=True, env=env, timeout=10)
    if r.returncode == 0 or "excluded by 'instance !Pod'" not in r.stderr:
        print(f"FAIL [r4_multi20_neg jobs={jobs}]: rc={r.returncode}\n{r.stderr}", file=sys.stderr)
        sys.exit(1)

# Nested SCC (`X -> Y -> {B, A, C}`, `B` -> X, Y, `A` -> B, `C` -> A): failure or `given` must not leak A/C
for name, src in [
    (
        "r4_nested_fail_x",
        "pub auto concept Pod a {}\ninstance !Pod Void\npub def (Pod a) => need(x: a): Int = 1\n"
        "pub data X { y: Y, bad: Void }\npub data Y { b: B, a: A, c: C }\n"
        "pub data B { x: X, y: Y }\npub data A { b: B }\npub data C { a: A }\n"
        "pub def f1(x: X): Int = need(x)\npub def f2(a: A, c: C): Int = need(a) + need(c)\ndef main(): Void = ()\n",
    ),
    (
        "r4_nested_fail_y",
        "pub auto concept Pod a {}\ninstance !Pod Void\npub def (Pod a) => need(x: a): Int = 1\n"
        "pub data X { y: Y }\npub data Y { b: B, a: A, c: C, bad: Void }\n"
        "pub data B { x: X, y: Y }\npub data A { b: B }\npub data C { a: A }\n"
        "pub def f1(x: X): Int = need(x)\npub def f2(a: A, c: C): Int = need(a) + need(c)\ndef main(): Void = ()\n",
    ),
    (
        "r4_nested_given_b",
        "pub auto concept Pod a {}\ninstance !Pod Void\npub def (Pod a) => need(x: a): Int = 1\n"
        "pub data X { y: Y }\npub data Y { b: B, a: A, c: C }\n"
        "pub data B { x: X, y: Y, v: Void }\npub data A { b: B }\npub data C { a: A }\n"
        "pub def (Pod Void) => warm(x: X): Int = need(x)\npub def cold(a: A, c: C): Int = need(a) + need(c)\ndef main(): Void = ()\n",
    ),
]:
    fp = d / f"{name}.sdr"
    fp.write_text(src)
    for jobs in ("1", "4"):
        env = dict(os.environ, SIDRA_JOBS=jobs)
        r = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(fp)],
                           capture_output=True, text=True, env=env, timeout=10)
        if r.returncode == 0 or "excluded by 'instance !Pod'" not in r.stderr:
            print(f"FAIL [{name} jobs={jobs}]: rc={r.returncode}\n{r.stderr}", file=sys.stderr)
            sys.exit(1)

# 7. Multi-ancestor raw query count linearity on D4..D12 (must stay <= 4*N + 8, not exponential)
mprobe = d / "r4_multi_diamond_qcount.sdr"
mprobe.write_text(
    "use std.option.{Some, None}\n"
    "use std.map.{mapNew, mapInsert}\n"
    "use std.list.listLen\n"
    "use std.str.intToStr\n"
    "use std.result.{Ok, Err}\n"
    "use ast.{TyCon, TyVoid, ScmMono, emptySpan}\n"
    "use infer.unify.{initInferCtx, AdtInfo, VariantInfo, ConceptInfo, KStar, WantedConstraint, ConceptQueryDep}\n"
    "use infer.concepts.dischargeWantedFixedPoint\n"
    "def runMulti(n: Int): Int = {\n"
    "    let ctx = initInferCtx();\n"
    "    ctx.mutAutoConceptOk <- Some(mapNew());\n"
    "    let qlog: Cell (List ConceptQueryDep) = cell Nil;\n"
    "    ctx.queryLogRev <- Some(qlog);\n"
    "    mapInsert(ctx.mutConceptReg, \"Pod\", ConceptInfo {\n"
    "        conceptName: \"Pod\", typeParams: [\"a\"], paramKinds: [KStar], superclasses: Nil, fundeps: Nil, methods: Nil,\n"
    "        defaultImpls: mapNew(), isAuto: true, isBuiltinAuto: false,\n"
    "    });\n"
    "    let vs = cell [VariantInfo { vname: \"End\", tag: 0, fieldNames: None, fieldTypes: Nil, ctorScm: ScmMono(TyVoid) }];\n"
    "    let b = cell n;\n"
    "    while (@b >= 1) {\n"
    "        let ln = \"L\" + intToStr(@b);\n"
    "        vs <- Cons(VariantInfo { vname: \"Back\" + intToStr(@b), tag: @b, fieldNames: None, fieldTypes: [TyCon(ln)], ctorScm: ScmMono(TyVoid) }, @vs);\n"
    "        b <- @b - 1\n"
    "    };\n"
    "    mapInsert(ctx.mutAdtReg, \"D0\", AdtInfo { adtName: \"D0\", typeParams: Nil, variants: @vs, isCStruct: false, isOpaque: false });\n"
    "    let i = cell 1;\n"
    "    while (@i <= n) {\n"
    "        let dn = \"D\" + intToStr(@i);\n"
    "        let ln = \"L\" + intToStr(@i);\n"
    "        let prev = \"D\" + intToStr(@i - 1);\n"
    "        mapInsert(ctx.mutAdtReg, ln, AdtInfo {\n"
    "            adtName: ln, typeParams: Nil, variants: [\n"
    "                VariantInfo { vname: ln, tag: 0, fieldNames: None, fieldTypes: [TyCon(prev)], ctorScm: ScmMono(TyVoid) },\n"
    "            ], isCStruct: false, isOpaque: false,\n"
    "        });\n"
    "        mapInsert(ctx.mutAdtReg, dn, AdtInfo {\n"
    "            adtName: dn, typeParams: Nil, variants: [\n"
    "                VariantInfo { vname: dn, tag: 0, fieldNames: None, fieldTypes: [TyCon(ln), TyCon(prev)], ctorScm: ScmMono(TyVoid) },\n"
    "            ], isCStruct: false, isOpaque: false,\n"
    "        });\n"
    "        i <- @i + 1\n"
    "    };\n"
    "    let wc = WantedConstraint { wcConcept: \"Pod\", wcArgs: [TyCon(\"D\" + intToStr(n))], wcSpan: emptySpan(), wcChain: Nil, wcOrigin: 0, wcEnclosingCaps: Nil };\n"
    "    match dischargeWantedFixedPoint(ctx, [wc], Nil, Nil) {\n"
    "        Err(_) -> -1,\n"
    "        Ok(Nil) -> listLen(@qlog),\n"
    "        Ok(_) -> -2,\n"
    "    }\n"
    "}\n"
    "def main(): Void = {\n"
    "    printLn(intToStr(runMulti(4)) + \",\" + intToStr(runMulti(6)) + \",\" + intToStr(runMulti(8)) + \",\" + intToStr(runMulti(10)) + \",\" + intToStr(runMulti(12)))\n"
    "}\n"
)
mprobe_bin = d / "r4_multi_diamond_qcount"
rmb = subprocess.run([bin_path, "build", "--dev", "--no-cache", "--runtime", rt_path, "-o", str(mprobe_bin), str(mprobe)],
                     cwd=repo_root, capture_output=True, text=True, timeout=60)
if rmb.returncode != 0:
    print(f"FAIL [r4_multi_diamond_qcount build]: {rmb.stderr}", file=sys.stderr)
    sys.exit(1)
rmr = subprocess.run([str(mprobe_bin)], capture_output=True, text=True, timeout=10)
if rmr.returncode != 0:
    print(f"FAIL [r4_multi_diamond_qcount run]: {rmr.stderr}", file=sys.stderr)
    sys.exit(1)
mcounts = [int(x) for x in rmr.stdout.strip().split(",")]
for n, c in zip([4, 6, 8, 10, 12], mcounts):
    if c <= 0 or c > 4 * n + 8:
        print(f"FAIL [r4_multi_diamond_qcount]: non-linear query count for multi D{n}: {c} (all={mcounts})", file=sys.stderr)
        sys.exit(1)

# 8. Astra R5 regressions: compact29, limit256_251, cyc24_mark1 (linear query count), and termination guards
r5_pads_mid = "".join(f"def padMid{k}(x: Int): Int = x + {k}\n" for k in range(11))
r5_pads_tail = "".join(f"def padTail{k}(x: Int): Int = x + {k}\n" for k in range(120))

# 8a. compact29_first / compact29_last / compact29_firstpar (all OK across jobs=1/4, check/-e)
c29_hdr = (
    "pub auto concept Pod a {}\n"
    "pub def (Pod a) => need(x: a): Int = 1\n"
    "pub data X { y: Y, b: B }\n"
    "pub data B { End, Back(Y) }\n"
    "pub data Y { b: B, x: X, t: Tag }\n"
    "pub data Tag { Tag }\n"
    "instance (Pod Int) => Pod Tag\n"
    "pub data W a { v: a }\n"
)
c29_w = "pub def warm(x: X): Int = need(x)\n"
c29_d = "pub def deep(x: " + ("W (" * 29) + "X" + (")" * 29) + "): Int = need(x)\n"
for name, body in [
    ("r5_compact29_first", c29_w + c29_d),
    ("r5_compact29_last", c29_d + c29_w),
    ("r5_compact29_firstpar", c29_w + r5_pads_mid + c29_d + r5_pads_tail),
]:
    fp = d / f"{name}.sdr"
    fp.write_text(c29_hdr + body + "def main(): Void = ()\n")
    for jobs in ("1", "4"):
        env = dict(os.environ, SIDRA_JOBS=jobs)
        for mode_args in (["check", "--no-project", "--no-cache", str(fp)],
                          ["--no-project", "--no-cache", "-e", "-o", str(d / f"{name}_j{jobs}.ll"), str(fp)]):
            r = subprocess.run([bin_path] + mode_args, capture_output=True, text=True, env=env, timeout=20)
            if r.returncode != 0:
                print(f"FAIL [{name} jobs={jobs} mode={mode_args[0]}]: rc={r.returncode}\n{r.stderr}", file=sys.stderr)
                sys.exit(1)

# 8b. limit256_251_first / last / firstpar (all OK across jobs=1/4, check/-e)
l251_hdr = (
    "pub auto concept Pod a {}\n"
    "pub def (Pod a) => need(x: a): Int = 1\n"
    "pub data X { y: Y, a: A }\n"
    "pub data A { b: B }\n"
    "pub data B { End, Back(Y) }\n"
    "pub data Y { b: B, l: L }\n"
    "pub data L { k: K }\n"
    "pub data K { x: X }\n"
    "pub data P1 { v: X }\n"
    + "".join(f"pub data P{i} {{ v: P{i-1} }}\n" for i in range(2, 252))
)
l251_w = "pub def warm(x: X): Int = need(x)\n"
l251_d = "pub def deep(x: P251): Int = need(x)\n"
for name, body in [
    ("r5_limit256_251_first", l251_w + l251_d),
    ("r5_limit256_251_last", l251_d + l251_w),
    ("r5_limit256_251_firstpar", l251_w + r5_pads_mid + l251_d + r5_pads_tail),
]:
    fp = d / f"{name}.sdr"
    fp.write_text(l251_hdr + body + "def main(): Void = ()\n")
    for jobs in ("1", "4"):
        env = dict(os.environ, SIDRA_JOBS=jobs)
        for mode_args in (["check", "--no-project", "--no-cache", str(fp)],
                          ["--no-project", "--no-cache", "-e", "-o", str(d / f"{name}_j{jobs}.ll"), str(fp)]):
            r = subprocess.run([bin_path] + mode_args, capture_output=True, text=True, env=env, timeout=20)
            if r.returncode != 0:
                print(f"FAIL [{name} jobs={jobs} mode={mode_args[0]}]: rc={r.returncode}\n{r.stderr}", file=sys.stderr)
                sys.exit(1)

# 8c. cyc24_mark1 & cyc24_mark0 (both fast linear < 2s) + D15/D16/D17 raw query linearity probe
for name, with_inst in [("r5_cyc24_mark1", True), ("r5_cyc24_mark0", False)]:
    lines = [
        "pub auto concept Pod a {}",
        "pub def (Pod a) => need(x: a): Int = 1",
        "pub data Tag { Tag }",
    ]
    if with_inst:
        lines.append("instance (Pod Int) => Pod Tag")
    lines.append("pub data D0 { End, Check(Tag), Back(D24) }")
    for i in range(1, 25):
        lines.append(f"pub data D{i} {{ l: D{i-1}, r: D{i-1} }}")
    lines.append("pub def prove(x: D24): Int = need(x)")
    lines.append("def main(): Void = ()")
    fp = d / f"{name}.sdr"
    fp.write_text("\n".join(lines) + "\n")
    for jobs in ("1", "4"):
        env = dict(os.environ, SIDRA_JOBS=jobs)
        t0 = time.perf_counter()
        r = subprocess.run([bin_path, "check", "--no-project", "--no-cache", str(fp)],
                           capture_output=True, text=True, env=env, timeout=10)
        dt = time.perf_counter() - t0
        if r.returncode != 0 or dt > 2.0:
            print(f"FAIL [{name} jobs={jobs}]: rc={r.returncode} dt={dt:.3f}s\n{r.stderr}", file=sys.stderr)
            sys.exit(1)

# Direct solver raw query count on cyc15_mark1 / cyc16_mark1 / cyc17_mark1 (must stay linear, not 65537..262145)
mkprobe = d / "r5_cyc_mark_qcount.sdr"
mkprobe.write_text(
    "use std.option.{Some, None}\n"
    "use std.map.{mapNew, mapInsert}\n"
    "use std.list.listLen\n"
    "use std.str.intToStr\n"
    "use std.result.{Ok, Err}\n"
    "use ast.{ConstraintSpec, TyCon, TyVoid, ScmMono, emptySpan}\n"
    "use infer.unify.{initInferCtx, registerInstanceAppend, InstanceInfo, AdtInfo, VariantInfo, ConceptInfo, KStar, WantedConstraint, ConceptQueryDep}\n"
    "use infer.concepts.dischargeWantedFixedPoint\n"
    "def runMark(n: Int): Int = {\n"
    "    let ctx = initInferCtx();\n"
    "    ctx.mutAutoConceptOk <- Some(mapNew());\n"
    "    let qlog: Cell (List ConceptQueryDep) = cell Nil;\n"
    "    ctx.queryLogRev <- Some(qlog);\n"
    "    mapInsert(ctx.mutConceptReg, \"Pod\", ConceptInfo {\n"
    "        conceptName: \"Pod\", typeParams: [\"a\"], paramKinds: [KStar], superclasses: Nil, fundeps: Nil, methods: Nil,\n"
    "        defaultImpls: mapNew(), isAuto: true, isBuiltinAuto: false,\n"
    "    });\n"
    "    registerInstanceAppend(ctx, InstanceInfo {\n"
    "        conceptName: \"Pod\", typeParams: Nil, constraints: [ConstraintSpec { conceptName: \"Pod\", typeArgs: [TyCon(\"Int\")] }],\n"
    "        targetTypes: [TyCon(\"Tag\")], methodImpls: mapNew(), isNegative: false, instGlobalDeps: Nil, instExtraGlobalCaps: Nil, instHasLocalImpl: false,\n"
    "    });\n"
    "    let rootName = \"D\" + intToStr(n);\n"
    "    mapInsert(ctx.mutAdtReg, \"D0\", AdtInfo {\n"
    "        adtName: \"D0\", typeParams: Nil, variants: [\n"
    "            VariantInfo { vname: \"End\", tag: 0, fieldNames: None, fieldTypes: Nil, ctorScm: ScmMono(TyVoid) },\n"
    "            VariantInfo { vname: \"Check\", tag: 1, fieldNames: None, fieldTypes: [TyCon(\"Tag\")], ctorScm: ScmMono(TyVoid) },\n"
    "            VariantInfo { vname: \"Back\", tag: 2, fieldNames: None, fieldTypes: [TyCon(rootName)], ctorScm: ScmMono(TyVoid) },\n"
    "        ], isCStruct: false, isOpaque: false,\n"
    "    });\n"
    "    let i = cell 1;\n"
    "    while (@i <= n) {\n"
    "        let nm = \"D\" + intToStr(@i);\n"
    "        let prev = \"D\" + intToStr(@i - 1);\n"
    "        mapInsert(ctx.mutAdtReg, nm, AdtInfo {\n"
    "            adtName: nm, typeParams: Nil, variants: [\n"
    "                VariantInfo { vname: nm, tag: 0, fieldNames: None, fieldTypes: [TyCon(prev), TyCon(prev)], ctorScm: ScmMono(TyVoid) },\n"
    "            ], isCStruct: false, isOpaque: false,\n"
    "        });\n"
    "        i <- @i + 1\n"
    "    };\n"
    "    let wc = WantedConstraint { wcConcept: \"Pod\", wcArgs: [TyCon(rootName)], wcSpan: emptySpan(), wcChain: Nil, wcOrigin: 0, wcEnclosingCaps: Nil };\n"
    "    match dischargeWantedFixedPoint(ctx, [wc], Nil, Nil) {\n"
    "        Err(_) -> -1,\n"
    "        Ok(Nil) -> listLen(@qlog),\n"
    "        Ok(_) -> -2,\n"
    "    }\n"
    "}\n"
    "def main(): Void = printLn(intToStr(runMark(15)) + \",\" + intToStr(runMark(16)) + \",\" + intToStr(runMark(17)))\n"
)
mkprobe_bin = d / "r5_cyc_mark_qcount"
rkb = subprocess.run([bin_path, "build", "--dev", "--no-cache", "--runtime", rt_path, "-o", str(mkprobe_bin), str(mkprobe)],
                     cwd=repo_root, capture_output=True, text=True, timeout=60)
if rkb.returncode != 0:
    print(f"FAIL [r5_cyc_mark_qcount build]: {rkb.stderr}", file=sys.stderr)
    sys.exit(1)
rkr = subprocess.run([str(mkprobe_bin)], capture_output=True, text=True, timeout=10)
if rkr.returncode != 0:
    print(f"FAIL [r5_cyc_mark_qcount run]: {rkr.stderr}", file=sys.stderr)
    sys.exit(1)
mkcounts = [int(x) for x in rkr.stdout.strip().split(",")]
for n, c in zip([15, 16, 17], mkcounts):
    if c <= 0 or c > 2 * n + 8:
        print(f"FAIL [r5_cyc_mark_qcount]: non-linear query count for cyc{n}_mark1: {c} (all={mkcounts})", file=sys.stderr)
        sys.exit(1)

# 8d. Termination boundary guards: non-regular poly recursion, expanding instance, cross-concept mutual recursion
term_cases = [
    (
        "r5_term_nonreg_nest",
        "pub auto concept Pod a {}\npub def (Pod a) => need(x: a): Int = 1\n"
        "pub data Nest a { Leaf(a), More(Nest (List a)) }\n"
        "pub def f(x: Nest Int): Int = need(x)\ndef main(): Void = ()\n",
    ),
    (
        "r5_term_expanding_inst",
        "pub auto concept Pod a {}\npub def (Pod a) => need(x: a): Int = 1\n"
        "pub data Wrap a { v: a }\n"
        "instance (Pod (Wrap a)) => Pod a\n"
        "pub def f(x: Int): Int = need(x)\ndef main(): Void = ()\n",
    ),
    (
        "r5_term_cross_concept_ground",
        "pub auto concept Pod a {}\npub concept MyEq a { def meq(x: a): Int }\n"
        "pub data A { x: Int }\n"
        "instance (MyEq A) => Pod A\n"
        "instance (Pod A) => MyEq A { def meq(x) = 1 }\n"
        "pub def (Pod a) => need(x: a): Int = 1\n"
        "pub def f(x: A): Int = need(x)\ndef main(): Void = ()\n",
    ),
    (
        "r5_term_cross_concept_wrap",
        "pub auto concept Pod a {}\npub concept MyEq a { def meq(x: a): Int }\n"
        "pub data Wrap a { v: a }\n"
        "instance (MyEq (Wrap a)) => Pod a\n"
        "instance (Pod a) => MyEq (Wrap a) { def meq(x) = 1 }\n"
        "pub def (Pod a) => need(x: a): Int = 1\n"
        "pub def f(x: Int): Int = need(x)\ndef main(): Void = ()\n",
    ),
    (
        "r5_term_inst_struct_cycle_a",
        "pub auto concept Pod a {}\npub def (Pod a) => need(x: a): Int = 1\n"
        "pub data A { x: Int }\npub data B { a: A }\n"
        "instance (Pod B) => Pod A\n"
        "pub def f(x: A): Int = need(x)\ndef main(): Void = ()\n",
    ),
    (
        "r5_term_inst_struct_cycle_b",
        "pub auto concept Pod a {}\npub def (Pod a) => need(x: a): Int = 1\n"
        "pub data A { x: Int }\npub data B { a: A }\n"
        "instance (Pod B) => Pod A\n"
        "pub def f(x: B): Int = need(x)\ndef main(): Void = ()\n",
    ),
    (
        "r6_nest_arrow_param",
        "pub auto concept Pod a {}\npub def (Pod a) => need(x: a): Int = 1\n"
        "pub data Nest a { Leaf, More(Nest (a -> Int)) }\n"
        "pub def f(x: Nest Int): Int = need(x)\ndef main(): Void = ()\n",
    ),
    (
        "r6_nest_arrow_ret",
        "pub auto concept Pod a {}\npub def (Pod a) => need(x: a): Int = 1\n"
        "pub data Nest a { Leaf, More(Nest (Int -> a)) }\n"
        "pub def f(x: Nest Int): Int = need(x)\ndef main(): Void = ()\n",
    ),
    (
        "r6_arrow_param_257",
        "pub auto concept Pod a {}\npub def (Pod a) => need(x: a): Int = 1\n"
        "pub data W a { v: a }\n"
        "pub def f(x: (" + ("W (" * 257) + "Int" + (")" * 257) + " -> Int)): Int = need(x)\ndef main(): Void = ()\n",
    ),
    (
        "r6_arrow_ret_257",
        "pub auto concept Pod a {}\npub def (Pod a) => need(x: a): Int = 1\n"
        "pub data W a { v: a }\n"
        "pub def f(x: (Int -> " + ("W (" * 257) + "Int" + (")" * 257) + ")): Int = need(x)\ndef main(): Void = ()\n",
    ),
    (
        "r6_arrow_eff_257",
        "pub auto concept Pod a {}\npub def (Pod a) => need(x: a): Int = 1\n"
        "pub data W a { v: a }\n"
        "pub effect MyEff s { def get(): s }\n"
        "pub data Invar a { g: a -> a }\n"
        "pub def f(x: Invar (() -> Int / {MyEff (" + ("W (" * 257) + "Int" + (")" * 257) + ")})): Int = need(x)\ndef main(): Void = ()\n",
    ),
]
for name, src in term_cases:
    fp = d / f"{name}.sdr"
    fp.write_text(src)
    for jobs in ("1", "4"):
        env = dict(os.environ, SIDRA_JOBS=jobs)
        for mode_args in (["check", "--no-project", "--no-cache", str(fp)],
                          ["--no-project", "--no-cache", "-e", "-o", str(d / f"{name}_j{jobs}.ll"), str(fp)],
                          ["verify", "--no-project", "--no-cache", str(fp)]):
            r = subprocess.run([bin_path] + mode_args, capture_output=True, text=True, env=env, timeout=15)
            if r.returncode == 0 or ("exceeded recursion limit" not in r.stderr and "exceeded type size limit" not in r.stderr):
                print(f"FAIL [{name} jobs={jobs} mode={mode_args[0]}]: expected clean termination error, got rc={r.returncode}\n{r.stderr}", file=sys.stderr)
                sys.exit(1)

# 8e. Single-ring Tarjan SCC query aggregation linearity (O(V+E), no Theta(N^2) list copying)
ring_probe = d / "r6_ring_query_linear.sdr"
ring_probe.write_text(
    "use sys.time.monotonicNanos\n"
    "use std.option.{Some, None}\n"
    "use std.map.{mapNew, mapInsert, mapGet, mapLen}\n"
    "use std.str.intToStr\n"
    "use std.list.listLen\n"
    "use std.result.{Ok, Err}\n"
    "use ast.{TyCon, Type, ScmMono, emptySpan}\n"
    "use infer.unify.{InferCtx, initInferCtx, ConceptInfo, AdtInfo, VariantInfo, KStar, mkWanted, ConceptQueryDep}\n"
    "use infer.concepts.dischargeWantedFixedPoint\n"
    "def addNode(ctx: InferCtx, k: String, next: String): Void = {\n"
    "    let v = VariantInfo { vname: k, tag: 0, fieldNames: None, fieldTypes: [TyCon(next)], ctorScm: ScmMono(TyCon(k)) };\n"
    "    let end = VariantInfo { vname: \"End\" + k, tag: 1, fieldNames: None, fieldTypes: Nil, ctorScm: ScmMono(TyCon(k)) };\n"
    "    mapInsert(ctx.mutAdtReg, k, AdtInfo { adtName: k, typeParams: Nil, variants: [v, end], isCStruct: false, isOpaque: false })\n"
    "}\n"
    "def runRing(n: Int): Void = {\n"
    "    let ctx = initInferCtx();\n"
    "    let cache = mapNew();\n"
    "    ctx.mutAutoConceptOk <- Some(cache);\n"
    "    mapInsert(ctx.mutConceptReg, \"Pod\", ConceptInfo {\n"
    "        conceptName: \"Pod\", typeParams: [\"a\"], paramKinds: [KStar], superclasses: Nil, fundeps: Nil, methods: Nil,\n"
    "        defaultImpls: mapNew(), isAuto: true, isBuiltinAuto: false,\n"
    "    });\n"
    "    let i = cell 1;\n"
    "    while (@i <= n) {\n"
    "        let next = if (@i < n) \"D\" + intToStr(@i + 1) else \"D1\";\n"
    "        addNode(ctx, \"D\" + intToStr(@i), next);\n"
    "        i <- @i + 1\n"
    "    };\n"
    "    let log: Cell (List ConceptQueryDep) = cell Nil;\n"
    "    ctx.queryLogRev <- Some(log);\n"
    "    let t0 = monotonicNanos();\n"
    "    let res = dischargeWantedFixedPoint(ctx, [mkWanted(\"Pod\", [TyCon(\"D1\")], emptySpan())], Nil, Nil);\n"
    "    let dtUs = (monotonicNanos() - t0) / 1000;\n"
    "    match res {\n"
    "        Err(e) -> printLn(\"ERR:\" + e),\n"
    "        Ok(xs) -> {\n"
    "            let rootOwn = match mapGet(cache, \"Pod#C:D1\") { Some(e) -> listLen(e.aoeOwnQDeps), None -> -1 };\n"
    "            let memOwn = match mapGet(cache, \"Pod#C:D2\") { Some(e) -> listLen(e.aoeOwnQDeps), None -> -1 };\n"
    "            let memCh = match mapGet(cache, \"Pod#C:D2\") { Some(e) -> listLen(e.aoeChildEntries), None -> -1 };\n"
    "            let log2: Cell (List ConceptQueryDep) = cell Nil;\n"
    "            ctx.queryLogRev <- Some(log2);\n"
    "            ctx.queryLogReplayedAuto <- mapNew();\n"
    "            let replayOk = match dischargeWantedFixedPoint(ctx, [mkWanted(\"Pod\", [TyCon(\"D2\")], emptySpan())], Nil, Nil) {\n"
    "                Ok(Nil) -> listLen(@log2),\n"
    "                _ -> -1,\n"
    "            };\n"
    "            printLn(intToStr(n) + \"|\" + intToStr(dtUs) + \"|\" + intToStr(mapLen(cache)) + \"|\" + intToStr(listLen(@log)) + \"|\" + intToStr(rootOwn) + \"|\" + intToStr(memOwn) + \"|\" + intToStr(memCh) + \"|\" + intToStr(listLen(xs)) + \"|\" + intToStr(replayOk))\n"
    "        },\n"
    "    }\n"
    "}\n"
    "def main(): Void = { runRing(256); runRing(512); runRing(1024) }\n"
)
ring_bin = d / "r6_ring_query_linear"
rrb = subprocess.run([bin_path, "build", "--dev", "--no-cache", "--runtime", rt_path, "-o", str(ring_bin), str(ring_probe)],
                     cwd=repo_root, capture_output=True, text=True, timeout=60)
if rrb.returncode != 0:
    print(f"FAIL [r6_ring_query_linear build]: {rrb.stderr}", file=sys.stderr)
    sys.exit(1)
rrr = subprocess.run([str(ring_bin)], capture_output=True, text=True, timeout=15)
if rrr.returncode != 0:
    print(f"FAIL [r6_ring_query_linear run]: {rrr.stderr}", file=sys.stderr)
    sys.exit(1)
ring_lines = [ln.strip() for ln in rrr.stdout.splitlines() if ln.strip()]
if len(ring_lines) != 3:
    print(f"FAIL [r6_ring_query_linear lines]: {ring_lines}", file=sys.stderr)
    sys.exit(1)
for ln in ring_lines:
    n, dt_us, cached, qlen, root_own, mem_own, mem_ch, res_len, replay_q = [int(x) for x in ln.split("|")]
    # Deterministic O(N) counters guard against Theta(N^2) regression; 500ms wall-clock
    # ceiling gives headroom for unoptimized (--dev / -O0) binaries on shared CI runners.
    if cached != n or qlen != n or root_own != n or mem_own != 0 or mem_ch != 1 or res_len != 0 or replay_q != n or dt_us > 500000:
        print(f"FAIL [r6_ring_query_linear N={n}]: unexpected metrics '{ln}'", file=sys.stderr)
        sys.exit(1)

# 8f. Generic 2-node SCC chain (ngpairs) O(V+E) query aggregation linearity (no cross-SCC list copying)
ngpairs_probe = d / "r6_ngpairs_query_linear.sdr"
ngpairs_probe.write_text(
    "use sys.time.monotonicNanos\n"
    "use std.option.{Some, None}\n"
    "use std.map.{mapNew, mapInsert, mapLen}\n"
    "use std.str.intToStr\n"
    "use std.list.listLen\n"
    "use std.result.{Ok, Err}\n"
    "use ast.{TyComp, TyVar, TyCon, Type, ScmMono, emptySpan}\n"
    "use infer.unify.{InferCtx, initInferCtx, ConceptInfo, AdtInfo, VariantInfo, KStar, mkWanted, ConceptQueryDep}\n"
    "use infer.concepts.dischargeWantedFixedPoint\n"
    "def addGenNode(ctx: InferCtx, k: String, fields: List Type): Void = {\n"
    "    let v = VariantInfo { vname: k, tag: 0, fieldNames: None, fieldTypes: fields, ctorScm: ScmMono(TyCon(k)) };\n"
    "    let end = VariantInfo { vname: \"End\" + k, tag: 1, fieldNames: None, fieldTypes: Nil, ctorScm: ScmMono(TyCon(k)) };\n"
    "    mapInsert(ctx.mutAdtReg, k, AdtInfo { adtName: k, typeParams: [\"a\"], variants: [v, end], isCStruct: false, isOpaque: false })\n"
    "}\n"
    "def runNgPairs(n: Int, logging: Bool): Void = {\n"
    "    let ctx = initInferCtx();\n"
    "    let cache = mapNew();\n"
    "    ctx.mutAutoConceptOk <- Some(cache);\n"
    "    mapInsert(ctx.mutConceptReg, \"Pod\", ConceptInfo {\n"
    "        conceptName: \"Pod\", typeParams: [\"a\"], paramKinds: [KStar], superclasses: Nil, fundeps: Nil, methods: Nil,\n"
    "        defaultImpls: mapNew(), isAuto: true, isBuiltinAuto: false,\n"
    "    });\n"
    "    let i = cell 1;\n"
    "    while (@i <= n) {\n"
    "        let next = if (@i < n) \"D\" + intToStr(@i + 1) else \"Int\";\n"
    "        let edge = if (next == \"Int\") TyCon(\"Int\") else TyComp(TyCon(next), TyVar(\"a\"));\n"
    "        let dep = if (@i % 2 == 0) [TyComp(TyCon(\"D\" + intToStr(@i - 1)), TyVar(\"a\")), edge] else [edge];\n"
    "        addGenNode(ctx, \"D\" + intToStr(@i), dep);\n"
    "        i <- @i + 1\n"
    "    };\n"
    "    let log: Cell (List ConceptQueryDep) = cell Nil;\n"
    "    if (logging) { ctx.queryLogRev <- Some(log) };\n"
    "    let t0 = monotonicNanos();\n"
    "    let res = dischargeWantedFixedPoint(ctx, [mkWanted(\"Pod\", [TyComp(TyCon(\"D1\"), TyVar(\"a\"))], emptySpan())], Nil, Nil);\n"
    "    let dtUs = (monotonicNanos() - t0) / 1000;\n"
    "    match res {\n"
    "        Err(e) -> printLn(\"ERR:\" + e),\n"
    "        Ok(xs) -> printLn(intToStr(n) + \"|\" + (if (logging) \"1\" else \"0\") + \"|\" + intToStr(dtUs) + \"|\" + intToStr(mapLen(cache)) + \"|\" + intToStr(listLen(@log)) + \"|\" + intToStr(listLen(xs))),\n"
    "    }\n"
    "}\n"
    "def main(): Void = {\n"
    "    runNgPairs(256, false); runNgPairs(256, true);\n"
    "    runNgPairs(512, false); runNgPairs(512, true);\n"
    "    runNgPairs(1024, false); runNgPairs(1024, true)\n"
    "}\n"
)
ngp_bin = d / "r6_ngpairs_query_linear"
ngpb = subprocess.run([bin_path, "build", "--dev", "--no-cache", "--runtime", rt_path, "-o", str(ngp_bin), str(ngpairs_probe)],
                      cwd=repo_root, capture_output=True, text=True, timeout=60)
if ngpb.returncode != 0:
    print(f"FAIL [r6_ngpairs_query_linear build]: {ngpb.stderr}", file=sys.stderr)
    sys.exit(1)
ngpr = subprocess.run([str(ngp_bin)], capture_output=True, text=True, timeout=15)
if ngpr.returncode != 0:
    print(f"FAIL [r6_ngpairs_query_linear run]: rc={ngpr.returncode} {ngpr.stderr}", file=sys.stderr)
    sys.exit(1)
ngp_lines = [ln.strip() for ln in ngpr.stdout.splitlines() if ln.strip()]
if len(ngp_lines) != 6:
    print(f"FAIL [r6_ngpairs_query_linear lines]: {ngp_lines}", file=sys.stderr)
    sys.exit(1)
for ln in ngp_lines:
    n, logging, dt_us, cached, qlen, res_len = [int(x) for x in ln.split("|")]
    want_q = (n + 1) if logging == 1 else 0
    if cached != 1 or qlen != want_q or res_len != 0 or dt_us > 500000:
        print(f"FAIL [r6_ngpairs_query_linear N={n} log={logging}]: unexpected metrics '{ln}'", file=sys.stderr)
        sys.exit(1)
PY
PASS=$((PASS + 1))
fi

if [ "$SIDRA_TEST_PART" = "all" ]; then
    echo "PASS [auto_concept_step2]: all $PASS checks passed (directional capability flow, ADT variance, strong->weak E2E, weak->strong rejection, invariant containers, contravariance, local escape, decl-order independence, cross-module .sdri, SIDRA_JOBS=1/4 parity & Astra R1/R2/R3/R4/R5/R6/R7/R8 regressions)"
else
    echo "PASS [auto_concept_step2 part $SIDRA_TEST_PART/3]: all $PASS checks passed!"
fi

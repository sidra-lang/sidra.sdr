#!/bin/sh
# Track A Static Elimination Regressions:
#   - D1-1: Actor StateTy non-tainting (keeps !Send actor state ST-only; user shadowing `data Actor` stays conservative)
#   - D1-2: Non-spawning conc utilities (`numCpu`, `sleepMs`, `cancelNew`, `atomicNew`) stay ST with 0 FFI blocking wrappers
#   - D3-1: 5-state post-RC LLVM purity lattice (cyclic/while/private-scalar-cell/safe-div -> memory(none|read) nosync nofree without willreturn)
#   - D3-2: `!invariant.group !0` on immutable ADT pointer fields, closure pointer FVs, and `ImmArray` pointer elements (with TRMC + FBIP reuse safety)
#   - D3-3: `|>` pipe beta-reduction + `Vec`/`MutArray`/`ImmArray` multi-stage stream fusion, O(1) `len(map(...))`, MutArray aliasing red-line, and JOBS=1/4 + cross-backend parity
set -eu

SIDRA_TEST_PREFIX="sidra_static_elim_ta"
. "$(dirname "$0")/lib_llvm_test.sh"

# 1. D1-1: Actor with !Send state (`Map String Int`, `Cell String`) keeps !Send slot writes lock-free (`0` rc_mt_cycle_lock)
cat > "$TMP_DIR/d1_actor_state.sdr" << 'EOF'
use std.map.{Map, mapNew, mapInsert, mapGet}
use std.str.intToStr
use std.conc.{Actor, actorSpawn, actorAsk, actorStop}

pub def localCellWork(n: Int): Int = {
    let m: Map String Int = mapNew();
    let cInitial: String = "a";
    let arr: MutArray String = arrayNew(4, "x");
    let c = for (c: String = cInitial, i = 0) {
        if (i < n) {
            let k = i;
            let c = "b";
            arraySet(arr, k & 3, "y");
            mapInsert(m, "k", k);
            continue(c, k + 1)
        } else c
    };
    (mapGet(m, "k") ?? 0) + strLen(c) + strLen(arrayGet(arr, 0))
}

def main(): Void = {
    let act: Actor (Map String Int) = actorSpawn(() -> {
        let st: Map String Int = mapNew();
        mapInsert(st, "seed", 40);
        st
    });
    let r = actorAsk(act, m -> {
        let prev = mapGet(m, "seed") ?? 0;
        mapInsert(m, "seed", prev + 2);
        mapGet(m, "seed") ?? 0
    });
    actorStop(act);
    printLn(intToStr(r) + ":" + intToStr(localCellWork(8)))
}
EOF

"$SIDRA_BIN" build --no-project --no-cache -e -o "$TMP_DIR/d1_actor_state.ll" "$TMP_DIR/d1_actor_state.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/d1_actor_state$EXE_EXT" "$TMP_DIR/d1_actor_state.sdr"
OUT_ACT=$("$TMP_DIR/d1_actor_state$EXE_EXT")
if [ "$OUT_ACT" != "42:9" ]; then
    echo "FAIL: d1_actor_state expected 42:9, got $OUT_ACT"
    exit 1
fi
"$PYTHON" - "$TMP_DIR/d1_actor_state.ll" << 'PY'
import sys
ll = open(sys.argv[1], encoding="utf-8").read()
assert "call void @rc_mt_cycle_lock(" not in ll, "Actor !Send state must not trigger rc_mt_cycle_lock calls"
assert "call void @rc_mt_cycle_unlock_mut(" not in ll, "Actor !Send state must not trigger rc_mt_cycle_unlock_mut calls"
PY

# 1b. D1-1 shadowing: user-defined `data Actor a` MUST expand its payload across Chan!
cat > "$TMP_DIR/d1_actor_shadow.sdr" << 'EOF'
use std.str.intToStr
use std.conc.{spawn, await, Chan, chanNew, chanSend, chanRecv, chanClose}

data Payload { Payload(Int, String) }
data Actor a { Actor(a) }

def main(): Void = {
    let ch: Chan (Actor Payload) = chanNew(2);
    let _ = chanSend(ch, Actor(Payload(7, "ok-" + intToStr(1))));
    let t = spawn(() -> match chanRecv(ch) {
        Some(Actor(Payload(n, s))) -> n + strLen(s),
        None -> 0,
    });
    let r = await(t);
    chanClose(ch);
    printLn(intToStr(r))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/d1_actor_shadow$EXE_EXT" "$TMP_DIR/d1_actor_shadow.sdr"
OUT_SH=$("$TMP_DIR/d1_actor_shadow$EXE_EXT")
if [ "$OUT_SH" != "11" ]; then
    echo "FAIL: d1_actor_shadow expected 11, got $OUT_SH"
    exit 1
fi

# 2. D1-2: Non-spawning conc utilities (`numCpu`, `sleepMs`, `cancelNew`, `atomicNew`) stay ST with 0 FFI blocking wrappers
cat > "$TMP_DIR/d1_nonspawn_util.sdr" << 'EOF'
use std.str.intToStr
use sys.time.sleepMs
use std.conc.{numCpu, cancelSourceNew, cancelToken, isCancelled, cancelClose, atomicNew, atomicLoad}

extern "sdr_sys_getpid" def c_getpid(): Int

data BoxedPair { BoxedPair(Int, String) }

pub def makeAndRead(k: Int): Int = {
    let p = BoxedPair(k, "s" + intToStr(k));
    let pid = c_getpid();
    match p { BoxedPair(a, s) -> a + strLen(s) + (if (pid > 0) 1 else 0) }
}

def main(): Void = {
    let cpus = numCpu();
    sleepMs(0);
    let c = cancelSourceNew();
    let isC = isCancelled(cancelToken(c));
    cancelClose(c);
    let at = atomicNew(5);
    let v = atomicLoad(at);
    printLn(intToStr(makeAndRead(3) + (if (cpus > 0) 1 else 0) + (if (isC) 100 else 0) + v))
}
EOF
"$SIDRA_BIN" build --no-project --no-cache -e -o "$TMP_DIR/d1_nonspawn_util.ll" "$TMP_DIR/d1_nonspawn_util.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/d1_nonspawn_util$EXE_EXT" "$TMP_DIR/d1_nonspawn_util.sdr"
OUT_NS=$("$TMP_DIR/d1_nonspawn_util$EXE_EXT")
if [ "$OUT_NS" != "12" ]; then
    echo "FAIL: d1_nonspawn_util expected 12, got $OUT_NS"
    exit 1
fi
"$PYTHON" - "$TMP_DIR/d1_nonspawn_util.ll" << 'PY'
import re, sys
ll = open(sys.argv[1], encoding="utf-8").read()
assert "call i64 @sdr_sched_enter_blocking(" not in ll, "non-spawning conc utils must not emit sdr_sched_enter_blocking"
assert "call void @sdr_sched_leave_blocking(" not in ll, "non-spawning conc utils must not emit sdr_sched_leave_blocking"
m = re.search(r"define [^\n]*@__sdr_fn_makeAndRead\([^\n]*\{(.*?)\n\}", ll, re.S)
assert m, "makeAndRead missing"
assert "@__sdr_rc_dup_mt(" not in m.group(1) and "@__sdr_rc_drop_mt(" not in m.group(1), "makeAndRead must stay ST-only"
PY

# 3. D3-1 + D3-2: 5-state LLVM purity lattice + immutable pointer `!invariant.group` + TRMC/FBIP reuse safety
cat > "$TMP_DIR/d3_purity_inv.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.list.{listMap}
use std.str.intToStr

pub def pureLoopDiv(a0: Int, b0: Int): Int = {
    let a = for (a = a0, b = b0) {
        if (b > 0) {
            let half = a / 2;
            let rem = a % 3;
            let a = half + rem + b;
            continue(a, b - 1)
        } else a
    };
    a
}

pub def unsafeDynDiv(a: Int, b: Int): Int = a / b
pub def unsafeNegOneDiv(a: Int): Int = a / (-1)

pub def pureRecLen(xs: List Int): Int = match xs {
    Nil -> 0,
    Cons(_, t) -> 1 + pureRecLen(t),
}

pub def pureCallerLen(xs: List Int): Int = pureRecLen(xs) + pureRecLen(xs)

pub def readImmArrStr(a: ImmArray String, i: Int): Int = strLen(immArrayGet(a, i))
pub def readMutArrStr(a: MutArray String, i: Int): Int = strLen(arrayGet(a, i))

extern "sdr_sys_getpid" def getPidProbe(): Int

// Owned RC `cellGet` emits `__sdr_rc_dup_*` (mutates heap RC header) -> MUST NOT get `memory(read|none)`
pub def fetchOwnedCellLoop(c: Cell String, n: Int): String = {
    for (i = n) { if (i > 0) continue(i - 1) };
    @c
}

pub def peekOwnedCellRec(c: Cell String, n: Int): String =
    if (n == 0) @c else peekOwnedCellRec(c, n - 1)

pub def readOwnedCellDirect(c: Cell String): String = @c

pub def callFetchOwned(c: Cell String): String = fetchOwnedCellLoop(c, 3)

// External scalar `Cell Int` emits zero RC dup -> retains `memory(read)`
pub def readScalarCellLoop(c: Cell Int, n: Int): Int = {
    let s = for (i = n, s = 0) { if (i > 0) { let s = s + @c; continue(i - 1, s) } else s };
    s
}

// InlineCellAdt: mutable `Cell String` slot must NOT get `!invariant.group !0`,
// while immutable sibling `String` field MUST carry `!invariant.group !0`.
data InlineHost {
    InlineHost(Cell String, String),
}

pub def readInlineHostBoth(h: InlineHost): Int = match h {
    InlineHost(mc, imm) -> {
        mc <- imm + "!";
        strLen(@mc) + strLen(imm)
    },
}

// Exercise TRMC + FBIP reuse on pointer fields (`List String`) to verify no `!invariant.group` on temporary hole
pub def mapStrings(xs: List String): List String = match xs {
    Nil -> Nil,
    Cons(h, t) -> Cons(h + "!", mapStrings(t)),
}

def joinLens(xs: List String): Int = match xs {
    Nil -> 0,
    Cons(h, t) -> strLen(h) + joinLens(t),
}

def main(): Void = {
    let ma: MutArray String = arrayNew(2, "ab");
    arraySet(ma, 1, "cde");
    let mutLen = readMutArrStr(ma, 1);
    let ia = arrayFreeze(ma);
    let mapped = mapStrings(["hi", "sidra", "rc"]);
    let sc = cell ("v" + intToStr(if (getPidProbe() > 0) 42 else 41));
    let fetched = callFetchOwned(sc);
    let peeked = peekOwnedCellRec(sc, 2);
    let direct = readOwnedCellDirect(sc);
    sc <- "new";
    let ic = cell 7;
    let host = InlineHost(cell "init", "tag");
    printLn(intToStr(pureLoopDiv(10, 3))
        + ":" + intToStr(unsafeDynDiv(10, 2))
        + ":" + intToStr(unsafeNegOneDiv(-4))
        + ":" + intToStr(pureCallerLen([1, 2, 3, 4]))
        + ":" + intToStr(readImmArrStr(ia, 1))
        + ":" + intToStr(mutLen)
        + ":" + intToStr(joinLens(mapped))
        + ":" + fetched + ":" + peeked + ":" + direct
        + ":" + intToStr(readScalarCellLoop(ic, 3))
        + ":" + intToStr(readInlineHostBoth(host)))
}
EOF

"$SIDRA_BIN" build --no-project --no-cache -e -o "$TMP_DIR/d3_purity_inv.ll" "$TMP_DIR/d3_purity_inv.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O0 -o "$TMP_DIR/d3_purity_inv_o0$EXE_EXT" "$TMP_DIR/d3_purity_inv.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/d3_purity_inv$EXE_EXT" "$TMP_DIR/d3_purity_inv.sdr"
OUT_D3_O0=$("$TMP_DIR/d3_purity_inv_o0$EXE_EXT")
OUT_D3=$("$TMP_DIR/d3_purity_inv$EXE_EXT")
if [ "$OUT_D3" != "4:5:4:8:3:3:12:v42:v42:v42:21:7" ] || [ "$OUT_D3_O0" != "$OUT_D3" ]; then
    echo "FAIL: d3_purity_inv expected 4:5:4:8:3:3:12:v42:v42:v42:21:7, got O0=$OUT_D3_O0 O2=$OUT_D3"
    exit 1
fi
"$PYTHON" - "$TMP_DIR/d3_purity_inv.ll" << 'PY'
import re, sys
ll = open(sys.argv[1], encoding="utf-8").read()

def hdr_of(fn):
    m = re.search(rf"define [^\n]*@__sdr_fn_{fn}\([^\n]*", ll)
    assert m, f"{fn} missing"
    return m.group(0)

def body_of(fn):
    m = re.search(rf"define [^\n]*@__sdr_fn_{fn}\([^\n]*\{{(.*?)\n\}}", ll, re.S)
    assert m, f"{fn} body missing"
    return m.group(1)

h_loop = hdr_of("pureLoopDiv")
assert "memory(none) nosync nofree" in h_loop and "willreturn" not in h_loop, f"bad pureLoopDiv attrs: {h_loop}"

h_rec = hdr_of("pureRecLen")
assert "memory(read) nosync nofree" in h_rec and "willreturn" not in h_rec, f"bad pureRecLen attrs: {h_rec}"

h_caller = hdr_of("pureCallerLen")
assert "memory(read) nosync nofree" in h_caller and "willreturn" not in h_caller, f"bad pureCallerLen attrs: {h_caller}"

h_dyn = hdr_of("unsafeDynDiv")
assert "memory(" not in h_dyn, f"unsafeDynDiv must not get memory(): {h_dyn}"

h_neg1 = hdr_of("unsafeNegOneDiv")
assert "memory(" not in h_neg1, f"unsafeNegOneDiv must not get memory(): {h_neg1}"

for owned_fn in ("fetchOwnedCellLoop", "peekOwnedCellRec", "readOwnedCellDirect", "callFetchOwned"):
    h_own = hdr_of(owned_fn)
    assert "memory(" not in h_own, f"{owned_fn} performs owned RC dup and must not get memory(): {h_own}"

h_sc = hdr_of("readScalarCellLoop")
assert "memory(read) nosync nofree" in h_sc and "willreturn" not in h_sc, f"bad readScalarCellLoop attrs: {h_sc}"

b_imm = body_of("readImmArrStr")
assert any("load ptr," in ln and re.search(r"!invariant\.group\s*!0\b", ln) for ln in b_imm.splitlines()), (
    f"ImmArray String element load must carry !invariant.group !0 on the same load:\n{b_imm}"
)

b_mut = body_of("readMutArrStr")
assert any("load ptr," in ln for ln in b_mut.splitlines()), f"expected load ptr in readMutArrStr:\n{b_mut}"
assert not any("load ptr," in ln and "!invariant.group" in ln for ln in b_mut.splitlines()), (
    f"MutArray String element load must NOT carry !invariant.group:\n{b_mut}"
)

def with_field_helpers(fn_body):
    helpers = re.findall(r"@(\.f[A-Z]\w*)\(", fn_body)
    extra = []
    for h in helpers:
        mh = re.search(rf"define internal [^\n]*@{re.escape(h)}\([^\n]*\{{(.*?)\n\}}", ll, re.S)
        if mh:
            extra.append(mh.group(1))
    return fn_body + "\n" + "\n".join(extra)

b_ih = body_of("readInlineHostBoth")
assert not any("load ptr," in ln and "!invariant.group" in ln for ln in b_ih.splitlines()), (
    f"InlineCell mutable Cell load must NOT carry !invariant.group:\n{b_ih}"
)
b_ih_full = with_field_helpers(b_ih)
assert any("load ptr," in ln and re.search(r"!invariant\.group\s*!0\b", ln) for ln in b_ih_full.splitlines()), (
    f"InlineCell immutable sibling String load must carry !invariant.group !0:\n{b_ih_full}"
)
PY

# 4. D3-3: `|>` pipe fusion + `Vec` / `MutArray` / `ImmArray` multi-stage fusion + aliasing red-line + JOBS=1/4 & cross-backend parity
cat > "$TMP_DIR/d3_pipe_fusion.sdr" << 'EOF'
use std.control.{Mappable, Filterable, Foldable, Len, (|>), map, filter, foldl, forEach, any, all, findMap, len}
use std.option.{Option, Some, None}
use std.vec.{Vec, vecNew, vecPush}
use std.map.{Map, mapNew, mapInsert, mapKeys}
use std.str.intToStr

pub def pipeList(xs: List Int): Int =
    xs |> (s -> map(s, x -> x * 3 + 1)) |> (s -> filter(s, y -> (y & 1) == 0)) |> (s -> foldl(s, 0, (a, b) -> a + b))

pub def pipeVec(v: Vec Int): Int =
    v |> (s -> map(s, x -> x * 3 + 1)) |> (s -> filter(s, y -> (y & 1) == 0)) |> (s -> foldl(s, 0, (a, b) -> a + b))

pub def pipeMutArr(a: MutArray Int): Int =
    a |> (s -> map(s, x -> x * 3 + 1)) |> (s -> filter(s, y -> (y & 1) == 0)) |> (s -> foldl(s, 0, (a, b) -> a + b))

pub def pipeImmArr(a: ImmArray Int): Int =
    a |> (s -> map(s, x -> x * 3 + 1)) |> (s -> filter(s, y -> (y & 1) == 0)) |> (s -> foldl(s, 0, (a, b) -> a + b))

pub def pipeMutArrLen(a: MutArray Int): Int =
    a |> (s -> map(s, x -> x + 1)) |> (s -> len(s))

pub def pipeImmArrFilterLen(a: ImmArray Int): Int =
    a |> (s -> map(s, x -> x * 2 + 1)) |> (s -> filter(s, y -> y > 5)) |> (s -> len(s))

pub def pipeVecAnyFind(v: Vec Int): Int = {
    let hit = v |> (s -> map(s, x -> x * 10)) |> (s -> filter(s, y -> y >= 20)) |> (s -> any(s, y -> y == 30));
    let fm = v |> (s -> map(s, x -> x + 1)) |> (s -> findMap(s, y -> if (y == 4) Some(y * 10) else None));
    (if (hit) 1 else 0) + (fm ?? 0)
}

pub def pipeMapKeysPipe(m: Map Int Int): Int =
    mapKeys(m) |> (s -> map(s, k -> k * 2)) |> (s -> filter(s, x -> x >= 4)) |> (s -> foldl(s, 0, (a, b) -> a + b))

// Red-line: MutArray mutated inside consumer callback MUST NOT mis-fuse (snapshot preserved)
pub def redlineMutArrAlias(): Int = {
    let a: MutArray Int = arrayNew(3, 0);
    arraySet(a, 0, 10);
    arraySet(a, 1, 20);
    arraySet(a, 2, 30);
    let acc = cell 0;
    forEach(map(a, x -> x + 1), y -> {
        acc <- @acc + y;
        arraySet(a, 1, 999)
    });
    @acc
}

def main(): Void = {
    let xs = [1, 2, 3, 4];
    let v: Vec Int = vecNew();
    vecPush(v, 1); vecPush(v, 2); vecPush(v, 3); vecPush(v, 4);
    let ma: MutArray Int = arrayNew(4, 0);
    arraySet(ma, 0, 1); arraySet(ma, 1, 2); arraySet(ma, 2, 3); arraySet(ma, 3, 4);
    let ia = arrayFreeze(ma);
    let m: Map Int Int = mapNew();
    mapInsert(m, 1, 10); mapInsert(m, 2, 20); mapInsert(m, 3, 30);
    printLn(intToStr(pipeList(xs))
        + ":" + intToStr(pipeVec(v))
        + ":" + intToStr(pipeMutArr(ma))
        + ":" + intToStr(pipeImmArr(ia))
        + ":" + intToStr(pipeMutArrLen(ma))
        + ":" + intToStr(pipeImmArrFilterLen(ia))
        + ":" + intToStr(pipeVecAnyFind(v))
        + ":" + intToStr(pipeMapKeysPipe(m))
        + ":" + intToStr(redlineMutArrAlias()))
}
EOF

SIDRA_JOBS=1 "$SIDRA_BIN" build --no-project --no-cache -e -o "$TMP_DIR/d3_pipe_j1.ll" "$TMP_DIR/d3_pipe_fusion.sdr"
SIDRA_JOBS=4 "$SIDRA_BIN" build --no-project --no-cache -e -o "$TMP_DIR/d3_pipe_j4.ll" "$TMP_DIR/d3_pipe_fusion.sdr"
diff -u "$TMP_DIR/d3_pipe_j1.ll" "$TMP_DIR/d3_pipe_j4.ll"

"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/d3_pipe_o2$EXE_EXT" "$TMP_DIR/d3_pipe_fusion.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O0 -o "$TMP_DIR/d3_pipe_o0$EXE_EXT" "$TMP_DIR/d3_pipe_fusion.sdr"
OUT_O2=$("$TMP_DIR/d3_pipe_o2$EXE_EXT")
OUT_O0=$("$TMP_DIR/d3_pipe_o0$EXE_EXT")
if [ "$OUT_O2" != "14:14:14:14:4:2:41:10:63" ] || [ "$OUT_O2" != "$OUT_O0" ]; then
    echo "FAIL: d3_pipe_fusion expected 14:14:14:14:4:2:41:10:63, got O2=$OUT_O2 O0=$OUT_O0"
    exit 1
fi

"$PYTHON" - "$TMP_DIR/d3_pipe_j1.ll" << 'PY'
import re, sys
ll = open(sys.argv[1], encoding="utf-8").read()
for fn in ["pipeList", "pipeVec", "pipeMutArr", "pipeImmArr", "pipeMutArrLen", "pipeImmArrFilterLen", "pipeVecAnyFind", "pipeMapKeysPipe"]:
    m = re.search(rf"(define [^\n]*@__sdr_fn_{fn}\([^\n]*)\n(.*?)\n\}}", ll, re.S)
    assert m, f"{fn} missing"
    hdr, body = m.group(1), m.group(2)
    for forbidden in ("rc_alloc", "vecWithCap", "arrayNewZeroed", "listMap", "listFilter", "Mappable", "Filterable", "bar_gt"):
        assert forbidden not in body, f"{fn} was not fully fused (found {forbidden}):\n{body}"
    if fn == "pipeMutArrLen":
        assert "willreturn memory(read) nosync nofree" in hdr, f"pipeMutArrLen should collapse to O(1) pure load: {hdr}"
PY

echo "PASS [static_elim_track_a]: D1 Actor/non-spawning-conc + D3 LLVM purity/invariant.group/pipe+Vec+Array fusion OK"

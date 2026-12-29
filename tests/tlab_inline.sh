#!/bin/sh
# Regression & soundness tests for per-function Fiber suspension analysis and TLAB inlining (Wave 1-C / R3)
set -eu

SIDRA_TEST_PREFIX="sidra_tlab_inline"
. "$(dirname "$0")/lib_llvm_test.sh"

# Helper: extract LLVM IR function body for a given Sidra function name
extract_fn_ir() {
    ll_file="$1"
    fn_pat="$2"
    awk -v pat="$fn_pat" '
        $0 ~ "^define .*" pat "\\(" { in_fn = 1 }
        in_fn { print }
        in_fn && /^}/ { in_fn = 0 }
    ' "$ll_file"
}

echo "=== 1. Per-function TLAB inlining + S->N noinline boundary + post-O2 TLS hoist check ==="
cat > "$TMP_DIR/tlab_boundary.sdr" << 'EOF'
use std.conc.{fiberScope, scopeSpawn, fiberAwait, fiberYield}
use std.str.intToStr

data Node {
    Empty,
    Link(Int, Node),
}

// Non-suspending small constructor helper (weight <= 40): MUST inline TLAB
pub def mkLink(x: Int, rest: Node): Node = Link(x, rest)

// Recursive non-suspending helper (not Core-inlined into callers): exercises direct S->N noinline boundary
pub def mkChain(k: Int, acc: Node): Node =
    if (k <= 0) acc else mkChain(k - 1, Link(k, acc))

// Non-suspending tight allocation loop: MUST inline TLAB and hoist @llvm.threadlocal.address to entry
pub def nonSuspendingLoop(n: Int): Int = {
    let xs = for (i = 0, xs: Node = Empty) {
        if (i < n) {
            let cur = i;
            let xs = Link(cur, xs);
            continue(cur + 1, xs)
        } else xs
    };
    let acc = cell 0;
    let cur = cell xs;
    for () {
        if (match @cur { Empty -> false, Link(_, _) -> true }) {
            match @cur {
                Link(v, next) -> { acc <- @acc + v; cur <- next },
                Empty -> (),
            };
            continue()
        }
    };
    @acc
}

// Suspending loop: allocates escaping heap nodes before & after fiberYield() -> MUST keep noinline on TLAB calls
pub def suspendingLoop(n: Int): Node = {
    let xs = for (i = 0, xs: Node = Empty) {
        if (i < n) {
            let cur = i;
            let a = Link(cur, xs);
            fiberYield();
            let xs = Link(cur + 1, a);
            continue(cur + 1, xs)
        } else xs
    };
    xs
}

// Suspending caller invoking a non-suspending helper (direct recursive + opaque closure) across fiberYield()
// S->N boundary calls MUST carry `noinline` so LLVM -O2 cannot inline @__sdr_tls_thread into the suspender.
pub def suspendingCallsHelper(n: Int, cb: (Int, Node) -> Node): Node = {
    let xs = for (i = 0, xs: Node = Empty) {
        if (i < n) {
            let cur = i;
            let a = mkChain(2, xs);
            let c1 = cb(cur + 1, a);
            fiberYield();
            let _ = nonSuspendingLoop(4);
            let b = mkChain(2, c1);
            let xs = cb(cur + 3, b);
            continue(cur + 1, xs)
        } else xs
    };
    xs
}

def sumNode(nd: Node): Int = {
    let acc = cell 0;
    let cur = cell nd;
    for () {
        if (match @cur { Empty -> false, Link(_, _) -> true }) {
            match @cur {
                Link(v, next) -> { acc <- @acc + v; cur <- next },
                Empty -> (),
            };
            continue()
        }
    };
    @acc
}

def main(): Void = {
    let r = fiberScope(s -> {
        let f1 = scopeSpawn(s, () -> {
            let acc = for (k = 50, acc = 0) {
                if (k < 200) {
                    let acc = acc + nonSuspendingLoop(k);
                    continue(k + 50, acc)
                } else acc
            };
            acc
        });
        let f1b = scopeSpawn(s, () -> nonSuspendingLoop(120) + nonSuspendingLoop(80));
        let f2 = scopeSpawn(s, () -> sumNode(suspendingLoop(30)) + sumNode(suspendingLoop(20)));
        let f3 = scopeSpawn(s, () -> {
            let a = suspendingCallsHelper(20, (x, nd) -> mkLink(x, nd));
            let b = suspendingCallsHelper(15, (x, nd) -> Link(x + 1, nd));
            sumNode(a) + sumNode(b)
        });
        fiberAwait(f1) + fiberAwait(f1b) + fiberAwait(f2) + fiberAwait(f3)
    });
    printLn(intToStr(r))
}
EOF

"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/tlab_boundary.sdr" -o "$TMP_DIR/tlab_boundary.ll"

# 1a. TLAB helper definitions MUST NOT have `noinline` at -O2 even though program uses Fibers
#     and MUST use @llvm.threadlocal.address.p0(ptr @__sdr_tls_thread) for LICM hoisting.
for tlab_fn in __sdr_tlab_alloc_atomic __sdr_tlab_alloc_masked; do
    if ! grep -q "^define .* @${tlab_fn}(" "$TMP_DIR/tlab_boundary.ll"; then
        echo "FAIL [tlab_def]: missing @${tlab_fn} definition" >&2
        exit 1
    fi
    if grep -q "^define .* @${tlab_fn}(.*noinline" "$TMP_DIR/tlab_boundary.ll"; then
        echo "FAIL [tlab_def]: unexpected function-level noinline on @${tlab_fn} at -O2" >&2
        exit 1
    fi
    TLAB_BODY="$(extract_fn_ir "$TMP_DIR/tlab_boundary.ll" "@${tlab_fn}")"
    if ! printf '%s\n' "$TLAB_BODY" | grep -q "@llvm.threadlocal.address.p0(ptr @__sdr_tls_thread)"; then
        echo "FAIL [tlab_tls_intr]: @${tlab_fn} missing @llvm.threadlocal.address.p0" >&2
        printf '%s\n' "$TLAB_BODY" >&2
        exit 1
    fi
done

# 1b. Non-suspending functions (mkLink, mkChain, nonSuspendingLoop) MUST emit TLAB calls WITHOUT noinline
for nfn in "@__sdr_fn_mkLink" "@__sdr_fn_mkChain" "@__sdr_fn_nonSuspendingLoop"; do
    FN_IR="$(extract_fn_ir "$TMP_DIR/tlab_boundary.ll" "$nfn")"
    if [ -z "$FN_IR" ]; then
        echo "FAIL [non_susp_present]: missing $nfn in pre-O2 IR" >&2
        exit 1
    fi
    if ! printf '%s\n' "$FN_IR" | grep -q "__sdr_tlab_alloc_masked" || printf '%s\n' "$FN_IR" | grep "__sdr_tlab_alloc_masked" | grep -q "noinline"; then
        echo "FAIL [non_susp_inline]: $nfn should call __sdr_tlab_alloc_masked without noinline" >&2
        printf '%s\n' "$FN_IR" >&2
        exit 1
    fi
done

# 1c. Suspending loop MUST keep `noinline` on ALL TLAB calls even inside while loop
SL_IR="$(extract_fn_ir "$TMP_DIR/tlab_boundary.ll" "@__sdr_fn_suspendingLoop")"
if [ -z "$SL_IR" ] || ! printf '%s\n' "$SL_IR" | grep -q "__sdr_tlab_alloc_masked"; then
    echo "FAIL [susp_loop]: expected __sdr_tlab_alloc_masked call in suspendingLoop" >&2
    exit 1
fi
if printf '%s\n' "$SL_IR" | grep "__sdr_tlab_alloc_" | grep -qv "noinline"; then
    echo "FAIL [susp_loop]: found TLAB call WITHOUT noinline inside suspendingLoop" >&2
    printf '%s\n' "$SL_IR" >&2
    exit 1
fi

# 1d. Suspending caller calling non-suspending helper MUST keep `noinline` on S->N direct & closure calls
SCH_IR="$(extract_fn_ir "$TMP_DIR/tlab_boundary.ll" "@__sdr_fn_suspendingCallsHelper")"
if [ -z "$SCH_IR" ] || ! printf '%s\n' "$SCH_IR" | grep -q "@__sdr_fn_mkChain("; then
    echo "FAIL [s_to_n_direct]: expected direct call to @__sdr_fn_mkChain inside suspendingCallsHelper" >&2
    printf '%s\n' "$SCH_IR" >&2
    exit 1
fi
if printf '%s\n' "$SCH_IR" | grep "@__sdr_fn_mkChain(" | grep -qv "noinline"; then
    echo "FAIL [s_to_n_direct]: direct S->N call to mkChain inside suspendingCallsHelper must be noinline" >&2
    printf '%s\n' "$SCH_IR" >&2
    exit 1
fi
if ! printf '%s\n' "$SCH_IR" | grep -q "call ptr %"; then
    echo "FAIL [s_to_n_closure]: expected indirect closure call inside suspendingCallsHelper" >&2
    printf '%s\n' "$SCH_IR" >&2
    exit 1
fi
if printf '%s\n' "$SCH_IR" | grep "call ptr %" | grep -qv "noinline"; then
    echo "FAIL [s_to_n_closure]: indirect closure call inside suspendingCallsHelper must be noinline" >&2
    printf '%s\n' "$SCH_IR" >&2
    exit 1
fi
if printf '%s\n' "$SCH_IR" | grep "__sdr_tlab_alloc_" | grep -qv "noinline"; then
    echo "FAIL [s_to_n_tlab]: TLAB call inside suspendingCallsHelper must be noinline" >&2
    printf '%s\n' "$SCH_IR" >&2
    exit 1
fi

# 1e. Post-LLVM -O2 IR check:
#     (i)  clang -O2 MUST inline TLAB & hoist @llvm.threadlocal.address.p0 into entry: of
#          nonSuspendingLoop (and mkChain) with 0 TLS address calls inside the loop body.
#     (ii) Universal soundness invariant: NO function in the entire post-O2 module that
#          calls a suspending runtime primitive (@sdr_fiber_yield / @sdr_fiber_await / ...)
#          may contain @__sdr_tls_thread or @llvm.threadlocal.address!
"$CC" -O2 -S -emit-llvm -Wno-override-module -x ir "$TMP_DIR/tlab_boundary.ll" -o "$TMP_DIR/tlab_boundary_opt.ll"
"$PYTHON" - "$TMP_DIR/tlab_boundary_opt.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
fns = re.findall(r'^(define [^\n]+\{(?:.*?)^\})', ir, re.M | re.S)
assert fns, "no functions in post-O2 IR"

# (i) Verify nonSuspendingLoop & mkChain inlined TLAB and hoisted llvm.threadlocal.address to entry:
for target in ("@__sdr_fn_nonSuspendingLoop(", "@__sdr_fn_mkChain("):
    matched = [f for f in fns if target in f.splitlines()[0]]
    assert matched, f"missing {target} in post-O2 IR"
    body = matched[0]
    blocks = re.split(r'\n(?=[A-Za-z0-9_.-]+:)', body)
    entry_blk = next((b for b in blocks if b.startswith("entry:")), "")
    assert "@llvm.threadlocal.address.p0(ptr @__sdr_tls_thread)" in entry_blk, (
        f"{target} did not hoist @llvm.threadlocal.address.p0 to entry:\n{body}"
    )
    non_entry = "\n".join(b for b in blocks[1:] if not b.startswith("entry:"))
    assert "@llvm.threadlocal.address" not in non_entry, (
        f"{target} still calls @llvm.threadlocal.address inside non-entry block:\n{body}"
    )

# (ii) Universal post-O2 soundness invariant: zero TLS access in any function calling sdr_fiber_yield
susp_checked = 0
for fn in fns:
    if "@sdr_fiber_yield(" in fn:
        susp_checked += 1
        assert "@__sdr_tls_thread" not in fn and "@llvm.threadlocal.address" not in fn, (
            f"TLS access leaked into suspending function after clang -O2:\n{fn}"
        )
assert susp_checked >= 2, f"expected >= 2 post-O2 functions calling @sdr_fiber_yield, found {susp_checked}"
PYEOF

echo "=== 2. Transitive suspension, mutual recursion SCC & declaration order independence ==="
cat > "$TMP_DIR/order_a.sdr" << 'EOF'
use std.conc.{fiberScope, scopeSpawn, fiberAwait, fiberYield}
use std.str.intToStr

data Box { Box(Int, Box), End }

pub def leafYield(): Void = fiberYield()
pub def midB(x: Int): Box = { leafYield(); Box(x, End) }
pub def midA(x: Int): Box = { let a = Box(x, End); let b = midB(x + 1); Box(x, b) }
pub def recA(n: Int): Box = if (n <= 0) End else { let a = Box(n, End); let b = recB(n - 1); Box(n, b) }
pub def recB(n: Int): Box = if (n <= 0) End else { leafYield(); let a = recA(n - 1); Box(n, a) }
pub def pureSibling(x: Int): Box = Box(x, End)

def sumBox(b: Box): Int = match b { Box(v, r) -> v + sumBox(r), End -> 0 }

def main(): Void = {
    let ans = fiberScope(s -> {
        let f = scopeSpawn(s, () -> {
            sumBox(midA(1)) + sumBox(midA(2))
            + sumBox(midB(3)) + sumBox(midB(4))
            + sumBox(recA(4)) + sumBox(recA(3))
            + sumBox(recB(4)) + sumBox(recB(3))
            + sumBox(pureSibling(2))
        });
        fiberAwait(f)
    });
    printLn(intToStr(ans))
}
EOF

cat > "$TMP_DIR/order_b.sdr" << 'EOF'
use std.conc.{fiberScope, scopeSpawn, fiberAwait, fiberYield}
use std.str.intToStr

data Box { Box(Int, Box), End }

pub def pureSibling(x: Int): Box = Box(x, End)
pub def recB(n: Int): Box = if (n <= 0) End else { leafYield(); let a = recA(n - 1); Box(n, a) }
pub def recA(n: Int): Box = if (n <= 0) End else { let a = Box(n, End); let b = recB(n - 1); Box(n, b) }
pub def midA(x: Int): Box = { let a = Box(x, End); let b = midB(x + 1); Box(x, b) }
pub def midB(x: Int): Box = { leafYield(); Box(x, End) }
pub def leafYield(): Void = fiberYield()

def sumBox(b: Box): Int = match b { Box(v, r) -> v + sumBox(r), End -> 0 }

def main(): Void = {
    let ans = fiberScope(s -> {
        let f = scopeSpawn(s, () -> {
            sumBox(midA(1)) + sumBox(midA(2))
            + sumBox(midB(3)) + sumBox(midB(4))
            + sumBox(recA(4)) + sumBox(recA(3))
            + sumBox(recB(4)) + sumBox(recB(3))
            + sumBox(pureSibling(2))
        });
        fiberAwait(f)
    });
    printLn(intToStr(ans))
}
EOF

for variant in order_a order_b; do
    "$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/${variant}.sdr" -o "$TMP_DIR/${variant}.ll"
    "$CC" -O2 -S -emit-llvm -Wno-override-module -x ir "$TMP_DIR/${variant}.ll" -o "$TMP_DIR/${variant}_opt.ll"
    for sfn in "@__sdr_fn_midA" "@__sdr_fn_midB" "@__sdr_fn_recA" "@__sdr_fn_recB"; do
        PRE_BODY="$(extract_fn_ir "$TMP_DIR/${variant}.ll" "$sfn")"
        if [ -z "$PRE_BODY" ]; then
            echo "FAIL [order_${variant}]: missing $sfn in pre-O2 IR" >&2
            exit 1
        fi
        if printf '%s\n' "$PRE_BODY" | grep "__sdr_tlab_alloc_" | grep -qv "noinline"; then
            echo "FAIL [order_${variant}]: $sfn has TLAB call without noinline" >&2
            printf '%s\n' "$PRE_BODY" >&2
            exit 1
        fi
        OPT_BODY="$(extract_fn_ir "$TMP_DIR/${variant}_opt.ll" "$sfn")"
        if [ -n "$OPT_BODY" ] && printf '%s\n' "$OPT_BODY" | grep -qE "@__sdr_tls_thread|@llvm\.threadlocal\.address"; then
            echo "FAIL [order_${variant}]: TLS access leaked into $sfn after clang -O2" >&2
            exit 1
        fi
    done
    PURE_IR="$(extract_fn_ir "$TMP_DIR/${variant}.ll" "@__sdr_fn_pureSibling")"
    if [ -z "$PURE_IR" ] || ! printf '%s\n' "$PURE_IR" | grep -q "__sdr_tlab_alloc_masked" || printf '%s\n' "$PURE_IR" | grep "__sdr_tlab_alloc_masked" | grep -q "noinline"; then
        echo "FAIL [order_${variant}]: pureSibling should inline TLAB" >&2
        exit 1
    fi
done

echo "=== 3. Blocking sync primitives (Chan/MVar/L3 Effect) & user shadowing safety ==="
cat > "$TMP_DIR/sync_and_shadow.sdr" << 'EOF'
use std.conc.{fiberScope, scopeSpawn, fiberAwait, fiberYield, chanNew, chanSend, chanRecv, mvarEmpty, mvarPut, mvarTake}
use std.str.intToStr

data Item { Item(Int, Item), Done }

effect YieldEff {
    def step(v: Int): Int
}

// User shadowing a builtin name (`printLn`) that actually calls fiberYield()
def printLn(msg: String): Void = {
    let _ = msg;
    fiberYield()
}

pub def callsShadowed(n: Int): Item = {
    let a = Item(n, Done);
    printLn("hi");
    Item(n + 1, a)
}

pub def usesChan(ch: Chan Int, n: Int): Item = {
    let a = Item(n, Done);
    let v = match chanRecv(ch) { Some(x) -> x, None -> 0 };
    Item(v, a)
}

pub def usesMVar(mv: MVar Int, n: Int): Item = {
    let a = Item(n, Done);
    let v = mvarTake(mv);
    Item(v, a)
}

pub def usesL3Effect(n: Int): Int / YieldEff = {
    let a = Item(n, Done);
    let b = YieldEff.step(n);
    let c = Item(b, a);
    match c { Item(x, Item(y, _)) -> x + y, _ -> 0 }
}

def main(): Int = {
    let ch: Chan Int = chanNew(4);
    let mv: MVar Int = mvarEmpty();
    let ans = fiberScope(s -> {
        let _ = scopeSpawn(s, () -> {
            let _ = chanSend(ch, 10);
            let _ = chanSend(ch, 11);
            mvarPut(mv, 20);
            mvarPut(mv, 21)
        });
        let f = scopeSpawn(s, () -> {
            let i1 = callsShadowed(1);
            let i1b = callsShadowed(2);
            let i2 = usesChan(ch, 2);
            let i2b = usesChan(ch, 3);
            let i3 = usesMVar(mv, 3);
            let i3b = usesMVar(mv, 4);
            let e = match usesL3Effect(5) {
                v -> v,
                effect YieldEff.step(x), k -> resumeWith(k, x * 2) + 1,
            };
            let s1 = match i1 { Item(v, _) -> v, Done -> 0 };
            let s1b = match i1b { Item(v, _) -> v, Done -> 0 };
            let s2 = match i2 { Item(v, _) -> v, Done -> 0 };
            let s2b = match i2b { Item(v, _) -> v, Done -> 0 };
            let s3 = match i3 { Item(v, _) -> v, Done -> 0 };
            let s3b = match i3b { Item(v, _) -> v, Done -> 0 };
            s1 + s1b + s2 + s2b + s3 + s3b + e
        });
        fiberAwait(f)
    });
    ans
}
EOF

"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/sync_and_shadow.sdr" -o "$TMP_DIR/sync_and_shadow.ll"
"$CC" -O2 -S -emit-llvm -Wno-override-module -x ir "$TMP_DIR/sync_and_shadow.ll" -o "$TMP_DIR/sync_and_shadow_opt.ll"
for sfn in "@__sdr_fn_callsShadowed" "@__sdr_fn_usesChan" "@__sdr_fn_usesMVar"; do
    PRE_BODY="$(extract_fn_ir "$TMP_DIR/sync_and_shadow.ll" "$sfn")"
    if [ -z "$PRE_BODY" ]; then
        echo "FAIL [sync_shadow_pre]: missing $sfn in pre-O2 IR" >&2
        exit 1
    fi
    if printf '%s\n' "$PRE_BODY" | grep "__sdr_tlab_alloc_" | grep -qv "noinline"; then
        echo "FAIL [sync_shadow_pre]: $sfn has TLAB call without noinline" >&2
        printf '%s\n' "$PRE_BODY" >&2
        exit 1
    fi
    OPT_BODY="$(extract_fn_ir "$TMP_DIR/sync_and_shadow_opt.ll" "$sfn")"
    if [ -n "$OPT_BODY" ] && printf '%s\n' "$OPT_BODY" | grep -qE "@__sdr_tls_thread|@llvm\.threadlocal\.address"; then
        echo "FAIL [sync_shadow]: TLS access leaked into $sfn after clang -O2" >&2
        exit 1
    fi
done

echo "=== 4. Debug (-g) mode preserves function-level noinline on TLAB helpers ==="
"$SIDRA_BIN" --no-project --no-cache -g -e "$TMP_DIR/tlab_boundary.sdr" -o "$TMP_DIR/tlab_boundary_dbg.ll"
for tlab_fn in __sdr_tlab_alloc_atomic __sdr_tlab_alloc_masked; do
    if ! grep -q "^define .* @${tlab_fn}(.*noinline" "$TMP_DIR/tlab_boundary_dbg.ll"; then
        echo "FAIL [dbg_noinline]: expected noinline on @${tlab_fn} in -g mode" >&2
        exit 1
    fi
done

echo "=== 5. Multi-worker Fiber cross-OS-thread migration & GC stress test ==="
cat > "$TMP_DIR/fiber_stress.sdr" << 'EOF'
use std.conc.{fiberScope, scopeSpawn, fiberAwait, fiberYield}
use std.str.intToStr

data Node {
    NilN,
    ConsN(Int, Node),
}

// Non-suspending small helper (inlines TLAB)
pub def mkNode(x: Int, next: Node): Node = ConsN(x, next)

// Non-suspending loop (inlines TLAB + hoists TLS)
pub def buildAndSum(n: Int, seed: Int): Int = {
    let xs = for (i = 0, xs: Node = NilN) {
        if (i < n) {
            let cur = i;
            let xs = mkNode(cur + seed, xs);
            continue(cur + 1, xs)
        } else xs
    };
    let acc = cell 0;
    let cur = cell xs;
    for () {
        if (match @cur { NilN -> false, ConsN(_, _) -> true }) {
            match @cur {
                ConsN(v, rest) -> { acc <- @acc + v; cur <- rest },
                NilN -> (),
            };
            continue()
        }
    };
    @acc
}

// Suspending worker migrating across OS worker threads while mixing direct allocations,
// S->N helper calls, and non-suspending loops across fiberYield() boundaries.
pub def migratingWorker(workerId: Int, rounds: Int): Int = {
    let f = (k: Int) -> mkNode(k, NilN);
    let total = for (i = 0, total = 0) {
        if (i < rounds) {
            let cur = i;
            let a = ConsN(workerId + cur, NilN);
            let b = mkNode(cur * 2, a);
            let c = f(cur * 3);
            fiberYield();
            let d = ConsN(cur + 1, b);
            let e = mkNode(cur + 2, c);
            let loopSum = buildAndSum(64, cur);
            fiberYield();
            let h = match (d, e) {
                (ConsN(x, ConsN(y, _)), ConsN(z, _)) -> x + y + z,
                _ -> 0,
            };
            let total = total + h + loopSum;
            continue(cur + 1, total)
        } else total
    };
    total
}

def main(): Void = {
    let res = fiberScope(s -> {
        let fs = [
            scopeSpawn(s, () -> migratingWorker(0, 120)),
            scopeSpawn(s, () -> migratingWorker(1, 120)),
            scopeSpawn(s, () -> migratingWorker(2, 120)),
            scopeSpawn(s, () -> migratingWorker(3, 120)),
            scopeSpawn(s, () -> migratingWorker(4, 120)),
            scopeSpawn(s, () -> migratingWorker(5, 120)),
            scopeSpawn(s, () -> migratingWorker(6, 120)),
            scopeSpawn(s, () -> migratingWorker(7, 120)),
        ];
        let sum = cell 0;
        for f in fs {
            sum <- @sum + fiberAwait(f)
        };
        @sum
    });
    let expected = cell 0;
    for (w = 0) {
        if (w < 8) {
            for (i = 0) {
                if (i < 120) {
                    let cur = i;
                    // h = (cur+1) + (cur*2) + (cur+2) = 4*cur + 3
                    // buildAndSum(64, cur) = sum_{k=0..63} (k + cur) = 2016 + 64*cur
                    expected <- @expected + (4 * cur + 3) + (2016 + 64 * cur);
                    continue(cur + 1)
                }
            };
            continue(w + 1)
        }
    };
    if (res != @expected) {
        printLn("MISMATCH: got=" + intToStr(res) + " expected=" + intToStr(@expected));
        panic("fiber stress checksum mismatch")
    };
    printLn("OK:" + intToStr(res))
}
EOF

"$SIDRA_BIN" --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/fiber_stress.sdr" -o "$TMP_DIR/fiber_stress$EXE_EXT"
STRESS_OUT="$(SIDRA_THREADS=4 "$TMP_DIR/fiber_stress$EXE_EXT")"
case "$STRESS_OUT" in
    OK:*) ;;
    *)
        echo "FAIL [fiber_stress]: unexpected output: $STRESS_OUT" >&2
        exit 1
        ;;
esac

echo "=== 6. Multi-CGU incremental cache invalidation when callee becomes suspending ==="
PROJ_DIR="$TMP_DIR/cgu_cache_proj"
CACHE_DIR="$TMP_DIR/cgu_cache_store"
CAP_V1="$TMP_DIR/cgu_cap_v1"
CAP_V2="$TMP_DIR/cgu_cap_v2"
mkdir -p "$PROJ_DIR/src" "$CACHE_DIR" "$CAP_V1" "$CAP_V2"

cat > "$TMP_DIR/cc_cap.sh" << 'EOF'
#!/bin/sh
set -eu
is_ir=0
ir_src=""
for arg in "$@"; do
    if [ "$is_ir" -eq 1 ]; then ir_src="$arg"; is_ir=0
    elif [ "$arg" = "ir" ]; then is_ir=1; fi
done
if [ -n "$ir_src" ] && [ -n "${CAP_IR_DIR:-}" ]; then
    mkdir -p "$CAP_IR_DIR"
    tmp_ir="$CAP_IR_DIR/cgu_$$.ll"
    n=0
    while [ -e "$tmp_ir" ]; do n=$((n + 1)); tmp_ir="$CAP_IR_DIR/cgu_$$_${n}.ll"; done
    if [ "$ir_src" = "-" ]; then
        cat > "$tmp_ir"
        exec "$REAL_CC" "$@" < "$tmp_ir"
    elif [ -f "$ir_src" ]; then
        cp "$ir_src" "$tmp_ir"
    fi
fi
exec "$REAL_CC" "$@"
EOF
chmod +x "$TMP_DIR/cc_cap.sh"

cat > "$PROJ_DIR/sidra.toml" << 'EOF'
[package]
name = "tlab_cgu_cache"
version = "0.1.0"
EOF
# Recursive helper so Core inlining preserves the cross-module call edge mod_a.work -> mod_b.maybeYield
cat > "$PROJ_DIR/src/mod_b.sdr" << 'EOF'
pub def maybeYield(x: Int, k: Int): Int =
    if (k <= 0) x + 1 else maybeYield(x, k - 1)
EOF
cat > "$PROJ_DIR/src/mod_a.sdr" << 'EOF'
use mod_b.maybeYield
pub data Pair { Pair(Int, Pair), EndP }
pub def work(n: Int): Pair = {
    let xs = for (i = 0, xs: Pair = EndP) {
        if (i < n) {
            let cur = i;
            let a = Pair(cur, xs);
            let v = maybeYield(cur, 1);
            let xs = Pair(v, a);
            continue(cur + 1, xs)
        } else xs
    };
    xs
}
pub def sumPair(p: Pair): Int = {
    let acc = cell 0;
    let cur = cell p;
    for () {
        if (match @cur { EndP -> false, Pair(_, _) -> true }) {
            match @cur {
                Pair(v, rest) -> { acc <- @acc + v; cur <- rest },
                EndP -> (),
            };
            continue()
        }
    };
    @acc
}
EOF
cat > "$PROJ_DIR/src/main.sdr" << 'EOF'
use std.conc.{fiberScope, scopeSpawn, fiberAwait}
use std.str.intToStr
use mod_a.{work, sumPair}
def main(): Void = {
    let ans = fiberScope(s -> {
        let f1 = scopeSpawn(s, () -> sumPair(work(60)));
        let f2 = scopeSpawn(s, () -> sumPair(work(60)));
        fiberAwait(f1) + fiberAwait(f2)
    });
    printLn(intToStr(ans))
}
EOF

if [ "$IS_WIN" = "0" ]; then
    (cd "$PROJ_DIR" && SIDRA_CACHE_DIR="$CACHE_DIR" REAL_CC="$CC" CAP_IR_DIR="$CAP_V1" CC="$TMP_DIR/cc_cap.sh" "$SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/cgu_v1$EXE_EXT" >/dev/null)
else
    (cd "$PROJ_DIR" && SIDRA_CACHE_DIR="$CACHE_DIR" "$SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/cgu_v1$EXE_EXT" >/dev/null)
fi
V1_OUT="$(SIDRA_THREADS=4 "$TMP_DIR/cgu_v1$EXE_EXT")"

if [ "$IS_WIN" = "0" ]; then
    # Verify v1 captured multi-CGU IR has real cross-module call to mod_b.maybeYield and >=2 inlineable TLAB calls
    "$PYTHON" - "$CAP_V1" << 'PYEOF'
import glob, os, re, sys
work_defs = []
for f in sorted(glob.glob(os.path.join(sys.argv[1], "*.ll"))):
    ir = open(f, encoding="utf-8").read()
    m = re.search(r'^(define [^\n]*@"?__sdr_fn_mod_a\.work"?\([^\n]*\{(?:.*?)^\})', ir, re.M | re.S)
    if m and not m.group(1).startswith("define available_externally"):
        work_defs.append(m.group(1))
assert work_defs, "v1 captured CGU IR missing define for mod_a.work"
body = work_defs[0]
assert "@__sdr_fn_mod_b.maybeYield(" in body or '@"__sdr_fn_mod_b.maybeYield"(' in body, (
    f"v1 mod_a.work lost cross-module call to mod_b.maybeYield:\n{body}"
)
tlab_calls = re.findall(r'[^\n]*@__sdr_tlab_alloc_\w+[^\n]*', body)
assert len(tlab_calls) >= 2, f"expected >=2 TLAB calls in v1 mod_a.work, got {len(tlab_calls)}:\n{body}"
assert all("noinline" not in c for c in tlab_calls), f"v1 non-suspending mod_a.work should inline TLAB:\n{body}"
PYEOF
fi

# Now mutate ONLY mod_b.sdr to call fiberYield(); mod_a.sdr is untouched!
cat > "$PROJ_DIR/src/mod_b.sdr" << 'EOF'
use std.conc.fiberYield
pub def maybeYield(x: Int, k: Int): Int =
    if (k <= 0) { fiberYield(); x + 1 } else maybeYield(x, k - 1)
EOF

if [ "$IS_WIN" = "0" ]; then
    (cd "$PROJ_DIR" && SIDRA_CACHE_DIR="$CACHE_DIR" SIDRA_CACHE_STATS=1 REAL_CC="$CC" CAP_IR_DIR="$CAP_V2" CC="$TMP_DIR/cc_cap.sh" "$SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/cgu_v2$EXE_EXT" 2>"$TMP_DIR/cgu_v2.stats" >/dev/null)
else
    (cd "$PROJ_DIR" && SIDRA_CACHE_DIR="$CACHE_DIR" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/cgu_v2$EXE_EXT" 2>"$TMP_DIR/cgu_v2.stats" >/dev/null)
fi
V2_OUT="$(SIDRA_THREADS=4 "$TMP_DIR/cgu_v2$EXE_EXT")"
if [ "$V1_OUT" != "$V2_OUT" ]; then
    echo "FAIL [cgu_cache_inval]: v1=$V1_OUT vs v2=$V2_OUT" >&2
    exit 1
fi

if [ "$IS_WIN" = "0" ]; then
    # Verify mod_a CGU was genuinely recompiled in v2 (captured in CAP_V2), retains real call + >=2 TLAB calls
    # ALL marked noinline, and after clang -O2 has ZERO TLS accesses in mod_a.work!
    "$PYTHON" - "$CAP_V2" "$CC" "$TMP_DIR/cgu_v2_work_opt.ll" << 'PYEOF'
import glob, os, re, subprocess, sys
cap_dir, cc, opt_out = sys.argv[1:4]
work_file = None
work_body = None
for f in sorted(glob.glob(os.path.join(cap_dir, "*.ll"))):
    ir = open(f, encoding="utf-8").read()
    m = re.search(r'^(define [^\n]*@"?__sdr_fn_mod_a\.work"?\([^\n]*\{(?:.*?)^\})', ir, re.M | re.S)
    if m and not m.group(1).startswith("define available_externally"):
        work_file = f
        work_body = m.group(1)
        break
assert work_file is not None, (
    f"mod_a CGU was NOT recompiled in v2 (stale CGU cache hit)! captured={sorted(os.listdir(cap_dir))}"
)
assert "@__sdr_fn_mod_b.maybeYield(" in work_body or '@"__sdr_fn_mod_b.maybeYield"(' in work_body, (
    f"v2 mod_a.work lost cross-module call to mod_b.maybeYield:\n{work_body}"
)
tlab_calls = re.findall(r'[^\n]*@__sdr_tlab_alloc_\w+[^\n]*', work_body)
assert len(tlab_calls) >= 2, f"expected >=2 TLAB calls in v2 mod_a.work, got {len(tlab_calls)}:\n{work_body}"
assert all("noinline" in c for c in tlab_calls), f"v2 mod_a.work TLAB calls must all carry noinline:\n{work_body}"

subprocess.run([cc, "-O2", "-S", "-emit-llvm", "-Wno-override-module", "-x", "ir", work_file, "-o", opt_out], check=True)
opt_ir = open(opt_out, encoding="utf-8").read()
m_opt = re.search(r'^(define [^\n]*@"?__sdr_fn_mod_a\.work"?\([^\n]*\{(?:.*?)^\})', opt_ir, re.M | re.S)
assert m_opt, "v2 mod_a.work missing from post-O2 CGU IR"
assert "@__sdr_tls_thread" not in m_opt.group(1) and "@llvm.threadlocal.address" not in m_opt.group(1), (
    f"TLS access leaked into recompiled v2 mod_a.work after clang -O2:\n{m_opt.group(1)}"
)
PYEOF
else
    # On Windows (cannot directly spawn `.sh` CC wrapper), verify v2 emitted IR directly
    (cd "$PROJ_DIR" && "$SIDRA_BIN" build --no-cache -O2 -e -o "$TMP_DIR/cgu_v2.ll" >/dev/null)
    "$CC" -O2 -S -emit-llvm -Wno-override-module -x ir "$TMP_DIR/cgu_v2.ll" -o "$TMP_DIR/cgu_v2_opt.ll"
    "$PYTHON" - "$TMP_DIR/cgu_v2.ll" "$TMP_DIR/cgu_v2_opt.ll" << 'PYEOF'
import re, sys
pre_ir = open(sys.argv[1], encoding="utf-8").read()
opt_ir = open(sys.argv[2], encoding="utf-8").read()
m_pre = re.search(r'^(define [^\n]*@"?__sdr_fn_mod_a\.work"?\([^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
assert m_pre, "v2 IR missing mod_a.work"
tlab_calls = re.findall(r'[^\n]*@__sdr_tlab_alloc_\w+[^\n]*', m_pre.group(1))
assert len(tlab_calls) >= 2 and all("noinline" in c for c in tlab_calls), (
    f"v2 mod_a.work must retain >=2 noinline TLAB calls:\n{m_pre.group(1)}"
)
m_opt = re.search(r'^(define [^\n]*@"?__sdr_fn_mod_a\.work"?\([^\n]*\{(?:.*?)^\})', opt_ir, re.M | re.S)
assert m_opt is None or ("@__sdr_tls_thread" not in m_opt.group(1) and "@llvm.threadlocal.address" not in m_opt.group(1)), (
    f"TLS access leaked into v2 mod_a.work after clang -O2:\n{m_opt.group(1)}"
)
PYEOF
fi

echo "=== 7. C callback (fnPtrTyped) as the ONLY Fiber entry preserves noinline & zero TLS across yield ==="
cat > "$TMP_DIR/cb_invoke.c" << 'EOF'
#include <stdint.h>
int64_t sdr_tlab_cb_invoke(int64_t (*f)(int64_t), int64_t n) { return f(n); }
EOF
cat > "$TMP_DIR/cb_fiber_only.sdr" << 'EOF'
use sys.ffi.fnPtrTyped
use std.conc.{fiberSpawn, fiberAwait, fiberYield}
extern "sdr_tlab_cb_invoke" def invoke(f: CFnPtr (Int -> Int), n: Int): Int
data Node { End, Link(Int, Node) }
pub def work(n: Int): Node = {
    let xs = for (i = 0, xs: Node = End) {
        if (i < n) {
            let xs = Link(i, xs);
            fiberYield();
            let xs = Link(i + 1, xs);
            continue(i + 1, xs)
        } else xs
    };
    xs
}
def entry(n: Int): Int = fiberAwait(fiberSpawn(() -> match work(n) { End -> 0, Link(k, _) -> k }))
def main(): Int = invoke(fnPtrTyped(entry), 42)
EOF

"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/cb_fiber_only.sdr" -o "$TMP_DIR/cb_fiber_only.ll"
"$CC" -O2 -S -emit-llvm -Wno-override-module -x ir "$TMP_DIR/cb_fiber_only.ll" -o "$TMP_DIR/cb_fiber_only_opt.ll"
"$PYTHON" - "$TMP_DIR/cb_fiber_only.ll" "$TMP_DIR/cb_fiber_only_opt.ll" << 'PYEOF'
import re, sys
pre_ir = open(sys.argv[1], encoding="utf-8").read()
opt_ir = open(sys.argv[2], encoding="utf-8").read()

m_work = re.search(r'^(define [^\n]*@"?__sdr_fn_work"?\([^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
assert m_work, "missing @__sdr_fn_work in cb_fiber_only pre-O2 IR"
tlab_calls = re.findall(r'[^\n]*@__sdr_tlab_alloc_\w+[^\n]*', m_work.group(1))
assert len(tlab_calls) >= 2, f"expected >=2 TLAB calls in cb_fiber_only work:\n{m_work.group(1)}"
assert all("noinline" in c for c in tlab_calls), f"cb_fiber_only work TLAB calls must all carry noinline:\n{m_work.group(1)}"

fns = re.findall(r'^(define [^\n]+\{(?:.*?)^\})', opt_ir, re.M | re.S)
susp_checked = 0
for fn in fns:
    if "@sdr_fiber_yield(" in fn:
        susp_checked += 1
        assert "@__sdr_tls_thread" not in fn and "@llvm.threadlocal.address" not in fn, (
            f"TLS access leaked across sdr_fiber_yield in callback-only Fiber program:\n{fn}"
        )
assert susp_checked >= 1, f"expected >=1 post-O2 function calling @sdr_fiber_yield, found {susp_checked}"
PYEOF

"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/cb_fiber_only.ll" -x c "$TMP_DIR/cb_invoke.c" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS \
    -o "$TMP_DIR/cb_fiber_only$EXE_EXT"
set +e
"$TMP_DIR/cb_fiber_only$EXE_EXT"
CB_RC=$?
set -e
if [ "$CB_RC" -ne 42 ]; then
    echo "FAIL [cb_fiber_only_run]: expected exit code 42, got $CB_RC" >&2
    exit 1
fi

echo "=== 8. Native one-shot Layer-3 algebraic effect (suspend/resume) preserves noinline & zero TLS ==="
cat > "$TMP_DIR/l3_oneshot_eff.sdr" << 'EOF'
effect Pause { def step(x: Int): Int }
data Node { End, Link(Int, Node) }
pub def work(n: Int): Node / Pause = {
    let xs = for (i = 0, xs: Node = End) {
        if (i < n) {
            let xs = Link(i, xs);
            let j = Pause.step(i);
            let xs = Link(j, xs);
            continue(i + 1, xs)
        } else xs
    };
    xs
}
def main(): Int = match work(42) {
    End -> 0,
    Link(k, _) -> k,
    effect Pause.step(x), k -> resumeWith(k, x + 1),
}
EOF

"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/l3_oneshot_eff.sdr" -o "$TMP_DIR/l3_oneshot_eff.ll"
"$CC" -O2 -S -emit-llvm -Wno-override-module -x ir "$TMP_DIR/l3_oneshot_eff.ll" -o "$TMP_DIR/l3_oneshot_eff_opt.ll"
"$PYTHON" - "$TMP_DIR/l3_oneshot_eff.ll" "$TMP_DIR/l3_oneshot_eff_opt.ll" << 'PYEOF'
import re, sys
pre_ir = open(sys.argv[1], encoding="utf-8").read()
opt_ir = open(sys.argv[2], encoding="utf-8").read()

# Must actually lower to native Layer-3 Fiber effect runtime primitives (never vacuous)
for sym in ("@sdr_eff_run(", "@sdr_eff_suspend(", "@sdr_eff_resume("):
    assert sym in pre_ir, f"expected native Layer-3 primitive {sym} in l3_oneshot_eff pre-O2 IR"

m_work = re.search(r'^(define [^\n]*@"?__sdr_fn_work"?\([^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
assert m_work, "missing @__sdr_fn_work in l3_oneshot_eff pre-O2 IR"
tlab_calls = re.findall(r'[^\n]*@__sdr_tlab_alloc_\w+[^\n]*', m_work.group(1))
assert len(tlab_calls) >= 2, f"expected >=2 TLAB calls in l3_oneshot_eff work:\n{m_work.group(1)}"
assert all("noinline" in c for c in tlab_calls), f"l3_oneshot_eff work TLAB calls must all carry noinline:\n{m_work.group(1)}"

fns = re.findall(r'^(define [^\n]+\{(?:.*?)^\})', opt_ir, re.M | re.S)
eff_checked = 0
for fn in fns:
    if any(p in fn for p in ("@sdr_eff_suspend(", "@sdr_eff_resume(", "@sdr_eff_run(")):
        eff_checked += 1
        assert "@__sdr_tls_thread" not in fn and "@llvm.threadlocal.address" not in fn, (
            f"TLS access leaked into Layer-3 effect suspend/resume function after clang -O2:\n{fn}"
        )
assert eff_checked >= 2, f"expected >=2 post-O2 functions calling sdr_eff_{{run,suspend,resume}}, found {eff_checked}"
PYEOF

"$SIDRA_BIN" --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/l3_oneshot_eff.sdr" -o "$TMP_DIR/l3_oneshot_eff$EXE_EXT"
set +e
"$TMP_DIR/l3_oneshot_eff$EXE_EXT"
EFF_RC=$?
set -e
if [ "$EFF_RC" -ne 42 ]; then
    echo "FAIL [l3_oneshot_eff_run]: expected exit code 42, got $EFF_RC" >&2
    exit 1
fi

echo "=== 9. Segregated noscan slab TLAB + masked nursery TLAB + TLS cache & suspending safety ==="
cat > "$TMP_DIR/atomic_tlab.sdr" << 'EOF'
use std.conc.{fiberScope, scopeSpawn, fiberAwait, fiberYield}
use std.str.intToStr
use sys.ffi.{allocBytes, setByte, byteAt, toInt}

extern "gc_collect_major" def c_gc_collect_major(): Void

data PairBox {
    PBEmpty,
    PBVal(Int, PairBox),
}

// Non-suspending loop with multiple escaping constant-size + dynamic atomic allocations:
// MUST hoist %__tlab_tls/%__tlab_self once to entry and route constant-size allocs through *_thr.
pub def dynAtomicLoop(n: Int, tag: String): Int = {
    let ring: MutArray String = arrayNew(8, "");
    let pring: MutArray PairBox = arrayNew(8, PBEmpty);
    let acc = for (i = 0, acc = 0) {
        if (i < n) {
            let cur = i;
            let s1 = strConcat(tag, intToStr(cur));
            let s2 = strSlice(s1, 0, if (strLen(s1) > 4) 4 else strLen(s1));
            let p1 = PBVal(cur, PBEmpty);
            let p2 = PBVal(cur + 1, p1);
            arraySet(ring, cur % 8, s1);
            arraySet(ring, (cur + 1) % 8, s2);
            arraySet(pring, cur % 8, p1);
            arraySet(pring, (cur + 1) % 8, p2);
            let pv = match (arrayGet(pring, cur % 8), arrayGet(pring, (cur + 1) % 8)) {
                (PBVal(a, _), PBVal(b, _)) -> a + b,
                _ -> 0,
            };
            let acc = acc + strLen(arrayGet(ring, cur % 8)) + strLen(arrayGet(ring, (cur + 1) % 8)) + (pv % 7);
            continue(cur + 1, acc)
        } else acc
    };
    acc
}

// Recursive non-suspending helper (exercises mcCyclicScc TLAB inline heuristic + TLS caching)
pub def dynAtomicRec(d: Int, seed: Int): String =
    if (d <= 0) strConcat("r", intToStr(seed % 97))
    else {
        let l = dynAtomicRec(d - 1, seed * 2 + 1);
        let r = dynAtomicRec(d - 1, seed * 2 + 2);
        let s = strConcat(l, r);
        if (strLen(s) > 48) strSlice(s, 0, 48) else s
    }

// Boundary check: 0, 1, 8, 9, 504 (exact nursery limit), 505 (slow path), 1024 (slow path), -1 (legacy wrap)
pub def checkBoundaries(): Int = {
    let mkStr = (n: Int) -> {
        let p = allocBytes(n);
        for (i = 0) {
            if (i < n) {
                setByte(p, i, 65 + (i % 26));
                continue(i + 1)
            }
        };
        p
    };
    let b0 = mkStr(0);
    let b1 = mkStr(1);
    let b8 = mkStr(8);
    let b9 = mkStr(9);
    let b504 = mkStr(504);
    let b505 = mkStr(505);
    let b1024 = mkStr(1024);
    let bneg = allocBytes(-1);
    c_gc_collect_major();
    let ok =
        byteAt(b1, 0) == 65
        && byteAt(b8, 7) == 65 + 7
        && byteAt(b9, 8) == 65 + 8
        && byteAt(b504, 0) == 65
        && byteAt(b504, 503) == 65 + (503 % 26)
        && byteAt(b505, 0) == 65
        && byteAt(b505, 504) == 65 + (504 % 26)
        && byteAt(b1024, 1023) == 65 + (1023 % 26)
        && toInt(b0) != 0 && toInt(bneg) != 0;
    if (ok) 1 else 0
}

// Suspending function performing dynamic atomic allocations across fiberYield():
// MUST keep `noinline` on all TLAB calls and leak zero TLS into post-O2 IR.
pub def suspDynAtomic(n: Int, tag: String): String = {
    let curStr = for (i = 0, curStr = tag) {
        if (i < n) {
            let k = i;
            let a = strConcat(curStr, intToStr(k));
            fiberYield();
            let b = strSlice(a, 0, if (strLen(a) > 20) 20 else strLen(a));
            let curStr = strConcat(b, "x");
            continue(k + 1, curStr)
        } else curStr
    };
    curStr
}

def main(): Void = {
    let bOk = checkBoundaries();
    let r = fiberScope(s -> {
        let f1 = scopeSpawn(s, () -> dynAtomicLoop(200, "t-"));
        let f2 = scopeSpawn(s, () -> strLen(dynAtomicRec(5, 3)));
        let f3 = scopeSpawn(s, () -> strLen(suspDynAtomic(40, "s")));
        let f4 = scopeSpawn(s, () -> dynAtomicLoop(150, "u-"));
        fiberAwait(f1) + fiberAwait(f2) + fiberAwait(f3) + fiberAwait(f4)
    });
    if (bOk != 1) {
        printLn("BOUNDARY_FAIL")
    } else {
        printLn("OK:" + intToStr(r))
    }
}
EOF

"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/atomic_tlab.sdr" -o "$TMP_DIR/atomic_tlab.ll"
"$CC" -O2 -S -emit-llvm -Wno-override-module -x ir "$TMP_DIR/atomic_tlab.ll" -o "$TMP_DIR/atomic_tlab_opt.ll"
"$PYTHON" - "$TMP_DIR/atomic_tlab.ll" "$TMP_DIR/atomic_tlab_opt.ll" << 'PYEOF'
import re, sys
pre_ir = open(sys.argv[1], encoding="utf-8").read()
opt_ir = open(sys.argv[2], encoding="utf-8").read()

# All 4 TLAB helpers exist without function-level noinline at -O2:
# - masked nursery helpers MUST check capacity in integer space before `getelementptr inbounds ... %cur` (LLVM 20 poison soundness)
# - atomic helpers MUST use the segregated noscan slab pop fast path (`llvm.cttz.i64`) falling back to `@gc_alloc_atomic_uninit_slab_v1`
for fn in (
    "__sdr_tlab_alloc_masked",
    "__sdr_tlab_alloc_masked_thr",
):
    m = re.search(rf'^(define [^\n]*@{fn}\([^\n]*\n(?:.*?)^\}})', pre_ir, re.M | re.S)
    assert m, f"missing TLAB helper @{fn}"
    hdr_line = m.group(1).splitlines()[0]
    assert "noinline" not in hdr_line, f"unexpected noinline on @{fn}: {hdr_line}"
    m_nurs = re.search(r'\nnurs_ok:\n(.*?)\nfast:\n(.*?)\nslow:\n', m.group(1), re.S)
    assert m_nurs, f"missing nurs_ok/fast/slow structure in @{fn}:\n{m.group(1)}"
    nurs_ok_blk, fast_blk = m_nurs.group(1), m_nurs.group(2)
    assert not re.search(r'getelementptr inbounds[^\n]*%cur\b', nurs_ok_blk), (
        f"@{fn} computes getelementptr inbounds on %cur before capacity check:\n{nurs_ok_blk}"
    )
    assert "icmp uge i64 %rem, %totalBytes" in nurs_ok_blk and "icmp ule i64 %cur_i, %end_i" in nurs_ok_blk, (
        f"@{fn} missing integer capacity check in nurs_ok:\n{nurs_ok_blk}"
    )
    assert "%next = getelementptr inbounds i8, ptr %cur, i64 %totalBytes" in fast_blk, (
        f"@{fn} missing inbounds %next update inside fast block:\n{fast_blk}"
    )

for fn in (
    "__sdr_tlab_alloc_atomic",
    "__sdr_tlab_alloc_atomic_thr",
):
    m = re.search(rf'^(define [^\n]*@{fn}\([^\n]*\n(?:.*?)^\}})', pre_ir, re.M | re.S)
    assert m, f"missing TLAB helper @{fn}"
    hdr_line = m.group(1).splitlines()[0]
    assert "noinline" not in hdr_line, f"unexpected noinline on @{fn}: {hdr_line}"
    assert "llvm.cttz.i64" in m.group(1) and "tail call ptr @gc_alloc_atomic_uninit_slab_v1(" in m.group(1), (
        f"@{fn} missing segregated slab pop fast path or versioned slow path:\n{m.group(1)}"
    )

assert "@__sdr_tlab_alloc_atomic_dyn" not in pre_ir, "unexpected removed _dyn helper in IR"

# Non-suspending loop inlines TLAB and hoists TLS once to entry:
m_loop = re.search(r'^(define [^\n]*@"?__sdr_fn_dynAtomicLoop"?\([^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
assert m_loop, "missing dynAtomicLoop in pre-O2 IR"
body = m_loop.group(1)
calls = re.findall(r'[^\n]*@__sdr_tlab_alloc_(?:atomic|masked)(?:_thr)?\([^\n]*', body)
assert calls, f"expected TLAB call in dynAtomicLoop:\n{body}"
assert all("noinline" not in c for c in calls), f"unexpected noinline on TLAB call in dynAtomicLoop:\n{calls}"
assert "%__tlab_tls = call ptr @llvm.threadlocal.address.p0(ptr @__sdr_tls_thread)" in body, "expected hoisted %__tlab_tls in dynAtomicLoop"
assert body.count("%__tlab_tls =") == 1, "expected exactly 1 hoisted %__tlab_tls in dynAtomicLoop"

# Suspending dynamic atomic function keeps noinline on ALL TLAB calls (if any) and leaks zero TLS post-O2
m_susp = re.search(r'^(define [^\n]*@"?__sdr_fn_suspDynAtomic"?\([^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
assert m_susp, "missing suspDynAtomic in pre-O2 IR"
s_calls = re.findall(r'[^\n]*@__sdr_tlab_alloc_\w+\([^\n]*', m_susp.group(1))
assert all("noinline" in c for c in s_calls), f"suspDynAtomic MUST keep noinline on all TLAB calls:\n{s_calls}"

# Post-O2 soundness: zero TLS leak in any suspending function + single entry TLS hoist in dynAtomicLoop
fns = re.findall(r'^(define [^\n]+\{(?:.*?)^\})', opt_ir, re.M | re.S)
for fn in fns:
    header = fn.splitlines()[0]
    if "@sdr_fiber_yield(" in fn:
        assert "@__sdr_tls_thread" not in fn and "@llvm.threadlocal.address" not in fn, (
            f"TLS leaked into suspending function post-O2:\n{fn}"
        )
    if "@__sdr_fn_dynAtomicLoop(" in header:
        blocks = re.split(r'\n(?=[A-Za-z0-9_.-]+:)', fn)
        entry_blk = next((b for b in blocks if b.startswith("entry:")), "")
        assert "@llvm.threadlocal.address.p0(ptr @__sdr_tls_thread)" in entry_blk, f"dynAtomicLoop did not hoist TLS to entry:\n{fn}"
        non_entry = "\n".join(b for b in blocks[1:] if not b.startswith("entry:"))
        assert "@llvm.threadlocal.address" not in non_entry, f"dynAtomicLoop has TLS call outside entry:\n{fn}"
PYEOF

"$SIDRA_BIN" --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/atomic_tlab.sdr" -o "$TMP_DIR/atomic_tlab$EXE_EXT"
AT_OUT="$("$TMP_DIR/atomic_tlab$EXE_EXT")"
case "$AT_OUT" in
    OK:*) ;;
    *) echo "FAIL [atomic_tlab_run]: unexpected output: $AT_OUT" >&2; exit 1 ;;
esac
# Cross-check under GC stress (every few allocs triggers GC)
AT_STRESS="$(SIDRA_GC_STRESS=7 "$TMP_DIR/atomic_tlab$EXE_EXT")"
if [ "$AT_STRESS" != "$AT_OUT" ]; then
    echo "FAIL [atomic_tlab_gc_stress]: mismatch under SIDRA_GC_STRESS=7: $AT_STRESS vs $AT_OUT" >&2
    exit 1
fi

echo "=== 10. Pinned non-moving slab invariant for CancelHandle/MVar/ForeignPtr under nursery evacuation ==="
cat > "$TMP_DIR/pinned_conc_evac.c" << 'EOF'
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "gc.h"
#include "sdr_conc.h"

extern void *sdr_cancel_new(void);
extern int64_t sdr_cancel_live_count(void);
extern void *sdr_mvar_new(void *init_box, int32_t is_full);

static volatile int fp_cleanup_count = 0;
static void fp_cleanup(void *arg) {
    (void)arg;
    fp_cleanup_count++;
}

__attribute__((noinline)) static void fill_sparse_nursery(void) {
    for (int g = 0; g < 1100; ++g) {
        uintptr_t *dead = (uintptr_t *)gc_alloc_masked(224, 0);
        dead[0] = (uintptr_t)g;
    }
}

__attribute__((noinline)) static void scrub_stack(void) {
    volatile uint64_t pad[512];
    for (int i = 0; i < 512; ++i) pad[i] = 0;
    (void)pad[0];
}

__attribute__((noinline)) static void alloc_handles_in_holders(
    void **cancel_holder,
    void **mvar_holder,
    void **fp_holder,
    uintptr_t *expected_cancel,
    uintptr_t *expected_mvar,
    uintptr_t *expected_fp
) {
    for (int i = 0; i < 24; ++i) {
        fill_sparse_nursery();
        void *ch = sdr_cancel_new();
        assert(ch != NULL);
        cancel_holder[i] = ch;
        expected_cancel[i] = (uintptr_t)ch ^ 0x5a5a5a5a5a5a5a5aULL;

        fill_sparse_nursery();
        void *mv = sdr_mvar_new(NULL, 0);
        assert(mv != NULL);
        mvar_holder[i] = mv;
        expected_mvar[i] = (uintptr_t)mv ^ 0xa5a5a5a5a5a5a5a5ULL;

        fill_sparse_nursery();
        void *fp = gc_foreign_ptr_new((void *)(uintptr_t)(0x1000 + i), fp_cleanup, 64);
        assert(fp != NULL);
        fp_holder[i] = fp;
        expected_fp[i] = (uintptr_t)fp ^ 0x3c3c3c3c3c3c3c3cULL;
    }
    gc_write_barrier(cancel_holder);
    gc_write_barrier(mvar_holder);
    gc_write_barrier(fp_holder);
}

int main(void) {
    int anchor = 0;
    gc_init_with_stack(131072, &anchor);
    gc_enable_generational();

    /* Exact pointer masks keeping 24 CancelHandles, 24 MVars, and 24 ForeignPtrs alive */
    uint64_t mask24 = (1ULL << 24) - 1ULL;
    void **cancel_holder = (void **)gc_alloc_masked(24 * sizeof(void *), mask24);
    void **mvar_holder = (void **)gc_alloc_masked(24 * sizeof(void *), mask24);
    void **fp_holder = (void **)gc_alloc_masked(24 * sizeof(void *), mask24);
    int64_t h_cancel = gc_handle_new(cancel_holder);
    int64_t h_mvar = gc_handle_new(mvar_holder);
    int64_t h_fp = gc_handle_new(fp_holder);

    uintptr_t expected_cancel[24];
    uintptr_t expected_mvar[24];
    uintptr_t expected_fp[24];
    alloc_handles_in_holders(cancel_holder, mvar_holder, fp_holder, expected_cancel, expected_mvar, expected_fp);
    cancel_holder = NULL;
    mvar_holder = NULL;
    fp_holder = NULL;

    /* Create 96 retained sparse nurseries (>64 threshold, >=16 MiB reclaim) so evacuation MUST trigger */
    int64_t pin_handles[96];
    void **pin_holder = (void **)gc_alloc_masked(64 * sizeof(void *), UINT64_MAX);
    void **pin_holder2 = (void **)gc_alloc_masked(32 * sizeof(void *), (1ULL << 32) - 1ULL);
    pin_handles[0] = gc_handle_new(pin_holder);
    pin_handles[1] = gc_handle_new(pin_holder2);
    for (int i = 0; i < 96; ++i) {
        fill_sparse_nursery();
        uintptr_t *pin = (uintptr_t *)gc_alloc_masked(24, 0);
        pin[0] = (uintptr_t)(0xfeed0000 + i);
        if (i < 64) pin_holder[i] = pin;
        else pin_holder2[i - 64] = pin;
    }
    gc_write_barrier(pin_holder);
    gc_write_barrier(pin_holder2);
    pin_holder = NULL;
    pin_holder2 = NULL;
    scrub_stack();

    assert(sdr_cancel_live_count() == 24);
    gc_collect_major();
    assert(sdr_cancel_live_count() == 24);
    /* Force a second round with 96 more sparse nurseries so evac definitely moves movable objects */
    void **pin_holder3 = (void **)gc_alloc_masked(64 * sizeof(void *), UINT64_MAX);
    void **pin_holder4 = (void **)gc_alloc_masked(32 * sizeof(void *), (1ULL << 32) - 1ULL);
    pin_handles[2] = gc_handle_new(pin_holder3);
    pin_handles[3] = gc_handle_new(pin_holder4);
    for (int i = 0; i < 96; ++i) {
        fill_sparse_nursery();
        uintptr_t *pin = (uintptr_t *)gc_alloc_masked(24, 0);
        pin[0] = (uintptr_t)(0xcafe0000 + i);
        if (i < 64) pin_holder3[i] = pin;
        else pin_holder4[i - 64] = pin;
    }
    gc_write_barrier(pin_holder3);
    gc_write_barrier(pin_holder4);
    pin_holder3 = NULL;
    pin_holder4 = NULL;
    scrub_stack();
    gc_collect_major();
    assert(sdr_cancel_live_count() == 24);
    gc_collect_major();
    assert(sdr_cancel_live_count() == 24);
    /* Assert movable objects were genuinely evacuated during the run */
    assert(gc_evac_nurseries_reclaimed() > 0 && gc_evac_objects_moved() > 0);
    for (int k = 0; k < 4; ++k) gc_handle_free(pin_handles[k]);

    void **ch_arr = (void **)gc_handle_get(h_cancel);
    void **mv_arr = (void **)gc_handle_get(h_mvar);
    void **fp_arr = (void **)gc_handle_get(h_fp);
    for (int i = 0; i < 24; ++i) {
        uintptr_t orig_ch = expected_cancel[i] ^ 0x5a5a5a5a5a5a5a5aULL;
        uintptr_t orig_mv = expected_mvar[i] ^ 0xa5a5a5a5a5a5a5a5ULL;
        uintptr_t orig_fp = expected_fp[i] ^ 0x3c3c3c3c3c3c3c3cULL;
        /* Handles MUST stay at their original non-moving slab addresses and match ConcHdr.gc_handle */
        assert((uintptr_t)ch_arr[i] == orig_ch);
        assert((uintptr_t)mv_arr[i] == orig_mv);
        assert((uintptr_t)fp_arr[i] == orig_fp);
        void *raw_ch = *(void **)ch_arr[i];
        void *raw_mv = *(void **)mv_arr[i];
        assert(raw_ch != NULL && *(void **)((uintptr_t)raw_ch + 8) == ch_arr[i]);
        assert(raw_mv != NULL && *(void **)((uintptr_t)raw_mv + 8) == mv_arr[i]);
        assert((uintptr_t)gc_foreign_ptr_get(fp_arr[i]) == (uintptr_t)(0x1000 + i));
    }
    assert(fp_cleanup_count == 0);
    gc_handle_free(h_cancel);
    gc_handle_free(h_mvar);
    gc_handle_free(h_fp);
    printf("OK: pinned_conc_evac cancel=24 mvar=24 fp=24 evac_recl=%lld evac_moved=%lld\n",
           (long long)gc_evac_nurseries_reclaimed(), (long long)gc_evac_objects_moved());
    return 0;
}
EOF
# shellcheck disable=SC2086
"$CC" $HOST_CC_TARGET -O2 -Iruntime/include "$TMP_DIR/pinned_conc_evac.c" "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/pinned_conc_evac$EXE_EXT"
PCE_OUT="$("$TMP_DIR/pinned_conc_evac$EXE_EXT")"
echo "  $PCE_OUT"
case "$PCE_OUT" in
    OK:\ pinned_conc_evac*) ;;
    *) echo "FAIL [pinned_conc_evac]: $PCE_OUT" >&2; exit 1 ;;
esac

echo "=== 11. Exact nursery-end boundary (494->495 x 504B + remaining-8B min request) ==="
cat > "$TMP_DIR/nursery_end_boundary.sdr" << 'EOF'
use std.str.intToStr
use sys.ffi.{allocBytes, setByte, byteAt}

// Repeatedly allocate 504B payloads (512B slots with 8B header) across multiple full 256KiB nurseries
// (data area = 252KiB = 494 * 512B exact fill; 495th hits cur == end), then check 0B/8B tail requests.
pub def stressFullNursery(rounds: Int): Int = {
    let ok = cell 1;
    let keep: MutArray Ptr = arrayNew(16, allocBytes(0));
    for (i = 0) {
        if (i < rounds) {
            let k = i;
            let p = allocBytes(504);
            let mark = k % 251;
            setByte(p, 0, mark);
            setByte(p, 503, (mark + 17) % 251);
            if (byteAt(p, 0) != mark || byteAt(p, 503) != (mark + 17) % 251) {
                ok <- 0
            };
            arraySet(keep, k % 16, p);
            if (k % 17 == 0) {
                let m = allocBytes(8);
                setByte(m, 0, mark);
                setByte(m, 7, (mark + 3) % 251);
                if (byteAt(m, 0) != mark || byteAt(m, 7) != (mark + 3) % 251) {
                    ok <- 0
                }
            };
            continue(k + 1)
        }
    };
    @ok
}

def main(): Void = {
    let r = stressFullNursery(1200);
    printLn("END_BOUNDARY:" + intToStr(r))
}
EOF
"$SIDRA_BIN" --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/nursery_end_boundary.sdr" -o "$TMP_DIR/nursery_end_boundary$EXE_EXT"
EB_OUT="$("$TMP_DIR/nursery_end_boundary$EXE_EXT")"
if [ "$EB_OUT" != "END_BOUNDARY:1" ]; then
    echo "FAIL [nursery_end_boundary]: got $EB_OUT" >&2
    exit 1
fi
# Also verify with exact-end C probe calling extracted TLAB helpers directly at cur == end and cur + 8 == end
"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/atomic_tlab.sdr" -o "$TMP_DIR/atomic_tlab_r2.ll"
"$PYTHON" - "$TMP_DIR/atomic_tlab_r2.ll" "$TMP_DIR/tlab_helpers_pub.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
# Expose the 2 masked nursery TLAB helpers for direct boundary testing
for fn in (
    "__sdr_tlab_alloc_masked",
    "__sdr_tlab_alloc_masked_thr",
):
    ir = ir.replace(f"define internal noalias nonnull ptr @{fn}(", f"define noalias nonnull ptr @{fn}(")
    if re.search(r'^define .*@main\(', ir, re.M):
        ir = re.sub(r'^(define .*?)@main\(', r'\1@sidra_unused_main(', ir, flags=re.M)
open(sys.argv[2], "w", encoding="utf-8").write(ir)
PYEOF
cat > "$TMP_DIR/tlab_end_probe.c" << 'EOF'
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include "gc.h"

extern void *__sdr_tlab_alloc_masked(int64_t totalBytes, int64_t hdrConst, int64_t byteSz, int64_t ptrMask);
extern void *__sdr_tlab_alloc_masked_thr(void *self, int64_t totalBytes, int64_t hdrConst, int64_t byteSz, int64_t ptrMask);
extern _Thread_local void *__sdr_tls_thread;

struct NurseryHead { uint8_t *cur; uint8_t *end; };
struct ThreadHead { struct NurseryHead *nursery; };

static void fill_to_exact_end_and_overflow(int mode) {
    struct ThreadHead *thr = (struct ThreadHead *)__sdr_tls_thread;
    assert(thr != NULL);
    /* Force a fresh nursery */
    (void)gc_alloc_masked_uninit(504, 0);
    struct NurseryHead *n = thr->nursery;
    assert(n != NULL);
    uint8_t *start_n = (uint8_t *)thr->nursery;
    int count = 0;
    /* Advance to exact end (494 x 512B on a fresh 252KiB nursery) and force the 495th overflow call */
    while ((uint8_t *)thr->nursery == start_n && (uintptr_t)(thr->nursery->end - thr->nursery->cur) >= 512) {
        void *p = NULL;
        if (mode == 0) p = __sdr_tlab_alloc_masked(512, (63LL << 3) | 4LL, 504, 0);
        else p = __sdr_tlab_alloc_masked_thr(thr, 512, (63LL << 3) | 4LL, 504, 0);
        assert(p != NULL);
        count++;
    }
    assert(count > 0);
    /* Remaining bytes < 512 (cur == end on an exact-fit 252KiB block): must switch nursery cleanly */
    assert((uintptr_t)(thr->nursery->end - thr->nursery->cur) < 512);
    uint8_t *before = (uint8_t *)thr->nursery;
    void *overflow_p = NULL;
    if (mode == 0) overflow_p = __sdr_tlab_alloc_masked(512, (63LL << 3) | 4LL, 504, 0);
    else overflow_p = __sdr_tlab_alloc_masked_thr(thr, 512, (63LL << 3) | 4LL, 504, 0);
    assert(overflow_p != NULL && (uint8_t *)thr->nursery != before);

    /* Remaining 8B request for minimum 16B object (8B header + 8B payload) must also roll cleanly */
    n = thr->nursery;
    n->cur = n->end - 8;
    uint8_t *rem8_before = (uint8_t *)thr->nursery;
    void *rem8_p = NULL;
    if (mode == 0) rem8_p = __sdr_tlab_alloc_masked(16, (1LL << 3) | 4LL, 8, 0);
    else rem8_p = __sdr_tlab_alloc_masked_thr(thr, 16, (1LL << 3) | 4LL, 8, 0);
    assert(rem8_p != NULL && (uint8_t *)thr->nursery != rem8_before);
}

int main(void) {
    int anchor = 0;
    gc_init_with_stack(131072, &anchor);
    gc_enable_generational();
    for (int m = 0; m < 2; ++m) fill_to_exact_end_and_overflow(m);
    printf("OK: tlab_end_probe both masked nursery helpers\n");
    return 0;
}
EOF
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -Iruntime/include -x ir "$TMP_DIR/tlab_helpers_pub.ll" -x c "$TMP_DIR/tlab_end_probe.c" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/tlab_end_probe$EXE_EXT"
TEP_OUT="$("$TMP_DIR/tlab_end_probe$EXE_EXT")"
echo "  $TEP_OUT"
case "$TEP_OUT" in
    OK:\ tlab_end_probe*) ;;
    *) echo "FAIL [tlab_end_probe]: $TEP_OUT" >&2; exit 1 ;;
esac

echo "=== 12. Precise fcMaySuspend for L1 effects & known closures ==="
cat > "$TMP_DIR/l1_exported_eff.sdr" << 'EOF'
use std.eff.{State, runState}
use std.str.intToStr

data EffNode {
    ENEmpty,
    ENLink(Int, EffNode),
}

def hotStateLoop(n: Int): Int / {State Int} = {
    let xs = for (i = 0, xs: EffNode = ENEmpty) {
        if (i < n) {
            let cur = State.get();
            State.put(cur + i);
            let xs = ENLink(cur, xs);
            continue(i + 1, xs)
        } else xs
    };
    let acc = cell State.get();
    match xs {
        ENLink(v, _) -> acc <- @acc + v - v,
        ENEmpty -> (),
    };
    @acc
}

pub def entryState(n: Int): Int = {
    let (res, _) = runState(0, () -> hotStateLoop(n));
    res
}

def main(): Void = {
    printLn("L1_EXP:" + intToStr(entryState(50)))
}
EOF
"$SIDRA_BIN" --no-project --no-cache -O2 --export entryState -e "$TMP_DIR/l1_exported_eff.sdr" -o "$TMP_DIR/l1_exported_eff.ll"
"$CC" -O2 -S -emit-llvm -Wno-override-module -x ir "$TMP_DIR/l1_exported_eff.ll" -o "$TMP_DIR/l1_exported_eff_opt.ll"
"$PYTHON" - "$TMP_DIR/l1_exported_eff.ll" "$TMP_DIR/l1_exported_eff_opt.ll" << 'PYEOF'
import re, sys
pre_ir = open(sys.argv[1], encoding="utf-8").read()
opt_ir = open(sys.argv[2], encoding="utf-8").read()

def parse_noinline_attrs(ir):
    out = set()
    for m in re.finditer(r'^attributes\s+(#\d+)\s*=\s*\{([^}]*)\}', ir, re.M):
        if re.search(r'\bnoinline\b', m.group(2)):
            out.add(m.group(1))
    return out

def call_has_noinline(call_line, noinline_attrs):
    if re.search(r'\bnoinline\b', call_line):
        return True
    for ref in re.findall(r'(#\d+)\b', call_line):
        if ref in noinline_attrs:
            return True
    return False

pre_ni = parse_noinline_attrs(pre_ir)
opt_ni = parse_noinline_attrs(opt_ir)

m_loop = re.search(r'^(define [^\n]*@"?__sdr_fn_hotStateLoop(?:\$effspec\$\d+)*"?\([^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
assert m_loop, "missing @__sdr_fn_hotStateLoop in l1_exported_eff pre-O2 IR"
body = m_loop.group(1)
cls_calls = re.findall(r'call (?:i64|void) %\w+\([^\n]*', body)
assert len(cls_calls) == 0, f"Wave E0 must devirtualize all L1 State closure calls in hotStateLoop:\n{body}"
tlab_calls = re.findall(r'[^\n]*@__sdr_tlab_alloc_\w+[^\n]*', body)
assert len(tlab_calls) >= 1, f"expected >=1 TLAB call in hotStateLoop:\n{body}"
assert all(not call_has_noinline(c, pre_ni) for c in tlab_calls), f"pure L1 hotStateLoop TLAB calls MUST NOT carry noinline:\n{tlab_calls}"
assert "@llvm.threadlocal.address.p0(ptr @__sdr_tls_thread)" in body, (
    f"expected hoisted TLS lookup in pure L1 hotStateLoop:\n{body}"
)

m_entry = re.search(r'^(define [^\n]*@"?__sdr_fn_entryState"?\([^\n]*\{(?:.*?)^\})', opt_ir, re.M | re.S)
assert m_entry, "missing @__sdr_fn_entryState in l1_exported_eff post-O2 IR"
entry_body = m_entry.group(1)
eff_op_calls = re.findall(r'[^\n]*call [^\n]*eff_op[^\n]*', entry_body)
assert not eff_op_calls, f"exported L1 entryState must inline away all eff_op calls post-O2:\n{eff_op_calls}\n{entry_body}"
assert all(
    not call_has_noinline(c, opt_ni)
    for c in re.findall(r'call [^\n]*', entry_body)
    if "gc_safepoint_slow" not in c and "gc_alloc_" not in c and "__sdr_tlab_alloc_" not in c
), (
    f"exported L1 entryState kept unexpected noinline call (inline or #attr) post-O2:\n{entry_body}"
)
PYEOF
"$SIDRA_BIN" --no-project --no-cache -O2 --export entryState --runtime "$SIDRA_RUNTIME" "$TMP_DIR/l1_exported_eff.sdr" -o "$TMP_DIR/l1_exported_eff$EXE_EXT"
L1E_OUT="$("$TMP_DIR/l1_exported_eff$EXE_EXT")"
if [ "$L1E_OUT" != "L1_EXP:1225" ]; then
    echo "FAIL [l1_exported_eff]: got $L1E_OUT" >&2
    exit 1
fi

# Real std.conc Fiber program + pure L1 State loop: hotStateLoop stays non-suspending,
# suspending fiber lambda leaks zero TLS post-O2.
cat > "$TMP_DIR/l1_fiber_eff.sdr" << 'EOF'
use std.conc.{fiberScope, scopeSpawn, fiberAwait, fiberYield}
use std.eff.{State, runState}
use std.str.intToStr

data FiberEffNode {
    FENEmpty,
    FENLink(Int, FiberEffNode),
}

def hotStateLoop(n: Int): Int / {State Int} = {
    let xs = for (i = 0, xs: FiberEffNode = FENEmpty) {
        if (i < n) {
            let cur = State.get();
            State.put(cur + i);
            let xs = FENLink(cur, xs);
            continue(i + 1, xs)
        } else xs
    };
    let acc = cell State.get();
    match xs {
        FENLink(v, _) -> acc <- @acc + v - v,
        FENEmpty -> (),
    };
    @acc
}

def callLocalKnown(x: Int): Int = {
    let f = (y: Int) -> y + 1;
    let g = (y: Int) -> y + 2;
    let xs = for (i = 0, xs: FiberEffNode = FENEmpty) {
        if (i < x) {
            let cur = i;
            let picked =
                if (cur == 0) f else if (cur == 1) f else if (cur == 2) f
                else if (cur == 3) f else if (cur == 4) f else if (cur == 5) f
                else if (cur == 6) f else if (cur == 7) f else if (cur == 8) f
                else if (cur == 9) f else if (cur == 10) f else if (cur == 11) f
                else if (cur == 12) f else if (cur == 13) f else if (cur == 14) f
                else if (cur == 15) f else if (cur == 16) f else g;
            let xs = FENLink(picked(cur), xs);
            continue(cur + 1, xs)
        } else xs
    };
    match xs {
        FENLink(v, _) -> v,
        FENEmpty -> 0,
    }
}

def callUnknownCb(x: Int, cb: Int -> Int): Int = {
    let cbRef: Cell (Int -> Int) = cell cb;
    let xs = for (i = 0, xs: FiberEffNode = FENEmpty) {
        if (i < x) {
            let cur = i;
            let a = FENLink(cur, xs);
            let f = @cbRef;
            let r = f(cur);
            let xs = FENLink(r, a);
            continue(cur + 1, xs)
        } else xs
    };
    match xs {
        FENLink(v, _) -> v,
        FENEmpty -> 0,
    }
}

def main(): Void = {
    let r = fiberScope(s -> {
        let f1 = scopeSpawn(s, () -> {
            fiberYield();
            let (res, _) = runState(0, () -> hotStateLoop(100));
            res + callLocalKnown(20) - 21
        });
        let f2 = scopeSpawn(s, () -> {
            let c1 = (y: Int) -> { fiberYield(); y * 2 };
            let c2 = (y: Int) -> y + 1;
            let picked = if (callLocalKnown(1) > 100) c2 else c1;
            callUnknownCb(10, picked)
        });
        fiberAwait(f1) + fiberAwait(f2)
    });
    printLn("L1_FIBER:" + intToStr(r))
}
EOF
"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/l1_fiber_eff.sdr" -o "$TMP_DIR/l1_fiber_eff.ll"
"$CC" -O2 -S -emit-llvm -Wno-override-module -x ir "$TMP_DIR/l1_fiber_eff.ll" -o "$TMP_DIR/l1_fiber_eff_opt.ll"
"$PYTHON" - "$TMP_DIR/l1_fiber_eff.ll" "$TMP_DIR/l1_fiber_eff_opt.ll" << 'PYEOF'
import re, sys
pre_ir = open(sys.argv[1], encoding="utf-8").read()
opt_ir = open(sys.argv[2], encoding="utf-8").read()

m_loop = re.search(r'^(define [^\n]*@"?__sdr_fn_hotStateLoop(?:\$effspec\$\d+)*"?\([^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
assert m_loop, "missing @__sdr_fn_hotStateLoop in l1_fiber_eff pre-O2 IR"
body = m_loop.group(1)
cls_calls = re.findall(r'call (?:i64|void) %\w+\([^\n]*', body)
assert len(cls_calls) == 0, f"Wave E0 must devirtualize all L1 State calls inside Fiber program:\n{body}"
tlab_calls = re.findall(r'[^\n]*@__sdr_tlab_alloc_\w+[^\n]*', body)
assert len(tlab_calls) >= 1 and all("noinline" not in c for c in tlab_calls), (
    f"pure L1 hotStateLoop TLAB calls inside Fiber program MUST NOT carry noinline:\n{body}"
)
assert "@llvm.threadlocal.address.p0(ptr @__sdr_tls_thread)" in body, (
    f"expected hoisted TLS lookup in hotStateLoop inside Fiber program:\n{body}"
)

# Unknown callback parameter (stored in Cell so hof cannot specialize) MUST remain fail-closed
# (noinline on TLAB and closure call).
def_unk = re.search(r'^(define [^\n]*@"?__sdr_fn_callUnknownCb"?\([^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
if def_unk:
    unk_body = def_unk.group(1)
else:
    # Single caller may inline callUnknownCb into its fiber lambda; check the caller carrying the indirect call.
    matches = [m.group(1) for m in re.finditer(r'^(define [^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
               if re.search(r'call i64 %\w+\(i64[^\n]*', m.group(1))]
    assert matches, f"missing function with indirect callback call in l1_fiber_eff pre-O2 IR:\n{pre_ir}"
    unk_body = matches[0]
unk_tlab = re.findall(r'[^\n]*@__sdr_tlab_alloc_\w+[^\n]*', unk_body)
assert len(unk_tlab) >= 2 and all("noinline" in c for c in unk_tlab), (
    f"callUnknownCb TLAB calls MUST keep noinline:\n{unk_body}"
)
unk_cls = re.findall(r'call i64 %\w+\(i64[^\n]*', unk_body)
assert len(unk_cls) >= 1 and all("noinline" in c for c in unk_cls), (
    f"callUnknownCb closure call MUST keep noinline:\n{unk_body}"
)

# Known local non-suspending closures (including 17 duplicate branches of `f` plus `g`)
# MUST remain known (deduplicated before the 16-entry cap), retain indirect call + TLAB in pre-O2 IR,
# and MUST NOT carry noinline.
m_loc = re.search(r'^(define [^\n]*@"?__sdr_fn_callLocalKnown"?\([^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
assert m_loc, f"missing @__sdr_fn_callLocalKnown in l1_fiber_eff pre-O2 IR"
loc_body = m_loc.group(1)
def parse_noinline_attrs_local(ir):
    return {m.group(1) for m in re.finditer(r'^attributes\s+(#\d+)\s*=\s*\{([^}]*)\}', ir, re.M) if re.search(r'\bnoinline\b', m.group(2))}
def line_has_noinline(line, ni_attrs):
    return bool(re.search(r'\bnoinline\b', line)) or any(r in ni_attrs for r in re.findall(r'(#\d+)\b', line))
pre_ni_local = parse_noinline_attrs_local(pre_ir)
loc_tlab = re.findall(r'[^\n]*@__sdr_tlab_alloc_\w+[^\n]*', loc_body)
assert len(loc_tlab) >= 1, f"expected >=1 TLAB call in callLocalKnown:\n{loc_body}"
assert all(not line_has_noinline(c, pre_ni_local) for c in loc_tlab), (
    f"callLocalKnown TLAB calls MUST NOT carry noinline:\n{loc_body}"
)
loc_cls = re.findall(r'call i64 %\w+\(i64[^\n]*', loc_body)
assert len(loc_cls) >= 1, f"expected >=1 indirect closure call in callLocalKnown:\n{loc_body}"
assert all(not line_has_noinline(c, pre_ni_local) for c in loc_cls), (
    f"callLocalKnown closure calls MUST NOT carry noinline:\n{loc_body}"
)
assert "@llvm.threadlocal.address.p0(ptr @__sdr_tls_thread)" in loc_body, (
    f"expected hoisted TLS lookup in callLocalKnown:\n{loc_body}"
)

# Every suspending function in post-O2 IR MUST leak zero TLS accesses
fns = re.findall(r'^(define [^\n]+\{(?:.*?)^\})', opt_ir, re.M | re.S)
susp_checked = 0
for fn in fns:
    if "@sdr_fiber_yield(" in fn:
        susp_checked += 1
        assert "@__sdr_tls_thread" not in fn and "@llvm.threadlocal.address" not in fn, (
            f"TLS leaked into suspending function post-O2:\n{fn}"
        )
assert susp_checked >= 1, f"expected >=1 post-O2 function calling @sdr_fiber_yield, found {susp_checked}"
PYEOF
"$SIDRA_BIN" --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/l1_fiber_eff.sdr" -o "$TMP_DIR/l1_fiber_eff$EXE_EXT"
L1F_OUT="$("$TMP_DIR/l1_fiber_eff$EXE_EXT")"
if [ "$L1F_OUT" != "L1_FIBER:4968" ]; then
    echo "FAIL [l1_fiber_eff]: got $L1F_OUT" >&2
    exit 1
fi

# Negative soundness + handler order independence: custom L1 State handler calling fiberYield()
# MUST taint the State slot and keep noinline + zero TLS on hotStateLoop regardless of handler order.
for order in non_susp_first susp_first; do
    if [ "$order" = "non_susp_first" ]; then
        cat > "$TMP_DIR/l1_susp_handler_${order}.sdr" << 'EOF'
use std.conc.{fiberScope, scopeSpawn, fiberAwait, fiberYield}
use std.eff.{State, runState}
use std.str.intToStr

data SuspEffNode {
    SENEmpty,
    SENLink(Int, SuspEffNode),
}

def yieldingRunState(init: Int, body: () -> Int / {State Int}): Int = {
    let st = cell init;
    match body() {
        effect State.get() -> { fiberYield(); resume(@st) },
        effect State.put(v) -> { st <- v; resume(()) },
    }
}

def hotStateLoop(n: Int): Int / {State Int} = {
    let xs = for (i = 0, xs: SuspEffNode = SENEmpty) {
        if (i < n) {
            let cur = State.get();
            let a = SENLink(cur, xs);
            State.put(cur + i);
            let xs = SENLink(cur + 1, a);
            continue(i + 1, xs)
        } else xs
    };
    let acc = cell State.get();
    match xs {
        SENLink(v, _) -> acc <- @acc + v - v,
        SENEmpty -> (),
    };
    @acc
}

def main(): Void = {
    let r = fiberScope(s -> {
        let f1 = scopeSpawn(s, () -> {
            let (res, _) = runState(0, () -> hotStateLoop(20));
            res
        });
        let f2 = scopeSpawn(s, () -> yieldingRunState(0, () -> hotStateLoop(20)));
        fiberAwait(f1) + fiberAwait(f2)
    });
    printLn("L1_SUSP:" + intToStr(r))
}
EOF
    else
        cat > "$TMP_DIR/l1_susp_handler_${order}.sdr" << 'EOF'
use std.conc.{fiberScope, scopeSpawn, fiberAwait, fiberYield}
use std.eff.{State, runState}
use std.str.intToStr

data SuspEffNode {
    SENEmpty,
    SENLink(Int, SuspEffNode),
}

def yieldingRunState(init: Int, body: () -> Int / {State Int}): Int = {
    let st = cell init;
    match body() {
        effect State.get() -> { fiberYield(); resume(@st) },
        effect State.put(v) -> { st <- v; resume(()) },
    }
}

def hotStateLoop(n: Int): Int / {State Int} = {
    let xs = for (i = 0, xs: SuspEffNode = SENEmpty) {
        if (i < n) {
            let cur = State.get();
            let a = SENLink(cur, xs);
            State.put(cur + i);
            let xs = SENLink(cur + 1, a);
            continue(i + 1, xs)
        } else xs
    };
    let acc = cell State.get();
    match xs {
        SENLink(v, _) -> acc <- @acc + v - v,
        SENEmpty -> (),
    };
    @acc
}

def main(): Void = {
    let r = fiberScope(s -> {
        let f2 = scopeSpawn(s, () -> yieldingRunState(0, () -> hotStateLoop(20)));
        let f1 = scopeSpawn(s, () -> {
            let (res, _) = runState(0, () -> hotStateLoop(20));
            res
        });
        fiberAwait(f1) + fiberAwait(f2)
    });
    printLn("L1_SUSP:" + intToStr(r))
}
EOF
    fi
    "$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/l1_susp_handler_${order}.sdr" -o "$TMP_DIR/l1_susp_handler_${order}.ll"
    "$CC" -O2 -S -emit-llvm -Wno-override-module -x ir "$TMP_DIR/l1_susp_handler_${order}.ll" -o "$TMP_DIR/l1_susp_handler_${order}_opt.ll"
    "$PYTHON" - "$TMP_DIR/l1_susp_handler_${order}.ll" "$TMP_DIR/l1_susp_handler_${order}_opt.ll" "$order" << 'PYEOF'
import re, sys
pre_ir = open(sys.argv[1], encoding="utf-8").read()
opt_ir = open(sys.argv[2], encoding="utf-8").read()
order = sys.argv[3]

def build_suspending_set(ir_text):
    fn_defs = {}
    for m in re.finditer(r'^(define [^\n]*@(?:"([^"]+)"|([\w.$]+))\([^\n]*\{(?:.*?)^\})', ir_text, re.M | re.S):
        name = m.group(2) or m.group(3)
        fn_defs[name] = m.group(1)
    rev_edges = {}
    susp = set()
    for name, body in fn_defs.items():
        if "@sdr_fiber_yield" in body or "fiberYield" in body:
            susp.add(name)
        for cm in re.finditer(r'call [^\n]*@(?:"([^"]+)"|([\w.$]+))\(', body):
            callee = cm.group(1) or cm.group(2)
            rev_edges.setdefault(callee, set()).add(name)
    wl = list(susp)
    while wl:
        cur = wl.pop()
        for caller in rev_edges.get(cur, ()):
            if caller not in susp:
                susp.add(caller)
                wl.append(caller)
    return fn_defs, susp

pre_defs, pre_susp = build_suspending_set(pre_ir)
pre_loop_names = [nm for nm in pre_defs if re.match(r'^__sdr_fn_hotStateLoop(?:\$effspec\$\d+)*$', nm)]
assert pre_loop_names, f"missing @__sdr_fn_hotStateLoop* ({order})"
susp_pre_names = [nm for nm in pre_loop_names if nm in pre_susp]
assert len(susp_pre_names) >= 1, f"expected suspending hotStateLoop specialization via call graph ({order}): {pre_loop_names}"
for nm in susp_pre_names:
    sfn = pre_defs[nm]
    tlab_calls = re.findall(r'[^\n]*@__sdr_tlab_alloc_\w+[^\n]*', sfn)
    assert len(tlab_calls) >= 2 and all("noinline" in c for c in tlab_calls), (
        f"suspending custom State handler MUST force noinline on TLAB calls ({order}, {nm}):\n{sfn}"
    )
    assert "@__sdr_tls_thread" not in sfn and "@llvm.threadlocal.address" not in sfn, (
        f"TLS leaked into suspending hotStateLoop specialization pre-O2 ({order}, {nm}):\n{sfn}"
    )

opt_defs, opt_susp = build_suspending_set(opt_ir)
opt_loop_susp = [nm for nm in opt_defs if nm in opt_susp and re.match(r'^__sdr_fn_hotStateLoop(?:\$effspec\$\d+)*$', nm)]
checked_opt = opt_loop_susp if opt_loop_susp else [
    nm for nm in opt_susp if nm != "__sdr_fn_std.conc.fiberYield" and "@__sdr_tlab_alloc_" in opt_defs[nm]
]
assert len(checked_opt) >= 1, f"missing post-O2 suspending hotStateLoop/caller in call graph ({order}): {sorted(opt_susp)}"
for nm in checked_opt:
    sfn = opt_defs[nm]
    assert "@__sdr_tls_thread" not in sfn and "@llvm.threadlocal.address" not in sfn, (
        f"TLS leaked into suspending function post-O2 ({order}, {nm}):\n{sfn}"
    )
PYEOF
    "$SIDRA_BIN" --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/l1_susp_handler_${order}.sdr" -o "$TMP_DIR/l1_susp_handler_${order}$EXE_EXT"
    L1S_OUT="$("$TMP_DIR/l1_susp_handler_${order}$EXE_EXT")"
    if [ "$L1S_OUT" != "L1_SUSP:380" ]; then
        echo "FAIL [l1_susp_handler_${order}]: got $L1S_OUT" >&2
        exit 1
    fi
done

# Also verify the custom suspending L1 handler under --gc-verify!
"$SIDRA_BIN" --no-project --no-cache -O2 --gc-verify --runtime "$SIDRA_RUNTIME" "$TMP_DIR/l1_susp_handler_non_susp_first.sdr" -o "$TMP_DIR/l1_susp_handler_gcv$EXE_EXT"
L1G_OUT="$("$TMP_DIR/l1_susp_handler_gcv$EXE_EXT")"
if [ "$L1G_OUT" != "L1_SUSP:380" ]; then
    echo "FAIL [l1_susp_handler_gcv]: got $L1G_OUT" >&2
    exit 1
fi

# Cross-CU soundness: exported function RETURNING an effectful closure (`-> (Int -> Int / {State Int})`)
# MUST taint the hidden `$EffRec$` parameter slot even when the provider itself only has a pure local handler.
cat > "$TMP_DIR/boundary_provider.sdr" << 'EOF'
use std.eff.{State, runState}

data BndNode {
    BNEmpty,
    BNLink(Int, BndNode),
}

def hotStateLoop(n: Int): Int / {State Int} = {
    let xs = for (i = 0, xs: BndNode = BNEmpty) {
        if (i < n) {
            let cur = State.get();
            State.put(cur + i);
            let xs = BNLink(cur, xs);
            continue(i + 1, xs)
        } else xs
    };
    let acc = cell State.get();
    match xs {
        BNLink(v, _) -> acc <- @acc + v - v,
        BNEmpty -> (),
    };
    @acc
}

pub extern "localState" def entryState(n: Int): Int = {
    let (res, _) = runState(0, () -> hotStateLoop(n));
    res
}

pub extern "mkRunner" def makeRunner(): (Int -> Int / {State Int}) =
    (n: Int) -> hotStateLoop(n)
EOF
cat > "$TMP_DIR/boundary_client.sdr" << 'EOF'
use std.eff.State
use std.conc.{fiberScope, scopeSpawn, fiberAwait, fiberYield}
use std.str.intToStr

extern "mkRunner" def foreignRunner(): (Int -> Int / {State Int})

def main(): Void = {
    let x = fiberScope(s -> {
        let f = scopeSpawn(s, () -> {
            let run = foreignRunner();
            match run(5) {
                effect State.get() -> { fiberYield(); resume(42) },
                effect State.put(_) -> resume(()),
            }
        });
        fiberAwait(f)
    });
    printLn("BND_RET:" + intToStr(x))
}
EOF
"$SIDRA_BIN" --no-project --no-cache -O2 --no-main -e "$TMP_DIR/boundary_provider.sdr" -o "$TMP_DIR/boundary_provider.ll"
"$CC" -O2 -S -emit-llvm -Wno-override-module -x ir "$TMP_DIR/boundary_provider.ll" -o "$TMP_DIR/boundary_provider_opt.ll"
"$PYTHON" - "$TMP_DIR/boundary_provider.ll" "$TMP_DIR/boundary_provider_opt.ll" << 'PYEOF'
import re, sys
pre_ir = open(sys.argv[1], encoding="utf-8").read()
opt_ir = open(sys.argv[2], encoding="utf-8").read()

def parse_noinline_attrs(ir):
    return {m.group(1) for m in re.finditer(r'^attributes\s+(#\d+)\s*=\s*\{([^}]*)\}', ir, re.M) if re.search(r'\bnoinline\b', m.group(2))}
def line_has_noinline(line, ni_attrs):
    return bool(re.search(r'\bnoinline\b', line)) or any(r in ni_attrs for r in re.findall(r'(#\d+)\b', line))

pre_ni = parse_noinline_attrs(pre_ir)
m_loop = re.search(r'^(define [^\n]*@"?__sdr_fn_hotStateLoop"?\([^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
assert m_loop, "missing @__sdr_fn_hotStateLoop in boundary_provider pre-O2 IR"
body = m_loop.group(1)
cls_calls = re.findall(r'call (?:i64|void) %\w+\([^\n]*', body)
assert len(cls_calls) >= 2 and all(line_has_noinline(c, pre_ni) for c in cls_calls), (
    f"exported return-closure provider MUST force noinline on L1 State calls:\n{body}"
)
tlab_calls = re.findall(r'[^\n]*@__sdr_tlab_alloc_\w+[^\n]*', body)
assert len(tlab_calls) >= 1 and all(line_has_noinline(c, pre_ni) for c in tlab_calls), (
    f"exported return-closure provider MUST force noinline on TLAB calls:\n{body}"
)
opt_ni = parse_noinline_attrs(opt_ir)
m_opt = re.search(r'^(define [^\n]*@"?(?:__sdr_fn_hotStateLoop|makeRunner\.inner\.closure[^\s"(]*)"?\([^\n]*\{(?:.*?)^\})', opt_ir, re.M | re.S)
assert m_opt, "missing post-O2 hotStateLoop / makeRunner closure in boundary_provider_opt.ll"
opt_body = m_opt.group(1)
assert "@__sdr_tls_thread" not in opt_body and "@llvm.threadlocal.address" not in opt_body, (
    f"TLS leaked into boundary_provider hotStateLoop/makeRunner closure post-O2:\n{opt_body}"
)
opt_cls_calls = re.findall(r'call (?:i64|void) %[\w.]+\([^\n]*', opt_body)
assert len(opt_cls_calls) >= 2 and all(line_has_noinline(c, opt_ni) for c in opt_cls_calls), (
    f"boundary_provider post-O2 L1 State calls MUST keep noinline:\n{opt_body}"
)
opt_tlab_calls = re.findall(r'[^\n]*@__sdr_tlab_alloc_\w+[^\n]*', opt_body)
assert len(opt_tlab_calls) >= 1 and all(line_has_noinline(c, opt_ni) for c in opt_tlab_calls), (
    f"boundary_provider post-O2 TLAB calls MUST keep noinline:\n{opt_body}"
)
PYEOF
"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/boundary_client.sdr" -o "$TMP_DIR/boundary_client.ll"
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir -c "$TMP_DIR/boundary_provider.ll" -o "$TMP_DIR/boundary_provider.o"
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir -c "$TMP_DIR/boundary_client.ll" -o "$TMP_DIR/boundary_client.o"
# shellcheck disable=SC2086
"$CC" $HOST_CC_TARGET -O2 "$TMP_DIR/boundary_provider.o" "$TMP_DIR/boundary_client.o" "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/boundary_two_cu$EXE_EXT"
BND_OUT="$("$TMP_DIR/boundary_two_cu$EXE_EXT")"
if [ "$BND_OUT" != "BND_RET:42" ]; then
    echo "FAIL [boundary_two_cu]: got $BND_OUT" >&2
    exit 1
fi

# Cross-CU nested evidence soundness: exported closure returns `() -> Int / {Outer}`, where
# `Outer.dispatch` accepts an `Int -> Int / {State Int}` closure (nested `$EffRec$State` inside `$EffRec$Outer`).
# Provider MUST recursively taint `$EffRec$Outer`'s field types so `hotStateLoop` keeps `noinline` and zero TLS.
cat > "$TMP_DIR/nested_provider.sdr" << 'EOF'
use std.eff.{State, runState}

data NstNode {
    NNEmpty,
    NNLink(Int, NstNode),
}

def hotStateLoop(n: Int): Int / {State Int} = {
    let xs = for (i = 0, xs: NstNode = NNEmpty) {
        if (i < n) {
            let cur = State.get();
            State.put(cur + i);
            let xs = NNLink(cur, xs);
            continue(i + 1, xs)
        } else xs
    };
    let acc = cell State.get();
    match xs {
        NNLink(v, _) -> acc <- @acc + v - v,
        NNEmpty -> (),
    };
    @acc
}

pub extern "localNestedState" def entryState(n: Int): Int = {
    let (res, _) = runState(0, () -> hotStateLoop(n));
    res
}

effect Outer { def dispatch(cb: (Int -> Int / {State Int})): Int }

pub extern "mkNested" def makeRunner(): (() -> Int / {Outer}) =
    () -> Outer.dispatch((n: Int) -> hotStateLoop(n))
EOF
cat > "$TMP_DIR/nested_client.sdr" << 'EOF'
use std.eff.State
use std.conc.{fiberScope, scopeSpawn, fiberAwait, fiberYield}
use std.str.intToStr

effect Outer { def dispatch(cb: (Int -> Int / {State Int})): Int }
extern "mkNested" def foreignRunner(): (() -> Int / {Outer})

def main(): Void = {
    let x = fiberScope(s -> {
        let f = scopeSpawn(s, () -> {
            let run = foreignRunner();
            match run() {
                effect Outer.dispatch(cb) -> {
                    let v = match cb(5) {
                        effect State.get() -> { fiberYield(); resume(42) },
                        effect State.put(_) -> resume(()),
                    };
                    resume(v)
                },
            }
        });
        fiberAwait(f)
    });
    printLn("NESTED:" + intToStr(x))
}
EOF
"$SIDRA_BIN" --no-project --no-cache -O2 --no-main -e "$TMP_DIR/nested_provider.sdr" -o "$TMP_DIR/nested_provider.ll"
"$CC" -O2 -S -emit-llvm -Wno-override-module -x ir "$TMP_DIR/nested_provider.ll" -o "$TMP_DIR/nested_provider_opt.ll"
"$PYTHON" - "$TMP_DIR/nested_provider.ll" "$TMP_DIR/nested_provider_opt.ll" << 'PYEOF'
import re, sys
pre_ir = open(sys.argv[1], encoding="utf-8").read()
opt_ir = open(sys.argv[2], encoding="utf-8").read()

def parse_noinline_attrs(ir):
    return {m.group(1) for m in re.finditer(r'^attributes\s+(#\d+)\s*=\s*\{([^}]*)\}', ir, re.M) if re.search(r'\bnoinline\b', m.group(2))}
def line_has_noinline(line, ni_attrs):
    return bool(re.search(r'\bnoinline\b', line)) or any(r in ni_attrs for r in re.findall(r'(#\d+)\b', line))

pre_ni = parse_noinline_attrs(pre_ir)
m_loop = re.search(r'^(define [^\n]*@"?__sdr_fn_hotStateLoop"?\([^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
assert m_loop, "missing @__sdr_fn_hotStateLoop in nested_provider pre-O2 IR"
body = m_loop.group(1)
cls_calls = re.findall(r'call (?:i64|void) %[\w.]+\([^\n]*', body)
assert len(cls_calls) >= 2 and all(line_has_noinline(c, pre_ni) for c in cls_calls), (
    f"nested evidence provider MUST force noinline on L1 State calls:\n{body}"
)
tlab_calls = re.findall(r'[^\n]*@__sdr_tlab_alloc_\w+[^\n]*', body)
assert len(tlab_calls) >= 1 and all(line_has_noinline(c, pre_ni) for c in tlab_calls), (
    f"nested evidence provider MUST force noinline on TLAB calls:\n{body}"
)

opt_ni = parse_noinline_attrs(opt_ir)
opt_fns = re.findall(r'^(define [^\n]+\{(?:.*?)^\})', opt_ir, re.M | re.S)
opt_candidates = [
    fn for fn in opt_fns
    if re.search(r'@"?(?:__sdr_fn_hotStateLoop|makeRunner\.inner\.closure)', fn.splitlines()[0])
    and "@__sdr_tlab_alloc_" in fn
]
assert len(opt_candidates) == 1, f"expected 1 post-O2 hotStateLoop/callback closure with TLAB alloc, found {len(opt_candidates)}:\n{opt_ir}"
opt_body = opt_candidates[0]
assert "@__sdr_tls_thread" not in opt_body and "@llvm.threadlocal.address" not in opt_body, (
    f"TLS leaked into nested_provider hotStateLoop/callback closure post-O2:\n{opt_body}"
)
opt_cls_calls = re.findall(r'call (?:i64|void) %[\w.]+\([^\n]*', opt_body)
assert len(opt_cls_calls) >= 2 and all(line_has_noinline(c, opt_ni) for c in opt_cls_calls), (
    f"nested_provider post-O2 L1 State calls MUST keep noinline:\n{opt_body}"
)
opt_tlab_calls = re.findall(r'[^\n]*@__sdr_tlab_alloc_\w+[^\n]*', opt_body)
assert len(opt_tlab_calls) >= 1 and all(line_has_noinline(c, opt_ni) for c in opt_tlab_calls), (
    f"nested_provider post-O2 TLAB calls MUST keep noinline:\n{opt_body}"
)
PYEOF
"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/nested_client.sdr" -o "$TMP_DIR/nested_client.ll"
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir -c "$TMP_DIR/nested_provider.ll" -o "$TMP_DIR/nested_provider.o"
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir -c "$TMP_DIR/nested_client.ll" -o "$TMP_DIR/nested_client.o"
# shellcheck disable=SC2086
"$CC" $HOST_CC_TARGET -O2 "$TMP_DIR/nested_provider.o" "$TMP_DIR/nested_client.o" "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/nested_two_cu$EXE_EXT"
NST_OUT="$("$TMP_DIR/nested_two_cu$EXE_EXT")"
if [ "$NST_OUT" != "NESTED:42" ]; then
    echo "FAIL [nested_two_cu]: got $NST_OUT" >&2
    exit 1
fi

echo "=== 13. Preserve noalias on fcLoopDepth == 0 TLAB allocs across safepoints ==="
cat > "$TMP_DIR/tlab_noalias_hoist.sdr" << 'EOF'
use std.eff.{State, runState}
use std.conc.{fiberScope, scopeSpawn, fiberAwait, fiberYield}
use std.str.intToStr

extern "gc_minor_collection_count" def minorCount(): Int
extern "gc_major_collection_count" def majorCount(): Int

data BoxNode {
    BNEmpty,
    BNVal(Int, BoxNode),
}

// Pure leaf constructor with pure intrinsic arithmetic: MUST still inline TLAB.
pub def mkPairArith(a: Int, b: Int): BoxNode = BNVal(a + 1, BNVal(b * 2, BNEmpty))

// Small non-tail self-recursive helper with a stack-allocated `cell`:
// stack/container `cellNew` MUST NOT disable inlineable masked TLAB for `BNVal`.
pub def recurNode(n: Int, acc: BoxNode): BoxNode =
    if (n <= 0) acc
    else {
        let k = cell n;
        let next = BNVal(@k, acc);
        let result = recurNode(n - 1, next);
        if (n == 42) next else result
    }

// Small heap Cell allocator: MUST keep noinline on TLAB so callers preserve `noalias`.
pub def makeCell(x: Int): Cell Int = cell x

def hotStateNoAlloc(n: Int): Int / {State Int} = {
    for (i = 0) {
        if (i < n) {
            let cur = State.get();
            State.put(cur + i);
            continue(i + 1)
        }
    };
    State.get()
}

pub def entryStateNoAlloc(n: Int): Int = {
    let (res, _) = runState(0, () -> hotStateNoAlloc(n));
    res
}

// Scannable Cell<BoxNode> allocated outside loop, mutated alongside concurrent nursery GC pressure.
pub def entryScannableState(n: Int): Int = {
    let init = BNVal(0, BNEmpty);
    let (res, finalNode) = runState(init, () -> {
        for (i = 0) {
            if (i < n) {
                let cur = State.get();
                let v = match cur { BNVal(x, _) -> x, BNEmpty -> 0 };
                State.put(BNVal(v + i, cur));
                continue(i + 1)
            }
        };
        let endNode = State.get();
        match endNode { BNVal(x, _) -> x, BNEmpty -> 0 }
    });
    let fv = match finalNode { BNVal(x, _) -> x, BNEmpty -> 0 };
    res + fv
}

def main(): Void = {
    let p = match mkPairArith(2, 3) { BNVal(a, BNVal(b, _)) -> a + b, _ -> 0 };
    let rn = match recurNode(60, BNEmpty) { BNVal(v, _) -> v, BNEmpty -> 0 };
    let c = makeCell(5);
    let r1 = entryStateNoAlloc(200);
    let m0 = minorCount();
    let g0 = majorCount();
    let r2 = fiberScope(s -> {
        let f1 = scopeSpawn(s, () -> {
            fiberYield();
            entryScannableState(120)
        });
        let f2 = scopeSpawn(s, () -> {
            let acc = for (k = 0, acc = BNEmpty) {
                if (k < 120) {
                    let acc = BNVal(k, acc);
                    if ((k % 17) == 0) { fiberYield() };
                    continue(k + 1, acc)
                } else acc
            };
            match acc { BNVal(v, _) -> v, BNEmpty -> 0 }
        });
        fiberAwait(f1) + fiberAwait(f2)
    });
    let dm = minorCount() - m0;
    let dg = majorCount() - g0;
    printLn("NA_HOIST:" + intToStr(p) + ":" + intToStr(rn) + ":" + intToStr(@c) + ":" + intToStr(r1) + ":" + intToStr(r2) + ":gc=" + intToStr(dm) + ":" + intToStr(dg))
}
EOF
"$SIDRA_BIN" --no-project --no-cache -O2 --export entryStateNoAlloc --export entryScannableState -e "$TMP_DIR/tlab_noalias_hoist.sdr" -o "$TMP_DIR/tlab_noalias_hoist.ll"
"$CC" -O2 -S -emit-llvm -Wno-override-module -x ir "$TMP_DIR/tlab_noalias_hoist.ll" -o "$TMP_DIR/tlab_noalias_hoist_opt.ll"
"$PYTHON" - "$TMP_DIR/tlab_noalias_hoist.ll" "$TMP_DIR/tlab_noalias_hoist_opt.ll" << 'PYEOF'
import re, sys
pre_ir = open(sys.argv[1], encoding="utf-8").read()
opt_ir = open(sys.argv[2], encoding="utf-8").read()

def parse_noinline_attrs(ir):
    return {
        m.group(1)
        for m in re.finditer(r'^attributes\s+(#\d+)\s*=\s*\{([^}]*)\}', ir, re.M)
        if re.search(r'\bnoinline\b', m.group(2))
    }

def line_has_noinline(line, ni_attrs):
    return bool(re.search(r'\bnoinline\b', line)) or any(r in ni_attrs for r in re.findall(r'(#\d+)\b', line))

pre_ni = parse_noinline_attrs(pre_ir)

# 1. Pure leaf constructor with arithmetic MUST still omit noinline
m_leaf = re.search(r'^(define [^\n]*@"?__sdr_fn_mkPairArith"?\([^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
assert m_leaf, "missing @__sdr_fn_mkPairArith in pre-O2 IR"
leaf_tlab = re.findall(r'[^\n]*@__sdr_tlab_alloc_\w+[^\n]*', m_leaf.group(1))
assert leaf_tlab and all(not line_has_noinline(c, pre_ni) for c in leaf_tlab), (
    f"pure leaf mkPairArith MUST keep TLAB inlineable:\n{m_leaf.group(1)}"
)

# 1b. Non-tail self-recursive helper with stack-allocated `cell k` MUST keep masked TLAB inlineable
m_rn = re.search(r'^(define [^\n]*@"?__sdr_fn_recurNode"?\([^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
assert m_rn, "missing @__sdr_fn_recurNode in pre-O2 IR"
rn_body = m_rn.group(1)
assert "alloca i64" in rn_body, f"expected stack-allocated cell `alloca i64` in recurNode:\n{rn_body}"
rn_tlab = re.findall(r'[^\n]*@__sdr_tlab_alloc_masked\w*[^\n]*', rn_body)
assert rn_tlab and all(not line_has_noinline(c, pre_ni) for c in rn_tlab), (
    f"recurNode with stack-allocated cell MUST keep masked TLAB inlineable:\n{rn_body}"
)

# 2. Small `makeCell` allocator MUST keep noinline so callers retain `noalias`
m_mc = re.search(r'^(define [^\n]*@"?__sdr_fn_makeCell"?\([^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
assert m_mc, "missing @__sdr_fn_makeCell in pre-O2 IR"
mc_tlab = re.findall(r'[^\n]*@__sdr_tlab_alloc_\w+[^\n]*', m_mc.group(1))
assert mc_tlab and all(line_has_noinline(c, pre_ni) for c in mc_tlab), (
    f"makeCell MUST keep call-site noinline on TLAB:\n{m_mc.group(1)}"
)

# 3. Exported L1 State entryStateNoAlloc: pre-O2 keeps noinline on outer TLAB call,
#    post-O2 preserves `noalias nonnull ptr` on @__sdr_tlab_alloc_atomic, inlines hotStateNoAlloc,
#    and promotes `st: Cell Int` load to a loop PHI register across @gc_safepoint_slow().
m_pre_entry = re.search(r'^(define [^\n]*@"?__sdr_fn_entryStateNoAlloc"?\([^\n]*\{(?:.*?)^\})', pre_ir, re.M | re.S)
assert m_pre_entry, "missing @__sdr_fn_entryStateNoAlloc in pre-O2 IR"
pre_entry_tlab = re.findall(r'[^\n]*@__sdr_tlab_alloc_\w+[^\n]*', m_pre_entry.group(1))
assert pre_entry_tlab and all(line_has_noinline(c, pre_ni) for c in pre_entry_tlab), (
    f"entryStateNoAlloc fcLoopDepth==0 TLAB calls MUST keep noinline:\n{m_pre_entry.group(1)}"
)

m_tlab_def = re.search(r'^define internal fastcc noalias nonnull ptr @__sdr_tlab_alloc_atomic\([^\n]*$', opt_ir, re.M)
assert m_tlab_def, f"post-O2 IR lost `noalias nonnull ptr` on @__sdr_tlab_alloc_atomic:\n{opt_ir[:4000]}"

m_opt_entry = re.search(r'^(define [^\n]*@"?__sdr_fn_entryStateNoAlloc"?\([^\n]*\{(?:.*?)^\})', opt_ir, re.M | re.S)
assert m_opt_entry, "missing @__sdr_fn_entryStateNoAlloc in post-O2 IR"
opt_entry = m_opt_entry.group(1)
assert not re.search(r'call[^\n]*@"?__sdr_fn_hotStateNoAlloc', opt_entry), f"entryStateNoAlloc should inline hotStateNoAlloc:\n{opt_entry}"
assert re.search(r'@__sdr_tlab_alloc_atomic\([^\n]*\)', opt_entry), f"expected @__sdr_tlab_alloc_atomic call in entryStateNoAlloc:\n{opt_entry}"
assert re.search(r'phi i64\b', opt_entry), f"expected register-promoted phi i64 in entryStateNoAlloc:\n{opt_entry}"
assert "load i64" not in opt_entry, f"unexpected load i64 in post-O2 entryStateNoAlloc (expected register PHI promotion):\n{opt_entry}"
PYEOF

check_na_out() {
    _label="$1"
    _out="$2"
    _require_gc="$3"
    case "$_out" in
        NA_HOIST:9:42:5:19900:14399:gc=*:*)
            _gc_part="${_out##*:gc=}"
            _dm="${_gc_part%%:*}"
            _dg="${_gc_part##*:}"
            if [ "$_require_gc" = "1" ]; then
                if [ "$_dm" -le 0 ] || [ "$_dg" -le 0 ]; then
                    echo "FAIL [$_label]: expected minor>0 and major>0 GC cycles under stress, got $_out" >&2
                    exit 1
                fi
            fi
            ;;
        *)
            echo "FAIL [$_label]: unexpected output $_out" >&2
            exit 1
            ;;
    esac
}

"$SIDRA_BIN" --no-project --no-cache -O2 --export entryStateNoAlloc --export entryScannableState --runtime "$SIDRA_RUNTIME" "$TMP_DIR/tlab_noalias_hoist.sdr" -o "$TMP_DIR/tlab_noalias_hoist$EXE_EXT"
NA_OUT="$("$TMP_DIR/tlab_noalias_hoist$EXE_EXT")"
check_na_out "tlab_noalias_hoist" "$NA_OUT" 0

# Real ThinLTO link path (no --runtime, SIDRA_RUNTIME unset) when sibling libsidra_runtime_bc.a exists
SIDRA_BIN_DIR="$(dirname "$SIDRA_BIN")"
if [ "${IS_WIN:-0}" != "1" ] && [ -f "$SIDRA_BIN_DIR/libsidra_runtime_bc.a" ] && [ -f "$SIDRA_BIN_DIR/libsidra_runtime_bc.meta" ]; then
    cat > "$TMP_DIR/clang-cap-lto.sh" << 'EOF'
#!/bin/sh
set -eu
printf '%s\n' "$*" >> "$LTO_CMD_LOG"
exec "$REAL_CC" "$@"
EOF
    chmod +x "$TMP_DIR/clang-cap-lto.sh"
    : > "$TMP_DIR/lto_cmds.log"
    env -u SIDRA_RUNTIME REAL_CC="$CC" LTO_CMD_LOG="$TMP_DIR/lto_cmds.log" CC="$TMP_DIR/clang-cap-lto.sh" \
        "$SIDRA_BIN" --no-project --no-cache --release --export entryStateNoAlloc --export entryScannableState \
        "$TMP_DIR/tlab_noalias_hoist.sdr" -o "$TMP_DIR/tlab_noalias_hoist_lto$EXE_EXT"
    if ! grep -q "libsidra_runtime_bc.a" "$TMP_DIR/lto_cmds.log"; then
        echo "FAIL [tlab_noalias_hoist_lto]: expected ThinLTO link against sibling libsidra_runtime_bc.a:" >&2
        cat "$TMP_DIR/lto_cmds.log" >&2
        exit 1
    fi
    if ! grep -q -- "-flto=thin" "$TMP_DIR/lto_cmds.log"; then
        echo "FAIL [tlab_noalias_hoist_lto]: expected -flto=thin on ThinLTO compile/link command:" >&2
        cat "$TMP_DIR/lto_cmds.log" >&2
        exit 1
    fi
    NA_LTO_OUT="$("$TMP_DIR/tlab_noalias_hoist_lto$EXE_EXT")"
    check_na_out "tlab_noalias_hoist_lto" "$NA_LTO_OUT" 0
    # Verify ThinLTO binary kept the non-inlined TLAB call and promoted `st: Cell Int` load out of the loop.
    DISASM_FILE="$TMP_DIR/tlab_noalias_hoist_lto.dis"
    : > "$DISASM_FILE"
    if command -v otool >/dev/null 2>&1; then
        otool -tvV "$TMP_DIR/tlab_noalias_hoist_lto$EXE_EXT" > "$DISASM_FILE" 2>/dev/null || true
    elif command -v objdump >/dev/null 2>&1; then
        objdump -d "$TMP_DIR/tlab_noalias_hoist_lto$EXE_EXT" > "$DISASM_FILE" 2>/dev/null || true
    elif command -v llvm-objdump >/dev/null 2>&1; then
        llvm-objdump -d "$TMP_DIR/tlab_noalias_hoist_lto$EXE_EXT" > "$DISASM_FILE" 2>/dev/null || true
    fi
    if [ -s "$DISASM_FILE" ]; then
        "$PYTHON" - "$DISASM_FILE" << 'PYEOF'
import re, sys
txt = open(sys.argv[1], encoding="utf-8", errors="replace").read()
m = re.search(r'(?:^[0-9a-f]+\s+<_*__sdr_fn_entryStateNoAlloc>:|^_*__sdr_fn_entryStateNoAlloc:)\n(.*?)(?=^(?:[0-9a-f]+\s+<|_*__sdr_|\Z))', txt, re.M | re.S)
assert m, "missing __sdr_fn_entryStateNoAlloc in ThinLTO disassembly"
fn = m.group(1)
assert re.search(r'__sdr_tlab_alloc_atomic\b', fn), f"ThinLTO entryStateNoAlloc lost noinline __sdr_tlab_alloc_atomic call:\n{fn}"
assert not re.search(r'__sdr_fn_hotStateNoAlloc\b', fn), f"ThinLTO entryStateNoAlloc failed to inline hotStateNoAlloc:\n{fn}"
# Verify no 64-bit Cell payload reload inside entryStateNoAlloc (arm64 `ldr x*, [x0]` / x86_64 `mov (%reg), %reg`
# after excluding the 32-bit `stw_requested` poll load).
assert not re.search(r'\bldr\s+x\d+,\s*\[x0\]', fn), (
    f"ThinLTO arm64 entryStateNoAlloc reloaded Cell payload from memory:\n{fn}"
)
# x86_64: `stw_requested` is loaded as 32-bit `mov (%rip), %e..`; a 64-bit reload from the Cell pointer uses `%r..`.
after_tlab = fn.split("__sdr_tlab_alloc_atomic", 1)[1]
assert not re.search(r'\bmovq?\s+\(%r(?:ax|bx|cx|dx|si|di|bp|8|9|10|11|12|13|14|15)\),\s*%r', after_tlab), (
    f"ThinLTO x86_64 entryStateNoAlloc reloaded Cell payload from memory:\n{fn}"
)
PYEOF
    fi
fi

# Force minor/major GC and nursery evacuation every loop iteration under --gc-verify + SIDRA_GC_STRESS
"$SIDRA_BIN" --no-project --no-cache -O2 --gc-verify --export entryStateNoAlloc --export entryScannableState --runtime "$SIDRA_RUNTIME" "$TMP_DIR/tlab_noalias_hoist.sdr" -o "$TMP_DIR/tlab_noalias_hoist_gcv$EXE_EXT"
NA_GCV_OUT="$(SIDRA_GC_STRESS=1 SIDRA_GC_STRESS_MAJOR=2 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 "$TMP_DIR/tlab_noalias_hoist_gcv$EXE_EXT")"
check_na_out "tlab_noalias_hoist_gcv_stress" "$NA_GCV_OUT" 1
echo "  $NA_GCV_OUT"

echo "PASS [tlab_inline]: all per-function Fiber suspension & TLAB inlining tests passed"

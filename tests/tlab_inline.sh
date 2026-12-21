#!/bin/sh
# Regression & soundness tests for per-function Fiber suspension analysis and TLAB inlining (Wave 1-C / R3)
set -eu

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
SIDRA_BIN="${SIDRA_BIN:-$ROOT_DIR/build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-$ROOT_DIR/build/libsidra_runtime.a}"
case "$SIDRA_BIN" in
    /*) ;;
    *) SIDRA_BIN="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")" ;;
esac
case "$SIDRA_RUNTIME" in
    /*) ;;
    *) SIDRA_RUNTIME="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")" ;;
esac
CC="${CC:-clang}"
EXE_EXT="${EXE_EXT:-}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_tlab_inline.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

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
    let i = cell 0;
    let xs: Cell Node = cell Empty;
    while (@i < n) {
        let cur = @i;
        xs <- Link(cur, @xs);
        i <- cur + 1
    };
    let acc = cell 0;
    let cur = cell @xs;
    while (match @cur { Empty -> false, Link(_, _) -> true }) {
        match @cur {
            Link(v, next) -> { acc <- @acc + v; cur <- next },
            Empty -> (),
        }
    };
    @acc
}

// Suspending loop: allocates escaping heap nodes before & after fiberYield() -> MUST keep noinline on TLAB calls
pub def suspendingLoop(n: Int): Node = {
    let i = cell 0;
    let xs: Cell Node = cell Empty;
    while (@i < n) {
        let cur = @i;
        let a = Link(cur, @xs);
        fiberYield();
        xs <- Link(cur + 1, a);
        i <- cur + 1
    };
    @xs
}

// Suspending caller invoking a non-suspending helper (direct recursive + opaque closure) across fiberYield()
// S->N boundary calls MUST carry `noinline` so LLVM -O2 cannot inline @__sdr_tls_thread into the suspender.
pub def suspendingCallsHelper(n: Int, cb: (Int, Node) -> Node): Node = {
    let i = cell 0;
    let xs: Cell Node = cell Empty;
    while (@i < n) {
        let cur = @i;
        let a = mkChain(2, @xs);
        let c1 = cb(cur + 1, a);
        fiberYield();
        let _ = nonSuspendingLoop(4);
        let b = mkChain(2, c1);
        xs <- cb(cur + 3, b);
        i <- cur + 1
    };
    @xs
}

def sumNode(nd: Node): Int = {
    let acc = cell 0;
    let cur = cell nd;
    while (match @cur { Empty -> false, Link(_, _) -> true }) {
        match @cur {
            Link(v, next) -> { acc <- @acc + v; cur <- next },
            Empty -> (),
        }
    };
    @acc
}

def main(): Void = {
    let r = fiberScope(s -> {
        let f1 = scopeSpawn(s, () -> {
            let k = cell 50;
            let acc = cell 0;
            while (@k < 200) {
                acc <- @acc + nonSuspendingLoop(@k);
                k <- @k + 50
            };
            @acc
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
python3 - "$TMP_DIR/tlab_boundary_opt.ll" << 'PYEOF'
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
                effect YieldEff.step(x) -> resume(x * 2) + resume(x + 1),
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
    let i = cell 0;
    let xs: Cell Node = cell NilN;
    while (@i < n) {
        let cur = @i;
        xs <- mkNode(cur + seed, @xs);
        i <- cur + 1
    };
    let acc = cell 0;
    let cur = cell @xs;
    while (match @cur { NilN -> false, ConsN(_, _) -> true }) {
        match @cur {
            ConsN(v, rest) -> { acc <- @acc + v; cur <- rest },
            NilN -> (),
        }
    };
    @acc
}

// Suspending worker migrating across OS worker threads while mixing direct allocations,
// S->N helper calls, and non-suspending loops across fiberYield() boundaries.
pub def migratingWorker(workerId: Int, rounds: Int): Int = {
    let f = (k: Int) -> mkNode(k, NilN);
    let i = cell 0;
    let total = cell 0;
    while (@i < rounds) {
        let cur = @i;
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
        total <- @total + h + loopSum;
        i <- cur + 1
    };
    @total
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
    let w = cell 0;
    while (@w < 8) {
        let i = cell 0;
        while (@i < 120) {
            let cur = @i;
            // h = (cur+1) + (cur*2) + (cur+2) = 4*cur + 3
            // buildAndSum(64, cur) = sum_{k=0..63} (k + cur) = 2016 + 64*cur
            expected <- @expected + (4 * cur + 3) + (2016 + 64 * cur);
            i <- cur + 1
        };
        w <- @w + 1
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
mkdir -p "$PROJ_DIR/src" "$CACHE_DIR"
cat > "$PROJ_DIR/sidra.toml" << 'EOF'
[package]
name = "tlab_cgu_cache"
version = "0.1.0"
EOF
cat > "$PROJ_DIR/src/mod_b.sdr" << 'EOF'
pub def maybeYield(x: Int): Int = x + 1
EOF
cat > "$PROJ_DIR/src/mod_a.sdr" << 'EOF'
use mod_b.maybeYield
data Pair { Pair(Int, Pair), EndP }
pub def work(n: Int): Int = {
    let i = cell 0;
    let acc = cell 0;
    while (@i < n) {
        let cur = @i;
        let a = Pair(cur, EndP);
        let v = maybeYield(cur);
        let b = Pair(v, a);
        let s = match b { Pair(x, Pair(y, _)) -> x + y, _ -> 0 };
        acc <- @acc + s;
        i <- cur + 1
    };
    @acc
}
EOF
cat > "$PROJ_DIR/src/main.sdr" << 'EOF'
use std.conc.{fiberScope, scopeSpawn, fiberAwait}
use std.str.intToStr
use mod_a.work
def main(): Void = {
    let ans = fiberScope(s -> {
        let f1 = scopeSpawn(s, () -> work(200));
        let f2 = scopeSpawn(s, () -> work(200));
        fiberAwait(f1) + fiberAwait(f2)
    });
    printLn(intToStr(ans))
}
EOF

(cd "$PROJ_DIR" && XDG_CACHE_HOME="$CACHE_DIR" "$SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/cgu_v1$EXE_EXT" >/dev/null)
V1_OUT="$(SIDRA_THREADS=4 "$TMP_DIR/cgu_v1$EXE_EXT")"

# Now mutate ONLY mod_b.sdr to call fiberYield(); mod_a.sdr is untouched!
cat > "$PROJ_DIR/src/mod_b.sdr" << 'EOF'
use std.conc.fiberYield
pub def maybeYield(x: Int): Int = { fiberYield(); x + 1 }
EOF

(cd "$PROJ_DIR" && XDG_CACHE_HOME="$CACHE_DIR" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/cgu_v2$EXE_EXT" 2>"$TMP_DIR/cgu_v2.stats" >/dev/null)
V2_OUT="$(SIDRA_THREADS=4 "$TMP_DIR/cgu_v2$EXE_EXT")"
if [ "$V1_OUT" != "$V2_OUT" ]; then
    echo "FAIL [cgu_cache_inval]: v1=$V1_OUT vs v2=$V2_OUT" >&2
    exit 1
fi
# Also verify emitted IR for v2 has noinline on TLAB calls in mod_a.work
(cd "$PROJ_DIR" && "$SIDRA_BIN" build --no-cache -O2 -e -o "$TMP_DIR/cgu_v2.ll" >/dev/null)
WORK_IR="$(extract_fn_ir "$TMP_DIR/cgu_v2.ll" "@__sdr_fn_mod_a\\.work")"
if [ -z "$WORK_IR" ] || printf '%s\n' "$WORK_IR" | grep "__sdr_tlab_alloc_" | grep -qv "noinline"; then
    echo "FAIL [cgu_cache_ir]: mod_a.work must retain noinline after mod_b.maybeYield suspends" >&2
    printf '%s\n' "$WORK_IR" >&2
    exit 1
fi
# Ensure mod_a CGU was NOT falsely pre-cached when mod_b flipped to suspending (cgu_miss >= 2: mod_b + mod_a)
if grep -q "cgu_pre_hit=2" "$TMP_DIR/cgu_v2.stats"; then
    echo "FAIL [cgu_cache_stale]: mod_a CGU should have been invalidated when mod_b became suspending" >&2
    cat "$TMP_DIR/cgu_v2.stats" >&2
    exit 1
fi

echo "PASS [tlab_inline]: all per-function Fiber suspension & TLAB inlining tests passed"

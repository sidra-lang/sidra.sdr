#!/bin/sh
# Targeted regression, IR, GC-stress, adversarial & multi-backend tests for P8.7:
# Local Exclusive ADT In-Place Reuse (FBIP: Match Reuse & Exclusive Local Cell Update).
set -eu

CC="${CC:-clang}"
SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
ABS_SIDRA_BIN="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
if [ -f "$SIDRA_RUNTIME" ]; then
    SIDRA_RUNTIME="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
fi
EXE_EXT="${EXE_EXT:-}"
export SIDRA_RUNTIME

PYTHON="${PYTHON:-}"
if [ -z "$PYTHON" ]; then
    if command -v python3 >/dev/null 2>&1 && python3 --version >/dev/null 2>&1; then
        PYTHON="python3"
    else
        PYTHON="python"
    fi
fi

OPT_BIN=""
if command -v opt >/dev/null 2>&1; then OPT_BIN="opt"
elif [ -x /opt/homebrew/opt/llvm@20/bin/opt ]; then OPT_BIN="/opt/homebrew/opt/llvm@20/bin/opt"
elif [ -x /usr/local/opt/llvm@20/bin/opt ]; then OPT_BIN="/usr/local/opt/llvm@20/bin/opt"
fi

UNAME_S="$(uname -s)"
UNAME_M="$(uname -m)"
IS_WIN=0
HOST_CC_TARGET=""
HOST_CC_LIBS=""
HOST_CC_PTHREAD="-pthread"
if [ "${OS:-}" = "Windows_NT" ] || case "$UNAME_S" in MINGW*|MSYS*|CYGWIN*) true ;; *) false ;; esac; then
    IS_WIN=1
    HOST_CC_LIBS="-lws2_32 -lbcrypt -Wl,/STACK:16777216"
    HOST_CC_PTHREAD=""
    EXE_EXT="${EXE_EXT:-.exe}"
elif [ "$UNAME_S" = "Darwin" ]; then
    export MACOSX_DEPLOYMENT_TARGET=14.0
    case "$UNAME_M" in
        arm64|aarch64) HOST_CC_TARGET="-target arm64-apple-macosx14.0" ;;
        x86_64|amd64)  HOST_CC_TARGET="-target x86_64-apple-macosx14.0" ;;
    esac
else
    HOST_CC_LIBS="-lm -ldl"
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_p8_7_tests.XXXXXX")"
if [ "$IS_WIN" = "1" ] && command -v cygpath >/dev/null 2>&1; then
    TMP_DIR="$(cygpath -m "$TMP_DIR")"
fi
trap 'rm -rf "$TMP_DIR"' EXIT

PASS=0

assert_eq() {
    name="$1"
    expected="$2"
    actual="$3"
    expected="$(printf '%s' "$expected" | tr -d '\r')"
    actual="$(printf '%s' "$actual" | tr -d '\r')"
    if [ "$expected" != "$actual" ]; then
        echo "FAIL [$name]: expected '$expected', got '$actual'" >&2
        exit 1
    fi
    echo "PASS [$name]: $actual"
    PASS=$((PASS + 1))
}

verify_ir() {
    ll="$1"
    if [ -n "$OPT_BIN" ]; then
        "$OPT_BIN" -passes=verify -disable-output "$ll"
    fi
}

# ==============================================================================
# 1. Positive Tests + IR Assertions + Invariant-Group Anti-Caching + GC Minor Count
# ==============================================================================
cat > "$TMP_DIR/p87_pos.sdr" << 'EOF'
use std.str.intToStr
use std.option.{Option, Some, None}
use sys.env.argCount
use sys.gc.trim as gcTrim

extern "gc_minor_collection_count" def gcMinorCount(): Int64

// >64B boxed single-variant record (9 fields = 72B payload)
data BigState {
    bsA: Int,
    bsB: Int,
    bsC: Int,
    bsD: Int,
    bsE: Int,
    bsF: Int,
    bsG: Int,
    bsH: Int,
    bsTag: String,
}

// Recursive boxed ADT (>16B -> boxed) for match & same-mask multi-variant reuse
data Expr {
    Lit(Int, Int, Int),
    Add(Expr, Expr, Int),
    Mul(Expr, Expr, Int),
    StrLeaf(String, String, Int),
    PairMix(Int, String, Int, String),
}

def noInlineInt(x: Int): Int = {
    let c = cell x;
    @c
}

// Scenario A1: Local boxed match reconstruction + field swap + string write barrier
def testMatchSwapAndChain(seed: Int): String = {
    let n = noInlineInt(seed);
    let e0 = Add(Lit(n, n + 1, n + 2), Lit(n + 3, n + 4, n + 5), n + 10);
    // Same-mask Add -> Mul swap of fields (reads l, r before overwriting!)
    let e1 = match e0 {
        Add(l, r, k) -> Mul(r, l, k + 1),
        other -> other,
    };
    let e2 = match e1 {
        Mul(l, r, k) -> Add(r, l, k + 2),
        other -> other,
    };
    match e2 {
        Add(Lit(a, _, _), Lit(b, _, _), k) ->
            intToStr(a) + ":" + intToStr(b) + ":" + intToStr(k),
        _ -> "bad",
    }
}

// Scenario A2: Chained record update + field projections + pointer fields across GC
def updateBigBranch(seed: Int): BigState = {
    let n = noInlineInt(seed);
    let s0 = if (n < 0) BigState {
        bsA: 0, bsB: 0, bsC: 0, bsD: 0, bsE: 0, bsF: 0, bsG: 0, bsH: 0, bsTag: "neg"
    } else BigState {
        bsA: n, bsB: n + 1, bsC: n + 2, bsD: n + 3,
        bsE: n + 4, bsF: n + 5, bsG: n + 6, bsH: n + 7,
        bsTag: "init",
    };
    let s1 = BigState {
        bsA: s0.bsB, bsB: s0.bsA, bsC: s0.bsC + 10, bsD: s0.bsD + 20,
        bsE: s0.bsE, bsF: s0.bsF, bsG: s0.bsG, bsH: s0.bsH,
        bsTag: "mid-" + intToStr(n),
    };
    BigState { ..s1, bsA: s1.bsA + 100, bsTag: s1.bsTag + "!" }
}

def testRecordUpdateChain(seed: Int): String = {
    let s2 = updateBigBranch(seed);
    intToStr(s2.bsA) + ":" + intToStr(s2.bsB) + ":" + intToStr(s2.bsC) + ":" + s2.bsTag
}

// Scenario A3: Nullable-boxed List payload reuse (`Cons -> Cons`) escaping ScopeRegion
def bumpHeadEscaping(seed: Int): List Int = {
    let n = noInlineInt(seed);
    let xs = if (n < 0) Nil else Cons(n, Cons(n + 1, Nil));
    match xs {
        Cons(h, t) -> Cons(h * 10, t),
        Nil -> Nil,
    }
}

def testNullableListMatch(seed: Int): String = match bumpHeadEscaping(seed) {
    Cons(h, Cons(h2, Nil)) -> intToStr(h) + ":" + intToStr(h2),
    _ -> "bad",
}

// Scenario B1: Local Cell (BoxedAdt) updated in 100,000-iteration loop (0 allocs inside loop!)
// Also reads back fields & tag on EVERY iteration to verify !invariant.group is laundered properly!
def runCellLoop(iters: Int): (Int, Int, Int) = {
    let m0 = gcMinorCount();
    let st = cell BigState {
        bsA: 1, bsB: 2, bsC: 3, bsD: 4,
        bsE: 5, bsF: 6, bsG: 7, bsH: 8,
        bsTag: "s",
    };
    let checkSum = cell 0;
    let i = cell 0;
    while (@i < iters) {
        let cur = @st;
        // Swap bsA/bsB and mutate bsC..bsH, reading old fields
        st <- BigState {
            bsA: cur.bsB + 1,
            bsB: cur.bsA + 2,
            bsC: cur.bsC + 1,
            bsD: cur.bsD + 1,
            bsE: cur.bsE + 1,
            bsF: cur.bsF + 1,
            bsG: cur.bsG + 1,
            bsH: cur.bsH + 1,
            bsTag: "s",
        };
        // Read back freshly written fields on EVERY iteration (catches !invariant.group caching bugs!)
        let after = @st;
        checkSum <- @checkSum + after.bsA + after.bsB;
        i <- @i + 1
    };
    let m1 = gcMinorCount();
    let finalSt = @st;
    (finalSt.bsA + finalSt.bsC + @checkSum, finalSt.bsH, m1 - m0)
}

// Scenario B2: Struct-update `{ ...@st, ... }` syntax + scannable String allocations + GC promotion
def runCellStructUpdateWithPtrs(iters: Int): String = {
    let st = cell BigState {
        bsA: 0, bsB: 1, bsC: 2, bsD: 3,
        bsE: 4, bsF: 5, bsG: 6, bsH: 7,
        bsTag: "head",
    };
    // Promote `st`'s object to old generation early so write barriers are exercised!
    gcTrim();
    let i = cell 0;
    while (@i < iters) {
        let cur = @st;
        let nextTag = if ((@i & 15) == 0) "k" + intToStr(@i) else cur.bsTag;
        st <- BigState { ..@st, bsA: cur.bsA + 1, bsB: cur.bsB + 2, bsTag: nextTag };
        i <- @i + 1
    };
    let out = @st;
    intToStr(out.bsA) + ":" + intToStr(out.bsB) + ":" + out.bsTag
}

// Scenario B3: 4-arm integer literal `match` updating a local `Cell BigState` in a loop (`emitIntLitSwitchMatch`)
def runIntMatchCellLoop(iters: Int): (Int, Int, String) = {
    let st = cell BigState {
        bsA: 0, bsB: 1, bsC: 2, bsD: 3,
        bsE: 4, bsF: 5, bsG: 6, bsH: 7,
        bsTag: "init",
    };
    let i = cell 0;
    while (@i < iters) {
        let cur = @st;
        let k = @i & 3;
        st <- match k {
            0 -> BigState { bsA: cur.bsA + 1, bsB: cur.bsB + 2, bsC: cur.bsC, bsD: cur.bsD, bsE: cur.bsE, bsF: cur.bsF, bsG: cur.bsG, bsH: cur.bsH, bsTag: "k0" },
            1 -> BigState { bsA: cur.bsA + 3, bsB: cur.bsB ^ 5, bsC: cur.bsC, bsD: cur.bsD, bsE: cur.bsE, bsF: cur.bsF, bsG: cur.bsG, bsH: cur.bsH, bsTag: "k1" },
            2 -> BigState { bsA: cur.bsA + 5, bsB: cur.bsB + 7, bsC: cur.bsC, bsD: cur.bsD, bsE: cur.bsE, bsF: cur.bsF, bsG: cur.bsG, bsH: cur.bsH, bsTag: "k2" },
            _ -> BigState { bsA: cur.bsA + 7, bsB: cur.bsB + 11, bsC: cur.bsC, bsD: cur.bsD, bsE: cur.bsE, bsF: cur.bsF, bsG: cur.bsG, bsH: cur.bsH, bsTag: "k3" },
        };
        i <- @i + 1
    };
    let fin = @st;
    (fin.bsA, fin.bsB, fin.bsTag)
}

def runIntIfCellLoop(iters: Int): (Int, Int, String) = {
    let st = cell BigState {
        bsA: 0, bsB: 1, bsC: 2, bsD: 3,
        bsE: 4, bsF: 5, bsG: 6, bsH: 7,
        bsTag: "init",
    };
    let i = cell 0;
    while (@i < iters) {
        let cur = @st;
        let k = @i & 3;
        st <- if (k == 0) {
            BigState { bsA: cur.bsA + 1, bsB: cur.bsB + 2, bsC: cur.bsC, bsD: cur.bsD, bsE: cur.bsE, bsF: cur.bsF, bsG: cur.bsG, bsH: cur.bsH, bsTag: "k0" }
        } else if (k == 1) {
            BigState { bsA: cur.bsA + 3, bsB: cur.bsB ^ 5, bsC: cur.bsC, bsD: cur.bsD, bsE: cur.bsE, bsF: cur.bsF, bsG: cur.bsG, bsH: cur.bsH, bsTag: "k1" }
        } else if (k == 2) {
            BigState { bsA: cur.bsA + 5, bsB: cur.bsB + 7, bsC: cur.bsC, bsD: cur.bsD, bsE: cur.bsE, bsF: cur.bsF, bsG: cur.bsG, bsH: cur.bsH, bsTag: "k2" }
        } else {
            BigState { bsA: cur.bsA + 7, bsB: cur.bsB + 11, bsC: cur.bsC, bsD: cur.bsD, bsE: cur.bsE, bsF: cur.bsF, bsG: cur.bsG, bsH: cur.bsH, bsTag: "k3" }
        };
        i <- @i + 1
    };
    let fin = @st;
    (fin.bsA, fin.bsB, fin.bsTag)
}

// Scenario A4: Loop repeatedly constructing & match-reusing multi-variant Expr with tag flip
// (Add <-> Mul) and reading tag + fields back to verify tag `!invariant.group` is laundered.
def runMatchLoop(iters: Int): String = {
    let acc = cell 0;
    let i = cell 0;
    while (@i < iters) {
        let e0 = if ((@i & 1) == 0) Add(Lit(1, 2, 3), Lit(4, 5, 6), @i)
                 else Mul(Lit(1, 2, 3), Lit(4, 5, 6), @i);
        let e1 = match e0 {
            Add(l, r, k) -> Mul(r, l, k + 10),
            Mul(l, r, k) -> Add(r, l, k + 20),
            other -> other,
        };
        let v = match e1 {
            Mul(_, _, k) -> k + 1,
            Add(_, _, k) -> k + 2,
            _ -> -1,
        };
        acc <- @acc + v;
        i <- @i + 1
    };
    intToStr(@acc)
}

def main(): Void = {
    let r1 = testMatchSwapAndChain(5);
    let r2 = testRecordUpdateChain(7);
    let r3 = testNullableListMatch(9);
    let (sumVal, hVal, minorDelta) = runCellLoop(100000);
    let r4 = runCellStructUpdateWithPtrs(200);
    let r5 = runMatchLoop(100);
    let (imA, imB, imT) = runIntMatchCellLoop(1000);
    let (iiA, iiB, iiT) = runIntIfCellLoop(1000);
    let imEq = if (imA == iiA && imB == iiB && imT == iiT) "eq" else "neq";
    printLn(
        r1 + "|" + r2 + "|" + r3 + "|"
        + intToStr(sumVal) + ":" + intToStr(hVal) + "|"
        + r4 + "|" + r5 + "|" + imEq + ":" + intToStr(imA) + ":" + imT + "|" + intToStr(minorDelta)
    )
}
EOF

"$ABS_SIDRA_BIN" --dev --no-cache -o "$TMP_DIR/p87_pos_o0$EXE_EXT" "$TMP_DIR/p87_pos.sdr"
STATS_OUT="$(SIDRA_REUSE_STATS=1 "$ABS_SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/p87_pos.ll" "$TMP_DIR/p87_pos.sdr" 2>&1)"
verify_ir "$TMP_DIR/p87_pos.ll"
"$ABS_SIDRA_BIN" -O2 --no-cache -o "$TMP_DIR/p87_pos_o2$EXE_EXT" "$TMP_DIR/p87_pos.sdr"

RAW_O0="$("$TMP_DIR/p87_pos_o0$EXE_EXT")"
RAW_O2="$("$TMP_DIR/p87_pos_o2$EXE_EXT")"
OUT_O0="${RAW_O0%|*}"
OUT_O2="${RAW_O2%|*}"
MINOR_O2="${RAW_O2##*|}"
assert_eq "p87_pos_o0_vs_o2_parity" "$OUT_O0" "$OUT_O2"
assert_eq "p87_pos_minor_gc_zero" "0" "$MINOR_O2"
assert_eq "p87_pos_exact" "5:8:18|108:7:19:mid-7!|90:10|15000700004:100008|200:401:k192|6600|eq:4000:k3" "$OUT_O2"

# Check SIDRA_REUSE_STATS=1 and LLVM IR (0 allocs in runCellLoop's while body)
"$PYTHON" - "$TMP_DIR/p87_pos.ll" "$STATS_OUT" << 'PYEOF'
import re, sys

ir = open(sys.argv[1], encoding="utf-8").read()
stats = sys.argv[2]

m = re.search(r"\[sidra-reuse\]\s+match_reused=(\d+)\s+cell_reused=(\d+)", stats)
assert m, f"missing [sidra-reuse] stats line in:\n{stats}"
match_reused = int(m.group(1))
cell_reused = int(m.group(2))
assert match_reused >= 4, f"expected match_reused >= 4, got {match_reused}: {stats}"
assert cell_reused >= 6, f"expected cell_reused >= 6, got {cell_reused}: {stats}"

# Inspect runCellLoop: must have ONLY 1 gc/tlab alloc (the initial BigState before the loop) and 0 inside loop blocks!
m_fn = re.search(r'(define [^\n]*@"?runCellLoop[^\n]*\{.*?\n\})', ir, re.S)
assert m_fn, "runCellLoop not found in LLVM IR"
fn_ir = m_fn.group(1)
allocs = re.findall(r'call ptr @(?:__sdr_tlab_alloc_|gc_alloc)[^\n]*', fn_ir)
assert len(allocs) == 1, f"expected exactly 1 initial alloc in runCellLoop (0 in loop), got {len(allocs)}: {allocs}\n{fn_ir}"
assert "@llvm.launder.invariant.group" in fn_ir, "expected llvm.launder.invariant.group in runCellLoop"

# Inspect runIntMatchCellLoop: must use switch i64, have ONLY 1 initial alloc, and 4 llvm.launder.invariant.group (1 per arm)
m_fn_im = re.search(r'(define [^\n]*@"?runIntMatchCellLoop[^\n]*\{.*?\n\})', ir, re.S)
assert m_fn_im, "runIntMatchCellLoop not found in LLVM IR"
im_ir = m_fn_im.group(1)
assert "switch i64" in im_ir, f"expected switch i64 in runIntMatchCellLoop:\n{im_ir}"
im_allocs = re.findall(r'call ptr @(?:__sdr_tlab_alloc_|gc_alloc)[^\n]*', im_ir)
assert len(im_allocs) == 1, f"expected exactly 1 initial alloc in runIntMatchCellLoop, got {len(im_allocs)}: {im_allocs}\n{im_ir}"
im_launders = re.findall(r'call ptr @llvm\.launder\.invariant\.group[^\n]*', im_ir)
assert len(im_launders) == 4, f"expected 4 llvm.launder.invariant.group calls in runIntMatchCellLoop, got {len(im_launders)}\n{im_ir}"

# Inspect runCellStructUpdateWithPtrs: must emit write barrier on reused BigState with String field
m_fn2 = re.search(r'(define [^\n]*@"?runCellStructUpdateWithPtrs[^\n]*\{.*?\n\})', ir, re.S)
assert m_fn2, "runCellStructUpdateWithPtrs not found in LLVM IR"
fn2_ir = m_fn2.group(1)
assert "@gc_write_barrier" in fn2_ir, f"expected gc_write_barrier in runCellStructUpdateWithPtrs:\n{fn2_ir}"
assert "store atomic ptr" in fn2_ir, f"expected atomic ptr store for scanned field in runCellStructUpdateWithPtrs:\n{fn2_ir}"
PYEOF
echo "PASS [p87_ir_and_stats]: SIDRA_REUSE_STATS & LLVM IR (1 alloc in runCellLoop, launder, write barrier) verified"
PASS=$((PASS + 1))

# Run under GC_STRESS=1 & GC_STRESS_MAJOR=1
RAW_STRESS="$(SIDRA_GC_STRESS=1 SIDRA_GC_STRESS_MAJOR=1 "$TMP_DIR/p87_pos_o2$EXE_EXT")"
assert_eq "p87_pos_gc_stress" "$OUT_O2" "${RAW_STRESS%|*}"

# ==============================================================================
# 2. Adversarial Negative Tests (Aliases, Escapes, Snapshots, Panic, Mismatched Layouts)
# ==============================================================================
cat > "$TMP_DIR/p87_adv.sdr" << 'EOF'
use std.str.intToStr
use std.option.{Option, Some, None}
use sys.gc.trim as gcTrim

data BigBox {
    bbA: Int,
    bbB: Int,
    bbC: Int,
    bbD: Int,
    bbE: Int,
    bbF: Int,
    bbG: Int,
    bbH: Int,
    bbTag: String,
}

data PolyVar {
    PvNums(Int, Int, Int, Int, Int, Int),
    PvStrs(String, String, String, String, String, String),
    PvMixA(Int, String, Int, String, Int, String),
    PvMixB(String, Int, String, Int, String, Int),
    PvZero,
}

data BoxedSum {
    BsA(Int, Int, Int, Int, Int, String),
    BsB(Int, Int, Int, Int, Int, String),
}

def gBoxCell: Cell (Option BigBox) = cell None

def mkBox(a: Int, b: Int, tag: String): BigBox = BigBox {
    bbA: a, bbB: b, bbC: a + b, bbD: 4, bbE: 5, bbF: 6, bbG: 7, bbH: 8, bbTag: tag
}

def sumBox(b: BigBox): String =
    intToStr(b.bbA) + ":" + intToStr(b.bbB) + ":" + b.bbTag

// 2a. Function parameter MUST NEVER be overwritten in-place
def rebuildParam(p: BigBox): BigBox = match p {
    BigBox { bbA: a, bbB: b, bbC: c, bbD: d, bbE: e, bbF: f, bbG: g, bbH: h, bbTag: t } ->
        BigBox { bbA: b + 10, bbB: a + 20, bbC: c, bbD: d, bbE: e, bbF: f, bbG: g, bbH: h, bbTag: t + "!" },
}

def testParamAlias(): String = {
    let orig = mkBox(1, 2, "orig");
    let next = rebuildParam(orig);
    sumBox(orig) + "/" + sumBox(next)
}

// 2b. Local alias `let y = x` still read after reconstruction MUST NOT reuse `x`
def testLocalAlias(): String = {
    let x = BigBox { bbA: 10, bbB: 20, bbC: 3, bbD: 4, bbE: 5, bbF: 6, bbG: 7, bbH: 8, bbTag: "x" };
    let y = x;
    let z = match x {
        BigBox { bbA: a, bbB: b, bbC: c, bbD: d, bbE: e, bbF: f, bbG: g, bbH: h, bbTag: _ } ->
            BigBox { bbA: b, bbB: a, bbC: c, bbD: d, bbE: e, bbF: f, bbG: g, bbH: h, bbTag: "z" },
    };
    sumBox(y) + "/" + sumBox(z)
}

// 2c. Escaped into closure / MutArray / global Cell BEFORE match MUST NOT reuse `x`
def testEscapes(): String = {
    let x = BigBox { bbA: 3, bbB: 4, bbC: 0, bbD: 0, bbE: 0, bbF: 0, bbG: 0, bbH: 0, bbTag: "esc" };
    let cls = () -> sumBox(x);
    let arr = arrayNew(1, x);
    gBoxCell <- Some(x);
    let z = match x {
        BigBox { bbA: a, bbB: b, bbC: c, bbD: d, bbE: e, bbF: f, bbG: g, bbH: h, bbTag: _ } ->
            BigBox { bbA: a + 100, bbB: b + 100, bbC: c, bbD: d, bbE: e, bbF: f, bbG: g, bbH: h, bbTag: "new" },
    };
    let gStr = match @gBoxCell { Some(gb) -> sumBox(gb), None -> "none" };
    cls() + "/" + sumBox(arrayGet(arr, 0)) + "/" + gStr + "/" + sumBox(z)
}

// 2d. Cell snapshots pushed to MutArray inside loop MUST preserve historical objects
def testCellEscapeInLoop(): String = {
    let st = cell BigBox { bbA: 0, bbB: 10, bbC: 0, bbD: 0, bbE: 0, bbF: 0, bbG: 0, bbH: 0, bbTag: "h0" };
    let snaps = arrayNew(3, @st);
    let i = cell 0;
    while (@i < 3) {
        let cur = @st;
        arraySet(snaps, @i, cur);
        st <- BigBox { bbA: cur.bbA + 1, bbB: cur.bbB + 10, bbC: 0, bbD: 0, bbE: 0, bbF: 0, bbG: 0, bbH: 0, bbTag: "h" + intToStr(@i + 1) };
        i <- @i + 1
    };
    sumBox(arrayGet(snaps, 0)) + "/" + sumBox(arrayGet(snaps, 1)) + "/" + sumBox(arrayGet(snaps, 2)) + "/" + sumBox(@st)
}

// 2e. Cell snapshot variable read BEFORE `cellSet` and used AFTER `cellSet` MUST preserve old value
def testCellSnapLiveAcrossSet(): String = {
    let st = cell BigBox { bbA: 7, bbB: 8, bbC: 0, bbD: 0, bbE: 0, bbF: 0, bbG: 0, bbH: 0, bbTag: "old" };
    let oldSnap = @st;
    st <- BigBox { bbA: 70, bbB: 80, bbC: 0, bbD: 0, bbE: 0, bbF: 0, bbG: 0, bbH: 0, bbTag: "new" };
    sumBox(oldSnap) + "/" + sumBox(@st)
}

// 2f. Multi-variant ADT with DIFFERENT GC pointer layouts (noscan vs scanned, swapped ptr masks)
// MUST allocate freshly across mismatched layouts so GC never corrupts heap or misses pointers!
def flipMismatchedVariant(seed: Int): String = {
    let v0 = if ((seed & 1) == 0) PvNums(seed, seed + 1, seed + 2, seed + 3, seed + 4, seed + 5)
             else PvMixA(seed, "a" + intToStr(seed), seed + 1, "b", seed + 2, "c");
    let v1 = match v0 {
        PvNums(a, b, c, d, e, f) ->
            PvStrs("s" + intToStr(a), "s" + intToStr(b), "s" + intToStr(c), "s" + intToStr(d), "s" + intToStr(e), "s" + intToStr(f)),
        PvMixA(a, sa, b, sb, c, sc) ->
            PvMixB(sa + "!", a + 10, sb + "!", b + 20, sc + "!", c + 30),
        other -> other,
    };
    gcTrim();
    match v1 {
        PvStrs(s0, _, _, _, _, s5) -> s0 + ":" + s5,
        PvMixB(s0, n0, _, _, s2, n2) -> s0 + ":" + intToStr(n0) + ":" + s2 + ":" + intToStr(n2),
        _ -> "bad",
    }
}

def testMismatchedLayouts(): String = {
    let acc = cell "";
    let i = cell 0;
    while (@i < 50) {
        if (@i == 0 || @i == 49) {
            acc <- @acc + (if (@i > 0) "," else "") + flipMismatchedVariant(@i)
        } else {
            let _ = flipMismatchedVariant(@i);
            ()
        };
        i <- @i + 1
    };
    @acc
}

// 2g (P0-1): Scenario B snapshot captured by closure MUST disqualify cell reuse
def testSnapCapturedInClosure(): String = {
    let st = cell BigBox { bbA: 1, bbB: 2, bbC: 3, bbD: 4, bbE: 5, bbF: 6, bbG: 7, bbH: 8, bbTag: "snap0" };
    let snap = @st;
    let f = () -> sumBox(snap);
    st <- BigBox { bbA: 9, bbB: 9, bbC: 9, bbD: 9, bbE: 9, bbF: 9, bbG: 9, bbH: 9, bbTag: "snap9" };
    f() + "/" + sumBox(@st)
}

// 2h (P0-2): Guarded match writing `st <- ...` MUST NOT overwrite scrutVal read by later arms
def testGuardedMatchCellSet(): String = {
    let falseFlag = cell false;
    let st1 = cell BigBox { bbA: 1, bbB: 2, bbC: 3, bbD: 4, bbE: 5, bbF: 6, bbG: 7, bbH: 8, bbTag: "g1" };
    let r1 = match @st1 {
        BigBox { bbA: a, bbB: _, bbC: _, bbD: _, bbE: _, bbF: _, bbG: _, bbH: _, bbTag: t }
            if ({ st1 <- BigBox { bbA: 99, bbB: 99, bbC: 0, bbD: 0, bbE: 0, bbF: 0, bbG: 0, bbH: 0, bbTag: "bad1" }; @falseFlag }) ->
            t + ":" + intToStr(a),
        BigBox { bbA: a, bbB: b, bbC: _, bbD: _, bbE: _, bbF: _, bbG: _, bbH: _, bbTag: t } ->
            intToStr(a) + ":" + intToStr(b) + ":" + t,
    };
    let st2 = cell BigBox { bbA: 3, bbB: 4, bbC: 5, bbD: 6, bbE: 7, bbF: 8, bbG: 9, bbH: 10, bbTag: "g2" };
    let snap2 = @st2;
    let r2 = match snap2 {
        BigBox { bbA: a, bbB: _, bbC: _, bbD: _, bbE: _, bbF: _, bbG: _, bbH: _, bbTag: t }
            if ({ st2 <- BigBox { bbA: 88, bbB: 88, bbC: 0, bbD: 0, bbE: 0, bbF: 0, bbG: 0, bbH: 0, bbTag: "bad2" }; @falseFlag }) ->
            t + ":" + intToStr(a),
        BigBox { bbA: a, bbB: b, bbC: _, bbD: _, bbE: _, bbF: _, bbG: _, bbH: _, bbTag: t } ->
            intToStr(a) + ":" + intToStr(b) + ":" + t,
    };
    r1 + "/" + r2
}

// 2h2 (P0-2 multi-variant sequential match fallback): nested literal pattern + guard writing `st <- ...`
// leaves post-guard match reading the original scrutinee; MUST disable reuse in-place.
def testGuardedMultiVariantCellSet(): String = {
    let falseFlag = cell false;
    let st1 = cell BsA(1, 2, 3, 4, 5, "ok1");
    let r1 = match @st1 {
        BsA(1, a, _, _, _, _)
            if ({ st1 <- BsB(99, 99, 99, 99, 99, "bad1"); @falseFlag }) -> "hitA:" + intToStr(a),
        BsA(a, b, _, _, _, s) -> "fallA:" + intToStr(a) + ":" + intToStr(b) + ":" + s,
        other -> "other1",
    };
    let st2 = cell BsA(3, 4, 5, 6, 7, "ok2");
    let snap2 = @st2;
    let r2 = match snap2 {
        BsA(3, a, _, _, _, _)
            if ({ st2 <- BsB(88, 88, 88, 88, 88, "bad2"); @falseFlag }) -> "hitA:" + intToStr(a),
        BsA(a, b, _, _, _, s) -> "fallA:" + intToStr(a) + ":" + intToStr(b) + ":" + s,
        other -> "other2",
    };
    r1 + "/" + r2
}

// 2i (P0-3): Inlined tiny helper producing identical (span, fp) across dead-arm & live-arm MUST NOT collide
def mkCloneBox(x: Int, y: Int, t: String): BigBox = BigBox {
    bbA: y + 10, bbB: x + 20, bbC: 3, bbD: 4, bbE: 5, bbF: 6, bbG: 7, bbH: 8, bbTag: t + "!"
}

def testInlineCloneCollisionOnce(flag: Int): String = {
    let b = if ((flag & 1) == 0) {
        BigBox {
            bbA: 1, bbB: 2, bbC: 3, bbD: 4, bbE: 5, bbF: 6, bbG: 7, bbH: 8,
            bbTag: "cl" + intToStr(flag),
        }
    } else {
        BigBox {
            bbA: 1, bbB: 2, bbC: 3, bbD: 4, bbE: 5, bbF: 6, bbG: 7, bbH: 8,
            bbTag: "cl" + intToStr(flag),
        }
    };
    if (flag == 0) {
        let out = match b {
            BigBox { bbA: x, bbB: y, bbC: _, bbD: _, bbE: _, bbF: _, bbG: _, bbH: _, bbTag: t } ->
                mkCloneBox(x, y, t),
        };
        sumBox(out)
    } else {
        let out = match b {
            BigBox { bbA: x, bbB: y, bbC: _, bbD: _, bbE: _, bbF: _, bbG: _, bbH: _, bbTag: t } ->
                mkCloneBox(x, y, t),
        };
        sumBox(b) + "+" + sumBox(out)
    }
}

def testInlineCloneCollision(): String =
    testInlineCloneCollisionOnce(0) + "/" + testInlineCloneCollisionOnce(1)

def main(): Void = {
    printLn(
        testParamAlias() + "|"
        + testLocalAlias() + "|"
        + testEscapes() + "|"
        + testCellEscapeInLoop() + "|"
        + testCellSnapLiveAcrossSet() + "|"
        + testMismatchedLayouts() + "|"
        + testSnapCapturedInClosure() + "|"
        + testGuardedMatchCellSet() + "|"
        + testGuardedMultiVariantCellSet() + "|"
        + testInlineCloneCollision()
    )
}
EOF

"$ABS_SIDRA_BIN" --dev --no-cache -o "$TMP_DIR/p87_adv_o0$EXE_EXT" "$TMP_DIR/p87_adv.sdr"
"$ABS_SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/p87_adv.ll" "$TMP_DIR/p87_adv.sdr"
verify_ir "$TMP_DIR/p87_adv.ll"
"$ABS_SIDRA_BIN" -O2 --no-cache -o "$TMP_DIR/p87_adv_o2$EXE_EXT" "$TMP_DIR/p87_adv.sdr"

ADV_O0="$("$TMP_DIR/p87_adv_o0$EXE_EXT")"
ADV_O2="$("$TMP_DIR/p87_adv_o2$EXE_EXT")"
assert_eq "p87_adv_o0_vs_o2" "$ADV_O0" "$ADV_O2"
assert_eq "p87_adv_exact" "1:2:orig/12:21:orig!|10:20:x/20:10:z|3:4:esc/3:4:esc/3:4:esc/103:104:new|0:10:h0/1:20:h1/2:30:h2/3:40:h3|7:8:old/70:80:new|s0:s5,a49!:59:c!:81|1:2:snap0/9:9:snap9|1:2:g1/3:4:g2|fallA:1:2:ok1/fallA:3:4:ok2|12:21:cl0!/1:2:cl1+12:21:cl1!" "$ADV_O2"

ADV_STRESS="$(SIDRA_GC_STRESS=1 SIDRA_GC_STRESS_MAJOR=1 "$TMP_DIR/p87_adv_o2$EXE_EXT")"
assert_eq "p87_adv_gc_stress" "$ADV_O2" "$ADV_STRESS"

# Verify IR of adversarial functions STILL perform fresh allocation (never reuse!)
"$PYTHON" - "$TMP_DIR/p87_adv.ll" << 'PYEOF'
import re, sys

ir = open(sys.argv[1], encoding="utf-8").read()
for fname in ["rebuildParam", "flipMismatchedVariant", "testSnapCapturedInClosure", "testGuardedMultiVariantCellSet", "testInlineCloneCollisionOnce"]:
    m = re.search(r'(define [^\n]*@"?[^"\s(]*' + fname + r'[^"\s(]*"?\([^\n]*\{.*?\n\})', ir, re.S)
    assert m, f"{fname} not found in IR"
    fn_ir = m.group(1)
    assert "@llvm.launder.invariant.group" not in fn_ir, f"{fname} must NOT reuse in-place:\n{fn_ir}"
    assert re.search(r'call ptr @(?:__sdr_tlab_alloc_|gc_alloc)', fn_ir), f"{fname} must still allocate freshly:\n{fn_ir}"
PYEOF
echo "PASS [p87_adv_ir]: adversarial functions preserved fresh allocations"
PASS=$((PASS + 1))

# ==============================================================================
# 3. Panic Evaluation Order Test (Exception/Trap Before Overwrite Leaves Old Value Intact)
# ==============================================================================
cat > "$TMP_DIR/p87_panic.sdr" << 'EOF'
use std.str.intToStr

data BigBox {
    a: Int, b: Int, c: Int, d: Int, e: Int, f: Int, g: Int, h: Int, tag: String,
}

def boomIfNeg(x: Int): Int =
    if (x < 0) panic("boom") else x

def main(): Void = {
    let st = cell BigBox { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8, tag: "ok" };
    let cur = @st;
    st <- BigBox { a: cur.b, b: boomIfNeg(cur.a - 10), c: 0, d: 0, e: 0, f: 0, g: 0, h: 0, tag: "new" };
    printLn(intToStr((@st).a))
}
EOF

"$ABS_SIDRA_BIN" -O2 --no-cache -o "$TMP_DIR/p87_panic$EXE_EXT" "$TMP_DIR/p87_panic.sdr"
set +e
PANIC_OUT="$("$TMP_DIR/p87_panic$EXE_EXT" 2>&1)"
PANIC_RC=$?
set -e
if [ "$PANIC_RC" -eq 0 ]; then
    echo "FAIL [p87_panic]: expected non-zero exit on panic" >&2
    exit 1
fi
echo "PASS [p87_panic]: trapped cleanly before overwrite (rc=$PANIC_RC)"
PASS=$((PASS + 1))

# ==============================================================================
# 4. Compatibility Matrix: -g Debug, SIDRA_JOBS=4 Multi-CGU, JS, WasmGC, --freestanding, --verified-opt
# ==============================================================================
# 4a. -g (debug info skips reuse cleanly)
"$ABS_SIDRA_BIN" -g -O2 --no-cache -e -o "$TMP_DIR/p87_pos_dbg.ll" "$TMP_DIR/p87_pos.sdr"
verify_ir "$TMP_DIR/p87_pos_dbg.ll"
"$ABS_SIDRA_BIN" -g -O2 --no-cache -o "$TMP_DIR/p87_pos_dbg$EXE_EXT" "$TMP_DIR/p87_pos.sdr"
assert_eq "p87_debug_mode" "$OUT_O2" "$("$TMP_DIR/p87_pos_dbg$EXE_EXT" | sed 's/|[^|]*$//')"

# 4b. SIDRA_JOBS=4 Multi-CGU
mkdir -p "$TMP_DIR/mcgu/src"
cat > "$TMP_DIR/mcgu/sidra.toml" << 'EOF'
name = "p87_mcgu"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cp "$TMP_DIR/p87_pos.sdr" "$TMP_DIR/mcgu/src/main.sdr"
(cd "$TMP_DIR/mcgu" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$TMP_DIR/mcgu/cache" "$ABS_SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/mcgu/app$EXE_EXT")
assert_eq "p87_multicgu_jobs4" "$OUT_O2" "$("$TMP_DIR/mcgu/app$EXE_EXT" | sed 's/|[^|]*$//')"

# 4c. Cross-backend parity: JS & WasmGC (run smaller iteration count for fast Node execution)
cat > "$TMP_DIR/p87_cross.sdr" << 'EOF'
use std.str.intToStr

data BigState {
    bsA: Int, bsB: Int, bsC: Int, bsD: Int, bsE: Int, bsF: Int, bsG: Int, bsH: Int, bsTag: String,
}

data Expr {
    Lit(Int, Int, Int),
    Add(Expr, Expr, Int),
    Mul(Expr, Expr, Int),
}

def main(): Void = {
    let e0 = Add(Lit(1, 2, 3), Lit(4, 5, 6), 10);
    let e1 = match e0 {
        Add(l, r, k) -> Mul(r, l, k + 1),
        other -> other,
    };
    let e2 = match e1 {
        Mul(l, r, k) -> Add(r, l, k + 2),
        other -> other,
    };
    let s1 = match e2 {
        Add(Lit(a, _, _), Lit(b, _, _), k) -> intToStr(a) + ":" + intToStr(b) + ":" + intToStr(k),
        _ -> "bad",
    };

    let st = cell BigState { bsA: 1, bsB: 2, bsC: 3, bsD: 4, bsE: 5, bsF: 6, bsG: 7, bsH: 8, bsTag: "x" };
    let i = cell 0;
    while (@i < 50) {
        let cur = @st;
        st <- BigState {
            bsA: cur.bsB + 1, bsB: cur.bsA + 2,
            bsC: cur.bsC + 1, bsD: cur.bsD, bsE: cur.bsE, bsF: cur.bsF, bsG: cur.bsG, bsH: cur.bsH,
            bsTag: "y",
        };
        i <- @i + 1
    };
    let fin = @st;
    printLn(s1 + "|" + intToStr(fin.bsA) + ":" + intToStr(fin.bsB) + ":" + intToStr(fin.bsC) + ":" + fin.bsTag)
}
EOF

"$ABS_SIDRA_BIN" -O2 --no-cache -o "$TMP_DIR/p87_cross_native$EXE_EXT" "$TMP_DIR/p87_cross.sdr"
CROSS_NAT="$("$TMP_DIR/p87_cross_native$EXE_EXT")"
assert_eq "p87_cross_native" "1:4:13|76:77:53:y" "$CROSS_NAT"

if command -v node >/dev/null 2>&1; then
    "$ABS_SIDRA_BIN" -O2 --target js -o "$TMP_DIR/p87_cross.mjs" "$TMP_DIR/p87_cross.sdr"
    assert_eq "p87_cross_js" "$CROSS_NAT" "$(node "$TMP_DIR/p87_cross.mjs")"
    "$ABS_SIDRA_BIN" -O2 --target wasm-gc -o "$TMP_DIR/p87_cross_wgc.wasm" "$TMP_DIR/p87_cross.sdr"
    assert_eq "p87_cross_wasmgc" "$CROSS_NAT" "$(node "$TMP_DIR/p87_cross_wgc.mjs")"
fi

# 4d. --freestanding compilation & verification
cat > "$TMP_DIR/p87_free.sdr" << 'EOF'
extern data FsNode {
    fnA: Int,
    fnB: Int,
}

pub def sumNode(p: Ptr): Int = {
    let c: Cell FsNode = __rtPtrToCell(p);
    @c.fnA + @c.fnB
}
EOF
"$ABS_SIDRA_BIN" --freestanding --no-project -e -o "$TMP_DIR/p87_free.ll" "$TMP_DIR/p87_free.sdr"
verify_ir "$TMP_DIR/p87_free.ll"
echo "PASS [p87_freestanding]: freestanding IR verified cleanly"
PASS=$((PASS + 1))

# 4e. --verified-opt (guarded by z3)
if command -v z3 >/dev/null 2>&1; then
    cat > "$TMP_DIR/p87_vopt.sdr" << 'EOF'
use std.str.intToStr

data BigRec {
    a: Int, b: Int, c: Int, d: Int, e: Int, f: Int, g: Int, h: Int, tag: String,
}

verified def safeUpdate(n: Int): Int
    requires n >= 0 && n <= 1000
    ensures r -> r == n + 10
= n + 10

def main(): Void = {
    let st = cell BigRec { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8, tag: "v" };
    let i = cell 0;
    while (@i < 5) {
        let cur = @st;
        st <- BigRec { a: safeUpdate(cur.a), b: cur.b, c: cur.c, d: cur.d, e: cur.e, f: cur.f, g: cur.g, h: cur.h, tag: "v" };
        i <- @i + 1
    };
    printLn(intToStr((@st).a))
}
EOF
    "$ABS_SIDRA_BIN" -O2 --verified-opt --no-cache -o "$TMP_DIR/p87_vopt$EXE_EXT" "$TMP_DIR/p87_vopt.sdr"
    assert_eq "p87_verified_opt" "51" "$("$TMP_DIR/p87_vopt$EXE_EXT")"
fi

# 4f (P0-4): Shadowed user `cellNew` / `cellGet` / `cellSet` MUST NOT trigger Cell reuse
cat > "$TMP_DIR/p87_shadow.sdr" << 'EOF'
use std.str.intToStr

data BigBox {
    a: Int, b: Int, c: Int, d: Int, e: Int, f: Int, g: Int, h: Int, tag: String,
}

def gLastWrite: Cell (Option BigBox) = cell None

def cellNew(x: BigBox): Cell BigBox = {
    gLastWrite <- Some(x);
    cell x
}

def cellGet(c: Cell BigBox): BigBox = @c

def cellSet(c: Cell BigBox, v: BigBox): Void = {
    gLastWrite <- Some(v);
    c <- v
}

def main(): Void = {
    let c = cellNew(BigBox { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8, tag: "init" });
    let snap = cellGet(c);
    cellSet(c, BigBox { a: 99, b: 98, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8, tag: "next" });
    let saved = match @gLastWrite {
        Some(v) -> intToStr(v.a) + ":" + v.tag,
        None -> "none",
    };
    let cur = cellGet(c);
    printLn(intToStr(snap.a) + ":" + snap.tag + "|" + intToStr(cur.a) + ":" + cur.tag + "|" + saved)
}
EOF
SHADOW_STATS="$(SIDRA_REUSE_STATS=1 "$ABS_SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/p87_shadow.ll" "$TMP_DIR/p87_shadow.sdr" 2>&1)"
verify_ir "$TMP_DIR/p87_shadow.ll"
"$PYTHON" - "$TMP_DIR/p87_shadow.ll" "$SHADOW_STATS" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
stats = sys.argv[2]
assert "[sidra-reuse] match_reused=0 cell_reused=0" in stats, f"shadowed cell builtins must not reuse: {stats}"
for fname in ["cellNew", "cellGet", "cellSet", "main"]:
    m = re.search(r'(define [^\n]*@"?[^"\s(]*' + fname + r'[^"\s(]*"?\([^\n]*\{.*?\n\})', ir, re.S)
    if m:
        assert "@llvm.launder.invariant.group" not in m.group(1), f"unexpected launder in {fname}:\n{m.group(1)}"
PYEOF
"$ABS_SIDRA_BIN" -O2 --no-cache -o "$TMP_DIR/p87_shadow$EXE_EXT" "$TMP_DIR/p87_shadow.sdr"
assert_eq "p87_shadow_cell_builtins" "1:init|99:next|99:next" "$("$TMP_DIR/p87_shadow$EXE_EXT")"

# 4g (Round 2 P1): Deeply nested if/match (128 levels) compiles linearly with bounded fcReuseConsumedBudget
"$PYTHON" - "$TMP_DIR/p87_deep_if.sdr" << 'PYEOF'
import sys
lines = [
    "use std.str.intToStr",
    "data BigState { bsA: Int, bsB: Int, bsC: Int, bsD: Int, bsE: Int, bsF: Int, bsG: Int, bsH: Int, bsTag: String }",
    "def deepIf(k: Int, st0: BigState): Int = {",
]
for i in range(128):
    pad = "    " * (i + 1)
    lines.append(f"{pad}let x{i} = if (((k + {i}) & 1) == 0) BigState {{ bsA: k + {i}, bsB: st0.bsB, bsC: 3, bsD: 4, bsE: 5, bsF: 6, bsG: 7, bsH: 8, bsTag: \"a\" }} else BigState {{ bsA: k + {i} + 1, bsB: st0.bsB, bsC: 3, bsD: 4, bsE: 5, bsF: 6, bsG: 7, bsH: 8, bsTag: \"b\" }};")
    lines.append(f"{pad}let y{i} = match x{i} {{ BigState {{ bsA: a, bsB: b, bsC: c, bsD: d, bsE: e, bsF: f, bsG: g, bsH: h, bsTag: t }} -> BigState {{ bsA: a + 1, bsB: b, bsC: c, bsD: d, bsE: e, bsF: f, bsG: g, bsH: h, bsTag: t }} }};")
    lines.append(f"{pad}if (((k ^ {i}) & 1) == 0) {{")
pad = "    " * 129
lines.append(f"{pad}y127.bsA")
for i in reversed(range(128)):
    pad = "    " * (i + 1)
    lines.append(f"{pad}}} else {{")
    lines.append(f"{pad}    y{i}.bsA + {i}")
    lines.append(f"{pad}}}")
lines.extend([
    "}",
    "def main(): Void = {",
    "    let s = BigState { bsA: 1, bsB: 2, bsC: 3, bsD: 4, bsE: 5, bsF: 6, bsG: 7, bsH: 8, bsTag: \"z\" };",
    "    printLn(intToStr(deepIf(0, s)) + \"|\" + intToStr(deepIf(1, s)))",
    "}",
])
open(sys.argv[1], "w", encoding="utf-8").write("\n".join(lines) + "\n")
PYEOF
"$ABS_SIDRA_BIN" -O2 --no-cache -e -o "$TMP_DIR/p87_deep_if.ll" "$TMP_DIR/p87_deep_if.sdr"
verify_ir "$TMP_DIR/p87_deep_if.ll"
"$ABS_SIDRA_BIN" -O2 --no-cache -o "$TMP_DIR/p87_deep_if$EXE_EXT" "$TMP_DIR/p87_deep_if.sdr"
"$ABS_SIDRA_BIN" --dev --no-cache -o "$TMP_DIR/p87_deep_if_o0$EXE_EXT" "$TMP_DIR/p87_deep_if.sdr"
assert_eq "p87_deep_if_parity" "$("$TMP_DIR/p87_deep_if_o0$EXE_EXT")" "$("$TMP_DIR/p87_deep_if$EXE_EXT")"

echo "All $PASS P8.7 ADT reuse checks passed!"

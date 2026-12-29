#!/bin/sh
# Wave P3 Perceus Interprocedural Borrow Inference, Multi-Branch Drop Factoring,
# Immortal Elision, Borrowed Container Reads, joinrec FBIP Reuse & CGU Cache Regressions.
set -eu

SIDRA_TEST_PREFIX="sidra_rc_w3_borrow_fbip"
. "$(dirname "$0")/lib_test.sh"

# 1. Precision borrow inference: multi-arm context-passing function stays Borrowed even when
#    one arm captures ctx in a heap closure, while pure all-paths consumers take Owned params.
#    Also verifies declaration/field order independence and 0 retained bytes after trim().
cat > "$TMP_DIR/borrow_precision_a.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use sys.rc.{liveBytes, trim}

data Ctx {
    cTag: String,
    cBias: Int,
}

data Expr {
    EInt(Int),
    EAdd(Expr, Expr),
    ELen(String),
    EMakeThunk(Int),
    ESeq(Expr, Expr),
}

data PairBox {
    Pb(String, String),
}

def wrapPair(a: String, b: String): PairBox = Pb(a, b)

def evalCtx(ctx: Ctx, e: Expr, thunks: Cell (Option (Int -> Int))): Int = match e {
    EInt(n) -> n + ctx.cBias + strLen(ctx.cTag),
    EAdd(l, r) -> evalCtx(ctx, l, thunks) + evalCtx(ctx, r, thunks),
    ELen(s) -> strLen(s) + strLen(ctx.cTag),
    EMakeThunk(k) -> {
        thunks <- Some((x: Int) -> x + k + ctx.cBias + strLen(ctx.cTag));
        k
    },
    ESeq(a, b) -> {
        let _ = evalCtx(ctx, a, thunks);
        evalCtx(ctx, b, thunks)
    },
}

def main(): Void = {
    trim();
    let b0 = liveBytes();
    let acc = for (acc = 0, i = 0) {
        if (i < 500) {
            let n = i;
            let ctx = Ctx { cTag: "ctx-" + intToStr(n), cBias: n % 7 };
            let th: Cell (Option (Int -> Int)) = cell None;
            let tree = ESeq(EAdd(EInt(1), ELen("abc-" + intToStr(n))), EMakeThunk(n % 11));
            let v1 = evalCtx(ctx, tree, th);
            let v2 = match @th {
                Some(f) -> f(3),
                None -> 0,
            };
            let p = wrapPair("a-" + intToStr(n), "b-" + intToStr(n));
            let v3 = match p { Pb(x, y) -> strLen(x) + strLen(y) };
            let acc = acc + v1 + v2 + v3;
            continue(acc, n + 1)
        } else acc
    };
    trim();
    let b1 = liveBytes();
    printLn(intToStr(acc) + ":" + intToStr(b1 - b0))
}
EOF

# Swapped declaration and field order variant
cat > "$TMP_DIR/borrow_precision_b.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use sys.rc.{liveBytes, trim}

data Ctx {
    cBias: Int,
    cTag: String,
}

data Expr {
    ESeq(Expr, Expr),
    EMakeThunk(Int),
    ELen(String),
    EAdd(Expr, Expr),
    EInt(Int),
}

data PairBox {
    Pb(String, String),
}

def evalCtx(ctx: Ctx, e: Expr, thunks: Cell (Option (Int -> Int))): Int = match e {
    EInt(n) -> n + ctx.cBias + strLen(ctx.cTag),
    EAdd(l, r) -> evalCtx(ctx, l, thunks) + evalCtx(ctx, r, thunks),
    ELen(s) -> strLen(s) + strLen(ctx.cTag),
    EMakeThunk(k) -> {
        thunks <- Some((x: Int) -> x + k + ctx.cBias + strLen(ctx.cTag));
        k
    },
    ESeq(a, b) -> {
        let _ = evalCtx(ctx, a, thunks);
        evalCtx(ctx, b, thunks)
    },
}

def wrapPair(a: String, b: String): PairBox = Pb(a, b)

def main(): Void = {
    trim();
    let b0 = liveBytes();
    let acc = for (acc = 0, i = 0) {
        if (i < 500) {
            let n = i;
            let ctx = Ctx { cBias: n % 7, cTag: "ctx-" + intToStr(n) };
            let th: Cell (Option (Int -> Int)) = cell None;
            let tree = ESeq(EAdd(EInt(1), ELen("abc-" + intToStr(n))), EMakeThunk(n % 11));
            let v1 = evalCtx(ctx, tree, th);
            let v2 = match @th {
                Some(f) -> f(3),
                None -> 0,
            };
            let p = wrapPair("a-" + intToStr(n), "b-" + intToStr(n));
            let v3 = match p { Pb(x, y) -> strLen(x) + strLen(y) };
            let acc = acc + v1 + v2 + v3;
            continue(acc, n + 1)
        } else acc
    };
    trim();
    let b1 = liveBytes();
    printLn(intToStr(acc) + ":" + intToStr(b1 - b0))
}
EOF

"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/borrow_a$EXE_EXT" "$TMP_DIR/borrow_precision_a.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/borrow_b$EXE_EXT" "$TMP_DIR/borrow_precision_b.sdr"
"$SIDRA_BIN" --no-project --no-cache -e "$TMP_DIR/borrow_precision_a.sdr" -o "$TMP_DIR/borrow_a.ll"
OUT_A=$("$TMP_DIR/borrow_a$EXE_EXT")
OUT_B=$("$TMP_DIR/borrow_b$EXE_EXT")
if [ "$OUT_A" != "$OUT_B" ]; then
    echo "FAIL [w3_order_indep]: outputs differ: $OUT_A vs $OUT_B"
    exit 1
fi
case "$OUT_A" in
    *:0) ;;
    *) echo "FAIL [w3_borrow_precision]: expected 0 retained bytes, got $OUT_A"; exit 1 ;;
esac

# Verify evalCtx does not drop its borrowed ctx parameter (%a0 / %arg0)
"$PYTHON" - "$TMP_DIR/borrow_a.ll" << 'PY'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
m = re.search(r'^define\s+[^@]*@"?[^"( ]*evalCtx[^"( ]*"?\([^)]*.*?\n\}', ir, re.M | re.S)
assert m, "evalCtx definition not found in IR"
body = m.group(0)
# Find drop helper symbols (functions decrementing i32 at ptr - 8)
drops = set()
for blk in re.split(r'\ndefine\s+', ir)[1:]:
    fm = re.match(r'[^@]*@"?([^"( ]+)"?\(', blk)
    if fm and 'i64 -8' in blk and 'icmp eq i32' in blk and ('rc_free' in blk or 'rc_drop' in blk or 'call ' in blk):
        drops.add(fm.group(1))
first = body.splitlines()[0]
p0 = re.findall(r'%(?:a0|arg0)\b', first)
assert p0, f"param 0 not found in header: {first}"
p0_name = p0[0]
for ln in body.splitlines()[1:]:
    cm = re.search(r'call\s+(?:fastcc\s+|tail\s+)?void\s+@"?([^"( ]+)"?\(([^)]*)\)', ln)
    if cm and cm.group(1) in drops and re.search(r'(?:^|[\s,])' + p0_name + r'(?:$|[\s,])', cm.group(2)):
        raise AssertionError(f"evalCtx unexpectedly dropped borrowed ctx param {p0_name}: {ln}")
PY

# 2. Genuine joinrec FBIP in-place reuse: local Cell loop forces Core `joinrec` with
#    `let xs = __tr_lp_xs_0; ... match xs`; verify `revLoop` IR contains reset + reuse_take
#    AND `threadAllocCount()` delta for 2000-node reversal is strictly 0!
cat > "$TMP_DIR/joinrec_fbip.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{liveBytes, trim, threadAllocCount}

data IntList {
    INil,
    ICons(Int, IntList),
}

def buildList(n: Int, acc: IntList): IntList =
    if (n <= 0) acc else buildList(n - 1, ICons(n, acc))

def revLoop(xs: IntList, acc: IntList): IntList = {
    let c = for (c = 0) { if (c < 1) continue(c + 1) else c };
    match xs {
        INil -> acc,
        ICons(h, t) -> revLoop(t, ICons(h + c - 1, acc)),
    }
}

def sumList(xs: IntList, acc: Int): Int = match xs {
    INil -> acc,
    ICons(h, t) -> sumList(t, acc + h),
}

def main(): Void = {
    trim();
    let b0 = liveBytes();
    let xs = buildList(2000, INil);
    let before = threadAllocCount();
    let rev1 = revLoop(xs, INil);
    let used = threadAllocCount() - before;
    let rev2 = revLoop(rev1, INil);
    let s = sumList(rev2, 0);
    // Also exercise shared path (xs2 remains live across revLoop)
    let xs2 = buildList(200, INil);
    let rShared = revLoop(xs2, INil);
    let s2 = sumList(xs2, 0) + sumList(rShared, 0);
    trim();
    let b1 = liveBytes();
    printLn(intToStr(used) + "|" + intToStr(s + s2) + ":" + intToStr(b1 - b0))
}
EOF

"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/joinrec_fbip$EXE_EXT" "$TMP_DIR/joinrec_fbip.sdr"
"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/joinrec_fbip.sdr" -o "$TMP_DIR/joinrec_fbip.ll"
OUT_FBIP=$("$TMP_DIR/joinrec_fbip$EXE_EXT")
case "$OUT_FBIP" in
    "0|2041200:0") ;;
    *) echo "FAIL [w3_joinrec_fbip]: expected 0|2041200:0, got $OUT_FBIP"; exit 1 ;;
esac
"$PYTHON" - "$TMP_DIR/joinrec_fbip.ll" << 'PY'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
m = re.search(r'^define [^\n]*@"?[^"( ]*revLoop[^"( ]*"?\([^)]*.*?\n\}', ir, re.M | re.S)
assert m, "revLoop definition not found in joinrec_fbip.ll"
rev_ir = m.group(0)
assert "__sdr_rc_reuse_take" in rev_ir, f"expected FBIP __sdr_rc_reuse_take inside revLoop:\n{rev_ir}"
assert "__sdr_rc_reset_" in rev_ir, f"expected FBIP __sdr_rc_reset_ inside revLoop:\n{rev_ir}"
PY

# 3. Multi-branch drop factoring + mutual tail-call TCO preservation + immortal/container reads
#    + derived-alias mutation window soundness (cell write while alias lives must retain!).
cat > "$TMP_DIR/factor_immortal_reads.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use sys.rc.{liveBytes, trim}

data Tag8 {
    T0(String),
    T1(String),
    T2(String),
    T3(String),
    T4(String),
    T5(String),
    T6(String),
    T7(String),
    T8(Tag8),
}

data Holder {
    Hold(Cell String, String),
}

def gFlag: Cell Bool = cell true

def mutEven(n: Int, s: String): Int =
    if (n <= 0) strLen(s) else mutOdd(n - 1, s)

def mutOdd(n: Int, s: String): Int =
    if (n <= 0) strLen(s) + 1 else mutEven(n - 1, s)

def matchTag8(k: Int, extra: String): Int = {
    let ks = intToStr(k);
    let t =
        if (k == 0) T0("a-" + ks)
        else if (k == 1) T1("b-" + ks)
        else if (k == 2) T2("c-" + ks)
        else if (k == 3) T3("d-" + ks)
        else if (k == 4) T4("e-" + ks)
        else if (k == 5) T5("f-" + ks)
        else if (k == 6) T6("g-" + ks)
        else T7("h-" + ks);
    let ownedLocal = "own-" + ks + extra;
    let res = match t {
        T0(x) -> strLen(x) + strLen(ownedLocal),
        T1(x) -> strLen(x) + strLen(ownedLocal) + 1,
        T2(x) -> strLen(x) + strLen(ownedLocal) + 2,
        T3(x) -> strLen(x) + strLen(ownedLocal) + 3,
        T4(x) -> strLen(x) + strLen(ownedLocal) + 4,
        T5(x) -> strLen(x) + strLen(ownedLocal) + 5,
        T6(x) -> strLen(x) + strLen(ownedLocal) + 6,
        T7(x) -> strLen(x) + strLen(ownedLocal) + 7,
        T8(_) -> strLen(ownedLocal) + 8,
    };
    res
}

def testDerivedAliasCellWrite(n: Int): Int = {
    let c: Cell Holder = cell Hold(cell ("init-" + intToStr(n)), "payload-" + intToStr(n));
    let h = @c;
    let sub = match h { Hold(_, p) -> p };
    c <- Hold(cell "replaced", "other");
    strLen(sub)
}

def testImmArrayBorrow(n: Int): Int = {
    let ma = arrayNew(8, "");
    for (j = 0) {
        if (j < 8) {
            let idx = j;
            arraySet(ma, idx, "item-" + intToStr(n + idx));
            continue(idx + 1)
        }
    };
    let arr: ImmArray String = arrayFreeze(ma);
    let a = immArrayGet(arr, 3);
    let b = immArrayGet(arr, 7);
    let zeroCap = (x: Int) -> x + 1;
    let flagBonus = if (@gFlag) 1 else 0;
    strLen(a) + strLen(b) + zeroCap(n) + flagBonus
}

def main(): Void = {
    trim();
    let b0 = liveBytes();
    let total = for (total = 0, i = 0) {
        if (i < 200) {
            let k = i;
            let total = total + matchTag8(k % 8, "x") + testDerivedAliasCellWrite(k) + testImmArrayBorrow(k);
            continue(total, k + 1)
        } else total
    };
    let tcoRes = mutEven(80000, "deep-tco");
    trim();
    let b1 = liveBytes();
    printLn(intToStr(total + tcoRes) + ":" + intToStr(b1 - b0))
}
EOF

"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/factor_imm$EXE_EXT" "$TMP_DIR/factor_immortal_reads.sdr"
"$SIDRA_BIN" --no-project --no-cache -e "$TMP_DIR/factor_immortal_reads.sdr" -o "$TMP_DIR/factor_imm.ll"
OUT_FI=$("$TMP_DIR/factor_imm$EXE_EXT")
case "$OUT_FI" in
    *:0) ;;
    *) echo "FAIL [w3_factor_immortal]: expected 0 retained bytes, got $OUT_FI"; exit 1 ;;
esac

# Verify matchTag8 factored its owned drops (<= 3 drop calls across 8 arms instead of 16)
"$PYTHON" - "$TMP_DIR/factor_imm.ll" << 'PY'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
drops = set()
for blk in re.split(r'\ndefine\s+', ir)[1:]:
    fm = re.match(r'[^@]*@"?([^"( ]+)"?\(', blk)
    if fm and 'i64 -8' in blk and 'icmp eq i32' in blk and ('rc_free' in blk or 'rc_drop' in blk or 'call ' in blk):
        drops.add(fm.group(1))
m = re.search(r'^define\s+[^@]*@"?[^"( ]*matchTag8[^"( ]*"?\([^)]*.*?\n\}', ir, re.M | re.S)
assert m, "matchTag8 not found in IR"
drop_cnt = sum(1 for cm in re.finditer(r'call\s+(?:fastcc\s+|tail\s+)?void\s+@"?([^"( ]+)"?\(', m.group(0)) if cm.group(1) in drops)
assert drop_cnt <= 3, f"expected factored drops (<=3) in 8-arm matchTag8, got {drop_cnt}"
PY

# 4. ABI boundary soundness: genuine mixed 1-Owned + 1-Borrowed C ABI extern & CLI --export (0 leaks)
cat > "$TMP_DIR/abi_exports.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{liveBytes, trim}

def gSavedStr: Cell String = cell ""

extern "sdr_cexp_work" def cexpWork(n: Int): Int = {
    let s = "cexp-" + intToStr(n);
    strLen(s)
}

// `ownedS` is stored into global Cell (genuinely BmOwned), while `borrowedS` is read-only (genuinely BmBorrowed).
// The C trampoline must drop ONLY `borrowedS` (1 rc_drop), leaving `ownedS` to `cexpMixed`.
extern "sdr_cexp_mixed" def cexpMixed(ownedS: String, borrowedS: String): Int = {
    let n1 = strLen(ownedS);
    gSavedStr <- ownedS;
    n1 + strLen(borrowedS)
}

extern "sdr_cexp_clear" def cexpClear(): Void = {
    gSavedStr <- ""
}

pub def cliExpLen(s: String): Int = strLen(s)

extern "sdr_live_bytes" def getLiveBytes(): Int = {
    trim();
    liveBytes()
}
EOF

cat > "$TMP_DIR/abi_host.c" << 'EOF'
#include <stdint.h>
#include <stdio.h>
extern int64_t sdr_cexp_work(int64_t n);
extern int64_t sdr_cexp_mixed(const char *ownedS, const char *borrowedS);
extern void sdr_cexp_clear(void);
extern int64_t cliExpLen(const char *s, void *fvs);
extern int64_t sdr_live_bytes(void);

int main(void) {
    int64_t base = sdr_live_bytes();
    int64_t total = 0;
    for (int i = 0; i < 500; i++) {
        total += sdr_cexp_work(i);
        total += sdr_cexp_mixed("owned-from-c", "borrowed-from-c");
        total += cliExpLen("hello-cli-export", NULL);
    }
    sdr_cexp_clear();
    int64_t after = sdr_live_bytes();
    printf("%lld:%lld\n", (long long)total, (long long)(after - base));
    return (after - base == 0 && total > 20000) ? 0 : 1;
}
EOF

"$SIDRA_BIN" --no-project --no-cache --no-main --export cliExpLen -O2 -e "$TMP_DIR/abi_exports.sdr" -o "$TMP_DIR/abi_exports.ll"
"$PYTHON" - "$TMP_DIR/abi_exports.ll" << 'PY'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
m = re.search(r'^define [^\n]*@"?sdr_cexp_mixed"?\([^)]*.*?\n\}', ir, re.M | re.S)
assert m, "sdr_cexp_mixed trampoline not found in abi_exports.ll"
tramp = m.group(0)
drops = re.findall(r'call void @(?:__sdr_rc_drop\w*|rc_drop)\(ptr ([^)]+)\)', tramp)
assert len(drops) == 1, f"expected trampoline sdr_cexp_mixed to drop ONLY borrowedS (1 drop), got {len(drops)}:\n{tramp}"
PY
"$SIDRA_BIN" build --no-project --no-cache --no-main --export cliExpLen --compile-only --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/abi_exports.o" "$TMP_DIR/abi_exports.sdr"
"$CC" -O2 "$TMP_DIR/abi_host.c" "$TMP_DIR/abi_exports.o" "$SIDRA_RUNTIME" -o "$TMP_DIR/abi_host$EXE_EXT"
OUT_ABI=$("$TMP_DIR/abi_host$EXE_EXT")
case "$OUT_ABI" in
    *:0) ;;
    *) echo "FAIL [w3_abi_exports]: expected 0 retained bytes, got $OUT_ABI"; exit 1 ;;
esac

# 5. Genuine multi-CGU (3-module) hot vs cold CGU pre-cache invalidation when callee param flips Borrow -> Owned!
W3_PROJ="$TMP_DIR/w3_borrow_cgu_cache"
mkdir -p "$W3_PROJ/src"
cat > "$W3_PROJ/sidra.toml" << 'EOF'
name = "w3cache"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$W3_PROJ/src/driver.sdr" << 'EOF'
use helper.processStr
use std.str.intToStr

pub def go(i: Int, acc: Int): Int =
    if (i <= 0) acc
    else {
        let s = "q-" + intToStr(i);
        let c = cell "";
        let z = processStr(i % 3, c, s);
        go(i - 1, acc + z + strLen(s) + strLen(@c))
    }
EOF
cat > "$W3_PROJ/src/main.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{liveBytes, trim}
use driver.go

def main(): Void = {
    trim();
    let b0 = liveBytes();
    let n = go(500, 0);
    trim();
    let b1 = liveBytes();
    printLn(intToStr(n) + ":" + intToStr(b1 - b0))
}
EOF

for J in 1 4; do
    rm -rf "$W3_PROJ/.sidra-cache" "$W3_PROJ/out_v1$EXE_EXT" "$W3_PROJ/out_v2_hot$EXE_EXT" "$W3_PROJ/out_v2_cold$EXE_EXT"
    # Phase A: `processStr` borrows `s` (writes constant to `c`, only reads `s`)
    cat > "$W3_PROJ/src/helper.sdr" << 'EOF'
pub def processStr(n: Int, c: Cell String, s: String): Int =
    if (n <= 0) { c <- "const"; strLen(s) } else processStr(n - 1, c, "fresh")
EOF
    STAT_V1_COLD=$(cd "$W3_PROJ" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$W3_PROJ/.sidra-cache" SIDRA_JOBS="$J" "$SIDRA_BIN" build --report-effects --runtime "$SIDRA_RUNTIME" -O2 -o "$W3_PROJ/out_v1$EXE_EXT" 2>&1)
    STAT_V1_HOT=$(cd "$W3_PROJ" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$W3_PROJ/.sidra-cache" SIDRA_JOBS="$J" "$SIDRA_BIN" build --report-effects --runtime "$SIDRA_RUNTIME" -O2 -o "$W3_PROJ/out_v1$EXE_EXT" 2>&1)
    OUT_V1=$("$W3_PROJ/out_v1$EXE_EXT")
    case "$OUT_V1" in
        *:0) ;;
        *) echo "FAIL [w3_cgu_v1 J=$J]: expected 0 retained bytes, got $OUT_V1"; exit 1 ;;
    esac
    (cd "$W3_PROJ" && SIDRA_JOBS="$J" "$SIDRA_BIN" build --no-cache -e -o "$W3_PROJ/v1_j$J.ll")

    # Phase B: Modify ONLY `helper.sdr` so `processStr` promotes `s` from Borrowed to Owned
    # (stores `s` into `c`; non-boot caller `driver.go` still reads `s` afterward -> must dup `s`!).
    cat > "$W3_PROJ/src/helper.sdr" << 'EOF'
pub def processStr(n: Int, c: Cell String, s: String): Int =
    if (n <= 0) { let sz = strLen(s); c <- s; sz } else processStr(n - 1, c, "fresh")
EOF
    STAT_V2_FLIP=$(cd "$W3_PROJ" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$W3_PROJ/.sidra-cache" SIDRA_JOBS="$J" "$SIDRA_BIN" build --report-effects --runtime "$SIDRA_RUNTIME" -O2 -o "$W3_PROJ/out_v2_hot$EXE_EXT" 2>&1)
    STAT_V2_HOT=$(cd "$W3_PROJ" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$W3_PROJ/.sidra-cache" SIDRA_JOBS="$J" "$SIDRA_BIN" build --report-effects --runtime "$SIDRA_RUNTIME" -O2 -o "$W3_PROJ/out_v2_hot$EXE_EXT" 2>&1)
    (cd "$W3_PROJ" && SIDRA_JOBS="$J" "$SIDRA_BIN" build --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$W3_PROJ/out_v2_cold$EXE_EXT")
    (cd "$W3_PROJ" && SIDRA_JOBS="$J" "$SIDRA_BIN" build --no-cache -e -o "$W3_PROJ/v2_j$J.ll")
    OUT_V2_HOT=$("$W3_PROJ/out_v2_hot$EXE_EXT")
    OUT_V2_COLD=$("$W3_PROJ/out_v2_cold$EXE_EXT")
    if [ "$OUT_V2_HOT" != "$OUT_V2_COLD" ]; then
        echo "FAIL [w3_cgu_v2 J=$J]: hot vs cold mismatch: $OUT_V2_HOT vs $OUT_V2_COLD"
        exit 1
    fi
    if [ "$OUT_V1" = "$OUT_V2_HOT" ]; then
        echo "FAIL [w3_cgu_v2 J=$J]: expected distinct v1 vs v2 outputs, got $OUT_V1"
        exit 1
    fi
    case "$OUT_V2_HOT" in
        *:0) ;;
        *) echo "FAIL [w3_cgu_v2 J=$J]: expected 0 retained bytes, got $OUT_V2_HOT"; exit 1 ;;
    esac
    # Verify genuine multi-CGU (cgu_total > 1), cache pre-hits on repeat builds, and miss on Borrow->Owned flip
    "$PYTHON" - "$STAT_V1_COLD" "$STAT_V1_HOT" "$STAT_V2_FLIP" "$STAT_V2_HOT" "$W3_PROJ/v1_j$J.ll" "$W3_PROJ/v2_j$J.ll" << 'PY'
import re, sys
s_v1c, s_v1h, s_v2f, s_v2h, ll1, ll2 = sys.argv[1:7]
def parse_stat(s):
    d = {}
    for k, v in re.findall(r'(cgu_total|cgu_pre_hit|cgu_hit|cgu_miss)=(\d+)', s):
        d[k] = int(v)
    return d
p1c, p1h, p2f, p2h = parse_stat(s_v1c), parse_stat(s_v1h), parse_stat(s_v2f), parse_stat(s_v2h)
assert p1c.get("cgu_total", 0) >= 3, f"expected multi-CGU (>=3), got {p1c} ({s_v1c})"
assert p1h.get("cgu_pre_hit", 0) >= 1, f"expected v1 hot pre-cache hits, got {p1h} ({s_v1h})"
assert p2f.get("cgu_miss", 0) >= 2, f"expected >=2 CGU misses on Borrow->Owned signature flip, got {p2f} ({s_v2f})"
assert p2h.get("cgu_pre_hit", 0) >= 1, f"expected v2 hot pre-cache hits, got {p2h} ({s_v2h})"
# Verify non-boot caller `driver.go` gained caller-side dup when `processStr` flipped Borrow->Owned
def count_dups_in_go(path):
    ir = open(path, encoding="utf-8").read()
    m = re.search(r'^define [^\n]*@"?[^"( ]*driver\.go"?\([^)]*.*?\n\}', ir, re.M | re.S)
    assert m, f"driver.go not found in {path}"
    return len(re.findall(r'call void @(?:__sdr_rc_dup\w*|rc_dup)\(', m.group(0)))
d1, d2 = count_dups_in_go(ll1), count_dups_in_go(ll2)
assert d2 > d1, f"expected driver.go caller dup count to increase on Borrow->Owned flip: v1={d1}, v2={d2}"
PY
done

# 6. Deep diamond DAG + mutual recursion + shadowing stability
cat > "$TMP_DIR/dag_nonreg_shadow.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{liveBytes, trim}

data DagNode {
    DLeaf(String),
    DPair(DagNode, DagNode),
}

def dagLeftDepth(d: DagNode): Int = match d {
    DLeaf(s) -> strLen(s),
    DPair(l, _) -> 1 + dagLeftDepth(l),
}

def shadowCheck(x: String): Int = {
    let y = x;
    let x = "shadow-" + y;
    let res = match x {
        x -> strLen(x) + strLen(y),
    };
    res
}

def main(): Void = {
    trim();
    let b0 = liveBytes();
    let d0 = DLeaf("root-" + intToStr(42));
    let d1 = DPair(d0, d0);
    let d2 = DPair(d1, d1);
    let d3 = DPair(d2, d2);
    let d4 = DPair(d3, d3);
    let d5 = DPair(d4, d4);
    let d6 = DPair(d5, d5);
    let d7 = DPair(d6, d6);
    let d8 = DPair(d7, d7);
    let d9 = DPair(d8, d8);
    let d10 = DPair(d9, d9);
    let d11 = DPair(d10, d10);
    let d12 = DPair(d11, d11);
    let ans = dagLeftDepth(d12) + shadowCheck("hello-" + intToStr(99));
    trim();
    let b1 = liveBytes();
    printLn(intToStr(ans) + ":" + intToStr(b1 - b0))
}
EOF

"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/dag_nonreg$EXE_EXT" "$TMP_DIR/dag_nonreg_shadow.sdr"
OUT_DAG=$("$TMP_DIR/dag_nonreg$EXE_EXT")
case "$OUT_DAG" in
    *:0) ;;
    *) echo "FAIL [w3_dag_nonreg]: expected 0 retained bytes, got $OUT_DAG"; exit 1 ;;
esac

# 7. P1-1 regression: shadowed pattern binder matching scrutinee name must keep single-plan
#    exclusive ownership (alpha-equivalent IR with renamed binder, reset + reuse_take, 0 post-match drop)
cat > "$TMP_DIR/p1_1_factor.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{trim, liveBytes}

data Chain { End, Step(Int, Chain) }

def mk(n: Int, acc: Chain): Chain =
    if (n <= 0) acc else mk(n - 1, Step(n, acc))

def sum(xs: Chain, acc: Int): Int = match xs {
    End -> acc,
    Step(h, t) -> sum(t, acc + h),
}

def main(): Void = {
    trim();
    let b0 = liveBytes();
    let xs = mk(4, End);
    let out = match xs { End -> End, Step(h, xs) -> Step(h + 1, xs) };
    let res = sum(out, 0);
    trim();
    let b1 = liveBytes();
    printLn(intToStr(res) + ":" + intToStr(b1 - b0))
}
EOF

cat > "$TMP_DIR/p1_1_alpha.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{trim, liveBytes}

data Chain { End, Step(Int, Chain) }

def mk(n: Int, acc: Chain): Chain =
    if (n <= 0) acc else mk(n - 1, Step(n, acc))

def sum(xs: Chain, acc: Int): Int = match xs {
    End -> acc,
    Step(h, t) -> sum(t, acc + h),
}

def main(): Void = {
    trim();
    let b0 = liveBytes();
    let xs = mk(4, End);
    let out = match xs { End -> End, Step(h, rest) -> Step(h + 1, rest) };
    let res = sum(out, 0);
    trim();
    let b1 = liveBytes();
    printLn(intToStr(res) + ":" + intToStr(b1 - b0))
}
EOF

"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/p1_1_factor.sdr" -o "$TMP_DIR/p1_1_factor.ll"
"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/p1_1_alpha.sdr" -o "$TMP_DIR/p1_1_alpha.ll"
diff -u "$TMP_DIR/p1_1_factor.ll" "$TMP_DIR/p1_1_alpha.ll"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_1_factor$EXE_EXT" "$TMP_DIR/p1_1_factor.sdr"
OUT_P1_1=$("$TMP_DIR/p1_1_factor$EXE_EXT")
if [ "$OUT_P1_1" != "11:0" ]; then
    echo "FAIL [w3_p1_1_factor]: expected 11:0, got $OUT_P1_1"
    exit 1
fi

# 8. P1-2 regression: self-recursive and mutually-recursive tail calls passing freshly
#    allocated Strings must preserve O(1)-stack tail calls and constant liveBytes at depth 20000
cat > "$TMP_DIR/p1_2_solo.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{liveBytes, trim}

def left(n: Int, s: String): String =
    if (n <= 0) { trim(); printLn(intToStr(liveBytes())); s }
    else left(n - 1, intToStr(n + strLen(s)))

def main(): Void = printLn(left(20000, "x"))
EOF

cat > "$TMP_DIR/p1_2_tail2.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{liveBytes, trim}

def left(n: Int, s: String): String =
    if (n <= 0) { trim(); printLn(intToStr(liveBytes())); s }
    else right(n - 1, intToStr(n + strLen(s)))

def right(n: Int, s: String): String =
    if (n <= 0) { trim(); printLn(intToStr(liveBytes())); s }
    else left(n - 1, intToStr(n + strLen(s) + 1))

def main(): Void = printLn(left(20000, "x"))
EOF

"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/p1_2_solo.sdr" -o "$TMP_DIR/p1_2_solo.ll"
"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/p1_2_tail2.sdr" -o "$TMP_DIR/p1_2_tail2.ll"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_2_solo$EXE_EXT" "$TMP_DIR/p1_2_solo.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p1_2_tail2$EXE_EXT" "$TMP_DIR/p1_2_tail2.sdr"
OUT_SOLO=$("$TMP_DIR/p1_2_solo$EXE_EXT")
OUT_TAIL2=$("$TMP_DIR/p1_2_tail2$EXE_EXT")
"$PYTHON" - "$OUT_SOLO" "$OUT_TAIL2" "$TMP_DIR/p1_2_solo.ll" "$TMP_DIR/p1_2_tail2.ll" << 'PY'
import re, sys
out_s, out_t, ll_s, ll_t = sys.argv[1:5]
ls = out_s.strip().splitlines()
lt = out_t.strip().splitlines()
assert len(ls) == 2 and int(ls[0]) <= 64 and ls[1] == "2", f"solo depth-20000 liveBytes regression: {ls}"
assert len(lt) == 2 and int(lt[0]) <= 64 and lt[1] == "3", f"tail2 depth-20000 liveBytes regression: {lt}"
for label, path, fn in [("solo", ll_s, "left"), ("tail2", ll_t, "left"), ("tail2", ll_t, "right")]:
    ir = open(path, encoding="utf-8").read()
    m = re.search(rf'^define [^\n]*@"?__sdr_fn_(?:\$root\.)?{fn}"?\([^)]*.*?\n\}}', ir, re.M | re.S)
    assert m, f"{fn} missing in {label}"
    assert "tail call fastcc ptr @__sdr_fn_" in m.group(0), f"missing tail call in {label}:{fn}:\n{m.group(0)}"
PY

# 9. P2-4 regression: wide 65-parameter function mixing Owned (slots 0, 61, 62, 64) and
#    Borrowed slots (exercising the 0..61 bitmask boundary) + nested recursive joinrec loops
"$PYTHON" - "$TMP_DIR/p2_4_wide_nested.sdr" << 'PY'
import sys
params = ", ".join(f"p{i}: String" for i in range(65))
body_sum = " + ".join(f"strLen(p{i})" for i in range(65))
args = ", ".join(f'"s" + intToStr({i})' for i in range(65))
expected_sum = sum(len(f"s{i}") for i in range(65))
expected_kept = len("s0") + len("s61") + len("s62") + len("s64")
# nestedJoin3(4, 3, 2, "abc"): 4 * 3 * 2 * 3 = 72
expected_total = expected_sum + expected_kept + 72
src = f"""use std.str.intToStr
use sys.rc.{{liveBytes, trim}}

data Keep4 {{ Keep4(String, String, String, String) }}

def wide65({params}): (Int, Keep4) = ({body_sum}, Keep4(p0, p61, p62, p64))

def keep4Len(k: Keep4): Int = match k {{
    Keep4(a, b, c, d) -> strLen(a) + strLen(b) + strLen(c) + strLen(d),
}}

def innerLoop(k: Int, s: String, acc: Int): Int = {{
    for (c = 0) {{ if (c < 1) continue(c + 1) }};
    if (k <= 0) acc else innerLoop(k - 1, s, acc + strLen(s))
}}

def midLoop(j: Int, k: Int, s: String, acc: Int): Int = {{
    for (c = 0) {{ if (c < 1) continue(c + 1) }};
    if (j <= 0) acc else midLoop(j - 1, k, s, innerLoop(k, s, acc))
}}

def outerLoop(i: Int, j: Int, k: Int, s: String, acc: Int): Int = {{
    for (c = 0) {{ if (c < 1) continue(c + 1) }};
    if (i <= 0) acc else outerLoop(i - 1, j, k, s, midLoop(j, k, s, acc))
}}

def main(): Void = {{
    trim();
    let b0 = liveBytes();
    let (r1, kept) = wide65({args});
    let r2 = keep4Len(kept);
    let r3 = outerLoop(4, 3, 2, "abc", 0);
    trim();
    let b1 = liveBytes();
    printLn(intToStr(r1 + r2 + r3) + ":" + intToStr(b1 - b0))
}}
"""
open(sys.argv[1], "w", encoding="utf-8").write(src)
open(sys.argv[1] + ".exp", "w", encoding="utf-8").write(f"{expected_total}:0")
PY
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/p2_4_wide$EXE_EXT" "$TMP_DIR/p2_4_wide_nested.sdr"
OUT_WIDE=$("$TMP_DIR/p2_4_wide$EXE_EXT")
EXP_WIDE=$(cat "$TMP_DIR/p2_4_wide_nested.sdr.exp")
if [ "$OUT_WIDE" != "$EXP_WIDE" ]; then
    echo "FAIL [w3_p2_4_wide_nested]: expected $EXP_WIDE, got $OUT_WIDE"
    exit 1
fi

# 10. R2 P1-A regression: joinrec cross-slot projection from a reused/owned loop slot
#     (`Step(h, t) -> step(t, h, Step(..., acc))`) on unique, shared, and shadowed-binder inputs.
cat > "$TMP_DIR/r2_p1a_cross.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{liveBytes, trim}

data Chain { End, Step(String, Chain) }

def mk(n: Int, acc: Chain): Chain =
    if (n <= 0) acc else mk(n - 1, Step(intToStr(n), acc))

def step(xs: Chain, prev: String, acc: Chain): Chain = {
    let c = for (c = 0) { if (c < 1) continue(c + 1) else c };
    match xs {
        End -> acc,
        Step(h, t) -> step(t, h, Step(intToStr(strLen(prev) + c), acc)),
    }
}

def stepShadow(xs: Chain, prev: String, acc: Chain): Chain = {
    let c = for (c = 0) { if (c < 1) continue(c + 1) else c };
    match xs {
        End -> acc,
        Step(h, xs) -> stepShadow(xs, h, Step(intToStr(strLen(prev) + c), acc)),
    }
}

def stepShadowPrev(xs: Chain, prev: String, acc: Chain): Chain = {
    let c = for (c = 0) { if (c < 1) continue(c + 1) else c };
    match xs {
        End -> acc,
        Step(prev, t) -> stepShadowPrev(t, prev, Step(intToStr(strLen(prev) + c), acc)),
    }
}

def sum(xs: Chain, n: Int): Int = match xs {
    End -> n,
    Step(h, t) -> sum(t, n + strLen(h)),
}

def main(): Void = {
    trim();
    let b0 = liveBytes();
    let u = mk(20, End);
    let r1 = sum(step(u, "start", End), 0);
    let sh = mk(20, End);
    let r2 = sum(step(sh, "start", End), 0);
    let r3 = sum(sh, 0);
    let u2 = mk(20, End);
    let r4 = sum(stepShadow(u2, "start", End), 0);
    let u3 = mk(20, End);
    let r5 = sum(stepShadowPrev(u3, "start", End), 0);
    trim();
    let b1 = liveBytes();
    printLn(intToStr(r1) + "," + intToStr(r2) + "," + intToStr(r3) + "," + intToStr(r4) + "," + intToStr(r5) + ":" + intToStr(b1 - b0))
}
EOF
"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/r2_p1a_cross.sdr" -o "$TMP_DIR/r2_p1a_cross.ll"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/r2_p1a_cross$EXE_EXT" "$TMP_DIR/r2_p1a_cross.sdr"
OUT_CROSS=$("$TMP_DIR/r2_p1a_cross$EXE_EXT")
if [ "$OUT_CROSS" != "20,20,31,20,20:0" ]; then
    echo "FAIL [w3_r2_p1a_cross]: expected 20,20,31,20,20:0, got $OUT_CROSS"
    exit 1
fi
"$PYTHON" - "$TMP_DIR/r2_p1a_cross.ll" << 'PY'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
for fn, expect_reuse in [("step", True), ("stepShadow", False), ("stepShadowPrev", True)]:
    m = re.search(rf'^define [^\n]*@"?__sdr_fn_(?:\$root\.)?{fn}"?\([^)]*.*?\n\}}', ir, re.M | re.S)
    assert m, f"{fn} missing in cross IR"
    body = m.group(0)
    if expect_reuse:
        assert "__sdr_rc_reset_" in body and "__sdr_rc_reuse_take" in body, f"{fn} lost FBIP reuse:\n{body}"
    # Verify the back-edge value fed into `prev` phi is NOT dropped before jumping back
    phis = re.findall(r'(%[A-Za-z0-9_]+)\s*=\s*phi ptr \[%arg1,%entry\],\[(%[A-Za-z0-9_]+),%[^\]]+\]', body)
    assert phis, f"missing prev phi in {fn}:\n{body}"
    prev_phi, next_prev = phis[0]
    assert f"rc_drop_st(ptr {next_prev})" not in body and f"rc_drop_mt(ptr {next_prev})" not in body, (
        f"next-iteration prev value {next_prev} dropped before back-edge in {fn}:\n{body}"
    )
PY

# 11. R2 P1-B regression: tail-call projection from temporary ADT (`patshort` 2k & `pat2` 20k)
#     preserves O(1)-stack tail calls and constant liveBytes (24 B), while borrowed projection
#     from an invariant outer owner (`walkBox`) stays Borrowed with zero dup/drop + tail call.
cat > "$TMP_DIR/r2_p1b_pat2.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{liveBytes, trim}

data Box { Empty, Full(String, Box) }

def make(n: Int): Box = if (n < 0) make(0) else Full(intToStr(n), Empty)

def step(n: Int, s: String): String =
    if (n <= 0) { trim(); printLn(intToStr(liveBytes())); s }
    else match make(n + strLen(s)) {
        Empty -> "",
        Full(t, _) -> step(n - 1, t),
    }

def main(): Void = printLn(step(20000, "x"))
EOF

cat > "$TMP_DIR/r2_p1b_patshort.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{liveBytes, trim}

data Box { Empty, Full(String, Box) }

def make(n: Int): Box = if (n < 0) make(0) else Full(intToStr(n), Empty)

def step(n: Int, s: String): String =
    if (n <= 0) { trim(); printLn(intToStr(liveBytes())); s }
    else match make(n + strLen(s)) {
        Empty -> "",
        Full(t, _) -> step(n - 1, t),
    }

def main(): Void = printLn(step(2000, "x"))
EOF

cat > "$TMP_DIR/r2_p1b_outer_proj.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{liveBytes, trim}

data Box { Empty, Full(String, Box) }

def mk(n: Int, acc: Box): Box =
    if (n <= 0) acc else mk(n - 1, Full(intToStr(n), acc))

def walkBox(n: Int, b: Box, s: String): Int =
    if (n <= 0) strLen(s)
    else match b {
        Empty -> strLen(s),
        Full(t, rest) -> walkBox(n - 1, rest, t),
    }

def main(): Void = {
    trim();
    let b0 = liveBytes();
    let b = mk(100, Empty);
    let r = walkBox(100, b, "init");
    trim();
    let b1 = liveBytes();
    printLn(intToStr(r) + ":" + intToStr(b1 - b0))
}
EOF

"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/r2_p1b_pat2.sdr" -o "$TMP_DIR/r2_p1b_pat2.ll"
"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/r2_p1b_outer_proj.sdr" -o "$TMP_DIR/r2_p1b_outer_proj.ll"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/r2_p1b_pat2$EXE_EXT" "$TMP_DIR/r2_p1b_pat2.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/r2_p1b_patshort$EXE_EXT" "$TMP_DIR/r2_p1b_patshort.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/r2_p1b_outer_proj$EXE_EXT" "$TMP_DIR/r2_p1b_outer_proj.sdr"
OUT_PAT2=$("$TMP_DIR/r2_p1b_pat2$EXE_EXT")
OUT_PATSHORT=$("$TMP_DIR/r2_p1b_patshort$EXE_EXT")
OUT_OUTER=$("$TMP_DIR/r2_p1b_outer_proj$EXE_EXT")
"$PYTHON" - "$OUT_PAT2" "$OUT_PATSHORT" "$OUT_OUTER" "$TMP_DIR/r2_p1b_pat2.ll" "$TMP_DIR/r2_p1b_outer_proj.ll" << 'PY'
import re, sys
out_p2, out_ps, out_o, ll_p2, ll_o = sys.argv[1:6]
l2 = out_p2.strip().splitlines()
ls = out_ps.strip().splitlines()
assert len(l2) == 2 and int(l2[0]) <= 64 and l2[1] == "2", f"pat2 depth-20000 liveBytes regression: {l2}"
assert len(ls) == 2 and int(ls[0]) <= 64 and ls[1] == "2", f"patshort depth-2000 liveBytes regression: {ls}"
assert out_o.strip() == "3:0", f"outer_proj mismatch: {out_o}"
ir_p2 = open(ll_p2, encoding="utf-8").read()
m_p2 = re.search(r'^define [^\n]*@"?__sdr_fn_(?:\$root\.)?step"?\([^)]*.*?\n\}', ir_p2, re.M | re.S)
assert m_p2 and "tail call fastcc ptr @__sdr_fn_" in m_p2.group(0), f"pat2 step lost tail call:\n{m_p2.group(0) if m_p2 else ''}"
ir_o = open(ll_o, encoding="utf-8").read()
m_o = re.search(r'^define [^\n]*@"?__sdr_fn_(?:\$root\.)?walkBox"?\([^)]*.*?\n\}', ir_o, re.M | re.S)
assert m_o, "walkBox missing"
wb = m_o.group(0)
assert "tail call fastcc i64 @__sdr_fn_" in wb, f"walkBox lost tail call:\n{wb}"
assert "rc_dup" not in wb and "rc_drop" not in wb, f"walkBox over-promoted borrowed outer projection:\n{wb}"
PY

# 12. R3 P1 regression: materialized outer-origin cyclic tail arguments (impure-index
#     immArrayGet, conditional choice, multi-arm match let-binding) MUST preserve tail calls
#     with zero post-call drop, while pure-scalar-index immArrayGet keeps zero-dup/drop borrow.
cat > "$TMP_DIR/r3_p1_tco_mat.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{liveBytes, trim}

data Box { Empty, Full(String, Box) }

def step(n: Int, a: ImmArray String, s: String): String =
    if (n <= 0) s
    else step(n - 1, a, immArrayGet(a, (n + strLen(s)) % 2))

def stepBit(n: Int, a: ImmArray String, s: String): String =
    if (n <= 0) s
    else stepBit(n - 1, a, immArrayGet(a, (n + strLen(s)) & 1))

def stepIf(n: Int, a: Box, s: String): String =
    if (n <= 0) s
    else match a {
        Empty -> "",
        Full(t, _) -> stepIf(n - 1, a, if (strLen(s) > 2) t else s),
    }

def stepLet(n: Int, a: Box, s: String): String =
    if (n <= 0) s
    else {
        let p = match a { Empty -> "", Full(t, _) -> t };
        stepLet(n - strLen(s), a, p)
    }

def stepPureIdx(n: Int, a: ImmArray String, s: String): Int =
    if (n <= 0) strLen(s)
    else stepPureIdx(n - 1, a, immArrayGet(a, n & 1))

def main(): Void = {
    trim();
    let b0 = liveBytes();
    let v = intToStr(b0 + 100);
    let a = arrayFreeze(arrayNew(2, v));
    let box = Full(v, Empty);
    let r1 = step(20000, a, "abc");
    let r2 = stepBit(20000, a, "abc");
    let r3 = stepIf(20000, box, "abc");
    let r4 = stepLet(20000, box, "abc");
    let r5 = stepPureIdx(20000, a, "abc");
    let ok =
        (if (r1 == "100") 1 else 0)
        + (if (r2 == "100") 1 else 0)
        + (if (r3 == "100") 1 else 0)
        + (if (r4 == "100") 1 else 0);
    trim();
    let b1 = liveBytes();
    printLn(intToStr(ok) + "," + intToStr(r5) + ":" + intToStr(b1 - b0))
}
EOF
"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/r3_p1_tco_mat.sdr" -o "$TMP_DIR/r3_p1_tco_mat.ll"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/r3_p1_tco_mat$EXE_EXT" "$TMP_DIR/r3_p1_tco_mat.sdr"
OUT_R3=$("$TMP_DIR/r3_p1_tco_mat$EXE_EXT")
if [ "$OUT_R3" != "4,3:0" ]; then
    echo "FAIL [w3_r3_p1_tco_mat]: expected 4,3:0, got $OUT_R3"
    exit 1
fi
"$PYTHON" - "$TMP_DIR/r3_p1_tco_mat.ll" << 'PY'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
for fn in ["step", "stepBit", "stepIf", "stepLet", "stepPureIdx"]:
    sym = rf'@"?__sdr_fn_(?:\$root\.)?{fn}"?\('
    m = re.search(rf'^define [^\n]*{sym}.*?\n\}}', ir, re.M | re.S)
    assert m, f"missing {fn}"
    lines = m.group(0).splitlines()
    calls = [(idx, ln) for idx, ln in enumerate(lines) if re.search(rf'\bcall\b.*{sym}', ln)]
    assert calls, f"no recursive call in {fn}"
    for idx, ln in calls:
        assert "tail call " in ln, f"{fn} lost tail call: {ln}"
        # Verify no rc_drop appears after the recursive call in the same basic block
        for nxt in lines[idx + 1:]:
            s = nxt.strip()
            if s.endswith(":") or s.startswith("br ") or s.startswith("ret "):
                break
            assert "rc_drop" not in s, f"{fn} has post-call drop after recursive call: {s}"
    if fn == "stepPureIdx":
        assert "rc_dup" not in m.group(0) and "rc_drop" not in m.group(0), (
            f"stepPureIdx over-promoted pure-index immArrayGet:\n{m.group(0)}"
        )
PY

# 13. R4 P1 regression: non-recursive `TmJoin` (`boundary`) merging pure `immArrayGet`,
#     field projection, direct var, impure `immArrayGet`, owned-body join param, and
#     self-shadowing `let` before cyclic tail call must NEVER emit a post-call drop on
#     the merged argument.
cat > "$TMP_DIR/r4_p1_join_tco.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{liveBytes, trim}

data Box { x: String, y: Int }

def step(n: Int, a: ImmArray String, s: String): String =
    if (n <= 0) s
    else boundary done {
        let p = if ((n & 1) == 0) immArrayGet(a, 0) else if (strLen(s) == 0) { exit done "empty" } else immArrayGet(a, 1);
        step(n - 1, a, p)
    }

def stepField(n: Int, a: Box, s: String): String =
    if (n <= 0) s
    else boundary done {
        let p = if ((n & 1) == 0) a.x else if (strLen(s) == 0) { exit done "empty" } else "one";
        stepField(n - 1, a, p)
    }

def stepDirect(n: Int, a: String, s: String): String =
    if (n <= 0) s
    else boundary done {
        let p = if ((n & 1) == 0) a else if (strLen(s) == 0) { exit done "empty" } else "one";
        stepDirect(n - 1, a, p)
    }

def stepImpureJoin(n: Int, a: ImmArray String, s: String): String =
    if (n <= 0) s
    else boundary done {
        let p = if ((n & 1) == 0) immArrayGet(a, (n + strLen(s)) % 2) else if (strLen(s) == 0) { exit done "empty" } else "one";
        stepImpureJoin(n - 1, a, p)
    }

def stepUsedOwnedJoin(n: Int, a: String, s: String): String =
    if (n <= 0) s
    else boundary done {
        let p = if ((n & 1) == 0) a else if (strLen(s) == 0) { exit done "empty" } else "one";
        if (n == 1) p else stepUsedOwnedJoin(n - 1, a, p)
    }

def main(): Void = {
    trim();
    let b0 = liveBytes();
    let v = intToStr(b0 + 100);
    let a = arrayFreeze(arrayNew(2, v));
    let box = Box { x: v, y: 2 };
    let r1 = step(20000, a, "abc");
    let r2 = stepField(20000, box, "abc");
    let r3 = stepDirect(20000, v, "abc");
    let r4 = stepImpureJoin(20000, a, "abc");
    let r5 = stepUsedOwnedJoin(20000, v, "abc");
    let ok =
        (if (r1 == "100") 1 else 0)
        + (if (r2 == "one") 1 else 0)
        + (if (r3 == "one") 1 else 0)
        + (if (r4 == "one") 1 else 0)
        + (if (r5 == "one") 1 else 0);
    trim();
    let b1 = liveBytes();
    printLn(intToStr(ok) + ":" + intToStr(b1 - b0))
}
EOF
"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/r4_p1_join_tco.sdr" -o "$TMP_DIR/r4_p1_join_tco.ll"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/r4_p1_join_tco$EXE_EXT" "$TMP_DIR/r4_p1_join_tco.sdr"
OUT_R4=$("$TMP_DIR/r4_p1_join_tco$EXE_EXT")
if [ "$OUT_R4" != "5:0" ]; then
    echo "FAIL [w3_r4_p1_join_tco]: expected 5:0, got $OUT_R4"
    exit 1
fi
"$PYTHON" - "$TMP_DIR/r4_p1_join_tco.ll" << 'PY'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
for fn in ["step", "stepField", "stepDirect", "stepImpureJoin", "stepUsedOwnedJoin"]:
    sym = rf'@"?__sdr_fn_(?:\$root\.)?{fn}"?\('
    m = re.search(rf'^define [^\n]*{sym}.*?\n\}}', ir, re.M | re.S)
    assert m, f"missing {fn}"
    lines = m.group(0).splitlines()
    calls = [i for i, ln in enumerate(lines) if re.search(rf'\bcall\b.*{sym}', ln)]
    assert len(calls) == 1, f"{fn} expected 1 self call, got {calls}"
    i = calls[0]
    arg_m = re.search(r'ptr\s*(%[\w.]+)\)', lines[i])
    assert arg_m, f"{fn} missing last ptr arg: {lines[i]}"
    arg = arg_m.group(1)
    assert any(re.search(re.escape(arg) + r'\s*=\s*phi ptr', ln) for ln in lines), f"{fn} arg {arg} is not a join phi"
    for nxt in lines[i + 1:]:
        s = nxt.strip()
        if s.endswith(":") or s.startswith("br ") or s.startswith("ret "):
            break
        assert not ("rc_drop" in s and f"{arg})" in s), f"{fn} has post-call drop on join arg {arg}: {s}"
PY

# 14. R5 P1 & P2 regression:
#     (a) SCC caller fixed-point convergence (`small.sdr` + swapped declaration order `swap.sdr`):
#         when `finish` promotes its param to `BmOwned`, same-SCC caller `step` MUST re-evaluate
#         its non-recursive `TmJoin` release flag and promote `step`'s param so zero post-call drop
#         remains on the phi arg;
#     (b) Direct Core replay of `inferRcBorrows` + `runOriginAnalysis` + `rcCyclicEdgeStepMode`
#         confirming the final borrow table is a true fixed point (zero further promotion on replay);
#     (c) Self-shadowing `let` parity (`stepA/B`, `stepC/D`, `stepE`): zero extra `dup`/`drop`
#         when binding name matches root variable name.
cat > "$TMP_DIR/r5_p1_small.sdr" << 'EOF'
def step(n: Int, s: String): String =
    if (n <= 0) s
    else boundary done {
        let p = if ((n & 1) == 0) "abc"
                else if (strLen(s) == 0) { exit done "empty" } else "one";
        if (n <= strLen(s)) finish(n, p) else step(n - 1, p)
    }
def finish(n: Int, x: String): String =
    if (n < 0) step(10, "next") else if (n > 1) finish(n - 1, "done") else x
def main(): Void = printLn(step(20000, "abc"))
EOF

cat > "$TMP_DIR/r5_p1_swap.sdr" << 'EOF'
def finish(n: Int, x: String): String =
    if (n < 0) step(10, "next") else if (n > 1) finish(n - 1, "done") else x
def step(n: Int, s: String): String =
    if (n <= 0) s
    else boundary done {
        let p = if ((n & 1) == 0) "abc"
                else if (strLen(s) == 0) { exit done "empty" } else "one";
        if (n <= strLen(s)) finish(n, p) else step(n - 1, p)
    }
def main(): Void = printLn(step(20000, "abc"))
EOF

cat > "$TMP_DIR/r5_p2_shadow.sdr" << 'EOF'
use std.str.intToStr
use sys.rc.{liveBytes, trim}
data Box { x: String, y: Int }
def stepA(n: Int, a: ImmArray String, b: ImmArray String, s: String): Int =
    if (n <= 0) strLen(s)
    else { let a = immArrayGet(a, n & 1); stepA(n - 1, b, b, a) }
def stepB(n: Int, a: ImmArray String, b: ImmArray String, s: String): Int =
    if (n <= 0) strLen(s)
    else { let t = immArrayGet(a, n & 1); stepB(n - 1, b, b, t) }
def stepC(n: Int, a: Box, b: Box, s: String): Int =
    if (n <= 0) strLen(s)
    else { let a = a.x; stepC(n - 1, b, b, a) }
def stepD(n: Int, a: Box, b: Box, s: String): Int =
    if (n <= 0) strLen(s)
    else { let t = a.x; stepD(n - 1, b, b, t) }
def stepE(n: Int, a: String, s: String): Int =
    if (n <= 0) strLen(s)
    else { let a = a; stepE(n - 1, a, a) }
def main(): Void = {
    trim();
    let b0 = liveBytes();
    let v = intToStr(b0 + 100);
    let a = arrayFreeze(arrayNew(2, v));
    let b = Box { x: v, y: 3 };
    let r = stepA(20000, a, a, "") + stepB(20000, a, a, "")
        + stepC(20000, b, b, "") + stepD(20000, b, b, "") + stepE(20000, v, "");
    trim();
    let b1 = liveBytes();
    printLn(intToStr(r) + ":" + intToStr(b1 - b0))
}
EOF

"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/r5_p1_small.sdr" -o "$TMP_DIR/r5_p1_small.ll"
"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/r5_p1_swap.sdr" -o "$TMP_DIR/r5_p1_swap.ll"
"$SIDRA_BIN" --no-project --no-cache -O2 -e "$TMP_DIR/r5_p2_shadow.sdr" -o "$TMP_DIR/r5_p2_shadow.ll"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/r5_p1_small$EXE_EXT" "$TMP_DIR/r5_p1_small.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/r5_p1_swap$EXE_EXT" "$TMP_DIR/r5_p1_swap.sdr"
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" -O2 -o "$TMP_DIR/r5_p2_shadow$EXE_EXT" "$TMP_DIR/r5_p2_shadow.sdr"
OUT_R5_SMALL=$("$TMP_DIR/r5_p1_small$EXE_EXT" | tr -d '\r')
OUT_R5_SWAP=$("$TMP_DIR/r5_p1_swap$EXE_EXT" | tr -d '\r')
OUT_R5_SHAD=$("$TMP_DIR/r5_p2_shadow$EXE_EXT" | tr -d '\r')
if [ "$OUT_R5_SMALL" != "done" ] || [ "$OUT_R5_SWAP" != "done" ]; then
    echo "FAIL [w3_r5_p1_scc]: expected done/done, got $OUT_R5_SMALL/$OUT_R5_SWAP"
    exit 1
fi
if [ "$OUT_R5_SHAD" != "15:0" ]; then
    echo "FAIL [w3_r5_p2_shadow]: expected 15:0, got $OUT_R5_SHAD"
    exit 1
fi
"$PYTHON" - "$TMP_DIR/r5_p1_small.ll" "$TMP_DIR/r5_p1_swap.ll" "$TMP_DIR/r5_p2_shadow.ll" << 'PY'
import re, sys
for label, ll_p in [("small", sys.argv[1]), ("swap", sys.argv[2])]:
    ir = open(ll_p, encoding="utf-8").read()
    sym = r'@"?__sdr_fn_(?:\$root\.)?step"?\('
    m = re.search(rf'^define [^\n]*{sym}.*?\n\}}', ir, re.M | re.S)
    assert m, f"missing step in {label}"
    lines = m.group(0).splitlines()
    calls = [i for i, ln in enumerate(lines) if re.search(rf'\bcall\b.*{sym}', ln)]
    assert len(calls) == 1, f"{label}: expected 1 self call in step, got {calls}"
    i = calls[0]
    arg_m = re.search(r'ptr\s*(%[\w.]+)\)', lines[i])
    assert arg_m, f"{label}: missing ptr arg in {lines[i]}"
    arg = arg_m.group(1)
    for nxt in lines[i + 1:]:
        s = nxt.strip()
        if s.endswith(":") or s.startswith("br ") or s.startswith("ret "):
            break
        assert not ("rc_drop" in s and f"{arg})" in s), f"{label}: post-call drop on join arg {arg}: {s}"
sh_ir = open(sys.argv[3], encoding="utf-8").read()
for fn in ["stepA", "stepB", "stepC", "stepD", "stepE"]:
    sym = rf'@"?__sdr_fn_(?:\$root\.)?{fn}"?\('
    m = re.search(rf'^define [^\n]*{sym}.*?\n\}}', sh_ir, re.M | re.S)
    assert m, f"missing {fn}"
    body = m.group(0)
    assert "tail call " in body, f"{fn} lost tail call:\n{body}"
    assert "rc_dup" not in body and "rc_drop" not in body, f"{fn} emitted extra RC ops:\n{body}"
PY

# Direct Core fixed-point replay test on `inferRcBorrows` (verifying zero further promotion on replay)
cat > "$TMP_DIR/r5_fixpoint_replay.sdr" << 'EOF'
use std.option.{None}
use std.map.{Map, mapNew, mapInsert, mapGet, mapContains}
use ast.{OpLe, OpEq, OpSub, OpBitAnd, OpLt, OpGt, Type, TyCon, TyArr, TyVoid, ScmMono, LitInt, LitStr, VarDecl, emptySpan}
use core.ir.{TmBin, CoreProgram, FunDef, EscapeInfo, JoinSpec, TaggedTerm, Term, TmLit, TmVar, TmApplyDir, TmIf, TmJoin, TmJump}
use core.rc.classify.{buildRcClassifyCtx, rcTypeMode}
use core.rc.borrow.{runOriginAnalysis, inferRcBorrows, lookupCalleeParamModes}
use core.rc.kernel.{ValueOrigin, VoImmortal, BmBorrowed, BmNone, BmOwned, rcCyclicEdgeStepMode, rcParamSlotOrigin}

def tt(ty: Type, node: Term): TaggedTerm = TaggedTerm { tspan: emptySpan(), tscm: ScmMono(ty), tnode: node }
def vd(nm: String, ty: Type): VarDecl = VarDecl { vname: nm, vscm: ScmMono(ty) }
def mkProg(fns: Map String FunDef, names: List String): CoreProgram =
    CoreProgram {
        coreFns: fns, coreFnNames: names, coreGlobals: Nil,
        coreExterns: mapNew(), coreExternNames: Nil, coreCExports: Nil, coreCtors: Nil,
        coreAdtReg: mapNew(), coreAdtNames: Nil, coreAdtInvs: mapNew(), coreTrustedSendAdts: mapNew(),
        corePubFns: mapNew(), coreFnModOwner: mapNew(), coreFnModifies: mapNew(),
        coreEscape: EscapeInfo {
            escRecAdts: mapNew(), escInlineCycleAdts: mapNew(), escFnStackVars: mapNew(),
            escFnHasStack: mapNew(), escFnScopedAllocs: mapNew(), escContainerPlans: mapNew(),
            escRegionScopes: mapNew(), escRegionCallees: mapNew(),
        },
        coreVerifiedFns: mapNew(), coreOrigFnNames: mapNew(), coreLiftedFns: mapNew(),
        coreMonoClsOwner: mapNew(), coreUnseededPolyFns: Nil, coreAliasTys: Nil,
        coreCtfeFolded: 0, corePrunedGlobDeps: Nil,
    }

def checkOrder(reverse: Bool): Void = {
    let st = TyCon("String");
    let bt = TyCon("Bool");
    let it = TyCon("Int");
    let ft = TyArr(TyVoid, TyVoid, [it, st], st);
    let v = (nm: String) -> tt(st, TmVar(nm));
    let n = tt(it, TmVar("n"));
    let lit = (s: String) -> tt(st, TmLit(LitStr(s)));
    let num = (k: Int) -> tt(it, TmLit(LitInt(k)));
    let dec = tt(it, TmBin(OpSub, n, num(1)));
    let call = (f: String, i: TaggedTerm, s: TaggedTerm) -> tt(st, TmApplyDir(vd(f, ft), [i, s]));
    let len = tt(it, TmApplyDir(vd("strLen", TyArr(TyVoid, TyVoid, [st], it)), [v("s")]));
    let jmp = (s: String) -> tt(st, TmJump("j", [lit(s)]));
    let k = tt(st, TmIf(tt(bt, TmBin(OpLe, n, len)), call("finish", n, v("p")), call("step", dec, v("p"))));
    let e = tt(st, TmIf(tt(bt, TmBin(OpEq, tt(it, TmBin(OpBitAnd, n, num(1))), num(0))), jmp("abc"),
        tt(st, TmIf(tt(bt, TmBin(OpEq, len, num(0))), tt(st, TmJump("done", [lit("empty")])), jmp("one")))));
    let j = tt(st, TmJoin(JoinSpec { jsName: "j", jsParams: [vd("p", st)], jsIsRec: false, jsContract: None, jsBody: k }, e));
    let outer = tt(st, TmJoin(JoinSpec { jsName: "done", jsParams: [vd("r", st)], jsIsRec: false, jsContract: None, jsBody: v("r") }, j));
    let stepBody = tt(st, TmIf(tt(bt, TmBin(OpLe, n, num(0))), v("s"), outer));
    let finBody = tt(st, TmIf(tt(bt, TmBin(OpLt, n, num(0))), call("step", num(10), lit("next")),
        tt(st, TmIf(tt(bt, TmBin(OpGt, n, num(1))), call("finish", dec, lit("done")), v("s")))));
    let mkFn = (nm: String, body: TaggedTerm) -> FunDef {
        fnName: nm, fnParams: [vd("n", it), vd("s", st)], fnSpan: emptySpan(), fnScm: ScmMono(ft), fnBody: body, fnFvs: Nil
    };
    let fns: Map String FunDef = mapNew();
    mapInsert(fns, "step", mkFn("step", stepBody));
    mapInsert(fns, "finish", mkFn("finish", finBody));
    let ctx = buildRcClassifyCtx(mkProg(fns, if (reverse) ["finish", "step"] else ["step", "finish"]), false);
    let b = inferRcBorrows(ctx);
    let modes = (nm: String, ar: Int) -> lookupCalleeParamModes(ctx, b, nm, ar);
    let second = (nm: String) -> match modes(nm, 2) { Cons(_, Cons(m, Nil)) -> m, _ -> BmNone };
    let mode = second("step");
    let pinned = mapContains(b.rbtClosureEntries, "step")
        || match (mapGet(b.rbtFnPinnedBorrowed, "step") ?? Nil) { Cons(_, Cons(pin, Nil)) -> pin, _ -> true };
    let env: Map String (ValueOrigin, Bool) = mapNew();
    mapInsert(env, "s", (rcParamSlotOrigin(mode), mode == BmOwned));
    mapInsert(env, "n", (VoImmortal, false));
    let stable = cell true;
    let _ = runOriginAnalysis(ctx, "step", modes, mapNew(), env, stepBody,
        (name, facts) -> if (name == "step") match facts {
            Cons(_, Cons((o, r), Nil)) -> {
                let next = rcCyclicEdgeStepMode(rcTypeMode(ctx, st), mode, pinned, o, r);
                if (next != mode || mode != BmOwned || second("finish") != BmOwned) stable <- false
            },
            _ -> stable <- false,
        },
        (_, _) -> ());
    if (@stable) printLn("FIXEDPOINT_OK") else printLn("FIXEDPOINT_FAIL")
}

def main(): Void = { checkOrder(false); checkOrder(true) }
EOF
if [ -z "${PARSEC_PKG_SRC:-}" ]; then
    PARSEC_PKG_SRC="$("$PYTHON" - sidra.lock << 'PY'
import glob, os
cur = None
hash12 = ""
for line in open("sidra.lock", encoding="utf-8"):
    s = line.strip()
    if s == "[[pkg]]":
        cur = None
    elif s.startswith("name = "):
        cur = s.split('"', 2)[1]
    elif s.startswith("sha256 = ") and cur == "parsec":
        hash12 = s.split('"', 2)[1][:12]
        break
home = os.environ.get("SIDRA_HOME") or os.path.join(os.path.expanduser("~"), ".sidra")
for cand in glob.glob(os.path.join(home, "cache", "p", f"parsec-*{hash12}", "src")):
    if os.path.isdir(cand):
        print(cand)
        break
PY
)"
fi
if [ -z "$PARSEC_PKG_SRC" ]; then
    echo "FAIL [w3_r5_fixpoint_replay]: could not locate parsec package src from sidra.lock"
    exit 1
fi
"$SIDRA_BIN" build --dev --no-project --no-cache --src-root src --pkg "parsec=$PARSEC_PKG_SRC" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r5_fixpoint_replay$EXE_EXT" "$TMP_DIR/r5_fixpoint_replay.sdr"
OUT_FP=$("$TMP_DIR/r5_fixpoint_replay$EXE_EXT" | tr -d '\r' | tr '\n' ',')
if [ "$OUT_FP" != "FIXEDPOINT_OK,FIXEDPOINT_OK," ]; then
    echo "FAIL [w3_r5_fixpoint_replay]: expected FIXEDPOINT_OK,FIXEDPOINT_OK,, got $OUT_FP"
    exit 1
fi

echo "PASS [rc_borrow_fbip_w3]: borrow precision, order-indep, joinrec 0-alloc FBIP reuse, drop factoring + TCO, mixed C ABI extern, multi-CGU Borrow->Owned cache invalidation (J=1/4), P1-1 alpha-eq reuse, P1-2 20k tail-rec O(1) heap, P2-4 wide-65/nested-joinrec, R2 P1-A cross-slot joinrec, R2 P1-B pat2/outer-proj, R3 P1 materialized-arg TCO, R4 P1 nonrec-join TCO, R5 P1 SCC caller fixed-point + P2 let-shadow parity all OK (0 retained bytes)"

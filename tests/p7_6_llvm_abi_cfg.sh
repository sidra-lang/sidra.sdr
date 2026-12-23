#!/bin/sh
# Targeted regression tests for P7.6:
# LLVM Internal ABI Slimming (fastcc / dead %fvs), CFG Simplification (2-variant br i1 / empty blocks),
# Stack Pointer Cell Bare Alloca, and Redundant Post-Call Safepoint Pruning.
set -eu

SIDRA_TEST_PREFIX="sidra_p7_6_tests"
. "$(dirname "$0")/lib_llvm_test.sh"

# ==============================================================================
# A one-digit prefix and one base-62 digit cover 26 + 26*62 SSA
# definitions. Opaque external calls give one non-foldable result each.
"$PYTHON" - "$TMP_DIR/ordinal.sdr" <<'PY'
import sys
with open(sys.argv[1], "w") as f:
    print('extern "sample" def sample(i: Int): Int', file=f)
    print('def main(): Void = {', file=f)
    for i in range(1640):
        print(f"    let _ = sample({i});", file=f)
    print("    ()\n}", file=f)
PY
"$SIDRA_BIN" --no-project -O0 -e "$TMP_DIR/ordinal.sdr" -o "$TMP_DIR/ordinal.ll"
verify_ir "$TMP_DIR/ordinal.ll"
"$PYTHON" - "$TMP_DIR/ordinal.ll" <<'PY'
import re, sys
calls = re.findall(r"^(%\w+)=call i64 @sample\(i64 (\d+)\)", open(sys.argv[1]).read(), re.M)
assert len(calls) == len(set(reg for reg, _ in calls)) == 1640
assert calls[-4:] == [("%Y9", "1636"), ("%Z9", "1637"), ("%AAA", "1638"), ("%BAA", "1639")], calls[-4:]
PY

# 1. Core P7.6 Single-CGU IR + Runtime + GC Stress + Debug + Freestanding
# ==============================================================================
cat > "$TMP_DIR/p76_core.sdr" << 'EOF'
use std.str.intToStr
use std.conc.{spawn, await}
use sys.env.argCount
use sys.ffi.{toInt, fnPtrTyped, fnPtrRaw}

data BoxedSum {
    BsLeaf(Int, Int),
    BsPair(Int, String),
    BsBig(Int, Int, Int, Int),
}

def directAdd(x: Int, y: Int): Int = (x * 3) + (y ^ 7)

def alsoClosureFn(x: Int): Int = (x * 5) + 11
def altClosureFn(x: Int): Int = (x * 7) + 3

// SAT-eligible helper (fastcc worker + wrapper; >6 params, >=4 invariant)
def sumSatTree(step: Int, bias: Int, k0: Int, k1: Int, k2: Int, k3: Int, n: Int): Int =
    if (n <= 0) bias + k0 + k1 + k2 + k3
    else sumSatTree(step, bias, k0, k1, k2, k3, n - 1) + sumSatTree(step, bias, k0, k1, k2, k3, n - 2) + step

// Local helper for C callback trampoline (`fnPtrTyped`)
def cbMul(a: Int32): Int32 = a * 3i32

extern "abs" def cAbs(x: Int32): Int32

pub extern "p76_pub_entry" def pubEntry(x: Int): Int = directAdd(x, 4)

def applyTwiceCls(f: Int -> Int, x: Int): Int = f(f(x))

// Nullable / niche / guard / wildcard / TRMC matches
def matchOptPure(o: Option String): Int = match o {
    Some(_) -> 11,
    None -> 3,
}

def optHeadOr(xs: List Int): Int = match xs {
    Cons(h, _) -> h,
    Nil -> -1,
}

def matchNicheBoxed(o: Option BoxedSum): Int = match o {
    Some(BsLeaf(a, b)) -> a + b,
    Some(BsPair(a, _)) -> a * 2,
    Some(BsBig(a, _, _, _)) -> a,
    None -> 9,
}

def guardedListMatch(xs: List Int, flag: Bool): Int = match xs {
    Cons(h, _) if (flag && h > 10) -> h + 100,
    Cons(h, _) -> h,
    _ -> -5,
}

def nestedListHead(xs: List (Option Int)): Int = match xs {
    Cons(Some(h), _) -> h,
    Cons(None, _) -> 0,
    Nil -> -1,
}

def trmcBump(xs: List Int, d: Int): List Int = match xs {
    Nil -> Nil,
    Cons(h, t) -> Cons(h + d, trmcBump(t, d)),
}

def pureIf(b: Bool, a: Int, c: Int): Int = if (b) a else c

// Pure-local non-escaping pointer Cell with loop, early return & GC allocation pressure
def localPtrCellStress(n: Int): Int = {
    let cur = cell Nil;
    let best: Cell (Option String) = cell None;
    let i = cell 0;
    let early = cell 0;
    while (@i < n) {
        let k = @i;
        cur <- Cons(k, @cur);
        if (k == 42) {
            best <- Some("hit-" + intToStr(k));
            early <- 1
        };
        if (k % 17 == 0) {
            // Allocate short-lived nursery objects to force GC cycles while stack slot holds `cur` & `best`
            let _ = Cons(k * 2, Nil);
            ()
        };
        i <- k + 1
    };
    let lenSum = cell 0;
    while (match @cur { Nil -> false, _ -> true }) {
        match @cur {
            Cons(h, t) -> {
                lenSum <- @lenSum + h;
                cur <- t
            },
            Nil -> (),
        }
    };
    let bonus = match @best {
        Some(s) -> strLen(s),
        None -> 0,
    };
    @lenSum + bonus + @early
}

def earlyRetPtrCell(flag: Bool, n: Int): Int = {
    let c: Cell (List Int) = cell [1, 2, 3];
    if (flag) {
        optHeadOr(@c) + 10
    } else {
        c <- Cons(n, @c);
        optHeadOr(@c)
    }
}

def recPtrCell(depth: Int): Int = {
    let acc: Cell (List Int) = cell [depth];
    if (depth <= 0) optHeadOr(@acc)
    else {
        acc <- Cons(depth * 2, @acc);
        optHeadOr(@acc) + recPtrCell(depth - 1)
    }
}

// Safepoint pruning vs bounded unwind preservation
def leafWork(x: Int): Int = {
    let a = (x ^ 17) + 3;
    let b = (a * 5) - (x & 7);
    let c = (b ^ a) + (x >> 1);
    let d = (c * 3) + (b & 15);
    let e = (d ^ c) - (a & 31);
    let f = (e + d) ^ (c * 2);
    let g = (f - e) + (b ^ 9);
    let h = (g ^ f) + (d - c);
    let i = (h + g) ^ (e + 11);
    (i - h) + (f & 63)
}

def shortElided(x: Int): Int = {
    let a = leafWork(x);
    let b = leafWork(a + 1);
    let c = leafWork(b + 2);
    let d = leafWork(c + 3);
    let e = leafWork(d + 4);
    let f = leafWork(e + 5);
    let g = leafWork(f + 6);
    let h = leafWork(g + 7);
    a + b + c + h
}

def prunedWhileLoop(a: Int): Int = {
    let s = cell a;
    let i = cell 0;
    while (@i < 3) {
        s <- @s + leafWork(@i);
        i <- @i + 1
    };
    @s
}

def callerWithPrunedPostCall(n: Int, mode: Int, f: Int -> Int): Int =
    if (n <= 0) 0
    else if (mode == 0) {
        let a = callerWithPrunedPostCall(n - 1, 0, f);
        let b = shortElided(a);
        f(b)
    } else if (mode == 2) {
        // Non-tail recursive call followed by pure arithmetic return chain MUST retain unwind poll
        callerWithPrunedPostCall(n - 1, 2, f) + 7
    } else {
        let a = callerWithPrunedPostCall(n - 1, 1, f);
        // Immediately followed by entry-polled `prunedWhileLoop` -> post-call poll after `a` is pruned!
        prunedWhileLoop(a) + 1
    }

def gLoopCnt: Cell Int = cell 0

def sccLoopCallee(n: Int): Int =
    if (n <= 0) 0 else sccLoopCaller(n - 1, x -> x + 1)

def sccLoopCaller(n: Int, f: Int -> Int): Int =
    if (n <= 0) f(1)
    else {
        gLoopCnt <- 2;
        while (@gLoopCnt > 0) {
            gLoopCnt <- @gLoopCnt - 1;
            let _ = sccLoopCallee(0);
            ()
        };
        0
    }

def boundedUnwindWithShort(n: Int): Int =
    if (n <= 0) 0
    else {
        let r = boundedUnwindWithShort(n - 1);
        shortElided(r)
    }

def boundedLoopCond(n: Int, st: Bool): Int =
    if (n <= 0) 0
    else if (st) {
        boundedLoopCond(0, true)
    } else {
        let i = cell 0;
        let acc = cell 0;
        while (@i < 1 && boundedLoopCond(n - 1, false) >= 0) {
            acc <- @acc + shortElided(n);
            i <- @i + 1
        };
        @acc
    }

def main(): Void = {
    let d0 = directAdd(5, 3);
    let d1 = alsoClosureFn(4);
    let dynFn: Cell (Int -> Int) = cell (if (argCount() > 100) altClosureFn else alsoClosureFn);
    let c0 = applyTwiceCls(@dynFn, 2);
    let b0 = argCount();
    let s0 = sumSatTree(2 + b0, 1 + b0, b0 + 1, b0 + 2, b0 + 3, b0 + 4, 4);
    let abs0 = i32ToInt(cAbs(-17i32));

    let opt0 = matchOptPure(Some("abc")) + matchOptPure(None);
    let lst0 = optHeadOr([7, 8, 9]) + optHeadOr(Nil);
    let niche0 = matchNicheBoxed(Some(BsLeaf(4, 5))) + matchNicheBoxed(Some(BsPair(6, "x"))) + matchNicheBoxed(None);
    let grd0 = guardedListMatch([15, 2], true) + guardedListMatch([4], false) + guardedListMatch(Nil, true);
    let part0 = nestedListHead([Some(33)]);
    let trmc0 = optHeadOr(trmcBump([10, 20, 30], 5));
    let pif0 = pureIf(true, 12, 99) + pureIf(false, 12, 99);

    let cell0 = localPtrCellStress(120);
    let cell1 = earlyRetPtrCell(true, 9) + earlyRetPtrCell(false, 9);
    let cell2 = recPtrCell(5);

    // Concurrent tasks with stack pointer cells + closures + GC pressure
    let t1 = spawn(() -> localPtrCellStress(80) + alsoClosureFn(3));
    let t2 = spawn(() -> boundedUnwindWithShort(4) + localPtrCellStress(60));
    let cppRes = callerWithPrunedPostCall(3, 1, @dynFn) + callerWithPrunedPostCall(2, 0, @dynFn) + callerWithPrunedPostCall(3, 2, @dynFn) + sccLoopCaller(1, @dynFn);
    let arr = parTabulate(4, i -> alsoClosureFn(i) + localPtrCellStress(15));
    let sumConc = await(t1) + await(t2) + cppRes + immArrayGet(arr, 0) + immArrayGet(arr, 1) + immArrayGet(arr, 2) + immArrayGet(arr, 3);
    let blc = boundedLoopCond(2, false);
    let cbPtr = fnPtrTyped(cbMul);
    let cbOk = if (toInt(fnPtrRaw(cbPtr)) != 0) 1 else 0;

    printLn(
        intToStr(d0) + "|" + intToStr(d1) + "|" + intToStr(c0) + "|"
        + intToStr(s0) + "|" + intToStr(abs0) + "|"
        + intToStr(opt0) + "|" + intToStr(lst0) + "|" + intToStr(niche0) + "|"
        + intToStr(grd0) + "|" + intToStr(part0) + "|" + intToStr(trmc0) + "|" + intToStr(pif0) + "|"
        + intToStr(cell0) + "|" + intToStr(cell1) + "|" + intToStr(cell2) + "|"
        + intToStr(sumConc) + "|" + intToStr(blc) + "|" + intToStr(cbOk)
    )
}
EOF

"$SIDRA_BIN" -c -e -o "$TMP_DIR/p76_core.ll" "$TMP_DIR/p76_core.sdr"
verify_ir "$TMP_DIR/p76_core.ll"
"$SIDRA_BIN" -g -e -o "$TMP_DIR/p76_core_dbg.ll" "$TMP_DIR/p76_core.sdr"
verify_ir "$TMP_DIR/p76_core_dbg.ll"
if [ -n "$OPT_BIN" ]; then
    "$OPT_BIN" -S -passes=always-inline,verify "$TMP_DIR/p76_core.ll" -o "$TMP_DIR/inlined.ll"
    "$PYTHON" - "$TMP_DIR/inlined.ll" <<'PY'
import re, sys
ir = open(sys.argv[1]).read()
assert not re.search(r'@(?:\.poll|\.wbs?|\.f[A-Z]\w*)\(', ir), "helper survived always-inline"
assert 'load atomic i32, ptr @__sdr_gc_stw_requested monotonic' in ir
assert 'notail call void @gc_safepoint_slow()' in ir
PY
fi

"$PYTHON" - "$TMP_DIR/p76_core.ll" "$TMP_DIR/p76_core_dbg.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1]).read()
dbg = open(sys.argv[2]).read()
# Named SSA slots and blocks use disjoint alphabets, even past the first
# digit. Both files passed verify_ir, including forward edges and phis.
assert re.search(r"^%[A-Z][A-Za-z0-9]+=\w", ir, re.M), "missing compact multi-character register"
assert re.search(r"^_[A-Z][A-Za-z0-9]+:$", ir, re.M), "missing compact multi-character block"
assert re.search(r"^  %r\d+ = .*!dbg ", dbg, re.M), "missing readable debug assignment"
assert re.search(r"^if\.then\.\d+:$", dbg, re.M), "missing readable debug block"

def fn_body(name):
    m = re.search(r'^define [^\n]*@"?(?:__sdr_fn_)?(?:\$root\.)?' + re.escape(name) + r'"?\([^\n]*\n(.*?^\})', ir, re.M | re.S)
    assert m, f"missing function @{name}"
    return m.group(0)

# 1) Direct-only fastcc & dead %fvs elimination & on-demand $cls thunk
dh = fn_body("directAdd").splitlines()[0]
assert "define internal fastcc " in dh and "%fvs" not in dh, f"directAdd must be fastcc without %fvs: {dh}"
assert "directAdd$cls" not in ir, "directAdd is never used as a closure; must NOT emit directAdd$cls thunk"

ah = fn_body("alsoClosureFn").splitlines()[0]
assert "define internal fastcc " in ah and "%fvs" not in ah, f"alsoClosureFn itself must stay fastcc without %fvs: {ah}"
thk_m = re.search(r'^define internal i64 @"[^"]*\$cls"\(i64 %arg0, ptr readnone %fvs\) nounwind \{\nentry:\n\s*(%\w+)\s*=\s*tail call fastcc i64 @[^\n]+\n\s*ret i64 \1\n\}', ir, re.M)
assert thk_m, f"expected on-demand $cls thunk tail-calling fastcc in IR"

# C callback trampoline for fastcc fn uses `call fastcc`
cb = fn_body("__sdr_cb_cbMul")
assert re.search(r"call fastcc i32 @__sdr_fn_cbMul\(i32\s*%carg0\)", cb), f"C callback trampoline must call fastcc @__sdr_fn_cbMul: {cb}"

# Direct-only recursive function uses fastcc without %fvs
wh = fn_body("sumSatTree").splitlines()[0]
assert "fastcc " in wh and "%fvs" not in wh, f"sumSatTree must use fastcc without %fvs: {wh}"

# C-exported function retains ccc + %fvs
eh = fn_body("pubEntry").splitlines()[0]
eh_wrap = fn_body("p76_pub_entry").splitlines()[0]
assert "fastcc" not in eh and "%fvs)" in eh, f"C-exported fn impl must keep ccc + %fvs: {eh}"
assert "fastcc" not in eh_wrap, f"C-exported wrapper must keep ccc: {eh_wrap}"

# 2) 2-variant nullable & niche ADT direct br i1 / select & empty block elimination
for nm in ["matchOptPure", "optHeadOr", "trmcBump"]:
    b = fn_body(nm)
    assert "switch i32 " not in b, f"{nm} must not lower 2-variant nullable ADT via switch i32:\n{b}"
    assert "icmp eq ptr " in b, f"{nm} must emit direct icmp eq ptr:\n{b}"

mn = fn_body("matchNicheBoxed")
assert "icmp eq ptr %arg0, inttoptr (i64 1 to ptr)" in mn and "br i1 " in mn, f"matchNicheBoxed must use direct 0x1 sentinel icmp + br i1:\n{mn}"
assert not re.search(r"select i1 %\S+, i32 ", mn), f"matchNicheBoxed must NOT select i32 tag for niche:\n{mn}"
# Pure match & pure if fold to select i1 with zero branch blocks
mop = fn_body("matchOptPure")
assert "select i1 " in mop and "br i1 " not in mop, f"pure matchOptPure must fold to select i1:\n{mop}"
pif = fn_body("pureIf")
assert "select i1 " in pif and "br i1 " not in pif, f"pureIf must fold to select i1:\n{pif}"

# 3) Pure-local pointer Cell bare `alloca ptr, align 8` zero-init & zero heap cell alloc / zero write barrier
lpc = fn_body("localPtrCellStress")
assert "alloca { i64, ptr }" not in lpc, f"localPtrCellStress must NOT emit boxed {{ i64, ptr }} alloca:\n{lpc}"
assert "alloca ptr, align 8" in lpc and re.search(r"store ptr null,\s*ptr\s*%", lpc), f"localPtrCellStress must zero-init bare alloca ptr:\n{lpc}"
assert "@gc_write_barrier" not in lpc and "@.wb" not in lpc, f"stack pointer Cell stores must NOT emit write barrier:\n{lpc}"

# 4) Redundant post-call poll pruned before entry-polled `prunedWhileLoop` and inside `while` loop body,
#    while preserved before `shortElided` AND on pure arithmetic unwind chains (`mode == 2`)
cpp = fn_body("callerWithPrunedPostCall")
assert re.search(r'call fastcc i64 @__sdr_fn_callerWithPrunedPostCall\(i64\s*%\w+,\s*i64 0,[^\n]+\n\s*notail call void @\.poll\(\)', cpp), f"expected post-call poll on branch followed by shortElided:\n{cpp}"
assert re.search(r'call fastcc i64 @__sdr_fn_callerWithPrunedPostCall\(i64\s*%\w+,\s*i64 2,[^\n]+\n\s*notail call void @\.poll\(\)', cpp), f"expected post-call poll on pure arithmetic unwind chain (mode 2):\n{cpp}"
assert re.search(r'call fastcc i64 @__sdr_fn_callerWithPrunedPostCall\(i64\s*%\w+,\s*i64 1,[^\n]+\n\s*%[^\n]*call fastcc i64 @__sdr_fn_prunedWhileLoop', cpp), f"expected NO post-call poll before entry-polled prunedWhileLoop:\n{cpp}"
slc = fn_body("sccLoopCaller")
assert re.search(r'notail call void @\.poll\(\)', slc), f"expected loop header poll in sccLoopCaller:\n{slc}"
assert not re.search(r'call fastcc i64 @__sdr_fn_sccLoopCallee\(i64 0\)(?: noinline)?\n\s*notail call void @\.poll\(\)', slc), f"expected NO post-call poll at end of polled loop body before back-edge:\n{slc}"
assert re.search(r'br label\s*%(?:while\.cond|joinrec)\.', slc), f"expected loop back-edge in sccLoopCaller:\n{slc}"
blc = fn_body("boundedLoopCond")
assert "notail call void @.poll()" in blc, f"boundedLoopCond must keep safepoint polls:\n{blc}"

print("OK: P7.6 single-CGU IR invariants verified")
PYEOF

"$SIDRA_BIN" -O2 --gc-verify --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/p76_core$EXE_EXT" "$TMP_DIR/p76_core.sdr"
link_ir "-g -O0" "$TMP_DIR/p76_core_dbg.ll" "$TMP_DIR/p76_core_dbg$EXE_EXT"
P76_OUT="$("$TMP_DIR/p76_core$EXE_EXT")"
assert_eq "p76_core_dbg_parity" "$P76_OUT" "$("$TMP_DIR/p76_core_dbg$EXE_EXT")"
assert_eq "p76_core_gc_stress" "$P76_OUT" "$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 "$TMP_DIR/p76_core$EXE_EXT")"

# ==============================================================================
# 2. Multi-CGU Cross-Module Declare/Define Parity & `opt -passes=verify`
# ==============================================================================
MC_DIR="$TMP_DIR/p76_mcgu"
mkdir -p "$MC_DIR/src"
cat > "$MC_DIR/sidra.toml" << 'EOF'
[package]
name = "p76_mcgu"
version = "0.1.0"
edition = "2026"
EOF
cat > "$MC_DIR/src/callee.sdr" << 'EOF'
pub def mcDirect(x: Int, o: Option String): Int = {
    let base = match o {
        Some(_) -> x + 10,
        None -> x + 1,
    };
    let t0 = base + 1;
    let t1 = t0 - 1;
    let t2 = t1 + 2;
    let t3 = t2 - 2;
    let t4 = t3 + 3;
    let t5 = t4 - 3;
    let t6 = t5 + 4;
    let t7 = t6 - 4;
    let t8 = t7 + 5;
    let t9 = t8 - 5;
    let t10 = t9 + 6;
    t10 - 6
}
pub def mcSharedCls(x: Int): Int = {
    let v = x * 4 + 3;
    let t0 = v + 1;
    let t1 = t0 - 1;
    let t2 = t1 + 2;
    let t3 = t2 - 2;
    let t4 = t3 + 3;
    let t5 = t4 - 3;
    let t6 = t5 + 4;
    let t7 = t6 - 4;
    let t8 = t7 + 5;
    let t9 = t8 - 5;
    let t10 = t9 + 6;
    t10 - 6
}
EOF
cat > "$MC_DIR/src/main.sdr" << 'EOF'
use std.str.intToStr
use std.conc.{spawn, await}
use sys.env.argCount
use callee.{mcDirect, mcSharedCls}

def callCls(f: Int -> Int, x: Int): Int = f(x)
def mcAlt(x: Int): Int = x * 2

def main(): Void = {
    let a = mcDirect(5, Some("hi")) + mcDirect(5, None);
    let dynF: Cell (Int -> Int) = cell (if (argCount() > 100) mcAlt else mcSharedCls);
    let b = mcSharedCls(3) + callCls(@dynF, 3);
    let t = spawn(() -> mcSharedCls(4));
    let c = await(t);
    printLn(intToStr(a) + "|" + intToStr(b) + "|" + intToStr(c))
}
EOF
# Keep this fixture above the single-CGU cutoff after reachability DCE.
awk 'BEGIN { for (i=1; i<=16; i++) print "pub def api" i "(x: Int): Int = x + " i }' >> "$MC_DIR/src/main.sdr"
if [ "$IS_WIN" = "0" ]; then
    cat > "$MC_DIR/cc_wrap.sh" << 'EOF'
#!/bin/sh
is_ir=0
ir_src=""
for arg in "$@"; do
    if [ "$is_ir" -eq 1 ]; then ir_src="$arg"; is_ir=0
    elif [ "$arg" = "ir" ]; then is_ir=1; fi
done
if [ -n "$ir_src" ] && [ -n "${P76_IR_LOG_DIR:-}" ]; then
    mkdir -p "$P76_IR_LOG_DIR"
    tmp_ir="$P76_IR_LOG_DIR/cgu_$$_${RANDOM:-0}.ll"
    while [ -e "$tmp_ir" ]; do tmp_ir="${tmp_ir}.next.ll"; done
    if [ "$ir_src" = "-" ]; then
        cat > "$tmp_ir"
        exec "$REAL_CC" "$@" < "$tmp_ir"
    elif [ -f "$ir_src" ]; then
        cp "$ir_src" "$tmp_ir"
    fi
fi
exec "$REAL_CC" "$@"
EOF
    chmod +x "$MC_DIR/cc_wrap.sh"
    (cd "$MC_DIR" && SIDRA_CACHE_DIR="$MC_DIR/cache" REAL_CC="$CC" P76_IR_LOG_DIR="$MC_DIR/ir" CC="$MC_DIR/cc_wrap.sh" "$ABS_SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$MC_DIR/app$EXE_EXT")
    for llf in "$MC_DIR/ir"/*.ll; do
        verify_ir "$llf"
    done
    "$PYTHON" - "$MC_DIR/ir" << 'PYEOF'
import glob, os, re, sys
ir = "\n".join(open(f).read() for f in sorted(glob.glob(os.path.join(sys.argv[1], "*.ll"))))
for nm in ["callee.mcDirect", "callee.mcSharedCls"]:
    decls = re.findall(r'^declare [^\n]*@"?[^"\s(]*' + re.escape(nm) + r'"?\([^\n]*$', ir, re.M)
    defs = re.findall(r'^define [^\n]*@"?[^"\s(]*' + re.escape(nm) + r'"?\([^\n]*$', ir, re.M)
    own_defs = [d for d in defs if "available_externally" not in d]
    avail_defs = [d for d in defs if "available_externally" in d]
    cross_refs = decls + avail_defs
    assert own_defs and all("fastcc " in d and "%fvs" not in d for d in own_defs), f"expected fastcc def for {nm}: {own_defs}"
    assert cross_refs and all("fastcc " in d and "%fvs" not in d for d in cross_refs), f"expected fastcc declare or available_externally def for {nm}: {cross_refs}"
assert re.search(r'^define internal [^\{]*\$cls"[^\{]*\{[^}]*tail call fastcc', ir, re.M | re.S), "expected on-demand $cls thunk in multi-CGU IR"
print("OK: P7.6 multi-CGU fastcc declare/define & opt-verify invariants verified")
PYEOF
else
    (cd "$MC_DIR" && SIDRA_CACHE_DIR="$MC_DIR/cache" "$ABS_SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$MC_DIR/app$EXE_EXT")
fi
assert_eq "p76_mcgu_runtime" "21|30|19" "$("$MC_DIR/app$EXE_EXT")"

# ==============================================================================
# 3. `extLink` `$cls` Collision Avoidance + Hosted & Freestanding C ABI Callback Trampolines
# ==============================================================================
cat > "$TMP_DIR/p76_ext_clash.sdr" << 'EOF'
use std.str.intToStr
use sys.env.argCount

extern "main.inner.closure.helper1$cls" def cExtClash(x: Int): Int

def takeF(f: Int -> Int, v: Int): Int = f(v)

def main(): Void = {
    let helper = (x: Int) -> x + 41;
    let alt = (x: Int) -> x + 77;
    let chosen = if (argCount() > 100) alt else helper;
    let r = takeF(chosen, 1) + (if (argCount() < 0) cExtClash(5) else 0);
    printLn(intToStr(r))
}
EOF
"$SIDRA_BIN" -e -o "$TMP_DIR/p76_ext_clash.ll" "$TMP_DIR/p76_ext_clash.sdr"
verify_ir "$TMP_DIR/p76_ext_clash.ll"
"$PYTHON" - "$TMP_DIR/p76_ext_clash.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1]).read()
assert re.search(r'^declare [^\n]*@"main\.inner\.closure\.helper1\$cls"\(', ir, re.M), "missing colliding extLink declare"
assert re.search(r'^define internal [^\n]*@"main\.inner\.closure\.helper1\$cls\$0"\(', ir, re.M), f"expected collided $cls thunk to rename to main.inner.closure.helper1$cls$0"
print("OK: P7.6 extLink $cls thunk collision avoidance verified")
PYEOF

cat > "$TMP_DIR/p76_cb_helper.c" << 'EOF'
#include <stdint.h>
int32_t p76_invoke_cb(int32_t (*cb)(int32_t), int32_t x) {
    return cb(x) + 1;
}
EOF
cat > "$TMP_DIR/p76_cabi_cb.sdr" << 'EOF'
use std.str.intToStr
use sys.ffi.fnPtrTyped

extern "p76_invoke_cb" def cInvokeCb(cb: CFnPtr (Int32 -> Int32), x: Int32): Int32

def cbFastTarget(a: Int32): Int32 = a * 3i32 + 2i32

def main(): Void = {
    let cb = fnPtrTyped(cbFastTarget);
    let r1 = i32ToInt(cbFastTarget(5i32));
    let r2 = i32ToInt(cInvokeCb(cb, 7i32));
    printLn(intToStr(r1) + "|" + intToStr(r2))
}
EOF
"$SIDRA_BIN" --gc-verify -e -o "$TMP_DIR/p76_cabi_cb.ll" "$TMP_DIR/p76_cabi_cb.sdr"
verify_ir "$TMP_DIR/p76_cabi_cb.ll"
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/p76_cabi_cb.ll" -x c "$TMP_DIR/p76_cb_helper.c" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS \
    -o "$TMP_DIR/p76_cabi_cb$EXE_EXT"
assert_eq "p76_cabi_trampoline_hosted" "17|24" "$("$TMP_DIR/p76_cabi_cb$EXE_EXT")"
assert_eq "p76_cabi_trampoline_hosted_gc_stress" "17|24" "$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 "$TMP_DIR/p76_cabi_cb$EXE_EXT")"

# Freestanding Mode Verification (`opt -passes=verify` + native probe with C ABI callback trampoline)
cat > "$TMP_DIR/p76_fs_probe.c" << 'EOF'
#include <stdio.h>
#include <stdint.h>
extern int64_t p76_fs_entry(int64_t x);
int32_t p76_fs_invoke_cb(int32_t (*cb)(int32_t), int32_t x) {
    return cb(x) + 1;
}
int main(void) { printf("%lld\n", (long long)p76_fs_entry(7)); return 0; }
EOF
cat > "$TMP_DIR/p76_fs.sdr" << 'EOF'
extern "p76_fs_invoke_cb" def fsInvokeCb(cb: CFnPtr (Int32 -> Int32), x: Int32): Int32
def fsLeaf(x: Int): Int = (x * 3) + 5
def fsCbMul(a: Int32): Int32 = a * 4i32 + 1i32
def fsClosure(f: Int -> Int, v: Int): Int = f(v)
pub extern "p76_fs_entry" def fsEntry(x: Int): Int = {
    let c: Cell Int = cell 10;
    let i = cell 0;
    while (@i < 3) {
        c <- @c + fsLeaf(@i);
        i <- @i + 1
    };
    let cbRes = i32ToInt(fsInvokeCb(__rtFnPtr(fsCbMul), 5i32));
    @c + fsClosure(fsLeaf, x) + cbRes
}
EOF
"$SIDRA_BIN" --freestanding -e "$TMP_DIR/p76_fs.sdr" -o "$TMP_DIR/p76_fs.ll"
verify_ir "$TMP_DIR/p76_fs.ll"
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir "$TMP_DIR/p76_fs.ll" -x c "$TMP_DIR/p76_fs_probe.c" -o "$TMP_DIR/p76_fs$EXE_EXT"
assert_eq "p76_freestanding" "82" "$("$TMP_DIR/p76_fs$EXE_EXT")"

echo "All $PASS P7.6 tests passed!"

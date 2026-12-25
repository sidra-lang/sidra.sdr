#!/bin/sh
# End-to-end test suite for Wave 2 PR 2a:
# Unified 2-axis erased Mode lattice (`Send x local`), contextual `local` modifier,
# lexical region depth checking, deterministic LLVM stack `alloca`, Effect Row
# (L1/L2/L3-Fiber/L3-CPS `multi k`) interaction, `sidra verify` erasure parity,
# and Pre-R1 compiler invariants (J=1 vs J=4, `.sdri` cache, diamond DAG, shadowing).
set -eu

SIDRA_TEST_PREFIX="sidra_modes_send_local_2a"
. "$(dirname "$0")/lib_test.sh"

assert_check_ok() {
    assert_check_ok_jobs "$1" "$2" 1
    assert_check_ok_jobs "$1" "$2" 4
}

assert_check_err() {
    assert_check_err_jobs "$1" "$2" "$3" 1
    assert_check_err_jobs "$1" "$2" "$3" 4
}

# ============================================================================
# 1. Core Positive E2E across Native (O2 & dev), Interp (-e), JS, WasmGC
#    - local stackBytes (const & dynamic, inside loop)
#    - local cell (scalar & GC-scanned String)
#    - local closures & ->[local] HOFs
#    - local boxed ADT + scalar field promotion
#    - sys.ffi.offset mode polymorphism (global stays global, local stays local)
#    - contextual `local` shadowing (var, fn, type var)
#    - L1 / L2 / boundary / defer interaction
# ============================================================================
cat > "$TMP_DIR/pos_e2e.sdr" << 'EOF'
use sys.ffi.{allocBytes, offset, byteAt, setByte, writeI64Le, readI64Le}
use std.str.intToStr

data BigRec {
    a: Int, b: Int, c: Int, d: Int, e: Int,
    f: Int, g: Int, h: Int, i: Int, tag: String,
}

// Type variable named `local` must still work (zero new reserved keywords!)
data Wrap local { item: local }

effect Counter {
    def bump(n: Int): Int,
}

effect Bail {
    def fail(code: Int): Never,
}

def applyLocal(f: Int ->[local] Int, x: Int): Int = f(x)

def bumpLocalCell(c: local (Cell Int), delta: Int): Int = {
    c <- @c + delta;
    @c
}

def readLocalByte(p: local Ptr, idx: Int): Int = byteAt(p, idx)

// `offset` on global Ptr returns global Ptr (can return & store in Cell)
def globalOffset(p: Ptr): Ptr = {
    let q = offset(p, 8);
    let c = cell q;
    @c
}

// Function named `local` must remain valid!
def local(x: Int): Int = x + 1

def main(): Void = {
    // 1. Contextual shadowing: var, fn, type var all named `local`
    let shadowVar = {
        let local = 40;
        let w = Wrap { item: local + 2 };
        w.item
    };
    let shadowRes = shadowVar + local(0) - 1;

    // 2. local stackBytes (const size <= 65536) + mode-polymorphic `offset`
    let sbConstRes = {
        let buf = local stackBytes(64);
        writeI64Le(buf, 0, 123);
        let p2 = offset(buf, 8);
        writeI64Le(p2, 0, 456);
        readI64Le(buf, 0) + readI64Le(p2, 0) + readLocalByte(p2, 0) - (456 % 256)
    };

    // 3. local stackBytes (dynamic size in a loop via stacksave/stackrestore)
    let sbDynAcc = local cell 0;
    let i = local cell 1;
    while (@i <= 200) {
        let sz = 16 + (@i % 32);
        let tmp = local stackBytes(sz);
        setByte(tmp, 0, @i % 100);
        sbDynAcc <- @sbDynAcc + byteAt(tmp, 0);
        i <- @i + 1
    };
    let sbDynRes = @sbDynAcc;

    // 4. local cell (scalar + GC-scanned String) & passing to local param
    let lc = local cell 10;
    let lcStr = local cell "ok";
    let lcRes = bumpLocalCell(lc, 32);
    lcStr <- @lcStr + "!";

    // 5. local closure capturing local cell & local stackBytes, passed to ->[local]
    let clsRes = {
        let buf = local stackBytes(16);
        setByte(buf, 0, 7);
        let acc = local cell 5;
        let f = local (x: Int) -> {
            acc <- @acc + x + byteAt(buf, 0);
            @acc
        };
        let r1 = applyLocal(f, 3);
        let r2 = applyLocal(x -> x + byteAt(buf, 0), 10);
        r1 + r2
    };

    // 6. local boxed ADT + scalar field extraction promoted to global
    let adtRes = {
        let rec = local BigRec { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8, i: 9, tag: "hi" };
        rec.a + rec.i
    };

    // 7. global Ptr + offset stays global
    let gBuf = allocBytes(32);
    setByte(gBuf, 8, 99);
    let gOff = globalOffset(gBuf);
    let gRes = byteAt(gOff, 0);

    // 8. L1 / L2 / boundary / defer zero-barrier interaction with local
    let effLog = local cell 0;
    let l1Res = match {
        let b = local stackBytes(16);
        setByte(b, 0, 11);
        let c = local cell 20;
        let v = Counter.bump(byteAt(b, 0));
        c <- @c + v;
        @c
    } {
        x -> x,
        effect Counter.bump(n) -> resume(n * 2),
    };
    let l2Res = match {
        let b = local stackBytes(16);
        setByte(b, 0, 5);
        defer { effLog <- @effLog + byteAt(b, 0) };
        let _ = Bail.fail(77);
        0
    } {
        x -> x,
        effect Bail.fail(code) -> code,
    };
    let bndRes = boundary done {
        let b = local stackBytes(16);
        setByte(b, 0, 13);
        defer { effLog <- @effLog + byteAt(b, 0) };
        if (byteAt(b, 0) == 13) exit done 88;
        0
    };

    printLn(
        intToStr(shadowRes) + "|" +
        intToStr(sbConstRes) + "|" +
        intToStr(sbDynRes) + "|" +
        intToStr(lcRes) + "|" + @lcStr + "|" +
        intToStr(clsRes) + "|" +
        intToStr(adtRes) + "|" +
        intToStr(gRes) + "|" +
        intToStr(l1Res) + "|" +
        intToStr(l2Res) + "|" +
        intToStr(bndRes) + "|" +
        intToStr(@effLog)
    )
}
EOF
EXPECTED_E2E="42|579|9900|42|ok!|32|10|99|42|77|88|18"
assert_check_ok "pos_e2e_check" "$TMP_DIR/pos_e2e.sdr"

"$SIDRA_BIN" build -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/pos_e2e_o2$EXE_EXT" "$TMP_DIR/pos_e2e.sdr"
assert_eq "pos_e2e_native_o2" "$EXPECTED_E2E" "$("$TMP_DIR/pos_e2e_o2$EXE_EXT")"

"$SIDRA_BIN" build --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/pos_e2e_dev$EXE_EXT" "$TMP_DIR/pos_e2e.sdr"
assert_eq "pos_e2e_native_dev" "$EXPECTED_E2E" "$("$TMP_DIR/pos_e2e_dev$EXE_EXT")"

assert_eq "pos_e2e_interp" "$EXPECTED_E2E" "$("$SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/pos_e2e.sdr")"

if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" build --target js --no-cache -o "$TMP_DIR/pos_e2e_js.mjs" "$TMP_DIR/pos_e2e.sdr"
    assert_eq "pos_e2e_js" "$EXPECTED_E2E" "$(node "$TMP_DIR/pos_e2e_js.mjs")"

    "$SIDRA_BIN" build --target wasm-gc --no-cache -o "$TMP_DIR/pos_e2e_wgc.wasm" "$TMP_DIR/pos_e2e.sdr"
    assert_eq "pos_e2e_wasmgc" "$EXPECTED_E2E" "$(node "$TMP_DIR/pos_e2e_wgc.mjs")"
fi

# ============================================================================
# 2. Deterministic LLVM IR `alloca` Assertions & Zero `gc_alloc` Runtime Test
# ============================================================================
cat > "$TMP_DIR/alloca_zero_gc.sdr" << 'EOF'
use sys.ffi.{setByte, byteAt}
use sys.gc.heapLiveBytes
use std.str.intToStr

data BigBox {
    x0: Int, x1: Int, x2: Int, x3: Int, x4: Int,
    x5: Int, x6: Int, x7: Int, x8: Int, x9: Int,
}

// Opaque indirect call so LLVM cannot optimize away the closure struct itself
def callOpaque(f: Int ->[local] Int, x: Int): Int =
    if (x == -999999) 0 else f(x)

def workIter(k: Int, dynSz: Int): Int = {
    let c = local cell k;
    let bConst = local stackBytes(64);
    setByte(bConst, 0, k % 127);
    let bDyn = local stackBytes(dynSz);
    setByte(bDyn, 0, (k + 1) % 127);
    let box = local BigBox {
        x0: k, x1: 1, x2: 2, x3: 3, x4: 4,
        x5: 5, x6: 6, x7: 7, x8: 8, x9: 9,
    };
    let cls = local (n: Int) -> {
        c <- @c + n + byteAt(bConst, 0) + byteAt(bDyn, 0) + box.x0;
        @c
    };
    callOpaque(cls, 1)
}

def main(): Void = {
    // Warm up
    let _ = workIter(1, 32);
    let before = heapLiveBytes();
    let acc = local cell 0;
    let i = local cell 0;
    while (@i < 5000) {
        acc <- @acc + workIter(@i, 16 + (@i % 32));
        i <- @i + 1
    };
    let after = heapLiveBytes();
    let delta = after - before;
    printLn(if (delta == 0 && @acc > 0) "ZERO_GC_OK" else "LEAK:" + intToStr(delta))
}
EOF
"$SIDRA_BIN" -e -O0 -o "$TMP_DIR/alloca_zero_gc.ll" "$TMP_DIR/alloca_zero_gc.sdr"
# Extract workIter IR and verify deterministic alloca, lifetime, stacksave/stackrestore, and ZERO gc_alloc!
python3 - "$TMP_DIR/alloca_zero_gc.ll" << 'PY'
import re, sys
ir = open(sys.argv[1]).read()
m = re.search(r'define [^{]*@"?[^"\s]*workIter[^"\s]*"?\([^)]*\)[^{]*\{(.*?)\n\}', ir, re.S)
assert m, "workIter definition not found in LLVM IR"
body = m.group(1)
assert 'alloca [64 x i8]' in body, f"missing const stackBytes alloca in workIter:\n{body}"
assert '@llvm.stacksave' in body and '@llvm.stackrestore' in body, f"missing dynamic stackBytes stacksave/stackrestore:\n{body}"
assert 'alloca i8, i64' in body, f"missing dynamic alloca in workIter:\n{body}"
assert '@llvm.lifetime.start.p0' in body and '@llvm.lifetime.end.p0' in body, f"missing lifetime.start/end in workIter:\n{body}"
assert 'gc_alloc' not in body and 'sdr_alloc' not in body, f"unexpected heap allocation in workIter:\n{body}"
assert 'tail call' not in body, f"tail call must be disabled when stack alloca is live:\n{body}"
print("LLVM_IR_ASSERT_OK")
PY
assert_eq "alloca_zero_gc_ir" "LLVM_IR_ASSERT_OK" "$(python3 - "$TMP_DIR/alloca_zero_gc.ll" << 'PY'
import re, sys
ir = open(sys.argv[1]).read()
m = re.search(r'define [^{]*@"?[^"\s]*workIter[^"\s]*"?\([^)]*\)[^{]*\{(.*?)\n\}', ir, re.S)
body = m.group(1)
assert 'alloca [64 x i8]' in body and '@llvm.stacksave' in body and '@llvm.stackrestore' in body and 'gc_alloc' not in body and 'tail call' not in body
print("LLVM_IR_ASSERT_OK")
PY
)"
"$SIDRA_BIN" build -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/alloca_zero_gc$EXE_EXT" "$TMP_DIR/alloca_zero_gc.sdr"
assert_eq "alloca_zero_gc_runtime" "ZERO_GC_OK" "$("$TMP_DIR/alloca_zero_gc$EXE_EXT")"

# ============================================================================
# 3. Negative Tests: Anti-Escape, Lexical Depth, Containers, Send => global
# ============================================================================
cat > "$TMP_DIR/neg_ret_stackbytes.sdr" << 'EOF'
def bad(): Ptr = local stackBytes(64)
def main(): Void = { let _ = bad(); () }
EOF
assert_check_err "neg_ret_stackbytes" "$TMP_DIR/neg_ret_stackbytes.sdr" "local"

cat > "$TMP_DIR/neg_ret_local_cell.sdr" << 'EOF'
def bad(): Cell Int = local cell 0
def main(): Void = { let _ = bad(); () }
EOF
assert_check_err "neg_ret_local_cell" "$TMP_DIR/neg_ret_local_cell.sdr" "local"

cat > "$TMP_DIR/neg_ret_local_adt.sdr" << 'EOF'
data BigBox {
    x0: Int, x1: Int, x2: Int, x3: Int, x4: Int,
    x5: Int, x6: Int, x7: Int, x8: Int, x9: Int,
}
def bad(): BigBox = local BigBox { x0: 1, x1: 2, x2: 3, x3: 4, x4: 5, x5: 6, x6: 7, x7: 8, x8: 9, x9: 10 }
def main(): Void = { let _ = bad(); () }
EOF
assert_check_err "neg_ret_local_adt" "$TMP_DIR/neg_ret_local_adt.sdr" "local"

cat > "$TMP_DIR/neg_ret_local_cls.sdr" << 'EOF'
def bad(): Int -> Int = {
    let c = local cell 1;
    local (x: Int) -> x + @c
}
def main(): Void = { let _ = bad(); () }
EOF
assert_check_err "neg_ret_local_cls" "$TMP_DIR/neg_ret_local_cls.sdr" "local"

cat > "$TMP_DIR/neg_block_depth_escape.sdr" << 'EOF'
use sys.ffi.byteAt
def main(): Void = {
    let escaped = {
        let b = local stackBytes(16);
        b
    };
    let _ = byteAt(escaped, 0);
    ()
}
EOF
assert_check_err "neg_block_depth_escape" "$TMP_DIR/neg_block_depth_escape.sdr" "local"

cat > "$TMP_DIR/neg_if_depth_escape.sdr" << 'EOF'
use sys.ffi.byteAt
def main(): Void = {
    let p = if (true) {
        let b = local stackBytes(16);
        b
    } else {
        let b2 = local stackBytes(16);
        b2
    };
    let _ = byteAt(p, 0);
    ()
}
EOF
assert_check_err "neg_if_depth_escape" "$TMP_DIR/neg_if_depth_escape.sdr" "local"

cat > "$TMP_DIR/neg_store_in_cell.sdr" << 'EOF'
use sys.ffi.allocBytes
def main(): Void = {
    let slot = cell allocBytes(8);
    let b = local stackBytes(16);
    slot <- b;
    ()
}
EOF
assert_check_err "neg_store_in_cell" "$TMP_DIR/neg_store_in_cell.sdr" "local"

cat > "$TMP_DIR/neg_store_in_mutarray.sdr" << 'EOF'
use sys.ffi.allocBytes
def main(): Void = {
    let arr = arrayNew(2, allocBytes(8));
    let b = local stackBytes(16);
    arraySet(arr, 0, b);
    ()
}
EOF
assert_check_err "neg_store_in_mutarray" "$TMP_DIR/neg_store_in_mutarray.sdr" "local"

cat > "$TMP_DIR/neg_local_cls_to_global_param.sdr" << 'EOF'
def takesGlobal(f: Int -> Int): Int = f(1)
def main(): Void = {
    let c = local cell 5;
    let f = local (x: Int) -> x + @c;
    let _ = takesGlobal(f);
    ()
}
EOF
assert_check_err "neg_local_cls_to_global_param" "$TMP_DIR/neg_local_cls_to_global_param.sdr" "local"

cat > "$TMP_DIR/neg_local_cls_via_pick_to_global.sdr" << 'EOF'
def pick(b: Bool, a: Int ->[m] Int, d: Int ->[m] Int): Int ->[m] Int = if (b) a else d
def takesGlobal(f: Int -> Int): Int = f(1)
def main(): Void = {
    let c = local cell 5;
    let f0 = local (x: Int) -> x + @c;
    let f1 = pick(true, f0, f0);
    let _ = takesGlobal(f1);
    ()
}
EOF
assert_check_err "neg_local_cls_via_pick_to_global" "$TMP_DIR/neg_local_cls_via_pick_to_global.sdr" "local"

cat > "$TMP_DIR/neg_local_cls_via_poly_wrap.sdr" << 'EOF'
def takesGlobal(f: Int -> Int): Int = f(1)
def wrap(f: Int ->[m] Int): Int = takesGlobal(f)
def main(): Void = {
    let c = local cell 5;
    let _ = wrap(local (x: Int) -> x + @c);
    ()
}
EOF
assert_check_err "neg_local_cls_via_poly_wrap" "$TMP_DIR/neg_local_cls_via_poly_wrap.sdr" "local"

cat > "$TMP_DIR/neg_offset_local_escape.sdr" << 'EOF'
use sys.ffi.offset
def bad(): Ptr = {
    let b = local stackBytes(32);
    offset(b, 8)
}
def main(): Void = { let _ = bad(); () }
EOF
assert_check_err "neg_offset_local_escape" "$TMP_DIR/neg_offset_local_escape.sdr" "local"

cat > "$TMP_DIR/neg_ret_local_annot.sdr" << 'EOF'
def bad(p: local Ptr): local Ptr = p
def main(): Void = ()
EOF
assert_check_err "neg_ret_local_annot" "$TMP_DIR/neg_ret_local_annot.sdr" "local"

cat > "$TMP_DIR/neg_send_and_local_arrow.sdr" << 'EOF'
def bad(f: Int ->[Send, local] Int): Int = f(1)
def main(): Void = ()
EOF
assert_check_err "neg_send_and_local_arrow" "$TMP_DIR/neg_send_and_local_arrow.sdr" "Send"

cat > "$TMP_DIR/neg_local_send_fn.sdr" << 'EOF'
def bad(f: local (Int ->[Send] Int)): Int = f(1)
def main(): Void = ()
EOF
assert_check_err "neg_local_send_fn" "$TMP_DIR/neg_local_send_fn.sdr" "Send"

cat > "$TMP_DIR/neg_spawn_captures_local.sdr" << 'EOF'
use std.conc.{spawn, await}
use sys.ffi.byteAt
def main(): Void = {
    let b = local stackBytes(16);
    let t = spawn(() -> byteAt(b, 0));
    let _ = await(t);
    ()
}
EOF
assert_check_err "neg_spawn_captures_local" "$TMP_DIR/neg_spawn_captures_local.sdr" "Send"

# ============================================================================
# 4. Effect Row L3-Fiber / L3-CPS (`multi k`) Interaction
# ============================================================================
# 4a. Outer local crossing into L3-Fiber handler scrutinee MUST be rejected
cat > "$TMP_DIR/neg_l3_fiber_outer_local.sdr" << 'EOF'
use sys.ffi.byteAt
effect Yield {
    def step(n: Int): Int,
}
def main(): Void = {
    let b = local stackBytes(16);
    let r = match {
        let a = Yield.step(byteAt(b, 0));
        a + 1
    } {
        x -> x,
        effect Yield.step(n), k -> resumeWith(k, n + 1),
    };
    let _ = r;
    ()
}
EOF
assert_check_err "neg_l3_fiber_outer_local" "$TMP_DIR/neg_l3_fiber_outer_local.sdr" "local"

# 4b. Outer local crossing into multi-shot handler scrutinee MUST be rejected
cat > "$TMP_DIR/neg_l3_multi_outer_local.sdr" << 'EOF'
effect Amb {
    def choose(): Bool,
}
def main(): Void = {
    let c = local cell 10;
    let r = match {
        if (Amb.choose()) @c else @c + 1
    } {
        x -> x,
        effect Amb.choose(), multi k -> resumeWith(k, true) + resumeWith(k, false),
    };
    let _ = r;
    ()
}
EOF
assert_check_err "neg_l3_multi_outer_local" "$TMP_DIR/neg_l3_multi_outer_local.sdr" "local"

# 4c. `local stackBytes` live across a `multi k` yield point MUST be rejected
cat > "$TMP_DIR/neg_multi_stackbytes_yield.sdr" << 'EOF'
use sys.ffi.{setByte, byteAt}
effect Amb {
    def choose(): Bool,
}
def main(): Void = {
    let r = match {
        let b = local stackBytes(32);
        setByte(b, 0, 7);
        let add = if (Amb.choose()) 1 else 2;
        byteAt(b, 0) + add
    } {
        x -> x,
        effect Amb.choose(), multi k -> resumeWith(k, true) + resumeWith(k, false),
    };
    let _ = r;
    ()
}
EOF
if "$SIDRA_BIN" -e -o "$TMP_DIR/neg_multi_stackbytes_yield.ll" "$TMP_DIR/neg_multi_stackbytes_yield.sdr" >"$TMP_DIR/neg_multi_sb.out" 2>&1; then
    echo "FAIL [neg_multi_stackbytes_yield]: expected compilation to fail" >&2
    exit 1
fi
if ! grep -qi "multi-shot\|stack" "$TMP_DIR/neg_multi_sb.out"; then
    echo "FAIL [neg_multi_stackbytes_yield]: unexpected error:" >&2
    cat "$TMP_DIR/neg_multi_sb.out" >&2
    exit 1
fi
echo "PASS [neg_multi_stackbytes_yield]"

# 4d. `local` closure / `local cell` / `local Adt` live across `multi k` yield
#     MUST safely downgrade to GC heap and execute cleanly across replay!
cat > "$TMP_DIR/pos_multi_downgrade.sdr" << 'EOF'
use std.str.intToStr
data BigBox {
    x0: Int, x1: Int, x2: Int, x3: Int, x4: Int,
    x5: Int, x6: Int, x7: Int, x8: Int, x9: Int,
}
effect Amb {
    def choose(): Bool,
}
def main(): Void = {
    let r = match {
        let c = local cell 10;
        let bx = local BigBox { x0: 5, x1: 0, x2: 0, x3: 0, x4: 0, x5: 0, x6: 0, x7: 0, x8: 0, x9: 0 };
        let f = local (d: Int) -> { c <- @c + d; @c + bx.x0 };
        let branch = if (Amb.choose()) 1 else 2;
        f(branch)
    } {
        x -> x,
        effect Amb.choose(), multi k -> resumeWith(k, true) + resumeWith(k, false),
    };
    // First replay: c becomes 11 -> 11 + 5 = 16; second replay shares heap cell c (11 -> 13) -> 13 + 5 = 18 => 34
    printLn(intToStr(r))
}
EOF
"$SIDRA_BIN" build -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/pos_multi_downgrade$EXE_EXT" "$TMP_DIR/pos_multi_downgrade.sdr"
assert_eq "pos_multi_downgrade_native" "34" "$("$TMP_DIR/pos_multi_downgrade$EXE_EXT")"
assert_eq "pos_multi_downgrade_interp" "34" "$("$SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/pos_multi_downgrade.sdr")"

# ============================================================================
# 5. `sidra verify` Erasure Parity & `old(localVal)` Rejection
# ============================================================================
cat > "$TMP_DIR/verify_local_ok.sdr" << 'EOF'
pub verified def addLocalCell(c: local (Cell Int), n: Int): Int
    requires n >= 0 && n <= 1000 && @c >= 0 && @c <= 1000
    modifies c
    ensures r -> r == old(@c) + n && @c == r
= {
    c <- @c + n;
    @c
}

pub verified def sumLocalPair(x: Int): Int
    requires x >= 0 && x <= 100
    ensures r -> r == x * 2
= {
    let c = local cell x;
    addLocalCell(c, x)
}

def main(): Void = ()
EOF
if command -v z3 >/dev/null 2>&1; then
    "$SIDRA_BIN" verify "$TMP_DIR/verify_local_ok.sdr" >/dev/null
    echo "PASS [verify_local_ok]"
else
    assert_check_ok "verify_local_ok_check" "$TMP_DIR/verify_local_ok.sdr"
fi

cat > "$TMP_DIR/neg_verify_old_local.sdr" << 'EOF'
pub verified def badOld(p: local Ptr): Int
    ensures r -> { let _ = old(p); r == 0 }
= 0
def main(): Void = ()
EOF
assert_check_err "neg_verify_old_local" "$TMP_DIR/neg_verify_old_local.sdr" "local"

# ============================================================================
# 6. Pre-R1 Compiler Invariants:
#    - Field/param order independence
#    - 20-level diamond DAG linear complexity
#    - Cross-module `.sdri` cache consistency + J=1 vs J=4 parity
# ============================================================================
cat > "$TMP_DIR/order_indep_a.sdr" << 'EOF'
data PairA { first: Int ->[local] Int, second: Int -> Int }
def runA(f: Int ->[local] Int, g: Int -> Int): Int = {
    let p = PairA { first: f, second: g };
    (p.first)(1) + (p.second)(2)
}
def main(): Void = {
    let c = local cell 10;
    let _ = runA(local x -> x + @c, x -> x + 1);
    ()
}
EOF
cat > "$TMP_DIR/order_indep_b.sdr" << 'EOF'
data PairB { second: Int -> Int, first: Int ->[local] Int }
def runB(g: Int -> Int, f: Int ->[local] Int): Int = {
    let p = PairB { second: g, first: f };
    (p.first)(1) + (p.second)(2)
}
def main(): Void = {
    let c = local cell 10;
    let _ = runB(x -> x + 1, local x -> x + @c);
    ()
}
EOF
assert_check_ok "order_indep_a" "$TMP_DIR/order_indep_a.sdr"
assert_check_ok "order_indep_b" "$TMP_DIR/order_indep_b.sdr"

# 20-level diamond DAG of mode flows (must remain linear, never 2^20 blowup!)
cat > "$TMP_DIR/diamond_dag.sdr" << 'EOF'
def pick(c: Bool, a: Int ->[m] Int, b: Int ->[m] Int): Int ->[m] Int = if (c) a else b
def main(): Void = {
    let c = local cell 1;
    let f0 = local (x: Int) -> x + @c;
    let f1 = pick(true, f0, f0);
    let f2 = pick(false, f1, f1);
    let f3 = pick(true, f2, f2);
    let f4 = pick(false, f3, f3);
    let f5 = pick(true, f4, f4);
    let f6 = pick(false, f5, f5);
    let f7 = pick(true, f6, f6);
    let f8 = pick(false, f7, f7);
    let f9 = pick(true, f8, f8);
    let f10 = pick(false, f9, f9);
    let f11 = pick(true, f10, f10);
    let f12 = pick(false, f11, f11);
    let f13 = pick(true, f12, f12);
    let f14 = pick(false, f13, f13);
    let f15 = pick(true, f14, f14);
    let f16 = pick(false, f15, f15);
    let f17 = pick(true, f16, f16);
    let f18 = pick(false, f17, f17);
    let f19 = pick(true, f18, f18);
    let f20 = pick(false, f19, f19);
    let _ = f20(1);
    ()
}
EOF
assert_check_ok "diamond_dag_linear" "$TMP_DIR/diamond_dag.sdr"

# Cross-module `.sdri` cache consistency (cold + warm cache, J=1 & J=4)
MOD_PROJ="$TMP_DIR/sdri_local_proj"
mkdir -p "$MOD_PROJ/src"
cat > "$MOD_PROJ/sidra.toml" << 'EOF'
[package]
name = "sdri_local_proj"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$MOD_PROJ/src/helper.sdr" << 'EOF'
use sys.ffi.byteAt

pub def withLocalCb(f: Int ->[local] Int, x: Int): Int = f(x)
pub def readLocal(p: local Ptr, off: Int): Int = byteAt(p, off)
pub def bumpCell(c: local (Cell Int)): Int = { c <- @c + 1; @c }
EOF
cat > "$MOD_PROJ/src/main.sdr" << 'EOF'
use helper.{withLocalCb, readLocal, bumpCell}
use sys.ffi.setByte
use std.str.intToStr

def main(): Void = {
    let b = local stackBytes(16);
    setByte(b, 0, 20);
    let c = local cell 21;
    let r = withLocalCb(x -> x + readLocal(b, 0) + bumpCell(c), 0);
    printLn(intToStr(r))
}
EOF
(cd "$MOD_PROJ" && SIDRA_JOBS=1 "$SIDRA_BIN" check >/dev/null)
(cd "$MOD_PROJ" && SIDRA_JOBS=4 "$SIDRA_BIN" check >/dev/null)
(cd "$MOD_PROJ" && SIDRA_JOBS=1 "$SIDRA_BIN" build --runtime "$SIDRA_RUNTIME" -o "$MOD_PROJ/bin1$EXE_EXT" >/dev/null)
(cd "$MOD_PROJ" && SIDRA_JOBS=4 "$SIDRA_BIN" build --runtime "$SIDRA_RUNTIME" -o "$MOD_PROJ/bin4$EXE_EXT" >/dev/null)
assert_eq "sdri_cross_mod_j1" "42" "$("$MOD_PROJ/bin1$EXE_EXT")"
assert_eq "sdri_cross_mod_j4" "42" "$("$MOD_PROJ/bin4$EXE_EXT")"

# ============================================================================
# 7. Round 1 Review Regression Suite (P1-1..P1-6 & P2-1..P2-4)
# ============================================================================

# P1-1: `local stackBytes(n)` in non-direct-let positions (struct init, offset(), tuple, match scrutinee)
# must stay live until the enclosing lexical region exits (no premature stackrestore / lifetime.end).
cat > "$TMP_DIR/r1_p1_1_region_hoist.sdr" << 'EOF'
use sys.ffi.{offset, byteAt, setByte}
use std.str.intToStr

data Buf { Buf { p: Ptr, len: Int } }

def clobberStack(k: Int): Int = {
    let tmp = local stackBytes(k);
    let i = cell 0;
    while (@i < k) {
        setByte(tmp, @i, 199);
        i <- @i + 1
    };
    byteAt(tmp, 0)
}

def testStructBuf(n: Int): Int = {
    let b = Buf { p: local stackBytes(n), len: n };
    setByte(b.p, 0, 42);
    let _ = clobberStack(n + 64);
    byteAt(b.p, 0)
}

def testOffsetDirect(n: Int): Int = {
    let p = offset(local stackBytes(n), 8);
    setByte(p, 0, 42);
    let _ = clobberStack(n + 64);
    byteAt(p, 0)
}

def testMatchScrut(n: Int): Int = match (local stackBytes(n), 7) {
    (p, tag) -> {
        setByte(p, 0, 35);
        let _ = clobberStack(n + 64);
        byteAt(p, 0) + tag
    },
}

def testDualDynamic(n: Int): Int = {
    let a = Buf { p: local stackBytes(n), len: n };
    let b = Buf { p: local stackBytes(n), len: n };
    setByte(a.p, 0, 19);
    setByte(b.p, 0, 23);
    let _ = clobberStack(n + 64);
    byteAt(a.p, 0) + byteAt(b.p, 0)
}

def main(): Void = {
    let n = 32;
    let r1 = testStructBuf(n);
    let r2 = testOffsetDirect(n);
    let r3 = testMatchScrut(n);
    let r4 = testDualDynamic(n);
    printLn(intToStr(r1) + "|" + intToStr(r2) + "|" + intToStr(r3) + "|" + intToStr(r4))
}
EOF
"$SIDRA_BIN" build -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r1_p1_1$EXE_EXT" "$TMP_DIR/r1_p1_1_region_hoist.sdr"
assert_eq "r1_p1_1_native_o2" "42|42|42|42" "$("$TMP_DIR/r1_p1_1$EXE_EXT")"
assert_eq "r1_p1_1_interp" "42|42|42|42" "$("$SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/r1_p1_1_region_hoist.sdr")"

# P1-2: `checkTypeNotLocalBeyond` on `TyComp`, return annotation check, and `ExExit` (`boundary`)
cat > "$TMP_DIR/r1_p1_2_neg_opt_escape.sdr" << 'EOF'
use std.option.{Option, Some, None}
def bad(): Option (Int -> Int) = {
    let c = local cell 10;
    Some(local (x: Int) -> x + @c)
}
def main(): Void = ()
EOF
assert_check_err "r1_p1_2_neg_opt_escape" "$TMP_DIR/r1_p1_2_neg_opt_escape.sdr" "local"

cat > "$TMP_DIR/r1_p1_2_neg_list_escape.sdr" << 'EOF'
def bad(): Void = {
    let xs = {
        let c = local cell 10;
        [local (x: Int) -> x + @c]
    };
    let _ = xs;
    ()
}
def main(): Void = ()
EOF
assert_check_err "r1_p1_2_neg_list_escape" "$TMP_DIR/r1_p1_2_neg_list_escape.sdr" "local"

cat > "$TMP_DIR/r1_p1_2_neg_ret_annot_opt.sdr" << 'EOF'
use std.option.{Option, Some}
def bad(f: Int ->[local] Int): Option (Int ->[local] Int) = Some(f)
def main(): Void = ()
EOF
assert_check_err "r1_p1_2_neg_ret_annot_opt" "$TMP_DIR/r1_p1_2_neg_ret_annot_opt.sdr" "local"

cat > "$TMP_DIR/r1_p1_2_neg_boundary_exit.sdr" << 'EOF'
def bad(): Void = {
    let f = boundary done {
        let c = local cell 10;
        let g = local (x: Int) -> x + @c;
        exit done g
    };
    let _ = f(1);
    ()
}
def main(): Void = ()
EOF
assert_check_err "r1_p1_2_neg_boundary_exit" "$TMP_DIR/r1_p1_2_neg_boundary_exit.sdr" "local"

cat > "$TMP_DIR/r1_p1_2_pos_contravar_and_outer_boundary.sdr" << 'EOF'
use std.str.intToStr
def mkRunner(): (Int ->[local] Int) -> Int = f -> f(41)
def main(): Void = {
    let c = local cell 1;
    let f = local (x: Int) -> x + @c;
    let g = boundary done {
        if (true) exit done f;
        f
    };
    let run = mkRunner();
    printLn(intToStr(run(g)))
}
EOF
"$SIDRA_BIN" build -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r1_p1_2_pos$EXE_EXT" "$TMP_DIR/r1_p1_2_pos_contravar_and_outer_boundary.sdr"
assert_eq "r1_p1_2_pos_native" "42" "$("$TMP_DIR/r1_p1_2_pos$EXE_EXT")"

# P1-3: L3-Fiber & L3-CPS outer `local` barrier on nested tuples and ADTs
cat > "$TMP_DIR/r1_p1_3_neg_l3_tuple.sdr" << 'EOF'
effect Amb { def choose(): Bool }
def main(): Void = {
    let c = local cell 10;
    let pair = (local (x: Int) -> x + @c, 1);
    let _ = match {
        let (f, k) = pair;
        if (Amb.choose()) f(k) else f(k + 1)
    } {
        x -> x,
        effect Amb.choose(), multi k -> resumeWith(k, true) + resumeWith(k, false),
    };
    ()
}
EOF
assert_check_err "r1_p1_3_neg_l3_tuple" "$TMP_DIR/r1_p1_3_neg_l3_tuple.sdr" "Layer 3"

cat > "$TMP_DIR/r1_p1_3_neg_l3_adt.sdr" << 'EOF'
use std.option.{Some, None}
effect Amb { def choose(): Bool }
def main(): Void = {
    let c = local cell 10;
    let opt = Some(local (x: Int) -> x + @c);
    let _ = match {
        match opt {
            Some(f) -> if (Amb.choose()) f(1) else f(2),
            None -> 0,
        }
    } {
        x -> x,
        effect Amb.choose(), multi k -> resumeWith(k, true) + resumeWith(k, false),
    };
    ()
}
EOF
assert_check_err "r1_p1_3_neg_l3_adt" "$TMP_DIR/r1_p1_3_neg_l3_adt.sdr" "local"

cat > "$TMP_DIR/r1_p1_3_neg_l3_fiber_tuple.sdr" << 'EOF'
effect Ask { def ask(): Int }
def main(): Void = {
    let c = local cell 10;
    let pair = (local (x: Int) -> x + @c, 1);
    let _ = match {
        let (f, _) = pair;
        f(Ask.ask())
    } {
        x -> x,
        effect Ask.ask(), k -> resumeWith(k, 5),
    };
    ()
}
EOF
assert_check_err "r1_p1_3_neg_l3_fiber_tuple" "$TMP_DIR/r1_p1_3_neg_l3_fiber_tuple.sdr" "Layer 3"

# P1-4: `multi k` CPS downgrade for `ErCps` `TmLet` rhs (`local cell (if (Amb.choose()) ...)`)
# and nested `Some(local closure)` / `Some(local Adt)` without stack corruption or SIGBUS.
cat > "$TMP_DIR/r1_p1_4_multi_cps_downgrade.sdr" << 'EOF'
use std.option.{Some, None}
use std.str.intToStr
effect Amb { def choose(): Bool }
data Pair { Pair { a: Int, b: Int } }

def main(): Void = {
    let r1 = match {
        let c = local cell (if (Amb.choose()) 10 else 20);
        let d = if (Amb.choose()) 1 else 2;
        c <- @c + d;
        @c
    } {
        x -> x,
        effect Amb.choose(), multi k -> resumeWith(k, true) + resumeWith(k, false),
    };
    let r2 = match {
        let base = local cell 5;
        let opt = Some(local (x: Int) -> x + @base);
        let v = if (Amb.choose()) 10 else 20;
        base <- @base + 1;
        match opt {
            Some(f) -> f(v),
            None -> 0,
        }
    } {
        x -> x,
        effect Amb.choose(), multi k -> resumeWith(k, true) + resumeWith(k, false),
    };
    let r3 = match {
        let optP = Some(local Pair { a: 3, b: 4 });
        let mult = if (Amb.choose()) 2 else 5;
        match optP {
            Some(Pair { a, b }) -> (a + b) * mult,
            None -> 0,
        }
    } {
        x -> x,
        effect Amb.choose(), multi k -> resumeWith(k, true) + resumeWith(k, false),
    };
    printLn(intToStr(r1) + "|" + intToStr(r2) + "|" + intToStr(r3))
}
EOF
"$SIDRA_BIN" build -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r1_p1_4$EXE_EXT" "$TMP_DIR/r1_p1_4_multi_cps_downgrade.sdr"
R1_P1_4_NATIVE="$("$TMP_DIR/r1_p1_4$EXE_EXT")"
R1_P1_4_INTERP="$("$SIDRA_BIN" eval --no-project --no-cache - < "$TMP_DIR/r1_p1_4_multi_cps_downgrade.sdr")"
assert_eq "r1_p1_4_native_eq_interp" "$R1_P1_4_INTERP" "$R1_P1_4_NATIVE"
assert_eq "r1_p1_4_expected" "68|43|49" "$R1_P1_4_NATIVE"

# P1-5: Pattern exhaustiveness strips `$Mode` on `local` tuples and `local` ADTs
cat > "$TMP_DIR/r1_p1_5_exhaust_local.sdr" << 'EOF'
use sys.ffi.{byteAt, setByte}
use std.str.intToStr
data Box { Box { x: Int, y: String } }

def main(): Void = {
    let pair = (local stackBytes(64), 1);
    let (p, n) = pair;
    setByte(p, 0, 40);
    let b = local Box { x: 1, y: "a" };
    let v = match b {
        Box { x, y } -> x + n + byteAt(p, 0),
    };
    printLn(intToStr(v))
}
EOF
assert_check_ok "r1_p1_5_check" "$TMP_DIR/r1_p1_5_exhaust_local.sdr"
"$SIDRA_BIN" build -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r1_p1_5$EXE_EXT" "$TMP_DIR/r1_p1_5_exhaust_local.sdr"
assert_eq "r1_p1_5_native" "42" "$("$TMP_DIR/r1_p1_5$EXE_EXT")"

# P1-6: LLVM `local cell` exact `lifetime.start/end` size (`i32` -> 4, `Bool` -> 1) and no unpaired start in arg position
cat > "$TMP_DIR/r1_p1_6_local_cell_lt.sdr" << 'EOF'
use std.str.intToStr

pub def bumpLocalCell(c: local (Cell Int), d: Int): Int = {
    c <- @c + d;
    @c
}

pub def testSmallCells(): Int = {
    let ci = local cell 1i32;
    let cb = local cell true;
    ci <- @ci + 40i32;
    let base = i32ToInt(@ci);
    if (@cb) base + 1 else base
}

pub def testArgCell(d: Int): Int = bumpLocalCell(local cell 37, d)

pub def testBoundaryCell(early: Bool): Int = boundary done {
    let c = local cell 10;
    c <- @c + 32;
    if (early) exit done @c;
    @c + 100
}

def main(): Void =
    printLn(intToStr(testSmallCells()) + "|" + intToStr(testArgCell(5)) + "|" + intToStr(testBoundaryCell(true)))
EOF
"$SIDRA_BIN" -O0 -e --no-cache -o "$TMP_DIR/r1_p1_6.ll" "$TMP_DIR/r1_p1_6_local_cell_lt.sdr"
"$PYTHON" - "$TMP_DIR/r1_p1_6.ll" << 'PY'
import re, sys
ir = open(sys.argv[1]).read()

def extract_fn(name):
    m = re.search(rf'define\b[^@]*@[^\s(]*{re.escape(name)}[^\s(]*\([^)]*\)[^{{]*\{{(.*?)^\}}', ir, re.S | re.M)
    assert m, f"missing function {name}"
    return m.group(1)

small = extract_fn("testSmallCells")
assert "alloca i32" in small, f"expected alloca i32 in testSmallCells:\n{small}"
assert "alloca i1" in small, f"expected alloca i1 in testSmallCells:\n{small}"
assert "llvm.lifetime.start.p0(i64 4," in small, f"expected i64 4 lifetime.start for i32 cell:\n{small}"
assert "llvm.lifetime.end.p0(i64 4," in small, f"expected i64 4 lifetime.end for i32 cell:\n{small}"
assert "llvm.lifetime.start.p0(i64 1," in small, f"expected i64 1 lifetime.start for i1 cell:\n{small}"
assert "llvm.lifetime.end.p0(i64 1," in small, f"expected i64 1 lifetime.end for i1 cell:\n{small}"
assert "llvm.lifetime.start.p0(i64 8," not in small, f"unexpected oversized i64 8 lifetime.start in testSmallCells:\n{small}"

arg_fn = extract_fn("testArgCell")
starts = arg_fn.count("llvm.lifetime.start.p0")
ends = arg_fn.count("llvm.lifetime.end.p0")
assert starts == ends, f"unpaired lifetime markers in testArgCell: starts={starts}, ends={ends}\n{arg_fn}"

bnd_fn = extract_fn("testBoundaryCell")
assert bnd_fn.count("llvm.lifetime.start.p0") >= 1 and bnd_fn.count("llvm.lifetime.end.p0") >= 2, \
    f"expected paired lifetime.end on both normal and early-exit paths in testBoundaryCell:\n{bnd_fn}"
print("PASS [r1_p1_6_ir_lifetime_exact_and_paired]")
PY
"$SIDRA_BIN" build -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r1_p1_6$EXE_EXT" "$TMP_DIR/r1_p1_6_local_cell_lt.sdr"
assert_eq "r1_p1_6_native" "42|42|42" "$("$TMP_DIR/r1_p1_6$EXE_EXT")"

# P2-1: `sidra check` matches `-e`/`build` on `multi k` + `local stackBytes`
cat > "$TMP_DIR/r1_p2_1_neg_check_multi_sb.sdr" << 'EOF'
use sys.ffi.{byteAt, setByte}
effect Amb { def choose(): Bool }
data Buf { Buf { p: Ptr, len: Int } }
def main(): Void = {
    let _ = match {
        let b = Buf { p: local stackBytes(64), len: 64 };
        setByte(b.p, 0, 1);
        let x = if (Amb.choose()) 1 else 2;
        byteAt(b.p, 0) + x
    } {
        x -> x,
        effect Amb.choose(), multi k -> resumeWith(k, true) + resumeWith(k, false),
    };
    ()
}
EOF
assert_check_err "r1_p2_1_check_rejects_multi_sb" "$TMP_DIR/r1_p2_1_neg_check_multi_sb.sdr" "multi k"

cat > "$TMP_DIR/r1_p2_1_pos_check_after_multi_sb.sdr" << 'EOF'
use sys.ffi.{byteAt, setByte}
use std.str.intToStr
effect Amb { def choose(): Bool }
data Buf { Buf { p: Ptr, len: Int } }
def main(): Void = {
    let r = match {
        let x = if (Amb.choose()) 10 else 20;
        let b = Buf { p: local stackBytes(64), len: 64 };
        setByte(b.p, 0, x);
        byteAt(b.p, 0)
    } {
        x -> x,
        effect Amb.choose(), multi k -> resumeWith(k, true) + resumeWith(k, false),
    };
    printLn(intToStr(r))
}
EOF
assert_check_ok "r1_p2_1_check_allows_after_multi_sb" "$TMP_DIR/r1_p2_1_pos_check_after_multi_sb.sdr"
"$SIDRA_BIN" build -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/r1_p2_1_pos$EXE_EXT" "$TMP_DIR/r1_p2_1_pos_check_after_multi_sb.sdr"
assert_eq "r1_p2_1_pos_native" "30" "$("$TMP_DIR/r1_p2_1_pos$EXE_EXT")"

# P2-4: `old(f)` rejects `Int ->[local] Int`
cat > "$TMP_DIR/r1_p2_4_neg_old_local_fn.sdr" << 'EOF'
pub verified def badOldFn(f: Int ->[local] Int): Int
    ensures r -> { let _ = old(f); r == 0 }
= 0
def main(): Void = ()
EOF
assert_check_err "r1_p2_4_neg_old_local_fn" "$TMP_DIR/r1_p2_4_neg_old_local_fn.sdr" "local"

echo "All Wave 2a Send x local mode tests passed!"

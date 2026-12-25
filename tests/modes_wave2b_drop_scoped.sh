#!/bin/sh
# Wave 2b Regression Suite: Removal of legacy `ScopedPtr` / `NoScoped` / `RawPtr` / `withAlloca` / `scopedPtr*`
# Covers:
#   1. Helpful removal diagnostics + user-defined shadowing of retired names
#   2. Global-only heap container/handle/actor soundness (`$builtin.Cap($Global, v)`), direct & polymorphic
#   3. ForeignPtr -> local Ptr (and transparent newtype) auto-borrow positive & global Ptr negative
#   4. Declaration/field order independence + cross-module `.sdri` cache + `SIDRA_JOBS=1` vs `SIDRA_JOBS=4`
#   5. `sys.fs.Mmap` local escape rejection & `sidra verify` parity
set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
EXE_EXT="${EXE_EXT:-}"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_w2b.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

assert_eq() {
    local label="$1" exp="$2" got="$3"
    if [ "$exp" != "$got" ]; then
        echo "FAIL [$label]: expected '$exp', got '$got'" >&2
        exit 1
    fi
}

assert_check_err() {
    local label="$1" file="$2" pat="$3"
    set +e
    out="$("$SIDRA_BIN" check --no-project --no-cache "$file" 2>&1)"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL [$label]: expected check failure, but succeeded" >&2
        exit 1
    fi
    # Strip the file path prefix from diagnostic lines so words in filenames never falsely match.
    body="$(printf '%s\n' "$out" | sed "s|$file||g")"
    if ! printf '%s\n' "$body" | grep -qiE "$pat"; then
        echo "FAIL [$label]: expected pattern /$pat/ in diagnostic body, got:" >&2
        printf '%s\n' "$out" >&2
        exit 1
    fi
    echo "PASS [$label]"
}

# 1. Retired names fail with actionable diagnostics (when referenced as legacy API/types)
cat > "$TMP_DIR/neg_scopedptr.sdr" << 'EOF'
use sys.ffi.byteAt
def f(p: ScopedPtr): Int = byteAt(p, 0)
def main(): Void = ()
EOF
assert_check_err "w2b_neg_ScopedPtr" "$TMP_DIR/neg_scopedptr.sdr" "ScopedPtr.*Ptr|expected.*Ptr"

cat > "$TMP_DIR/neg_noscoped.sdr" << 'EOF'
def (NoScoped a) => f(x: a): a = x
def main(): Void = ()
EOF
assert_check_err "w2b_neg_NoScoped" "$TMP_DIR/neg_noscoped.sdr" "NoScoped|unknown concept"

cat > "$TMP_DIR/neg_rawptr.sdr" << 'EOF'
use sys.ffi.RawPtr
def main(): Void = ()
EOF
assert_check_err "w2b_neg_RawPtr" "$TMP_DIR/neg_rawptr.sdr" "RawPtr"

cat > "$TMP_DIR/neg_withalloca.sdr" << 'EOF'
def main(): Void = { let _ = withAlloca(16, p -> 0); () }
EOF
assert_check_err "w2b_neg_withAlloca" "$TMP_DIR/neg_withalloca.sdr" "withAlloca|stackBytes|withStack"

cat > "$TMP_DIR/neg_scopedptr_fn.sdr" << 'EOF'
def main(): Void = { let fp = foreignPtrAlloc(16); let _ = scopedPtrReadI32Le(fp, 0); () }
EOF
assert_check_err "w2b_neg_scopedPtrFn" "$TMP_DIR/neg_scopedptr_fn.sdr" "scopedPtr\*|sys\.ffi"

# 1b. User-defined shadowing of retired names is allowed!
cat > "$TMP_DIR/pos_shadow_retired.sdr" << 'EOF'
use std.str.intToStr
data ScopedPtr(Int)
concept NoScoped a { def nsVal(x: a): Int }
instance NoScoped ScopedPtr { def nsVal(ScopedPtr(n)) = n }
concept RawPtr a { def rpVal(x: a): Int }
instance RawPtr Int { def rpVal(x) = x + 1 }
def withAlloca(n: Int, f: Int -> Int): Int = f(n)
def main(): Void = {
    let sp = ScopedPtr(40);
    let r = withAlloca(1, x -> nsVal(sp) + rpVal(x));
    printLn(intToStr(r))
}
EOF
"$SIDRA_BIN" --no-project --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/pos_shadow_retired$EXE_EXT" "$TMP_DIR/pos_shadow_retired.sdr"
assert_eq "w2b_pos_shadow_retired" "42" "$("$TMP_DIR/pos_shadow_retired$EXE_EXT")"
echo "PASS [w2b_pos_shadow_retired]"

# 2. Global-only container/handle/actor soundness for `local` closures & `local Ptr` (direct & polymorphic)
cat > "$TMP_DIR/neg_local_cls_direct_cell.sdr" << 'EOF'
def main(): Void = {
    let lc = local cell 1;
    let f = local (x: Int) -> x + @lc;
    let c = cell f;
    let _ = @c;
    ()
}
EOF
assert_check_err "w2b_neg_local_cls_direct_cell" "$TMP_DIR/neg_local_cls_direct_cell.sdr" "local|escape"

cat > "$TMP_DIR/neg_local_cls_poly_cell.sdr" << 'EOF'
def makeCell(x: a): Cell a = cell x
def main(): Void = {
    let lc = local cell 1;
    let f = local (x: Int) -> x + @lc;
    let _ = makeCell(f);
    ()
}
EOF
assert_check_err "w2b_neg_local_cls_poly_cell" "$TMP_DIR/neg_local_cls_poly_cell.sdr" "local|escape"

cat > "$TMP_DIR/neg_local_cls_poly_array.sdr" << 'EOF'
def makeArr(x: a): MutArray a = arrayNew(1, x)
def main(): Void = {
    let lc = local cell 1;
    let f = (x: Int) -> x + @lc;
    let _ = makeArr(f);
    ()
}
EOF
assert_check_err "w2b_neg_local_cls_poly_array" "$TMP_DIR/neg_local_cls_poly_array.sdr" "local|escape"

cat > "$TMP_DIR/neg_local_cls_poly_pin.sdr" << 'EOF'
use sys.gc.{pin, unpin}
def wrapPin(x: a): GCHandle a = pin(x)
def main(): Void = {
    let lc = local cell 1;
    let f = (x: Int) -> x + @lc;
    let h = wrapPin(f);
    unpin(h)
}
EOF
assert_check_err "w2b_neg_local_cls_poly_pin" "$TMP_DIR/neg_local_cls_poly_pin.sdr" "local|escape"

cat > "$TMP_DIR/neg_local_ptr_poly_cell.sdr" << 'EOF'
def makeCell(x: a): Cell a = cell x
def main(): Void = {
    let p = local stackBytes(16);
    let _ = makeCell(p);
    ()
}
EOF
assert_check_err "w2b_neg_local_ptr_poly_cell" "$TMP_DIR/neg_local_ptr_poly_cell.sdr" "local|escape"

cat > "$TMP_DIR/neg_local_cls_actor.sdr" << 'EOF'
use std.conc.actorSpawn
def main(): Void = {
    let lc = local cell 1;
    let _ = actorSpawn(() -> @lc);
    ()
}
EOF
assert_check_err "w2b_neg_local_cls_actor" "$TMP_DIR/neg_local_cls_actor.sdr" "local|Send|escape"

cat > "$TMP_DIR/neg_local_actor_state.sdr" << 'EOF'
use std.conc.actorSpawn
use sys.ffi.withStack
def main(): Void = {
    let _ = withStack(8, p -> {
        let _ = actorSpawn(() -> p);
        0
    });
    ()
}
EOF
assert_check_err "w2b_neg_local_actor_state" "$TMP_DIR/neg_local_actor_state.sdr" "local|Send|escape"

cat > "$TMP_DIR/neg_local_actor_send.sdr" << 'EOF'
use std.conc.{Actor, chanNew, chanSend}
def sendLocalActor(a: Actor (local Ptr)): Void = {
    let ch = chanNew(1);
    let _ = chanSend(ch, a);
    ()
}
def main(): Void = ()
EOF
assert_check_err "w2b_neg_local_actor_send" "$TMP_DIR/neg_local_actor_send.sdr" "required for .Send \\(Actor \\(local Ptr\\)\\)."

# 3. Auto-borrow boundary: ForeignPtr -> local Ptr allowed; ForeignPtr -> global Ptr rejected
cat > "$TMP_DIR/neg_autoborrow_global_ptr.sdr" << 'EOF'
use sys.ffi.{foreignAlloc, byteAt}
def takeGlobal(p: Ptr): Int = byteAt(p, 0)
def main(): Void = {
    let fp = foreignAlloc(16);
    let _ = takeGlobal(fp);
    ()
}
EOF
assert_check_err "w2b_neg_autoborrow_global_ptr" "$TMP_DIR/neg_autoborrow_global_ptr.sdr" "Ptr|ForeignPtr|unify|mismatch"

# 4. Declaration/field order independence + cross-module .sdri cache + SIDRA_JOBS=1 vs SIDRA_JOBS=4
mkdir -p "$TMP_DIR/proj_a/src" "$TMP_DIR/proj_b/src"
cat > "$TMP_DIR/proj_a/sidra.toml" << 'EOF'
name = "w2b_order_a"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TMP_DIR/proj_a/src/bridge.sdr" << 'EOF'
use sys.ffi.{readI32Le, writeI32Le}
pub data TagA { TagA }
pub data Id a (ForeignPtr)
pub data Ref a (Ptr)
pub data RecA { a: Int, b: Ptr }
pub def readRefA(r: local (Ref TagA)): Int = match r { Ref(p) -> readI32Le(p, 0) }
pub def writeRefA(r: local (Ref TagA), v: Int): Void = match r { Ref(p) -> writeI32Le(p, 0, v) }
EOF
cat > "$TMP_DIR/proj_a/src/main.sdr" << 'EOF'
use std.str.intToStr
use sys.ffi.foreignAlloc
use bridge.{TagA, Id, readRefA, writeRefA}
def main(): Void = {
    let id: Id TagA = Id(foreignAlloc(16));
    writeRefA(id, 123);
    printLn(intToStr(readRefA(id)))
}
EOF

# Swapped declaration & field order
cat > "$TMP_DIR/proj_b/sidra.toml" << 'EOF'
name = "w2b_order_b"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TMP_DIR/proj_b/src/bridge.sdr" << 'EOF'
use sys.ffi.{readI32Le, writeI32Le}
pub def writeRefA(r: local (Ref TagA), v: Int): Void = match r { Ref(p) -> writeI32Le(p, 0, v) }
pub def readRefA(r: local (Ref TagA)): Int = match r { Ref(p) -> readI32Le(p, 0) }
pub data RecA { b: Ptr, a: Int }
pub data Ref a (Ptr)
pub data Id a (ForeignPtr)
pub data TagA { TagA }
EOF
cp "$TMP_DIR/proj_a/src/main.sdr" "$TMP_DIR/proj_b/src/main.sdr"

ABS_SIDRA="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
(cd "$TMP_DIR/proj_a" && SIDRA_JOBS=1 "$ABS_SIDRA" check && SIDRA_JOBS=4 "$ABS_SIDRA" check && "$ABS_SIDRA" build --runtime "$ABS_RT" -o "$TMP_DIR/proj_a_bin$EXE_EXT")
(cd "$TMP_DIR/proj_b" && SIDRA_JOBS=1 "$ABS_SIDRA" check && SIDRA_JOBS=4 "$ABS_SIDRA" check && "$ABS_SIDRA" build --runtime "$ABS_RT" -o "$TMP_DIR/proj_b_bin$EXE_EXT")
assert_eq "w2b_order_and_sdri_a" "123" "$("$TMP_DIR/proj_a_bin$EXE_EXT")"
assert_eq "w2b_order_and_sdri_b" "123" "$("$TMP_DIR/proj_b_bin$EXE_EXT")"
echo "PASS [w2b_order_sdri_jobs]"

# 5. Mmap local escape rejection
cat > "$TMP_DIR/neg_mmap_cell.sdr" << 'EOF'
use sys.fs.{Mmap, withMmap}
def main(): Void = {
    let c: Cell (Option Mmap) = cell None;
    let _ = withMmap("x", m -> { c <- Some(m); 0 });
    ()
}
EOF
assert_check_err "w2b_neg_mmap_cell" "$TMP_DIR/neg_mmap_cell.sdr" "local|escape"

# 6. First-class mode-polymorphic `sys.ffi.offset` (`local[m] Ptr -> local[m] Ptr`)
# Positive: direct call, let-alias (exact PR #410 P1 repro), polymorphic HOF, mode-polymorphic HOF,
# user-defined `local[m]` wrapper, and simultaneous global + local reuse.
cat > "$TMP_DIR/pos_offset_first_class.sdr" << 'EOF'
use sys.ffi.{withStack, offset, allocBytes, setByte, byteAt}
use std.str.intToStr

def apply2(f: (a, b) -> c, x: a, y: b): c = f(x, y)

def applyOff(f: (local[m] Ptr, Int) -> local[m] Ptr, p: local[m] Ptr, d: Int): local[m] Ptr = f(p, d)

def myOff(p: local[m] Ptr, d: Int): local[m] Ptr = offset(p, d)

def main(): Void = {
    let advance = offset;
    let g0: Ptr = allocBytes(8);
    let g1: Ptr = advance(g0, 2);
    let g2: Ptr = applyOff(offset, g1, 1);
    let g3: Ptr = myOff(g2, 1);
    setByte(g3, 0, 10);
    let gc: Cell Ptr = cell g3;
    let gv = byteAt(@gc, 0);

    let v1 = withStack(8, p -> {
        let q = offset(p, 1);
        setByte(q, 0, 42);
        byteAt(q, 0)
    });
    let v2 = withStack(8, p -> {
        let q = advance(p, 1);
        setByte(q, 0, 42);
        byteAt(q, 0)
    });
    let v3 = withStack(8, p -> {
        let q = apply2(offset, p, 1);
        setByte(q, 0, 42);
        byteAt(q, 0)
    });
    let v4 = withStack(8, p -> {
        let q = applyOff(offset, p, 1);
        setByte(q, 0, 42);
        byteAt(q, 0)
    });
    let v5 = withStack(8, p -> {
        let q = myOff(p, 1);
        setByte(q, 0, 42);
        byteAt(q, 0)
    });
    printLn(intToStr(gv) + "," + intToStr(v1) + "," + intToStr(v2) + "," + intToStr(v3) + "," + intToStr(v4) + "," + intToStr(v5))
}
EOF
"$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/pos_offset_first_class.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/pos_offset_first_class.sdr" -o "$TMP_DIR/pos_offset_first_class.ll"
"$SIDRA_BIN" verify --all --no-project --no-cache "$TMP_DIR/pos_offset_first_class.sdr" >/dev/null
"$SIDRA_BIN" build --no-project --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pos_offset_first_class.sdr" -o "$TMP_DIR/pos_offset_o0$EXE_EXT"
"$SIDRA_BIN" build --no-project --no-cache -O2 --runtime "$SIDRA_RUNTIME" "$TMP_DIR/pos_offset_first_class.sdr" -o "$TMP_DIR/pos_offset_o2$EXE_EXT"
assert_eq "w2b_pos_offset_first_class_o0" "10,42,42,42,42,42" "$("$TMP_DIR/pos_offset_o0$EXE_EXT")"
assert_eq "w2b_pos_offset_first_class_o2" "10,42,42,42,42,42" "$("$TMP_DIR/pos_offset_o2$EXE_EXT")"
echo "PASS [w2b_pos_offset_first_class]"

# Negative: local `offset` result cannot escape via let-alias, polymorphic HOF, mode-poly HOF, wrapper, or Cell
cat > "$TMP_DIR/neg_offset_alias_escape.sdr" << 'EOF'
use sys.ffi.{withStack, offset}
def main(): Void = {
    let advance = offset;
    let _ = withStack(8, p -> advance(p, 1));
    ()
}
EOF
assert_check_err "w2b_neg_offset_alias_escape" "$TMP_DIR/neg_offset_alias_escape.sdr" "local|escape"

cat > "$TMP_DIR/neg_offset_hof_escape.sdr" << 'EOF'
use sys.ffi.{withStack, offset}
def apply2(f: (a, b) -> c, x: a, y: b): c = f(x, y)
def main(): Void = {
    let _ = withStack(8, p -> apply2(offset, p, 1));
    ()
}
EOF
assert_check_err "w2b_neg_offset_hof_escape" "$TMP_DIR/neg_offset_hof_escape.sdr" "local|escape"

cat > "$TMP_DIR/neg_offset_modehof_cell.sdr" << 'EOF'
use sys.ffi.{withStack, offset}
def applyOff(f: (local[m] Ptr, Int) -> local[m] Ptr, p: local[m] Ptr, d: Int): local[m] Ptr = f(p, d)
def main(): Void = {
    let _ = withStack(8, p -> {
        let q = applyOff(offset, p, 1);
        let _ = cell q;
        0
    });
    ()
}
EOF
assert_check_err "w2b_neg_offset_modehof_cell" "$TMP_DIR/neg_offset_modehof_cell.sdr" "local|escape"

cat > "$TMP_DIR/neg_offset_inner_depth_escape.sdr" << 'EOF'
use sys.ffi.{withStack, offset}
def main(): Void = {
    let advance = offset;
    let _ = withStack(8, _ -> {
        let _ = withStack(8, p2 -> advance(p2, 1));
        0
    });
    ()
}
EOF
assert_check_err "w2b_neg_offset_inner_depth_escape" "$TMP_DIR/neg_offset_inner_depth_escape.sdr" "local|escape"

# 7. Multi-mode alias generalization order independence (parameter & tuple order)
cat > "$TMP_DIR/pos_multi_mode_alias_orig.sdr" << 'EOF'
use sys.ffi.{allocBytes, offset}
def first(x: local[m] Ptr, _y: local[n] Ptr): local[m] Ptr = x
def firstPair(pair: (local[m] Ptr, local[n] Ptr)): local[m] Ptr = match pair { (x, _) -> x }
def main(): Void = {
    let f = first;
    let fp = firstPair;
    let g = allocBytes(8);
    let _global1: Ptr = f(g, g);
    let _global2: Ptr = fp((g, g));
    let p = local stackBytes(8);
    let _b1 = f(p, g);
    let _b2 = f(g, p);
    let _b3 = fp((offset(p, 0), g));
    let _b4 = fp((g, offset(p, 0)));
    ()
}
EOF
cat > "$TMP_DIR/pos_multi_mode_alias_swapped.sdr" << 'EOF'
use sys.ffi.{allocBytes, offset}
def second(_y: local[n] Ptr, x: local[m] Ptr): local[m] Ptr = x
def secondPair(pair: (local[n] Ptr, local[m] Ptr)): local[m] Ptr = match pair { (_, x) -> x }
def main(): Void = {
    let f = second;
    let fp = secondPair;
    let g = allocBytes(8);
    let _global1: Ptr = f(g, g);
    let _global2: Ptr = fp((g, g));
    let p = local stackBytes(8);
    let _b1 = f(g, p);
    let _b2 = f(p, g);
    let _b3 = fp((g, offset(p, 0)));
    let _b4 = fp((offset(p, 0), g));
    ()
}
EOF
"$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/pos_multi_mode_alias_orig.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/pos_multi_mode_alias_orig.sdr" -o "$TMP_DIR/pos_multi_mode_alias_orig.ll"
"$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/pos_multi_mode_alias_swapped.sdr"
"$SIDRA_BIN" build --no-project --no-cache -O2 -e "$TMP_DIR/pos_multi_mode_alias_swapped.sdr" -o "$TMP_DIR/pos_multi_mode_alias_swapped.ll"
echo "PASS [w2b_pos_multi_mode_alias_order_indep]"

cat > "$TMP_DIR/neg_multi_mode_tuple_escape.sdr" << 'EOF'
use sys.ffi.{withStack, allocBytes, offset}
def firstPair(pair: (local[m] Ptr, local[n] Ptr)): local[m] Ptr = match pair { (x, _) -> x }
def main(): Void = {
    let fp = firstPair;
    let g = allocBytes(8);
    let _ = withStack(8, p -> fp((offset(p, 0), g)));
    ()
}
EOF
assert_check_err "w2b_neg_multi_mode_tuple_escape" "$TMP_DIR/neg_multi_mode_tuple_escape.sdr" "local|escape"

cat > "$TMP_DIR/neg_if_two_mode_vars_escape.sdr" << 'EOF'
use sys.ffi.{withStack, allocBytes, offset}
def main(): Void = {
    let g = allocBytes(8);
    let _ = withStack(8, p -> if (true) offset(g, 0) else offset(p, 0));
    ()
}
EOF
assert_check_err "w2b_neg_if_two_mode_vars_escape" "$TMP_DIR/neg_if_two_mode_vars_escape.sdr" "local|escape"

# 8. Transitive global payload constraint through closure capture on `local[m] Ptr`
cat > "$TMP_DIR/neg_local_m_closure_cell.sdr" << 'EOF'
use sys.ffi.{withStack, readI64Le}
def setter(f) = { let _ = cell f; () }
def fwd(p: local[m] Ptr): Void = setter(() -> readI64Le(p, 0))
def main(): Void = {
    let _ = withStack(8, p -> fwd(p));
    ()
}
EOF
assert_check_err "w2b_neg_local_m_closure_cell" "$TMP_DIR/neg_local_m_closure_cell.sdr" "local|escape"

echo "PASS [modes_wave2b_drop_scoped]: all Wave 2b checks passed"

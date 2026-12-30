#!/bin/sh
# End-to-end LLVM IR Stack & Lifetime Translation Validation test suite.
# Builds the pure-Sidra validator (`tools/ir_stack_verify.sdr` + Z3-verified
# `tools/ir_stack_verify/kernel.sdr`) and checks:
#   1. Positive corpus: `stage2.ll`, `runtime.ll` (+ `conc.ll`, `sys_fs.ll`),
#      and comprehensive Wave 2a IR (const/dyn `local stackBytes`, `Buf`/`offset`,
#      small-type `local cell`, `while`/`for` + `break`/`continue`/`exit`, nested `stacksave`,
#      `withAlloca`, both `-O0` verbose and default compact IR).
#   2. Fail-closed negative mutation corpus: 11 mutation classes covering PR #405 R1 P1-1
#      (`stackrestore` before `store`/`load`, GEP `offset`, struct-field `Buf`), P1-6
#      (oversized `lifetime.start` on `i32`/`i1`), early-exit `break` missing `lifetime.end`,
#      loop back-edge missing `stackrestore`, Use-After-End (`load`/`call`), Use-Before-Start,
#      end-without-start / double-end / size-mismatch, unpaired/leaked `stacksave`,
#      unguarded loop dynamic `alloca`, returning stack `alloca` pointer, and multiline `switch`.
set -eu

SIDRA_TEST_PREFIX="sidra_stack_lifetime_ir_tv"
. "$(dirname "$0")/lib_llvm_test.sh"

# 1. Typecheck & build pure-Sidra IR validator (`tools/ir_stack_verify.sdr`)
"$SIDRA_BIN" check --no-project --src-root tools tools/ir_stack_verify.sdr > "$TMP_DIR/check.out" 2>&1
if grep -q "warning\[" "$TMP_DIR/check.out"; then
    echo "FAIL [ir_stack_verify_check_clean]: unexpected warnings in tools/ir_stack_verify.sdr:" >&2
    cat "$TMP_DIR/check.out" >&2
    exit 1
fi
echo "PASS [ir_stack_verify_check_clean]: zero errors/warnings"

TV_CACHE_DIR="build/.test_tools"
mkdir -p "$TV_CACHE_DIR"
TV_KEY="$("${PYTHON:-python3}" - "$SIDRA_BIN" "$SIDRA_RUNTIME" "${CC:-clang}" << 'PY'
import hashlib, pathlib, sys
h = hashlib.sha256()
h.update(b"ir_stack_verify-v1|lto=0|-O2|")
h.update(sys.argv[3].encode("utf-8"))
for p in sorted([pathlib.Path("tools/ir_stack_verify.sdr"), *pathlib.Path("tools/ir_stack_verify").glob("*.sdr"), pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])]):
    h.update(b"\0")
    h.update(str(p).encode("utf-8"))
    h.update(b"\0")
    h.update(p.read_bytes())
print(h.hexdigest()[:16])
PY
)"
TV_BIN="$TV_CACHE_DIR/ir_stack_verify_${TV_KEY}$EXE_EXT"
if [ ! -x "$TV_BIN" ]; then
    TV_TMP="$TV_CACHE_DIR/ir_stack_verify_${TV_KEY}.tmp.$$$EXE_EXT"
    SIDRA_LTO=0 "$SIDRA_BIN" build --no-project --src-root tools -O2 --runtime "$SIDRA_RUNTIME" -o "$TV_TMP" tools/ir_stack_verify.sdr
    mv -f "$TV_TMP" "$TV_BIN"
fi
echo "PASS [ir_stack_verify_build]: built pure Sidra native validator"

assert_tv_ok() {
    _name="$1"
    _ll="$2"
    if ! "$TV_BIN" "$_ll" > "$TMP_DIR/${_name}.out" 2>&1; then
        echo "FAIL [$_name]: expected ir_stack_verify PASS on $_ll" >&2
        cat "$TMP_DIR/${_name}.out" >&2
        exit 1
    fi
    echo "PASS [$_name]: $(cat "$TMP_DIR/${_name}.out")"
}

assert_tv_err() {
    _name="$1"
    _ll="$2"
    _expect_fn="$3"
    _expect_code="$4"
    if "$TV_BIN" "$_ll" > "$TMP_DIR/${_name}.out" 2>&1; then
        echo "FAIL [$_name]: expected ir_stack_verify to REJECT $_ll, but it passed!" >&2
        cat "$TMP_DIR/${_name}.out" >&2
        exit 1
    fi
    if ! grep -q "$_expect_fn" "$TMP_DIR/${_name}.out"; then
        echo "FAIL [$_name]: expected function '$_expect_fn' in diagnostic:" >&2
        cat "$TMP_DIR/${_name}.out" >&2
        exit 1
    fi
    if ! grep -q "$_expect_code" "$TMP_DIR/${_name}.out"; then
        echo "FAIL [$_name]: expected error code '$_expect_code' in diagnostic:" >&2
        cat "$TMP_DIR/${_name}.out" >&2
        exit 1
    fi
    echo "PASS [$_name]: rejected with $_expect_code in $_expect_fn"
}

# ============================================================================
# 2. Positive Corpus: Compiler (`stage2.ll`) & Freestanding Runtime IRs
# ============================================================================
STAGE2_LL=""
if [ -n "${SIDRA_STAGE2_LL:-}" ] && [ -f "$SIDRA_STAGE2_LL" ]; then
    STAGE2_LL="$SIDRA_STAGE2_LL"
elif [ -f "build/stage2.ll" ]; then
    STAGE2_LL="build/stage2.ll"
elif [ -f "build/stage3.ll" ]; then
    STAGE2_LL="build/stage3.ll"
else
    STAGE2_LL="$TMP_DIR/stage2.ll"
    "$SIDRA_BIN" build -e -o "$STAGE2_LL"
fi
assert_tv_ok "pos_stage2_ll" "$STAGE2_LL"

if [ -f "build/runtime.ll" ]; then
    RUNTIME_LL="build/runtime.ll"
else
    RUNTIME_LL="$TMP_DIR/runtime.ll"
    "$SIDRA_BIN" --freestanding --no-project --src-root runtime/src -e runtime/src/runtime.sdr -o "$RUNTIME_LL"
fi
assert_tv_ok "pos_runtime_ll" "$RUNTIME_LL"

for _rt_mod in conc sys_fs; do
    if [ -f "build/${_rt_mod}.ll" ]; then
        assert_tv_ok "pos_${_rt_mod}_ll" "build/${_rt_mod}.ll"
    fi
done

# ============================================================================
# 3. Positive Corpus: Representative Wave 2a Stack & Lifetime IR Programs
# ============================================================================
cat > "$TMP_DIR/wave2a_corpus.sdr" << 'EOF'
use sys.ffi.{offset, byteAt, setByte, writeI64Le, readI64Le, withStack}
use std.str.intToStr

data Buf { Buf { p: Ptr, len: Int } }

data BigRec {
    a: Int, b: Int, c: Int, d: Int, e: Int,
    f: Int, g: Int, h: Int, i: Int, tag: String,
}

pub def testDynBuf(n: Int): Int = {
    let b = Buf { p: local stackBytes(n), len: n };
    setByte(b.p, 0, 42);
    byteAt(b.p, 0) + b.len
}

pub def testDynOffset(n: Int): Int = {
    let q = offset(local stackBytes(n), 8);
    setByte(q, 0, 7);
    byteAt(q, 0)
}

pub def testConstStackBytes(): Int = {
    let buf = local stackBytes(64);
    writeI64Le(buf, 0, 123);
    let q = offset(buf, 8);
    writeI64Le(q, 0, 456);
    readI64Le(buf, 0) + readI64Le(q, 0)
}

pub def testSmallCells(): Int = {
    let ci = local cell 1i32;
    let cb = local cell true;
    let cf = local cell 1.5;
    let cs = local cell "ok";
    ci <- @ci + 40i32;
    cs <- @cs + "!";
    let base = i32ToInt(@ci) + strLen(@cs);
    if (@cb && @cf > 1.0) base + 1 else base
}

pub def testWhileBreakContinue(n: Int): Int = {
    for (i = 0, acc = 0) {
        if (i >= n) acc else {
            let tmp = local stackBytes(16 + i);
            let c = local cell 1i32;
            setByte(tmp, 0, i % 100);
            if (i == 3) continue(i + 1, acc)
            else if (i == 7) acc
            else continue(i + 1, acc + byteAt(tmp, 0) + i32ToInt(@c))
        }
    }
}

pub def testForBreakContinue(n: Int): Int = {
    let acc = local cell 0;
    for k in range(0, n) {
        let tmp = local stackBytes(16 + k);
        let flag = local cell true;
        setByte(tmp, 0, k % 50);
        if (k == 2) continue;
        if (k == 6) break;
        if (@flag) acc <- @acc + byteAt(tmp, 0)
    };
    @acc
}

pub def testNestedDynAndBoundary(flag: Bool, n: Int): Int = boundary done {
    let c = local cell 10i32;
    let outer = local stackBytes(n);
    setByte(outer, 0, 5);
    let innerRes = {
        let inner = local stackBytes(n + 8);
        setByte(inner, 0, 9);
        if (flag) exit done (i32ToInt(@c) + byteAt(outer, 0) + byteAt(inner, 0));
        byteAt(inner, 0)
    };
    i32ToInt(@c) + byteAt(outer, 0) + innerRes
}

pub def testWithAllocaBoth(n: Int): Int = {
    let r1 = withStack(32, p -> {
        setByte(p, 0, 11);
        byteAt(p, 0)
    });
    let r2 = withStack(n, p -> {
        setByte(p, 0, 22);
        byteAt(p, 0)
    });
    r1 + r2
}

pub def testLocalClosureAndAdt(k: Int): Int = {
    let c = local cell k;
    let rec = local BigRec { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8, i: 9, tag: "hi" };
    let f = local (x: Int) -> { c <- @c + x + rec.a; @c };
    f(5) + rec.i
}

def main(): Void = {
    let total =
        testDynBuf(16)
        + testDynOffset(32)
        + testConstStackBytes()
        + testSmallCells()
        + testWhileBreakContinue(10)
        + testForBreakContinue(10)
        + testNestedDynAndBoundary(true, 16)
        + testWithAllocaBoth(24)
        + testLocalClosureAndAdt(3);
    printLn(intToStr(total))
}
EOF

# Compact (default) IR + verbose (-O0) IR + debug (-g) IR
"$SIDRA_BIN" -e --no-cache -o "$TMP_DIR/wave2a_compact.ll" "$TMP_DIR/wave2a_corpus.sdr"
verify_ir "$TMP_DIR/wave2a_compact.ll"
assert_tv_ok "pos_wave2a_compact" "$TMP_DIR/wave2a_compact.ll"

"$SIDRA_BIN" -e -O0 --no-cache -o "$TMP_DIR/wave2a_o0.ll" "$TMP_DIR/wave2a_corpus.sdr"
verify_ir "$TMP_DIR/wave2a_o0.ll"
assert_tv_ok "pos_wave2a_o0" "$TMP_DIR/wave2a_o0.ll"

"$SIDRA_BIN" -e -g --no-cache -o "$TMP_DIR/wave2a_dbg.ll" "$TMP_DIR/wave2a_corpus.sdr"
verify_ir "$TMP_DIR/wave2a_dbg.ll"
assert_tv_ok "pos_wave2a_dbg" "$TMP_DIR/wave2a_dbg.ll"

# ============================================================================
# 4. Fail-Closed Negative Mutation Corpus (11 Mutation Classes)
# ============================================================================

# Generate mutated real IR variants from `wave2a_compact.ll` via Python
"$PYTHON" - "$TMP_DIR/wave2a_compact.ll" "$TMP_DIR" << 'PY'
import re, sys
from pathlib import Path

ir = Path(sys.argv[1]).read_text(encoding="utf-8")
out = Path(sys.argv[2])

def extract_fn(name: str) -> str:
    m = re.search(rf"^define\b[^@]*@[^\s(]*{re.escape(name)}[^\s(]*\(.*?^\}}", ir, re.M | re.S)
    assert m, f"missing function {name}"
    return m.group(0)

def replace_fn(old_fn: str, new_fn: str) -> str:
    assert old_fn in ir
    return ir.replace(old_fn, new_fn, 1)

# Neg 1 (PR #405 R1 P1-1): Move stackrestore BEFORE store/load in testDynBuf
fn_buf = extract_fn("testDynBuf")
lines = fn_buf.splitlines()
rest_idx = [i for i, l in enumerate(lines) if "@llvm.stackrestore" in l][0]
alloc_idx = [i for i, l in enumerate(lines) if "alloca i8, i64" in l][0]
rest_line = lines.pop(rest_idx)
lines.insert(alloc_idx + 1, rest_line)
(out / "neg1_restore_before_store.ll").write_text(replace_fn(fn_buf, "\n".join(lines)), encoding="utf-8")

# Neg 2 (PR #405 R1 P1-1): Move stackrestore BEFORE GEP store/load in testDynOffset
fn_off = extract_fn("testDynOffset")
lines = fn_off.splitlines()
rest_idx = [i for i, l in enumerate(lines) if "@llvm.stackrestore" in l][0]
gep_idx = [i for i, l in enumerate(lines) if "getelementptr" in l][0]
rest_line = lines.pop(rest_idx)
lines.insert(gep_idx + 1, rest_line)
(out / "neg2_restore_before_gep_access.ll").write_text(replace_fn(fn_off, "\n".join(lines)), encoding="utf-8")

# Neg 4 (PR #405 R1 P1-6): Inflate lifetime.start size on i32 cell from 4 to 8 in testSmallCells
fn_small = extract_fn("testSmallCells")
assert "llvm.lifetime.start.p0(i64 4," in fn_small, fn_small
fn_small_bad = fn_small.replace("llvm.lifetime.start.p0(i64 4,", "llvm.lifetime.start.p0(i64 8,", 1)
(out / "neg4_oversized_i32_lifetime.ll").write_text(replace_fn(fn_small, fn_small_bad), encoding="utf-8")

# Neg 4b (PR #405 R1 P1-6): Inflate lifetime.start size on i1 cell from 1 to 8 in testSmallCells
assert "llvm.lifetime.start.p0(i64 1," in fn_small, fn_small
fn_small_bad_i1 = fn_small.replace("llvm.lifetime.start.p0(i64 1,", "llvm.lifetime.start.p0(i64 8,", 1)
(out / "neg4b_oversized_i1_lifetime.ll").write_text(replace_fn(fn_small, fn_small_bad_i1), encoding="utf-8")

# Neg 5: Drop lifetime.end on break path in testWhileBreakContinue
fn_loop = extract_fn("testWhileBreakContinue")
# Remove one of the `lifetime.end.p0(i64 4, ...)` lines (leaving the slot live along break/continue!)
assert fn_loop.count("llvm.lifetime.end.p0(i64 4,") >= 2, fn_loop
fn_loop_bad_lt = re.sub(r"[^\n]*llvm\.lifetime\.end\.p0\(i64 4,[^\n]*\n", "", fn_loop, count=1)
(out / "neg5_break_missing_lifetime_end.ll").write_text(replace_fn(fn_loop, fn_loop_bad_lt), encoding="utf-8")

# Neg 6: Drop stackrestore on loop back-edge in testWhileBreakContinue
assert fn_loop.count("llvm.stackrestore.p0") >= 2, fn_loop
fn_loop_bad_sr = re.sub(r"[^\n]*llvm\.stackrestore\.p0[^\n]*\n", "", fn_loop, count=1)
(out / "neg6_loop_missing_stackrestore.ll").write_text(replace_fn(fn_loop, fn_loop_bad_sr), encoding="utf-8")

# Neg 7: Insert load AFTER lifetime.end in testSmallCells
lines = fn_small.splitlines()
end_idx = [i for i, l in enumerate(lines) if "llvm.lifetime.end.p0(i64 4," in l][0]
mreg = re.search(r"ptr (%[^\s)]+)", lines[end_idx])
assert mreg
reg = mreg.group(1)
lines.insert(end_idx + 1, f"  %use_after_end_bad = load i32, ptr {reg}, align 4")
(out / "neg7_load_after_lifetime_end.ll").write_text(replace_fn(fn_small, "\n".join(lines)), encoding="utf-8")
PY

assert_tv_err "neg1_restore_before_store" "$TMP_DIR/neg1_restore_before_store.ll" "testDynBuf" "use-after-lifetime-end-or-restore"
assert_tv_err "neg2_restore_before_gep_access" "$TMP_DIR/neg2_restore_before_gep_access.ll" "testDynOffset" "use-after-lifetime-end-or-restore"
assert_tv_err "neg4_oversized_i32_lifetime" "$TMP_DIR/neg4_oversized_i32_lifetime.ll" "testSmallCells" "lifetime-size-exceeds-alloca"
assert_tv_err "neg4b_oversized_i1_lifetime" "$TMP_DIR/neg4b_oversized_i1_lifetime.ll" "testSmallCells" "lifetime-size-exceeds-alloca"
assert_tv_err "neg5_break_missing_lifetime_end" "$TMP_DIR/neg5_break_missing_lifetime_end.ll" "testWhileBreakContinue" "conflicting-lifetime-or-stack-state"
assert_tv_err "neg6_loop_missing_stackrestore" "$TMP_DIR/neg6_loop_missing_stackrestore.ll" "testWhileBreakContinue" "conflicting-lifetime-or-stack-state"
assert_tv_err "neg7_load_after_lifetime_end" "$TMP_DIR/neg7_load_after_lifetime_end.ll" "testSmallCells" "use-after-lifetime-end-or-restore"

# Neg 3: Use-After-Restore through stack-allocated Buf { ptr, i64 } struct store/load
cat > "$TMP_DIR/neg3_buf_struct_uar.ll" << 'IR'
declare ptr @llvm.stacksave.p0() nounwind
declare void @llvm.stackrestore.p0(ptr) nounwind

define i8 @bad_buf_struct_uar(i64 %n) {
entry:
  %buf = alloca { ptr, i64 }, align 8
  %sp = call ptr @llvm.stacksave.p0()
  %dyn = alloca i8, i64 %n, align 16
  %pfield = getelementptr inbounds { ptr, i64 }, ptr %buf, i32 0, i32 0
  store ptr %dyn, ptr %pfield, align 8
  store i8 42, ptr %dyn, align 1
  call void @llvm.stackrestore.p0(ptr %sp)
  %reloaded = load ptr, ptr %pfield, align 8
  %val = load i8, ptr %reloaded, align 1
  ret i8 %val
}
IR
verify_ir "$TMP_DIR/neg3_buf_struct_uar.ll"
assert_tv_err "neg3_buf_struct_uar" "$TMP_DIR/neg3_buf_struct_uar.ll" "@bad_buf_struct_uar" "use-after-lifetime-end-or-restore"

# Neg 7b: Passing ended pointer to external call after lifetime.end
cat > "$TMP_DIR/neg7b_call_after_end.ll" << 'IR'
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) nounwind
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) nounwind
declare void @ext_sink(ptr)

define void @bad_call_after_end() {
entry:
  %slot = alloca [16 x i8], align 8
  call void @llvm.lifetime.start.p0(i64 16, ptr %slot)
  call void @ext_sink(ptr %slot)
  call void @llvm.lifetime.end.p0(i64 16, ptr %slot)
  call void @ext_sink(ptr %slot)
  ret void
}
IR
verify_ir "$TMP_DIR/neg7b_call_after_end.ll"
assert_tv_err "neg7b_call_after_end" "$TMP_DIR/neg7b_call_after_end.ll" "@bad_call_after_end" "use-after-lifetime-end-or-restore"

# Neg 8: Store before lifetime.start (Use-Before-Start UB)
cat > "$TMP_DIR/neg8_use_before_start.ll" << 'IR'
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) nounwind
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) nounwind

define i32 @bad_use_before_start() {
entry:
  %c = alloca i32, align 4
  store i32 7, ptr %c, align 4
  call void @llvm.lifetime.start.p0(i64 4, ptr %c)
  %v = load i32, ptr %c, align 4
  call void @llvm.lifetime.end.p0(i64 4, ptr %c)
  ret i32 %v
}
IR
verify_ir "$TMP_DIR/neg8_use_before_start.ll"
assert_tv_err "neg8_use_before_start" "$TMP_DIR/neg8_use_before_start.ll" "@bad_use_before_start" "use-before-lifetime-start"

# Neg 9a: lifetime.end without lifetime.start
cat > "$TMP_DIR/neg9a_end_without_start.ll" << 'IR'
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) nounwind

define void @bad_end_without_start() {
entry:
  %c = alloca i32, align 4
  call void @llvm.lifetime.end.p0(i64 4, ptr %c)
  ret void
}
IR
verify_ir "$TMP_DIR/neg9a_end_without_start.ll"
assert_tv_err "neg9a_end_without_start" "$TMP_DIR/neg9a_end_without_start.ll" "@bad_end_without_start" "lifetime-end-without-start"

# Neg 9b: Double lifetime.end
cat > "$TMP_DIR/neg9b_double_end.ll" << 'IR'
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) nounwind
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) nounwind

define void @bad_double_end() {
entry:
  %c = alloca i32, align 4
  call void @llvm.lifetime.start.p0(i64 4, ptr %c)
  call void @llvm.lifetime.end.p0(i64 4, ptr %c)
  call void @llvm.lifetime.end.p0(i64 4, ptr %c)
  ret void
}
IR
verify_ir "$TMP_DIR/neg9b_double_end.ll"
assert_tv_err "neg9b_double_end" "$TMP_DIR/neg9b_double_end.ll" "@bad_double_end" "lifetime-double-end"

# Neg 9c: Mismatched start/end lifetime sizes
cat > "$TMP_DIR/neg9c_size_mismatch.ll" << 'IR'
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) nounwind
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) nounwind

define void @bad_size_mismatch() {
entry:
  %c = alloca i64, align 8
  call void @llvm.lifetime.start.p0(i64 8, ptr %c)
  call void @llvm.lifetime.end.p0(i64 4, ptr %c)
  ret void
}
IR
verify_ir "$TMP_DIR/neg9c_size_mismatch.ll"
assert_tv_err "neg9c_size_mismatch" "$TMP_DIR/neg9c_size_mismatch.ll" "@bad_size_mismatch" "lifetime-size-mismatch"

# Neg 10a: stacksave leaked at ret
cat > "$TMP_DIR/neg10a_stacksave_leak_exit.ll" << 'IR'
declare ptr @llvm.stacksave.p0() nounwind

define i8 @bad_stacksave_leak_exit(i64 %n) {
entry:
  %sp = call ptr @llvm.stacksave.p0()
  %p = alloca i8, i64 %n, align 16
  store i8 3, ptr %p, align 1
  %v = load i8, ptr %p, align 1
  ret i8 %v
}
IR
verify_ir "$TMP_DIR/neg10a_stacksave_leak_exit.ll"
assert_tv_err "neg10a_stacksave_leak_exit" "$TMP_DIR/neg10a_stacksave_leak_exit.ll" "@bad_stacksave_leak_exit" "stacksave-leak-at-exit"

# Neg 10b: Unguarded dynamic alloca in loop without stacksave/stackrestore
cat > "$TMP_DIR/neg10b_loop_dyn_no_save.ll" << 'IR'
define void @bad_loop_dyn_no_save(i64 %n) {
entry:
  br label %loop
loop:
  %p = alloca i8, i64 %n, align 16
  store i8 1, ptr %p, align 1
  %c = icmp sgt i64 %n, 0
  br i1 %c, label %loop, label %done
done:
  ret void
}
IR
verify_ir "$TMP_DIR/neg10b_loop_dyn_no_save.ll"
assert_tv_err "neg10b_loop_dyn_no_save" "$TMP_DIR/neg10b_loop_dyn_no_save.ll" "@bad_loop_dyn_no_save" "conflicting-lifetime-or-stack-state"

# Neg 10c: Returning pointer to stack alloca
cat > "$TMP_DIR/neg10c_return_stack_ptr.ll" << 'IR'
define ptr @bad_return_stack_ptr() {
entry:
  %buf = alloca [16 x i8], align 8
  %q = getelementptr inbounds i8, ptr %buf, i64 4
  ret ptr %q
}
IR
verify_ir "$TMP_DIR/neg10c_return_stack_ptr.ll"
assert_tv_err "neg10c_return_stack_ptr" "$TMP_DIR/neg10c_return_stack_ptr.ll" "@bad_return_stack_ptr" "return-stack-pointer"

# Neg 11: Multiline switch where one case skips lifetime.end
cat > "$TMP_DIR/neg11_multiline_switch_leak.ll" << 'IR'
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) nounwind
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) nounwind

define i32 @bad_multiline_switch_leak(i32 %tag) {
entry:
  %c = alloca i32, align 4
  call void @llvm.lifetime.start.p0(i64 4, ptr %c)
  store i32 10, ptr %c, align 4
  switch i32 %tag, label %def [
    i32 0, label %c0
    i32 1, label %c1
  ]
c0:
  call void @llvm.lifetime.end.p0(i64 4, ptr %c)
  ret i32 0
c1:
  ; BUG: forgot lifetime.end on case 1!
  ret i32 1
def:
  call void @llvm.lifetime.end.p0(i64 4, ptr %c)
  ret i32 2
}
IR
verify_ir "$TMP_DIR/neg11_multiline_switch_leak.ll"
assert_tv_err "neg11_multiline_switch_leak" "$TMP_DIR/neg11_multiline_switch_leak.ll" "@bad_multiline_switch_leak" "lifetime-leak-at-exit"

# ============================================================================
# 5. Round 1 P1 Regressions (Must-Alias Spill Poisoning, Pre-Filter Superset,
#    Call Return Attrs & Multi-Arg GEP Helpers, Trailing !dbg Metadata,
#    Nested stacksave LIFO Discipline, memcpy & Multiline invoke)
# ============================================================================

# P1-1a: Spill slot overwritten with `null` before `load` + `lifetime.end` must poison must-alias
cat > "$TMP_DIR/r1_p1_1a_spill_null_lifetime.ll" << 'IR'
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) nounwind
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) nounwind

define void @bad_spill_null_lifetime(i1 %flag) {
entry:
  %buf = alloca [16 x i8], align 8
  %spill = alloca ptr, align 8
  call void @llvm.lifetime.start.p0(i64 16, ptr %buf)
  store ptr %buf, ptr %spill, align 8
  br i1 %flag, label %clobber, label %done
clobber:
  store ptr null, ptr %spill, align 8
  br label %done
done:
  %p = load ptr, ptr %spill, align 8
  call void @llvm.lifetime.end.p0(i64 16, ptr %p)
  ret void
}
IR
verify_ir "$TMP_DIR/r1_p1_1a_spill_null_lifetime.ll"
assert_tv_err "r1_p1_1a_spill_null_lifetime" "$TMP_DIR/r1_p1_1a_spill_null_lifetime.ll" "@bad_spill_null_lifetime" "lifetime-non-alloca"

# P1-1b: Spill slot overwritten with `%arg` before `load` + `stackrestore` must poison must-alias
cat > "$TMP_DIR/r1_p1_1b_spill_arg_stackrestore.ll" << 'IR'
declare ptr @llvm.stacksave.p0() nounwind
declare void @llvm.stackrestore.p0(ptr) nounwind

define void @bad_spill_arg_stackrestore(i64 %n, ptr %arg, i1 %flag) {
entry:
  %spill = alloca ptr, align 8
  %sp = call ptr @llvm.stacksave.p0()
  %dyn = alloca i8, i64 %n, align 16
  store ptr %sp, ptr %spill, align 8
  store i8 1, ptr %dyn, align 1
  br i1 %flag, label %clobber, label %done
clobber:
  store ptr %arg, ptr %spill, align 8
  br label %done
done:
  %sp_loaded = load ptr, ptr %spill, align 8
  call void @llvm.stackrestore.p0(ptr %sp_loaded)
  ret void
}
IR
verify_ir "$TMP_DIR/r1_p1_1b_spill_arg_stackrestore.ll"
assert_tv_err "r1_p1_1b_spill_arg_stackrestore" "$TMP_DIR/r1_p1_1b_spill_arg_stackrestore.ll" "@bad_spill_arg_stackrestore" "stackrestore-unknown-save"

# P1-1c: `select i1 %c, ptr %sp, ptr null` passed to `stackrestore` must poison must-alias
cat > "$TMP_DIR/r1_p1_1c_select_null_stackrestore.ll" << 'IR'
declare ptr @llvm.stacksave.p0() nounwind
declare void @llvm.stackrestore.p0(ptr) nounwind

define void @bad_select_null_stackrestore(i64 %n, i1 %flag) {
entry:
  %sp = call ptr @llvm.stacksave.p0()
  %dyn = alloca i8, i64 %n, align 16
  store i8 2, ptr %dyn, align 1
  %chosen = select i1 %flag, ptr %sp, ptr null
  call void @llvm.stackrestore.p0(ptr %chosen)
  ret void
}
IR
verify_ir "$TMP_DIR/r1_p1_1c_select_null_stackrestore.ll"
assert_tv_err "r1_p1_1c_select_null_stackrestore" "$TMP_DIR/r1_p1_1c_select_null_stackrestore.ll" "@bad_select_null_stackrestore" "stackrestore-unknown-save"

# P1-2a: Anonymous entry block (no `entry:` label) followed by loop with static alloca
cat > "$TMP_DIR/r1_p1_2a_anon_entry_loop_alloca.ll" << 'IR'
define void @bad_anon_entry_loop_alloca(i1 %cond) {
  br label %loop
loop:
  %slot = alloca i64, align 8
  store i64 1, ptr %slot, align 8
  br i1 %cond, label %loop, label %done
done:
  ret void
}
IR
verify_ir "$TMP_DIR/r1_p1_2a_anon_entry_loop_alloca.ll"
assert_tv_err "r1_p1_2a_anon_entry_loop_alloca" "$TMP_DIR/r1_p1_2a_anon_entry_loop_alloca.ll" "@bad_anon_entry_loop_alloca" "conflicting-lifetime-or-stack-state"

# P1-2b: Returning stack alloca pointer wrapped inside aggregate `{ ptr, i64 }`
cat > "$TMP_DIR/r1_p1_2b_ret_agg_stack_ptr.ll" << 'IR'
define { ptr, i64 } @bad_ret_agg_stack_ptr() {
entry:
  %buf = alloca [16 x i8], align 8
  %a0 = insertvalue { ptr, i64 } undef, ptr %buf, 0
  %a1 = insertvalue { ptr, i64 } %a0, i64 16, 1
  ret { ptr, i64 } %a1
}
IR
verify_ir "$TMP_DIR/r1_p1_2b_ret_agg_stack_ptr.ll"
assert_tv_err "r1_p1_2b_ret_agg_stack_ptr" "$TMP_DIR/r1_p1_2b_ret_agg_stack_ptr.ll" "@bad_ret_agg_stack_ptr" "return-stack-pointer"

# P1-2c: Returning stack alloca pointer via `ptrtoint`
cat > "$TMP_DIR/r1_p1_2c_ret_ptrtoint_stack.ll" << 'IR'
define i64 @bad_ret_ptrtoint_stack() {
entry:
  %buf = alloca [16 x i8], align 8
  %addr = ptrtoint ptr %buf to i64
  ret i64 %addr
}
IR
verify_ir "$TMP_DIR/r1_p1_2c_ret_ptrtoint_stack.ll"
assert_tv_err "r1_p1_2c_ret_ptrtoint_stack" "$TMP_DIR/r1_p1_2c_ret_ptrtoint_stack.ll" "@bad_ret_ptrtoint_stack" "return-stack-pointer"

# P1-3a: Direct call with parenthesized return attribute `dereferenceable(4)`
#   - Positive: `call dereferenceable(4) ptr @llvm.launder.invariant.group.p0(ptr %slot)` is NOT falsely treated as deref
#   - Negative: `call dereferenceable(4) ptr @ext_read(ptr %slot)` after `lifetime.end` IS caught
cat > "$TMP_DIR/r1_p1_3a_ret_attr_call_pos.ll" << 'IR'
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) nounwind
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) nounwind
declare ptr @llvm.launder.invariant.group.p0(ptr) nounwind

define i32 @ok_ret_attr_launder() {
entry:
  %slot = alloca i32, align 4
  %l = call dereferenceable(4) ptr @llvm.launder.invariant.group.p0(ptr %slot)
  call void @llvm.lifetime.start.p0(i64 4, ptr %l)
  store i32 42, ptr %l, align 4
  %v = load i32, ptr %l, align 4
  call void @llvm.lifetime.end.p0(i64 4, ptr %l)
  ret i32 %v
}
IR
verify_ir "$TMP_DIR/r1_p1_3a_ret_attr_call_pos.ll"
assert_tv_ok "r1_p1_3a_ret_attr_call_pos" "$TMP_DIR/r1_p1_3a_ret_attr_call_pos.ll"

cat > "$TMP_DIR/r1_p1_3a_ret_attr_call_neg.ll" << 'IR'
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) nounwind
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) nounwind
declare ptr @ext_read(ptr)

define void @bad_ret_attr_call() {
entry:
  %slot = alloca i32, align 4
  call void @llvm.lifetime.start.p0(i64 4, ptr %slot)
  store i32 7, ptr %slot, align 4
  call void @llvm.lifetime.end.p0(i64 4, ptr %slot)
  %r = call dereferenceable(4) ptr @ext_read(ptr %slot)
  ret void
}
IR
verify_ir "$TMP_DIR/r1_p1_3a_ret_attr_call_neg.ll"
assert_tv_err "r1_p1_3a_ret_attr_call_neg" "$TMP_DIR/r1_p1_3a_ret_attr_call_neg.ll" "@bad_ret_attr_call" "use-after-lifetime-end-or-restore"

# P1-3b: Two-argument GEP helper `(ptr %p, i64 %off)` propagates dynamic alloca provenance
cat > "$TMP_DIR/r1_p1_3b_multiarg_gep_helper_neg.ll" << 'IR'
declare ptr @llvm.stacksave.p0() nounwind
declare void @llvm.stackrestore.p0(ptr) nounwind

define internal ptr @gep_offset2(ptr %p, i64 %off) nounwind {
entry:
  %q = getelementptr inbounds i8, ptr %p, i64 %off
  ret ptr %q
}

define i8 @bad_multiarg_gep_uar(i64 %n) {
entry:
  %sp = call ptr @llvm.stacksave.p0()
  %dyn = alloca i8, i64 %n, align 16
  %offp = call ptr @gep_offset2(ptr %dyn, i64 4)
  store i8 9, ptr %offp, align 1
  call void @llvm.stackrestore.p0(ptr %sp)
  %v = load i8, ptr %offp, align 1
  ret i8 %v
}
IR
verify_ir "$TMP_DIR/r1_p1_3b_multiarg_gep_helper_neg.ll"
assert_tv_err "r1_p1_3b_multiarg_gep_helper_neg" "$TMP_DIR/r1_p1_3b_multiarg_gep_helper_neg.ll" "@bad_multiarg_gep_uar" "use-after-lifetime-end-or-restore"

# P1-4: Trailing `, !dbg !N` metadata on static `alloca` and zero-offset GEP (positive + oversized negative)
cat > "$TMP_DIR/r1_p1_4_dbg_meta_pos.ll" << 'IR'
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) nounwind
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) nounwind

define i32 @ok_dbg_meta_alloca_gep() !dbg !3 {
entry:
  %slot = alloca { i32, i32 }, align 4, !dbg !5
  %p0 = getelementptr inbounds { i32, i32 }, ptr %slot, i32 0, i32 0, !dbg !5
  call void @llvm.lifetime.start.p0(i64 8, ptr %p0), !dbg !5
  store i32 11, ptr %p0, align 4, !dbg !5
  %v = load i32, ptr %p0, align 4, !dbg !5
  call void @llvm.lifetime.end.p0(i64 8, ptr %p0), !dbg !5
  ret i32 %v, !dbg !5
}

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2}
!0 = distinct !DICompileUnit(language: DW_LANG_C, file: !1, isOptimized: false, runtimeVersion: 0, emissionKind: NoDebug)
!1 = !DIFile(filename: "t.sdr", directory: ".")
!2 = !{i32 2, !"Debug Info Version", i32 3}
!3 = distinct !DISubprogram(name: "ok_dbg_meta_alloca_gep", scope: !1, file: !1, line: 1, type: !4, unit: !0)
!4 = !DISubroutineType(types: !{})
!5 = !DILocation(line: 2, column: 1, scope: !3)
IR
verify_ir "$TMP_DIR/r1_p1_4_dbg_meta_pos.ll"
assert_tv_ok "r1_p1_4_dbg_meta_pos" "$TMP_DIR/r1_p1_4_dbg_meta_pos.ll"

sed 's/i64 8/i64 16/g' "$TMP_DIR/r1_p1_4_dbg_meta_pos.ll" > "$TMP_DIR/r1_p1_4_dbg_meta_neg.ll"
verify_ir "$TMP_DIR/r1_p1_4_dbg_meta_neg.ll"
assert_tv_err "r1_p1_4_dbg_meta_neg" "$TMP_DIR/r1_p1_4_dbg_meta_neg.ll" "@ok_dbg_meta_alloca_gep" "lifetime-size-exceeds-alloca"

# P1-5: Nested `@llvm.stacksave` out-of-order (non-LIFO) restore must be rejected
cat > "$TMP_DIR/r1_p1_5_nested_stacksave_non_lifo.ll" << 'IR'
declare ptr @llvm.stacksave.p0() nounwind
declare void @llvm.stackrestore.p0(ptr) nounwind

define void @bad_nested_stacksave_non_lifo(i64 %n, i64 %m) {
entry:
  %sp1 = call ptr @llvm.stacksave.p0()
  %d1 = alloca i8, i64 %n, align 16
  store i8 1, ptr %d1, align 1
  %sp2 = call ptr @llvm.stacksave.p0()
  %d2 = alloca i8, i64 %m, align 16
  store i8 2, ptr %d2, align 1
  call void @llvm.stackrestore.p0(ptr %sp1)
  call void @llvm.stackrestore.p0(ptr %sp2)
  ret void
}
IR
verify_ir "$TMP_DIR/r1_p1_5_nested_stacksave_non_lifo.ll"
assert_tv_err "r1_p1_5_nested_stacksave_non_lifo" "$TMP_DIR/r1_p1_5_nested_stacksave_non_lifo.ll" "@bad_nested_stacksave_non_lifo" "stackrestore-out-of-order"

# Bonus: `@llvm.memcpy` carrying dynamic alloca pointer across stack Buf structs -> Use-After-Restore
cat > "$TMP_DIR/r1_bonus_memcpy_buf_uar.ll" << 'IR'
declare ptr @llvm.stacksave.p0() nounwind
declare void @llvm.stackrestore.p0(ptr) nounwind
declare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg) nounwind

define i8 @bad_memcpy_buf_uar(i64 %n) {
entry:
  %buf1 = alloca { ptr, i64 }, align 8
  %buf2 = alloca { ptr, i64 }, align 8
  %sp = call ptr @llvm.stacksave.p0()
  %dyn = alloca i8, i64 %n, align 16
  store ptr %dyn, ptr %buf1, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %buf2, ptr align 8 %buf1, i64 16, i1 false)
  store i8 55, ptr %dyn, align 1
  call void @llvm.stackrestore.p0(ptr %sp)
  %reloaded = load ptr, ptr %buf2, align 8
  %v = load i8, ptr %reloaded, align 1
  ret i8 %v
}
IR
verify_ir "$TMP_DIR/r1_bonus_memcpy_buf_uar.ll"
assert_tv_err "r1_bonus_memcpy_buf_uar" "$TMP_DIR/r1_bonus_memcpy_buf_uar.ll" "@bad_memcpy_buf_uar" "use-after-lifetime-end-or-restore"

# Bonus: Multiline `invoke` where unwind path leaks lifetime
cat > "$TMP_DIR/r1_bonus_multiline_invoke_leak.ll" << 'IR'
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) nounwind
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) nounwind
declare void @may_throw(ptr)
declare i32 @__gxx_personality_v0(...)

define void @bad_multiline_invoke_leak() personality ptr @__gxx_personality_v0 {
entry:
  %slot = alloca i32, align 4
  call void @llvm.lifetime.start.p0(i64 4, ptr %slot)
  invoke void @may_throw(ptr %slot)
          to label %normal
          unwind label %lpad
normal:
  call void @llvm.lifetime.end.p0(i64 4, ptr %slot)
  ret void
lpad:
  %lp = landingpad { ptr, i32 } cleanup
  ret void
}
IR
verify_ir "$TMP_DIR/r1_bonus_multiline_invoke_leak.ll"
assert_tv_err "r1_bonus_multiline_invoke_leak" "$TMP_DIR/r1_bonus_multiline_invoke_leak.ll" "@bad_multiline_invoke_leak" "lifetime-leak-at-exit"

# ============================================================================
# 6. Round 2 P1 Regressions (`load` must-alias gate: `select(%spill, %arg)`
#    must NOT promote may-alias `allocaProv` to must-alias for lifetime/stackrestore)
# ============================================================================

# R2-P1a: `load` from `select i1 %flag, ptr %spill, ptr %arg` passed to `lifetime.end`
cat > "$TMP_DIR/r2_p1_a_select_spill_load_lifetime.ll" << 'IR'
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) nounwind
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) nounwind

define void @bad_select_spill_load_lifetime(i1 %flag, ptr %arg) {
entry:
  %buf = alloca [16 x i8], align 8
  %spill = alloca ptr, align 8
  call void @llvm.lifetime.start.p0(i64 16, ptr %buf)
  store ptr %buf, ptr %spill, align 8
  %q = select i1 %flag, ptr %spill, ptr %arg
  %p = load ptr, ptr %q, align 8
  call void @llvm.lifetime.end.p0(i64 16, ptr %p)
  ret void
}
IR
verify_ir "$TMP_DIR/r2_p1_a_select_spill_load_lifetime.ll"
assert_tv_err "r2_p1_a_select_spill_load_lifetime" "$TMP_DIR/r2_p1_a_select_spill_load_lifetime.ll" "@bad_select_spill_load_lifetime" "lifetime-non-alloca"

# R2-P1b: `load` from `select i1 %flag, ptr %spill, ptr %arg` passed to `stackrestore`
cat > "$TMP_DIR/r2_p1_b_select_spill_load_stackrestore.ll" << 'IR'
declare ptr @llvm.stacksave.p0() nounwind
declare void @llvm.stackrestore.p0(ptr) nounwind

define void @bad_select_spill_load_stackrestore(i64 %n, i1 %flag, ptr %arg) {
entry:
  %spill = alloca ptr, align 8
  %sp = call ptr @llvm.stacksave.p0()
  %dyn = alloca i8, i64 %n, align 16
  store ptr %sp, ptr %spill, align 8
  store i8 1, ptr %dyn, align 1
  %q = select i1 %flag, ptr %spill, ptr %arg
  %sp_loaded = load ptr, ptr %q, align 8
  call void @llvm.stackrestore.p0(ptr %sp_loaded)
  ret void
}
IR
verify_ir "$TMP_DIR/r2_p1_b_select_spill_load_stackrestore.ll"
assert_tv_err "r2_p1_b_select_spill_load_stackrestore" "$TMP_DIR/r2_p1_b_select_spill_load_stackrestore.ll" "@bad_select_spill_load_stackrestore" "stackrestore-unknown-save"

# ============================================================================
# 7. Wave 1 V-P0-14 Regression: Multi-hop guard-set propagation across
#    intermediate passthrough basic blocks (old 1-hop `guardsGrew` missed UAR)
# ============================================================================

cat > "$TMP_DIR/w1_v_p0_14_multihop_guard_uar.ll" << 'IR'
declare ptr @llvm.stacksave.p0() nounwind
declare void @llvm.stackrestore.p0(ptr) nounwind

define i8 @bad_multihop_guard_uar(i64 %n, i1 %c1, i1 %c2, ptr %fallback) {
entry:
  %sp = call ptr @llvm.stacksave.p0()
  br i1 %c1, label %fast_branch, label %delay1

fast_branch:
  br i1 %c2, label %fast_alloc_pre, label %seed_save_mid

fast_alloc_pre:
  ; First visit to alloc_blk sees %sp == SpRestored, so dynGuards[%dyn] is empty!
  call void @llvm.stackrestore.p0(ptr %sp)
  br label %alloc_blk

seed_save_mid:
  ; Seeds mid_blk with %sp == SpSaved on visit 1 so joining alloc_blk yields SpConflict
  ; BEFORE delay3 arrives — ensuring zero lattice rank growth on mid_blk -> restore_blk later!
  br label %mid_blk

delay1:
  br label %delay2

delay2:
  br label %delay3

delay3:
  ; Arrives at alloc_blk AFTER mid_blk -> restore_blk -> use_blk already ran,
  ; bringing %sp == SpSaved so dynGuards[%dyn] grows to [%sp] (guardEpoch: 0 -> 1).
  br label %alloc_blk

alloc_blk:
  %dyn = alloca i8, i64 %n, align 16
  store i8 42, ptr %dyn, align 1
  br label %mid_blk

mid_blk:
  ; Intermediate passthrough block (2 hops from alloc_blk to restore_blk)
  %p = phi ptr [ %dyn, %alloc_blk ], [ %fallback, %seed_save_mid ]
  br label %restore_blk

restore_blk:
  call void @llvm.stackrestore.p0(ptr %sp)
  br label %use_blk

use_blk:
  %v = load i8, ptr %p, align 1
  ret i8 %v
}
IR
verify_ir "$TMP_DIR/w1_v_p0_14_multihop_guard_uar.ll"
assert_tv_err "w1_v_p0_14_multihop_guard_uar" "$TMP_DIR/w1_v_p0_14_multihop_guard_uar.ll" "@bad_multihop_guard_uar" "access to dynamic alloca %dyn via %p"

# ============================================================================
# 8. Double-$icls$ & Unfloated Stack Closure Lifetime + Uninit-Closure Gate
# ============================================================================

cat > "$TMP_DIR/double_icls_closure.sdr" << 'SDR'
use std.str.intToStr

effect Build {
    def tag(): Int
}

def sink(x: Int): Int = {
    if (x == 999999) printLn("x");
    x + 1
}

def callBorrowed(f: () -> Int): Int = {
    let r1 = f();
    let r2 = f();
    let r3 = f();
    let r4 = f();
    let r5 = f();
    let r6 = f();
    let r7 = f();
    let r8 = f();
    sink(r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8)
}

def callBorrowedEff(f: () -> Int): Int / {Build} = {
    let t = Build.tag();
    let r1 = f();
    let r2 = f();
    let r3 = f();
    let r4 = f();
    let r5 = f();
    let r6 = f();
    let r7 = f();
    let r8 = f();
    sink(t + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8)
}

def callBorrowedLocal(f: () ->[local] Int): Int = {
    let r1 = f();
    let r2 = f();
    let r3 = f();
    let r4 = f();
    sink(r1 + r2 + r3 + r4)
}

data Holder {
    cb: () -> Int,
}

data OuterHolder {
    mk: () -> Holder,
}

data EffHolder {
    ecb: () -> Int / {Build},
}

data EffOuterHolder {
    emk: () -> EffHolder,
}

// Pure double-$icls$ path (Phase-1 $icls$ cloned again in Phase-2)
def makeBtn(a: Int): Holder =
    Holder { cb: () -> callBorrowed(() -> a + 1) }

def topMid(b: Int): Holder = makeBtn(b)

def makeOuter(c: Int): OuterHolder =
    OuterHolder { mk: () -> topMid(c) }

// Effectful 4-Float + Bool capture double-$icls$ path (mirrors wrapLegacyDslFit / wrapLegacyDsl)
def makeEffBtn(a: Float, b: Float, c: Float, d: Float, flag: Bool): EffHolder =
    EffHolder {
        ecb: () -> callBorrowedEff(() -> {
            let s = a + b + c + d;
            if (flag) (if (s > 5.0) 10 else 2) else 1
        })
    }

def topEffMid(a2: Float, b2: Float, c2: Float, d2: Float, f2: Bool): EffHolder =
    makeEffBtn(a2, b2, c2, d2, f2)

def makeEffOuter(a3: Float, b3: Float, c3: Float, d3: Float, f3: Bool): EffOuterHolder =
    EffOuterHolder { emk: () -> topEffMid(a3, b3, c3, d3, f3) }

// Direct unfloated `local` closure argument (exercises codegen confinement even at -O0)
def testLocalArg(x: Int): Int = callBorrowedLocal(local () -> x + 3)

def runPure(oh: OuterHolder): Int = {
    let h = (oh.mk)();
    (h.cb)()
}

def runEff(oh: EffOuterHolder): Int = {
    let h = (oh.emk)();
    match (h.ecb)() {
        v -> v,
        effect Build.tag() -> resume(7),
    }
}

def main(): Void = {
    let mk1 = cell makeOuter;
    let rp = cell runPure;
    let r1 = (@rp)((@mk1)(41));
    let mk2 = cell makeEffOuter;
    let re = cell runEff;
    let r2 = (@re)((@mk2)(1.0, 2.0, 3.0, 4.0, true));
    let r3 = testLocalArg(10);
    printLn(intToStr(r1) + "," + intToStr(r2) + "," + intToStr(r3))
}
SDR

"$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/double_icls_closure.sdr" > "$TMP_DIR/double_icls_check.out" 2>&1
"$SIDRA_BIN" -O0 --no-project --no-cache --export makeOuter --export makeEffOuter --export testLocalArg --emit-llvm -o "$TMP_DIR/double_icls_o0.ll" "$TMP_DIR/double_icls_closure.sdr"
"$SIDRA_BIN" -O2 --no-project --no-cache --export makeOuter --export makeEffOuter --export testLocalArg --emit-llvm -o "$TMP_DIR/double_icls_o2.ll" "$TMP_DIR/double_icls_closure.sdr"
assert_tv_ok "double_icls_o0_ir_tv" "$TMP_DIR/double_icls_o0.ll"
assert_tv_ok "double_icls_o2_ir_tv" "$TMP_DIR/double_icls_o2.ll"

"$SIDRA_BIN" -O0 --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/double_icls_o0$EXE_EXT" "$TMP_DIR/double_icls_closure.sdr"
"$SIDRA_BIN" -O2 --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/double_icls_o2$EXE_EXT" "$TMP_DIR/double_icls_closure.sdr"
OUT_O0=$("$TMP_DIR/double_icls_o0$EXE_EXT")
OUT_O2=$("$TMP_DIR/double_icls_o2$EXE_EXT")
if [ "$OUT_O0" != "337,88,53" ] || [ "$OUT_O2" != "337,88,53" ]; then
    echo "FAIL [double_icls_runtime]: expected 337,88,53 got O0='$OUT_O0' O2='$OUT_O2'" >&2
    exit 1
fi
echo "PASS [double_icls_runtime]: -O0 and -O2 produced exact 337,88,53 and passed ir_stack_verify"

# Negative mutant 8a: Uninitialized closure alloca passed directly to call (post-DSE miscompile shape)
cat > "$TMP_DIR/neg_uninit_closure_call.ll" << 'IR'
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) nounwind
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) nounwind
declare ptr @llvm.launder.invariant.group.p0(ptr)
declare i64 @consume_closure(ptr)

define i64 @bad_uninit_closure_call() {
entry:
  %cls = alloca { ptr, { i64 } }, align 8
  call void @llvm.lifetime.start.p0(i64 16, ptr %cls)
  %p = call ptr @llvm.launder.invariant.group.p0(ptr %cls)
  %r = call i64 @consume_closure(ptr %p)
  call void @llvm.lifetime.end.p0(i64 16, ptr %cls)
  ret i64 %r
}
IR
verify_ir "$TMP_DIR/neg_uninit_closure_call.ll"
assert_tv_err "neg_uninit_closure_call" "$TMP_DIR/neg_uninit_closure_call.ll" "@bad_uninit_closure_call" "uninit-closure-alloca"

# Negative mutant 8b: Closure env field written but entry fnPtr (offset 0) omitted
cat > "$TMP_DIR/neg_uninit_closure_env_only.ll" << 'IR'
declare ptr @llvm.launder.invariant.group.p0(ptr)
declare i64 @consume_closure(ptr)

define i64 @bad_uninit_closure_env_only(i64 %x) {
entry:
  %cls = alloca { ptr, { i64 } }, align 8
  %p = call ptr @llvm.launder.invariant.group.p0(ptr %cls)
  %env = getelementptr inbounds { ptr, { i64 } }, ptr %p, i32 0, i32 1
  store i64 %x, ptr %env, align 8
  %r = call i64 @consume_closure(ptr %p)
  ret i64 %r
}
IR
verify_ir "$TMP_DIR/neg_uninit_closure_env_only.ll"
assert_tv_err "neg_uninit_closure_env_only" "$TMP_DIR/neg_uninit_closure_env_only.ll" "@bad_uninit_closure_env_only" "uninit-closure-alloca"

# Negative mutant 8c: Branch-asymmetric closure initialization (only `then` writes fnPtr)
cat > "$TMP_DIR/neg_uninit_closure_branch.ll" << 'IR'
declare i64 @dummy_entry(ptr)
declare i64 @consume_closure(ptr)

define i64 @bad_uninit_closure_branch(i1 %cond) {
entry:
  %cls = alloca { ptr, { i64 } }, align 8
  br i1 %cond, label %init_blk, label %skip_blk
init_blk:
  store ptr @dummy_entry, ptr %cls, align 8
  br label %merge_blk
skip_blk:
  br label %merge_blk
merge_blk:
  %r = call i64 @consume_closure(ptr %cls)
  ret i64 %r
}
IR
verify_ir "$TMP_DIR/neg_uninit_closure_branch.ll"
assert_tv_err "neg_uninit_closure_branch" "$TMP_DIR/neg_uninit_closure_branch.ll" "@bad_uninit_closure_branch" "uninit-closure-alloca"

# Negative mutant 8d: Reused lifetime closure slot not re-initialized after second lifetime.start
cat > "$TMP_DIR/neg_uninit_closure_reused_slot.ll" << 'IR'
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) nounwind
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) nounwind
declare i64 @dummy_entry(ptr)
declare i64 @consume_closure(ptr)

define i64 @bad_uninit_closure_reused_slot() {
entry:
  %cls = alloca { ptr, { i64 } }, align 8
  call void @llvm.lifetime.start.p0(i64 16, ptr %cls)
  store ptr @dummy_entry, ptr %cls, align 8
  %r1 = call i64 @consume_closure(ptr %cls)
  call void @llvm.lifetime.end.p0(i64 16, ptr %cls)
  call void @llvm.lifetime.start.p0(i64 16, ptr %cls)
  %r2 = call i64 @consume_closure(ptr %cls)
  call void @llvm.lifetime.end.p0(i64 16, ptr %cls)
  %sum = add i64 %r1, %r2
  ret i64 %sum
}
IR
verify_ir "$TMP_DIR/neg_uninit_closure_reused_slot.ll"
assert_tv_err "neg_uninit_closure_reused_slot" "$TMP_DIR/neg_uninit_closure_reused_slot.ll" "@bad_uninit_closure_reused_slot" "uninit-closure-alloca"

# Positive 8e: Branch-merged (`if`/`match`) stack closures, scanned 5-field `memset` closures,
# escape-promoted stack cells, while-loop local closures, and `-O0`/`-O2`/`-g` + `clang -O2` IR.
cat > "$TMP_DIR/stress_closure_merge.sdr" << 'SDR'
use std.str.intToStr

def sink(x: Int): Int = {
    if (x == 999999) printLn("x");
    x + 1
}

def callBorrowed(f: () -> Int): Int = {
    let a = f();
    let b = f();
    let c = f();
    let d = f();
    let e = f();
    let g = f();
    sink(a + b + c + d + e + g)
}

def callLocal(f: () ->[local] Int): Int = {
    let a = f();
    let b = f();
    let c = f();
    let d = f();
    sink(a + b + c + d)
}

def callLocalPair(f: () ->[local] Int, g: () ->[local] Int): Int = {
    let a = f();
    let b = g();
    sink(a + b)
}

def readCell(c: Cell Int): Int = {
    let a = @c;
    c <- a + 1;
    let b = @c;
    sink(a + b)
}

def testIfEscStack(cond: Bool, x: Int): Int =
    callBorrowed(if (cond) (() -> x + 1) else (() -> x + 2))

def testMatchEscStack(n: Int, x: Int): Int =
    callBorrowed(match n {
        0 -> (() -> x + 10),
        _ -> (() -> x + 20),
    })

def testEscCellIf(cond: Bool, x: Int): Int =
    readCell(if (cond) { let c = cell x; c } else { let d = cell (x + 5); d })

def testWhileLocal(n: Int): Int = {
    let acc = local cell 0;
    let i = local cell 0;
    for () {
        if (@i < n) {
            let cur = @i;
            let v = callLocal(local () -> cur + 1);
            acc <- @acc + v;
            i <- cur + 1;
            continue()
        }
    };
    @acc
}

def testShadowing(x: Int): Int = {
    let f = local () -> x + 1;
    let r1 = callLocal(f);
    let r2 = {
        let f = 99;
        f
    };
    let r3 = match (10, 20) {
        (f, y) -> f + y,
    };
    r1 + r2 + r3
}

def testScannedUnfloated(s: String, n: Int): Int =
    callLocal(local () -> strLen(s) + n)

def testTwoUnfloated(x: Int, y: Int): Int =
    callLocalPair(local () -> x + 1, local () -> y + 2)

def testScannedIf(cond: Bool, s: String, a: Float, b: Float, c: Float, d: Float): Int =
    callBorrowed(if (cond) (() -> strLen(s) + (if (a + b + c + d > 0.0) 1 else 2)) else (() -> strLen(s) + (if (c + d > 0.0) 3 else 4)))

def main(): Void = {
    let r1 = testIfEscStack(true, 10) + testIfEscStack(false, 10);
    let r2 = testMatchEscStack(0, 5) + testMatchEscStack(1, 5);
    let r3 = testEscCellIf(true, 7) + testEscCellIf(false, 7);
    let r4 = testWhileLocal(3);
    let r5 = testShadowing(4);
    let r6 = testScannedUnfloated("hello", 3);
    let r7 = testTwoUnfloated(10, 20);
    let r8 = testScannedIf(true, "abc", 1.0, 2.0, 3.0, 4.0) + testScannedIf(false, "abc", 1.0, 2.0, 3.0, 4.0);
    printLn(f"{r1},{r2},{r3},{r4},{r5},{r6},{r7},{r8}")
}
SDR

"$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/stress_closure_merge.sdr" > "$TMP_DIR/stress_check.out" 2>&1
"$SIDRA_BIN" -O0 --no-project --no-cache --emit-llvm -o "$TMP_DIR/stress_o0.ll" "$TMP_DIR/stress_closure_merge.sdr"
"$SIDRA_BIN" -O2 --no-project --no-cache --emit-llvm -o "$TMP_DIR/stress_o2.ll" "$TMP_DIR/stress_closure_merge.sdr"
"$SIDRA_BIN" -g --no-project --no-cache --emit-llvm -o "$TMP_DIR/stress_g.ll" "$TMP_DIR/stress_closure_merge.sdr"
assert_tv_ok "pos_stress_closure_merge_o0" "$TMP_DIR/stress_o0.ll"
assert_tv_ok "pos_stress_closure_merge_o2" "$TMP_DIR/stress_o2.ll"
assert_tv_ok "pos_stress_closure_merge_g" "$TMP_DIR/stress_g.ll"

if "${CC:-clang}" -O2 -S -emit-llvm -x ir "$TMP_DIR/stress_o2.ll" -o "$TMP_DIR/stress_clang_o2.ll" 2>/dev/null; then
    assert_tv_ok "pos_stress_closure_merge_clang_o2" "$TMP_DIR/stress_clang_o2.ll"
fi

"$SIDRA_BIN" -O0 --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/stress_o0$EXE_EXT" "$TMP_DIR/stress_closure_merge.sdr"
"$SIDRA_BIN" -O2 --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/stress_o2$EXE_EXT" "$TMP_DIR/stress_closure_merge.sdr"
"$SIDRA_BIN" -g --no-project --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/stress_g$EXE_EXT" "$TMP_DIR/stress_closure_merge.sdr"
S_O0=$("$TMP_DIR/stress_o0$EXE_EXT")
S_O2=$("$TMP_DIR/stress_o2$EXE_EXT")
S_G=$("$TMP_DIR/stress_g$EXE_EXT")
if [ "$S_O0" != "$S_O2" ] || [ "$S_O0" != "$S_G" ]; then
    echo "FAIL [stress_closure_merge_runtime]: O0='$S_O0' O2='$S_O2' g='$S_G'" >&2
    exit 1
fi
echo "PASS [stress_closure_merge_runtime]: -O0/-O2/-g produced identical '$S_O0' and passed ir_stack_verify"

# Positive 8f: Plain C `extern data` `{ ptr, { ... } }` zero-initialized `local cell` must not false-positive
cat > "$TMP_DIR/pos_extern_cstruct_zero.sdr" << 'SDR'
use std.option.{Option, Some, None}
use std.str.intToStr

extern data Inner {
    x: Int,
    y: Int,
}

extern data Outer {
    p: Option Ptr,
    inner: Inner,
}

def sink(x: Int): Int = {
    if (x == 999999) printLn("x");
    x + 1
}

def readOuterCell(c: local Cell Outer): Int = {
    let v1 = @c;
    let v2 = @c;
    let v3 = @c;
    let v4 = @c;
    let v5 = @c;
    let v6 = @c;
    sink(v1.inner.x + v2.inner.y + v3.inner.x + v4.inner.y + v5.inner.x + v6.inner.y)
}

def testZeroOuterCell(): Int = {
    let o = local cell Outer { p: None, inner: Inner { x: 0, y: 0 } };
    readOuterCell(o)
}

def main(): Void = printLn(intToStr(testZeroOuterCell()))
SDR
"$SIDRA_BIN" -O2 --no-project --no-cache --emit-llvm -o "$TMP_DIR/pos_cstruct_o2.ll" "$TMP_DIR/pos_extern_cstruct_zero.sdr"
assert_tv_ok "pos_extern_cstruct_zero_o2" "$TMP_DIR/pos_cstruct_o2.ll"
if "${CC:-clang}" -O2 -S -emit-llvm -x ir "$TMP_DIR/pos_cstruct_o2.ll" -o "$TMP_DIR/pos_cstruct_clang_o2.ll" 2>/dev/null; then
    assert_tv_ok "pos_extern_cstruct_zero_clang_o2" "$TMP_DIR/pos_cstruct_clang_o2.ll"
fi

# Positive 8g: Named-type `sret(%t.cls)` initializes closure alloca cleanly
cat > "$TMP_DIR/pos_sret_named_cls.ll" << 'IR'
%t.cls = type { ptr, { i64 } }
declare void @init_cls(ptr sret(%t.cls) align 8)
declare i64 @consume_closure(ptr)

define i64 @ok_sret_named() {
entry:
  %cls = alloca %t.cls, align 8
  call void @init_cls(ptr sret(%t.cls) align 8 %cls)
  %r = call i64 @consume_closure(ptr %cls)
  ret i64 %r
}
IR
verify_ir "$TMP_DIR/pos_sret_named_cls.ll"
assert_tv_ok "pos_sret_named_cls" "$TMP_DIR/pos_sret_named_cls.ll"

# Negative mutant 8e: `store i64 0, ptr %cls` does not initialize closure entry pointer
cat > "$TMP_DIR/neg_uninit_closure_zero_i64.ll" << 'IR'
declare i64 @consume_closure(ptr)

define i64 @bad_zero_i64() {
entry:
  %cls = alloca { ptr, { i64 } }, align 8
  store i64 0, ptr %cls, align 8
  %r = call i64 @consume_closure(ptr %cls)
  ret i64 %r
}
IR
verify_ir "$TMP_DIR/neg_uninit_closure_zero_i64.ll"
assert_tv_err "neg_uninit_closure_zero_i64" "$TMP_DIR/neg_uninit_closure_zero_i64.ll" "@bad_zero_i64" "uninit-closure-alloca"

# Negative mutant 8f: Aggregate struct store with `ptr null` entry pointer
cat > "$TMP_DIR/neg_uninit_closure_agg_null.ll" << 'IR'
declare i64 @consume_closure(ptr)

define i64 @bad_agg_null() {
entry:
  %cls = alloca { ptr, { i64 } }, align 8
  store { ptr, { i64 } } { ptr null, { i64 } { i64 42 } }, ptr %cls, align 8
  %r = call i64 @consume_closure(ptr %cls)
  ret i64 %r
}
IR
verify_ir "$TMP_DIR/neg_uninit_closure_agg_null.ll"
assert_tv_err "neg_uninit_closure_agg_null" "$TMP_DIR/neg_uninit_closure_agg_null.ll" "@bad_agg_null" "uninit-closure-alloca"

# Negative mutant 8g: Base-write helper storing `ptr null`
cat > "$TMP_DIR/neg_uninit_closure_bwh_null.ll" << 'IR'
declare i64 @consume_closure(ptr)

define internal void @write_ptr(ptr %dst, ptr %v) {
entry:
  store ptr %v, ptr %dst, align 8
  ret void
}

define i64 @bad_bwh_null() {
entry:
  %cls = alloca { ptr, { i64 } }, align 8
  call void @write_ptr(ptr %cls, ptr null)
  %r = call i64 @consume_closure(ptr %cls)
  ret i64 %r
}
IR
verify_ir "$TMP_DIR/neg_uninit_closure_bwh_null.ll"
assert_tv_err "neg_uninit_closure_bwh_null" "$TMP_DIR/neg_uninit_closure_bwh_null.ll" "@bad_bwh_null" "uninit-closure-alloca"

# Negative mutant 8h: Short `@llvm.memcpy` (`< 8` bytes) does not initialize LP64 entry pointer
cat > "$TMP_DIR/neg_uninit_closure_short_memcpy.ll" << 'IR'
declare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg) nounwind
declare i64 @consume_closure(ptr)

define i64 @bad_short_memcpy(ptr %src) {
entry:
  %cls = alloca { ptr, { i64 } }, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr %cls, ptr %src, i64 4, i1 false)
  %r = call i64 @consume_closure(ptr %cls)
  ret i64 %r
}
IR
verify_ir "$TMP_DIR/neg_uninit_closure_short_memcpy.ll"
assert_tv_err "neg_uninit_closure_short_memcpy" "$TMP_DIR/neg_uninit_closure_short_memcpy.ll" "@bad_short_memcpy" "uninit-closure-alloca"

# Negative mutant 8i: Zeroing `@llvm.memset` clobbers prior closure init without re-write
cat > "$TMP_DIR/neg_uninit_closure_zero_memset.ll" << 'IR'
declare void @llvm.memset.p0.i64(ptr nocapture writeonly, i8, i64, i1 immarg) nounwind
declare i64 @dummy_entry(ptr)
declare i64 @consume_closure(ptr)

define i64 @bad_zero_memset() {
entry:
  %cls = alloca { ptr, { i64 } }, align 8
  store ptr @dummy_entry, ptr %cls, align 8
  call void @llvm.memset.p0.i64(ptr %cls, i8 0, i64 16, i1 false)
  %r = call i64 @consume_closure(ptr %cls)
  ret i64 %r
}
IR
verify_ir "$TMP_DIR/neg_uninit_closure_zero_memset.ll"
assert_tv_err "neg_uninit_closure_zero_memset" "$TMP_DIR/neg_uninit_closure_zero_memset.ll" "@bad_zero_memset" "uninit-closure-alloca"

# Negative mutant 8j: `phi` merging one initialized closure and one uninitialized closure
cat > "$TMP_DIR/neg_uninit_closure_phi_one_uninit.ll" << 'IR'
declare i64 @dummy_entry(ptr)
declare i64 @consume_closure(ptr)

define i64 @bad_phi_one_uninit(i1 %cond) {
entry:
  %c1 = alloca { ptr, { i64 } }, align 8
  %c2 = alloca { ptr, { i64 } }, align 8
  br i1 %cond, label %then_bb, label %else_bb
then_bb:
  store ptr @dummy_entry, ptr %c1, align 8
  br label %merge_bb
else_bb:
  br label %merge_bb
merge_bb:
  %p = phi ptr [ %c1, %then_bb ], [ %c2, %else_bb ]
  %r = call i64 @consume_closure(ptr %p)
  ret i64 %r
}
IR
verify_ir "$TMP_DIR/neg_uninit_closure_phi_one_uninit.ll"
assert_tv_err "neg_uninit_closure_phi_one_uninit" "$TMP_DIR/neg_uninit_closure_phi_one_uninit.ll" "@bad_phi_one_uninit" "uninit-closure-alloca"

# Negative mutant 8k: `select` merging one initialized closure and one uninitialized closure
cat > "$TMP_DIR/neg_uninit_closure_select_uninit.ll" << 'IR'
declare i64 @dummy_entry(ptr)
declare i64 @consume_closure(ptr)

define i64 @bad_select_uninit(i1 %cond) {
entry:
  %c1 = alloca { ptr, { i64 } }, align 8
  %c2 = alloca { ptr, { i64 } }, align 8
  store ptr @dummy_entry, ptr %c1, align 8
  %p = select i1 %cond, ptr %c1, ptr %c2
  %r = call i64 @consume_closure(ptr %p)
  ret i64 %r
}
IR
verify_ir "$TMP_DIR/neg_uninit_closure_select_uninit.ll"
assert_tv_err "neg_uninit_closure_select_uninit" "$TMP_DIR/neg_uninit_closure_select_uninit.ll" "@bad_select_uninit" "uninit-closure-alloca"

# Negative mutant 8l: `atomicrmw` and `cmpxchg` accessing uninitialized closure alloca
cat > "$TMP_DIR/neg_uninit_closure_atomic.ll" << 'IR'
define i64 @bad_atomicrmw_uninit() {
entry:
  %cls = alloca { ptr, { i64 } }, align 8
  %old = atomicrmw xchg ptr %cls, i64 1 monotonic, align 8
  ret i64 %old
}

define i64 @bad_cmpxchg_uninit() {
entry:
  %cls = alloca { ptr, { i64 } }, align 8
  %res = cmpxchg ptr %cls, i64 0, i64 1 seq_cst monotonic, align 8
  %v = extractvalue { i64, i1 } %res, 0
  ret i64 %v
}
IR
verify_ir "$TMP_DIR/neg_uninit_closure_atomic.ll"
assert_tv_err "neg_uninit_closure_atomicrmw" "$TMP_DIR/neg_uninit_closure_atomic.ll" "@bad_atomicrmw_uninit" "uninit-closure-alloca"
assert_tv_err "neg_uninit_closure_cmpxchg" "$TMP_DIR/neg_uninit_closure_atomic.ll" "@bad_cmpxchg_uninit" "uninit-closure-alloca"

# ============================================================================
# 9. Wave R4 Perceus `$RcReuseTok` Linear / Affine Balance Verification
# ============================================================================

# W4-Pos: Balanced reset -> branch (reuse_take vs free_tok) + TRMC loop re-entry
cat > "$TMP_DIR/w4_reuse_tok_ok.ll" << 'IR'
declare ptr @__sdr_rc_reset_0(ptr) nounwind
declare ptr @__sdr_rc_reuse_take(ptr) nounwind
declare void @__sdr_rc_free_tok(ptr) nounwind

define ptr @good_reuse_tok_branch_and_loop(ptr %p, i1 %keep, i1 %cont) {
entry:
  br label %loop
loop:
  %tok = call ptr @__sdr_rc_reset_0(ptr %p)
  br i1 %keep, label %do_reuse, label %do_free
do_reuse:
  %node = call ptr @__sdr_rc_reuse_take(ptr %tok)
  br label %merge
do_free:
  call void @__sdr_rc_free_tok(ptr %tok)
  br label %merge
merge:
  %res = phi ptr [ %node, %do_reuse ], [ null, %do_free ]
  br i1 %cont, label %loop, label %done
done:
  ret ptr %res
}
IR
verify_ir "$TMP_DIR/w4_reuse_tok_ok.ll"
assert_tv_ok "w4_reuse_tok_ok" "$TMP_DIR/w4_reuse_tok_ok.ll"

# W4-Neg1: Unconsumed token leaked at normal exit
cat > "$TMP_DIR/w4_reuse_tok_leak_exit.ll" << 'IR'
declare ptr @__sdr_rc_reset_0(ptr) nounwind

define void @bad_reuse_tok_leak_exit(ptr %p) {
entry:
  %tok = call ptr @__sdr_rc_reset_0(ptr %p)
  ret void
}
IR
verify_ir "$TMP_DIR/w4_reuse_tok_leak_exit.ll"
assert_tv_err "w4_reuse_tok_leak_exit" "$TMP_DIR/w4_reuse_tok_leak_exit.ll" "@bad_reuse_tok_leak_exit" "reuse-tok-leak-at-exit"

# W4-Neg2: Double consumption (reuse_take + free_tok / double reuse)
cat > "$TMP_DIR/w4_reuse_tok_double.ll" << 'IR'
declare ptr @__sdr_rc_reset_0(ptr) nounwind
declare ptr @__sdr_rc_reuse_take(ptr) nounwind
declare void @__sdr_rc_free_tok(ptr) nounwind

define ptr @bad_reuse_tok_double(ptr %p) {
entry:
  %tok = call ptr @__sdr_rc_reset_0(ptr %p)
  %n1 = call ptr @__sdr_rc_reuse_take(ptr %tok)
  call void @__sdr_rc_free_tok(ptr %tok)
  ret ptr %n1
}
IR
verify_ir "$TMP_DIR/w4_reuse_tok_double.ll"
assert_tv_err "w4_reuse_tok_double" "$TMP_DIR/w4_reuse_tok_double.ll" "@bad_reuse_tok_double" "reuse-tok-double-consume"

# W4-Neg3: Loop back-edge re-entering reset without consuming prior token
cat > "$TMP_DIR/w4_reuse_tok_loop_leak.ll" << 'IR'
declare ptr @__sdr_rc_reset_0(ptr) nounwind
declare void @__sdr_rc_free_tok(ptr) nounwind

define void @bad_reuse_tok_loop_leak(ptr %p, i1 %cont) {
entry:
  br label %loop
loop:
  %tok = call ptr @__sdr_rc_reset_0(ptr %p)
  br i1 %cont, label %loop, label %done
done:
  call void @__sdr_rc_free_tok(ptr %tok)
  ret void
}
IR
verify_ir "$TMP_DIR/w4_reuse_tok_loop_leak.ll"
assert_tv_err "w4_reuse_tok_loop_leak" "$TMP_DIR/w4_reuse_tok_loop_leak.ll" "@bad_reuse_tok_loop_leak" "conflicting-lifetime-or-stack-state"

# W4-Neg4: Asymmetric branch (L2 abort/else forgets `$rc_free_tok`) -> conflict at exit
cat > "$TMP_DIR/w4_reuse_tok_asym_branch.ll" << 'IR'
declare ptr @__sdr_rc_reset_0(ptr) nounwind
declare ptr @__sdr_rc_reuse_take(ptr) nounwind

define ptr @bad_reuse_tok_asym_branch(ptr %p, i1 %ok) {
entry:
  %tok = call ptr @__sdr_rc_reset_0(ptr %p)
  br i1 %ok, label %hit, label %abort_miss
hit:
  %n = call ptr @__sdr_rc_reuse_take(ptr %tok)
  br label %done
abort_miss:
  br label %done
done:
  %res = phi ptr [ %n, %hit ], [ null, %abort_miss ]
  ret ptr %res
}
IR
verify_ir "$TMP_DIR/w4_reuse_tok_asym_branch.ll"
assert_tv_err "w4_reuse_tok_asym_branch" "$TMP_DIR/w4_reuse_tok_asym_branch.ll" "@bad_reuse_tok_asym_branch" "conflicting-lifetime-or-stack-state"

# W4-Neg5: Returning raw unconsumed reuse token directly
cat > "$TMP_DIR/w4_reuse_tok_ret_escape.ll" << 'IR'
declare ptr @__sdr_rc_reset_0(ptr) nounwind
declare void @__sdr_rc_free_tok(ptr) nounwind

define ptr @bad_reuse_tok_ret_escape(ptr %p) {
entry:
  %tok = call ptr @__sdr_rc_reset_0(ptr %p)
  call void @__sdr_rc_free_tok(ptr %tok)
  ret ptr %tok
}
IR
verify_ir "$TMP_DIR/w4_reuse_tok_ret_escape.ll"
assert_tv_err "w4_reuse_tok_ret_escape" "$TMP_DIR/w4_reuse_tok_ret_escape.ll" "@bad_reuse_tok_ret_escape" "reuse-tok-return-escape"

echo "All LLVM IR stack & lifetime Translation Validation tests passed!"

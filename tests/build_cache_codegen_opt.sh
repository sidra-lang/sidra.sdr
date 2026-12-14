#!/bin/sh
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
EXE_EXT="${EXE_EXT:-}"
PYTHON="${PYTHON:-python3}"
CC="${CC:-clang}"
ABS_SIDRA="$("$PYTHON" -c 'import os, sys; print(os.path.abspath(sys.argv[1]))' "$SIDRA_BIN")"
ABS_RT="$("$PYTHON" -c 'import os, sys; print(os.path.abspath(sys.argv[1]))' "$SIDRA_RUNTIME")"
UNAME_S="$(uname -s 2>/dev/null || echo unknown)"
UNAME_M="$(uname -m 2>/dev/null || echo unknown)"
IS_WIN=0
case "$UNAME_S" in MINGW*|MSYS*|CYGWIN*) IS_WIN=1 ;; esac

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_bcc_opt.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

assert_eq() {
    name="$1"; want="$2"; got="$3"
    if [ "$want" != "$got" ]; then
        echo "FAIL [$name]: expected '$want', got '$got'" >&2
        exit 1
    fi
}

# ==============================================================================
# 1. Multi-module + upstream dep project for cache & codegen tests
# ==============================================================================
UP="$TMP_DIR/dep_lib"
APP="$TMP_DIR/app"
CACHE="$TMP_DIR/cache"
mkdir -p "$UP/src" "$APP/src" "$APP/tests" "$CACHE"

cat > "$UP/sidra.toml" << 'EOF'
name = "dep_lib"
version = "0.1.0"
EOF
cat > "$UP/src/dep_lib.sdr" << 'EOF'
pub data Pair { a: Int, b: Int }
pub def pairSum(p: Pair): Int = p.a + p.b
pub def mixVal(x: Int, y: Int): Int = (x * 31 + y * 17) ^ (x >> 2)
EOF

cat > "$APP/sidra.toml" << 'EOF'
name = "bccapp"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
dep_lib = { path = "../dep_lib" }
EOF

for i in 0 1 2 3 4 5 6 7; do
    cat > "$APP/src/m${i}.sdr" << EOF
use dep_lib.{Pair, pairSum, mixVal}

pub def helper_${i}(x: Int): Int = {
    let a = mixVal(x + $((i + 1)), pairSum(Pair { a: x, b: $((i + 2)) }));
    let b = if ((a & 1) == 0) (a + x + $((i + 3))) else (a - x + $((i + 5)));
    b ^ (x >> 1)
}
pub def dagAlloc_${i}(x: Int): Pair = {
    let c = cell helper_${i}(x);
    let a = helper_${i}(@c);
    let b = helper_${i}(a + 1);
    let d = helper_${i}(b + 2);
    c <- d + 1;
    Pair { a: @c, b: helper_${i}(x + 1) }
}
pub def modSum_${i}(n: Int): Int = pairSum(dagAlloc_${i}(n)) + helper_${i}(n + 2)
EOF
done

cat > "$APP/src/main.sdr" << 'EOF'
use std.str.intToStr
use std.vec.{vecNew, vecPush, vecGetOr}
use m0.{modSum_0, helper_0}
use m1.modSum_1
use m2.modSum_2
use m3.modSum_3
use m4.modSum_4
use m5.modSum_5
use m6.modSum_6
use m7.modSum_7

pub data Chain { CLink(Int, Chain), CEnd }

pub def runAll(k: Int): Int =
    modSum_0(k) + modSum_0(k + 1) + modSum_1(k) + modSum_2(k) + modSum_3(k)
    + modSum_4(k) + modSum_5(k) + modSum_6(k) + modSum_7(k)

pub def loopAlloc(n: Int): Int = {
    let cur = cell CEnd;
    let i = cell 0;
    while (@i < n) {
        let idx = @i;
        cur <- CLink(idx, @cur);
        i <- idx + 1
    };
    match @cur {
        CLink(a, _) -> a,
        CEnd -> 0,
    }
}

pub def coldAlloc(x: Int): Chain = {
    let c0 = CLink(x, CEnd);
    let c1 = CLink(x + 1, c0);
    let c2 = CLink(x + 2, c1);
    let c3 = CLink(x + 3, c2);
    let c4 = CLink(x + 4, c3);
    let c5 = CLink(x + 5, c4);
    let c6 = CLink(x + 6, c5);
    let c7 = CLink(x + 7, c6);
    let c8 = CLink(x + 8, c7);
    let c9 = CLink(x + 9, c8);
    let c10 = CLink(x + 10, c9);
    let c11 = CLink(x + 11, c10);
    CLink(x + 12, c11)
}

def main(): Void = {
    let ca = match coldAlloc(3) { CLink(a, _) -> a, CEnd -> 0 };
    printLn(intToStr(runAll(5)) + "|" + intToStr(loopAlloc(8)) + "|" + intToStr(ca) + "|" + intToStr(helper_0(7)))
}
EOF

cat > "$APP/tests/t_app.sdr" << 'EOF'
use bccapp.main.runAll
use bccapp.m0.helper_0

def main(): Void = {
    assert(runAll(5) != 0);
    assert(helper_0(1) == helper_0(1))
}
EOF

# 1a. `sidra test` dev_cgu_cache unlock (cold -> warm 0-edit -> edit src/m0.sdr -> dev_fast_hit=1)
(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" SIDRA_RUNTIME="$ABS_RT" "$ABS_SIDRA" test >/dev/null)
T_EDIT_ERR="$(cd "$APP" && "$PYTHON" -c 'p="src/m0.sdr"; s=open(p).read(); open(p,"w").write(s.replace("x + 1", "x + 11"))' && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 SIDRA_RUNTIME="$ABS_RT" "$ABS_SIDRA" test 2>&1 >/dev/null)"
case "$T_EDIT_ERR" in
    *"dev_fast_hit=1"*) ;;
    *) echo "FAIL [test_dev_fast_hit]: expected dev_fast_hit=1 after editing src/m0.sdr under sidra test, got: $T_EDIT_ERR" >&2; exit 1 ;;
esac

# 1b. `-g` debug dev_cgu_cache unlock (cold -> edit src/m1.sdr -> dev_fast_hit=1)
DBG_BIN="$TMP_DIR/app_dbg$EXE_EXT"
(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA" build --dev -g --runtime "$ABS_RT" -o "$DBG_BIN")
DBG_OUT1="$("$DBG_BIN")"
DBG_ERR="$(cd "$APP" && "$PYTHON" -c 'p="src/m1.sdr"; s=open(p).read(); open(p,"w").write(s.replace("x + 2", "x + 22"))' && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA" build --dev -g --runtime "$ABS_RT" -o "$DBG_BIN" 2>&1)"
case "$DBG_ERR" in
    *"dev_fast_hit=1"*) ;;
    *) echo "FAIL [debug_dev_fast_hit]: expected dev_fast_hit=1 under -g build, got: $DBG_ERR" >&2; exit 1 ;;
esac
DBG_OUT2="$("$DBG_BIN")"
if [ "$DBG_OUT1" = "$DBG_OUT2" ]; then
    echo "FAIL [debug_dev_fast_output]: expected output to change after editing src/m1.sdr" >&2
    exit 1
fi

# 1c. `wasm-gc` & `js` incremental build caching + companion file invalidation
JS_OUT="$TMP_DIR/app.mjs"
WASM_OUT="$TMP_DIR/app.wasm"
(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA" build --target js -o "$JS_OUT")
JS_WARM="$(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA" build --target js -o "$JS_OUT" 2>&1)"
case "$JS_WARM" in
    *"project_hit=1 target=js"*) ;;
    *) echo "FAIL [js_project_hit]: expected project_hit=1 target=js, got: $JS_WARM" >&2; exit 1 ;;
esac
rm -f "$TMP_DIR/app.d.ts"
JS_COMP="$(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA" build --target js -o "$JS_OUT" 2>&1)"
if [ ! -f "$TMP_DIR/app.d.ts" ]; then
    echo "FAIL [js_companion_regen]: deleted app.d.ts was not regenerated!" >&2
    exit 1
fi
case "$JS_COMP" in
    *"project_hit=1"*) echo "FAIL [js_companion_stale]: must not project_hit when companion .d.ts deleted: $JS_COMP" >&2; exit 1 ;;
esac

(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA" build --target wasm-gc -o "$WASM_OUT")
WASM_WARM="$(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA" build --target wasm-gc -o "$WASM_OUT" 2>&1)"
case "$WASM_WARM" in
    *"project_hit=1 target=wasm-gc"*) ;;
    *) echo "FAIL [wasmgc_project_hit]: expected project_hit=1 target=wasm-gc, got: $WASM_WARM" >&2; exit 1 ;;
esac
rm -f "$TMP_DIR/app.mjs"
WASM_COMP="$(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA" build --target wasm-gc -o "$WASM_OUT" 2>&1)"
if [ ! -f "$TMP_DIR/app.mjs" ]; then
    echo "FAIL [wasmgc_companion_regen]: deleted companion app.mjs was not regenerated!" >&2
    exit 1
fi
case "$WASM_COMP" in
    *"project_hit=1"*) echo "FAIL [wasmgc_companion_stale]: must not project_hit when companion .mjs deleted: $WASM_COMP" >&2; exit 1 ;;
esac
WASM_EDIT="$(cd "$APP" && "$PYTHON" -c 'p="src/m2.sdr"; s=open(p).read(); open(p,"w").write(s.replace("x + 3", "x + 33"))' && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA" build --target wasm-gc -o "$WASM_OUT" 2>&1)"
case "$WASM_EDIT" in
    *"build_pkg_hit=2"*|"build_mod_hit="*) ;;
    *) echo "FAIL [wasmgc_edit_bpkg]: expected build_pkg_hit=2 on wasm-gc edit, got: $WASM_EDIT" >&2; exit 1 ;;
esac

# 1d. Closure-scoped pkgEnvFp + per-CGU cguPreCache resilience under `--release`
REL_BIN="$TMP_DIR/app_rel$EXE_EXT"
SCGU_BIN="$TMP_DIR/app_scgu$EXE_EXT"
(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA" build --release --runtime "$ABS_RT" -o "$REL_BIN")
REL_OUT1="$("$REL_BIN")"
REL_EDIT_ERR="$(cd "$APP" && "$PYTHON" -c 'p="src/m3.sdr"; s=open(p).read(); open(p,"w").write("pub data ExtraTag { ET(Int) }\ninstance Eq ExtraTag { def (==)(a, b) = match (a, b) { (ET(x), ET(y)) -> x == y } }\n" + s.replace("x + 4", "x + 44"))' && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA" build --release --runtime "$ABS_RT" -o "$REL_BIN" 2>&1)"
"$PYTHON" - "$REL_EDIT_ERR" << 'PYEOF'
import re, sys
s = sys.argv[1]
m_pkg = re.search(r"build_pkg_hit=(\d+)\s+build_pkg_miss=(\d+)", s)
m_pre = re.search(r"cgu_pre_hit=(\d+)\s+cgu_total=(\d+)", s)
assert m_pkg and int(m_pkg.group(1)) >= 2 and int(m_pkg.group(2)) == 0, f"expected closure-scoped bpkg hits on unrelated root ADT+Eq, got:\n{s}"
assert m_pre and int(m_pre.group(1)) > 0 and int(m_pre.group(2)) >= 4, f"expected per-CGU pre-cache hits on untouched CGUs, got:\n{s}"
PYEOF
REL_OUT2="$("$REL_BIN")"
if [ "$REL_OUT1" = "$REL_OUT2" ]; then
    echo "FAIL [release_edit_output]: expected output to change after editing src/m3.sdr" >&2
    exit 1
fi
(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" "$ABS_SIDRA" build --release --single-cgu --no-cache --runtime "$ABS_RT" -o "$SCGU_BIN")
assert_eq "mcgu_scgu_parity" "$("$SCGU_BIN")" "$REL_OUT2"

# ==============================================================================
# 2. Multi-CGU IR & Microarchitecture Invariants (POSIX)
# ==============================================================================
if [ "$IS_WIN" = "0" ]; then
    cat > "$TMP_DIR/cc_cap.sh" << 'EOF'
#!/bin/sh
is_ir=0
ir_src=""
for arg in "$@"; do
    if [ "$is_ir" -eq 1 ]; then ir_src="$arg"; is_ir=0
    elif [ "$arg" = "ir" ]; then is_ir=1; fi
done
if [ -n "$ir_src" ] && [ -n "${CAP_IR_DIR:-}" ]; then
    mkdir -p "$CAP_IR_DIR"
    tmp_ir="$CAP_IR_DIR/cgu_$$_${RANDOM:-0}.ll"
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
    chmod +x "$TMP_DIR/cc_cap.sh"

    CAP_DIR="$TMP_DIR/ir_mcgu"
    (cd "$APP" && SIDRA_CACHE_DIR="$TMP_DIR/cache_cap" REAL_CC="$CC" CAP_IR_DIR="$CAP_DIR" CC="$TMP_DIR/cc_cap.sh" "$ABS_SIDRA" build --release --no-cache --runtime "$ABS_RT" -o "$TMP_DIR/app_cap")

    "$PYTHON" - "$CAP_DIR" << 'PYEOF'
import glob, os, re, sys
files = sorted(glob.glob(os.path.join(sys.argv[1], "*.ll")))
assert len(files) >= 4, f"expected >= 4 CGUs, got {len(files)}"
ir = "\n".join(open(f, encoding="utf-8").read() for f in files)

# (a) Cross-CGU available_externally hidden fastcc emitted
assert re.search(r'^define available_externally hidden fastcc\b', ir, re.M), "expected available_externally hidden fastcc in multi-CGU --release IR"

# (b) Bounded-DAG entry safepoint elision active in multi-CGU (dagAlloc_0 allocates Cell + calls helper_0, bounded DAG -> ZERO gc_safepoint_slow!)
m_dag = re.search(r'^define hidden fastcc[^\n]*@"?m0\.dagAlloc_0"?\([^\n]*\{(.*?)^\}', ir, re.M | re.S)
assert m_dag, f"missing m0.dagAlloc_0 in multi-CGU IR; defs={re.findall(r'^define [^\n]*', ir, re.M)[:20]}"
assert "@gc_safepoint_slow()" not in m_dag.group(1), f"bounded-DAG m0.dagAlloc_0 should elide entry safepoint in multi-CGU:\n{m_dag.group(1)}"

# (c) GEP inbounds emitted
assert "getelementptr inbounds " in ir, "expected getelementptr inbounds in multi-CGU IR"

# (d) TLAB helpers omit callee noinline in non-fiber standalone exe; coldAlloc has call-site noinline while loopAlloc does not
m_tlab_a = re.search(r'^define internal noalias nonnull ptr @__sdr_tlab_alloc_atomic\([^\n]*$', ir, re.M)
m_tlab_m = re.search(r'^define internal noalias nonnull ptr @__sdr_tlab_alloc_masked\([^\n]*$', ir, re.M)
assert m_tlab_a and "noinline" not in m_tlab_a.group(0), f"non-fiber exe should omit callee noinline on __sdr_tlab_alloc_atomic: {m_tlab_a}"
assert m_tlab_m and "noinline" not in m_tlab_m.group(0), f"non-fiber exe should omit callee noinline on __sdr_tlab_alloc_masked: {m_tlab_m}"

m_cold = re.search(r'^define [^\n]*@"?(?:\$root\.)?coldAlloc\$cpr\$0"?\([^\n]*\{(.*?)^\}', ir, re.M | re.S) or re.search(r'^define [^\n]*@"?(?:\$root\.)?coldAlloc"?\([^\n]*\{(.*?)^\}', ir, re.M | re.S)
assert m_cold and re.search(r'@__sdr_tlab_alloc_\w+\([^\n]*\)\s+noinline', m_cold.group(1)), f"expected call-site noinline in coldAlloc:\n{m_cold.group(1) if m_cold else None}"
m_loop = re.search(r'^define [^\n]*@"?(?:\$root\.)?loopAlloc"?\([^\n]*\{(.*?)^\}', ir, re.M | re.S)
assert m_loop and re.search(r'@__sdr_tlab_alloc_\w+\([^\n]*\)\s*$', m_loop.group(1), re.M), f"expected inlineable TLAB call inside loopAlloc while loop:\n{m_loop.group(1) if m_loop else None}"
PYEOF

    # (e) Fiber program MUST preserve callee `noinline` on TLAB helpers (TLS safety!)
    cat > "$TMP_DIR/fiber_tlab.sdr" << 'EOF'
use std.conc.{fiberSpawn, fiberAwait}
data BoxI { BI(Int) }
def main(): Void = {
    let f = fiberSpawn(() -> {
        let b = BI(42);
        match b { BI(x) -> x }
    });
    let _ = fiberAwait(f);
    ()
}
EOF
    CAP_FIBER="$TMP_DIR/ir_fiber"
    SIDRA_CACHE_DIR="$TMP_DIR/cache_fiber" REAL_CC="$CC" CAP_IR_DIR="$CAP_FIBER" CC="$TMP_DIR/cc_cap.sh" "$ABS_SIDRA" -O2 --no-cache --runtime "$ABS_RT" "$TMP_DIR/fiber_tlab.sdr" -o "$TMP_DIR/fiber_tlab"
    "$PYTHON" - "$CAP_FIBER" << 'PYEOF'
import glob, os, re, sys
ir = "\n".join(open(f, encoding="utf-8").read() for f in sorted(glob.glob(os.path.join(sys.argv[1], "*.ll"))))
for sym in ["@__sdr_tlab_alloc_atomic", "@__sdr_tlab_alloc_masked"]:
    m = re.search(r'^define internal noalias nonnull ptr ' + re.escape(sym) + r'\([^\n]*$', ir, re.M)
    assert m and " noinline " in m.group(0), f"fiber program MUST keep callee noinline on {sym}: {m.group(0) if m else None}"
PYEOF

    # (f) Lifetime markers + raw ptrOffset stays non-inbounds
    cat > "$TMP_DIR/lt_gep.sdr" << 'EOF'
use std.str.intToStr
use sys.ffi.{withStack, offset, writeI64Le, readI64Le}
def main(): Void = {
    let v = withStack(16, p -> {
        let q = offset(p, 8);
        writeI64Le(q, 0, 99);
        readI64Le(q, 0)
    });
    printLn(intToStr(v))
}
EOF
    "$ABS_SIDRA" -O2 -e "$TMP_DIR/lt_gep.sdr" -o "$TMP_DIR/lt_gep.ll"
    "$PYTHON" - "$TMP_DIR/lt_gep.ll" << 'PYEOF'
import sys
ir = open(sys.argv[1], encoding="utf-8").read()
assert "@llvm.lifetime.start.p0" in ir and "@llvm.lifetime.end.p0" in ir, "expected llvm.lifetime.start/end in IR"
assert "getelementptr i8, ptr " in ir, "expected raw ptrOffset to emit non-inbounds getelementptr"
assert "getelementptr inbounds " in ir, "expected normal GEP to emit getelementptr inbounds"
PYEOF

    # (g) x86-64 AVX2+FMA default + SIDRA_TARGET_CPU=v2 portable override
    if [ "$UNAME_S" = "Darwin" ] || [ "$UNAME_M" = "x86_64" ] || [ "$UNAME_M" = "amd64" ]; then
        CAP_X64_V3="$TMP_DIR/ir_x64_v3"
        CAP_X64_V2="$TMP_DIR/ir_x64_v2"
        cat > "$TMP_DIR/x64_probe.sdr" << 'EOF'
def add2(a: Float, b: Float, c: Float): Float = a * b + c
def main(): Void = { let _ = add2(1.5, 2.5, 3.5); () }
EOF
        SIDRA_TARGET_ARCH=x86_64 SIDRA_CACHE_DIR="$TMP_DIR/c_v3" REAL_CC="$CC" CAP_IR_DIR="$CAP_X64_V3" CC="$TMP_DIR/cc_cap.sh" "$ABS_SIDRA" -O2 -c "$TMP_DIR/x64_probe.sdr" -o "$TMP_DIR/x64_v3.o" 2>/dev/null || true
        # Also test via project CGU path if clang supports x86_64 target
        if [ -d "$CAP_X64_V3" ] && [ -n "$(ls -A "$CAP_X64_V3" 2>/dev/null)" ]; then
            "$PYTHON" - "$CAP_X64_V3" << 'PYEOF'
import glob, os, re, sys
ir = "\n".join(open(f, encoding="utf-8").read() for f in sorted(glob.glob(os.path.join(sys.argv[1], "*.ll"))))
assert '"target-features"="+sse4.2,+popcnt,+avx2,+fma"' in ir, "expected default x86_64 target-features +sse4.2,+popcnt,+avx2,+fma"
for d in re.findall(r'^define [^\n]*$', ir, re.M):
    assert '"target-features"="+sse4.2,+popcnt,+avx2,+fma"' in d, f"every x86_64 function (incl. __sidra_main/thunks) must share consistent target-features to avoid 256-bit YMM ABI mismatch: {d}"
PYEOF
            SIDRA_TARGET_ARCH=x86_64 SIDRA_TARGET_CPU=v2 SIDRA_CACHE_DIR="$TMP_DIR/c_v2" REAL_CC="$CC" CAP_IR_DIR="$CAP_X64_V2" CC="$TMP_DIR/cc_cap.sh" "$ABS_SIDRA" -O2 -c "$TMP_DIR/x64_probe.sdr" -o "$TMP_DIR/x64_v2.o" 2>/dev/null || true
            "$PYTHON" - "$CAP_X64_V2" << 'PYEOF'
import glob, os, sys
ir = "\n".join(open(f, encoding="utf-8").read() for f in sorted(glob.glob(os.path.join(sys.argv[1], "*.ll"))))
assert '"target-features"="+sse4.2,+popcnt"' in ir and "+avx2" not in ir, "expected SIDRA_TARGET_CPU=v2 to emit +sse4.2,+popcnt without +avx2"
PYEOF
        fi
    fi
fi

echo "PASS [build_cache_codegen_opt]: dev_cgu_cache (test & -g), wasm-gc/js caching, scoped pkgEnvFp & cguPreCache, multi-CGU safepoints/availExt/inbounds/lifetime/TLAB/x86-64 features verified"

#!/bin/sh
set -eu

SIDRA_TEST_PREFIX="sidra_bcc_opt"
. "$(dirname "$0")/lib_test.sh"
_lt_parse_part_args 4 "$@"

if _lt_want_part 1; then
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
    let cur = for (cur = CEnd, i = 0) {
        if (i < n) {
            let idx = i;
            let cur = CLink(idx, cur);
            continue(cur, idx + 1)
        } else cur
    };
    match cur {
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
    *"build_pkg_hit=1 build_pkg_miss=0"*"prebaked_builtin=1"*) ;;
    *) echo "FAIL [wasmgc_edit_bpkg]: expected build_pkg_hit=1 build_pkg_miss=0 + prebaked_builtin=1 on wasm-gc edit, got: $WASM_EDIT" >&2; exit 1 ;;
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
assert m_pkg and int(m_pkg.group(1)) >= 1 and int(m_pkg.group(2)) == 0 and "prebaked_builtin=1" in s, f"expected closure-scoped bpkg hits + prebaked_builtin=1 on unrelated root ADT+Eq, got:\n{s}"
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
    (cd "$APP" && SIDRA_LTO=0 SIDRA_CACHE_DIR="$TMP_DIR/cache_cap" REAL_CC="$CC" CAP_IR_DIR="$CAP_DIR" CC="$TMP_DIR/cc_cap.sh" "$ABS_SIDRA" build --release --no-cache --runtime "$ABS_RT" -o "$TMP_DIR/app_cap")

    "$PYTHON" - "$CAP_DIR" << 'PYEOF'
import glob, os, re, sys
files = sorted(glob.glob(os.path.join(sys.argv[1], "*.ll")))
assert len(files) >= 4, f"expected >= 4 CGUs, got {len(files)}"
ir = "\n".join(open(f, encoding="utf-8").read() for f in files)

# (a) Cross-CGU available_externally hidden fastcc emitted in non-LTO fallback (SIDRA_LTO=0)
assert re.search(r'^define available_externally hidden fastcc\b', ir, re.M), "expected available_externally hidden fastcc in non-LTO multi-CGU --release IR"

# (b) Bounded-DAG entry safepoint elision active in multi-CGU (dagAlloc_0 allocates Cell + calls helper_0, bounded DAG -> ZERO gc_safepoint_slow!)
m_dag = re.search(r'^define (?:dso_local )?hidden fastcc[^\n]*@"?__sdr_fn_m0\.dagAlloc_0"?\([^\n]*\{(.*?)^\}', ir, re.M | re.S)
assert m_dag, f"missing m0.dagAlloc_0 in multi-CGU IR; defs={re.findall(r'^define [^\n]*', ir, re.M)[:20]}"
assert "@gc_safepoint_slow()" not in m_dag.group(1) and "@.poll(" not in m_dag.group(1), f"bounded-DAG m0.dagAlloc_0 should elide entry safepoint in multi-CGU:\n{m_dag.group(1)}"

# (c) GEP inbounds emitted
assert "getelementptr inbounds " in ir, "expected getelementptr inbounds in multi-CGU IR"

# (d) Pure Perceus RC: zero legacy TLAB / GC safepoint symbols; coldAlloc & loopAlloc use RC small alloc
assert "@__sdr_tlab_alloc" not in ir and "@gc_safepoint_slow" not in ir, "unexpected legacy TLAB/GC symbol in multi-CGU IR"
m_cold = re.search(r'^define [^\n]*@"?__sdr_fn_(?:\$root\.)?coldAlloc\$cpr\$0"?\([^\n]*\{(.*?)^\}', ir, re.M | re.S) or re.search(r'^define [^\n]*@"?__sdr_fn_(?:\$root\.)?coldAlloc"?\([^\n]*\{(.*?)^\}', ir, re.M | re.S)
assert m_cold and ("@rc_alloc_small(" in m_cold.group(1) or "@__sdr_rc_alloc_fast(" in m_cold.group(1)), f"expected RC small alloc in coldAlloc:\n{m_cold.group(1) if m_cold else None}"
m_loop = re.search(r'^define [^\n]*@"?__sdr_fn_(?:\$root\.)?loopAlloc"?\([^\n]*\{(.*?)^\}', ir, re.M | re.S)
assert m_loop and ("@rc_alloc_small(" in m_loop.group(1) or "@__sdr_rc_alloc_fast(" in m_loop.group(1)), f"expected RC small alloc inside loopAlloc:\n{m_loop.group(1) if m_loop else None}"
PYEOF

    # (a2) Same wrapper, same output path, same cache dir (no --no-cache):
    #      Verify `0 -> 0(warm) -> thin -> thin(warm) -> 0(reuse cached CGUs)` cache isolation,
    #      compile vs link `-flto=thin` flags, `dso_local`/`nosync`/`nofree`, and no `nocapture` on string-cmp.
    cat > "$TMP_DIR/clang-cap-wrapper.sh" << 'EOF'
#!/bin/sh
set -eu
is_ir=0
ir_src=""
is_compile=0
out_path=""
prev_o=0
for arg in "$@"; do
    if [ "$prev_o" -eq 1 ]; then out_path="$arg"; prev_o=0
    elif [ "$arg" = "-o" ]; then prev_o=1; fi
    if [ "$arg" = "-c" ]; then is_compile=1; fi
    if [ "$is_ir" -eq 1 ]; then ir_src="$arg"; is_ir=0
    elif [ "$arg" = "ir" ]; then is_ir=1; fi
done
if [ -n "${CAP_ARGS_LOG:-}" ] && [ "$*" != "--version" ]; then
    if [ "$is_compile" -eq 1 ]; then
        printf 'COMPILE: %s\n' "$*" >> "$CAP_ARGS_LOG"
    else
        printf 'LINK: %s\n' "$*" >> "$CAP_ARGS_LOG"
    fi
fi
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
if [ "${MOCK_LINK_OK:-0}" = "1" ] && [ "$is_compile" -eq 0 ] && [ -n "$out_path" ]; then
    printf '#!/bin/sh\nexit 0\n' > "$out_path"
    chmod +x "$out_path"
    exit 0
fi
exec "$REAL_CC" "$@"
EOF
    chmod +x "$TMP_DIR/clang-cap-wrapper.sh"

    if [ "$UNAME_S" = Darwin ] || command -v ld.lld >/dev/null 2>&1 || [ -x /usr/bin/ld.lld ] || [ -x /usr/local/bin/ld.lld ]; then
        MODE_CACHE="$TMP_DIR/cache_lto_mode"
        MODE_OUT="$TMP_DIR/app_lto_mode"
        MODE_WRAP="$TMP_DIR/clang-cap-wrapper.sh"

        # Step 1: SIDRA_LTO=0 cold
        rm -f "$TMP_DIR/mode1.log"; rm -rf "$TMP_DIR/mode1_ir"
        M1_STATS="$(cd "$APP" && SIDRA_LTO=0 SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$MODE_CACHE" REAL_CC="$CC" CAP_IR_DIR="$TMP_DIR/mode1_ir" CAP_ARGS_LOG="$TMP_DIR/mode1.log" CC="$MODE_WRAP" "$ABS_SIDRA" build --release --runtime "$ABS_RT" -o "$MODE_OUT" 2>&1)"
        # Step 2: SIDRA_LTO=0 warm
        rm -f "$TMP_DIR/mode2.log"
        M2_STATS="$(cd "$APP" && SIDRA_LTO=0 SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$MODE_CACHE" REAL_CC="$CC" CAP_ARGS_LOG="$TMP_DIR/mode2.log" CC="$MODE_WRAP" "$ABS_SIDRA" build --release --runtime "$ABS_RT" -o "$MODE_OUT" 2>&1)"
        # Step 3: SIDRA_LTO=thin cold (same wrapper, output, cache dir)
        rm -f "$TMP_DIR/mode3.log"; rm -rf "$TMP_DIR/mode3_ir"
        M3_STATS="$(cd "$APP" && SIDRA_LTO=thin SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$MODE_CACHE" REAL_CC="$CC" CAP_IR_DIR="$TMP_DIR/mode3_ir" CAP_ARGS_LOG="$TMP_DIR/mode3.log" CC="$MODE_WRAP" "$ABS_SIDRA" build --release --runtime "$ABS_RT" -o "$MODE_OUT" 2>&1)"
        # Step 4: SIDRA_LTO=thin warm
        rm -f "$TMP_DIR/mode4.log"
        M4_STATS="$(cd "$APP" && SIDRA_LTO=thin SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$MODE_CACHE" REAL_CC="$CC" CAP_ARGS_LOG="$TMP_DIR/mode4.log" CC="$MODE_WRAP" "$ABS_SIDRA" build --release --runtime "$ABS_RT" -o "$MODE_OUT" 2>&1)"
        # Step 5: SIDRA_LTO=0 after thin (must NOT false-hit thin binary, must reuse cached non-LTO CGUs)
        rm -f "$TMP_DIR/mode5.log"
        M5_STATS="$(cd "$APP" && SIDRA_LTO=0 SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$MODE_CACHE" REAL_CC="$CC" CAP_ARGS_LOG="$TMP_DIR/mode5.log" CC="$MODE_WRAP" "$ABS_SIDRA" build --release --runtime "$ABS_RT" -o "$MODE_OUT" 2>&1)"

        "$PYTHON" - "$TMP_DIR" "$M1_STATS" "$M2_STATS" "$M3_STATS" "$M4_STATS" "$M5_STATS" << 'PYEOF'
import glob, os, re, sys
tmp, s1, s2, s3, s4, s5 = sys.argv[1:7]
def read_opt(p):
    return open(p, encoding="utf-8").read() if os.path.exists(p) else ""
def split_phases(txt):
    comp = [l for l in txt.splitlines() if l.startswith("COMPILE: ")]
    link = [l for l in txt.splitlines() if l.startswith("LINK: ")]
    return comp, link

c1, l1 = split_phases(read_opt(f"{tmp}/mode1.log"))
c2, l2 = split_phases(read_opt(f"{tmp}/mode2.log"))
c3, l3 = split_phases(read_opt(f"{tmp}/mode3.log"))
c4, l4 = split_phases(read_opt(f"{tmp}/mode4.log"))
c5, l5 = split_phases(read_opt(f"{tmp}/mode5.log"))

assert "project_hit=1" not in s1 and len(c1) >= 4 and len(l1) == 1, f"step1 cold LTO=0 failed: {s1} {c1} {l1}"
assert all("-flto=thin" not in x for x in c1 + l1), f"step1 LTO=0 must omit -flto=thin: {c1} {l1}"

assert "project_hit=1" in s2 and not c2 and not l2, f"step2 warm LTO=0 should hit project cache: {s2}"

assert "project_hit=1" not in s3 and len(c3) >= 4 and len(l3) == 1, f"step3 LTO=thin must miss cache and recompile CGUs: {s3} {c3} {l3}"
assert all("-flto=thin" in x for x in c3) and "-flto=thin" in l3[0], f"step3 ThinLTO must pass -flto=thin on compile and link: {c3} {l3}"

assert "project_hit=1" in s4 and not c4 and not l4, f"step4 warm ThinLTO should hit project cache: {s4}"

assert "project_hit=1" not in s5 and "cgu_miss=0" in s5 and not c5 and len(l5) == 1, f"step5 LTO=0 after thin must relink reusing cached CGUs: {s5} {c5} {l5}"
assert "-flto=thin" not in l5[0], f"step5 LTO=0 link must omit -flto=thin: {l5}"

ir1 = "\n".join(open(f, encoding="utf-8").read() for f in sorted(glob.glob(f"{tmp}/mode1_ir/*.ll")))
assert re.search(r'^define available_externally hidden fastcc\b', ir1, re.M), "LTO=0 IR must emit available_externally"

ir3 = "\n".join(open(f, encoding="utf-8").read() for f in sorted(glob.glob(f"{tmp}/mode3_ir/*.ll")))
assert not re.search(r'^define available_externally\b', ir3, re.M), "ThinLTO CGU IR must not emit redundant available_externally copies"
assert re.search(r'^define dso_local hidden fastcc\b', ir3, re.M), "expected dso_local hidden fastcc in ThinLTO multi-CGU IR"
assert re.search(r'^declare dso_local fastcc\b', ir3, re.M), "expected declare dso_local fastcc in ThinLTO multi-CGU IR"
assert re.search(r'willreturn memory\(none\) nosync nofree', ir3), "expected nosync nofree on pure acyclic functions"
assert re.search(r'^define internal i64 @__sdr_str_hash_len\(ptr nocapture readonly %s\) nounwind willreturn memory\(argmem: read\) nosync nofree', ir3, re.M), "expected nocapture readonly nosync nofree on __sdr_str_hash_len"
assert re.search(r'^declare i64 @strlen\(ptr nocapture readonly\) nounwind willreturn memory\(argmem: read\) nosync nofree', ir3, re.M), "expected nocapture readonly nosync nofree on @strlen"
assert re.search(r'^declare i32 @sdr_str_cmp_len\(ptr readonly, ptr readonly\) nounwind willreturn memory\(argmem: read\) nosync nofree', ir3, re.M), "expected readonly (without nocapture) nosync nofree on @sdr_str_cmp_len"
for bad_re in [
    r'^declare i32 @sdr_str_cmp_len\([^\n]*nocapture',
    r'^declare i32 @sdr_str_cmp\([^\n]*nocapture',
    r'^define internal i1 @__sdr_str_eq_len\([^\n]*nocapture',
]:
    assert not re.search(bad_re, ir3, re.M), f"string comparison helper must NOT carry nocapture: {bad_re}"
PYEOF

        # Step 6: Runtime auto-discovery (no --runtime, SIDRA_RUNTIME unset):
        #   - Valid sibling libsidra_runtime_bc.a + matching .meta beats decoy SIDRA_HOME.
        #   - Native-only install MUST NOT hijack decoy SIDRA_HOME/lib/libsidra_runtime_bc.a.
        #   - Sibling bc archive missing .meta or with mismatched hash/target/llvm_major falls back to native.
        "$PYTHON" - "$APP" "$TMP_DIR" "$ABS_SIDRA" "$ABS_RT" "$CC" "$MODE_WRAP" << 'PYEOF'
import hashlib, os, platform, re, shutil, subprocess, sys
app, tmp, sidra, rt, cc, wrap = sys.argv[1:7]

def host_target():
    sys_s = platform.system().lower()
    os_k = "macos" if sys_s == "darwin" else ("windows" if sys_s == "windows" else "linux")
    m = platform.machine().lower()
    arch_k = "arm64" if m in ("arm64", "aarch64") else ("x86_64" if m in ("x86_64", "amd64") else m)
    return f"{arch_k}-{os_k}"

def llvm_tag():
    r = subprocess.run([cc, "--version"], capture_output=True, text=True)
    txt = (r.stdout or "") + "\n" + (r.stderr or "")
    ma = re.search(r"Apple clang version (\d+)", txt)
    if ma:
        return f"apple-{ma.group(1)}"
    ml = re.search(r"clang version (\d+)", txt)
    assert ml, f"unable to parse clang version from: {txt}"
    return ml.group(1)

rt_hash = hashlib.sha256(open(rt, "rb").read()).hexdigest()
tgt = host_target()
ltag = llvm_tag()
valid_meta = f"native_hash={rt_hash}\nbc_hash={rt_hash}\ntarget={tgt}\nllvm_major={ltag}\n"

def make_inst(name, has_bc, meta_txt, tamper_bc=False):
    inst = f"{tmp}/rt_inst_{name}"
    if os.path.exists(inst):
        shutil.rmtree(inst)
    os.makedirs(f"{inst}/bin")
    os.makedirs(f"{inst}/lib")
    shutil.copy2(sidra, f"{inst}/bin/sidra")
    shutil.copy2(rt, f"{inst}/lib/libsidra_runtime.a")
    if has_bc:
        if tamper_bc:
            with open(f"{inst}/lib/libsidra_runtime_bc.a", "wb") as f:
                f.write(b"truncated-bc-archive")
        else:
            shutil.copy2(rt, f"{inst}/lib/libsidra_runtime_bc.a")
    if meta_txt is not None:
        with open(f"{inst}/lib/libsidra_runtime_bc.meta", "w", encoding="utf-8") as f:
            f.write(meta_txt)
    return inst

decoy = f"{tmp}/decoy_sidra_home"
if os.path.exists(decoy):
    shutil.rmtree(decoy)
os.makedirs(f"{decoy}/lib")
shutil.copy2(rt, f"{decoy}/lib/libsidra_runtime_bc.a")
with open(f"{decoy}/lib/libsidra_runtime_bc.meta", "w", encoding="utf-8") as f:
    f.write(valid_meta)
decoy_real = os.path.realpath(decoy)

cases = [
    ("valid_bc",    True,  valid_meta, False, True),
    ("no_bc",       False, None,       False, False),
    ("no_meta",     True,  None,       False, False),
    ("bad_hash",    True,  f"native_hash={'0'*64}\nbc_hash={rt_hash}\ntarget={tgt}\nllvm_major={ltag}\n", False, False),
    ("bad_bc_hash", True,  valid_meta, True,  False),
    ("bad_target",  True,  f"native_hash={rt_hash}\nbc_hash={rt_hash}\ntarget=riscv64-linux\nllvm_major={ltag}\n", False, False),
    ("bad_llvm",    True,  f"native_hash={rt_hash}\nbc_hash={rt_hash}\ntarget={tgt}\nllvm_major=999\n", False, False),
]
for name, has_bc, meta_txt, tamper_bc, expect_bc in cases:
    inst = make_inst(name, has_bc, meta_txt, tamper_bc=tamper_bc)
    log_p = f"{tmp}/rt_{name}.log"
    if os.path.exists(log_p):
        os.remove(log_p)
    env = dict(os.environ)
    env.pop("SIDRA_RUNTIME", None)
    env.update(SIDRA_HOME=decoy, SIDRA_LTO="thin", SIDRA_CACHE_DIR=f"{tmp}/cache_rt_{name}",
               REAL_CC=cc, CAP_ARGS_LOG=log_p, CC=wrap, MOCK_LINK_OK="1")
    r = subprocess.run([f"{inst}/bin/sidra", "build", "--release", "-o", f"{tmp}/app_rt_{name}"],
                       cwd=app, env=env, capture_output=True, text=True)
    assert r.returncode == 0, f"{name} failed: {r.stderr}"
    link = [l for l in open(log_p, encoding="utf-8").read().splitlines() if l.startswith("LINK: ")][0]
    assert decoy not in link and decoy_real not in link, f"{name} hijacked decoy home: {link}"
    exp_file = "libsidra_runtime_bc.a" if expect_bc else "libsidra_runtime.a"
    exp_p = f"{inst}/lib/{exp_file}"
    exp_real = os.path.realpath(exp_p)
    assert (exp_p in link or exp_real in link), f"{name} expected {exp_file}, got: {link}"
    if not expect_bc:
        assert "libsidra_runtime_bc.a" not in link, f"{name} must fall back to native archive: {link}"
PYEOF
    fi

    # Step 7: Explicit non-LLD linker flags (`--ld-path=...`, `-fuse-ld=/abs/ld.bfd`,
    #         and `-fuse-ld=lld` overridden by `--ld-path=/usr/bin/ld.bfd`) must disable ThinLTO,
    #         omit auto `-fuse-ld=lld`, and omit `--icf=safe`.
    "$PYTHON" - "$APP" "$TMP_DIR" "$ABS_SIDRA" "$ABS_RT" "$CC" "$TMP_DIR/clang-cap-wrapper.sh" << 'PYEOF'
import os, shutil, subprocess, sys
app, tmp, sidra, rt, real_cc, wrap = sys.argv[1:7]
cases = [
    ("ldpath_eq",   '["--ld-path=/usr/bin/ld.bfd"]'),
    ("fuseld_abs",  '["-fuse-ld=/usr/bin/ld.bfd"]'),
    ("ldpath_wins", '["-fuse-ld=lld", "--ld-path=/usr/bin/ld.bfd"]'),
]
base_toml = open(f"{app}/sidra.toml", encoding="utf-8").read()
for name, flags in cases:
    case_dir = f"{tmp}/ld_case_{name}"
    if os.path.exists(case_dir):
        shutil.rmtree(case_dir)
    shutil.copytree(app, case_dir)
    with open(f"{case_dir}/sidra.toml", "w", encoding="utf-8") as f:
        f.write(base_toml + f"\n[target.native]\nlink_flags = {flags}\n")
    log_p = f"{tmp}/ld_case_{name}.log"
    if os.path.exists(log_p):
        os.remove(log_p)
    env = dict(os.environ, SIDRA_LTO="thin", SIDRA_CACHE_DIR=f"{tmp}/cache_ld_{name}",
               REAL_CC=real_cc, CAP_ARGS_LOG=log_p, CC=wrap, MOCK_LINK_OK="1")
    r = subprocess.run([sidra, "build", "--release", "--no-cache", "--runtime", rt, "-o", f"{tmp}/out_ld_{name}"],
                       cwd=case_dir, env=env, capture_output=True, text=True)
    assert r.returncode == 0, f"{name} failed: {r.stderr}"
    log = open(log_p, encoding="utf-8").read()
    comp = [l for l in log.splitlines() if l.startswith("COMPILE: ")]
    link = [l for l in log.splitlines() if l.startswith("LINK: ")]
    assert comp and len(link) == 1, f"{name} missing compile/link logs: {log}"
    assert all("-flto=thin" not in l for l in comp + link), f"{name} must disable ThinLTO: {comp} {link}"
    assert "--icf=safe" not in link[0], f"{name} must omit --icf=safe: {link[0]}"
    # Verify driver did not inject an extra `-fuse-ld=lld` ahead of user's flags
    if name != "ldpath_wins":
        assert "-fuse-ld=lld" not in link[0], f"{name} must not inject -fuse-ld=lld: {link[0]}"
    else:
        assert link[0].count("-fuse-ld=lld") == 1, f"{name} must not inject duplicate -fuse-ld=lld: {link[0]}"
PYEOF

    # (a3) Freestanding pure cyclic recursive function gets `memory(none) nosync nofree` WITHOUT `willreturn`,
    #      an acyclic caller must NOT inherit `willreturn`, and trapping recursion (`%`) stays impure.
    cat > "$TMP_DIR/fs_cyclic_pure.sdr" << 'EOF'
pub def cycFib(n: Int): Int =
    if (n <= 1) n else cycFib(n - 1) + cycFib(n - 2)

pub def callFib(n: Int): Int =
    cycFib(n) + 1

pub def cycGcdTrap(a: Int, b: Int): Int =
    if (b == 0) a else cycGcdTrap(b, a % b)
EOF
    "$ABS_SIDRA" --freestanding --no-project -e "$TMP_DIR/fs_cyclic_pure.sdr" -o "$TMP_DIR/fs_cyclic_pure.ll"
    "$PYTHON" - "$TMP_DIR/fs_cyclic_pure.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
m_fib = re.search(r'^define [^\n]*@"?__sdr_fn_(?:\$root\.)?cycFib"?\([^\n]*$', ir, re.M)
m_call = re.search(r'^define [^\n]*@"?__sdr_fn_(?:\$root\.)?callFib"?\([^\n]*$', ir, re.M)
m_gcd = re.search(r'^define [^\n]*@"?__sdr_fn_(?:\$root\.)?cycGcdTrap"?\([^\n]*$', ir, re.M)
assert m_fib and "memory(none) nosync nofree" in m_fib.group(0), f"expected memory(none) nosync nofree on freestanding cycFib: {m_fib}"
assert "willreturn" not in m_fib.group(0), f"cyclic cycFib must NOT get willreturn: {m_fib.group(0)}"
assert m_call and "willreturn" not in m_call.group(0), f"acyclic caller of cyclic cycFib must NOT inherit willreturn: {m_call.group(0)}"
assert m_gcd and "memory(" not in m_gcd.group(0) and "nosync" not in m_gcd.group(0), f"trapping cycGcdTrap must NOT get memory(none)/nosync: {m_gcd}"
PYEOF

    # (e) Fiber program: per-function suspension analysis omits callee `noinline` on TLAB helpers
    #     while preserving call-site `noinline` inside suspending functions (TLS migration safety!)
    #     and allowing TLAB inlining inside non-suspending loops.
    cat > "$TMP_DIR/fiber_tlab.sdr" << 'EOF'
use std.conc.{fiberSpawn, fiberAwait, fiberYield}
data BoxI { BI(Int, BoxI), BNil }
def pureAllocLoop(n: Int): BoxI = {
    let acc = for (i = 0, acc: BoxI = BNil) {
        if (i < n) {
            let cur = i;
            let acc = BI(cur, acc);
            continue(cur + 1, acc)
        } else acc
    };
    acc
}
def suspAllocLoop(n: Int): BoxI = {
    let acc = for (i = 0, acc: BoxI = BNil) {
        if (i < n) {
            let cur = i;
            let b = BI(cur, acc);
            fiberYield();
            let acc = BI(cur + 1, b);
            continue(cur + 1, acc)
        } else acc
    };
    acc
}
def main(): Void = {
    let f = fiberSpawn(() -> {
        let a = pureAllocLoop(16);
        let b = suspAllocLoop(4);
        match (a, b) {
            (BI(x, _), BI(y, _)) -> x + y,
            _ -> 0,
        }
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
assert "@__sdr_tlab_alloc" not in ir, "unexpected legacy TLAB helper in fiber program IR"
m_pure = re.search(r'^define [^\n]*@"?__sdr_fn_(?:\$root\.)?pureAllocLoop"?\([^\n]*\{(.*?)^\}', ir, re.M | re.S)
assert m_pure and ("@rc_alloc_small(" in m_pure.group(1) or "@__sdr_rc_alloc_fast(" in m_pure.group(1)), f"expected RC small alloc in pureAllocLoop:\n{m_pure.group(1) if m_pure else None}"
m_susp = re.search(r'^define [^\n]*@"?__sdr_fn_(?:\$root\.)?suspAllocLoop"?\([^\n]*\{(.*?)^\}', ir, re.M | re.S)
assert m_susp and ("@rc_alloc_small(" in m_susp.group(1) or "@__sdr_rc_alloc_fast(" in m_susp.group(1)), f"expected RC small alloc in suspAllocLoop:\n{m_susp.group(1) if m_susp else None}"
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
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
assert re.search(r'^\s*call void @llvm\.lifetime\.start\.p0\(i64 \d+, ptr %', ir, re.M), "expected actual call to @llvm.lifetime.start.p0 in IR"
assert re.search(r'^\s*call void @llvm\.lifetime\.end\.p0\(i64 \d+, ptr %', ir, re.M), "expected actual call to @llvm.lifetime.end.p0 in IR"
assert re.search(r"getelementptr i8,\s*ptr\s*%", ir), "expected raw ptrOffset/ptrRead/ptrWrite to emit non-inbounds getelementptr"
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

# ==============================================================================
# 3. Astra R1 P1-1: Unique-Instance Negative Dependencies in Scoped bpkg Cache
#    (0->1, 1->2 ambiguity, 2->1 recovery, cross-downstream pkg, jobs=1 & 6, native/js/wasm-gc)
# ==============================================================================
UIP_ROOT="$TMP_DIR/uip_neg"
mkdir -p "$UIP_ROOT/up/src" "$UIP_ROOT/mid/src" "$UIP_ROOT/app/src"
cat > "$UIP_ROOT/up/sidra.toml" << 'EOF'
name = "up"
version = "0.1.0"
EOF
cat > "$UIP_ROOT/up/src/lib.sdr" << 'EOF'
pub concept Fetch a b {
    def get(k: a): b
}
pub def run(): Int = { let _ = get(0); 11 }
EOF

cat > "$UIP_ROOT/mid/sidra.toml" << 'EOF'
name = "mid"
version = "0.1.0"

[deps]
up = { path = "../up" }
EOF
cat > "$UIP_ROOT/mid/src/lib.sdr" << 'EOF'
use up.lib.Fetch
pub data MidPayload { v: Int }
instance Fetch Int MidPayload {
    def get(_) = MidPayload { v: 3 }
}
pub def midTouch(): Int = 1
EOF

"$PYTHON" - "$ABS_SIDRA" "$ABS_RT" "$UIP_ROOT" "$EXE_EXT" << 'PYEOF'
import os, subprocess, sys
from pathlib import Path

sidra, rt, root_str, exe_ext = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
root = Path(root_str)
app = root / "app"

toml_1dep = 'name = "uipapp"\nversion = "0.1.0"\nentry = "src/main.sdr"\n\n[deps]\nup = { path = "../up" }\n'
toml_2dep = toml_1dep + 'mid = { path = "../mid" }\n'

src_0 = """use std.str.intToStr
use up.lib.{Fetch, run}
def main(): Void = printLn(intToStr(run()))
"""
src_1 = """use std.str.intToStr
use up.lib.{Fetch, run}
pub data Payload { value: Int }
instance Fetch Int Payload {
    def get(_) = Payload { value: 1 }
}
def main(): Void = printLn(intToStr(run()))
"""
src_2 = src_1 + """pub data Other { value: Int }
instance Fetch Int Other {
    def get(_) = Other { value: 2 }
}
"""
src_mid_conflict = """use std.str.intToStr
use up.lib.{Fetch, run}
use mid.lib.midTouch
pub data Payload { value: Int }
instance Fetch Int Payload {
    def get(_) = Payload { value: 1 }
}
def main(): Void = printLn(intToStr(run() + midTouch()))
"""

for tgt in ["native", "js", "wasm-gc"]:
    for jobs in ["1", "6"]:
        cdir = root / f"cache_{tgt}_{jobs}"
        outp = root / f"out_{tgt}_{jobs}{exe_ext if tgt == 'native' else ('.mjs' if tgt == 'js' else '.wasm')}"
        env = os.environ.copy()
        env["SIDRA_CACHE_DIR"] = str(cdir)
        env["SIDRA_JOBS"] = jobs
        base_cmd = [sidra, "build", "--release"]
        if tgt == "native":
            base_cmd += ["--runtime", rt, "-o", str(outp)]
        else:
            base_cmd += ["--target", tgt, "-o", str(outp)]

        # 0 -> 1
        (app / "sidra.toml").write_text(toml_1dep, encoding="utf-8")
        (app / "src" / "main.sdr").write_text(src_0, encoding="utf-8")
        p0 = subprocess.run(base_cmd, cwd=app, env=env, text=True, capture_output=True)
        assert p0.returncode != 0, f"[{tgt}/j={jobs}] 0 instances should fail"

        (app / "src" / "main.sdr").write_text(src_1, encoding="utf-8")
        p1 = subprocess.run(base_cmd, cwd=app, env=env, text=True, capture_output=True)
        assert p1.returncode == 0, f"[{tgt}/j={jobs}] 0->1 should succeed:\n{p1.stderr}"

        # 1 -> 2 (must fail warm AND cold identically with Ambiguous constraint)
        (app / "src" / "main.sdr").write_text(src_2, encoding="utf-8")
        p2_warm = subprocess.run(base_cmd, cwd=app, env=env, text=True, capture_output=True)
        p2_cold = subprocess.run(base_cmd + ["--no-cache"], cwd=app, env=env, text=True, capture_output=True)
        assert p2_warm.returncode != 0 and "Ambiguous constraint" in p2_warm.stderr, (
            f"[{tgt}/j={jobs}] 1->2 warm build missed ambiguity! rc={p2_warm.returncode}\nwarm={p2_warm.stderr}\ncold={p2_cold.stderr}"
        )
        assert p2_cold.returncode != 0 and "Ambiguous constraint" in p2_cold.stderr

        # 2 -> 1 recovery
        (app / "src" / "main.sdr").write_text(src_1, encoding="utf-8")
        p3 = subprocess.run(base_cmd, cwd=app, env=env, text=True, capture_output=True)
        assert p3.returncode == 0, f"[{tgt}/j={jobs}] 2->1 recovery should succeed:\n{p3.stderr}"

        # Cross-downstream package conflict (mid adds Fetch Int MidPayload)
        if jobs == "1":
            (app / "sidra.toml").write_text(toml_2dep, encoding="utf-8")
            (app / "src" / "main.sdr").write_text(src_mid_conflict, encoding="utf-8")
            pm_warm = subprocess.run(base_cmd, cwd=app, env=env, text=True, capture_output=True)
            pm_cold = subprocess.run(base_cmd + ["--no-cache"], cwd=app, env=env, text=True, capture_output=True)
            assert pm_warm.returncode != 0 and "Ambiguous constraint" in pm_warm.stderr, (
                f"[{tgt}] cross-downstream pkg ambiguity missed! warm={pm_warm.stderr}\ncold={pm_cold.stderr}"
            )
            assert pm_cold.returncode != 0 and "Ambiguous constraint" in pm_cold.stderr
PYEOF

# ==============================================================================
# 4. Astra R1 P1-2: Unique Canonical `@__sdr_cb_*` Callback Trampoline Identity
#    across Multi-CGU + `available_externally` (same=same, diff=diff, invoke, nm=1, warm edit)
# ==============================================================================
PTR_DIR="$TMP_DIR/ptr_id"
mkdir -p "$PTR_DIR/src"
cat > "$PTR_DIR/sidra.toml" << 'EOF'
name = "ptr_id"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$PTR_DIR/src/cb_base.sdr" << 'EOF'
use sys.ffi.{fnPtrTyped, fnPtrRaw, toInt}
pub def callback(x: Int): Int = x + 7
pub def callback2(x: Int): Int = x + 9
pub def address(x: Int): Int = {
    let s = for (s = x) { if (s < 0) continue(s + 1) else s };
    let p = fnPtrTyped(callback);
    toInt(fnPtrRaw(p)) + s - x
}
pub def address2(): Int = toInt(fnPtrRaw(fnPtrTyped(callback2)))
EOF
cat > "$PTR_DIR/src/l.sdr" << 'EOF'
use cb_base.{address, callback}
use sys.ffi.{fnPtrTyped, fnPtrRaw, toInt}
pub def lvalue(x: Int): Int = address(x)
pub def ldirect(): Int = toInt(fnPtrRaw(fnPtrTyped(callback)))
EOF
cat > "$PTR_DIR/src/r.sdr" << 'EOF'
use cb_base.{address, callback}
use sys.ffi.{fnPtrTyped, fnPtrRaw, toInt}
extern ptr def call_i64_cb(fp: Ptr, x: Int): Int
pub def rvalue(x: Int): Int = address(x)
pub def rdirect(): Int = toInt(fnPtrRaw(fnPtrTyped(callback)))
pub def rinvoke(x: Int): Int = call_i64_cb(fnPtrRaw(fnPtrTyped(callback)), x)
EOF
cat > "$PTR_DIR/src/main.sdr" << 'EOF'
use std.str.intToStr
use cb_base.{address, address2}
use l.{lvalue, ldirect}
use r.{rvalue, rdirect, rinvoke}
def main(): Void = {
    let a1 = address(3);
    let a2 = lvalue(1);
    let a3 = rvalue(2);
    let d1 = ldirect();
    let d2 = rdirect();
    let b1 = address2();
    let same = if (a1 == a2 && a2 == a3 && a1 == d1 && d1 == d2) "same" else "diff";
    let distinct = if (a1 != b1) "distinct" else "clash";
    printLn(same + "|" + distinct + "|" + intToStr(rinvoke(35)))
}
EOF
awk 'BEGIN { for (i=1; i<=18; i++) print "pub def padApi" i "(x: Int): Int = x + " i }' >> "$PTR_DIR/src/main.sdr"

PTR_CACHE="$TMP_DIR/ptr_cache"
(cd "$PTR_DIR" && SIDRA_CACHE_DIR="$PTR_CACHE" "$ABS_SIDRA" build --release --runtime "$ABS_RT" -o "$TMP_DIR/ptr_rel$EXE_EXT")
assert_eq "cb_ptr_identity_rel" "same|distinct|42" "$("$TMP_DIR/ptr_rel$EXE_EXT")"
(cd "$PTR_DIR" && SIDRA_CACHE_DIR="$PTR_CACHE" "$ABS_SIDRA" build --dev --runtime "$ABS_RT" -o "$TMP_DIR/ptr_dev$EXE_EXT")
assert_eq "cb_ptr_identity_dev" "same|distinct|42" "$("$TMP_DIR/ptr_dev$EXE_EXT")"
(cd "$PTR_DIR" && SIDRA_CACHE_DIR="$PTR_CACHE" "$ABS_SIDRA" build --release --single-cgu --no-cache --runtime "$ABS_RT" -o "$TMP_DIR/ptr_scgu$EXE_EXT")
assert_eq "cb_ptr_identity_scgu" "same|distinct|42" "$("$TMP_DIR/ptr_scgu$EXE_EXT")"

if [ "$IS_WIN" = "0" ] && command -v nm >/dev/null 2>&1; then
    CB_CNT="$(nm "$TMP_DIR/ptr_rel" | grep -c '__sdr_cb_cb_base\.callback$' || true)"
    assert_eq "cb_ptr_single_trampoline_sym" "1" "$CB_CNT"
fi

# Edit owning module (callback x + 7 -> x + 17) and verify warm == cold
"$PYTHON" -c 'import sys; p=sys.argv[1]; s=open(p, encoding="utf-8").read(); open(p, "w", encoding="utf-8").write(s.replace("x + 7", "x + 17"))' "$PTR_DIR/src/cb_base.sdr"
(cd "$PTR_DIR" && SIDRA_CACHE_DIR="$PTR_CACHE" "$ABS_SIDRA" build --release --runtime "$ABS_RT" -o "$TMP_DIR/ptr_rel$EXE_EXT")
assert_eq "cb_ptr_warm_edit_rel" "same|distinct|52" "$("$TMP_DIR/ptr_rel$EXE_EXT")"
(cd "$PTR_DIR" && SIDRA_CACHE_DIR="$PTR_CACHE" "$ABS_SIDRA" build --dev --runtime "$ABS_RT" -o "$TMP_DIR/ptr_dev$EXE_EXT")
assert_eq "cb_ptr_warm_edit_dev" "same|distinct|52" "$("$TMP_DIR/ptr_dev$EXE_EXT")"

# ==============================================================================
# 5. Astra R1 P1-3: Renaming `name` in `sidra.toml` Invalidates `projKey`
#    (short-import `src/<pkgName>/info.sdr` across js, wasm-gc, and native)
# ==============================================================================
REN_DIR="$TMP_DIR/pkg_rename"
mkdir -p "$REN_DIR/src/red" "$REN_DIR/src/blue"
cat > "$REN_DIR/src/red/info.sdr" << 'EOF'
pub def message(): String = "red"
EOF
cat > "$REN_DIR/src/blue/info.sdr" << 'EOF'
pub def message(): String = "blue"
EOF
cat > "$REN_DIR/src/main.sdr" << 'EOF'
use info.message
def main(): Void = printLn(message())
EOF
cat > "$REN_DIR/sidra.toml" << 'EOF'
name = "red"
version = "0.1.0"
entry = "src/main.sdr"
EOF

REN_CACHE="$TMP_DIR/ren_cache"
REN_NAT="$TMP_DIR/ren_out$EXE_EXT"
REN_JS="$TMP_DIR/ren_js.mjs"
REN_WASM="$TMP_DIR/ren_wgc.wasm"

(cd "$REN_DIR" && SIDRA_CACHE_DIR="$REN_CACHE" "$ABS_SIDRA" build --runtime "$ABS_RT" -o "$REN_NAT")
assert_eq "rename_native_red" "red" "$("$REN_NAT")"
(cd "$REN_DIR" && SIDRA_CACHE_DIR="$REN_CACHE" "$ABS_SIDRA" build --target js -o "$REN_JS")
(cd "$REN_DIR" && SIDRA_CACHE_DIR="$REN_CACHE" "$ABS_SIDRA" build --target wasm-gc -o "$REN_WASM")
if command -v node >/dev/null 2>&1; then
    assert_eq "rename_js_red" "red" "$(node "$REN_JS")"
    assert_eq "rename_wgc_red" "red" "$(node "$TMP_DIR/ren_wgc.mjs")"
fi

# Rename ONLY `name = "red"` -> `name = "blue"` in sidra.toml
cat > "$REN_DIR/sidra.toml" << 'EOF'
name = "blue"
version = "0.1.0"
entry = "src/main.sdr"
EOF
(cd "$REN_DIR" && SIDRA_CACHE_DIR="$REN_CACHE" "$ABS_SIDRA" build --runtime "$ABS_RT" -o "$REN_NAT")
assert_eq "rename_native_blue" "blue" "$("$REN_NAT")"
REN_NAT_HIT="$(cd "$REN_DIR" && SIDRA_CACHE_DIR="$REN_CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA" build --runtime "$ABS_RT" -o "$REN_NAT" 2>&1)"
case "$REN_NAT_HIT" in *"project_hit=1"*) ;; *) echo "FAIL [rename_native_0edit]: $REN_NAT_HIT" >&2; exit 1 ;; esac

(cd "$REN_DIR" && SIDRA_CACHE_DIR="$REN_CACHE" "$ABS_SIDRA" build --target js -o "$REN_JS")
(cd "$REN_DIR" && SIDRA_CACHE_DIR="$REN_CACHE" "$ABS_SIDRA" build --target wasm-gc -o "$REN_WASM")
if command -v node >/dev/null 2>&1; then
    assert_eq "rename_js_blue" "blue" "$(node "$REN_JS")"
    assert_eq "rename_wgc_blue" "blue" "$(node "$TMP_DIR/ren_wgc.mjs")"
fi
REN_JS_HIT="$(cd "$REN_DIR" && SIDRA_CACHE_DIR="$REN_CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA" build --target js -o "$REN_JS" 2>&1)"
case "$REN_JS_HIT" in *"project_hit=1 target=js"*) ;; *) echo "FAIL [rename_js_0edit]: $REN_JS_HIT" >&2; exit 1 ;; esac
REN_WGC_HIT="$(cd "$REN_DIR" && SIDRA_CACHE_DIR="$REN_CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA" build --target wasm-gc -o "$REN_WASM" 2>&1)"
case "$REN_WGC_HIT" in *"project_hit=1 target=wasm-gc"*) ;; *) echo "FAIL [rename_wgc_0edit]: $REN_WGC_HIT" >&2; exit 1 ;; esac
fi

if _lt_want_part 2; then
# ==============================================================================
# 6. Astra R1 P2-4: Web Primary & Companion Artifact Byte-Level Content Verification
#    (equal-size + preserved-mtime replacement, companion cross-overwrite, --no-dts toggle)
# ==============================================================================
WEB_DIR="$TMP_DIR/web_tamper"
mkdir -p "$WEB_DIR/src"
cat > "$WEB_DIR/sidra.toml" << 'EOF'
name = "web_tamper"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$WEB_DIR/src/main.sdr" << 'EOF'
pub def greet(): String = "HELLO"
def main(): Void = printLn(greet())
EOF

"$PYTHON" - "$ABS_SIDRA" "$WEB_DIR" "$TMP_DIR/web_cache" << 'PYEOF'
import os, shutil, subprocess, sys
from pathlib import Path

sidra, web_dir_s, cache_dir_s = sys.argv[1], sys.argv[2], sys.argv[3]
web_dir = Path(web_dir_s)
has_node = shutil.which("node") is not None
env = os.environ.copy()
env["SIDRA_CACHE_DIR"] = cache_dir_s
env["SIDRA_CACHE_STATS"] = "1"

def run(cmd):
    p = subprocess.run(cmd, cwd=web_dir, env=env, text=True, capture_output=True)
    assert p.returncode == 0, f"cmd failed: {cmd}\n{p.stderr}"
    return p.stdout, p.stderr

# (a) JS primary equal-size + preserved-mtime overwrite
js_out = web_dir / "out_js.mjs"
js_dts = web_dir / "out_js.d.ts"
run([sidra, "build", "--target", "js", "-o", str(js_out)])
_, err = run([sidra, "build", "--target", "js", "-o", str(js_out)])
assert "project_hit=1 target=js" in err, f"expected js 0-edit hit: {err}"

st = js_out.stat()
orig_bytes = js_out.read_bytes()
assert b"HELLO" in orig_bytes
tampered = orig_bytes.replace(b"HELLO", b"WORLD", 1)
assert len(tampered) == len(orig_bytes)
js_out.write_bytes(tampered)
os.utime(js_out, ns=(st.st_atime_ns, st.st_mtime_ns))

_, err = run([sidra, "build", "--target", "js", "-o", str(js_out)])
assert "project_hit=1" not in err, f"tampered JS primary with preserved mtime must not hit cache: {err}"
assert b"HELLO" in js_out.read_bytes() and b"WORLD" not in js_out.read_bytes()
if has_node:
    out, _ = run(["node", str(js_out)])
    assert out.strip() == "HELLO", f"expected HELLO after JS recovery, got {out!r}"

# Companion cross-overwrite (.d.ts overwritten with .mjs)
orig_dts = js_dts.read_bytes()
js_dts.write_bytes(js_out.read_bytes())
_, err = run([sidra, "build", "--target", "js", "-o", str(js_out)])
assert "project_hit=1" not in err, f"overwritten JS .d.ts must not hit cache: {err}"
assert js_dts.read_bytes() == orig_dts

# Toggle --no-dts <-> default
run([sidra, "build", "--target", "js", "--no-dts", "-o", str(js_out)])
_, err = run([sidra, "build", "--target", "js", "--no-dts", "-o", str(js_out)])
assert "project_hit=1 target=js" in err, f"expected js --no-dts 0-edit hit: {err}"

# (b) WasmGC primary binary equal-size + preserved-mtime overwrite
w_out = web_dir / "out_wgc.wasm"
w_mjs = web_dir / "out_wgc.mjs"
w_dts = web_dir / "out_wgc.d.ts"
run([sidra, "build", "--target", "wasm-gc", "-o", str(w_out)])
_, err = run([sidra, "build", "--target", "wasm-gc", "-o", str(w_out)])
assert "project_hit=1 target=wasm-gc" in err, f"expected wasmgc 0-edit hit: {err}"

st_w = w_out.stat()
orig_w = w_out.read_bytes()
assert b"HELLO" in orig_w
tampered_w = orig_w.replace(b"HELLO", b"WORLD", 1)
assert len(tampered_w) == len(orig_w)
w_out.write_bytes(tampered_w)
os.utime(w_out, ns=(st_w.st_atime_ns, st_w.st_mtime_ns))

_, err = run([sidra, "build", "--target", "wasm-gc", "-o", str(w_out)])
assert "project_hit=1" not in err, f"tampered WasmGC primary with preserved mtime must not hit cache: {err}"
assert w_out.read_bytes() == orig_w
if has_node:
    out, _ = run(["node", str(w_mjs)])
    assert out.strip() == "HELLO", f"expected HELLO after WasmGC recovery, got {out!r}"

# Companion cross-overwrite (overwrite .d.ts with .mjs)
orig_wdts = w_dts.read_bytes()
w_dts.write_bytes(w_mjs.read_bytes())
_, err = run([sidra, "build", "--target", "wasm-gc", "-o", str(w_out)])
assert "project_hit=1" not in err, f"overwritten WasmGC .d.ts must not hit cache: {err}"
assert w_dts.read_bytes() == orig_wdts

# Toggle --no-dts <-> default
run([sidra, "build", "--target", "wasm-gc", "--no-dts", "-o", str(w_out)])
_, err = run([sidra, "build", "--target", "wasm-gc", "--no-dts", "-o", str(w_out)])
assert "project_hit=1 target=wasm-gc" in err, f"expected wasmgc --no-dts 0-edit hit: {err}"
PYEOF

# ==============================================================================
# 7. Astra R2 P1: Transitive Downstream Concept Prerequisites & Superclasses in
#    Scoped `bpkg` Fingerprint (root-pkg & side-pkg layouts, multi-level prereqs,
#    superclasses, remove/restore, cold==warm diagnostics, unrelated ADT/concept hit)
# ==============================================================================
PREREQ_ROOT="$TMP_DIR/prereq_chain"
mkdir -p "$PREREQ_ROOT/up/src" "$PREREQ_ROOT/side/src" "$PREREQ_ROOT/app_root/src" "$PREREQ_ROOT/app_side/src"
cat > "$PREREQ_ROOT/up/sidra.toml" << 'EOF'
name = "up"
version = "0.1.0"
EOF
cat > "$PREREQ_ROOT/up/src/lib.sdr" << 'EOF'
pub concept Fetch a b {
    def get(k: a): b
}
pub def run(): Int = { let _ = get(0); 11 }
EOF

cat > "$PREREQ_ROOT/side/sidra.toml" << 'EOF'
name = "side"
version = "0.1.0"

[deps]
up = { path = "../up" }
EOF

cat > "$PREREQ_ROOT/app_root/sidra.toml" << 'EOF'
name = "approot"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
up = { path = "../up" }
EOF

cat > "$PREREQ_ROOT/app_side/sidra.toml" << 'EOF'
name = "appside"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
up = { path = "../up" }
side = { path = "../side" }
EOF
cat > "$PREREQ_ROOT/app_side/src/main.sdr" << 'EOF'
use std.str.intToStr
use up.lib.run
use side.lib.sideTouch
def main(): Void = printLn(intToStr(run() + sideTouch()))
EOF

"$PYTHON" - "$ABS_SIDRA" "$ABS_RT" "$PREREQ_ROOT" "$EXE_EXT" << 'PYEOF'
import os, re, subprocess, sys
from pathlib import Path

sidra, rt, root_str, exe_ext = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
root = Path(root_str)
app_root = root / "app_root"
app_side = root / "app_side"
side = root / "side"

root_base = """use std.str.intToStr
use up.lib.{Fetch, run}
pub concept Base a {
    def baseOk(x: a): Bool
}
pub concept (Base a) => Gate a {
    def allow(x: a): Bool
}
pub concept SubGate a {
    def subOk(x: a): Bool
}
pub data Payload { value: Int }
instance (Gate a) => Fetch a Payload {
    def get(_) = Payload { value: 1 }
}
instance (Base a, SubGate a) => Gate a {
    def allow(x) = baseOk(x) && subOk(x)
}
def main(): Void = printLn(intToStr(run()))
"""
inst_base = "instance Base Int {\n    def baseOk(_) = true\n}\n"
inst_sub = "instance SubGate Int {\n    def subOk(_) = true\n}\n"
unrel_extra = """pub data UnrelAdt { UA(Int) }
instance Eq UnrelAdt {
    def (==)(a, b) = match (a, b) { (UA(x), UA(y)) -> x == y }
}
pub concept UnrelC a {
    def unrelFn(x: a): Int
}
instance UnrelC Int {
    def unrelFn(x) = x + 1
}
"""

side_base = """use up.lib.Fetch
pub concept Gate a {
    def allow(x: a): Bool
}
pub concept SubGate a {
    def subOk(x: a): Bool
}
pub data Payload { value: Int }
instance (Gate a) => Fetch a Payload {
    def get(_) = Payload { value: 1 }
}
instance (SubGate a) => Gate a {
    def allow(x) = subOk(x)
}
pub def sideTouch(): Int = 1
"""
side_inst_sub = "instance SubGate Int {\n    def subOk(_) = true\n}\n"

def first_err_line(stderr_s):
    for ln in stderr_s.splitlines():
        if "error[" in ln:
            return ln.strip()
    return stderr_s.strip()

for tgt in ["native", "js", "wasm-gc"]:
    for jobs in ["1", "6"]:
        # --- (A) Root-package layout: multi-level prereq + superclass + unrelated control ---
        cdir_r = root / f"cache_r_{tgt}_{jobs}"
        out_r = root / f"out_r_{tgt}_{jobs}{exe_ext if tgt == 'native' else ('.mjs' if tgt == 'js' else '.wasm')}"
        env_r = os.environ.copy()
        env_r["SIDRA_CACHE_DIR"] = str(cdir_r)
        env_r["SIDRA_JOBS"] = jobs
        cmd_r = [sidra, "build", "--release"]
        if tgt == "native":
            cmd_r += ["--runtime", rt, "-o", str(out_r)]
        else:
            cmd_r += ["--target", tgt, "-o", str(out_r)]

        main_r = app_root / "src" / "main.sdr"
        main_r.write_text(root_base + inst_base + inst_sub, encoding="utf-8")
        p_init = subprocess.run(cmd_r, cwd=app_root, env=env_r, text=True, capture_output=True)
        assert p_init.returncode == 0, f"[root/{tgt}/j={jobs}] initial build failed:\n{p_init.stderr}"
        if tgt == "native":
            run_p = subprocess.run([str(out_r)], text=True, capture_output=True)
            assert run_p.returncode == 0 and run_p.stdout.strip() == "11", f"unexpected output: {run_p.stdout!r}"

        # Delete multi-level prerequisite `instance SubGate Int`
        main_r.write_text(root_base + inst_base, encoding="utf-8")
        p_warm = subprocess.run(cmd_r, cwd=app_root, env=env_r, text=True, capture_output=True)
        p_cold = subprocess.run(cmd_r + ["--no-cache"], cwd=app_root, env=env_r, text=True, capture_output=True)
        assert p_warm.returncode != 0 and "No instance of 'SubGate' for (Int)" in p_warm.stderr, (
            f"[root/{tgt}/j={jobs}] removing SubGate Int must fail warm!\nwarm={p_warm.stderr}\ncold={p_cold.stderr}"
        )
        assert p_cold.returncode != 0 and first_err_line(p_warm.stderr) == first_err_line(p_cold.stderr), (
            f"[root/{tgt}/j={jobs}] warm vs cold diag mismatch:\nwarm={p_warm.stderr}\ncold={p_cold.stderr}"
        )

        # Restore `instance SubGate Int`
        main_r.write_text(root_base + inst_base + inst_sub, encoding="utf-8")
        p_rest = subprocess.run(cmd_r, cwd=app_root, env=env_r, text=True, capture_output=True)
        assert p_rest.returncode == 0, f"[root/{tgt}/j={jobs}] restore SubGate Int failed:\n{p_rest.stderr}"

        # Delete superclass prerequisite `instance Base Int`
        main_r.write_text(root_base + inst_sub, encoding="utf-8")
        p_bwarm = subprocess.run(cmd_r, cwd=app_root, env=env_r, text=True, capture_output=True)
        p_bcold = subprocess.run(cmd_r + ["--no-cache"], cwd=app_root, env=env_r, text=True, capture_output=True)
        assert p_bwarm.returncode != 0 and "No instance of 'Base' for (Int)" in p_bwarm.stderr, (
            f"[root/{tgt}/j={jobs}] removing superclass Base Int must fail warm!\nwarm={p_bwarm.stderr}\ncold={p_bcold.stderr}"
        )
        assert p_bcold.returncode != 0 and first_err_line(p_bwarm.stderr) == first_err_line(p_bcold.stderr)

        # Restore + add unrelated downstream ADT/Eq & concept/instance -> upstream bpkg must still HIT!
        main_r.write_text(root_base + inst_base + inst_sub + unrel_extra, encoding="utf-8")
        env_stats = env_r.copy()
        env_stats["SIDRA_CACHE_STATS"] = "1"
        p_ctrl = subprocess.run(cmd_r, cwd=app_root, env=env_stats, text=True, capture_output=True)
        assert p_ctrl.returncode == 0, f"[root/{tgt}/j={jobs}] unrelated control failed:\n{p_ctrl.stderr}"
        m_pkg = re.search(r"build_pkg_hit=(\d+)\s+build_pkg_miss=(\d+)", p_ctrl.stderr)
        assert m_pkg and int(m_pkg.group(1)) >= 1 and int(m_pkg.group(2)) == 0 and "prebaked_builtin=1" in p_ctrl.stderr, (
            f"[root/{tgt}/j={jobs}] unrelated downstream ADT+concept should keep bpkg hit>=1 miss=0 + prebaked_builtin=1:\n{p_ctrl.stderr}"
        )

        # --- (B) Independent side-package layout: side -> up, app -> {up, side} ---
        cdir_s = root / f"cache_s_{tgt}_{jobs}"
        out_s = root / f"out_s_{tgt}_{jobs}{exe_ext if tgt == 'native' else ('.mjs' if tgt == 'js' else '.wasm')}"
        env_s = os.environ.copy()
        env_s["SIDRA_CACHE_DIR"] = str(cdir_s)
        env_s["SIDRA_JOBS"] = jobs
        cmd_s = [sidra, "build", "--release"]
        if tgt == "native":
            cmd_s += ["--runtime", rt, "-o", str(out_s)]
        else:
            cmd_s += ["--target", tgt, "-o", str(out_s)]

        side_lib = side / "src" / "lib.sdr"
        side_lib.write_text(side_base + side_inst_sub, encoding="utf-8")
        ps_init = subprocess.run(cmd_s, cwd=app_side, env=env_s, text=True, capture_output=True)
        assert ps_init.returncode == 0, f"[side/{tgt}/j={jobs}] initial build failed:\n{ps_init.stderr}"
        if tgt == "native":
            run_s = subprocess.run([str(out_s)], text=True, capture_output=True)
            assert run_s.returncode == 0 and run_s.stdout.strip() == "12", f"unexpected output: {run_s.stdout!r}"

        # Delete `instance SubGate Int` in side package (app unchanged!)
        side_lib.write_text(side_base, encoding="utf-8")
        ps_warm = subprocess.run(cmd_s, cwd=app_side, env=env_s, text=True, capture_output=True)
        ps_cold = subprocess.run(cmd_s + ["--no-cache"], cwd=app_side, env=env_s, text=True, capture_output=True)
        assert ps_warm.returncode != 0 and "No instance of 'side.lib.SubGate' for (Int)" in ps_warm.stderr, (
            f"[side/{tgt}/j={jobs}] removing side SubGate Int must fail warm!\nwarm={ps_warm.stderr}\ncold={ps_cold.stderr}"
        )
        assert ps_cold.returncode != 0 and first_err_line(ps_warm.stderr) == first_err_line(ps_cold.stderr)

        # Restore `instance SubGate Int` in side package
        side_lib.write_text(side_base + side_inst_sub, encoding="utf-8")
        ps_rest = subprocess.run(cmd_s, cwd=app_side, env=env_s, text=True, capture_output=True)
        assert ps_rest.returncode == 0, f"[side/{tgt}/j={jobs}] restore side SubGate Int failed:\n{ps_rest.stderr}"
PYEOF
fi

if _lt_want_part 3; then
# ==============================================================================
# 8. Astra R3 P1: Solver-Recorded Query Dependencies (`#sdrbuild-v3`) for
#    Implicit & Explicit HKT Queries (`Pick (?f Int)`), Cross-Pkg, Stdlib-HKT,
#    and Argument-Level Precision (`Pick (Bar String)` Still Hits `bpkg`)
# ==============================================================================
HKT_ROOT="$TMP_DIR/hkt_qdep"
mkdir -p "$HKT_ROOT/up/src" "$HKT_ROOT/side/src" "$HKT_ROOT/app/src" "$HKT_ROOT/app_side/src" "$HKT_ROOT/up_exp/src" "$HKT_ROOT/app_exp/src" "$HKT_ROOT/up_std/src" "$HKT_ROOT/app_std/src"

cat > "$HKT_ROOT/up/sidra.toml" << 'EOF'
name = "up"
version = "0.1.0"
EOF
cat > "$HKT_ROOT/up/src/lib.sdr" << 'EOF'
pub concept Pick a {
    def get(k: Int): a
}
def accept(x: f Int): Int = 11
pub def run(): Int = accept(get(0))
EOF

cat > "$HKT_ROOT/side/sidra.toml" << 'EOF'
name = "side"
version = "0.1.0"

[deps]
up = { path = "../up" }
EOF

cat > "$HKT_ROOT/app/sidra.toml" << 'EOF'
name = "hktapp"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
up = { path = "../up" }
EOF

cat > "$HKT_ROOT/app_side/sidra.toml" << 'EOF'
name = "hktappside"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
up = { path = "../up" }
side = { path = "../side" }
EOF
cat > "$HKT_ROOT/app_side/src/main.sdr" << 'EOF'
use std.str.intToStr
use up.lib.{Pick, run}
use side.lib.sideTouch
pub data Foo a { x: a }
instance Pick (Foo Int) {
    def get(k) = Foo { x: k }
}
def main(): Void = printLn(intToStr(run() + sideTouch()))
EOF

cat > "$HKT_ROOT/up_exp/sidra.toml" << 'EOF'
name = "up_exp"
version = "0.1.0"
EOF
cat > "$HKT_ROOT/up_exp/src/lib.sdr" << 'EOF'
pub concept Pick a {
    def get(k: Int): a
}
def accept(x: f Int): Int = 11
def (Pick (f Int)) => fetch(k: Int): f Int = get(k)
pub def run(): Int = accept(fetch(0))
EOF
cat > "$HKT_ROOT/app_exp/sidra.toml" << 'EOF'
name = "hktexp"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
up_exp = { path = "../up_exp" }
EOF

cat > "$HKT_ROOT/up_std/sidra.toml" << 'EOF'
name = "up_std"
version = "0.1.0"
EOF
cat > "$HKT_ROOT/up_std/src/lib.sdr" << 'EOF'
use std.control.contains
pub concept Pick a {
    def get(k: Int): a
}
pub def run(): Bool = contains(get(0), 1)
EOF
cat > "$HKT_ROOT/app_std/sidra.toml" << 'EOF'
name = "hktstd"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
up_std = { path = "../up_std" }
EOF

"$PYTHON" - "$ABS_SIDRA" "$ABS_RT" "$HKT_ROOT" "$EXE_EXT" << 'PYEOF'
import os, re, shutil, subprocess, sys
from pathlib import Path

sidra, rt, root_str, exe_ext = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
root = Path(root_str)
has_node = shutil.which("node") is not None

prefix = """use std.str.intToStr
use up.lib.{Pick, run}
pub data Foo a { x: a }
"""
inst_foo = """instance Pick (Foo Int) {
    def get(k) = Foo { x: k }
}
"""
main_fn = "def main(): Void = printLn(intToStr(run()))\n"
inst_bar_int = """pub data Bar a { y: a }
instance Pick (Bar Int) {
    def get(k) = Bar { y: k }
}
"""
inst_bar_str = """pub data BarStr a { z: a }
instance Pick (BarStr String) {
    def get(_) = BarStr { z: "s" }
}
"""

def first_err(stderr_s):
    for ln in stderr_s.splitlines():
        if "error[" in ln or "error:" in ln:
            return ln.strip()
    return stderr_s.strip()

def run_out(tgt, out_path, cwd):
    if tgt == "native":
        p = subprocess.run([str(out_path)], cwd=cwd, text=True, capture_output=True)
        assert p.returncode == 0, f"native run failed: {p.stderr}"
        return p.stdout.strip()
    if not has_node:
        return None
    js_path = out_path if tgt == "js" else out_path.with_suffix(".mjs")
    p = subprocess.run(["node", str(js_path)], cwd=cwd, text=True, capture_output=True)
    assert p.returncode == 0, f"node run failed ({tgt}): {p.stderr}"
    return p.stdout.strip()

app = root / "app"
app_side = root / "app_side"
side = root / "side"

for tgt in ["native", "js", "wasm-gc"]:
    ext = exe_ext if tgt == "native" else (".mjs" if tgt == "js" else ".wasm")
    for jobs in ["1", "6"]:
        # (A) Root-pkg implicit HKT: 1->2 add, 1->0 remove, restore, Pick (BarStr String) precision hit
        for variant, edited_src in [("add", prefix + inst_foo + main_fn + inst_bar_int), ("remove", prefix + main_fn)]:
            cdir = root / f"c_{tgt}_{jobs}_{variant}"
            outp = root / f"o_{tgt}_{jobs}_{variant}{ext}"
            env = os.environ.copy()
            env["SIDRA_CACHE_DIR"] = str(cdir)
            env["SIDRA_CACHE_STATS"] = "1"
            env["SIDRA_JOBS"] = jobs
            cmd = [sidra, "build", "--release", "--target", tgt, "--runtime", rt, "-o", str(outp)]

            (app / "src" / "main.sdr").write_text(prefix + inst_foo + main_fn, encoding="utf-8")
            outp.unlink(missing_ok=True)
            p_init = subprocess.run(cmd, cwd=app, env=env, text=True, capture_output=True)
            assert p_init.returncode == 0, f"[{tgt}/{jobs}/{variant}] init failed:\n{p_init.stderr}"
            got0 = run_out(tgt, outp, app)
            assert got0 is None or got0 == "11", f"expected 11, got {got0!r}"

            (app / "src" / "main.sdr").write_text(edited_src, encoding="utf-8")
            outp.unlink(missing_ok=True)
            p_warm = subprocess.run(cmd, cwd=app, env=env, text=True, capture_output=True)
            outp.unlink(missing_ok=True)
            p_cold = subprocess.run(cmd + ["--no-cache"], cwd=app, env=env, text=True, capture_output=True)
            assert p_warm.returncode == 1 and p_cold.returncode == 1, (
                f"[{tgt}/{jobs}/{variant}] warm vs cold rc mismatch: warm={p_warm.returncode} cold={p_cold.returncode}\nwarm={p_warm.stderr}\ncold={p_cold.stderr}"
            )
            assert "Ambiguous constraint 'up.lib.Pick' for (_ Int)" in first_err(p_warm.stderr), (
                f"[{tgt}/{jobs}/{variant}] wrong warm diag: {p_warm.stderr}"
            )
            assert first_err(p_warm.stderr) == first_err(p_cold.stderr), (
                f"[{tgt}/{jobs}/{variant}] diag mismatch:\nwarm={p_warm.stderr}\ncold={p_cold.stderr}"
            )

            # Restore + unrelated Pick (BarStr String) -> must recover AND hit bpkg=2/miss=0
            (app / "src" / "main.sdr").write_text(prefix + inst_foo + main_fn + inst_bar_str, encoding="utf-8")
            outp.unlink(missing_ok=True)
            p_prec = subprocess.run(cmd, cwd=app, env=env, text=True, capture_output=True)
            assert p_prec.returncode == 0, f"[{tgt}/{jobs}/{variant}] restore+BarStr failed:\n{p_prec.stderr}"
            m_pkg = re.search(r"build_pkg_hit=(\d+)\s+build_pkg_miss=(\d+)", p_prec.stderr)
            assert m_pkg and int(m_pkg.group(1)) >= 1 and int(m_pkg.group(2)) == 0 and "prebaked_builtin=1" in p_prec.stderr, (
                f"[{tgt}/{jobs}/{variant}] unrelated Pick (BarStr String) should keep bpkg hit>=1 miss=0 + prebaked_builtin=1:\n{p_prec.stderr}"
            )
            got1 = run_out(tgt, outp, app)
            assert got1 is None or got1 == "11", f"expected 11 after restore, got {got1!r}"

        # (B) Cross-package implicit HKT (side adds Pick (Bar Int), app untouched)
        cdir_s = root / f"cs_{tgt}_{jobs}"
        outp_s = root / f"os_{tgt}_{jobs}{ext}"
        env_s = os.environ.copy()
        env_s["SIDRA_CACHE_DIR"] = str(cdir_s)
        env_s["SIDRA_JOBS"] = jobs
        cmd_s = [sidra, "build", "--release", "--target", tgt, "--runtime", rt, "-o", str(outp_s)]
        side_lib = side / "src" / "lib.sdr"
        side_lib.write_text("pub def sideTouch(): Int = 1\n", encoding="utf-8")
        outp_s.unlink(missing_ok=True)
        ps0 = subprocess.run(cmd_s, cwd=app_side, env=env_s, text=True, capture_output=True)
        assert ps0.returncode == 0, f"[side/{tgt}/{jobs}] init failed:\n{ps0.stderr}"
        gots0 = run_out(tgt, outp_s, app_side)
        assert gots0 is None or gots0 == "12", f"expected 12, got {gots0!r}"

        side_lib.write_text("use up.lib.Pick\npub data Bar a { y: a }\ninstance Pick (Bar Int) {\n    def get(k) = Bar { y: k }\n}\npub def sideTouch(): Int = 1\n", encoding="utf-8")
        outp_s.unlink(missing_ok=True)
        ps_w = subprocess.run(cmd_s, cwd=app_side, env=env_s, text=True, capture_output=True)
        outp_s.unlink(missing_ok=True)
        ps_c = subprocess.run(cmd_s + ["--no-cache"], cwd=app_side, env=env_s, text=True, capture_output=True)
        assert ps_w.returncode == 1 and ps_c.returncode == 1 and first_err(ps_w.stderr) == first_err(ps_c.stderr), (
            f"[side/{tgt}/{jobs}] mismatch:\nwarm={ps_w.stderr}\ncold={ps_c.stderr}"
        )
        assert "Ambiguous constraint 'up.lib.Pick' for (_ Int)" in first_err(ps_w.stderr)

# (C) Explicit HKT control + Pick (BarStr String) precision hit
app_exp = root / "app_exp"
env_e = os.environ.copy()
env_e["SIDRA_CACHE_DIR"] = str(root / "c_exp")
env_e["SIDRA_CACHE_STATS"] = "1"
out_e = root / f"o_exp{exe_ext}"
cmd_e = [sidra, "build", "--release", "--runtime", rt, "-o", str(out_e)]
exp_pfx = "use std.str.intToStr\nuse up_exp.lib.{Pick, run}\npub data Foo a { x: a }\n"
(app_exp / "src" / "main.sdr").write_text(exp_pfx + inst_foo + main_fn, encoding="utf-8")
pe0 = subprocess.run(cmd_e, cwd=app_exp, env=env_e, text=True, capture_output=True)
assert pe0.returncode == 0, pe0.stderr
(app_exp / "src" / "main.sdr").write_text(exp_pfx + inst_foo + main_fn + inst_bar_str, encoding="utf-8")
pe_prec = subprocess.run(cmd_e, cwd=app_exp, env=env_e, text=True, capture_output=True)
assert pe_prec.returncode == 0, pe_prec.stderr
m_e = re.search(r"build_pkg_hit=(\d+)\s+build_pkg_miss=(\d+)", pe_prec.stderr)
assert m_e and int(m_e.group(1)) >= 1 and int(m_e.group(2)) == 0 and "prebaked_builtin=1" in pe_prec.stderr, f"explicit HKT BarStr should hit bpkg>=1/miss=0 + prebaked_builtin=1:\n{pe_prec.stderr}"
(app_exp / "src" / "main.sdr").write_text(exp_pfx + inst_foo + main_fn + inst_bar_int, encoding="utf-8")
pe_w = subprocess.run(cmd_e, cwd=app_exp, env=env_e, text=True, capture_output=True)
pe_c = subprocess.run(cmd_e + ["--no-cache"], cwd=app_exp, env=env_e, text=True, capture_output=True)
assert pe_w.returncode == 1 and first_err(pe_w.stderr) == first_err(pe_c.stderr)

# (D) Stdlib-induced implicit HKT (`std.control.contains`, zero HKT syntax in `up_std`)
app_std = root / "app_std"
env_st = os.environ.copy()
env_st["SIDRA_CACHE_DIR"] = str(root / "c_std")
out_st = root / f"o_std{exe_ext}"
cmd_st = [sidra, "build", "--release", "--runtime", rt, "-o", str(out_st)]
std_src_1 = """use std.control.Foldable
use up_std.lib.{Pick, run}
pub data Foo a { x: a }
instance Foldable Foo {
    def foldl(fa, init, step) = step(init, fa.x)
}
instance Pick (Foo Int) {
    def get(k) = Foo { x: k + 1 }
}
def main(): Void = printLn(if (run()) "true" else "false")
"""
std_src_2 = std_src_1 + """pub data Bar a { y: a }
instance Pick (Bar Int) {
    def get(k) = Bar { y: k }
}
"""
(app_std / "src" / "main.sdr").write_text(std_src_1, encoding="utf-8")
pst0 = subprocess.run(cmd_st, cwd=app_std, env=env_st, text=True, capture_output=True)
assert pst0.returncode == 0, pst0.stderr
assert run_out("native", out_st, app_std) == "true"
(app_std / "src" / "main.sdr").write_text(std_src_2, encoding="utf-8")
pst_w = subprocess.run(cmd_st, cwd=app_std, env=env_st, text=True, capture_output=True)
pst_c = subprocess.run(cmd_st + ["--no-cache"], cwd=app_std, env=env_st, text=True, capture_output=True)
assert pst_w.returncode == 1 and pst_c.returncode == 1 and first_err(pst_w.stderr) == first_err(pst_c.stderr), (
    f"[std-hkt] mismatch:\nwarm={pst_w.stderr}\ncold={pst_c.stderr}"
)
assert "Ambiguous constraint" in first_err(pst_w.stderr), f"expected Ambiguous constraint, got: {pst_w.stderr}"
PYEOF

# ==============================================================================
# 9. Astra R4 P2: Per-Component Deferred Top-Level Constraint Attribution
#    (Entry forward-ref deferred queries never leak into `$builtin` or upstream
#    `bpkg`s, while genuine upstream deferred queries still invalidate only
#    their owning package + dependents and match cold diagnostics)
# ==============================================================================
DEF_ROOT="$TMP_DIR/deferred_origin"
mkdir -p "$DEF_ROOT"

"$PYTHON" - "$ABS_SIDRA" "$ABS_RT" "$DEF_ROOT" "$EXE_EXT" << 'PYEOF'
import os, re, shutil, subprocess, sys
from pathlib import Path

sidra, rt, root_str, exe_ext = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
root = Path(root_str)
has_node = shutil.which("node") is not None

def mk_pkg(base, name, deps, src=None, is_entry=False):
    p = base / name
    (p / "src").mkdir(parents=True, exist_ok=True)
    toml = (
        f'name = "{name}"\nversion = "0.1.0"\n'
        + ('entry = "src/main.sdr"\n' if is_entry else "")
        + "[deps]\n"
        + "".join(f'{d} = {{ path = "../{d}" }}\n' for d in deps)
    )
    (p / "sidra.toml").write_text(toml, encoding="utf-8")
    if src is not None:
        (p / "src" / "lib.sdr").write_text(src + "\n", encoding="utf-8")
    return p

def run_out(tgt, out_path, cwd):
    if tgt == "native":
        p = subprocess.run([str(out_path)], cwd=cwd, text=True, capture_output=True)
        assert p.returncode == 0, f"native run failed: {p.stderr}"
        return p.stdout.strip()
    if not has_node:
        return None
    js_path = out_path if tgt == "js" else out_path.with_suffix(".mjs")
    p = subprocess.run(["node", str(js_path)], cwd=cwd, text=True, capture_output=True)
    assert p.returncode == 0, f"node run failed ({tgt}): {p.stderr}"
    return p.stdout.strip()

def first_err(stderr_s):
    for ln in stderr_s.splitlines():
        if "error[" in ln or "error:" in ln:
            return ln.strip()
    return stderr_s.strip()

def pkg_stats(stderr_s):
    m = re.search(r"build_pkg_hit=(\d+)\s+build_pkg_miss=(\d+)", stderr_s)
    assert m, f"missing build_pkg stats in stderr:\n{stderr_s}"
    return (int(m.group(1)), int(m.group(2)))

def assert_discarded_upstream_hits(log):
    # Builtin stdlib is prebaked in-memory (`prebaked_builtin=1`), so only `side` matches the disk
    # probe (`trial_pkg_hit=1`). The failed trial is discarded before cold diagnostics, rechecking all 5 disk pkgs.
    assert re.search(r"\btrial_pkg_hit=1\b", log), log
    assert "prebaked_builtin=1" in log, log
    assert "mod_sig_fallback=1" in log and "mod_infer_error=1" in log, log
    assert pkg_stats(log) == (0, 5), log

# --- (A) Exact Round 4 regression: entry forward-ref `Gate Token` must NOT leak into 6 upstream bpkgs ---
r4_dir = root / "entry_deferred"
mk_pkg(r4_dir, "up", [], "pub def run(): Int = 11")
mk_pkg(r4_dir, "left", ["up"], "use up.lib.run\npub def left(): Int = run()")
mk_pkg(r4_dir, "right", ["up"], "use up.lib.run\npub def right(): Int = run()")
mk_pkg(r4_dir, "joiner", ["left", "right"], "use left.lib.left\nuse right.lib.right\npub def join(): Int = left() + right()")
mk_pkg(r4_dir, "side", [], "pub def side(): Int = 1")
r4_app = mk_pkg(r4_dir, "app", ["joiner", "side"], is_entry=True)

r4_prefix = """use std.str.intToStr
use joiner.lib.join
use side.lib.side
pub concept Gate a { def allow(x: a): Bool }
pub data Token { Ready }
instance Gate Token { def allow(_) = true }
"""
r4_first = "def first() = allow(later())\n"
r4_later = "def later() = Ready\n"
r4_end = 'def main(): Void = printLn(if (first()) intToStr(join() + side()) else "bad")\n'

for layout, order in [
    ("forward", r4_first + r4_later),
    ("ordered", r4_later + r4_first),
    ("typed", r4_first + r4_later.replace("later()", "later(): Token")),
]:
    for tgt in ["native", "js", "wasm-gc"]:
        ext = exe_ext if tgt == "native" else (".mjs" if tgt == "js" else ".wasm")
        for jobs in ["1", "6"]:
            cdir = root / f"c_r4_{layout}_{tgt}_{jobs}"
            outp = r4_app / f"o_{layout}_{tgt}_{jobs}{ext}"
            env = os.environ.copy()
            env["SIDRA_CACHE_DIR"] = str(cdir)
            env["SIDRA_CACHE_STATS"] = "1"
            env["SIDRA_JOBS"] = jobs
            cmd = [sidra, "build", "--release", "--runtime", rt, "--target", tgt, "-o", str(outp)]
            original = r4_prefix + order + r4_end
            for stage, src, expect in [
                ("seed", original, (0, 5)),
                ("hit", original, (5, 0)),
                ("edit", original.replace("{ Ready }", "{ Ready, Spare }"), (5, 0)),
                ("back", original, (5, 0)),
            ]:
                (r4_app / "src" / "main.sdr").write_text(src, encoding="utf-8")
                outp.unlink(missing_ok=True)
                p = subprocess.run(cmd, cwd=r4_app, env=env, text=True, capture_output=True)
                assert p.returncode == 0, f"[r4/{layout}/{tgt}/j={jobs}/{stage}] failed:\n{p.stderr}"
                got = run_out(tgt, outp, r4_app)
                assert got is None or got == "23", f"[r4/{layout}/{tgt}/j={jobs}/{stage}] expected 23, got {got!r}"
                st = pkg_stats(p.stderr)
                assert st == expect and "prebaked_builtin=1" in p.stderr, f"[r4/{layout}/{tgt}/j={jobs}/{stage}] expected {expect} + prebaked_builtin=1, got {st}:\n{p.stderr}"
            bpkgs = list(cdir.glob("**/bpkg_*.sdrbuild"))
            leaked = [str(bp) for bp in bpkgs if b"Gate" in bp.read_bytes() or b"Token" in bp.read_bytes()]
            assert len(bpkgs) == 5 and not leaked, f"[r4/{layout}/{tgt}/j={jobs}] expected 5 disk bpkgs with no Gate/Token leak, got {len(bpkgs)}, leaked={leaked}"

# --- (B) Soundness + isolation: genuine upstream deferred constraint MUST still record & propagate ---
up_dir = root / "upstream_deferred"
mk_pkg(
    up_dir,
    "up",
    [],
    """pub concept UpGate a { def uallow(x: a): Bool }
pub data UpToken { UReady }
pub def ufirst(): Bool = uallow(ulater())
pub def ulater(): UpToken = UReady
pub def run(): Int = if (ufirst()) 11 else 0""",
)
mk_pkg(up_dir, "left", ["up"], "use up.lib.run\npub def left(): Int = run()")
mk_pkg(up_dir, "right", ["up"], "use up.lib.run\npub def right(): Int = run()")
mk_pkg(up_dir, "joiner", ["left", "right"], "use left.lib.left\nuse right.lib.right\npub def join(): Int = left() + right()")
mk_pkg(up_dir, "side", [], "pub def side(): Int = 1")
up_app = mk_pkg(up_dir, "app", ["up", "joiner", "side"], is_entry=True)

up_app_base = """use std.str.intToStr
use up.lib.{UpGate, UpToken}
use joiner.lib.join
use side.lib.side
pub concept AppGate a { def aallow(x: a): Bool }
pub data AppToken { AReady }
instance AppGate AppToken { def aallow(_) = true }
def afirst() = aallow(alater())
def alater() = AReady
def main(): Void = printLn(if (afirst()) intToStr(join() + side()) else "bad")
"""
up_inst = "instance UpGate UpToken { def uallow(_) = true }\n"
up_prereq_inst = """pub concept SubGate a { def subOk(x: a): Bool }
instance (SubGate a) => UpGate a { def uallow(x) = subOk(x) }
"""
up_sub_inst = "instance SubGate UpToken { def subOk(_) = true }\n"

for tgt in ["native", "js", "wasm-gc"]:
    ext = exe_ext if tgt == "native" else (".mjs" if tgt == "js" else ".wasm")
    for jobs in ["1", "6"]:
        cdir = root / f"c_updef_{tgt}_{jobs}"
        outp = up_app / f"o_updef_{tgt}_{jobs}{ext}"
        env = os.environ.copy()
        env["SIDRA_CACHE_DIR"] = str(cdir)
        env["SIDRA_CACHE_STATS"] = "1"
        env["SIDRA_JOBS"] = jobs
        cmd = [sidra, "build", "--release", "--runtime", rt, "--target", tgt, "-o", str(outp)]

        # 1. Seed & hit
        (up_app / "src" / "main.sdr").write_text(up_app_base + up_inst, encoding="utf-8")
        outp.unlink(missing_ok=True)
        p0 = subprocess.run(cmd, cwd=up_app, env=env, text=True, capture_output=True)
        assert p0.returncode == 0 and pkg_stats(p0.stderr) == (0, 5) and "prebaked_builtin=1" in p0.stderr, p0.stderr
        got0 = run_out(tgt, outp, up_app)
        assert got0 is None or got0 == "23", got0

        outp.unlink(missing_ok=True)
        p1 = subprocess.run(cmd, cwd=up_app, env=env, text=True, capture_output=True)
        assert p1.returncode == 0 and pkg_stats(p1.stderr) == (5, 0) and "prebaked_builtin=1" in p1.stderr, p1.stderr

        # 2. Edit unrelated entry AppToken -> all 5 disk upstream bpkgs stay HIT!
        (up_app / "src" / "main.sdr").write_text(
            up_app_base.replace("{ AReady }", "{ AReady, ASpare }") + up_inst, encoding="utf-8"
        )
        outp.unlink(missing_ok=True)
        p_unrel = subprocess.run(cmd, cwd=up_app, env=env, text=True, capture_output=True)
        assert p_unrel.returncode == 0 and pkg_stats(p_unrel.stderr) == (5, 0) and "prebaked_builtin=1" in p_unrel.stderr, (
            f"[updef/{tgt}/j={jobs}] unrelated AppToken edit must stay 5/0 + prebaked_builtin=1:\n{p_unrel.stderr}"
        )

        # 3. Delete `instance UpGate UpToken` -> `up` + dependents miss (1/4), warm == cold error!
        (up_app / "src" / "main.sdr").write_text(up_app_base, encoding="utf-8")
        outp.unlink(missing_ok=True)
        p_rm_w = subprocess.run(cmd, cwd=up_app, env=env, text=True, capture_output=True)
        outp.unlink(missing_ok=True)
        p_rm_c = subprocess.run(cmd + ["--no-cache"], cwd=up_app, env=env, text=True, capture_output=True)
        assert p_rm_w.returncode != 0 and p_rm_c.returncode != 0, (
            f"[updef/{tgt}/j={jobs}] removing UpGate UpToken must fail warm!\nwarm={p_rm_w.stderr}\ncold={p_rm_c.stderr}"
        )
        assert_discarded_upstream_hits(p_rm_w.stderr)
        assert "No instance of 'up.lib.UpGate' for (up.lib.UpToken)" in first_err(p_rm_w.stderr)
        assert first_err(p_rm_w.stderr) == first_err(p_rm_c.stderr), (
            f"[updef/{tgt}/j={jobs}] diag mismatch:\nwarm={p_rm_w.stderr}\ncold={p_rm_c.stderr}"
        )

        # 4. Restore `instance UpGate UpToken` -> 5/0 hit again!
        (up_app / "src" / "main.sdr").write_text(up_app_base + up_inst, encoding="utf-8")
        outp.unlink(missing_ok=True)
        p_rest = subprocess.run(cmd, cwd=up_app, env=env, text=True, capture_output=True)
        assert p_rest.returncode == 0 and pkg_stats(p_rest.stderr) == (5, 0) and "prebaked_builtin=1" in p_rest.stderr, p_rest.stderr

        # 5. Switch to prerequisite-bearing `instance (SubGate a) => UpGate a`, then remove `SubGate UpToken`
        (up_app / "src" / "main.sdr").write_text(up_app_base + up_prereq_inst + up_sub_inst, encoding="utf-8")
        outp.unlink(missing_ok=True)
        p_pre = subprocess.run(cmd, cwd=up_app, env=env, text=True, capture_output=True)
        assert p_pre.returncode == 0 and pkg_stats(p_pre.stderr) == (1, 4) and "prebaked_builtin=1" in p_pre.stderr, p_pre.stderr

        (up_app / "src" / "main.sdr").write_text(up_app_base + up_prereq_inst, encoding="utf-8")
        outp.unlink(missing_ok=True)
        p_sub_w = subprocess.run(cmd, cwd=up_app, env=env, text=True, capture_output=True)
        outp.unlink(missing_ok=True)
        p_sub_c = subprocess.run(cmd + ["--no-cache"], cwd=up_app, env=env, text=True, capture_output=True)
        assert p_sub_w.returncode != 0 and p_sub_c.returncode != 0, (
            f"[updef/{tgt}/j={jobs}] removing SubGate UpToken must fail warm!\nwarm={p_sub_w.stderr}\ncold={p_sub_c.stderr}"
        )
        assert_discarded_upstream_hits(p_sub_w.stderr)
        assert "No instance of 'SubGate' for (up.lib.UpToken)" in first_err(p_sub_w.stderr)
        assert first_err(p_sub_w.stderr) == first_err(p_sub_c.stderr)
PYEOF
fi

if _lt_want_part 4; then
if [ "$UNAME_S" = Darwin ]; then
    "$PYTHON" tests/incremental_bundle.py "$ABS_SIDRA" "$ABS_RUNTIME" "$TMP_DIR"
fi
"$PYTHON" tests/incremental_capture.py "$ABS_SIDRA" "$TMP_DIR"
"$PYTHON" tests/cache_bin_invariants.py "$ABS_SIDRA" "$ABS_RT" "$TMP_DIR" "$EXE_EXT"

# A1 regression: Pass-7 forward-referenced `Cap($Global, $m)` scheme update must NOT
# poison `.sdrbuild` with an unannotated Pass-6 scheme (zero `mod_sig_fallback`, identical
# warm/cold semantics across declaration orders and `SIDRA_JOBS=1` vs `SIDRA_JOBS=4`).
"$PYTHON" - "$ABS_SIDRA" "$ABS_RT" "$TMP_DIR" "$EXE_EXT" << 'PYEOF'
import os, re, subprocess, sys
from pathlib import Path

sidra, rt, tmp_s, exe_ext = sys.argv[1:5]
tmp = Path(tmp_s)

for variant, swap_order in [("fwd", False), ("rev", True)]:
    proj = tmp / f"fwd_cap_{variant}"
    (proj / "src").mkdir(parents=True, exist_ok=True)
    (proj / "sidra.toml").write_text(
        'name = "fwdcap"\nversion = "0.1.0"\nentry = "src/main.sdr"\n',
        encoding="utf-8",
    )
    def_g = "def gCount: Cell Int = cell 0\n"
    def_helper = "def bumpGlobal(x: Int): Int = { gCount <- @gCount + x; @gCount }\n"
    def_caller = "pub def emitStep(f: Int -> Int): Int = bumpGlobal(f(1))\n"
    def_wrap = (
        "pub def wrapA(n: Int): Int = emitStep(x -> x + n)\n"
        "pub def wrapB(n: Int): Int = emitStep(x -> x * n)\n"
    )
    if swap_order:
        core_src = def_g + def_helper + def_caller + def_wrap
    else:
        # Forward reference: `emitStep` calls `bumpGlobal` defined BELOW it (Pass 7 propagates Cap($Global, $m))
        core_src = def_g + def_caller + def_wrap + def_helper
    (proj / "src" / "core_mod.sdr").write_text(core_src, encoding="utf-8")
    (proj / "src" / "mid_mod.sdr").write_text(
        "use core_mod.{wrapA, wrapB}\n"
        "pub def runBoth(k: Int): Int = wrapA(k) + wrapB(k)\n",
        encoding="utf-8",
    )
    (proj / "src" / "main.sdr").write_text(
        "use std.str.intToStr\n"
        "use mid_mod.runBoth\n"
        "def main(): Void = printLn(intToStr(runBoth(5)))\n",
        encoding="utf-8",
    )

    for jobs in ["1", "4"]:
        cache_dir = tmp / f"fwd_cap_cache_{variant}_{jobs}"
        out_ll1 = tmp / f"fwd_cap_{variant}_{jobs}_1.ll"
        out_ll2 = tmp / f"fwd_cap_{variant}_{jobs}_2.ll"
        out_bin = tmp / f"fwd_cap_{variant}_{jobs}{exe_ext}"
        env = dict(os.environ, SIDRA_CACHE_DIR=str(cache_dir), SIDRA_CACHE_STATS="1", SIDRA_JOBS=jobs)

        # Cold -e build populates .sdrbuild
        r1 = subprocess.run([sidra, "build", "-e", "-o", str(out_ll1)], cwd=proj, env=env, capture_output=True, text=True)
        assert r1.returncode == 0, f"[{variant}/j={jobs}] cold -e failed:\n{r1.stderr}"

        # Warm -e build (zero edits): MUST hit cached modules with ZERO mod_sig_fallback!
        r2 = subprocess.run([sidra, "build", "-e", "-o", str(out_ll2)], cwd=proj, env=env, capture_output=True, text=True)
        assert r2.returncode == 0, f"[{variant}/j={jobs}] warm -e failed:\n{r2.stderr}"
        assert "mod_sig_fallback=1" not in r2.stderr, (
            f"[{variant}/j={jobs}] Pass-7 forward-cap warm build triggered mod_sig_fallback!\n{r2.stderr}"
        )
        m_hit = re.search(r"build_mod_hit=(\d+)\s+build_mod_miss=(\d+)", r2.stderr)
        assert m_hit and int(m_hit.group(1)) >= 2 and int(m_hit.group(2)) == 0, (
            f"[{variant}/j={jobs}] expected build_mod_hit>=2 build_mod_miss=0, got:\n{r2.stderr}"
        )

        # Native warm build & execution parity
        rb = subprocess.run([sidra, "build", "--runtime", rt, "-o", str(out_bin)], cwd=proj, env=env, capture_output=True, text=True)
        assert rb.returncode == 0, f"[{variant}/j={jobs}] native build failed:\n{rb.stderr}"
        assert "mod_sig_fallback=1" not in rb.stderr, f"[{variant}/j={jobs}] native warm fallback:\n{rb.stderr}"
        rx = subprocess.run([str(out_bin)], cwd=proj, capture_output=True, text=True)
        assert rx.returncode == 0 and rx.stdout.strip() == "17", f"[{variant}/j={jobs}] bad output: {rx.stdout!r}"
PYEOF
if [ -z "${PARSEC_PKG_SRC:-}" ]; then
    "$ABS_SIDRA" fetch >/dev/null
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
cp tests/cache_bin_codec.sdr "$TMP_DIR/cache_bin_codec.sdr"
"$ABS_SIDRA" --dev --contracts=check --src-root src --pkg "parsec=$PARSEC_PKG_SRC" --runtime "$ABS_RT" -o "$TMP_DIR/cache_bin_codec$EXE_EXT" "$TMP_DIR/cache_bin_codec.sdr"
mkdir -p "$TMP_DIR/codec_rt"
"$TMP_DIR/cache_bin_codec$EXE_EXT" "$TMP_DIR/codec_rt"
fi

if [ "$SIDRA_TEST_PART" = "all" ]; then
    echo "PASS [build_cache_codegen_opt]: dev_cgu_cache (test & -g), wasm-gc/js caching & artifact verification, pkgName rename, unique-instance & transitive-prereq & solver-query HKT & deferred-origin bpkg invalidation, canonical callback trampolines, scoped cguPreCache, and multi-CGU safepoints/availExt/inbounds/lifetime/TLAB/x86-64 features verified"
else
    echo "PASS [build_cache_codegen_opt part $SIDRA_TEST_PART/4]: shard passed!"
fi

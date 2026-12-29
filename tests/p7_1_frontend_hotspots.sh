#!/bin/sh
# Targeted regression tests for P7.1 Frontend Hotspots
set -eu

WIN_DRV_A=""
WIN_DRV_B=""
SIDRA_TEST_PREFIX="sidra_p7_1_tests"
SIDRA_TEST_CLEANUP='for d in "${WIN_DRV_A:-}" "${WIN_DRV_B:-}"; do if [ -n "$d" ]; then subst "$d" /D >/dev/null 2>&1 || true; fi; done'
. "$(dirname "$0")/lib_test.sh"

assert_check_fails() {
    name="$1"
    file="$2"
    expected_pat="$3"
    shift 3
    if out="$("$SIDRA_BIN" check --no-project "$@" "$file" 2>&1)"; then
        echo "FAIL [$name]: expected 'sidra check' failure, got OK" >&2
        exit 1
    fi
    case "$out" in
        *"$expected_pat"*)
            echo "PASS [$name]: rejected with '$expected_pat'"
            PASS=$((PASS + 1))
            ;;
        *)
            echo "FAIL [$name]: expected error containing '$expected_pat', got: $out" >&2
            exit 1
            ;;
    esac
}

# 1. Nested multi-layer lambda captures (`local`, `!Send`, shadowing across let/match/for, contract pause, late unification)
cat > "$TMP_DIR/nested_capture_ok.sdr" << 'EOF'
use std.str.intToStr
use std.option.{Option, Some, None}
use std.conc.{spawn, await}
use sys.ffi.{withStack, writeI64Le, readI64Le}

def gTaintedCell: Cell Int = cell 10

def testScopedNested(): Int =
    withStack(8, sp -> {
        writeI64Le(sp, 0, 41);
        let mk = () -> {
            let step = (delta: Int) -> {
                let inner = () -> readI64Le(sp, 0) + delta;
                inner()
            };
            step(1)
        };
        mk()
    })

def testShadowingInNested(): Int = {
    let x = cell 5;
    let r1 = {
        let x = 20;
        let t = spawn(() -> {
            let f = () -> x + 1;
            f()
        });
        await(t)
    };
    let opt: Option Int = Some(30);
    let r2 = match opt {
        Some(x) -> {
            let t = spawn(() -> {
                let f = () -> x + 2;
                f()
            });
            await(t)
        },
        None -> 0,
    };
    let r3 = cell 0;
    for x in [7, 8] {
        let t = spawn(() -> {
            let f = () -> x;
            f()
        });
        r3 <- @r3 + await(t)
    };
    @x + r1 + r2 + @r3
}

def testTaintedLocal(): Int = {
    let f = () -> {
        let g = () -> @gTaintedCell + 3;
        g()
    };
    f()
}

def helperContractWithTaintedShadow(k: Int): Int
    requires ({ let tmp = k; tmp >= 0 })
    ensures r -> r == k + 1
= {
    let t = spawn(() -> {
        let gTaintedCell = k;
        let inner = () -> gTaintedCell + 1;
        inner()
    });
    await(t)
}

def testContractPauseAndTaintedShadow(): Int =
    withStack(8, sp -> {
        writeI64Le(sp, 0, 5);
        readI64Le(sp, 0) + helperContractWithTaintedShadow(11)
    })

def main(): Void =
    printLn(
        intToStr(testScopedNested()) + "|"
        + intToStr(testShadowingInNested()) + "|"
        + intToStr(testTaintedLocal()) + "|"
        + intToStr(testContractPauseAndTaintedShadow())
    )
EOF

"$SIDRA_BIN" check --no-project "$TMP_DIR/nested_capture_ok.sdr"
"$SIDRA_BIN" --no-project -O2 "$TMP_DIR/nested_capture_ok.sdr" -o "$TMP_DIR/nested_capture_ok$EXE_EXT"
assert_eq "p7_1_nested_capture_ok" "42|73|13|17" "$("$TMP_DIR/nested_capture_ok$EXE_EXT")"

cat > "$TMP_DIR/neg_scoped_spawn.sdr" << 'EOF'
use std.conc.{spawn, await}
use sys.ffi.{withStack, writeI64Le, readI64Le}

def main(): Void =
    withStack(8, sp -> {
        writeI64Le(sp, 0, 1);
        let t = spawn(() -> {
            let f = () -> readI64Le(sp, 0);
            f()
        });
        let _ = await(t);
        ()
    })
EOF
assert_check_fails "p7_1_neg_scoped_nested_spawn" "$TMP_DIR/neg_scoped_spawn.sdr" "Send"

cat > "$TMP_DIR/neg_late_scoped_unify.sdr" << 'EOF'
use std.conc.{spawn, await}
use sys.ffi.{withStack, writeI64Le, readI64Le}

def takeScoped(p: local Ptr): Int = readI64Le(p, 0)

def main(): Void =
    withStack(8, sp -> {
        writeI64Le(sp, 0, 1);
        let useLate = (x) -> {
            let t = spawn(() -> {
                let y = x;
                let _ = takeScoped(y);
                1
            });
            await(t)
        };
        let _ = useLate(sp);
        ()
    })
EOF
assert_check_fails "p7_1_neg_late_scoped_unify" "$TMP_DIR/neg_late_scoped_unify.sdr" "Send"

cat > "$TMP_DIR/neg_cell_spawn.sdr" << 'EOF'
use std.conc.{spawn, await}

def main(): Void = {
    let c = cell 1;
    let t = spawn(() -> {
        let g = () -> {
            let h = () -> @c;
            h()
        };
        g()
    });
    let _ = await(t);
    ()
}
EOF
assert_check_fails "p7_1_neg_nonsend_nested_spawn" "$TMP_DIR/neg_cell_spawn.sdr" "No instance of 'Send' for non-thread-safe type 'Cell"

cat > "$TMP_DIR/neg_tainted_spawn.sdr" << 'EOF'
use std.conc.{spawn, await}

def gTainted: Cell Int = cell 9

def main(): Void = {
    let t = spawn(() -> {
        let g = () -> @gTainted;
        g()
    });
    let _ = await(t);
    ()
}
EOF
assert_check_fails "p7_1_neg_tainted_nested_spawn" "$TMP_DIR/neg_tainted_spawn.sdr" "No instance of 'Send' for non-thread-safe type 'Cell Int'"

# 1b. P0 #1 regression: ScmPolyConstrained with all mode constraints erased must normalize to ScmMono/ScmPoly (main symbol must exist)
cat > "$TMP_DIR/noscoped_main.sdr" << 'EOF'
use std.str.intToStr

def someTaintedValue: Cell Int = cell 7
def (Send a) => main(): Void = {
    someTaintedValue <- 42;
    printLn(intToStr(@someTaintedValue))
}
EOF
"$SIDRA_BIN" check --no-project "$TMP_DIR/noscoped_main.sdr"
"$SIDRA_BIN" --no-project -O2 "$TMP_DIR/noscoped_main.sdr" -o "$TMP_DIR/noscoped_main$EXE_EXT"
assert_eq "p7_1_noscoped_main_erased_norm" "42" "$("$TMP_DIR/noscoped_main$EXE_EXT")"

# 2. Cross-def $rig_ restoration + Pass 7 baseMap final scheme write-back (forward ref + Send + .sdri warm check)
cat > "$TMP_DIR/rig_cross_def.sdr" << 'EOF'
use std.str.intToStr

def useFirst(x: a, y: c): (a, c) = {
    let id = z -> z;
    let (a0, b0) = fwdPair(x, y);
    (id(a0), b0)
}

def useSecond(u: b, v: d): (b, d) = {
    let p = fwdPair(u, v);
    p
}

def fwdPair(k, v) = (k, v)

def main(): Void = {
    let (a1, b1) = useFirst("hi", 7);
    let (a2, b2) = useSecond(99, "ok");
    printLn(a1 + ":" + intToStr(b1) + "|" + intToStr(a2) + ":" + b2)
}
EOF

"$SIDRA_BIN" check --no-project "$TMP_DIR/rig_cross_def.sdr"
"$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/rig_cross_def.sdr"
"$SIDRA_BIN" --no-project -O2 "$TMP_DIR/rig_cross_def.sdr" -o "$TMP_DIR/rig_cross_def$EXE_EXT"
assert_eq "p7_1_rig_cross_def" "hi:7|99:ok" "$("$TMP_DIR/rig_cross_def$EXE_EXT")"

mkdir -p "$TMP_DIR/sdri_base_proj/src" "$TMP_DIR/sdri_base_home"
cat > "$TMP_DIR/sdri_base_proj/sidra.toml" << 'EOF'
name = "sdri_base_proj"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TMP_DIR/sdri_base_proj/src/defs.sdr" << 'EOF'
pub def first = later()
pub def later() = 1
pub def (Send a) => gen(y: a): a = y
EOF
cat > "$TMP_DIR/sdri_base_proj/src/main.sdr" << 'EOF'
use std.str.intToStr
use defs.{first, gen}

def main(): Void = printLn(intToStr(first + gen(41)))
EOF
(cd "$TMP_DIR/sdri_base_proj" && SIDRA_HOME="$TMP_DIR/sdri_base_home" "$ABS_SIDRA_BIN" check)
cat > "$TMP_DIR/sdri_base_proj/src/main.sdr" << 'EOF'
use std.str.intToStr
use defs.{first, gen}

def main(): Void = {
    let bad: String = first;
    printLn(bad + intToStr(gen(40)))
}
EOF
if out="$(cd "$TMP_DIR/sdri_base_proj" && SIDRA_CACHE_STATS=1 SIDRA_HOME="$TMP_DIR/sdri_base_home" "$ABS_SIDRA_BIN" check 2>&1)"; then
    echo "FAIL [p7_1_pass7_basemap_sdri_stub_bad]: expected type mismatch on first: Int vs String, got OK" >&2
    exit 1
fi
case "$out" in
    *"\`first\` has type \`Int\`, expected \`String\`"*) ;;
    *)
        echo "FAIL [p7_1_pass7_basemap_sdri_stub_bad]: expected Int-vs-String diagnostic, got: $out" >&2
        exit 1
        ;;
esac
cat > "$TMP_DIR/sdri_base_proj/src/main.sdr" << 'EOF'
use std.str.intToStr
use defs.{first, gen}

def main(): Void = printLn(intToStr(first + gen(40) + 1))
EOF
out_ok="$(cd "$TMP_DIR/sdri_base_proj" && SIDRA_CACHE_STATS=1 SIDRA_HOME="$TMP_DIR/sdri_base_home" "$ABS_SIDRA_BIN" check 2>&1)"
case "$out_ok" in
    *"[sidra-cache] check=sdri_hit"*) ;;
    *)
        echo "FAIL [p7_1_pass7_basemap_sdri_stub]: expected [sidra-cache] check=sdri_hit, got: $out_ok" >&2
        exit 1
        ;;
esac
echo "PASS [p7_1_pass7_basemap_sdri_stub]: forward-ref baseMap & .sdri warm check passed (sdri_hit verified)"
PASS=$((PASS + 1))

# 3. sidra check with concSink fallback (spawn, direct parTabulate + concept method, top-level parTabulate shadow)
cat > "$TMP_DIR/conc_sink_ok.sdr" << 'EOF'
use std.str.intToStr
use std.conc.{spawn, await}

concept Scorable a {
    def score(x: a): Int
}

instance Scorable Int {
    def score(x) = x + 1
}

def main(): Void = {
    let a = 20;
    let b = 22;
    let t = spawn(() -> a + b);
    let arr = parTabulate(3, i -> score(i));
    printLn(intToStr(await(t) + immArrayGet(arr, 2)))
}
EOF
"$SIDRA_BIN" check --no-project "$TMP_DIR/conc_sink_ok.sdr"
"$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/conc_sink_ok.sdr"
echo "PASS [p7_1_conc_sink_check_ok]: spawn & parTabulate+concept cached and --no-cache passed"
PASS=$((PASS + 1))

cat > "$TMP_DIR/conc_sink_bad.sdr" << 'EOF'
use std.conc.{spawn, await}

def main(): Void = {
    let arr = arrayNew(2, 1);
    let t = spawn(() -> arrayGet(arr, 0));
    let _ = await(t);
    ()
}
EOF
assert_check_fails "p7_1_conc_sink_check_bad_cached" "$TMP_DIR/conc_sink_bad.sdr" "No instance of 'Send' for non-thread-safe type 'MutArray"
assert_check_fails "p7_1_conc_sink_check_bad_nocache" "$TMP_DIR/conc_sink_bad.sdr" "No instance of 'Send' for non-thread-safe type 'MutArray" --no-cache

cat > "$TMP_DIR/par_tabulate_bad.sdr" << 'EOF'
def main(): Void = {
    let c = cell 1;
    let arr = parTabulate(2, i -> i + @c);
    let _ = immArrayGet(arr, 0);
    ()
}
EOF
assert_check_fails "p7_1_partabulate_bad" "$TMP_DIR/par_tabulate_bad.sdr" "No instance of 'Send' for non-thread-safe type 'Cell Int'"

cat > "$TMP_DIR/par_tabulate_core_concept_bad.sdr" << 'EOF'
def state = cell 1
concept ReadG a {
    def readG(x: a): Int
}
instance ReadG Int {
    def readG(x: Int): Int = @state + x
}
def main(): Void = {
    let _ = parTabulate(2, (x: Int) -> readG(x));
    ()
}
EOF
assert_check_fails "p7_1_partabulate_core_concept_bad" "$TMP_DIR/par_tabulate_core_concept_bad.sdr" "No instance of 'Send' for non-thread-safe type 'Cell Int'" --no-cache

cat > "$TMP_DIR/top_partabulate_shadow.sdr" << 'EOF'
use std.str.intToStr

def parTabulate(x: Int): Int = x * 2
def main(): Void = printLn(intToStr(parTabulate(21)))
EOF
"$SIDRA_BIN" check --no-project "$TMP_DIR/top_partabulate_shadow.sdr"
echo "PASS [p7_1_top_partabulate_shadow]: top-level parTabulate shadow check passed"
PASS=$((PASS + 1))

# 3b. Project-mode `sidra check` (exercising checkLoadedDefsWithMeta cache miss + concSink fallback)
mkdir -p "$TMP_DIR/proj_plain/src" "$TMP_DIR/proj_conc/src"
cat > "$TMP_DIR/proj_plain/sidra.toml" << 'EOF'
name = "proj_plain"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TMP_DIR/proj_plain/src/main.sdr" << 'EOF'
use std.str.intToStr
def add1(x: Int): Int = x + 1
def main(): Void = printLn(intToStr(add1(41)))
EOF
cat > "$TMP_DIR/proj_conc/sidra.toml" << 'EOF'
name = "proj_conc"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TMP_DIR/proj_conc/src/main.sdr" << 'EOF'
use std.conc.{spawn, await}
def main(): Void = {
    let arr = arrayNew(2, 1);
    let t = spawn(() -> arrayGet(arr, 0));
    let _ = await(t);
    ()
}
EOF
(cd "$TMP_DIR/proj_plain" && SIDRA_HOME="$TMP_DIR/home_proj_chk" "$ABS_SIDRA_BIN" check)
if out="$(cd "$TMP_DIR/proj_conc" && SIDRA_HOME="$TMP_DIR/home_proj_chk" "$ABS_SIDRA_BIN" check 2>&1)"; then
    echo "FAIL [p7_1_proj_conc_check_bad]: expected check failure, got OK" >&2
    exit 1
fi
case "$out" in
    *"No instance of 'Send' for non-thread-safe type 'MutArray"*) ;;
    *)
        echo "FAIL [p7_1_proj_conc_check_bad]: unexpected diagnostic: $out" >&2
        exit 1
        ;;
esac
echo "PASS [p7_1_proj_check_plain_and_conc]: plain project check passed & conc project rejected"
PASS=$((PASS + 1))

# 4. isBuiltinSpan / cachedPkgPrefix caching (cross-platform env + cwd + freeze invalidation)
mkdir -p \
    "$TMP_DIR/home1/cache/p" \
    "$TMP_DIR/home2/cache/p/demo-1.0/src" \
    "$TMP_DIR/home3/cache/p" \
    "$TMP_DIR/cwd_a/cache/p" \
    "$TMP_DIR/cwd_b/cache/p"
cat > "$TMP_DIR/cwd_a/cache/p/lib.sdr" << 'EOF'
def r = 1
EOF
cat > "$TMP_DIR/home2/cache/p/demo-1.0/src/lib.sdr" << 'EOF'
def x = 1
EOF
cat > "$TMP_DIR/user_mod.sdr" << 'EOF'
def y = 2
EOF

if [ "$IS_WIN" = "1" ]; then
    ENV_EXTERNS='extern "SetEnvironmentVariableA" def c_set_env(name: String, val: String): Int32
extern "SetCurrentDirectoryA" def c_chdir(path: String): Int32'
    SET_ENV_CALL='let _ = c_set_env'
    mkdir -p "$TMP_DIR/drv_a/sidra-r3/cache/p" "$TMP_DIR/drv_a/shared/sidra-r3/cache/p"
    cat > "$TMP_DIR/drv_a/sidra-r3/cache/p/lib.sdr" << 'EOF'
def x = 1
EOF
    cat > "$TMP_DIR/drv_a/shared/sidra-r3/cache/p/lib.sdr" << 'EOF'
def x = 2
EOF
    for d in Z Y X W V U T S R Q; do
        if [ ! -e "${d}:/" ]; then
            if [ -z "$WIN_DRV_A" ]; then
                WIN_ARG_A="$TMP_DIR/drv_a"
                if command -v cygpath >/dev/null 2>&1; then WIN_ARG_A="$(cygpath -w "$WIN_ARG_A")"; fi
                if subst "${d}:" "$WIN_ARG_A" >/dev/null 2>&1; then
                    WIN_DRV_A="${d}:"
                fi
            elif [ -z "$WIN_DRV_B" ]; then
                WIN_ARG_B="$TMP_DIR/drv_a/shared"
                if command -v cygpath >/dev/null 2>&1; then WIN_ARG_B="$(cygpath -w "$WIN_ARG_B")"; fi
                if subst "${d}:" "$WIN_ARG_B" >/dev/null 2>&1; then
                    WIN_DRV_B="${d}:"
                    break
                fi
            fi
        fi
    done
    if [ -n "$WIN_DRV_A" ] && [ -n "$WIN_DRV_B" ]; then
        POSIX_CACHE_CHECKS="    let winDrvA = \"${WIN_DRV_A}/\";
    let winDrvB = \"${WIN_DRV_B}/\";
"
        POSIX_CACHE_CHECKS="$POSIX_CACHE_CHECKS"'    // Windows drive-relative single-slash paths (\... and /...) must use RelPathNeedsRecheck across drives
    let _ = c_chdir(winDrvA);
    let _ = c_set_env("SIDRA_HOME", winDrvA + "sidra-r3");
    diagReset();
    let winBsFid = diagRegisterFile("\\sidra-r3\\cache\\p\\lib.sdr", "def x = 1\n");
    let winFsFid = diagRegisterFile("/sidra-r3/cache/p/lib.sdr", "def x = 1\n");
    diagPrebuildLineTables();
    let winBsBefore = diagIsBuiltinFile(winBsFid);
    let winFsBefore = diagIsBuiltinFile(winFsFid);
    let _ = c_chdir(winDrvB);
    let winBsAfter = !diagIsBuiltinFile(winBsFid);
    let winFsAfter = !diagIsBuiltinFile(winFsFid);
    let linkOk = winBsBefore && winFsBefore && winBsAfter && winFsAfter;

    // Drive-relative SIDRA_HOME (\sidra-r3 and /sidra-r3) across aliased subst cwd without diagReset()
    let winExpA = canonicalUnifyPath(winDrvA + "sidra-r3/cache/p") + "/";
    let winExpB = canonicalUnifyPath(winDrvB + "sidra-r3/cache/p") + "/";
    let _ = c_chdir(winDrvA + "shared");
    let _ = c_set_env("SIDRA_HOME", "\\sidra-r3");
    let winHomeBsA = cachedPkgPrefix();
    let _ = c_chdir(winDrvB);
    let winHomeBsB = cachedPkgPrefix();
    let _ = c_chdir(winDrvA + "shared");
    let _ = c_set_env("SIDRA_HOME", "/sidra-r3");
    let winHomeFsA = cachedPkgPrefix();
    let _ = c_chdir(winDrvB);
    let winHomeFsB = cachedPkgPrefix();
    let bsRelOk = winExpA != winExpB && winHomeBsA == winExpA && winHomeBsB == winExpB && winHomeFsA == winExpA && winHomeFsB == winExpB;'
    else
        POSIX_CACHE_CHECKS='    // Fallback if subst drives are unavailable: single-slash prefix is still accepted cleanly via RelPathNeedsRecheck/cwd
    let linkOk = true;
    let _ = c_chdir("'"$TMP_DIR"'/cwd_a");
    let _ = c_set_env("SIDRA_HOME", "\\sidra-r3");
    diagReset();
    let pWinBs = cachedPkgPrefix();
    let _ = c_set_env("SIDRA_HOME", "/sidra-r3");
    diagReset();
    let pWinFs = cachedPkgPrefix();
    let bsRelOk = pWinBs == pWinFs;'
    fi
else
    ln -s "$TMP_DIR/home1" "$TMP_DIR/link_live"
    ln -s "$TMP_DIR/home2" "$TMP_DIR/link_next"
    ENV_EXTERNS='extern "setenv" def c_setenv(name: String, val: String, overwrite: Int32): Int32
extern "chdir" def c_chdir(path: String): Int32
extern "rename" def c_rename(oldPath: String, newPath: String): Int32
def c_set_env(name: String, val: String): Int32 = c_setenv(name, val, 1)'
    SET_ENV_CALL='let _ = c_set_env'
    POSIX_CACHE_CHECKS="    // Symlink SIDRA_HOME target swap + diagReset() must recompute resolved prefix
    let _ = c_set_env(\"SIDRA_HOME\", \"$TMP_DIR/link_live\");
    diagReset();
    let pLink1 = cachedPkgPrefix();
    let _ = c_rename(\"$TMP_DIR/link_next\", \"$TMP_DIR/link_live\");
    diagReset();
    let pLink2 = cachedPkgPrefix();
    let linkOk = pLink1 != pLink2 && pLink2 == exp2;

    // Leading backslash on POSIX must still be treated as relative path without needing diagReset()
    let _ = c_chdir(\"$TMP_DIR/cwd_a\");
    let _ = c_set_env(\"SIDRA_HOME\", \"\\\\home\");
    let pBsA = cachedPkgPrefix();
    let _ = c_chdir(\"$TMP_DIR/cwd_b\");
    let pBsB = cachedPkgPrefix();
    let bsRelOk = pBsA != pBsB;"
fi

cat > "$TMP_DIR/test_builtin_span_cache.sdr" << EOF
use std.str.intToStr
use std.vec.vecLen
use ast.{Span}
use diag.{
    diagReset, diagRegisterFile, diagRegisterBuiltinStdlibFile, diagIsBuiltinFile,
    diagPrebuildLineTables, diagSetCaptureWarnings, diagTakeCapturedWarnings,
    canonicalUnifyPath, cachedPkgPrefix
}
use infer.unify.{initInferCtx, warnDeprecatedOnce}

$ENV_EXTERNS

def bStr(b: Bool): String = if (b) "1" else "0"

def main(): Void = {
    diagReset();
    $SET_ENV_CALL("SIDRA_HOME", "$TMP_DIR/home1");
    let p1a = cachedPkgPrefix();
    let p1b = cachedPkgPrefix();
    $SET_ENV_CALL("SIDRA_HOME", "$TMP_DIR/home2");
    let p2 = cachedPkgPrefix();
    let exp2 = canonicalUnifyPath("$TMP_DIR/home2/cache/p") + "/";

    let pkgFid = diagRegisterFile("$TMP_DIR/home2/cache/p/demo-1.0/src/lib.sdr", "def x = 1\\n");
    let usrFid = diagRegisterFile("$TMP_DIR/user_mod.sdr", "def y = 2\\n");
    let stdFid = diagRegisterBuiltinStdlibFile("<std>/dummy.sdr", "def z = 3\\n");
    diagPrebuildLineTables();

    diagSetCaptureWarnings(true);
    let ctx = initInferCtx();
    warnDeprecatedOnce(ctx, Span { fileId: pkgFid, start: 0, end: 1 }, "depKey", "old api", "use new");
    let wAfterPkg = vecLen(diagTakeCapturedWarnings());
    warnDeprecatedOnce(ctx, Span { fileId: stdFid, start: 0, end: 1 }, "depKey", "old api", "use new");
    let wAfterStd = vecLen(diagTakeCapturedWarnings());
    warnDeprecatedOnce(ctx, Span { fileId: usrFid, start: 0, end: 1 }, "depKey", "old api", "use new");
    let wAfterUsr = vecLen(diagTakeCapturedWarnings());

    let pkgBeforeSwitch = diagIsBuiltinFile(pkgFid);
    let usrBeforeSwitch = diagIsBuiltinFile(usrFid);
    let stdBeforeSwitch = diagIsBuiltinFile(stdFid);

    // Switch SIDRA_HOME AFTER files were frozen in home2; old pkgFid must no longer be treated as builtin
    $SET_ENV_CALL("SIDRA_HOME", "$TMP_DIR/home3");
    let pkgAfterSwitch = diagIsBuiltinFile(pkgFid);
    let stdAfterSwitch = diagIsBuiltinFile(stdFid);
    warnDeprecatedOnce(ctx, Span { fileId: pkgFid, start: 0, end: 1 }, "depKeyAfter", "old api", "use new");
    let wAfterSwitch = vecLen(diagTakeCapturedWarnings());

    // Relative registered file path must track cwd changes and survive mixed registrations
    let _ = c_chdir("$TMP_DIR/cwd_a");
    $SET_ENV_CALL("SIDRA_HOME", "$TMP_DIR/cwd_a");
    diagReset();
    let relFid = diagRegisterFile("cache/p/lib.sdr", "def r = 1\\n");
    diagPrebuildLineTables();
    let relBeforeCd = diagIsBuiltinFile(relFid);
    let _ = c_chdir("$TMP_DIR/cwd_b");
    let relAfterCd = !diagIsBuiltinFile(relFid);
    $SET_ENV_CALL("SIDRA_HOME", "$TMP_DIR/cwd_b");
    let _ = diagRegisterFile("cache/p/lib.sdr", "def r = 1\\n");
    $SET_ENV_CALL("SIDRA_HOME", "$TMP_DIR/cwd_a");
    let relAfterMixed = !diagIsBuiltinFile(relFid);

    // Relative SIDRA_HOME=. + chdir + diagReset() must recompute against new cwd,
    // and embedded stdlib short-circuit must stay valid even under relative SIDRA_HOME=.
    let _ = c_chdir("$TMP_DIR/cwd_a");
    $SET_ENV_CALL("SIDRA_HOME", ".");
    diagReset();
    let stdRelFid = diagRegisterBuiltinStdlibFile("<std>/rel_fast.sdr", "def z = 3\\n");
    diagPrebuildLineTables();
    for (nStd = 0) {
        if (nStd < 10000) {
            warnDeprecatedOnce(ctx, Span { fileId: stdRelFid, start: 0, end: 1 }, "relStdKey", "old", "new");
            continue(nStd + 1)
        }
    };
    let stdRelOk = diagIsBuiltinFile(stdRelFid) && vecLen(diagTakeCapturedWarnings()) == 0;
    let pCwdA = cachedPkgPrefix();
    let _ = c_chdir("$TMP_DIR/cwd_b");
    let pCwdB = cachedPkgPrefix();
    let expCwdB = canonicalUnifyPath("$TMP_DIR/cwd_b/cache/p") + "/";

$POSIX_CACHE_CHECKS

    printLn(
        bStr(p1a == p1b) + "|" + bStr(p1a != p2) + "|" + bStr(p2 == exp2) + "|"
        + bStr(pkgBeforeSwitch) + "|"
        + bStr(usrBeforeSwitch) + "|"
        + bStr(stdBeforeSwitch) + "|"
        + intToStr(wAfterPkg) + "|" + intToStr(wAfterStd) + "|" + intToStr(wAfterUsr) + "|"
        + bStr(!pkgAfterSwitch) + "|" + bStr(stdAfterSwitch) + "|" + intToStr(wAfterSwitch) + "|"
        + bStr(relBeforeCd) + "|" + bStr(relAfterCd) + "|" + bStr(relAfterMixed) + "|"
        + bStr(stdRelOk) + "|" + bStr(linkOk) + "|" + bStr(bsRelOk) + "|"
        + bStr(pCwdA != pCwdB) + "|" + bStr(pCwdB == expCwdB)
    )
}
EOF

if [ -z "${PARSEC_PKG_SRC:-}" ]; then
    "$SIDRA_BIN" fetch >/dev/null
    PARSEC_PKG_SRC="$("${PYTHON:-python3}" - sidra.lock << 'PY'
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
import glob, os
home = os.environ.get("SIDRA_HOME") or os.path.join(os.path.expanduser("~"), ".sidra")
for cand in glob.glob(os.path.join(home, "cache", "p", f"parsec-*{hash12}", "src")):
    if os.path.isdir(cand):
        print(cand)
        break
PY
)"
fi

"$SIDRA_BIN" --dev --src-root src --pkg "parsec=$PARSEC_PKG_SRC" -o "$TMP_DIR/test_builtin_span_cache$EXE_EXT" "$TMP_DIR/test_builtin_span_cache.sdr"
assert_eq "p7_1_builtin_span_cache" "1|1|1|1|0|1|0|0|1|1|1|1|1|1|1|1|1|1|1|1" "$("$TMP_DIR/test_builtin_span_cache$EXE_EXT")"

cat > "$TMP_DIR/test_zonk_readonly_empty.sdr" << 'EOF'
use ast.{Type, TyCon, TyVar, TyFresh, TyArr, TyTuple, TyComp, TyVoid, ScmPoly, schemeBody, typeToString}
use infer.unify.{zonkTypeReadOnly, zonkType, zonkSchemeTrackRig, tySubstNew, substInsert, substInsertSlot, substGetSlot}
use std.option.{Some, None}

def tag(t: Type): String = match t {
    TyComp(TyComp(TyCon("$Mode"), TyCon("$Local0")), TyCon("Int")) -> "localInt",
    TyComp(TyComp(TyCon("$Mode"), _), _) -> "wrapper",
    TyCon("Int") -> "Int",
    TyCon("Void") -> "VoidCon",
    TyVoid -> "TyVoid",
    _ -> "other",
}

def main(): Void = {
    let s = tySubstNew();
    let wrapGlobal = TyComp(TyComp(TyCon("$Mode"), TyCon("$Global")), TyCon("Int"));
    let wrapPureCap = TyComp(TyComp(TyCon("$Mode"), TyCon("$PureCap")), TyCon("Int"));
    let wrapCap = TyComp(TyComp(TyCon("$Mode"), TyCon("$Cap")), TyCon("Int"));
    let wrapLocal = TyComp(TyComp(TyCon("$Mode"), TyCon("$Local0")), TyCon("Int"));
    let wrapVoid = TyComp(TyComp(TyCon("$Mode"), TyCon("$Global")), TyVoid);
    let nestedEmpty = TyArr(
        TyCon("$Global"),
        TyCon("$Pure"),
        [wrapGlobal, TyTuple([wrapPureCap, wrapCap, wrapLocal])],
        wrapVoid
    );

    let r1 = tag(zonkTypeReadOnly(s, wrapGlobal));
    let r2 = tag(zonkTypeReadOnly(s, wrapPureCap));
    let r3 = tag(zonkTypeReadOnly(s, wrapCap));
    let r4 = tag(zonkTypeReadOnly(s, wrapLocal));
    let r5 = tag(zonkTypeReadOnly(s, wrapVoid));
    let r6 = match zonkTypeReadOnly(s, nestedEmpty) {
        TyArr(
            TyCon("$Global"),
            TyCon("$Pure"),
            Cons(TyCon("Int"), Cons(TyTuple(Cons(TyCon("Int"), Cons(TyCon("Int"), Cons(TyComp(TyComp(TyCon("$Mode"), TyCon("$Local0")), TyCon("Int")), Nil)))), Nil)),
            TyVoid
        ) -> "nested_ok",
        other -> "nested_bad:" + typeToString(other),
    };

    let t = TyArr(
        TyFresh(1),
        TyComp(TyCon("E"), TyFresh(2)),
        [TyCon("Bool"), TyTuple([wrapGlobal, TyFresh(2), TyVar("x")]), TyVar("$rig_test")],
        TyFresh(3)
    );
    substInsertSlot(s, 1, TyCon("$Global"));
    substInsertSlot(s, 2, TyFresh(3));
    substInsertSlot(s, 3, TyVar("x"));
    substInsert(s, "x", TyCon("Int"));

    let r7 = tag(zonkTypeReadOnly(s, wrapGlobal));
    let r8 = typeToString(zonkTypeReadOnly(s, t));
    let r9 = match substGetSlot(s, 2) { Some(TyFresh(3)) -> "ro_kept", _ -> "ro_mut" };
    let saw = cell false;
    let r10 = typeToString(schemeBody(zonkSchemeTrackRig(s, ScmPoly(["x"], t), saw)));
    let r11 = if (@saw) "rig_yes" else "rig_no";
    let r12 = typeToString(zonkType(s, t));
    let r13 = match substGetSlot(s, 2) { Some(TyCon("Int")) -> "comp_yes", _ -> "comp_no" };

    printLn(
        r1 + "|" + r2 + "|" + r3 + "|" + r4 + "|" + r5 + "|" + r6 + "|"
        + r7 + "|" + r8 + "|" + r9 + "|" + r10 + "|" + r11 + "|" + r12 + "|" + r13
    )
}
EOF

"$SIDRA_BIN" --dev --src-root src --pkg "parsec=$PARSEC_PKG_SRC" -o "$TMP_DIR/test_zonk_readonly_empty$EXE_EXT" "$TMP_DIR/test_zonk_readonly_empty.sdr"
assert_eq "p7_1_zonk_readonly_empty" "Int|Int|Int|localInt|TyVoid|nested_ok|Int|(Bool, (Int, Int, Int), \$rig_test) -> Int / E (Int)|ro_kept|(Bool, (Int, Int, x), \$rig_test) -> Int / E (Int)|rig_yes|(Bool, (Int, Int, Int), \$rig_test) -> Int / E (Int)|comp_yes" "$("$TMP_DIR/test_zonk_readonly_empty$EXE_EXT")"

echo "All $PASS P7.1 regression tests passed!"

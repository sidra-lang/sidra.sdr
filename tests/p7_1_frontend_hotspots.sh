#!/bin/sh
# Targeted regression tests for P7.1 Frontend Hotspots
set -eu

CC="${CC:-clang}"
SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
EXE_EXT="${EXE_EXT:-}"
export SIDRA_RUNTIME

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_p7_1_tests.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

PASS=0

assert_eq() {
    name="$1"
    expected="$2"
    actual="$3"
    if [ "$expected" != "$actual" ]; then
        echo "FAIL [$name]: expected '$expected', got '$actual'" >&2
        exit 1
    fi
    echo "PASS [$name]: $actual"
    PASS=$((PASS + 1))
}

assert_check_fails() {
    name="$1"
    file="$2"
    shift 2
    if out="$("$SIDRA_BIN" check --no-project "$@" "$file" 2>&1)"; then
        echo "FAIL [$name]: expected 'sidra check' failure, got OK" >&2
        exit 1
    fi
    echo "PASS [$name]: rejected as expected"
    PASS=$((PASS + 1))
}

# 1. Nested multi-layer lambda captures ($Scoped, !Send, shadowing across let/match/for, contract spec pause)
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

def main(): Void =
    printLn(intToStr(testScopedNested()) + "|" + intToStr(testShadowingInNested()) + "|" + intToStr(testTaintedLocal()))
EOF

"$SIDRA_BIN" check --no-project "$TMP_DIR/nested_capture_ok.sdr"
"$SIDRA_BIN" --no-project -O2 "$TMP_DIR/nested_capture_ok.sdr" -o "$TMP_DIR/nested_capture_ok$EXE_EXT"
assert_eq "p7_1_nested_capture_ok" "42|73|13" "$("$TMP_DIR/nested_capture_ok$EXE_EXT")"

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
assert_check_fails "p7_1_neg_scoped_nested_spawn" "$TMP_DIR/neg_scoped_spawn.sdr"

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
assert_check_fails "p7_1_neg_nonsend_nested_spawn" "$TMP_DIR/neg_cell_spawn.sdr"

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
assert_check_fails "p7_1_neg_tainted_nested_spawn" "$TMP_DIR/neg_tainted_spawn.sdr"

# 2. Cross-def $rig_ restoration with forward-referenced unannotated helper & nested polymorphic let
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

# 3. sidra check with concSink fallback (both valid and invalid, cached and --no-cache)
cat > "$TMP_DIR/conc_sink_ok.sdr" << 'EOF'
use std.str.intToStr
use std.conc.{spawn, await}

def main(): Void = {
    let a = 20;
    let b = 22;
    let t = spawn(() -> a + b);
    printLn(intToStr(await(t)))
}
EOF
"$SIDRA_BIN" check --no-project "$TMP_DIR/conc_sink_ok.sdr"
"$SIDRA_BIN" check --no-project --no-cache "$TMP_DIR/conc_sink_ok.sdr"
echo "PASS [p7_1_conc_sink_check_ok]: cached and --no-cache passed"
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
assert_check_fails "p7_1_conc_sink_check_bad_cached" "$TMP_DIR/conc_sink_bad.sdr"
assert_check_fails "p7_1_conc_sink_check_bad_nocache" "$TMP_DIR/conc_sink_bad.sdr" --no-cache

# 3b. Project-mode `sidra check` (exercising checkLoadedDefsWithMeta cache miss + concSink fallback)
mkdir -p "$TMP_DIR/proj_plain/src" "$TMP_DIR/proj_conc/src"
cat > "$TMP_DIR/proj_plain/sidra.toml" << 'EOF'
[pkg]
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
[pkg]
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
SIDRA_HOME="$TMP_DIR/home_proj_chk" "$SIDRA_BIN" check "$TMP_DIR/proj_plain/src/main.sdr"
if out="$(SIDRA_HOME="$TMP_DIR/home_proj_chk" "$SIDRA_BIN" check "$TMP_DIR/proj_conc/src/main.sdr" 2>&1)"; then
    echo "FAIL [p7_1_proj_conc_check_bad]: expected check failure, got OK" >&2
    exit 1
fi
echo "PASS [p7_1_proj_check_plain_and_conc]: plain project check passed & conc project rejected"
PASS=$((PASS + 1))

# 4. isBuiltinSpan / cachedPkgPrefix caching + SIDRA_HOME change + deprecation suppression
mkdir -p "$TMP_DIR/home1/cache/p" "$TMP_DIR/home2/cache/p/demo-1.0/src"
cat > "$TMP_DIR/home2/cache/p/demo-1.0/src/lib.sdr" << 'EOF'
def x = 1
EOF
cat > "$TMP_DIR/user_mod.sdr" << 'EOF'
def y = 2
EOF

cat > "$TMP_DIR/test_builtin_span_cache.sdr" << EOF
use std.str.intToStr
use std.vec.vecLen
use ast.{MkSpan}
use diag.{
    diagReset, diagRegisterFile, diagRegisterBuiltinStdlibFile, diagIsBuiltinFile,
    diagSetCaptureWarnings, diagTakeCapturedWarnings, canonicalUnifyPath, cachedPkgPrefix
}
use infer.unify.{initInferCtx, warnDeprecatedOnce}

extern "setenv" def c_setenv(name: String, val: String, overwrite: Int): Int

def bStr(b: Bool): String = if (b) "1" else "0"

def main(): Void = {
    diagReset();
    let _ = c_setenv("SIDRA_HOME", "$TMP_DIR/home1", 1);
    let p1a = cachedPkgPrefix();
    let p1b = cachedPkgPrefix();
    let _ = c_setenv("SIDRA_HOME", "$TMP_DIR/home2", 1);
    let p2 = cachedPkgPrefix();
    let exp2 = canonicalUnifyPath("$TMP_DIR/home2/cache/p") + "/";

    let pkgFid = diagRegisterFile("$TMP_DIR/home2/cache/p/demo-1.0/src/lib.sdr", "def x = 1\\n");
    let usrFid = diagRegisterFile("$TMP_DIR/user_mod.sdr", "def y = 2\\n");
    let stdFid = diagRegisterBuiltinStdlibFile("<std>/dummy.sdr", "def z = 3\\n");

    diagSetCaptureWarnings(true);
    let ctx = initInferCtx();
    warnDeprecatedOnce(ctx, MkSpan { fileId: pkgFid, start: 0, end: 1 }, "depKey", "old api", "use new");
    let wAfterPkg = vecLen(diagTakeCapturedWarnings());
    warnDeprecatedOnce(ctx, MkSpan { fileId: stdFid, start: 0, end: 1 }, "depKey", "old api", "use new");
    let wAfterStd = vecLen(diagTakeCapturedWarnings());
    warnDeprecatedOnce(ctx, MkSpan { fileId: usrFid, start: 0, end: 1 }, "depKey", "old api", "use new");
    let wAfterUsr = vecLen(diagTakeCapturedWarnings());

    printLn(
        bStr(p1a == p1b) + "|" + bStr(p1a != p2) + "|" + bStr(p2 == exp2) + "|"
        + bStr(diagIsBuiltinFile(pkgFid)) + "|"
        + bStr(diagIsBuiltinFile(usrFid)) + "|"
        + bStr(diagIsBuiltinFile(stdFid)) + "|"
        + intToStr(wAfterPkg) + "|" + intToStr(wAfterStd) + "|" + intToStr(wAfterUsr)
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
assert_eq "p7_1_builtin_span_cache" "1|1|1|1|0|1|0|0|1" "$("$TMP_DIR/test_builtin_span_cache$EXE_EXT")"

echo "All $PASS P7.1 regression tests passed!"

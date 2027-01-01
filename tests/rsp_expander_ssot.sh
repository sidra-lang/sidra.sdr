#!/bin/sh
# Regression tests for D-1: SSOT `@response.rsp` expander (`pkg.expandRspFlags`),
# semantic-position linker-arg vs response-file distinction, OS-aware `isAbsFlagPath`,
# cycle/budget guards, and build/script cache dependency invalidation.
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
EXE_EXT="${EXE_EXT:-}"
PYTHON_BIN="${PYTHON:-python3}"

IS_WIN=0
case "$(uname -s 2>/dev/null || echo unknown)" in
    MINGW*|MSYS*|CYGWIN*|Windows_NT) IS_WIN=1 ;;
esac

case "$SIDRA_BIN" in
    /*|[A-Za-z]:/*) ABS_SIDRA_BIN="$SIDRA_BIN" ;;
    *) ABS_SIDRA_BIN="$(pwd)/$SIDRA_BIN" ;;
esac
case "$SIDRA_RUNTIME" in
    /*|[A-Za-z]:/*) ABS_SIDRA_RUNTIME="$SIDRA_RUNTIME" ;;
    *) ABS_SIDRA_RUNTIME="$(pwd)/$SIDRA_RUNTIME" ;;
esac
REPO_ROOT="$(pwd)"

resolve_locked_pkg_src_local() {
    pkg_name="$1"
    hash12="$("$PYTHON_BIN" - sidra.lock "$pkg_name" << 'PY'
import sys
path, target = sys.argv[1], sys.argv[2]
cur_name = None
for line in open(path, encoding="utf-8"):
    s = line.strip()
    if s == "[[pkg]]":
        cur_name = None
    elif s.startswith("name = "):
        cur_name = s.split('"', 2)[1]
    elif s.startswith("sha256 = ") and cur_name == target:
        print(s.split('"', 2)[1][:12])
        break
PY
)"
    if [ -z "$hash12" ]; then
        echo "FAIL [${pkg_name}_lock_resolve]: could not locate $pkg_name sha256 in sidra.lock" >&2
        exit 1
    fi
    found_src=""
    for cand in "${SIDRA_HOME:-$HOME/.sidra}"/cache/p/"${pkg_name}"-*"$hash12"/src; do
        if [ -d "$cand" ]; then
            found_src="$cand"
            break
        fi
    done
    if [ -z "$found_src" ]; then
        echo "FAIL [${pkg_name}_pkg_src_resolve]: could not locate cached ${pkg_name}-*$hash12/src" >&2
        exit 1
    fi
    if [ "$IS_WIN" = "1" ] && command -v cygpath >/dev/null 2>&1; then
        found_src="$(cygpath -m "$found_src")"
    fi
    printf '%s' "$found_src"
}

PARSEC_PKG_SRC="${PARSEC_PKG_SRC:-$(resolve_locked_pkg_src_local parsec)}"
TOML_PKG_SRC="${TOML_PKG_SRC:-$(resolve_locked_pkg_src_local toml)}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_rsp_ssot.XXXXXX")"
if [ "$IS_WIN" = "1" ] && command -v cygpath >/dev/null 2>&1; then
    TMP_DIR="$(cygpath -m "$TMP_DIR")"
fi
trap 'rm -rf "$TMP_DIR"' EXIT

fail() {
    echo "FAIL [rsp_expander_ssot]: $1" >&2
    exit 1
}

assert_eq() {
    name="$1"
    expected="$2"
    actual="$3"
    if [ "$IS_WIN" = "1" ]; then
        actual="$(printf '%s' "$actual" | tr -d '\r')"
    fi
    if [ "$expected" != "$actual" ]; then
        fail "$name: expected '$expected', got '$actual'"
    fi
}

assert_contains() {
    haystack="$1"
    needle="$2"
    name="$3"
    if ! printf '%s\n' "$haystack" | grep -F -q "$needle"; then
        echo "--- output ---" >&2
        printf '%s\n' "$haystack" >&2
        echo "--------------" >&2
        fail "$name: expected pattern '$needle'"
    fi
}

assert_not_contains() {
    haystack="$1"
    needle="$2"
    name="$3"
    if printf '%s\n' "$haystack" | grep -F -q "$needle"; then
        echo "--- output ---" >&2
        printf '%s\n' "$haystack" >&2
        echo "--------------" >&2
        fail "$name: unexpected pattern '$needle'"
    fi
}

# ---------------------------------------------------------------------------
# T1: Direct SSOT unit tests (`pkg.expandRspFlags`, `pkg.isAbsFlagPathForOs`,
#     `pkg.isAbsFlagPath`, `pkg.resolvePkgTargetFlags`)
# ---------------------------------------------------------------------------
T1_DIR="$TMP_DIR/t1_unit"
mkdir -p "$T1_DIR/rpath" "$T1_DIR/sub"

"$PYTHON_BIN" - "$T1_DIR" "$IS_WIN" <<'PY'
import os, sys
from pathlib import Path

d = Path(sys.argv[1])
is_win = sys.argv[2] == "1"

# Standalone response file under directory literally named `rpath/`
(d / "rpath" / "flags.rsp").write_text('-DRSP_A=1 "-DMSG=hello world"\n', encoding="utf-8")

# UTF-8 BOM + nested response file chain (outer -> mid -> inner)
(d / "inner.rsp").write_text("-DINNER=3\n", encoding="utf-8")
(d / "sub" / "mid.rsp").write_bytes(b"\xef\xbb\xbf-DMID=2 @inner.rsp\n")
(d / "outer.rsp").write_text("-DOUTER=1 @sub/mid.rsp\n", encoding="utf-8")

# UTF-16 LE BOM response file
(d / "utf16.rsp").write_bytes(b"\xff\xfe" + "-DU16=9\n".encode("utf-16-le"))

# Split option across `.rsp` boundary
(d / "split_rpath.rsp").write_text("-rpath\n", encoding="utf-8")

# Empty response file (must still be tracked in efRspFiles)
(d / "empty.rsp").write_text("   \n", encoding="utf-8")

# Diamond DAG sharing (valid, must deduplicate leaf.rsp in efRspFiles)
(d / "leaf.rsp").write_text("-DLEAF=7\n", encoding="utf-8")
(d / "left.rsp").write_text("-DLEFT=1 @leaf.rsp\n", encoding="utf-8")
(d / "right.rsp").write_text("-DRIGHT=2 @leaf.rsp\n", encoding="utf-8")
(d / "diamond.rsp").write_text("@left.rsp @right.rsp\n", encoding="utf-8")

# Exponential diamond DAG bomb (12 levels -> 2^12 = 4096 > 256 budget -> must fail closed fast)
(d / "bomb12.rsp").write_text("-DBOMB=1\n", encoding="utf-8")
for lvl in range(11, -1, -1):
    (d / f"bomb{lvl}.rsp").write_text(f"@bomb{lvl+1}.rsp @bomb{lvl+1}.rsp\n", encoding="utf-8")

# Cycles: direct, indirect, relative-alias
(d / "self.rsp").write_text("@self.rsp\n", encoding="utf-8")
(d / "cyc_a.rsp").write_text("-DA=1 @cyc_b.rsp\n", encoding="utf-8")
(d / "cyc_b.rsp").write_text("-DB=2 @cyc_a.rsp\n", encoding="utf-8")
(d / "alias_a.rsp").write_text("@./alias_a.rsp\n", encoding="utf-8")

# Dummy file matching a linker `-install_name` value so we verify resolveRelativePathFlags doesn't rewrite it
(d / "libdummy.dylib").write_text("dummy", encoding="utf-8")

# Package-relative payload file for linker options (P1-1 regression: must still be resolved vs baseDir)
(d / "blob.bin").write_text("blob", encoding="utf-8")

# POSIX colon-containing relative response file
if not is_win:
    (d / "a:local.rsp").write_text("-DCOLON_RSP=55\n", encoding="utf-8")
PY

cat > "$TMP_DIR/t1_rsp_unit.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.control.len
use std.str.strJoin
use std.path.pathJoin
use sys.env.{argAt, hostOs}
use pkg.{ExpandedFlags, expandRspFlags, isAbsFlagPath, isAbsFlagPathForOs, resolvePkgTargetFlags}

def checkFlags(res: Option ExpandedFlags, wantJoined: String, wantRspCount: Int): Bool =
    match res {
        None -> false,
        Some(ef) -> strJoin(ef.efFlags, "|") == wantJoined && len(ef.efRspFiles) == wantRspCount,
    }

def isNoneOpt(res: Option ExpandedFlags): Bool = match res {
    None -> true,
    Some(_) -> false,
}

def main(): Void = {
    let dir = argAt(1);
    let isWin = hostOs() == "windows";

    // 1. OS-aware `isAbsFlagPathForOs`
    let okPosixAbs =
        isAbsFlagPathForOs(false, "/abs/flags.rsp")
        && !isAbsFlagPathForOs(false, "a:local.rsp")
        && !isAbsFlagPathForOs(false, "C:/flags.rsp")
        && !isAbsFlagPathForOs(false, "C:\\flags.rsp")
        && !isAbsFlagPathForOs(false, "\\root\\flags.rsp")
        && !isAbsFlagPathForOs(false, "rpath/flags.rsp");
    let okWinAbs =
        isAbsFlagPathForOs(true, "/abs/flags.rsp")
        && isAbsFlagPathForOs(true, "\\root\\flags.rsp")
        && isAbsFlagPathForOs(true, "\\\\server\\share\\flags.rsp")
        && isAbsFlagPathForOs(true, "C:\\flags.rsp")
        && isAbsFlagPathForOs(true, "C:/flags.rsp")
        && isAbsFlagPathForOs(true, "a:local.rsp")
        && !isAbsFlagPathForOs(true, "1:local.rsp")
        && !isAbsFlagPathForOs(true, "rpath/flags.rsp");
    let okHostAbs =
        isAbsFlagPath("a:local.rsp") == isWin;

    // 2. Standalone `@rpath/flags.rsp` MUST expand (no prefix blacklist!)
    let okRpathRsp = checkFlags(
        expandRspFlags(dir, ["@rpath/flags.rsp"]),
        "-DRSP_A=1|-DMSG=hello world",
        1
    );

    // 3. Linker option-value positions MUST NOT be treated as response files, while trailing `@rpath/flags.rsp` still expands
    let okLinkerPos = checkFlags(
        expandRspFlags(dir, [
            "-rpath", "@loader_path",
            "-install_name", "@rpath/libfoo.dylib",
            "-dylib_install_name", "@executable_path/../Frameworks/libbar.dylib",
            "-Wl,-rpath,@loader_path",
            "-Wl,-install_name,@rpath/libfoo.dylib",
            "-Xlinker", "-rpath", "-Xlinker", "@loader_path",
            "-Xlinker", "-install_name", "-Xlinker", "@rpath/libfoo.dylib",
            "@rpath/flags.rsp"
        ]),
        "-rpath|@loader_path|-install_name|@rpath/libfoo.dylib|-dylib_install_name|@executable_path/../Frameworks/libbar.dylib|-Wl,-rpath,@loader_path|-Wl,-install_name,@rpath/libfoo.dylib|-Xlinker|-rpath|-Xlinker|@loader_path|-Xlinker|-install_name|-Xlinker|@rpath/libfoo.dylib|-DRSP_A=1|-DMSG=hello world",
        1
    );

    // 4. Even if `rpath/flags.rsp` exists on disk, option-value positions (`-rpath`, `-install_name`, `-I`, `-Xlinker -rpath -Xlinker`, `-alias`, `-sectcreate`) keep it verbatim!
    let okOptValWins = checkFlags(
        expandRspFlags(dir, [
            "-rpath", "@rpath/flags.rsp",
            "-install_name", "@rpath/flags.rsp",
            "-I", "@rpath/flags.rsp",
            "-Xlinker", "-rpath", "-Xlinker", "@rpath/flags.rsp",
            "-alias", "old", "@rpath/flags.rsp",
            "-sectcreate", "__TEXT", "__info", "@rpath/flags.rsp"
        ]),
        "-rpath|@rpath/flags.rsp|-install_name|@rpath/flags.rsp|-I|@rpath/flags.rsp|-Xlinker|-rpath|-Xlinker|@rpath/flags.rsp|-alias|old|@rpath/flags.rsp|-sectcreate|__TEXT|__info|@rpath/flags.rsp",
        0
    );

    // 5. Standalone `-Xlinker @file.rsp` (linker top-level position, not option value) fails closed
    let okXLinkerRspFailClosed = isNoneOpt(expandRspFlags(dir, ["-Xlinker", "@rpath/flags.rsp"]));

    // 6. Split option across `.rsp` boundary (`@split_rpath.rsp` emits `-rpath`, next outer token `@loader_path` is option value)
    let okSplitOpt = checkFlags(
        expandRspFlags(dir, ["@split_rpath.rsp", "@loader_path"]),
        "-rpath|@loader_path",
        1
    );

    // 7. Nested chain + UTF-8 BOM + UTF-16 LE BOM + empty rsp tracking
    let okNested = checkFlags(
        expandRspFlags(dir, ["@outer.rsp", "@utf16.rsp", "@empty.rsp"]),
        "-DOUTER=1|-DMID=2|-DINNER=3|-DU16=9",
        5
    );

    // 8. Diamond DAG sharing succeeds & deduplicates leaf; exponential bomb fails closed linearly
    let okDiamond = checkFlags(
        expandRspFlags(dir, ["@diamond.rsp"]),
        "-DLEFT=1|-DLEAF=7|-DRIGHT=2|-DLEAF=7",
        4
    );
    let okBomb = isNoneOpt(expandRspFlags(dir, ["@bomb0.rsp"]));

    // 9. Cycle detection (direct, indirect, relative-alias) + missing file + directory
    let okCycles =
        isNoneOpt(expandRspFlags(dir, ["@self.rsp"]))
        && isNoneOpt(expandRspFlags(dir, ["@cyc_a.rsp"]))
        && isNoneOpt(expandRspFlags(dir, ["@alias_a.rsp"]))
        && isNoneOpt(expandRspFlags(dir, ["@missing.rsp"]))
        && isNoneOpt(expandRspFlags(dir, ["@rpath"]));

    // 10. POSIX `@a:local.rsp` expands relative to `dir` (not treated as drive letter)
    let okColonPosix =
        if (isWin) true
        else checkFlags(expandRspFlags(dir, ["@a:local.rsp"]), "-DCOLON_RSP=55", 1);

    // 11. `resolvePkgTargetFlags` preserves `-install_name libdummy.dylib` verbatim while resolving `-I sub`
    let resolved = resolvePkgTargetFlags(dir, ["-install_name", "libdummy.dylib", "-I", "sub", "@rpath/flags.rsp"]);
    let okResolveRel =
        strJoin(resolved, "|") == ("-install_name|libdummy.dylib|-I|" + pathJoin(dir, "sub") + "|-DRSP_A=1|-DMSG=hello world");

    // 12. P1-1: path-valued option values are still resolved against `baseDir` (only name-valued /
    //     `@rpath`-style values are verbatim), both bare and behind `-Xlinker`.
    let bin = pathJoin(dir, "blob.bin");
    let resolvedPaths = resolvePkgTargetFlags(dir, [
        "-sectcreate", "__DATA", "__blob", "blob.bin",
        "-Xlinker", "-sectcreate", "-Xlinker", "__DATA", "-Xlinker", "__blob2", "-Xlinker", "blob.bin",
        "-force_load", "blob.bin", "-T", "blob.bin", "-Xlinker", "-exported_symbols_list", "-Xlinker", "blob.bin",
        "-rpath", "@loader_path", "-install_name", "blob.bin"
    ]);
    let okResolvePaths =
        strJoin(resolvedPaths, "|") == (
            "-sectcreate|__DATA|__blob|" + bin
            + "|-Xlinker|-sectcreate|-Xlinker|__DATA|-Xlinker|__blob2|-Xlinker|" + bin
            + "|-force_load|" + bin + "|-T|" + bin
            + "|-Xlinker|-exported_symbols_list|-Xlinker|" + bin
            + "|-rpath|@loader_path|-install_name|blob.bin"
        );

    // 13. P2-2: `-Wl,@file` fails closed exactly like `-Xlinker @file`; `-Wl,-rpath,@x` stays an option value.
    let okWlRspFailClosed =
        isNoneOpt(expandRspFlags(dir, ["-Wl,@rpath/flags.rsp"]))
        && isNoneOpt(expandRspFlags(dir, ["-Wl,-rpath,@loader_path,@rpath/flags.rsp"]))
        && checkFlags(expandRspFlags(dir, ["-Wl,-rpath,@loader_path", "-Wl,-install_name,@rpath/flags.rsp"]),
            "-Wl,-rpath,@loader_path|-Wl,-install_name,@rpath/flags.rsp", 0);

    // 14. P2-3: a non-`-Xlinker` token after `-Xlinker <opt>` clears the pending linker value arity,
    //     so a later standalone `-Xlinker @file` is still detected (fail closed).
    let okXLinkerPendingCleared =
        isNoneOpt(expandRspFlags(dir, ["-Xlinker", "-rpath", "-DX=1", "-Xlinker", "@rpath/flags.rsp"]));

    let allOk =
        okResolvePaths && okWlRspFailClosed && okXLinkerPendingCleared
        && okPosixAbs && okWinAbs && okHostAbs && okRpathRsp && okLinkerPos
        && okOptValWins && okXLinkerRspFailClosed && okSplitOpt && okNested
        && okDiamond && okBomb && okCycles && okColonPosix && okResolveRel;

    printLn(
        (if (okPosixAbs) "1" else "0")
        + (if (okWinAbs) "1" else "0")
        + (if (okHostAbs) "1" else "0")
        + (if (okRpathRsp) "1" else "0")
        + (if (okLinkerPos) "1" else "0")
        + (if (okOptValWins) "1" else "0")
        + (if (okXLinkerRspFailClosed) "1" else "0")
        + (if (okSplitOpt) "1" else "0")
        + (if (okNested) "1" else "0")
        + (if (okDiamond) "1" else "0")
        + (if (okBomb) "1" else "0")
        + (if (okCycles) "1" else "0")
        + (if (okColonPosix) "1" else "0")
        + (if (okResolveRel) "1" else "0")
        + (if (okResolvePaths) "1" else "0")
        + (if (okWlRspFailClosed) "1" else "0")
        + (if (okXLinkerPendingCleared) "1" else "0")
        + (if (allOk) ":OK" else ":FAIL")
    )
}
EOF

"$ABS_SIDRA_BIN" --dev --no-cache --src-root "$REPO_ROOT/src" \
    --pkg "parsec=$PARSEC_PKG_SRC" --pkg "toml=$TOML_PKG_SRC" --dep "toml:parsec=parsec" \
    --runtime "$ABS_SIDRA_RUNTIME" \
    -o "$TMP_DIR/t1_rsp_unit$EXE_EXT" "$TMP_DIR/t1_rsp_unit.sdr"
T1_OUT="$("$TMP_DIR/t1_rsp_unit$EXE_EXT" "$T1_DIR")"
assert_eq "t1_unit_matrix" "11111111111111111:OK" "$T1_OUT"

# ---------------------------------------------------------------------------
# T2: End-to-end `sidra build` & `sidra run` (script mode) cache invalidation
#     for `c_flags = ["@rpath/flags.rsp"]` + linker `@loader_path` / `@executable_path`
# ---------------------------------------------------------------------------
T2_PROJ="$TMP_DIR/t2_rpath_proj"
T2_CACHE="$TMP_DIR/t2_cache"
T2_XDG="$TMP_DIR/t2_xdg"
mkdir -p "$T2_PROJ/src" "$T2_PROJ/rpath" "$T2_CACHE" "$T2_XDG"

if [ "$IS_WIN" = "1" ]; then
    T2_LINK_FLAGS='[]'
else
    T2_LINK_FLAGS='["-Wl,-rpath,@loader_path", "-Xlinker", "-rpath", "-Xlinker", "@executable_path"]'
fi

cat > "$T2_PROJ/sidra.toml" << EOF
[package]
name = "t2_rpath_rsp"
version = "0.1.0"
entry = "src/main.sdr"

[target.native]
c_sources = ["helper.c"]
c_flags = ["@rpath/flags.rsp"]
link_flags = $T2_LINK_FLAGS
EOF

cat > "$T2_PROJ/rpath/flags.rsp" << 'EOF'
-DRSP_VAL=11
EOF

cat > "$T2_PROJ/helper.c" << 'EOF'
#include <stdint.h>
int64_t t2_rsp_val(void) { return (int64_t)RSP_VAL; }
EOF

cat > "$T2_PROJ/src/main.sdr" << 'EOF'
use std.str.intToStr
extern "t2_rsp_val" def c_rsp_val(): Int
def main(): Void = printLn("VAL=" + intToStr(c_rsp_val()))
EOF

cat > "$T2_PROJ/script.sdr" << 'EOF'
use std.str.intToStr
extern "t2_rsp_val" def c_rsp_val(): Int
printLn("SCR=" + intToStr(c_rsp_val()))
EOF

# 2a. `sidra build` cold -> warm hit -> edit `rpath/flags.rsp` -> cache miss & rebuild -> warm hit
T2_B1="$(cd "$T2_PROJ" && XDG_CACHE_HOME="$T2_XDG" SIDRA_CACHE_DIR="$T2_CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" build --dev --runtime "$ABS_SIDRA_RUNTIME" 2>&1)"
assert_eq "t2_build_cold_out" "VAL=11" "$("$T2_PROJ/build/t2_rpath_rsp$EXE_EXT")"
assert_contains "$T2_B1" "native_miss=1" "t2_build_cold_native_miss"

T2_B2="$(cd "$T2_PROJ" && XDG_CACHE_HOME="$T2_XDG" SIDRA_CACHE_DIR="$T2_CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" build --dev --runtime "$ABS_SIDRA_RUNTIME" 2>&1)"
assert_eq "t2_build_warm_out" "VAL=11" "$("$T2_PROJ/build/t2_rpath_rsp$EXE_EXT")"
if [ "$IS_WIN" = "1" ]; then
    assert_contains "$T2_B2" "project_hit=1" "t2_build_warm_project_hit"
else
    assert_not_contains "$T2_B2" "project_hit=1" "t2_build_ext_link_flags_fail_closed"
    assert_contains "$T2_B2" "cgu_hit=1" "t2_build_warm_cgu_hit"
    assert_contains "$T2_B2" "native_hit=1" "t2_build_warm_native_hit"
fi

cat > "$T2_PROJ/rpath/flags.rsp" << 'EOF'
-DRSP_VAL=29
EOF

T2_B3="$(cd "$T2_PROJ" && XDG_CACHE_HOME="$T2_XDG" SIDRA_CACHE_DIR="$T2_CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" build --dev --runtime "$ABS_SIDRA_RUNTIME" 2>&1)"
assert_eq "t2_build_edited_out" "VAL=29" "$("$T2_PROJ/build/t2_rpath_rsp$EXE_EXT")"
assert_not_contains "$T2_B3" "project_hit=1" "t2_build_edited_must_miss_project"
assert_contains "$T2_B3" "native_miss=1" "t2_build_edited_must_miss_native"

T2_B4="$(cd "$T2_PROJ" && XDG_CACHE_HOME="$T2_XDG" SIDRA_CACHE_DIR="$T2_CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" build --dev --runtime "$ABS_SIDRA_RUNTIME" 2>&1)"
if [ "$IS_WIN" = "1" ]; then
    assert_contains "$T2_B4" "project_hit=1" "t2_build_rewarm_project_hit"
else
    assert_not_contains "$T2_B4" "project_hit=1" "t2_build_rewarm_ext_link_flags_fail_closed"
    assert_contains "$T2_B4" "cgu_hit=1" "t2_build_rewarm_cgu_hit"
    assert_contains "$T2_B4" "native_hit=1" "t2_build_rewarm_native_hit"
fi

# 2b. `sidra run script.sdr` cold -> warm hit -> edit `rpath/flags.rsp` -> cache miss & rebuild -> warm hit
cat > "$T2_PROJ/rpath/flags.rsp" << 'EOF'
-DRSP_VAL=11
EOF

T2_S1="$(cd "$T2_PROJ" && XDG_CACHE_HOME="$T2_XDG" SIDRA_CACHE_DIR="$T2_CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" run --runtime "$ABS_SIDRA_RUNTIME" script.sdr 2>&1)"
assert_contains "$T2_S1" "SCR=11" "t2_script_cold_out"
assert_contains "$T2_S1" "script_hit=0" "t2_script_cold_miss"

T2_S2="$(cd "$T2_PROJ" && XDG_CACHE_HOME="$T2_XDG" SIDRA_CACHE_DIR="$T2_CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" run --runtime "$ABS_SIDRA_RUNTIME" script.sdr 2>&1)"
assert_contains "$T2_S2" "SCR=11" "t2_script_warm_out"
assert_contains "$T2_S2" "script_hit=1" "t2_script_warm_hit"

cat > "$T2_PROJ/rpath/flags.rsp" << 'EOF'
-DRSP_VAL=37
EOF

T2_S3="$(cd "$T2_PROJ" && XDG_CACHE_HOME="$T2_XDG" SIDRA_CACHE_DIR="$T2_CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" run --runtime "$ABS_SIDRA_RUNTIME" script.sdr 2>&1)"
assert_contains "$T2_S3" "SCR=37" "t2_script_edited_out"
assert_contains "$T2_S3" "script_hit=0" "t2_script_edited_must_miss"

T2_S4="$(cd "$T2_PROJ" && XDG_CACHE_HOME="$T2_XDG" SIDRA_CACHE_DIR="$T2_CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" run --runtime "$ABS_SIDRA_RUNTIME" script.sdr 2>&1)"
assert_contains "$T2_S4" "SCR=37" "t2_script_rewarm_out"
assert_contains "$T2_S4" "script_hit=1" "t2_script_rewarm_hit"

# ---------------------------------------------------------------------------
# T3: End-to-end POSIX `@a:local.rsp` from an unrelated working directory + cache invalidation
# ---------------------------------------------------------------------------
if [ "$IS_WIN" != "1" ]; then
    T3_PROJ="$TMP_DIR/t3_colon_proj"
    T3_OTHER_CWD="$TMP_DIR/t3_other_cwd"
    T3_CACHE="$TMP_DIR/t3_cache"
    T3_XDG="$TMP_DIR/t3_xdg"
    mkdir -p "$T3_PROJ/src" "$T3_OTHER_CWD" "$T3_CACHE" "$T3_XDG"

    cat > "$T3_PROJ/sidra.toml" << 'EOF'
[package]
name = "t3_colon_rsp"
version = "0.1.0"
entry = "src/main.sdr"

[target.native]
c_sources = ["helper.c"]
c_flags = ["@a:local.rsp"]
EOF

    cat > "$T3_PROJ/a:local.rsp" << 'EOF'
-DCOLON_VAL=41
EOF

    cat > "$T3_PROJ/helper.c" << 'EOF'
#include <stdint.h>
int64_t t3_colon_val(void) { return (int64_t)COLON_VAL; }
EOF

    cat > "$T3_PROJ/src/main.sdr" << 'EOF'
use std.str.intToStr
extern "t3_colon_val" def c_colon_val(): Int
def main(): Void = printLn("COLON=" + intToStr(c_colon_val()))
EOF

    cat > "$T3_PROJ/script.sdr" << 'EOF'
use std.str.intToStr
extern "t3_colon_val" def c_colon_val(): Int
printLn("CSCR=" + intToStr(c_colon_val()))
EOF

    # Run from a completely different CWD to prove `a:local.rsp` is resolved relative to `projDir` (NOT treated as absolute!)
    T3_S1="$(cd "$T3_OTHER_CWD" && XDG_CACHE_HOME="$T3_XDG" SIDRA_CACHE_DIR="$T3_CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" run --runtime "$ABS_SIDRA_RUNTIME" "$T3_PROJ/script.sdr" 2>&1)"
    assert_contains "$T3_S1" "CSCR=41" "t3_colon_cold_out"
    assert_contains "$T3_S1" "script_hit=0" "t3_colon_cold_miss"

    T3_S2="$(cd "$T3_OTHER_CWD" && XDG_CACHE_HOME="$T3_XDG" SIDRA_CACHE_DIR="$T3_CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" run --runtime "$ABS_SIDRA_RUNTIME" "$T3_PROJ/script.sdr" 2>&1)"
    assert_contains "$T3_S2" "CSCR=41" "t3_colon_warm_out"
    assert_contains "$T3_S2" "script_hit=1" "t3_colon_warm_hit"

    cat > "$T3_PROJ/a:local.rsp" << 'EOF'
-DCOLON_VAL=73
EOF

    T3_S3="$(cd "$T3_OTHER_CWD" && XDG_CACHE_HOME="$T3_XDG" SIDRA_CACHE_DIR="$T3_CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" run --runtime "$ABS_SIDRA_RUNTIME" "$T3_PROJ/script.sdr" 2>&1)"
    assert_contains "$T3_S3" "CSCR=73" "t3_colon_edited_out"
    assert_contains "$T3_S3" "script_hit=0" "t3_colon_edited_must_miss"

    T3_B1="$(cd "$T3_PROJ" && XDG_CACHE_HOME="$T3_XDG" SIDRA_CACHE_DIR="$T3_CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" build --dev --runtime "$ABS_SIDRA_RUNTIME" 2>&1)"
    assert_eq "t3_colon_build_out" "COLON=73" "$("$T3_PROJ/build/t3_colon_rsp$EXE_EXT")"
fi

# ---------------------------------------------------------------------------
# T4: End-to-end nested `@outer.rsp -> @inner.rsp` invalidation + cyclic `.rsp` fail-closed
# ---------------------------------------------------------------------------
T4_PROJ="$TMP_DIR/t4_nested_proj"
T4_CACHE="$TMP_DIR/t4_cache"
T4_XDG="$TMP_DIR/t4_xdg"
mkdir -p "$T4_PROJ/src" "$T4_CACHE" "$T4_XDG"

cat > "$T4_PROJ/sidra.toml" << 'EOF'
[package]
name = "t4_nested_rsp"
version = "0.1.0"
entry = "src/main.sdr"

[target.native]
c_sources = ["helper.c"]
c_flags = ["@outer.rsp"]
EOF

cat > "$T4_PROJ/outer.rsp" << 'EOF'
@inner.rsp
EOF

cat > "$T4_PROJ/inner.rsp" << 'EOF'
-DNEST_VAL=101
EOF

cat > "$T4_PROJ/helper.c" << 'EOF'
#include <stdint.h>
int64_t t4_nest_val(void) { return (int64_t)NEST_VAL; }
EOF

cat > "$T4_PROJ/src/main.sdr" << 'EOF'
use std.str.intToStr
extern "t4_nest_val" def c_nest_val(): Int
def main(): Void = printLn("NEST=" + intToStr(c_nest_val()))
EOF

cat > "$T4_PROJ/script.sdr" << 'EOF'
use std.str.intToStr
extern "t4_nest_val" def c_nest_val(): Int
printLn("NSCR=" + intToStr(c_nest_val()))
EOF

T4_S1="$(cd "$T4_PROJ" && XDG_CACHE_HOME="$T4_XDG" SIDRA_CACHE_DIR="$T4_CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" run --runtime "$ABS_SIDRA_RUNTIME" script.sdr 2>&1)"
assert_contains "$T4_S1" "NSCR=101" "t4_nested_cold_out"
assert_contains "$T4_S1" "script_hit=0" "t4_nested_cold_miss"

T4_S2="$(cd "$T4_PROJ" && XDG_CACHE_HOME="$T4_XDG" SIDRA_CACHE_DIR="$T4_CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" run --runtime "$ABS_SIDRA_RUNTIME" script.sdr 2>&1)"
assert_contains "$T4_S2" "NSCR=101" "t4_nested_warm_out"
assert_contains "$T4_S2" "script_hit=1" "t4_nested_warm_hit"

cat > "$T4_PROJ/inner.rsp" << 'EOF'
-DNEST_VAL=202
EOF

T4_S3="$(cd "$T4_PROJ" && XDG_CACHE_HOME="$T4_XDG" SIDRA_CACHE_DIR="$T4_CACHE" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" run --runtime "$ABS_SIDRA_RUNTIME" script.sdr 2>&1)"
assert_contains "$T4_S3" "NSCR=202" "t4_nested_edited_out"
assert_contains "$T4_S3" "script_hit=0" "t4_nested_edited_must_miss"

# Cyclic response file must terminate cleanly (no hang) and fail closed (uncached)
T4_CYC="$TMP_DIR/t4_cycle_proj"
mkdir -p "$T4_CYC/src"
cat > "$T4_CYC/sidra.toml" << 'EOF'
[package]
name = "t4_cycle_rsp"
version = "0.1.0"
entry = "src/main.sdr"

[target.native]
c_sources = ["helper.c"]
c_flags = ["@cyc1.rsp"]
EOF
cat > "$T4_CYC/cyc1.rsp" << 'EOF'
@cyc2.rsp
EOF
cat > "$T4_CYC/cyc2.rsp" << 'EOF'
@cyc1.rsp
EOF
cat > "$T4_CYC/helper.c" << 'EOF'
#include <stdint.h>
int64_t t4_cyc_val(void) { return 1; }
EOF
cat > "$T4_CYC/src/main.sdr" << 'EOF'
extern "t4_cyc_val" def c_cyc_val(): Int
def main(): Void = { let _ = c_cyc_val(); () }
EOF
set +e
T4_CYC_OUT="$(cd "$T4_CYC" && XDG_CACHE_HOME="$T4_XDG" SIDRA_CACHE_DIR="$T4_CACHE" "$ABS_SIDRA_BIN" build --dev --runtime "$ABS_SIDRA_RUNTIME" 2>&1)"
T4_CYC_RC=$?
set -e
if [ "$T4_CYC_RC" -eq 0 ]; then
    fail "t4_cycle_must_fail: expected non-zero exit for cyclic @cyc1.rsp -> @cyc2.rsp, got rc=0 ($T4_CYC_OUT)"
fi

# ---------------------------------------------------------------------------
# T5: `link_flags` response file + `sidra test` harness (`buildSelfHarnessEnv`)
#     + `SIDRA_JOBS=1` vs `SIDRA_JOBS=4` consistency
# ---------------------------------------------------------------------------
T5_PROJ="$TMP_DIR/t5_harness_proj"
T5_CACHE="$TMP_DIR/t5_cache"
T5_XDG="$TMP_DIR/t5_xdg"
mkdir -p "$T5_PROJ/src" "$T5_PROJ/tests" "$T5_PROJ/rpath" "$T5_CACHE" "$T5_XDG"

if [ "$IS_WIN" = "1" ]; then
    printf '%s\n' '' > "$T5_PROJ/rpath/link.rsp"
else
    printf '%s\n' '-Wl,-rpath,@loader_path' > "$T5_PROJ/rpath/link.rsp"
fi

cat > "$T5_PROJ/sidra.toml" << 'EOF'
[package]
name = "t5_harness_rsp"
version = "0.1.0"
entry = "src/main.sdr"

[target.native]
c_sources = ["helper.c"]
c_flags = ["@rpath/c.rsp"]
link_flags = ["@rpath/link.rsp"]
EOF

cat > "$T5_PROJ/rpath/c.rsp" << 'EOF'
-DHARNESS_VAL=88
EOF

cat > "$T5_PROJ/helper.c" << 'EOF'
#include <stdint.h>
int64_t t5_harness_val(void) { return (int64_t)HARNESS_VAL; }
EOF

cat > "$T5_PROJ/src/main.sdr" << 'EOF'
use std.str.intToStr
extern "t5_harness_val" def c_harness_val(): Int
def main(): Void = printLn(intToStr(c_harness_val()))
EOF

cat > "$T5_PROJ/tests/spec.sdr" << 'EOF'
extern "t5_harness_val" def c_harness_val(): Int
def main(): Void =
    if (c_harness_val() == 88) printLn("PASS_T5")
    else panic("unexpected harness val")
EOF

T5_OUT_1="$(cd "$T5_PROJ" && SIDRA_JOBS=1 XDG_CACHE_HOME="$T5_XDG" SIDRA_CACHE_DIR="$T5_CACHE" "$ABS_SIDRA_BIN" test --runtime "$ABS_SIDRA_RUNTIME" 2>&1)"
assert_contains "$T5_OUT_1" "PASS_T5" "t5_harness_jobs1"

T5_OUT_4="$(cd "$T5_PROJ" && SIDRA_JOBS=4 XDG_CACHE_HOME="$T5_XDG" SIDRA_CACHE_DIR="$T5_CACHE" "$ABS_SIDRA_BIN" test --runtime "$ABS_SIDRA_RUNTIME" 2>&1)"
assert_contains "$T5_OUT_4" "PASS_T5" "t5_harness_jobs4"

# ---------------------------------------------------------------------------
# T6: P1-1 regression — a *dependency* package's `link_flags` that carry package-relative file
#     operands (`-sectcreate ... blob.bin`, `-Xlinker <opt> -Xlinker file`) must still resolve
#     against the dependency's own directory when built from an unrelated app directory.
# ---------------------------------------------------------------------------
if [ "$IS_WIN" != "1" ]; then
    T6_ROOT="$TMP_DIR/t6_dep_relpath"
    T6_CACHE="$TMP_DIR/t6_cache"
    T6_XDG="$TMP_DIR/t6_xdg"
    mkdir -p "$T6_ROOT/dep/src" "$T6_ROOT/app/src" "$T6_CACHE" "$T6_XDG"

    if [ "$(uname -s)" = "Darwin" ]; then
        T6_DEP_LINK='["-sectcreate", "__DATA", "__blob", "blob.bin", "-Xlinker", "-sectcreate", "-Xlinker", "__DATA", "-Xlinker", "__blob2", "-Xlinker", "blob.bin"]'
    else
        T6_DEP_LINK='["-Xlinker", "--version-script", "-Xlinker", "exports.map"]'
        printf '{ global: *; };\n' > "$T6_ROOT/dep/exports.map"
    fi
    printf 'blob-payload' > "$T6_ROOT/dep/blob.bin"

    cat > "$T6_ROOT/dep/sidra.toml" << EOF
[package]
name = "t6dep"
version = "0.1.0"

[target.native]
c_sources = ["helper.c"]
link_flags = $T6_DEP_LINK
EOF
    cat > "$T6_ROOT/dep/helper.c" << 'EOF'
#include <stdint.h>
int64_t t6_dep_val(void) { return 7; }
EOF
    cat > "$T6_ROOT/dep/src/lib.sdr" << 'EOF'
extern "t6_dep_val" def c_dep_val(): Int
pub def depVal(): Int = c_dep_val()
EOF
    cat > "$T6_ROOT/app/sidra.toml" << 'EOF'
[package]
name = "t6app"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
t6dep = { path = "../dep" }
EOF
    cat > "$T6_ROOT/app/src/main.sdr" << 'EOF'
use std.str.intToStr
use t6dep.lib.depVal
def main(): Void = printLn("V=" + intToStr(depVal()))
EOF
    T6_OUT="$(cd "$T6_ROOT/app" && XDG_CACHE_HOME="$T6_XDG" SIDRA_CACHE_DIR="$T6_CACHE" "$ABS_SIDRA_BIN" build --dev --runtime "$ABS_SIDRA_RUNTIME" 2>&1)" || { printf '%s\n' "$T6_OUT" >&2; fail "t6_dep_relpath_build: build failed"; }
    assert_eq "t6_dep_relpath_run" "V=7" "$("$T6_ROOT/app/build/t6app$EXE_EXT")"
fi

echo "PASS [rsp_expander_ssot]: SSOT @response.rsp expander, semantic-position linker args vs @rpath/flags.rsp, OS-aware isAbsFlagPath (@a:local.rsp), nested/DAG/cycle guards, harness & build/script cache invalidation verified"

#!/bin/sh
set -eu

SIDRA_TEST_PREFIX="sidra_wave2b2"
. "$(dirname "$0")/lib_test.sh"

# ==============================================================================
# Wave 2B-2 Regression Suite:
#   1. Cross-target frontend cache reuse (native -> wasm-gc -> js -> -c -> -e -> .a -> check [-> ios/ios-sim])
#   2. Strict target-sensitive isolation (contracts, opt/debug, freestanding, obj vs bc)
#   3. Parallel .bc & .o byte-for-byte equivalence (SIDRA_JOBS=1 vs SIDRA_JOBS=4)
#   4. Concurrent multi-process shared-cache safety (4 parallel processes on cold cache)
#   5. Compiler invariants: declaration/instance order, negative instance, POSIX shadowing, long-sym compression
# ==============================================================================

UP="$TMP_DIR/dep_pkg"
APP="$TMP_DIR/app_proj"
CACHE="$TMP_DIR/shared_cache"
mkdir -p "$UP/src" "$APP/src" "$CACHE"

cat > "$UP/sidra.toml" << 'EOF'
name = "dep_pkg"
version = "0.1.0"
EOF

cat > "$UP/src/dep_pkg.sdr" << 'EOF'
pub data Vec2 { x: Int, y: Int }
pub data Wrap a { WrapVal(a) }
pub data NoSendToken { tokId: Int }

instance !Send NoSendToken

pub concept Score a {
    def score(v: a): Int
}

instance Score Vec2 {
    def score(v: Vec2): Int = v.x * 13 + v.y * 7
}

pub def makeVec(a: Int, b: Int): Vec2 = Vec2 { x: a, y: b }

pub def foldWrap(w: Wrap (Wrap (Wrap (Wrap (Wrap Vec2))))): Int = match w {
    WrapVal(WrapVal(WrapVal(WrapVal(WrapVal(v))))) -> score(v)
}

pub def tokenTag(t: NoSendToken): Int = t.tokId * 3 + 1
EOF

cat > "$APP/sidra.toml" << 'EOF'
name = "w2b2app"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
dep_pkg = { path = "../dep_pkg" }
EOF

# User-defined POSIX symbol shadowing (`write`) + multi-module DAG
cat > "$APP/src/shadow.sdr" << 'EOF'
use dep_pkg.{Vec2, makeVec, score}

pub def write(x: Int): Int = score(makeVec(x, x + 2)) + 5
pub def strlen(n: Int): Int = n * 11 + 3
EOF

for i in 0 1 2 3 4 5; do
    cat > "$APP/src/m${i}.sdr" << EOF
use dep_pkg.{Vec2, makeVec, score}
use shadow.{write, strlen}

pub def stepA_${i}(k: Int): Int = {
    let acc = for (acc = 0, j = 0) {
        if (j < 3) {
            let cur = j;
            let acc = acc + score(makeVec(k + cur + $((i + 1)), k + cur + $((i + 2))));
            continue(acc, cur + 1)
        } else acc
    };
    acc
}

pub def stepB_${i}(k: Int): Int = {
    let acc = for (acc = 0, j = 0) {
        if (j < 3) {
            let cur = j;
            let acc = acc + write(k + cur + ${i}) + strlen(cur + ${i} + 1);
            continue(acc, cur + 1)
        } else acc
    };
    acc
}

pub def compute_${i}(k: Int): Int = stepA_${i}(k) + stepB_${i}(k + 1)
EOF
done

cat > "$APP/src/main.sdr" << 'EOF'
use std.str.intToStr
use dep_pkg.{Vec2, Wrap, WrapVal, NoSendToken, makeVec, foldWrap, tokenTag}
use m0.compute_0
use m1.compute_1
use m2.compute_2
use m3.compute_3
use m4.compute_4
use m5.compute_5

pub def contractHelper(n: Int): Int
    requires n >= 0
= n + 10

pub def deepGenericDemo(k: Int): Int = {
    let deep = WrapVal(WrapVal(WrapVal(WrapVal(WrapVal(makeVec(k, k + 1))))));
    foldWrap(deep)
}

pub def totalSum(k: Int): Int =
    compute_0(k) + compute_1(k) + compute_2(k) + compute_3(k) + compute_4(k) + compute_5(k)
    + deepGenericDemo(k) + tokenTag(NoSendToken { tokId: k })

pub def main(): Void = {
    let s = totalSum(7);
    let c = contractHelper(3);
    printLn("W2B2:" + intToStr(s) + ":" + intToStr(c))
}
EOF

# ------------------------------------------------------------------------------
# 1. Cross-target frontend cache reuse
# ------------------------------------------------------------------------------
OUT_NATIVE="$TMP_DIR/w2b2_native$EXE_EXT"
LOG_NATIVE="$(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" build --release --runtime "$SIDRA_RUNTIME" -o "$OUT_NATIVE" 2>&1)"
EXPECTED_OUT="$("$OUT_NATIVE")"
echo "$EXPECTED_OUT" | grep -q '^W2B2:[0-9]*:13$' || {
    echo "FAIL [w2b2_native_run]: unexpected output '$EXPECTED_OUT'" >&2
    exit 1
}

LOG_WASM="$(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" build --target wasm-gc -o "$TMP_DIR/w2b2.wasm" 2>&1)"
LOG_JS="$(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" build --target js -o "$TMP_DIR/w2b2.mjs" 2>&1)"
LOG_OBJ="$(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" build -c -o "$TMP_DIR/w2b2.o" 2>&1)"
LOG_IR="$(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" build -e -o "$TMP_DIR/w2b2_cached.ll" 2>&1)"
(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" build --no-cache -e -o "$TMP_DIR/w2b2_nocache.ll")
LOG_ARC1="$(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" build --no-main --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/libw2b2.a" 2>&1)"
LOG_ARC2="$(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" build --no-main --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/libw2b2.a" 2>&1)"
LOG_CHK="$(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" check 2>&1)"

"$PYTHON" - "$LOG_NATIVE" "$LOG_WASM" "$LOG_JS" "$LOG_OBJ" "$LOG_IR" "$LOG_ARC1" "$LOG_ARC2" "$LOG_CHK" "$TMP_DIR/w2b2_cached.ll" "$TMP_DIR/w2b2_nocache.ll" << 'PYEOF'
import re, sys

log_nat, log_wasm, log_js, log_obj, log_ir, log_arc1, log_arc2, log_chk, ll_c, ll_n = sys.argv[1:11]

def check_build_hit(label, txt):
    m = re.search(r"build_pkg_hit=(\d+)\s+build_pkg_miss=(\d+)\s+build_mod_hit=(\d+)\s+build_mod_miss=(\d+)", txt)
    assert m, f"{label}: missing build_pkg_hit stats in:\n{txt}"
    ph, pm, mh, mm = map(int, m.groups())
    assert ph >= 1 and pm == 0 and "prebaked_builtin=1" in txt, f"{label}: expected build_pkg_hit>=1 & miss==0 + prebaked_builtin=1, got hit={ph} miss={pm}\n{txt}"
    assert mh >= 4 and mm == 0, f"{label}: expected build_mod_hit>=4 & miss==0, got hit={mh} miss={mm}\n{txt}"

for lbl, txt in [
    ("wasm-gc", log_wasm),
    ("js", log_js),
    ("-c", log_obj),
    ("-e", log_ir),
    ("archive-cold", log_arc1),
]:
    check_build_hit(lbl, txt)

# Static archive must compile via multi-CGU and hit project_hit=1 on warm rebuild
m_cgu = re.search(r"cgu_total=(\d+)", log_arc1)
assert m_cgu and int(m_cgu.group(1)) > 1, f"archive-cold: expected multi-CGU cgu_total>1, got:\n{log_arc1}"
assert "project_hit=1" in log_arc2, f"archive-warm: expected project_hit=1, got:\n{log_arc2}"

# `sidra check` right after `sidra build` must reuse bpkg_*.sdrbuild!
m_chk = re.search(r"meta_pkg_hit=(\d+)\s+meta_pkg_miss=(\d+)", log_chk)
assert m_chk, f"check: missing meta_pkg_hit stats in:\n{log_chk}"
assert int(m_chk.group(1)) >= 1 and int(m_chk.group(2)) == 0 and "prebaked_builtin=1" in log_chk, f"check: expected meta_pkg_hit>=1 & miss==0 + prebaked_builtin=1, got:\n{log_chk}"

# Cached -e IR must be 100% byte-for-byte identical to --no-cache -e
b_c = open(ll_c, "rb").read()
b_n = open(ll_n, "rb").read()
assert b_c == b_n and len(b_c) > 1000, f"cached -e ({len(b_c)} B) != --no-cache -e ({len(b_n)} B)"
PYEOF
echo "PASS [w2b2_cross_target_reuse]: native -> wasm-gc/js/-c/-e/.a/check frontend reuse + cached -e byte-identity verified"
PASS=$((PASS + 1))

# Optional macOS iOS / iOS-sim cross-target parallel archive test when Xcode SDK + runtime exist
if [ "$(uname -s)" = "Darwin" ]; then
    IOS_RT=""
    for cand in "build/libsidra_runtime_ios.a" "${SIDRA_HOME:-$HOME/.sidra}/lib/libsidra_runtime_ios.a"; do
        if [ -f "$cand" ]; then IOS_RT="$cand"; break; fi
    done
    if [ -n "$IOS_RT" ] && DEVELOPER_DIR="${DEVELOPER_DIR:-/Applications/Xcode.app/Contents/Developer}" xcrun --sdk iphoneos --find clang >/dev/null 2>&1; then
        LOG_IOS1="$(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" build --target ios --runtime "$IOS_RT" -o "$TMP_DIR/libw2b2_ios.a" 2>&1)"
        LOG_IOS2="$(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" build --target ios --runtime "$IOS_RT" -o "$TMP_DIR/libw2b2_ios.a" 2>&1)"
        "$PYTHON" - "$LOG_IOS1" "$LOG_IOS2" "$TMP_DIR/libw2b2_ios.a" << 'PYEOF'
import os, re, sys
l1, l2, arc = sys.argv[1:4]
m = re.search(r"build_pkg_hit=(\d+)\s+build_pkg_miss=(\d+)\s+build_mod_hit=(\d+)\s+build_mod_miss=(\d+)", l1)
assert m and int(m.group(1)) >= 1 and int(m.group(2)) == 0 and "prebaked_builtin=1" in l1, f"ios cold expected frontend hit + prebaked_builtin=1:\n{l1}"
mc = re.search(r"cgu_total=(\d+)", l1)
assert mc and int(mc.group(1)) > 1, f"ios cold expected multi-CGU:\n{l1}"
assert "project_hit=1" in l2, f"ios warm expected project_hit=1:\n{l2}"
assert os.path.getsize(arc) > 4096, f"ios archive too small: {arc}"
PYEOF
        echo "PASS [w2b2_ios_cross_target]: native -> ios parallel multi-CGU archive + warm project_hit=1 verified"
        PASS=$((PASS + 1))
    fi
fi

# ------------------------------------------------------------------------------
# 2. Strict target-sensitive & mode isolation (contracts, opt/debug, freestanding, obj vs bc)
# ------------------------------------------------------------------------------
CONTRACT_APP="$TMP_DIR/contract_iso"
mkdir -p "$CONTRACT_APP"
cat > "$CONTRACT_APP/main.sdr" << 'EOF'
use std.str.intToStr

def mustPos(x: Int): Int
    requires x > 0
= x + 1

def main(): Void = {
    let r = mustPos(-5);
    printLn("OK:" + intToStr(r))
}
EOF

BIN_ERASE="$TMP_DIR/c_erase$EXE_EXT"
BIN_CHECK="$TMP_DIR/c_check$EXE_EXT"
SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" --contracts=erase --runtime "$SIDRA_RUNTIME" "$CONTRACT_APP/main.sdr" -o "$BIN_ERASE"
SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" --contracts=check --runtime "$SIDRA_RUNTIME" "$CONTRACT_APP/main.sdr" -o "$BIN_CHECK"
assert_eq "w2b2_contracts_erase" "OK:-4" "$("$BIN_ERASE")"
set +e
"$BIN_CHECK" >/dev/null 2>&1
CHK_RC=$?
set -e
if [ "$CHK_RC" -eq 0 ]; then
    echo "FAIL [w2b2_contracts_iso]: --contracts=check binary unexpectedly succeeded (cache cross-contamination?)" >&2
    exit 1
fi
echo "PASS [w2b2_contracts_iso]: --contracts=erase vs --contracts=check strictly isolated (rc=$CHK_RC)"
PASS=$((PASS + 1))

# Freestanding isolation: freestanding build & check share CACHE without contaminating normal builds
FS_DIR="$TMP_DIR/fs_iso"
mkdir -p "$FS_DIR"
cat > "$FS_DIR/kernel.sdr" << 'EOF'
pub def fsAdd(a: Int, b: Int): Int = a + b
EOF
SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" check --freestanding "$FS_DIR/kernel.sdr" >/dev/null
SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" --freestanding -c "$FS_DIR/kernel.sdr" -o "$TMP_DIR/kernel_fs.o"
SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" --freestanding -c "$FS_DIR/kernel.sdr" -o "$TMP_DIR/kernel_fs.bc"
# Normal build right after freestanding must still succeed and hit normal cache cleanly
OUT_POST_FS="$TMP_DIR/w2b2_post_fs$EXE_EXT"
(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" build --release --runtime "$SIDRA_RUNTIME" -o "$OUT_POST_FS")
assert_eq "w2b2_freestanding_iso" "$EXPECTED_OUT" "$("$OUT_POST_FS")"

# -O0 vs -O2 vs -g isolation on same CACHE
OUT_DEV="$TMP_DIR/w2b2_dev$EXE_EXT"
OUT_DBG="$TMP_DIR/w2b2_dbg$EXE_EXT"
(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" build --dev --runtime "$SIDRA_RUNTIME" -o "$OUT_DEV")
(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" build -g --runtime "$SIDRA_RUNTIME" -o "$OUT_DBG")
assert_eq "w2b2_opt_dev_iso" "$EXPECTED_OUT" "$("$OUT_DEV")"
assert_eq "w2b2_opt_dbg_iso" "$EXPECTED_OUT" "$("$OUT_DBG")"

# ------------------------------------------------------------------------------
# 3. Single-module .bc & parallel multi-CGU .o byte-for-byte determinism (SIDRA_JOBS=1 vs 4)
# ------------------------------------------------------------------------------
(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" build -c -o "$TMP_DIR/single_c.bc")
(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" build --emit-bc -o "$TMP_DIR/single_eb.bc")

"$PYTHON" - "$TMP_DIR/single_c.bc" "$TMP_DIR/single_eb.bc" "$TMP_DIR/kernel_fs.bc" << 'PYEOF'
import sys

sc, seb, kfs = sys.argv[1:4]
def is_llvm_bitcode(data):
    return data[:4] in (b"BC\xc0\xde", b"\xde\xc0\x17\x0b")

b_sc = open(sc, "rb").read()
b_seb = open(seb, "rb").read()
b_kfs = open(kfs, "rb").read()
assert is_llvm_bitcode(b_sc) and is_llvm_bitcode(b_seb) and is_llvm_bitcode(b_kfs), "single .bc magic mismatch"
assert b_sc == b_seb, "-c -o single.bc != --emit-bc -o single.bc"
PYEOF

CTOR_CC_EXTRA=""
case "$(uname -s)" in
    Darwin) CTOR_CC_EXTRA="-pthread" ;;
    Linux)  CTOR_CC_EXTRA="-pthread -lm" ;;
    *)      CTOR_CC_EXTRA="-lws2_32 -lbcrypt -ladvapi32" ;;
esac
BC_CLANG="clang"
if ! command -v clang >/dev/null 2>&1; then BC_CLANG="${CC:-clang}"; fi
$BC_CLANG -Wno-override-module "$TMP_DIR/single_eb.bc" "$SIDRA_RUNTIME" $CTOR_CC_EXTRA -o "$TMP_DIR/from_single_bc$EXE_EXT"
assert_eq "w2b2_single_bc_link_run" "$EXPECTED_OUT" "$("$TMP_DIR/from_single_bc$EXE_EXT")"

# Verify SIDRA_JOBS=1 vs SIDRA_JOBS=4 multi-CGU .o byte-for-byte determinism & runtime parity
OBJ_CACHE_1="$TMP_DIR/oj1"
OBJ_CACHE_4="$TMP_DIR/oj4"
BIN_J1="$TMP_DIR/w2b2_j1$EXE_EXT"
BIN_J4="$TMP_DIR/w2b2_j4$EXE_EXT"
(cd "$APP" && SIDRA_JOBS=1 SIDRA_CACHE_DIR="$OBJ_CACHE_1" "$SIDRA_BIN" build --release --runtime "$SIDRA_RUNTIME" -o "$BIN_J1")
(cd "$APP" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$OBJ_CACHE_4" "$SIDRA_BIN" build --release --runtime "$SIDRA_RUNTIME" -o "$BIN_J4")
assert_eq "w2b2_jobs1_vs_jobs4_run" "$("$BIN_J1")" "$("$BIN_J4")"
"$PYTHON" - "$OBJ_CACHE_1" "$OBJ_CACHE_4" "${IS_WIN:-0}" << 'PYEOF'
import glob, hashlib, os, sys

c1, c4, is_win = sys.argv[1:4]
def obj_hash(path):
    data = open(path, "rb").read()
    # Windows COFF embeds a 4-byte TimeDateStamp at header offset 4..8.
    if is_win == "1" and len(data) >= 8:
        data = data[:4] + b"\x00\x00\x00\x00" + data[8:]
    return hashlib.sha256(data).hexdigest()

m1 = {os.path.basename(p): obj_hash(p) for p in glob.glob(c1 + "/**/cgu_*.o", recursive=True)}
m4 = {os.path.basename(p): obj_hash(p) for p in glob.glob(c4 + "/**/cgu_*.o", recursive=True)}
assert len(m1) > 1, f"expected multi-CGU cached .o files (>1), got {len(m1)}"
assert m1 == m4, f"SIDRA_JOBS=1 vs SIDRA_JOBS=4 CGU .o mismatch: {sorted(m1.items())} vs {sorted(m4.items())}"
PYEOF
echo "PASS [w2b2_parallel_cgu_determinism]: SIDRA_JOBS=1 vs SIDRA_JOBS=4 multi-CGU .o byte-identical & single .bc clang-valid"
PASS=$((PASS + 1))

# ------------------------------------------------------------------------------
# 4. Concurrent multi-process shared-cache safety (4 parallel procs on cold cache)
# ------------------------------------------------------------------------------
CONC_CACHE="$TMP_DIR/conc_cache"
mkdir -p "$CONC_CACHE"
(cd "$APP" && SIDRA_CACHE_DIR="$CONC_CACHE" "$SIDRA_BIN" build --release --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/conc_nat$EXE_EXT") &
P1=$!
(cd "$APP" && SIDRA_CACHE_DIR="$CONC_CACHE" "$SIDRA_BIN" build --target js -o "$TMP_DIR/conc.mjs") &
P2=$!
(cd "$APP" && SIDRA_CACHE_DIR="$CONC_CACHE" "$SIDRA_BIN" build --emit-bc -o "$TMP_DIR/conc.bc") &
P3=$!
(cd "$APP" && SIDRA_CACHE_DIR="$CONC_CACHE" "$SIDRA_BIN" check >/dev/null) &
P4=$!
RC1=0; wait "$P1" || RC1=$?
RC2=0; wait "$P2" || RC2=$?
RC3=0; wait "$P3" || RC3=$?
RC4=0; wait "$P4" || RC4=$?
if [ "$RC1" -ne 0 ] || [ "$RC2" -ne 0 ] || [ "$RC3" -ne 0 ] || [ "$RC4" -ne 0 ]; then
    echo "FAIL [w2b2_concurrent_cache]: parallel exit codes rc1=$RC1 rc2=$RC2 rc3=$RC3 rc4=$RC4" >&2
    exit 1
fi
assert_eq "w2b2_concurrent_cache_run" "$EXPECTED_OUT" "$("$TMP_DIR/conc_nat$EXE_EXT")"
if [ ! -s "$TMP_DIR/conc.mjs" ] || [ ! -s "$TMP_DIR/conc.bc" ]; then
    echo "FAIL [w2b2_concurrent_cache_outputs]: missing concurrent js or bc artifacts" >&2
    exit 1
fi

# ------------------------------------------------------------------------------
# 4b. P1-1 & P1-C: Multi-CGU static archive demand-linking runs `extern init`
#     via C host referencing ONLY `--export entry` (zero runtime globals, no manual
#     __sidra_init) AND avoids collision with explicit `extern "__sdr_boot_ctors_anchor"`
# ------------------------------------------------------------------------------
CTOR_PROJ="$TMP_DIR/ctor_proj"
mkdir -p "$CTOR_PROJ/src"
cat > "$CTOR_PROJ/sidra.toml" << 'EOF'
name = "ctorcheck"
version = "0.0.1"
entry = "src/main.sdr"
EOF
cat > "$CTOR_PROJ/src/main.sdr" << 'EOF'
use other.f20
extern "mark_ready" def markReady(): Void
extern init(100) def initialize(): Void = markReady()
pub def entry(x: Int): Int = f20(x)
EOF
echo 'pub def f0(x: Int): Int = x' > "$CTOR_PROJ/src/other.sdr"
for i in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20; do
    prev=$((i - 1))
    echo "pub def f${i}(x: Int): Int = { let a = for (a = 0) { if (a < 1) continue(a + 1) else a }; f${prev}(x) + a }" >> "$CTOR_PROJ/src/other.sdr"
done
cat > "$CTOR_PROJ/host.c" << 'EOF'
#include <stdio.h>
#include <stdint.h>
static int ready = 0;
void mark_ready(void) { ready++; }
extern int64_t entry(int64_t, void *);
int main(void) { printf("%d %lld\n", ready, (long long)entry(22, NULL)); return 0; }
EOF

for mode in dev release; do
    CTOR_ARC="$TMP_DIR/ctor_${mode}.a"
    CTOR_BIN="$TMP_DIR/ctor_${mode}$EXE_EXT"
    CTOR_LOG="$(cd "$CTOR_PROJ" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" build --no-main --export entry --"$mode" --runtime "$SIDRA_RUNTIME" -o "$CTOR_ARC" 2>&1)"
    "$PYTHON" - "$CTOR_LOG" "$mode" << 'PYEOF'
import re, sys
log, mode = sys.argv[1:3]
m = re.search(r"cgu_total=(\d+)", log)
assert m and int(m.group(1)) > 1, f"ctor_{mode}: expected multi-CGU cgu_total>1, got:\n{log}"
PYEOF
    ${CC:-clang} "$CTOR_PROJ/host.c" "$CTOR_ARC" $CTOR_CC_EXTRA -o "$CTOR_BIN"
    assert_eq "w2b2_p1_1_archive_ctor_${mode}" "1 42" "$("$CTOR_BIN")"
done

# P1-C: Explicit user `extern "__sdr_boot_ctors_anchor"` export AND import must never collide with anchor
CTOR_COL_EXP="$TMP_DIR/ctor_col_exp"
cp -R "$CTOR_PROJ" "$CTOR_COL_EXP"
cat >> "$CTOR_COL_EXP/src/main.sdr" << 'EOF'
pub extern "__sdr_boot_ctors_anchor" def extraAnchor(x: Int): Int = x + 1
EOF
cat > "$CTOR_COL_EXP/host_col.c" << 'EOF'
#include <stdio.h>
#include <stdint.h>
static int ready = 0;
void mark_ready(void) { ready++; }
extern int64_t entry(int64_t, void *);
extern int64_t __sdr_boot_ctors_anchor(int64_t);
int main(void) { printf("%d %lld %lld\n", ready, (long long)entry(22, NULL), (long long)__sdr_boot_ctors_anchor(9)); return 0; }
EOF
for mode in dev release; do
    COL_ARC="$TMP_DIR/ctor_colexp_${mode}.a"
    COL_BIN="$TMP_DIR/ctor_colexp_${mode}$EXE_EXT"
    (cd "$CTOR_COL_EXP" && SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" build --no-main --export entry --"$mode" --runtime "$SIDRA_RUNTIME" -o "$COL_ARC")
    ${CC:-clang} "$CTOR_COL_EXP/host_col.c" "$COL_ARC" $CTOR_CC_EXTRA -o "$COL_BIN"
    assert_eq "w2b2_p1_c_anchor_export_collision_${mode}" "1 42 10" "$("$COL_BIN")"
done

CTOR_COL_IMP="$TMP_DIR/ctor_col_imp"
cp -R "$CTOR_PROJ" "$CTOR_COL_IMP"
cat > "$CTOR_COL_IMP/src/main.sdr" << 'EOF'
use other.f20
extern "__sdr_boot_ctors_anchor" def markReady(): Void
extern init(100) def initialize(): Void = markReady()
pub def entry(x: Int): Int = f20(x)
EOF
cat > "$CTOR_COL_IMP/host_imp.c" << 'EOF'
#include <stdio.h>
#include <stdint.h>
static int ready = 0;
void __sdr_boot_ctors_anchor(void) { ready++; }
extern int64_t entry(int64_t, void *);
int main(void) { printf("%d %lld\n", ready, (long long)entry(22, NULL)); return 0; }
EOF
(cd "$CTOR_COL_IMP" && SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" build --no-main --export entry --dev --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/ctor_colimp.a")
${CC:-clang} "$CTOR_COL_IMP/host_imp.c" "$TMP_DIR/ctor_colimp.a" $CTOR_CC_EXTRA -o "$TMP_DIR/ctor_colimp$EXE_EXT"
assert_eq "w2b2_p1_c_anchor_import_collision" "1 42" "$("$TMP_DIR/ctor_colimp$EXE_EXT")"

# ------------------------------------------------------------------------------
# 4c. P1-B: Output-to-cache inode independence (mutating user outputs in-place
#     never modifies any cached artifact in SIDRA_CACHE_DIR)
# ------------------------------------------------------------------------------
IND_CACHE="$TMP_DIR/ind_cache"
mkdir -p "$IND_CACHE"
(cd "$APP" && SIDRA_CACHE_DIR="$IND_CACHE" "$SIDRA_BIN" build --emit-bc --dev -o "$TMP_DIR/ind1.bc")
(cd "$APP" && SIDRA_CACHE_DIR="$IND_CACHE" "$SIDRA_BIN" build -c --dev -o "$TMP_DIR/ind1.o")
(cd "$APP" && SIDRA_CACHE_DIR="$IND_CACHE" "$SIDRA_BIN" build --no-main --dev --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/ind1.a")
"$PYTHON" - "$IND_CACHE" "$TMP_DIR/ind1.bc" "$TMP_DIR/ind1.o" "$TMP_DIR/ind1.a" << 'PYEOF'
import os, sys
cache_dir = sys.argv[1]
outs = sys.argv[2:]
cache_inodes = set()
for root, _, files in os.walk(cache_dir):
    for fn in files:
        st = os.stat(os.path.join(root, fn))
        cache_inodes.add((st.st_dev, st.st_ino))
for out in outs:
    st = os.stat(out)
    assert (st.st_dev, st.st_ino) not in cache_inodes, f"output '{out}' shares inode with cache!"
PYEOF
# Overwrite outputs in-place and confirm subsequent builds to fresh paths remain uncorrupted
printf 'corrupted-user-edit' > "$TMP_DIR/ind1.bc"
printf 'corrupted-user-edit' > "$TMP_DIR/ind1.o"
printf 'corrupted-user-edit' > "$TMP_DIR/ind1.a"
(cd "$APP" && SIDRA_CACHE_DIR="$IND_CACHE" "$SIDRA_BIN" build --emit-bc --dev -o "$TMP_DIR/ind2.bc")
(cd "$APP" && SIDRA_CACHE_DIR="$IND_CACHE" "$SIDRA_BIN" build --release --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/ind2_bin$EXE_EXT")
$BC_CLANG -Wno-override-module "$TMP_DIR/ind2.bc" "$SIDRA_RUNTIME" $CTOR_CC_EXTRA -o "$TMP_DIR/ind2_bc_bin$EXE_EXT"
assert_eq "w2b2_p1_b_indep_bin" "$EXPECTED_OUT" "$("$TMP_DIR/ind2_bin$EXE_EXT")"
assert_eq "w2b2_p1_b_indep_bc" "$EXPECTED_OUT" "$("$TMP_DIR/ind2_bc_bin$EXE_EXT")"

# ------------------------------------------------------------------------------
# 4d. P1-3: `--emit-bc` & `--emit-bc --single-cgu` emit true LLVM bitcode for any
#     `-o` name (no suffix, `.bc`, `.o`) in BOTH project and standalone modes
# ------------------------------------------------------------------------------
SINGLE_BC_PROJ="$TMP_DIR/single_bc_proj"
mkdir -p "$SINGLE_BC_PROJ/src"
cat > "$SINGLE_BC_PROJ/sidra.toml" << 'EOF'
name = "smallbc"
version = "0.1.0"
entry = "src/main.sdr"
EOF
echo 'def main(): Void = printLn("ok")' > "$SINGLE_BC_PROJ/src/main.sdr"

for mode in project standalone; do
    for suffix in none bc o; do
        sdir="$TMP_DIR/sbc_${mode}_${suffix}"
        mkdir -p "$sdir"
        sout="$sdir/test"
        if [ "$suffix" != "none" ]; then sout="${sout}.${suffix}"; fi
        if [ "$mode" = "project" ]; then
            (cd "$SINGLE_BC_PROJ" && SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" build --emit-bc --single-cgu -o "$sout")
        else
            (cd "$SINGLE_BC_PROJ" && SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" build --no-project --emit-bc --single-cgu -o "$sout" src/main.sdr)
        fi
        "$PYTHON" - "$sout" "$mode-$suffix" << 'PYEOF'
import os, sys
p, lbl = sys.argv[1:3]
assert os.path.isfile(p), f"{lbl}: expected output file at exact path '{p}'"
data = open(p, "rb").read(4)
assert data in (b"BC\xc0\xde", b"\xde\xc0\x17\x0b"), f"{lbl}: '{p}' is not LLVM bitcode (magic={data!r})"
PYEOF
    done
done
# Also verify project default `--emit-bc` without `-o` writes build/smallbc.bc as valid bitcode
(cd "$SINGLE_BC_PROJ" && SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" build --emit-bc)
$BC_CLANG -Wno-override-module "$SINGLE_BC_PROJ/build/smallbc.bc" "$SIDRA_RUNTIME" $CTOR_CC_EXTRA -o "$TMP_DIR/smallbc_run$EXE_EXT"
assert_eq "w2b2_p1_3_single_bc_run" "ok" "$("$TMP_DIR/smallbc_run$EXE_EXT")"
echo "PASS [w2b2_p1_3_single_cgu_bc]: project & standalone --emit-bc emit valid bitcode for test/test.bc/test.o/default"
PASS=$((PASS + 1))

# ------------------------------------------------------------------------------
# 4e. P1-4: Archive project cache verifies archive content hash (immune to
#     same-size, same-mtime archive swap across different `--export` sets)
# ------------------------------------------------------------------------------
ARC_SWAP="$TMP_DIR/arc_swap_proj"
mkdir -p "$ARC_SWAP/src"
cat > "$ARC_SWAP/sidra.toml" << 'EOF'
name = "archive_swap"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$ARC_SWAP/src/main.sdr" << 'EOF'
pub def red(x: Int): Int = x + 1
pub def blu(x: Int): Int = x + 2
EOF
(cd "$ARC_SWAP" && SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" build --dev --no-main --export red --runtime "$SIDRA_RUNTIME" -o "$ARC_SWAP/lib.a")
cp -p "$ARC_SWAP/lib.a" "$ARC_SWAP/red.a"
(cd "$ARC_SWAP" && SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" build --dev --no-main --export blu --runtime "$SIDRA_RUNTIME" -o "$ARC_SWAP/lib.a")
# Force lib.a (currently `blu`) to have the exact same mtime as `red.a`
"$PYTHON" - "$ARC_SWAP/red.a" "$ARC_SWAP/lib.a" << 'PYEOF'
import os, sys
a, b = sys.argv[1:3]
sa = os.stat(a)
os.utime(b, ns=(sa.st_atime_ns, sa.st_mtime_ns))
assert os.stat(a).st_mtime_ns == os.stat(b).st_mtime_ns
assert open(a, "rb").read() != open(b, "rb").read()
PYEOF
# Requesting `--export red` MUST detect content mismatch (no project_hit=1) and rebuild `red`,
# then a clean repeat MUST hit project_hit=1!
LOG_SWAP_REBUILD="$(cd "$ARC_SWAP" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" build --dev --no-main --export red --runtime "$SIDRA_RUNTIME" -o "$ARC_SWAP/lib.a" 2>&1)"
LOG_SWAP_WARM="$(cd "$ARC_SWAP" && SIDRA_CACHE_DIR="$CACHE" SIDRA_CACHE_STATS=1 "$SIDRA_BIN" build --dev --no-main --export red --runtime "$SIDRA_RUNTIME" -o "$ARC_SWAP/lib.a" 2>&1)"
if printf '%s\n' "$LOG_SWAP_REBUILD" | grep -q 'project_hit=1'; then
    echo "FAIL [w2b2_p1_4_no_false_hit]: unexpectedly hit project_hit=1 after content swap:\n$LOG_SWAP_REBUILD" >&2
    exit 1
fi
if ! printf '%s\n' "$LOG_SWAP_WARM" | grep -q 'project_hit=1'; then
    echo "FAIL [w2b2_p1_4_warm_hit]: expected project_hit=1 on repeat after rebuild:\n$LOG_SWAP_WARM" >&2
    exit 1
fi
cat > "$ARC_SWAP/check_red.c" << 'EOF'
#include <stdio.h>
#include <stdint.h>
extern int64_t red(int64_t, void *);
int main(void) { printf("%lld\n", (long long)red(40, NULL)); return 0; }
EOF
${CC:-clang} "$ARC_SWAP/check_red.c" "$ARC_SWAP/lib.a" $CTOR_CC_EXTRA -o "$ARC_SWAP/check_red$EXE_EXT"
assert_eq "w2b2_p1_4_archive_swap_run" "41" "$("$ARC_SWAP/check_red$EXE_EXT")"
if [ "${IS_WIN:-0}" = "0" ]; then
    ARC_SYMS="$(nm "$ARC_SWAP/lib.a" 2>/dev/null | awk '{s=$NF; sub(/^_/, "", s); print s}')"
    if ! printf '%s\n' "$ARC_SYMS" | grep -q '^red$'; then
        echo "FAIL [w2b2_p1_4_archive_swap]: expected 'red' export after same-mtime swap, got stale archive" >&2
        exit 1
    fi
    if printf '%s\n' "$ARC_SYMS" | grep -q '^blu$'; then
        echo "FAIL [w2b2_p1_4_archive_swap]: stale 'blu' export leaked after requesting 'red'" >&2
        exit 1
    fi
fi
echo "PASS [w2b2_p1_4_archive_content_hash]: archive cache detects same-size same-mtime content swap cleanly"
PASS=$((PASS + 1))

# ------------------------------------------------------------------------------
# 5. Declaration/field order independence & long-symbol compression (`__sdr_fh_`)
# ------------------------------------------------------------------------------
ORD_A="$TMP_DIR/ord_a.sdr"
ORD_B="$TMP_DIR/ord_b.sdr"
cat > "$ORD_A" << 'EOF'
use std.str.intToStr
data Rec { first: Int, second: Int }
data Box a { Boxed(a) }
concept Val a { def valOf(x: a): Int }
instance Val Int { def valOf(x: Int): Int = x }
instance Val Rec { def valOf(x: Rec): Int = x.first * 10 + x.second }
def deepPoly(b: Box (Box (Box (Box (Box (Box (Box (Box Rec)))))))): Int = match b {
    Boxed(Boxed(Boxed(Boxed(Boxed(Boxed(Boxed(Boxed(r)))))))) -> valOf(r)
}
def main(): Void = printLn("ORD:" + intToStr(deepPoly(Boxed(Boxed(Boxed(Boxed(Boxed(Boxed(Boxed(Boxed(Rec { first: 4, second: 2 })))))))))))
EOF
cat > "$ORD_B" << 'EOF'
use std.str.intToStr
data Rec { second: Int, first: Int }
data Box a { Boxed(a) }
concept Val a { def valOf(x: a): Int }
instance Val Rec { def valOf(x: Rec): Int = x.first * 10 + x.second }
instance Val Int { def valOf(x: Int): Int = x }
def deepPoly(b: Box (Box (Box (Box (Box (Box (Box (Box Rec)))))))): Int = match b {
    Boxed(Boxed(Boxed(Boxed(Boxed(Boxed(Boxed(Boxed(r)))))))) -> valOf(r)
}
def main(): Void = printLn("ORD:" + intToStr(deepPoly(Boxed(Boxed(Boxed(Boxed(Boxed(Boxed(Boxed(Boxed(Rec { first: 4, second: 2 })))))))))))
EOF
SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" "$ORD_A" -o "$TMP_DIR/ord_a$EXE_EXT"
SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" "$ORD_B" -o "$TMP_DIR/ord_b$EXE_EXT"
assert_eq "w2b2_order_indep_a" "ORD:42" "$("$TMP_DIR/ord_a$EXE_EXT")"
assert_eq "w2b2_order_indep_b" "ORD:42" "$("$TMP_DIR/ord_b$EXE_EXT")"

# Verify long monomorphized symbol (>80 chars) uses compact `__sdr_fh_` namespace cleanly
LONG_SYM="$TMP_DIR/long_sym.sdr"
cat > "$LONG_SYM" << 'EOF'
use std.str.intToStr
data VeryLongWrapperNameAlpha a { WrapA(a) }
data VeryLongWrapperNameBeta a { WrapB(a) }
def echoPoly(x: a, n: Int): a = {
    for (i = 0, cur = x) { if (i < n) continue(i + 1, cur) else cur }
}
def main(): Void = {
    let v = WrapA(WrapB(WrapA(WrapB(WrapA(WrapB(99))))));
    match echoPoly(v, 2) {
        WrapA(WrapB(WrapA(WrapB(WrapA(WrapB(n)))))) -> printLn("LONG:" + intToStr(n))
    }
}
EOF
SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" --dev -e "$LONG_SYM" -o "$TMP_DIR/long_sym.ll"
SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" "$LONG_SYM" -o "$TMP_DIR/long_sym$EXE_EXT"
assert_eq "w2b2_long_sym_run" "LONG:99" "$("$TMP_DIR/long_sym$EXE_EXT")"
if ! grep -q '@__sdr_fh_' "$TMP_DIR/long_sym.ll"; then
    echo "FAIL [w2b2_long_sym_hash]: expected compressed @__sdr_fh_ symbol in IR" >&2
    exit 1
fi
echo "PASS [w2b2_long_sym_hash]: >80-char monomorphized symbol compressed to @__sdr_fh_* and runs cleanly"
PASS=$((PASS + 1))

echo "All $PASS Wave 2B-2 cross-target cache & parallel .bc tests passed!"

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
    let acc = cell 0;
    let j = cell 0;
    while (@j < 3) {
        let cur = @j;
        acc <- @acc + score(makeVec(k + cur + $((i + 1)), k + cur + $((i + 2))));
        j <- cur + 1
    };
    @acc
}

pub def stepB_${i}(k: Int): Int = {
    let acc = cell 0;
    let j = cell 0;
    while (@j < 3) {
        let cur = @j;
        acc <- @acc + write(k + cur + ${i}) + strlen(cur + ${i} + 1);
        j <- cur + 1
    };
    @acc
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
    assert ph >= 2 and pm == 0, f"{label}: expected build_pkg_hit>=2 & miss==0, got hit={ph} miss={pm}\n{txt}"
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
assert int(m_chk.group(1)) >= 2 and int(m_chk.group(2)) == 0, f"check: expected meta_pkg_hit>=2 & miss==0, got:\n{log_chk}"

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
assert m and int(m.group(1)) >= 2 and int(m.group(2)) == 0, f"ios cold expected frontend hit:\n{l1}"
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
# 3. Parallel .bc & .o byte-for-byte equivalence (SIDRA_JOBS=1 vs SIDRA_JOBS=4)
# ------------------------------------------------------------------------------
BC_CACHE_1="$TMP_DIR/bc_cache_j1"
BC_CACHE_4="$TMP_DIR/bc_cache_j4"
BC_DIR_1="$TMP_DIR/bc_out_j1"
BC_DIR_4="$TMP_DIR/bc_out_j4"
mkdir -p "$BC_CACHE_1" "$BC_CACHE_4"

(cd "$APP" && SIDRA_JOBS=1 SIDRA_CACHE_DIR="$BC_CACHE_1" "$SIDRA_BIN" build --emit-bc -o "$BC_DIR_1")
(cd "$APP" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$BC_CACHE_4" "$SIDRA_BIN" build --emit-bc -o "$BC_DIR_4")
# Also verify single-module -c -o *.bc and --emit-bc -o *.bc
(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" build -c -o "$TMP_DIR/single_c.bc")
(cd "$APP" && SIDRA_CACHE_DIR="$CACHE" "$SIDRA_BIN" build --emit-bc -o "$TMP_DIR/single_eb.bc")

"$PYTHON" - "$BC_DIR_1" "$BC_DIR_4" "$TMP_DIR/single_c.bc" "$TMP_DIR/single_eb.bc" "$TMP_DIR/kernel_fs.bc" << 'PYEOF'
import glob, hashlib, os, sys

d1, d4, sc, seb, kfs = sys.argv[1:6]
f1 = sorted(os.path.basename(p) for p in glob.glob(os.path.join(d1, "*.bc")))
f4 = sorted(os.path.basename(p) for p in glob.glob(os.path.join(d4, "*.bc")))
assert len(f1) > 1, f"expected multi-CGU .bc files (>1), got {f1}"
assert f1 == f4, f"J=1 vs J=4 .bc file list mismatch: {f1} != {f4}"

def is_llvm_bitcode(data):
    # Raw LLVM bitcode magic ('BC\xc0\xde') or Darwin bitcode wrapper (0x0b17c0de LE)
    return data[:4] in (b"BC\xc0\xde", b"\xde\xc0\x17\x0b")

for fn in f1:
    b1 = open(os.path.join(d1, fn), "rb").read()
    b4 = open(os.path.join(d4, fn), "rb").read()
    assert is_llvm_bitcode(b1), f"{fn}: invalid bitcode magic {b1[:4]!r}"
    assert b1 == b4, f"{fn}: J=1 ({hashlib.sha256(b1).hexdigest()[:16]}) != J=4 ({hashlib.sha256(b4).hexdigest()[:16]})"

b_sc = open(sc, "rb").read()
b_seb = open(seb, "rb").read()
b_kfs = open(kfs, "rb").read()
assert is_llvm_bitcode(b_sc) and is_llvm_bitcode(b_seb) and is_llvm_bitcode(b_kfs), "single .bc magic mismatch"
assert b_sc == b_seb, f"-c -o single.bc != --emit-bc -o single.bc"
PYEOF

# Verify clang actually compiles emitted .bc files back into valid object code!
FIRST_BC="$(ls "$BC_DIR_4"/*.bc | head -n 1)"
if command -v clang >/dev/null 2>&1; then
    clang -Wno-override-module -c "$FIRST_BC" -o "$TMP_DIR/from_bc.o"
else
    ${CC:-clang} -Wno-override-module -c "$FIRST_BC" -o "$TMP_DIR/from_bc.o"
fi
echo "PASS [w2b2_parallel_bc_determinism]: SIDRA_JOBS=1 vs SIDRA_JOBS=4 multi-CGU .bc byte-identical & clang-valid"
PASS=$((PASS + 1))

# Also verify SIDRA_JOBS=1 vs SIDRA_JOBS=4 native executable parity
BIN_J1="$TMP_DIR/w2b2_j1$EXE_EXT"
BIN_J4="$TMP_DIR/w2b2_j4$EXE_EXT"
(cd "$APP" && SIDRA_JOBS=1 SIDRA_CACHE_DIR="$TMP_DIR/oj1" "$SIDRA_BIN" build --release --runtime "$SIDRA_RUNTIME" -o "$BIN_J1")
(cd "$APP" && SIDRA_JOBS=4 SIDRA_CACHE_DIR="$TMP_DIR/oj4" "$SIDRA_BIN" build --release --runtime "$SIDRA_RUNTIME" -o "$BIN_J4")
assert_eq "w2b2_jobs1_vs_jobs4_run" "$("$BIN_J1")" "$("$BIN_J4")"

# ------------------------------------------------------------------------------
# 4. Concurrent multi-process shared-cache safety (4 parallel procs on cold cache)
# ------------------------------------------------------------------------------
CONC_CACHE="$TMP_DIR/conc_cache"
mkdir -p "$CONC_CACHE"
(cd "$APP" && SIDRA_CACHE_DIR="$CONC_CACHE" "$SIDRA_BIN" build --release --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/conc_nat$EXE_EXT") &
P1=$!
(cd "$APP" && SIDRA_CACHE_DIR="$CONC_CACHE" "$SIDRA_BIN" build --target js -o "$TMP_DIR/conc.mjs") &
P2=$!
(cd "$APP" && SIDRA_CACHE_DIR="$CONC_CACHE" "$SIDRA_BIN" build --emit-bc -o "$TMP_DIR/conc_bc") &
P3=$!
(cd "$APP" && SIDRA_CACHE_DIR="$CONC_CACHE" "$SIDRA_BIN" check >/dev/null) &
P4=$!
wait "$P1" && wait "$P2" && wait "$P3" && wait "$P4"
assert_eq "w2b2_concurrent_cache_run" "$EXPECTED_OUT" "$("$TMP_DIR/conc_nat$EXE_EXT")"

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
    let i = cell 0;
    let cur = cell x;
    while (@i < n) {
        cur <- @cur;
        i <- @i + 1
    };
    @cur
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

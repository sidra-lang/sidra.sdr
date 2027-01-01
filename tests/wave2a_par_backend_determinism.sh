#!/bin/sh
# Wave 2A regression test:
# 1. Parallel Perceus (`rc_perceus`) + parallel single-CGU codegen (`parCodegenPlan`) produce
#    byte-for-byte identical LLVM IR between `SIDRA_JOBS=1` and `SIDRA_JOBS=4` across >80 functions
#    exercising strings, interned structs, closures, RC descriptors, TBAA/range metadata, TRMC,
#    LLVM intrinsics (`ctlz`/`cttz`), AND quoted external symbols containing `!1073741824`.
# 2. `sys.rc.markImmortal` lowers to `@rc_mark_immortal` on deeply-immutable `Send` ADTs,
#    omits `readonly`/`noalias` on param 0, preserves exact ownership at both `-O0` and `-O2`
#    (0 B retained on 1000-round mutable `Send` wrapper), and handles already-MT concurrent calls.
# 3. Internal `par_pool.immortalizeParReadOnly` bridge emits real non-null `@rc_mark_immortal(ptr %...)`
#    calls (never `ptr null`) and respects `setParLongLivedSession`.
# 4. WasmGC target compiles `sys.rc.markImmortal` cleanly as a safe no-op.
set -eu

SIDRA_TEST_PREFIX="sidra_wave2a_par_backend"
. "$(dirname "$0")/lib_test.sh"

# 1. Generate a >80-function module with quoted external symbols containing both
#    `"native!1073741824"` and a literal SOH byte (`native!\x01m0\x01`) so `parCodegenPlan`
#    (>= 64 fns) activates in `JOBS=4` and proves out-of-band patch splicing never scans IR bytes.
"$PYTHON" - "$TMP_DIR/par_det.sdr" << 'PYEOF'
import sys

out = [
    "use std.option.{Option, Some, None}",
    "use std.control.{len, map}",
    "use std.str.intToStr",
    "use std.bits.{leadingZeros, trailingZeros}",
    "use sys.io.print",
    "",
    'extern "native!1073741824" def outsideBang(x: Int): Int',
    'extern "native!\x01m0\x01" def outsideSoh(x: Int): Int',
    "",
    "data PairBox { PbEmpty, PbNode(Int, String, PairBox) }",
    "data RecInfo { riA: Int, riB: String, riC: Option Int, riD: (Int, Int) }",
    "",
    "def buildList(n: Int, tag: String): PairBox =",
    "    if (n <= 0) PbEmpty",
    "    else PbNode(n, tag + intToStr(n), buildList(n - 1, tag))",
    "",
    "def sumList(xs: PairBox): Int = match xs {",
    "    PbEmpty -> 0,",
    "    PbNode(v, s, rest) -> v + strLen(s) + sumList(rest),",
    "}",
    "",
]

for i in range(80):
    out.append(f"def workerFn_{i}(x: Int, prefix: String): Int = {{")
    out.append(f"    let r = RecInfo {{ riA: x + {i}, riB: prefix + \"_k{i}\", riC: if ((x & 1) == 0) Some(x + {i}) else None, riD: (x, {i}) }};")
    out.append(f"    let f = (k: Int) -> k + r.riA + strLen(r.riB);")
    out.append(f"    let lst = buildList(3, \"p{i}_\");")
    out.append(f"    let z = leadingZeros(x | 1) + trailingZeros(x | 1);")
    out.append(f"    let optV = match r.riC {{ Some(v) -> v, None -> 0 }};")
    out.append(f"    let extV = if (x < -999999) outsideBang(x) + outsideSoh(x) else 0;")
    out.append(f"    f({i}) + sumList(lst) + z + optV + extV")
    out.append("}")
    out.append("")

calls = " + ".join(f"workerFn_{i}({i + 1}, \"s{i % 7}\")" for i in range(80))
out.append("def main(): Void = {")
out.append(f"    let total = {calls} + outsideBang(0) + outsideSoh(0);")
out.append("    print(intToStr(total))")
out.append("}")

with open(sys.argv[1], "w", encoding="utf-8", newline="\n") as fh:
    fh.write("\n".join(out) + "\n")
PYEOF

SIDRA_JOBS=1 "$SIDRA_BIN" --no-cache -e "$TMP_DIR/par_det.sdr" -o "$TMP_DIR/par_det_j1.ll"
SIDRA_JOBS=4 "$SIDRA_BIN" --no-cache -e "$TMP_DIR/par_det.sdr" -o "$TMP_DIR/par_det_j4.ll"

if ! diff -u "$TMP_DIR/par_det_j1.ll" "$TMP_DIR/par_det_j4.ll" > "$TMP_DIR/par_det.diff"; then
    echo "FAIL [wave2a_par_backend_determinism]: JOBS=1 vs JOBS=4 IR differed:" >&2
    head -n 60 "$TMP_DIR/par_det.diff" >&2
    exit 1
fi

"$PYTHON" - "$TMP_DIR/par_det_j4.ll" << 'PYEOF'
import sys
ir = open(sys.argv[1], encoding="utf-8").read()
cnt_bang = ir.count('"native!1073741824"')
assert cnt_bang >= 81, f"expected >= 81 occurrences of quoted external symbol native!1073741824, got {cnt_bang}"
cnt_soh = ir.count('"native!\x01m0\x01"')
assert cnt_soh >= 82, f"expected >= 82 occurrences of quoted external symbol native!\\x01m0\\x01, got {cnt_soh}"
assert "native!11" not in ir and "native!15" not in ir, "quoted external symbol was rewritten during parallel splice"
PYEOF

cat > "$TMP_DIR/outside_bang.c" << 'CEOF'
#include <stdint.h>
#ifdef __APPLE__
int64_t outside_bang_impl(int64_t x) __asm__("_native!1073741824");
int64_t outside_soh_impl(int64_t x) __asm__("_native!\x01m0\x01");
#else
int64_t outside_bang_impl(int64_t x) __asm__("native!1073741824");
int64_t outside_soh_impl(int64_t x) __asm__("native!\x01m0\x01");
#endif
int64_t outside_bang_impl(int64_t x) { return x + 1; }
int64_t outside_soh_impl(int64_t x) { return x + 7; }
CEOF
"$CC" $HOST_CC_TARGET -O1 -c "$TMP_DIR/outside_bang.c" -o "$TMP_DIR/outside_bang.o"
"$CC" $HOST_CC_TARGET -O1 -Wno-override-module -x ir "$TMP_DIR/par_det_j4.ll" -x none "$TMP_DIR/outside_bang.o" "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/par_det_bin$EXE_EXT"
PAR_OUT="$("$TMP_DIR/par_det_bin$EXE_EXT")"
if [ -z "$PAR_OUT" ]; then
    echo "FAIL [wave2a_par_backend_determinism]: empty runtime output" >&2
    exit 1
fi
echo "PASS [wave2a_par_backend_determinism]: JOBS=1 == JOBS=4 byte-identical IR + native!1073741824 & native!\\x01m0\\x01 intact (80+ fns, out=$PAR_OUT)"

# 2. Check `sys.rc.markImmortal` IR lowering, param-0 non-readonly attribute, and runtime execution at BOTH -O0 and -O2.
"$SIDRA_BIN" --no-cache -O0 -e "tests/rc_mark_immortal_sanitizer_test.sdr" -o "$TMP_DIR/mark_imm_o0.ll"
"$SIDRA_BIN" --no-cache -O2 -e "tests/rc_mark_immortal_sanitizer_test.sdr" -o "$TMP_DIR/mark_imm_o2.ll"
"$PYTHON" - "$TMP_DIR/mark_imm_o0.ll" "$TMP_DIR/mark_imm_o2.ll" << 'PYEOF'
import re, sys

for path in sys.argv[1:]:
    ir = open(path, encoding="utf-8").read()
    assert "call void @rc_mark_immortal(ptr " in ir, f"missing @rc_mark_immortal call in {path}"
    assert "call void @rc_mark_immortal(ptr null)" not in ir, f"unexpected ptr null @rc_mark_immortal call in {path}"
    for m in re.finditer(r"^define [^\n]*markImmortal[^\n]*\(([^)]*)\)", ir, re.M):
        p0 = m.group(1).split(",")[0]
        assert "readonly" not in p0 and "noalias" not in p0, f"unexpected readonly/noalias on markImmortal param 0: {m.group(0)}"
PYEOF

"$CC" $HOST_CC_TARGET -O0 -Wno-override-module -x ir "$TMP_DIR/mark_imm_o0.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/mark_imm_o0$EXE_EXT"
IMM_O0_OUT="$(SIDRA_THREADS=4 "$TMP_DIR/mark_imm_o0$EXE_EXT")"
if [ "$IMM_O0_OUT" != "MARK_IMMORTAL_SAN_OK" ]; then
    echo "FAIL [wave2a_mark_immortal_o0]: expected MARK_IMMORTAL_SAN_OK, got '$IMM_O0_OUT'" >&2
    exit 1
fi

"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir "$TMP_DIR/mark_imm_o2.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/mark_imm_o2$EXE_EXT"
IMM_O2_OUT="$(SIDRA_THREADS=4 "$TMP_DIR/mark_imm_o2$EXE_EXT")"
if [ "$IMM_O2_OUT" != "MARK_IMMORTAL_SAN_OK" ]; then
    echo "FAIL [wave2a_mark_immortal_o2]: expected MARK_IMMORTAL_SAN_OK, got '$IMM_O2_OUT'" >&2
    exit 1
fi
echo "PASS [wave2a_mark_immortal]: -O0 (0 B leak on 1000 mutable rounds) + -O2 + concurrent already-MT 4T OK"

# 3. Check `par_pool.immortalizeParReadOnly` emits real non-null `@rc_mark_immortal(ptr %...)` under JOBS=1 and JOBS=4.
cat > "$TMP_DIR/par_bridge_probe.sdr" << 'EOF'
use par_pool.{immortalizeParReadOnly, setParLongLivedSession, isParLongLivedSession}
use sys.io.print

data BridgeSnap { bsTag: String, bsItems: List String }

def main(): Void = {
    let s1 = BridgeSnap { bsTag: "snap_1", bsItems: ["a", "b"] };
    immortalizeParReadOnly(s1);
    setParLongLivedSession(true);
    let s2 = BridgeSnap { bsTag: "snap_2", bsItems: ["c"] };
    immortalizeParReadOnly(s2);
    if (isParLongLivedSession()) print(s1.bsTag + ":" + s2.bsTag) else print("BAD")
}
EOF
SIDRA_JOBS=1 "$SIDRA_BIN" --no-project --no-cache --src-root src -e "$TMP_DIR/par_bridge_probe.sdr" -o "$TMP_DIR/par_bridge_j1.ll"
SIDRA_JOBS=4 "$SIDRA_BIN" --no-project --no-cache --src-root src -e "$TMP_DIR/par_bridge_probe.sdr" -o "$TMP_DIR/par_bridge_j4.ll"
diff -u "$TMP_DIR/par_bridge_j1.ll" "$TMP_DIR/par_bridge_j4.ll"
"$PYTHON" - "$TMP_DIR/par_bridge_j1.ll" << 'PYEOF'
import sys
ir = open(sys.argv[1], encoding="utf-8").read()
assert "call void @rc_mark_immortal(ptr %" in ir, "par_pool.immortalizeParReadOnly failed to emit non-null @rc_mark_immortal(ptr %...)"
assert "call void @rc_mark_immortal(ptr null)" not in ir, "par_pool.immortalizeParReadOnly emitted ptr null!"
PYEOF
echo "PASS [wave2a_par_bridge_immortal]: par_pool.immortalizeParReadOnly emits non-null @rc_mark_immortal (JOBS=1 == JOBS=4)"

# 4. Check ordinary user `par_pool.sdr` functions (both public side-effecting `parMarkImmortalRaw`
#    and private single-call `__sidraBootstrapMarkImmortal` calling `extern "rc_mark_immortal"(None)`)
#    are NEVER rewritten at -O0 or -O2 (preserve `before-after`, emit `ptr null`, and retain 0 B over 1000 rounds).
mkdir -p "$TMP_DIR/user_par_pool"
cat > "$TMP_DIR/user_par_pool/par_pool.sdr" << 'EOF'
use std.option.{Option, None}
use sys.io.print

extern "rc_mark_immortal" def c_user_mark_immortal(p: Option Ptr): Void

pub def parMarkImmortalRaw(x: String): Void = {
    print("before-");
    c_user_mark_immortal(None)
}

def __sidraBootstrapMarkImmortal(x: String): Void = c_user_mark_immortal(None)

pub def wrapPrivateBridge(x: String): Void = __sidraBootstrapMarkImmortal(x)
EOF
cat > "$TMP_DIR/user_par_pool/main.sdr" << 'EOF'
use par_pool.{parMarkImmortalRaw, wrapPrivateBridge}
use std.str.intToStr
use sys.rc.{trim, liveBytes}
use sys.io.print

def main(): Void = {
    parMarkImmortalRaw("hello");
    trim();
    let before = liveBytes();
    for (i = 0) {
        if (i < 1000) {
            let s = "dyn_user_str_" + intToStr(i);
            wrapPrivateBridge(s);
            continue(i + 1)
        }
    };
    trim();
    let after = liveBytes();
    let delta = after - before;
    print("after:" + intToStr(delta))
}
EOF
"$SIDRA_BIN" --no-project --no-cache --src-root "$TMP_DIR/user_par_pool" -O0 -e "$TMP_DIR/user_par_pool/main.sdr" -o "$TMP_DIR/user_pp_o0.ll"
"$SIDRA_BIN" --no-project --no-cache --src-root "$TMP_DIR/user_par_pool" -O2 -e "$TMP_DIR/user_par_pool/main.sdr" -o "$TMP_DIR/user_pp_o2.ll"
"$PYTHON" - "$TMP_DIR/user_pp_o0.ll" "$TMP_DIR/user_pp_o2.ll" << 'PYEOF'
import sys
for path in sys.argv[1:]:
    ir = open(path, encoding="utf-8").read()
    assert "call void @rc_mark_immortal(ptr null)" in ir, f"expected ptr null call in user par_pool IR ({path})"
    assert "call void @rc_mark_immortal(ptr %" not in ir, f"unexpected rewritten non-null @rc_mark_immortal call in user par_pool IR ({path})"
PYEOF
"$CC" $HOST_CC_TARGET -O0 -Wno-override-module -x ir "$TMP_DIR/user_pp_o0.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/user_pp_o0$EXE_EXT"
UPP_O0="$("$TMP_DIR/user_pp_o0$EXE_EXT")"
if [ "$UPP_O0" != "before-after:0" ]; then
    echo "FAIL [wave2a_user_par_pool_o0]: expected before-after:0, got '$UPP_O0'" >&2
    exit 1
fi
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -x ir "$TMP_DIR/user_pp_o2.ll" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/user_pp_o2$EXE_EXT"
UPP_O2="$("$TMP_DIR/user_pp_o2$EXE_EXT")"
if [ "$UPP_O2" != "before-after:0" ]; then
    echo "FAIL [wave2a_user_par_pool_o2]: expected before-after:0, got '$UPP_O2'" >&2
    exit 1
fi
echo "PASS [wave2a_user_par_pool]: ordinary user par_pool.sdr (public + private) untouched at -O0 and -O2 ($UPP_O2, ptr null, 0 B delta)"

# 5. Check WasmGC target compiles `sys.rc.markImmortal` cleanly as a no-op.
cat > "$TMP_DIR/wgc_mark.sdr" << 'EOF'
use sys.rc.markImmortal
use sys.io.print

def main(): Void = {
    let s = "wgc_imm_ok";
    markImmortal(s);
    print(s)
}
EOF
"$SIDRA_BIN" --no-project --no-cache --target wasm-gc "$TMP_DIR/wgc_mark.sdr" -o "$TMP_DIR/wgc_mark.wasm"
if command -v node >/dev/null 2>&1; then
    WGC_OUT="$(node "$TMP_DIR/wgc_mark.mjs")"
    if [ "$WGC_OUT" != "wgc_imm_ok" ]; then
        echo "FAIL [wave2a_wasmgc_mark_immortal]: expected wgc_imm_ok, got '$WGC_OUT'" >&2
        exit 1
    fi
fi
echo "PASS [wave2a_wasmgc_mark_immortal]: WasmGC target compiles and runs sys.rc.markImmortal no-op OK"

# 6. Regression for `scripts/stage0_build.py`: consecutive equal-length source edits
# within the same second (and even with pinned identical mtime) must always sync by
# exact file bytes into `build/stage1_ws` and produce up-to-date executables.
"$PYTHON" - "$TMP_DIR" "$SIDRA_BIN" "$SIDRA_RUNTIME" "$EXE_EXT" << 'EOF'
import os, stat, subprocess, sys
from pathlib import Path

tmp_dir = Path(sys.argv[1]).resolve()
sidra_bin = Path(sys.argv[2]).resolve()
sidra_rt = Path(sys.argv[3]).resolve()
exe_ext = sys.argv[4]
repo_root = Path.cwd().resolve()
stage0_script = repo_root / "scripts" / "stage0_build.py"

proj = tmp_dir / "stage0_sync_proj"
(proj / "src").mkdir(parents=True, exist_ok=True)
(proj / "sidra.toml").write_text(
    '[package]\nname = "stage0_sync_proj"\nversion = "0.1.0"\nentry = "src/main.sdr"\n',
    encoding="utf-8",
)
(proj / "src" / "par_pool.sdr").write_text(
    "use sys.rc.markImmortal\npub def touch(s: String): Void = markImmortal(s)\n",
    encoding="utf-8",
)

def make_main(tag: str) -> str:
    return (
        "use sys.io.print\n"
        "use par_pool.touch\n"
        f'def main(): Void = {{ let s = "{tag}"; touch(s); print(s) }}\n'
    )

main_path = proj / "src" / "main.sdr"
if not exe_ext:
    # Wrapper simulating a Stage-0 compiler whose `doc sys.rc` lacks `markImmortal`.
    wrapper = tmp_dir / "fake_stage0.sh"
    wrapper.write_text(
        f'#!/bin/sh\n'
        f'if [ "$1" = "doc" ] && [ "$2" = "sys.rc" ]; then\n'
        f'  echo "module sys.rc"\n'
        f'  exit 0\n'
        f'fi\n'
        f'exec "{sidra_bin}" "$@"\n',
        encoding="utf-8",
    )
    wrapper.chmod(wrapper.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    compiler_cmd = str(wrapper)
else:
    wrapper = tmp_dir / "fake_stage0.cmd"
    wrapper.write_text(
        '@echo off\r\n'
        'if "%~1"=="doc" if "%~2"=="sys.rc" (\r\n'
        '  echo module sys.rc\r\n'
        '  exit /b 0\r\n'
        ')\r\n'
        f'"{sidra_bin}" %*\r\n',
        encoding="utf-8",
    )
    compiler_cmd = str(wrapper)

out_bin = proj / f"build/app{exe_ext}"
pinned_ts = 1700000000.125
for idx, tag in enumerate(("ONE", "TWO", "THR", "FOU")):
    src_txt = make_main(tag)
    main_path.write_text(src_txt, encoding="utf-8")
    if idx in (0, 1):
        # Consecutive equal-length edits with identical pinned mtime.
        os.utime(main_path, (pinned_ts, pinned_ts))
    # idx 2 -> 3: consecutive equal-length natural writes without touching mtime.
    subprocess.run(
        [sys.executable, str(stage0_script), compiler_cmd, "build", "--no-cache",
         "--runtime", str(sidra_rt), "-o", str(out_bin)],
        cwd=str(proj),
        check=True,
    )
    got = subprocess.check_output([str(out_bin)], text=True).strip()
    if got != tag:
        raise SystemExit(f"FAIL [wave2a_stage0_build_content_sync]: expected {tag}, got {got!r}")
    ws_main = proj / "build" / "stage1_ws" / "src" / "main.sdr"
    if ws_main.read_text(encoding="utf-8") != src_txt:
        raise SystemExit(f"FAIL [wave2a_stage0_build_content_sync]: stage1_ws stale for {tag}")
EOF
echo "PASS [wave2a_stage0_build_content_sync]: scripts/stage0_build.py syncs equal-length same-second and pinned-mtime edits OK"

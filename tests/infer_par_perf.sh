#!/bin/sh
# Regression & determinism tests for Wave 1-B Pass 6 parallel global-val resolution,
# seed cap enrichment, and fwdCap dependency-free wave scheduling.
set -eu

SIDRA_TEST_PREFIX="sidra_infer_par_perf"
. "$(dirname "$0")/lib_test.sh"

if [ "${SIDRA_SKIP_VERIFY:-0}" != "1" ] && command -v z3 >/dev/null 2>&1; then
    RUN_VERIFY=1
else
    RUN_VERIFY=0
fi

"$PYTHON" - "$ABS_SIDRA_BIN" "$TMP_DIR" "$EXE_EXT" "$SIDRA_RUNTIME" "$RUN_VERIFY" <<'PYEOF'
import os
import re
import subprocess
import sys

SIDRA_BIN = sys.argv[1]
TMP_DIR = sys.argv[2]
EXE_EXT = sys.argv[3]
SIDRA_RUNTIME = sys.argv[4]
RUN_VERIFY = sys.argv[5] == "1"


def run_sidra(args, cwd, cache_dir, extra_env=None):
    env = dict(os.environ)
    env["HOME"] = os.path.join(TMP_DIR, "home")
    env["SIDRA_HOME"] = env["HOME"]
    env["SIDRA_CACHE_DIR"] = cache_dir
    env["SIDRA_NO_COLOR"] = "1"
    os.makedirs(env["HOME"], exist_ok=True)
    os.makedirs(cache_dir, exist_ok=True)
    if extra_env:
        env.update(extra_env)
    return subprocess.run([SIDRA_BIN] + args, cwd=cwd, env=env, text=True, capture_output=True)


def write_file(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


# ---------------------------------------------------------------------------
# 1. Mode-ADT global `val`s (leaf + constructor-dependent + closure-capturing
#    context global), Pass 6 `need_seq=0`, zero mode-var slot collision,
#    fwdCap parallel + small-wave short-circuit, and JOBS=1 vs JOBS=4 IR parity.
# ---------------------------------------------------------------------------
def build_mode_global_project(proj_dir, swap_order=False):
    lines = [
        "use sys.io.print",
        "use std.str.intToStr",
        "use std.option.{Option, Some, None}",
        "",
        "concept Renderable a {",
        "    def renderVal(x: a): Int",
        "}",
        "",
    ]
    if not swap_order:
        lines += [
            "data Boxed a { primary: a, backup: Int }",
            "instance Renderable Int { def renderVal(x: Int): Int = x + 1 }",
            "instance Renderable Bool { def renderVal(x: Bool): Int = if (x) 10 else 20 }",
        ]
    else:
        lines += [
            "data Boxed a { backup: Int, primary: a }",
            "instance Renderable Bool { def renderVal(x: Bool): Int = if (x) 10 else 20 }",
            "instance Renderable Int { def renderVal(x: Int): Int = x + 1 }",
        ]

    lines += [
        "",
        "// Mode-ADT types mirroring Signal / Context / Decoder",
        "data Sig a { slot: Cell a, notify: () -> Void }",
        "data Ctx a { fallback: () -> a }",
        "data Dec a { parse: Int -> a }",
        "",
        "pub def mkSig(init: a): Sig a = Sig { slot: cell init, notify: () -> () }",
        "pub def getSig(s: Sig a): a = @(s.slot)",
        "pub def mkCtx(f: () -> a): Ctx a = Ctx { fallback: f }",
        "pub def readCtx(c: Ctx a): a = (c.fallback)()",
        "",
        "// Leaf mode-ADT global (does not call poly constructor)",
        "def intDec: Dec Int = Dec { parse: (n: Int) -> n + 3 }",
        "",
        "// Constructor-dependent mode-ADT globals (must resolve after mkSig)",
        "def countSig: Sig Int = mkSig(40)",
        "def flagSig: Sig Bool = mkSig(true)",
        "",
        "// Context global whose closure captures earlier mode-ADT globals",
        "def combinedCtx: Ctx Int = mkCtx(() -> getSig(countSig) + (if (getSig(flagSig)) 2 else 0))",
        "",
        "// Omitted-effect HOFs touching resolved globals",
        "pub def withGlobalScope(body: () -> Int): Int = readCtx(combinedCtx) + body()",
        "",
        "// Curried closure-returning helper (inner mode var gains $builtin.Cap)",
        "pub def makeAdder(base: Int): Int -> Int = (x: Int) -> base + x + (intDec.parse)(0)",
        "",
        "// Forward-cap caller declared BEFORE its unannotated callee to exercise fwdCap waves",
        "pub def fwdEntryCaller(k: Int): Int = fwdCapTarget(k) + withGlobalScope(() -> k)",
        "pub def fwdCapTarget(k: Int): Int = readCtx(combinedCtx) + renderVal(k)",
        "",
        "// Polymorphic concept caller (previously blocked via unresolvedConceptCallers in fwdCap)",
        "pub def (Renderable a) => polyRender(x: a): Int = renderVal(x) + readCtx(combinedCtx)",
        "",
    ]

    # Deep diamond DAG (linear check time, no exponential blowup)
    lines.append("pub def dag0(x: Int): Int = x + readCtx(combinedCtx)")
    for i in range(1, 18):
        lines.append(
            f"pub def dag{i}(x: Int): Int = {{ let a = dag{i - 1}(x); let b = dag{i - 1}(x + 1); a + b - a }}"
        )

    # Enough closed/global-using defs (>= 70) so parallel Pass 6 and fwdCap engage
    for i in range(60):
        lines.append(
            f"pub def viewLeaf{i}(n: Int): Int = withGlobalScope(() -> makeAdder(n)({i}) + renderVal({i}))"
        )

    # Forward callers triggering a multi-wave fwdCap batch
    for i in range(16):
        lines.append(
            f"pub def fwdBatchCaller{i}(n: Int): Int = fwdBatchCallee(n) + viewLeaf{i}(n)"
        )
    lines.append("pub def fwdBatchCallee(n: Int): Int = getSig(countSig) + renderVal(n)")

    lines += [
        "",
        "// Explicit negative auto-concept instance + user-defined shadowing check",
        "auto concept Marker a {}",
        "instance !Marker Void",
        "pub def (Marker a) => mark(_: a): Int = 6",
        "pub def len(x: Int): Int = x + 100",
        "",
        "pub def main(): Void = {",
        "    let b = Boxed { primary: 5, backup: 7 };",
        "    let r = fwdEntryCaller(1) + polyRender(true) + polyRender(2) + dag17(0) + fwdBatchCaller0(1) + mark(3) + len(b.primary) + b.backup;",
        "    print(intToStr(r))",
        "}",
    ]
    write_file(os.path.join(proj_dir, "sidra.toml"), 'name = "infer_par_perf_test"\nversion = "0.1.0"\nentry = "src/main.sdr"\n')
    write_file(os.path.join(proj_dir, "src/main.sdr"), "\n".join(lines) + "\n")


proj_a = os.path.join(TMP_DIR, "proj_a")
proj_b = os.path.join(TMP_DIR, "proj_b")
build_mode_global_project(proj_a, swap_order=False)
build_mode_global_project(proj_b, swap_order=True)

# Verify Pass 6 parallel engages with need_seq=0 on JOBS=4
ph = run_sidra(
    ["check", "--no-cache"],
    proj_a,
    os.path.join(TMP_DIR, "c_phase"),
    {"SIDRA_JOBS": "4", "SIDRA_TIME_PHASES": "1"},
)
assert ph.returncode == 0, f"phase check failed:\n{ph.stderr}"
ph_txt = ph.stderr + ph.stdout
assert "need_seq=0" in ph_txt, f"expected need_seq=0 with mode-ADT globals, got:\n{ph_txt}"
m_hits = re.search(r"hits=(\d+)", ph_txt)
assert m_hits and int(m_hits.group(1)) >= 60, f"expected >= 60 parallel hits, got:\n{ph_txt}"

# Verify JOBS=1 vs JOBS=4 check diagnostics, LLVM IR (-e), executable output, and incremental .sdri cache
ir_by_jobs = {}
out_by_jobs = {}
for jobs in ("1", "4"):
    cache_dir = os.path.join(TMP_DIR, f"cache_j{jobs}")
    r_chk1 = run_sidra(["check", "--no-cache"], proj_a, cache_dir, {"SIDRA_JOBS": jobs})
    assert r_chk1.returncode == 0, f"check J={jobs} failed:\n{r_chk1.stderr}"
    # Warm .sdri cache run must agree with cold run
    r_chk2 = run_sidra(["check"], proj_a, cache_dir, {"SIDRA_JOBS": jobs})
    assert r_chk2.returncode == 0, f"cached check J={jobs} failed:\n{r_chk2.stderr}"
    assert r_chk2.stderr == r_chk1.stderr, f"cache mismatch J={jobs}:\ncold={r_chk1.stderr}\nwarm={r_chk2.stderr}"

    ir_path = os.path.join(TMP_DIR, f"proj_a_j{jobs}.ll")
    r_ir = run_sidra(["build", "--no-cache", "-e", "-o", ir_path], proj_a, cache_dir, {"SIDRA_JOBS": jobs})
    assert r_ir.returncode == 0, f"emit-llvm J={jobs} failed:\n{r_ir.stderr}"
    with open(ir_path, "rb") as f:
        ir_by_jobs[jobs] = f.read()

    bin_path = os.path.join(TMP_DIR, f"proj_a_j{jobs}{EXE_EXT}")
    r_bld = run_sidra(
        ["build", "--no-cache", "--runtime", SIDRA_RUNTIME, "-o", bin_path],
        proj_a,
        cache_dir,
        {"SIDRA_JOBS": jobs},
    )
    assert r_bld.returncode == 0, f"build J={jobs} failed:\n{r_bld.stderr}"
    run_res = subprocess.run([bin_path], text=True, capture_output=True)
    assert run_res.returncode == 0, f"run J={jobs} failed:\n{run_res.stderr}"
    out_by_jobs[jobs] = run_res.stdout.strip()

assert ir_by_jobs["1"] == ir_by_jobs["4"], "LLVM IR differed between SIDRA_JOBS=1 and SIDRA_JOBS=4!"
assert out_by_jobs["1"] == out_by_jobs["4"], f"runtime output differed: {out_by_jobs}"

# Declaration / field / instance order independence (proj_a vs proj_b)
bin_b = os.path.join(TMP_DIR, f"proj_b_j4{EXE_EXT}")
r_bld_b = run_sidra(
    ["build", "--no-cache", "--runtime", SIDRA_RUNTIME, "-o", bin_b],
    proj_b,
    os.path.join(TMP_DIR, "cache_b"),
    {"SIDRA_JOBS": "4"},
)
assert r_bld_b.returncode == 0, f"build proj_b failed:\n{r_bld_b.stderr}"
out_b = subprocess.run([bin_b], text=True, capture_output=True).stdout.strip()
assert out_b == out_by_jobs["1"], f"order-independence mismatch: A={out_by_jobs['1']} B={out_b}"

# ---------------------------------------------------------------------------
# 2. Cross-mode parity (`check`, `-e`, `verify`) on verified + mode-ADT global module
# ---------------------------------------------------------------------------
ver_proj = os.path.join(TMP_DIR, "ver_proj")
ver_lines = [
    "data Sig a { slot: Cell a }",
    "def globalNum: Sig Int = Sig { slot: cell 7 }",
    "pub verified def incPos(x: Int): Int",
    "    requires x >= 0 && x < 1000000",
    "    ensures r -> r > x",
    "= x + 1",
    "",
]
for i in range(64):
    ver_lines.append(f"pub def helper{i}(x: Int): Int = incPos(x + {i}) + @(globalNum.slot)")
ver_lines.append("pub def main(): Void = { let _ = helper63(0); () }")
write_file(os.path.join(ver_proj, "sidra.toml"), 'name = "ver_par_test"\nversion = "0.1.0"\nentry = "src/main.sdr"\n')
write_file(os.path.join(ver_proj, "src/main.sdr"), "\n".join(ver_lines) + "\n")

for jobs in ("1", "4"):
    cdir = os.path.join(TMP_DIR, f"cache_ver_{jobs}")
    rc = run_sidra(["check", "--no-cache"], ver_proj, cdir, {"SIDRA_JOBS": jobs})
    assert rc.returncode == 0, f"ver check J={jobs} failed:\n{rc.stderr}"
    re_ir = run_sidra(["build", "--no-cache", "-e", "-o", os.path.join(TMP_DIR, f"ver_j{jobs}.ll")], ver_proj, cdir, {"SIDRA_JOBS": jobs})
    assert re_ir.returncode == 0, f"ver -e J={jobs} failed:\n{re_ir.stderr}"
    if RUN_VERIFY:
        rv = run_sidra(["verify", "--no-cache"], ver_proj, cdir, {"SIDRA_JOBS": jobs})
        assert rv.returncode == 0, f"ver verify J={jobs} failed:\n{rv.stderr}\n{rv.stdout}"
if not RUN_VERIFY:
    print("SKIP [infer_par_perf_verify]: SIDRA_SKIP_VERIFY=1 or z3 not found")

with open(os.path.join(TMP_DIR, "ver_j1.ll"), "rb") as f1, open(os.path.join(TMP_DIR, "ver_j4.ll"), "rb") as f4:
    assert f1.read() == f4.read(), "ver_proj LLVM IR differed between J=1 and J=4!"

# ---------------------------------------------------------------------------
# 3. Negative-test parity: fwdCap error fallback & negative instance rejection
#    must emit identical diagnostics on SIDRA_JOBS=1 vs SIDRA_JOBS=4.
# ---------------------------------------------------------------------------
err_proj = os.path.join(TMP_DIR, "err_proj")
err_lines = [
    "auto concept Marker a {}",
    "instance !Marker Void",
    "pub def (Marker a) => mark(_: a): Int = 1",
    "data Sig a { slot: Cell a }",
    "def gSig: Sig Int = Sig { slot: cell 1 }",
    "pub def badNegInst(): Int = mark(())",
    "pub def fwdErrCaller(x: Int): Int = fwdErrCallee(x) + 1",
    "pub def fwdErrCallee(x: Int): Int = @(gSig.slot) + true",
]
for i in range(64):
    err_lines.append(f"pub def okPad{i}(x: Int): Int = x + @(gSig.slot) + {i}")
err_lines.append("pub def main(): Void = { let _ = okPad0(1); () }")
write_file(os.path.join(err_proj, "sidra.toml"), 'name = "err_par_test"\nversion = "0.1.0"\nentry = "src/main.sdr"\n')
write_file(os.path.join(err_proj, "src/main.sdr"), "\n".join(err_lines) + "\n")

err_j1 = run_sidra(["check", "--no-cache"], err_proj, os.path.join(TMP_DIR, "c_err_1"), {"SIDRA_JOBS": "1"})
err_j4 = run_sidra(["check", "--no-cache"], err_proj, os.path.join(TMP_DIR, "c_err_4"), {"SIDRA_JOBS": "4"})
assert err_j1.returncode != 0, "expected error project to fail check"
assert err_j1.returncode == err_j4.returncode, f"exit code mismatch: J1={err_j1.returncode} J4={err_j4.returncode}"
assert err_j1.stderr == err_j4.stderr, f"error diagnostic mismatch J1 vs J4:\n--- J1 ---\n{err_j1.stderr}\n--- J4 ---\n{err_j4.stderr}"

print("PASS: infer_par_perf (mode-ADT globals need_seq=0, fwdCap waves, JOBS=1/4 IR & diag parity, order independence, verify)")
PYEOF

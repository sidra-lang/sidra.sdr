#!/bin/sh
# Regression tests for O(1) `substHasNamedLeak` and linear `delayedUnann` backfill.
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
CC="${CC:-clang}"
PYTHON="${PYTHON:-python3}"

TMPDIR_TEST="$(mktemp -d)"
trap 'rm -rf "$TMPDIR_TEST"' EXIT

"$PYTHON" - "$SIDRA_BIN" "$TMPDIR_TEST" <<'PY'
import os
import subprocess
import sys

sidra = sys.argv[1]
td = sys.argv[2]

def run_sidra(args, jobs="1", expect_ok=True):
    env = os.environ.copy()
    env["SIDRA_JOBS"] = jobs
    p = subprocess.run([sidra] + args, env=env, capture_output=True, text=True)
    if expect_ok and p.returncode != 0:
        raise AssertionError(f"Expected ok for {args} (jobs={jobs}), got rc={p.returncode}\n{p.stderr}\n{p.stdout}")
    if not expect_ok and p.returncode == 0:
        raise AssertionError(f"Expected failure for {args} (jobs={jobs}), got rc=0\n{p.stdout}")
    return p

# 1. Unannotated forward chain (exercises TyFresh -> TyFresh redirect + OwnerRope merge)
n_fwd = 256
src_fwd = os.path.join(td, "fwd_unann.sdr")
with open(src_fwd, "w") as f:
    for i in range(n_fwd - 1):
        f.write(f"def f{i}(x) = f{i+1}(x)\n")
    f.write(f"def f{n_fwd-1}(x) = x\n")
    f.write("def main(): Int = f0(42)\n")

run_sidra(["check", "--no-cache", src_fwd], jobs="1")
ir1 = os.path.join(td, "fwd_1.ll")
ir4 = os.path.join(td, "fwd_4.ll")
run_sidra(["build", "-e", "--no-cache", "-o", ir1, src_fwd], jobs="1")
run_sidra(["build", "-e", "--no-cache", "-o", ir4, src_fwd], jobs="4")
assert open(ir1, "rb").read() == open(ir4, "rb").read(), "fwd_unann IR mismatch between JOBS=1 and JOBS=4"

# 2. Polymorphic forward chain with named var `x: a` (exercises named-var watcher)
n_poly = 256
src_poly = os.path.join(td, "fwd_poly.sdr")
with open(src_poly, "w") as f:
    for i in range(n_poly - 1):
        f.write(f"def id{i}(x: a): a = id{i+1}(x)\n")
    f.write(f"def id{n_poly-1}(x: a): a = x\n")
    f.write("def main(): Int = id0(42)\n")

run_sidra(["check", "--no-cache", src_poly], jobs="1")
ir1_p = os.path.join(td, "poly_1.ll")
ir4_p = os.path.join(td, "poly_4.ll")
run_sidra(["build", "-e", "--no-cache", "-o", ir1_p, src_poly], jobs="1")
run_sidra(["build", "-e", "--no-cache", "-o", ir4_p, src_poly], jobs="4")
assert open(ir1_p, "rb").read() == open(ir4_p, "rb").read(), "fwd_poly IR mismatch between JOBS=1 and JOBS=4"

# 3. Mutually recursive unannotated cycle (forward & reversed order independence + J=1/4 parity)
n_cyc = 64
src_cyc_a = os.path.join(td, "cyc_a.sdr")
src_cyc_b = os.path.join(td, "cyc_b.sdr")
cyc_defs = [f"def c{i}(x) = c{(i+1)%n_cyc}(x)\n" for i in range(n_cyc)]
with open(src_cyc_a, "w") as f:
    f.writelines(cyc_defs)
    f.write("def main(): Int = 0\n")
with open(src_cyc_b, "w") as f:
    f.writelines(reversed(cyc_defs))
    f.write("def main(): Int = 0\n")
for tag, p in [("cyc_a", src_cyc_a), ("cyc_b", src_cyc_b)]:
    run_sidra(["check", "--no-cache", p], jobs="1")
    ir1_y = os.path.join(td, f"{tag}_1.ll")
    ir4_y = os.path.join(td, f"{tag}_4.ll")
    run_sidra(["build", "-e", "--no-cache", "-o", ir1_y, p], jobs="1")
    run_sidra(["build", "-e", "--no-cache", "-o", ir4_y, p], jobs="4")
    assert open(ir1_y, "rb").read() == open(ir4_y, "rb").read(), f"{tag} IR mismatch between JOBS=1 and JOBS=4"

# 4. Constrained forward chain (exercises pass6Constraints propagation on backfill)
n_con = 64
src_con = os.path.join(td, "fwd_con.sdr")
with open(src_con, "w") as f:
    for i in range(n_con - 1):
        f.write(f"def g{i}(x) = g{i+1}(x + 1)\n")
    f.write(f"def g{n_con-1}(x) = x\n")
    f.write("def main(): Int = g0(0)\n")
run_sidra(["check", "--no-cache", src_con], jobs="1")
ir1_c = os.path.join(td, "con_1.ll")
ir4_c = os.path.join(td, "con_4.ll")
run_sidra(["build", "-e", "--no-cache", "-o", ir1_c, src_con], jobs="1")
run_sidra(["build", "-e", "--no-cache", "-o", ir4_c, src_con], jobs="4")
assert open(ir1_c, "rb").read() == open(ir4_c, "rb").read(), "fwd_con IR mismatch between JOBS=1 and JOBS=4"

# 5. Rollback safety when a def in a delayed chain fails to typecheck (J=1/4 parity)
src_err = os.path.join(td, "fwd_err.sdr")
with open(src_err, "w") as f:
    f.write("def a(x) = b(x)\n")
    f.write("def b(x) = c(x)\n")
    f.write("def c(x) = x + \"bad\"\n")
    f.write("def main(): Int = a(1)\n")
p_err1 = run_sidra(["check", "--no-cache", src_err], jobs="1", expect_ok=False)
p_err4 = run_sidra(["check", "--no-cache", src_err], jobs="4", expect_ok=False)
assert "error[" in p_err1.stderr, f"Expected diagnostic error in stderr:\n{p_err1.stderr}"
assert p_err1.stderr == p_err4.stderr, "fwd_err diagnostics mismatch between JOBS=1 and JOBS=4"

# 6. Rigid named-var isolation & leak-free generalization with JOBS=1 vs JOBS=4
src_rig = os.path.join(td, "rig_iso.sdr")
with open(src_rig, "w") as f:
    f.write("def helper(x: a): a = x\n")
    for i in range(64):
        f.write(f"def r{i}(x: a): a = {{ let y: a = x; helper(y) }}\n")
    f.write("def main(): Int = r0(7)\n")
ir1_r = os.path.join(td, "rig_1.ll")
ir4_r = os.path.join(td, "rig_4.ll")
run_sidra(["build", "-e", "--no-cache", "-o", ir1_r, src_rig], jobs="1")
run_sidra(["build", "-e", "--no-cache", "-o", ir4_r, src_rig], jobs="4")
assert open(ir1_r, "rb").read() == open(ir4_r, "rb").read(), "rig_iso IR mismatch between JOBS=1 and JOBS=4"

# 7. P1-1 regression: nested local-closure flush before rollback must rebuild named owner index
import json
import time

rb_body = (
    "def pin: Int -> Void = x -> { let _tmp: a = later; () }\n"
    "def bad(): Int = { let t: a = true; let f = x -> x; false }\n"
    "def getter() = later\n"
    "def observe(): Bool = getter()\n"
    "def later = 42\n"
    "def main(): Void = ()\n"
)
src_rb = os.path.join(td, "rollback.sdr")
with open(src_rb, "w") as f:
    f.write(rb_body)
src_rb_pad = os.path.join(td, "rollback_pad.sdr")
with open(src_rb_pad, "w") as f:
    for i in range(68):
        f.write(f"def pad{i}(x: Int): Int = x + {i}\n")
    f.write(rb_body)

for label, path, expect_lines in [
    ("rollback", src_rb, [2, 5]),
    ("rollback_pad", src_rb_pad, [70, 73]),
]:
    for mode, args in [
        ("check_json", ["check", "--json", "--no-cache", path]),
        ("build_e", ["build", "-e", "--no-cache", "-o", os.path.join(td, f"{label}.ll"), path]),
        ("verify", ["verify", path]),
    ]:
        ref = None
        for jobs in ("1", "4", "8"):
            p = run_sidra(args, jobs=jobs, expect_ok=False)
            if mode == "check_json":
                payload = json.loads(p.stdout)
                assert payload.get("ok") is False, f"{label} {mode} J={jobs}: expected ok=False\n{p.stdout}"
                errs = payload.get("errors", [])
                assert len(errs) == 2, f"{label} {mode} J={jobs}: expected 2 errors, got {len(errs)}\n{p.stdout}"
                for err_msg, ln in zip(errs, expect_lines):
                    assert f":{ln}:" in err_msg, f"{label} {mode} J={jobs}: expected line {ln} error, got:\n{err_msg}"
            else:
                assert p.stderr.count("error[") == 2, f"{label} {mode} J={jobs}: expected 2 errors, got:\n{p.stderr}"
                for ln in expect_lines:
                    assert f":{ln}:" in p.stderr, f"{label} {mode} J={jobs}: missing line {ln} error:\n{p.stderr}"
            cur = (p.returncode, p.stdout, p.stderr)
            if ref is None:
                ref = cur
            else:
                assert cur == ref, f"{label} {mode} J={jobs}: output differs from J=1\nREF={ref}\nCUR={cur}"

# 8. P1-2 regression: sequential independent HOF defs must stay linear (prune inactive utBoundNamedUsers)
def write_onlyhof(path, count):
    with open(path, "w") as f:
        for i in range(count):
            f.write(f"def use{i}(f: () -> Int): Int = f()\n")
        f.write("def main(): Int = 0\n")

src_h1024 = os.path.join(td, "onlyhof_1024.sdr")
src_h4096 = os.path.join(td, "onlyhof_4096.sdr")
write_onlyhof(src_h1024, 1024)
write_onlyhof(src_h4096, 4096)

ir1_h = os.path.join(td, "hof_1.ll")
ir4_h = os.path.join(td, "hof_4.ll")
run_sidra(["build", "-e", "--no-cache", "-o", ir1_h, src_h1024], jobs="1")
run_sidra(["build", "-e", "--no-cache", "-o", ir4_h, src_h1024], jobs="4")
assert open(ir1_h, "rb").read() == open(ir4_h, "rb").read(), "onlyhof_1024 IR mismatch between JOBS=1 and JOBS=4"

# Interleave 1024 and 4096 measurements and measure child CPU time (user+sys) on POSIX
# so OS preemption from sibling parallel test sections does not distort scaling ratios.
try:
    import resource
    def child_cpu_ms():
        ru = resource.getrusage(resource.RUSAGE_CHILDREN)
        return (ru.ru_utime + ru.ru_stime) * 1000.0
except ImportError:
    def child_cpu_ms():
        return time.perf_counter() * 1000.0

run_sidra(["check", "--no-cache", src_h1024], jobs="1")
run_sidra(["check", "--no-cache", src_h4096], jobs="1")
ts_1024 = []
ts_4096 = []
for _ in range(5):
    t0 = child_cpu_ms()
    run_sidra(["check", "--no-cache", src_h1024], jobs="1")
    ts_1024.append(child_cpu_ms() - t0)
    t1 = child_cpu_ms()
    run_sidra(["check", "--no-cache", src_h4096], jobs="1")
    ts_4096.append(child_cpu_ms() - t1)

t_1024 = min(ts_1024)
t_4096 = min(ts_4096)
ratio = t_4096 / max(t_1024, 1.0)
assert ratio < 5.5, f"onlyhof scaling looks superlinear: T(1024)={t_1024:.1f}ms, T(4096)={t_4096:.1f}ms (ratio={ratio:.2f})"

print("infer_bigo_delayed: all checks passed")
PY

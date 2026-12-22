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

# 3. Mutually recursive unannotated cycle (forward & reversed order independence)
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
run_sidra(["check", "--no-cache", src_cyc_a], jobs="1")
run_sidra(["check", "--no-cache", src_cyc_b], jobs="1")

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

# 5. Rollback safety when a def in a delayed chain fails to typecheck
src_err = os.path.join(td, "fwd_err.sdr")
with open(src_err, "w") as f:
    f.write("def a(x) = b(x)\n")
    f.write("def b(x) = c(x)\n")
    f.write("def c(x) = x + \"bad\"\n")
    f.write("def main(): Int = a(1)\n")
p_err = run_sidra(["check", "--no-cache", src_err], jobs="1", expect_ok=False)
assert "error[" in p_err.stderr, f"Expected diagnostic error in stderr:\n{p_err.stderr}"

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

print("infer_bigo_delayed: all checks passed")
PY

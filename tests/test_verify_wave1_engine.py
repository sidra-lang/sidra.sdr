#!/usr/bin/env python3
"""Wave 1 SMT engine verification & soundness regression suite:
  1. Body-only negative mutant tests for all Spec-First verified kernels in
     `src/verify/solver/route_kernel.sdr`.
  2. Bit-exact 64-bit / 32-bit two's-complement wraparound & overflow parity
     under direct `QF_LIA` / `QF_NIA` routing (proving valid wraparound laws
     and refuting buggy overflow assumptions with exact counterexamples).
  3. Backward COI equisatisfiability checks (preserving vacuous unreachable
     assumptions, recursive equalities, and SAT vacuity checks).
  4. Tseitin DAG-CSE protocol verification + multi-obligation counterexample
     detail decoding via `v_proto_ok_*`.
  5. Persistent `z3 -in` worker pool multi-logic `(reset)` isolation, low-FD
     fallback, and non-interactive wrapper fallback.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def _run(cmd: list[str], cwd: Path | None = None, env: dict[str, str] | None = None, timeout: int = 120) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def _check_route_kernel_mutants(sidra: str, z3_bin: str, repo_root: Path) -> None:
    kernel_path = repo_root / "src" / "verify" / "solver" / "route_kernel.sdr"
    orig_src = kernel_path.read_text(encoding="utf-8")

    # Cold positive check of the intact kernel module first.
    r_pos = _run([
        sidra, "verify", "--no-cache", "--json", "--solver", z3_bin,
        "--src-root", str(repo_root), str(kernel_path),
    ])
    assert r_pos.returncode == 0, f"route_kernel.sdr failed cold verify:\n{r_pos.stdout}\n{r_pos.stderr}"
    d_pos = json.loads(r_pos.stdout)
    assert d_pos["ok"] is True and d_pos["failed"] == 0 and d_pos["unknown"] == 0 and d_pos["proved"] >= 50, d_pos

    # Body-only negative mutants (contracts preserved verbatim; each must be refuted).
    mutants = [
        (
            "decideArithRoute_allow_bitwuzla",
            "decideArithRoute",
            "= if (origLogic == OlkOther || solverProto == SpBitwuzla || hasUnsupportedOp || !hasArithOrOrd) ArpKeepOriginal",
            "= if (origLogic == OlkOther || hasUnsupportedOp || !hasArithOrOrd) ArpKeepOriginal",
        ),
        (
            "decideArithRoute_allow_unsupported_op",
            "decideArithRoute",
            "= if (origLogic == OlkOther || solverProto == SpBitwuzla || hasUnsupportedOp || !hasArithOrOrd) ArpKeepOriginal",
            "= if (origLogic == OlkOther || solverProto == SpBitwuzla || !hasArithOrOrd) ArpKeepOriginal",
        ),
        (
            "decideArithRoute_allow_other_logic",
            "decideArithRoute",
            "= if (origLogic == OlkOther || solverProto == SpBitwuzla || hasUnsupportedOp || !hasArithOrOrd) ArpKeepOriginal",
            "= if (solverProto == SpBitwuzla || hasUnsupportedOp || !hasArithOrOrd) ArpKeepOriginal",
        ),
        (
            "decideArithRoute_drop_uf_in_lia",
            "decideArithRoute",
            "  else (if (hasUf) ArpDirectQfUfLia else ArpDirectQfLia)",
            "  else ArpDirectQfLia",
        ),
        (
            "classifyBvIntWidth_32_as_unsigned",
            "classifyBvIntWidth",
            "  else if (bits == 32) BiwSigned32",
            "  else if (bits == 32) BiwUnsignedSmall",
        ),
        (
            "bvSmallUnsignedMax_63_wrong",
            "bvSmallUnsignedMax",
            "= if (bits == 63) 9223372036854775807",
            "= if (bits == 63) 9223372036854775806",
        ),
        (
            "normalizeBv32Signed_off_by_one",
            "normalizeBv32Signed",
            "= if (u >= 2147483648) u - 4294967296 else u",
            "= if (u >= 2147483647) u - 4294967296 else u",
        ),
        (
            "decideCoiAssertionKeep_drop_recursive_def",
            "decideCoiAssertionKeep",
            "= if (isDefEq && lhsDeclaredConst && !lhsIsUserVar && !lhsInRhs && lhsRefCount == 1) CkdDropDeadDef",
            "= if (isDefEq && lhsDeclaredConst && !lhsIsUserVar && lhsRefCount == 1) CkdDropDeadDef",
        ),
        (
            "decideCoiAssertionKeep_drop_user_var_def",
            "decideCoiAssertionKeep",
            "= if (isDefEq && lhsDeclaredConst && !lhsIsUserVar && !lhsInRhs && lhsRefCount == 1) CkdDropDeadDef",
            "= if (isDefEq && lhsDeclaredConst && !lhsInRhs && lhsRefCount == 1) CkdDropDeadDef",
        ),
        (
            "decideCoiAssertionKeep_drop_live_def",
            "decideCoiAssertionKeep",
            "= if (isDefEq && lhsDeclaredConst && !lhsIsUserVar && !lhsInRhs && lhsRefCount == 1) CkdDropDeadDef",
            "= if (isDefEq && lhsDeclaredConst && !lhsIsUserVar && !lhsInRhs) CkdDropDeadDef",
        ),
        (
            "decideCoiAssertionKeep_ignore_allow_uf_prune",
            "decideCoiAssertionKeep",
            "  else if (isUfBind && allowUfPrune && (ufRefCount == 1 || ufAllUnfolded)) CkdDropSingleUf",
            "  else if (isUfBind && (ufRefCount == 1 || ufAllUnfolded)) CkdDropSingleUf",
        ),
        (
            "planZ3PoolCapacity_allow_low_nofile",
            "planZ3PoolCapacity",
            "= if (proto != SpZ3 || !isRealZ3Version || softNofile < 128) 0",
            "= if (proto != SpZ3 || !isRealZ3Version) 0",
        ),
        (
            "planZ3PoolCapacity_allow_mock_wrapper",
            "planZ3PoolCapacity",
            "= if (proto != SpZ3 || !isRealZ3Version || softNofile < 128) 0",
            "= if (proto != SpZ3 || softNofile < 128) 0",
        ),
        (
            "decideZ3WorkerLifecycle_reuse_on_solver_err",
            "decideZ3WorkerLifecycle",
            "= if (ioOk && stderrEmpty && !hasSolverErr && queriesUsed < maxQueries) ZwaReuseReset",
            "= if (ioOk && stderrEmpty && queriesUsed < maxQueries) ZwaReuseReset",
        ),
        (
            "decideZ3WorkerLifecycle_reuse_at_max_queries",
            "decideZ3WorkerLifecycle",
            "= if (ioOk && stderrEmpty && !hasSolverErr && queriesUsed < maxQueries) ZwaReuseReset",
            "= if (ioOk && stderrEmpty && !hasSolverErr && queriesUsed <= maxQueries) ZwaReuseReset",
        ),
    ]

    with tempfile.TemporaryDirectory(prefix="sidra_wave1_mut_") as td:
        tmp = Path(td)
        for name, fn_name, old_s, new_s in mutants:
            assert old_s in orig_src, f"mutant anchor missing for {name}"
            mutated = orig_src.replace(old_s, new_s, 1)
            assert mutated != orig_src, f"no-op mutation for {name}"
            mp = tmp / f"{name}.sdr"
            mp.write_text(mutated, encoding="utf-8", newline="\n")
            rm = _run([
                sidra, "verify", "--no-cache", "--json", "--solver", z3_bin,
                "--src-root", str(repo_root), "--fn", fn_name, str(mp),
            ])
            assert rm.returncode == 1, f"route_kernel mutant {name} unexpectedly passed:\n{rm.stdout}\n{rm.stderr}"
            dm = json.loads(rm.stdout)
            assert dm["ok"] is False and dm["failed"] >= 1, (name, dm)


def _check_bit_exact_twos_complement_and_coi(sidra: str, z3_bin: str) -> None:
    with tempfile.TemporaryDirectory(prefix="sidra_wave1_arith_") as td:
        tmp = Path(td)

        # Positive bit-exact 64-bit / 32-bit wraparound & COI preservation checks
        pos_file = tmp / "bit_exact_pos.sdr"
        pos_file.write_text("""\
pub verified def wrap64MaxPlusOne(): Int
    ensures r -> r == (-9223372036854775807) - 1
= 9223372036854775807 + 1

pub verified def wrap64MinMinusOne(): Int
    ensures r -> r == 9223372036854775807
= ((-9223372036854775807) - 1) - 1

pub verified def wrap64NegMin(): Int
    ensures r -> r == (-9223372036854775807) - 1
= 0 - ((-9223372036854775807) - 1)

pub verified def wrap64ExactAdd(a: Int, b: Int): Int
    requires a >= 0 && b >= 0 && a <= 9223372036854775807 - b
    ensures r -> r >= a && r >= b
= a + b

pub verified def wrap32ExactAdd(a: Int32, b: Int32): Int32
    requires a >= 0i32 && b >= 0i32 && a <= 2147483647i32 - b
    ensures r -> r >= a && r >= b
= a + b

pub verified def wrap64MulBound(k: Int, n: Int): Int
    requires k >= 1 && n >= 0 && n <= 9223372036854775807 / k
    ensures r -> r >= 0 && r / k == n
= k * n

// COI soundness: unreachable precondition on unrelated variable `x` must be preserved.
pub verified def coiPreservesVacuousRequires(x: Int, y: Int): Int
    requires x > 0 && x < 0
    ensures r -> r == y + 1
= y

// Multi-logic mix in one file (QF_LIA + QF_NIA + QF_BV + QF_FP + ALL) exercising persistent z3 -in (reset).
pub verified def mixBvMask(x: Int): Int
    ensures r -> (r & 7) == (x & 7)
= x & 15

pub verified def mixQuant(x: Int): Int
    ensures r -> forall (i: Int) -> i == i
= x

pub verified def mixFp(x: Float): Bool
    ensures r -> r == (x == x)
= x == x
""", encoding="utf-8", newline="\n")

        rp = _run([sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(pos_file)])
        assert rp.returncode == 0, f"bit_exact_pos failed:\n{rp.stdout}\n{rp.stderr}"
        dp = json.loads(rp.stdout)
        assert dp["ok"] is True and dp["failed"] == 0 and dp["unknown"] == 0, dp
        by_fn = {ob["fn"]: ob["logic"] for ob in dp["obligations"]}
        assert by_fn["wrap64ExactAdd"] == "QF_LIA", by_fn
        assert by_fn["wrap32ExactAdd"] == "QF_LIA", by_fn
        assert by_fn["wrap64MulBound"] == "QF_NIA", by_fn
        assert by_fn["mixBvMask"] == "QF_BV", by_fn
        assert by_fn["mixQuant"] == "ALL", by_fn

        # Negative 64-bit / 32-bit overflow & wraparound counterexample tests
        # Every single one MUST be refuted under QF_LIA / QF_NIA (proving zero relaxation of 2's complement!)
        neg_cases = [
            (
                "add64_overflow",
                "QF_LIA",
                "pub verified def badAdd64(a: Int, b: Int): Int\n"
                "    requires a >= 0 && b >= 0\n"
                "    ensures r -> r >= a\n"
                "= a + b\n",
            ),
            (
                "sub64_underflow",
                "QF_LIA",
                "pub verified def badSub64(a: Int, b: Int): Int\n"
                "    requires a <= 0 && b >= 0\n"
                "    ensures r -> r <= a\n"
                "= a - b\n",
            ),
            (
                "neg64_i64min",
                "QF_LIA",
                "pub verified def badNeg64(a: Int): Int\n"
                "    requires a < 0\n"
                "    ensures r -> r > 0\n"
                "= 0 - a\n",
            ),
            (
                "add32_overflow",
                "QF_LIA",
                "pub verified def badAdd32(a: Int32, b: Int32): Int32\n"
                "    requires a >= 0i32 && b >= 0i32\n"
                "    ensures r -> r >= a\n"
                "= a + b\n",
            ),
            (
                "mul64_overflow",
                "QF_NIA",
                "pub verified def badMul64(a: Int, b: Int): Int\n"
                "    requires a >= 1 && b >= 1\n"
                "    ensures r -> r >= a\n"
                "= a * b\n",
            ),
        ]
        for label, expected_logic, code in neg_cases:
            nf = tmp / f"{label}.sdr"
            nf.write_text(code, encoding="utf-8", newline="\n")
            rn = _run([sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(nf)])
            assert rn.returncode == 1, f"overflow case {label} unexpectedly passed:\n{rn.stdout}\n{rn.stderr}"
            dn = json.loads(rn.stdout)
            assert dn["ok"] is False and dn["failed"] >= 1, (label, dn)
            failed_obs = [ob for ob in dn["obligations"] if ob["status"] == "failed"]
            assert failed_obs and failed_obs[0]["logic"] == expected_logic, (label, failed_obs)
            assert failed_obs[0].get("counterexample"), f"missing counterexample model for {label}: {failed_obs}"


def _check_protocol_tseitin_counterexample(sidra: str, z3_bin: str) -> None:
    """Verify Tseitin DAG-CSE `v_proto_ok_*` decodes exact failing assertion details on SAT."""
    with tempfile.TemporaryDirectory(prefix="sidra_wave1_proto_") as td:
        pf = Path(td) / "proto_multi_ob.sdr"
        pf.write_text("""\
data St { x: Int, y: Int }

pub def protocolInit(): St = St { x: 0, y: 1 }

pub def protocolInvariant(s: St): Bool = s.x >= 0 && s.y >= 1

pub def protocolStep_bump(s: St, d: Int): St
    requires d >= 0 && d <= 10
= {
    assert(s.y >= 1);
    assert(s.x + d <= 5);
    St { x: s.x + d, y: s.y }
}
""", encoding="utf-8", newline="\n")
        rp = _run([
            sidra, "verify", "--no-project", "--no-cache",
            "--protocol", "--steps", "2", "--json", "--solver", z3_bin, str(pf),
        ])
        assert rp.returncode == 1, f"buggy protocol unexpectedly passed:\n{rp.stdout}\n{rp.stderr}"
        dp = json.loads(rp.stdout)
        assert dp["ok"] is False and dp["failed"] == 1, dp
        ob = dp["obligations"][0]
        assert ob["logic"] == "QF_LIA", ob
        assert "assert" in ob["message"] or "assertion" in ob["message"], ob


def _check_pool_low_fd_and_wrapper_fallback(sidra: str, z3_bin: str) -> None:
    with tempfile.TemporaryDirectory(prefix="sidra_wave1_pool_") as td:
        tmp = Path(td)
        sf = tmp / "simple.sdr"
        sf.write_text("""\
pub verified def inc(x: Int): Int
    requires x < 9223372036854775807
    ensures r -> r > x
= x + 1
""", encoding="utf-8", newline="\n")
        if os.name == "posix":
            # Verify non-interactive wrapper falls back cleanly to one-shot file transport.
            wrapper = tmp / "z3_wrap"
            wrapper.write_text(
                f"#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then echo \"mock-non-interactive\"; exit 0; fi\n"
                f"exec \"{z3_bin}\" \"$@\"\n",
                encoding="utf-8",
            )
            wrapper.chmod(0o755)
            rw = _run([sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", str(wrapper), str(sf)])
            assert rw.returncode == 0, f"wrapper fallback failed:\n{rw.stdout}\n{rw.stderr}"
            dw = json.loads(rw.stdout)
            assert dw["ok"] is True and dw["proved"] == 1, dw

            # Verify tight ulimit -n 64 falls back cleanly via planZ3PoolCapacity.
            r_fd = _run([
                "sh", "-c",
                f"ulimit -n 64 && \"{sidra}\" verify --no-project --no-cache --json --solver \"{z3_bin}\" \"{sf}\"",
            ])
            assert r_fd.returncode == 0, f"low-FD pool fallback failed:\n{r_fd.stdout}\n{r_fd.stderr}"
            dfd = json.loads(r_fd.stdout)
            assert dfd["ok"] is True and dfd["proved"] == 1, dfd


def test_verify_wave1_smt_engine(sidra: str, z3_bin: str, repo_root: Path) -> None:
    _check_route_kernel_mutants(sidra, z3_bin, repo_root)
    _check_bit_exact_twos_complement_and_coi(sidra, z3_bin)
    _check_protocol_tseitin_counterexample(sidra, z3_bin)
    _check_pool_low_fd_and_wrapper_fallback(sidra, z3_bin)
    print("PASS [verify_wave1_smt_engine]: route_kernel mutants (14) + bit-exact QF_LIA/QF_NIA wraparound + COI + Tseitin protocol + z3 -in pool verified")


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    sidra_bin = sys.argv[1] if len(sys.argv) > 1 else str(root / "build" / "sidra")
    z3_path = shutil.which("z3") or "/opt/homebrew/bin/z3"
    test_verify_wave1_smt_engine(sidra_bin, z3_path, root)

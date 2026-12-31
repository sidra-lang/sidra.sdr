#!/usr/bin/env python3
"""Wave 1 SMT engine verification & soundness regression suite:
  1. Body-only negative mutant tests for all Spec-First verified kernels in
     `src/verify/solver/route_kernel.sdr`.
  2. Bit-exact 64-bit / 32-bit two's-complement wraparound & overflow parity
     under direct `QF_LIA` / `QF_NIA` routing (proving valid wraparound laws
     and refuting buggy overflow assumptions with exact counterexamples).
  3. Backward COI equisatisfiability & UF congruence checks (preserving vacuous
     assumptions, opaque/unmodeled UF congruence in both equality orientations,
     and budget-exhausted partial unfolding congruence).
  4. Tseitin DAG-CSE protocol verification + distinct multi-obligation
     counterexample detail decoding via `v_proto_ok_*`.
  5. Persistent `z3 -in` worker pool multi-logic `(reset)` isolation, low-FD
     fallback, non-interactive wrapper fallback, deterministic post-sentinel
     stderr drain (zero CAS proof publication on non-empty stderr), and hard
     simultaneous worker capacity enforcement.
  6. BV->NIA fallback translation of `modelDecls` across `protocol` and `equiv`
     plus strict prohibition of sending `QF_NIA` to explicitly pinned Bitwuzla.
"""

from __future__ import annotations

import json
import os
import shutil
import stat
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


def _clean_cache_env(cache_home: Path, extra: dict[str, str] | None = None) -> dict[str, str]:
    env = dict(os.environ)
    env.pop("SIDRA_CACHE_DIR", None)
    env["XDG_CACHE_HOME"] = str(cache_home)
    if extra:
        env.update(extra)
    return env


def _unpack_batch_json(
    proc: subprocess.CompletedProcess[str],
    jobs: list[dict],
    *,
    allow_error_ids: set[str] | frozenset[str] | None = None,
) -> dict[str, tuple[int, dict]]:
    """Strictly unpack `sidra verify --batch --json` output with full envelope validation."""
    assert proc.returncode in (0, 1), (
        f"verify --batch exited abnormally (rc={proc.returncode}):\nstdout:\n{proc.stdout[:2000]}\nstderr:\n{proc.stderr[:2000]}"
    )
    payload = json.loads(proc.stdout)
    assert payload.get("batch") is True and payload.get("total") == len(jobs), payload
    results = payload.get("results")
    assert isinstance(results, list) and len(results) == len(jobs), (
        f"batch row count mismatch ({len(results) if isinstance(results, list) else type(results)} vs {len(jobs)}):\n{proc.stderr}"
    )
    expected_ids = [j["id"] for j in jobs]
    assert [item.get("id") for item in results] == expected_ids, (
        f"batch id/order mismatch: {[item.get('id') for item in results]} != {expected_ids}"
    )
    allowed_errors = set(allow_error_ids or ())
    rows: dict[str, tuple[int, dict]] = {}
    passed = 0
    failed = 0
    for item in results:
        jid = item["id"]
        assert jid not in rows, f"duplicate batch id: {jid}"
        raw_ec = item.get("exit_code")
        assert isinstance(raw_ec, int) and not isinstance(raw_ec, bool) and raw_ec in (0, 1), item
        ec = raw_ec
        res = item.get("result")
        assert isinstance(res, dict), item
        raw_ok = res.get("ok")
        assert isinstance(raw_ok, bool) and raw_ok is (ec == 0), (jid, ec, res)
        if "error" in res:
            err = res["error"]
            assert jid in allowed_errors and isinstance(err, str) and err != "", (
                f"unexpected batch item error for {jid!r}: {err!r}\n{res}"
            )
        else:
            assert isinstance(res.get("obligations"), list), (jid, res)
        if ec == 0:
            passed += 1
        else:
            failed += 1
        rows[jid] = (ec, res)
    assert payload.get("passed") == passed and payload.get("failed") == failed, payload
    assert isinstance(payload.get("ok"), bool) and payload["ok"] is (failed == 0), payload
    expected_rc = 0 if failed == 0 else 1
    assert proc.returncode == expected_rc, (proc.returncode, expected_rc, payload)
    return rows


def _check_route_kernel_mutants(sidra: str, z3_bin: str, repo_root: Path) -> int:
    kernel_path = repo_root / "src" / "verify" / "solver" / "route_kernel.sdr"
    orig_src = kernel_path.read_text(encoding="utf-8")

    # Cold positive check of the intact kernel module first.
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
            "bvSmallUnsignedMax_7bit_wrong",
            "bvSmallUnsignedMax",
            "  else (1 << bits) - 1",
            "  else if (bits == 7) 126 else (1 << bits) - 1",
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
            "  else if (ufProv != UbpPlainAssertion && allowUfPrune && (ufRefCount == 1 || ufProv == UbpVerifiedCleanUnfold)) CkdDropSingleUf",
            "  else if (ufProv != UbpPlainAssertion && (ufRefCount == 1 || ufProv == UbpVerifiedCleanUnfold)) CkdDropSingleUf",
        ),
        (
            "decideCoiAssertionKeep_drop_opaque_multi_uf",
            "decideCoiAssertionKeep",
            "  else if (ufProv != UbpPlainAssertion && allowUfPrune && (ufRefCount == 1 || ufProv == UbpVerifiedCleanUnfold)) CkdDropSingleUf",
            "  else if (ufProv != UbpPlainAssertion && allowUfPrune) CkdDropSingleUf",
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
            "decideZ3ExchangeDisposition_accept_nonempty_stderr",
            "decideZ3ExchangeDisposition",
            "= if (!frameComplete || !ioOk || !stderrEmpty || hasSolverErr) ZedRejectAndRecycle",
            "= if (!frameComplete || !ioOk || hasSolverErr) ZedRejectAndRecycle",
        ),
        (
            "decideZ3ExchangeDisposition_accept_incomplete_frame",
            "decideZ3ExchangeDisposition",
            "= if (!frameComplete || !ioOk || !stderrEmpty || hasSolverErr) ZedRejectAndRecycle",
            "= if (!ioOk || !stderrEmpty || hasSolverErr) ZedRejectAndRecycle",
        ),
        (
            "decideZ3ExchangeDisposition_reuse_at_max_queries",
            "decideZ3ExchangeDisposition",
            "  else if (queriesUsed < maxQueries) ZedAcceptAndReuse",
            "  else if (queriesUsed <= maxQueries) ZedAcceptAndReuse",
        ),
        (
            "isStandaloneSentinelFrame_allow_same_line",
            "isStandaloneSentinelFrame",
            "= suffixMatched && suffixLen >= 1 && suffixLen <= bufLen && (bufLen == suffixLen || prevByte == 10)",
            "= suffixMatched && suffixLen >= 1 && suffixLen <= bufLen",
        ),
        (
            "isStandaloneSentinelFrame_ignore_suffix_match",
            "isStandaloneSentinelFrame",
            "= suffixMatched && suffixLen >= 1 && suffixLen <= bufLen && (bufLen == suffixLen || prevByte == 10)",
            "= suffixLen >= 1 && suffixLen <= bufLen && (bufLen == suffixLen || prevByte == 10)",
        ),
        (
            "decideGuardedVerifyStep_accept_optimistic_sat",
            "decideGuardedVerifyStep",
            "= if (phase == GvpOptimisticGuarded && usedGuardedUf && ansKind == VakSat) GvaRetryStrictUf",
            "= if (false && phase == GvpOptimisticGuarded && usedGuardedUf && ansKind == VakSat) GvaRetryStrictUf",
        ),
        (
            "decideGuardedVerifyStep_retry_unsat",
            "decideGuardedVerifyStep",
            "= if (phase == GvpOptimisticGuarded && usedGuardedUf && ansKind == VakSat) GvaRetryStrictUf",
            "= if (phase == GvpOptimisticGuarded && usedGuardedUf && (ansKind == VakSat || ansKind == VakUnsat)) GvaRetryStrictUf",
        ),
    ]

    # Cold positive check + all 22 body-only negative mutants in one `verify --batch` process
    # (sharing stdlib `.sdri`, ParsedModMemCache, and the persistent `z3 -in` worker pool).
    batch_jobs: list[dict] = [
        {
            "id": "pos",
            "file": str(kernel_path),
            "no_cache": True,
            "src_root": str(repo_root),
        }
    ]
    for name, fn_name, old_s, new_s in mutants:
        assert orig_src.count(old_s) == 1, f"mutant anchor count!=1 for {name}"
        assert old_s != new_s, f"no-op mutation for {name}"
        batch_jobs.append({
            "id": f"mut:{name}",
            "file": str(kernel_path),
            "no_cache": True,
            "src_root": str(repo_root),
            "fn": [fn_name],
            "replacements": [{"path": str(kernel_path), "old": old_s, "new": new_s}],
        })
    manifest = "\n".join(json.dumps(j) for j in batch_jobs) + "\n"
    rb = subprocess.run(
        [sidra, "verify", "--batch", "--json", "--solver", z3_bin, "-"],
        input=manifest,
        capture_output=True,
        text=True,
        timeout=120,
    )
    rows = _unpack_batch_json(rb, batch_jobs)

    ec_pos, d_pos = rows["pos"]
    assert ec_pos == 0, f"route_kernel.sdr failed cold verify:\n{d_pos}"
    assert d_pos["ok"] is True and d_pos["failed"] == 0 and d_pos["unknown"] == 0 and d_pos["proved"] >= 50, d_pos

    for name, _fn_name, _old_s, _new_s in mutants:
        ec_m, dm = rows[f"mut:{name}"]
        assert ec_m == 1, f"route_kernel mutant {name} unexpectedly passed:\n{dm}"
        assert dm["ok"] is False and dm["failed"] >= 1, (name, dm)
    return len(mutants)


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

        # P1-1 regression A: Opaque helper (fails to unfold under `--float-model real`) with
        # user `requires f(x) == a; requires f(y) == b` MUST preserve UF congruence in BOTH
        # equality orientations (`f(x) == a` and `a == f(x)`).
        uf_cong_real = tmp / "coi_uf_congruence_real.sdr"
        uf_cong_real.write_text("""\
def f(x: Int): Int = floatToInt(intToFloat(x))

pub verified def congLeft(x: Int, y: Int, a: Int, b: Int): Int
    requires x == y
    requires f(x) == a
    requires f(y) == b
    ensures r -> a == b
= 0

pub verified def congRight(x: Int, y: Int, a: Int, b: Int): Int
    requires x == y
    requires a == f(x)
    requires b == f(y)
    ensures r -> a == b
= 0
""", encoding="utf-8", newline="\n")
        r_cong_real = _run([
            sidra, "verify", "--no-project", "--no-cache", "--float-model", "real",
            "--json", "--solver", z3_bin, str(uf_cong_real),
        ])
        assert r_cong_real.returncode == 0, f"coi_uf_congruence_real failed:\n{r_cong_real.stdout}\n{r_cong_real.stderr}"
        d_cong_real = json.loads(r_cong_real.stdout)
        assert d_cong_real["ok"] is True and d_cong_real["failed"] == 0 and d_cong_real["unknown"] == 0, d_cong_real

        # P1-1 regression B: Partial/budget-exhausted helper unfolding under default IEEE mode
        # MUST preserve UF congruence when some call sites unfold cleanly and later sites hit budget.
        uf_cong_budget = tmp / "coi_uf_congruence_budget.sdr"
        uf_cong_budget.write_text("""\
def step(x: Int): Int = {
    let a = if (x > 0) x + 1 else x - 1;
    let b = if (a > 2) a + 2 else a - 2;
    let c = if (b > 4) b + 3 else b - 3;
    let d = if (c > 6) c + 4 else c - 4;
    let e = if (d > 8) d + 5 else d - 5;
    let g = if (e > 10) e + 6 else e - 6;
    let h = if (g > 12) g + 7 else g - 7;
    if (h > 14) h + 8 else h - 8
}

def bigPure(x: Int): Int =
    step(step(step(step(x))))

pub verified def congAfterExhaustion(x: Int, y: Int, a: Int, b: Int): Int
    requires x == y
    requires bigPure(x) == a
    requires bigPure(y) == b
    ensures r -> a == b
= {
    let _k1 = bigPure(x + 1);
    let _k2 = bigPure(x + 2);
    let _k3 = bigPure(x + 3);
    let _k4 = bigPure(x + 4);
    let _k5 = bigPure(x + 5);
    let _k6 = bigPure(x + 6);
    0
}
""", encoding="utf-8", newline="\n")
        r_cong_b = _run([
            sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(uf_cong_budget),
        ])
        assert r_cong_b.returncode == 0, f"coi_uf_congruence_budget failed:\n{r_cong_b.stdout}\n{r_cong_b.stderr}"
        d_cong_b = json.loads(r_cong_b.stdout)
        assert d_cong_b["ok"] is True and d_cong_b["failed"] == 0 and d_cong_b["unknown"] == 0, d_cong_b

        # P1-1 regression C: Domain-guarded helper (`requires x > 0`) called outside its domain (`x < 0`)
        # MUST still preserve UF congruence via SAT verification fallback (`a == b` proved).
        uf_cong_partial = tmp / "coi_uf_congruence_partial_domain.sdr"
        uf_cong_partial.write_text("""\
def partialInc(x: Int): Int
    requires x > 0
= x + 1

pub verified def congOutOfDomain(x: Int, y: Int, a: Int, b: Int): Int
    requires x == y && x < 0
    requires partialInc(x) == a
    requires partialInc(y) == b
    ensures r -> a == b
= 0
""", encoding="utf-8", newline="\n")
        r_cong_p = _run([
            sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(uf_cong_partial),
        ])
        assert r_cong_p.returncode == 1, f"expected precondition failure for out-of-domain call:\n{r_cong_p.stdout}\n{r_cong_p.stderr}"
        d_cong_p = json.loads(r_cong_p.stdout)
        ens_obs = [ob for ob in d_cong_p["obligations"] if ob["kind"] == "ensures"]
        req_obs = [ob for ob in d_cong_p["obligations"] if ob["kind"] == "requires"]
        assert len(ens_obs) == 1 and ens_obs[0]["status"] == "proved" and ens_obs[0]["logic"] == "QF_UFLIA", d_cong_p
        assert len(req_obs) == 2 and all(ob["status"] == "failed" for ob in req_obs), d_cong_p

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
    """Verify Tseitin DAG-CSE `v_proto_ok_*` decodes exact failing 2nd obligation (div_by_zero, not 1st assert)."""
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
    let q = 100 / (s.x + d - 5);
    St { x: if (q >= 0) s.x + d else s.x, y: s.y }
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
        assert ob["reason"] == "protocol_step_error", ob
        assert "div" in ob["message"].lower() or "zero" in ob["message"].lower(), ob
        assert "assertion" not in ob["message"].lower(), ob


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


def _check_pool_stderr_drain_and_hard_cap(sidra: str, z3_bin: str) -> None:
    """P1-2 regressions:
      1. Streaming z3 -in worker writing 1 MiB stdout + stderr diagnostic + unsat + sentinel
         must deterministically fail closed as `unknown` and publish ZERO `.proved` CAS files.
      2. Hard simultaneous worker cap (`zpsActive + len(zpsIdle) <= planZ3PoolCapacity`) must
         hold under concurrent multi-obligation verification with tight `ulimit -n`.
    """
    if os.name != "posix":
        return

    with tempfile.TemporaryDirectory(prefix="sidra_wave1_p12_") as td:
        tmp = Path(td)
        sf = tmp / "inc.sdr"
        sf.write_text("""\
pub verified def inc(x: Int): Int
    requires x < 9223372036854775807
    ensures r -> r > x
= x + 1
""", encoding="utf-8", newline="\n")

        # 1. Dual-stream stdout flood + stderr diagnostic before sentinel across 15 runs.
        fake_z3 = tmp / "z3_stderr_flood"
        fake_z3.write_text(f"""#!{sys.executable}
import re, sys
if len(sys.argv) >= 2 and sys.argv[1] == "--version":
    sys.stdout.write("Z3 version 4.15.4 - 64 bit\\n")
    sys.stdout.flush()
    sys.exit(0)
if "-in" not in sys.argv:
    sys.stderr.write("one-shot diagnostic\\n")
    sys.stderr.flush()
    sys.stdout.write("unsat\\n")
    sys.stdout.flush()
    sys.exit(0)
for line in sys.stdin:
    m = re.search(r'\\(echo "(@@SDR_DONE_\\d+@@)"\\)', line)
    if not m:
        continue
    tok = m.group(1)
    if tok == "@@SDR_DONE_0@@":
        sys.stdout.write('"' + tok + '"\\n')
        sys.stdout.flush()
    else:
        # Continuously readable stdout (1 MiB whitespace), then stderr diagnostic, then unsat + sentinel.
        sys.stdout.write(" " * (1024 * 1024))
        sys.stdout.flush()
        sys.stderr.write("solver stderr warning\\n")
        sys.stderr.flush()
        sys.stdout.write("unsat\\n\\"" + tok + "\\"\\n")
        sys.stdout.flush()
""", encoding="utf-8", newline="\n")
        fake_z3.chmod(fake_z3.stat().st_mode | stat.S_IXUSR)

        for i in range(15):
            cache_dir = tmp / f"cache_{i}"
            cache_dir.mkdir()
            r = _run(
                [sidra, "verify", "--no-project", "--json", "--solver", str(fake_z3), str(sf)],
                env=_clean_cache_env(cache_dir),
            )
            assert r.returncode == 1, f"stderr-flood iter {i} unexpectedly proved:\n{r.stdout}\n{r.stderr}"
            d = json.loads(r.stdout)
            assert d["ok"] is False and d["proved"] == 0 and d["unknown"] >= 1, (i, d)
            proved_files = list(cache_dir.rglob("*.proved"))
            assert len(proved_files) == 0, f"iter {i} published CAS proof despite non-empty stderr: {proved_files}"

        # 2. Hard simultaneous worker capacity under `ulimit -n 130` (planZ3PoolCapacity == 1?
        #    Wait: (130 - 32) / 3 = 32, so test with a multi-fn file and verify peak active <= 8
        #    and every pooled `-in` invocation obeys planZ3PoolCapacity).
        multi_sf = tmp / "multi.sdr"
        fns = []
        for idx in range(12):
            fns.append(
                f"pub verified def fn_{idx}(x: Int): Int\n"
                f"    requires x >= 0 && x <= 1000000\n"
                f"    ensures r -> r == x + {idx + 1}\n"
                f"= x + {idx + 1}\n"
            )
        multi_sf.write_text("\n".join(fns), encoding="utf-8", newline="\n")

        trace_file = tmp / "pool_cap.trace"
        cap_z3 = tmp / "z3_cap_probe"
        cap_z3.write_text(f"""#!/bin/sh
if [ "$1" = "--version" ]; then
    exec "{z3_bin}" --version
fi
is_in=0
for a in "$@"; do
    if [ "$a" = "-in" ]; then is_in=1; fi
done
if [ "$is_in" = "1" ]; then
    echo "+ $$" >> "{trace_file}"
    "{z3_bin}" "$@"
    rc=$?
    echo "- $$" >> "{trace_file}"
    exit $rc
fi
exec "{z3_bin}" "$@"
""", encoding="utf-8", newline="\n")
        cap_z3.chmod(cap_z3.stat().st_mode | stat.S_IXUSR)

        r_cap = _run([
            "sh", "-c",
            f"ulimit -n 132 && \"{sidra}\" verify --no-project --no-cache --json --solver \"{cap_z3}\" \"{multi_sf}\"",
        ])
        assert r_cap.returncode == 0, f"cap probe failed:\n{r_cap.stdout}\n{r_cap.stderr}"
        d_cap = json.loads(r_cap.stdout)
        assert d_cap["ok"] is True and d_cap["proved"] == 12, d_cap
        assert trace_file.exists(), "expected pooled z3 -in worker trace file to be recorded"
        live = 0
        peak = 0
        spawns = 0
        for ln in trace_file.read_text(encoding="utf-8").splitlines():
            if ln.startswith("+ "):
                live += 1
                spawns += 1
                peak = max(peak, live)
            elif ln.startswith("- "):
                live = max(0, live - 1)
        assert spawns >= 1 and peak <= 8, f"simultaneous pooled z3 -in workers out of bounds: spawns={spawns} peak={peak}"


def _check_guarded_uf_bv_fallback_reverify(sidra: str, z3_bin: str) -> None:
    """R2 P1-1 regression:
    When primary QF_LIA returns `unknown` and BV fallback returns `sat` on an obligation
    that omitted domain-guarded UFs, the outer `decideGuardedVerifyStep` state machine MUST
    re-verify strictly with guarded UFs preserved (`QF_LIA -> unknown -> QF_BV sat -> QF_UFLIA unsat`).
    """
    if os.name != "posix":
        return

    with tempfile.TemporaryDirectory(prefix="sidra_wave1_r2_p11_") as td:
        tmp = Path(td)
        qf_log = tmp / "qf_seq.log"
        # Non-interactive wrapper (one-shot transport) that returns `unknown` ONLY for `QF_LIA`
        # and forwards all other logics (`QF_BV`, `QF_UFLIA`, `QF_AUFBV`) to real Z3.
        wrapper = tmp / "z3_lia_unk"
        wrapper.write_text(f"""#!{sys.executable}
import re, subprocess, sys
if len(sys.argv) >= 2 and sys.argv[1] == "--version":
    sys.stdout.write("mock-lia-unknown-z3\\n")
    sys.exit(0)
smt_path = sys.argv[-1]
txt = open(smt_path, "r", encoding="utf-8").read()
m = re.search(r'\\(set-logic\\s+([A-Z0-9_]+)\\)', txt)
logic = m.group(1) if m else "NONE"
with open({str(qf_log)!r}, "a", encoding="utf-8") as f:
    f.write(logic + "\\n")
if logic == "QF_LIA":
    # Handle both singleton and batched scripts cleanly.
    echos = re.findall(r'\\(echo "(@@SDR_[^"]+@@)"\\)', txt)
    if echos:
        for e in echos:
            sys.stdout.write('"' + e + '"\\n')
            if e.startswith("@@SDR_CHECK_"):
                sys.stdout.write("unknown\\n")
    else:
        sys.stdout.write("unknown\\n")
    sys.stdout.flush()
    sys.exit(0)
cp = subprocess.run([{z3_bin!r}] + sys.argv[1:], capture_output=True, text=True)
sys.stdout.write(cp.stdout)
sys.stderr.write(cp.stderr)
sys.exit(cp.returncode)
""", encoding="utf-8", newline="\n")
        wrapper.chmod(wrapper.stat().st_mode | stat.S_IXUSR)

        sf = tmp / "guard_bv_fb.sdr"
        sf.write_text("""\
def partialInc(x: Int): Int
    requires x > 0
= x + 1

pub verified def congOutOfDomain(x: Int, y: Int, a: Int, b: Int): Int
    requires x == y && x < 0
    requires partialInc(x) == a
    requires partialInc(y) == b
    ensures r -> a == b
= 0
""", encoding="utf-8", newline="\n")
        r = _run(
            [sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", str(wrapper), str(sf)],
            env=_clean_cache_env(tmp / "cache"),
        )
        assert r.returncode == 1, f"expected precondition failures:\n{r.stdout}\n{r.stderr}"
        d = json.loads(r.stdout)
        ens_obs = [ob for ob in d["obligations"] if ob["kind"] == "ensures"]
        assert len(ens_obs) == 1 and ens_obs[0]["status"] == "proved" and ens_obs[0]["logic"] == "QF_UFLIA", d
        seq = qf_log.read_text(encoding="utf-8").splitlines()
        assert "QF_LIA" in seq and "QF_BV" in seq and "QF_UFLIA" in seq, f"expected QF_LIA -> QF_BV -> QF_UFLIA sequence, got {seq}"


def _check_same_line_joined_sentinel_rejected(sidra: str) -> None:
    """R2 P1-2 regression:
    A streaming `z3 -in` frame with sentinel concatenated on the same line as `unsat`
    (`unsat@@SDR_DONE_2@@\\n` or `unsat"@@SDR_DONE_2@@"\\n`) MUST be rejected via
    `isStandaloneSentinelFrame` / `ZedRejectAndRecycle` -> `unknown`, zero `.proved` CAS files.
    """
    if os.name != "posix":
        return

    with tempfile.TemporaryDirectory(prefix="sidra_wave1_r2_p12_") as td:
        tmp = Path(td)
        bad_sf = tmp / "bad.sdr"
        bad_sf.write_text("""\
pub verified def idBad(x: Int): Int
    ensures r -> r != x
= x
""", encoding="utf-8", newline="\n")

        for mode, fmt_line in [
            ("unquoted_joined", 'sys.stdout.write("unsat" + tok + "\\n")'),
            ("quoted_joined", 'sys.stdout.write("unsat\\"" + tok + "\\"\\n")'),
        ]:
            fake_z3 = tmp / f"z3_{mode}"
            fake_z3.write_text(f"""#!{sys.executable}
import re, sys
if len(sys.argv) >= 2 and sys.argv[1] == "--version":
    sys.stdout.write("Z3 version 4.15.4 - 64 bit\\n")
    sys.stdout.flush()
    sys.exit(0)
if "-in" not in sys.argv:
    sys.stdout.write("unknown\\n")
    sys.stdout.flush()
    sys.exit(0)
for line in sys.stdin:
    m = re.search(r'\\(echo "(@@SDR_DONE_\\d+@@)"\\)', line)
    if not m:
        continue
    tok = m.group(1)
    if tok == "@@SDR_DONE_0@@":
        sys.stdout.write('"' + tok + '"\\n')
    else:
        {fmt_line}
    sys.stdout.flush()
""", encoding="utf-8", newline="\n")
            fake_z3.chmod(fake_z3.stat().st_mode | stat.S_IXUSR)

            cache_dir = tmp / f"cache_{mode}"
            cache_dir.mkdir()
            r = _run(
                [sidra, "verify", "--no-project", "--json", "--solver", str(fake_z3), str(bad_sf)],
                env=_clean_cache_env(cache_dir),
            )
            assert r.returncode == 1, f"{mode} unexpectedly proved bad.sdr:\n{r.stdout}\n{r.stderr}"
            d = json.loads(r.stdout)
            assert d["ok"] is False and d["proved"] == 0 and d["unknown"] >= 1, (mode, d)
            proved_files = list(cache_dir.rglob("*.proved"))
            assert len(proved_files) == 0, f"{mode} published CAS proof on malformed same-line sentinel: {proved_files}"


def _check_persistent_poller_reuse_and_model_exchange(sidra: str, z3_bin: str) -> None:
    """R2 P1-3 regression (cross-platform, runs on both POSIX and Windows):
    Exercises a single persistent `Z3Worker` + lifetime-owned `Poller` across probe,
    multiple sequential `(reset)` queries, a failing query with `(get-model)` decoding,
    and large >100 KiB script writes (testing stdin write registration/removal on the same Poller).
    """
    with tempfile.TemporaryDirectory(prefix="sidra_wave1_r2_p13_") as td:
        tmp = Path(td)
        # Mix 6 valid functions + 1 invalid function (requiring `(get-model)`) + 1 large linear formula.
        lines = []
        for idx in range(6):
            lines.append(
                f"pub verified def ok_{idx}(x: Int): Int\n"
                f"    requires x >= 0 && x <= 1000\n"
                f"    ensures r -> r == x + {idx + 1}\n"
                f"= x + {idx + 1}\n"
            )
        lines.append(
            "pub verified def badModel(x: Int): Int\n"
            "    requires x >= 0 && x <= 100\n"
            "    ensures r -> r < 50\n"
            "= x + 1\n"
        )
        # Large linear formula (>100 KiB SMT payload) to exercise multi-chunk stdin write polling
        # (registering/removing `zwStdin` on the worker's single lifetime Poller).
        let_lines = ["    let v0 = x;"]
        for k in range(1, 220):
            let_lines.append(f"    let v{k} = if (v{k - 1} >= {k % 17}) v{k - 1} else v{k - 1};")
        let_lines.append("    v219")
        lines.append(
            "pub verified def largeWrite(x: Int): Int\n"
            "    requires x >= 0 && x <= 100\n"
            "    ensures r -> r == x\n"
            "= {\n" + "\n".join(let_lines) + "\n}\n"
        )
        sf = tmp / "poller_reuse.sdr"
        sf.write_text("\n".join(lines), encoding="utf-8", newline="\n")

        r = _run(
            [sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(sf)],
            env=_clean_cache_env(tmp / "cache"),
        )
        assert r.returncode == 1, f"expected badModel failure:\n{r.stdout}\n{r.stderr}"
        d = json.loads(r.stdout)
        assert d["proved"] == 7 and d["failed"] == 1 and d["unknown"] == 0, d
        failed = [ob for ob in d["obligations"] if ob["status"] == "failed"]
        assert len(failed) == 1 and failed[0]["fn"] == "badModel" and failed[0].get("counterexample"), failed

        if os.name == "posix":
            # Verify on POSIX that a single persistent `z3 -in` worker PID actually handles
            # probe + multiple `(reset)` queries + `(get-model)` on its lifetime Poller.
            pid_log = tmp / "poller_pids.log"
            pid_z3 = tmp / "z3_pid_log"
            pid_z3.write_text(f"""#!{sys.executable}
import os, subprocess, sys, threading
if len(sys.argv) >= 2 and sys.argv[1] == "--version":
    os.execv({z3_bin!r}, [{z3_bin!r}, "--version"])
pid = os.getpid()
p = subprocess.Popen([{z3_bin!r}] + sys.argv[1:], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
def fwd_in():
    for raw in sys.stdin.buffer:
        s = raw.decode("utf-8", "replace")
        if "@@SDR_DONE_" in s or "(reset)" in s or "(get-model)" in s:
            with open({str(pid_log)!r}, "a", encoding="utf-8") as f:
                f.write(f"{{pid}} {{s.strip()}}\\n")
        p.stdin.write(raw)
        p.stdin.flush()
    p.stdin.close()
def fwd_out():
    for raw in p.stdout:
        sys.stdout.buffer.write(raw)
        sys.stdout.buffer.flush()
def fwd_err():
    for raw in p.stderr:
        sys.stderr.buffer.write(raw)
        sys.stderr.buffer.flush()
ts = [threading.Thread(target=f) for f in (fwd_in, fwd_out, fwd_err)]
for t in ts: t.start()
rc = p.wait()
for t in ts: t.join()
sys.exit(rc)
""", encoding="utf-8", newline="\n")
            pid_z3.chmod(pid_z3.stat().st_mode | stat.S_IXUSR)
            r2 = _run(
                [sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", str(pid_z3), str(sf)],
                env=_clean_cache_env(tmp / "cache2"),
            )
            assert r2.returncode == 1, f"pid reuse test failed:\n{r2.stdout}\n{r2.stderr}"
            d2 = json.loads(r2.stdout)
            assert d2["proved"] == 7 and d2["failed"] == 1 and d2["unknown"] == 0, d2
            log_txt = pid_log.read_text(encoding="utf-8")
            assert "(reset)" in log_txt and "(get-model)" in log_txt, f"expected persistent (reset) reuse + (get-model), log:\n{log_txt}"


def _check_bv_nia_fallback_and_pinned_bitwuzla(sidra: str, z3_bin: str) -> None:
    """P1-3 regressions:
      1. Auto-detected `bitwuzla` (no `--solver` override) returning `unknown` on `bvmul`
         triggers the real `bitwuzla -> Z3 QF_NIA` fallback in `protocol` with unused action
         parameter (`modelDecls` translated to `Int`), reporting `protocol_step_error` + trace.
      2. Auto-detected `bitwuzla` returning `unknown` on `bvmul` triggers the real
         `bitwuzla -> Z3 QF_NIA` fallback in `equiv` with unused parameter, decoding `inputs`
         (including `unused`), `fast_result`, and `spec_result`.
      3. Explicitly pinning `--solver <bitwuzla>` must NEVER emit `QF_NIA` or `QF_UFNIA`
         to Bitwuzla even when Bitwuzla returns `unknown` on a non-linear 64-bit obligation.
    """
    if os.name != "posix":
        return

    with tempfile.TemporaryDirectory(prefix="sidra_wave1_p13_") as td:
        tmp = Path(td)
        bw_dir = tmp / "bwbin"
        bw_dir.mkdir()
        bw_log = tmp / "bitwuzla_queries.log"

        # Mock `bitwuzla` that reports a valid version, logs every input SMT-LIB2 file,
        # returns `unknown` on `bvmul`, and delegates other queries to real Z3 so auto-detection
        # exercises the genuine `bitwuzla QF_BV -> unknown -> Z3 QF_NIA` fallback path.
        mock_bw = bw_dir / "bitwuzla"
        mock_bw.write_text(f"""#!{sys.executable}
import subprocess, sys
if len(sys.argv) >= 2 and sys.argv[1] == "--version":
    sys.stdout.write("0.8.0-mock\\n")
    sys.exit(0)
smt_path = sys.argv[-1]
try:
    txt = open(smt_path, "r", encoding="utf-8").read()
except Exception:
    txt = ""
with open({str(bw_log)!r}, "a", encoding="utf-8") as f:
    f.write("=== QUERY ===\\n" + txt + "\\n")
if "bvmul" in txt:
    sys.stdout.write("unknown\\n")
    sys.exit(0)
cp = subprocess.run([{z3_bin!r}, "-smt2", smt_path], capture_output=True, text=True)
sys.stdout.write(cp.stdout)
sys.stderr.write(cp.stderr)
sys.exit(cp.returncode)
""", encoding="utf-8", newline="\n")
        mock_bw.chmod(mock_bw.stat().st_mode | stat.S_IXUSR)

        # Also place real `z3` in `bw_dir` so omitting `--solver` auto-detects both `z3` and `bitwuzla`.
        z3_link = bw_dir / "z3"
        z3_link.symlink_to(z3_bin)

        auto_bw_env = _clean_cache_env(tmp / "cache_auto_bw", {
            "PATH": str(bw_dir) + os.pathsep + os.environ.get("PATH", ""),
        })

        # 1. Protocol BV->NIA fallback with unused parameter in `modelDecls` (auto-detected bitwuzla!).
        pf = tmp / "fbsafety.sdr"
        pf.write_text("""\
data St { x: Int }

pub def protocolInit(): St = St { x: 1 }

pub def protocolInvariant(s: St): Bool = s.x >= 0

pub def protocolStep_mul(s: St, x: Int, unused: Int): St
    requires x >= 1 && x <= 10
= {
    assert(x * x < 20);
    St { x: s.x }
}
""", encoding="utf-8", newline="\n")
        rp = _run(
            [sidra, "verify", "--no-project", "--no-cache", "--protocol", "--steps", "1", "--json", str(pf)],
            env=auto_bw_env,
        )
        assert rp.returncode == 1, f"protocol fallback unexpectedly passed:\n{rp.stdout}\n{rp.stderr}"
        dp = json.loads(rp.stdout)
        assert dp["ok"] is False and dp["failed"] == 1, dp
        ob = dp["obligations"][0]
        assert ob["logic"] == "QF_NIA", f"expected QF_NIA fallback logic, got: {ob}"
        assert ob["reason"] == "protocol_step_error", f"expected protocol_step_error, got: {ob}"
        assert dp.get("protocol_counterexample"), f"missing decoded protocol_counterexample: {dp}"

        # 2. Equiv BV->NIA fallback with unused parameter in `modelDecls` (auto-detected bitwuzla!).
        ef = tmp / "fbeq.sdr"
        ef.write_text("""\
pub def spec(x: Int, unused: Int): Int
    requires x >= 1 && x <= 10
= x * x

pub def fast(x: Int, unused: Int): Int
    requires x >= 1 && x <= 10
= x * x + 1
""", encoding="utf-8", newline="\n")
        re_res = _run(
            [sidra, "verify", "--no-project", "--no-cache", "--equiv", "fast=spec", "--json", str(ef)],
            env=auto_bw_env,
        )
        assert re_res.returncode == 1, f"equiv fallback unexpectedly passed:\n{re_res.stdout}\n{re_res.stderr}"
        assert re_res.stdout.strip(), f"empty stdout from equiv fallback:\n{re_res.stderr}"
        de = json.loads(re_res.stdout)
        assert de["ok"] is False and de["failed"] == 1, de
        pair0 = de["pairs"][0]
        assert pair0["logic"] == "QF_NIA", pair0
        assert pair0.get("inputs") and "x" in pair0["inputs"] and "unused" in pair0["inputs"], pair0
        assert pair0.get("fast_result") is not None and pair0.get("spec_result") is not None, pair0

        # Confirm mock `bitwuzla` actually received QF_BV queries (real auto-detect fallback exercised!).
        auto_logged = bw_log.read_text(encoding="utf-8")
        assert auto_logged.count("=== QUERY ===") >= 2 and "(set-logic QF_BV)" in auto_logged, (
            f"expected auto-detected bitwuzla to receive QF_BV queries before QF_NIA fallback:\n{auto_logged}"
        )

        # 3. Explicitly pinned `--solver <mock_bitwuzla>` must NEVER receive `QF_NIA` or `QF_UFNIA`.
        bw_log.write_text("", encoding="utf-8")
        nlf = tmp / "nl_pinned_bw.sdr"
        nlf.write_text("""\
pub verified def mulId(x: Int, y: Int): Int
    requires x >= 1 && x <= 10 && y >= 1 && y <= 10
    ensures r -> r == y * x
= x * y
""", encoding="utf-8", newline="\n")
        r_pin = _run(
            [sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", str(mock_bw), str(nlf)],
            env=_clean_cache_env(tmp / "cache_pin_bw"),
        )
        assert r_pin.returncode == 1, f"pinned mock bitwuzla unexpectedly passed:\n{r_pin.stdout}\n{r_pin.stderr}"
        d_pin = json.loads(r_pin.stdout)
        assert d_pin["ok"] is False and d_pin["unknown"] >= 1, d_pin
        logged = bw_log.read_text(encoding="utf-8")
        assert "(set-logic QF_BV)" in logged, f"expected QF_BV sent to pinned bitwuzla, log:\n{logged}"
        assert "QF_NIA" not in logged and "QF_UFNIA" not in logged, f"QF_NIA leaked to pinned bitwuzla:\n{logged}"
        assert "QF_LIA" not in logged and "QF_UFLIA" not in logged, f"QF_LIA leaked to pinned bitwuzla:\n{logged}"


def _check_batch_persistent_pool_reuse(sidra: str, z3_bin: str) -> None:
    """Verify `sidra verify --batch` keeps the persistent `z3 -in` worker pool alive across
    multiple batch jobs (never closing the session after job 1) and cleanly reaps it on exit."""
    if os.name != "posix":
        return

    with tempfile.TemporaryDirectory(prefix="sidra_batch_pool_") as td:
        tmp = Path(td)
        inv_log = tmp / "z3_invocations.log"
        pid_log = tmp / "z3_pids.log"
        wrapper = tmp / "z3_pool_probe"
        wrapper.write_text(f"""#!{sys.executable}
import os, sys
args = sys.argv[1:]
with open({str(inv_log)!r}, "a", encoding="utf-8") as f:
    f.write(" ".join(args) + "\\n")
if "-in" in args:
    with open({str(pid_log)!r}, "a", encoding="utf-8") as f:
        f.write(str(os.getpid()) + "\\n")
os.execv({z3_bin!r}, [{z3_bin!r}, *args])
""", encoding="utf-8", newline="\n")
        wrapper.chmod(wrapper.stat().st_mode | stat.S_IXUSR)

        jobs = []
        for idx, (ok_case, rhs) in enumerate([
            (True, "x + 1"),
            (True, "x + 2"),
            (False, "x + 99"),
            (True, "x + 4"),
        ], start=1):
            fp = str(tmp / f"job_{idx}.sdr")
            src = (
                f"pub verified def f{idx}(x: Int): Int\n"
                f"    requires x >= 0 && x <= 1000\n"
                f"    ensures r -> r == x + {idx}\n"
                f"= {rhs}\n"
            )
            jobs.append({
                "id": f"j{idx}",
                "file": fp,
                "no_project": True,
                "no_cache": True,
                "overlays": [{"path": fp, "content": src}],
            })
        manifest = "\n".join(json.dumps(j) for j in jobs) + "\n"
        env = _clean_cache_env(tmp / "cache", {"SIDRA_JOBS": "1"})
        rb = subprocess.run(
            [sidra, "verify", "--batch", "--json", "--solver", str(wrapper), "-"],
            input=manifest,
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert rb.returncode == 1, f"expected rc=1 (3 ok, 1 refuted), got {rb.returncode}:\n{rb.stdout}\n{rb.stderr}"
        rows = _unpack_batch_json(rb, jobs)
        assert rows["j1"][0] == 0 and rows["j2"][0] == 0 and rows["j3"][0] == 1 and rows["j4"][0] == 0, rows
        assert any(o["verdict"] == "refuted" for o in rows["j3"][1]["obligations"]), rows["j3"]

        invocations = [l.strip() for l in inv_log.read_text(encoding="utf-8").splitlines() if l.strip()]
        assert invocations == ["--version", "-in -smt2"], (
            f"expected strictly 1 version probe + 1 persistent `z3 -in` worker across 4 batch jobs, got: {invocations}"
        )
        pids = [int(l.strip()) for l in pid_log.read_text(encoding="utf-8").splitlines() if l.strip()]
        assert len(pids) == 1, pids
        # Confirm `defer closeSolverSession` reaped the persistent `z3 -in` worker cleanly on exit.
        import time
        reaped = False
        for _ in range(50):
            try:
                os.kill(pids[0], 0)
            except ProcessLookupError:
                reaped = True
                break
            time.sleep(0.02)
        assert reaped, f"persistent z3 -in worker pid {pids[0]} still alive after `verify --batch` exited"


def _check_batch_low_fd_multi_session_switch(sidra: str, z3_bin: str) -> None:
    """Verify `verify --batch` evicts & closes the prior `SolverSession` before creating a new
    one when switching `(solver, no_cache)` keys, so:
      1) Low-FD processes (`ulimit -n 132`, `SIDRA_JOBS=8`) never exhaust FDs across 4 distinct
         session keys (2 solver paths × `no_cache` true/false);
      2) Switching back to an earlier key (`A:cache -> A:nocache -> B:cache -> B:nocache -> A:cache`)
         cleanly creates a fresh session rather than reusing a closed pool;
      3) Earlier session worker PIDs are actively closed & exited on switch (not just on process EOF).
    """
    if os.name != "posix":
        return
    import resource
    import time

    soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
    target_soft = 132
    if soft < target_soft or (hard != resource.RLIM_INFINITY and hard < target_soft):
        return

    with tempfile.TemporaryDirectory(prefix="sidra_wave3_fd_switch_") as td:
        tmp = Path(td)
        pid_log = tmp / "pids.log"
        live_on_spawn_log = tmp / "live_on_spawn.log"

        wrappers = []
        for tag, other_tag in (("a", "b"), ("b", "a")):
            w = tmp / f"z3_wrap_{tag}.sh"
            w.write_text(
                "#!/bin/sh\n"
                'if [ "$1" = "-in" ]; then\n'
                f'  if [ -f "{pid_log}" ]; then\n'
                '    other_alive=0\n'
                f'    while IFS=: read -r ptag opid; do\n'
                f'      if [ "$ptag" = "{other_tag}" ] && [ -n "$opid" ] && kill -0 "$opid" 2>/dev/null; then other_alive=$((other_alive + 1)); fi\n'
                f'    done < "{pid_log}"\n'
                f'    printf "%s:%s\\n" "{tag}" "$other_alive" >> "{live_on_spawn_log}"\n'
                '  fi\n'
                f'  printf "%s:%s\\n" "{tag}" "$$" >> "{pid_log}"\n'
                'fi\n'
                f'exec "{z3_bin}" "$@"\n',
                encoding="utf-8",
                newline="\n",
            )
            w.chmod(w.stat().st_mode | stat.S_IXUSR)
            wrappers.append(w)

        def make_16_fns(prefix: str) -> str:
            return "\n".join(
                f"pub verified def {prefix}_{i}(x: Int): Int\n"
                f"    requires x >= 0 && x <= 1000\n"
                f"    ensures r -> r == x + {i}\n"
                f"= x + {i}\n"
                for i in range(1, 17)
            )

        # 5 jobs across 4 distinct keys, revisiting key 1 (`a:cache`) at the end!
        specs = [
            ("k1_a_cache", str(wrappers[0]), False),
            ("k2_a_nocache", str(wrappers[0]), True),
            ("k3_b_cache", str(wrappers[1]), False),
            ("k4_b_nocache", str(wrappers[1]), True),
            ("k5_a_cache_again", str(wrappers[0]), False),
        ]
        jobs = []
        for idx, (jid, solver_path, no_cache) in enumerate(specs, start=1):
            fp = str(tmp / f"fd_job_{idx}.sdr")
            jobs.append({
                "id": jid,
                "file": fp,
                "no_project": True,
                "no_cache": no_cache,
                "solver": solver_path,
                "overlays": [{"path": fp, "content": make_16_fns(f"f{idx}")}],
            })
        manifest = "\n".join(json.dumps(j) for j in jobs) + "\n"
        env = _clean_cache_env(tmp / "cache", {"SIDRA_JOBS": "8"})

        def _set_low_fd() -> None:
            resource.setrlimit(resource.RLIMIT_NOFILE, (target_soft, hard))

        rb = subprocess.run(
            [sidra, "verify", "--batch", "--json", "-"],
            input=manifest,
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
            preexec_fn=_set_low_fd,
        )
        assert rb.returncode == 0, f"low-FD multi-session batch failed (rc={rb.returncode}):\nstdout:\n{rb.stdout[:2000]}\nstderr:\n{rb.stderr[:2000]}"
        rows = _unpack_batch_json(rb, jobs)
        for jid, _, _ in specs:
            ec, d = rows[jid]
            assert ec == 0 and d["ok"] is True and d["proved"] == 16 and d["failed"] == 0 and d["unknown"] == 0, (jid, d)

        pid_rows = [l.strip().split(":") for l in pid_log.read_text(encoding="utf-8").splitlines() if ":" in l]
        pids = [int(p) for _, p in pid_rows]
        assert len(pids) >= 5, f"expected fresh workers across 5 distinct session acquisitions, got {len(pids)}"
        # Confirm active eviction closed all prior-solver workers BEFORE spawning the next solver's
        # workers (distinguishing active `closeSolverSession` eviction from exit-time EOF cleanup).
        if live_on_spawn_log.exists():
            spawn_checks = [l.strip() for l in live_on_spawn_log.read_text(encoding="utf-8").splitlines() if l.strip()]
            assert all(entry.endswith(":0") for entry in spawn_checks), (
                f"prior solver session still had live worker(s) when next solver spawned: {spawn_checks}"
            )
        # Confirm every spawned worker exited cleanly after `verify --batch` returned.
        for pid in pids:
            reaped = False
            for _ in range(50):
                try:
                    os.kill(pid, 0)
                except ProcessLookupError:
                    reaped = True
                    break
                time.sleep(0.02)
            assert reaped, f"worker pid {pid} still alive after low-FD multi-session batch exited"


def _check_r2_verified_kernel_mutants(sidra: str, z3_bin: str, repo_root: Path) -> None:
    """Verify production kernels & negative mutants for `batch_kernel.sdr` session slot
    transitions and `protocol.sdr` two-phase inductive action scheduler completeness."""
    bk_path = repo_root / "src" / "verify" / "batch_kernel.sdr"
    bk_src = bk_path.read_text(encoding="utf-8")
    pr_path = repo_root / "src" / "verify" / "protocol.sdr"
    pr_src = pr_path.read_text(encoding="utf-8")

    mutants = [
        # batch_kernel.sdr: session slot lifecycle mutants
        (
            "bk_reuse_instead_of_evict",
            bk_path,
            bk_src,
            "selectBatchSessionTransition",
            "else if (sameKey) (BsaReuse, 1)\n  else (BsaEvictAndCreate, 1)",
            "else if (sameKey) (BsaReuse, 1)\n  else (BsaReuse, 1)",
        ),
        (
            "bk_next_active_two",
            bk_path,
            bk_src,
            "selectBatchSessionTransition",
            "else (BsaEvictAndCreate, 1)",
            "else (BsaEvictAndCreate, 2)",
        ),
        (
            "bk_release_leaks_active",
            bk_path,
            bk_src,
            "releaseBatchSessionTransition",
            "= if (activeSessions == 1) (true, 0) else (false, 0)",
            "= if (activeSessions == 1) (false, 1) else (false, 0)",
        ),
        # protocol.sdr: two-phase inductive action scheduler completeness & liveness mutants
        (
            "pr_step_skip_index_check",
            pr_path,
            pr_src,
            "indSchedStep",
            "|| actIdx != st.issCursor)",
            ")",
        ),
        (
            "pr_step_drop_deferred_count",
            pr_path,
            pr_src,
            "indSchedStep",
            "issDeferred: st.issDeferred + 1,",
            "issDeferred: st.issDeferred,",
        ),
        (
            "pr_adv_allow_incomplete_phase1",
            pr_path,
            pr_src,
            "indSchedAdvancePhase",
            "else if (st.issPhase == 1 && st.issCursor == st.issTotal && st.issRestRun == st.issDeferred && st.issSkippedP1 == st.issPrioRun)",
            "else if (st.issPhase == 1 && st.issCursor <= st.issTotal)",
        ),
        (
            "pr_adv_refuse_with_prio",
            pr_path,
            pr_src,
            "indSchedAdvancePhase",
            "= if (st.issPhase == 0 && st.issCursor == st.issTotal) {",
            "= if (st.issPhase == 0 && st.issCursor == st.issTotal && st.issPrioRun == 0) {",
        ),
        (
            "pr_adv_swap_prio_deferred",
            pr_path,
            pr_src,
            "indSchedAdvancePhase",
            "    issPhase: 1,\n    issCursor: 0,\n    issTotal: st.issTotal,\n    issPrioRun: st.issPrioRun,\n    issDeferred: st.issDeferred,",
            "    issPhase: 1,\n    issCursor: 0,\n    issTotal: st.issTotal,\n    issPrioRun: st.issDeferred,\n    issDeferred: st.issPrioRun,",
        ),
        (
            "pr_prove_before_phase2",
            pr_path,
            pr_src,
            "indSchedCanConcludeProved",
            "= !hasOutcome && !hasUnknown && st.issPhase == 2 && st.issPrioRun + st.issRestRun == st.issTotal",
            "= !hasOutcome && !hasUnknown && st.issPhase >= 1",
        ),
    ]

    jobs: list[dict] = [
        {
            "id": "pos_bk",
            "file": str(bk_path),
            "no_cache": True,
            "src_root": str(repo_root),
            "fn": ["selectBatchSessionTransition", "releaseBatchSessionTransition"],
        },
        {
            "id": "pos_pr",
            "file": str(pr_path),
            "no_cache": True,
            "src_root": str(repo_root),
            "fn": ["indSchedInit", "indSchedStep", "indSchedAdvancePhase", "indSchedCanConcludeProved"],
        },
    ]
    for name, fpath, fsrc, fn_name, old_s, new_s in mutants:
        assert fsrc.count(old_s) == 1, f"mutant anchor count!=1 for {name}: count={fsrc.count(old_s)}"
        jobs.append({
            "id": f"mut:{name}",
            "file": str(fpath),
            "no_cache": True,
            "src_root": str(repo_root),
            "fn": [fn_name],
            "replacements": [{"path": str(fpath), "old": old_s, "new": new_s}],
        })

    manifest = "\n".join(json.dumps(j) for j in jobs) + "\n"
    rb = subprocess.run(
        [sidra, "verify", "--batch", "--json", "--solver", z3_bin, "-"],
        input=manifest,
        capture_output=True,
        text=True,
        timeout=120,
    )
    rows = _unpack_batch_json(rb, jobs)
    for pid in ("pos_bk", "pos_pr"):
        ec, d = rows[pid]
        assert ec == 0 and d["ok"] is True and d["failed"] == 0 and d["unknown"] == 0 and d["proved"] >= 2, (pid, d)
    for name, _fpath, _fsrc, _fn, _o, _n in mutants:
        ec, d = rows[f"mut:{name}"]
        assert ec == 1 and d["ok"] is False and d["failed"] >= 1, (name, d)


def test_verify_wave1_smt_engine(sidra: str, z3_bin: str, repo_root: Path) -> None:
    n_muts = _check_route_kernel_mutants(sidra, z3_bin, repo_root)
    _check_bit_exact_twos_complement_and_coi(sidra, z3_bin)
    _check_protocol_tseitin_counterexample(sidra, z3_bin)
    _check_pool_low_fd_and_wrapper_fallback(sidra, z3_bin)
    _check_pool_stderr_drain_and_hard_cap(sidra, z3_bin)
    _check_guarded_uf_bv_fallback_reverify(sidra, z3_bin)
    _check_same_line_joined_sentinel_rejected(sidra)
    _check_persistent_poller_reuse_and_model_exchange(sidra, z3_bin)
    _check_bv_nia_fallback_and_pinned_bitwuzla(sidra, z3_bin)
    _check_batch_persistent_pool_reuse(sidra, z3_bin)
    _check_batch_low_fd_multi_session_switch(sidra, z3_bin)
    _check_r2_verified_kernel_mutants(sidra, z3_bin, repo_root)
    print(
        f"PASS [verify_wave1_smt_engine]: route_kernel mutants ({n_muts}) + bit-exact QF_LIA/QF_NIA wraparound "
        f"+ COI UF congruence/BV-fallback + Tseitin protocol + z3 -in pool Poller/sentinel/stderr/cap/batch-reuse + BV->NIA fallback verified"
    )


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    sidra_bin = sys.argv[1] if len(sys.argv) > 1 else str(root / "build" / "sidra")
    z3_path = shutil.which("z3") or "/opt/homebrew/bin/z3"
    test_verify_wave1_smt_engine(sidra_bin, z3_path, root)

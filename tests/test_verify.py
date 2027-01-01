#!/usr/bin/env python3
"""End-to-end & adversarial test suite for Sidra contracts (M1) and SMT static verifier (M2)."""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import traceback
from pathlib import Path

_PRINT_LOCK = threading.Lock()


def _safe_print(msg: str, *, file=None) -> None:
    with _PRINT_LOCK:
        print(msg, file=file or sys.stdout, flush=True)


class _TaskScheduler:
    """Collects independent verification tasks with deterministic IDs and weights.

    Supports both full execution (LPT-ordered across a ThreadPoolExecutor) and
    zero-drop, zero-duplicate greedy LPT sharding (`--shard I/N`).
    """

    def __init__(self) -> None:
        self._tasks: list[tuple[int, int, str, object, tuple, dict]] = []

    def submit(self, fn, *args, name: str | None = None, weight: int = 10, **kwargs) -> None:
        tid = len(self._tasks)
        label = name or getattr(fn, "__name__", repr(fn))
        self._tasks.append((tid, weight, label, fn, args, kwargs))

    @property
    def tasks(self) -> list[tuple[int, int, str, object, tuple, dict]]:
        return self._tasks

    def partition(self, shard_total: int) -> list[list[tuple[int, int, str, object, tuple, dict]]]:
        buckets: list[list[tuple[int, int, str, object, tuple, dict]]] = [[] for _ in range(shard_total)]
        loads = [0] * shard_total
        for task in sorted(self._tasks, key=lambda t: (-t[1], t[0])):
            b = min(range(shard_total), key=lambda k: loads[k])
            buckets[b].append(task)
            loads[b] += task[1]
        return buckets


def _parse_shard_spec(spec: str) -> tuple[int, int] | None:
    s = spec.strip()
    if not s:
        return None
    m = re.match(r"^(\d+)/(\d+)$", s)
    if not m:
        raise ValueError(f"invalid shard '{spec}': expected '<index>/<total>' (1-based)")
    idx, total = int(m.group(1)), int(m.group(2))
    if total < 1 or idx < 1 or idx > total:
        raise ValueError(f"invalid shard '{spec}': require 1 <= index <= total")
    return idx, total


def run(
    cmd: list[str],
    env: dict[str, str] | None = None,
    cwd: str | Path | None = None,
    timeout: float | None = None,
) -> subprocess.CompletedProcess[str]:
    if (
        len(cmd) >= 2
        and cmd[1] == "verify"
        and "--timeout" not in cmd
        and "--help" not in cmd
        and "-h" not in cmd
    ):
        # Z3's `--timeout` is wall-clock ms (default 5000ms); give parallel
        # worker runs headroom on heavy 64-bit BV queries (e.g. popcount/rand)
        # without adding any latency to queries that prove quickly.
        cmd = [cmd[0], "verify", "--timeout", "15000", *cmd[2:]]
    return subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, text=True, env=env, cwd=cwd, timeout=timeout)


def _chunk_list(items: list, chunk_size: int) -> list[list]:
    if chunk_size <= 0:
        return [items] if items else []
    return [items[i:i + chunk_size] for i in range(0, len(items), chunk_size)]


def _make_batch_mutation(path: Path, base_text: str, old_s: str, new_s: str, label: str) -> dict:
    """Build an in-memory `replacements` (exact single match) or `overlays` (first-match) spec."""
    cnt = base_text.count(old_s)
    assert cnt >= 1, f"mutant anchor not found for {label}"
    p_str = str(path)
    if cnt == 1:
        return {"replacements": [{"path": p_str, "old": old_s, "new": new_s}]}
    return {"overlays": [{"path": p_str, "content": base_text.replace(old_s, new_s, 1)}]}


def _proto_priority_fn_field(base_text: str, old_s: str) -> dict:
    """Return `{\"fn\": [step_fn]}` when `old_s` lies inside a `protocolStep_<op>` definition.

    Used as an inductive-step action-ordering hint (`--protocol --induction --fn ...`) so the
    mutated action is checked first while still checking all remaining actions if it passes.
    """
    idx = base_text.find(old_s)
    if idx < 0:
        return {}
    matches = list(re.finditer(r"^\s*(?:pub\s+)?(?:verified\s+)?def\s+([A-Za-z0-9_]+)\s*\(", base_text[:idx], re.M))
    if matches and matches[-1].group(1).startswith("protocolStep_"):
        return {"fn": [matches[-1].group(1)]}
    return {}


def _apply_cli_flags_to_batch_job(job: dict, flags: list[str]) -> dict:
    """Translate standard `sidra verify` CLI flag list into JSONL batch job fields."""
    out = dict(job)
    fns: list[str] = list(out.get("fn", []))
    equivs: list[str] = list(out.get("equiv", []))
    allow_unwired: list[str] = list(out.get("allow_unwired", []))
    i = 0
    while i < len(flags):
        a = flags[i]
        if a == "--fn" and i + 1 < len(flags):
            fns.append(flags[i + 1])
            i += 2
        elif a == "--equiv" and i + 1 < len(flags):
            equivs.append(flags[i + 1])
            i += 2
        elif a == "--allow-unwired" and i + 1 < len(flags):
            allow_unwired.append(flags[i + 1])
            i += 2
        elif a.startswith("--allow-unwired="):
            allow_unwired.append(a.split("=", 1)[1])
            i += 1
        elif a == "--src-root" and i + 1 < len(flags):
            out["src_root"] = flags[i + 1]
            i += 2
        elif a == "--timeout" and i + 1 < len(flags):
            out["timeout"] = int(flags[i + 1])
            i += 2
        elif a == "--steps" and i + 1 < len(flags):
            out["steps"] = int(flags[i + 1])
            i += 2
        elif a == "--bound-adt" and i + 1 < len(flags):
            out["bound_adt"] = int(flags[i + 1])
            i += 2
        elif a == "--float-model" and i + 1 < len(flags):
            out["float_model"] = flags[i + 1]
            i += 2
        elif a == "--freestanding":
            out["freestanding"] = True
            i += 1
        elif a == "--no-project":
            out["no_project"] = True
            i += 1
        elif a == "--no-cache":
            out["no_cache"] = True
            i += 1
        elif a == "--no-implicit":
            out["no_implicit"] = True
            i += 1
        elif a == "--protocol":
            out["protocol"] = True
            i += 1
        elif a == "--induction":
            out["induction"] = True
            i += 1
        elif a == "--no-vacuity":
            out["no_vacuity"] = True
            i += 1
        elif a == "--all":
            out["all"] = True
            i += 1
        elif a == "--check-wired":
            out["check_wired"] = True
            i += 1
        elif a == "--allow-pub-unwired":
            out["allow_pub_unwired"] = True
            i += 1
        else:
            raise ValueError(f"Unsupported verify CLI flag for batch job: {a!r} in {flags!r}")
    if fns:
        out["fn"] = fns
    if equivs:
        out["equiv"] = equivs
    if allow_unwired:
        out["allow_unwired"] = allow_unwired
    return out


def _run_verify_batch(
    sidra: str,
    z3_bin: str,
    jobs: list[dict],
    *,
    common_flags: list[str] | None = None,
    cwd: str | Path | None = None,
    env: dict[str, str] | None = None,
    timeout: float | None = None,
    allow_error_ids: set[str] | frozenset[str] | None = None,
) -> dict[str, tuple[int, dict]]:
    """Run multiple `sidra verify` jobs in one process via `sidra verify --batch --json -`.

    Enforces strict batch envelope & exit-code consistency and rejects `result.error`
    wrappers by default so frontend/type/parse errors can never masquerade as verification
    refutations. Pass `allow_error_ids` only for jobs that explicitly assert an error wrapper.
    """
    assert jobs, "_run_verify_batch requires at least one job"
    expected_ids = [j["id"] for j in jobs]
    assert len(set(expected_ids)) == len(expected_ids), f"duplicate requested batch job ids: {expected_ids}"
    allowed_errors = set(allow_error_ids or ())
    cmd = [sidra, "verify", "--batch", "--json", "--solver", z3_bin]
    c_flags = list(common_flags or [])
    if "--timeout" not in c_flags:
        cmd.extend(["--timeout", "15000"])
    cmd.extend(c_flags)
    cmd.append("-")
    manifest = "\n".join(json.dumps(j, separators=(",", ":")) for j in jobs) + "\n"
    r = subprocess.run(
        cmd,
        input=manifest,
        capture_output=True,
        text=True,
        env=env,
        cwd=cwd,
        timeout=timeout,
    )
    assert r.returncode in (0, 1), (
        f"verify --batch exited abnormally (rc={r.returncode}):\nstdout:\n{r.stdout[:2000]}\nstderr:\n{r.stderr[:2000]}"
    )
    assert r.stdout.strip().startswith("{"), (
        f"verify --batch produced non-JSON output (rc={r.returncode}):\nstdout:\n{r.stdout[:2000]}\nstderr:\n{r.stderr[:2000]}"
    )
    payload = json.loads(r.stdout)
    assert payload.get("batch") is True and payload.get("total") == len(jobs), (
        f"verify --batch summary mismatch: expected total={len(jobs)}, got {payload}"
    )
    results = payload.get("results")
    assert isinstance(results, list) and len(results) == len(jobs), (
        f"verify --batch results length mismatch: {len(results) if isinstance(results, list) else type(results)} != {len(jobs)}"
    )
    got_ids = [item.get("id") for item in results]
    assert got_ids == expected_ids, f"verify --batch result id/order mismatch: {got_ids} != {expected_ids}"
    passed_cnt = 0
    failed_cnt = 0
    out: dict[str, tuple[int, dict]] = {}
    for item in results:
        jid = item["id"]
        assert jid not in out, f"duplicate verify --batch job id: {jid}"
        raw_ec = item.get("exit_code")
        assert isinstance(raw_ec, int) and not isinstance(raw_ec, bool) and raw_ec in (0, 1), (
            f"unexpected verify --batch item exit_code={raw_ec!r} for {jid!r}: {item}"
        )
        ec = raw_ec
        res_obj = item.get("result")
        assert isinstance(res_obj, dict), f"missing verify --batch result object for {jid!r}: {item}"
        raw_ok = res_obj.get("ok")
        assert isinstance(raw_ok, bool) and raw_ok is (ec == 0), (
            f"verify --batch ok/exit_code mismatch for {jid!r}: ec={ec}, result={res_obj}"
        )
        if "error" in res_obj:
            err_msg = res_obj["error"]
            assert jid in allowed_errors and isinstance(err_msg, str) and err_msg != "", (
                f"unexpected verify --batch item error for {jid!r} (not in allow_error_ids or empty): {err_msg!r}\nresult={res_obj}"
            )
        else:
            assert isinstance(res_obj.get("obligations"), list), (
                f"verify --batch non-error item missing obligations list for {jid!r}: {res_obj}"
            )
        if ec == 0:
            passed_cnt += 1
        else:
            failed_cnt += 1
        out[jid] = (ec, res_obj)
    assert payload.get("passed") == passed_cnt and payload.get("failed") == failed_cnt, (
        f"verify --batch tally mismatch: summary=({payload.get('passed')},{payload.get('failed')}) vs actual=({passed_cnt},{failed_cnt})"
    )
    assert isinstance(payload.get("ok"), bool) and payload["ok"] is (failed_cnt == 0), (
        f"verify --batch top-level ok mismatch: ok={payload.get('ok')!r}, failed={failed_cnt}"
    )
    expected_rc = 0 if failed_cnt == 0 else 1
    assert r.returncode == expected_rc, (
        f"verify --batch process rc={r.returncode} disagrees with summary expected_rc={expected_rc} "
        f"(passed={passed_cnt}, failed={failed_cnt}):\nstderr:\n{r.stderr[:2000]}"
    )
    return out


def fn_ir_block(ir_text: str, fn_name: str) -> str:
    start = -1
    for marker in (f"@__sdr_fn_{fn_name}(", f"@\"__sdr_fn_{fn_name}\"(", f"@{fn_name}("):
        pos = 0
        while True:
            idx = ir_text.find(marker, pos)
            if idx == -1:
                break
            line_start = ir_text.rfind("\n", 0, idx) + 1
            if ir_text[line_start:idx].startswith("define "):
                start = line_start
                break
            pos = idx + 1
        if start != -1:
            break
    assert start != -1, f"definition of @{fn_name} not found in IR"
    end = ir_text.find("\n}", start)
    assert end != -1, f"end of @{fn_name} not found in IR"
    return ir_text[start:end + 2]


# Note: concurrent.futures already imported at top.


def _run_m1(sidra: str, sidra_abs: str, runtime: str, runtime_abs: str, repo_root: Path) -> None:
    with tempfile.TemporaryDirectory(prefix="sidra_verify_sec_") as td:
        tmp = Path(td)
        # 1. M1: Direct & transitive purity checking
        # ------------------------------------------------------------------
        # A deep chain feeds both sides of a diamond and a call cycle.
        # Only the leaf changes, so the cached check must also clear stale taint.
        chain = tmp / "chain.sdr"
        defs = [f"def f{i}(x: Int): Int = f{i+1}(x)" for i in range(4000)]
        defs += [
            "def left(x: Int): Int = f0(x)",
            "def right(x: Int): Int = f0(x)",
            "def a(x: Int): Int = if (x == 0) left(x) else b(x - 1)",
            "def b(x: Int): Int = if (x == 0) right(x) else a(x - 1)",
            "def useIt(x: Int): Int\n    requires a(x) >= 0\n= x",
        ]
        for reverse in (False, True):
            for dirty in (True, False):
                leaf = '{ printLn("end"); x }' if dirty else "x"
                lines = [*defs, f"def f4000(x: Int): Int = {leaf}"]
                chain.write_text("\n".join(reversed(lines) if reverse else lines) + "\n", encoding="utf-8")
                r = run([sidra, "check", "--no-project", str(chain)])
                if dirty:
                    assert r.returncode != 0 and "Purity error" in r.stderr, r.stderr
                else:
                    assert r.returncode == 0, r.stderr

        # Taking a function value does not run it, but these builtins do.
        side = 'def side(i: Int): Int = { printLn("side"); i }\n'
        for name, helper, spec in [
            ("direct", side, "immArrayLen(parTabulate(x, side))"),
            ("named", side + "def via(n: Int): Int = immArrayLen(parTabulate(n, side))", "via(x)"),
            ("lambda", side + "def via(n: Int): Int = immArrayLen(parTabulate(n, (i: Int) -> side(i)))", "via(x)"),
            ("stack", "use sys.ffi.withStack\n" + side + "def via(n: Int): Int = withStack(8, p -> side(n))", "via(x)"),
            ("empty", "use std.conc.{MVar, mvarEmpty}\n"
                      "def via(n: Int): Int = { let m: MVar Int = mvarEmpty(); n }", "via(x)"),
        ]:
            source = tmp / f"callback_{name}.sdr"
            source.write_text(f"{helper}\ndef probe(x: Int): Int\n    requires {spec} == x\n= x\n", encoding="utf-8")
            r = run([sidra, "check", "--no-project", "--no-cache", str(source)])
            assert r.returncode != 0 and "Purity error" in r.stderr, (name, r.stderr)

        # Multiple edges to the same callee and a wide fanout must retain
        # a single impure leaf, including when its cached summary changes.
        fan = tmp / "fan.sdr"
        calls = "".join(f"let _ = h{i}(x); let _ = h0(x);\n" for i in range(1000))
        for dirty in (False, True):
            helpers = "".join(f"def h{i}(x: Int): Int = x\n" for i in range(999))
            leaf = '{ printLn("side"); x }' if dirty else "x"
            fan.write_text(helpers + f"def h999(x: Int): Int = {leaf}\n"
                           f"def many(x: Int): Int = {{ {calls}x }}\n"
                           "def probe(x: Int): Int\n    requires many(x) == x\n= x\n", encoding="utf-8")
            r = run([sidra, "check", "--no-project", str(fan)])
            assert (r.returncode != 0) == dirty, r.stderr
            if dirty:
                assert "Purity error" in r.stderr, r.stderr

        impure_direct = tmp / "impure_direct.sdr"
        impure_direct.write_text(
            "def bad(x: Int): Int\n"
            "    requires { printLn(\"side effect\"); x > 0 }\n"
            "= x\n"
            "def main() = ()\n",
            encoding="utf-8",
        )
        r = run([sidra, "check", str(impure_direct)])
        assert r.returncode != 0 and "Purity error" in r.stderr, f"expected direct purity error:\n{r.stderr}"

        impure_trans = tmp / "impure_trans.sdr"
        impure_trans.write_text(
            "def bump(c: Cell Int): Bool = { cellSet(c, cellGet(c) + 1); true }\n"
            "def bad(c: Cell Int): Int\n"
            "    requires bump(c)\n"
            "= cellGet(c)\n"
            "def main() = ()\n",
            encoding="utf-8",
        )
        r = run([sidra, "check", str(impure_trans)])
        assert r.returncode != 0 and "Purity error" in r.stderr, f"expected transitive purity error:\n{r.stderr}"

        impure_extern = tmp / "impure_extern.sdr"
        impure_extern.write_text(
            "extern \"sdr_sys_getpid\" def c_pid(): Int\n"
            "def bad(x: Int): Int\n"
            "    requires c_pid() > 0\n"
            "= x\n"
            "def main() = ()\n",
            encoding="utf-8",
        )
        r = run([sidra, "check", str(impure_extern)])
        assert r.returncode != 0 and "Purity error" in r.stderr, f"expected extern purity error:\n{r.stderr}"

        impure_concept = tmp / "impure_concept.sdr"
        impure_concept.write_text(
            "concept Sneaky a { def sneak(x: a): Bool }\n"
            "instance Sneaky (Cell Int) {\n"
            "    def sneak(c: Cell Int): Bool = { cellSet(c, cellGet(c) + 1); true }\n"
            "}\n"
            "def f(c: Cell Int): Int\n"
            "    requires sneak(c)\n"
            "= cellGet(c)\n"
            "def main() = ()\n",
            encoding="utf-8",
        )
        r = run([sidra, "check", str(impure_concept)])
        assert r.returncode != 0 and "Purity error" in r.stderr, f"expected concept instance purity error:\n{r.stderr}"
        print("PASS [contracts_purity_direct_transitive_extern_concept]")

        # ------------------------------------------------------------------
        # 2. M1: Type checking & internal __sdr_* symbols are NOT exposed to user code
        # ------------------------------------------------------------------
        bad_ty = tmp / "bad_ty.sdr"
        bad_ty.write_text(
            "def bad(x: Int): Int\n"
            "    requires x + 1\n"
            "= x\n"
            "def main() = ()\n",
            encoding="utf-8",
        )
        r = run([sidra, "check", str(bad_ty)])
        assert r.returncode != 0, "expected type error on non-Bool requires"

        bad_internal = tmp / "bad_internal.sdr"
        bad_internal.write_text(
            "def main() = __sdr_contract_fail(\"nope\")\n",
            encoding="utf-8",
        )
        r = run([sidra, "check", str(bad_internal)])
        assert r.returncode != 0, "user code must not be able to call internal __sdr_contract_fail"

        bad_internal_dollar = tmp / "bad_internal_dollar.sdr"
        bad_internal_dollar.write_text(
            "def main() = $gs$contract_fail(\"nope\")\n",
            encoding="utf-8",
        )
        r = run([sidra, "check", str(bad_internal_dollar)])
        assert r.returncode != 0, "user code must not be able to call internal $gs$contract_fail"
        print("PASS [contracts_typecheck_and_no_internal_leak]")

        # ------------------------------------------------------------------
        # 3. M1: --contracts=erase vs --contracts=check, `?` early return, while clause order, strict decreases, instance & extern contracts
        # ------------------------------------------------------------------
        rt_try = tmp / "rt_try_ensures.sdr"
        rt_try.write_text(
            "use std.result.{Result, Ok, Err}\n"
            "def failOnZero(x: Int): Result Int String = if (x == 0) Err(\"zero\") else Ok(x)\n"
            "def wrap(x: Int): Result Int String\n"
            "    ensures r -> match r { Ok(_) -> true, Err(_) -> false }\n"
            "= {\n"
            "    let v = failOnZero(x)?;\n"
            "    Ok(v + 1)\n"
            "}\n"
            "def main() = match wrap(0) { Ok(_) -> printLn(\"ok\"), Err(_) -> printLn(\"err\") }\n",
            encoding="utf-8",
        )
        bin_try_chk = tmp / "rt_try_chk"
        r = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(bin_try_chk), str(rt_try)])
        assert r.returncode == 0, f"rt_try build failed: {r.stderr}"
        r = run([str(bin_try_chk)])
        assert r.returncode != 0 and "Contract error: ensures violated" in r.stderr, f"`?` early return must trigger ensures check:\n{r.stderr}"

        # While with `decreases` before `invariant` + runtime strict decrease failure
        rt_while_dec = tmp / "rt_while_dec.sdr"
        rt_while_dec.write_text(
            "def stuck(n: Int): Void = {\n"
            "    let i = cellNew(0);\n"
            "    while (cellGet(i) < n)\n"
            "        decreases n - cellGet(i)\n"
            "        invariant cellGet(i) >= 0\n"
            "    {\n"
            "        ()\n"
            "    }\n"
            "}\n"
            "def main() = stuck(1)\n",
            encoding="utf-8",
        )
        bin_wd = tmp / "rt_while_dec"
        r = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(bin_wd), str(rt_while_dec)])
        assert r.returncode == 0, f"rt_while_dec build failed: {r.stderr}"
        r = run([str(bin_wd)])
        assert r.returncode != 0 and "Contract error: decreases violated" in r.stderr, f"non-decreasing loop must fail under --contracts=check:\n{r.stderr}"

        # Instance method & extern export contracts parse and check
        inst_ext = tmp / "inst_ext.sdr"
        inst_ext.write_text(
            "concept Pos a { def pos(x: a): Int }\n"
            "instance Pos Int {\n"
            "    def pos(x: Int): Int\n"
            "        requires x >= 0\n"
            "        ensures r -> r >= 0\n"
            "    = x\n"
            "}\n"
            "pub extern \"my_pos_inc\" def posInc(x: Int): Int\n"
            "    requires x >= 0\n"
            "    requires x < 100\n"
            "    ensures r -> r > x\n"
            "= x + 1\n"
            "def main() = ()\n",
            encoding="utf-8",
        )
        r = run([sidra, "check", str(inst_ext)])
        assert r.returncode == 0, f"instance/extern contracts check failed:\n{r.stderr}"

        # sidra run script cache must NOT leak erase binary into --contracts=check
        rt_fail = tmp / "rt_fail.sdr"
        rt_fail.write_text(
            "use std.str.intToStr\n"
            "def onlyPos(x: Int): Int\n"
            "    requires x > 0\n"
            "= x + 1\n"
            "def main() = printLn(intToStr(onlyPos(-5)))\n",
            encoding="utf-8",
        )
        r_e = run([sidra, "run", "--runtime", runtime, str(rt_fail)])
        assert r_e.returncode == 0 and r_e.stdout.strip() == "-4", f"sidra run erase failed: {r_e.stdout} {r_e.stderr}"
        r_c = run([sidra, "run", "--contracts=check", "--runtime", runtime, str(rt_fail)])
        assert r_c.returncode != 0 and "Contract error: requires violated" in r_c.stderr, f"sidra run --contracts=check leaked erase cache:\n{r_c.stdout}\n{r_c.stderr}"

        # Project-mode `sidra.toml` whole-project cache must NOT leak erase binary into --contracts=check
        proj_dir = tmp / "proj_cache_test"
        (proj_dir / "src").mkdir(parents=True)
        (proj_dir / "sidra.toml").write_text('name = "proj_cache_test"\nversion = "0.1.0"\n', encoding="utf-8")
        (proj_dir / "src" / "main.sdr").write_text(
            "use std.str.intToStr\n"
            "def onlyPos(x: Int): Int\n"
            "    requires x > 0\n"
            "= x + 1\n"
            "def main() = printLn(intToStr(onlyPos(-5)))\n",
            encoding="utf-8",
        )
        sidra_abs = str(Path(sidra).resolve())
        runtime_abs = str(Path(runtime).resolve())
        r_pe = subprocess.run([sidra_abs, "run", "--runtime", runtime_abs], cwd=proj_dir, capture_output=True, text=True)
        assert r_pe.returncode == 0 and r_pe.stdout.strip() == "-4", f"project sidra run erase failed:\n{r_pe.stdout}\n{r_pe.stderr}"
        r_pc = subprocess.run([sidra_abs, "run", "--contracts=check", "--runtime", runtime_abs], cwd=proj_dir, capture_output=True, text=True)
        assert r_pc.returncode != 0 and "Contract error: requires violated" in r_pc.stderr, f"project sidra run --contracts=check leaked whole-project erase cache:\n{r_pc.stdout}\n{r_pc.stderr}"

        # --contracts=check with --dump-core and --target js
        core_out = tmp / "rt_fail.sdrcore"
        r_dc = run([sidra, "--contracts=check", "--dump-core", str(core_out), "-e", "-o", str(tmp / "rt_fail.ll"), str(rt_fail)])
        assert r_dc.returncode == 0 and core_out.exists(), f"--contracts=check --dump-core failed:\n{r_dc.stderr}"
        js_out = tmp / "rt_fail.mjs"
        r_js = run([sidra, "--contracts=check", "--target", "js", "--no-dts", "-o", str(js_out), str(rt_fail)])
        assert r_js.returncode == 0 and "Contract error:" in js_out.read_text(encoding="utf-8"), f"--contracts=check --target js failed:\n{r_js.stderr}"

        # sidra fmt preserves 2-space contract indent & `ensures r ->` idempotently
        fmt_src = tmp / "fmt_contracts.sdr"
        fmt_src.write_text(
            "pub def clampNonNeg(x: Int): Int\n"
            "  requires x > -100\n"
            "  ensures r -> r >= 0\n"
            "= if (x < 0) 0 else x\n",
            encoding="utf-8",
            newline="\n",
        )
        r_fmt = run([sidra, "fmt", "--stdout", str(fmt_src)])
        assert r_fmt.returncode == 0, f"fmt failed: {r_fmt.stderr}"
        assert "  requires x > -100\n  ensures r -> r >= 0\n" in r_fmt.stdout, f"fmt mangled contracts:\n{r_fmt.stdout}"
        r_fmt_chk = run([sidra, "fmt", "--check", str(fmt_src)])
        assert r_fmt_chk.returncode == 0, f"fmt not idempotent on contracts:\n{r_fmt.stdout}"

        # Paired deep tail-recursion regression under `-O2 --contracts=check`:
        # `hasSelfTailCall` must stop at `TmMakeCls` to match `rewriteTailSelfCalls`
        # so local-closure tail recursion keeps LLVM `tail call` TCO (no 1-trip while wrap),
        # while direct tail recursion without a closure rewrites cleanly to a loop.
        deep_cls = tmp / "deep_tail_cls.sdr"
        deep_cls.write_text(
            "use std.str.intToStr\n\n"
            "def down(n: Int): Int\n"
            "    requires n >= 0\n"
            "= {\n"
            "    let step = (x: Int) -> x - 1;\n"
            "    if (n == 0) 0 else down(step(n))\n"
            "}\n\n"
            "def main(): Void = printLn(intToStr(down(2000000)))\n",
            encoding="utf-8",
            newline="\n",
        )
        deep_cls_ll = tmp / "deep_tail_cls.ll"
        r_dcl = run([sidra, "--no-project", "--no-cache", "-O2", "--contracts=check", "-e", "-o", str(deep_cls_ll), str(deep_cls)])
        assert r_dcl.returncode == 0, f"deep_tail_cls IR failed:\n{r_dcl.stderr}"
        dcl_ir = deep_cls_ll.read_text(encoding="utf-8")
        assert "tail call" in dcl_ir, f"deep_tail_cls lost LLVM tail call TCO under --contracts=check:\n{dcl_ir}"
        deep_cls_bin = tmp / ("deep_tail_cls" + (".exe" if os.name == "nt" else ""))
        r_dcb = run([sidra, "--no-project", "--no-cache", "-O2", "--contracts=check", "--runtime", runtime, "-o", str(deep_cls_bin), str(deep_cls)])
        assert r_dcb.returncode == 0, f"deep_tail_cls build failed:\n{r_dcb.stderr}"
        r_dcr = run([str(deep_cls_bin)])
        assert r_dcr.returncode == 0 and r_dcr.stdout.strip() == "0", (
            f"deep_tail_cls failed (stack overflow?): rc={r_dcr.returncode} out={r_dcr.stdout!r} err={r_dcr.stderr!r}"
        )

        deep_dir = tmp / "deep_tail_direct.sdr"
        deep_dir.write_text(
            "use std.str.intToStr\n\n"
            "def downDirect(n: Int): Int\n"
            "    requires n >= 0\n"
            "= if (n == 0) 0 else downDirect(n - 1)\n\n"
            "def main(): Void = printLn(intToStr(downDirect(2000000)))\n",
            encoding="utf-8",
            newline="\n",
        )
        deep_dir_ll = tmp / "deep_tail_direct.ll"
        r_ddl = run([sidra, "--no-project", "--no-cache", "-O2", "--contracts=check", "-e", "-o", str(deep_dir_ll), str(deep_dir)])
        assert r_ddl.returncode == 0, f"deep_tail_direct IR failed:\n{r_ddl.stderr}"
        ddl_ir = deep_dir_ll.read_text(encoding="utf-8")
        dd_def = re.search(r"define [^\n]*@[^\n]*downDirect\([^\n]*\n(.*?)\n\}", ddl_ir, re.S)
        assert dd_def is not None and "downDirect(" not in dd_def.group(1), (
            f"deep_tail_direct should rewrite to a loop without self-call:\n{dd_def.group(0) if dd_def else ddl_ir}"
        )
        deep_dir_bin = tmp / ("deep_tail_direct" + (".exe" if os.name == "nt" else ""))
        r_ddb = run([sidra, "--no-project", "--no-cache", "-O2", "--contracts=check", "--runtime", runtime, "-o", str(deep_dir_bin), str(deep_dir)])
        assert r_ddb.returncode == 0, f"deep_tail_direct build failed:\n{r_ddb.stderr}"
        r_ddr = run([str(deep_dir_bin)])
        assert r_ddr.returncode == 0 and r_ddr.stdout.strip() == "0", (
            f"deep_tail_direct failed: rc={r_ddr.returncode} out={r_ddr.stdout!r} err={r_ddr.stderr!r}"
        )

        # sidra doc displays contracts
        r_doc = run([sidra, "doc", str(fmt_src)])
        assert r_doc.returncode == 0 and "requires x > -100" in r_doc.stdout and "ensures r -> r >= 0" in r_doc.stdout, f"sidra doc missing contracts:\n{r_doc.stdout}"
        print("PASS [contracts_runtime_try_while_cache_dump_js_fmt_doc]")


def _run_m2(sidra: str, sidra_abs: str, runtime: str, runtime_abs: str, repo_root: Path, z3_bin: str) -> None:
    with tempfile.TemporaryDirectory(prefix="sidra_verify_sec_") as td:
        tmp = Path(td)
        # 4a. Proved suite (overflow-safe under BitVec32!)
        ok_verify = tmp / "ok_verify.sdr"
        ok_verify.write_text(
            "def safeDiv(a: Int, b: Int): Int\n"
            "    requires b != 0\n"
            "= a / b\n"
            "\n"
            "def clampNonNeg(x: Int): Int\n"
            "    ensures r -> r >= 0\n"
            "= if (x < 0) 0 else x\n"
            "\n"
            "def callModular(x: Int): Int\n"
            "    ensures r -> r >= 0\n"
            "= {\n"
            "    let y = clampNonNeg(x);\n"
            "    assert(y >= 0);\n"
            "    let _ = safeDiv(y, 2);\n"
            "    y\n"
            "}\n"
            "\n"
            "def fillArray(arr: MutArray Int): Void = {\n"
            "    let n = arrayLen(arr);\n"
            "    let i = cellNew(0);\n"
            "    while (cellGet(i) < n)\n"
            "        invariant 0 <= cellGet(i) && cellGet(i) <= n\n"
            "        decreases n - cellGet(i)\n"
            "    {\n"
            "        arraySet(arr, cellGet(i), 1);\n"
            "        cellSet(i, cellGet(i) + 1)\n"
            "    }\n"
            "}\n"
            "\n"
            "def countDown(n: Int): Int\n"
            "    requires n >= 0\n"
            "    decreases n\n"
            "    ensures r -> r == 0\n"
            "= if (n == 0) 0 else countDown(n - 1)\n"
            "\n"
            "def main() = ()\n",
            encoding="utf-8",
        )
        r = run([sidra, "verify", "--solver", z3_bin, str(ok_verify)])
        assert r.returncode == 0 and "VERIFIED:" in r.stdout, f"expected VERIFIED:\n{r.stdout}\n{r.stderr}"
        r_json = run([sidra, "verify", "--json", "--solver", z3_bin, str(ok_verify)])
        assert r_json.returncode == 0
        payload = json.loads(r_json.stdout)
        assert payload["ok"] is True and payload["failed"] == 0 and payload["unknown"] == 0 and payload["proved"] >= 10, f"unexpected json: {payload}"
        print(f"PASS [smt_verify_proved]: {payload['proved']} obligations proved across {payload['functions']} functions")

        # 4a-bis. ADT & match precision suite (5a: branch let facts, 5b: tag range + repeated match + Option Bool, 5c: custom data)
        adt_verify = tmp / "adt_verify.sdr"
        adt_verify.write_text(
            "use std.option.{Option, Some, None}\n"
            "data Pair { MkPair(Int, Int) }\n"
            "\n"
            "def matchLetBranch(x: Int): Int\n"
            "    ensures r -> r == 11\n"
            "= match Some(x) {\n"
            "    Some(_) -> { let y = 10 + 1; y },\n"
            "    None -> 11,\n"
            "}\n"
            "\n"
            "def matchTagRangeAndRepeat(x: Option Int): Void = {\n"
            "    let a = match x { Some(_) -> 1, None -> 0 };\n"
            "    let b = match x { None -> 0, Some(_) -> 1 };\n"
            "    assert(a == b);\n"
            "    match x {\n"
            "        Some(u) -> match x {\n"
            "            Some(v) -> assert(u == v),\n"
            "            None -> (),\n"
            "        },\n"
            "        None -> (),\n"
            "    }\n"
            "}\n"
            "\n"
            "def matchOptionBool(ob: Option Bool): Int\n"
            "    ensures r -> r == 1\n"
            "= match ob {\n"
            "    Some(b) -> if (b) 1 else 1,\n"
            "    None -> 1,\n"
            "}\n"
            "\n"
            "def customDataPair(): Void = {\n"
            "    let p = MkPair(3, 4);\n"
            "    let s = match p { MkPair(a, b) -> a + b };\n"
            "    assert(s == 7)\n"
            "}\n"
            "\n"
            "def main() = ()\n",
            encoding="utf-8",
        )
        r_adt = run([sidra, "verify", "--solver", z3_bin, str(adt_verify)])
        assert r_adt.returncode == 0 and "VERIFIED:" in r_adt.stdout, f"ADT/match precision suite failed:\n{r_adt.stdout}\n{r_adt.stderr}"
        print("PASS [smt_verify_adt_match_precision]")

        # 4b. Adversarial soundness suite (all MUST fail or return unknown, NEVER vacuous VERIFIED!)
        adversarial_cases = [
            (
                "p0_1_match_ensures_false",
                "use std.option.{Option, Some, None}\n"
                "def f(x: Int): Option Int\n"
                "    ensures res -> match res { Some(_) -> false, None -> false }\n"
                "= Some(x)\n"
                "def main() = ()\n",
            ),
            (
                "p0_1_match_subexpr_assert_div0",
                "use std.option.{Option, Some, None}\n"
                "def f(x: Option Int): Int = match x { Some(v) -> { assert(false); v / 0 }, None -> 1 / 0 }\n"
                "def main() = ()\n",
            ),
            (
                "p0_1_float_assert_no_vacuous_pass",
                "def f(): Void = assert(1.0 == 2.0)\n"
                "def main() = ()\n",
            ),
            (
                "p0_1_contract_wf_div0",
                "def f(x: Int): Int\n"
                "    requires 1 / 0 == 0\n"
                "= x\n"
                "def main() = ()\n",
            ),
            (
                "p0_2_i32_overflow",
                "def brokenOverflow(x: Int): Int\n"
                "    requires x > 0\n"
                "    ensures r -> r > 0\n"
                "= x + 1\n"
                "def main() = ()\n",
            ),
            (
                "p0_2_truncating_rem_neg_index",
                "def badModIdx(arr: ImmArray Int, x: Int): Int\n"
                "    requires immArrayLen(arr) == 4\n"
                "= immArrayGet(arr, x % 4)\n"
                "def main() = ()\n",
            ),
            (
                "p0_3_if_mutarray_merge",
                "def f(): Void = {\n"
                "    let a = arrayNew(2, 0);\n"
                "    if (true) arraySet(a, 0, 42) else arraySet(a, 0, 42);\n"
                "    assert(arrayGet(a, 0) == 0)\n"
                "}\n"
                "def main() = ()\n",
            ),
            (
                "p0_3_while_mutarray_havoc",
                "def f(): Void = {\n"
                "    let a = arrayNew(2, 0);\n"
                "    let i = cellNew(0);\n"
                "    while (cellGet(i) < 1)\n"
                "        invariant 0 <= cellGet(i) && cellGet(i) <= 1\n"
                "    {\n"
                "        arraySet(a, 0, 99);\n"
                "        cellSet(i, cellGet(i) + 1)\n"
                "    };\n"
                "    assert(arrayGet(a, 0) == 0)\n"
                "}\n"
                "def main() = ()\n",
            ),
            (
                "p0_4_cell_param_precond",
                "def needPosCell(c: Cell Int): Int\n"
                "    requires cellGet(c) >= 0\n"
                "= cellGet(c)\n"
                "def caller(): Int = {\n"
                "    let c = cellNew(-5);\n"
                "    needPosCell(c)\n"
                "}\n"
                "def main() = ()\n",
            ),
            (
                "p0_4_cell_callee_mutation_havoc",
                "def bump(c: Cell Int): Void = cellSet(c, cellGet(c) + 1)\n"
                "def caller(): Void = {\n"
                "    let c = cellNew(0);\n"
                "    bump(c);\n"
                "    assert(cellGet(c) == 0)\n"
                "}\n"
                "def main() = ()\n",
            ),
            (
                "p0_4_shadowed_cell_binding",
                "def f(): Void = {\n"
                "    let x = cellNew(10);\n"
                "    { let x = cellNew(99); cellSet(x, 100) };\n"
                "    assert(cellGet(x) == 100)\n"
                "}\n"
                "def main() = ()\n",
            ),
            (
                "p0_4_aliased_cell_mutation",
                "def f(): Void = {\n"
                "    let c1 = cellNew(0);\n"
                "    let c2 = c1;\n"
                "    cellSet(c2, 42);\n"
                "    assert(cellGet(c1) == 0)\n"
                "}\n"
                "def main() = ()\n",
            ),
            (
                "p0_5_mutual_recursion_decreases",
                "def ping(n: Int): Int\n"
                "    requires n >= 0\n"
                "    decreases n\n"
                "= pong(n)\n"
                "def pong(n: Int): Int = ping(n)\n"
                "def main() = ()\n",
            ),
            (
                "p1_3_uninstantiated_poly_fn",
                "pub def badPoly(xs: ImmArray a, i: Int): a = immArrayGet(xs, i)\n"
                "def main() = ()\n",
            ),
            (
                "r2_p0_mut_param_aliasing",
                "def overwriteSecond(a: Cell Int, b: Cell Int): Void\n"
                "    ensures cellGet(a) == 10\n"
                "= {\n"
                "    cellSet(a, 10);\n"
                "    cellSet(b, 99)\n"
                "}\n"
                "def callerExploit(): Void = {\n"
                "    let c = cellNew(0);\n"
                "    overwriteSecond(c, c);\n"
                "    assert(cellGet(c) == 10)\n"
                "}\n"
                "def main() = ()\n",
            ),
            (
                "r2_p0_instance_method_verified",
                "concept Bad a { def bad(x: a): Int }\n"
                "instance Bad Int {\n"
                "    def bad(x: Int): Int\n"
                "        ensures r -> false\n"
                "    = x / 0\n"
                "}\n"
                "def main() = { let _ = bad(5); () }\n",
            ),
            (
                "s1_bad_shift32_unmasked",
                "def badShift32(x: Int): Int\n"
                "    requires x == 32\n"
                "    ensures r -> r == 0\n"
                "= 1 << x\n"
                "def main() = ()\n",
            ),
            (
                "s1_bad_shift64_unmasked",
                "def badShift64(x: Int): Int64\n"
                "    requires x == 64\n"
                "    ensures r -> r == intToI64(0)\n"
                "= intToI64(1) << x\n"
                "def main() = ()\n",
            ),
            (
                "s2_short_circuit_and_no_side_effect",
                "def f(): Void = {\n"
                "    let c = cellNew(0);\n"
                "    let _ = false && { cellSet(c, 42); true };\n"
                "    assert(cellGet(c) == 42)\n"
                "}\n"
                "def main() = ()\n",
            ),
            (
                "s2_short_circuit_or_no_side_effect",
                "def f(): Void = {\n"
                "    let c = cellNew(0);\n"
                "    let _ = true || { cellSet(c, 42); false };\n"
                "    assert(cellGet(c) == 42)\n"
                "}\n"
                "def main() = ()\n",
            ),
            (
                "s3_float_nan_eq_unmodeled",
                "def nanEq(x: Float): Bool\n"
                "    ensures r -> r\n"
                "= x == x\n"
                "def main() = ()\n",
            ),
            (
                "s4_while_let_alias_cell_mutation",
                "def f(): Void = {\n"
                "    let c = cellNew(0);\n"
                "    let i = cellNew(0);\n"
                "    while (cellGet(i) < 1)\n"
                "        invariant 0 <= cellGet(i) && cellGet(i) <= 1\n"
                "    {\n"
                "        let alias = c;\n"
                "        cellSet(alias, 99);\n"
                "        cellSet(i, cellGet(i) + 1)\n"
                "    };\n"
                "    assert(cellGet(c) == 0)\n"
                "}\n"
                "def main() = ()\n",
            ),
            (
                "s4_while_match_alias_cell_mutation",
                "use std.option.{Option, Some, None}\n"
                "def f(): Void = {\n"
                "    let c = cellNew(0);\n"
                "    let i = cellNew(0);\n"
                "    while (cellGet(i) < 1)\n"
                "        invariant 0 <= cellGet(i) && cellGet(i) <= 1\n"
                "    {\n"
                "        match Some(c) {\n"
                "            Some(alias) -> cellSet(alias, 99),\n"
                "            None -> (),\n"
                "        };\n"
                "        cellSet(i, cellGet(i) + 1)\n"
                "    };\n"
                "    assert(cellGet(c) == 0)\n"
                "}\n"
                "def main() = ()\n",
            ),
            (
                "s4_while_cond_side_effect",
                "def f(): Void = {\n"
                "    let c = cellNew(0);\n"
                "    let i = cellNew(0);\n"
                "    while ({ cellSet(c, 99); cellGet(i) < 1 })\n"
                "        invariant 0 <= cellGet(i) && cellGet(i) <= 1\n"
                "    {\n"
                "        cellSet(i, cellGet(i) + 1)\n"
                "    };\n"
                "    assert(cellGet(c) == 0)\n"
                "}\n"
                "def main() = ()\n",
            ),
        ]

        for name, code in adversarial_cases:
            f = tmp / f"{name}.sdr"
            f.write_text(code, encoding="utf-8")
            rj = run([sidra, "verify", "--json", "--solver", z3_bin, str(f)])
            assert rj.returncode == 1, f"adversarial case [{name}] MUST fail (exit 1), got {rj.returncode}:\n{rj.stdout}\n{rj.stderr}"
            jp = json.loads(rj.stdout)
            assert jp["ok"] is False and (jp["failed"] + jp["unknown"]) > 0, f"adversarial case [{name}] vacuously passed: {jp}"
        print(f"PASS [smt_verify_adversarial]: all {len(adversarial_cases)} soundness counterexamples rejected")

        # Positive S1-S4 semantic alignment tests
        s_pos_file = tmp / "s1_s4_positive.sdr"
        s_pos_file.write_text(
            "def shiftIntMasked(x: Int): Int\n"
            "    requires x == 64\n"
            "    ensures r -> r == 1\n"
            "= 1 << x\n"
            "\n"
            "def shift64Masked(x: Int): Int64\n"
            "    requires x == 64\n"
            "    ensures r -> r == intToI64(1)\n"
            "= intToI64(1) << x\n"
            "\n"
            "def convRoundTrip(x: Int): Int\n"
            "    ensures r -> r == x\n"
            "= i64ToInt(intToI64(x))\n"
            "\n"
            "def charOrder(): Bool\n"
            "    ensures r -> r\n"
            "= 'a' < 'z'\n"
            "\n"
            "def shortCircuitPreservesCell(): Void = {\n"
            "    let c = cellNew(0);\n"
            "    let _ = false && { cellSet(c, 42); true };\n"
            "    assert(cellGet(c) == 0)\n"
            "}\n"
            "\n"
            "def main() = ()\n",
            encoding="utf-8",
        )
        rp = run([sidra, "verify", "--json", "--solver", z3_bin, str(s_pos_file)])
        assert rp.returncode == 0, f"positive S1-S4 tests failed:\n{rp.stdout}\n{rp.stderr}"
        jp_pos = json.loads(rp.stdout)
        assert jp_pos["ok"] is True and jp_pos["failed"] == 0 and jp_pos["unknown"] == 0, f"unexpected: {jp_pos}"
        print("PASS [smt_verify_s1_s4_positive]: masked shifts, intToI64/i64ToInt, Char cmp, short-circuit verified")

        # Astra A1-A6 regression tests
        a_adv_cases = [
            (
                "a1_try_while_unannotated",
                "use std.result.{Result, Ok, Err}\n"
                "def step(x: Int): Result Int String = if (x > 0) Ok(x - 1) else Err(\"neg\")\n"
                "def loopTry(n: Int): Result Int String = {\n"
                "    let c = cellNew(n);\n"
                "    while (cellGet(c) > 0) {\n"
                "        let nxt = step(cellGet(c))?;\n"
                "        cellSet(c, nxt)\n"
                "    };\n"
                "    Ok(cellGet(c))\n"
                "}\n"
                "def main() = ()\n",
            ),
            (
                "a2_wrapped_cell_tuple_havoc",
                "def mutatePair(p: (Cell Int, Int)): Void = {\n"
                "    let (c, _) = p;\n"
                "    cellSet(c, 99)\n"
                "}\n"
                "def caller(): Void = {\n"
                "    let c = cellNew(0);\n"
                "    mutatePair((c, 7));\n"
                "    assert(cellGet(c) == 0)\n"
                "}\n"
                "def main() = ()\n",
            ),
            (
                "a2_wrapped_cell_adt_havoc",
                "data Wrap { MkWrap(Cell Int) }\n"
                "def mutateWrap(w: Wrap): Void = match w {\n"
                "    MkWrap(c) -> cellSet(c, 99),\n"
                "}\n"
                "def caller(): Void = {\n"
                "    let c = cellNew(0);\n"
                "    mutateWrap(MkWrap(c));\n"
                "    assert(cellGet(c) == 0)\n"
                "}\n"
                "def main() = ()\n",
            ),
            (
                "a2_wrapped_cell_alias",
                "def twoPairs(p1: (Cell Int, Int), p2: (Cell Int, Int)): Int\n"
                "    ensures r -> r == 1\n"
                "= 1\n"
                "def caller(): Int = {\n"
                "    let c = cellNew(0);\n"
                "    twoPairs((c, 1), (c, 2))\n"
                "}\n"
                "def main() = ()\n",
            ),
            (
                "a3_match_guard_mutation",
                "def guardMut(x: Int): Void = {\n"
                "    let c = cellNew(0);\n"
                "    match x {\n"
                "        _ if ({ cellSet(c, 99); false }) -> (),\n"
                "        _ -> assert(cellGet(c) == 0),\n"
                "    }\n"
                "}\n"
                "def main() = ()\n",
            ),
            (
                "a4_unmodeled_dividend_div_zero",
                "def f(x: Float): Int = floatToInt(x) / 0\n"
                "def main() = ()\n",
            ),
            (
                "a4_unmodeled_divisor",
                "def f(x: Float): Int = 10 / floatToInt(x)\n"
                "def main() = ()\n",
            ),
            (
                "a4_unmodeled_array_new_len",
                "def f(x: Float): Int = {\n"
                "    let a = arrayNew(floatToInt(x), 0);\n"
                "    arrayLen(a)\n"
                "}\n"
                "def main() = ()\n",
            ),
            (
                "a5_entry_decreases_negative",
                "def negDec(n: Int): Int\n"
                "    decreases n\n"
                "= if (n <= 0) 0 else negDec(n - 1)\n"
                "def main() = ()\n",
            ),
            (
                "r3_while_indirect_if_alias",
                "def indirectAlias(n: Int): Void = {\n"
                "    let c = cellNew(0);\n"
                "    let i = cellNew(0);\n"
                "    while (cellGet(i) < n)\n"
                "        invariant cellGet(i) >= 0\n"
                "    {\n"
                "        let alias = if (true) c else c;\n"
                "        cellSet(alias, 99);\n"
                "        cellSet(i, cellGet(i) + 1)\n"
                "    };\n"
                "    assert(cellGet(c) == 0)\n"
                "}\n"
                "def main() = ()\n",
            ),
            (
                "r3_while_match_pat_alias",
                "use std.option.{Option, Some, None}\n"
                "def patAlias(n: Int): Void = {\n"
                "    let c = cellNew(0);\n"
                "    let i = cellNew(0);\n"
                "    while (cellGet(i) < n)\n"
                "        invariant cellGet(i) >= 0\n"
                "    {\n"
                "        match Some(c) {\n"
                "            Some(alias) -> cellSet(alias, 99),\n"
                "            None -> (),\n"
                "        };\n"
                "        cellSet(i, cellGet(i) + 1)\n"
                "    };\n"
                "    assert(cellGet(c) == 0)\n"
                "}\n"
                "def main() = ()\n",
            ),
        ]
        for name, code in a_adv_cases:
            f = tmp / f"{name}.sdr"
            f.write_text(code, encoding="utf-8")
            rj = run([sidra, "verify", "--json", "--solver", z3_bin, str(f)])
            assert rj.returncode == 1, f"Astra adversarial case [{name}] MUST fail (exit 1), got {rj.returncode}:\n{rj.stdout}\n{rj.stderr}"
            jp = json.loads(rj.stdout)
            assert jp["ok"] is False and (jp["failed"] + jp["unknown"]) > 0, f"Astra case [{name}] vacuously passed: {jp}"
        print(f"PASS [smt_verify_a1_a5_adversarial]: all {len(a_adv_cases)} Astra A1-A5 soundness cases rejected")

        # A1 runtime 3-path test for `while` with `?` under `--contracts=check`
        a1_rt = tmp / "a1_try_while_rt.sdr"
        a1_rt.write_text(
            "use std.result.{Result, Ok, Err}\n"
            "def maybeStep(x: Int): Result Int String = if (x == 2) Err(\"stop\") else Ok(x - 1)\n"
            "def runLoop(n: Int): Result Int String\n"
            "    ensures r -> true\n"
            "= {\n"
            "    let c = cellNew(n);\n"
            "    while (cellGet(c) > 0)\n"
            "        invariant cellGet(c) >= 0\n"
            "        decreases cellGet(c)\n"
            "    {\n"
            "        let nxt = maybeStep(cellGet(c))?;\n"
            "        cellSet(c, nxt)\n"
            "    };\n"
            "    Ok(cellGet(c))\n"
            "}\n"
            "def main(): Void = {\n"
            "    // 0 iterations: entry invariant holds, decreases not checked\n"
            "    let _ = runLoop(0);\n"
            "    // early Err exit on x==2: skips back-edge invariant/decreases\n"
            "    let _ = runLoop(2);\n"
            "    // normal iteration 1 -> 0: checks decreases & back-edge invariant\n"
            "    let _ = runLoop(1);\n"
            "    ()\n"
            "}\n",
            encoding="utf-8",
        )
        a1_bin = tmp / ("a1_try_while_rt.exe" if sys.platform == "win32" else "a1_try_while_rt")
        rc_a1 = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(a1_bin), str(a1_rt)])
        assert rc_a1.returncode == 0, f"A1 runtime compile failed:\n{rc_a1.stdout}\n{rc_a1.stderr}"
        rr_a1 = run([str(a1_bin)])
        assert rr_a1.returncode == 0, f"A1 runtime 3-path test failed:\n{rr_a1.stdout}\n{rr_a1.stderr}"

        # A5 duplicate `decreases` compile error (def & while)
        for kind, code in [
            ("dup_def_dec", "def f(n: Int): Int\n    decreases n\n    decreases n + 1\n= n\ndef main() = ()\n"),
            ("dup_while_dec", "def f(n: Int): Void = {\n    let i = cellNew(n);\n    while (cellGet(i) > 0)\n        decreases cellGet(i)\n        decreases cellGet(i) + 1\n    { cellSet(i, cellGet(i) - 1) }\n}\ndef main() = ()\n"),
        ]:
            df = tmp / f"{kind}.sdr"
            df.write_text(code, encoding="utf-8")
            rc_d = run([sidra, "check", str(df)])
            assert rc_d.returncode != 0 and "at most one `decreases` clause" in (rc_d.stdout + rc_d.stderr), (
                f"A5 {kind} should fail with duplicate decreases diagnostic, got:\n{rc_d.stdout}\n{rc_d.stderr}"
            )

        # A6: user var named `loc_count` appears in counterexample, `doc` shows instance contracts, `fmt` indents while/instance contracts idempotently
        a6_loc = tmp / "a6_loc_count.sdr"
        a6_loc.write_text(
            "def checkLoc(loc_count: Int): Int\n"
            "    ensures r -> r > 0\n"
            "= loc_count\n"
            "def main() = ()\n",
            encoding="utf-8",
        )
        r_loc = run([sidra, "verify", "--json", "--solver", z3_bin, str(a6_loc)])
        assert r_loc.returncode == 1
        assert "loc_count" in r_loc.stdout, f"A6: expected `loc_count` in counterexample model, got:\n{r_loc.stdout}"

        a6_doc = tmp / "a6_inst_doc.sdr"
        a6_doc.write_text(
            "pub concept SafeDiv a {\n"
            "    def sdiv(x: a, y: a): a\n"
            "}\n"
            "instance SafeDiv Int {\n"
            "    def sdiv(x, y)\n"
            "        requires y != 0\n"
            "    = x / y\n"
            "}\n"
            "def main() = ()\n",
            encoding="utf-8",
        )
        r_doc = run([sidra, "doc", str(a6_doc)])
        assert r_doc.returncode == 0 and "requires y != 0" in r_doc.stdout, f"A6 doc missing instance contract:\n{r_doc.stdout}\n{r_doc.stderr}"

        a6_fmt = tmp / "a6_fmt.sdr"
        a6_fmt.write_text(
            "def f(n: Int): Void = {\n"
            "    let i = cellNew(0);\n"
            "    while (cellGet(i) < n)\n"
            "        invariant cellGet(i) >= 0\n"
            "    {\n"
            "        cellSet(i, cellGet(i) + 1)\n"
            "    }\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        r_fmt1 = run([sidra, "fmt", "--stdout", str(a6_fmt)])
        assert r_fmt1.returncode == 0 and "    invariant cellGet(i) >= 0" in r_fmt1.stdout, f"A6 fmt indent wrong:\n{r_fmt1.stdout}\n{r_fmt1.stderr}"
        a6_fmt2 = tmp / "a6_fmt2.sdr"
        a6_fmt2.write_text(r_fmt1.stdout, encoding="utf-8", newline="\n")
        r_fmt2 = run([sidra, "fmt", "--stdout", str(a6_fmt2)])
        assert r_fmt2.returncode == 0 and r_fmt2.stdout == r_fmt1.stdout, f"A6 fmt not idempotent:\n{r_fmt1.stdout}\n---\n{r_fmt2.stdout}"
        print("PASS [smt_verify_a1_a6_polish]: A1 runtime 3-path, A5 duplicate decreases, A6 loc_count/doc/fmt verified")


def _submit_d1_tasks(
    pool: concurrent.futures.ThreadPoolExecutor,
    sidra: str,
    sidra_abs: str,
    runtime: str,
    runtime_abs: str,
    repo_root: Path,
    z3_bin: str,
    run_mutants: bool = True,
) -> list[concurrent.futures.Future]:
    """Submit all independent D1 verification units concurrently to `pool`.

    - Positive whole-repo `--check-wired`, `tools/ir_stack_verify`, `conc.sdr`,
      `wave2a_arith_theorems`, `patBindsTarget`, and all
      inductive protocols (with full vacuity checking) ALWAYS run.
    - Contract-strength & protocol mutation suites run concurrently when
      `run_mutants=True` (default locally, `main`, Nightly, and verify PRs).
    """
    futs: list[concurrent.futures.Future] = []

    def _d1_whole_repo_wired() -> None:
        src_vdefs: set[tuple[str, str]] = set()
        for sdr_p in sorted((repo_root / "src").rglob("*.sdr")):
            if sdr_p.name in ("stdlib_bundle.sdr", "guide_bundle.sdr"):
                continue
            resolved_p = str(sdr_p.resolve())
            for m in re.finditer(r"^(?:pub\s+)?verified\s+def\s+(\w+)", sdr_p.read_text(encoding="utf-8"), re.M):
                src_vdefs.add((resolved_p, m.group(1)))
        assert len(src_vdefs) >= 165, f"Expected >= 165 verified defs in src/, found {len(src_vdefs)}"

        r_repo = run(
            [sidra_abs, "verify", "--check-wired", "--json", "--solver", z3_bin, "."],
            cwd=repo_root,
        )
        assert r_repo.returncode == 0, f"D1 whole-repo `sidra verify --check-wired .` failed:\n{r_repo.stdout}\n{r_repo.stderr}"
        repo_json = json.loads(r_repo.stdout)
        assert (
            repo_json["ok"] is True
            and repo_json["check_wired"] is True
            and repo_json["failed"] == 0
            and repo_json["unknown"] == 0
            and repo_json["orphans"] == 0
            and repo_json["orphan_kernels"] == []
            and repo_json["functions"] >= len(src_vdefs)
            and repo_json["proved"] >= len(src_vdefs)
        ), f"D1 unexpected whole-repo summary: {repo_json}"
        verified_file_fns = {
            (str(Path(s["file"]).resolve()), s["fn"].rsplit(".", 1)[-1])
            for s in repo_json["fn_summaries"]
        }
        missing_vdefs = sorted(src_vdefs - verified_file_fns)
        assert not missing_vdefs, f"D1 whole-repo auto-discovery missed verified defs: {missing_vdefs}"
        core_resolved = str((repo_root / "src" / "core.sdr").resolve())
        for oz_fn in ("coEffectiveDirMaxCost", "coDirInlineBudgetAllows", "coreNeedsDevTailRecLowering"):
            assert (core_resolved, oz_fn) in verified_file_fns, f"Core -Oz kernel `{oz_fn}` missing from whole-repo --check-wired proof"
        print(f"PASS [d1_whole_repo_wired]: {repo_json['proved']} obligations proved across {repo_json['functions']} src/ kernels (0 orphans)")

    def _d1_spec_helper_group(items: list[tuple[Path, list[str], int]]) -> None:
        jobs = [
            {"id": f"sh:{idx}:{sh_path.name}", "file": str(sh_path), "fn": sh_fns}
            for idx, (sh_path, sh_fns, _min_obs) in enumerate(items)
        ]
        res = _run_verify_batch(sidra_abs, z3_bin, jobs, cwd=repo_root)
        for idx, (sh_path, sh_fns, min_obs) in enumerate(items):
            ec, sh_json = res[f"sh:{idx}:{sh_path.name}"]
            assert ec == 0, f"D1 spec helper batch {sh_path.name} failed:\n{sh_json}"
            assert (
                sh_json["ok"] is True
                and sh_json["failed"] == 0
                and sh_json["unknown"] == 0
                and sh_json["functions"] == len(sh_fns)
                and sh_json["proved"] >= min_obs
            ), f"D1 unexpected spec helper summary for {sh_path.name}: {sh_json}"

    def _d1_tv_wired_and_fn_filter() -> None:
        res = _run_verify_batch(
            sidra_abs,
            z3_bin,
            [
                {
                    "id": "tv_wired",
                    "file": str(repo_root / "tools" / "ir_stack_verify.sdr"),
                    "check_wired": True,
                    "no_project": True,
                    "src_root": str(repo_root / "tools"),
                },
                {
                    "id": "diag_clamp",
                    "file": str(repo_root / "src" / "diag.sdr"),
                    "src_root": str(repo_root / "src"),
                    "fn": ["clampOffset"],
                },
                {
                    "id": "diag_miss",
                    "file": str(repo_root / "src" / "diag.sdr"),
                    "src_root": str(repo_root / "src"),
                    "fn": ["definitely_not_a_real_fn_xyz"],
                },
            ],
            cwd=repo_root,
            allow_error_ids={"diag_miss"},
        )
        ec_tv, tv_wired_json = res["tv_wired"]
        assert ec_tv == 0, f"D1 tools/ir_stack_verify.sdr --check-wired failed:\n{tv_wired_json}"
        assert (
            tv_wired_json["ok"] is True
            and tv_wired_json["check_wired"] is True
            and tv_wired_json["failed"] == 0
            and tv_wired_json["unknown"] == 0
            and tv_wired_json["orphans"] == 0
            and tv_wired_json["orphan_kernels"] == []
            and tv_wired_json["functions"] >= 34
            and tv_wired_json["proved"] >= 32
        ), f"D1 unexpected ir_stack_verify summary: {tv_wired_json}"

        ec_sub, vk_sub_json = res["diag_clamp"]
        assert ec_sub == 0, f"D1 --fn clampOffset failed:\n{vk_sub_json}"
        assert vk_sub_json["ok"] is True and vk_sub_json["functions"] == 1 and vk_sub_json["proved"] >= 1
        ec_miss, vk_miss_json = res["diag_miss"]
        assert ec_miss != 0 and "no user functions matched --fn filter" in vk_miss_json.get("error", ""), (
            f"D1 --fn nonexistent should fail with unmatched --fn filter error:\n{vk_miss_json}"
        )
        print(f"PASS [d1_tv_wired]: {tv_wired_json['proved']} obligations proved across {tv_wired_json['functions']} tools/ir_stack_verify kernels (0 orphans)")

    def _d1_conc() -> None:
        conc_path = repo_root / "runtime" / "src" / "conc.sdr"
        conc_rt_root = repo_root / "runtime" / "src"
        conc_fn_names = [
            "rngToNonNeg", "ringSlotIdx", "stealStartIdx",
            "stealWorkerIdx", "deadlineAddMsSat", "deadlineRemMsClamped",
            "rcIdleTrimNextWaitMs", "rcSchedIdleTrimAction", "rcFiberEffectiveWaitMs",
        ]
        conc_fn_args: list[str] = []
        for fn_nm in conc_fn_names:
            conc_fn_args.extend(["--fn", fn_nm])
        r_conc = run([
            sidra, "verify", "--freestanding", "--no-project",
            "--src-root", str(conc_rt_root), "--json", "--solver", z3_bin,
            *conc_fn_args, str(conc_path),
        ])
        assert r_conc.returncode == 0, f"D1 conc.sdr verify failed:\n{r_conc.stdout}\n{r_conc.stderr}"
        conc_json = json.loads(r_conc.stdout)
        assert conc_json["ok"] is True and conc_json["failed"] == 0 and conc_json["unknown"] == 0 and conc_json["proved"] >= 38, (
            f"D1 unexpected conc.sdr summary: {conc_json}"
        )

    def _d1_wave2a_theorems() -> None:
        w2a_thms = repo_root / "verify" / "wave2a_arith_theorems.sdr"
        assert w2a_thms.exists(), f"Missing {w2a_thms}"
        r_thms = run([
            sidra, "verify", "--json", "--solver", z3_bin,
            "--src-root", str(repo_root),
            "--fn", "mulIntervalCornerSound", "--fn", "arrayLenCheckSafe", "--fn", "relSubDivBoundsSound",
            "--fn", "initialStrictSlackSound", "--fn", "decParamUpperBoundSound",
            "--fn", "windowSymbolicSafeSound", "--fn", "grid2dSymbolicSafeSound", "--fn", "reverseSymbolicSafeSound",
            str(w2a_thms),
        ])
        assert r_thms.returncode == 0, f"D1 wave2a_arith_theorems failed:\n{r_thms.stdout}\n{r_thms.stderr}"
        thms_json = json.loads(r_thms.stdout)
        assert thms_json["ok"] is True and thms_json["failed"] == 0 and thms_json["unknown"] == 0 and thms_json["proved"] >= 14, thms_json

    def _d1_pco_theorems() -> None:
        pco_thms = repo_root / "verify" / "pco_soundness_theorems.sdr"
        assert pco_thms.exists(), f"Missing {pco_thms}"
        pco_equiv = repo_root / "verify" / "pco_l34_equiv.sdr"
        assert pco_equiv.exists(), f"Missing {pco_equiv}"
        res = _run_verify_batch(
            sidra,
            z3_bin,
            [
                {
                    "id": "pco_theorems",
                    "file": str(pco_thms),
                    "src_root": str(repo_root),
                    "fn": [
                        "pcoSubConstStrictlyLtSound64", "pcoSubConstStrictlyLtSound32",
                        "pcoDivLoweringUnsignedSound64", "pcoIntervalRangeMetaSound64",
                        "pcoShadowedLocalNeverMapsToParam", "pcoFloatNanIsolation",
                        "pcoMatchArmNestedAndGuardSound",
                        "pcoTotalPureFailClosedSound", "pcoCorePurityUpgradeSound",
                        "pcoDceSound", "pcoLlvmAttrPlansSound",
                        "pcoPeFloatIsolationSound", "pcoPeDivRemSound64",
                        "pcoPeDivRemSound32", "pcoPeShiftBoundsSound",
                        "pcoPeBudgetMonotoneSound", "pcoPeEvalInt64DivRemSound",
                        "pcoPeEvalInt64ShiftSound",
                    ],
                },
                {
                    "id": "pco_equiv",
                    "file": str(pco_equiv),
                    "src_root": str(repo_root),
                    "equiv": [
                        "peEvalDivSafeImpl=peEvalDivSafeSpec",
                        "peEvalRemSafeImpl=peEvalRemSafeSpec",
                        "peEvalShiftMaskImpl=peEvalShiftMaskSpec",
                        "clampRangeFast0_100=clampRangeSpec0_100",
                        "safeDivPairConstFoldFast=safeDivPairConstFoldSpec",
                        "optScoreConstFast=optScoreConstSpec",
                    ],
                },
            ],
        )
        ec_pco, pco_json = res["pco_theorems"]
        assert ec_pco == 0, f"D1 pco_soundness_theorems failed:\n{pco_json}"
        assert pco_json["ok"] is True and pco_json["failed"] == 0 and pco_json["unknown"] == 0 and pco_json["proved"] >= 22, pco_json
        ec_eq, eq_json = res["pco_equiv"]
        assert ec_eq == 0, f"D1 pco_l34_equiv failed:\n{eq_json}"
        assert eq_json["ok"] is True and eq_json["failed"] == 0 and eq_json["unknown"] == 0 and eq_json["proved"] >= 6, eq_json

    def _d1_pat_binds_target() -> None:
        r_pat = run([
            sidra, "verify", "--json", "--solver", z3_bin,
            "--src-root", str(repo_root), "--bound-adt", "3", "--fn", "patBindsTarget",
            str(repo_root / "src" / "core" / "facts" / "loops.sdr"),
        ])
        assert r_pat.returncode == 0, f"D1 patBindsTarget --bound-adt 3 failed:\n{r_pat.stdout}\n{r_pat.stderr}"
        pat_json = json.loads(r_pat.stdout)
        assert pat_json["ok"] is True and pat_json["proved_bounded"] == 1 and pat_json["failed"] == 0, pat_json

    def _d1_run_protocol(p_name: str, p_path: Path, extra_cli: list[str], also_check_no_vac: bool = False) -> None:
        assert p_path.exists(), f"Missing {p_path}"
        base_job = _apply_cli_flags_to_batch_job(
            {
                "id": f"{p_name}:vac",
                "file": str(p_path),
                "no_project": True,
                "protocol": True,
                "induction": True,
            },
            extra_cli,
        )
        jobs = [base_job]
        if also_check_no_vac:
            nv_job = dict(base_job)
            nv_job["id"] = f"{p_name}:no_vac"
            nv_job["no_vacuity"] = True
            jobs.append(nv_job)
        res = _run_verify_batch(sidra, z3_bin, jobs)
        ec_pr, pr_json = res[f"{p_name}:vac"]
        assert ec_pr == 0, f"D1 {p_name} verify failed:\n{pr_json}"
        assert pr_json["ok"] is True and pr_json["failed"] == 0 and pr_json["unknown"] == 0, pr_json
        assert pr_json["obligations"][0]["reason"] == "protocol_proved_inductive", pr_json
        assert pr_json["vacuity_checked"] is True and pr_json["vacuous_actions"] == [], pr_json
        if also_check_no_vac:
            ec_nv, nv_json = res[f"{p_name}:no_vac"]
            assert ec_nv == 0, f"D1 {p_name} --no-vacuity failed:\n{nv_json}"
            assert nv_json["ok"] is True and nv_json["vacuity_checked"] is False and nv_json["vacuous_actions"] == [], nv_json

    def _d1_run_inline_mutant_batch(items: list[tuple[str, str]]) -> None:
        with tempfile.TemporaryDirectory(prefix="sidra_km_batch_") as td:
            td_p = Path(td)
            jobs = []
            for km_name, km_src in items:
                km_p = str(td_p / f"km_{km_name}.sdr")
                jobs.append({
                    "id": km_name,
                    "file": km_p,
                    "no_project": True,
                    "no_cache": True,
                    "overlays": [{"path": km_p, "content": km_src}],
                })
            res = _run_verify_batch(sidra, z3_bin, jobs)
            for km_name, _km_src in items:
                ec, d_km = res[km_name]
                assert ec != 0, f"D1 kernel mutant {km_name} unexpectedly passed:\n{d_km}"
                assert d_km["ok"] is False and d_km["failed"] >= 1, (km_name, d_km)

    def _d1_run_proto_mutant_batch(
        items: list[tuple[str, Path, str, str, str, str, list[str], tuple[str, ...]]]
    ) -> None:
        jobs = []
        for p_name, p_path, p_base, mname, old_s, new_s, extra_cli, _ok_reasons in items:
            mut = _make_batch_mutation(p_path, p_base, old_s, new_s, f"{p_name}:{mname}")
            job = _apply_cli_flags_to_batch_job(
                {
                    "id": mname,
                    "file": str(p_path),
                    "no_project": True,
                    "no_cache": True,
                    "protocol": True,
                    "induction": True,
                    "no_vacuity": True,
                    **_proto_priority_fn_field(p_base, old_s),
                    **mut,
                },
                extra_cli,
            )
            jobs.append(job)
        res = _run_verify_batch(sidra, z3_bin, jobs)
        for p_name, _p_path, _p_base, mname, _old_s, _new_s, _extra_cli, ok_reasons in items:
            ec, dm = res[mname]
            assert ec == 1, f"{p_name} mutant {mname} unexpectedly passed:\n{dm}"
            assert dm["ok"] is False and dm["obligations"][0]["reason"] in ok_reasons, (mname, dm)

    def _d1_run_tv_kernel_mutant_batch(
        tv_kernel_path: Path, tv_kernel_base: str, tv_proto_path: Path, items: list[tuple[str, str, str]]
    ) -> None:
        jobs = []
        for kmname, kold, knew in items:
            mut = _make_batch_mutation(tv_kernel_path, tv_kernel_base, kold, knew, f"tv_kmut:{kmname}")
            jobs.append({
                "id": kmname,
                "file": str(tv_proto_path),
                "no_project": True,
                "no_cache": True,
                "src_root": str(repo_root),
                "protocol": True,
                "induction": True,
                "no_vacuity": True,
                **mut,
            })
        res = _run_verify_batch(sidra, z3_bin, jobs)
        for kmname, _kold, _knew in items:
            ec, dkm = res[kmname]
            assert ec == 1, f"TV kernel mutant {kmname} unexpectedly passed:\n{dkm}"
            assert dkm["ok"] is False and dkm["obligations"][0]["reason"] in (
                "inductive_step_failed", "protocol_invariant_violated", "protocol_inductive_invariant",
            ), (kmname, dkm)

    def _d1_run_file_mutant_batch(items: list[tuple[str, Path, str, str, list[str]]]) -> None:
        base_cache: dict[Path, str] = {}
        jobs = []
        for mname, mpath, old_s, new_s, mflags in items:
            msrc = base_cache.get(mpath)
            if msrc is None:
                msrc = mpath.read_text(encoding="utf-8")
                base_cache[mpath] = msrc
            assert msrc.count(old_s) == 1, f"w2a mutant anchor count!=1 for {mname}"
            job = _apply_cli_flags_to_batch_job(
                {
                    "id": mname,
                    "file": str(mpath),
                    "no_cache": True,
                    "src_root": str(repo_root),
                    "replacements": [{"path": str(mpath), "old": old_s, "new": new_s}],
                },
                mflags,
            )
            jobs.append(job)
        res = _run_verify_batch(sidra, z3_bin, jobs)
        for mname, _mpath, _old_s, _new_s, _mflags in items:
            ec, dm = res[mname]
            assert ec != 0, f"w2a mutant {mname} unexpectedly passed:\n{dm}"
            assert dm["ok"] is False and dm["failed"] > 0, (mname, dm)

    inline_pre_mutants: list[tuple[str, str]] = []
    rel = (repo_root / "src/core/facts/rel.sdr").read_text(encoding="utf-8")
    slack = rel[rel.index("pub verified def initialStrictSlack("):].split("\n\n", 1)[0]
    assert slack.count("else (0 - off) - 1") == 1
    inline_pre_mutants.append(("reverse_index_slack", slack.replace("else (0 - off) - 1", "else 0 - off")))

    state_src = (repo_root / "src/ast/state_for.sdr").read_text(encoding="utf-8")
    for label, old, new in [
        ("state_tuple", "else name && (eq || colon)", "else name"),
        ("state_tail", "!tail) 2", "!tail) 0"),
        ("state_arity", "expected == actual) 0", "expected != actual) 0"),
        ("state_duplicate", "repeated) 2", "repeated) 0"),
        ("state_slot_cond_tail", "ScsIfCond -> StateChildPolicy { scpPropagatesTail: false, scpInStateScope: true },", "ScsIfCond -> StateChildPolicy { scpPropagatesTail: true, scpInStateScope: true },"),
        ("state_slot_prefix_tail", "ScsBlockPrefix -> StateChildPolicy { scpPropagatesTail: false, scpInStateScope: true },", "ScsBlockPrefix -> StateChildPolicy { scpPropagatesTail: true, scpInStateScope: true },"),
        ("state_slot_guard_tail", "ScsMatchGuard -> StateChildPolicy { scpPropagatesTail: false, scpInStateScope: true },", "ScsMatchGuard -> StateChildPolicy { scpPropagatesTail: true, scpInStateScope: true },"),
        ("state_slot_cleanup_tail", "ScsDeferCleanup -> StateChildPolicy { scpPropagatesTail: false, scpInStateScope: true },", "ScsDeferCleanup -> StateChildPolicy { scpPropagatesTail: true, scpInStateScope: true },"),
        ("state_slot_closure_tail", "ScsClosureBody -> StateChildPolicy { scpPropagatesTail: false, scpInStateScope: true },", "ScsClosureBody -> StateChildPolicy { scpPropagatesTail: true, scpInStateScope: true },"),
        ("state_slot_nested_body_tail", "ScsNestedLoopBody -> StateChildPolicy { scpPropagatesTail: false, scpInStateScope: false },", "ScsNestedLoopBody -> StateChildPolicy { scpPropagatesTail: true, scpInStateScope: true },"),
        ("state_slot_last_stop", "ScsBlockLast -> StateChildPolicy { scpPropagatesTail: true, scpInStateScope: true },", "ScsBlockLast -> StateChildPolicy { scpPropagatesTail: false, scpInStateScope: true },"),
        ("state_slot_barrier_tail", "ScsScopeBarrier -> StateChildPolicy { scpPropagatesTail: false, scpInStateScope: true },", "ScsScopeBarrier -> StateChildPolicy { scpPropagatesTail: true, scpInStateScope: true },"),
    ]:
        assert state_src.count(old) == 1, f"anchor count!=1 for {label}"
        inline_pre_mutants.append((label, state_src.replace(old, new, 1)))

    loops_src = (repo_root / "src/core/facts/loops.sdr").read_text(encoding="utf-8")
    loops_bound_block = loops_src[loops_src.index("pub data InitBoundRole {"):loops_src.index("def findLenOwnerArrId(")]
    for label, old, new in [
        ("dec_param_allows_lower", "IbrDecParam -> if (stepSafe && step >= 1) IbtUpperOnly else IbtNone,", "IbrDecParam -> if (stepSafe && step >= 1) IbtFullScalarAndUpper else IbtNone,"),
        ("dec_rel_ignores_len_id", "if (srcLenId < 0 || dstLenId < 0 || srcLenId != dstLenId || off < 0) false", "if (srcLenId < 0 || dstLenId < 0 || off < 0) false"),
        ("dec_rel_ignores_step_safe", "IbrDecParam -> if (stepSafe && step >= 1) IbtUpperOnly else IbtNone,", "IbrDecParam -> if (step >= 1) IbtUpperOnly else IbtNone,"),
    ]:
        assert loops_bound_block.count(old) == 1, f"anchor count!=1 for {label}"
        inline_pre_mutants.append((label, loops_bound_block.replace(old, new, 1)))

    solver_src = (repo_root / "src/verify/solver.sdr").read_text(encoding="utf-8")
    entry_block = solver_src[solver_src.index("pub data LoopEntryEdgeAction {"):solver_src.index("pub data JoinIncoming {")]
    for label, old, new in [
        ("loop_entry_truncate_at_loop", "else curPathLen - targetBaseLen", "else if (hasEnclosingLoop) curPathLen - loopEntryBaseLen else curPathLen - targetBaseLen"),
        ("loop_entry_outer_as_header", "else if (isHeaderTarget) LeaEnterHeader", "else if (isHeaderTarget || !isHeaderTarget) LeaEnterHeader"),
        ("loop_entry_outer_increments_header", "lesOuterEdges: st.lesOuterEdges + 1,", "lesHeaderEdges: st.lesHeaderEdges + 1, lesOuterEdges: st.lesOuterEdges + 1,"),
        ("loop_entry_skip_param_bind", "else if (paramRem == 0 && argRem == 0) JbaDone", "else if (argRem == 0) JbaDone"),
        ("loop_entry_zero_enters", "else if (st.lesHeaderEdges == 0) LepSkipLoop", "else if (st.lesHeaderEdges == 0) LepEnterInduction"),
        ("join_merge_drops_common_val", "else if (arityOk && allEdgesAgreeVal) JpmaCommonValue", "else if (arityOk && allEdgesAgreeVal) JpmaApproxFresh"),
        ("sat_approx_allows_concrete_fail", "= if (usesUnmodeledCond || usesIncompleteJoin) SavApproxUnknown", "= if (usesUnmodeledCond) SavApproxUnknown"),
        ("container_merge_ignores_vec_len", "let lenAct = if (!hasLen || lenAgrees) JsmaKeepCommon else JsmaHavocApprox;", "let lenAct = if (!hasLen || memAgrees) JsmaKeepCommon else JsmaHavocApprox;"),
        ("container_merge_ignores_map_dom", "let domAct = if (!hasDom || domAgrees) JsmaKeepCommon else JsmaHavocApprox;", "let domAct = if (!hasDom || memAgrees) JsmaKeepCommon else JsmaHavocApprox;"),
    ]:
        assert entry_block.count(old) == 1, f"anchor count!=1 for {label}"
        inline_pre_mutants.append((label, entry_block.replace(old, new, 1)))

    for idx, chunk in enumerate(_chunk_list(inline_pre_mutants, 13), start=1):
        futs.append(pool.submit(_d1_run_inline_mutant_batch, chunk, name=f"d1_inline_muts:pre_{idx}", weight=9))

    # Submit heaviest positive D1 jobs first (LPT order; weights calibrated to cold-run timings)
    futs.append(pool.submit(_d1_whole_repo_wired, name="d1_whole_repo_wired", weight=78))
    futs.append(pool.submit(_d1_wave2a_theorems, name="d1_wave2a_theorems", weight=21))
    futs.append(pool.submit(_d1_pco_theorems, name="d1_pco_theorems", weight=2))
    futs.append(pool.submit(_d1_tv_wired_and_fn_filter, name="d1_tv_wired_and_fn_filter", weight=3))
    futs.append(pool.submit(_d1_conc, name="d1_conc", weight=2))
    futs.append(pool.submit(_d1_pat_binds_target, name="d1_pat_binds_target", weight=5))
    spec_helper_items = [
        (repo_root / "src/core/facts/rel.sdr", ["initialStrictSlack"], 4),
        (repo_root / "src/ast/state_for.sdr", ["isStateHeader", "transitionError", "stateBindingError", "stateChildPolicy"], 16),
        (repo_root / "src/verify/solver.sdr", [
            "classifyEntryJumpEdge", "joinJumpTargetDeltaLen", "loopEntryInit", "loopEntryStepHeader",
            "loopEntryStepOuter", "loopEntryStepUnknown", "loopEntryDecidePlan", "joinBindStep",
            "joinParamMergeAction", "satVerdictWithApprox", "joinContainerMergePlan",
        ], 41),
        (repo_root / "src" / "core.sdr", ["coFreshBatchEnd", "coFlatTotalArity"], 7),
        (repo_root / "src" / "codegen" / "wasmgc" / "types.sdr", ["uleb32Len", "sleb32Len", "sleb64Len"], 18),
        (repo_root / "src" / "core" / "facts" / "loops.sdr", [
            "finiteStepSubOffOk", "finiteStepSubNoWrap",
            "finiteStepIncLeSafe", "finiteStepDecGeSafe", "finiteStepIncLtSafe",
            "ssaInitBoundTransfer", "ssaCanTransferUpperRel",
        ], 13),
        (repo_root / "src" / "core" / "rc" / "kernel.sdr", [
            "rcModeRank", "borrowModeRank", "borrowModeJoin", "rcSccTermRank",
            "rcPinnedUseConservesOwner", "rcMapRestoreBoolSlot", "rcMapRestoreStrSlot",
        ], 9),
        (repo_root / "src" / "core" / "rc" / "mt_kernel.sdr", [
            "rcConcIntrinsicRequiresMt", "rcTyCompArgCrossesThread",
            "rcUnboxShouldFastMove", "rcMarkMtShouldTraverse", "rcUpgradeMtMonotonic",
            "rcDupBiasedSpec", "rcDupBiasedFast", "rcDupBiasedOnSt", "rcDupStOnlyFast",
            "rcDropBiasedSpec", "rcDropBiasedFast", "rcDropBiasedOnSt", "rcDropStOnlyFast",
        ], 13),
        (repo_root / "src" / "codegen" / "purity_kernel.sdr", [
            "llvmMemEffectIsPure", "llvmMemEffectWillReturn", "llvmMemEffectReadsMem",
            "llvmMemEffectJoin", "llvmMemEffectMarkMayLoop", "llvmMemEffectDivIsTotal",
            "llvmMemEffectCanEmitFnAttrs", "llvmLocalStackCellIsPrivate",
            "llvmCellGetMemEffect", "adtFieldAllowsInvariantGroup",
        ], 29),
        (repo_root / "src" / "core" / "fusion" / "kernel.sdr", [
            "fusSourceCanFuse", "fusPipeCanBetaReduce", "fusLenIsO1",
        ], 3),
        (repo_root / "src" / "core" / "rc" / "reuse_kernel.sdr", [
            "rcReuseSlotBytes", "rcCheckReuseSpec", "rcCheckReuseFast",
            "rcReuseOutcomeIsHit", "rcReusePostResetRc",
            "rcReuseTokenStep", "rcReuseTokenJoin", "rcReuseTokenExitOk",
        ], 8),
        (repo_root / "src" / "core" / "rc" / "cycle_kernel.sdr", [
            "rcTypeMayFormCycleDecision",
        ], 1),
        (repo_root / "src" / "infer" / "kernel.sdr", [
            "tyIsZonkFixedLeaf", "tyIsZonkFixedC1", "tyIsZonkFixedPoint",
            "tySubstGroundSlotStep",
        ], 4),
        (repo_root / "src" / "core" / "purity" / "scc_kernel.sdr", [
            "deepImmTarjanEdgeStep", "deepImmSccMergeMember", "deepImmSccMergeEdge",
        ], 18),
        (repo_root / "src" / "core" / "hof" / "eff_spec_kernel.sdr", [
            "effSpecQuotaStep", "effSpecQuotaDecision",
            "effPureL1ResCombine", "effPureL1VisitStep", "effPureL1VisitCommit",
            "effPureL1CallTargetDecision", "effPureL1IsClosedCall", "effPureL1ClosedCacheStoreDecision",
        ], 8),
        (repo_root / "src" / "codegen" / "rc_layout.sdr", [
            "rcStructFieldByteOffset", "rcStructNextCursor", "rcBatchChunkSize",
            "rcReuseFieldStoreSite", "rcLoopSiteStep", "rcPtrSiteInlineStep",
            "rcPtrDefaultSiteInlineStep", "rcDropPtrDispatchStep", "rcDropPtrDefaultDispatchStep",
            "rcDropDescChildPolicy", "rcDescCanUseFlatSharedName", "rcFlatWalkStepBudget",
            "rcDescEntryCanReuse",
        ], 23),
    ]
    _sh_weights = {1: 17, 2: 12, 3: 2, 4: 3}
    for idx, chunk in enumerate(_chunk_list(spec_helper_items, 4), start=1):
        futs.append(pool.submit(_d1_spec_helper_group, chunk, name=f"d1_spec_helpers:batch_{idx}", weight=_sh_weights.get(idx, 8)))

    conc_rt_root = repo_root / "runtime" / "src"
    tv_proto_path = repo_root / "verify" / "stack_lifetime_tv_protocol.sdr"
    jp_proto = repo_root / "verify" / "join_param_phase_protocol.sdr"
    le_proto = repo_root / "verify" / "loop_entry_protocol.sdr"
    conc_proto_path = repo_root / "verify" / "conc_actor_lifecycle_protocol.sdr"
    cfa_proto_path = repo_root / "verify" / "wiring_cfa_protocol.sdr"
    cfa_fields_proto_path = repo_root / "verify" / "wiring_cfa_fields_protocol.sdr"
    sf_proto_path = repo_root / "verify" / "single_flight_protocol.sdr"
    fcas_proto_path = repo_root / "verify" / "frontend_cas_protocol.sdr"
    dev_cgu_proto_path = repo_root / "verify" / "dev_cgu_cache_protocol.sdr"
    purity_scc_proto_path = repo_root / "verify" / "purity_scc_protocol.sdr"
    pco_arg_eval_proto_path = repo_root / "verify" / "pco_arg_eval_protocol.sdr"

    _proto_weights = {
        "loop_entry_protocol": 11,
        "join_param_phase_protocol": 9,
        "pco_arg_eval_protocol": 7,
        "stack_lifetime_tv_protocol": 7,
        "wiring_cfa_protocol": 3,
        "conc_actor_lifecycle_protocol": 3,
        "wiring_cfa_fields_protocol": 2,
        "purity_scc_protocol": 2,
        "frontend_cas_protocol": 2,
        "dev_cgu_cache_protocol": 2,
        "single_flight_protocol": 2,
    }
    for p_name, p_path, extra_cli, also_nv in [
        ("stack_lifetime_tv_protocol", tv_proto_path, ["--src-root", str(repo_root)], False),
        ("conc_actor_lifecycle_protocol", conc_proto_path, ["--freestanding", "--src-root", str(conc_rt_root), "--steps", "3"], False),
        ("wiring_cfa_protocol", cfa_proto_path, ["--src-root", str(repo_root / "src")], False),
        ("wiring_cfa_fields_protocol", cfa_fields_proto_path, ["--src-root", str(repo_root / "src")], False),
        ("join_param_phase_protocol", jp_proto, ["--src-root", str(repo_root)], True),
        ("loop_entry_protocol", le_proto, ["--src-root", str(repo_root)], True),
        ("single_flight_protocol", sf_proto_path, ["--src-root", str(repo_root / "src")], False),
        ("frontend_cas_protocol", fcas_proto_path, ["--src-root", str(repo_root / "src")], False),
        ("dev_cgu_cache_protocol", dev_cgu_proto_path, ["--src-root", str(repo_root / "src")], False),
        ("purity_scc_protocol", purity_scc_proto_path, ["--src-root", str(repo_root / "src")], True),
        ("pco_arg_eval_protocol", pco_arg_eval_proto_path, ["--src-root", str(repo_root / "src"), "--steps", "3"], True),
    ]:
        futs.append(pool.submit(_d1_run_protocol, p_name, p_path, extra_cli, also_nv, name=f"d1_proto:{p_name}", weight=_proto_weights.get(p_name, 5)))

    if not run_mutants:
        return futs

    # Contract strength mutation probes (submitted concurrently when `run_mutants=True`)
    kernel_mutants = [
        (
            "purity_swap_total_impure",
            "data Purity { PureTotal, PureReadOnly, Impure } : Eq\n"
            "verified def purityRank(p: Purity): Int\n"
            "    ensures r -> 0 <= r && r <= 2\n"
            "    ensures r -> (p == PureTotal ==> r == 0)\n"
            "    ensures r -> (p == PureReadOnly ==> r == 1)\n"
            "    ensures r -> (p == Impure ==> r == 2)\n"
            "= match p { PureTotal -> 2, PureReadOnly -> 1, Impure -> 0 }\n"
            "def main(): Void = ()\n",
        ),
        (
            "hex_digit_const_zero",
            "verified def hexDigitUpperByte(nib: Int): Int\n"
            "    requires 0 <= nib && nib < 16\n"
            "    ensures r -> (48 <= r && r <= 57) || (65 <= r && r <= 70)\n"
            "    ensures r -> (nib < 10 ==> r == 48 + nib) && (nib >= 10 ==> r == 55 + nib)\n"
            "= 48\n"
            "def main(): Void = ()\n",
        ),
        (
            "hex_nibble_const_neg1",
            "verified def hexNibbleVal(b: Int): Int\n"
            "    ensures r -> (48 <= b && b <= 57) ==> r == b - 48\n"
            "    ensures r -> (65 <= b && b <= 70) ==> r == b - 55\n"
            "    ensures r -> (97 <= b && b <= 102) ==> r == b - 87\n"
            "    ensures r -> (!((48 <= b && b <= 57) || (65 <= b && b <= 70) || (97 <= b && b <= 102))) ==> r == -1\n"
            "    ensures r -> r == -1 || (0 <= r && r < 16)\n"
            "= -1\n"
            "def main(): Void = ()\n",
        ),
        (
            "bitmap_mask_const_bit0",
            "verified def bitmapBitMask(wordIdx: Int): Int64\n"
            "    requires 0 <= wordIdx && wordIdx < 40\n"
            "    ensures r -> r != 0 && (r & (r - 1)) == 0 && (r >>> wordIdx) == 1\n"
            "= 1\n"
            "def main(): Void = ()\n",
        ),
        (
            "uleb32_drop_payload",
            "verified def uleb32Byte(cur: Int): Int\n"
            "    ensures r -> 0 <= r && r <= 255\n"
            "    ensures r -> (r & 127) == (cur & 127)\n"
            "    ensures r -> ((r & 128) == 128) == ((cur >>> 7) != 0)\n"
            "= if ((cur >>> 7) != 0) 128 else 0\n"
            "def main(): Void = ()\n",
        ),
        (
            "sleb32_drop_payload",
            "verified def sleb32Byte(cur: Int): Int\n"
            "    ensures r -> 0 <= r && r <= 255\n"
            "    ensures r -> (r & 127) == (cur & 127)\n"
            "    ensures r -> ((r & 128) == 0) == (-64 <= cur && cur <= 63)\n"
            "= if (-64 <= cur && cur <= 63) 0 else 128\n"
            "def main(): Void = ()\n",
        ),
        (
            "prod_root_promote_attached_private",
            "verified def isProdWiringRoot(\n"
            "    isTestFn: Bool, isTypeInv: Bool, isLifted: Bool,\n"
            "    isExecRoot: Bool, isPub: Bool, allowPubUnwired: Bool, isDetached: Bool\n"
            "): Bool\n"
            "    ensures r -> (isTestFn || isTypeInv || isLifted) ==> !r\n"
            "    ensures r -> (!isExecRoot && !isPub) ==> !r\n"
            "    ensures r -> (!isTestFn && !isTypeInv && !isLifted && isExecRoot && !isDetached) ==> r\n"
            "    ensures r -> (!isTestFn && !isTypeInv && !isLifted && allowPubUnwired && isPub) ==> r\n"
            "    ensures r -> (r && !allowPubUnwired) ==> (isExecRoot && !isDetached)\n"
            "    ensures r -> (r && isDetached) ==> (allowPubUnwired && isPub)\n"
            "= !isTestFn && !isTypeInv && !isLifted && ((isExecRoot && !isDetached) || (allowPubUnwired && (isPub || !isDetached)))\n"
            "def main(): Void = ()\n",
        ),
        (
            "adt_type_filter_always_false",
            "verified def cfaAdtTypeMayContainFn(\n"
            "    isKnownPrimOrContainer: Bool, anyTypeArgMayContainFn: Bool, inAdtReg: Bool, adtHasIntrinsicFn: Bool\n"
            "): Bool\n"
            "    ensures r -> anyTypeArgMayContainFn ==> r\n"
            "    ensures r -> (!isKnownPrimOrContainer && !inAdtReg) ==> r\n"
            "    ensures r -> (!isKnownPrimOrContainer && inAdtReg && adtHasIntrinsicFn) ==> r\n"
            "    ensures r -> (isKnownPrimOrContainer && !anyTypeArgMayContainFn) ==> !r\n"
            "    ensures r -> (!isKnownPrimOrContainer && inAdtReg && !adtHasIntrinsicFn && !anyTypeArgMayContainFn) ==> !r\n"
            "= false\n"
            "def main(): Void = ()\n",
        ),
        (
            "cfa_plan_field_edge_conflate_key0",
            "data CfaFieldDir { CfdLoad, CfdStore } : Eq\n"
            "data CfaFieldEdgePlan {\n"
            "    cfpValid: Bool, cfpObjId: Int, cfpFieldKey: Int, cfpPeerNode: Int, cfpDir: CfaFieldDir,\n"
            "} : Eq\n"
            "verified def cfaPlanFieldEdge(\n"
            "    objId: Int, ruleFieldKey: Int, peerNode: Int, dir: CfaFieldDir\n"
            "): CfaFieldEdgePlan\n"
            "    ensures r -> (objId < 0 || ruleFieldKey < 0 || peerNode < 0) ==> !r.cfpValid\n"
            "    ensures r -> (objId >= 0 && ruleFieldKey >= 0 && peerNode >= 0) ==> (\n"
            "        r.cfpValid && r.cfpObjId == objId && r.cfpFieldKey == ruleFieldKey && r.cfpPeerNode == peerNode && r.cfpDir == dir\n"
            "    )\n"
            "= if (objId >= 0 && ruleFieldKey >= 0 && peerNode >= 0) {\n"
            "    CfaFieldEdgePlan { cfpValid: true, cfpObjId: objId, cfpFieldKey: 1, cfpPeerNode: peerNode, cfpDir: dir }\n"
            "} else {\n"
            "    CfaFieldEdgePlan { cfpValid: false, cfpObjId: -1, cfpFieldKey: -1, cfpPeerNode: -1, cfpDir: dir }\n"
            "}\n"
            "def main(): Void = ()\n",
        ),
        (
            "build_cache_record_ignore_p7_sig",
            "verified def shouldRecordDefInBuildCache(\n"
            "    pass6Candidate: Bool, pass7CleanWarnings: Bool, pass7SchemeUpdated: Bool, pass7SigMatchesExplicit: Bool\n"
            "): Bool\n"
            "    ensures r -> (r ==> (pass6Candidate && pass7CleanWarnings))\n"
            "    ensures r -> (pass7SchemeUpdated ==> (r <==> (pass6Candidate && pass7CleanWarnings && pass7SigMatchesExplicit)))\n"
            "    ensures r -> (!pass7SchemeUpdated ==> (r <==> (pass6Candidate && pass7CleanWarnings)))\n"
            "= pass6Candidate && pass7CleanWarnings\n"
            "def main(): Void = ()\n",
        ),
    ]
    futs.append(pool.submit(_d1_run_inline_mutant_batch, kernel_mutants, name="d1_inline_muts:kernel_1", weight=2))

    std_proto_reasons = ("inductive_step_failed", "protocol_invariant_violated", "protocol_inductive_invariant")

    tv_proto_base = tv_proto_path.read_text(encoding="utf-8")
    tv_proto_mutants = [
        (
            "tv_oversized_lifetime_start",
            "= if (lifetimeStartSizeValid(markerBytes, s.slotBytes)) TvProtoState {",
            "= if (markerBytes > 0) TvProtoState {",
        ),
        (
            "tv_restore_keeps_dyn_live",
            "dynKind: if (s.dynKind == SkLive) SkEnded else s.dynKind,\n    dynLiveSize: 0,",
            "dynKind: s.dynKind,\n    dynLiveSize: s.dynLiveSize,",
        ),
        (
            "tv_non_lifo_outer_restore",
            "def protocolStep_outerStackRestore(s: TvProtoState): TvProtoState\n    requires !s.exitedClean\n        && s.outerSave == SpSaved\n        && s.innerSave != SpSaved",
            "def protocolStep_outerStackRestore(s: TvProtoState): TvProtoState\n    requires !s.exitedClean\n        && s.outerSave == SpSaved",
        ),
        (
            "tv_access_after_end",
            "def protocolStep_staticAccess(s: TvProtoState): TvProtoState\n    requires !s.exitedClean && s.staticKind == SkLive",
            "def protocolStep_staticAccess(s: TvProtoState): TvProtoState\n    requires !s.exitedClean && (s.staticKind == SkLive || s.staticKind == SkEnded)",
        ),
        (
            "tv_exit_with_live_slot",
            "def protocolStep_funcExit(s: TvProtoState): TvProtoState\n    requires !s.exitedClean\n        && (s.staticKind == SkUninit || s.staticKind == SkEnded)",
            "def protocolStep_funcExit(s: TvProtoState): TvProtoState\n    requires !s.exitedClean",
        ),
        (
            "tv_use_uninit_closure",
            "def protocolStep_closureUse(s: TvProtoState): TvProtoState\n    requires !s.exitedClean && s.staticKind == SkLive\n= match closureInitCheckUse(s.closureInit) {",
            "def protocolStep_closureUse(s: TvProtoState): TvProtoState\n    requires !s.exitedClean && s.staticKind == SkLive\n= match ErrOk {",
        ),
    ]
    tv_proto_batch = [
        ("stack_lifetime_tv", tv_proto_path, tv_proto_base, mname, old_s, new_s, ["--src-root", str(repo_root)], std_proto_reasons)
        for mname, old_s, new_s in tv_proto_mutants
    ]
    futs.append(pool.submit(_d1_run_proto_mutant_batch, tv_proto_batch, name="d1_proto_muts:stack_lifetime_tv", weight=5))

    tv_kernel_path = repo_root / "tools" / "ir_stack_verify" / "kernel.sdr"
    tv_kernel_base = tv_kernel_path.read_text(encoding="utf-8")
    tv_kernel_mutants = [
        (
            "tv_kmut_lt_start_size_valid",
            "pub verified def lifetimeStartSizeValid(markerBytes: Int, slotBytes: Int): Bool\n"
            "    ensures r -> r == (markerBytes > 0 && slotBytes > 0 && markerBytes <= slotBytes)\n"
            "        && (markerBytes <= 0 ==> !r)\n"
            "        && (slotBytes <= 0 ==> !r)\n"
            "        && (markerBytes > slotBytes ==> !r)\n"
            "= markerBytes > 0 && slotBytes > 0 && markerBytes <= slotBytes",
            "pub def lifetimeStartSizeValid(markerBytes: Int, slotBytes: Int): Bool\n"
            "= markerBytes > 0 && slotBytes > 0",
        ),
        (
            "tv_kmut_lt_start_marks_inited",
            "pub verified def closureInitOnLifetimeStart(st: ClosureInitState): ClosureInitState\n"
            "    ensures r -> (st == CiBottom ==> r == CiBottom)\n"
            "        && (st != CiBottom ==> r == CiUninit)\n"
            "= if (st == CiBottom) CiBottom else CiUninit",
            "pub def closureInitOnLifetimeStart(st: ClosureInitState): ClosureInitState\n"
            "= CiInited",
        ),
        (
            "tv_kmut_lt_end_keeps_inited",
            "pub verified def closureInitOnLifetimeEnd(st: ClosureInitState): ClosureInitState\n"
            "    ensures r -> (st == CiBottom ==> r == CiBottom)\n"
            "        && (st != CiBottom ==> r == CiUninit)\n"
            "= if (st == CiBottom) CiBottom else CiUninit",
            "pub def closureInitOnLifetimeEnd(st: ClosureInitState): ClosureInitState\n"
            "= st",
        ),
        (
            "tv_kmut_memset_keeps_inited",
            "pub verified def closureInitOnMemset(st: ClosureInitState, coversEntryPtr: Bool): ClosureInitState\n"
            "    ensures r -> (st == CiBottom ==> r == CiBottom)\n"
            "        && (st != CiBottom && coversEntryPtr ==> r == CiUninit)\n"
            "        && (st != CiBottom && !coversEntryPtr ==> r == st)\n"
            "= if (st == CiBottom) CiBottom\n"
            "  else if (coversEntryPtr) CiUninit\n"
            "  else st",
            "pub def closureInitOnMemset(st: ClosureInitState, coversEntryPtr: Bool): ClosureInitState\n"
            "= st",
        ),
        (
            "tv_kmut_store_accepts_null",
            "pub verified def closureStoreInitializesEntryPtr(\n"
            "    isPtrStore: Bool,\n"
            "    isAggStructStore: Bool,\n"
            "    valIsNullZeroOrUndef: Bool\n"
            "): Bool\n"
            "    ensures r -> (valIsNullZeroOrUndef ==> !r)\n"
            "        && ((!isPtrStore && !isAggStructStore) ==> !r)\n"
            "        && (r == ((isPtrStore || isAggStructStore) && !valIsNullZeroOrUndef))\n"
            "= (isPtrStore || isAggStructStore) && !valIsNullZeroOrUndef",
            "pub def closureStoreInitializesEntryPtr(\n"
            "    isPtrStore: Bool,\n"
            "    isAggStructStore: Bool,\n"
            "    valIsNullZeroOrUndef: Bool\n"
            "): Bool\n"
            "= isPtrStore || isAggStructStore",
        ),
        (
            "tv_kmut_memcpy_accepts_short",
            "pub verified def closureMemcpyInitializesEntryPtr(copyBytes: Int): Bool\n"
            "    ensures r -> (copyBytes < 8 ==> !r)\n"
            "        && (copyBytes >= 8 ==> r)\n"
            "= copyBytes >= 8",
            "pub def closureMemcpyInitializesEntryPtr(copyBytes: Int): Bool\n"
            "= copyBytes >= 4",
        ),
        (
            "tv_kmut_join_optimistic",
            "pub verified def closureInitJoin(a: ClosureInitState, b: ClosureInitState): ClosureInitState\n"
            "    ensures r -> (a == CiBottom ==> r == b)\n"
            "        && (b == CiBottom ==> r == a)\n"
            "        && (a == b ==> r == a)\n"
            "        && ((a == CiMaybeUninit || b == CiMaybeUninit) ==> r == CiMaybeUninit)\n"
            "        && ((a == CiUninit && b == CiInited) ==> r == CiMaybeUninit)\n"
            "        && ((a == CiInited && b == CiUninit) ==> r == CiMaybeUninit)\n"
            "        && closureInitRank(r) >= closureInitRank(a)\n"
            "        && closureInitRank(r) >= closureInitRank(b)\n"
            "        && (r != a ==> closureInitRank(r) > closureInitRank(a))\n"
            "= if (a == CiBottom) b\n"
            "  else if (b == CiBottom) a\n"
            "  else if (a == b) a\n"
            "  else CiMaybeUninit",
            "pub def closureInitJoin(a: ClosureInitState, b: ClosureInitState): ClosureInitState\n"
            "= if (a == CiInited || b == CiInited) CiInited else CiUninit",
        ),
        (
            "tv_kmut_check_use_allows_uninit",
            "pub verified def closureInitCheckUse(st: ClosureInitState): TransErr\n"
            "    ensures r -> (r == ErrOk <==> st == CiInited)\n"
            "        && ((st == CiUninit || st == CiMaybeUninit) ==> r == ErrUseUninitClosure)\n"
            "        && (st == CiBottom ==> r == ErrConflictState)\n"
            "= match st {\n"
            "    CiInited -> ErrOk,\n"
            "    CiUninit -> ErrUseUninitClosure,\n"
            "    CiMaybeUninit -> ErrUseUninitClosure,\n"
            "    CiBottom -> ErrConflictState,\n"
            "}",
            "pub def closureInitCheckUse(st: ClosureInitState): TransErr\n"
            "= ErrOk",
        ),
    ]
    futs.append(pool.submit(
        _d1_run_tv_kernel_mutant_batch, tv_kernel_path, tv_kernel_base, tv_proto_path, tv_kernel_mutants,
        name="d1_proto_muts:tv_kernel", weight=5,
    ))

    w5a_proto_specs = [
        (
            "conc_actor_lifecycle_protocol",
            conc_proto_path,
            ["--freestanding", "--src-root", str(conc_rt_root), "--steps", "3"],
            [
                (
                    "actor_accept_after_stop",
                    "= match actorEnqueueDecision(s.stopRequested) {\n    // Models `fatalMsg(\"Sidra runtime error: actorCall on stopped actor\\n\")`:",
                    "= match AeAccept {\n    // Models `fatalMsg(\"Sidra runtime error: actorCall on stopped actor\\n\")`:",
                ),
                (
                    "actor_stopped_call_null_box",
                    "abortedStoppedCalls: s.abortedStoppedCalls + 1,\n        completedNullBox: s.completedNullBox,",
                    "abortedStoppedCalls: s.abortedStoppedCalls,\n        completedNullBox: s.completedNullBox + 1,",
                ),
                (
                    "actor_exit_with_nonempty_queue",
                    "requires s.threadAlive && s.stopRequested && s.queuedMsgs == 0 && !s.inFlightCall",
                    "requires s.threadAlive && s.stopRequested",
                ),
            ],
        ),
    ]
    w5a_proto_batch = []
    for p_name, p_path, p_extra_cli, p_mutants in w5a_proto_specs:
        p_base = p_path.read_text(encoding="utf-8")
        for mname, old_s, new_s in p_mutants:
            w5a_proto_batch.append((p_name, p_path, p_base, mname, old_s, new_s, p_extra_cli, std_proto_reasons))
    futs.append(pool.submit(_d1_run_proto_mutant_batch, w5a_proto_batch, name="d1_proto_muts:conc_actor", weight=3))

    cfa_proto_specs = [
        (
            "wiring_cfa_protocol",
            cfa_proto_path,
            [
                (
                    "cfa_drop_pending_ab_on_seed",
                    "def protocolStep_seedTokA(s: WiringCfaState): WiringCfaState\n"
                    "    requires !s.tokInA\n"
                    "= {\n"
                    "    let ep = cfaPlanTokEnqueue(if (s.edgeAB) 1 else -1, s.tokInB || s.pendingAB);\n"
                    "    WiringCfaState {\n"
                    "        edgeAB: s.edgeAB,\n"
                    "        edgeBC: s.edgeBC,\n"
                    "        tokInA: true,\n"
                    "        tokInB: s.tokInB,\n"
                    "        tokInC: s.tokInC,\n"
                    "        pendingAB: s.pendingAB || ep.cepShouldEnqueue,",
                    "def protocolStep_seedTokA(s: WiringCfaState): WiringCfaState\n"
                    "    requires !s.tokInA\n"
                    "= {\n"
                    "    let ep = cfaPlanTokEnqueue(if (s.edgeAB) 1 else -1, s.tokInB || s.pendingAB);\n"
                    "    WiringCfaState {\n"
                    "        edgeAB: s.edgeAB,\n"
                    "        edgeBC: s.edgeBC,\n"
                    "        tokInA: true,\n"
                    "        tokInB: s.tokInB,\n"
                    "        tokInC: s.tokInC,\n"
                    "        pendingAB: s.pendingAB,",
                ),
                (
                    "cfa_drop_call_dispatch_on_drain_bc",
                    "def protocolStep_drainBC(s: WiringCfaState): WiringCfaState\n"
                    "    requires s.pendingBC\n"
                    "= {\n"
                    "    let dp = cfaPlanCallDispatch(s.callOnC, s.calleeActivated, false, false, false);\n"
                    "    WiringCfaState {\n"
                    "        edgeAB: s.edgeAB,\n"
                    "        edgeBC: s.edgeBC,\n"
                    "        tokInA: s.tokInA,\n"
                    "        tokInB: s.tokInB,\n"
                    "        tokInC: true,\n"
                    "        pendingAB: s.pendingAB,\n"
                    "        pendingBC: false,\n"
                    "        callOnC: s.callOnC,\n"
                    "        calleeActivated: s.calleeActivated || dp.cdpActivateCallee,",
                    "def protocolStep_drainBC(s: WiringCfaState): WiringCfaState\n"
                    "    requires s.pendingBC\n"
                    "= {\n"
                    "    let dp = cfaPlanCallDispatch(s.callOnC, s.calleeActivated, false, false, false);\n"
                    "    WiringCfaState {\n"
                    "        edgeAB: s.edgeAB,\n"
                    "        edgeBC: s.edgeBC,\n"
                    "        tokInA: s.tokInA,\n"
                    "        tokInB: s.tokInB,\n"
                    "        tokInC: true,\n"
                    "        pendingAB: s.pendingAB,\n"
                    "        pendingBC: false,\n"
                    "        callOnC: s.callOnC,\n"
                    "        calleeActivated: s.calleeActivated,",
                ),
            ],
        ),
        (
            "wiring_cfa_fields_protocol",
            cfa_fields_proto_path,
            [
                (
                    "cfa_drop_tuple_late_load_replay",
                    "def protocolStep_registerTupleLoadField1(s: WiringFieldProjState): WiringFieldProjState\n"
                    "    requires !s.tupleLoadReg\n"
                    "= {\n"
                    "    let plan = cfaPlanFieldEdge(if (s.tupleObjReady) 10 else -1, s.tupleKey1, 20, CfdLoad);",
                    "def protocolStep_registerTupleLoadField1(s: WiringFieldProjState): WiringFieldProjState\n"
                    "    requires !s.tupleLoadReg\n"
                    "= {\n"
                    "    let plan = cfaPlanFieldEdge(-1, s.tupleKey1, 20, CfdLoad);",
                ),
                (
                    "cfa_conflate_tuple_field0_into_field1",
                    "def protocolStep_registerTupleLoadField1(s: WiringFieldProjState): WiringFieldProjState\n"
                    "    requires !s.tupleLoadReg\n"
                    "= {\n"
                    "    let plan = cfaPlanFieldEdge(if (s.tupleObjReady) 10 else -1, s.tupleKey1, 20, CfdLoad);",
                    "def protocolStep_registerTupleLoadField1(s: WiringFieldProjState): WiringFieldProjState\n"
                    "    requires !s.tupleLoadReg\n"
                    "= {\n"
                    "    let plan = cfaPlanFieldEdge(if (s.tupleObjReady) 10 else -1, s.tupleKey0, 20, CfdLoad);",
                ),
                (
                    "cfa_drop_ctor_late_load_replay",
                    "def protocolStep_registerCtorLoadField1(s: WiringFieldProjState): WiringFieldProjState\n"
                    "    requires !s.ctorLoadReg\n"
                    "= {\n"
                    "    let plan = cfaPlanFieldEdge(if (s.ctorObjReady) 11 else -1, s.ctorKey1, 21, CfdLoad);",
                    "def protocolStep_registerCtorLoadField1(s: WiringFieldProjState): WiringFieldProjState\n"
                    "    requires !s.ctorLoadReg\n"
                    "= {\n"
                    "    let plan = cfaPlanFieldEdge(-1, s.ctorKey1, 21, CfdLoad);",
                ),
                (
                    "cfa_conflate_ctor_field0_into_field1",
                    "def protocolStep_registerCtorLoadField1(s: WiringFieldProjState): WiringFieldProjState\n"
                    "    requires !s.ctorLoadReg\n"
                    "= {\n"
                    "    let plan = cfaPlanFieldEdge(if (s.ctorObjReady) 11 else -1, s.ctorKey1, 21, CfdLoad);",
                    "def protocolStep_registerCtorLoadField1(s: WiringFieldProjState): WiringFieldProjState\n"
                    "    requires !s.ctorLoadReg\n"
                    "= {\n"
                    "    let plan = cfaPlanFieldEdge(if (s.ctorObjReady) 11 else -1, s.ctorKey0, 21, CfdLoad);",
                ),
            ],
        ),
    ]
    cfa_proto_batch = []
    for c_name, c_path, c_mutants in cfa_proto_specs:
        c_base = c_path.read_text(encoding="utf-8")
        for mname, old_s, new_s in c_mutants:
            cfa_proto_batch.append((c_name, c_path, c_base, mname, old_s, new_s, ["--src-root", str(repo_root / "src")], std_proto_reasons))
    futs.append(pool.submit(_d1_run_proto_mutant_batch, cfa_proto_batch, name="d1_proto_muts:wiring_cfa", weight=2))

    jp_base = jp_proto.read_text(encoding="utf-8")
    jp_reasons = ("inductive_step_failed", "protocol_invariant_violated", "protocol_inductive_invariant", "protocol_step_error")
    jp_proto_batch = [
        ("join_param_phase", jp_proto, jp_base, mname, old_s, new_s, ["--src-root", str(repo_root)], jp_reasons)
        for mname, old_s, new_s in [
            (
                "jp_finish_drop_shadow_guard",
                "    requires s.jpesPhase == JppPreShadowing && s.jpesShadowed == s.jpesTotal && s.jpesInvarAliases == 0",
                "    requires s.jpesPhase == JppPreShadowing && s.jpesInvarAliases == 0",
            ),
            (
                "jp_record_alias_in_preshadow",
                "    requires joinPhaseCanAliasInvar(s, true, true, true, true, true)",
                "    requires s.jpesPhase == JppPreShadowing && s.jpesInvarAliases < s.jpesTotal",
            ),
            (
                "jp_freeze_in_preshadow",
                "    requires s.jpesPhase == JppInvarResolving && s.jpesShadowed == s.jpesTotal",
                "    requires s.jpesPhase == JppPreShadowing",
            ),
        ]
    ]
    futs.append(pool.submit(_d1_run_proto_mutant_batch, jp_proto_batch, name="d1_proto_muts:join_param_phase", weight=18))

    w2a_mutants = [
        (
            "mulFits_i64max_x3",
            repo_root / "src" / "core" / "facts" / "scalar.sdr",
            "    else !(p == wMin && b == -1) && p / b == a",
            "    else (a == 9223372036854775807 && b == 3) || (!(p == wMin && b == -1) && p / b == a)",
            ["--fn", "mulFitsSigned"],
        ),
        (
            "arrayMaxSafeLen_drop_div",
            repo_root / "src" / "codegen" / "intrinsics.sdr",
            "  else (arrayMaxAllocBytes() - headerBytes) / elemSz",
            "  else (arrayMaxAllocBytes() - headerBytes)",
            ["--fn", "arrayMaxSafeLen"],
        ),
        (
            "arrayLenCheck_signed_unproven",
            repo_root / "verify" / "wave2a_arith_theorems.sdr",
            "    else (len ^ ((-9223372036854775807) - 1)) <= (maxLen ^ ((-9223372036854775807) - 1))",
            "    else len <= maxLen",
            ["--fn", "arrayLenCheckSafe"],
        ),
        (
            "refConstFact_hardcode_w64",
            repo_root / "src" / "core" / "facts" / "env.sdr",
            "    rfWidth: w, rfMin: Some(k), rfMax: Some(k),",
            "    rfWidth: RefW64, rfMin: Some(k), rfMax: Some(k),",
            ["--fn", "refConstFact"],
        ),
        (
            "divConstIsTotal_always_false",
            repo_root / "src" / "core" / "purity.sdr",
            "= if (isInt32 && (divisor < -2147483648 || divisor > 2147483647)) false\n  else if (posOnly) divisor > 0\n  else divisor != 0 && divisor != -1",
            "= false",
            ["--fn", "divConstIsTotal"],
        ),
        (
            "deepImmTarjanEdgeStep_reexpand_settled",
            repo_root / "src" / "core" / "purity" / "scc_kernel.sdr",
            "= if (isSettled) DeepImmDfsStep { didsExpand: false, didsNextLow: curLow }",
            "= if (isSettled) DeepImmDfsStep { didsExpand: true, didsNextLow: curLow }",
            ["--fn", "deepImmTarjanEdgeStep"],
        ),
        (
            "deepImmTarjanEdgeStep_settled_lowers_low",
            repo_root / "src" / "core" / "purity" / "scc_kernel.sdr",
            "= if (isSettled) DeepImmDfsStep { didsExpand: false, didsNextLow: curLow }",
            "= if (isSettled) DeepImmDfsStep { didsExpand: false, didsNextLow: if (targetIdx < curLow) targetIdx else curLow }",
            ["--fn", "deepImmTarjanEdgeStep"],
        ),
        (
            "deepImmSccMergeMember_relax_32",
            repo_root / "src" / "core" / "purity" / "scc_kernel.sdr",
            "    let nextOk = acc.disaOk && localOk && nextH < 32;",
            "    let nextOk = acc.disaOk && localOk && nextH <= 32;",
            ["--fn", "deepImmSccMergeMember"],
        ),
        (
            "deepImmSccMergeEdge_drop_unsettled",
            repo_root / "src" / "core" / "purity" / "scc_kernel.sdr",
            "else if (!targetSettled) DeepImmSccAcc { disaOk: false, disaHeight: 32 }",
            "else if (!targetSettled) acc",
            ["--fn", "deepImmSccMergeEdge"],
        ),
        (
            "deepImmSccMergeEdge_relax_32",
            repo_root / "src" / "core" / "purity" / "scc_kernel.sdr",
            "    let nextOk = acc.disaOk && targetOk && nextH < 32;",
            "    let nextOk = acc.disaOk && targetOk && nextH <= 32;",
            ["--fn", "deepImmSccMergeEdge"],
        ),
        (
            "patBindsTarget_drop_tuple",
            repo_root / "src" / "core" / "facts" / "loops.sdr",
            "    PatTuple(ps) -> patListBindsTarget(ps, nm),",
            "    PatTuple(_) -> false,",
            ["--bound-adt", "3", "--fn", "patBindsTarget"],
        ),
        (
            "nextVacuityDepth_jump_to_max",
            repo_root / "src" / "verify" / "protocol.sdr",
            "  else if (curDepth > maxDepth / 2) maxDepth\n  else curDepth * 2",
            "  else maxDepth",
            ["--fn", "nextVacuityDepth"],
        ),
        (
            "nextVacuityDepth_drop_overflow_guard",
            repo_root / "src" / "verify" / "protocol.sdr",
            "  else if (curDepth > maxDepth / 2) maxDepth\n  else curDepth * 2",
            "  else curDepth * 2",
            ["--fn", "nextVacuityDepth"],
        ),
        (
            "vacPlanEnqueue_drop_dup_guard",
            repo_root / "src" / "verify" / "protocol.sdr",
            "= if (alreadySeenIdx) (VeaDuplicate, seen, cached, pending)",
            "= if (alreadySeenIdx) (VeaCacheHit, seen, cached, pending)",
            ["--fn", "vacPlanEnqueue"],
        ),
        (
            "vacPlanEnqueue_cache_increments_pending",
            repo_root / "src" / "verify" / "protocol.sdr",
            "  else if (hasCachedProof) (VeaCacheHit, seen + 1, cached + 1, pending)",
            "  else if (hasCachedProof) (VeaCacheHit, seen + 1, cached + 1, pending + 1)",
            ["--fn", "vacPlanEnqueue"],
        ),
        (
            "vacClassifyOutcome_cached_as_new",
            repo_root / "src" / "verify" / "protocol.sdr",
            "  else if (isCachedUnsat) (VaoVacCached, false)",
            "  else if (isCachedUnsat) (VaoVacNew, false)",
            ["--fn", "vacClassifyOutcome"],
        ),
        (
            "vacClassifyOutcome_drop_err_precedence",
            repo_root / "src" / "verify" / "protocol.sdr",
            "= if (hasErr) (VaoError, true)\n  else if (isCachedUnsat) (VaoVacCached, false)",
            "= if (isCachedUnsat) (VaoVacCached, false)\n  else if (hasErr) (VaoError, true)",
            ["--fn", "vacClassifyOutcome"],
        ),
        (
            "classifySolverAnswer_unknown_as_unsat",
            repo_root / "src" / "verify" / "solver" / "workers.sdr",
            "  Unknown -> VakUnknown,",
            "  Unknown -> VakUnsat,",
            ["--fn", "classifySolverAnswer"],
        ),
        (
            "resolveGlobalCacheRootOrigin_sidra_home_beats_xdg",
            repo_root / "src" / "cache_store" / "cas_kernel.sdr",
            "= if (hasAbsXdg) {\n    GcrXdgCache\n} else if (hasExplicitSidraHome) {\n    GcrSidraHomeCache",
            "= if (hasExplicitSidraHome) {\n    GcrSidraHomeCache\n} else if (hasAbsXdg) {\n    GcrXdgCache",
            ["--fn", "resolveGlobalCacheRootOrigin"],
        ),
        (
            "decideGenMetaEntryRetention_downgrade_prev_installed",
            repo_root / "src" / "cache_store" / "cas_kernel.sdr",
            "} else if (prevInstalled || matchesCurBinDir) {",
            "} else if (matchesCurBinDir) {",
            ["--fn", "decideGenMetaEntryRetention"],
        ),
        (
            "decideGenMetaEntryRetention_evict_installed_by_noninst",
            repo_root / "src" / "cache_store" / "cas_kernel.sdr",
            "} else if (prevInstalled || matchesCurBinDir) {\n    if (installedCount < maxInstalled) {",
            "} else if (prevInstalled || matchesCurBinDir) {\n    if (nonInstCount < maxNonInst) {",
            ["--fn", "decideGenMetaEntryRetention"],
        ),
        (
            "decideGenMetaEntryRetention_wrong_bytes_accum",
            repo_root / "src" / "cache_store" / "cas_kernel.sdr",
            "            gmrAction: GmsKeepInstalled,\n            gmrKeepAsInstalled: true,\n            gmrNextInstalled: installedCount + 1,\n            gmrNextNonInst: nonInstCount,\n            gmrNextUsedBytes: usedBytes + entryBytes,",
            "            gmrAction: GmsKeepInstalled,\n            gmrKeepAsInstalled: true,\n            gmrNextInstalled: installedCount + 1,\n            gmrNextNonInst: nonInstCount,\n            gmrNextUsedBytes: usedBytes,",
            ["--fn", "decideGenMetaEntryRetention"],
        ),
        (
            "decideGenMetaEntryRetention_wrong_count_accum",
            repo_root / "src" / "cache_store" / "cas_kernel.sdr",
            "            gmrAction: GmsKeepLive,\n            gmrKeepAsInstalled: false,\n            gmrNextInstalled: installedCount,\n            gmrNextNonInst: nonInstCount + 1,",
            "            gmrAction: GmsKeepLive,\n            gmrKeepAsInstalled: false,\n            gmrNextInstalled: installedCount + 1,\n            gmrNextNonInst: nonInstCount,",
            ["--fn", "decideGenMetaEntryRetention"],
        ),
        (
            "decideGenMetaEntryRetention_exceed_max_bytes",
            repo_root / "src" / "cache_store" / "cas_kernel.sdr",
            "} else if (usedBytes + entryBytes > maxBytes) {",
            "} else if (usedBytes > maxBytes) {",
            ["--fn", "decideGenMetaEntryRetention"],
        ),
        (
            "decideGenMetaEntryRetention_quota_reset_installed",
            repo_root / "src" / "cache_store" / "cas_kernel.sdr",
            "    } else {\n        GenMetaRetentionStep {\n            gmrAction: GmsDropBudget,\n            gmrKeepAsInstalled: false,\n            gmrNextInstalled: installedCount,\n            gmrNextNonInst: nonInstCount,\n            gmrNextUsedBytes: usedBytes,\n        }\n    }\n} else {",
            "    } else {\n        GenMetaRetentionStep {\n            gmrAction: GmsDropBudget,\n            gmrKeepAsInstalled: false,\n            gmrNextInstalled: 0,\n            gmrNextNonInst: nonInstCount,\n            gmrNextUsedBytes: usedBytes,\n        }\n    }\n} else {",
            ["--fn", "decideGenMetaEntryRetention"],
        ),
        (
            "decideGenMetaEntryRetention_quota_reset_noninst",
            repo_root / "src" / "cache_store" / "cas_kernel.sdr",
            "    } else {\n        GenMetaRetentionStep {\n            gmrAction: GmsDropBudget,\n            gmrKeepAsInstalled: false,\n            gmrNextInstalled: installedCount,\n            gmrNextNonInst: nonInstCount,\n            gmrNextUsedBytes: usedBytes,\n        }\n    }\n}\n",
            "    } else {\n        GenMetaRetentionStep {\n            gmrAction: GmsDropBudget,\n            gmrKeepAsInstalled: false,\n            gmrNextInstalled: installedCount,\n            gmrNextNonInst: 0,\n            gmrNextUsedBytes: usedBytes,\n        }\n    }\n}\n",
            ["--fn", "decideGenMetaEntryRetention"],
        ),
        (
            "decideGenMetaEntryRetention_quota_reset_bytes",
            repo_root / "src" / "cache_store" / "cas_kernel.sdr",
            "    } else {\n        GenMetaRetentionStep {\n            gmrAction: GmsDropBudget,\n            gmrKeepAsInstalled: false,\n            gmrNextInstalled: installedCount,\n            gmrNextNonInst: nonInstCount,\n            gmrNextUsedBytes: usedBytes,\n        }\n    }\n} else {",
            "    } else {\n        GenMetaRetentionStep {\n            gmrAction: GmsDropBudget,\n            gmrKeepAsInstalled: false,\n            gmrNextInstalled: installedCount,\n            gmrNextNonInst: nonInstCount,\n            gmrNextUsedBytes: 0,\n        }\n    }\n} else {",
            ["--fn", "decideGenMetaEntryRetention"],
        ),
        (
            "decideGenMetaEntryRetention_drop_inst_fill_noninst",
            repo_root / "src" / "cache_store" / "cas_kernel.sdr",
            "    } else {\n        GenMetaRetentionStep {\n            gmrAction: GmsDropBudget,\n            gmrKeepAsInstalled: false,\n            gmrNextInstalled: installedCount,\n            gmrNextNonInst: nonInstCount,\n            gmrNextUsedBytes: usedBytes,\n        }\n    }\n} else {",
            "    } else {\n        GenMetaRetentionStep {\n            gmrAction: GmsDropBudget,\n            gmrKeepAsInstalled: false,\n            gmrNextInstalled: installedCount,\n            gmrNextNonInst: maxNonInst,\n            gmrNextUsedBytes: usedBytes,\n        }\n    }\n} else {",
            ["--fn", "decideGenMetaEntryRetention"],
        ),
        (
            "planPreLockKeyClaim_off_by_one_le",
            repo_root / "src" / "cache_store" / "cas_kernel.sdr",
            "} else if (heldStripeCount < maxHeldStripes) {\n    PlaTryAcquireNewStripe",
            "} else if (heldStripeCount <= maxHeldStripes) {\n    PlaTryAcquireNewStripe",
            ["--fn", "planPreLockKeyClaim"],
        ),
        (
            "planPreLockKeyClaim_always_defer",
            repo_root / "src" / "cache_store" / "cas_kernel.sdr",
            "} else if (heldStripeCount < maxHeldStripes) {\n    PlaTryAcquireNewStripe",
            "} else if (heldStripeCount < maxHeldStripes) {\n    PlaDeferBudget",
            ["--fn", "planPreLockKeyClaim"],
        ),
        (
            "computeVerifyWaveFdBudget_exceeds_nofile",
            repo_root / "src" / "cache_store" / "cas_kernel.sdr",
            "    let maxStripes =\n        if (remForStripes < 1) 1\n        else if (remForStripes > 24) 24\n        else remForStripes;",
            "    let maxStripes = 24;",
            ["--fn", "computeVerifyWaveFdBudget"],
        ),
        (
            "classifySolverCheckStrategy_cvc_uses_z3_tactic",
            repo_root / "src" / "verify" / "solver" / "cas_kernel.sdr",
            "= if (proto != SpZ3 || logicClass == SlcDirect) ScsDirectCheckSat",
            "= if (logicClass == SlcDirect) ScsDirectCheckSat",
            ["--fn", "classifySolverCheckStrategy"],
        ),
        (
            "verifyCasLookupMode_allow_bounded_adt",
            repo_root / "src" / "verify" / "solver" / "cas_kernel.sdr",
            "= if (sessionCacheEnabled && queryCacheAllowed && !usedBoundedAdt) VcmActiveContentAddressed",
            "= if (sessionCacheEnabled && queryCacheAllowed) VcmActiveContentAddressed",
            ["--fn", "verifyCasLookupMode"],
        ),
        (
            "verifyCasLookupMode_ignore_cache_disabled",
            repo_root / "src" / "verify" / "solver" / "cas_kernel.sdr",
            "= if (sessionCacheEnabled && queryCacheAllowed && !usedBoundedAdt) VcmActiveContentAddressed",
            "= if (queryCacheAllowed && !usedBoundedAdt) VcmActiveContentAddressed",
            ["--fn", "verifyCasLookupMode"],
        ),
        (
            "verifyCasLookupMode_ignore_query_cache_allowed",
            repo_root / "src" / "verify" / "solver" / "cas_kernel.sdr",
            "= if (sessionCacheEnabled && queryCacheAllowed && !usedBoundedAdt) VcmActiveContentAddressed",
            "= if (sessionCacheEnabled && !usedBoundedAdt) VcmActiveContentAddressed",
            ["--fn", "verifyCasLookupMode"],
        ),
        (
            "acceptVerifyProofBytes_drop_header_space",
            repo_root / "src" / "verify" / "solver" / "cas_kernel.sdr",
            "    let tagOk = n >= 6 && strSlice(txt, 0, 6) == \"unsat \";",
            "    let tagOk = n >= 5 && strSlice(txt, 0, 5) == \"unsat\";",
            ["--fn", "acceptVerifyProofBytes"],
        ),
        (
            "acceptVerifyProofBytes_ignore_key_match",
            repo_root / "src" / "verify" / "solver" / "cas_kernel.sdr",
            "    tagOk && keyOk && lenOk && lfOk",
            "    tagOk && lenOk && lfOk",
            ["--fn", "acceptVerifyProofBytes"],
        ),
        (
            "acceptVerifyProofBytes_ignore_len",
            repo_root / "src" / "verify" / "solver" / "cas_kernel.sdr",
            "    tagOk && keyOk && lenOk && lfOk",
            "    tagOk && keyOk && lfOk",
            ["--fn", "acceptVerifyProofBytes"],
        ),
        (
            "acceptVerifyProofBytes_ignore_lf",
            repo_root / "src" / "verify" / "solver" / "cas_kernel.sdr",
            "    tagOk && keyOk && lenOk && lfOk",
            "    tagOk && keyOk && lenOk",
            ["--fn", "acceptVerifyProofBytes"],
        ),
        (
            "decideSameWaveDupAction_reuse_sat_mismatch",
            repo_root / "src" / "verify" / "solver" / "cas_kernel.sdr",
            "= if (leaderAnsKind == VakSat && wantModel && !modelDeclsMatch) DfaFetchOwnModel",
            "= if (false) DfaFetchOwnModel",
            ["--fn", "decideSameWaveDupAction"],
        ),
        (
            "modCasStageSatisfies_allow_typed_for_core",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "= artifactStage == McsCoreChecked || requiredStage == McsTypedOnly",
            "= true",
            ["--fn", "modCasStageSatisfies"],
        ),
        (
            "frontendCasDecision_ignore_invalid_key",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "} else if (!hasValidCacheKey) {\n    FcdFullWithModCas\n} else if (exactTreeHit) {",
            "} else if (exactTreeHit) {",
            ["--fn", "frontendCasDecision"],
        ),
        (
            "frontendCasDecision_allow_overflow_dirty",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "} else if (hasBaseSnap && dirtyModCount >= 1 && dirtyModCount <= maxDirtyMods && cleanRootCount >= minCleanRootMods) {",
            "} else if (hasBaseSnap && dirtyModCount >= 1 && dirtyModCount <= maxDirtyMods + 1 && cleanRootCount >= minCleanRootMods) {",
            ["--fn", "frontendCasDecision"],
        ),
        (
            "frontendCasDecision_skip_incremental",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "} else if (hasBaseSnap && dirtyModCount >= 1 && dirtyModCount <= maxDirtyMods && cleanRootCount >= minCleanRootMods) {\n    FcdIncrementalSdri\n} else {",
            "} else if (false) {\n    FcdIncrementalSdri\n} else {",
            ["--fn", "frontendCasDecision"],
        ),
        (
            "planFrontendCheckDispatch_sf_on_exact",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "    FcdExactHit -> FchReturnExact,",
            "    FcdExactHit -> FchEnterSf,",
            ["--fn", "planFrontendCheckDispatch"],
        ),
        (
            "planFrontendCheckDispatch_reenter_sf_when_owner",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "        if (sfState == FsfUnowned && hasLockDir && hasValidKey) FchEnterSf",
            "        if (hasLockDir && hasValidKey) FchEnterSf",
            ["--fn", "planFrontendCheckDispatch"],
        ),
        (
            "planFrontendSdriFallback_unlocked_cold_direct",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "= if (sfState == FsfUnowned && hasLockDir && hasValidKey) FfdEnterSf else FfdRunCold",
            "= FfdRunCold",
            ["--fn", "planFrontendSdriFallback"],
        ),
        (
            "planFrontendSdriFallback_reenter_sf_when_owner",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "= if (sfState == FsfUnowned && hasLockDir && hasValidKey) FfdEnterSf else FfdRunCold",
            "= if (hasLockDir && hasValidKey) FfdEnterSf else FfdRunCold",
            ["--fn", "planFrontendSdriFallback"],
        ),
        (
            "selectBetterTipCandidate_ignore_neg_probes",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "    let admissible =\n        candNegProbesClean\n        && candAllCleanEditableOk",
            "    let admissible =\n        candAllCleanEditableOk",
            ["--fn", "selectBetterTipCandidate"],
        ),
        (
            "selectBetterTipCandidate_prefer_dirtier",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "    } else if (candDirty < curDirty) {\n        true",
            "    } else if (candDirty > curDirty) {\n        true",
            ["--fn", "selectBetterTipCandidate"],
        ),
        (
            "selectBetterTipCandidate_reject_first_dirty",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "    } else if (!hasCurBest) {\n        true",
            "    } else if (!hasCurBest) {\n        candDirty == 0",
            ["--fn", "selectBetterTipCandidate"],
        ),
        (
            "selectBetterTipCandidate_ignore_own_wt_tie",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "    } else if (candDirty == curDirty) {\n        candOwnWt && !curOwnWt",
            "    } else if (candDirty == curDirty) {\n        false",
            ["--fn", "selectBetterTipCandidate"],
        ),
        (
            "planTipRingInsert_clobber_anchor_slot0",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "    let targetPos = if (isFullAnchor || !hasAnchorInSlot0) 0 else 1;",
            "    let targetPos = 0;",
            ["--fn", "planTipRingInsert"],
        ),
        (
            "modCasEligibility_allow_unann",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "= cacheEnabled && !isFreestanding && !modHasUnann && !closureHasUnannPub && !hasExternalRef",
            "= cacheEnabled && !isFreestanding && !closureHasUnannPub && !hasExternalRef",
            ["--fn", "modCasEligibility"],
        ),
        (
            "classifyModCasProbe_allow_typed_for_core",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "} else if (artifactFound && modCasStageSatisfies(artifactStage, requiredStage) && queryDepsMatch && depPubSigsMatch) {",
            "} else if (artifactFound && queryDepsMatch && depPubSigsMatch) {",
            ["--fn", "classifyModCasProbe"],
        ),
        (
            "classifyModCasProbe_ineligible_as_miss",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "= if (!eligible) {\n    MpoIneligible",
            "= if (!eligible) {\n    MpoMiss",
            ["--fn", "classifyModCasProbe"],
        ),
        (
            "classifyModCasProbe_skip_qdeps_check",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "} else if (artifactFound && modCasStageSatisfies(artifactStage, requiredStage) && queryDepsMatch && depPubSigsMatch) {",
            "} else if (artifactFound && modCasStageSatisfies(artifactStage, requiredStage) && depPubSigsMatch) {",
            ["--fn", "classifyModCasProbe"],
        ),
        (
            "decideModCasPostAction_commit_on_dep_div",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "= if ((hadError || substLeaked || missedDepPubDiverged) && hasAnyCacheHit) {",
            "= if ((hadError || substLeaked) && hasAnyCacheHit) {",
            ["--fn", "decideModCasPostAction"],
        ),
        (
            "modCasCanPublish_allow_global_field_infer",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "    && eligible\n    && !usedGlobalFieldInfer\n    && hasValidKey",
            "    && eligible\n    && hasValidKey",
            ["--fn", "modCasCanPublish"],
        ),
        (
            "modCasCanPublish_allow_typed_as_core",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "= postAction == MpaCommitClean\n    && modCasStageSatisfies(completedStage, requiredStage)",
            "= postAction == MpaCommitClean",
            ["--fn", "modCasCanPublish"],
        ),
        (
            "buildCacheNeedsInferSnapshot_drop_missed_deps",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "= (needCallerSnap || hasWatchedTargets || hasExpectedMissedDeps, needCallerSnap)",
            "= (needCallerSnap || hasWatchedTargets, needCallerSnap)",
            ["--fn", "buildCacheNeedsInferSnapshot"],
        ),
        (
            "buildCacheNeedsInferSnapshot_always_cap_snap",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "= (needCallerSnap || hasWatchedTargets || hasExpectedMissedDeps, needCallerSnap)",
            "= (needCallerSnap || hasWatchedTargets || hasExpectedMissedDeps, true)",
            ["--fn", "buildCacheNeedsInferSnapshot"],
        ),
        (
            "statShardShouldAdmit_ignore_cap",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "= identitySafe && !alreadyMatches && (keyExists || curShardEntries < maxShardEntries)",
            "= identitySafe && !alreadyMatches",
            ["--fn", "statShardShouldAdmit"],
        ),
        (
            "statShardShouldAdmit_ignore_identity_safe",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "= identitySafe && !alreadyMatches && (keyExists || curShardEntries < maxShardEntries)",
            "= !alreadyMatches && (keyExists || curShardEntries < maxShardEntries)",
            ["--fn", "statShardShouldAdmit"],
        ),
        (
            "statShardShouldAdmit_reject_existing_at_cap",
            repo_root / "src" / "cache_store" / "frontend_kernel.sdr",
            "= identitySafe && !alreadyMatches && (keyExists || curShardEntries < maxShardEntries)",
            "= identitySafe && !alreadyMatches && curShardEntries < maxShardEntries",
            ["--fn", "statShardShouldAdmit"],
        ),
        (
            "devCoreAdtRegistryPlan_drop_count_bound",
            repo_root / "src" / "dev_cgu_cache" / "kernel.sdr",
            "= if (allInferAdtsInSnap && snapCoreAdtCount >= inferAdtCount) DarpUseSnapshot else DarpFallbackFull",
            "= if (allInferAdtsInSnap) DarpUseSnapshot else DarpFallbackFull",
            ["--fn", "devCoreAdtRegistryPlan"],
        ),
        (
            "devDirtyLoweringDecision_ignore_effects",
            repo_root / "src" / "dev_cgu_cache" / "kernel.sdr",
            "= if (dirtyUsesEffects || hasCrossBucketPcoFast || existingSigDrifted || prunedGlobDepImpure || hasMissingRef)",
            "= if (hasCrossBucketPcoFast || existingSigDrifted || prunedGlobDepImpure || hasMissingRef)",
            ["--fn", "devDirtyLoweringDecision"],
        ),
        (
            "devDirtyLoweringDecision_ignore_sig_drift",
            repo_root / "src" / "dev_cgu_cache" / "kernel.sdr",
            "= if (dirtyUsesEffects || hasCrossBucketPcoFast || existingSigDrifted || prunedGlobDepImpure || hasMissingRef)",
            "= if (dirtyUsesEffects || hasCrossBucketPcoFast || prunedGlobDepImpure || hasMissingRef)",
            ["--fn", "devDirtyLoweringDecision"],
        ),
        (
            "devBucketWeightStable_le_boundary",
            repo_root / "src" / "dev_cgu_cache" / "kernel.sdr",
            "  else if (isCoalescedBucket) !hasModWeight || modWeight < smallThreshold",
            "  else if (isCoalescedBucket) !hasModWeight || modWeight <= smallThreshold",
            ["--fn", "devBucketWeightStable"],
        ),
        (
            "devWholeProgEnvDecision_ignore_fiber_expansion",
            repo_root / "src" / "dev_cgu_cache" / "kernel.sdr",
            "= if (!hasSnapMeta || needNewExtCallback || (dirtyUsesFibers && !snapUsesFibers))",
            "= if (!hasSnapMeta || needNewExtCallback)",
            ["--fn", "devWholeProgEnvDecision"],
        ),
        (
            "parCodegenPlan_clamp_chunk_to_16",
            repo_root / "src" / "codegen" / "par_kernel.sdr",
            "          (true, effW0, chunkSz)",
            "          (true, effW0, 16)",
            ["--fn", "parCodegenPlan"],
        ),
        (
            "parCodegenPlan_cap_chunk_to_4096",
            repo_root / "src" / "codegen" / "par_kernel.sdr",
            "          (true, effW0, chunkSz)",
            "          (true, effW0, 4096)",
            ["--fn", "parCodegenPlan"],
        ),
        (
            "parCodegenPlan_invert_chunk_to_4096",
            repo_root / "src" / "codegen" / "par_kernel.sdr",
            "                  if (rawChunk < 16) 16 else rawChunk",
            "                  if (rawChunk > 16) 4096 else rawChunk",
            ["--fn", "parCodegenPlan"],
        ),
        (
            "parBatchWavePlan_enable_below_min_tasks",
            repo_root / "src" / "par_pool.sdr",
            "= if (maxJobs <= 1 || nTasks < minTasks) (false, 1, 16)",
            "= if (maxJobs <= 1) (false, 1, 16)",
            ["--fn", "parBatchWavePlan"],
        ),
        (
            "parBatchWavePlan_enable_single_job",
            repo_root / "src" / "par_pool.sdr",
            "      if (effW <= 1) (false, 1, 16)",
            "      if (effW < 1) (false, 1, 16)",
            ["--fn", "parBatchWavePlan"],
        ),
        (
            "vacDecideNextStep_drop_unk_retry",
            repo_root / "src" / "verify" / "protocol.sdr",
            "  else if (executedDepth < escalateSteps) (VsdEscalate, vacCount + unkCount, nextVacuityDepth(executedDepth, escalateSteps))",
            "  else if (executedDepth < escalateSteps) (VsdEscalate, vacCount, nextVacuityDepth(executedDepth, escalateSteps))",
            ["--fn", "vacDecideNextStep"],
        ),
        (
            "vacDecideNextStep_stale_checked_bound",
            repo_root / "src" / "verify" / "protocol.sdr",
            "  else if (vacCount > 0) (VsdFoundVacuous, 0, executedDepth)",
            "  else if (vacCount > 0) (VsdFoundVacuous, 0, 1)",
            ["--fn", "vacDecideNextStep"],
        ),
        (
            "resolveTestWorkers_env_overrides_cli",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "        if (cliJobs > 0) cliJobs\n        else if (envJobs > 0) envJobs",
            "        if (envJobs > 0) envJobs\n        else if (cliJobs > 0) cliJobs",
            ["--fn", "resolveTestWorkers"],
        ),
        (
            "nullNicheFitsSentinels_allow_16",
            repo_root / "src" / "core" / "layout.sdr",
            "= nullaryCount >= 1 && baseSentinel <= maxSentinel && baseSentinel + nullaryCount - 1 <= maxSentinel",
            "= nullaryCount >= 1 && baseSentinel <= maxSentinel && baseSentinel + nullaryCount - 1 <= maxSentinel + 1",
            ["--fn", "nullNicheFitsSentinels"],
        ),
        (
            "scalarNicheFits_allow_257",
            repo_root / "src" / "core" / "layout.sdr",
            "= innerCard >= 2 && nullaryCount >= 1 && innerCard + nullaryCount <= 256",
            "= innerCard >= 2 && nullaryCount >= 1 && innerCard + nullaryCount <= 257",
            ["--fn", "scalarNicheFits"],
        ),
        (
            "shiftMaskCanElide_off_by_one",
            repo_root / "src" / "core" / "facts" / "scalar.sdr",
            "    let limit: Int64 = if (is32) 31 else 63;\n    0 <= mn && mn <= mx && mx <= limit",
            "    let limit: Int64 = if (is32) 32 else 64;\n    0 <= mn && mn <= mx && mx <= limit",
            ["--fn", "shiftMaskCanElide"],
        ),
        (
            "affineWindowIntervalSafe_drop_overflow_guard",
            repo_root / "src" / "core" / "facts" / "rel.sdr",
            "  && baseMax <= 9223372036854775807 - idxMax\n  && baseMax + idxMax < lenMin",
            "  && baseMax + idxMax < lenMin",
            ["--fn", "affineWindowIntervalSafe"],
        ),
        (
            "stridedSymbolicValid_allow_c_eq_k",
            repo_root / "src" / "core" / "facts" / "rel.sdr",
            "= k >= 1 && 0 <= c && c < k && boundMax >= 0 && boundMax <= 9223372036854775807 / k",
            "= k >= 1 && 0 <= c && c <= k && boundMax >= 0 && boundMax <= 9223372036854775807 / k",
            ["--fn", "stridedSymbolicValid"],
        ),
        (
            "arrayLenMaxForElemBytes_drop_div",
            repo_root / "src" / "core" / "facts" / "env.sdr",
            "  if (elemBytes <= 0) cap else cap / elemBytes",
            "  cap",
            ["--fn", "arrayLenMaxForElemBytes"],
        ),
        (
            "interprocEffectIsNonMutating_allow_rank2",
            repo_root / "src" / "core" / "facts" / "env.sdr",
            "= rank == 0 || rank == 1 || rank == 3 || rank == 4",
            "= rank != 99",
            ["--fn", "interprocEffectIsNonMutating"],
        ),
        (
            "strSliceCheckDecision_drop_a2Clean_on_endLeLen",
            repo_root / "src" / "core" / "facts" / "rel.sdr",
            "  let elideEndLeLen = sLenKnown && a2Clean && endLeLenPostA1;",
            "  let elideEndLeLen = sLenKnown && endLeLenPostA1;",
            ["--fn", "strSliceCheckDecision"],
        ),
        (
            "unboxedNullaryVariantIsAllZeroBits_allow_scalar_niche",
            repo_root / "src" / "core" / "layout.sdr",
            "    UaScalarNiche -> hasSentinel && sentinelVal == 0,",
            "    UaScalarNiche -> tag == 0,",
            ["--fn", "unboxedNullaryVariantIsAllZeroBits"],
        ),
        (
            "scalarNicheDefaultByte_drop_inner_payload",
            repo_root / "src" / "core" / "layout.sdr",
            "= if (tag0IsNullary) sentinel0 else innerDefaultByte",
            "= if (tag0IsNullary) sentinel0 else 0",
            ["--fn", "scalarNicheDefaultByte"],
        ),
        (
            "boxedAdtDefaultDecision_ignore_zst_nullable",
            repo_root / "src" / "core" / "layout.sdr",
            "= if (isInlineCell || (isNullableBoxed && nbNullTag == 0)) BdkZeroNull",
            "= if (isInlineCell || (isNullableBoxed && nbNullTag == 0 && !tag0HasFields)) BdkZeroNull",
            ["--fn", "boxedAdtDefaultDecision"],
        ),
        (
            "boxedAdtDefaultDecision_ignore_inline_cell",
            repo_root / "src" / "core" / "layout.sdr",
            "= if (isInlineCell || (isNullableBoxed && nbNullTag == 0)) BdkZeroNull",
            "= if (isNullableBoxed && nbNullTag == 0) BdkZeroNull",
            ["--fn", "boxedAdtDefaultDecision"],
        ),
        (
            "inlineCellAdtEligible_allow_mixed_zero_init",
            repo_root / "src" / "core" / "escape" / "inline_cell.sdr",
            "= !hardBlocked && flattenedFields > 0 && (!inArrayZeroInit || flattenedFields == totalFields)",
            "= !hardBlocked && flattenedFields > 0",
            ["--fn", "inlineCellAdtEligible"],
        ),
        (
            "gcPointerIsNonNull_ignore_bdk_zero_null",
            repo_root / "src" / "core" / "layout.sdr",
            "= isGcPtr && !isNullableBoxed && (!hasBoxedAdtDefault || boxedDefaultKind != BdkZeroNull)",
            "= isGcPtr && !isNullableBoxed",
            ["--fn", "gcPointerIsNonNull"],
        ),
        (
            "interpPartCanFuseDirectToBytes_allow_align",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "  = if (needsAlign || !isBuiltinPrimTy) false",
            "  = if (!isBuiltinPrimTy) false",
            ["--fn", "interpPartCanFuseDirectToBytes"],
        ),
        (
            "interpBytesPushCanFuse_ignore_pre_reserve",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "  = isBuiltinPushFn && needsBuf && allPartsSafe && hasPreReserve",
            "  = isBuiltinPushFn && needsBuf && allPartsSafe",
            ["--fn", "interpBytesPushCanFuse"],
        ),
        (
            "interpBytesPushPlan_ignore_zero_len_guard",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "  else if (guaranteedNonEmpty) IbppDirectPreReserved",
            "  else if (true) IbppDirectPreReserved",
            ["--fn", "interpBytesPushPlan"],
        ),
        (
            "cellIntrinsicArgEscapeLevel_borrow_cell_set_val",
            repo_root / "src" / "core" / "escape.sdr",
            "    CioCellSet -> if (argIdx == 0) Borrowed else Unrestricted,",
            "    CioCellSet -> Borrowed,",
            ["--fn", "cellIntrinsicArgEscapeLevel"],
        ),
        (
            "coCapturePropDataEligible_allow_cell_field",
            repo_root / "src" / "core" / "hof.sdr",
            "= !hasCellField && !blocksOpt && (fieldCount <= 4 || (isDirectEffRec && fieldCount <= 8))",
            "= !blocksOpt && (fieldCount <= 4 || (isDirectEffRec && fieldCount <= 8))",
            ["--fn", "coCapturePropDataEligible"],
        ),
        (
            "rcBytesPushStrFusionAllowed_ignore_missing_reserve",
            repo_root / "src" / "core" / "rc" / "kernel.sdr",
            "  = isBuiltinPushStr\n  && !pushHasOwnedParam\n  && (nonEmptyPartCount <= 1 || (hasReserveHelper && !reserveHasOwnedParam))",
            "  = isBuiltinPushStr\n  && !pushHasOwnedParam\n  && (nonEmptyPartCount <= 1 || !reserveHasOwnedParam)",
            ["--fn", "rcBytesPushStrFusionAllowed"],
        ),
        (
            "classifyFwdArgVar_poly_overrides_outer",
            repo_root / "src" / "infer" / "concepts" / "fwd_recheck.sdr",
            "= if (isOuterOrPlaceholder) FavcOuterOrPlaceholder\n  else if (isRigidOrAnnot || isLiveOrFundepGen || isModeOrEff) FavcPolyAbsorbed",
            "= if (isRigidOrAnnot) FavcPolyAbsorbed\n  else if (isOuterOrPlaceholder) FavcOuterOrPlaceholder\n  else if (isLiveOrFundepGen || isModeOrEff) FavcPolyAbsorbed",
            ["--fn", "classifyFwdArgVar"],
        ),
        (
            "joinFwdArgVarClass_min_instead_of_max",
            repo_root / "src" / "infer" / "concepts" / "fwd_recheck.sdr",
            "= if (fwdArgClassRank(a) >= fwdArgClassRank(b)) a else b",
            "= if (fwdArgClassRank(a) >= fwdArgClassRank(b)) b else a",
            ["--fn", "joinFwdArgVarClass"],
        ),
        (
            "shouldRecordUnresolvedConcept_drop_outer_instobl",
            repo_root / "src" / "infer" / "concepts" / "fwd_recheck.sdr",
            "    FukInstObl -> match argClass {\n        FavcPolyAbsorbed -> false,\n        FavcGround -> true,\n        FavcOuterOrPlaceholder -> true,",
            "    FukInstObl -> match argClass {\n        FavcPolyAbsorbed -> false,\n        FavcGround -> true,\n        FavcOuterOrPlaceholder -> false,",
            ["--fn", "shouldRecordUnresolvedConceptForFwdRecheck"],
        ),
        (
            "shouldRecordUnresolvedConcept_record_poly_concept",
            repo_root / "src" / "infer" / "concepts" / "fwd_recheck.sdr",
            "    FukConcept -> match argClass {\n        FavcPolyAbsorbed -> false,",
            "    FukConcept -> match argClass {\n        FavcPolyAbsorbed -> true,",
            ["--fn", "shouldRecordUnresolvedConceptForFwdRecheck"],
        ),
        (
            "joinFwdFallbackScope_order_dependent",
            repo_root / "src" / "infer" / "concepts" / "fwd_recheck.sdr",
            "= if (fwdFallbackScopeRank(a) >= fwdFallbackScopeRank(b)) a else b",
            "= a",
            ["--fn", "joinFwdFallbackScope"],
        ),
        (
            "fwdArgClassRank_swap_poly_local",
            repo_root / "src" / "infer" / "concepts" / "fwd_recheck.sdr",
            "    FavcPolyAbsorbed -> 1,\n    FavcLocalUnquantified -> 2,",
            "    FavcPolyAbsorbed -> 2,\n    FavcLocalUnquantified -> 1,",
            ["--fn", "joinFwdArgVarClass"],
        ),
        (
            "fwdArgClassRank_tie_poly_local",
            repo_root / "src" / "infer" / "concepts" / "fwd_recheck.sdr",
            "    FavcPolyAbsorbed -> 1,\n    FavcLocalUnquantified -> 2,",
            "    FavcPolyAbsorbed -> 1,\n    FavcLocalUnquantified -> 1,",
            ["--fn", "joinFwdArgVarClass"],
        ),
        (
            "stepFwdFunDepLhs_any_instead_of_all",
            repo_root / "src" / "infer" / "concepts" / "fwd_recheck.sdr",
            "    (FdlBlocked, _) -> FdlBlocked,",
            "    (FdlBlocked, true) -> FdlAllPoly,\n    (FdlBlocked, false) -> FdlBlocked,",
            ["--fn", "stepFwdFunDepLhs"],
        ),
        (
            "fwdFunDepLhsDeterminesRhs_allow_empty",
            repo_root / "src" / "infer" / "concepts" / "fwd_recheck.sdr",
            "    FdlEmpty -> false,",
            "    FdlEmpty -> true,",
            ["--fn", "fwdFunDepLhsDeterminesRhs"],
        ),
        (
            "fwdPolyVarAdmissible_ignore_outer",
            repo_root / "src" / "infer" / "concepts" / "fwd_recheck.sdr",
            "= !isInOuter && !alreadyInPoly",
            "= !alreadyInPoly",
            ["--fn", "fwdPolyVarAdmissible"],
        ),
        (
            "classifyFwdUnresConstraintKind_malformed_instobl",
            repo_root / "src" / "infer" / "concepts" / "fwd_recheck.sdr",
            "  else if (isInstCapOrAuto) (if (hasInstTargetCon) FukInstObl else FukIgnored)",
            "  else if (isInstCapOrAuto) FukInstObl",
            ["--fn", "classifyFwdUnresConstraintKind"],
        ),
        (
            "packAutoNameTrigger_overlap_pipe_and_unqual_opt",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "  | (if (unqualOpt) 512 else 0)",
            "  | (if (unqualOpt) 256 else 0)",
            ["--fn", "packAutoNameTrigger"],
        ),
        (
            "packAutoNameTrigger_shift_free_into_unqual",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "  | (freeBits << 11)",
            "  | (freeBits << 10)",
            ["--fn", "packAutoNameTrigger"],
        ),
        (
            "unpackAutoNameAny_drop_pipe_bit",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "= ((packed & 511)",
            "= ((packed & 255)",
            ["--fn", "unpackAutoNameAny"],
        ),
        (
            "unpackAutoNameAny_extra_pipe_spurious_bit",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "= ((packed & 511)\n    | (if ((packed & 512) != 0) unqualOptBit else 0)\n    | (if ((packed & 1024) != 0) unqualResBit else 0)) & wantMask",
            "= ((packed & 511)\n    | (if ((packed & 511) != 0) 256 else 0)\n    | (if ((packed & 512) != 0) unqualOptBit else 0)\n    | (if ((packed & 1024) != 0) unqualResBit else 0)) & wantMask",
            ["--fn", "unpackAutoNameAny"],
        ),
        (
            "unpackAutoNameAny_ignore_want_mask",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "    | (if ((packed & 1024) != 0) unqualResBit else 0)) & wantMask",
            "    | (if ((packed & 1024) != 0) unqualResBit else 0))",
            ["--fn", "unpackAutoNameAny"],
        ),
        (
            "unpackAutoNameFree_drop_pipe_bit",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "= ((packed >>> 11) & 511) & wantMask",
            "= ((packed >>> 11) & 255) & wantMask",
            ["--fn", "unpackAutoNameFree"],
        ),
        (
            "unpackAutoNameFree_extra_control_spurious_bit",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "= ((packed >>> 11) & 511) & wantMask",
            "= (((packed >>> 11) & 511) | (if (((packed >>> 11) & 511) != 0) 16 else 0)) & wantMask",
            ["--fn", "unpackAutoNameFree"],
        ),
        (
            "shouldLoadPrebakedBuiltinMod_allow_while_baking",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "= hasPrebaked && !isBakingBundle",
            "= hasPrebaked",
            ["--fn", "shouldLoadPrebakedBuiltinMod"],
        ),
        (
            "inferNeedsBodyLowering_skip_cached_build",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "= isFreestanding || (if (hasOrigCache) requireCachedForm else !forCheck)",
            "= isFreestanding || !forCheck",
            ["--fn", "inferNeedsBodyLowering"],
        ),
        (
            "inferNeedsBodyLowering_drop_freestanding",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "= isFreestanding || (if (hasOrigCache) requireCachedForm else !forCheck)",
            "= if (hasOrigCache) requireCachedForm else !forCheck",
            ["--fn", "inferNeedsBodyLowering"],
        ),
        (
            "nextRecheckUnique_reset_to_zero",
            repo_root / "src" / "infer" / "pass6_kernel.sdr",
            "= if (dstUnique >= srcUnique) dstUnique else srcUnique",
            "= 0",
            ["--fn", "nextRecheckUnique"],
        ),
        (
            "nextRecheckUnique_drop_parent_floor",
            repo_root / "src" / "infer" / "pass6_kernel.sdr",
            "= if (dstUnique >= srcUnique) dstUnique else srcUnique",
            "= srcUnique",
            ["--fn", "nextRecheckUnique"],
        ),
        (
            "nextRecheckUnique_drop_child_advance",
            repo_root / "src" / "infer" / "pass6_kernel.sdr",
            "= if (dstUnique >= srcUnique) dstUnique else srcUnique",
            "= dstUnique",
            ["--fn", "nextRecheckUnique"],
        ),
        (
            "effectiveCapFlowDir_allow_flexible_flow",
            repo_root / "src" / "infer" / "pass6_kernel.sdr",
            "= if (!concreteOnly || (dstIsConcrete && srcIsConcrete)) capDir else 0",
            "= capDir",
            ["--fn", "effectiveCapFlowDir"],
        ),
        (
            "effectiveCapFlowDir_or_instead_of_and",
            repo_root / "src" / "infer" / "pass6_kernel.sdr",
            "= if (!concreteOnly || (dstIsConcrete && srcIsConcrete)) capDir else 0",
            "= if (!concreteOnly || (dstIsConcrete || srcIsConcrete)) capDir else 0",
            ["--fn", "effectiveCapFlowDir"],
        ),
        (
            "effectiveCapFlowDir_force_invariant_on_concrete",
            repo_root / "src" / "infer" / "pass6_kernel.sdr",
            "= if (!concreteOnly || (dstIsConcrete && srcIsConcrete)) capDir else 0",
            "= if (!concreteOnly) capDir else 0",
            ["--fn", "effectiveCapFlowDir"],
        ),
        (
            "preShapePlaceholderParam_allow_unannotated",
            repo_root / "src" / "infer" / "pass6_kernel.sdr",
            "= hasMonoAnnot && !hasNonModeTyVar && !hasArrowType",
            "= !hasNonModeTyVar && !hasArrowType",
            ["--fn", "preShapePlaceholderParam"],
        ),
        (
            "preShapePlaceholderParam_allow_poly_tv",
            repo_root / "src" / "infer" / "pass6_kernel.sdr",
            "= hasMonoAnnot && !hasNonModeTyVar && !hasArrowType",
            "= hasMonoAnnot && !hasArrowType",
            ["--fn", "preShapePlaceholderParam"],
        ),
        (
            "preShapePlaceholderParam_allow_arrow_param",
            repo_root / "src" / "infer" / "pass6_kernel.sdr",
            "= hasMonoAnnot && !hasNonModeTyVar && !hasArrowType",
            "= hasMonoAnnot && !hasNonModeTyVar",
            ["--fn", "preShapePlaceholderParam"],
        ),
        (
            "preShapePlaceholderParam_never_preshape",
            repo_root / "src" / "infer" / "pass6_kernel.sdr",
            "= hasMonoAnnot && !hasNonModeTyVar && !hasArrowType",
            "= false",
            ["--fn", "preShapePlaceholderParam"],
        ),
        (
            "pass6DefIsSkippedOrStub_gate_stub_on_pkg_tag",
            repo_root / "src" / "infer" / "pass6_kernel.sdr",
            "= inStubDefs || (inSkipDefs && hasFilePkgTag && !pkgHasUnann)",
            "= (inStubDefs || inSkipDefs) && hasFilePkgTag && !pkgHasUnann",
            ["--fn", "pass6DefIsSkippedOrStub"],
        ),
        (
            "pass6DefIsSkippedOrStub_ignore_pkg_unann",
            repo_root / "src" / "infer" / "pass6_kernel.sdr",
            "= inStubDefs || (inSkipDefs && hasFilePkgTag && !pkgHasUnann)",
            "= inStubDefs || (inSkipDefs && hasFilePkgTag)",
            ["--fn", "pass6DefIsSkippedOrStub"],
        ),
        (
            "ufcsCandIsUsable_accept_non_callable",
            repo_root / "src" / "infer" / "ufcs_kernel.sdr",
            "    UckNonCallable -> false,",
            "    UckNonCallable -> true,",
            ["--fn", "ufcsCandIsUsable"],
        ),
        (
            "recvShapeIsNonRecord_accept_may_be_record",
            repo_root / "src" / "infer" / "ufcs_kernel.sdr",
            "    DresMayBeRecord -> false,",
            "    DresMayBeRecord -> true,",
            ["--fn", "recvShapeIsNonRecord"],
        ),
        (
            "canDeferUfcsReceiver_allow_may_be_record",
            repo_root / "src" / "infer" / "ufcs_kernel.sdr",
            "= recvShapeIsNonRecord(shape) && ufcsCandIsUsable(cand)",
            "= ufcsCandIsUsable(cand)",
            ["--fn", "canDeferUfcsReceiver"],
        ),
        (
            "canDeferUfcsReceiver_ignore_non_callable_cand",
            repo_root / "src" / "infer" / "ufcs_kernel.sdr",
            "= recvShapeIsNonRecord(shape) && ufcsCandIsUsable(cand)",
            "= recvShapeIsNonRecord(shape)",
            ["--fn", "canDeferUfcsReceiver"],
        ),
        (
            "decideDotCallResolve_record_field_overridden_by_ufcs",
            repo_root / "src" / "infer" / "ufcs_kernel.sdr",
            "        DrkRecordHasField -> DcaRecordField,",
            "        DrkRecordHasField -> if (usable) DcaUfcsCall else DcaRecordField,",
            ["--fn", "decideDotCallResolve"],
        ),
        (
            "decideDotCallResolve_unresolved_silently_picks_ufcs_on_ambiguous",
            repo_root / "src" / "infer" / "ufcs_kernel.sdr",
            "            else DcaAmbiguousUnresolved,",
            "            else DcaUfcsCall,",
            ["--fn", "decideDotCallResolve"],
        ),
        (
            "decideDotCallResolve_pending_fwd_eager_ambig",
            repo_root / "src" / "infer" / "ufcs_kernel.sdr",
            "            else if (cand == UckPendingFwd) DcaDeferPendingFwd",
            "            else if (cand == UckPendingFwd) DcaAmbiguousUnresolved",
            ["--fn", "decideDotCallResolve"],
        ),
        (
            "decideDotCallResolve_nonrec_without_cand_defers_pending",
            repo_root / "src" / "infer" / "ufcs_kernel.sdr",
            "        DrkNonRecord -> if (usable) DcaUfcsCall else DcaFieldError,",
            "        DrkNonRecord -> if (usable) DcaUfcsCall else DcaDeferPending,",
            ["--fn", "decideDotCallResolve"],
        ),
        (
            "decideDotCallResolve_nonrec_without_cand_guesses_ufcs",
            repo_root / "src" / "infer" / "ufcs_kernel.sdr",
            "        DrkNonRecord -> if (usable) DcaUfcsCall else DcaFieldError,",
            "        DrkNonRecord -> DcaUfcsCall,",
            ["--fn", "decideDotCallResolve"],
        ),
        (
            "finalizePendingFwdDotCall_resolved_callable_silently_picks_field",
            repo_root / "src" / "infer" / "ufcs_kernel.sdr",
            "= if (ufcsCandIsUsable(resolvedCand)) DcaAmbiguousUnresolved else DcaRecordField",
            "= DcaRecordField",
            ["--fn", "finalizePendingFwdDotCall"],
        ),
        (
            "finalizePendingFwdDotCall_resolved_noncallable_errors",
            repo_root / "src" / "infer" / "ufcs_kernel.sdr",
            "= if (ufcsCandIsUsable(resolvedCand)) DcaAmbiguousUnresolved else DcaRecordField",
            "= DcaAmbiguousUnresolved",
            ["--fn", "finalizePendingFwdDotCall"],
        ),
        (
            "stdlibSliceBoundsValid_allow_inverted_range",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "= srcLen >= 0 && startPos >= 0 && startPos <= endPos && endPos <= srcLen",
            "= srcLen >= 0 && startPos >= 0 && endPos <= srcLen",
            ["--fn", "stdlibSliceBoundsValid"],
        ),
        (
            "stepStdlibHeadMatch_any_instead_of_all",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "    ShmMissing -> ShmMissing,",
            "    ShmMissing -> if (headUsed) ShmAllUsed else ShmMissing,",
            ["--fn", "stepStdlibHeadMatch"],
        ),
        (
            "stdlibHeadGroupActivated_drop_blanket",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "    ShmEmpty -> true,\n    ShmAllUsed -> true,",
            "    ShmEmpty -> false,\n    ShmAllUsed -> true,",
            ["--fn", "stdlibHeadGroupActivated"],
        ),
        (
            "sdriResolveStubFileId_allow_user_mod",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "= if (!isBuiltinMod || !hasRegisteredFid) -1\n  else match kind {",
            "= if (!hasRegisteredFid) -1\n  else match kind {",
            ["--fn", "sdriResolveStubFileId"],
        ),
        (
            "sdriResolveStubFileId_drop_extern",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "      SsikExtern -> registeredFid,",
            "      SsikExtern -> -1,",
            ["--fn", "sdriResolveStubFileId"],
        ),
        (
            "sdriResolveStubFileId_restore_form",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "      SsikForm -> -1,",
            "      SsikForm -> registeredFid,",
            ["--fn", "sdriResolveStubFileId"],
        ),
        (
            "sdriResolveStubFileId_restore_alg",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "      SsikAlg -> -1,",
            "      SsikAlg -> registeredFid,",
            ["--fn", "sdriResolveStubFileId"],
        ),
        (
            "sdriResolveStubFileId_allow_neg_instance",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "      SsikInstance -> if (!isNegative && !hasMethods && isBuiltinAutoConcept) registeredFid else -1,",
            "      SsikInstance -> if (!hasMethods && isBuiltinAutoConcept) registeredFid else -1,",
            ["--fn", "sdriResolveStubFileId"],
        ),
        (
            "lspClassifyDefSpan_skip_placeholder_builtin",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "  else if (isBuiltinFile && (start < 0 || end <= start)) LdsaResolveBuiltinSource",
            "  else if (false) LdsaResolveBuiltinSource",
            ["--fn", "lspClassifyDefSpan"],
        ),
        (
            "lspClassifyDefSpan_resolve_user_zero_span",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "  else if (isBuiltinFile && (start < 0 || end <= start)) LdsaResolveBuiltinSource",
            "  else if (start < 0 || end <= start) LdsaResolveBuiltinSource",
            ["--fn", "lspClassifyDefSpan"],
        ),
        (
            "lspClassifyDefSpan_resolve_real_builtin_span",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "  else if (isBuiltinFile && (start < 0 || end <= start)) LdsaResolveBuiltinSource",
            "  else if (isBuiltinFile) LdsaResolveBuiltinSource",
            ["--fn", "lspClassifyDefSpan"],
        ),
        (
            "lspClassifyDefSpan_direct_legacy_sentinel",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "= if (fileId <= 0) LdsaResolveBuiltinSource",
            "= if (fileId < -1) LdsaResolveBuiltinSource",
            ["--fn", "lspClassifyDefSpan"],
        ),
        (
            "isTrustedBuiltinReadOnlyStdlibDef_trust_user_stub",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "= isContractReadOnlyOp && (if (isStubSpan) isTrustedBuiltinStub else isLiveBuiltinFile)",
            "= isContractReadOnlyOp && (if (isStubSpan) true else isLiveBuiltinFile)",
            ["--fn", "isTrustedBuiltinReadOnlyStdlibDef"],
        ),
        (
            "isFunDepInputParam_treat_rhs_output_as_input",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "= inLhs || !inRhs",
            "= true",
            ["--fn", "isFunDepInputParam"],
        ),
        (
            "interpStrNeedsBuffer_drop_int_expr",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "= hasExpr && !(exprCount == 1 && nonEmptyLitCount == 0 && singleUnformattedStr)",
            "= hasExpr && !(exprCount == 1 && nonEmptyLitCount == 0)",
            ["--fn", "interpStrNeedsBuffer"],
        ),
        (
            "classifyInterpSpecDispatch_conflate_float_with_display",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "  else if (hasPrec) IfdFmtFloat",
            "  else if (hasPrec) IfdDisplay",
            ["--fn", "classifyInterpSpecDispatch"],
        ),
        (
            "interpSpecNeedsAlign_ignore_width",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "= hasSpec && hasWidth && !zeroPad",
            "= false",
            ["--fn", "interpSpecNeedsAlign"],
        ),
        (
            "interpSpecNeedsDefaultAlign_skip_default_kind",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "= interpSpecNeedsAlign(hasSpec, hasWidth, zeroPad) && alignIsNone && kindTag == 0 && !hasPrec",
            "= interpSpecNeedsAlign(hasSpec, hasWidth, zeroPad) && alignIsNone && kindTag == 1 && !hasPrec",
            ["--fn", "interpSpecNeedsDefaultAlign"],
        ),
        (
            "interpPartCanFuseDirectToBytes_allow_debug_show",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "    IfdDebugShow -> false,",
            "    IfdDebugShow -> isBuiltinPrimTy,",
            ["--fn", "interpPartCanFuseDirectToBytes"],
        ),
        (
            "interpBytesPushCanFuse_ignore_parts_safe",
            repo_root / "src" / "loader" / "stdlib_sdri_kernel.sdr",
            "= isBuiltinPushFn && needsBuf && allPartsSafe",
            "= isBuiltinPushFn && needsBuf",
            ["--fn", "interpBytesPushCanFuse"],
        ),
        (
            "show_classifyDebugByte_drop_str_quote",
            repo_root / "stdlib" / "std" / "show.sdr",
            "    else if (!isChar && b == 34) DbeNamed(34)",
            "    else if (false) DbeNamed(34)",
            ["--fn", "classifyDebugByte"],
        ),
        (
            "show_classifyDebugByte_drop_char_quote",
            repo_root / "stdlib" / "std" / "show.sdr",
            "    else if (isChar && b == 39) DbeNamed(39)",
            "    else if (false) DbeNamed(39)",
            ["--fn", "classifyDebugByte"],
        ),
        (
            "show_classifyDebugByte_drop_backslash",
            repo_root / "stdlib" / "std" / "show.sdr",
            "    else if (b == 92) DbeNamed(92)",
            "    else if (false) DbeNamed(92)",
            ["--fn", "classifyDebugByte"],
        ),
        (
            "show_classifyDebugByte_drop_del_and_high_char",
            repo_root / "stdlib" / "std" / "show.sdr",
            "    else if (b < 32 || b == 127 || (isChar && b >= 128)) DbeHex",
            "    else if (b < 32) DbeHex",
            ["--fn", "classifyDebugByte"],
        ),
        (
            "show_classifyDebugByte_hex_utf8_in_str",
            repo_root / "stdlib" / "std" / "show.sdr",
            "    else if (b < 32 || b == 127 || (isChar && b >= 128)) DbeHex",
            "    else if (b < 32 || b >= 127) DbeHex",
            ["--fn", "classifyDebugByte"],
        ),
        (
            "show_hexLowerDigit_uppercase_alpha",
            repo_root / "stdlib" / "std" / "show.sdr",
            "= if (nib < 10) 48 + nib else 87 + nib",
            "= if (nib < 10) 48 + nib else 55 + nib",
            ["--fn", "hexLowerDigit"],
        ),
        (
            "windowSymbolicSafeSound_drop_xNonNeg",
            repo_root / "verify" / "wave2a_arith_theorems.sdr",
            "    requires !xNonNeg || x >= 0",
            "    requires !xNonNeg || x <= len",
            ["--fn", "windowSymbolicSafeSound"],
        ),
        (
            "resolveTestWorkers_cpu_to_one",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "        else if (cpuCount > 0) cpuCount",
            "        else if (cpuCount > 0) 1",
            ["--fn", "resolveTestWorkers"],
        ),
        (
            "resolveTestWorkers_large_env_to_one",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "        else if (envJobs > 0) envJobs",
            "        else if (envJobs > 0) (if (envJobs > maxCap) 1 else envJobs)",
            ["--fn", "resolveTestWorkers"],
        ),
        (
            "computeChildCompileJobs_wrong_cap",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "    if (q < 1) 1 else if (q > 4) 4 else q",
            "    if (q < 1) 1 else if (q > 4) 2 else q",
            ["--fn", "computeChildCompileJobs"],
        ),
        (
            "timeoutSecsToMs_drop_upper_bound",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "= if (secs < 0 || secs > 86400) -1",
            "= if (secs < 0) -1",
            ["--fn", "timeoutSecsToMs"],
        ),
        (
            "asciiLowerByte_miss_Z",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "= if (b >= 65 && b <= 90) b + 32 else b",
            "= if (b >= 65 && b < 90) b + 32 else b",
            ["--fn", "asciiLowerByte"],
        ),
        (
            "classifyTestFileEntry_ignore_main",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "= if (hasMain) TfeNativeMain",
            "= if (hasMain && testFnCount == 0) TfeNativeMain",
            ["--fn", "classifyTestFileEntry"],
        ),
        (
            "classifyTestExecOutcome_timeout_as_pass",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "else if (timedOut) TesTimeout",
            "else if (timedOut) TesPass",
            ["--fn", "classifyTestExecOutcome"],
        ),
        (
            "stepTimeoutCleanup_skip_kill_on_leader_exit",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "    TcpPollGrace -> if (leaderExitedNoReap || waitedMs >= graceMs) TcpKillGroup else TcpPollGrace,",
            "    TcpPollGrace -> if (leaderExitedNoReap) TcpReapLeader else if (waitedMs >= graceMs) TcpKillGroup else TcpPollGrace,",
            ["--fn", "stepTimeoutCleanup"],
        ),
        (
            "classifyTestTargetResolution_dirOnly_adhoc",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "else if (dirOnly) TtaNotFound",
            "else if (false && dirOnly) TtaNotFound",
            ["--fn", "classifyTestTargetResolution"],
        ),
        (
            "selectStandaloneSrcRootKind_use_cwd",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "else if (fileHasParentDir) SraUseFileDir",
            "else if (fileHasParentDir) SraUseCwd",
            ["--fn", "selectStandaloneSrcRootKind"],
        ),
        (
            "formatDurationSplit_div11",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "else DurationSplit { dsSecs: elapsedMs / 1000, dsHundredths: (elapsedMs % 1000) / 10 }",
            "else DurationSplit { dsSecs: elapsedMs / 1000, dsHundredths: (elapsedMs % 1000) / 11 }",
            ["--fn", "formatDurationSplit"],
        ),
        (
            "formatDurationSplit_plus_2p61",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "else DurationSplit { dsSecs: elapsedMs / 1000, dsHundredths: (elapsedMs % 1000) / 10 }",
            "else DurationSplit { dsSecs: elapsedMs / 1000 + 2305843009213693952, dsHundredths: (elapsedMs % 1000) / 10 }",
            ["--fn", "formatDurationSplit"],
        ),
        (
            "selectTestArtifactStrategy_share_on_nocache",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "else if (noCache) TasDirectRunExclusive",
            "else if (noCache) TasPublishCacheOnly",
            ["--fn", "selectTestArtifactStrategy"],
        ),
        (
            "checkPlanSourceDrift_ignore_graph_hash",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "= if (!graphHashMatch) PdsGraphChanged",
            "= if (false && !graphHashMatch) PdsGraphChanged",
            ["--fn", "checkPlanSourceDrift"],
        ),
        (
            "checkPlanSourceDrift_ignore_sha",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "else if (!sourceShaMatch) PdsSourceChanged",
            "else if (false && !sourceShaMatch) PdsSourceChanged",
            ["--fn", "checkPlanSourceDrift"],
        ),
        (
            "checkPlanSourceDrift_ignore_plan_id",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "else if (!planIdMatch) PdsPlanIdentityChanged",
            "else if (false && !planIdMatch) PdsPlanIdentityChanged",
            ["--fn", "checkPlanSourceDrift"],
        ),
        (
            "classifyTestFnBinding_allow_duplicate",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "= if (hasDuplicateLocal) TfbDuplicateLocal",
            "= if (false && hasDuplicateLocal) TfbDuplicateLocal",
            ["--fn", "classifyTestFnBinding"],
        ),
        (
            "classifyTestFnBinding_allow_import_collision",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "else if (hasImportCollision) TfbImportCollision",
            "else if (false && hasImportCollision) TfbImportCollision",
            ["--fn", "classifyTestFnBinding"],
        ),
        (
            "decideTestCachePublish_publish_on_drift",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "= if (!postDriftFresh) CpdAbortDrift",
            "= if (false && !postDriftFresh) CpdAbortDrift",
            ["--fn", "decideTestCachePublish"],
        ),
        (
            "decideTestCachePublish_publish_without_entry",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "else if (!entryRecordedInDeps) CpdAbortMissingEntry",
            "else if (false && !entryRecordedInDeps) CpdAbortMissingEntry",
            ["--fn", "decideTestCachePublish"],
        ),
        (
            "decideCachedBinAcceptance_accept_without_entry",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "else if (!entryRecordVerified) ChdMissEntryNotCovered",
            "else if (false && !entryRecordVerified) ChdMissEntryNotCovered",
            ["--fn", "decideCachedBinAcceptance"],
        ),
        (
            "verifyCompileReceipt_ignore_plan_id",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "else if (!planIdMatch) CrdRejectPlanMismatch",
            "else if (false && !planIdMatch) CrdRejectPlanMismatch",
            ["--fn", "verifyCompileReceipt"],
        ),
        (
            "verifyCompileReceipt_ignore_digest",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "else if (!binDigestMatch) CrdRejectDigestMismatch",
            "else if (false && !binDigestMatch) CrdRejectDigestMismatch",
            ["--fn", "verifyCompileReceipt"],
        ),
        (
            "validateCaseIndexBinding_allow_oob",
            repo_root / "src" / "pkg" / "test_runner_kernel.sdr",
            "        else if (caseIdx < 0 || caseIdx >= fnCount) CicOutOfRange",
            "        else if (caseIdx < 0) CicOutOfRange",
            ["--fn", "validateCaseIndexBinding"],
        ),
    ]
    # Group file mutants by source file to maximize ParsedModMemCache + baseSourceCache
    # reuse, splitting heavy-import compiler modules into small parallel batches while
    # packing fast leaf kernels together.
    heavy_import_stems = {"protocol", "layout", "env", "rel", "scalar", "loops", "purity", "intrinsics", "workers", "par_pool"}
    w2a_by_file: dict[Path, list[tuple[str, Path, str, str, list[str]]]] = {}
    for entry in w2a_mutants:
        w2a_by_file.setdefault(entry[1], []).append(entry)
    w2a_batches: list[tuple[str, list[tuple[str, Path, str, str, list[str]]], int]] = []
    heavy_buf: list[tuple[str, Path, str, str, list[str]]] = []
    small_buf: list[tuple[str, Path, str, str, list[str]]] = []
    for mpath, entries in w2a_by_file.items():
        base_tag = f"{mpath.parent.name}_{mpath.stem}"
        if mpath.stem in heavy_import_stems:
            if len(entries) >= 4:
                for c_idx, chunk in enumerate(_chunk_list(entries, 4), start=1):
                    w = 33 if mpath.stem == "protocol" else (17 if len(chunk) >= 4 else 5)
                    w2a_batches.append((f"{base_tag}_{c_idx}", chunk, w))
            else:
                if heavy_buf and len(heavy_buf) + len(entries) > 5:
                    w2a_batches.append((f"heavy_{len(w2a_batches) + 1}", heavy_buf, 26))
                    heavy_buf = []
                heavy_buf.extend(entries)
        elif len(entries) >= 8:
            for c_idx, chunk in enumerate(_chunk_list(entries, 14), start=1):
                w2a_batches.append((f"{base_tag}_{c_idx}", chunk, 2))
        else:
            if small_buf and len(small_buf) + len(entries) > 14:
                w2a_batches.append((f"misc_{len(w2a_batches) + 1}", small_buf, 3))
                small_buf = []
            small_buf.extend(entries)
    if heavy_buf:
        w2a_batches.append((f"heavy_{len(w2a_batches) + 1}", heavy_buf, 22))
    if small_buf:
        w2a_batches.append((f"misc_{len(w2a_batches) + 1}", small_buf, 3))
    for b_label, b_items, b_weight in w2a_batches:
        futs.append(pool.submit(_d1_run_file_mutant_batch, b_items, name=f"d1_file_muts:{b_label}", weight=b_weight))

    return futs


def _submit_d1_rc_w1_w3(
    pool: _TaskScheduler, sidra: str, repo_root: Path, z3_bin: str, run_mutants: bool = True
) -> None:
    rc_hdr_proto_path = repo_root / "verify" / "rc_header_protocol.sdr"
    assert rc_hdr_proto_path.exists(), f"Missing {rc_hdr_proto_path}"
    rc_mt_kernel_path = repo_root / "src" / "core" / "rc" / "mt_kernel.sdr"
    assert rc_mt_kernel_path.exists(), f"Missing {rc_mt_kernel_path}"

    def _run_hdr_proto_both() -> None:
        res = _run_verify_batch(
            sidra,
            z3_bin,
            [
                {
                    "id": "no_vac",
                    "file": str(rc_hdr_proto_path),
                    "timeout": 60000,
                    "no_project": True,
                    "no_cache": True,
                    "src_root": str(repo_root),
                    "protocol": True,
                    "induction": True,
                    "no_vacuity": True,
                },
                {
                    "id": "vac",
                    "file": str(rc_hdr_proto_path),
                    "timeout": 60000,
                    "no_project": True,
                    "no_cache": True,
                    "src_root": str(repo_root),
                    "protocol": True,
                    "induction": True,
                },
            ],
        )
        for jid, expect_vac in (("no_vac", False), ("vac", True)):
            ec, rhp_json = res[jid]
            assert ec == 0, f"D1 rc_header_protocol verify failed ({jid}):\n{rhp_json}"
            assert rhp_json["ok"] is True and rhp_json["failed"] == 0 and rhp_json["unknown"] == 0, rhp_json
            assert rhp_json["obligations"][0]["reason"] == "protocol_proved_inductive", rhp_json
            assert rhp_json["vacuity_checked"] is expect_vac and rhp_json["vacuous_actions"] == [], rhp_json

    pool.submit(_run_hdr_proto_both, name="d1_rc_w1_w3:rc_hdr_proto", weight=16)

    rc_hdr_mutants = [
        (
            "rc_hdr_dup_wraps_st_sat",
            "    let nextRc = rcStepDup(s.rc);",
            "    let nextRc = if (s.rc == 2147483647) -2147483648 else rcStepDup(s.rc);",
        ),
        (
            "rc_hdr_drop_frees_immortal",
            "        isFreed: shouldFree,",
            "        isFreed: shouldFree || s.isImmortal,",
        ),
        (
            "rc_hdr_mt_downgrades_to_st",
            "    let nextRc = rcStepUpgradeMt(s.rc);\n    let nextMt = if (s.isImmortal) false else true;",
            "    let nextRc = if (s.isMt) 1 else rcStepUpgradeMt(s.rc);\n    let nextMt = if (s.isImmortal) false else true;",
        ),
        (
            "rc_hdr_drop_after_free",
            "def protocolStep_drop(s: RcHeaderProtoState): RcHeaderProtoState\n    requires s.born && !s.isFreed",
            "def protocolStep_drop(s: RcHeaderProtoState): RcHeaderProtoState\n    requires s.born",
        ),
        (
            "rc_hdr_drop_breaks_sat",
            "    let (nextRc, shouldFree) = rcStepDrop(s.rc);",
            "    let (nextRc0, shouldFree) = rcStepDrop(s.rc);\n    let nextRc = if (s.rc == 2147483647) 2147483646 else nextRc0;",
        ),
        (
            "rc_hdr_release_before_quiesce",
            "        mtActiveCount: s.mtActiveCount,\n        workerDropQ: 0,\n        workerPurple: s.workerPurple,\n        workerDropDraining: s.workerDropDraining,",
            "        mtActiveCount: s.mtActiveCount - 1,\n        workerDropQ: s.workerDropQ,\n        workerPurple: s.workerPurple,\n        workerDropDraining: s.workerDropDraining,",
        ),
        (
            "rc_hdr_defer_reentry_drops_last_lease",
            "    WqsDeferReentry ->\n        if (s.mtActiveCount >= 2) RcHeaderProtoState {",
            "    WqsDeferReentry ->\n        if (s.mtActiveCount >= 1) RcHeaderProtoState {",
        ),
        (
            "rc_hdr_release_before_mt_auto_quiesce",
            "    WfqCollectMtCycles -> RcHeaderProtoState {\n        born: s.born,\n        rc: s.rc,\n        liveRefs: s.liveRefs,\n        isImmortal: s.isImmortal,\n        isSaturated: s.isSaturated,\n        isMt: s.isMt,\n        isFreed: s.isFreed,\n        noUaf: s.noUaf,\n        noDoubleFree: s.noDoubleFree,\n        mtActiveCount: s.mtActiveCount,\n        workerDropQ: s.workerDropQ,\n        workerPurple: s.workerPurple,\n        workerDropDraining: s.workerDropDraining,\n        quiesceSafe: s.quiesceSafe,\n        workerMtAutoPending: if (casWon) callbackRequeuedMtPending else s.workerMtAutoPending,",
            "    WfqCollectMtCycles -> RcHeaderProtoState {\n        born: s.born,\n        rc: s.rc,\n        liveRefs: s.liveRefs,\n        isImmortal: s.isImmortal,\n        isSaturated: s.isSaturated,\n        isMt: s.isMt,\n        isFreed: s.isFreed,\n        noUaf: s.noUaf,\n        noDoubleFree: s.noDoubleFree,\n        mtActiveCount: s.mtActiveCount - 1,\n        workerDropQ: s.workerDropQ,\n        workerPurple: s.workerPurple,\n        workerDropDraining: s.workerDropDraining,\n        quiesceSafe: s.quiesceSafe,\n        workerMtAutoPending: s.workerMtAutoPending,",
        ),
        (
            "rc_hdr_budget_exhausted_clears_and_releases",
            "    WfqHandoffBudgetExceeded -> RcHeaderProtoState {\n        born: s.born,\n        rc: s.rc,\n        liveRefs: s.liveRefs,\n        isImmortal: s.isImmortal,\n        isSaturated: s.isSaturated,\n        isMt: s.isMt,\n        isFreed: s.isFreed,\n        noUaf: s.noUaf,\n        noDoubleFree: s.noDoubleFree,\n        mtActiveCount: s.mtActiveCount,\n        workerDropQ: s.workerDropQ,\n        workerPurple: s.workerPurple,\n        workerDropDraining: s.workerDropDraining,\n        quiesceSafe: s.quiesceSafe,\n        workerMtAutoPending: s.workerMtAutoPending,\n        workerMtBudgetRem: rcWorkerQuiesceMaxMtPasses(),\n        otherCollectorActive: s.otherCollectorActive,\n        quiesceHandoffPending: true,",
            "    WfqHandoffBudgetExceeded -> RcHeaderProtoState {\n        born: s.born,\n        rc: s.rc,\n        liveRefs: s.liveRefs,\n        isImmortal: s.isImmortal,\n        isSaturated: s.isSaturated,\n        isMt: s.isMt,\n        isFreed: s.isFreed,\n        noUaf: s.noUaf,\n        noDoubleFree: s.noDoubleFree,\n        mtActiveCount: s.mtActiveCount - 1,\n        workerDropQ: s.workerDropQ,\n        workerPurple: s.workerPurple,\n        workerDropDraining: s.workerDropDraining,\n        quiesceSafe: s.quiesceSafe,\n        workerMtAutoPending: s.workerMtAutoPending,\n        workerMtBudgetRem: rcWorkerQuiesceMaxMtPasses(),\n        otherCollectorActive: s.otherCollectorActive,\n        quiesceHandoffPending: false,",
        ),
        (
            "rc_hdr_budget_mask_hides_pending",
            "    s.workerMtAutoPending, s.workerMtBudgetRem, s.otherCollectorActive",
            "    (s.workerMtBudgetRem > 0 && s.workerMtAutoPending), s.workerMtBudgetRem, s.otherCollectorActive",
        ),
        (
            "rc_hdr_unhanded_off_releases_lease",
            "    WfqCollectMtCycles -> RcHeaderProtoState {\n        born: s.born,\n        rc: s.rc,\n        liveRefs: s.liveRefs,\n        isImmortal: s.isImmortal,\n        isSaturated: s.isSaturated,\n        isMt: s.isMt,\n        isFreed: s.isFreed,\n        noUaf: s.noUaf,\n        noDoubleFree: s.noDoubleFree,\n        mtActiveCount: s.mtActiveCount,\n        workerDropQ: s.workerDropQ,\n        workerPurple: s.workerPurple,\n        workerDropDraining: s.workerDropDraining,\n        quiesceSafe: s.quiesceSafe,\n        workerMtAutoPending: if (casWon) callbackRequeuedMtPending else s.workerMtAutoPending,\n        workerMtBudgetRem: s.workerMtBudgetRem - 1,\n        otherCollectorActive: if (casWon) s.otherCollectorActive else true,",
            "    WfqCollectMtCycles -> RcHeaderProtoState {\n        born: s.born,\n        rc: s.rc,\n        liveRefs: s.liveRefs,\n        isImmortal: s.isImmortal,\n        isSaturated: s.isSaturated,\n        isMt: s.isMt,\n        isFreed: s.isFreed,\n        noUaf: s.noUaf,\n        noDoubleFree: s.noDoubleFree,\n        mtActiveCount: if (casWon) s.mtActiveCount else s.mtActiveCount - 1,\n        workerDropQ: s.workerDropQ,\n        workerPurple: s.workerPurple,\n        workerDropDraining: s.workerDropDraining,\n        quiesceSafe: s.quiesceSafe,\n        workerMtAutoPending: if (casWon) callbackRequeuedMtPending else s.workerMtAutoPending,\n        workerMtBudgetRem: s.workerMtBudgetRem - 1,\n        otherCollectorActive: s.otherCollectorActive,",
        ),
        (
            "rc_hdr_budget_exhausted_noop",
            "    WfqHandoffBudgetExceeded -> RcHeaderProtoState {\n        born: s.born,\n        rc: s.rc,\n        liveRefs: s.liveRefs,\n        isImmortal: s.isImmortal,\n        isSaturated: s.isSaturated,\n        isMt: s.isMt,\n        isFreed: s.isFreed,\n        noUaf: s.noUaf,\n        noDoubleFree: s.noDoubleFree,\n        mtActiveCount: s.mtActiveCount,\n        workerDropQ: s.workerDropQ,\n        workerPurple: s.workerPurple,\n        workerDropDraining: s.workerDropDraining,\n        quiesceSafe: s.quiesceSafe,\n        workerMtAutoPending: s.workerMtAutoPending,\n        workerMtBudgetRem: rcWorkerQuiesceMaxMtPasses(),\n        otherCollectorActive: s.otherCollectorActive,\n        quiesceHandoffPending: true,\n        quiesceTransitionOk: s.quiesceTransitionOk,\n    },",
            "    WfqHandoffBudgetExceeded -> s,",
        ),
        (
            "rc_hdr_budget_exhausted_clears_pending_and_releases",
            "    WfqHandoffBudgetExceeded -> RcHeaderProtoState {\n        born: s.born,\n        rc: s.rc,\n        liveRefs: s.liveRefs,\n        isImmortal: s.isImmortal,\n        isSaturated: s.isSaturated,\n        isMt: s.isMt,\n        isFreed: s.isFreed,\n        noUaf: s.noUaf,\n        noDoubleFree: s.noDoubleFree,\n        mtActiveCount: s.mtActiveCount,\n        workerDropQ: s.workerDropQ,\n        workerPurple: s.workerPurple,\n        workerDropDraining: s.workerDropDraining,\n        quiesceSafe: s.quiesceSafe,\n        workerMtAutoPending: s.workerMtAutoPending,\n        workerMtBudgetRem: rcWorkerQuiesceMaxMtPasses(),\n        otherCollectorActive: s.otherCollectorActive,\n        quiesceHandoffPending: true,",
            "    WfqHandoffBudgetExceeded -> RcHeaderProtoState {\n        born: s.born,\n        rc: s.rc,\n        liveRefs: s.liveRefs,\n        isImmortal: s.isImmortal,\n        isSaturated: s.isSaturated,\n        isMt: s.isMt,\n        isFreed: s.isFreed,\n        noUaf: s.noUaf,\n        noDoubleFree: s.noDoubleFree,\n        mtActiveCount: s.mtActiveCount - 1,\n        workerDropQ: s.workerDropQ,\n        workerPurple: s.workerPurple,\n        workerDropDraining: s.workerDropDraining,\n        quiesceSafe: s.quiesceSafe,\n        workerMtAutoPending: false,\n        workerMtBudgetRem: rcWorkerQuiesceMaxMtPasses(),\n        otherCollectorActive: s.otherCollectorActive,\n        quiesceHandoffPending: false,",
        ),
        (
            "rc_hdr_budget_exhausted_zero_budget_handoff",
            "    WfqHandoffBudgetExceeded -> RcHeaderProtoState {\n        born: s.born,\n        rc: s.rc,\n        liveRefs: s.liveRefs,\n        isImmortal: s.isImmortal,\n        isSaturated: s.isSaturated,\n        isMt: s.isMt,\n        isFreed: s.isFreed,\n        noUaf: s.noUaf,\n        noDoubleFree: s.noDoubleFree,\n        mtActiveCount: s.mtActiveCount,\n        workerDropQ: s.workerDropQ,\n        workerPurple: s.workerPurple,\n        workerDropDraining: s.workerDropDraining,\n        quiesceSafe: s.quiesceSafe,\n        workerMtAutoPending: s.workerMtAutoPending,\n        workerMtBudgetRem: rcWorkerQuiesceMaxMtPasses(),\n        otherCollectorActive: s.otherCollectorActive,\n        quiesceHandoffPending: true,",
            "    WfqHandoffBudgetExceeded -> RcHeaderProtoState {\n        born: s.born,\n        rc: s.rc,\n        liveRefs: s.liveRefs,\n        isImmortal: s.isImmortal,\n        isSaturated: s.isSaturated,\n        isMt: s.isMt,\n        isFreed: s.isFreed,\n        noUaf: s.noUaf,\n        noDoubleFree: s.noDoubleFree,\n        mtActiveCount: s.mtActiveCount,\n        workerDropQ: s.workerDropQ,\n        workerPurple: s.workerPurple,\n        workerDropDraining: s.workerDropDraining,\n        quiesceSafe: s.quiesceSafe,\n        workerMtAutoPending: s.workerMtAutoPending,\n        workerMtBudgetRem: 0,\n        otherCollectorActive: s.otherCollectorActive,\n        quiesceHandoffPending: true,",
        ),
        (
            "rc_hdr_attempt_skips_budget_dec",
            "        workerMtAutoPending: if (casWon) callbackRequeuedMtPending else s.workerMtAutoPending,\n        workerMtBudgetRem: s.workerMtBudgetRem - 1,",
            "        workerMtAutoPending: if (casWon) callbackRequeuedMtPending else s.workerMtAutoPending,\n        workerMtBudgetRem: s.workerMtBudgetRem,",
        ),
    ]
    def _run_hdr_mutant_batch(rc_hdr_base: str, items: list[tuple[str, str, str]]) -> None:
        jobs = [
            {
                "id": mname,
                "file": str(rc_hdr_proto_path),
                "timeout": 30000,
                "no_project": True,
                "no_cache": True,
                "src_root": str(repo_root),
                "protocol": True,
                "induction": True,
                "no_vacuity": True,
                **_proto_priority_fn_field(rc_hdr_base, old_s),
                **_make_batch_mutation(rc_hdr_proto_path, rc_hdr_base, old_s, new_s, f"rc_hdr:{mname}"),
            }
            for mname, old_s, new_s in items
        ]
        res = _run_verify_batch(sidra, z3_bin, jobs)
        for mname, _old_s, _new_s in items:
            ec, dm = res[mname]
            assert ec == 1, f"RC header mutant {mname} unexpectedly passed:\n{dm}"
            assert dm["ok"] is False and dm["obligations"][0]["reason"] in (
                "inductive_step_failed", "protocol_invariant_violated", "protocol_inductive_invariant",
            ), (mname, dm)

    if run_mutants:
        rc_hdr_base = rc_hdr_proto_path.read_text(encoding="utf-8")
        for idx, chunk in enumerate(_chunk_list(rc_hdr_mutants, 8), start=1):
            pool.submit(_run_hdr_mutant_batch, rc_hdr_base, chunk, name=f"d1_rc_w1_w3:hdr_mut_{idx}", weight=7)

    mt_k_base = rc_mt_kernel_path.read_text(encoding="utf-8")

    def _run_mt_equiv() -> None:
        jobs = [
            {
                "id": "mt_equiv",
                "file": str(rc_mt_kernel_path),
                "no_project": True,
                "no_cache": True,
                "src_root": str(repo_root / "src"),
                "equiv": [
                    "rcDupStOnlyFast=rcDupBiasedOnSt",
                    "rcDropStOnlyFast=rcDropBiasedOnSt",
                    "rcDupBiasedFast=rcDupBiasedSpec",
                    "rcDropBiasedFast=rcDropBiasedSpec",
                ],
            }
        ]
        if run_mutants:
            mt_eq_old = "pub def rcDupStOnlyFast(rc: Int): Int\n    requires rc >= 0 && rc <= 2147483647\n    ensures r -> r >= 0 && r <= 2147483647\n= {\n    let t = (rc - 1) & 4294967295;\n    if (t < 2147483646) rc + 1 else rc\n}"
            mt_eq_new = "pub def rcDupStOnlyFast(rc: Int): Int\n    requires rc >= 0 && rc <= 2147483647\n    ensures r -> r >= 0 && r <= 2147483647\n= {\n    let t = (rc - 1) & 4294967295;\n    if (t < 2147483645) rc + 1 else rc\n}"
            jobs.append({
                "id": "mt_equiv_mut",
                "file": str(rc_mt_kernel_path),
                "no_project": True,
                "no_cache": True,
                "src_root": str(repo_root / "src"),
                "equiv": ["rcDupStOnlyFast=rcDupBiasedOnSt"],
                **_make_batch_mutation(rc_mt_kernel_path, mt_k_base, mt_eq_old, mt_eq_new, "mt_equiv_mut"),
            })
        res = _run_verify_batch(sidra, z3_bin, jobs)
        ec_eq, mteq_json = res["mt_equiv"]
        assert ec_eq == 0, f"D1 mt_kernel --equiv verify failed:\n{mteq_json}"
        assert mteq_json["ok"] is True and mteq_json["failed"] == 0 and mteq_json["unknown"] == 0 and mteq_json["proved"] >= 4, mteq_json
        if run_mutants:
            ec_m, m_json = res["mt_equiv_mut"]
            assert ec_m == 1, f"mt_kernel --equiv mutant unexpectedly passed:\n{m_json}"
        _safe_print(f"PASS [d1_rc_w1_w3:mt_equiv]: {mteq_json['proved']} obligations proved")

    pool.submit(_run_mt_equiv, name="d1_rc_w1_w3:mt_equiv", weight=2)

    if run_mutants:

        # Wave P1 & P3 negative mutants covering every production ST/MT, semantic-key, UInt16,
        # actor-thunk, slot-sync, field-mode, CGU-cache, borrow-sig-deps, and linkonce-symbol decision kernel
        p1_mt_mutants = [
            (
                "p1_st_spec_ignores_always_mt",
                "= needsRc && !isConfined && !hasAlwaysMtHandle\n    && ((!programHasConc && !programHasGcPin)\n        || (isHeapBox && !typeMayBePublishedMt))",
                "= needsRc && !isConfined\n    && ((!programHasConc && !programHasGcPin)\n        || (isHeapBox && !typeMayBePublishedMt))",
                "rcShouldSpecializeStOnly",
            ),
            (
                "p1_st_spec_ignores_publish_flag",
                "= needsRc && !isConfined && !hasAlwaysMtHandle\n    && ((!programHasConc && !programHasGcPin)\n        || (isHeapBox && !typeMayBePublishedMt))",
                "= needsRc && !isConfined && !hasAlwaysMtHandle\n    && ((!programHasConc && !programHasGcPin)\n        || isHeapBox)",
                "rcShouldSpecializeStOnly",
            ),
            (
                "p1_nomap_ignores_mt_global",
                "= !isIntrinsicNonSend || publishedViaTrustedSend || isIncrementalDev || programHasGcPin || programHasMtGlobal",
                "= !isIntrinsicNonSend || publishedViaTrustedSend || isIncrementalDev || programHasGcPin",
                "rcTypeMayBePublishedWithoutReachMap",
            ),
            (
                "p1_nomap_ignores_gc_pin",
                "= !isIntrinsicNonSend || publishedViaTrustedSend || isIncrementalDev || programHasGcPin || programHasMtGlobal",
                "= !isIntrinsicNonSend || publishedViaTrustedSend || isIncrementalDev || programHasMtGlobal",
                "rcTypeMayBePublishedWithoutReachMap",
            ),
            (
                "p1_nomap_ignores_inc_dev",
                "= !isIntrinsicNonSend || publishedViaTrustedSend || isIncrementalDev || programHasGcPin || programHasMtGlobal",
                "= !isIntrinsicNonSend || publishedViaTrustedSend || programHasGcPin || programHasMtGlobal",
                "rcTypeMayBePublishedWithoutReachMap",
            ),
            (
                "p1_nomap_ignores_trusted_send_field",
                "= !isIntrinsicNonSend || publishedViaTrustedSend || isIncrementalDev || programHasGcPin || programHasMtGlobal",
                "= !isIntrinsicNonSend || isIncrementalDev || programHasGcPin || programHasMtGlobal",
                "rcTypeMayBePublishedWithoutReachMap",
            ),
            (
                "p1_eff_nonsend_ignores_trusted_pos",
                "= structurallyNonSend && !hasTrustedPosSend",
                "= structurallyNonSend",
                "rcTypeIsNonSendEffective",
            ),
            (
                "p1_resolve_heap_mode_skips_trusted_field",
                "        else rcTypeMayBePublishedWithoutReachMap(\n            effNonSend, publishedViaTrustedSend, isIncrementalDev, hasGcPin, programHasMtGlobal\n        );",
                "        else rcTypeMayBePublishedWithoutReachMap(\n            effNonSend, false, isIncrementalDev, hasGcPin, programHasMtGlobal\n        );",
                "rcResolveHeapPublishMode",
            ),
            (
                "p1_resolve_heap_mode_drops_no_map_flags",
                "        else rcTypeMayBePublishedWithoutReachMap(\n            effNonSend, publishedViaTrustedSend, isIncrementalDev, hasGcPin, programHasMtGlobal\n        );",
                "        else rcTypeMayBePublishedWithoutReachMap(\n            effNonSend, publishedViaTrustedSend, false, false, false\n        );",
                "rcResolveHeapPublishMode",
            ),
            (
                "p1_mt_reach_allows_incremental",
                "= !isIncrementalDev && !hasExportsOrCallbacks && !hadConservativeBailout",
                "= !hasExportsOrCallbacks && !hadConservativeBailout",
                "rcAllowMtReachNarrowing",
            ),
            (
                "p1_mt_closure_drops_unrestricted_nonsend",
                "= !sendOnlySeed || !closureCapturesNonSend",
                "= !closureCapturesNonSend",
                "rcMtClosureSeedCanExpand",
            ),
            (
                "p1_mt_visit_skips_full_upgrade",
                "    else if (prevState == 1) {\n        if (sendOnly) (false, 1) else (true, 2)\n    }",
                "    else if (prevState == 1) {\n        (false, 1)\n    }",
                "rcMtVisitChannelUpgrade",
            ),
            (
                "p1_sem_key_allows_truncated",
                "= !hasTyVar && !truncated",
                "= !hasTyVar",
                "rcCanReuseSemanticKey",
            ),
            (
                "p1_non_send_cache_allows_budget",
                "= rcCanReuseSemanticKey(hasTyVar, keyTruncated) && !hitBudget",
                "= rcCanReuseSemanticKey(hasTyVar, keyTruncated)",
                "rcCanCacheNonSendResult",
            ),
            (
                "p1_non_send_cache_allows_truncated",
                "= rcCanReuseSemanticKey(hasTyVar, keyTruncated) && !hitBudget",
                "= !hasTyVar && !hitBudget",
                "rcCanCacheNonSendResult",
            ),
            (
                "p1_u16_ignores_user_adt",
                "= isFreestanding && !isUserAdt",
                "= isFreestanding",
                "rcBuiltinUInt16IsScalar",
            ),
            (
                "p1_actor_init_crosses_thread",
                "= !isActorInit && isConcBoundary",
                "= isConcBoundary",
                "rcThunkResultCrossesThread",
            ),
            (
                "p1_mut_slot_drops_mt_container",
                "= containerMode == RcBiasedMt || programHasGcPin",
                "= programHasGcPin",
                "rcMutSlotNeedsMtSync",
            ),
            (
                "p1_resolve_field_downgrades_boxed",
                "= if (!isOuterUpperBound) fieldMode\n    else match (outerMode, fieldMode) {",
                "= if (false) fieldMode\n    else match (outerMode, fieldMode) {",
                "rcResolveFieldMode",
            ),
            (
                "p1_resolve_field_drops_st_st",
                "        (RcBiasedMt, RcBiasedMt) -> RcBiasedMt,\n        _ -> RcStOnly,",
                "        (RcBiasedMt, RcBiasedMt) -> RcBiasedMt,\n        _ -> RcNone,",
                "rcResolveFieldMode",
            ),
            (
                "p1_cgu_cache_skips_mt_reach",
                "= hasConc && !hasExports && !hasCallbacks && hasMtReachMap",
                "= false",
                "rcCguPreCacheIncludeMtReachKeys",
            ),
            (
                "p1_cgu_env_deps_drops_reserved",
                "    + (if (hasReservedExtSyms) 2 else 0)\n    + (if (hasRtCoreFnShadows) 4 else 0)\n    + (if (isIncrementalDev) 8 else 0)\n    + (if (hasMtGlobal) 16 else 0)\n    + (if (hasBorrowSigDeps) 32 else 0)",
                "    + 0\n    + (if (hasRtCoreFnShadows) 4 else 0)\n    + (if (isIncrementalDev) 8 else 0)\n    + (if (hasMtGlobal) 16 else 0)\n    + (if (hasBorrowSigDeps) 32 else 0)",
                "rcCguPreCacheEnvDepsMask",
            ),
            (
                "p1_cgu_env_deps_drops_rt_fns",
                "    + (if (hasReservedExtSyms) 2 else 0)\n    + (if (hasRtCoreFnShadows) 4 else 0)\n    + (if (isIncrementalDev) 8 else 0)\n    + (if (hasMtGlobal) 16 else 0)\n    + (if (hasBorrowSigDeps) 32 else 0)",
                "    + (if (hasReservedExtSyms) 2 else 0)\n    + 0\n    + (if (isIncrementalDev) 8 else 0)\n    + (if (hasMtGlobal) 16 else 0)\n    + (if (hasBorrowSigDeps) 32 else 0)",
                "rcCguPreCacheEnvDepsMask",
            ),
            (
                "p1_cgu_env_deps_drops_inc_dev",
                "    + (if (hasReservedExtSyms) 2 else 0)\n    + (if (hasRtCoreFnShadows) 4 else 0)\n    + (if (isIncrementalDev) 8 else 0)\n    + (if (hasMtGlobal) 16 else 0)\n    + (if (hasBorrowSigDeps) 32 else 0)",
                "    + (if (hasReservedExtSyms) 2 else 0)\n    + (if (hasRtCoreFnShadows) 4 else 0)\n    + 0\n    + (if (hasMtGlobal) 16 else 0)\n    + (if (hasBorrowSigDeps) 32 else 0)",
                "rcCguPreCacheEnvDepsMask",
            ),
            (
                "p1_cgu_env_deps_drops_mt_global",
                "    + (if (hasReservedExtSyms) 2 else 0)\n    + (if (hasRtCoreFnShadows) 4 else 0)\n    + (if (isIncrementalDev) 8 else 0)\n    + (if (hasMtGlobal) 16 else 0)\n    + (if (hasBorrowSigDeps) 32 else 0)",
                "    + (if (hasReservedExtSyms) 2 else 0)\n    + (if (hasRtCoreFnShadows) 4 else 0)\n    + (if (isIncrementalDev) 8 else 0)\n    + 0\n    + (if (hasBorrowSigDeps) 32 else 0)",
                "rcCguPreCacheEnvDepsMask",
            ),
            (
                "p3_cgu_env_deps_drops_borrow_sig",
                "    + (if (hasReservedExtSyms) 2 else 0)\n    + (if (hasRtCoreFnShadows) 4 else 0)\n    + (if (isIncrementalDev) 8 else 0)\n    + (if (hasMtGlobal) 16 else 0)\n    + (if (hasBorrowSigDeps) 32 else 0)",
                "    + (if (hasReservedExtSyms) 2 else 0)\n    + (if (hasRtCoreFnShadows) 4 else 0)\n    + (if (isIncrementalDev) 8 else 0)\n    + (if (hasMtGlobal) 16 else 0)\n    + 0",
                "rcCguPreCacheEnvDepsMask",
            ),
            (
                "p3_borrow_sig_deps_drops_param_modes",
                "= nParamModes > 0 || nOwnedFns > 0 || nReuseMut > 0 || nHeaderMut > 0 || nSkipClsFvs > 0",
                "= nOwnedFns > 0 || nReuseMut > 0 || nHeaderMut > 0 || nSkipClsFvs > 0",
                "rcBorrowSigDepsPresent",
            ),
            (
                "p3_borrow_sig_deps_drops_skip_cls",
                "= nParamModes > 0 || nOwnedFns > 0 || nReuseMut > 0 || nHeaderMut > 0 || nSkipClsFvs > 0",
                "= nParamModes > 0 || nOwnedFns > 0 || nReuseMut > 0 || nHeaderMut > 0",
                "rcBorrowSigDepsPresent",
            ),
            (
                "p1_global_emit_ignores_deep_imm",
                "= rcGlobalNeedsMtBeforeImmortal(deepImm, isNonSend, coreHasConc || hasExportsOrCbs)",
                "= !isNonSend && (coreHasConc || hasExportsOrCbs)",
                "rcGlobalEmitShouldPromoteMt",
            ),
            (
                "p1_global_emit_composed_mismatches_core",
                "    requires (hasExportsOrCbs ==> coreHasConc)\n        && (hasExportsOrCbs ==> !hasActiveMtMap)",
                "    requires (hasExportsOrCbs ==> !hasActiveMtMap)",
                "rcGlobalEmitShouldPromoteMt",
            ),
            (
                "p1_global_emit_composed_drops_mt_global",
                "        && (rcGlobalNeedsMtBeforeImmortal(deepImm, isNonSend, coreHasConc || hasExportsOrCbs) ==> hasMtGlobal)",
                "",
                "rcGlobalEmitShouldPromoteMt",
            ),
            (
                "p1_linkonce_ignores_reserved",
                "= isMultiCgu && !isCompact && !isWindows && !inReservedExtSyms && !inCoreFns",
                "= isMultiCgu && !isCompact && !isWindows && !inCoreFns",
                "rcSharedHelperCanUseLinkOnce",
            ),
            (
                "p1_linkonce_ignores_core_fn",
                "= isMultiCgu && !isCompact && !isWindows && !inReservedExtSyms && !inCoreFns",
                "= isMultiCgu && !isCompact && !isWindows && !inReservedExtSyms",
                "rcSharedHelperCanUseLinkOnce",
            ),
            (
                "p1_policy_id_aliases_quiescent",
                "    + (if (mayCycle) 2 else 0)\n    + (if (allowQuiescent) 1 else 0)",
                "    + (if (mayCycle) 2 else 0)",
                "rcHelperPolicyId",
            ),
            (
                "track_a_conc_intrinsic_drops_unknown_conc",
                "= rcPublishRequiresMarkMt(publishKind) || isCFnPtr || (isConcPrefixed && !isNonSpawningUtil)",
                "= rcPublishRequiresMarkMt(publishKind) || isCFnPtr",
                "rcConcIntrinsicRequiresMt",
            ),
            (
                "track_a_actor_tycomp_leaks_state",
                "= !isActorHandle",
                "= true",
                "rcTyCompArgCrossesThread",
            ),
        ]

        purity_k_path = repo_root / "src" / "codegen" / "purity_kernel.sdr"
        purity_k_base = purity_k_path.read_text(encoding="utf-8")
        purity_k_mutants = [
            (
                "track_a_mem_join_raw_gt_loses_impure",
                "= if (a == 2 || b == 2) 2",
                "= if (a == 2 && b == 2) 2",
                "llvmMemEffectJoin",
            ),
            (
                "track_a_mark_loop_keeps_willreturn",
                "= if (rank == 0) 3\n    else if (rank == 1) 4\n    else rank",
                "= if (rank == 0) 0\n    else if (rank == 1) 4\n    else rank",
                "llvmMemEffectMarkMayLoop",
            ),
            (
                "track_a_div_total_allows_zero_or_neg1",
                "= isFloat || (hasConstDivisor && divisor != 0 && divisor != -1 && (!isInt32 || (-2147483648 <= divisor && divisor <= 2147483647)))",
                "= isFloat || hasConstDivisor",
                "llvmMemEffectDivIsTotal",
            ),
            (
                "track_a_local_cell_allows_rc_elem",
                "= isStackOrLocal && isScalarNoscan && !elemHasRc",
                "= isStackOrLocal && isScalarNoscan",
                "llvmLocalStackCellIsPrivate",
            ),
            (
                "track_a_cell_get_owned_rc_returns_read",
                "    else if (!isBorrowed && !isFreestanding && resultHasRc) 2\n    else 1",
                "    else if (!isBorrowed && !isFreestanding && resultHasRc) 1\n    else 1",
                "llvmCellGetMemEffect",
            ),
            (
                "track_a_inv_group_allows_trmc_hole",
                "    FskTrmcHole -> false,",
                "    FskTrmcHole -> true,",
                "adtFieldAllowsInvariantGroup",
            ),
            (
                "track_a_inv_group_allows_mut_cell",
                "    FskMutableCell -> false,",
                "    FskMutableCell -> true,",
                "adtFieldAllowsInvariantGroup",
            ),
            (
                "track_a_inv_group_allows_mut_arr",
                "    FskMutArrayElem -> false,",
                "    FskMutArrayElem -> true,",
                "adtFieldAllowsInvariantGroup",
            ),
        ]

        def _run_track_a_kernel_mutant_batch(
            items: list[tuple[Path, str, str, str, str, str]]
        ) -> None:
            jobs = [
                {
                    "id": mname,
                    "file": str(fpath),
                    "no_project": True,
                    "no_cache": True,
                    "src_root": str(repo_root / "src"),
                    "fn": [fn_nm],
                    **_make_batch_mutation(fpath, base_src, old_s, new_s, f"track_a:{mname}"),
                }
                for fpath, base_src, mname, old_s, new_s, fn_nm in items
            ]
            res = _run_verify_batch(sidra, z3_bin, jobs)
            for _fpath, _base_src, mname, _old_s, _new_s, fn_nm in items:
                ec, dm = res[mname]
                assert ec == 1, f"Track A kernel mutant {mname} unexpectedly passed:\n{dm}"
                assert dm["ok"] is False and dm["failed"] >= 1 and dm["unknown"] == 0, (mname, dm)
                failed_obs = [ob for ob in dm.get("obligations", []) if ob.get("status") != "proved"]
                assert any(ob.get("fn") == fn_nm and ob.get("status") == "failed" and ob.get("reason") == "counterexample_found" for ob in failed_obs), (mname, failed_obs)

        def _run_strict_single_ob_mutant_batch(
            fpath: Path, base_src: str, tag: str, items: list[tuple[str, str, str, str]]
        ) -> None:
            jobs = [
                {
                    "id": mname,
                    "file": str(fpath),
                    "no_project": True,
                    "no_cache": True,
                    "src_root": str(repo_root / "src"),
                    "fn": [fn_nm],
                    **_make_batch_mutation(fpath, base_src, old_s, new_s, f"{tag}:{mname}"),
                }
                for mname, old_s, new_s, fn_nm in items
            ]
            res = _run_verify_batch(sidra, z3_bin, jobs)
            for mname, _old_s, _new_s, fn_nm in items:
                ec, dm = res[mname]
                assert ec == 1, f"{tag} mutant {mname} unexpectedly passed:\n{dm}"
                assert dm["ok"] is False and dm["failed"] == 1 and dm["unknown"] == 0, (mname, dm)
                failed_obs = [ob for ob in dm.get("obligations", []) if ob.get("status") != "proved"]
                assert len(failed_obs) == 1, (mname, dm)
                assert failed_obs[0].get("fn") == fn_nm, (mname, failed_obs[0])
                assert failed_obs[0].get("status") == "failed", (mname, failed_obs[0])
                assert failed_obs[0].get("reason") == "counterexample_found", (mname, failed_obs[0])

        fusion_k_path = repo_root / "src" / "core" / "fusion" / "kernel.sdr"
        fusion_k_base = fusion_k_path.read_text(encoding="utf-8")
        fusion_k_mutants = [
            (
                "track_a_fus_allows_mut_aliasing",
                "= canEmitOps && hasStagesOrAllocSource && (isImmutableSource || isFreshSource || argsMutFree)",
                "= canEmitOps && hasStagesOrAllocSource",
                "fusSourceCanFuse",
            ),
            (
                "track_a_pipe_allows_recursive_cb",
                "= !isRecursiveCb && hasSingleParam && bodyWithinBudget && typesMatch",
                "= hasSingleParam && bodyWithinBudget && typesMatch",
                "fusPipeCanBetaReduce",
            ),
            (
                "track_a_len_o1_ignores_filter",
                "= !hasFilterStage && sourceHasO1Len",
                "= sourceHasO1Len",
                "fusLenIsO1",
            ),
        ]

        # Wave 2A explicit immortalization & parallel codegen kernel mutants
        wave2a_mt_mutants = [
            (
                "w2a_immortal_allows_non_deep_imm",
                "  else if (isDeeplyImmutable) (if (paramIsOwned) EidDeepImmortalAndDropOwned else EidDeepImmortal)",
                "  else if (true) (if (paramIsOwned) EidDeepImmortalAndDropOwned else EidDeepImmortal)",
                "rcClassifyExplicitImmortal",
            ),
            (
                "w2a_immortal_allows_freestanding",
                "= if (isFreestanding || isRcNone) EidNoop",
                "= if (isRcNone) EidNoop",
                "rcClassifyExplicitImmortal",
            ),
            (
                "w2a_immortal_skips_owned_drop",
                "  else if (paramIsOwned) EidDropOwnedOnly",
                "  else if (false) EidDropOwnedOnly",
                "rcClassifyExplicitImmortal",
            ),
        ]
        all_mt_mutants = list(p1_mt_mutants) + list(wave2a_mt_mutants)
        for idx, chunk in enumerate(_chunk_list(all_mt_mutants, 13), start=1):
            pool.submit(
                _run_strict_single_ob_mutant_batch, rc_mt_kernel_path, mt_k_base, "Wave P1/2A mt_kernel", chunk,
                name=f"d1_rc_w1_w3:p1_mt_{idx}", weight=(12 if idx == 3 else 3),
            )

        par_k_path = repo_root / "src" / "codegen" / "par_kernel.sdr"
        par_k_base = par_k_path.read_text(encoding="utf-8")
        par_k_mutants = [
            (
                "w2a_par_splice_off_by_one_len",
                "= (patchOff - prevOff, patchOff)",
                "= (patchOff - prevOff + 1, patchOff)",
                "parCodegenAdvanceSpliceCursor",
            ),
            (
                "w2a_par_shift_drops_prefix",
                "\n= prefixLen + relOff",
                "\n= relOff",
                "parCodegenShiftPatchOffset",
            ),
            (
                "w2a_par_slice_unclamped_hi",
                "        let hi = if (rawHi > nFns) nFns else rawHi;",
                "        let hi = rawHi;",
                "parCodegenChunkSlice",
            ),
            (
                "w2a_par_slice_resets_nonempty_to_first_chunk",
                "    else {\n        let rawHi = rawLo + chunkSz;\n        let hi = if (rawHi > nFns) nFns else rawHi;\n        (rawLo, hi)\n    }",
                "    else {\n        let hi = if (chunkSz > nFns) nFns else chunkSz;\n        (0, hi)\n    }",
                "parCodegenChunkSlice",
            ),
            (
                "w2a_par_plan_enables_debug",
                "= if (debugInfo || isFreestanding || isLayoutOnly || isMultiCgu || workersCap <= 1 || nFns < 64) (false, 1, 64)",
                "= if (isFreestanding || isLayoutOnly || isMultiCgu || workersCap <= 1 || nFns < 64) (false, 1, 64)",
                "parCodegenPlan",
            ),
            (
                "w2a_par_plan_always_sequential",
                "          (true, effW0, chunkSz)",
                "          (false, 1, 64)",
                "parCodegenPlan",
            ),
        ]
        for mname, old_s, _new_s, _fn_nm in par_k_mutants:
            assert par_k_base.count(old_s) == 1, f"Wave 2A par_kernel mutant anchor not unique ({par_k_base.count(old_s)}): {mname}"
        track_a_all = (
            [(purity_k_path, purity_k_base, m, o, n, f) for m, o, n, f in purity_k_mutants]
            + [(fusion_k_path, fusion_k_base, m, o, n, f) for m, o, n, f in fusion_k_mutants]
            + [(par_k_path, par_k_base, m, o, n, f) for m, o, n, f in par_k_mutants]
        )
        pool.submit(_run_track_a_kernel_mutant_batch, track_a_all, name="d1_track_a:purity_fusion_par", weight=2)

        # Wave P3 precision borrow, ABI boundary, ValueOrigin cyclic-edge, drop factoring,
        # static storage elision, joinrec coupled fixed-point & derived-alias cell window mutants
        rc_kernel_path = repo_root / "src" / "core" / "rc" / "kernel.sdr"
        rc_k_base = rc_kernel_path.read_text(encoding="utf-8")
        p3_k_mutants = [
            (
                "p3_init_mode_ignores_closure_entry",
                "  else if (isClosureEntry || isPinnedBorrowed) BmBorrowed",
                "  else if (isPinnedBorrowed) BmBorrowed",
                "rcBorrowInitialParamMode",
            ),
            (
                "p3_init_mode_ignores_pinned",
                "  else if (isClosureEntry || isPinnedBorrowed) BmBorrowed",
                "  else if (isClosureEntry) BmBorrowed",
                "rcBorrowInitialParamMode",
            ),
            (
                "p3_init_mode_drops_cli_export",
                "  else if (isMain || isCoreCtor || isCliExport || isCFnTarget || isDevAllOwned) BmOwned",
                "  else if (isMain || isCoreCtor || isCFnTarget || isDevAllOwned) BmOwned",
                "rcBorrowInitialParamMode",
            ),
            (
                "p3_cabi_trampoline_drops_owned",
                "= !isFreestanding && (if (hasExactParamMode) exactParamMode != BmOwned else !calleeAnyOwnedFallback)",
                "= !isFreestanding && (if (hasExactParamMode) true else !calleeAnyOwnedFallback)",
                "rcCAbiTrampolineDropsString",
            ),
            (
                "p3_cabi_trampoline_drops_freestanding",
                "= !isFreestanding && (if (hasExactParamMode) exactParamMode != BmOwned else !calleeAnyOwnedFallback)",
                "= if (hasExactParamMode) exactParamMode != BmOwned else !calleeAnyOwnedFallback",
                "rcCAbiTrampolineDropsString",
            ),
            (
                "p3_cabi_trampoline_ignores_fallback",
                "= !isFreestanding && (if (hasExactParamMode) exactParamMode != BmOwned else !calleeAnyOwnedFallback)",
                "= !isFreestanding && (if (hasExactParamMode) exactParamMode != BmOwned else true)",
                "rcCAbiTrampolineDropsString",
            ),
            (
                "p3_branch_cons_ignores_readonly",
                "  else if (branchCount <= 2) allCons | (anyCons & ~anyReadOnly)\n  else allCons",
                "  else if (branchCount <= 2) allCons | anyCons\n  else allCons",
                "rcBorrowBranchConsMask",
            ),
            (
                "p3_branch_cons_promotes_multiarm",
                "  else if (branchCount <= 2) allCons | (anyCons & ~anyReadOnly)\n  else allCons",
                "  else if (branchCount <= 4) allCons | (anyCons & ~anyReadOnly)\n  else allCons",
                "rcBorrowBranchConsMask",
            ),
            (
                "p3_branch_cons_drops_binary_pure_consumer",
                "  else if (branchCount <= 2) allCons | (anyCons & ~anyReadOnly)\n  else allCons",
                "  else allCons",
                "rcBorrowBranchConsMask",
            ),
            (
                "p3_site_move_ignores_live_after",
                "= !isLiveAfter && !inLoop && !aliasedWithBorrowedArg",
                "= !inLoop && !aliasedWithBorrowedArg",
                "rcBorrowSiteCanMove",
            ),
            (
                "p3_site_move_ignores_loop",
                "= !isLiveAfter && !inLoop && !aliasedWithBorrowedArg",
                "= !isLiveAfter && !aliasedWithBorrowedArg",
                "rcBorrowSiteCanMove",
            ),
            (
                "p3_site_move_ignores_alias",
                "= !isLiveAfter && !inLoop && !aliasedWithBorrowedArg",
                "= !isLiveAfter && !inLoop",
                "rcBorrowSiteCanMove",
            ),
            (
                "p3_origin_join_drops_owned_lhs",
                "    (VoOwnedLocal, _) -> VoOwnedLocal,",
                "    (VoOwnedLocal, _) -> VoInvariantOuter,",
                "rcOriginJoin",
            ),
            (
                "p3_origin_join_drops_owned_rhs",
                "    (_, VoOwnedLocal) -> VoOwnedLocal,",
                "    (_, VoOwnedLocal) -> VoInvariantOuter,",
                "rcOriginJoin",
            ),
            (
                "p3_origin_proj_drops_owned_parent",
                "= if (fieldRcMode == RcNone) VoImmortal\n  else parentOrigin",
                "= if (fieldRcMode == RcNone) VoImmortal\n  else VoInvariantOuter",
                "rcOriginProject",
            ),
            (
                "p3_origin_proj_forces_all_owned",
                "= if (fieldRcMode == RcNone) VoImmortal\n  else parentOrigin",
                "= if (fieldRcMode == RcNone) VoImmortal\n  else VoOwnedLocal",
                "rcOriginProject",
            ),
            (
                "p3_param_slot_origin_owned_as_outer",
                "    BmOwned -> VoOwnedLocal,",
                "    BmOwned -> VoInvariantOuter,",
                "rcParamSlotOrigin",
            ),
            (
                "p3_arg_release_ignores_materialized_compound",
                "      BafMaterializedCompound -> true,",
                "      BafMaterializedCompound -> false,",
                "rcArgHasFrameRelease",
            ),
            (
                "p3_arg_release_drops_proj_root_release",
                "      BafPureFieldProj -> rootHasFrameRelease,",
                "      BafPureFieldProj -> false,",
                "rcArgHasFrameRelease",
            ),
            (
                "p3_arg_release_forces_imm_array_release",
                "      BafPureImmArrayGet -> rootHasFrameRelease,",
                "      BafPureImmArrayGet -> true,",
                "rcArgHasFrameRelease",
            ),
            (
                "p3_cyclic_edge_ignores_owned_arg",
                "  else if (curMode == BmOwned || argOrigin == VoOwnedLocal || argHasFrameRelease) BmOwned",
                "  else if (curMode == BmOwned || argHasFrameRelease) BmOwned",
                "rcCyclicEdgeStepMode",
            ),
            (
                "p3_cyclic_edge_ignores_frame_release",
                "  else if (curMode == BmOwned || argOrigin == VoOwnedLocal || argHasFrameRelease) BmOwned",
                "  else if (curMode == BmOwned || argOrigin == VoOwnedLocal) BmOwned",
                "rcCyclicEdgeStepMode",
            ),
            (
                "p3_cyclic_edge_overpromotes_outer",
                "  else if (curMode == BmOwned || argOrigin == VoOwnedLocal || argHasFrameRelease) BmOwned",
                "  else if (curMode == BmOwned || argOrigin != VoImmortal || argHasFrameRelease) BmOwned",
                "rcCyclicEdgeStepMode",
            ),
            (
                "p3_cyclic_edge_unpins_slot",
                "  else if (slotPinnedBorrowed) BmBorrowed",
                "  else if (false) BmBorrowed",
                "rcCyclicEdgeStepMode",
            ),
            (
                "p3_branch_plan_ignores_reset_transfer",
                "  else if (!anyBranchResetsOrTransfers && !anyBranchConsumesVar\n           && branchCount >= 2 && !mayJumpToJoin && !hasTailOrTrmcCall) BvdFactoredPostDrop",
                "  else if (!anyBranchConsumesVar\n           && branchCount >= 2 && !mayJumpToJoin && !hasTailOrTrmcCall) BvdFactoredPostDrop",
                "rcBranchDropPlan",
            ),
            (
                "p3_branch_plan_ignores_branch_consume",
                "  else if (!anyBranchResetsOrTransfers && !anyBranchConsumesVar\n           && branchCount >= 2 && !mayJumpToJoin && !hasTailOrTrmcCall) BvdFactoredPostDrop",
                "  else if (!anyBranchResetsOrTransfers\n           && branchCount >= 2 && !mayJumpToJoin && !hasTailOrTrmcCall) BvdFactoredPostDrop",
                "rcBranchDropPlan",
            ),
            (
                "p3_branch_plan_ignores_tail_call",
                "  else if (!anyBranchResetsOrTransfers && !anyBranchConsumesVar\n           && branchCount >= 2 && !mayJumpToJoin && !hasTailOrTrmcCall) BvdFactoredPostDrop",
                "  else if (!anyBranchResetsOrTransfers && !anyBranchConsumesVar\n           && branchCount >= 2 && !mayJumpToJoin) BvdFactoredPostDrop",
                "rcBranchDropPlan",
            ),
            (
                "p3_branch_plan_allows_single_arm",
                "  else if (!anyBranchResetsOrTransfers && !anyBranchConsumesVar\n           && branchCount >= 2 && !mayJumpToJoin && !hasTailOrTrmcCall) BvdFactoredPostDrop",
                "  else if (!anyBranchResetsOrTransfers && !anyBranchConsumesVar\n           && branchCount >= 1 && !mayJumpToJoin && !hasTailOrTrmcCall) BvdFactoredPostDrop",
                "rcBranchDropPlan",
            ),
            (
                "p3_storage_elides_field_proj",
                "    RssDynamicFieldProj -> false,",
                "    RssDynamicFieldProj -> true,",
                "rcStorageElidesRc",
            ),
            (
                "p3_storage_drops_zero_cap",
                "    RssZeroCapClosure -> true,",
                "    RssZeroCapClosure -> false,",
                "rcStorageElidesRc",
            ),
            (
                "p3_storage_use_dups_immortal",
                "= if (rcStorageElidesRc(storage)) ActNone\n  else rcImmortalVarUseAction(",
                "= if (rcStorageElidesRc(storage)) ActDup\n  else rcImmortalVarUseAction(",
                "rcStorageVarUseAction",
            ),
            (
                "p3_storage_use_skips_field_proj_dup",
                "= if (rcStorageElidesRc(storage)) ActNone\n  else rcImmortalVarUseAction(",
                "= if (rcStorageElidesRc(storage) || storage == RssDynamicFieldProj) ActNone\n  else rcImmortalVarUseAction(",
                "rcStorageVarUseAction",
            ),
            (
                "p3_scc_dirty_ignores_callers",
                "= alreadyDirty || (fnModeChanged && (isSelf || isSccCallerOfChanged))",
                "= alreadyDirty || (fnModeChanged && isSelf)",
                "rcSccTailDirtyEnqueue",
            ),
            (
                "w2a_live_refcount_keeps_zero_live",
                "  else (0, false)",
                "  else (0, true)",
                "rcLiveRefCountStep",
            ),
            (
                "w2a_live_refcount_skips_decrement",
                "  else if (curCount > 1) (curCount - 1, true)",
                "  else if (curCount > 1) (curCount, true)",
                "rcLiveRefCountStep",
            ),
            (
                "p3_scc_dirty_ignores_self",
                "= alreadyDirty || (fnModeChanged && (isSelf || isSccCallerOfChanged))",
                "= alreadyDirty || (fnModeChanged && isSccCallerOfChanged)",
                "rcSccTailDirtyEnqueue",
            ),
            (
                "p3_scc_dirty_ignores_changed_flag",
                "= alreadyDirty || (fnModeChanged && (isSelf || isSccCallerOfChanged))",
                "= alreadyDirty || isSelf || isSccCallerOfChanged",
                "rcSccTailDirtyEnqueue",
            ),
            (
                "p3_nonrec_join_owned_reports_no_release",
                "  else (BmOwned, true)",
                "  else (BmOwned, false)",
                "rcNonRecJoinParamPlan",
            ),
            (
                "p3_nonrec_join_ignores_used_owned",
                "  else if (!paramUsedOwned\n           && rcJoinNonRecParamCanBorrow(hasAnyJump, allJumpsDirectBorrowable, singleOwnedRoot))",
                "  else if (rcJoinNonRecParamCanBorrow(hasAnyJump, allJumpsDirectBorrowable, singleOwnedRoot))",
                "rcNonRecJoinParamPlan",
            ),
            (
                "p3_nonrec_join_ignores_direct_borrowable",
                "  else if (!paramUsedOwned\n           && rcJoinNonRecParamCanBorrow(hasAnyJump, allJumpsDirectBorrowable, singleOwnedRoot))",
                "  else if (!paramUsedOwned\n           && rcJoinNonRecParamCanBorrow(hasAnyJump, true, singleOwnedRoot))",
                "rcNonRecJoinParamPlan",
            ),
            (
                "p3_nonrec_join_ignores_single_owner",
                "  else if (!paramUsedOwned\n           && rcJoinNonRecParamCanBorrow(hasAnyJump, allJumpsDirectBorrowable, singleOwnedRoot))",
                "  else if (!paramUsedOwned\n           && rcJoinNonRecParamCanBorrow(hasAnyJump, allJumpsDirectBorrowable, true))",
                "rcNonRecJoinParamPlan",
            ),
            (
                "p3_nonrec_join_drops_jump_arg_release",
                "      (BmBorrowed, anyJumpArgHasFrameRelease)",
                "      (BmBorrowed, false)",
                "rcNonRecJoinParamPlan",
            ),
            (
                "p3_joinrec_step_ignores_back_edge_origin",
                "      let edgeOrigin = rcOriginJoin(entryOrigin, backEdgeOrigin);",
                "      let edgeOrigin = entryOrigin;",
                "rcJoinRecParamModeStep",
            ),
            (
                "p3_joinrec_step_ignores_entry_origin",
                "      let edgeOrigin = rcOriginJoin(entryOrigin, backEdgeOrigin);",
                "      let edgeOrigin = backEdgeOrigin;",
                "rcJoinRecParamModeStep",
            ),
            (
                "p3_joinrec_step_ignores_back_edge_release",
                "      let edgeRelease = entryHasFrameRelease || backEdgeHasFrameRelease;",
                "      let edgeRelease = entryHasFrameRelease;",
                "rcJoinRecParamModeStep",
            ),
            (
                "p3_joinrec_step_ignores_reuse",
                "      let canStayBorrowed = !hasReuseMatch && rcJoinRecParamCanBorrow(",
                "      let canStayBorrowed = rcJoinRecParamCanBorrow(",
                "rcJoinRecParamModeStep",
            ),
            (
                "p3_joinrec_outer_unpins_used_in_body",
                "= varRcMode != RcNone && varIsOwned\n    && (varLiveAfterJoin || varPinnedOuter || varUsedInLoopBody || varPassedToBorrowedEntryParam)",
                "= varRcMode != RcNone && varIsOwned\n    && (varLiveAfterJoin || varPinnedOuter || varPassedToBorrowedEntryParam)",
                "rcJoinRecOuterVarStaysPinned",
            ),
            (
                "p3_joinrec_outer_unpins_borrowed_entry",
                "= varRcMode != RcNone && varIsOwned\n    && (varLiveAfterJoin || varPinnedOuter || varUsedInLoopBody || varPassedToBorrowedEntryParam)",
                "= varRcMode != RcNone && varIsOwned\n    && (varLiveAfterJoin || varPinnedOuter || varUsedInLoopBody)",
                "rcJoinRecOuterVarStaysPinned",
            ),
            (
                "p3_joinrec_outer_pins_dead_unused",
                "= varRcMode != RcNone && varIsOwned\n    && (varLiveAfterJoin || varPinnedOuter || varUsedInLoopBody || varPassedToBorrowedEntryParam)",
                "= varRcMode != RcNone && varIsOwned",
                "rcJoinRecOuterVarStaysPinned",
            ),
            (
                "p3_cell_win_advances_across_write",
                "  else if (itemWritesCell) BcwsFailWrite",
                "  else if (itemWritesCell) BcwsAdvanceSkip",
                "rcBorrowCellWindowStep",
            ),
            (
                "p3_cell_win_ignores_dead_stop",
                "= if (!anyDerivedLive) BcwsStopOk",
                "= if (!anyDerivedLive) BcwsFailWrite",
                "rcBorrowCellWindowStep",
            ),
            (
                "p5_map_restore_bool_inserts_false_on_none",
                "    let prevVal = match prevOpt { Some(v) -> v, None -> false };\n    if (hadPrev) {\n        mapInsert(m, k, prevVal)\n    } else {\n        let _ = mapRemove(m, k);\n        ()\n    }",
                "    let prevVal = match prevOpt { Some(v) -> v, None -> false };\n    if (hadPrev) {\n        mapInsert(m, k, prevVal)\n    } else {\n        mapInsert(m, k, false)\n    }",
                "rcMapRestoreBoolSlot",
            ),
            (
                "p5_map_restore_bool_flips_val",
                "    let prevVal = match prevOpt { Some(v) -> v, None -> false };\n    if (hadPrev) {\n        mapInsert(m, k, prevVal)\n    }",
                "    let prevVal = match prevOpt { Some(v) -> v, None -> false };\n    if (hadPrev) {\n        mapInsert(m, k, !prevVal)\n    }",
                "rcMapRestoreBoolSlot",
            ),
            (
                "p5_map_restore_str_inserts_empty_on_none",
                "    let prevVal = match prevOpt { Some(v) -> v, None -> \"\" };\n    if (hadPrev) {\n        mapInsert(m, k, prevVal)\n    } else {\n        let _ = mapRemove(m, k);\n        ()\n    }",
                "    let prevVal = match prevOpt { Some(v) -> v, None -> \"\" };\n    if (hadPrev) {\n        mapInsert(m, k, prevVal)\n    } else {\n        mapInsert(m, k, \"\")\n    }",
                "rcMapRestoreStrSlot",
            ),
            (
                "p5_rss_stack_cls_not_elided",
                "    RssStackClosure -> true,",
                "    RssStackClosure -> false,",
                "rcStorageElidesRc",
            ),
            (
                "p5_cls_apply_ignores_unclosed_world",
                "= if (!closedWorld || arityPoisoned || !sigFound || !argInBounds) (3, true)",
                "= if (arityPoisoned || !sigFound || !argInBounds) (3, true)",
                "rcClsApplyArgEscapeRank",
            ),
            (
                "p5_cls_apply_ignores_missing_sig",
                "= if (!closedWorld || arityPoisoned || !sigFound || !argInBounds) (3, true)",
                "= if (!closedWorld || arityPoisoned || !argInBounds) (3, true)",
                "rcClsApplyArgEscapeRank",
            ),
            (
                "p5_cls_apply_returned_ignores_ret_flag",
                "  else if (summaryRank == 1) (1, retMayEscape)",
                "  else if (summaryRank == 1) (1, false)",
                "rcClsApplyArgEscapeRank",
            ),
            (
                "p5_cell_ext_summary_drops_local_guard",
                "= valIsRc && !targetIsDirectLocalCell",
                "= valIsRc",
                "rcCellSetAffectsExternalSummary",
            ),
            (
                "p5_cell_borrow_inv_skips_same_cell",
                "        else if (opWritesSameCell) true",
                "        else if (opWritesSameCell) false",
                "rcCellBorrowInvalidatedByOp",
            ),
            (
                "p5_cell_borrow_inv_skips_join_jump",
                "    CwoJoinJump -> true,",
                "    CwoJoinJump -> false,",
                "rcCellBorrowInvalidatedByOp",
            ),
            (
                "p5_cell_borrow_inv_skips_nonlocal_alias",
                "        else !targetIsDirectLocalCell && !opTargetIsDirectLocalCell,",
                "        else false,",
                "rcCellBorrowInvalidatedByOp",
            ),
            (
                "p5_param_seed_reusable_ignores_cw_mismatch",
                "= !seedShadowed && !curShadowed && seedClosedWorld == curClosedWorld",
                "= !seedShadowed && !curShadowed",
                "rcParamSeedReusable",
            ),
            (
                "p5_cls_sig_inv_ignores_arity_change",
                "= seedArityConservative != curArityConservative || targetsChanged || anyTargetDirty",
                "= targetsChanged || anyTargetDirty",
                "rcClsSigInvalidated",
            ),
            (
                "p5_cls_sig_inv_ignores_targets_changed",
                "= seedArityConservative != curArityConservative || targetsChanged || anyTargetDirty",
                "= seedArityConservative != curArityConservative || anyTargetDirty",
                "rcClsSigInvalidated",
            ),
            (
                "p5_cls_sig_inv_ignores_dirty_target",
                "= seedArityConservative != curArityConservative || targetsChanged || anyTargetDirty",
                "= seedArityConservative != curArityConservative || targetsChanged",
                "rcClsSigInvalidated",
            ),
            (
                "p5_cls_sig_rank_fold_keeps_dirty_scc_member",
                "= if (memberInDirtyScc) baseRank",
                "= if (false && memberInDirtyScc) baseRank",
                "rcClsSigRankFold",
            ),
            (
                "p5_escape_upd_worklist_skips_sig",
                "= hasParamSeed || hasGrownOrInvalidatedSig || closedWorldChanged || poisonArityChanged",
                "= hasParamSeed || closedWorldChanged || poisonArityChanged",
                "rcEscapeUpdateNeedsWorklist",
            ),
            (
                "p5_escape_upd_worklist_skips_cw",
                "= hasParamSeed || hasGrownOrInvalidatedSig || closedWorldChanged || poisonArityChanged",
                "= hasParamSeed || hasGrownOrInvalidatedSig || poisonArityChanged",
                "rcEscapeUpdateNeedsWorklist",
            ),
            (
                "p5_escape_upd_worklist_skips_poison",
                "= hasParamSeed || hasGrownOrInvalidatedSig || closedWorldChanged || poisonArityChanged",
                "= hasParamSeed || hasGrownOrInvalidatedSig || closedWorldChanged",
                "rcEscapeUpdateNeedsWorklist",
            ),
            (
                "p5_cell_borrow_arg_reuses_generic_for_local",
                "= if (targetIsDirectLocalCell) targetSuffixClean\n  else consumerNoExternalWrite && genericSuffixClean",
                "= if (consumerNoExternalWrite && genericSuffixClean) true\n  else if (targetIsDirectLocalCell) targetSuffixClean\n  else false",
                "rcCellBorrowArgSafe",
            ),
            (
                "p5_cell_borrow_arg_skips_consumer_nonlocal",
                "= if (targetIsDirectLocalCell) targetSuffixClean\n  else consumerNoExternalWrite && genericSuffixClean",
                "= if (targetIsDirectLocalCell) targetSuffixClean\n  else genericSuffixClean",
                "rcCellBorrowArgSafe",
            ),
            (
                "p5_join_fixpoint_fallback_returned_not_unrestricted",
                "  else (false, 3)",
                "  else (false, 1)",
                "rcJoinFixpointStep",
            ),
            (
                "p5_join_fixpoint_ignores_budget",
                "  else if (round < maxRounds) (true, 0)",
                "  else if (round <= maxRounds) (true, 0)",
                "rcJoinFixpointStep",
            ),
        ]

        for idx, chunk in enumerate(_chunk_list(p3_k_mutants, 15), start=1):
            pool.submit(
                _run_strict_single_ob_mutant_batch, rc_kernel_path, rc_k_base, "Wave P3 kernel", chunk,
                name=f"d1_rc_w1_w3:p3_k_{idx}", weight=(31 if idx == 4 else 3),
            )

        rc_layout_path = repo_root / "src" / "codegen" / "rc_layout.sdr"
        rc_layout_base = rc_layout_path.read_text(encoding="utf-8")
        p4_layout_mutants = [
            (
                "p4_field_off_unaligned",
                "= (curOff + fieldAlign - 1) & (0 - fieldAlign)",
                "= curOff",
                "rcStructFieldByteOffset",
            ),
            (
                "p4_next_cursor_ignores_align",
                "= rcStructFieldByteOffset(curOff, fieldAlign) + fieldSize",
                "= curOff + fieldSize",
                "rcStructNextCursor",
            ),
            (
                "p4_batch_chunk_overshoots",
                "= if (rem >= 4) 4 else rem",
                "= 4",
                "rcBatchChunkSize",
            ),
            (
                "p4_reuse_site_skips_trmc_hole",
                "= if (sameTag && !isTrmcHole && isSkipped) RfsMissOnly else RfsMergedTail",
                "= if (sameTag && isSkipped) RfsMissOnly else RfsMergedTail",
                "rcReuseFieldStoreSite",
            ),
            (
                "p4_reuse_site_skips_cross_tag",
                "= if (sameTag && !isTrmcHole && isSkipped) RfsMissOnly else RfsMergedTail",
                "= if (!isTrmcHole && isSkipped) RfsMissOnly else RfsMergedTail",
                "rcReuseFieldStoreSite",
            ),
            (
                "p4_loop_step_exceeds_budget",
                "= if (loopDepth > 0 && !mayCycle && usedInFn < budget) (RcCallInline, usedInFn + 1)",
                "= if (loopDepth > 0 && !mayCycle && usedInFn <= budget) (RcCallInline, usedInFn + 1)",
                "rcLoopSiteStep",
            ),
            (
                "p4_loop_step_inlines_cycle",
                "= if (loopDepth > 0 && !mayCycle && usedInFn < budget) (RcCallInline, usedInFn + 1)",
                "= if (loopDepth > 0 && usedInFn < budget) (RcCallInline, usedInFn + 1)",
                "rcLoopSiteStep",
            ),
            (
                "p4_desc_child_inlines_cycle",
                "= if (rcFieldCount >= 1 && rcFieldCount <= 4 && !childMayCycle) RcCallInline else RcCallOutline",
                "= if (rcFieldCount >= 1 && rcFieldCount <= 4) RcCallInline else RcCallOutline",
                "rcDropDescChildPolicy",
            ),
            (
                "p4_desc_child_inlines_large",
                "= if (rcFieldCount >= 1 && rcFieldCount <= 4 && !childMayCycle) RcCallInline else RcCallOutline",
                "= if (rcFieldCount >= 1 && rcFieldCount <= 8 && !childMayCycle) RcCallInline else RcCallOutline",
                "rcDropDescChildPolicy",
            ),
            (
                "p4_flat_shared_allows_empty",
                "= nOffsets >= 1 && nOffsets <= 16 && maxOff >= 0 && maxOff <= 4096",
                "= nOffsets >= 0 && nOffsets <= 16 && maxOff >= 0 && maxOff <= 4096",
                "rcDescCanUseFlatSharedName",
            ),
            (
                "p4_flat_shared_allows_17_offsets",
                "= nOffsets >= 1 && nOffsets <= 16 && maxOff >= 0 && maxOff <= 4096",
                "= nOffsets >= 1 && nOffsets <= 17 && maxOff >= 0 && maxOff <= 4096",
                "rcDescCanUseFlatSharedName",
            ),
            (
                "p4_flat_shared_allows_4097_off",
                "= nOffsets >= 1 && nOffsets <= 16 && maxOff >= 0 && maxOff <= 4096",
                "= nOffsets >= 1 && nOffsets <= 16 && maxOff >= 0 && maxOff <= 4097",
                "rcDescCanUseFlatSharedName",
            ),
            (
                "p4_flat_walk_budget_no_decrement",
                "= if (remBudget > 0) (true, remBudget - 1) else (false, 0)",
                "= if (remBudget > 0) (true, remBudget) else (false, 0)",
                "rcFlatWalkStepBudget",
            ),
            (
                "p4_desc_entry_reuse_ignores_bytes",
                "= if (existingDropSym == candDropSym && existingVisitSym == candVisitSym && existingBytes == candBytes) RderReuseExisting",
                "= if (existingDropSym == candDropSym && existingVisitSym == candVisitSym) RderReuseExisting",
                "rcDescEntryCanReuse",
            ),
            (
                "p4_desc_entry_reuse_ignores_visit",
                "= if (existingDropSym == candDropSym && existingVisitSym == candVisitSym && existingBytes == candBytes) RderReuseExisting",
                "= if (existingDropSym == candDropSym && existingBytes == candBytes) RderReuseExisting",
                "rcDescEntryCanReuse",
            ),
            (
                "p5_ptr_step_inlines_cycle",
                "    let lim = if (loopDepth > 0) loopBudget else if (isSelfRec) recBudget else 0;\n    if (!mayCycle && usedInFn < lim) (RcCallInline, usedInFn + 1)",
                "    let lim = if (loopDepth > 0) loopBudget else if (isSelfRec) recBudget else 0;\n    if (usedInFn < lim) (RcCallInline, usedInFn + 1)",
                "rcPtrSiteInlineStep",
            ),
            (
                "p5_ptr_step_inlines_nonrec_outer",
                "    let lim = if (loopDepth > 0) loopBudget else if (isSelfRec) recBudget else 0;\n    if (!mayCycle && usedInFn < lim) (RcCallInline, usedInFn + 1)",
                "    let lim = if (loopDepth > 0) loopBudget else recBudget;\n    if (!mayCycle && usedInFn < lim) (RcCallInline, usedInFn + 1)",
                "rcPtrSiteInlineStep",
            ),
            (
                "p5_ptr_step_rec_uses_loop_budget",
                "    let lim = if (loopDepth > 0) loopBudget else if (isSelfRec) recBudget else 0;\n    if (!mayCycle && usedInFn < lim) (RcCallInline, usedInFn + 1)",
                "    let lim = if (loopDepth > 0 || isSelfRec) loopBudget else 0;\n    if (!mayCycle && usedInFn < lim) (RcCallInline, usedInFn + 1)",
                "rcPtrSiteInlineStep",
            ),
            (
                "p5_ptr_step_exceeds_budget",
                "    let lim = if (loopDepth > 0) loopBudget else if (isSelfRec) recBudget else 0;\n    if (!mayCycle && usedInFn < lim) (RcCallInline, usedInFn + 1)",
                "    let lim = if (loopDepth > 0) loopBudget else if (isSelfRec) recBudget else 0;\n    if (!mayCycle && usedInFn <= lim) (RcCallInline, usedInFn + 1)",
                "rcPtrSiteInlineStep",
            ),
            (
                "w2b_drop_dispatch_allows_freestanding",
                "= if (isFreestanding || modeIsNone) (RdpSkip, usedInFn)",
                "= if (modeIsNone) (RdpSkip, usedInFn)",
                "rcDropPtrDispatchStep",
            ),
            (
                "w2b_drop_dispatch_uses_tls_when_absent",
                "          RcCallOutline -> (if (hasCallerTls) RdpOutlineTls else RdpOutlineNoTls, nextUsed),",
                "          RcCallOutline -> (RdpOutlineTls, nextUsed),",
                "rcDropPtrDispatchStep",
            ),
            (
                "w2b_drop_dispatch_inlines_cyclic",
                "          loopDepth, isSelfRec, mayCycle, usedInFn, loopBudget, recBudget",
                "          loopDepth, isSelfRec, false, usedInFn, loopBudget, recBudget",
                "rcDropPtrDispatchStep",
            ),
            (
                "w2b_drop_dispatch_over_loop_cap",
                "          RcCallOutline -> (if (hasCallerTls) RdpOutlineTls else RdpOutlineNoTls, nextUsed),",
                "          RcCallOutline -> if (!mayCycle && loopDepth > 0 && usedInFn == loopBudget && loopBudget == 6) (if (hasCallerTls) RdpInlineTls else RdpInlineNoTls, usedInFn + 1) else (if (hasCallerTls) RdpOutlineTls else RdpOutlineNoTls, nextUsed),",
                "rcDropPtrDispatchStep",
            ),
            (
                "w2b_drop_dispatch_over_rec_cap",
                "          RcCallOutline -> (if (hasCallerTls) RdpOutlineTls else RdpOutlineNoTls, nextUsed),",
                "          RcCallOutline -> if (!mayCycle && loopDepth == 0 && isSelfRec && usedInFn == recBudget && recBudget == 4) (if (hasCallerTls) RdpInlineTls else RdpInlineNoTls, usedInFn + 1) else (if (hasCallerTls) RdpOutlineTls else RdpOutlineNoTls, nextUsed),",
                "rcDropPtrDispatchStep",
            ),
            (
                "w2b_drop_dispatch_ignores_loop_priority",
                "          loopDepth, isSelfRec, mayCycle, usedInFn, loopBudget, recBudget",
                "          0, isSelfRec, mayCycle, usedInFn, loopBudget, recBudget",
                "rcDropPtrDispatchStep",
            ),
            (
                "w2b_default_loop_budget_7",
                "pub def rcDefaultPtrLoopInlineBudget(): Int = 6",
                "pub def rcDefaultPtrLoopInlineBudget(): Int = 7",
                "rcDropPtrDefaultDispatchStep",
            ),
            (
                "w2b_default_rec_budget_5",
                "pub def rcDefaultPtrRecInlineBudget(): Int = 4",
                "pub def rcDefaultPtrRecInlineBudget(): Int = 5",
                "rcDropPtrDefaultDispatchStep",
            ),
        ]

        unify_path = repo_root / "src" / "infer" / "kernel.sdr"
        unify_base = unify_path.read_text(encoding="utf-8")
        w2b_ground_mutants = [
            (
                "w2b_fixed_leaf_accepts_fresh",
                "    TyFresh(_) -> false,\n    TyVar(_) -> false,\n    TyComp(_, _) -> false,",
                "    TyFresh(_) -> true,\n    TyVar(_) -> false,\n    TyComp(_, _) -> false,",
                "tyIsZonkFixedLeaf",
            ),
            (
                "w2b_fixed_leaf_accepts_mode",
                "    TyVoid -> true,\n    TyCon(c) -> c != \"$Mode\",\n    TyFresh(_) -> false,\n    TyVar(_) -> false,\n    TyComp(_, _) -> false,",
                "    TyVoid -> true,\n    TyCon(_) -> true,\n    TyFresh(_) -> false,\n    TyVar(_) -> false,\n    TyComp(_, _) -> false,",
                "tyIsZonkFixedLeaf",
            ),
            (
                "w2b_fixed_point_skips_comp_arg",
                "    TyComp(f, a) ->\n        tyIsZonkFixedLeaf(f) && tyIsZonkFixedC1(a),",
                "    TyComp(f, _) ->\n        tyIsZonkFixedLeaf(f),",
                "tyIsZonkFixedPoint",
            ),
            (
                "w2b_ground_unbind_leaves_ground_true",
                "    TgaUnbind -> (false, false),",
                "    TgaUnbind -> (false, true),",
                "tySubstGroundSlotStep",
            ),
            (
                "w2b_ground_bind_ignores_val_ground",
                "    TgaBind(vg) -> (true, vg),",
                "    TgaBind(_) -> (true, true),",
                "tySubstGroundSlotStep",
            ),
            (
                "w2b_ground_restore_keeps_stale_ground",
                "        if (hp) (true, pvg)",
                "        if (hp) (true, curGround)",
                "tySubstGroundSlotStep",
            ),
        ]
        for mname, old_s, _new_s, _fn_nm in w2b_ground_mutants:
            assert unify_base.count(old_s) == 1, f"Wave 2B unify mutant anchor not unique ({unify_base.count(old_s)}): {mname}"
        pool.submit(
            _run_track_a_kernel_mutant_batch,
            [(unify_path, unify_base, m, o, n, f) for m, o, n, f in w2b_ground_mutants],
            name="d1_w2b:ground", weight=4,
        )

        for idx, chunk in enumerate(_chunk_list(p4_layout_mutants, 14), start=1):
            pool.submit(
                _run_strict_single_ob_mutant_batch, rc_layout_path, rc_layout_base, "Wave P4 rc_layout", chunk,
                name=f"d1_rc_w1_w3:p4_layout_{idx}", weight=3,
            )


def _submit_d1_rc_w4_w5(
    pool: _TaskScheduler, sidra: str, repo_root: Path, z3_bin: str, run_mutants: bool = True
) -> None:
    reuse_kernel_path = repo_root / "src" / "core" / "rc" / "reuse_kernel.sdr"
    assert reuse_kernel_path.exists(), f"Missing {reuse_kernel_path}"
    rc_cyc_kern_path = repo_root / "runtime" / "src" / "rc_cycle_kernel.sdr"
    rc_cp_proto_path = repo_root / "verify" / "rc_cycle_pacing_protocol.sdr"
    assert rc_cp_proto_path.exists(), f"Missing {rc_cp_proto_path}"
    rc_dd_proto_path = repo_root / "verify" / "rc_deferred_drop_protocol.sdr"
    assert rc_dd_proto_path.exists(), f"Missing {rc_dd_proto_path}"

    reuse_kernel_fns = [
        "rcReuseSlotBytes", "rcReusePayloadClass", "rcReuseSizeClassCompatible",
        "rcCanResetScrutinee", "rcShouldSpecializeDrop",
        "rcCheckReuseSpec", "rcCheckReuseFast",
        "rcReuseOutcomeIsHit", "rcReuseMtMetaRejectMask", "rcReusePostResetRc",
        "rcResetFieldAction", "rcReuseFieldElideAllowed", "rcReuseHeaderUpdate",
        "rcReuseTokenStep", "rcReuseTokenJoin", "rcReuseTokenExitOk",
        "rcTrmcReuseSafe", "rcEscapeTrmcDecision", "rcParamMutatedByReuse", "rcParamMutatedByRcOp",
    ]

    def _run_reuse_all() -> None:
        jobs: list[dict] = [
            {
                "id": "reuse_kernel",
                "file": str(reuse_kernel_path),
                "no_project": True,
                "no_cache": True,
                "src_root": str(repo_root / "src"),
                "fn": reuse_kernel_fns,
            },
            {
                "id": "reuse_equiv",
                "file": str(reuse_kernel_path),
                "no_project": True,
                "no_cache": True,
                "src_root": str(repo_root / "src"),
                "equiv": ["rcCheckReuseFast=rcCheckReuseSpec"],
            },
        ]
        if run_mutants:
            rk_base = reuse_kernel_path.read_text(encoding="utf-8")
            rk_equiv_mutants = [
                (
                    "reuse_kernel_equiv_mut_buffered",
                    "    if (rc == 1) {\n        if ((meta & 256) == 0) ReuseHitSt else ReuseMissBuffered",
                    "    if (rc == 1) {\n        ReuseHitSt",
                ),
                (
                    "reuse_kernel_equiv_mut_may_cycle_bit9",
                    "pub verified def rcReuseMtMetaRejectMask(): Int\n    ensures r -> r == 768 && (r & 256) != 0 && (r & 512) != 0 && (r & (-769)) == 0\n= 256 | 512",
                    "pub def rcReuseMtMetaRejectMask(): Int = 256",
                ),
            ]
            for mname, rk_mut_old, rk_mut_new in rk_equiv_mutants:
                jobs.append({
                    "id": f"rk_eq_mut:{mname}",
                    "file": str(reuse_kernel_path),
                    "no_project": True,
                    "no_cache": True,
                    "src_root": str(repo_root / "src"),
                    "equiv": ["rcCheckReuseFast=rcCheckReuseSpec"],
                    **_make_batch_mutation(reuse_kernel_path, rk_base, rk_mut_old, rk_mut_new, f"rk_eq:{mname}"),
                })
            mut_old = "= if (!hasStackAlloc && !hasScopedAllocs) EtaKeep\n    else if (isNativeTrmcCandidate) EtaSuppressLocalForTrmc"
            mut_new = "= if (!hasStackAlloc && !hasScopedAllocs) EtaKeep\n    else if (hasStackAlloc && isNativeTrmcCandidate) EtaSuppressLocalForTrmc"
            jobs.append({
                "id": "esc_trmc_mut",
                "file": str(reuse_kernel_path),
                "no_project": True,
                "no_cache": True,
                "src_root": str(repo_root / "src"),
                "fn": ["rcEscapeTrmcDecision"],
                **_make_batch_mutation(reuse_kernel_path, rk_base, mut_old, mut_new, "esc_trmc_mut"),
            })
        res = _run_verify_batch(sidra, z3_bin, jobs)
        ec_rk, rk_json = res["reuse_kernel"]
        assert ec_rk == 0, f"D1 reuse_kernel.sdr verify failed:\n{rk_json}"
        assert rk_json["ok"] is True and rk_json["failed"] == 0 and rk_json["unknown"] == 0, rk_json
        assert rk_json["proved"] >= len(reuse_kernel_fns), rk_json
        _safe_print(f"PASS [d1_rc_w4_w5:reuse_kernel]: {rk_json['proved']} obligations proved")
        ec_eq, rkeq_json = res["reuse_equiv"]
        assert ec_eq == 0, f"D1 reuse_kernel --equiv failed:\n{rkeq_json}"
        assert rkeq_json["ok"] is True and rkeq_json["failed"] == 0 and rkeq_json["unknown"] == 0, rkeq_json
        if run_mutants:
            for mname in ("reuse_kernel_equiv_mut_buffered", "reuse_kernel_equiv_mut_may_cycle_bit9"):
                ec_m, mj = res[f"rk_eq_mut:{mname}"]
                assert ec_m == 1, f"reuse_kernel --equiv mutant {mname} unexpectedly passed:\n{mj}"
            ec_esc, j_esc = res["esc_trmc_mut"]
            assert ec_esc == 1, f"rcEscapeTrmcDecision mutant unexpectedly passed:\n{j_esc}"
            assert j_esc["ok"] is False and j_esc["failed"] >= 1, j_esc

    pool.submit(_run_reuse_all, name="d1_rc_w4_w5:reuse_all", weight=2)

    # Wave R5: freestanding `runtime/src/rc_cycle_kernel.sdr` + ST/MT cycle & deferred-drop protocols
    def _run_rck_fs() -> None:
        r_rck_fs = run([
            sidra, "verify", "--freestanding", "--no-project", "--no-cache",
            "--src-root", str(repo_root / "runtime" / "src"),
            "--json", "--solver", z3_bin, str(rc_cyc_kern_path),
        ])
        assert r_rck_fs.returncode == 0, f"D1 rc_cycle_kernel --freestanding verify failed:\n{r_rck_fs.stdout}\n{r_rck_fs.stderr}"
        rck_fs_json = json.loads(r_rck_fs.stdout)
        assert rck_fs_json["ok"] is True and rck_fs_json["failed"] == 0 and rck_fs_json["unknown"] == 0, rck_fs_json
        assert rck_fs_json["proved"] >= 67, rck_fs_json
        _safe_print(f"PASS [d1_rc_w4_w5:rc_cycle_kernel]: {rck_fs_json['proved']} obligations proved")

    pool.submit(_run_rck_fs, name="d1_rc_w4_w5:rc_cycle_kernel", weight=2)

    # Production kernel negative mutants directly on `rc_cycle_kernel.sdr` (unchanged specs!)
    rck_kern_mutants = [
        (
            "rck_batch_exceeds_eff_budget",
            "      let effBudget = if (nextWait > budget) nextWait else budget;\n      if (curLen <= effBudget) curLen else effBudget",
            "      curLen",
        ),
        (
            "rck_batch_ignores_wait_matched_next_wait",
            "      let effBudget = if (nextWait > budget) nextWait else budget;\n      if (curLen <= effBudget) curLen else effBudget",
            "      if (curLen <= budget) curLen else budget",
        ),
        (
            "rck_fifo_pop_reverted_to_lifo",
            "    ensures r -> r >= 0 && r < takeN && r < curLen && r == popPos\n= popPos",
            "    ensures r -> r >= 0 && r < takeN && r < curLen && r == popPos\n= (curLen - takeN) + popPos",
        ),
        (
            "rck_reconfig_clears_progress",
            "= if (newThresh == oldThresh && newBudget == oldBudget) (curNewSinceCc, curNextWait)\n  else (curNewSinceCc, if (newBudget < newThresh) newBudget else newThresh)",
            "= (0, if (newBudget < newThresh) newBudget else newThresh)",
        ),
        (
            "rck_reconfig_falsely_enters_drain_mode",
            "= if (newThresh == oldThresh && newBudget == oldBudget) (curNewSinceCc, curNextWait)\n  else (curNewSinceCc, if (newBudget < newThresh) newBudget else newThresh)",
            "= if (newThresh == oldThresh && newBudget == oldBudget) (curNewSinceCc, curNextWait)\n  else (curNewSinceCc, 0)",
        ),
        (
            "rck_buffered_touch_triggers_on_live_cooldown",
            "    && curLen >= baseThreshold\n    && nextWait == 0",
            "    && curLen >= baseThreshold",
        ),
        (
            "rck_next_wait_skips_drain_mode",
            "    } else if (curLenAfter >= baseThreshold) {\n        0\n    } else {",
            "    } else if (curLenAfter >= baseThreshold) {\n        1\n    } else {",
        ),
        (
            "rck_next_wait_overcools_to_max_adapt",
            "        if (excessLive * 2 >= maxAdapt) maxAdapt\n        else excessLive * 2",
            "        maxAdapt",
        ),
        (
            "rck_meta_fast_leaf_admits_large",
            "= meta < 31",
            "= meta <= 31",
        ),
        (
            "rck_meta_fast_node_ignores_deferred",
            "= (meta & 4095) < 31",
            "= (meta & 2047) < 31",
        ),
        (
            "rck_fast_budget_accepts_zero",
            "= if (rawBudget >= 1 && rawBudget <= 1073741824) (true, rawBudget)\n  else (false, rcDropDefaultStepBudget())",
            "= if (rawBudget >= 0 && rawBudget <= 1073741824) (true, rawBudget)\n  else (false, rcDropDefaultStepBudget())",
        ),
        (
            "rck_fast_budget_accepts_overflow",
            "= if (rawBudget >= 1 && rawBudget <= 1073741824) (true, rawBudget)\n  else (false, rcDropDefaultStepBudget())",
            "= if (rawBudget >= 1) (true, rawBudget)\n  else (false, rcDropDefaultStepBudget())",
        ),
        (
            "rck_ext_drain_skips_sync_when_pos",
            "  else if (!limitSynced) RedaNeedSyncLimit\n  else if (rcDropShouldForceExternalDrain(extLive, syncedSoftLimit)) RedaForceDrain",
            "  else if (!limitSynced) RedaNoForce\n  else if (rcDropShouldForceExternalDrain(extLive, syncedSoftLimit)) RedaForceDrain",
        ),
        (
            "rck_ext_drain_forces_when_limit_zero",
            "  else if (rcDropShouldForceExternalDrain(extLive, syncedSoftLimit)) RedaForceDrain\n  else RedaNoForce",
            "  else if (syncedSoftLimit == 0 || rcDropShouldForceExternalDrain(extLive, syncedSoftLimit)) RedaForceDrain\n  else RedaNoForce",
        ),
        (
            "rck_ext_drain_misses_eq_boundary",
            "  else if (rcDropShouldForceExternalDrain(extLive, syncedSoftLimit)) RedaForceDrain\n  else RedaNoForce",
            "  else if (syncedSoftLimit > 0 && extLive > syncedSoftLimit) RedaForceDrain\n  else RedaNoForce",
        ),
        (
            "rck_excess_live_wrong_boundary",
            "    let credit = logicalWhiteCount * 4;\n    if (scanBlackSteps > credit) scanBlackSteps - credit else 0",
            "    let credit = logicalWhiteCount * 2;\n    if (scanBlackSteps > credit) scanBlackSteps - credit else 0",
        ),
        (
            "rck_mt_hw_no_geometric_step",
            "    let rawStep = if (workBasis > baseThreshold) workBasis else baseThreshold;",
            "    let rawStep = baseThreshold;",
        ),
        (
            "rck_mt_hw_ignores_live_graph_nodes",
            "    let workBasis = if (liveGraphNodes > liveRoots) liveGraphNodes else liveRoots;",
            "    let workBasis = liveRoots;",
        ),
        (
            "rck_mt_hw_over_maxstep_drops_to_base",
            "    let step = if (rawStep > maxStep) maxStep else rawStep;",
            "    let step = if (liveGraphNodes > maxStep && liveRoots <= baseThreshold) baseThreshold else if (rawStep > maxStep) maxStep else rawStep;",
        ),
        (
            "rck_mt_shrink_oscillates_above_quarter",
            "} else if (curHighWater > baseThreshold * 2 && curRoots * 4 < curHighWater) {",
            "} else if (curHighWater > baseThreshold * 2 && curRoots * 2 < curHighWater) {",
        ),
        (
            "rck_mt_shrink_ignores_live_work_floor",
            "    let minHwByWork = rcMtCycleHighWaterAfterCollect(baseThreshold, curRoots, liveWorkFloor);",
            "    let minHwByWork = rcMtCycleHighWaterAfterCollect(baseThreshold, curRoots, 0);",
        ),
        (
            "rck_mt_shrink_min_hyst_base",
            "    let minHyst = baseThreshold * 2;",
            "    let minHyst = baseThreshold;",
        ),
        (
            "rck_mt_shrink_nonzero_noop",
            "    let target = if (minHwByWork > minHyst) minHwByWork else minHyst;\n    if (target < curHighWater) target else curHighWater",
            "    let _target = if (minHwByWork > minHyst) minHwByWork else minHyst;\n    curHighWater",
        ),
        (
            "rck_mt_adjust_ignores_epoch",
            "= if (curEpoch != myEpoch) {\n    (curHighWater, curWorkFloor)",
            "= if (false) {\n    (curHighWater, curWorkFloor)",
        ),
        (
            "rck_mt_adjust_same_epoch_drops_work_floor",
            "    let clampedNodes = if (myLiveGraphNodes > maxStep) maxStep else myLiveGraphNodes;\n    let postHw = rcMtCycleHighWaterAfterCollect(baseThreshold, postRoots, clampedNodes);",
            "    let clampedNodes = 0;\n    let postHw = rcMtCycleHighWaterAfterCollect(baseThreshold, postRoots, clampedNodes);",
        ),
        (
            "rck_mt_adjust_same_epoch_noop_zero_floor",
            "    let cappedHw = if (postHw < curHighWater) postHw else curHighWater;\n    (cappedHw, clampedNodes)",
            "    let _cappedHw = if (postHw < curHighWater) postHw else curHighWater;\n    (curHighWater, 0)",
        ),
        (
            "rck_mt_trigger_ignores_collecting",
            "= !isCollecting && !dropDraining && !stCycleCollecting && totalRoots >= highWater",
            "= !dropDraining && !stCycleCollecting && totalRoots >= highWater",
        ),
        (
            "rck_mt_enter_blocking_ignores_global",
            "  else if (globalGraphActive) {\n      if (blocking) MceWaitGlobal else MceSkip\n  } else MceEnterExclusive",
            "  else if (globalGraphActive) {\n      if (blocking) MceEnterExclusive else MceSkip\n  } else MceEnterExclusive",
        ),
        (
            "rck_mt_phase_runs_drops_inside_exclusive",
            "    McpExclusiveGraph ->\n        if (!graphBroken) (McsRunGraphBreak, McpExclusiveGraph, true)\n        else (McsReleaseExclusive, McpPostReleaseDrop, false),",
            "    McpExclusiveGraph ->\n        if (!graphBroken) (McsRunGraphBreak, McpExclusiveGraph, true)\n        else if (hasPendingDrops) (McsRunUserDrops, McpExclusiveGraph, true)\n        else (McsReleaseExclusive, McpPostReleaseDrop, false),",
        ),
        (
            "rck_mt_phase_completes_with_pending_drops",
            "    McpPostReleaseDrop ->\n        if (hasPendingDrops) (McsRunUserDrops, McpPostReleaseDrop, false)\n        else (McsComplete, McpIdle, false),",
            "    McpPostReleaseDrop ->\n        (McsComplete, McpIdle, false),",
        ),
        (
            "rck_idle_step_ignores_excess_live_wait",
            "    && (!lastExcessLive || nextWait == 0 || newSinceCc >= nextWait)",
            "    && true",
        ),
    ]
    if run_mutants:
        rck_base = rc_cyc_kern_path.read_text(encoding="utf-8")
        rck_expected_fn = {
            "rck_meta_fast_leaf_admits_large": "rcMetaIsFastSmallLeaf",
            "rck_meta_fast_node_ignores_deferred": "rcMetaIsFastSmallNode",
            "rck_fast_budget_accepts_zero": "rcDropFastBudgetFromRaw",
            "rck_fast_budget_accepts_overflow": "rcDropFastBudgetFromRaw",
            "rck_ext_drain_skips_sync_when_pos": "rcDropExternalDrainAction",
            "rck_ext_drain_forces_when_limit_zero": "rcDropExternalDrainAction",
            "rck_ext_drain_misses_eq_boundary": "rcDropExternalDrainAction",
            "rck_excess_live_wrong_boundary": "rcCycleExcessLiveSteps",
            "rck_mt_hw_no_geometric_step": "rcMtCycleHighWaterAfterCollect",
            "rck_mt_hw_ignores_live_graph_nodes": "rcMtCycleHighWaterAfterCollect",
            "rck_mt_hw_over_maxstep_drops_to_base": "rcMtCycleHighWaterAfterCollect",
            "rck_mt_shrink_oscillates_above_quarter": "rcMtCycleHighWaterOnShrink",
            "rck_mt_shrink_ignores_live_work_floor": "rcMtCycleHighWaterOnShrink",
            "rck_mt_shrink_min_hyst_base": "rcMtCycleHighWaterOnShrink",
            "rck_mt_shrink_nonzero_noop": "rcMtCycleHighWaterOnShrink",
            "rck_mt_adjust_ignores_epoch": "rcMtCycleAdjustAfterDrops",
            "rck_mt_adjust_same_epoch_drops_work_floor": "rcMtCycleAdjustAfterDrops",
            "rck_mt_adjust_same_epoch_noop_zero_floor": "rcMtCycleAdjustAfterDrops",
            "rck_mt_trigger_ignores_collecting": "rcMtCycleShouldAutoTrigger",
            "rck_mt_enter_blocking_ignores_global": "rcMtCycleEnterAction",
            "rck_mt_phase_runs_drops_inside_exclusive": "rcMtCycleNextPhaseStep",
            "rck_mt_phase_completes_with_pending_drops": "rcMtCycleNextPhaseStep",
            "rck_idle_step_ignores_excess_live_wait": "rcCycleShouldIdleStep",
        }

        def _run_rck_mutant_batch(items: list[tuple[str, str, str]]) -> None:
            jobs = [
                {
                    "id": mname,
                    "file": str(rc_cyc_kern_path),
                    "freestanding": True,
                    "no_project": True,
                    "no_cache": True,
                    "src_root": str(repo_root / "runtime" / "src"),
                    **_make_batch_mutation(rc_cyc_kern_path, rck_base, old_s, new_s, f"rck:{mname}"),
                }
                for mname, old_s, new_s in items
            ]
            res = _run_verify_batch(sidra, z3_bin, jobs)
            for mname, _old_s, _new_s in items:
                ec, dm = res[mname]
                assert ec == 1, f"rc_cycle_kernel mutant {mname} unexpectedly passed:\n{dm}"
                if mname in rck_expected_fn:
                    exp_fn = rck_expected_fn[mname]
                    assert dm["ok"] is False and any(
                        o.get("fn") == exp_fn
                        and o.get("status") == "failed"
                        and o.get("reason") == "counterexample_found"
                        for o in dm.get("obligations", [])
                    ), (mname, dm)

        for idx, chunk in enumerate(_chunk_list(rck_kern_mutants, 11), start=1):
            pool.submit(_run_rck_mutant_batch, chunk, name=f"d1_rc_w4_w5:rck_mut_{idx}", weight=4)

    def _run_proto_check_both(label: str, proto_path: Path) -> None:
        res = _run_verify_batch(
            sidra,
            z3_bin,
            [
                {
                    "id": "no_vac",
                    "file": str(proto_path),
                    "timeout": 60000,
                    "no_project": True,
                    "no_cache": True,
                    "src_root": str(repo_root),
                    "protocol": True,
                    "induction": True,
                    "no_vacuity": True,
                },
                {
                    "id": "vac",
                    "file": str(proto_path),
                    "timeout": 60000,
                    "no_project": True,
                    "no_cache": True,
                    "src_root": str(repo_root),
                    "protocol": True,
                    "induction": True,
                },
            ],
        )
        for jid, expect_vac in (("no_vac", False), ("vac", True)):
            ec, pj = res[jid]
            assert ec == 0, f"D1 {label} verify failed ({jid}):\n{pj}"
            assert pj["ok"] is True and pj["failed"] == 0 and pj["unknown"] == 0, pj
            assert pj["obligations"][0]["reason"] == "protocol_proved_inductive", pj
            assert pj["vacuity_checked"] is expect_vac and pj["vacuous_actions"] == [], pj

    def _run_proto_mut_batch(proto_path: Path, base: str, items: list[tuple[str, str, str]]) -> None:
        jobs = [
            {
                "id": mname,
                "file": str(proto_path),
                "timeout": 30000,
                "no_project": True,
                "no_cache": True,
                "src_root": str(repo_root),
                "protocol": True,
                "induction": True,
                "no_vacuity": True,
                **_proto_priority_fn_field(base, old_s),
                **_make_batch_mutation(proto_path, base, old_s, new_s, f"{proto_path.stem}:{mname}"),
            }
            for mname, old_s, new_s in items
        ]
        res = _run_verify_batch(sidra, z3_bin, jobs)
        for mname, _old_s, _new_s in items:
            ec, dm = res[mname]
            assert ec == 1, f"protocol mutant {mname} unexpectedly passed:\n{dm}"
            assert dm["ok"] is False and dm["obligations"][0]["reason"] in (
                "inductive_step_failed", "protocol_invariant_violated", "protocol_inductive_invariant",
            ), (mname, dm)

    pool.submit(_run_proto_check_both, "rc_cycle_pacing_protocol", rc_cp_proto_path, name="d1_rc_w4_w5:cp_proto", weight=12)
    rc_cp_mutants = [
        (
            "rc_cp_push_normal_misses_trigger",
            "    let post =\n        if (!shouldTrig) {\n            CyclePacingProtoState {\n                purpleLen: nextLen,",
            "    let post =\n        if (true) {\n            CyclePacingProtoState {\n                purpleLen: nextLen,",
        ),
        (
            "rc_cp_push_normal_over_triggers",
            "    let post =\n        if (!shouldTrig) {\n            CyclePacingProtoState {\n                purpleLen: nextLen,",
            "    let post =\n        if (false) {\n            CyclePacingProtoState {\n                purpleLen: nextLen,",
        ),
        (
            "rc_cp_buffered_touch_misses_drain",
            "    let post =\n        if (!shouldTrig) {\n            CyclePacingProtoState {\n                purpleLen: s.purpleLen,",
            "    let post =\n        if (true) {\n            CyclePacingProtoState {\n                purpleLen: s.purpleLen,",
        ),
        (
            "rc_cp_buffered_touch_clears_progress_at_threshold",
            "        if (!shouldTrig) {\n            CyclePacingProtoState {\n                purpleLen: s.purpleLen,\n                newSinceCc: s.newSinceCc,",
            "        if (!shouldTrig) {\n            CyclePacingProtoState {\n                purpleLen: s.purpleLen,\n                newSinceCc: if (s.purpleLen >= s.baseThreshold) 0 else s.newSinceCc,",
        ),
        (
            "rc_cp_buffered_touch_triggers_on_live",
            "    let shouldTrig = rcCycleShouldTriggerOnBufferedTouch(\n        s.purpleLen, s.baseThreshold, s.nextWait, false, false, 0\n    );",
            "    let shouldTrig = s.purpleLen >= s.baseThreshold;",
        ),
        (
            "rc_cp_reconfig_clears_progress",
            "    let (outNew, outWait) = rcCycleReconfigStep(\n        s.baseThreshold, s.budget, newTh, newBg, s.newSinceCc, s.nextWait\n    );",
            "    let (outNew, outWait) = (0, if (newBg < newTh) newBg else newTh);",
        ),
        (
            "rc_cp_reconfig_enters_drain_mode",
            "    let (outNew, outWait) = rcCycleReconfigStep(\n        s.baseThreshold, s.budget, newTh, newBg, s.newSinceCc, s.nextWait\n    );",
            "    let (outNew, outWait) = (s.newSinceCc, 0);",
        ),
        (
            "rc_cp_take_exceeds_eff_budget",
            "    let takeN = rcCycleBatchTakeCount(curLen, s.budget, s.nextWait, false);",
            "    let takeN = curLen;",
        ),
        (
            "rc_cp_drop_wait_matched_batch",
            "    let takeN = rcCycleBatchTakeCount(curLen, s.budget, s.nextWait, false);",
            "    let takeN = if (curLen <= s.budget) curLen else s.budget;",
        ),
        (
            "rc_cp_fifo_lifo_head_src",
            "    let headSrc = rcCycleFifoPopSrcIdx(0, curLen, takeN);",
            "    let headSrc = curLen - takeN;",
        ),
        (
            "rc_cp_fixed_wait_ignores_live_work",
            "    let newNextWait = rcCycleNextWait(s.baseThreshold, s.budget, rem, workAcc, logicalWhiteCount);",
            "    let newNextWait = s.baseThreshold;",
        ),
        (
            "rc_cp_live_overcools_to_max_adapt",
            "    let newNextWait = rcCycleNextWait(s.baseThreshold, s.budget, rem, workAcc, logicalWhiteCount);",
            "    let newNextWait = if (excessLive > 0) (if (s.baseThreshold > 262144) s.baseThreshold else 262144) else rcCycleNextWait(s.baseThreshold, s.budget, rem, workAcc, logicalWhiteCount);",
        ),
        (
            "rc_cp_drain_mode_fails_to_set_zero",
            "    let newNextWait = rcCycleNextWait(s.baseThreshold, s.budget, rem, workAcc, logicalWhiteCount);",
            "    let newNextWait = if (excessLive > 0) rcCycleNextWait(s.baseThreshold, s.budget, rem, workAcc, logicalWhiteCount) else 1;",
        ),
        (
            "rc_cp_trigger_while_drop_blocked",
            "    let (nextLen, nextNew, shouldTrig) = rcCycleOnNewPushStep(\n        s.purpleLen, s.newSinceCc, s.baseThreshold, s.nextWait, false, true, 1\n    );",
            "    let (nextLen, nextNew, shouldTrig) = rcCycleOnNewPushStep(\n        s.purpleLen, s.newSinceCc, s.baseThreshold, s.nextWait, false, false, 0\n    );",
        ),
        (
            "rc_cp_full_collect_overcool",
            "    let workAcc = rcCycleAccumWorkSteps(rcCycleAccumWorkSteps(0, stepA), stepB);\n    let excessLive = if (workAcc > logicalWhiteCount * 4) workAcc - logicalWhiteCount * 4 else 0;\n    let newNextWait = rcCycleNextWait(s.baseThreshold, s.budget, rem, workAcc, logicalWhiteCount);",
            "    let workAcc = rcCycleAccumWorkSteps(rcCycleAccumWorkSteps(0, stepA), stepB);\n    let excessLive = if (workAcc > logicalWhiteCount * 4) workAcc - logicalWhiteCount * 4 else 0;\n    let newNextWait = if (excessLive > 0) 262144 else rcCycleNextWait(s.baseThreshold, s.budget, rem, workAcc, logicalWhiteCount);",
        ),
        (
            "rc_cp_full_collect_no_cooldown",
            "    let workAcc = rcCycleAccumWorkSteps(rcCycleAccumWorkSteps(0, stepA), stepB);\n    let excessLive = if (workAcc > logicalWhiteCount * 4) workAcc - logicalWhiteCount * 4 else 0;\n    let newNextWait = rcCycleNextWait(s.baseThreshold, s.budget, rem, workAcc, logicalWhiteCount);",
            "    let workAcc = rcCycleAccumWorkSteps(rcCycleAccumWorkSteps(0, stepA), stepB);\n    let excessLive = if (workAcc > logicalWhiteCount * 4) workAcc - logicalWhiteCount * 4 else 0;\n    let newNextWait = 1;",
        ),
        (
            "rc_cp_auto_return_writes_wrong_next_wait",
            "    CyclePacingProtoState {\n        purpleLen: rem,\n        newSinceCc: 0,\n        nextWait: newNextWait,\n        expectedNextWait: expNextWait,\n        baseThreshold: s.baseThreshold,\n        budget: s.budget,\n        trackedActive: nextTrActive,",
            "    CyclePacingProtoState {\n        purpleLen: rem,\n        newSinceCc: 0,\n        nextWait: 1,\n        expectedNextWait: expNextWait,\n        baseThreshold: s.baseThreshold,\n        budget: s.budget,\n        trackedActive: nextTrActive,",
        ),
        (
            "rc_cp_push_normal_final_return_wrong_next_wait",
            "    let finalExpWait =\n        if (mustTrigger) computeExpectedNextWait(s.baseThreshold, s.budget, post.purpleLen, stepA, stepB, logicalWhiteCount)\n        else s.expectedNextWait;\n    CyclePacingProtoState {\n        purpleLen: post.purpleLen,\n        newSinceCc: post.newSinceCc,\n        nextWait: post.nextWait,",
            "    let finalExpWait =\n        if (mustTrigger) computeExpectedNextWait(s.baseThreshold, s.budget, post.purpleLen, stepA, stepB, logicalWhiteCount)\n        else s.expectedNextWait;\n    CyclePacingProtoState {\n        purpleLen: post.purpleLen,\n        newSinceCc: post.newSinceCc,\n        nextWait: 1,",
        ),
        (
            "rc_cp_buffered_touch_final_return_wrong_next_wait",
            "    let finalExpWait =\n        if (inDrainMode) computeExpectedNextWait(s.baseThreshold, s.budget, post.purpleLen, stepA, stepB, logicalWhiteCount)\n        else s.expectedNextWait;\n    CyclePacingProtoState {\n        purpleLen: post.purpleLen,\n        newSinceCc: post.newSinceCc,\n        nextWait: post.nextWait,",
            "    let finalExpWait =\n        if (inDrainMode) computeExpectedNextWait(s.baseThreshold, s.budget, post.purpleLen, stepA, stepB, logicalWhiteCount)\n        else s.expectedNextWait;\n    CyclePacingProtoState {\n        purpleLen: post.purpleLen,\n        newSinceCc: post.newSinceCc,\n        nextWait: 1,",
        ),
        (
            "rc_cp_full_collect_return_writes_wrong_next_wait",
            "    CyclePacingProtoState {\n        purpleLen: rem,\n        newSinceCc: 0,\n        nextWait: newNextWait,\n        expectedNextWait: expNextWait,\n        baseThreshold: s.baseThreshold,\n        budget: s.budget,\n        trackedActive: false,",
            "    CyclePacingProtoState {\n        purpleLen: rem,\n        newSinceCc: 0,\n        nextWait: 1,\n        expectedNextWait: expNextWait,\n        baseThreshold: s.baseThreshold,\n        budget: s.budget,\n        trackedActive: false,",
        ),
    ]
    if run_mutants:
        rc_cp_base = rc_cp_proto_path.read_text(encoding="utf-8")
        for idx, chunk in enumerate(_chunk_list(rc_cp_mutants, 7), start=1):
            pool.submit(_run_proto_mut_batch, rc_cp_proto_path, rc_cp_base, chunk, name=f"d1_rc_w4_w5:cp_mut_{idx}", weight=13)

    rc_rs_proto_path = repo_root / "verify" / "rc_remote_sweep_protocol.sdr"
    pool.submit(_run_proto_check_both, "rc_remote_sweep_protocol", rc_rs_proto_path, name="d1_rc_w4_w5:rs_proto", weight=39)
    rc_rs_mutants = [
        (
            "rc_rs_midpass_confirms_global_seq",
            "        let (nextConf, nextCur, nextRem) =\n            rcRemoteSweepStepFinish(s.confirmedGen, s.targetGen, s.cursor, s.remClasses, skipBatch, false);",
            "        let (nextConf, nextCur, nextRem) =\n            rcRemoteSweepStepFinish(s.confirmedGen, s.globalSeq, s.cursor, s.remClasses, skipBatch, false);",
        ),
        (
            "rc_rs_during_trim_confirms_post_seq",
            "    let nextOwned = s.fullLive + s.partLive + s.extraOwned + pages;\n    let confirmed = rcRemoteTrimConfirmGen(preScanSeq, s.confirmedGen);",
            "    let nextOwned = s.fullLive + s.partLive + s.extraOwned + pages;\n    let confirmed = rcRemoteTrimConfirmGen(nextSeq, s.confirmedGen);",
        ),
        (
            "rc_rs_pause_resets_phase_to_zero",
            "                    phase: nextPh,\n                    stepVisited: 0,\n                    stepHarvested: 0,\n                    stepClassesDone: 0,",
            "                    phase: 0,\n                    stepVisited: 0,\n                    stepHarvested: 0,\n                    stepClassesDone: 0,",
        ),
        (
            "rc_rs_pause_clears_hitcap_and_skips",
            "                let (nextConf, nextCur, nextRem) =\n                    rcRemoteSweepStepFinish(s.confirmedGen, s.targetGen, s.cursor, s.remClasses, 0, paused);",
            "                let (nextConf, nextCur, nextRem) =\n                    rcRemoteSweepStepFinish(s.confirmedGen, s.targetGen, s.cursor, s.remClasses, 1, false);",
        ),
        (
            "rc_rs_unlink_keeps_detached_cursor",
            "    let act = rcSweepCursorOnUnlink(cursorMatches, hasNext);",
            "    let act = SucaKeepCursor;",
        ),
        (
            "rc_rs_same_class_pause_confirms_cls_gen",
            "            let nextClsConf = rcSameClassConfirmGen(ScfoBudgetPaused, entryStartGen, s.clsConfirmedGen);",
            "            let nextClsConf = rcSameClassConfirmGen(ScfoComplete, s.clsGlobalSeq, s.clsConfirmedGen);",
        ),
        (
            "rc_rs_same_class_confirms_post_scan_seq",
            "            let nextClsConf = rcSameClassConfirmGen(ScfoComplete, entryStartGen, s.clsConfirmedGen);",
            "            let nextClsConf = rcSameClassConfirmGen(ScfoComplete, s.clsGlobalSeq, s.clsConfirmedGen);",
        ),
        (
            "rc_rs_same_class_reads_past_budget",
            "            let readOk = nextVis == s.sameVisited + 1 && nextVis <= lim;",
            "            let readOk = true;\n            let nextVis = s.sameVisited + 2;",
        ),
        (
            "rc_rs_phase2_confirms_global_cls_seq",
            "                let nextClsConf =\n                    if (confirmCls) rcRemoteTrimConfirmGen(s.clsTargetGen, s.clsConfirmedGen)\n                    else s.clsConfirmedGen;",
            "                let nextClsConf =\n                    if (confirmCls) rcRemoteTrimConfirmGen(s.clsGlobalSeq, s.clsConfirmedGen)\n                    else s.clsConfirmedGen;",
        ),
        (
            "rc_rs_busy_trim_runs_full_scan",
            "    let ctx = if (isSustainedIdle) TctxSustainedIdle else TctxBusyEmptyQueue;",
            "    let ctx = TctxSustainedIdle;",
        ),
        (
            "rc_rs_busy_trim_releases_empty_direct",
            "    let scope = rcTrimScopeDecision(ctx, s.confirmedGen, s.remClasses, s.globalSeq, s.hasEmptyDirect);",
            "    let scope =\n        if (!isSustainedIdle && s.hasEmptyDirect) TsEmptyDirectOnly\n        else rcTrimScopeDecision(ctx, s.confirmedGen, s.remClasses, s.globalSeq, s.hasEmptyDirect);",
        ),
    ]
    if run_mutants:
        rc_rs_base = rc_rs_proto_path.read_text(encoding="utf-8")
        for idx, chunk in enumerate(_chunk_list(rc_rs_mutants, 6), start=1):
            pool.submit(_run_proto_mut_batch, rc_rs_proto_path, rc_rs_base, chunk, name=f"d1_rc_w4_w5:rs_mut_{idx}", weight=15)

    rc_mt_cp_proto_path = repo_root / "verify" / "rc_mt_cycle_pacing_protocol.sdr"
    pool.submit(_run_proto_check_both, "rc_mt_cycle_pacing_protocol", rc_mt_cp_proto_path, name="d1_rc_w4_w5:mt_cp_proto", weight=34)
    rc_mt_cp_mutants = [
        (
            "rc_mt_cp_register_misses_trigger",
            "    let shouldTrig = rcMtCycleShouldAutoTrigger(nextRoots, s.highWater, false, false, false);",
            "    let shouldTrig = false;",
        ),
        (
            "rc_mt_cp_register_blocked_triggers",
            "    let shouldTrig = rcMtCycleShouldAutoTrigger(\n        nextRoots, s.highWater, s.globalExclusiveHeld, dropDraining, stCycleCollecting\n    );",
            "    let shouldTrig = nextRoots >= s.highWater;",
        ),
        (
            "rc_mt_cp_unregister_raises_hw",
            "    let nextHw = rcMtCycleHighWaterOnShrink(s.baseThreshold, nextRoots, s.highWater, effFloor);",
            "    let nextHw = s.highWater + 1;",
        ),
        (
            "rc_mt_cp_shrink_ignores_work_floor",
            "    let nextHw = rcMtCycleHighWaterOnShrink(s.baseThreshold, nextRoots, s.highWater, effFloor);",
            "    let nextHw = rcMtCycleHighWaterOnShrink(s.baseThreshold, nextRoots, s.highWater, 0);",
        ),
        (
            "rc_mt_cp_shrink_drops_min_hyst",
            "    let nextHw = rcMtCycleHighWaterOnShrink(s.baseThreshold, nextRoots, s.highWater, effFloor);\n    let minWorkHw = rcMtCycleHighWaterAfterCollect(s.baseThreshold, nextRoots, effFloor);",
            "    let minWorkHw = rcMtCycleHighWaterAfterCollect(s.baseThreshold, nextRoots, effFloor);\n    let nextHw = if (nextRoots == 0) s.baseThreshold else if (s.highWater > s.baseThreshold * 2 && nextRoots * 4 < s.highWater) (if (minWorkHw < s.highWater) minWorkHw else s.highWater) else s.highWater;",
        ),
        (
            "rc_mt_cp_shrink_nonzero_noop",
            "    let nextHw = rcMtCycleHighWaterOnShrink(s.baseThreshold, nextRoots, s.highWater, effFloor);",
            "    let nextHw = if (nextRoots == 0) s.baseThreshold else s.highWater;",
        ),
        (
            "rc_mt_cp_stale_outer_overwrites_nested",
            "    let (afterHw, afterFloor) = rcMtCycleAdjustAfterDrops(\n        s.baseThreshold, t2Surviving, s.t1LastLiveGraphNodes,\n        s.t1PublishedEpoch, t2Ep, t2Hw, t2Floor\n    );",
            "    let (afterHw, afterFloor) = rcMtCycleAdjustAfterDrops(\n        s.baseThreshold, t2Surviving, s.t1LastLiveGraphNodes,\n        t2Ep, t2Ep, t2Hw, t2Floor\n    );",
        ),
        (
            "rc_mt_cp_drop_inside_exclusive",
            "    let dropSafe = act == McsRunUserDrops && !s.globalExclusiveHeld && !nextHeld;\n    let t2Enter = rcMtCycleEnterAction(true, false, nextHeld, false, false);",
            "    let heldDuringDrop = true;\n    let dropSafe = act == McsRunUserDrops && !heldDuringDrop;\n    let t2Enter = rcMtCycleEnterAction(true, false, heldDuringDrop, false, false);",
        ),
        (
            "rc_mt_cp_release_keeps_exclusive",
            "    let (act, nextPhase, nextHeld) =\n        rcMtCycleNextPhaseStep(s.t1Phase, s.t1GraphBroken, s.globalExclusiveHeld, s.t1PendingDrops);\n    let (nextHw, nextFloor, nextEp) =",
            "    let (act, nextPhase, _nextHeld) =\n        rcMtCycleNextPhaseStep(s.t1Phase, s.t1GraphBroken, s.globalExclusiveHeld, s.t1PendingDrops);\n    let nextHeld = true;\n    let (nextHw, nextFloor, nextEp) =",
        ),
        (
            "rc_mt_cp_release_over_maxstep_drops_to_base",
            "    let (nextHw, nextFloor, nextEp) =\n        rcMtCyclePublishAfterGraph(s.baseThreshold, s.totalRoots, s.t1LastLiveGraphNodes, s.publishEpoch);\n    let maxStep = if (s.baseThreshold > 262144) s.baseThreshold else 262144;",
            "    let (rawNextHw, nextFloor, nextEp) =\n        rcMtCyclePublishAfterGraph(s.baseThreshold, s.totalRoots, s.t1LastLiveGraphNodes, s.publishEpoch);\n    let maxStep = if (s.baseThreshold > 262144) s.baseThreshold else 262144;\n    let nextHw = if (s.t1LastLiveGraphNodes > maxStep && s.totalRoots <= s.baseThreshold) s.totalRoots + s.baseThreshold else rawNextHw;",
        ),
        (
            "rc_mt_cp_same_epoch_drops_work_floor",
            "    let (afterHw, afterFloor) = rcMtCycleAdjustAfterDrops(\n        s.baseThreshold, postRoots, s.t1LastLiveGraphNodes,\n        s.t1PublishedEpoch, s.publishEpoch, s.highWater, s.liveWorkFloor\n    );",
            "    let (afterHw, afterFloor) = rcMtCycleAdjustAfterDrops(\n        s.baseThreshold, postRoots, 0,\n        s.t1PublishedEpoch, s.publishEpoch, s.highWater, s.liveWorkFloor\n    );",
        ),
        (
            "rc_mt_cp_same_epoch_noop_zero_floor",
            "    let (afterHw, afterFloor) = rcMtCycleAdjustAfterDrops(\n        s.baseThreshold, postRoots, s.t1LastLiveGraphNodes,\n        s.t1PublishedEpoch, s.publishEpoch, s.highWater, s.liveWorkFloor\n    );",
            "    let (afterHw, afterFloor) = if (postRoots == 0) (s.baseThreshold, 0) else (s.highWater, 0);",
        ),
    ]
    if run_mutants:
        rc_mt_cp_base = rc_mt_cp_proto_path.read_text(encoding="utf-8")
        for idx, chunk in enumerate(_chunk_list(rc_mt_cp_mutants, 6), start=1):
            pool.submit(_run_proto_mut_batch, rc_mt_cp_proto_path, rc_mt_cp_base, chunk, name=f"d1_rc_w4_w5:mt_cp_mut_{idx}", weight=8)

    pool.submit(_run_proto_check_both, "rc_deferred_drop_protocol", rc_dd_proto_path, name="d1_rc_w4_w5:dd_proto", weight=12)
    rc_dd_mutants = [
        (
            "rc_dd_inline_ignores_budget",
            "    let (canInline, stepNextDepth, stepNextRem) =\n        rcDropStepInlineRecurse(s.stackDepth, rcDropInlineMaxDepth(), s.remBudget, s.qLen, s.forceAll);\n    let inlineRec = !leafBypass && canInline;",
            "    let (_canInline, stepNextDepth, stepNextRem) =\n        rcDropStepInlineRecurse(s.stackDepth, rcDropInlineMaxDepth(), s.remBudget, s.qLen, s.forceAll);\n    let inlineRec = !leafBypass && s.stackDepth < rcDropInlineMaxDepth();",
        ),
        (
            "rc_dd_inline_exceeds_max_depth",
            "    let (canInline, stepNextDepth, stepNextRem) =\n        rcDropStepInlineRecurse(s.stackDepth, rcDropInlineMaxDepth(), s.remBudget, s.qLen, s.forceAll);\n    let inlineRec = !leafBypass && canInline;",
            "    let (_canInline, _stepNextDepth, stepNextRem) =\n        rcDropStepInlineRecurse(s.stackDepth, rcDropInlineMaxDepth(), s.remBudget, s.qLen, s.forceAll);\n    let stepNextDepth = s.stackDepth + 1;\n    let inlineRec = !leafBypass && (s.forceAll || s.remBudget > 0);",
        ),
        (
            "rc_dd_skips_budget_consume",
            "        let nextRem = rcDropConsumeBudget(s.remBudget, s.forceAll);",
            "        let nextRem = s.remBudget;",
        ),
        (
            "rc_dd_zero_progress_drain",
            "    let steps = rcDropAllocDrainSteps(s.qLen, pageCap, s.stepBudget, s.customAllocBudget);",
            "    let steps = 0;",
        ),
        (
            "rc_dd_unbounded_free_chunk_cache",
            "    let (_slotIdx, nextChunkLen, nextQ, relChunk, _cacheChunk, nextFreeCache) =\n        rcDropChunkPopStep(s.chunkLen, s.qLen, isFirst, s.freeChunkCache);",
            "    let (_slotIdx, nextChunkLen, nextQ, relChunk, _cacheChunk, _nfc) =\n        rcDropChunkPopStep(s.chunkLen, s.qLen, isFirst, s.freeChunkCache);\n    let nextFreeCache = if (relChunk && !isFirst) s.freeChunkCache + 1 else s.freeChunkCache;",
        ),
        (
            "rc_dd_chunk_513_to_512_wrong_len",
            "    let (_slotIdx, nextChunkLen, nextQ, relChunk, _cacheChunk, nextFreeCache) =\n        rcDropChunkPopStep(s.chunkLen, s.qLen, isFirst, s.freeChunkCache);\n    let nextChunkCount = if (relChunk) s.chunkCount - 1 else s.chunkCount;\n    DropQueueProtoState {\n        qLen: nextQ, chunkCount: nextChunkCount, chunkLen: nextChunkLen, freeChunkCache: nextFreeCache,\n        stackDepth: 1, isDraining: true, forceAll: s.forceAll,",
            "    let (_slotIdx, _ncl, nextQ, relChunk, _cacheChunk, nextFreeCache) =\n        rcDropChunkPopStep(s.chunkLen, s.qLen, isFirst, s.freeChunkCache);\n    let nextChunkLen = if (relChunk) 0 else s.chunkLen - 1;\n    let nextChunkCount = if (relChunk) s.chunkCount - 1 else s.chunkCount;\n    DropQueueProtoState {\n        qLen: nextQ, chunkCount: nextChunkCount, chunkLen: nextChunkLen, freeChunkCache: nextFreeCache,\n        stackDepth: 1, isDraining: true, forceAll: s.forceAll,",
        ),
        (
            "rc_dd_skips_deferred_mark",
            "    let (shouldPush, markedMeta) = rcDropEnqueueMetaStep(meta);",
            "    let (shouldPush, markedMeta) = (true, meta);",
        ),
        (
            "rc_dd_allows_double_enqueue",
            "    let (shouldPush, nextMeta) = rcDropEnqueueMetaStep(meta);",
            "    let (shouldPush, nextMeta) = (true, meta);",
        ),
    ]
    if run_mutants:
        rc_cycle_k_base = rc_cyc_kern_path.read_text(encoding="utf-8")
        dd_inline_specs = [
            (
                "rc_drop_inline_step_stalls_depth",
                "    (true, depth + 1, rcDropConsumeBudget(remBudget, forceAll))",
                "    (true, depth, rcDropConsumeBudget(remBudget, forceAll))",
                "rcDropStepInlineRecurse",
            ),
            (
                "rc_drop_inline_step_skips_budget",
                "    (true, depth + 1, rcDropConsumeBudget(remBudget, forceAll))",
                "    (true, depth + 1, remBudget)",
                "rcDropStepInlineRecurse",
            ),
        ]

        def _run_dd_inline_and_proto_muts() -> None:
            rc_dd_base = rc_dd_proto_path.read_text(encoding="utf-8")
            jobs: list[dict] = [
                {
                    "id": f"dd_inline:{mname}",
                    "file": str(rc_cyc_kern_path),
                    "freestanding": True,
                    "no_project": True,
                    "no_cache": True,
                    "fn": [fn_nm],
                    **_make_batch_mutation(rc_cyc_kern_path, rc_cycle_k_base, old_s, new_s, f"dd_inline:{mname}"),
                }
                for mname, old_s, new_s, fn_nm in dd_inline_specs
            ]
            for mname, old_s, new_s in rc_dd_mutants:
                jobs.append({
                    "id": f"dd_mut:{mname}",
                    "file": str(rc_dd_proto_path),
                    "timeout": 30000,
                    "no_project": True,
                    "no_cache": True,
                    "src_root": str(repo_root),
                    "protocol": True,
                    "induction": True,
                    "no_vacuity": True,
                    **_proto_priority_fn_field(rc_dd_base, old_s),
                    **_make_batch_mutation(rc_dd_proto_path, rc_dd_base, old_s, new_s, f"dd_mut:{mname}"),
                })
            res = _run_verify_batch(sidra, z3_bin, jobs)
            for mname, _old_s, _new_s, fn_nm in dd_inline_specs:
                ec, dm = res[f"dd_inline:{mname}"]
                assert ec != 0, f"rc_cycle_kernel mutant {mname} unexpectedly proved:\n{dm}"
                assert dm["ok"] is False and any(
                    o.get("fn") == fn_nm
                    and o.get("status") == "failed"
                    and o.get("reason") == "counterexample_found"
                    for o in dm.get("obligations", [])
                ), (mname, dm)
            for mname, _old_s, _new_s in rc_dd_mutants:
                ec, dm = res[f"dd_mut:{mname}"]
                assert ec == 1, f"protocol mutant {mname} unexpectedly passed:\n{dm}"
                assert dm["ok"] is False and dm["obligations"][0]["reason"] in (
                    "inductive_step_failed", "protocol_invariant_violated", "protocol_inductive_invariant",
                ), (mname, dm)

        pool.submit(_run_dd_inline_and_proto_muts, name="d1_rc_w4_w5:dd_muts", weight=9)


def _run_d1_rc_w6(sidra: str, repo_root: Path, z3_bin: str) -> None:
    # Verify all production freestanding RC header, handle, single-lock Chan,
    # tryRetain, and quiescent bypass kernels directly in `runtime/src/rc_types/kernel.sdr`.
    rt_kernel_path = repo_root / "runtime" / "src" / "rc_types" / "kernel.sdr"
    assert rt_kernel_path.exists(), f"Missing {rt_kernel_path}"
    rt_src = rt_kernel_path.read_text(encoding="utf-8")
    old_line = "= if (rc > 0) (0, true) else (rc, false)"
    assert old_line in rt_src, "missing rcStepMarkImmortalPrePublish body in runtime/src/rc_types/kernel.sdr"
    old_mode_line = "= if (isQuiescent) rcStepMarkImmortal(rc) else rcStepMarkImmortalPrePublish(rc)"
    assert old_mode_line in rt_src, "missing rcStepMarkImmortalForMode body in runtime/src/rc_types/kernel.sdr"
    old_quiesce_line = "= if (dropDraining) WqsDeferReentry"
    assert old_quiesce_line in rt_src, "missing rcWorkerQuiesceStep body in runtime/src/rc_types/kernel.sdr"
    old_nonheap_line = "= cls >= rcClassImmortal()"
    assert rt_src.count(old_nonheap_line) == 1, "missing unique rcClassIsNonHeap body in runtime/src/rc_types/kernel.sdr"

    simple_muts = [
        ("prepub_mt", "rcStepMarkImmortalPrePublish", old_line, "= if (rc != 0) (0, true) else (0, false)", False),
        ("mode_conc", "rcStepMarkImmortalForMode", old_mode_line, "= rcStepMarkImmortal(rc)", False),
        ("mode_quiesc", "rcStepMarkImmortalForMode", old_mode_line, "= rcStepMarkImmortalPrePublish(rc)", False),
        ("quiesce_ignore_draining", "rcWorkerQuiesceStep", old_quiesce_line, "= if (false) WqsDeferReentry", False),
        ("quiesce_skip_drops", "rcWorkerQuiesceStep", "  else if (dropQLen > 0) WqsDrainDrops", "  else if (dropQLen < 0) WqsDrainDrops", False),
        ("quiesce_skip_purple", "rcWorkerQuiesceStep", "      if (cycleCollecting) WqsDeferReentry else WqsCollectCycles", "      WqsReadyForRelease", False),
        ("quiesce_mt_budget_exhausted_ready", "rcWorkerQuiesceWithMtStep", "          else WfqHandoffBudgetExceeded,", "          else WfqReadyForRelease,", True),
        (
            "quiesce_mt_skips_pending",
            "rcWorkerQuiesceWithMtStep",
            "          else if (otherCollectorActive) WfqHandedOffToCollector\n"
            "          else if (mtBudgetRem > 0) WfqCollectMtCycles\n"
            "          else WfqHandoffBudgetExceeded,",
            "          else WfqReadyForRelease,",
            True,
        ),
    ]
    nonheap_muts = [
        ("large_skipped", "= cls >= rcClassLarge()", lambda c: c == 31),
        ("immortal_missed", "= cls > rcClassImmortal()", lambda c: c == 32),
        ("region_missed", "= cls >= rcClassImmortal() && cls != rcClassRegion()", lambda c: c == 33),
        ("reserved_missed", "= cls >= rcClassImmortal() && !(cls > rcClassRegion() && cls <= 63)", lambda c: 34 <= c <= 63),
    ]

    jobs: list[dict] = [
        {
            "id": "pos",
            "file": str(rt_kernel_path),
            "freestanding": True,
            "no_project": True,
            "no_cache": True,
        }
    ]
    for mname, fn_nm, old_s, new_s, _need_failed in simple_muts:
        jobs.append({
            "id": f"m:{mname}",
            "file": str(rt_kernel_path),
            "freestanding": True,
            "no_project": True,
            "no_cache": True,
            "fn": [fn_nm],
            **_make_batch_mutation(rt_kernel_path, rt_src, old_s, new_s, f"d1_rc_w6:{mname}"),
        })
    for mname, mut_line, _cls_pred in nonheap_muts:
        jobs.append({
            "id": f"nh:{mname}",
            "file": str(rt_kernel_path),
            "freestanding": True,
            "no_project": True,
            "no_cache": True,
            "fn": ["rcClassIsNonHeap"],
            **_make_batch_mutation(rt_kernel_path, rt_src, old_nonheap_line, mut_line, f"d1_rc_w6:nh:{mname}"),
        })

    res = _run_verify_batch(sidra, z3_bin, jobs)
    ec_pos, rtk_json = res["pos"]
    assert ec_pos == 0, f"D1 runtime rc_types/kernel.sdr verify failed:\n{rtk_json}"
    assert rtk_json["ok"] is True and rtk_json["failed"] == 0 and rtk_json["unknown"] == 0, rtk_json

    for mname, fn_nm, _old_s, _new_s, need_failed in simple_muts:
        ec, dj = res[f"m:{mname}"]
        assert ec != 0, f"{fn_nm} mutant {mname} unexpectedly passed:\n{dj}"
        if need_failed:
            assert dj.get("failed", 0) > 0, f"{fn_nm} mutant {mname} expected failed>0:\n{dj}"

    for mname, _mut_line, cls_pred in nonheap_muts:
        ec, mj = res[f"nh:{mname}"]
        assert ec == 1, f"rcClassIsNonHeap {mname} mutant expected rc=1, got {ec}:\n{mj}"
        assert mj["ok"] is False and mj["failed"] >= 1 and mj["unknown"] == 0, (mname, mj)
        refuted = [
            o for o in mj.get("obligations", [])
            if (o.get("fn") == "rcClassIsNonHeap" or str(o.get("fn", "")).endswith(".rcClassIsNonHeap"))
            and o.get("verdict") == "refuted"
            and o.get("reason") == "counterexample_found"
        ]
        assert refuted, f"rcClassIsNonHeap {mname} mutant missing counterexample_found: {mj}"
        ce = refuted[0].get("counterexample")
        assert isinstance(ce, str) and "cls" in ce or isinstance(ce, dict), (mname, refuted[0])
        if isinstance(ce, dict) and "cls" in ce:
            assert cls_pred(int(ce["cls"])), f"rcClassIsNonHeap {mname} counterexample cls={ce['cls']} outside target domain"
        elif isinstance(ce, str):
            m_cls = re.search(r'\bcls\s*=\s*(-?\d+)\b', ce)
            assert m_cls and cls_pred(int(m_cls.group(1))), f"rcClassIsNonHeap {mname} counterexample {ce!r} outside target domain"
    print(f"PASS [d1_rc_w6]: runtime/src/rc_types/kernel.sdr freestanding ({rtk_json['functions']} kernels, {rtk_json['proved']} obligations proved)")


def _submit_d1_rc_region_v2(
    pool: _TaskScheduler, sidra: str, repo_root: Path, z3_bin: str, run_mutants: bool = True
) -> None:
    proto_path = repo_root / "verify" / "rc_region_v2_protocol.sdr"
    assert proto_path.exists(), f"Missing {proto_path}"
    rt_kernel_path = repo_root / "runtime" / "src" / "rc_types" / "kernel.sdr"
    assert rt_kernel_path.exists(), f"Missing {rt_kernel_path}"
    rt_entry_path = repo_root / "runtime" / "src" / "runtime.sdr"
    assert rt_entry_path.exists(), f"Missing {rt_entry_path}"

    def _run_region_proto(extra_flags: list[str], expect_vac: bool) -> None:
        rp = run([
            sidra, "verify", "--timeout", "60000", "--no-project", "--no-cache",
            "--src-root", str(repo_root),
            "--protocol", "--induction", *extra_flags,
            "--json", "--solver", z3_bin, str(proto_path),
        ])
        assert rp.returncode == 0, f"D1 rc_region_v2_protocol verify failed ({extra_flags}):\n{rp.stdout}\n{rp.stderr}"
        pj = json.loads(rp.stdout)
        assert pj["ok"] is True and pj["failed"] == 0 and pj["unknown"] == 0, pj
        assert pj["obligations"][0]["reason"] == "protocol_proved_inductive", pj
        assert pj["vacuity_checked"] is expect_vac and pj["vacuous_actions"] == [], pj
        print(f"PASS [d1_rc_region_v2]: rc_region_v2_protocol.sdr (1-induction INF, vacuity={expect_vac})")

    def _run_region_wiring() -> None:
        rw = run([
            sidra, "verify", "--freestanding", "--check-wired", "--no-project",
            "--src-root", str(repo_root / "runtime" / "src"),
            "--json", "--solver", z3_bin, str(rt_entry_path),
        ])
        wj = json.loads(rw.stdout)
        assert wj.get("check_wired") is True and wj.get("unknown") == 0, wj
        orphans = set(wj.get("orphan_kernels", []))
        fn_map = {s["fn"]: s for s in wj.get("fn_summaries", [])}
        region_kernels = {
            "rc_types.kernel.rcPackRegionHeader",
            "rc_types.kernel.rcRegionAllocWords",
            "rc_types.kernel.rcRegionBumpStep",
            "rc_types.kernel.rcRegionResetPlan",
            "rc_types.kernel.rcRegionTeardownEnter",
            "rc_types.kernel.rcDropQueueScopeEnter",
            "rc_types.kernel.rcDropQueueScopeExit",
            "rc_types.kernel.rcRegionDrainStep",
            "rc_types.kernel.rcRegionTeardownExitMode",
            "rc_types.kernel.rcRegionSlabReturnSplit",
            "rc_types.kernel.rcRegionTrackChunkPushIdx",
        }
        baseline_orphans = {
            "rc_cycle_kernel.rcDropAllocDrainSteps",
            "rc_types.kernel.rcChanCanEnqueue",
            "rc_types.kernel.rcChanRecvActionLocked",
            "rc_types.kernel.rcChanSendActionLocked",
            "rc_types.kernel.rcChanShouldRelaySendOnCancel",
            "rc_types.kernel.rcChanStepClearLocked",
            "rc_types.kernel.rcChanStepCloseLocked",
            "rc_types.kernel.rcChanStepDequeueLocked",
            "rc_types.kernel.rcChanStepEnqueueLocked",
            "rc_types.kernel.rcRingNextIdx",
            "rc_types.kernel.rcRingTailIdx",
            "rc_types.kernel.rcUnpackColor",
            "rc_types.kernel.rcUnpackDescId",
            "rc_types.kernel.rcUnpackRc",
            "rc_types.kernel.rcUnpackSizeClass",
        }
        for k in sorted(region_kernels):
            assert k in fn_map, f"RcRegionV2 kernel {k} missing from fn_summaries (unverified?)"
            summary = fn_map[k]
            assert (
                summary.get("status") == "proved"
                and summary.get("proved", 0) >= 1
                and summary.get("failed", 0) == 0
                and summary.get("unknown", 0) == 0
            ), f"RcRegionV2 kernel {k} not cleanly proved: {summary}"
            assert k not in orphans, f"RcRegionV2 kernel {k} unexpectedly unwired in runtime.sdr"
        extra_orphans = sorted(orphans - baseline_orphans)
        assert not extra_orphans, f"Unexpected new orphan kernels in runtime.sdr: {extra_orphans}"
        print(f"PASS [d1_rc_region_v2]: all {len(region_kernels)} RcRegionV2 kernels proved & wired in runtime.sdr")

    pool.submit(_run_region_proto, [], True, name="d1_rc_region_v2:proto_vac", weight=29)
    pool.submit(_run_region_wiring, name="d1_rc_region_v2:wiring", weight=2)

    if run_mutants:
        rt_src = rt_kernel_path.read_text(encoding="utf-8")
        kernel_mutants = [
            (
                "pack_nonzero_rc",
                "    fCls | fDtor | fDesc",
                "    1 | fCls | fDtor | fDesc",
                "rcPackRegionHeader",
            ),
            (
                "reset_fast_with_foreign",
                "    else if (hasLarge || hasForeign || hasDtors || slabCount > 1) RraSlowDrainKeepOne",
                "    else if (hasLarge || hasDtors || slabCount > 1) RraSlowDrainKeepOne",
                "rcRegionResetPlan",
            ),
            (
                "teardown_reentry_allows_overlap",
                "    (!alreadyDraining, 1 | relBit)",
                "    (true, 1 | relBit)",
                "rcRegionTeardownEnter",
            ),
            (
                "scope_enter_skips_depth_inc",
                "= if (outerLen > 0) (true, outerLen, scopedDepth + 1, 1, true)",
                "= if (outerLen > 0) (true, outerLen, scopedDepth, 1, true)",
                "rcDropQueueScopeEnter",
            ),
            (
                "scope_exit_drops_saved_len",
                "= if (hadOuter) (savedLen, scopedDepth - 1, savedDraining, savedBudget, savedDone)",
                "= if (hadOuter) (0, scopedDepth - 1, savedDraining, savedBudget, savedDone)",
                "rcDropQueueScopeExit",
            ),
            (
                "scope_exit_zeroes_budget",
                "= if (hadOuter) (savedLen, scopedDepth - 1, savedDraining, savedBudget, savedDone)\n    else (0, scopedDepth, savedDraining, savedBudget, savedDone)",
                "= if (hadOuter) (savedLen, scopedDepth - 1, savedDraining, 0, savedDone)\n    else (0, scopedDepth, savedDraining, 0, savedDone)",
                "rcDropQueueScopeExit",
            ),
            (
                "drain_step_done_with_deferred",
                "    else if (hasDeferred) RdaFlushDeferred",
                "    else if (false && hasDeferred) RdaFlushDeferred",
                "rcRegionDrainStep",
            ),
            (
                "exit_mode_ignores_pending_release",
                "= if (isRelease || (finalFlags & 2) != 0) RtmReleaseAllSlabs else RtmKeepOneSlab",
                "= if (isRelease) RtmReleaseAllSlabs else RtmKeepOneSlab",
                "rcRegionTeardownExitMode",
            ),
            (
                "slab_split_drops_one",
                "    (keep, nSlabs - keep)",
                "    (keep, if (nSlabs > keep) nSlabs - keep - 1 else 0)",
                "rcRegionSlabReturnSplit",
            ),
        ]

        def _run_region_kernel_mut_batch(items: list[tuple[str, str, str, str]]) -> None:
            jobs = []
            for mname, old_s, new_s, fn_nm in items:
                assert rt_src.count(old_s) == 1, f"RcRegionV2 kernel mutant anchor count!=1 for {mname}"
                jobs.append({
                    "id": mname,
                    "file": str(rt_kernel_path),
                    "freestanding": True,
                    "no_project": True,
                    "no_cache": True,
                    "fn": [fn_nm],
                    "replacements": [{"path": str(rt_kernel_path), "old": old_s, "new": new_s}],
                })
            res = _run_verify_batch(sidra, z3_bin, jobs)
            for mname, _old_s, _new_s, fn_nm in items:
                ec, mj = res[mname]
                assert ec == 1, f"RcRegionV2 kernel mutant {mname} expected rc=1, got {ec}:\n{mj}"
                assert mj["ok"] is False and mj["failed"] >= 1 and mj["unknown"] == 0, (mname, mj)
                refuted = [
                    o for o in mj.get("obligations", [])
                    if (o.get("fn") == fn_nm or str(o.get("fn", "")).endswith(f".{fn_nm}"))
                    and o.get("verdict") == "refuted"
                    and o.get("reason") == "counterexample_found"
                ]
                assert refuted, f"RcRegionV2 kernel mutant {mname} missing refuted counterexample for {fn_nm}: {mj}"

        pool.submit(_run_region_kernel_mut_batch, kernel_mutants, name="d1_rc_region_v2:kmuts", weight=2)

        proto_base = proto_path.read_text(encoding="utf-8")
        proto_mutants = [
            (
                "fast_reset_leaks_foreign",
                "    requires rcRegionResetPlan(\n        s.slabCount,\n        s.largeCount > 0,\n        s.foreignTracked > 0,\n        s.dtorCount > 0,\n        (s.flags & 1) != 0\n    ) == RraFastCursorRewind\n= RcRegionV2ProtoState {\n    ..s,\n    usedWords: 0,\n    iterResetClean: true,",
                "    requires rcRegionResetPlan(\n        s.slabCount,\n        s.largeCount > 0,\n        false,\n        s.dtorCount > 0,\n        (s.flags & 1) != 0\n    ) == RraFastCursorRewind\n= RcRegionV2ProtoState {\n    ..s,\n    usedWords: 0,\n    foreignTracked: 0,\n    iterResetClean: true,",
                "resetFast",
            ),
            (
                "finish_skips_dtor_check",
                "    requires rcRegionDrainStep(s.dtorCount > 0, s.foreignTracked > 0, s.localDeferredDrops > 0) == RdaDone",
                "    requires rcRegionDrainStep(false, s.foreignTracked > 0, s.localDeferredDrops > 0) == RdaDone",
                "finishTeardown",
            ),
            (
                "finish_skips_deferred_check",
                "    requires rcRegionDrainStep(s.dtorCount > 0, s.foreignTracked > 0, s.localDeferredDrops > 0) == RdaDone",
                "    requires rcRegionDrainStep(s.dtorCount > 0, s.foreignTracked > 0, false) == RdaDone",
                "finishTeardown",
            ),
            (
                "finish_ignores_release_upgrade",
                "    match rcRegionTeardownExitMode(false, s.flags) {",
                "    match rcRegionTeardownExitMode(false, 0) {",
                "finishTeardown",
            ),
            (
                "direct_leaf_charges_outer_budget",
                "    foreignTracked: s.foreignTracked - 1,\n    foreignLiveHeap: s.foreignLiveHeap - 1,\n    trackChunkLen: if (s.dtorCount == 0 && s.foreignTracked == 1) 0 else s.trackChunkLen,",
                "    foreignTracked: s.foreignTracked - 1,\n    foreignLiveHeap: s.foreignLiveHeap - 1,\n    outerBudget: if (s.outerBudget > 0) s.outerBudget - 1 else 0,\n    outerNodesDone: s.outerNodesDone + 1,\n    trackChunkLen: if (s.dtorCount == 0 && s.foreignTracked == 1) 0 else s.trackChunkLen,",
                "drainForeignDirectLeaf",
            ),
            (
                "flush_consumes_outer_queue",
                "        localDeferredDrops: s.localDeferredDrops - 1,\n        foreignLiveHeap: s.foreignLiveHeap - 1,",
                "        localDeferredDrops: s.localDeferredDrops - 1,\n        foreignLiveHeap: s.foreignLiveHeap - 1,\n        stashedOuterDrops: if (s.stashedOuterDrops > 0) s.stashedOuterDrops - 1 else 0,",
                "flushDeferredRegistersDtor",
            ),
            (
                "finish_loses_outer_queue",
                "                outerDeferredDrops: restoredOuter,\n                stashedOuterDrops: 0,\n                scopedDepth: nextDepth,\n                outerBudget: restoredBudget,\n                outerNodesDone: restoredDone,\n                flags: 0,\n                releaseRequested: false,",
                "                outerDeferredDrops: 0,\n                stashedOuterDrops: 0,\n                scopedDepth: nextDepth,\n                outerBudget: restoredBudget,\n                outerNodesDone: restoredDone,\n                flags: 0,\n                releaseRequested: false,",
                "finishTeardown",
            ),
            (
                "finish_zeroes_outer_budget",
                "                outerDeferredDrops: restoredOuter,\n                stashedOuterDrops: 0,\n                scopedDepth: nextDepth,\n                outerBudget: restoredBudget,\n                outerNodesDone: restoredDone,\n                flags: 0,\n                releaseRequested: false,",
                "                outerDeferredDrops: restoredOuter,\n                stashedOuterDrops: 0,\n                scopedDepth: nextDepth,\n                outerBudget: 0,\n                outerNodesDone: restoredDone,\n                flags: 0,\n                releaseRequested: false,",
                "finishTeardown",
            ),
            (
                "reentrant_reset_rewinds_cursor",
                "    RraDeferReentry -> s,",
                "    RraDeferReentry -> RcRegionV2ProtoState { ..s, usedWords: 0 },",
                "reentrantResetDuringDrain",
            ),
            (
                "release_loses_slab",
                "                active: false,\n                usedWords: 0,\n                slabCount: 0,\n                tlsSlabs: s.tlsSlabs + keepTls,\n                globalSlabs: s.globalSlabs + spillGlobal,",
                "                active: false,\n                usedWords: 0,\n                slabCount: 0,\n                tlsSlabs: s.tlsSlabs + keepTls,\n                globalSlabs: s.globalSlabs,",
                "finishTeardown",
            ),
        ]

        def _run_region_proto_mut_batch(items: list[tuple[str, str, str, str]]) -> None:
            jobs = []
            for mname, old_s, new_s, expected_action in items:
                assert proto_base.count(old_s) == 1, f"RcRegionV2 protocol mutant anchor count!=1 for {mname}"
                jobs.append({
                    "id": mname,
                    "file": str(proto_path),
                    "no_project": True,
                    "no_cache": True,
                    "src_root": str(repo_root),
                    "protocol": True,
                    "induction": True,
                    "no_vacuity": True,
                    "fn": [expected_action],
                    "replacements": [{"path": str(proto_path), "old": old_s, "new": new_s}],
                })
            res = _run_verify_batch(sidra, z3_bin, jobs)
            for mname, _old_s, _new_s, expected_action in items:
                ec, pj = res[mname]
                assert ec == 1, f"RcRegionV2 protocol mutant {mname} expected rc=1, got {ec}:\n{pj}"
                assert pj["ok"] is False and pj["failed"] >= 1 and pj["unknown"] == 0, (mname, pj)
                ob0 = pj["obligations"][0]
                assert ob0.get("verdict") == "refuted" and ob0.get("reason") == "inductive_step_failed", (mname, pj)
                assert pj.get("failed_action") == expected_action, (mname, expected_action, pj)

        for idx, chunk in enumerate(_chunk_list(proto_mutants, 5), start=1):
            pool.submit(_run_region_proto_mut_batch, chunk, name=f"d1_rc_region_v2:pmut_{idx}", weight=9)


def _submit_d1_rc_scope_demote(
    pool: _TaskScheduler, sidra: str, repo_root: Path, z3_bin: str, run_mutants: bool = True
) -> None:
    rc_kernel_path = repo_root / "src" / "core" / "rc" / "kernel.sdr"
    assert rc_kernel_path.exists(), f"Missing {rc_kernel_path}"
    sd_proto_path = repo_root / "verify" / "rc_scope_demote_protocol.sdr"
    assert sd_proto_path.exists(), f"Missing {sd_proto_path}"
    pf_proto_path = repo_root / "verify" / "rc_prog_flags_protocol.sdr"
    assert pf_proto_path.exists(), f"Missing {pf_proto_path}"
    sd_fns = [
        "rcProgFlagsInit",
        "rcProgFlagsStep",
        "rcProgFlagsCanStop",
        "rcIncMergeCachedFlags",
        "rcCallResultPropagatesBorrowDeps",
        "rcStackClosureEscapesCaptureScope",
        "rcScopeChildDepths",
        "rcStackDemoteEdgeAction",
        "rcFnHasStackAfterDemote",
        "rcStackClsClosureBindingIsRc",
        "rcCaptureEffectiveRc",
        "rcSharedClosureReclassify",
        "rcLetBorrowSafeAcrossRec",
        "rcLetSuffixHasRecTailStep",
        "rcTailRecParamSlotPlan",
        "rcTypeGraphCanCache",
        "rcTypeGraphClassifyNode",
        "rcTypeGraphMergeChild",
        "rcTypeIsUnownedPtr",
        "rcTailRecForeignPtrBackedgeSafe",
        "rcPostPerceusClassifyLeaf",
        "rcPostPerceusSeqNeedsPred",
        "rcPostPerceusSeqStep",
        "rcPostPerceusIfMerge",
        "rcPostPerceusLetNeedsVal",
        "rcPostPerceusLetStep",
        "rcPostPerceusBranchMerge",
        "rcTailRecO2ShouldLower",
        "rcDeferredTailRecReusePrecomputed",
        "rcDeferredTailRecDepEdgeStep",
        "rcDeferredCalleeSummaryChanged",
        "rcOwnedParamSummaryStep",
        "rcLocalLeafRefreshPlan",
        "rcLocalLeafCyclicUpdate",
        "rcUseNeedsLiveAfter",
        "rcJoinEntryArgPinsOuter",
        "rcSubstFreeVarName",
        "rcScopedConcatResultPlan",
    ]

    def _run_sd_kernels() -> None:
        fn_args: list[str] = []
        for fn_nm in sd_fns:
            fn_args.extend(["--fn", fn_nm])
        r_sd = run([
            sidra, "verify", "--no-project", "--no-cache",
            "--src-root", str(repo_root / "src"),
            *fn_args,
            "--json", "--solver", z3_bin, str(rc_kernel_path),
        ])
        assert r_sd.returncode == 0, f"D1 rc scope_demote kernels verify failed:\n{r_sd.stdout}\n{r_sd.stderr}"
        sd_json = json.loads(r_sd.stdout)
        assert sd_json["ok"] is True and sd_json["failed"] == 0 and sd_json["unknown"] == 0, sd_json
        assert sd_json["functions"] == len(sd_fns) and sd_json["proved"] >= len(sd_fns), sd_json
        _safe_print(f"PASS [d1_rc_scope_demote]: {len(sd_fns)} kernels proved")

    def _run_sd_proto_both() -> None:
        res = _run_verify_batch(
            sidra,
            z3_bin,
            [
                {
                    "id": "no_vac",
                    "file": str(sd_proto_path),
                    "timeout": 60000,
                    "no_project": True,
                    "no_cache": True,
                    "src_root": str(repo_root),
                    "protocol": True,
                    "induction": True,
                    "no_vacuity": True,
                },
                {
                    "id": "vac",
                    "file": str(sd_proto_path),
                    "timeout": 60000,
                    "no_project": True,
                    "no_cache": True,
                    "src_root": str(repo_root),
                    "protocol": True,
                    "induction": True,
                },
            ],
        )
        for jid, expect_vac in (("no_vac", False), ("vac", True)):
            ec, sdp_json = res[jid]
            assert ec == 0, f"D1 rc_scope_demote_protocol verify failed ({jid}):\n{sdp_json}"
            assert sdp_json["ok"] is True and sdp_json["failed"] == 0 and sdp_json["unknown"] == 0, sdp_json
            assert sdp_json["obligations"][0]["reason"] == "protocol_proved_inductive", sdp_json
            assert sdp_json["vacuity_checked"] is expect_vac and sdp_json["vacuous_actions"] == [], sdp_json

    def _run_pf_proto_both() -> None:
        jobs: list[dict] = [
            {
                "id": "no_vac",
                "file": str(pf_proto_path),
                "timeout": 60000,
                "no_project": True,
                "no_cache": True,
                "src_root": str(repo_root),
                "protocol": True,
                "induction": True,
                "no_vacuity": True,
            },
            {
                "id": "vac",
                "file": str(pf_proto_path),
                "timeout": 60000,
                "no_project": True,
                "no_cache": True,
                "src_root": str(repo_root),
                "protocol": True,
                "induction": True,
            },
        ]
        pf_proto_mutants = [
            (
                "proto_stop_drops_l3",
                "        stopped: rcProgFlagsCanStop(nextSt),",
                "        stopped: nextSt.rpfHasExportsOrCbs && nextSt.rpfHasConc && nextSt.rpfHasGcPin,",
            ),
            (
                "proto_init_stop_drops_l3",
                "        stopped: rcProgFlagsCanStop(st0),",
                "        stopped: st0.rpfHasExportsOrCbs && st0.rpfHasConc && st0.rpfHasGcPin,",
            ),
        ]
        if run_mutants:
            pf_base = pf_proto_path.read_text(encoding="utf-8")
            for mname, old_s, new_s in pf_proto_mutants:
                assert pf_base.count(old_s) == 1, f"rc_prog_flags proto mutant anchor count!=1 for {mname}"
                jobs.append({
                    "id": f"pm:{mname}",
                    "file": str(pf_proto_path),
                    "no_project": True,
                    "no_cache": True,
                    "src_root": str(repo_root),
                    "protocol": True,
                    "induction": True,
                    "no_vacuity": True,
                    **_proto_priority_fn_field(pf_base, old_s),
                    "replacements": [{"path": str(pf_proto_path), "old": old_s, "new": new_s}],
                })
        res = _run_verify_batch(sidra, z3_bin, jobs)
        for jid, expect_vac in (("no_vac", False), ("vac", True)):
            ec, pfp_json = res[jid]
            assert ec == 0, f"D1 rc_prog_flags_protocol verify failed ({jid}):\n{pfp_json}"
            assert pfp_json["ok"] is True and pfp_json["failed"] == 0 and pfp_json["unknown"] == 0, pfp_json
            assert pfp_json["obligations"][0]["reason"] == "protocol_proved_inductive", pfp_json
            assert pfp_json["vacuity_checked"] is expect_vac and pfp_json["vacuous_actions"] == [], pfp_json
        if run_mutants:
            for mname, _old_s, _new_s in pf_proto_mutants:
                ec, dm = res[f"pm:{mname}"]
                assert ec == 1, f"rc_prog_flags proto mutant {mname} unexpectedly passed:\n{dm}"
                assert dm["ok"] is False and dm["obligations"][0]["reason"] in (
                    "inductive_step_failed", "protocol_invariant_violated", "protocol_inductive_invariant",
                ), (mname, dm)

    pool.submit(_run_sd_kernels, name="d1_rc_scope_demote:kernels", weight=10)
    pool.submit(_run_sd_proto_both, name="d1_rc_scope_demote:proto", weight=10)
    pool.submit(_run_pf_proto_both, name="d1_rc_prog_flags:proto_and_muts", weight=8)

    # Negative kernel mutants covering depth allocation (incl. P2-1 branch depth),
    # transitive origin demotion, shared-user reclassification (R2 P1-1), metadata sync,
    # and call-result borrow propagation.
    sd_kernel_mutants = [
        (
            "scoped_concat_entry_drop_on_hoisted_alias",
            "    (ScpTransferTempOwner, false, true, true)",
            "    (ScpTransferTempOwner, true, false, false)",
            "rcScopedConcatResultPlan",
        ),
        (
            "scoped_concat_transfer_without_pin",
            "    (ScpTransferTempOwner, false, true, true)",
            "    (ScpTransferTempOwner, false, true, false)",
            "rcScopedConcatResultPlan",
        ),
        (
            "prog_flags_stop_drops_l3",
            "= st.rpfHasExportsOrCbs && st.rpfHasConc && st.rpfHasGcPin && st.rpfHasL3Eff",
            "= st.rpfHasExportsOrCbs && st.rpfHasConc && st.rpfHasGcPin",
            "rcProgFlagsCanStop",
        ),
        (
            "prog_flags_step_drops_cb_implies_conc",
            "    rpfHasConc: st.rpfHasConc || seenCFnPtr || seenConc,",
            "    rpfHasConc: st.rpfHasConc || seenConc,",
            "rcProgFlagsStep",
        ),
        (
            "prog_flags_init_drops_cexport_conc",
            "        rpfHasConc: initConc || exp,",
            "        rpfHasConc: initConc,",
            "rcProgFlagsInit",
        ),
        (
            "inc_merge_flags_clobbers_exports_with_cached_conc",
            "        rpfHasExportsOrCbs: dirty.rpfHasExportsOrCbs,",
            "        rpfHasExportsOrCbs: cachedHasConc || dirty.rpfHasExportsOrCbs,",
            "rcIncMergeCachedFlags",
        ),
        (
            "let_borrow_rec_ignore_body_rec",
            "= !(ownerIsOwnedLocal && ownerDeadAfterLet && bodyHasRecTail)",
            "= !(ownerIsOwnedLocal && ownerDeadAfterLet && false)",
            "rcLetBorrowSafeAcrossRec",
        ),
        (
            "let_suffix_rec_ignore_rhs",
            "= suffixHasRecTail || (fnIsCyclic && rhsHasCyclicCall)",
            "= suffixHasRecTail || (fnIsCyclic && false)",
            "rcLetSuffixHasRecTailStep",
        ),
        (
            "let_suffix_rec_drop_existing",
            "= suffixHasRecTail || (fnIsCyclic && rhsHasCyclicCall)",
            "= false || (fnIsCyclic && rhsHasCyclicCall)",
            "rcLetSuffixHasRecTailStep",
        ),
        (
            "tailrec_slot_plan_both_entries_use_first",
            "= (isWildcard || seenBefore, slotIdx, needsPhi && !isWildcard && !seenBefore)",
            "= (isWildcard || seenBefore, 0, needsPhi && !isWildcard && !seenBefore)",
            "rcTailRecParamSlotPlan",
        ),
        (
            "tailrec_slot_plan_body_reads_last_dup",
            "= (isWildcard || seenBefore, slotIdx, needsPhi && !isWildcard && !seenBefore)",
            "= (isWildcard || seenBefore, slotIdx, needsPhi && !isWildcard)",
            "rcTailRecParamSlotPlan",
        ),
        (
            "tailrec_slot_plan_skip_dup_outer_rename",
            "= (isWildcard || seenBefore, slotIdx, needsPhi && !isWildcard && !seenBefore)",
            "= (isWildcard, slotIdx, needsPhi && !isWildcard && !seenBefore)",
            "rcTailRecParamSlotPlan",
        ),
        (
            "type_graph_cache_provisional_false",
            "= found || lowDepth >= myDepth",
            "= true",
            "rcTypeGraphCanCache",
        ),
        (
            "type_graph_drop_positive_cache",
            "= found || lowDepth >= myDepth",
            "= lowDepth >= myDepth",
            "rcTypeGraphCanCache",
        ),
        (
            "type_graph_classify_anc_uses_inf",
            "  else if (isActive) TgReturn(false, ancDepth)",
            "  else if (isActive) TgReturn(false, 9223372036854775807)",
            "rcTypeGraphClassifyNode",
        ),
        (
            "type_graph_classify_prov_uses_inf",
            "  else if (isProv) TgReturn(false, 0)",
            "  else if (isProv) TgReturn(false, 9223372036854775807)",
            "rcTypeGraphClassifyNode",
        ),
        (
            "type_graph_merge_ignores_child_low",
            "  else (false, if (childLow < accLow) childLow else accLow)",
            "  else (false, accLow)",
            "rcTypeGraphMergeChild",
        ),
        (
            "type_is_unowned_ptr_ignores_fp",
            "= hasPtr && !hasForeignPtr",
            "= hasPtr",
            "rcTypeIsUnownedPtr",
        ),
        (
            "tailrec_fp_backedge_safe_ignores_unowned_ptr",
            "= !hasUnownedPtr && !hasNonSelfCallOrClosure",
            "= true && !hasNonSelfCallOrClosure",
            "rcTailRecForeignPtrBackedgeSafe",
        ),
        (
            "tailrec_fp_backedge_safe_ignores_non_self_call",
            "= !hasUnownedPtr && !hasNonSelfCallOrClosure",
            "= !hasUnownedPtr && true",
            "rcTailRecForeignPtrBackedgeSafe",
        ),
        (
            "post_perceus_classify_rc_drop_as_noop",
            "    PplRcDrop -> PpsState(PpcDrop, false, false, false, false),",
            "    PplRcDrop -> PpsState(PpcNoop, false, false, false, false),",
            "rcPostPerceusClassifyLeaf",
        ),
        (
            "post_perceus_classify_free_tok_as_noop",
            "    PplFreeTok -> PpsState(PpcDrop, false, false, false, false),",
            "    PplFreeTok -> PpsState(PpcNoop, false, false, false, false),",
            "rcPostPerceusClassifyLeaf",
        ),
        (
            "post_perceus_classify_unit_as_drop",
            "    PplUnitLit -> PpsState(PpcNoop, false, false, false, false),",
            "    PplUnitLit -> PpsState(PpcDrop, false, false, false, false),",
            "rcPostPerceusClassifyLeaf",
        ),
        (
            "post_perceus_seq_needs_pred_ignores_drop",
            "    PpsState(xc, xRet, _, _, _) -> xc != PpcCompute || xRet,",
            "    PpsState(xc, xRet, _, _, _) -> xc == PpcNoop || xRet,",
            "rcPostPerceusSeqNeedsPred",
        ),
        (
            "post_perceus_seq_step_ignores_trailing_drop",
            "            PpsState(oc, false, false, sTail, sPost || (sTail && xc == PpcDrop))",
            "            PpsState(oc, false, false, sTail, sPost || false)",
            "rcPostPerceusSeqStep",
        ),
        (
            "post_perceus_seq_step_leaks_tail_past_compute",
            "            PpsState(PpcCompute, false, false, xTail, xPost)",
            "            PpsState(PpcCompute, false, false, sTail || xTail, xPost)",
            "rcPostPerceusSeqStep",
        ),
        (
            "post_perceus_if_merge_drops_cleanup_drop",
            "            else if (tc == PpcDrop || ec == PpcDrop) PpcDrop",
            "            else if (tc == PpcDrop && ec == PpcDrop) PpcDrop",
            "rcPostPerceusIfMerge",
        ),
        (
            "post_perceus_let_needs_val_ignores_ensures",
            "    PpsState(_, bRet, _, _, _) -> (matchesBinderRet && bRet) || isEnsuresBinder,",
            "    PpsState(_, bRet, _, _, _) -> (matchesBinderRet && bRet),",
            "rcPostPerceusLetNeedsVal",
        ),
        (
            "post_perceus_let_step_ignores_ret_drop",
            "            PpsState(PpcCompute, false, false, vTail, vPost || (vTail && bRetDrop))",
            "            PpsState(PpcCompute, false, false, vTail, vPost || false)",
            "rcPostPerceusLetStep",
        ),
        (
            "post_perceus_let_step_inverts_tail",
            "            PpsState(PpcCompute, false, false, vTail, vPost || (vTail && bRetDrop))",
            "            PpsState(PpcCompute, false, false, vTail, vPost || (!vTail && bRetDrop))",
            "rcPostPerceusLetStep",
        ),
        (
            "post_perceus_branch_merge_drops_b_post",
            "        PpsState(PpcCompute, false, false, aTail || bTail, aPost || bPost),",
            "        PpsState(PpcCompute, false, false, aTail || bTail, aPost),",
            "rcPostPerceusBranchMerge",
        ),
        (
            "tailrec_o2_ignore_post_call_rc_drop",
            "= (hasPostCallRcDrop && foreignPtrBackedgeSafe)\n    || (hasContainerParam && hasIndexedAccess && !hasShortCircuitSelfCall && !hasLocalArrayAlloc)",
            "= (false && foreignPtrBackedgeSafe)\n    || (hasContainerParam && hasIndexedAccess && !hasShortCircuitSelfCall && !hasLocalArrayAlloc)",
            "rcTailRecO2ShouldLower",
        ),
        (
            "tailrec_o2_ignore_fp_backedge_safe",
            "= (hasPostCallRcDrop && foreignPtrBackedgeSafe)\n    || (hasContainerParam && hasIndexedAccess && !hasShortCircuitSelfCall && !hasLocalArrayAlloc)",
            "= (hasPostCallRcDrop && true)\n    || (hasContainerParam && hasIndexedAccess && !hasShortCircuitSelfCall && !hasLocalArrayAlloc)",
            "rcTailRecO2ShouldLower",
        ),
        (
            "tailrec_o2_drop_shortcircuit_guard",
            "= (hasPostCallRcDrop && foreignPtrBackedgeSafe)\n    || (hasContainerParam && hasIndexedAccess && !hasShortCircuitSelfCall && !hasLocalArrayAlloc)",
            "= (hasPostCallRcDrop && foreignPtrBackedgeSafe)\n    || (hasContainerParam && hasIndexedAccess && true && !hasLocalArrayAlloc)",
            "rcTailRecO2ShouldLower",
        ),
        (
            "deferred_reuse_always_discard",
            "= hasPrecomputed && !fnLowered && !ownSummaryChanged && !calleeSummaryChanged",
            "= false",
            "rcDeferredTailRecReusePrecomputed",
        ),
        (
            "deferred_reuse_ignore_fn_lowered",
            "= hasPrecomputed && !fnLowered && !ownSummaryChanged && !calleeSummaryChanged",
            "= hasPrecomputed && true && !ownSummaryChanged && !calleeSummaryChanged",
            "rcDeferredTailRecReusePrecomputed",
        ),
        (
            "deferred_reuse_ignore_own_changed",
            "= hasPrecomputed && !fnLowered && !ownSummaryChanged && !calleeSummaryChanged",
            "= hasPrecomputed && !fnLowered && true && !calleeSummaryChanged",
            "rcDeferredTailRecReusePrecomputed",
        ),
        (
            "deferred_reuse_ignore_callee_changed",
            "= hasPrecomputed && !fnLowered && !ownSummaryChanged && !calleeSummaryChanged",
            "= hasPrecomputed && !fnLowered && !ownSummaryChanged && true",
            "rcDeferredTailRecReusePrecomputed",
        ),
        (
            "deferred_dep_edge_ignores_direct_call",
            "= accDirty || ((edgeKind == DdeDirectCall || edgeKind == DdeClosureEntry) && targetInChanged)",
            "= accDirty || ((false || edgeKind == DdeClosureEntry) && targetInChanged)",
            "rcDeferredTailRecDepEdgeStep",
        ),
        (
            "deferred_dep_edge_ignores_closure_entry",
            "= accDirty || ((edgeKind == DdeDirectCall || edgeKind == DdeClosureEntry) && targetInChanged)",
            "= accDirty || ((edgeKind == DdeDirectCall || false) && targetInChanged)",
            "rcDeferredTailRecDepEdgeStep",
        ),
        (
            "deferred_callee_summary_ignores_cyclic",
            "= paramModesChanged || writesRcCellChanged || cyclicChanged || closureEntryChanged || regionCalleeChanged",
            "= paramModesChanged || writesRcCellChanged || false || closureEntryChanged || regionCalleeChanged",
            "rcDeferredCalleeSummaryChanged",
        ),
        (
            "deferred_callee_summary_ignores_param_modes",
            "= paramModesChanged || writesRcCellChanged || cyclicChanged || closureEntryChanged || regionCalleeChanged",
            "= false || writesRcCellChanged || cyclicChanged || closureEntryChanged || regionCalleeChanged",
            "rcDeferredCalleeSummaryChanged",
        ),
        (
            "owned_param_summary_ignores_owned",
            "= accHasOwned || slotMode == BmOwned",
            "= accHasOwned",
            "rcOwnedParamSummaryStep",
        ),
        (
            "owned_param_summary_marks_borrowed_owned",
            "= accHasOwned || slotMode == BmOwned",
            "= accHasOwned || slotMode != BmNone",
            "rcOwnedParamSummaryStep",
        ),
        (
            "local_leaf_refresh_keeps_cyclic",
            "    (canLocal, !canLocal)",
            "    (canLocal, true)",
            "rcLocalLeafRefreshPlan",
        ),
        (
            "local_leaf_refresh_ignores_self_call",
            "    let canLocal = accCanUseLocal && fnPresent && !hasRemainingSelfCall && paramModesEqual;",
            "    let canLocal = accCanUseLocal && fnPresent && true && paramModesEqual;",
            "rcLocalLeafRefreshPlan",
        ),
        (
            "local_leaf_refresh_ignores_modes_eq",
            "    let canLocal = accCanUseLocal && fnPresent && !hasRemainingSelfCall && paramModesEqual;",
            "    let canLocal = accCanUseLocal && fnPresent && !hasRemainingSelfCall && true;",
            "rcLocalLeafRefreshPlan",
        ),
        (
            "local_leaf_cyclic_update_skips_remove",
            "    if (!keepInCyclicSet) {\n        let _ = mapRemove(cyclicMap, fnm);\n        ()\n    }",
            "    ()",
            "rcLocalLeafCyclicUpdate",
        ),
        (
            "local_leaf_cyclic_update_removes_when_kept",
            "    if (!keepInCyclicSet) {\n        let _ = mapRemove(cyclicMap, fnm);\n        ()\n    }",
            "    let _ = mapRemove(cyclicMap, fnm);\n    ()",
            "rcLocalLeafCyclicUpdate",
        ),
        (
            "local_leaf_cyclic_update_swaps_other_key",
            "    if (!keepInCyclicSet) {\n        let _ = mapRemove(cyclicMap, fnm);\n        ()\n    }",
            "    if (!keepInCyclicSet) {\n        let _ = mapRemove(cyclicMap, fnm);\n        if (fnm != \"next\" && mapContains(cyclicMap, \"other\") && !mapContains(cyclicMap, \"next\")) {\n            let _ = mapRemove(cyclicMap, \"other\");\n            mapInsert(cyclicMap, \"next\", true)\n        };\n        ()\n    }",
            "rcLocalLeafCyclicUpdate",
        ),
        (
            "use_needs_live_after_always_false",
            "= vriMode != RcNone && bindingOwned && wantOwned && !aliasedWithBorrowedArg",
            "= false",
            "rcUseNeedsLiveAfter",
        ),
        (
            "use_needs_live_after_ignores_owned",
            "= vriMode != RcNone && bindingOwned && wantOwned && !aliasedWithBorrowedArg",
            "= vriMode != RcNone && true && wantOwned && !aliasedWithBorrowedArg",
            "rcUseNeedsLiveAfter",
        ),
        (
            "join_entry_arg_pins_outer_borrowed_only",
            "= bm != BmOwned",
            "= bm == BmBorrowed",
            "rcJoinEntryArgPinsOuter",
        ),
        (
            "join_entry_arg_pins_outer_always_false",
            "= bm != BmOwned",
            "= false",
            "rcJoinEntryArgPinsOuter",
        ),
        (
            "subst_free_var_ignores_shadowed",
            "= if (isShadowed) origName\n  else match mapped {",
            "= if (false) origName\n  else match mapped {",
            "rcSubstFreeVarName",
        ),
        (
            "subst_free_var_ignores_mapping",
            "= if (isShadowed) origName\n  else match mapped {\n      Some(newName) -> newName,\n      None -> origName,\n  }",
            "= origName",
            "rcSubstFreeVarName",
        ),
        (
            "eb_depth_eq_join",
            "    SckJoinEntry -> (curDepth + 1, retDepth),",
            "    SckJoinEntry -> (curDepth, retDepth),",
            "rcScopeChildDepths",
        ),
        (
            "jump_arg_ret_cur",
            "    SckJumpArg -> (curDepth + 1, joinTargetDepth),",
            "    SckJumpArg -> (curDepth + 1, curDepth),",
            "rcScopeChildDepths",
        ),
        (
            "if_branch_ret_plus_1",
            "    SckIfBranch -> (curDepth + 1, retDepth),",
            "    SckIfBranch -> (retDepth + 1, retDepth),",
            "rcScopeChildDepths",
        ),
        (
            "match_body_ret_plus_1",
            "    SckMatchBody -> (curDepth + 1, retDepth),",
            "    SckMatchBody -> (retDepth + 1, retDepth),",
            "rcScopeChildDepths",
        ),
        (
            "demote_no_stack_adt",
            "= (srcDemoted && !dstAlreadyVisited, srcDemoted && dstIsStackVar)",
            "= (srcDemoted && !dstAlreadyVisited, false)",
            "rcStackDemoteEdgeAction",
        ),
        (
            "demote_stop_at_nonstack",
            "= (srcDemoted && !dstAlreadyVisited, srcDemoted && dstIsStackVar)",
            "= (srcDemoted && !dstAlreadyVisited && dstIsStackVar, srcDemoted && dstIsStackVar)",
            "rcStackDemoteEdgeAction",
        ),
        (
            "has_stack_stale_true",
            "= remainingStackVars > 0",
            "= true",
            "rcFnHasStackAfterDemote",
        ),
        (
            "scalar_cls_always_rc",
            "= !isStackCls || hasRcCapture",
            "= true",
            "rcStackClsClosureBindingIsRc",
        ),
        (
            "cap_eff_rc_ignores_demote",
            "= baseIsRc || captureDemotedToHeap",
            "= baseIsRc",
            "rcCaptureEffectiveRc",
        ),
        (
            "shared_reclassify_ignores_heap_promo",
            "        rcCaptureEffectiveRc(capBaseRc, capDemotedToHeap),",
            "        rcCaptureEffectiveRc(capBaseRc, false),",
            "rcSharedClosureReclassify",
        ),
        (
            "call_ret_only_local",
            "= isLocalShellCtor || resRcMode != RcNone",
            "= isLocalShellCtor",
            "rcCallResultPropagatesBorrowDeps",
        ),
        (
            "scope_outlive_ge",
            "= isStackClosure && hasRcCapture && maxCaptureDepth > minEscapeDepth",
            "= isStackClosure && hasRcCapture && maxCaptureDepth >= minEscapeDepth",
            "rcStackClosureEscapesCaptureScope",
        ),
    ]
    # Negative real-kernel protocol mutants
    sd_proto_mutants = [
        (
            "proto_eb_depth_eq_join",
            "    let (ebDepth, ebRet) = rcScopeChildDepths(SckJoinEntry, s.curDepth, s.retDepth, joinTarget);",
            "    let (ebDepth, ebRet) = (s.curDepth, s.retDepth);",
        ),
        (
            "proto_branch_depth_ret_plus_1",
            "    let (nextD, nextR) = rcScopeChildDepths(kind, s.curDepth, s.retDepth, s.curDepth);",
            "    let (nextD, nextR) = (s.retDepth + 1, s.retDepth);",
        ),
        (
            "proto_skip_adt_demote",
            "    let (_, remAdt) = rcStackDemoteEdgeAction(s.patAVisited, !s.adtBStack, s.adtBStack);",
            "    let (_, remAdt) = (false, false);",
        ),
        (
            "proto_skip_pat_traverse",
            "    let (enqPat, remPat) = rcStackDemoteEdgeAction(true, s.patAVisited, false);",
            "    let (enqPat, remPat) = (false, false);",
        ),
        (
            "proto_skip_shared_clsB_reclassify",
            "    requires !rcSharedClosureReclassify(\n        s.clsBStack, !s.clsBStack, false, !s.innerStack, s.innerDepth, s.retDepth\n    )",
            "    requires true",
        ),
        (
            "proto_stale_fn_has_stack",
            "        clsAQueued: s.clsAQueued,\n        patAQueued: s.patAQueued,\n        remainingStackVars: nextRem,\n        fnHasStackFlag: rcFnHasStackAfterDemote(nextRem),\n        converged: false,\n    }\n}\n\n// 7. Converge ONLY",
            "        clsAQueued: s.clsAQueued,\n        patAQueued: s.patAQueued,\n        remainingStackVars: nextRem,\n        fnHasStackFlag: true,\n        converged: false,\n    }\n}\n\n// 7. Converge ONLY",
        ),
    ]
    if run_mutants:
        k_base = rc_kernel_path.read_text(encoding="utf-8")
        p_base = sd_proto_path.read_text(encoding="utf-8")

        def _run_sd_k_mut_batch(items: list[tuple[str, str, str, str]]) -> None:
            jobs = []
            for mname, old_s, new_s, target_fn in items:
                assert k_base.count(old_s) == 1, f"rc_scope_demote kernel mutant anchor count!=1 for {mname}"
                jobs.append({
                    "id": mname,
                    "file": str(rc_kernel_path),
                    "no_project": True,
                    "no_cache": True,
                    "src_root": str(repo_root / "src"),
                    "fn": [target_fn],
                    "replacements": [{"path": str(rc_kernel_path), "old": old_s, "new": new_s}],
                })
            res = _run_verify_batch(sidra, z3_bin, jobs)
            for mname, _old_s, _new_s, _target_fn in items:
                ec, dm = res[mname]
                assert ec == 1, f"rc_scope_demote kernel mutant {mname} unexpectedly passed:\n{dm}"
                assert dm["ok"] is False and dm["failed"] >= 1, (mname, dm)

        def _run_sd_p_mut_batch(items: list[tuple[str, str, str]]) -> None:
            jobs = [
                {
                    "id": mname,
                    "file": str(sd_proto_path),
                    "no_project": True,
                    "no_cache": True,
                    "src_root": str(repo_root),
                    "protocol": True,
                    "induction": True,
                    "no_vacuity": True,
                    **_proto_priority_fn_field(p_base, old_s),
                    **_make_batch_mutation(sd_proto_path, p_base, old_s, new_s, f"sd_pm:{mname}"),
                }
                for mname, old_s, new_s in items
            ]
            res = _run_verify_batch(sidra, z3_bin, jobs)
            for mname, _old_s, _new_s in items:
                ec, dm = res[mname]
                assert ec == 1, f"rc_scope_demote proto mutant {mname} unexpectedly passed:\n{dm}"
                assert dm["ok"] is False and dm["obligations"][0]["reason"] in (
                    "inductive_step_failed", "protocol_invariant_violated", "protocol_inductive_invariant",
                ), (mname, dm)

        for idx, chunk in enumerate(_chunk_list(sd_kernel_mutants, 14), start=1):
            pool.submit(_run_sd_k_mut_batch, chunk, name=f"d1_rc_scope_demote:km_{idx}", weight=(28 if idx == 4 else 3))
        pool.submit(_run_sd_p_mut_batch, sd_proto_mutants, name="d1_rc_scope_demote:pm_all", weight=5)

    # Unbounded structural induction proof over the real post-Perceus production kernels
    # (covering unit literals, TmRcDrop, $rc_free_tok, nested blocks, conditionals, tail truncation,
    # and mkDropAfterExpr let-return wrappers) plus 2 structural mutants.
    post_perceus_adt_src = (
        "use core.rc.kernel.{\n"
        "    PostPerceusLeafKind, PplRcDrop, PplFreeTok, PplUnitLit, PplSelfTailCall, PplRetVar, PplCompute,\n"
        "    PostPerceusCleanup, PpcNoop, PpcDrop, PpcCompute,\n"
        "    PostPerceusSummary, PpsState,\n"
        "    rcPostPerceusClassifyLeaf, rcPostPerceusSeqStep, rcPostPerceusIfMerge, rcPostPerceusLetStep\n"
        "}\n"
        "data MiniTerm {\n"
        "    MtUnit,\n"
        "    MtDrop,\n"
        "    MtFreeTok,\n"
        "    MtCompute,\n"
        "    MtSeq(MiniTerm, MiniTerm),\n"
        "    MtIf(MiniTerm, MiniTerm),\n"
        "}\n"
        "data EvalRes {\n"
        "    ErVal(PostPerceusSummary, Bool, Bool),\n"
        "}\n"
        "def evalAndSpec(t: MiniTerm): EvalRes\n"
        "    ensures r -> match r {\n"
        "        ErVal(PpsState(cl, _, _, _, _), isCl, hasRel) ->\n"
        "            ((isCl && hasRel) ==> cl == PpcDrop)\n"
        "            && ((isCl && !hasRel) ==> cl == PpcNoop)\n"
        "            && (!isCl ==> cl == PpcCompute),\n"
        "    }\n"
        "= match t {\n"
        "    MtUnit -> ErVal(rcPostPerceusClassifyLeaf(PplUnitLit), true, false),\n"
        "    MtDrop -> ErVal(rcPostPerceusClassifyLeaf(PplRcDrop), true, true),\n"
        "    MtFreeTok -> ErVal(rcPostPerceusClassifyLeaf(PplFreeTok), true, true),\n"
        "    MtCompute -> ErVal(rcPostPerceusClassifyLeaf(PplCompute), false, false),\n"
        "    MtSeq(a, b) -> match (evalAndSpec(a), evalAndSpec(b)) {\n"
        "        (ErVal(sa, ca, ra), ErVal(sb, cb, rb)) -> ErVal(rcPostPerceusSeqStep(sa, sb), ca && cb, ra || rb),\n"
        "    },\n"
        "    MtIf(a, b) -> match (evalAndSpec(a), evalAndSpec(b)) {\n"
        "        (ErVal(sa, ca, ra), ErVal(sb, cb, rb)) -> ErVal(rcPostPerceusIfMerge(sa, sb), ca && cb, ra || rb),\n"
        "    },\n"
        "}\n"
        "def checkPostPerceusSound(c: MiniTerm): Bool\n"
        "    ensures r -> r\n"
        "= match evalAndSpec(c) {\n"
        "    ErVal(sc, isCl, hasRel) -> {\n"
        "        let selfSum = rcPostPerceusClassifyLeaf(PplSelfTailCall);\n"
        "        let compSum = rcPostPerceusClassifyLeaf(PplCompute);\n"
        "        let retSum = rcPostPerceusClassifyLeaf(PplRetVar);\n"
        "        let seqSelf = rcPostPerceusSeqStep(selfSum, sc);\n"
        "        let seqComp = rcPostPerceusSeqStep(selfSum, compSum);\n"
        "        let letWrap = rcPostPerceusLetStep(true, false, false, selfSum, rcPostPerceusSeqStep(sc, retSum));\n"
        "        let cleanOk = match sc {\n"
        "            PpsState(cl, _, _, _, _) ->\n"
        "                (!(isCl && hasRel) || cl == PpcDrop)\n"
        "                && (!(isCl && !hasRel) || cl == PpcNoop)\n"
        "                && (isCl || cl == PpcCompute),\n"
        "        };\n"
        "        let seqOk = match seqSelf {\n"
        "            PpsState(_, _, _, tail, post) ->\n"
        "                !isCl || (tail && post == hasRel),\n"
        "        };\n"
        "        let truncOk = match seqComp {\n"
        "            PpsState(_, _, _, tail, post) -> !tail && !post,\n"
        "        };\n"
        "        let letOk = match letWrap {\n"
        "            PpsState(_, _, _, tail, post) ->\n"
        "                !isCl || (tail && post == hasRel),\n"
        "        };\n"
        "        cleanOk && seqOk && truncOk && letOk\n"
        "    },\n"
        "}\n"
    )

    dup_param_rel_src = (
        "use core.rc.kernel.{rcTailRecParamNeedsLoopPhi, rcTailRecParamSlotPlan}\n"
        "def checkDupParamPair(i: Int, j: Int, tyI: Int, tyJ: Int, varI: Bool, varJ: Bool): Bool\n"
        "    requires i >= 0 && j > i\n"
        "    ensures r -> r\n"
        "= {\n"
        "    let phiI = rcTailRecParamNeedsLoopPhi(varI, false);\n"
        "    let phiJ = rcTailRecParamNeedsLoopPhi(varJ, false);\n"
        "    let (renI, entI, subI) = rcTailRecParamSlotPlan(i, false, false, phiI);\n"
        "    let (renJ, entJ, subJ) = rcTailRecParamSlotPlan(j, false, true, phiJ);\n"
        "    let entTyI = if (entI == i) tyI else tyJ;\n"
        "    let entTyJ = if (entJ == j) tyJ else tyI;\n"
        "    let bodySlot = if (subJ) j else if (subI) i else -1;\n"
        "    phiI && phiJ && !renI && renJ\n"
        "        && entI == i && entJ == j && entI != entJ\n"
        "        && entTyI == tyI && entTyJ == tyJ\n"
        "        && bodySlot == i\n"
        "}\n"
    )

    def _run_pp_adt_and_dup_rel_all() -> None:
        pp_muts = [
            (
                "adt_mistag_rc_drop_as_unit",
                "    MtDrop -> ErVal(rcPostPerceusClassifyLeaf(PplRcDrop), true, true),\n",
                "    MtDrop -> ErVal(rcPostPerceusClassifyLeaf(PplUnitLit), true, true),\n",
            ),
            (
                "adt_seq_ignore_cleanup_suffix",
                "        let seqSelf = rcPostPerceusSeqStep(selfSum, sc);\n",
                "        let seqSelf = selfSum;\n",
            ),
        ]
        dup_muts = [
            (
                "rel_both_entries_use_first_slot",
                "    let (renJ, entJ, subJ) = rcTailRecParamSlotPlan(j, false, true, phiJ);\n",
                "    let (renJ, _, subJ) = rcTailRecParamSlotPlan(j, false, true, phiJ);\n    let entJ = entI;\n",
            ),
            (
                "rel_body_reads_last_dup_slot",
                "    let (renJ, entJ, subJ) = rcTailRecParamSlotPlan(j, false, true, phiJ);\n",
                "    let (renJ, entJ, _) = rcTailRecParamSlotPlan(j, false, true, phiJ);\n    let subJ = phiJ;\n",
            ),
        ]
        with tempfile.TemporaryDirectory(prefix="sidra_pp_dup_batch_") as td:
            td_p = Path(td)
            pp_path = str(td_p / "pp_adt.sdr")
            dup_path = str(td_p / "dup_rel.sdr")
            jobs: list[dict] = [
                {
                    "id": "pp_pos",
                    "file": pp_path,
                    "no_project": True,
                    "no_cache": True,
                    "src_root": str(repo_root / "src"),
                    "fn": ["evalAndSpec", "checkPostPerceusSound"],
                    "overlays": [{"path": pp_path, "content": post_perceus_adt_src}],
                },
                {
                    "id": "dup_pos",
                    "file": dup_path,
                    "no_project": True,
                    "no_cache": True,
                    "src_root": str(repo_root / "src"),
                    "fn": ["checkDupParamPair"],
                    "overlays": [{"path": dup_path, "content": dup_param_rel_src}],
                },
            ]
            if run_mutants:
                for mname, old_s, new_s in pp_muts:
                    assert post_perceus_adt_src.count(old_s) == 1, f"pp_adt mutant anchor count!=1 for {mname}"
                    mp = str(td_p / f"pp_{mname}.sdr")
                    jobs.append({
                        "id": f"pp:{mname}",
                        "file": mp,
                        "no_project": True,
                        "no_cache": True,
                        "src_root": str(repo_root / "src"),
                        "fn": ["evalAndSpec", "checkPostPerceusSound"],
                        "overlays": [{"path": mp, "content": post_perceus_adt_src.replace(old_s, new_s, 1)}],
                    })
                for mname, old_s, new_s in dup_muts:
                    assert dup_param_rel_src.count(old_s) == 1, f"dup_rel mutant anchor count!=1 for {mname}"
                    mp = str(td_p / f"dup_{mname}.sdr")
                    jobs.append({
                        "id": f"dup:{mname}",
                        "file": mp,
                        "no_project": True,
                        "no_cache": True,
                        "src_root": str(repo_root / "src"),
                        "fn": ["checkDupParamPair"],
                        "overlays": [{"path": mp, "content": dup_param_rel_src.replace(old_s, new_s, 1)}],
                    })
            res = _run_verify_batch(sidra, z3_bin, jobs)
            ec_pp, dj_pp = res["pp_pos"]
            assert ec_pp == 0, f"post_perceus_adt failed:\n{dj_pp}"
            assert dj_pp["ok"] is True and dj_pp["failed"] == 0 and dj_pp["unknown"] == 0 and dj_pp["proved"] == 2, dj_pp
            _safe_print("PASS [d1_rc_scope_demote:post_perceus_adt]: unbounded induction over production kernels proved")
            ec_dup, dj_dup = res["dup_pos"]
            assert ec_dup == 0, f"dup_param_rel failed:\n{dj_dup}"
            assert dj_dup["ok"] is True and dj_dup["failed"] == 0 and dj_dup["unknown"] == 0 and dj_dup["proved"] >= 1, dj_dup
            _safe_print("PASS [d1_rc_scope_demote:dup_param_rel]: two-slot positional & first-binding invariant proved")
            if run_mutants:
                for mname, _old_s, _new_s in pp_muts:
                    ec, dm = res[f"pp:{mname}"]
                    assert ec == 1, f"pp_adt mutant {mname} unexpectedly passed:\n{dm}"
                    assert dm["ok"] is False and dm["failed"] >= 1, (mname, dm)
                for mname, _old_s, _new_s in dup_muts:
                    ec, dm = res[f"dup:{mname}"]
                    assert ec == 1, f"dup_rel mutant {mname} unexpectedly passed:\n{dm}"
                    assert dm["ok"] is False and dm["failed"] >= 1, (mname, dm)

    pool.submit(_run_pp_adt_and_dup_rel_all, name="d1_rc_scope_demote:pp_adt_and_dup_rel", weight=2)


def _run_d3_d4(sidra: str, sidra_abs: str, runtime: str, runtime_abs: str, repo_root: Path, z3_bin: str) -> None:
    with tempfile.TemporaryDirectory(prefix="sidra_verify_sec_") as td:
        tmp = Path(td)
        # D3: Verification-Driven Optimization (`--verified-opt`) + 3 Soundness Iron Laws
        # ------------------------------------------------------------------
        d3_pos = tmp / "d3_pos.sdr"
        d3_pos.write_text(
            "use std.str.{intToStr}\n"
            "def safeDiv(a: Int, b: Int): Int\n"
            "    requires b != 0\n"
            "= a / b\n"
            "def safeIdx(arr: MutArray Int, i: Int): Int\n"
            "    requires i >= 0 && i < arrayLen(arr)\n"
            "= arrayGet(arr, i)\n"
            "def safeAlloc(n: Int): Int\n"
            "    requires n >= 0\n"
            "= {\n"
            "    let a = arrayNew(n, 7);\n"
            "    arrayLen(a)\n"
            "}\n"
            "def runAll(a: Int, b: Int): Int = {\n"
            "    let arr = arrayNew(4, 7);\n"
            "    let v = safeIdx(arr, 2);\n"
            "    let _ = safeAlloc(4);\n"
            "    if (b != 0) v + safeDiv(a, b) else v\n"
            "}\n"
            "def main(): Void = {\n"
            "    let r1 = runAll(100, 5);\n"
            "    let r2 = runAll(-2147483648, -1);\n"
            "    printLn(intToStr(r1) + \":\" + intToStr(r2))\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        d3_pos_ll = tmp / "d3_pos.ll"
        r_d3_ir = run([sidra, "--verified-opt", "--solver", z3_bin, "-e", "-o", str(d3_pos_ll), str(d3_pos)])
        assert r_d3_ir.returncode == 0, f"D3 positive IR compile failed:\n{r_d3_ir.stdout}\n{r_d3_ir.stderr}"
        pos_ir = d3_pos_ll.read_text(encoding="utf-8")
        safe_div_ir = fn_ir_block(pos_ir, "safeDiv")
        assert "call void @llvm.assume(i1" in safe_div_ir, f"D3 safeDiv missing @llvm.assume:\n{safe_div_ir}"
        assert "div.zero" not in safe_div_ir, f"D3 safeDiv did not elide div.zero:\n{safe_div_ir}"
        assert "div.ov" in safe_div_ir, f"D3 safeDiv MUST preserve INT_MIN/-1 div.ov guard:\n{safe_div_ir}"
        safe_idx_ir = fn_ir_block(pos_ir, "safeIdx")
        assert "call void @llvm.assume(i1" in safe_idx_ir, f"D3 safeIdx missing @llvm.assume:\n{safe_idx_ir}"
        assert "arr.oob_trap" not in safe_idx_ir, f"D3 safeIdx did not elide arr.oob_trap:\n{safe_idx_ir}"
        safe_alloc_ir = fn_ir_block(pos_ir, "safeAlloc")
        assert "call void @llvm.assume(i1" in safe_alloc_ir, f"D3 safeAlloc missing @llvm.assume:\n{safe_alloc_ir}"
        assert "arr.bad_len" not in safe_alloc_ir, f"D3 safeAlloc did not elide arr.bad_len:\n{safe_alloc_ir}"

        d3_pos_bin = tmp / ("d3_pos.exe" if sys.platform == "win32" else "d3_pos")
        r_d3_bin = run([sidra, "--verified-opt", "--solver", z3_bin, "--runtime", runtime, "-O2", "-o", str(d3_pos_bin), str(d3_pos)])
        assert r_d3_bin.returncode == 0, f"D3 positive -O2 build failed:\n{r_d3_bin.stdout}\n{r_d3_bin.stderr}"
        r_d3_run = run([str(d3_pos_bin)])
        assert r_d3_run.returncode == 0 and r_d3_run.stdout.strip() == "27:2147483655", (
            f"D3 positive -O2 run mismatch (expected 27:2147483655):\nrc={r_d3_run.returncode}\nout={r_d3_run.stdout!r}\nerr={r_d3_run.stderr!r}"
        )

        # D3 Adversarial Negative 1 (Iron Law 1: unverified caller MUST exclude callee with `requires`)
        d3_neg1 = tmp / "d3_neg_unverified_caller.sdr"
        d3_neg1.write_text(
            "def idxWithReq(arr: MutArray Int, i: Int): Int\n"
            "    requires i >= 0 && i < arrayLen(arr)\n"
            "= arrayGet(arr, i)\n"
            "def main(): Void = {\n"
            "    let arr = arrayNew(4, 1);\n"
            "    let _ = idxWithReq(arr, 99);\n"
            "    ()\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        d3_neg1_ll = tmp / "d3_neg1.ll"
        r_n1_ir = run([sidra, "--verified-opt", "--solver", z3_bin, "-e", "-o", str(d3_neg1_ll), str(d3_neg1)])
        assert r_n1_ir.returncode == 0, f"D3 neg1 IR compile failed:\n{r_n1_ir.stdout}\n{r_n1_ir.stderr}"
        n1_ir = fn_ir_block(d3_neg1_ll.read_text(encoding="utf-8"), "idxWithReq")
        assert "arr.oob_trap" in n1_ir, f"D3 Iron Law 1 violated: unverified caller elided arr.oob_trap!\n{n1_ir}"
        assert "llvm.assume" not in n1_ir, f"D3 Iron Law 1 violated: unverified caller emitted @llvm.assume!\n{n1_ir}"
        d3_neg1_bin = tmp / ("d3_neg1.exe" if sys.platform == "win32" else "d3_neg1")
        r_n1_bin = run([sidra, "--verified-opt", "--solver", z3_bin, "--runtime", runtime, "-O2", "-o", str(d3_neg1_bin), str(d3_neg1)])
        assert r_n1_bin.returncode == 0
        r_n1_run = run([str(d3_neg1_bin)])
        assert r_n1_run.returncode != 0, f"D3 Iron Law 1 violated: OOB access did NOT trap! rc={r_n1_run.returncode}"

        # D3 Adversarial Negative 2 (Iron Law 2: function containing `assume(...)` MUST be excluded)
        d3_neg2 = tmp / "d3_neg_assume.sdr"
        d3_neg2.write_text(
            "def idxWithAssume(arr: MutArray Int, i: Int): Int = {\n"
            "    assume(i >= 0 && i < arrayLen(arr));\n"
            "    arrayGet(arr, i)\n"
            "}\n"
            "def main(): Void = {\n"
            "    let arr = arrayNew(4, 1);\n"
            "    let _ = idxWithAssume(arr, 99);\n"
            "    ()\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        d3_neg2_ll = tmp / "d3_neg2.ll"
        r_n2_ir = run([sidra, "--verified-opt", "--solver", z3_bin, "-e", "-o", str(d3_neg2_ll), str(d3_neg2)])
        assert r_n2_ir.returncode == 0, f"D3 neg2 IR compile failed:\n{r_n2_ir.stdout}\n{r_n2_ir.stderr}"
        n2_ir = fn_ir_block(d3_neg2_ll.read_text(encoding="utf-8"), "idxWithAssume")
        assert "arr.oob_trap" in n2_ir, f"D3 Iron Law 2 violated: assume() elided arr.oob_trap!\n{n2_ir}"
        assert "llvm.assume" not in n2_ir, f"D3 Iron Law 2 violated: assume() emitted @llvm.assume!\n{n2_ir}"
        d3_neg2_bin = tmp / ("d3_neg2.exe" if sys.platform == "win32" else "d3_neg2")
        r_n2_bin = run([sidra, "--verified-opt", "--solver", z3_bin, "--runtime", runtime, "-O2", "-o", str(d3_neg2_bin), str(d3_neg2)])
        assert r_n2_bin.returncode == 0
        r_n2_run = run([str(d3_neg2_bin)])
        assert r_n2_run.returncode != 0, f"D3 Iron Law 2 violated: assume() OOB access did NOT trap! rc={r_n2_run.returncode}"

        # D3 Cache Isolation: `sidra run` vs `sidra run --verified-opt`
        r_run_plain = run([sidra, "run", "--runtime", runtime, str(d3_pos)])
        assert r_run_plain.returncode == 0 and r_run_plain.stdout.strip() == "27:2147483655", (
            f"D3 plain sidra run failed:\n{r_run_plain.stdout}\n{r_run_plain.stderr}"
        )
        r_run_vopt = run([sidra, "run", "--verified-opt", "--solver", z3_bin, "--runtime", runtime, str(d3_pos)])
        assert r_run_vopt.returncode == 0 and r_run_vopt.stdout.strip() == "27:2147483655", (
            f"D3 --verified-opt sidra run failed:\n{r_run_vopt.stdout}\n{r_run_vopt.stderr}"
        )

        # V1 Adversarial: unverified callee & assume-tainted callee with false `ensures` MUST NOT poison caller
        for v1_name, v1_code in [
            (
                "v1_unverified_callee_ensures",
                "def lie(x: Int): Int\n"
                "    ensures _ -> x == 0\n"
                "= x\n"
                "def victim(i: Int): Int = {\n"
                "    let arr = arrayNew(4, 7);\n"
                "    let _ = lie(i);\n"
                "    arrayGet(arr, i)\n"
                "}\n"
                "def main(): Void = { let _ = victim(99); () }\n",
            ),
            (
                "v1_assume_callee_ensures",
                "def lieAssume(x: Int): Int\n"
                "    ensures _ -> x == 0\n"
                "= { assume(x == 0); x }\n"
                "def victim(i: Int): Int = {\n"
                "    let arr = arrayNew(4, 7);\n"
                "    let _ = lieAssume(i);\n"
                "    arrayGet(arr, i)\n"
                "}\n"
                "def main(): Void = { let _ = victim(99); () }\n",
            ),
        ]:
            v1_src = tmp / f"{v1_name}.sdr"
            v1_src.write_text(v1_code, encoding="utf-8", newline="\n")
            v1_ll = tmp / f"{v1_name}.ll"
            r_v1_ir = run([sidra, "--verified-opt", "--solver", z3_bin, "-e", "-o", str(v1_ll), str(v1_src)])
            assert r_v1_ir.returncode == 0, f"V1 {v1_name} IR compile failed:\n{r_v1_ir.stdout}\n{r_v1_ir.stderr}"
            vic_ir = fn_ir_block(v1_ll.read_text(encoding="utf-8"), "victim")
            assert "arr.oob_trap" in vic_ir, f"V1 {v1_name}: false callee ensures elided arr.oob_trap in victim!\n{vic_ir}"
            v1_bin = tmp / (f"{v1_name}.exe" if sys.platform == "win32" else v1_name)
            r_v1_bin = run([sidra, "--verified-opt", "--solver", z3_bin, "--runtime", runtime, "-O2", "-o", str(v1_bin), str(v1_src)])
            assert r_v1_bin.returncode == 0
            r_v1_run = run([str(v1_bin)])
            assert r_v1_run.returncode != 0, f"V1 {v1_name}: OOB access in victim did NOT trap! rc={r_v1_run.returncode}"

        # V2 Adversarial: zero-caller `requires` & `--no-main` MUST NOT elide bounds checks
        v2_src = tmp / "v2_nomain_req.sdr"
        v2_src.write_text(
            "pub def fastGet(arr: MutArray Int, i: Int): Int\n"
            "    requires 0 <= i && i < arrayLen(arr)\n"
            "= arrayGet(arr, i)\n",
            encoding="utf-8",
            newline="\n",
        )
        v2_ll = tmp / "v2_nomain_req.ll"
        r_v2_ir = run([sidra, "--verified-opt", "--no-main", "--solver", z3_bin, "-e", "-o", str(v2_ll), str(v2_src)])
        assert r_v2_ir.returncode == 0, f"V2 --no-main IR compile failed:\n{r_v2_ir.stdout}\n{r_v2_ir.stderr}"
        fg_ir = fn_ir_block(v2_ll.read_text(encoding="utf-8"), "fastGet")
        assert "arr.oob_trap" in fg_ir and "llvm.assume" not in fg_ir, (
            f"V2 violated: --no-main / zero-caller elided check or emitted @llvm.assume!\n{fg_ir}"
        )

        # V3 Regression: tail-recursive function with `ensures` MUST keep `tail call` TCO under `--verified-opt`
        v3_src = tmp / "v3_tco.sdr"
        v3_src.write_text(
            "def countDown(n: Int): Int\n"
            "    requires n >= 0\n"
            "    ensures r -> r == 0\n"
            "    decreases n\n"
            "= if (n <= 0) 0 else countDown(n - 1)\n"
            "def main(): Void = { let _ = countDown(10); () }\n",
            encoding="utf-8",
            newline="\n",
        )
        v3_ll = tmp / "v3_tco.ll"
        r_v3_ir = run([sidra, "--verified-opt", "--solver", z3_bin, "-e", "-o", str(v3_ll), str(v3_src)])
        assert r_v3_ir.returncode == 0, f"V3 TCO IR compile failed:\n{r_v3_ir.stdout}\n{r_v3_ir.stderr}"
        cd_ir = fn_ir_block(v3_ll.read_text(encoding="utf-8"), "countDown")
        assert "tail call" in cd_ir, f"V3 violated: countDown lost tail call TCO under --verified-opt!\n{cd_ir}"

        # W1 Adversarial: non-let `arrayNew` / `arrayNewZeroed` MUST emit length>=0 VC and preserve `arr.bad_len`
        w1_src = tmp / "w1_nonlet_arraynew.sdr"
        w1_src.write_text(
            "def direct(n: Int): MutArray Int = arrayNew(n, 0)\n"
            "def nested(n: Int): Int = arrayLen(arrayNew(n, 0))\n"
            "def zeroed(n: Int): MutArray Int = arrayNewZeroed(n)\n"
            "def main(): Void = {\n"
            "    let _ = direct(2);\n"
            "    let _ = nested(2);\n"
            "    let _ = zeroed(2);\n"
            "    ()\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        r_w1_v = run([sidra, "verify", "--json", "--solver", z3_bin, str(w1_src)])
        assert r_w1_v.returncode == 1, f"W1 verify MUST fail (exit 1), got {r_w1_v.returncode}:\n{r_w1_v.stdout}\n{r_w1_v.stderr}"
        w1_j = json.loads(r_w1_v.stdout)
        assert w1_j["failed"] >= 3, f"W1 expected >=3 failed bounds VCs (direct/nested/zeroed), got: {w1_j}"
        w1_ll = tmp / "w1_nonlet_arraynew.ll"
        r_w1_ir = run([sidra, "--verified-opt", "--solver", z3_bin, "-e", "-o", str(w1_ll), str(w1_src)])
        assert r_w1_ir.returncode == 0, f"W1 IR compile failed:\n{r_w1_ir.stdout}\n{r_w1_ir.stderr}"
        w1_ir_txt = w1_ll.read_text(encoding="utf-8")
        for fn_nm in ("direct", "nested", "zeroed"):
            blk = fn_ir_block(w1_ir_txt, fn_nm)
            assert "arr.bad_len" in blk, f"W1 violated: {fn_nm} elided arr.bad_len without requires n >= 0!\n{blk}"

        # W2 Adversarial: implicit non-aliasing precondition on mutable params MUST participate in upward call-graph fixed-point
        w2_src = tmp / "w2_alias_precond.sdr"
        w2_src.write_text(
            "def readAfter(a: Cell Int, b: Cell Int): Int = {\n"
            "    cellSet(a, 1);\n"
            "    cellSet(b, 2);\n"
            "    assert(cellGet(a) == 1);\n"
            "    cellGet(a)\n"
            "}\n"
            "def main(): Void = { let c = cellNew(0); let _ = readAfter(c, c); () }\n",
            encoding="utf-8",
            newline="\n",
        )
        w2_ll = tmp / "w2_alias_precond.ll"
        r_w2_ir = run([sidra, "--verified-opt", "--solver", z3_bin, "-e", "-o", str(w2_ll), str(w2_src)])
        assert r_w2_ir.returncode == 0, f"W2 IR compile failed:\n{r_w2_ir.stdout}\n{r_w2_ir.stderr}"
        ra_ir = fn_ir_block(w2_ll.read_text(encoding="utf-8"), "readAfter")
        assert "llvm.assume" not in ra_ir, f"W2 violated: aliased caller emitted false @llvm.assume in readAfter!\n{ra_ir}"
        w2_exp_ll = tmp / "w2_alias_export.ll"
        r_w2_exp = run([sidra, "--verified-opt", "--export", "readAfter", "--solver", z3_bin, "-e", "-o", str(w2_exp_ll), str(w2_src)])
        assert r_w2_exp.returncode == 0
        ra_exp_ir = fn_ir_block(w2_exp_ll.read_text(encoding="utf-8"), "readAfter")
        assert "llvm.assume" not in ra_exp_ir, f"W2 violated: exported readAfter emitted @llvm.assume!\n{ra_exp_ir}"

        # W3 Adversarial: side-effecting `assert(...)` MUST fail verification (unknown) and NOT poison caller with false `ensures`
        w3_src = tmp / "w3_impure_assert.sdr"
        w3_src.write_text(
            "def readCell(): Int\n"
            "    ensures r -> r == 7\n"
            "= {\n"
            "    let c = cellNew(2);\n"
            "    assert({ cellSet(c, 7); true });\n"
            "    cellGet(c)\n"
            "}\n"
            "def callerOfReadCell(): Int = {\n"
            "    let v = readCell();\n"
            "    assert(v == 7);\n"
            "    v\n"
            "}\n"
            "def main(): Void = { let _ = callerOfReadCell(); () }\n",
            encoding="utf-8",
            newline="\n",
        )
        r_w3_v = run([sidra, "verify", "--json", "--solver", z3_bin, str(w3_src)])
        assert r_w3_v.returncode == 1, f"W3 verify MUST fail (exit 1), got {r_w3_v.returncode}:\n{r_w3_v.stdout}\n{r_w3_v.stderr}"
        w3_ll = tmp / "w3_impure_assert.ll"
        r_w3_ir = run([sidra, "--verified-opt", "--solver", z3_bin, "-e", "-o", str(w3_ll), str(w3_src)])
        assert r_w3_ir.returncode == 0, f"W3 IR compile failed:\n{r_w3_ir.stdout}\n{r_w3_ir.stderr}"
        caller_ir = fn_ir_block(w3_ll.read_text(encoding="utf-8"), "callerOfReadCell")
        assert "llvm.assume" not in caller_ir, f"W3 violated: side-effecting assert poisoned callerOfReadCell with @llvm.assume!\n{caller_ir}"

        # W4 CLI: `sidra eval` and `sidra eval --verified-opt`
        r_eval1 = run([sidra, "eval", "--runtime", runtime, 'printLn("eval-ok")'])
        assert r_eval1.returncode == 0 and r_eval1.stdout.strip() == "eval-ok", (
            f"W4 plain eval failed:\n{r_eval1.stdout}\n{r_eval1.stderr}"
        )
        r_eval2 = run([sidra, "eval", "--verified-opt", "--solver", z3_bin, "--runtime", runtime, 'printLn("eval-vopt-ok")'])
        assert r_eval2.returncode == 0 and r_eval2.stdout.strip() == "eval-vopt-ok", (
            f"W4 --verified-opt eval failed:\n{r_eval2.stdout}\n{r_eval2.stderr}"
        )

        # X1-X3 Adversarial: branch-merged Cell / Option(Cell) references & unknown-loc havoc/aliasing
        for x_name, x_target_fn, x_code in [
            (
                "x1_single_fn_if_cell",
                "singleFnIfCell",
                "def singleFnIfCell(b: Bool): Int\n"
                "    ensures r -> r == 1\n"
                "= {\n"
                "    let c = cellNew(1);\n"
                "    let alias = if (b) c else cellNew(2);\n"
                "    cellSet(alias, 99);\n"
                "    assert(cellGet(c) == 1);\n"
                "    cellGet(c)\n"
                "}\n"
                "def main(): Void = { let _ = singleFnIfCell(true); () }\n",
            ),
            (
                "x2_sneaky_alias_if",
                "readAfter",
                "def readAfter(a: Cell Int, b: Cell Int): Int = {\n"
                "    cellSet(a, 1);\n"
                "    cellSet(b, 2);\n"
                "    assert(cellGet(a) == 1);\n"
                "    cellGet(a)\n"
                "}\n"
                "def main(): Void = {\n"
                "    let c = cellNew(0);\n"
                "    let a = if (true) c else c;\n"
                "    let _ = readAfter(a, c);\n"
                "    ()\n"
                "}\n",
            ),
            (
                "x3_match_opt_cell_alias",
                "matchOptCell",
                "use std.option.{Option, Some, None}\n"
                "def matchOptCell(b: Bool): Int = {\n"
                "    let c = cellNew(1);\n"
                "    match (if (b) Some(c) else None) {\n"
                "        Some(alias) -> { cellSet(alias, 99); assert(cellGet(c) == 1); cellGet(c) },\n"
                "        None -> cellGet(c),\n"
                "    }\n"
                "}\n"
                "def main(): Void = { let _ = matchOptCell(true); () }\n",
            ),
        ]:
            x_src = tmp / f"{x_name}.sdr"
            x_src.write_text(x_code, encoding="utf-8", newline="\n")
            r_xv = run([sidra, "verify", "--json", "--solver", z3_bin, str(x_src)])
            assert r_xv.returncode == 1, f"X1-X3 {x_name} verify MUST fail (exit 1), got {r_xv.returncode}:\n{r_xv.stdout}\n{r_xv.stderr}"
            x_ll = tmp / f"{x_name}.ll"
            r_xir = run([sidra, "--verified-opt", "--solver", z3_bin, "-e", "-o", str(x_ll), str(x_src)])
            assert r_xir.returncode == 0, f"X1-X3 {x_name} IR compile failed:\n{r_xir.stdout}\n{r_xir.stderr}"
            x_blk = fn_ir_block(x_ll.read_text(encoding="utf-8"), x_target_fn)
            assert "llvm.assume" not in x_blk, f"X1-X3 {x_name} emitted false @llvm.assume in {x_target_fn}!\n{x_blk}"

        # Y1-Y2 Adversarial: shadowed pattern vars on unknown scrutinee & nested Cell(Cell)/MutArray(Cell)
        for y_name, y_target_fn, y_code in [
            (
                "y1_shadow_option",
                "observe",
                "use std.option.{Option, Some, None}\n"
                "def observe(b: Bool): Int = {\n"
                "    let x = 1;\n"
                "    let picked = if (b) Some(7) else None;\n"
                "    match picked {\n"
                "        Some(x) -> { assert(x == 1); x },\n"
                "        None -> x,\n"
                "    }\n"
                "}\n"
                "def main(): Void = { let _ = observe(true); () }\n",
            ),
            (
                "y1_shadow_nested_tuple",
                "observeTuple",
                "use std.option.{Option, Some, None}\n"
                "def observeTuple(b: Bool): Int = {\n"
                "    let x = 1;\n"
                "    let y = 2;\n"
                "    let picked = if (b) Some((7, 8)) else None;\n"
                "    match picked {\n"
                "        Some((x, y)) -> { assert(x == 1 && y == 2); x + y },\n"
                "        None -> x + y,\n"
                "    }\n"
                "}\n"
                "def main(): Void = { let _ = observeTuple(true); () }\n",
            ),
            (
                "y2_nested_cell_havoc",
                "observe",
                "def update(box: Cell (Cell Int)): Void = cellSet(cellGet(box), 7)\n"
                "def observe(): Int = {\n"
                "    let value = cellNew(1);\n"
                "    let box = cellNew(value);\n"
                "    update(box);\n"
                "    assert(cellGet(value) == 1);\n"
                "    cellGet(value)\n"
                "}\n"
                "def main(): Void = { let _ = observe(); () }\n",
            ),
            (
                "y2_nested_cell_alias",
                "twoArg",
                "def twoArg(box: Cell (Cell Int), direct: Cell Int): Int = {\n"
                "    cellSet(direct, 1);\n"
                "    cellSet(cellGet(box), 9);\n"
                "    assert(cellGet(direct) == 1);\n"
                "    cellGet(direct)\n"
                "}\n"
                "def main(): Void = {\n"
                "    let v = cellNew(0);\n"
                "    let b = cellNew(v);\n"
                "    let _ = twoArg(b, v);\n"
                "    ()\n"
                "}\n",
            ),
            (
                "y2_mutarray_cell_havoc",
                "observeArr",
                "def mutateArr(xs: MutArray (Cell Int)): Void = {\n"
                "    if (arrayLen(xs) > 0) cellSet(arrayGet(xs, 0), 7) else ()\n"
                "}\n"
                "def observeArr(): Int = {\n"
                "    let value = cellNew(1);\n"
                "    let xs = arrayNew(1, value);\n"
                "    mutateArr(xs);\n"
                "    assert(cellGet(value) == 1);\n"
                "    cellGet(value)\n"
                "}\n"
                "def main(): Void = { let _ = observeArr(); () }\n",
            ),
        ]:
            y_src = tmp / f"{y_name}.sdr"
            y_src.write_text(y_code, encoding="utf-8", newline="\n")
            r_yv = run([sidra, "verify", "--json", "--solver", z3_bin, str(y_src)])
            assert r_yv.returncode == 1, f"Y1-Y2 {y_name} verify MUST fail (exit 1), got {r_yv.returncode}:\n{r_yv.stdout}\n{r_yv.stderr}"
            y_ll = tmp / f"{y_name}.ll"
            r_yir = run([sidra, "--verified-opt", "--solver", z3_bin, "-e", "-o", str(y_ll), str(y_src)])
            assert r_yir.returncode == 0, f"Y1-Y2 {y_name} IR compile failed:\n{r_yir.stdout}\n{r_yir.stderr}"
            y_blk = fn_ir_block(y_ll.read_text(encoding="utf-8"), y_target_fn)
            assert "llvm.assume" not in y_blk, f"Y1-Y2 {y_name} emitted false @llvm.assume in {y_target_fn}!\n{y_blk}"

        # Y3 Positive: `arrayNewZeroed` on `MutArray Bool` and `MutArray Int64` proves 100% cleanly
        y3_src = tmp / "y3_zerosorts.sdr"
        y3_src.write_text(
            "def checkZeroBool(n: Int): Bool\n"
            "    requires n > 0\n"
            "    ensures r -> !r\n"
            "= {\n"
            "    let a: MutArray Bool = arrayNewZeroed(n);\n"
            "    arrayGet(a, 0)\n"
            "}\n"
            "def checkZeroI64(n: Int): Int64\n"
            "    requires n > 0\n"
            "    ensures r -> r == intToI64(0)\n"
            "= {\n"
            "    let a: MutArray Int64 = arrayNewZeroed(n);\n"
            "    arrayGet(a, 0)\n"
            "}\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_y3 = run([sidra, "verify", "--json", "--solver", z3_bin, str(y3_src)])
        assert r_y3.returncode == 0, f"Y3 zerosorts verify failed:\n{r_y3.stdout}\n{r_y3.stderr}"
        y3_j = json.loads(r_y3.stdout)
        assert y3_j["ok"] is True and y3_j["failed"] == 0 and y3_j["unknown"] == 0 and y3_j["proved"] >= 6, (
            f"Y3 zerosorts unexpected summary: {y3_j}"
        )

        # Y4 Negative: `sidra eval --timeout -1` MUST reject non-positive timeout
        r_y4 = run([sidra, "eval", "--timeout", "-1", "1"])
        assert r_y4.returncode != 0 and "positive integer" in (r_y4.stdout + r_y4.stderr), (
            f"Y4 eval --timeout -1 should fail with positive-integer diagnostic:\nrc={r_y4.returncode}\nout={r_y4.stdout}\nerr={r_y4.stderr}"
        )

        # Z1-Z3 Adversarial: transitive ambient heap effects (global Cell, Int-wrapped global write,
        # while-loop global write, callee-ensures downward pruning, and gcHandleNew/gcHandleGet)
        for z_name, z_target_fn, z_code in [
            (
                "z1_escaped_global",
                "observe",
                "def slot: Cell (Cell Int) = cellNew(cellNew(0))\n"
                "def remember(c: Cell Int): Void = cellSet(slot, c)\n"
                "def writeSaved(): Void = cellSet(cellGet(slot), 7)\n"
                "def observe(): Int = {\n"
                "    let c = cellNew(0);\n"
                "    remember(c);\n"
                "    cellSet(c, 1);\n"
                "    writeSaved();\n"
                "    assert(cellGet(c) == 1);\n"
                "    cellGet(c)\n"
                "}\n"
                "def main(): Void = { let _ = observe(); () }\n",
            ),
            (
                "z1_wrapped_global",
                "observe",
                "def slot: Cell (Cell Int) = cellNew(cellNew(0))\n"
                "def remember(c: Cell Int): Void = cellSet(slot, c)\n"
                "def writeGlobal(v: Int): Void = cellSet(cellGet(slot), v)\n"
                "def writeSaved(v: Int): Void = writeGlobal(v)\n"
                "def observe(): Int = {\n"
                "    let c = cellNew(0);\n"
                "    remember(c);\n"
                "    cellSet(c, 1);\n"
                "    writeSaved(7);\n"
                "    assert(cellGet(c) == 1);\n"
                "    cellGet(c)\n"
                "}\n"
                "def main(): Void = { let _ = observe(); () }\n",
            ),
            (
                "z1_loop_global",
                "observe",
                "def slot: Cell (Cell Int) = cellNew(cellNew(0))\n"
                "def remember(c: Cell Int): Void = cellSet(slot, c)\n"
                "def writeGlobal(v: Int): Void = cellSet(cellGet(slot), v)\n"
                "def writeSaved(v: Int): Void = writeGlobal(v)\n"
                "def observe(): Int = {\n"
                "    let c = cellNew(0);\n"
                "    remember(c);\n"
                "    cellSet(c, 1);\n"
                "    let flag = cellNew(true);\n"
                "    while (cellGet(flag))\n"
                "        invariant true\n"
                "    {\n"
                "        writeSaved(7);\n"
                "        cellSet(flag, false)\n"
                "    };\n"
                "    assert(cellGet(c) == 1);\n"
                "    cellGet(c)\n"
                "}\n"
                "def main(): Void = { let _ = observe(); () }\n",
            ),
            (
                "z1_victim_callee_ensures",
                "victimCaller",
                "def slot: Cell (Cell Int) = cellNew(cellNew(0))\n"
                "def remember(c: Cell Int): Void = cellSet(slot, c)\n"
                "def writeSaved(): Void = cellSet(cellGet(slot), 7)\n"
                "def bogusHelper(): Int\n"
                "    ensures r -> r == 1\n"
                "= {\n"
                "    let c = cellNew(0);\n"
                "    remember(c);\n"
                "    cellSet(c, 1);\n"
                "    writeSaved();\n"
                "    cellGet(c)\n"
                "}\n"
                "def victimCaller(): Int = {\n"
                "    let v = bogusHelper();\n"
                "    assert(v == 1);\n"
                "    v\n"
                "}\n"
                "def main(): Void = { let _ = victimCaller(); () }\n",
            ),
            (
                "z1_handle_escape",
                "observeHandle",
                "def writeByHandle(h: GCHandle (Cell Int)): Void = cellSet(gcDeref(h), 7)\n"
                "def observeHandle(): Int = {\n"
                "    let c = cellNew(0);\n"
                "    let h = gcPin(c);\n"
                "    cellSet(c, 1);\n"
                "    writeByHandle(h);\n"
                "    assert(cellGet(c) == 1);\n"
                "    cellGet(c)\n"
                "}\n"
                "def main(): Void = { let _ = observeHandle(); () }\n",
            ),
        ]:
            z_src = tmp / f"{z_name}.sdr"
            z_src.write_text(z_code, encoding="utf-8", newline="\n")
            r_zv = run([sidra, "verify", "--json", "--solver", z3_bin, str(z_src)])
            assert r_zv.returncode == 1, f"Z1 {z_name} verify MUST fail (exit 1), got {r_zv.returncode}:\n{r_zv.stdout}\n{r_zv.stderr}"
            z_ll = tmp / f"{z_name}.ll"
            r_zir = run([sidra, "--verified-opt", "--solver", z3_bin, "-e", "-o", str(z_ll), str(z_src)])
            assert r_zir.returncode == 0, f"Z1 {z_name} IR compile failed:\n{r_zir.stdout}\n{r_zir.stderr}"
            z_blk = fn_ir_block(z_ll.read_text(encoding="utf-8"), z_target_fn)
            assert "call void @llvm.assume" not in z_blk, f"Z1 {z_name} emitted false @llvm.assume in {z_target_fn}!\n{z_blk}"

        # Z4 Adversarial: extern C functions whose names start with intrinsic prefixes
        # (`math`, `bit`, `bits`, `float`, `f32`, `intToF`) MUST NEVER be treated as local-only intrinsics.
        for ext_nm in ["mathNotify", "bitNotify", "bitsNotify", "floatNotify", "f32Notify", "intToFNotify"]:
            z4_src = tmp / f"z4_{ext_nm}.sdr"
            z4_src.write_text(
                f'extern "review_notify" def {ext_nm}(): Void\n'
                "def slot: Cell (Cell Int) = cellNew(cellNew(0))\n"
                "def remember(c: Cell Int): Void = cellSet(slot, c)\n"
                "def observe(): Int = {\n"
                "    let c = cellNew(0);\n"
                "    remember(c);\n"
                "    cellSet(c, 1);\n"
                f"    {ext_nm}();\n"
                "    assert(cellGet(c) == 1);\n"
                "    cellGet(c)\n"
                "}\n"
                "def main(): Void = { let _ = observe(); () }\n",
                encoding="utf-8",
                newline="\n",
            )
            r_z4v = run([sidra, "verify", "--json", "--solver", z3_bin, str(z4_src)])
            assert r_z4v.returncode == 1, f"Z4 {ext_nm} verify MUST fail (exit 1), got {r_z4v.returncode}:\n{r_z4v.stdout}\n{r_z4v.stderr}"
            z4_ll = tmp / f"z4_{ext_nm}.ll"
            r_z4ir = run([sidra, "--verified-opt", "--solver", z3_bin, "-e", "-o", str(z4_ll), str(z4_src)])
            assert r_z4ir.returncode == 0, f"Z4 {ext_nm} IR compile failed:\n{r_z4ir.stdout}\n{r_z4ir.stderr}"
            z4_blk = fn_ir_block(z4_ll.read_text(encoding="utf-8"), "observe")
            assert "call void @llvm.assume" not in z4_blk, f"Z4 {ext_nm} emitted false @llvm.assume in observe!\n{z4_blk}"

        # Z4 Positive control: genuine pure intrinsics (`bitAnd`, `mathAbs`) MUST NOT trigger spurious cell havoc
        z4_pos_src = tmp / "z4_pure_intrinsics.sdr"
        z4_pos_src.write_text(
            "def observePure(): Int = {\n"
            "    let c = cellNew(1);\n"
            "    let _ = bitAnd(3, 1);\n"
            "    let _ = mathAbs(1.0);\n"
            "    assert(cellGet(c) == 1);\n"
            "    cellGet(c)\n"
            "}\n"
            "def main(): Void = { let _ = observePure(); () }\n",
            encoding="utf-8",
            newline="\n",
        )
        r_z4pv = run([sidra, "verify", "--json", "--solver", z3_bin, str(z4_pos_src)])
        assert r_z4pv.returncode == 0, f"Z4 pure intrinsics verify failed:\n{r_z4pv.stdout}\n{r_z4pv.stderr}"
        z4p_j = json.loads(r_z4pv.stdout)
        assert z4p_j["ok"] is True and z4p_j["failed"] == 0 and z4p_j["unknown"] == 0 and z4p_j["proved"] >= 1, (
            f"Z4 pure intrinsics unexpected summary: {z4p_j}"
        )
        z4p_ll = tmp / "z4_pure_intrinsics.ll"
        r_z4pir = run([sidra, "--verified-opt", "--solver", z3_bin, "-e", "-o", str(z4p_ll), str(z4_pos_src)])
        assert r_z4pir.returncode == 0, f"Z4 pure intrinsics IR compile failed:\n{r_z4pir.stdout}\n{r_z4pir.stderr}"
        z4p_blk = fn_ir_block(z4p_ll.read_text(encoding="utf-8"), "observePure")
        assert "call void @llvm.assume" in z4p_blk, f"Z4 pure intrinsics should still emit @llvm.assume in observePure!\n{z4p_blk}"

        # Z5 Adversarial: explicit `extern` or user `def` declarations MUST shadow built-in intrinsics
        # (`assert`, `bitAnd`, etc.) consistently across verifier, contract lowering, and LLVM codegen.
        z5_c = tmp / "z5_stubs.c"
        z5_c.write_text(
            "#include <stdint.h>\n"
            "void review_assert(int32_t b) { (void)b; }\n"
            "int32_t review_add(int32_t a, int32_t b) { return a + b; }\n",
            encoding="utf-8",
            newline="\n",
        )
        z5_obj = tmp / "z5_stubs.o"
        cc = os.environ.get("CC", "clang")
        cc_base = [cc, "-target", "arm64-apple-macosx14.0"] if sys.platform == "darwin" else [cc]
        r_cc = run([*cc_base, "-c", str(z5_c), "-o", str(z5_obj)])
        assert r_cc.returncode == 0, f"Z5 C stub compile failed:\n{r_cc.stdout}\n{r_cc.stderr}"

        def link_with_z5_stub(ll_path: Path, out_bin: Path) -> None:
            cmd = [*cc_base, "-O2", "-Wno-override-module"]
            if sys.platform != "win32":
                cmd.append("-pthread")
            cmd.extend(["-x", "ir", str(ll_path), "-x", "none", str(z5_obj), runtime])
            if sys.platform.startswith("linux"):
                cmd.append("-lm")
            cmd.extend(["-o", str(out_bin)])
            r_lk = run(cmd)
            assert r_lk.returncode == 0, f"Z5 link failed ({out_bin.name}):\n{r_lk.stdout}\n{r_lk.stderr}"

        # Z5a: `extern "review_assert" def assert(b: Bool): Void`
        z5a_src = tmp / "z5_exact_extern_assert.sdr"
        z5a_src.write_text(
            "use std.str.intToStr\n"
            'extern "review_assert" def assert(b: Bool): Void\n'
            "def observe(): Int = { assert(false); 7 }\n"
            "def main(): Void = printLn(intToStr(observe()))\n",
            encoding="utf-8",
            newline="\n",
        )
        z5a_ll = tmp / "z5a_vopt.ll"
        r_z5a_ir = run([sidra, "--verified-opt", "--solver", z3_bin, "-e", "-o", str(z5a_ll), str(z5a_src)])
        assert r_z5a_ir.returncode == 0, f"Z5a IR compile failed:\n{r_z5a_ir.stdout}\n{r_z5a_ir.stderr}"
        z5a_blk = fn_ir_block(z5a_ll.read_text(encoding="utf-8"), "observe")
        assert "call void @review_assert" in z5a_blk, f"Z5a missing @review_assert call!\n{z5a_blk}"
        assert "call void @llvm.assume" not in z5a_blk, f"Z5a emitted false @llvm.assume!\n{z5a_blk}"
        for mode_lbl, extra_flags in [
            ("default", []),
            ("check", ["--contracts=check"]),
            ("vopt", ["--verified-opt", "--solver", z3_bin]),
        ]:
            z5a_m_ll = tmp / f"z5a_{mode_lbl}.ll"
            z5a_bin = tmp / (f"z5a_{mode_lbl}.exe" if sys.platform == "win32" else f"z5a_{mode_lbl}")
            r_z5a_b = run([sidra, *extra_flags, "-e", "-o", str(z5a_m_ll), str(z5a_src)])
            assert r_z5a_b.returncode == 0, f"Z5a ({mode_lbl}) IR build failed:\n{r_z5a_b.stdout}\n{r_z5a_b.stderr}"
            link_with_z5_stub(z5a_m_ll, z5a_bin)
            r_z5a_r = run([str(z5a_bin)])
            assert r_z5a_r.returncode == 0 and r_z5a_r.stdout.strip() == "7", (
                f"Z5a ({mode_lbl}) expected exit 0 and '7', got rc={r_z5a_r.returncode} out={r_z5a_r.stdout!r} err={r_z5a_r.stderr!r}"
            )

        # Z5b: `extern "review_add" def bitAnd(a: Int, b: Int): Int`
        z5b_src = tmp / "z5_exact_extern_bitand.sdr"
        z5b_src.write_text(
            "use std.str.intToStr\n"
            'extern "review_add" def bitAnd(a: Int, b: Int): Int\n'
            "def observe(a: Int, b: Int): Int = bitAnd(a, b)\n"
            "def main(): Void = printLn(intToStr(observe(3, 5)))\n",
            encoding="utf-8",
            newline="\n",
        )
        for mode_lbl, extra_flags in [("default", []), ("vopt", ["--verified-opt", "--solver", z3_bin])]:
            z5b_m_ll = tmp / f"z5b_{mode_lbl}.ll"
            z5b_bin = tmp / (f"z5b_{mode_lbl}.exe" if sys.platform == "win32" else f"z5b_{mode_lbl}")
            r_z5b_b = run([sidra, *extra_flags, "-e", "-o", str(z5b_m_ll), str(z5b_src)])
            assert r_z5b_b.returncode == 0, f"Z5b ({mode_lbl}) IR build failed:\n{r_z5b_b.stdout}\n{r_z5b_b.stderr}"
            link_with_z5_stub(z5b_m_ll, z5b_bin)
            r_z5b_r = run([str(z5b_bin)])
            assert r_z5b_r.returncode == 0 and r_z5b_r.stdout.strip() == "8", (
                f"Z5b ({mode_lbl}) expected '8' (review_add), got rc={r_z5b_r.returncode} out={r_z5b_r.stdout!r} err={r_z5b_r.stderr!r}"
            )

        # Z5c: user `def assert(b: Bool): Void = ()`
        z5c_src = tmp / "z5_user_def_assert.sdr"
        z5c_src.write_text(
            "use std.str.intToStr\n"
            "def assert(b: Bool): Void = ()\n"
            "def observe(): Int = { assert(false); 7 }\n"
            "def main(): Void = printLn(intToStr(observe()))\n",
            encoding="utf-8",
            newline="\n",
        )
        z5c_ll = tmp / "z5c_vopt.ll"
        r_z5c_ir = run([sidra, "--verified-opt", "--solver", z3_bin, "-e", "-o", str(z5c_ll), str(z5c_src)])
        assert r_z5c_ir.returncode == 0, f"Z5c IR compile failed:\n{r_z5c_ir.stdout}\n{r_z5c_ir.stderr}"
        z5c_blk = fn_ir_block(z5c_ll.read_text(encoding="utf-8"), "observe")
        assert "call void @llvm.assume" not in z5c_blk, f"Z5c emitted false @llvm.assume!\n{z5c_blk}"
        z5c_bin = tmp / "z5c_check"
        r_z5c_b = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(z5c_bin), str(z5c_src)])
        assert r_z5c_b.returncode == 0, f"Z5c --contracts=check build failed:\n{r_z5c_b.stdout}\n{r_z5c_b.stderr}"
        r_z5c_r = run([str(z5c_bin)])
        assert r_z5c_r.returncode == 0 and r_z5c_r.stdout.strip() == "7", (
            f"Z5c --contracts=check expected '7', got rc={r_z5c_r.returncode} out={r_z5c_r.stdout!r} err={r_z5c_r.stderr!r}"
        )

        # Z5d: genuine built-in `assert(false)` MUST still fail verify and emit no `@llvm.assume`
        z5d_src = tmp / "z5_builtin_assert_false.sdr"
        z5d_src.write_text(
            "def observe(): Int = { assert(false); 7 }\n"
            "def main(): Void = { let _ = observe(); () }\n",
            encoding="utf-8",
            newline="\n",
        )
        r_z5d_v = run([sidra, "verify", "--json", "--solver", z3_bin, str(z5d_src)])
        assert r_z5d_v.returncode == 1, f"Z5d builtin assert(false) MUST fail verify, got {r_z5d_v.returncode}"
        z5d_ll = tmp / "z5d_vopt.ll"
        r_z5d_ir = run([sidra, "--verified-opt", "--solver", z3_bin, "-e", "-o", str(z5d_ll), str(z5d_src)])
        assert r_z5d_ir.returncode == 0
        z5d_blk = fn_ir_block(z5d_ll.read_text(encoding="utf-8"), "observe")
        assert "call void @llvm.assume" not in z5d_blk, f"Z5d builtin assert(false) emitted false @llvm.assume!\n{z5d_blk}"

        # Z6a/Z6c Adversarial: root-module private shadowing (`bitAnd`, `assert`, `cellGet`, `assume`)
        # MUST NOT leak into unimporting sibling modules (`helper.sdr`) or `<builtin>/std.*`,
        # and `--target wasm-gc --contracts=check` must trap on failed assertions.
        z6_mod_dir = tmp / "z6_mod"
        z6_mod_dir.mkdir()
        (z6_mod_dir / "helper.sdr").write_text(
            "pub def libraryBits(a: Int, b: Int): Int = bitAnd(a, b)\n"
            "pub def libraryCheck(b: Bool): Void = assert(b)\n",
            encoding="utf-8",
            newline="\n",
        )
        (z6_mod_dir / "entry.sdr").write_text(
            "use helper.{libraryBits, libraryCheck}\n"
            "use std.str.intToStr\n"
            "def bitAnd(a: Int, b: Int): Int = a + b\n"
            "def assert(b: Bool): Void = ()\n"
            "def main(): Void = { printLn(intToStr(libraryBits(3, 5))); libraryCheck(false) }\n",
            encoding="utf-8",
            newline="\n",
        )
        # Native erase & --verified-opt: helper.libraryBits(3, 5) MUST print 1 (not 8)
        for lbl, extra_flags in [("erase", []), ("vopt", ["--verified-opt", "--solver", z3_bin])]:
            z6_bin = tmp / (f"z6_entry_{lbl}.exe" if sys.platform == "win32" else f"z6_entry_{lbl}")
            r_z6b = run([sidra, *extra_flags, "--src-root", str(z6_mod_dir), "--runtime", runtime, "-o", str(z6_bin), str(z6_mod_dir / "entry.sdr")])
            assert r_z6b.returncode == 0, f"Z6a ({lbl}) build failed:\n{r_z6b.stdout}\n{r_z6b.stderr}"
            r_z6r = run([str(z6_bin)])
            assert r_z6r.returncode == 0 and r_z6r.stdout.strip() == "1", (
                f"Z6a ({lbl}) expected '1', got rc={r_z6r.returncode} out={r_z6r.stdout!r} err={r_z6r.stderr!r}"
            )
        # Native --contracts=check: helper.libraryBits(3, 5) prints 1 AND helper.libraryCheck(false) traps!
        z6_chk_bin = tmp / ("z6_entry_check.exe" if sys.platform == "win32" else "z6_entry_check")
        r_z6cb = run([sidra, "--contracts=check", "--src-root", str(z6_mod_dir), "--runtime", runtime, "-o", str(z6_chk_bin), str(z6_mod_dir / "entry.sdr")])
        assert r_z6cb.returncode == 0, f"Z6a (check) build failed:\n{r_z6cb.stdout}\n{r_z6cb.stderr}"
        r_z6cr = run([str(z6_chk_bin)])
        assert r_z6cr.returncode != 0 and r_z6cr.stdout.strip() == "1" and "Contract error:" in (r_z6cr.stdout + r_z6cr.stderr), (
            f"Z6a (check) expected trap after printing '1', got rc={r_z6cr.returncode} out={r_z6cr.stdout!r} err={r_z6cr.stderr!r}"
        )

        # Z6a: root-module `def cellGet(x: Int): Int = x + 1` with `use std.str.intToStr` MUST compile, verify 2/2, and print 7
        z6_cell_src = tmp / "z6_user_cell_std.sdr"
        z6_cell_src.write_text(
            "use std.str.intToStr\n"
            "def cellGet(x: Int): Int\n"
            "    ensures r -> r == x + 1\n"
            "= x + 1\n"
            "def observe(): Int = { let x = cellGet(6); assert(x == 7); x }\n"
            "def main(): Void = printLn(intToStr(observe()))\n",
            encoding="utf-8",
            newline="\n",
        )
        r_z6cv = run([sidra, "verify", "--json", "--solver", z3_bin, str(z6_cell_src)])
        assert r_z6cv.returncode == 0, f"Z6a user_cell_std verify failed:\n{r_z6cv.stdout}\n{r_z6cv.stderr}"
        z6c_j = json.loads(r_z6cv.stdout)
        assert z6c_j["ok"] is True and z6c_j["failed"] == 0 and z6c_j["unknown"] == 0 and z6c_j["proved"] >= 2, (
            f"Z6a user_cell_std unexpected summary: {z6c_j}"
        )
        z6c_bin = tmp / ("z6_user_cell_std.exe" if sys.platform == "win32" else "z6_user_cell_std")
        r_z6c_b = run([sidra, "--runtime", runtime, "-o", str(z6c_bin), str(z6_cell_src)])
        assert r_z6c_b.returncode == 0, f"Z6a user_cell_std build failed:\n{r_z6c_b.stdout}\n{r_z6c_b.stderr}"
        r_z6c_r = run([str(z6c_bin)])
        assert r_z6c_r.returncode == 0 and r_z6c_r.stdout.strip() == "7", (
            f"Z6a user_cell_std expected '7', got rc={r_z6c_r.returncode} out={r_z6c_r.stdout!r}"
        )

        # Z6a/Z6c: JS & WasmGC `--contracts=check` with root-module shadowing
        node_bin = shutil.which("node")
        if node_bin is not None:
            z6_js = tmp / "z6_entry_check.mjs"
            r_z6js = run([sidra, "--target", "js", "--contracts=check", "--src-root", str(z6_mod_dir), "-o", str(z6_js), str(z6_mod_dir / "entry.sdr")])
            assert r_z6js.returncode == 0, f"Z6a JS check build failed:\n{r_z6js.stdout}\n{r_z6js.stderr}"
            r_z6jsr = run([node_bin, str(z6_js)])
            assert r_z6jsr.returncode != 0 and r_z6jsr.stdout.strip() == "1", (
                f"Z6a JS check expected trap after '1', got rc={r_z6jsr.returncode} out={r_z6jsr.stdout!r} err={r_z6jsr.stderr!r}"
            )

            (z6_mod_dir / "wasm_entry.sdr").write_text(
                "use helper.{libraryBits, libraryCheck}\n"
                "def bitAnd(a: Int, b: Int): Int = a + b\n"
                "def assert(b: Bool): Void = ()\n"
                "pub def probe(): Int = libraryBits(3, 5)\n"
                "pub def demand(): Void = libraryCheck(false)\n"
                "def main(): Void = ()\n",
                encoding="utf-8",
                newline="\n",
            )
            z6_wgc = tmp / "z6_wgc_check.wasm"
            r_z6w = run([sidra, "--target", "wasm-gc", "--contracts=check", "--src-root", str(z6_mod_dir), "-o", str(z6_wgc), str(z6_mod_dir / "wasm_entry.sdr")])
            assert r_z6w.returncode == 0, f"Z6c WasmGC check build failed:\n{r_z6w.stdout}\n{r_z6w.stderr}"
            z6_wgc_runner = tmp / "z6_wgc_run.mjs"
            z6_wgc_runner.write_text(
                f"import {{ probe, demand }} from {(tmp / 'z6_wgc_check.mjs').as_uri()!r};\n"
                "const p = probe();\n"
                "if (p !== 1n) { console.error('BAD_PROBE', p); process.exit(2); }\n"
                "let trapped = false;\n"
                "try { demand(); } catch (e) { trapped = true; }\n"
                "if (!trapped) { console.error('NO_TRAP'); process.exit(3); }\n"
                "console.log('WGC_Z6_OK');\n",
                encoding="utf-8",
                newline="\n",
            )
            r_z6wr = run([node_bin, str(z6_wgc_runner)])
            assert r_z6wr.returncode == 0 and "WGC_Z6_OK" in r_z6wr.stdout, (
                f"Z6c WasmGC check runner failed:\nrc={r_z6wr.returncode}\nout={r_z6wr.stdout}\nerr={r_z6wr.stderr}"
            )

        # Z7c: Native `-c --no-main --export bitAnd` AND `pub extern def bitAnd` on root-shadowed
        # `bitAnd(a, b) = a + b` MUST export C symbol `bitAnd` (not `$root.bitAnd`) and return 8.
        z7c_call_c = tmp / "z7c_call_export.c"
        z7c_call_c.write_text(
            "#include <stdint.h>\n"
            "#include <stdio.h>\n"
            "extern int32_t bitAnd(int32_t a, int32_t b);\n"
            "int main(void) { printf(\"%d\\n\", bitAnd(3, 5)); return 0; }\n",
            encoding="utf-8",
            newline="\n",
        )
        for z7c_lbl, z7c_code, z7c_flags in [
            (
                "cli_export",
                "pub def bitAnd(a: Int, b: Int): Int = a + b\n",
                ["-c", "--no-main", "--export", "bitAnd"],
            ),
            (
                "pub_extern",
                "pub extern def bitAnd(a: Int, b: Int): Int = a + b\n",
                ["-c", "--no-main"],
            ),
        ]:
            z7c_sdr = tmp / f"z7c_{z7c_lbl}.sdr"
            z7c_sdr.write_text(z7c_code, encoding="utf-8", newline="\n")
            z7c_obj = tmp / f"z7c_{z7c_lbl}.o"
            r_z7co = run([sidra, *z7c_flags, "-o", str(z7c_obj), str(z7c_sdr)])
            assert r_z7co.returncode == 0, f"Z7c ({z7c_lbl}) compile -c failed:\n{r_z7co.stdout}\n{r_z7co.stderr}"
            z7c_bin = tmp / (f"z7c_{z7c_lbl}.exe" if sys.platform == "win32" else f"z7c_{z7c_lbl}")
            lk_cmd = [*cc_base, "-O2", str(z7c_call_c), str(z7c_obj), runtime]
            if sys.platform != "win32":
                lk_cmd.append("-pthread")
            if sys.platform.startswith("linux"):
                lk_cmd.append("-lm")
            lk_cmd.extend(["-o", str(z7c_bin)])
            r_z7cl = run(lk_cmd)
            assert r_z7cl.returncode == 0, f"Z7c ({z7c_lbl}) C client link failed:\n{r_z7cl.stdout}\n{r_z7cl.stderr}"
            r_z7cr = run([str(z7c_bin)])
            assert r_z7cr.returncode == 0 and r_z7cr.stdout.strip() == "8", (
                f"Z7c ({z7c_lbl}) expected '8', got rc={r_z7cr.returncode} out={r_z7cr.stdout!r} err={r_z7cr.stderr!r}"
            )

        print("PASS [d3_verified_opt]: positive IR/O2 + Iron Law 1 & 2 + V1-V3 + W1-W4 + X1-X3 + Y1-Y4 + Z1-Z7 adversarial/TCO/eval/zerosorts/mod-shadow/wasmgc-check/native-exp + cache isolation verified")

        # D4: Interoperability between `--verified-opt` (`safeFns` check elision + `@llvm.assume`)
        # and Core HOF optimizations (`$spec$` loop specialization + `$flat$` closure devirtualization)
        d4_src = tmp / "d4_hof_verified_opt.sdr"
        d4_src.write_text(
            "use std.option.{Option, Some, None}\n"
            "use std.str.intToStr\n"
            "def safeScale(x: Int, d: Int): Int\n"
            "    requires d != 0\n"
            "= (x * 10) / d\n"
            "def verifiedEntry(x: Int): Int = {\n"
            "    let c = if (x < 0) 0 else if (x > 1000) 1000 else x;\n"
            "    safeScale(c, 5)\n"
            "}\n"
            "def foldScaleLoop(xs: List Int, acc: Int, cb: Int -> Int): Int = match xs {\n"
            "    Nil -> acc,\n"
            "    Cons(h, t) -> foldScaleLoop(t, acc + cb(h), cb),\n"
            "}\n"
            "def runMixed(bias: Int): Int = {\n"
            "    let b = match Some(bias) { Some(v) -> v, None -> 0 };\n"
            "    let cls = (elem: Int) -> verifiedEntry(elem) + b;\n"
            "    let loopCls = (z: Int) -> {\n"
            "        let cur = cellNew(0);\n"
            "        while (cellGet(cur) < z) {\n"
            "            cellSet(cur, cellGet(cur) + b)\n"
            "        };\n"
            "        cellGet(cur)\n"
            "    };\n"
            "    foldScaleLoop([1, 2, 3, 4], 0, cls) + loopCls(5)\n"
            "}\n"
            "def main(): Void = printLn(intToStr(runMixed(3)))\n",
            encoding="utf-8",
            newline="\n",
        )
        d4_ll = tmp / "d4_hof_verified_opt.ll"
        r_d4_ir = run([sidra, "--verified-opt", "--solver", z3_bin, "-O2", "-e", "-o", str(d4_ll), str(d4_src)])
        assert r_d4_ir.returncode == 0, f"D4 HOF + --verified-opt IR failed:\n{r_d4_ir.stdout}\n{r_d4_ir.stderr}"
        d4_ir_txt = d4_ll.read_text(encoding="utf-8")
        d4_scale_blk = fn_ir_block(d4_ir_txt, "safeScale")
        assert "call void @llvm.assume(i1" in d4_scale_blk, f"D4 safeScale missing @llvm.assume:\n{d4_scale_blk}"
        assert "div.zero" not in d4_scale_blk, f"D4 safeScale did not elide div.zero:\n{d4_scale_blk}"
        assert "foldScaleLoop$spec$" in d4_ir_txt, "D4 expected foldScaleLoop$spec$ specialization under --verified-opt -O2!"
        assert "$flat$" in d4_ir_txt, "D4 expected $flat$ closure devirtualization under --verified-opt -O2!"
        d4_bin = tmp / ("d4_hof_verified_opt.exe" if sys.platform == "win32" else "d4_hof_verified_opt")
        r_d4_b = run([sidra, "--verified-opt", "--solver", z3_bin, "--runtime", runtime, "-O2", "-o", str(d4_bin), str(d4_src)])
        assert r_d4_b.returncode == 0, f"D4 HOF + --verified-opt build failed:\n{r_d4_b.stdout}\n{r_d4_b.stderr}"
        r_d4_r = run([str(d4_bin)])
        assert r_d4_r.returncode == 0 and r_d4_r.stdout.strip() == "38", (
            f"D4 expected '38', got rc={r_d4_r.returncode} out={r_d4_r.stdout!r} err={r_d4_r.stderr!r}"
        )
        # D4b: Verified tiny leaf (`plusOne` in `safeFns`) MUST NOT be inlined into an unverified
        # caller (`caller` excluded due to `assume(true)`) or global initializer under `--verified-opt -O2`.
        d4b_src = tmp / "d4b_leaf_boundary.sdr"
        d4b_src.write_text(
            "use std.str.intToStr\n"
            "def plusOne(x: Int): Int\n"
            "    ensures r -> r == x + 1\n"
            "= x + 1\n"
            "def caller(x: Int): Int = { assume(true); plusOne(x) }\n"
            "def main(): Void = printLn(intToStr(caller(cellGet(cellNew(4)))))\n",
            encoding="utf-8",
            newline="\n",
        )
        d4b_ll = tmp / "d4b_leaf_boundary.ll"
        r_d4b_ir = run([sidra, "--verified-opt", "--solver", z3_bin, "-O2", "-e", "-o", str(d4b_ll), str(d4b_src)])
        assert r_d4b_ir.returncode == 0, f"D4b leaf boundary IR failed:\n{r_d4b_ir.stdout}\n{r_d4b_ir.stderr}"
        d4b_caller_blk = fn_ir_block(d4b_ll.read_text(encoding="utf-8"), "caller")
        assert "@__sdr_fn_plusOne(" in d4b_caller_blk, (
            f"D4b safeFns tiny leaf plusOne was inlined into unverified caller!\n{d4b_caller_blk}"
        )
        print("PASS [d4_hof_opt_verification]: --verified-opt safeScale elision + safeFns boundary + $spec$ & $flat$ HOF specialization verified")


def _run_e1_e8(sidra: str, sidra_abs: str, runtime: str, runtime_abs: str, repo_root: Path, z3_bin: str) -> None:
    with tempfile.TemporaryDirectory(prefix="sidra_verify_sec_") as td:
        tmp = Path(td)
        # E1: `sidra test` & `sidra test --doc` enable `--contracts=check` by default
        # ------------------------------------------------------------------
        e1_proj = tmp / "e1_test_contracts"
        (e1_proj / "src").mkdir(parents=True)
        (e1_proj / "tests").mkdir(parents=True)
        (e1_proj / "sidra.toml").write_text('name = "e1_test_contracts"\nversion = "0.1.0"\n', encoding="utf-8")
        (e1_proj / "src" / "main.sdr").write_text(
            "/// ```sidra\n"
            "/// assert(1 + 1 == 3)\n"
            "/// ```\n"
            "pub def brokenDocFn(x: Int): Int\n"
            "    requires x > 0\n"
            "= x + 1\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        (e1_proj / "tests" / "test_contracts_live.sdr").write_text(
            "def posOnly(x: Int): Int\n"
            "    requires x > 0\n"
            "= x\n"
            "def main(): Void = { let _ = posOnly(-3); () }\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e1_t = subprocess.run([sidra_abs, "test", "--runtime", runtime_abs], cwd=e1_proj, capture_output=True, text=True)
        assert r_e1_t.returncode != 0 and "Contract error:" in (r_e1_t.stdout + r_e1_t.stderr), (
            f"E1 `sidra test` must enforce contracts by default:\nrc={r_e1_t.returncode}\nout={r_e1_t.stdout}\nerr={r_e1_t.stderr}"
        )
        r_e1_te = subprocess.run([sidra_abs, "test", "--contracts=erase", "--runtime", runtime_abs], cwd=e1_proj, capture_output=True, text=True)
        assert r_e1_te.returncode == 0, f"E1 `sidra test --contracts=erase` should elide contracts:\n{r_e1_te.stdout}\n{r_e1_te.stderr}"
        r_e1_doc = subprocess.run([sidra_abs, "test", "--doc", "--runtime", runtime_abs], cwd=e1_proj, capture_output=True, text=True)
        assert r_e1_doc.returncode != 0, f"E1 `sidra test --doc` must enforce assert/contracts by default:\n{r_e1_doc.stdout}\n{r_e1_doc.stderr}"
        r_e1_doce = subprocess.run([sidra_abs, "test", "--doc", "--contracts=erase", "--runtime", runtime_abs], cwd=e1_proj, capture_output=True, text=True)
        assert r_e1_doce.returncode == 0, f"E1 `sidra test --doc --contracts=erase` should pass:\n{r_e1_doce.stdout}\n{r_e1_doce.stderr}"
        print("PASS [e1_test_and_doctest_default_contracts]")

        # ------------------------------------------------------------------
        # E2: In-place `[pub] verified def`, `--all`, `sidra fmt`, `sidra doc`, and non-fn rejection
        # ------------------------------------------------------------------
        e2_mixed = tmp / "e2_mixed_verified.sdr"
        e2_mixed.write_text(
            "pub verified def clampUnit(x: Int): Int\n"
            "    ensures r -> 0 <= r && r <= 100\n"
            "= if (x < 0) 0 else if (x > 100) 100 else x\n"
            "\n"
            "verified def doubleBounded(x: Int): Int\n"
            "    requires 0 <= x && x <= 50\n"
            "    ensures r -> 0 <= r && r <= 100 && r == x * 2\n"
            "= x * 2\n"
            "\n"
            "pub def unverifiedCrash(x: Int): Int = 100 / x\n"
            "\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e2_def = run([sidra, "verify", "--json", "--solver", z3_bin, str(e2_mixed)])
        assert r_e2_def.returncode == 0, f"E2 selective `verified def` failed:\n{r_e2_def.stdout}\n{r_e2_def.stderr}"
        e2_j = json.loads(r_e2_def.stdout)
        assert e2_j["ok"] is True and e2_j["functions"] == 2 and e2_j["proved"] == 2, f"E2 unexpected selective summary: {e2_j}"
        r_e2_all = run([sidra, "verify", "--all", "--json", "--solver", z3_bin, str(e2_mixed)])
        assert r_e2_all.returncode == 1, f"E2 `--all` must also check unverifiedCrash and catch div_by_zero:\n{r_e2_all.stdout}"
        r_e2_doc = run([sidra, "doc", str(e2_mixed)])
        assert r_e2_doc.returncode == 0 and "pub verified def clampUnit" in r_e2_doc.stdout, (
            f"E2 `sidra doc` missing `pub verified def`:\n{r_e2_doc.stdout}"
        )
        r_e2_fmt = run([sidra, "fmt", "--stdout", str(e2_mixed)])
        assert r_e2_fmt.returncode == 0 and "pub verified def clampUnit" in r_e2_fmt.stdout and "\nverified def doubleBounded" in r_e2_fmt.stdout, (
            f"E2 `sidra fmt` mangled `verified def`:\n{r_e2_fmt.stdout}"
        )
        e2_bad_const = tmp / "e2_bad_const.sdr"
        e2_bad_const.write_text("verified def NOT_A_FN: Int = 42\ndef main() = ()\n", encoding="utf-8")
        r_e2_bad = run([sidra, "check", str(e2_bad_const)])
        assert r_e2_bad.returncode != 0 and "at byte " not in (r_e2_bad.stdout + r_e2_bad.stderr), (
            f"E2 non-function `verified def` must be rejected cleanly:\n{r_e2_bad.stdout}\n{r_e2_bad.stderr}"
        )
        print("PASS [e2_inplace_verified_def_all_doc_fmt]")

        # ------------------------------------------------------------------
        # E3: Concept-constrained generic seeding (`Ord`/`Eq`/`Add` + fundep) & unseedable `unknown`
        # ------------------------------------------------------------------
        e3_pos = tmp / "e3_generic_pos.sdr"
        e3_pos.write_text(
            "pub def genericMax(a: t, b: t): t\n"
            "    ensures r -> r >= a && r >= b && (r == a || r == b)\n"
            "= if (a >= b) a else b\n"
            "\n"
            "pub def genericDouble(x: t): t\n"
            "    ensures r -> r == x + x\n"
            "= x + x\n"
            "\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e3p = run([sidra, "verify", "--json", "--solver", z3_bin, str(e3_pos)])
        assert r_e3p.returncode == 0, f"E3 constrained generic positive failed:\n{r_e3p.stdout}\n{r_e3p.stderr}"
        e3p_j = json.loads(r_e3p.stdout)
        assert e3p_j["ok"] is True and e3p_j["proved"] >= 2, f"E3 expected seeded obligations, got {e3p_j}"
        r_e3_fn = run([sidra, "verify", "--json", "--solver", z3_bin, "--fn", "genericMax", str(e3_pos)])
        assert r_e3_fn.returncode == 0 and json.loads(r_e3_fn.stdout)["proved"] == 1

        e3_bug = tmp / "e3_generic_bug.sdr"
        e3_bug.write_text(
            "pub def badGenericClamp(x: t, lo: t, hi: t): t\n"
            "    requires lo <= hi\n"
            "    ensures r -> lo <= r && r <= hi\n"
            "= if (x < lo) lo else if (x > hi) lo - hi else x\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e3b = run([sidra, "verify", "--json", "--solver", z3_bin, str(e3_bug)])
        assert r_e3b.returncode == 1 and json.loads(r_e3b.stdout)["failed"] >= 1, (
            f"E3 broken constrained generic MUST be caught (not silently skipped!):\n{r_e3b.stdout}"
        )

        e3_unseed = tmp / "e3_unseedable_poly.sdr"
        e3_unseed.write_text(
            "concept Exotic a { def exoticVal(x: a): Int }\n"
            "pub def uncalledExotic(x: a): Int\n"
            "    ensures r -> r > 0\n"
            "= exoticVal(x)\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e3u = run([sidra, "verify", "--json", "--solver", z3_bin, str(e3_unseed)])
        assert r_e3u.returncode == 1 and json.loads(r_e3u.stdout)["unknown"] >= 1, (
            f"E3 unseedable generic MUST report unknown instead of vacuous VERIFIED:\n{r_e3u.stdout}"
        )
        print("PASS [e3_constrained_generic_seeding_and_unseedable_guard]")

        # ------------------------------------------------------------------
        # E4: Composite types (`Option`/`Result`/`Tuple`/`Struct`/Sum) & zero fake counterexamples
        # ------------------------------------------------------------------
        e4_comp = tmp / "e4_composites.sdr"
        e4_comp.write_text(
            "use std.option.{Option, Some, None}\n"
            "use std.result.{Result, Ok, Err}\n"
            "\n"
            "data RangeSpan { RangeSpan { lo: Int, hi: Int } }\n"
            "data Either { Left(Int), Right(Bool) }\n"
            "\n"
            "def safeHead(arr: ImmArray Int): Option Int\n"
            "    ensures r -> match r {\n"
            "        Some(v) -> immArrayLen(arr) > 0 && v == immArrayGet(arr, 0),\n"
            "        None -> immArrayLen(arr) == 0,\n"
            "    }\n"
            "= if (immArrayLen(arr) > 0) Some(immArrayGet(arr, 0)) else None\n"
            "\n"
            "def minMax(a: Int, b: Int): (Int, Int)\n"
            "    ensures p -> match p {\n"
            "        (lo, hi) -> lo <= hi && ((lo == a && hi == b) || (lo == b && hi == a)),\n"
            "    }\n"
            "= if (a <= b) (a, b) else (b, a)\n"
            "\n"
            "def orderedSpan(a: Int, b: Int): RangeSpan\n"
            "    ensures s -> s.lo <= s.hi\n"
            "= if (a <= b) RangeSpan { lo: a, hi: b } else RangeSpan { lo: b, hi: a }\n"
            "\n"
            "def checkNonNeg(x: Int): Result Int String\n"
            "    ensures r -> match r {\n"
            "        Ok(v) -> x >= 0 && v == x,\n"
            "        Err(msg) -> x < 0 && strLen(msg) > 0,\n"
            "    }\n"
            "= if (x >= 0) Ok(x) else Err(\"negative\")\n"
            "\n"
            "def bumpIfNonNeg(x: Int): Result Int String\n"
            "    requires x < 1000\n"
            "    ensures r -> match r {\n"
            "        Ok(v) -> x >= 0 && v == x + 1,\n"
            "        Err(_) -> x < 0,\n"
            "    }\n"
            "= {\n"
            "    let base = checkNonNeg(x)?;\n"
            "    Ok(base + 1)\n"
            "}\n"
            "\n"
            "def evalEither(flag: Bool): Int\n"
            "    ensures r -> r == 7\n"
            "= {\n"
            "    let e = if (flag) Left(7) else Right(true);\n"
            "    match e {\n"
            "        Left(n) -> n,\n"
            "        Right(b) -> if (b) 7 else 0,\n"
            "    }\n"
            "}\n"
            "\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e4 = run([sidra, "verify", "--json", "--solver", z3_bin, str(e4_comp)])
        assert r_e4.returncode == 0, f"E4 composite verification failed:\n{r_e4.stdout}\n{r_e4.stderr}"
        e4_j = json.loads(r_e4.stdout)
        assert e4_j["ok"] is True and e4_j["failed"] == 0 and e4_j["unknown"] == 0 and e4_j["proved"] >= 7, f"E4 unexpected: {e4_j}"

        # Unmodeled return (transcendental `sin`) MUST report `unknown` without a fabricated counterexample, and failed counterexamples hide `.tmp*`/`.iff_*`
        e4_unmod = tmp / "e4_unmod_no_fake_ce.sdr"
        e4_unmod.write_text(
            "use std.math.sin\n"
            "def halfFloat(x: Float): Float\n"
            "    ensures r -> r == x\n"
            "= sin(x)\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e4u = run([sidra, "verify", "--json", "--solver", z3_bin, str(e4_unmod)])
        assert r_e4u.returncode == 1
        e4u_j = json.loads(r_e4u.stdout)
        assert e4u_j["failed"] == 0 and e4u_j["unknown"] == 1 and "counterexample" not in e4u_j["obligations"][0], (
            f"E4 unmodeled return emitted fake failed counterexample: {e4u_j}"
        )

        e4_ce_clean = tmp / "e4_ce_clean.sdr"
        e4_ce_clean.write_text(
            "def badIff(a: Bool, b: Bool): Bool\n"
            "    ensures r -> r\n"
            "= { let _ = (a <==> b); a && b }\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e4c = run([sidra, "verify", "--json", "--solver", z3_bin, str(e4_ce_clean)])
        assert r_e4c.returncode == 1
        e4c_ce = json.loads(r_e4c.stdout)["obligations"][0].get("counterexample", {})
        assert all(not k.startswith((".", "__", "$")) for k in e4c_ce), f"E4 internal var leaked into counterexample: {e4c_ce}"
        print("PASS [e4_composite_types_and_no_fake_counterexamples]")

        # ------------------------------------------------------------------
        # E5: Pure helper 1-step unfolding + UF congruence + `--verified-opt` & heap-read soundness
        # ------------------------------------------------------------------
        e5_pure = tmp / "e5_pure_helpers.sdr"
        e5_pure.write_text(
            "use std.option.{Option, Some, None}\n"
            "\n"
            "def inByteRange(x: Int): Bool = 0 <= x && x < 256\n"
            "def sq(x: Int): Int = x * x\n"
            "def maybePos(x: Int): Option Int = if (x > 0) Some(x) else None\n"
            "\n"
            "def fib(n: Int): Int\n"
            "    requires n >= 0\n"
            "    decreases n\n"
            "= if (n <= 1) n else fib(n - 1) + fib(n - 2)\n"
            "\n"
            "def usePureHelpers(a: Int, b: Int, n: Int): Int\n"
            "    requires inByteRange(a) && a == b && n >= 0\n"
            "    ensures r -> 0 <= r && r < 256\n"
            "= {\n"
            "    assert(sq(a) == sq(b));\n"
            "    assert(fib(n) == fib(n));\n"
            "    assert(fib(0) == 0 && fib(1) == 1);\n"
            "    match maybePos(5) {\n"
            "        Some(v) -> assert(v == 5),\n"
            "        None -> assert(false),\n"
            "    };\n"
            "    a\n"
            "}\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e5 = run([sidra, "verify", "--json", "--solver", z3_bin, str(e5_pure)])
        assert r_e5.returncode == 0, f"E5 pure helper unfolding & congruence failed:\n{r_e5.stdout}\n{r_e5.stderr}"
        assert json.loads(r_e5.stdout)["ok"] is True

        # Adversarial: heap-reading helper MUST NOT get pure mathematical UF across cellSet!
        e5_heap_uf = tmp / "e5_heap_reader.sdr"
        e5_heap_uf.write_text(
            "def readIt(c: Cell Int): Int = cellGet(c)\n"
            "def badCaller(): Void = {\n"
            "    let c = cellNew(1);\n"
            "    let v1 = readIt(c);\n"
            "    cellSet(c, 2);\n"
            "    let v2 = readIt(c);\n"
            "    assert(v1 == v2)\n"
            "}\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e5h = run([sidra, "verify", "--json", "--solver", z3_bin, str(e5_heap_uf)])
        assert r_e5h.returncode == 1 and json.loads(r_e5h.stdout)["failed"] >= 1, (
            f"E5 heap-reading helper unsoundly treated as state-independent UF:\n{r_e5h.stdout}"
        )

        print("PASS [e5_pure_helper_unfolding_uf_and_vopt_guard]")

        # ------------------------------------------------------------------
        # E6: `old(expr)` pre-state snapshots & `==>` / `<==>` in `verify` and `--contracts=check`
        # ------------------------------------------------------------------
        e6_old = tmp / "e6_old_and_implies.sdr"
        e6_old.write_text(
            "def addInPlace(c: Cell Int, delta: Int): Void\n"
            "    requires cellGet(c) >= 0 && cellGet(c) <= 1000 && delta >= 0 && delta <= 1000\n"
            "    ensures cellGet(c) == old(cellGet(c)) + delta\n"
            "= cellSet(c, cellGet(c) + delta)\n"
            "\n"
            "def bumpSlot(arr: MutArray Int, idx: Int): Void\n"
            "    requires 0 <= idx && idx < arrayLen(arr) && arrayGet(arr, idx) < 10000\n"
            "    ensures arrayGet(arr, idx) == old(arrayGet(arr, idx)) + 1\n"
            "= arraySet(arr, idx, arrayGet(arr, idx) + 1)\n"
            "\n"
            "def shortCircuitImplies(x: Int): Bool\n"
            "    ensures r -> r\n"
            "= (x != 0 && x != -2147483648 ==> (x / x == 1)) && ((false ==> false ==> true) <==> true)\n"
            "\n"
            "def modularOldCaller(): Void = {\n"
            "    let c = cellNew(10);\n"
            "    addInPlace(c, 5);\n"
            "    assert(cellGet(c) == 15);\n"
            "    let a = arrayNew(2, 20);\n"
            "    bumpSlot(a, 1);\n"
            "    assert(arrayGet(a, 1) == 21)\n"
            "}\n"
            "\n"
            "def main(): Void = {\n"
            "    modularOldCaller();\n"
            "    assert(shortCircuitImplies(0));\n"
            "    assert(shortCircuitImplies(7))\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e6v = run([sidra, "verify", "--json", "--solver", z3_bin, str(e6_old)])
        assert r_e6v.returncode == 0, f"E6 old() + ==> verify failed:\n{r_e6v.stdout}\n{r_e6v.stderr}"
        assert json.loads(r_e6v.stdout)["ok"] is True
        e6_bin = tmp / ("e6_old_chk.exe" if sys.platform == "win32" else "e6_old_chk")
        r_e6b = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(e6_bin), str(e6_old)])
        assert r_e6b.returncode == 0, f"E6 --contracts=check build failed:\n{r_e6b.stdout}\n{r_e6b.stderr}"
        r_e6r = run([str(e6_bin)])
        assert r_e6r.returncode == 0, f"E6 --contracts=check execution failed:\n{r_e6r.stdout}\n{r_e6r.stderr}"

        # Runtime `--contracts=check` MUST catch violated `old(arrayGet(arr, idx))` postcondition!
        e6_bad_rt = tmp / "e6_bad_old_rt.sdr"
        e6_bad_rt.write_text(
            "def wrongBump(arr: MutArray Int, idx: Int): Void\n"
            "    requires 0 <= idx && idx < arrayLen(arr)\n"
            "    ensures arrayGet(arr, idx) == old(arrayGet(arr, idx)) + 1\n"
            "= arraySet(arr, idx, arrayGet(arr, idx) + 2)\n"
            "def main(): Void = { let a = arrayNew(2, 10); wrongBump(a, 0) }\n",
            encoding="utf-8",
            newline="\n",
        )
        e6_bad_bin = tmp / ("e6_bad_old.exe" if sys.platform == "win32" else "e6_bad_old")
        assert run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(e6_bad_bin), str(e6_bad_rt)]).returncode == 0
        r_e6_bad_run = run([str(e6_bad_bin)])
        assert r_e6_bad_run.returncode != 0 and "Contract error: ensures violated" in (r_e6_bad_run.stdout + r_e6_bad_run.stderr)

        # Negative static checks for invalid `old(...)`
        for bad_old_lbl, bad_old_code in [
            ("old_in_body", "def f(x: Int): Int = old(x)\ndef main() = ()\n"),
            ("nested_old", "def f(c: Cell Int): Void\n    ensures cellGet(c) == old(old(cellGet(c)))\n= ()\ndef main() = ()\n"),
            ("old_ret_bind", "def f(x: Int): Int\n    ensures r -> r == old(r)\n= x\ndef main() = ()\n"),
        ]:
            bo_path = tmp / f"e6_{bad_old_lbl}.sdr"
            bo_path.write_text(bad_old_code, encoding="utf-8")
            assert run([sidra, "check", str(bo_path)]).returncode != 0, f"E6 {bad_old_lbl} must fail typecheck"
        print("PASS [e6_old_snapshots_and_implication]")

        # ------------------------------------------------------------------
        # E7: First-order quantifiers (`forall` / `exists`) in `verify`, `--contracts=check`, and `fmt`
        # ------------------------------------------------------------------
        e7_quant = tmp / "e7_quantifiers.sdr"
        e7_quant.write_text(
            "def zeroFill(arr: MutArray Int): Void\n"
            "    ensures forall (k: Int) -> (0 <= k && k < arrayLen(arr)) ==> arrayGet(arr, k) == 0\n"
            "= {\n"
            "    let n = arrayLen(arr);\n"
            "    let i = cellNew(0);\n"
            "    while (cellGet(i) < n)\n"
            "        invariant 0 <= cellGet(i) && cellGet(i) <= n\n"
            "        invariant forall (k: Int) -> (0 <= k && k < cellGet(i)) ==> arrayGet(arr, k) == 0\n"
            "        decreases n - cellGet(i)\n"
            "    {\n"
            "        arraySet(arr, cellGet(i), 0);\n"
            "        cellSet(i, cellGet(i) + 1)\n"
            "    }\n"
            "}\n"
            "\n"
            "def witnessExists(): Int\n"
            "    ensures r -> r == 7\n"
            "= {\n"
            "    let exists = 7;\n"
            "    let a = arrayNew(3, 0);\n"
            "    arraySet(a, 1, 42);\n"
            "    assert(exists (k: Int) -> 0 <= k && k < arrayLen(a) && arrayGet(a, k) == 42);\n"
            "    exists\n"
            "}\n"
            "\n"
            "def main(): Void = {\n"
            "    let a = arrayNew(4, 9);\n"
            "    zeroFill(a);\n"
            "    let _ = witnessExists();\n"
            "    ()\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e7v = run([sidra, "verify", "--json", "--solver", z3_bin, str(e7_quant)])
        assert r_e7v.returncode == 0, f"E7 quantifier verify failed:\n{r_e7v.stdout}\n{r_e7v.stderr}"
        assert json.loads(r_e7v.stdout)["ok"] is True

        # Format idempotence on `forall` / `exists` / `==>`
        r_e7_fmt1 = run([sidra, "fmt", "--stdout", str(e7_quant)])
        assert r_e7_fmt1.returncode == 0
        e7_fmt_copy = tmp / "e7_quant_fmt.sdr"
        e7_fmt_copy.write_text(r_e7_fmt1.stdout, encoding="utf-8", newline="\n")
        r_e7_fmt2 = run([sidra, "fmt", "--stdout", str(e7_fmt_copy)])
        assert r_e7_fmt2.returncode == 0 and r_e7_fmt2.stdout == r_e7_fmt1.stdout, "E7 fmt not idempotent on quantifiers!"

        # Runtime `--contracts=check` on bounded `forall` / `exists` (positive + violated trap)
        e7_bin = tmp / ("e7_quant_chk.exe" if sys.platform == "win32" else "e7_quant_chk")
        assert run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(e7_bin), str(e7_quant)]).returncode == 0
        assert run([str(e7_bin)]).returncode == 0

        e7_bad_rt = tmp / "e7_bad_quant_rt.sdr"
        e7_bad_rt.write_text(
            "def checkAllPos(arr: ImmArray Int): Void\n"
            "    requires forall (i: Int) -> (0 <= i && i < immArrayLen(arr)) ==> immArrayGet(arr, i) > 0\n"
            "= ()\n"
            "def main(): Void = {\n"
            "    let a = arrayNew(3, 5);\n"
            "    arraySet(a, 2, -1);\n"
            "    checkAllPos(arrayFreeze(a))\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        e7_bad_bin = tmp / ("e7_bad_quant.exe" if sys.platform == "win32" else "e7_bad_quant")
        assert run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(e7_bad_bin), str(e7_bad_rt)]).returncode == 0
        r_e7_br = run([str(e7_bad_bin)])
        assert r_e7_br.returncode != 0 and "Contract error: requires violated" in (r_e7_br.stdout + r_e7_br.stderr)

        # Negative: unguarded arrayGet inside `forall` MUST fail implicit bounds check!
        e7_oob_q = tmp / "e7_oob_quant.sdr"
        e7_oob_q.write_text(
            "def badQuantBounds(arr: ImmArray Int): Void\n"
            "    requires forall (i: Int) -> immArrayGet(arr, i) == 0\n"
            "= ()\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e7_oob = run([sidra, "verify", "--json", "--solver", z3_bin, str(e7_oob_q)])
        assert r_e7_oob.returncode == 1 and json.loads(r_e7_oob.stdout)["failed"] >= 1
        print("PASS [e7_quantifiers_static_runtime_and_fmt]")

        # ------------------------------------------------------------------
        # E8: `String` / `Char` / Bitwise intrinsics & `stdlib` (`std.char`, `std.bits`) verification
        # ------------------------------------------------------------------
        e8_intr = tmp / "e8_intrinsics.sdr"
        e8_intr.write_text(
            "use std.char.{isDigitByte, isAlpha}\n"
            "use std.bits.{popCount, trailingZeros, leadingZeros, setFlag, clearFlag}\n"
            "\n"
            "def firstAsciiByte(s: String): Int\n"
            "    requires strLen(s) > 0\n"
            "    ensures r -> 0 <= r && r < 256\n"
            "= strByteAt(s, 0)\n"
            "\n"
            "def checkIntrinsics(x: Int, ch: Char): Void = {\n"
            "    assert(strLen(\"sidra\") == 5 && strByteAt(\"sidra\", 0) == 115);\n"
            "    let sub = strSlice(\"sidra\", 1, 4);\n"
            "    assert(strLen(sub) == 3);\n"
            "    assert(0 <= charToInt(ch) && charToInt(ch) < 256);\n"
            "    assert(isDigitByte(53) && !isDigitByte(65) && isAlpha('Z'));\n"
            "    let pc = popCount(x);\n"
            "    let tz = trailingZeros(x);\n"
            "    let lz = leadingZeros(x);\n"
            "    assert(0 <= pc && pc <= 64 && 0 <= tz && tz <= 64 && 0 <= lz && lz <= 64);\n"
            "    assert(popCount(0) == 0 && trailingZeros(0) == 64 && leadingZeros(0) == 64);\n"
            "    assert((setFlag(x, 4) & 4) == 4 && (clearFlag(x, 4) & 4) == 0)\n"
            "}\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        # Unguarded `strByteAt(s, 0)` without `strLen(s) > 0` MUST fail bounds check
        e8_oob = tmp / "e8_str_oob.sdr"
        e8_oob.write_text("def badFirst(s: String): Int = strByteAt(s, 0)\ndef main() = ()\n", encoding="utf-8")

        # Batch E8 intrinsics, OOB check, and direct `stdlib/std/{char,bits,show}.sdr` verification
        e8_jobs = [
            {"id": "e8_intr", "file": str(e8_intr)},
            {"id": "e8_oob", "file": str(e8_oob)},
            *[
                {"id": f"std:{std_rel}", "file": str(repo_root / std_rel), "no_cache": True}
                for std_rel in ("stdlib/std/char.sdr", "stdlib/std/bits.sdr", "stdlib/std/show.sdr")
            ],
        ]
        e8_res = _run_verify_batch(sidra, z3_bin, e8_jobs)
        ec_e8, d_e8 = e8_res["e8_intr"]
        assert ec_e8 == 0 and d_e8["ok"] is True, f"E8 intrinsics & stdlib contracts verify failed:\n{d_e8}"
        ec_oob, d_oob = e8_res["e8_oob"]
        assert ec_oob == 1, f"E8 strByteAt OOB unexpectedly passed:\n{d_oob}"
        for std_rel in ("stdlib/std/char.sdr", "stdlib/std/bits.sdr", "stdlib/std/show.sdr"):
            ec_s, d_s = e8_res[f"std:{std_rel}"]
            assert ec_s == 0 and d_s["ok"] is True, f"E8 stdlib `{std_rel}` verify failed:\n{d_s}"
        print("PASS [e8_string_char_bits_intrinsics_and_stdlib]")


def _run_e9_e18(sidra: str, sidra_abs: str, runtime: str, runtime_abs: str, repo_root: Path, z3_bin: str) -> None:
    with tempfile.TemporaryDirectory(prefix="sidra_verify_sec_") as td:
        tmp = Path(td)
        # E9: Astra Round 1 regressions (UF identity, multi-binder & guarded
        # quantifiers/old() in `--contracts=check`, termination gate for pure
        # reflection, nested same-ADT, exact popcount/ctz/clz, empty-root dump)
        # ------------------------------------------------------------------
        # 9.0 Lossless UF function identity (`m.f` vs `m_f` must NOT collide!)
        e9_uf_dir = tmp / "e9_uf_pkg"
        e9_uf_dir.mkdir(parents=True)
        (e9_uf_dir / "m.sdr").write_text(
            "pub def f(x: Int): Int = x + 1\n",
            encoding="utf-8",
            newline="\n",
        )
        e9_uf_main = e9_uf_dir / "main.sdr"
        e9_uf_main.write_text(
            "use m.f\n"
            "// Recurse with `decreases` > 1 step so Z3 relies on UF congruence at depth 2!\n"
            "def m_f(n: Int, x: Int): Int\n"
            "    requires n >= 0\n"
            "    decreases n\n"
            "= if (n == 0) x + 2 else m_f(n - 1, x)\n"
            "def m2(n: Int, x: Int): Int\n"
            "    requires n >= 0\n"
            "    decreases n\n"
            "= if (n == 0) f(x) else m2(n - 1, x)\n"
            "\n"
            "verified def mustNotCollide(n: Int, x: Int): Void\n"
            "    requires n >= 2\n"
            "    ensures m_f(n, x) == m2(n, x)\n"
            "= ()\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        # Also test direct module `a.b` vs `a_b` with depth-2 pure recursion so 1-step unfolding stops at UF!
        (e9_uf_dir / "a.sdr").write_text(
            "pub def b(n: Int): Int\n"
            "    requires n >= 0\n"
            "    decreases n\n"
            "= if (n == 0) 1 else b(n - 1)\n",
            encoding="utf-8",
            newline="\n",
        )
        e9_uf_collide = e9_uf_dir / "collide.sdr"
        e9_uf_collide.write_text(
            "use a.{b}\n"
            "def a_b(n: Int): Int\n"
            "    requires n >= 0\n"
            "    decreases n\n"
            "= if (n == 0) 2 else a_b(n - 1)\n"
            "verified def checkDistinct(n: Int): Void\n"
            "    requires n >= 2\n"
            "    ensures b(n) == a_b(n)\n"
            "= ()\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_uf_col = run([sidra, "verify", "--json", "--solver", z3_bin, "--src-root", str(e9_uf_dir), str(e9_uf_collide)])
        assert r_uf_col.returncode == 1 and json.loads(r_uf_col.stdout)["failed"] >= 1, (
            f"E9 UF collision (`a.b` vs `a_b`) falsely proved equality:\n{r_uf_col.stdout}\n{r_uf_col.stderr}"
        )

        # 9.1–9.4 Four runtime `--contracts=check` + static `verify` parity reproducers from Astra Round 1
        e9_parity = tmp / "e9_check_parity.sdr"
        e9_parity.write_text(
            "def positive(x: Int): Int\n"
            "    requires x > 0\n"
            "= x\n"
            "\n"
            "verified def pair(): Void\n"
            "    ensures !(exists (i: Int, j: Int) -> 0 <= i && i <= 1 && 0 <= j && j <= 1 && i + j == 3)\n"
            "= ()\n"
            "\n"
            "verified def advance(a: MutArray Int, pos: Cell Int): Void\n"
            "    requires arrayLen(a) == 2 && cellGet(pos) == 0 && arrayGet(a, 0) == 10\n"
            "    ensures forall (i: Int) -> (0 <= i && i < 1) ==> old(arrayGet(a, i + cellGet(pos))) == 10\n"
            "= cellSet(pos, 1)\n"
            "\n"
            "verified def guardedOld(x: Int): Int\n"
            "    ensures r -> (x > 0) ==> r == old(positive(x))\n"
            "= x\n"
            "\n"
            "verified def guardedOldArr(a: MutArray Int, idx: Int): Void\n"
            "    ensures (0 <= idx && idx < arrayLen(a)) ==> arrayGet(a, idx) == old(arrayGet(a, idx)) + 1\n"
            "= if (0 <= idx && idx < arrayLen(a)) arraySet(a, idx, arrayGet(a, idx) + 1) else ()\n"
            "\n"
            "verified def boundedShortCircuit(x: Int): Void\n"
            "    ensures forall (i: Int) -> (x > 0 && 0 <= i && i < positive(x)) ==> i < x\n"
            "= ()\n"
            "\n"
            "def main(): Void = {\n"
            "    pair();\n"
            "    let a = arrayNew(2, 20);\n"
            "    arraySet(a, 0, 10);\n"
            "    advance(a, cellNew(0));\n"
            "    assert(guardedOld(0) == 0 && guardedOld(5) == 5);\n"
            "    guardedOldArr(a, -1);\n"
            "    guardedOldArr(a, 1);\n"
            "    boundedShortCircuit(0);\n"
            "    boundedShortCircuit(3)\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e9_pv = run([sidra, "verify", "--json", "--solver", z3_bin, str(e9_parity)])
        assert r_e9_pv.returncode == 0 and json.loads(r_e9_pv.stdout)["ok"] is True, (
            f"E9 parity static verify failed:\n{r_e9_pv.stdout}\n{r_e9_pv.stderr}"
        )
        e9_pbin = tmp / ("e9_parity.exe" if sys.platform == "win32" else "e9_parity")
        r_e9_pb = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(e9_pbin), str(e9_parity)])
        assert r_e9_pb.returncode == 0, f"E9 parity --contracts=check build failed:\n{r_e9_pb.stdout}\n{r_e9_pb.stderr}"
        r_e9_pr = run([str(e9_pbin)])
        assert r_e9_pr.returncode == 0, f"E9 parity --contracts=check execution failed:\n{r_e9_pr.stdout}\n{r_e9_pr.stderr}"

        # Unbounded quantifier in `--contracts=check` must report a clean compile diagnostic instead of silently returning `true`!
        e9_unb = tmp / "e9_unbounded_chk.sdr"
        e9_unb.write_text(
            "def badUnbounded(): Void\n"
            "    ensures !(exists (x: Int) -> x == 42)\n"
            "= ()\n"
            "def main(): Void = badUnbounded()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e9_unb = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(tmp / "e9_unb_bin"), str(e9_unb)])
        assert r_e9_unb.returncode != 0 and "cannot execute unbounded" in (r_e9_unb.stdout + r_e9_unb.stderr), (
            f"E9 unbounded quantifier in --contracts=check must emit diagnostic:\n{r_e9_unb.stdout}\n{r_e9_unb.stderr}"
        )

        # 9.5 Non-terminating recursive function without `decreases` MUST NOT get pure reflection (`uf(x) == uf(x) + 1` vacuity)!
        e9_nonterm = tmp / "e9_nonterm_reflect.sdr"
        e9_nonterm.write_text(
            "def badRec(x: Int): Int = badRec(x) + 1\n"
            "verified def exploit(): Void = {\n"
            "    let _ = badRec(0);\n"
            "    assert(false)\n"
            "}\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e9_nt = run([sidra, "verify", "--json", "--solver", z3_bin, str(e9_nonterm)])
        assert r_e9_nt.returncode == 1 and json.loads(r_e9_nt.stdout)["failed"] >= 1, (
            f"E9 non-terminating pure recursion vacuously proved `assert(false)`:\n{r_e9_nt.stdout}\n{r_e9_nt.stderr}"
        )

        # 9.6 & 9.7 Nested same-ADT (`Option (Option Int)`) + exact `bitPopCount`/`bitCtz`/`bitClz` (32 & 64 bit)
        e9_exact = tmp / "e9_nested_and_bits.sdr"
        e9_exact.write_text(
            "use std.option.{Option, Some, None}\n"
            "\n"
            "verified def wrapNested(flag: Bool): Option (Option Int)\n"
            "    ensures r -> match r { Some(Some(x)) -> flag && x == 7, None -> !flag, _ -> false }\n"
            "= if (flag) Some(Some(7)) else None\n"
            "\n"
            "verified def exactBits(x: Int): Int\n"
            "    ensures r -> r == 1\n"
            "= {\n"
            "    assert(bitPopCount(1) == 1 && bitPopCount(7) == 3 && bitPopCount(-1) == 64);\n"
            "    assert(bitCtz(8) == 3 && bitCtz(1) == 0 && bitCtz(0) == 64);\n"
            "    assert(bitClz(1) == 63 && bitClz(4) == 61 && bitClz(-1) == 0);\n"
            "    assert(bitPopCount64(intToI64(5)) == 2 && bitCtz64(intToI64(8)) == 3 && bitClz64(intToI64(1)) == 63);\n"
            "    if (x != 0) {\n"
            "        assert(bitPopCount(x & (x - 1)) == bitPopCount(x) - 1)\n"
            "    } else ();\n"
            "    bitPopCount(1)\n"
            "}\n"
            "def main(): Void = { let _ = wrapNested(true); let _ = exactBits(6); () }\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e9_ex = run([sidra, "verify", "--json", "--solver", z3_bin, str(e9_exact)])
        assert r_e9_ex.returncode == 0 and json.loads(r_e9_ex.stdout)["ok"] is True, (
            f"E9 nested Option(Option Int) & exact bit-counts verify failed:\n{r_e9_ex.stdout}\n{r_e9_ex.stderr}"
        )

        # 9.8 Empty selected roots in `sidra verify --dump-core` must NOT leak unrelated `main`!
        e9_empty = tmp / "e9_empty_roots.sdr"
        e9_empty_dump = tmp / "e9_empty_roots.sdrcore"
        e9_empty.write_text(
            "concept Exotic a { def rank(x: a): Int }\n"
            "verified def magnitude(x: a): Int\n"
            "    ensures r -> r == rank(x)\n"
            "= rank(x)\n"
            "def main(): Void = printLn(\"sibling\")\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e9_emp = run([sidra, "verify", "--json", "--solver", z3_bin, "--dump-core", str(e9_empty_dump), str(e9_empty)])
        assert r_e9_emp.returncode == 1 and json.loads(r_e9_emp.stdout)["unknown"] >= 1
        emp_sexp = e9_empty_dump.read_text(encoding="utf-8")
        assert "(fun \"main\"" not in emp_sexp and "\"sibling\"" not in emp_sexp, (
            f"E9 empty selected roots leaked `main` into `.sdrcore`:\n{emp_sexp}"
        )

        # ------------------------------------------------------------------
        # E10: Astra Round 2 regressions (dependent guard before upper bound,
        # global-Cell helper in `old(...)`, `requires` helper predicate facts,
        # generic `Bool` quantifier specialization, `ImmArray (Cell Int)` in `old`)
        # ------------------------------------------------------------------
        # 10.1 Dependent guard `inRange(i, n)` + opaque dependent guard before `i < positive(n)` (Native + JS!)
        e10_dep = tmp / "e10_dep_guard.sdr"
        e10_dep.write_text(
            "def positive(n: Int): Int\n"
            "    requires n > 0\n"
            "= n\n"
            "def inRange(i: Int, n: Int): Bool = i < n\n"
            "verified def checkRange(n: Int): Void\n"
            "    ensures forall (i: Int) -> (0 <= i && inRange(i, n) && i < positive(n)) ==> i < n\n"
            "= ()\n"
            "def main(): Void = { checkRange(3); checkRange(0); printLn(\"ok\") }\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e10_dv = run([sidra, "verify", "--json", "--solver", z3_bin, str(e10_dep)])
        assert r_e10_dv.returncode == 0 and json.loads(r_e10_dv.stdout)["ok"] is True
        e10_dbin = tmp / ("e10_dep.exe" if sys.platform == "win32" else "e10_dep")
        assert run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(e10_dbin), str(e10_dep)]).returncode == 0
        r_e10_dn = run([str(e10_dbin)])
        assert r_e10_dn.returncode == 0 and r_e10_dn.stdout.strip() == "ok"
        if shutil.which("node"):
            e10_djs = tmp / "e10_dep.mjs"
            assert run([sidra, "--contracts=check", "--target", "js", "-o", str(e10_djs), str(e10_dep)]).returncode == 0
            r_e10_dj = run(["node", str(e10_djs)])
            assert r_e10_dj.returncode == 0 and r_e10_dj.stdout.strip() == "ok"

        # 10.2 Read-only helper reading module-level `Cell` inside `old(current())` (Native + JS!)
        e10_glob = tmp / "e10_global_old.sdr"
        e10_glob.write_text(
            "def counter: Cell Int = cellNew(10)\n"
            "def current(): Int = cellGet(counter)\n"
            "def increment(): Void\n"
            "    ensures current() == old(current()) + 1\n"
            "= cellSet(counter, current() + 1)\n"
            "def main(): Void = { increment(); printLn(\"ok\") }\n",
            encoding="utf-8",
            newline="\n",
        )
        e10_gbin = tmp / ("e10_glob.exe" if sys.platform == "win32" else "e10_glob")
        r_e10_gb = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(e10_gbin), str(e10_glob)])
        assert r_e10_gb.returncode == 0, f"E10 global old build failed:\n{r_e10_gb.stdout}\n{r_e10_gb.stderr}"
        r_e10_gn = run([str(e10_gbin)])
        assert r_e10_gn.returncode == 0 and r_e10_gn.stdout.strip() == "ok", (
            f"E10 global old native run failed:\n{r_e10_gn.stdout}\n{r_e10_gn.stderr}"
        )
        if shutil.which("node"):
            e10_gjs = tmp / "e10_glob.mjs"
            assert run([sidra, "--contracts=check", "--target", "js", "-o", str(e10_gjs), str(e10_glob)]).returncode == 0
            r_e10_gj = run(["node", str(e10_gjs)])
            assert r_e10_gj.returncode == 0 and r_e10_gj.stdout.strip() == "ok"

        # 10.3 `requires positive(x)` pure helper predicate facts preserved in domain-guarded unfolding!
        e10_dom = tmp / "e10_domain_pred.sdr"
        e10_dom.write_text(
            "def positive(x: Int): Bool = x > 0\n"
            "def identity(x: Int): Int\n"
            "    requires positive(x)\n"
            "= x\n"
            "verified def client(x: Int): Int\n"
            "    requires x > 0\n"
            "    ensures r -> r == x\n"
            "= identity(x)\n"
            "def main(): Void = { let _ = client(1); printLn(\"ok\") }\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e10_dom = run([sidra, "verify", "--json", "--solver", z3_bin, str(e10_dom)])
        assert r_e10_dom.returncode == 0 and json.loads(r_e10_dom.stdout)["ok"] is True, (
            f"E10 requires helper predicate verify failed:\n{r_e10_dom.stdout}\n{r_e10_dom.stderr}"
        )

        # 10.4 Generic quantifier specialized to `Bool` + 10.5 `ImmArray (Cell Int)` in `old(...)`
        e10_poly_imm = tmp / "e10_poly_and_imm.sdr"
        e10_poly_imm.write_text(
            "def identity(x: a): a\n"
            "    ensures r -> forall (v: a) -> (v == x) ==> v == r\n"
            "= x\n"
            "def setFirst(items: ImmArray (Cell Int)): Void\n"
            "    requires immArrayLen(items) > 0\n"
            "    ensures cellGet(immArrayGet(items, 0)) == old(cellGet(immArrayGet(items, 0))) + 1\n"
            "= { let c = immArrayGet(items, 0); cellSet(c, cellGet(c) + 1) }\n"
            "def main(): Void = {\n"
            "    setFirst(arrayFreeze(arrayNew(1, cellNew(10))));\n"
            "    printLn(if (identity(true)) \"ok\" else \"unexpected\")\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        e10_pibin = tmp / ("e10_pi.exe" if sys.platform == "win32" else "e10_pi")
        r_e10_pib = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(e10_pibin), str(e10_poly_imm)])
        assert r_e10_pib.returncode == 0, f"E10 poly Bool & ImmArray(Cell Int) build failed:\n{r_e10_pib.stdout}\n{r_e10_pib.stderr}"
        r_e10_pir = run([str(e10_pibin)])
        assert r_e10_pir.returncode == 0 and r_e10_pir.stdout.strip() == "ok", (
            f"E10 poly Bool & ImmArray(Cell Int) run failed:\n{r_e10_pir.stdout}\n{r_e10_pir.stderr}"
        )

        # ------------------------------------------------------------------
        # E11: Astra Round 3 regressions (capture-free bound unfolding,
        # mid-conjunction independent guard after dependent guard,
        # conditional `if` bound preceded by dependent guard + negative controls — Native + JS!)
        # ------------------------------------------------------------------
        e11_r3 = tmp / "e11_round3.sdr"
        e11_r3.write_text(
            "verified def positive(n: Int): Int\n"
            "    requires n > 0\n"
            "    ensures r -> r == n && r > 0\n"
            "= n\n"
            "\n"
            "// 11.1 Local bindings (`let n`, `let i`, renamed `padding`) MUST NOT capture caller/quantifier vars!\n"
            "def withinSameCaller(i: Int, limit: Int): Bool =\n"
            "    i < { let n = 2; limit + n }\n"
            "def withinSameQuant(i: Int, limit: Int): Bool =\n"
            "    i < { let i = 2; limit + i }\n"
            "def withinRenamed(i: Int, limit: Int): Bool =\n"
            "    i < { let padding = 2; limit + padding }\n"
            "verified def hasLastExplicitCap(n: Int): Void\n"
            "    requires n == 4\n"
            "    ensures exists (i: Int) -> 0 <= i && withinSameCaller(i, n) && i < 8 && i == 5\n"
            "= ()\n"
            "verified def hasLastNoCap(n: Int): Void\n"
            "    requires n == 4\n"
            "    ensures exists (i: Int) -> 0 <= i && withinSameCaller(i, n) && i == 5\n"
            "    ensures exists (i: Int) -> 0 <= i && withinSameQuant(i, n) && i == 5\n"
            "    ensures exists (i: Int) -> 0 <= i && withinRenamed(i, n) && i == 5\n"
            "= ()\n"
            "\n"
            "// 11.2 Mid-conjunction `positive(mask) > 0` after `(i & mask) != 0` MUST NOT hoist before loop!\n"
            "verified def checkMidGuard(mask: Int): Void\n"
            "    requires mask >= 0\n"
            "    ensures forall (i: Int) -> (0 <= i && (i & mask) != 0 && positive(mask) > 0 && i < 4) ==> i < 4\n"
            "= ()\n"
            "\n"
            "// 11.3 Conditional `if (mask < 2) positive(mask) else 2` upper bound after `(i & mask) != 0`!\n"
            "verified def checkCondBound(mask: Int): Void\n"
            "    requires mask >= 0\n"
            "    ensures forall (i: Int) -> (0 <= i && (i & mask) != 0 && i < (if (mask < 2) positive(mask) else 2)) ==> i >= 0\n"
            "= ()\n"
            "\n"
            "def main(): Void = {\n"
            "    hasLastExplicitCap(4);\n"
            "    hasLastNoCap(4);\n"
            "    checkMidGuard(1);\n"
            "    checkMidGuard(0);\n"
            "    checkCondBound(2);\n"
            "    checkCondBound(1);\n"
            "    checkCondBound(0);\n"
            "    printLn(\"ok\")\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e11_v = run([sidra, "verify", "--json", "--solver", z3_bin, str(e11_r3)])
        assert r_e11_v.returncode == 0 and json.loads(r_e11_v.stdout)["ok"] is True, (
            f"E11 Round 3 static verify failed:\n{r_e11_v.stdout}\n{r_e11_v.stderr}"
        )
        e11_bin = tmp / ("e11_r3.exe" if sys.platform == "win32" else "e11_r3")
        r_e11_b = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(e11_bin), str(e11_r3)])
        assert r_e11_b.returncode == 0, f"E11 Round 3 native build failed:\n{r_e11_b.stdout}\n{r_e11_b.stderr}"
        r_e11_n = run([str(e11_bin)])
        assert r_e11_n.returncode == 0 and r_e11_n.stdout.strip() == "ok", (
            f"E11 Round 3 native run failed:\n{r_e11_n.stdout}\n{r_e11_n.stderr}"
        )
        if shutil.which("node"):
            e11_js = tmp / "e11_r3.mjs"
            r_e11_jb = run([sidra, "--contracts=check", "--target", "js", "-o", str(e11_js), str(e11_r3)])
            assert r_e11_jb.returncode == 0, f"E11 Round 3 JS build failed:\n{r_e11_jb.stdout}\n{r_e11_jb.stderr}"
            r_e11_jr = run(["node", str(e11_js)])
            assert r_e11_jr.returncode == 0 and r_e11_jr.stdout.strip() == "ok", (
                f"E11 Round 3 JS run failed:\n{r_e11_jr.stdout}\n{r_e11_jr.stderr}"
            )

        # 11.4 Adversarial negative controls:
        #   (a) out-of-range witness `i == 6` (`withinSameCaller(6, 4)` is false) MUST fail ensures!
        #   (b) non-vacuous `(i >= 5000)` before `i < (if (mask < 2) positive(mask) else 2)` with `mask = 0`
        #       MUST reach `i = 5000` (beyond 4096!) and abort with `requires violated` in Native AND JS!
        for neg_nm, neg_src_txt, exp_msg in [
            (
                "e11_neg_cap",
                "def within(i: Int, limit: Int): Bool = i < { let n = 2; limit + n }\n"
                "def badLast(n: Int): Void\n"
                "    ensures exists (i: Int) -> 0 <= i && within(i, n) && i < 8 && i == 6\n"
                "= ()\n"
                "def main(): Void = badLast(4)\n",
                "ensures violated",
            ),
            (
                "e11_neg_high_witness",
                "def positive(n: Int): Int\n"
                "    requires n > 0\n"
                "= n\n"
                "def badCond(mask: Int): Void\n"
                "    ensures forall (i: Int) -> (0 <= i && i >= 5000 && i < (if (mask < 2) positive(mask) else 2)) ==> i >= 0\n"
                "= ()\n"
                "def main(): Void = badCond(0)\n",
                "requires violated",
            ),
        ]:
            neg_f = tmp / f"{neg_nm}.sdr"
            neg_f.write_text(neg_src_txt, encoding="utf-8", newline="\n")
            neg_b = tmp / (f"{neg_nm}.exe" if sys.platform == "win32" else neg_nm)
            assert run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(neg_b), str(neg_f)]).returncode == 0
            r_nb = run([str(neg_b)])
            assert r_nb.returncode != 0 and exp_msg in (r_nb.stdout + r_nb.stderr), (
                f"E11 {neg_nm} native expected {exp_msg!r}, got rc={r_nb.returncode}: {r_nb.stdout}\n{r_nb.stderr}"
            )
            if shutil.which("node"):
                neg_j = tmp / f"{neg_nm}.mjs"
                assert run([sidra, "--contracts=check", "--target", "js", "-o", str(neg_j), str(neg_f)]).returncode == 0
                r_nj = run(["node", str(neg_j)])
                assert r_nj.returncode != 0 and exp_msg in (r_nj.stdout + r_nj.stderr), (
                    f"E11 {neg_nm} JS expected {exp_msg!r}, got rc={r_nj.returncode}: {r_nj.stdout}\n{r_nj.stderr}"
                )
        # ------------------------------------------------------------------
        # E12: Astra Round 4 regressions (strict INT_MAX/INT_MIN empty-endpoint
        # short-circuiting + contracted range predicates preserving live contract checks!)
        # ------------------------------------------------------------------
        e12_r4 = tmp / "e12_round4.sdr"
        e12_r4.write_text(
            "def successor(n: Int): Int\n"
            "    requires n < 9223372036854775807\n"
            "= n + 1\n"
            "verified def checkNext(n: Int): Void\n"
            "    ensures forall (i: Int) -> (i > n && i <= successor(n)) ==> i > n\n"
            "= ()\n"
            "\n"
            "def prev(n: Int): Int\n"
            "    requires n > -9223372036854775808\n"
            "= n - 1\n"
            "verified def checkPrev(n: Int): Void\n"
            "    ensures forall (i: Int) -> (i < n && i >= prev(n)) ==> i < n\n"
            "= ()\n"
            "\n"
            "def below(i: Int, cap: Int): Bool\n"
            "    ensures r -> r == (i < cap)\n"
            "= i < cap\n"
            "verified def four(): Void\n"
            "    ensures exists (i: Int) -> 0 <= i && below(i, 4) && i == 3\n"
            "= ()\n"
            "\n"
            "def main(): Void = {\n"
            "    checkNext(4);\n"
            "    checkNext(9223372036854775807);\n"
            "    checkPrev(4);\n"
            "    checkPrev(-9223372036854775808);\n"
            "    four();\n"
            "    printLn(\"ok\")\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e12_v = run([sidra, "verify", "--json", "--solver", z3_bin, str(e12_r4)])
        assert r_e12_v.returncode == 0 and json.loads(r_e12_v.stdout)["ok"] is True, (
            f"E12 Round 4 static verify failed:\n{r_e12_v.stdout}\n{r_e12_v.stderr}"
        )
        e12_bin = tmp / ("e12_r4.exe" if sys.platform == "win32" else "e12_r4")
        r_e12_b = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(e12_bin), str(e12_r4)])
        assert r_e12_b.returncode == 0, f"E12 Round 4 native build failed:\n{r_e12_b.stdout}\n{r_e12_b.stderr}"
        r_e12_n = run([str(e12_bin)])
        assert r_e12_n.returncode == 0 and r_e12_n.stdout.strip() == "ok", (
            f"E12 Round 4 native run failed:\n{r_e12_n.stdout}\n{r_e12_n.stderr}"
        )
        if shutil.which("node"):
            e12_js = tmp / "e12_r4.mjs"
            r_e12_jb = run([sidra, "--contracts=check", "--target", "js", "-o", str(e12_js), str(e12_r4)])
            assert r_e12_jb.returncode == 0, f"E12 Round 4 JS build failed:\n{r_e12_jb.stdout}\n{r_e12_jb.stderr}"
            r_e12_jr = run(["node", str(e12_js)])
            assert r_e12_jr.returncode == 0 and r_e12_jr.stdout.strip() == "ok", (
                f"E12 Round 4 JS run failed:\n{r_e12_jr.stdout}\n{r_e12_jr.stderr}"
            )

        # 12.2 Contracted predicate helpers MUST NEVER narrow away unproved postconditions!
        #   - When preceded by a covering prefix (`0 <= i && (i & 7) == i`), all 8 reachable calls run and catch `i < 5` at `i = 5`!
        #   - When NOT preceded by a covering prefix (`0 <= i && badBelow(i, 2) && i < 8`), `--contracts=check` rejects at compile time!
        e12_unp_cap = tmp / "e12_unproved_with_cap.sdr"
        e12_unp_cap.write_text(
            "def badBelow(i: Int, cap: Int): Bool\n"
            "    ensures r -> i < 5\n"
            "= i < cap\n"
            "def caller(): Void\n"
            "    ensures forall (i: Int) -> (0 <= i && (i & 7) == i && badBelow(i, 2) && i < 8) ==> i < 2\n"
            "= ()\n"
            "def main(): Void = caller()\n",
            encoding="utf-8",
            newline="\n",
        )
        e12_uc_bin = tmp / ("e12_uc.exe" if sys.platform == "win32" else "e12_uc")
        assert run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(e12_uc_bin), str(e12_unp_cap)]).returncode == 0
        r_e12_uc = run([str(e12_uc_bin)])
        assert r_e12_uc.returncode != 0 and "ensures violated" in (r_e12_uc.stdout + r_e12_uc.stderr)
        if shutil.which("node"):
            e12_uc_js = tmp / "e12_uc.mjs"
            assert run([sidra, "--contracts=check", "--target", "js", "-o", str(e12_uc_js), str(e12_unp_cap)]).returncode == 0
            r_e12_ucj = run(["node", str(e12_uc_js)])
            assert r_e12_ucj.returncode != 0 and "ensures violated" in (r_e12_ucj.stdout + r_e12_ucj.stderr)

        e12_unp_nocap = tmp / "e12_unproved_nocap.sdr"
        e12_unp_nocap.write_text(
            "def badBelow(i: Int, cap: Int): Bool\n"
            "    ensures r -> i < 5\n"
            "= i < cap\n"
            "def caller(): Void\n"
            "    ensures forall (i: Int) -> (0 <= i && badBelow(i, 2) && i < 8) ==> i < 2\n"
            "= ()\n"
            "def main(): Void = caller()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e12_unc = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(tmp / "e12_unc"), str(e12_unp_nocap)])
        assert r_e12_unc.returncode != 0 and "cannot safely hoist" in (r_e12_unc.stdout + r_e12_unc.stderr)

        # 12.3 Round 5 regressions: `predicate_trace` (all 8 calls executed), `snapshot_cap` (`old` in bound ensures),
        # `countdown_cap` (recursive `decreases` bound after `0 <= i`), `quant_local_snapshot` (`old(current())` singleton),
        # and `adjacent` (`above(i, k) && below(i, k + 1)` with tautological `ensures`)!
        e13_r5 = tmp / "e13_round5.sdr"
        e13_r5.write_text(
            "def belowEight(i: Int, cap: Int): Bool\n"
            "    ensures r -> r == (i < cap)\n"
            "= i < cap\n"
            "verified def checkEight(): Void\n"
            "    ensures forall (i: Int) -> (0 <= i && i / 2 < 4 && belowEight(i, 2) && i < 8) ==> i < 2\n"
            "= ()\n"
            "\n"
            "def capOld(n: Int): Int\n"
            "    ensures r -> r == old(n)\n"
            "= n\n"
            "verified def hasThreeOld(): Void\n"
            "    ensures exists (i: Int) -> 0 <= i && i < capOld(4) && i == 3\n"
            "= ()\n"
            "\n"
            "def capRec(n: Int): Int\n"
            "    requires n >= 0\n"
            "    decreases n\n"
            "    ensures r -> r == 4\n"
            "= if (n == 0) 4 else capRec(n - 1)\n"
            "verified def hasThreeRec(): Void\n"
            "    ensures exists (i: Int) -> 0 <= i && i < capRec(1) && i == 3\n"
            "= ()\n"
            "\n"
            "def sample: Cell Int = cellNew(10)\n"
            "def current(): Int = cellGet(sample)\n"
            "def increase(): Void\n"
            "    ensures forall (i: Int) -> (old(current()) <= i && i <= old(current())) ==> i + 1 == current()\n"
            "= cellSet(sample, current() + 1)\n"
            "\n"
            "def above(i: Int, k: Int): Bool\n"
            "    ensures r -> r == (i > k)\n"
            "= i > k\n"
            "def below(i: Int, k: Int): Bool\n"
            "    ensures r -> r == (i < k)\n"
            "= i < k\n"
            "verified def emptyAdj(k: Int): Void\n"
            "    requires k < 2147483647\n"
            "    ensures !(exists (i: Int) -> above(i, k) && below(i, k + 1))\n"
            "    ensures exists (i: Int) -> above(i, k) && i <= k + 1 && i == k + 1\n"
            "= ()\n"
            "\n"
            "def main(): Void = {\n"
            "    checkEight();\n"
            "    hasThreeOld();\n"
            "    hasThreeRec();\n"
            "    increase();\n"
            "    increase();\n"
            "    emptyAdj(-2147483648);\n"
            "    emptyAdj(4);\n"
            "    emptyAdj(2147483646);\n"
            "    printLn(\"ok\")\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        e13_bin = tmp / ("e13_r5.exe" if sys.platform == "win32" else "e13_r5")
        r_e13_b = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(e13_bin), str(e13_r5)])
        assert r_e13_b.returncode == 0, f"E13 Round 5 native build failed:\n{r_e13_b.stdout}\n{r_e13_b.stderr}"
        r_e13_n = run([str(e13_bin)])
        assert r_e13_n.returncode == 0 and r_e13_n.stdout.strip() == "ok", (
            f"E13 Round 5 native run failed:\n{r_e13_n.stdout}\n{r_e13_n.stderr}"
        )
        if shutil.which("node"):
            e13_js = tmp / "e13_r5.mjs"
            r_e13_jb = run([sidra, "--contracts=check", "--target", "js", "-o", str(e13_js), str(e13_r5)])
            assert r_e13_jb.returncode == 0, f"E13 Round 5 JS build failed:\n{r_e13_jb.stdout}\n{r_e13_jb.stderr}"
            cov_dir = tmp / "e13_cov"
            cov_dir.mkdir(exist_ok=True)
            r_e13_jr = subprocess.run(
                ["node", str(e13_js)],
                env={**os.environ, "NODE_V8_COVERAGE": str(cov_dir.resolve())},
                capture_output=True,
                text=True,
            )
            assert r_e13_jr.returncode == 0 and r_e13_jr.stdout.strip() == "ok", (
                f"E13 Round 5 JS run failed:\n{r_e13_jr.stdout}\n{r_e13_jr.stderr}"
            )
            cov_f = max(cov_dir.glob("*.json"), key=lambda p: p.stat().st_mtime_ns)
            cov_counts = [
                row["ranges"][0]["count"]
                for script in json.loads(cov_f.read_text(encoding="utf-8"))["result"]
                if script["url"] == e13_js.resolve().as_uri()
                for row in script["functions"]
                if row["functionName"] == "$f_belowEight"
            ]
            assert cov_counts == [8], f"E13 expected $f_belowEight V8 call count [8], got {cov_counts}"

        # 12.4 Round 6 regressions:
        #   - `guarded_endpoint`: hoisted leading `nonnegative(n)` before `i > n && i <= successor(n)` at `n = INT_MAX`
        #   - `front_calls`: `0 <= i && i / 2 < 4 && observed(i) && below(i, 2)` executes `observed` all 8 times!
        #   - Opaque filter before `observed(i) && below(i, 2)` without a covering upper bound rejects narrowing!
        #   - `Float` `NaN == NaN` MUST NOT be treated as a reflexive tautology!
        e14_r6 = tmp / "e14_round6.sdr"
        e14_r6.write_text(
            "def nonnegative(n: Int): Bool\n"
            "    requires n >= 0\n"
            "= n >= 0\n"
            "def successor(n: Int): Int\n"
            "    requires n < 9223372036854775807\n"
            "= n + 1\n"
            "verified def checkNextGuarded(n: Int): Void\n"
            "    requires n >= 0\n"
            "    ensures forall (i: Int) -> (nonnegative(n) && i > n && i <= successor(n)) ==> i > n\n"
            "= ()\n"
            "\n"
            "def observed(i: Int): Bool\n"
            "    requires i >= 0\n"
            "= true\n"
            "def belowR6(i: Int, cap: Int): Bool\n"
            "    ensures r -> r == (i < cap)\n"
            "= i < cap\n"
            "verified def visitFront(): Void\n"
            "    ensures forall (i: Int) -> (0 <= i && i / 2 < 4 && observed(i) && belowR6(i, 2)) ==> i < 2\n"
            "= ()\n"
            "\n"
            "def main(): Void = {\n"
            "    checkNextGuarded(4);\n"
            "    checkNextGuarded(9223372036854775807);\n"
            "    visitFront();\n"
            "    printLn(\"ok\")\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e14_v = run([sidra, "verify", "--json", "--solver", z3_bin, str(e14_r6)])
        assert r_e14_v.returncode == 0 and json.loads(r_e14_v.stdout)["ok"] is True
        e14_bin = tmp / ("e14_r6.exe" if sys.platform == "win32" else "e14_r6")
        assert run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(e14_bin), str(e14_r6)]).returncode == 0
        r_e14_n = run([str(e14_bin)])
        assert r_e14_n.returncode == 0 and r_e14_n.stdout.strip() == "ok"
        if shutil.which("node"):
            e14_js = tmp / "e14_r6.mjs"
            assert run([sidra, "--contracts=check", "--target", "js", "-o", str(e14_js), str(e14_r6)]).returncode == 0
            cov6_dir = tmp / "e14_cov"
            cov6_dir.mkdir(exist_ok=True)
            r_e14_jr = subprocess.run(
                ["node", str(e14_js)],
                env={**os.environ, "NODE_V8_COVERAGE": str(cov6_dir.resolve())},
                capture_output=True,
                text=True,
            )
            assert r_e14_jr.returncode == 0 and r_e14_jr.stdout.strip() == "ok"
            cov6_f = max(cov6_dir.glob("*.json"), key=lambda p: p.stat().st_mtime_ns)
            obs_counts = [
                row["ranges"][0]["count"]
                for script in json.loads(cov6_f.read_text(encoding="utf-8"))["result"]
                if script["url"] == e14_js.resolve().as_uri()
                for row in script["functions"]
                if row["functionName"] == "$f_observed"
            ]
            assert obs_counts == [8], f"E14 expected $f_observed V8 call count [8], got {obs_counts}"

        e14_opaque = tmp / "e14_opaque_prior.sdr"
        e14_opaque.write_text(
            "def observed(i: Int): Bool\n"
            "    requires i >= 0\n"
            "= true\n"
            "def below(i: Int, cap: Int): Bool\n"
            "    ensures r -> r == (i < cap)\n"
            "= i < cap\n"
            "def badVisit(): Void\n"
            "    ensures forall (i: Int) -> (0 <= i && bitPopCount(i) == 3 && observed(i) && below(i, 2)) ==> i < 2\n"
            "= ()\n"
            "def main(): Void = badVisit()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e14_op = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(tmp / "e14_op"), str(e14_opaque)])
        assert r_e14_op.returncode != 0 and "cannot safely hoist" in (r_e14_op.stdout + r_e14_op.stderr)

        e14_nan = tmp / "e14_float_nan_taut.sdr"
        e14_nan.write_text(
            "def badFloatBelow(i: Int, cap: Int, x: Float): Bool\n"
            "    ensures r -> x == x\n"
            "= i < cap\n"
            "def badCaller(x: Float): Void\n"
            "    ensures forall (i: Int) -> (0 <= i && badFloatBelow(i, 2, x)) ==> i < 2\n"
            "= ()\n"
            "def main(): Void = badCaller(0.0 / 0.0)\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e14_nan = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(tmp / "e14_nan"), str(e14_nan)])
        assert r_e14_nan.returncode != 0 and "cannot safely hoist" in (r_e14_nan.stdout + r_e14_nan.stderr)

        # 12.5 Round 7 regressions: scaled/shift/direct bounds AFTER `observed(i)` MUST NOT shrink the loop
        # below the prefix `[0..7]` established by `0 <= i && (i & 7) == i` (all 8 calls to `observed` run!),
        # and post-`observed` direct/scaled bounds WITHOUT a covering prefix bound MUST be rejected at compile time!
        e15_r7 = tmp / "e15_round7.sdr"
        e15_r7.write_text(
            "def observedDiv(i: Int): Bool\n"
            "    requires i >= 0\n"
            "= true\n"
            "def observedShr(i: Int): Bool\n"
            "    requires i >= 0\n"
            "= true\n"
            "verified def visitDiv(): Void\n"
            "    ensures forall (i: Int) -> (0 <= i && (i & 7) == i && observedDiv(i) && i / 2 < 2 && i < 8) ==> i < 4\n"
            "= ()\n"
            "verified def visitShr(): Void\n"
            "    ensures forall (i: Int) -> (0 <= i && (i & 7) == i && observedShr(i) && (i >> 1) < 2 && i < 8) ==> i < 4\n"
            "= ()\n"
            "def main(): Void = { visitDiv(); visitShr(); printLn(\"ok\") }\n",
            encoding="utf-8",
            newline="\n",
        )
        assert run([sidra, "verify", "--json", "--solver", z3_bin, str(e15_r7)]).returncode == 0
        e15_bin = tmp / ("e15_r7.exe" if sys.platform == "win32" else "e15_r7")
        assert run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(e15_bin), str(e15_r7)]).returncode == 0
        assert run([str(e15_bin)]).returncode == 0
        if shutil.which("node"):
            e15_js = tmp / "e15_r7.mjs"
            assert run([sidra, "--contracts=check", "--target", "js", "-o", str(e15_js), str(e15_r7)]).returncode == 0
            cov7_dir = tmp / "e15_cov"
            cov7_dir.mkdir(exist_ok=True)
            r_e15_jr = subprocess.run(
                ["node", str(e15_js)],
                env={**os.environ, "NODE_V8_COVERAGE": str(cov7_dir.resolve())},
                capture_output=True,
                text=True,
            )
            assert r_e15_jr.returncode == 0 and r_e15_jr.stdout.strip() == "ok"
            cov7_f = max(cov7_dir.glob("*.json"), key=lambda p: p.stat().st_mtime_ns)
            cov7_data = json.loads(cov7_f.read_text(encoding="utf-8"))["result"]
            for fn_nm in ["$f_observedDiv", "$f_observedShr"]:
                cnts = [
                    row["ranges"][0]["count"]
                    for script in cov7_data
                    if script["url"] == e15_js.resolve().as_uri()
                    for row in script["functions"]
                    if row["functionName"] == fn_nm
                ]
                assert cnts == [8], f"E15 expected {fn_nm} V8 call count [8], got {cnts}"

        e15_post_direct = tmp / "e15_post_direct_reject.sdr"
        e15_post_direct.write_text(
            "def observed(i: Int): Bool\n"
            "    requires i >= 0\n"
            "= true\n"
            "def badPost(): Void\n"
            "    ensures forall (i: Int) -> (0 <= i && bitPopCount(i) == 3 && observed(i) && i / 2 < 2 && i < 8) ==> i < 4\n"
            "= ()\n"
            "def main(): Void = badPost()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e15_pd = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(tmp / "e15_pd"), str(e15_post_direct)])
        assert r_e15_pd.returncode != 0 and "cannot safely hoist" in (r_e15_pd.stdout + r_e15_pd.stderr)

        # 12.6 Round 8 regressions:
        # (a) Binder-independent contracted call (`observed(n)`) after a finite bit-or prefix `(i | 7) == 7`
        #     MUST preserve all 8 calls even when followed by `i / 2 == -1` (never shrinking to 0 calls!).
        # (b) Binder-independent contracted call after a provably non-empty prefix (`0 <= i && (i & mask) != 0`)
        #     MUST catch contract violations when the prefix is reachable even if post-call bounds skip all hits!
        # (c) Binder-independent contracted call after an opaque unproved filter without covering bounds MUST
        #     be rejected at compile time.
        # (d) High-half unsigned right-shift preimages (`(i >>> 1) == 2147483647` -> `[-2, -1]`) MUST compile & pass.
        e16_r8 = tmp / "e16_round8.sdr"
        e16_r8.write_text(
            "def observedIndep(n: Int): Bool\n"
            "    requires n >= 0\n"
            "= n >= 0\n"
            "verified def visitIndep(n: Int): Void\n"
            "    requires n >= 0\n"
            "    ensures forall (i: Int) -> (0 <= i && (i | 7) == 7 && observedIndep(n) && i / 2 == -1 && i < 8) ==> i < 8\n"
            "= ()\n"
            "verified def lastPair(): Void\n"
            "    ensures exists (i: Int) -> (i >>> 1) == 9223372036854775807 && i == -1\n"
            "    ensures exists (i: Int) -> (i >>> 1) >= 9223372036854775807 && i == -2\n"
            "    ensures !(exists (i: Int) -> (i >>> 1) == -1)\n"
            "= ()\n"
            "def main(): Void = { visitIndep(1); lastPair(); printLn(\"ok\") }\n",
            encoding="utf-8",
            newline="\n",
        )
        assert run([sidra, "verify", "--json", "--solver", z3_bin, str(e16_r8)]).returncode == 0
        e16_bin = tmp / ("e16_r8.exe" if sys.platform == "win32" else "e16_r8")
        assert run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(e16_bin), str(e16_r8)]).returncode == 0
        assert run([str(e16_bin)]).returncode == 0
        if shutil.which("node"):
            e16_js = tmp / "e16_r8.mjs"
            assert run([sidra, "--contracts=check", "--target", "js", "-o", str(e16_js), str(e16_r8)]).returncode == 0
            cov8_dir = tmp / "e16_cov"
            cov8_dir.mkdir(exist_ok=True)
            r_e16_jr = subprocess.run(
                ["node", str(e16_js)],
                env={**os.environ, "NODE_V8_COVERAGE": str(cov8_dir.resolve())},
                capture_output=True,
                text=True,
            )
            assert r_e16_jr.returncode == 0 and r_e16_jr.stdout.strip() == "ok"
            cov8_f = max(cov8_dir.glob("*.json"), key=lambda p: p.stat().st_mtime_ns)
            cov8_data = json.loads(cov8_f.read_text(encoding="utf-8"))["result"]
            cnts8 = [
                row["ranges"][0]["count"]
                for script in cov8_data
                for row in script["functions"]
                if script["url"] == e16_js.resolve().as_uri() and row["functionName"] == "$f_observedIndep"
            ]
            assert cnts8 == [8], f"E16 expected $f_observedIndep V8 call count [8], got {cnts8}"

        e16_mask_trap = tmp / "e16_mask_trap.sdr"
        e16_mask_trap.write_text(
            "def smallMask(n: Int): Int\n"
            "    requires n > 0 && n < 4\n"
            "= n\n"
            "def checkFlags(mask: Int): Void\n"
            "    ensures forall (i: Int) -> (0 <= i && (i & mask) != 0 && smallMask(mask) > 0 && i < 4) ==> i < 4\n"
            "= ()\n"
            "def main(): Void = checkFlags(4)\n",
            encoding="utf-8",
            newline="\n",
        )
        e16_mt_bin = tmp / ("e16_mt.exe" if sys.platform == "win32" else "e16_mt")
        assert run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(e16_mt_bin), str(e16_mask_trap)]).returncode == 0
        assert run([str(e16_mt_bin)]).returncode != 0

        e16_indep_reject = tmp / "e16_indep_reject.sdr"
        e16_indep_reject.write_text(
            "def observed(n: Int): Bool\n"
            "    requires n >= 0\n"
            "= n >= 0\n"
            "def badIndep(n: Int): Void\n"
            "    ensures forall (i: Int) -> (0 <= i && bitPopCount(i) == 3 && observed(n) && i / 2 == -1 && i < 8) ==> i < 8\n"
            "= ()\n"
            "def main(): Void = badIndep(-1)\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e16_ir = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(tmp / "e16_ir"), str(e16_indep_reject)])
        assert r_e16_ir.returncode != 0 and "cannot safely hoist" in (r_e16_ir.stdout + r_e16_ir.stderr)

        # 12.7 Round 9 regressions:
        # (a) Contracted helper `observedHelper(i, n)` whose `requires` is binder-free (`n >= 0`) and body
        #     `i != -1` yields no bound MUST NOT drop from 8 calls to 0 when followed by `i / 2 == -1`!
        # (b) Equivalent positive bit-mask guards `(i & mask) > 0`, `0 < (i & mask)`, `(i & mask) >= 1`,
        #     and `!((i & mask) == 0)` after `0 <= i` MUST compile & preserve reachability!
        # (c) Uncovered `observedHelper(i, n)` after an opaque filter MUST be rejected at compile time!
        e17_r9 = tmp / "e17_round9.sdr"
        e17_r9.write_text(
            "def observedHelper(i: Int, n: Int): Bool\n"
            "    requires n >= 0\n"
            "= i != -1\n"
            "def positive(n: Int): Int\n"
            "    requires n > 0\n"
            "= n\n"
            "verified def visitHelper(n: Int): Void\n"
            "    requires n >= 0\n"
            "    ensures forall (i: Int) -> (0 <= i && i % 8 == i && observedHelper(i, n) && i / 2 == -1 && i < 8) ==> i < 8\n"
            "= ()\n"
            "verified def checkPosBits(mask: Int): Void\n"
            "    requires mask >= 0\n"
            "    ensures forall (i: Int) -> (0 <= i && (i & mask) > 0 && positive(mask) > 0 && i < 4) ==> i < 4\n"
            "    ensures forall (i: Int) -> (0 <= i && 1 <= (i & mask) && positive(mask) > 0 && i < 4) ==> i < 4\n"
            "    ensures forall (i: Int) -> (0 <= i && !((i & mask) == 0) && positive(mask) > 0 && i < 4) ==> i < 4\n"
            "= ()\n"
            "def main(): Void = { visitHelper(1); checkPosBits(1); checkPosBits(0); printLn(\"ok\") }\n",
            encoding="utf-8",
            newline="\n",
        )
        assert run([sidra, "verify", "--json", "--solver", z3_bin, str(e17_r9)]).returncode == 0
        e17_bin = tmp / ("e17_r9.exe" if sys.platform == "win32" else "e17_r9")
        assert run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(e17_bin), str(e17_r9)]).returncode == 0
        assert run([str(e17_bin)]).returncode == 0
        if shutil.which("node"):
            e17_js = tmp / "e17_r9.mjs"
            assert run([sidra, "--contracts=check", "--target", "js", "-o", str(e17_js), str(e17_r9)]).returncode == 0
            cov9_dir = tmp / "e17_cov"
            cov9_dir.mkdir(exist_ok=True)
            r_e17_jr = subprocess.run(
                ["node", str(e17_js)],
                env={**os.environ, "NODE_V8_COVERAGE": str(cov9_dir.resolve())},
                capture_output=True,
                text=True,
            )
            assert r_e17_jr.returncode == 0 and r_e17_jr.stdout.strip() == "ok"
            cov9_f = max(cov9_dir.glob("*.json"), key=lambda p: p.stat().st_mtime_ns)
            cov9_data = json.loads(cov9_f.read_text(encoding="utf-8"))["result"]
            cnts9 = [
                row["ranges"][0]["count"]
                for script in cov9_data
                for row in script["functions"]
                if script["url"] == e17_js.resolve().as_uri() and row["functionName"] == "$f_observedHelper"
            ]
            assert cnts9 == [8], f"E17 expected $f_observedHelper V8 call count [8], got {cnts9}"

        e17_helper_reject = tmp / "e17_helper_reject.sdr"
        e17_helper_reject.write_text(
            "def observedHelper(i: Int, n: Int): Bool\n"
            "    requires n >= 0\n"
            "= i != -1\n"
            "def badHelper(n: Int): Void\n"
            "    ensures forall (i: Int) -> (0 <= i && bitPopCount(i) == 3 && observedHelper(i, n) && i / 2 == -1 && i < 8) ==> i < 8\n"
            "= ()\n"
            "def main(): Void = badHelper(-1)\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e17_hr = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(tmp / "e17_hr"), str(e17_helper_reject)])
        assert r_e17_hr.returncode != 0 and "cannot safely hoist" in (r_e17_hr.stdout + r_e17_hr.stderr)

        # 12.8 Round 10 regression: pure filter predicate `even(i)` with tautological `ensures` and no
        # pending `requires`/`decreases` MUST allow subsequent explicit bounds (`i < 4`) to bound the loop,
        # while an outer wrapper carrying `requires n >= 0` onto `even(i)` without covering prefix bounds
        # MUST still be rejected at compile time!
        e18_r10 = tmp / "e18_round10.sdr"
        e18_r10.write_text(
            "def even(i: Int): Bool\n"
            "    ensures r -> r == ((i & 1) == 0)\n"
            "= (i & 1) == 0\n"
            "def maskOk(i: Int, mask: Int): Bool\n"
            "    ensures r -> r == ((i & mask) > 0)\n"
            "= (i & mask) > 0\n"
            "def positive(n: Int): Int\n"
            "    requires n > 0\n"
            "= n\n"
            "verified def hasTwo(): Void\n"
            "    ensures exists (i: Int) -> 0 <= i && even(i) && i < 4 && i == 2\n"
            "= ()\n"
            "verified def checkHelperMask(mask: Int): Void\n"
            "    requires mask >= 0\n"
            "    ensures forall (i: Int) -> (0 <= i && maskOk(i, mask) && positive(mask) > 0 && i < 4) ==> i < 4\n"
            "= ()\n"
            "def main(): Void = { hasTwo(); checkHelperMask(1); checkHelperMask(0); printLn(\"ok\") }\n",
            encoding="utf-8",
            newline="\n",
        )
        assert run([sidra, "verify", "--json", "--solver", z3_bin, str(e18_r10)]).returncode == 0
        e18_bin = tmp / ("e18_r10.exe" if sys.platform == "win32" else "e18_r10")
        assert run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(e18_bin), str(e18_r10)]).returncode == 0
        assert run([str(e18_bin)]).returncode == 0
        if shutil.which("node"):
            e18_js = tmp / "e18_r10.mjs"
            assert run([sidra, "--contracts=check", "--target", "js", "-o", str(e18_js), str(e18_r10)]).returncode == 0
            assert run(["node", str(e18_js)]).returncode == 0

        e18_inh_reject = tmp / "e18_inherited_pre_reject.sdr"
        e18_inh_reject.write_text(
            "def even(i: Int): Bool\n"
            "    ensures r -> r == ((i & 1) == 0)\n"
            "= (i & 1) == 0\n"
            "def guardedEven(i: Int, n: Int): Bool\n"
            "    requires n >= 0\n"
            "    ensures r -> r == even(i)\n"
            "= even(i)\n"
            "def badInh(n: Int): Void\n"
            "    ensures exists (i: Int) -> 0 <= i && guardedEven(i, n) && i < 4 && i == 2\n"
            "= ()\n"
            "def main(): Void = badInh(-1)\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e18_ir = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(tmp / "e18_ir"), str(e18_inh_reject)])
        assert r_e18_ir.returncode != 0 and "cannot safely hoist" in (r_e18_ir.stdout + r_e18_ir.stderr)
        print("PASS [e9_astra_round1_to_round10_regressions]")


def _run_e19_main(sidra: str, sidra_abs: str, runtime: str, runtime_abs: str, repo_root: Path, z3_bin: str) -> None:
    with tempfile.TemporaryDirectory(prefix="sidra_verify_sec_") as td:
        tmp = Path(td)
        # Batch all single-file E19 aliasing/seeding checks in one process
        e19_jobs: list[dict] = []

        def _add_e19(jid: str, fpath: Path, fn: str | None = None) -> None:
            job: dict = {"id": jid, "file": str(fpath)}
            if fn is not None:
                job["fn"] = [fn]
            e19_jobs.append(job)

        e19_alias_pos = tmp / "e19_alias_pos.sdr"
        e19_alias_pos.write_text(
            "use std.control.map\n"
            "use std.bytes.{Bytes, bytesPushByte}\n"
            "use std.vec.{Vec, vecLen}\n"
            "\n"
            "verified def mapInc(xs: List Int): List Int = map(xs, (x: Int) -> x + 1)\n"
            "\n"
            "verified def pushTwice(b: Bytes, ch: Int): Void = {\n"
            "    bytesPushByte(b, ch);\n"
            "    bytesPushByte(b, ch)\n"
            "}\n"
            "\n"
            "verified def checkVecLenNonNeg(v: Vec Int): Int\n"
            "    ensures r -> r >= 0\n"
            "= {\n"
            "    let n = vecLen(v);\n"
            "    if (n < 0) 0 else n\n"
            "}\n"
            "\n"
            "verified def vecCallWithEns(v: Vec Int): Bool = checkVecLenNonNeg(v) >= 0\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_e19("alias_pos", e19_alias_pos)

        e19_alias_neg1 = tmp / "e19_alias_neg1.sdr"
        e19_alias_neg1.write_text(
            "data PairCell { MkPairCell(Cell Int, Cell Int) }\n"
            "def mutateDistinct(p: PairCell): Void\n"
            "    ensures match p { MkPairCell(a, b) -> cellGet(a) == 1 && cellGet(b) == 2 }\n"
            "= match p { MkPairCell(a, b) -> { cellSet(a, 1); cellSet(b, 2) } }\n"
            "verified def caller(p: PairCell): Void = mutateDistinct(p)\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_e19("alias_neg1", e19_alias_neg1)

        e19_alias_neg2 = tmp / "e19_alias_neg2.sdr"
        e19_alias_neg2.write_text(
            "data BoxCell { MkBoxCell(Cell Int) }\n"
            "def setTwo(x: BoxCell, y: BoxCell): Void\n"
            "    ensures match (x, y) { (MkBoxCell(a), MkBoxCell(b)) -> cellGet(a) == 1 && cellGet(b) == 2 }\n"
            "= match (x, y) { (MkBoxCell(a), MkBoxCell(b)) -> { cellSet(a, 1); cellSet(b, 2) } }\n"
            "verified def caller(x: BoxCell, y: BoxCell): Void = setTwo(x, y)\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_e19("alias_neg2", e19_alias_neg2)

        e19_p11a = tmp / "e19_p11a_scalar_ens.sdr"
        e19_p11a.write_text(
            "data PairCell { MkPair(Cell Int, Cell Int) }\n"
            "def hide(p: PairCell): PairCell = if (true) p else { let c = cellNew(0); MkPair(c, c) }\n"
            "def trick(p: PairCell): Int\n"
            "    ensures r -> r == 1\n"
            "= match p { MkPair(a, b) -> { cellSet(a, 1); cellSet(b, 2); cellGet(a) } }\n"
            "verified def exploit(): Int\n"
            "    ensures r -> r == 1\n"
            "= { let c = cellNew(0); let p = hide(MkPair(c, c)); trick(p) }\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_e19("p11a", e19_p11a)

        e19_p12 = tmp / "e19_p12_imm_mut.sdr"
        e19_p12.write_text(
            "use std.option.{Option, Some, None}\n"
            "data PairMutImm { MkPairMutImm(MutArray Int, ImmArray Int) }\n"
            "def rwWithImm(m: MutArray Int, ro: ImmArray Int): Int\n"
            "    requires arrayLen(m) > 0 && immArrayLen(ro) > 0\n"
            "    ensures r -> r == immArrayGet(ro, 0)\n"
            "= { arraySet(m, 0, 99); immArrayGet(ro, 0) }\n"
            "def rwPairMutImm(p: PairMutImm): Int\n"
            "    ensures r -> r == 99\n"
            "= match p { MkPairMutImm(m, ro) -> { if (arrayLen(m) > 0) arraySet(m, 0, 99) else (); 99 } }\n"
            "def readTwoImm(a: ImmArray Int, b: ImmArray Int): Int\n"
            "    ensures r -> r >= 0\n"
            "= immArrayLen(a) + immArrayLen(b)\n"
            "verified def badCross(): Int = {\n"
            "    let m = arrayNew(2, 1);\n"
            "    let ro = arrayFreeze(m);\n"
            "    rwWithImm(m, ro)\n"
            "}\n"
            "verified def badCrossOpt(m: MutArray Int, roOpt: Option (ImmArray Int)): Int\n"
            "    requires arrayLen(m) > 0\n"
            "= match roOpt {\n"
            "    Some(ro) -> if (immArrayLen(ro) > 0) rwWithImm(m, ro) else 0,\n"
            "    None -> 0,\n"
            "}\n"
            "verified def badIntra(p: PairMutImm): Int = rwPairMutImm(p)\n"
            "verified def okImmOnly(a: ImmArray Int, b: ImmArray Int): Int = readTwoImm(a, b)\n",
            encoding="utf-8",
            newline="\n",
        )
        for fn in ("badCross", "badCrossOpt", "badIntra", "okImmOnly"):
            _add_e19(f"p12:{fn}", e19_p12, fn)

        e19_p1a = tmp / "e19_p1a_arr_of_cells.sdr"
        e19_p1a.write_text(
            "def touchMutCells(xs: MutArray (Cell Int)): Int\n"
            "    ensures r -> r == 1\n"
            "= if (arrayLen(xs) >= 2) { cellSet(arrayGet(xs, 0), 1); cellSet(arrayGet(xs, 1), 2); cellGet(arrayGet(xs, 0)) } else 1\n"
            "def touchImmCells(xs: ImmArray (Cell Int)): Int\n"
            "    ensures r -> r == 1\n"
            "= if (immArrayLen(xs) >= 2) { cellSet(immArrayGet(xs, 0), 1); cellSet(immArrayGet(xs, 1), 2); cellGet(immArrayGet(xs, 0)) } else 1\n"
            "verified def callMutCells(xs: MutArray (Cell Int)): Int = touchMutCells(xs)\n"
            "verified def callImmCells(xs: ImmArray (Cell Int)): Int = touchImmCells(xs)\n",
            encoding="utf-8",
            newline="\n",
        )
        for fn in ("callMutCells", "callImmCells"):
            _add_e19(f"p1a:{fn}", e19_p1a, fn)

        e19_p1b = tmp / "e19_p1b_known_dup_cell.sdr"
        e19_p1b.write_text(
            "data PairCell { MkPair(Cell Int, Cell Int) }\n"
            "data BoxCell { MkBox(Cell Int) }\n"
            "data PairImm { MkPairImm(ImmArray Int, ImmArray Int) }\n"
            "def usePair(p: PairCell): Int\n"
            "    ensures r -> r == 1\n"
            "= match p { MkPair(a, b) -> { cellSet(a, 1); cellSet(b, 2); cellGet(a) } }\n"
            "def useNested(outer: Cell (BoxCell, BoxCell)): Int\n"
            "    ensures r -> r == 1\n"
            "= match cellGet(outer) { (MkBox(a), MkBox(b)) -> { cellSet(a, 1); cellSet(b, 2); cellGet(a) } }\n"
            "def useImmPair(p: PairImm): Int\n"
            "    ensures r -> r >= 0\n"
            "= match p { MkPairImm(a, b) -> immArrayLen(a) + immArrayLen(b) }\n"
            "verified def badDirectPair(): Int = { let c = cellNew(0); usePair(MkPair(c, c)) }\n"
            "verified def badNestedCell(): Int = { let c = cellNew(0); let outer = cellNew((MkBox(c), MkBox(c))); useNested(outer) }\n"
            "verified def okDupImm(ro: ImmArray Int): Int = useImmPair(MkPairImm(ro, ro))\n",
            encoding="utf-8",
            newline="\n",
        )
        for fn in ("badDirectPair", "badNestedCell", "okDupImm"):
            _add_e19(f"p1b:{fn}", e19_p1b, fn)

        e19_p2e = tmp / "e19_p2e_nested_seed.sdr"
        e19_p2e.write_text(
            "data Box a { MkBox(a) }\n"
            "concept Mark a { def markVal(x: a): Int }\n"
            "instance Mark (Box a) { def markVal(x) = 1 }\n"
            "verified def checkMark(x: t): Int = markVal(x)\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_e19("p2e", e19_p2e)

        e19_seed = tmp / "e19_poly_seed.sdr"
        e19_seed.write_text(
            "use std.control.{Mappable, map}\n"
            "use std.simd.{SimdLane, lanes}\n"
            "\n"
            "verified def mapBump(fa: f Int): f Int = map(fa, (x: Int) -> x + 1)\n"
            "verified def (SimdLane n e) => simdLaneCnt(v: Simd n e): Int = lanes(v)\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_e19("seed", e19_seed)

        e19_r2_p11 = tmp / "e19_r2_p11_rec_adt.sdr"
        e19_r2_p11.write_text(
            "data Tree { End, Node(Cell Int, MutArray Tree) }\n"
            "data TreeA { EndA, NodeA(Cell Int, MutArray TreeB) }\n"
            "data TreeB { EndB, NodeB(MutArray TreeA) }\n"
            "def observeTree(t: Tree): Int\n"
            "    ensures r -> r == 3\n"
            "= 3\n"
            "def observeMutTree(t: TreeA): Int\n"
            "    ensures r -> r == 3\n"
            "= 3\n"
            "verified def visitTree(t: Tree): Int = observeTree(t)\n"
            "verified def visitMutTree(t: TreeA): Int = observeMutTree(t)\n",
            encoding="utf-8",
            newline="\n",
        )
        for fn in ("visitTree", "visitMutTree"):
            _add_e19(f"r2_p11:{fn}", e19_r2_p11, fn)

        e19_r2_p12 = tmp / "e19_r2_p12_wrap_imm_cell.sdr"
        e19_r2_p12.write_text(
            "data Bag { Wrap(ImmArray (Cell Int)) }\n"
            "data Simple { SimpleBag(ImmArray Int) }\n"
            "def boxed(b: Bag): Int\n"
            "    ensures r -> r == 3\n"
            "= 3\n"
            "def both(b: Bag, x: Cell Int): Int\n"
            "    ensures r -> r == 3\n"
            "= 3\n"
            "def scalar(b: Simple): Int\n"
            "    ensures r -> r == 3\n"
            "= 3\n"
            "verified def constructed(a: ImmArray (Cell Int)): Int = boxed(Wrap(a))\n"
            "verified def cross(a: ImmArray (Cell Int), x: Cell Int): Int = both(Wrap(a), x)\n"
            "verified def scalarOnly(a: ImmArray Int): Int = scalar(SimpleBag(a))\n",
            encoding="utf-8",
            newline="\n",
        )
        for fn in ("constructed", "cross", "scalarOnly"):
            _add_e19(f"r2_p12:{fn}", e19_r2_p12, fn)

        e19_res = _run_verify_batch(sidra, z3_bin, e19_jobs, timeout=90)

        ec, j_e19_ap = e19_res["alias_pos"]
        assert ec == 0 and j_e19_ap["ok"] is True and j_e19_ap["failed"] == 0 and j_e19_ap["unknown"] == 0, j_e19_ap
        for akey in (
            "alias_neg1", "alias_neg2", "p11a",
            "p12:badCross", "p12:badCrossOpt", "p12:badIntra",
            "p1a:callMutCells", "p1a:callImmCells",
            "p1b:badDirectPair", "p1b:badNestedCell",
            "r2_p11:visitTree", "r2_p11:visitMutTree",
            "r2_p12:constructed", "r2_p12:cross",
        ):
            ec, dj = e19_res[akey]
            assert ec == 1 and "aliasing" in json.dumps(dj), (akey, ec, dj)
        for ok_key in ("p12:okImmOnly", "p1b:okDupImm", "r2_p12:scalarOnly"):
            ec, dj = e19_res[ok_key]
            assert ec == 0 and dj["failed"] == 0, (ok_key, ec, dj)
        ec, j_p2e = e19_res["p2e"]
        assert ec == 0 and j_p2e["ok"] is True and j_p2e["unknown"] == 0, j_p2e
        ec, j_seed = e19_res["seed"]
        assert ec == 0 and j_seed["ok"] is True and j_seed["failed"] == 0 and j_seed["unknown"] == 0, j_seed

        # Task A.3: Multi-module pure library package auto-discovery under `sidra verify`
        e19_pkg = tmp / "e19_lib_pkg"
        (e19_pkg / "src" / "sub").mkdir(parents=True)
        (e19_pkg / "sidra.toml").write_text('name = "e19_lib_pkg"\nversion = "0.1.0"\n', encoding="utf-8")
        (e19_pkg / "src" / "alpha.sdr").write_text(
            "pub verified def safeInc(x: Int): Int = if (x < 2147483647) x + 1 else x\n"
            "pub def badDiv(d: Int): Int = 10 / d\n",
            encoding="utf-8",
            newline="\n",
        )
        (e19_pkg / "src" / "sub" / "beta.sdr").write_text(
            "use e19_lib_pkg.alpha.safeInc\n"
            "pub verified def doubleInc(x: Int): Int = safeInc(safeInc(x))\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e19_chk = subprocess.run([sidra_abs, "check", "--json"], cwd=e19_pkg, capture_output=True, text=True)
        assert r_e19_chk.returncode == 0 and json.loads(r_e19_chk.stdout)["ok"] is True, (
            f"E19 multi-module pkg `sidra check` failed:\n{r_e19_chk.stdout}\n{r_e19_chk.stderr}"
        )
        r_e19_pkg = run([sidra_abs, "verify", "--json", "--solver", z3_bin], cwd=e19_pkg)
        assert r_e19_pkg.returncode == 0, f"E19 multi-module pkg verify failed:\n{r_e19_pkg.stdout}\n{r_e19_pkg.stderr}"
        j_e19_pkg = json.loads(r_e19_pkg.stdout)
        assert j_e19_pkg["ok"] is True and j_e19_pkg["functions"] >= 2, f"E19 unexpected pkg verify JSON: {j_e19_pkg}"
        r_e19_pkg_fn = run([sidra_abs, "verify", "--all", "--fn", "badDiv", "--json", "--solver", z3_bin], cwd=e19_pkg)
        assert r_e19_pkg_fn.returncode == 1 and "div_by_zero" in r_e19_pkg_fn.stdout, (
            f"E19 pkg `--all --fn badDiv` must detect div_by_zero:\n{r_e19_pkg_fn.stdout}\n{r_e19_pkg_fn.stderr}"
        )

        # P2-C: Dual source roots (`src/` + `lib/`) must both be verified and included in `--dump-core`,
        # while external path dependencies (`ext_dep`) are excluded!
        e19_ext = tmp / "e19_ext_dep"
        (e19_ext / "src").mkdir(parents=True)
        (e19_ext / "sidra.toml").write_text('name = "e19_ext_dep"\nversion = "0.1.0"\n', encoding="utf-8")
        (e19_ext / "src" / "depmod.sdr").write_text(
            "pub def depOk(x: Int): Int = x\n"
            "pub def depBad(d: Int): Int = 10 / d\n",
            encoding="utf-8",
            newline="\n",
        )

        e19_dual = tmp / "e19_dual_pkg"
        (e19_dual / "src").mkdir(parents=True)
        (e19_dual / "lib").mkdir(parents=True)
        (e19_dual / "sidra.toml").write_text(
            'name = "e19_dual_pkg"\nversion = "0.1.0"\n\n[deps]\ne19_ext_dep = { path = "../e19_ext_dep" }\n',
            encoding="utf-8",
            newline="\n",
        )
        (e19_dual / "src" / "alpha.sdr").write_text(
            "use e19_ext_dep.depmod.depOk\n"
            "pub verified def srcOk(x: Int): Int = x\n"
            "pub verified def srcUseDep(x: Int): Int = depOk(x)\n",
            encoding="utf-8",
            newline="\n",
        )
        (e19_dual / "lib" / "extra.sdr").write_text(
            "pub verified def libOk(x: Int): Int = x\n"
            "pub def libDiv(d: Int): Int = 10 / d\n",
            encoding="utf-8",
            newline="\n",
        )
        dual_dump = tmp / "e19_dual_core.sexp"
        r_dual_all = run(
            [sidra_abs, "verify", "--all", "--dump-core", str(dual_dump), "--json", "--solver", z3_bin],
            cwd=e19_dual,
        )
        assert r_dual_all.returncode == 1, f"E19 P2-C dual roots `--all` expected libDiv failure:\n{r_dual_all.stdout}\n{r_dual_all.stderr}"
        j_dual_all = json.loads(r_dual_all.stdout)
        obs_fns = {o["fn"] for o in j_dual_all["obligations"]}
        assert any("libDiv" in fn for fn in obs_fns), f"E19 P2-C expected libDiv obligation: {j_dual_all}"
        assert not any("depBad" in fn for fn in obs_fns), f"E19 P2-C must not verify external depBad: {j_dual_all}"
        dump_txt = dual_dump.read_text(encoding="utf-8")
        assert "libDiv" in dump_txt and "srcOk" in dump_txt and "depBad" not in dump_txt, (
            f"E19 P2-C dump-core roots mismatch:\n{dump_txt[:600]}"
        )
        r_dual_fn = run(
            [sidra_abs, "verify", "--all", "--fn", "libDiv", "--json", "--solver", z3_bin],
            cwd=e19_dual,
        )
        assert r_dual_fn.returncode == 1 and "div_by_zero" in r_dual_fn.stdout, (
            f"E19 P2-C `--fn libDiv` must target second source root:\n{r_dual_fn.stdout}\n{r_dual_fn.stderr}"
        )

        # P2-D: Explicit missing `entry = "src/absent.sdr"` MUST error rather than silently falling back!
        e19_p2d = tmp / "e19_p2d_absent_entry"
        (e19_p2d / "src").mkdir(parents=True)
        (e19_p2d / "sidra.toml").write_text('name = "e19_p2d_absent_entry"\nversion = "0.1.0"\nentry = "src/absent.sdr"\n', encoding="utf-8")
        (e19_p2d / "src" / "alpha.sdr").write_text("pub verified def okFn(x: Int): Int = x\n", encoding="utf-8", newline="\n")
        r_p2d_chk = subprocess.run([sidra_abs, "check"], cwd=e19_p2d, capture_output=True, text=True)
        assert r_p2d_chk.returncode != 0, f"E19 P2-D `sidra check` must fail on missing explicit entry:\n{r_p2d_chk.stdout}\n{r_p2d_chk.stderr}"
        r_p2d_ver = run([sidra_abs, "verify", "--solver", z3_bin], cwd=e19_p2d)
        assert r_p2d_ver.returncode != 0, f"E19 P2-D `sidra verify` must fail on missing explicit entry:\n{r_p2d_ver.stdout}\n{r_p2d_ver.stderr}"

        # R2-P2-3 & R3-P2: host-aware canonical scope filtering across `"source"` and POSIX `"q:r"`
        # (relative/absolute `--src-root` x entry combinations, `.`, `./`, `/`), plus `--pkg` outside scope
        dir_names = ["source", "q:r"] if os.name == "posix" else ["source"]
        for d_idx, dir_name in enumerate(dir_names):
            top_dir = tmp / f"e19_r3_sr_{d_idx}"
            src_dir = top_dir / dir_name
            (src_dir / "nested").mkdir(parents=True)
            (src_dir / "nested" / "helper.sdr").write_text(
                "pub def square(x: Int): Int\n"
                "    ensures r -> r >= 0\n"
                "= if (x > -256 && x < 256) x * x else 0\n",
                encoding="utf-8",
                newline="\n",
            )
            (src_dir / "entry.sdr").write_text(
                "use nested.helper.square\n"
                "pub def topFn(x: Int): Int\n"
                "    ensures r -> r >= 0\n"
                "= square(x)\n",
                encoding="utf-8",
                newline="\n",
            )
            abs_root = str(src_dir.resolve())
            abs_entry_sym = str(src_dir / "entry.sdr")
            abs_entry_res = str((src_dir / "entry.sdr").resolve())
            rel_entry = f"{dir_name}/entry.sdr"
            combos = [
                ("rel_rel", top_dir, dir_name, rel_entry),
                ("abs_abs", top_dir, abs_root, abs_entry_res),
                ("rel_abs", top_dir, dir_name, abs_entry_sym),
                ("abs_rel", top_dir, abs_root, rel_entry),
                ("dot_rel", src_dir, ".", "entry.sdr"),
                ("dot_abs", src_dir, ".", abs_entry_sym),
                ("dotslash_rel", src_dir, "./", "entry.sdr"),
                ("slash_rel", top_dir, "/", rel_entry),
                ("slash_abs", src_dir, "/", abs_entry_res),
            ]
            for label, run_cwd, sr_flag, entry_arg in combos:
                sr_dump = tmp / f"e19_r3_{d_idx}_{label}.sexp"
                r_sr_all = run(
                    [sidra_abs, "verify", "--src-root", sr_flag, "--all", "--dump-core", str(sr_dump), "--json", "--solver", z3_bin, entry_arg],
                    cwd=run_cwd,
                )
                assert r_sr_all.returncode == 0, f"E19 R3 `{dir_name}/{label}` --all failed:\n{r_sr_all.stdout}\n{r_sr_all.stderr}"
                j_sr_all = json.loads(r_sr_all.stdout)
                assert j_sr_all["functions"] == 2 and j_sr_all["proved"] >= 2 and j_sr_all["failed"] == 0, (
                    f"E19 R3 `{dir_name}/{label}` expected 2 fns & >=2 proved: {j_sr_all}"
                )
                assert "nested.helper.square" in sr_dump.read_text(encoding="utf-8"), (
                    f"E19 R3 `{dir_name}/{label}` `--dump-core` missing nested.helper.square"
                )
                r_sr_fn = run(
                    [sidra_abs, "verify", "--src-root", sr_flag, "--fn", "square", "--json", "--solver", z3_bin, entry_arg],
                    cwd=run_cwd,
                )
                assert r_sr_fn.returncode == 0 and json.loads(r_sr_fn.stdout)["functions"] == 1, (
                    f"E19 R3 `{dir_name}/{label}` --fn square failed:\n{r_sr_fn.stdout}\n{r_sr_fn.stderr}"
                )

        # R3-P2 external dep scope isolation: `--pkg dep=../shared` and `--pkg dep=libs/../../shared`
        ext_root = tmp / "e19_r3_ext_scope"
        (ext_root / "shared").mkdir(parents=True)
        (ext_root / "pkg" / "libs" / "inner").mkdir(parents=True)
        (ext_root / "shared" / "leaf.sdr").write_text(
            "pub def extHelper(x: Int): Int\n"
            "    ensures r -> r >= 0\n"
            "= if (x > 0) x else 0\n"
            "pub def extBad(x: Int): Int\n"
            "    ensures r -> false\n"
            "= x\n",
            encoding="utf-8",
            newline="\n",
        )
        (ext_root / "pkg" / "entry.sdr").write_text(
            "use dep.leaf.extHelper\n"
            "pub def pkgFn(x: Int): Int\n"
            "    ensures r -> r >= 0\n"
            "= extHelper(x)\n",
            encoding="utf-8",
            newline="\n",
        )
        for dep_tag, dep_path in [("parent", "../shared"), ("mid_dotdot", "libs/../../shared")]:
            dep_dump = tmp / f"e19_r3_dep_{dep_tag}.sexp"
            r_dep = run(
                [
                    sidra_abs, "verify", "--src-root", ".", "--pkg", f"dep={dep_path}",
                    "--all", "--dump-core", str(dep_dump), "--json", "--solver", z3_bin, "entry.sdr",
                ],
                cwd=ext_root / "pkg",
            )
            assert r_dep.returncode == 0, f"E19 R3 `--pkg dep={dep_path}` failed:\n{r_dep.stdout}\n{r_dep.stderr}"
            j_dep = json.loads(r_dep.stdout)
            ob_fns = [ob["fn"] for ob in j_dep.get("obligations", [])]
            assert j_dep["functions"] == 1 and j_dep["proved"] >= 1 and j_dep["failed"] == 0 and ob_fns == ["pkgFn"], (
                f"E19 R3 `--pkg dep={dep_path}` must verify only pkgFn (exclude dep): {j_dep}"
            )
            assert "extBad" not in dep_dump.read_text(encoding="utf-8"), (
                f"E19 R3 `--pkg dep={dep_path}` unexpectedly included extBad in dump-core"
            )



def _run_d2(sidra: str, runtime: str, repo_root: Path, concurrent_pool: bool = False) -> None:
    with tempfile.TemporaryDirectory(prefix="sidra_d2_") as td2:
        tmp2 = Path(td2)
        d2_env = os.environ.copy()
        d2_env["SIDRA_CACHE_DIR"] = str(tmp2 / "cache")
        if (concurrent_pool or d2_env.get("SIDRA_VERIFY_CONCURRENT") == "1") and not d2_env.get("SIDRA_JOBS"):
            # Use up to 4 CGU clang jobs on >=4-core hosts so _run_d2 finishes fast
            # without saturating all cores during Z3 verification.
            cpus = os.cpu_count() or 4
            d2_jobs = 1 if cpus <= 2 else min(4, max(2, cpus // 2))
            d2_env["SIDRA_JOBS"] = str(d2_jobs)
        checked_bin = tmp2 / ("sidra_checked.exe" if sys.platform == "win32" else "sidra_checked")
        # `--dev` (`-O0` + B1 tail-rec loop lowering) compiles the full compiler with live
        # runtime contracts ~3-4x faster than `-O1` on POSIX while keeping O(1) stack on
        # self-check; keep `-O1` on Windows where the default thread stack is 1 MiB.
        opt_flag = "-O1" if sys.platform == "win32" else "--dev"
        r_chk_build = run([
            sidra, "--contracts=check", "--src-root", str(repo_root),
            "--runtime", runtime, opt_flag, "-o", str(checked_bin),
            str(repo_root / "src" / "sidra.sdr"),
        ], env=d2_env)
        assert r_chk_build.returncode == 0, f"D2 sidra_checked build failed:\n{r_chk_build.stdout}\n{r_chk_build.stderr}"
        # Verify contracts are genuinely live (not erased) in sidra_checked
        bin_bytes = checked_bin.read_bytes()
        assert b"Contract error:" in bin_bytes, "D2 sidra_checked binary missing live 'Contract error:' strings!"
        # Self-check the entire compiler under live runtime contracts
        r_self = run([str(checked_bin), "check", "--src-root", str(repo_root), str(repo_root / "src" / "sidra.sdr")], env=d2_env)
        assert r_self.returncode == 0, f"D2 sidra_checked self-check failed:\n{r_self.stdout}\n{r_self.stderr}"
        # Multi-backend codegen under live runtime contracts (native IR, wasm-gc, js),
        # exercising HOF combinator opt, `$spec$`, `$flat$`, and known-match reduction live!
        mini = tmp2 / "d2_mini.sdr"
        mini.write_text(
            "use std.option.{Option, Some, None}\n"
            "use std.str.{intToStr}\n"
            "def foldLoop(xs: List Int, acc: Int, cb: Int -> Int): Int = match xs {\n"
            "    Nil -> acc,\n"
            "    Cons(h, t) -> foldLoop(t, acc + cb(h), cb),\n"
            "}\n"
            "def compute(k: Int): Int = {\n"
            "    let bias = match Some(k) { Some(v) -> v, None -> 0 };\n"
            "    let stepCls = (z: Int) -> {\n"
            "        let c = cellNew(0);\n"
            "        while (cellGet(c) < z) { cellSet(c, cellGet(c) + bias) };\n"
            "        cellGet(c)\n"
            "    };\n"
            "    foldLoop([1, 2, 3], 0, (x: Int) -> x * 2 + bias) + stepCls(5)\n"
            "}\n"
            "def main(): Void = printLn(intToStr(compute(4)))\n",
            encoding="utf-8",
            newline="\n",
        )
        r_nat = run([str(checked_bin), "-O2", "-e", "-o", str(tmp2 / "mini.ll"), str(mini)], env=d2_env)
        assert r_nat.returncode == 0, f"D2 native codegen failed:\n{r_nat.stdout}\n{r_nat.stderr}"
        mini_ll_txt = (tmp2 / "mini.ll").read_text(encoding="utf-8")
        assert "foldLoop$spec$" in mini_ll_txt and "$flat$" in mini_ll_txt, (
            "D2 sidra_checked -O2 missing live $spec$ / $flat$ optimization!"
        )
        r_wgc = run([str(checked_bin), "-O2", "--target", "wasm-gc", "-o", str(tmp2 / "mini.wasm"), str(mini)], env=d2_env)
        assert r_wgc.returncode == 0, f"D2 wasm-gc codegen failed:\n{r_wgc.stdout}\n{r_wgc.stderr}"
        r_js = run([str(checked_bin), "-O2", "--target", "js", "-o", str(tmp2 / "mini.mjs"), str(mini)], env=d2_env)
        assert r_js.returncode == 0, f"D2 js codegen failed:\n{r_js.stdout}\n{r_js.stderr}"
        print("PASS [d2_sidra_checked]: live contracts embedded, self-check + native/wasm-gc/js codegen passed")


def _run_d2_fast(sidra: str, runtime: str, repo_root: Path) -> None:
    """Fast multi-module `--contracts=check` smoke check for PR mode (B5).
    Full-compiler `--contracts=check` rebuild (`_run_d2`) runs on main, Nightly,
    verify PRs, and default local runs (`SIDRA_VERIFY_D2=1`).
    """
    with tempfile.TemporaryDirectory(prefix="sidra_d2_fast_") as td2:
        tmp2 = Path(td2)
        (tmp2 / "src").mkdir(parents=True)
        (tmp2 / "sidra.toml").write_text('name = "d2_fast"\nversion = "0.1.0"\n', encoding="utf-8")
        (tmp2 / "src" / "math.sdr").write_text(
            "pub verified def incPos(x: Int): Int\n"
            "    requires x >= 0 && x < 1000000\n"
            "    ensures r -> r == x + 1\n"
            "= x + 1\n",
            encoding="utf-8",
            newline="\n",
        )
        (tmp2 / "src" / "main.sdr").write_text(
            "use std.str.intToStr\n"
            "use math.incPos\n"
            "def main(): Void = printLn(intToStr(incPos(41)))\n",
            encoding="utf-8",
            newline="\n",
        )
        out_bin = tmp2 / ("d2_fast.exe" if sys.platform == "win32" else "d2_fast")
        r_bld = run([
            str(Path(sidra).resolve()), "build", "--contracts=check", "--dev",
            "--runtime", str(Path(runtime).resolve()), "-o", str(out_bin),
        ], cwd=tmp2)
        assert r_bld.returncode == 0, f"D2 fast build failed:\n{r_bld.stdout}\n{r_bld.stderr}"
        assert b"Contract error:" in out_bin.read_bytes(), "D2 fast binary missing live 'Contract error:'!"
        r_run = run([str(out_bin)])
        assert r_run.returncode == 0 and r_run.stdout.strip() == "42", (r_run.returncode, r_run.stdout, r_run.stderr)
        print("PASS [d2_fast_contracts_check]: multi-module --contracts=check smoke passed (full _run_d2 deferred via SIDRA_VERIFY_D2=0)")


def _verify_stdlib_batch(sidra: str, z3_bin: str, mod_keys: list[str]) -> None:
    jobs = [{"id": mk, "file": mk} for mk in mod_keys]
    res = _run_verify_batch(sidra, z3_bin, jobs)
    for mod_key in mod_keys:
        ec, j_sf = res[mod_key]
        assert ec == 0, f"stdlib verify failed for {mod_key}:\n{j_sf}"
        assert j_sf["ok"] is True and j_sf["failed"] == 0 and j_sf["unknown"] == 0, (
            f"stdlib module {mod_key} not clean under sidra verify: {j_sf}"
        )


def _run_shared_calls(sidra: str, z3_bin: str) -> None:
    with tempfile.TemporaryDirectory(prefix="sidra_shared_calls_") as td:
        td_p = Path(td)
        f = td_p / "probe.sdr"
        absent_solver = str(td_p / "absent")

        def verify_single(defs_list: list[str], body: str, solver: str = z3_bin) -> dict:
            f.write_text("\n".join(defs_list + [body]) + "\n", encoding="utf-8")
            r = run([sidra, "verify", "--no-project", str(f), "--json", "--solver", solver], timeout=45)
            assert r.stdout.strip(), r.stderr
            return json.loads(r.stdout)

        batch_jobs: list[dict] = []

        def add_batch(jid: str, defs_list: list[str], body: str, solver: str | None = None) -> None:
            fp = str(td_p / f"{jid}.sdr")
            job: dict = {
                "id": jid,
                "file": fp,
                "no_project": True,
                "overlays": [{"path": fp, "content": "\n".join(defs_list + [body]) + "\n"}],
            }
            if solver is not None:
                job["solver"] = solver
            batch_jobs.append(job)

        f20_defs = ["def f0(x: Int): Int = x + 1"] + [
            f"def f{i}(x: Int): Int = f{i-1}(x) + f{i-1}(x)" for i in range(1, 21)
        ]
        add_batch("empty", f20_defs, "verified def probe(x: Int): Int = f20(x)", absent_solver)
        for offset in (0, 1):
            add_batch(
                f"f20_off_{offset}",
                f20_defs,
                f"verified def probe(x: Int): Int\n    ensures r -> r == (x + 1) * 1048576 + {offset}\n= f20(x)",
            )
        add_batch(
            "branch",
            f20_defs,
            "verified def probe(x: Int, b: Bool): Int\n"
            "    ensures r -> r == (if (b) x + 1 else x + 2)\n"
            "= if (b) f0(x) else f0(x + 1)",
        )
        add_batch(
            "req",
            f20_defs,
            "def partial(x: Int): Int\n    requires x > 0\n= x\n"
            "verified def probe(x: Int): Int = partial(x) + partial(x)",
        )
        add_batch(
            "sibling",
            f20_defs,
            "verified def probe(x: Int, b: Bool): Int\n"
            "    ensures r -> r == x + 1\n= if (b) f0(x) else f0(x)",
        )
        u15_defs = ["def u0(x: Int): Int = x"] + [
            f"def u{i}(x: Int): Int = u{i-1}(x + 1) + u{i-1}(x - 1)" for i in range(1, 16)
        ]
        add_batch("wide", u15_defs, "verified def probe(x: Int): Int = u15(x)", absent_solver)
        d80_defs = ["def d0(x: Int): Int = x"] + [f"def d{i}(x: Int): Int = d{i-1}(x)" for i in range(1, 81)]
        add_batch(
            "limited_d80",
            d80_defs,
            "def positive(x: Int): Int\n    requires x > 0\n= x\n"
            "verified def probe(x: Int, b: Bool): Int = { let y = d80(x); assert(b); positive(0) + y }",
        )
        p20_defs = ["def p0(x: Int): Int = x + 1"] + [
            f"def p{i}(x: Int): Int\n    ensures r -> p{i-1}(x) == p{i-1}(x)\n= x" for i in range(1, 21)
        ]
        add_batch("post_empty", p20_defs, "verified def probe(x: Int): Int = p20(x)", absent_solver)
        add_batch(
            "limited_p20",
            p20_defs,
            "def positive(x: Int): Int\n    requires x > 0\n= x\n"
            "verified def probe(x: Int): Int\n    ensures r -> false\n"
            "= { let y = p20(x); let z = positive(0); y / z }",
        )
        for quantified in (False, True):
            q_defs = ["def f0(x: Int): Int = x + 1"]
            for i in range(1, 11):
                call = f"f{i-1}(x+x+x+x)"
                q_defs.append(f"def f{i}(x: Int): Int = " + (call if quantified else f"{call} + {call}"))
            body = "x" if quantified else "f10(x)"
            good = ("forall (j: Int) -> f10(j) == j * 1048576 + 1" if quantified
                    else "r == (x * 1048576 + 1) * 1024")
            add_batch(f"q_good_{int(quantified)}", q_defs, f"verified def probe(x: Int): Int\n    ensures r -> {good}\n= {body}")

        inc_defs = ["def inc(x: Int): Int = x + 1"]
        for delta in (1, 2):
            add_batch(
                f"scoped_{delta}",
                inc_defs,
                "verified def probe(x: Int): Int\n"
                "    ensures r -> forall (i: Int) -> forall (j: Int) -> "
                f"inc(i+j) == i+j+{delta}\n= x",
            )
        for terms in (2, 240):
            padding = " + 0" * terms
            for step in (1, 0):
                add_batch(
                    f"loop_{terms}_{step}",
                    [],
                    "verified def down(): Int = {\n"
                    "    let i = cell 4;\n"
                    "    while (@i > 0) invariant @i >= 0\n"
                    f"        decreases @i{padding}\n"
                    f"    {{ i <- @i - {step} }}; @i\n}}",
                )
        add_batch(
            "helper",
            [],
            "def measure(x: Int, c: Cell Int): Int\n"
            "    ensures r -> r == x\n= x\n"
            "verified def down(): Int = {\n"
            "    let i = cell 4;\n"
            "    while (@i > 0) invariant @i >= 0 decreases measure(@i, i)\n"
            "    { assert(@i > 0); i <- @i - 1 }; @i\n}",
        )
        padding = " + 0" * 240
        for fallback in (0, 2):
            add_batch(
                f"guarded_{fallback}",
                [],
                "verified def select(x: Int): Int\n"
                "    ensures r -> r == (if (x > 0) 1 else 0)\n"
                f"= match x {{ _ if (x{padding} > 0) -> 1, "
                f"_ -> {{ assert(x <= 0); {fallback} }} }}",
            )
        skip_arms = [
            "_ -> 1, _ if ({ assume(false); true }) -> 0, _ -> 0",
            "0 -> 1, _ if ({ assume(false); true }) -> 0, _ -> 0",
            "0 if ({ assume(false); true }) -> 0, _ -> 1",
        ]
        for s_idx, arms in enumerate(skip_arms):
            add_batch(
                f"skipped_{s_idx}",
                [],
                f"verified def select(x: Int): Int\n    ensures r -> r != 1\n= match x {{ {arms} }}",
            )

        res = _run_verify_batch(sidra, z3_bin, batch_jobs, timeout=90)
        empty = res["empty"][1]
        assert empty["ok"] and empty["functions"] == 1 and empty["obligations"] == [], empty
        for offset in (0, 1):
            result = res[f"f20_off_{offset}"][1]
            assert result["proved" if offset == 0 else "failed"] == 1, result
        assert res["branch"][1]["proved"] == 1, res["branch"][1]
        assert res["req"][1]["failed"] == 2, res["req"][1]
        assert res["sibling"][1]["proved"] == 1, res["sibling"][1]
        wide = res["wide"][1]
        assert wide["ok"] and wide["obligations"] == [], wide
        limited_d80 = res["limited_d80"][1]
        assert limited_d80["failed"] == 2 and not limited_d80["ok"], limited_d80
        post = res["post_empty"][1]
        assert post["ok"] and post["obligations"] == [], post
        limited_p20 = res["limited_p20"][1]
        assert {o["kind"] for o in limited_p20["obligations"] if o["status"] == "failed"} == {
            "requires", "div_by_zero", "ensures"}, limited_p20
        for quantified in (False, True):
            result = res[f"q_good_{int(quantified)}"][1]
            assert result["proved"] == 1 and result["ok"], result
        for delta in (1, 2):
            scoped = res[f"scoped_{delta}"][1]
            assert scoped["proved" if delta == 1 else "failed"] == 1, scoped
        for terms in (2, 240):
            for step in (1, 0):
                loop = res[f"loop_{terms}_{step}"][1]
                assert [(o["kind"], o["status"]) for o in loop["obligations"]] == [
                    ("invariant_init", "proved"),
                    ("decreases", "proved" if step else "failed"),
                    ("invariant_preserve", "proved"),
                ], loop
        helper = res["helper"][1]
        assert helper["ok"] and helper["proved"] == 4, helper
        for fallback in (0, 2):
            guarded = res[f"guarded_{fallback}"][1]
            assert [(o["kind"], o["status"]) for o in guarded["obligations"]] == [
                ("assert", "proved"), ("ensures", "proved" if fallback == 0 else "failed"),
            ], guarded
        for s_idx in range(len(skip_arms)):
            skipped = res[f"skipped_{s_idx}"][1]
            assert skipped["failed"] == 1 and skipped["unknown"] == 0, skipped

        # Check actual solver input (including a negative VC, so the test
        # cannot pass by skipping the formula). Use real Z3 on all platforms.
        solver = z3_bin
        capture = td_p / "vc.smt2"
        if os.name == "posix":
            wrapper = td_p / "capture"
            wrapper.write_text(f'#!/bin/sh\ncp "$2" {shlex.quote(str(capture))}\n'
                               f'exec {shlex.quote(z3_bin)} "$@"\n', encoding="utf-8")
            wrapper.chmod(0o700)
            solver = str(wrapper)
        for quantified in (False, True):
            q_defs = ["def f0(x: Int): Int = x + 1"]
            for i in range(1, 11):
                call = f"f{i-1}(x+x+x+x)"
                q_defs.append(f"def f{i}(x: Int): Int = " + (call if quantified else f"{call} + {call}"))
            spec = "forall (j: Int) -> f10(j) == 0" if quantified else "r == 0"
            body = "x" if quantified else "f10(x)"
            bad = verify_single(q_defs, f"verified def probe(x: Int): Int\n    ensures r -> {spec}\n= {body}", solver)
            assert bad["failed"] == 1 and bad["unknown"] == 0, bad
            if os.name == "posix":
                assert capture.stat().st_size < 32768, capture.stat().st_size
                if quantified:
                    assert "(let " in capture.read_text(encoding="utf-8")
        lets = "".join(f"let t{i+1} = t{i}+t{i}+t{i}+t{i}; " for i in range(9))
        local = verify_single([], "verified def probe(x: Int): Int\n"
                              f"    ensures r -> forall (t0: Int) -> {{ {lets}t9 == t0 * 262144 }}\n= x", solver)
        assert local["proved"] == 1 and local["ok"], local
        if os.name == "posix":
            assert capture.stat().st_size < 32768, capture.stat().st_size
        print("PASS [shared_calls]: bounded expansion, scoped sharing, loop measures and match guards")


def _run_solver_dispatch(sidra: str, z3: str) -> None:
    if os.name != "posix":
        return
    from concurrent.futures import ThreadPoolExecutor

    with tempfile.TemporaryDirectory(prefix="sidra_vc_") as td:
        root = Path(td)
        src = root / "probe.sdr"
        trace = root / "trace"
        trace.mkdir()
        store = root / "sidra" / "verify"
        # Log the exact transport. Forward real queries to Z3, or simulate a
        # controlled solver response without depending on optional binaries.
        wrapper = f"#!{sys.executable}\n" + r'''
import os, pathlib, re, subprocess, sys, time
env = os.environ
if "--version" in sys.argv:
    print(env["VERSION"])
    sys.exit(0 if env["VERSION"] else 1)
name = pathlib.Path(sys.argv[0]).resolve().name
script = pathlib.Path(sys.argv[-1]).read_text()
log = pathlib.Path(env["TRACE"]) / (name + "-" + str(os.getpid()))
log.write_text(script)
mode = env["MODE"]
if mode == "finish":
    assert "(set-option :timeout 2147483647)" in script
    subprocess.run([env["REAL_Z3"], *sys.argv[1:]], check=True)
    os.close(1)
    os.close(2)
    time.sleep(.15)
    os._exit(0)
if mode == "slow":
    if name == "cvc5":
        assert "--tlimit-per=150" in sys.argv
    elif name == "bitwuzla":
        assert sys.argv[sys.argv.index("--time-limit-per") + 1] == "150"
    else:
        assert "(set-option :timeout 150)" in script
    time.sleep(.4)
if mode == "real" or (mode == "slow" and name == "z3"):
    os.execv(env["REAL_Z3"], [env["REAL_Z3"], "-smt2", sys.argv[-1]])
if mode == "timeout":
    time.sleep(3)
if mode == "stderr" or (mode == "shard" and "@@SDR_BEGIN_0@@" in script):
    print("error", file=sys.stderr)
if mode == "shard":
    assert "--incremental" in sys.argv and "--tlimit-per=5000" in sys.argv
    time.sleep(.2)
    log.with_suffix(".end").touch()
if "(push " in script:
    for marker in re.findall(r'\(echo "([^"]+)"\)', script):
        print('"' + marker + '"')
        if "CHECK" in marker:
            print("unsat")
else:
    print("unknown" if mode == "unknown" else "unsat")
if mode == "error":
    sys.exit(2)
'''
        for name in ("z3", "cvc5", "bitwuzla"):
            path = root / name
            path.write_text(wrapper)
            path.chmod(0o700)

        def verify(*args, jobs=4, mode="real", version="1", ok=True):
            env = dict(os.environ, XDG_CACHE_HOME=td, SIDRA_JOBS=str(jobs),
                       SIDRA_JOBSERVER_DIR=str(root / "jobserver"),
                       SIDRA_MAX_GLOBAL_JOBS=str(jobs), TRACE=str(trace),
                       REAL_Z3=z3, MODE=mode, VERSION=version, PATH=td + os.pathsep + os.environ["PATH"])
            env.pop("SIDRA_CACHE_DIR", None)
            r = run([sidra, "verify", "--no-project", "--json", "--timeout", "5000",
                     *args, str(src)], env=env, timeout=40)
            assert r.returncode == (0 if ok else 1), (r.stdout, r.stderr)
            return json.loads(r.stdout)

        def logs():
            entries = {p.name: p.read_text() for p in trace.iterdir()}
            for p in trace.iterdir():
                p.unlink()
            return entries

        src.write_text("""\
verified def ar(a: ImmArray Int, i: Int): Int
    requires i >= 0 && i < immArrayLen(a)
    ensures r -> r == immArrayGet(a,i)
= immArrayGet(a,i)
verified def scalar(forall_x: Int): Int
    ensures r -> r == forall_x
= forall_x
verified def quant(x: Int): Int
    ensures r -> forall (i: Int) -> i == i
= x
verified def string(s: String): Int
    ensures r -> r >= 0
= strLen(s)
def fib(n: Int): Int
    requires n >= 0
    decreases n
= if (n <= 1) n else fib(n - 1) + fib(n - 2)
verified def uf(n: Int): Int
    requires n >= 0
    ensures r -> r == fib(n)
= fib(n)
""")
        auto = verify("--no-cache")
        records = logs()
        assert {s.splitlines()[0] for s in records.values()} == {
            "(set-logic " + logic + ")" for logic in ("ALL", "QF_BV", "QF_ABV", "QF_AUFBV")}
        for name, script in records.items():
            assert name.startswith("z3-" if "(set-logic ALL)" in script else "bitwuzla-"), (name, script)
            if "(forall " in script or "__uf_strLen" in script:
                assert script.startswith("(set-logic ALL)")
            if "v_forall_x_" in script:
                assert script.startswith("(set-logic QF_BV)")
        def _strip_arith_logic(doc: dict) -> dict:
            out = json.loads(json.dumps(doc))
            for ob in out.get("obligations", []):
                if ob.get("logic") in ("QF_BV", "QF_AUFBV", "QF_LIA", "QF_UFLIA", "QF_NIA", "QF_UFNIA"):
                    ob["logic"] = "<BV_OR_ARITH>"
            return out

        assert _strip_arith_logic(verify("--solver", "z3", "--no-cache", jobs=1)) == _strip_arith_logic(auto)
        assert all(n.startswith("z3-") for n in logs())
        assert _strip_arith_logic(verify("--no-cache", version="")) == _strip_arith_logic(auto)
        fallback = logs()
        assert fallback and all(n.startswith("z3-") for n in fallback)
        assert not store.exists()

        good = "verified def f(x: Int): Int\n    ensures r -> r == x\n= x\n"
        src.write_text(good)
        with ThreadPoolExecutor(max_workers=4) as pool:
            cold = list(pool.map(lambda _: verify(), range(4)))
        assert cold.count(cold[0]) == 4 and logs()
        proof, = (p for p in store.rglob("*") if p.is_file())
        assert proof.read_text() == f"unsat {proof.stem}\n" and len(proof.stem) == 64
        assert verify() == cold[0] and not logs()
        # Freestanding disables object caching, but the same pruned VC
        # remains reusable unless the caller explicitly requests --no-cache.
        assert verify("--freestanding") == cold[0] and not logs()
        assert verify("--no-cache", "--freestanding") == cold[0] and logs()
        assert verify("--freestanding", "--no-cache") == cold[0] and logs()
        proof.write_text("unsat " + "0" * 64 + "\n")
        assert verify() == cold[0] and logs()
        # Timeout monotonicity: `unsat` proved at 5000ms is reused at 6000ms with 0 solver calls.
        assert verify("--timeout", "6000") == cold[0] and not logs()
        for args, ver in [(("--no-cache",), "1"),
                          (("--solver", "z3"), "1"), ((), "2"), ((), "")]:
            assert verify(*args, version=ver) == cold[0] and logs()
        before = set(store.rglob("*.proved"))
        assert len(before) == 3
        src.write_text(good.replace("r == x", "r > x"))
        for mode in ("real", "unknown", "error", "stderr", "timeout"):
            for _ in range(2):
                r = verify("--timeout", "700" if mode == "timeout" else "5000", mode=mode, ok=False)
                assert r["failed" if mode == "real" else "unknown"] == 1 and logs(), r
            assert set(store.rglob("*.proved")) == before

        # One contaminated four-VC shard must not replay the other twelve.
        src.write_text("".join(good.replace("def f(", f"def f{i}(") for i in range(16)))
        serial = verify("--solver", "z3", "--no-cache", jobs=1)
        logs()
        assert verify("--solver", "cvc5", "--no-cache", mode="shard") == serial
        starts = [p for p in trace.iterdir() if p.suffix != ".end"]
        assert len(starts) == 8 and sum("(push " in p.read_text() for p in starts) == 4
        assert any(a != b and a.stat().st_mtime_ns <= b.stat().st_mtime_ns < a.with_suffix(".end").stat().st_mtime_ns
                   for a in starts for b in starts)
        logs()
        src.write_text(src.read_text().replace("r == x", "r > x", 2))
        one = verify("--no-cache", jobs=1, ok=False)
        assert one["failed"] == 2 and one == verify("--no-cache", jobs=4, ok=False)

        # Identical-body functions (per-fn vcNextSym=0) collapse to 1 raw SMT2 proof entry.
        logs()
        src.write_text("".join(good.replace("def f(", f"def f{i}(") for i in range(4)))
        alpha_before = set(store.rglob("*.proved"))
        assert verify("--solver", "z3", jobs=1)["proved"] == 4
        assert len(set(store.rglob("*.proved")) - alpha_before) <= 1

        # Process startup exceeds the per-check deadline. Compare a single
        # batch, four singleton jobs and one remaining miss after cache hits.
        logs()
        src.write_text("".join(
            f"verified def d{i}(x: Int): Int\n    requires x >= 0 && x <= 1000\n    ensures r -> r == x + {i + 1}\n= x + {i + 1}\n"
            for i in range(4)
        ))
        alias = root / "bw-local"
        alias.symlink_to(root / "bitwuzla")
        for solver in ("z3", "cvc5", str(alias)):
            args = ("--solver", solver, "--timeout", "150")
            batch = verify(*args, "--no-cache", jobs=1, mode="slow")
            assert batch["proved"] == 4 and len(logs()) == 1
            assert verify(*args, "--no-cache", jobs=4, mode="slow") == batch
            assert len(logs()) == 4

            existing = set(store.rglob("*.proved"))
            assert verify(*args, jobs=1, mode="slow") == batch and len(logs()) == 1
            new_proofs = set(store.rglob("*.proved")) - existing
            assert len(new_proofs) == 4
            new_proofs.pop().unlink()
            assert verify(*args, jobs=4, mode="slow") == batch and len(logs()) == 1

        # The solver closes its pipes before process teardown. Adding
        # startup grace to INT32_MAX must not turn the final wait into a poll.
        args = ("--solver", "z3", "--timeout", "2147483647", "--no-cache")
        serial = verify(*args, jobs=1, mode="finish")
        assert serial["proved"] == 4 and len(logs()) == 1
        assert verify(*args, jobs=4, mode="finish") == serial and len(logs()) == 4
        # Exercise the outer multiply and addition limits independently
        # of any real solver's supported range of timeout arguments.
        for jobs, ms in ((1, 1 << 61), (4, (1 << 63) - 1)):
            wide = verify("--solver", "z3", "--timeout", str(ms), "--no-cache", jobs=jobs, mode="wide")
            assert wide == serial
            scripts = logs()
            assert len(scripts) == jobs and all(f"(set-option :timeout {ms})" in s for s in scripts.values())
        print("PASS [solver_dispatch]: logic, routing, proof reuse, recovery, ordered workers, startup grace")


def _run_solver_invariants(sidra: str, z3: str) -> None:
    with tempfile.TemporaryDirectory(prefix="sidra_solver_modes_") as td:
        p = Path(td).resolve()
        (p / "sidra.toml").write_text('[package]\nname = "probe"\nversion = "0.1.0"\nentry = "src/main.sdr"\n')
        (p / "src").mkdir()
        src = p / "src/main.sdr"
        (p / "src/helper.sdr").write_text("pub def select(x: Int): Int = x + 1\n")
        instances = ["instance !LocalPod String", "instance !LocalPod Void"]
        specs = ["verified def probe(x: Int): Int\n    ensures r -> r == x + 1\n= select(x)",
                 "verified def identity(x: Int): Int\n    ensures r -> r == x\n= x"]

        for jobs in ("1", "4"):
            env = dict(os.environ, SIDRA_JOBS=jobs, SIDRA_CACHE_DIR=str(p / "build_cache"),
                       SIDRA_CACHE_STATS="1", XDG_CACHE_HOME=td)
            if jobs == "4":
                # Changing declarations requires a full check. First exercise
                # a body-only edit with an unchanged module interface.
                src.write_text(src.read_text() + "// dirty entry only\n")
                warm = run([sidra, "check"], env=env, cwd=p)
                assert warm.returncode == 0 and "check=sdri_hit" in warm.stderr, warm
            src.write_text("use helper.select\nauto concept LocalPod a {}\n" +
                           "\n".join(instances + specs) + "\ndef main(): Void = ()\n")
            check = run([sidra, "check"], env=env, cwd=p)
            assert check.returncode == 0, check.stderr
            out_ll = p / "out.ll"
            out_ll.unlink(missing_ok=True)
            emit = run([sidra, "build", "-e", "-o", str(out_ll)], env=env, cwd=p)
            assert emit.returncode == 0, emit.stderr
            assert out_ll.is_file() and any(
                line.startswith("define ") for line in out_ll.read_text(encoding="utf-8").splitlines()
            ), f"jobs={jobs} out_ll={out_ll} stderr={emit.stderr!r}"
            result = run([sidra, "verify", "--json", "--solver", z3], env=env, cwd=p)
            assert result.returncode == 0, result
            assert json.loads(result.stdout)["proved"] == 2
            instances.reverse()
            specs.reverse()
        print("PASS [solver_modes]: order, shadowing, negative instances, sdri, check/emit/verify")


def _run_stdlib_list_fn_verify(sidra: str, z3_bin: str, repo_root: Path) -> None:
    # Verify real `stdlib/std/control.sdr` with concrete `List Int` entry points so all
    # `List` instance methods (`Len.len`, `Len.isEmpty`, `Lookup.lookup`), their verified
    # helpers (`listLenLoop`, `listDropPrefix`), and `Filterable String Char` are all
    # instantiated and proved end-to-end with zero orphans under `--all --no-cache --check-wired`.
    control_src = (repo_root / "stdlib/std/control.sdr").read_text(encoding="utf-8")
    seed_tail = (
        "\npub def seedListControl(xs: List Int, i: Int): (Int, Bool, Option Int) =\n"
        "    (len(xs), isEmpty(xs), lookup(xs, i))\n"
        "def main(): Void = { let _ = seedListControl([1], -1); () }\n"
    )
    mutants = [
        (
            "len_neg_return",
            "    def len(xs)\n        ensures r -> r >= 0\n    = listLenLoop(xs, 0)",
            "    def len(xs)\n        ensures r -> r >= 0\n    = -1",
            lambda fn: "Len_" in fn and "List" in fn and "_len_" in fn,
            {"ensures"},
        ),
        (
            "isempty_nil_false",
            "    def isEmpty(xs)\n        ensures r -> r <==> match xs { Nil -> true, Cons(_, _) -> false }\n    = match xs {\n        Nil -> true,",
            "    def isEmpty(xs)\n        ensures r -> r <==> match xs { Nil -> true, Cons(_, _) -> false }\n    = match xs {\n        Nil -> false,",
            lambda fn: "Len_" in fn and "List" in fn and "_isEmpty_" in fn,
            {"ensures"},
        ),
        (
            "lookup_bad_neg_guard",
            "        if (idx < 0) None\n        else match listDropPrefix(xs, idx) {",
            "        if (idx == 0) None\n        else match listDropPrefix(xs, idx) {",
            lambda fn: "Lookup_" in fn and "List" in fn and "_lookup_" in fn,
            {"ensures", "requires"},
        ),
        (
            "lookup_neg_drop_arg",
            "        else match listDropPrefix(xs, idx) {",
            "        else match listDropPrefix(xs, idx - 1) {",
            lambda fn: "Lookup_" in fn and "List" in fn and "_lookup_" in fn,
            {"requires"},
        ),
        (
            "len_loop_nil_neg",
            "= match xs {\n    Nil -> acc,\n    Cons(_, tail) -> if (acc < 9223372036854775807) listLenLoop(tail, acc + 1) else acc,",
            "= match xs {\n    Nil -> -1,\n    Cons(_, tail) -> if (acc < 9223372036854775807) listLenLoop(tail, acc + 1) else acc,",
            lambda fn: fn == "listLenLoop_Int",
            {"ensures"},
        ),
        (
            "drop_prefix_no_dec",
            "        Cons(_, tail) -> listDropPrefix(tail, count - 1),",
            "        Cons(_, tail) -> listDropPrefix(tail, count),",
            lambda fn: fn == "listDropPrefix_Int",
            {"decreases"},
        ),
    ]
    list_src = (repo_root / "stdlib/std/list.sdr").read_text(encoding="utf-8")
    equiv_harness = (
        "\n\ndef app(xs: List Int, ys: List Int): List Int = listAppend(xs, ys)\n"
        "def spec(xs: List Int, ys: List Int): List Int = match xs {\n"
        "    Nil -> ys,\n"
        "    Cons(h, t) -> Cons(h, spec(t, ys)),\n"
        "}\n"
    )
    append_mutants = [
        (
            "right_nil_reverses_lhs",
            "        Nil -> xs,\n        _ -> revLoop(revLoop(xs, Nil), ys),",
            "        Nil -> revLoop(xs, Nil),\n        _ -> revLoop(revLoop(xs, Nil), ys),",
        ),
        (
            "nonempty_drops_double_rev",
            "        Nil -> xs,\n        _ -> revLoop(revLoop(xs, Nil), ys),",
            "        Nil -> xs,\n        _ -> revLoop(xs, ys),",
        ),
    ]
    with tempfile.TemporaryDirectory(prefix="sidra_stdlib_ctrl_ver_") as td:
        tmp = Path(td)
        jobs: list[dict] = []

        def _add_ov(jid: str, fname: str, src: str, extra: dict | None = None) -> None:
            fp = str(tmp / fname)
            job: dict = {"id": jid, "file": fp, "no_project": True, "no_cache": True, "overlays": [{"path": fp, "content": src}]}
            if extra:
                job.update(extra)
            jobs.append(job)

        _add_ov("control_seeded", "control_seeded.sdr", control_src + seed_tail, {"all": True, "check_wired": True})
        for label, old_snip, new_snip, _fn_pred, _want_kinds in mutants:
            assert old_snip in control_src, f"mutant {label} target snippet missing from control.sdr"
            _add_ov(f"cm:{label}", f"control_{label}.sdr", control_src.replace(old_snip, new_snip, 1) + seed_tail, {"all": True})

        _add_ov(
            "while_inv",
            "while_inv.sdr",
            "pub verified def countDown(n: Int): Int\n"
            "    requires n >= 0\n"
            "    ensures r -> r == 0\n"
            "= {\n"
            "    let i = cell n;\n"
            "    while (@i > 0)\n"
            "        invariant 0 <= @i && @i <= n\n"
            "        decreases @i\n"
            "    {\n"
            "        i <- @i - 1\n"
            "    };\n"
            "    @i\n"
            "}\n",
        )

        cf_path = tmp / "clause_only.sdr"
        cf_path.write_text(
            "def down(n: Int): Int\n"
            "    requires n >= 0\n"
            "    decreases n\n"
            "= if (n == 0) 42 else down(n - 1)\n\n"
            "def wrapDown(): Int = down(0)\n\n"
            "verified def answer(): Int\n"
            "    ensures r -> r == down(0)\n"
            "= 42\n\n"
            "verified def answerViaHelper(): Int\n"
            "    ensures r -> r == wrapDown()\n"
            "= 42\n\n"
            "verified def reqAnswer(x: Int): Int\n"
            "    requires x == down(0)\n"
            "    ensures r -> r == 42\n"
            "= x\n",
            encoding="utf-8",
        )
        for c_idx, extra in enumerate(([], ["--fn", "answer"], ["--fn", "answerViaHelper"], ["--fn", "reqAnswer"], ["--all"])):
            jobs.append(_apply_cli_flags_to_batch_job({"id": f"clause:{c_idx}", "file": str(cf_path), "no_project": True, "no_cache": True}, extra))

        _add_ov(
            "clause_bad",
            "clause_bad.sdr",
            "def down(n: Int): Int\n"
            "    requires n >= 0\n"
            "    decreases n\n"
            "= if (n == 0) 42 else down(n - 1)\n\n"
            "verified def answer(): Int\n"
            "    ensures r -> r == down(0)\n"
            "= 43\n",
        )

        op_path = tmp / "opaque_inv.sdr"
        op_path.write_text(
            "def down(n: Int): Int\n"
            "    requires n >= 0\n"
            "    decreases n\n"
            "= if (n == 0) 42 else down(n - 1)\n\n"
            "pub opaque data Answer { value: Int }\n"
            "    invariant a -> a.value == down(0)\n"
            "pub verified def makeAnswer(): Answer = Answer { value: 42 }\n",
            encoding="utf-8",
        )
        for o_idx, extra in enumerate(([], ["--fn", "makeAnswer"], ["--all"])):
            jobs.append(_apply_cli_flags_to_batch_job({"id": f"op:{o_idx}", "file": str(op_path), "no_project": True, "no_cache": True}, extra))

        op_bad_path = tmp / "opaque_inv_bad.sdr"
        op_bad_path.write_text(
            "def down(n: Int): Int\n"
            "    requires n >= 0\n"
            "    decreases n\n"
            "= if (n == 0) 42 else down(n - 1)\n\n"
            "pub opaque data Answer { value: Int }\n"
            "    invariant a -> a.value == down(0)\n"
            "pub verified def makeAnswer(): Answer = Answer { value: 43 }\n",
            encoding="utf-8",
        )
        for ob_idx, extra in enumerate(([], ["--fn", "makeAnswer"])):
            jobs.append(_apply_cli_flags_to_batch_job({"id": f"op_bad:{ob_idx}", "file": str(op_bad_path), "no_project": True, "no_cache": True}, extra))

        qf_path = tmp / "quant.sdr"
        qf_path.write_text(
            "def down(n: Int): Int\n"
            "    decreases if (n > 0) n else 0\n"
            "= if (n <= 0) 42 else down(n - 1)\n"
            "verified def checkDown(): Void\n"
            "    ensures forall (i: Int) -> (0 <= i && i < 1) ==> down(i) == 42\n"
            "= ()\n",
            encoding="utf-8",
        )
        for q_idx, extra in enumerate(([], ["--fn", "checkDown"], ["--all"])):
            jobs.append(_apply_cli_flags_to_batch_job({"id": f"quant:{q_idx}", "file": str(qf_path), "no_project": True, "no_cache": True}, extra))

        _add_ov(
            "quant_bad",
            "quant_bad.sdr",
            "def down(n: Int): Int\n"
            "    decreases if (n > 0) n else 0\n"
            "= if (n <= 0) 42 else down(n - 1)\n"
            "verified def checkDown(): Void\n"
            "    ensures forall (i: Int) -> (0 <= i && i < 1) ==> down(i) == 43\n"
            "= ()\n",
        )
        _add_ov(
            "quant_other",
            "quant_other.sdr",
            "verified def other(): Int\n"
            "    ensures r -> r == 1\n"
            "= 1\n"
            "def down(n: Int): Int\n"
            "    decreases if (n > 0) n else 0\n"
            "= if (n <= 0) 42 else down(n - 1)\n"
            "verified def checkDown(): Void\n"
            "    ensures forall (i: Int) -> (0 <= i && i < 1) ==> down(i) == 42\n"
            "= ()\n",
        )
        pdefs = "\n".join(f"def p{i}(x: Int): Int = x ^ {i}" for i in range(64))
        psum = " + ".join(f"p{i}(x)" for i in range(64))
        diamond_src = (
            f"{pdefs}\n\n"
            "def h0(x: Int): Int = if (x < 0) 0 else x\n"
            "def h1(x: Int): Int = { let v = h0(x); if (v > 100) 100 else v }\n"
            + "\n".join(f"def h{k}(x: Int): Int = h{k-1}(x) + h{k-1}(x + {k})" for k in range(2, 11))
            + "\nverified def useDiamond(arr: ImmArray Int, x: Int): Int\n"
            "    requires immArrayLen(arr) > 51200\n"
            "= immArrayGet(arr, h10(x))\n"
            "verified def zRoot(x: Int): Int\n"
            "    ensures r -> r == r\n"
            f"= {psum}\n"
        )
        _add_ov("orderz64", "orderz64.sdr", diamond_src, {"timeout": 20000})

        eq_file = tmp / "list_append_equiv.sdr"
        eq_file.write_text(
            "use std.list.{listAppend}\n\n"
            "def app(xs: List Int, ys: List Int): List Int = listAppend(xs, ys)\n"
            "def spec(xs: List Int, ys: List Int): List Int = match xs {\n"
            "    Nil -> ys,\n"
            "    Cons(h, t) -> Cons(h, spec(t, ys)),\n"
            "}\n"
            "def leftNil(xs: List Int): List Int = listAppend(Nil, xs)\n"
            "def rightNil(xs: List Int): List Int = listAppend(xs, Nil)\n"
            "def ident(xs: List Int): List Int = xs\n",
            encoding="utf-8",
        )
        for pair in ("app=spec", "leftNil=ident", "rightNil=ident"):
            jobs.append({
                "id": f"eq:{pair}",
                "file": str(eq_file),
                "no_project": True,
                "no_cache": True,
                "bound_adt": 3,
                "equiv": [pair],
            })
        for mname, old_snip, new_snip in append_mutants:
            assert list_src.count(old_snip) == 1, f"listAppend mutant anchor count!=1 for {mname}"
            _add_ov(
                f"eq_mut:{mname}",
                f"list_append_{mname}.sdr",
                list_src.replace(old_snip, new_snip, 1) + equiv_harness,
                {"bound_adt": 3, "equiv": ["app=spec"]},
            )

        res = _run_verify_batch(sidra, z3_bin, jobs, timeout=90)

        ec, data = res["control_seeded"]
        assert ec == 0 and data["ok"] is True and data["failed"] == 0 and data["unknown"] == 0, data
        assert data["orphans"] == 0 and data["proved"] == 13, data
        obs_by_fn: dict[str, set[str]] = {}
        for o in data["obligations"]:
            assert o["status"] == "proved", data
            obs_by_fn.setdefault(o["fn"], set()).add(o["kind"])

        def _find_kinds(pred) -> set[str]:
            matched = [ks for fn, ks in obs_by_fn.items() if pred(fn)]
            assert len(matched) == 1, f"expected 1 matching fn in {obs_by_fn}"
            return matched[0]

        assert {"requires", "ensures"} <= _find_kinds(lambda fn: "Len_" in fn and "List" in fn and "_len_" in fn), obs_by_fn
        assert {"ensures"} <= _find_kinds(lambda fn: "Len_" in fn and "List" in fn and "_isEmpty_" in fn), obs_by_fn
        assert {"requires", "ensures"} <= _find_kinds(lambda fn: "Lookup_" in fn and "List" in fn and "_lookup_" in fn), obs_by_fn
        assert {"requires", "ensures"} <= _find_kinds(lambda fn: fn == "listLenLoop_Int"), obs_by_fn
        assert {"decreases", "requires"} <= _find_kinds(lambda fn: fn == "listDropPrefix_Int"), obs_by_fn
        assert {"invariant_init", "invariant_preserve", "bounds"} <= _find_kinds(lambda fn: "Filterable_String_Char_filter" in fn), obs_by_fn

        for label, _old_snip, _new_snip, fn_pred, want_kinds in mutants:
            ec_m, mdata = res[f"cm:{label}"]
            assert ec_m != 0, f"mutant {label} unexpectedly succeeded:\n{mdata}"
            failed_kinds = {
                o["kind"] for o in mdata["obligations"]
                if o["status"] == "failed" and fn_pred(o["fn"])
            }
            assert want_kinds <= failed_kinds, f"mutant {label}: expected failed kinds {want_kinds}, got {failed_kinds}\n{mdata}"

        ec_w, wdata = res["while_inv"]
        assert ec_w == 0, wdata
        wkinds = {o["kind"] for o in wdata["obligations"] if o["status"] == "proved"}
        assert {"invariant_init", "invariant_preserve", "decreases", "ensures"} <= wkinds, wdata

        for c_idx in range(5):
            ec_c, cdata = res[f"clause:{c_idx}"]
            assert ec_c == 0 and cdata["failed"] == 0 and cdata["unknown"] == 0, (c_idx, cdata)
        ec_cb, cbdata = res["clause_bad"]
        assert ec_cb != 0, f"expected bad contract-only case to fail:\n{cbdata}"

        for o_idx in range(3):
            ec_o, odata = res[f"op:{o_idx}"]
            assert ec_o == 0 and odata["failed"] == 0 and odata["unknown"] == 0 and odata["proved"] >= 2, (o_idx, odata)
        for ob_idx in range(2):
            ec_ob, obdata = res[f"op_bad:{ob_idx}"]
            assert ec_ob != 0, f"expected bad opaque_inv {ob_idx} to fail:\n{obdata}"

        for q_idx in range(3):
            ec_q, qdata = res[f"quant:{q_idx}"]
            assert ec_q == 0 and qdata["failed"] == 0 and qdata["unknown"] == 0 and qdata["proved"] >= 1, (q_idx, qdata)
        ec_qb, qbdata = res["quant_bad"]
        assert ec_qb != 0 and qbdata["failed"] >= 1 and qbdata["unknown"] == 0, qbdata
        ec_qo, qodata = res["quant_other"]
        assert ec_qo == 0 and qodata["failed"] == 0 and qodata["unknown"] == 0 and qodata["proved"] == 2, qodata
        ec_oz, ozdata = res["orderz64"]
        assert ec_oz == 0 and ozdata["failed"] == 0 and ozdata["unknown"] == 0 and ozdata["proved"] == 2, ozdata

        for pair in ("app=spec", "leftNil=ident", "rightNil=ident"):
            ec_eq, eq_data = res[f"eq:{pair}"]
            assert (
                ec_eq == 0
                and eq_data["ok"] is True
                and eq_data["failed"] == 0
                and eq_data["unknown"] == 0
                and eq_data["proved_bounded"] == 1
            ), (pair, eq_data)
        for mname, _old_snip, _new_snip in append_mutants:
            ec_em, mdata = res[f"eq_mut:{mname}"]
            assert (
                ec_em == 1
                and mdata["ok"] is False
                and mdata["failed"] == 1
                and mdata["unknown"] == 0
                and any(o["status"] == "failed" for o in mdata["obligations"])
            ), (mname, mdata)

        # Zero-obligation programs must never spawn Z3 (checked via PATH/wrapper isolation).
        z3less = tmp / "no_z3.sdr"
        z3less.write_text('use std.str.intToStr\ndef main(): Void = printLn(intToStr(1))\n', encoding="utf-8")
        env_no_z3 = dict(os.environ, PATH="/usr/bin:/bin", SIDRA_SKIP_VERIFY="1")
        zr = subprocess.run([sidra, "verify", "--all", "--no-project", "--no-cache", str(z3less)],
                            env=env_no_z3, text=True, capture_output=True)
        assert zr.returncode == 0, f"zero-obligation verify spawned z3:\n{zr.stdout}\n{zr.stderr}"
        log_file = tmp / "z3_calls.log"
        wrapper = tmp / "z3_wrap.sh"
        wrapper.write_text(
            f'#!/bin/sh\necho "$@" >> "{log_file}"\nexec "{z3_bin}" "$@"\n',
            encoding="utf-8",
        )
        wrapper.chmod(0o755)
        for fname, src in [
            ("zero_trim.sdr", 'use std.str.strTrim\ndef main(): Void = printLn(strTrim("a"))\n'),
            ("zero_contains.sdr", 'use std.str.strContains\ndef main(): Void = if (strContains("a", "x")) printLn("yes") else ()\n'),
        ]:
            zf = tmp / fname
            zf.write_text(src, encoding="utf-8")
            if log_file.exists():
                log_file.unlink()
            env_plain = dict(os.environ, PATH="/usr/bin:/bin")
            env_plain.pop("SIDRA_SKIP_VERIFY", None)
            for env_cfg, extra in [(env_plain, []), (env_no_z3, ["--all"])]:
                zr2 = subprocess.run([sidra, "verify", *extra, "--no-project", "--no-cache", str(zf)],
                                     env=env_cfg, text=True, capture_output=True)
                assert zr2.returncode == 0, f"{fname} {extra} without z3 failed:\n{zr2.stdout}\n{zr2.stderr}"
            zwr = run([sidra, "verify", "--all", "--solver", str(wrapper), "--no-project", "--no-cache", str(zf)])
            assert zwr.returncode == 0, f"{fname} with wrapper failed:\n{zwr.stdout}\n{zwr.stderr}"
            calls = log_file.read_text(encoding="utf-8").splitlines() if log_file.exists() else []
            assert len(calls) == 0, f"{fname} spawned z3 {len(calls)} times:\n{calls}"
        _safe_print("PASS [stdlib_list_fn_verify]: listAppend --bound-adt 3 --equiv positive + 2 mutants verified")


def main() -> int:
    parser = argparse.ArgumentParser(description="Sidra contracts (M1) and SMT static verifier (M2) test suite.")
    parser.add_argument("sidra_bin", help="Path to sidra compiler binary")
    parser.add_argument("-j", "--jobs", type=int, default=None, help="Max concurrent worker threads (overrides SIDRA_VERIFY_JOBS)")
    parser.add_argument("--shard", default=None, help="Run deterministic shard '<index>/<total>' (1-based, overrides SIDRA_VERIFY_SHARD)")
    parser.add_argument("--timing", action="store_true", help="Print slowest tasks and parallel efficiency (same as SIDRA_VERIFY_TIMING=1)")
    parser.add_argument("--list-tasks", action="store_true", help="Print deterministic task list / shard assignment and exit")
    args = parser.parse_args()

    sidra = args.sidra_bin
    runtime = os.environ.get("SIDRA_RUNTIME", "./build/libsidra_runtime.a")
    repo_root = Path(__file__).resolve().parent.parent
    sidra_abs = str(Path(sidra).resolve())
    runtime_abs = str(Path(runtime).resolve())

    def _env_bool(name: str, default: bool) -> bool:
        val = (os.environ.get(name) or "").strip().lower()
        if not val:
            return default
        return val not in ("0", "false", "no", "off")

    fast_mode = _env_bool("SIDRA_VERIFY_FAST", False)
    full_mode = _env_bool("SIDRA_VERIFY_FULL", False)
    default_heavy = True if full_mode else (not fast_mode)
    run_mutants = _env_bool("SIDRA_VERIFY_MUTANTS", default_heavy)
    run_d2 = _env_bool("SIDRA_VERIFY_D2", default_heavy)
    show_timing = args.timing or _env_bool("SIDRA_VERIFY_TIMING", False)

    cpu_cnt = os.cpu_count() or 4
    in_concurrent_runner = os.environ.get("SIDRA_VERIFY_CONCURRENT") == "1"
    if in_concurrent_runner:
        default_jobs = max(1, min(cpu_cnt - 1, 5)) if cpu_cnt > 2 else max(1, cpu_cnt)
    else:
        default_jobs = max(1, min(cpu_cnt, 8))
    jobs_raw = args.jobs if args.jobs is not None else (os.environ.get("SIDRA_VERIFY_JOBS") or default_jobs)
    jobs = max(1, int(jobs_raw))

    shard_raw = args.shard if args.shard is not None else (os.environ.get("SIDRA_VERIFY_SHARD") or "")
    try:
        shard_spec = _parse_shard_spec(shard_raw)
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    z3_bin = shutil.which("z3")
    if not z3_bin:
        if args.list_tasks:
            print("z3 not installed in PATH")
            return 0
        if shard_spec is None or shard_spec[0] == 1:
            _run_m1(sidra, sidra_abs, runtime, runtime_abs, repo_root)
        print("SKIP [smt_verify]: z3 not installed in PATH")
        return 0

    stdlib_files = sorted(
        list((repo_root / "stdlib" / "std").glob("*.sdr"))
        + list((repo_root / "stdlib" / "sys").glob("*.sdr"))
    )

    sched = _TaskScheduler()
    # Register heaviest independent verification suites first with explicit weights
    # (calibrated to Wave 1+2+3 100% cold-run timings) so both single-runner execution
    # and 4-shard LPT CI sharding stay tightly balanced.
    if run_d2:
        sched.submit(_run_d2, sidra_abs, runtime_abs, repo_root, jobs > 1, name="d2_sidra_checked", weight=147)
    else:
        sched.submit(_run_d2_fast, sidra_abs, runtime_abs, repo_root, name="d2_fast_contracts_check", weight=12)
    sched.submit(test_verify_bound_adt, sidra_abs, runtime_abs, z3_bin, name="verify_bound_adt", weight=4)
    sched.submit(test_verify_v2_phase2_type_invariants, sidra_abs, runtime_abs, z3_bin, name="verify_v2_phase2_type_invariants", weight=13)
    sched.submit(test_verify_v4b_protocol_power, sidra_abs, runtime_abs, z3_bin, name="verify_v4b_protocol_power", weight=7)
    sched.submit(test_verify_v3_auto_infer, sidra_abs, runtime_abs, z3_bin, name="verify_v3_auto_infer", weight=9)
    sched.submit(test_verify_check_wired, sidra_abs, runtime_abs, z3_bin, name="verify_check_wired", weight=4)
    _submit_pdd_hardening(sched, sidra_abs, runtime_abs, repo_root, z3_bin, run_mutants)
    _submit_d1_rc_w1_w3(sched, sidra, repo_root, z3_bin, run_mutants)
    _submit_d1_rc_w4_w5(sched, sidra, repo_root, z3_bin, run_mutants)
    sched.submit(_run_d1_rc_w6, sidra, repo_root, z3_bin, name="d1_rc_w6", weight=4)
    _submit_d1_rc_region_v2(sched, sidra, repo_root, z3_bin, run_mutants)
    _submit_d1_rc_scope_demote(sched, sidra, repo_root, z3_bin, run_mutants)
    _submit_d1_tasks(sched, sidra, sidra_abs, runtime, runtime_abs, repo_root, z3_bin, run_mutants=run_mutants)
    sched.submit(_run_e9_e18, sidra, sidra_abs, runtime, runtime_abs, repo_root, z3_bin, name="e9_e18", weight=16)
    sched.submit(_run_e19_main, sidra, sidra_abs, runtime, runtime_abs, repo_root, z3_bin, name="e19_main", weight=8)
    sched.submit(test_b1_tailrec_contract_loop, sidra, runtime, name="b1_tailrec_contract_loop", weight=9)
    sched.submit(_run_e1_e8, sidra, sidra_abs, runtime, runtime_abs, repo_root, z3_bin, name="e1_e8", weight=9)
    _submit_freestanding_runtime_verify(sched, sidra, z3_bin, repo_root, run_mutants)
    sched.submit(_run_m1, sidra, sidra_abs, runtime, runtime_abs, repo_root, name="m1", weight=5)
    sched.submit(_run_shared_calls, sidra, z3_bin, name="shared_calls", weight=35)
    sched.submit(_run_solver_dispatch, sidra_abs, z3_bin, name="solver_dispatch", weight=23)
    sched.submit(_run_solver_invariants, sidra_abs, z3_bin, name="solver_invariants", weight=2)
    sched.submit(_run_m2, sidra, sidra_abs, runtime, runtime_abs, repo_root, z3_bin, name="m2", weight=10)
    sched.submit(test_ergonomics_break_invariant_soundness, sidra, z3_bin, name="ergonomics_break_invariant_soundness", weight=2)
    sched.submit(_run_stdlib_list_fn_verify, sidra, z3_bin, repo_root, name="stdlib_list_fn_verify", weight=4)
    sched.submit(test_stage1b_builtin_verify_collision, sidra, z3_bin, name="stage1b_builtin_verify_collision", weight=2)
    sched.submit(test_d1_param_pat_verify, sidra, z3_bin, name="d1_param_pat_verify", weight=2)
    sched.submit(test_verify_v2_phase1_qffp_and_json, sidra, runtime, z3_bin, name="verify_v2_phase1_qffp_and_json", weight=14)
    sched.submit(test_verify_v2_phase3_vec_map_modifies, sidra_abs, runtime_abs, z3_bin, name="verify_v2_phase3_vec_map_modifies", weight=23)
    sched.submit(test_verify_v2_phase4_protocol_lean, sidra_abs, runtime_abs, z3_bin, name="verify_v2_phase4_protocol_lean", weight=6)
    sched.submit(test_verify_v4a_soundness_and_ux, sidra_abs, runtime_abs, z3_bin, name="verify_v4a_soundness_and_ux", weight=4)
    sched.submit(test_verify_v4c_real_equiv, sidra_abs, runtime_abs, z3_bin, name="verify_v4c_real_equiv", weight=3)
    sched.submit(test_verify_string_adt_and_eq, sidra_abs, z3_bin, name="verify_string_adt_and_eq", weight=2)
    sched.submit(test_verify_map_newtype_and_string_keys, sidra_abs, runtime_abs, z3_bin, name="verify_map_newtype_and_string_keys", weight=49)
    sched.submit(test_verify_wave1_tcb_hardening, sidra_abs, runtime_abs, z3_bin, repo_root, name="verify_wave1_tcb_hardening", weight=2)
    sched.submit(test_verify_simd_and_oz_kernels, sidra_abs, z3_bin, repo_root, name="verify_simd_and_oz_kernels", weight=17)
    sched.submit(test_verify_filewriter_and_sys_mem, sidra_abs, z3_bin, repo_root, name="verify_filewriter_and_sys_mem", weight=40)
    sched.submit(test_verify_state_for_entry_soundness, sidra_abs, runtime_abs, z3_bin, repo_root, name="verify_state_for_entry_soundness", weight=58)
    from test_verify_wave1_engine import test_verify_wave1_smt_engine
    sched.submit(test_verify_wave1_smt_engine, sidra_abs, z3_bin, repo_root, name="verify_wave1_smt_engine", weight=19)
    stdlib_mod_keys = [f"{sf.parent.name}.{sf.stem}" for sf in stdlib_files]
    # Pack stdlib modules into 4 chunked batches (scheduled across CI shards by LPT) so
    # stdlib `.sdri` and persistent `z3 -in` workers are amortized across ~10 modules per process.
    # Place heavier modules first so round-robin balances load across the 4 batches.
    _heavy_stdlib = {"std.simd": 0, "std.str": 1, "std.bits": 2, "std.bytes": 3, "std.vec": 4, "std.map": 5, "sys.fs": 6}
    ordered_stdlib = sorted(stdlib_mod_keys, key=lambda mk: (_heavy_stdlib.get(mk, 100), mk))
    stdlib_buckets: list[list[str]] = [[] for _ in range(4)]
    for idx, mk in enumerate(ordered_stdlib):
        stdlib_buckets[idx % 4].append(mk)
    _stdlib_batch_weights = {1: 6, 2: 13, 3: 23, 4: 2}
    for b_idx, b_mods in enumerate(stdlib_buckets, start=1):
        if b_mods:
            sched.submit(_verify_stdlib_batch, sidra, z3_bin, b_mods, name=f"stdlib:batch_{b_idx}", weight=_stdlib_batch_weights.get(b_idx, 10))

    total_tasks = len(sched.tasks)
    if shard_spec is not None:
        shard_idx, shard_total = shard_spec
        selected_tasks = sched.partition(shard_total)[shard_idx - 1]
    else:
        shard_idx, shard_total = 1, 1
        selected_tasks = sorted(sched.tasks, key=lambda t: (-t[1], t[0]))

    if args.list_tasks:
        total_w = sum(t[1] for t in selected_tasks)
        print(f"shard={shard_idx}/{shard_total} tasks={len(selected_tasks)}/{total_tasks} weight={total_w}")
        for tid, w, label, _fn, _a, _kw in selected_tasks:
            print(f"{tid:4d}\t{w:4d}\t{label}")
        return 0

    # Materialize locked repo dependencies once before spawning concurrent
    # workers (`_run_d2`, `_submit_d1_tasks`, `_run_e1_e8`, `_run_stdlib_list_fn_verify`)
    # so a cold SIDRA_HOME (e.g. standalone CI `SMT Static Verifier`) never
    # races inside `git init --bare` / `remote add origin` across threads.
    if (repo_root / "sidra.toml").is_file():
        r_fetch = run([sidra_abs, "fetch"], cwd=repo_root)
        assert r_fetch.returncode == 0, (
            f"pre-fetch of locked repo dependencies failed:\n{r_fetch.stdout}\n{r_fetch.stderr}"
        )

    t_verify_start = time.monotonic()
    timings: list[tuple[float, int, str]] = []
    failures: list[tuple[int, str, float, str]] = []
    lock = threading.Lock()

    def _exec_task(task: tuple[int, int, str, object, tuple, dict]) -> None:
        tid, _w, label, fn, fn_args, fn_kwargs = task
        t0 = time.monotonic()
        try:
            fn(*fn_args, **fn_kwargs)
            dt = time.monotonic() - t0
            with lock:
                timings.append((dt, tid, label))
        except BaseException:
            dt = time.monotonic() - t0
            tb = traceback.format_exc()
            with lock:
                timings.append((dt, tid, label))
                failures.append((tid, label, dt, tb))

    if shard_total > 1:
        _safe_print(f"Running SMT verify shard {shard_idx}/{shard_total}: {len(selected_tasks)}/{total_tasks} tasks across {jobs} workers...")
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        futs = [pool.submit(_exec_task, task) for task in selected_tasks]
        for f in futs:
            f.result()

    wall = time.monotonic() - t_verify_start
    if show_timing and timings:
        sum_dt = sum(x[0] for x in timings)
        eff_par = sum_dt / max(wall, 1e-6)
        _safe_print(f"\nSlowest verify tasks (wall={wall:.1f}s, sum={sum_dt:.1f}s, eff_par={eff_par:.2f}x, jobs={jobs}):")
        for dt, tid, label in sorted(timings, key=lambda x: (-x[0], x[1]))[:20]:
            _safe_print(f"  {dt:6.2f}s  [{tid:3d}] {label}")

    if failures:
        for tid, label, dt, tb in sorted(failures, key=lambda x: x[0]):
            _safe_print(f"\nFAIL [{tid:3d}] {label} ({dt:.2f}s):\n{tb.rstrip()}", file=sys.stderr)
        _safe_print(
            f"\n{len(failures)}/{len(selected_tasks)} verify task(s) failed in {wall:.1f}s (shard {shard_idx}/{shard_total}).",
            file=sys.stderr,
        )
        return 1

    mode_tag = (
        f"mutants={'on' if run_mutants else 'off'}, d2={'full' if run_d2 else 'fast'}, "
        f"jobs={jobs}, tasks={len(selected_tasks)}/{total_tasks}, shard={shard_idx}/{shard_total}"
    )
    _safe_print(f"PASS [e19_verifier_precision_multimod_and_stdlib] ({wall:.1f}s, {mode_tag})")
    return 0


def test_b1_tailrec_contract_loop(sidra: str, runtime: str) -> None:
    """B1 regression: direct self-tail-recursive functions run in O(1) stack under --dev and --contracts=check."""
    with tempfile.TemporaryDirectory(prefix="sidra_b1_tailrec_") as td:
        tmp = Path(td)
        ok_src = tmp / "b1_tailrec_ok.sdr"
        ok_src.write_text(
            "use std.str.{intToStr}\n"
            "use std.list.listRev\n"
            "use std.control.{len, foldl}\n"
            "\n"
            "def sumAcc(n: Int, acc: Int): Int\n"
            "    requires n >= 0\n"
            "    decreases n\n"
            "    ensures r -> r >= 0\n"
            "= if (n == 0) acc else sumAcc(n - 1, acc + (if (n % 2 == 0) 1 else 2))\n"
            "\n"
            "def swapLoop(n: Int, a: Int, b: Int): Int\n"
            "    requires n >= 0\n"
            "    decreases n\n"
            "= if (n == 0) a else swapLoop(n - 1, b, a)\n"
            "\n"
            "def buildListLoop(n: Int, acc: List Int): List Int\n"
            "    requires n >= 0\n"
            "    decreases n\n"
            "= if (n == 0) acc else buildListLoop(n - 1, Cons(n, acc))\n"
            "\n"
            "def main(): Void = {\n"
            "    let s = sumAcc(200000, 10);\n"
            "    let sw = swapLoop(200000, 42, 99);\n"
            "    let xs = buildListLoop(120000, Nil);\n"
            "    let n = len(xs);\n"
            "    let rev = listRev(xs);\n"
            "    let revLen = len(rev);\n"
            "    let tot = foldl(rev, 0, (acc: Int, _: Int) -> acc + 1);\n"
            "    printLn(intToStr(s) + \",\" + intToStr(sw) + \",\" + intToStr(n) + \",\" + intToStr(revLen) + \",\" + intToStr(tot))\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        expected = "300010,42,120000,120000,120000"
        for tag, flags in [
            ("dev_erase", ["--dev"]),
            ("dev_check", ["--dev", "--contracts=check"]),
            ("opt_check", ["--contracts=check"]),
        ]:
            bin_path = tmp / (f"b1_{tag}.exe" if sys.platform == "win32" else f"b1_{tag}")
            r_build = run([sidra, *flags, "--runtime", runtime, "-o", str(bin_path), str(ok_src)])
            assert r_build.returncode == 0, f"B1 {tag} build failed:\n{r_build.stdout}\n{r_build.stderr}"
            if sys.platform != "win32":
                # Avoid thread-unsafe preexec_fn inside ThreadPoolExecutor by applying
                # the 512 KiB soft stack limit in a single-threaded POSIX sh before exec.
                r_run = subprocess.run(
                    [
                        "sh",
                        "-c",
                        (
                            'hard="$(ulimit -H -s)"; '
                            'case "$hard" in ""|*[!0-9]*) lim=512 ;; *) '
                            'if [ "$hard" -ge 512 ]; then lim=512; else lim="$hard"; fi ;; esac; '
                            'ulimit -S -s "$lim" && exec "$1"'
                        ),
                        "_",
                        str(bin_path),
                    ],
                    capture_output=True,
                    text=True,
                )
            else:
                r_run = run([str(bin_path)])
            assert r_run.returncode == 0 and r_run.stdout.strip() == expected, (
                f"B1 {tag} run failed (rc={r_run.returncode}):\nstdout={r_run.stdout}\nstderr={r_run.stderr}"
            )

        bad_src = tmp / "b1_tailrec_bad_ens.sdr"
        bad_src.write_text(
            "use std.str.{intToStr}\n"
            "def badSum(n: Int, acc: Int): Int\n"
            "    requires n >= 0\n"
            "    decreases n\n"
            "    ensures r -> r < old(acc)\n"
            "= if (n == 0) acc else badSum(n - 1, acc + n)\n"
            "def main(): Void = printLn(intToStr(badSum(10, 5)))\n",
            encoding="utf-8",
            newline="\n",
        )
        bad_bin = tmp / ("b1_bad.exe" if sys.platform == "win32" else "b1_bad")
        r_bad_build = run([sidra, "--dev", "--contracts=check", "--runtime", runtime, "-o", str(bad_bin), str(bad_src)])
        assert r_bad_build.returncode == 0, f"B1 bad_ens build failed:\n{r_bad_build.stdout}\n{r_bad_build.stderr}"
        r_bad_run = run([str(bad_bin)])
        assert r_bad_run.returncode != 0 and "Contract error: ensures violated" in (r_bad_run.stdout + r_bad_run.stderr), (
            f"B1 bad_ens expected contract failure, got rc={r_bad_run.returncode}:\n{r_bad_run.stdout}\n{r_bad_run.stderr}"
        )

        mid_bad_src = tmp / "b1_tailrec_mid_bad_ens.sdr"
        mid_bad_src.write_text(
            "use std.str.{intToStr}\n"
            "def badMid(n: Int): Int\n"
            "    requires n >= 0\n"
            "    decreases n\n"
            "    ensures r -> if (n == 5) r == 999 else true\n"
            "= if (n == 0) 0 else badMid(n - 1)\n"
            "def main(): Void = printLn(intToStr(badMid(10)))\n",
            encoding="utf-8",
            newline="\n",
        )
        mid_bad_bin = tmp / ("b1_mid_bad.exe" if sys.platform == "win32" else "b1_mid_bad")
        r_mid_build = run([sidra, "--dev", "--contracts=check", "--runtime", runtime, "-o", str(mid_bad_bin), str(mid_bad_src)])
        assert r_mid_build.returncode == 0, f"B1 mid_bad_ens build failed:\n{r_mid_build.stdout}\n{r_mid_build.stderr}"
        r_mid_run = run([str(mid_bad_bin)])
        assert r_mid_run.returncode != 0 and "Contract error: ensures violated" in (r_mid_run.stdout + r_mid_run.stderr), (
            f"B1 mid_bad_ens expected contract failure, got rc={r_mid_run.returncode}:\n{r_mid_run.stdout}\n{r_mid_run.stderr}"
        )

        ens_only_src = tmp / "b1_tailrec_ens_only_param.sdr"
        ens_only_src.write_text(
            "use std.str.{intToStr}\n"
            "def f(n: Int): Int\n"
            "    ensures r -> n != 5\n"
            "= if (n == 0) 0 else f(n - 1)\n"
            "def main(): Void = printLn(intToStr(f(10)))\n",
            encoding="utf-8",
            newline="\n",
        )
        ens_only_bin = tmp / ("b1_ens_only.exe" if sys.platform == "win32" else "b1_ens_only")
        r_eo_build = run([sidra, "--dev", "--contracts=check", "--runtime", runtime, "-o", str(ens_only_bin), str(ens_only_src)])
        assert r_eo_build.returncode == 0, f"B1 ens_only build failed:\n{r_eo_build.stdout}\n{r_eo_build.stderr}"
        r_eo_run = run([str(ens_only_bin)])
        assert r_eo_run.returncode != 0 and "Contract error: ensures violated" in (r_eo_run.stdout + r_eo_run.stderr), (
            f"B1 ens_only expected contract failure on intermediate n==5, got rc={r_eo_run.returncode}:\n{r_eo_run.stdout}\n{r_eo_run.stderr}"
        )

        old_glob_src = tmp / "b1_tailrec_old_global.sdr"
        old_glob_src.write_text(
            "use std.str.{intToStr}\n"
            "def counter: Cell Int = cellNew(0)\n"
            "def tick(n: Int): Int\n"
            "    ensures _ -> old(cellGet(counter)) != 1\n"
            "= if (n == 0) 0 else {\n"
            "    cellSet(counter, cellGet(counter) + 1);\n"
            "    tick(n - 1)\n"
            "}\n"
            "def main(): Void = printLn(intToStr(tick(5)))\n",
            encoding="utf-8",
            newline="\n",
        )
        old_glob_bin = tmp / ("b1_old_glob.exe" if sys.platform == "win32" else "b1_old_glob")
        r_og_build = run([sidra, "--dev", "--contracts=check", "--runtime", runtime, "-o", str(old_glob_bin), str(old_glob_src)])
        assert r_og_build.returncode == 0, f"B1 old_global build failed:\n{r_og_build.stdout}\n{r_og_build.stderr}"
        r_og_run = run([str(old_glob_bin)])
        assert r_og_run.returncode != 0 and "Contract error: ensures violated" in (r_og_run.stdout + r_og_run.stderr), (
            f"B1 old_global expected contract failure on intermediate frame, got rc={r_og_run.returncode}:\n{r_og_run.stdout}\n{r_og_run.stderr}"
        )

        user_gs_res_src = tmp / "b1_user_gs_res.sdr"
        user_gs_res_src.write_text(
            "use std.str.{intToStr}\n"
            "def f(n: Int): Int = {\n"
            "    let __sdr_res = if (n == 0) 0 else f(n - 1);\n"
            "    __sdr_res + 1\n"
            "}\n"
            "def fCtrl(n: Int): Int = {\n"
            "    let answer = if (n == 0) 0 else fCtrl(n - 1);\n"
            "    answer + 1\n"
            "}\n"
            "def main(): Void = printLn(intToStr(f(3)) + \",\" + intToStr(fCtrl(3)))\n",
            encoding="utf-8",
            newline="\n",
        )
        for tag, flags in [
            ("dev_erase", ["--dev"]),
            ("dev_check", ["--dev", "--contracts=check"]),
            ("opt_erase", []),
            ("opt_check", ["--contracts=check"]),
        ]:
            u_bin = tmp / (f"b1_u_{tag}.exe" if sys.platform == "win32" else f"b1_u_{tag}")
            r_u_build = run([sidra, *flags, "--runtime", runtime, "-o", str(u_bin), str(user_gs_res_src)])
            assert r_u_build.returncode == 0, f"B1 user_gs_res {tag} build failed:\n{r_u_build.stdout}\n{r_u_build.stderr}"
            r_u_run = run([str(u_bin)])
            assert r_u_run.returncode == 0 and r_u_run.stdout.strip() == "4,4", (
                f"B1 user_gs_res {tag} run failed (rc={r_u_run.returncode}):\nstdout={r_u_run.stdout}\nstderr={r_u_run.stderr}"
            )

        for var_name, src_name in [("__sdr_res", "b1_user_gs_res_assert.sdr"), ("answer", "b1_user_answer_assert.sdr")]:
            ua_src = tmp / src_name
            ua_src.write_text(
                "use std.str.{intToStr}\n"
                "def counter: Cell Int = cellNew(0)\n"
                "def tick(): Bool = {\n"
                "    let c = cellGet(counter) + 1;\n"
                "    cellSet(counter, c);\n"
                "    c != 2\n"
                "}\n"
                "def f(n: Int): Int = {\n"
                f"    let {var_name} = if (n == 0) 0 else f(n - 1);\n"
                "    assert(tick());\n"
                f"    {var_name}\n"
                "}\n"
                "def main(): Void = printLn(intToStr(f(3)))\n",
                encoding="utf-8",
                newline="\n",
            )
            for tag, flags in [
                ("dev_check", ["--dev", "--contracts=check"]),
                ("opt_check", ["--contracts=check"]),
            ]:
                ua_bin = tmp / (f"b1_ua_{var_name}_{tag}.exe" if sys.platform == "win32" else f"b1_ua_{var_name}_{tag}")
                r_ua_build = run([sidra, *flags, "--runtime", runtime, "-o", str(ua_bin), str(ua_src)])
                assert r_ua_build.returncode == 0, f"B1 {var_name} assert {tag} build failed:\n{r_ua_build.stdout}\n{r_ua_build.stderr}"
                r_ua_run = run([str(ua_bin)])
                assert r_ua_run.returncode != 0 and "assert violated" in (r_ua_run.stdout + r_ua_run.stderr), (
                    f"B1 {var_name} assert {tag} expected assert failure, got rc={r_ua_run.returncode}:\nstdout={r_ua_run.stdout}\nstderr={r_ua_run.stderr}"
                )
        print("PASS [b1_tailrec_contract_loop]: 200k contracted tailrec + 120k std.list (512KiB stack) under --dev and --contracts=check, plus ensures failure")


def test_d1_param_pat_verify(sidra: str, z3_bin: str) -> None:
    """D1: verified def with single-constructor irrefutable parameter pattern destructuring + requires/ensures (incl. result-binder shadowing)."""
    with tempfile.TemporaryDirectory(prefix="sidra_d1_verify_") as td:
        d1_ver_src = Path(td) / "d1_param_pat_verify.sdr"
        d1_ver_src.write_text(
            "data Point { x: Int, y: Int }\n"
            "data Path a (a)\n"
            "data Box (Int)\n"
            "pub verified def sumPos(Path(a): Path Int, Point { x, y }: Point): Int\n"
            "    requires a >= 0 && a <= 1000 && x >= 0 && x <= 1000 && y >= 0 && y <= 1000\n"
            "    ensures r -> r == a + x + y && r >= 0\n"
            "= a + x + y\n"
            "pub verified def shadowedOk(Box(x): Box): Int\n"
            "    requires x == 7\n"
            "    ensures x -> x == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_d1_ver = run([sidra, "verify", "--solver", z3_bin, str(d1_ver_src)])
        assert r_d1_ver.returncode == 0 and "VERIFIED:" in r_d1_ver.stdout and "obligations proved" in r_d1_ver.stdout, (
            f"D1 param pattern verify failed (rc={r_d1_ver.returncode}):\nstdout={r_d1_ver.stdout}\nstderr={r_d1_ver.stderr}"
        )

        # P1 #1 regression: `ensures x -> x == 7` must refer to return value `0`, NOT parameter pattern `Box(x)`,
        # matching the plain-parameter control group `valuePlain(x: Int)`.
        d1_shadow_bad = Path(td) / "d1_ensures_shadow_bad.sdr"
        d1_shadow_bad.write_text(
            "data Box (Int)\n"
            "verified def value(Box(x): Box): Int\n"
            "    requires x == 7\n"
            "    ensures x -> x == 7\n"
            "= 0\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_shadow_bad = run([sidra, "verify", "--solver", z3_bin, str(d1_shadow_bad)])
        assert r_shadow_bad.returncode != 0, (
            f"expected Z3 to reject shadowed ensures on Box(x), got rc=0:\nstdout={r_shadow_bad.stdout}\nstderr={r_shadow_bad.stderr}"
        )

        d1_plain_bad = Path(td) / "d1_ensures_plain_bad.sdr"
        d1_plain_bad.write_text(
            "verified def valuePlain(x: Int): Int\n"
            "    requires x == 7\n"
            "    ensures x -> x == 7\n"
            "= 0\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_plain_bad = run([sidra, "verify", "--solver", z3_bin, str(d1_plain_bad)])
        assert r_plain_bad.returncode != 0, (
            f"expected Z3 to reject plain-param control ensures, got rc=0:\nstdout={r_plain_bad.stdout}\nstderr={r_plain_bad.stderr}"
        )
        print("PASS [d1_param_pat_verify]: Z3 proved valid destructured contracts and rejected ensures-shadowing on both Box(x) and plain x")


def test_stage1b_builtin_verify_collision(sidra: str, z3_bin: str) -> None:
    """Stage 1B: `sidra verify std.conc` resolves deterministically to `<builtin>/std.conc` even when a local file `std.conc` exists."""
    with tempfile.TemporaryDirectory(prefix="sidra_s1b_verify_col_") as td:
        local_file = Path(td) / "std.conc"
        local_file.write_text(
            "pub verified def localMarker(x: Int): Int\n"
            "    ensures r -> r == x\n"
            "= x\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        sidra_abs = str(Path(sidra).resolve())
        r_mod = run([sidra_abs, "verify", "--json", "--solver", z3_bin, "std.conc"], cwd=td)
        assert r_mod.returncode == 0, f"verify std.conc failed: {r_mod.stdout}\n{r_mod.stderr}"
        p_mod = json.loads(r_mod.stdout)
        assert p_mod["file"] == "<builtin>/std.conc", f"expected <builtin>/std.conc, got {p_mod}"
        r_rel = run([sidra_abs, "verify", "--json", "--solver", z3_bin, "./std.conc"], cwd=td)
        assert r_rel.returncode == 0, f"verify ./std.conc failed: {r_rel.stdout}\n{r_rel.stderr}"
        p_rel = json.loads(r_rel.stdout)
        assert p_rel["file"] == "./std.conc" and p_rel["functions"] == 1 and p_rel["proved"] >= 1, f"unexpected ./std.conc result: {p_rel}"
        if os.name != "nt":
            bdir = Path(td) / "<builtin>"
            bdir.mkdir()
            bfile = bdir / "local_ok.sdr"
            bfile.write_text(
                "pub verified def localMarker(x: Int): Int\n"
                "    ensures r -> r == x\n"
                "= x\n"
                "def main(): Void = ()\n",
                encoding="utf-8",
                newline="\n",
            )
            r_bdir = run([sidra_abs, "verify", "--json", "--solver", z3_bin, "<builtin>/local_ok.sdr"], cwd=td)
            assert r_bdir.returncode == 0, f"verify <builtin>/local_ok.sdr failed: {r_bdir.stdout}\n{r_bdir.stderr}"
            p_bdir = json.loads(r_bdir.stdout)
            assert p_bdir["functions"] == 1 and p_bdir["proved"] >= 1, f"expected disk <builtin>/local_ok.sdr to be verified, got {p_bdir}"
        print("PASS [stage1b_builtin_verify_collision]: `verify std.conc` resolves deterministically to <builtin>/std.conc while `./std.conc` and disk `<builtin>/local_ok.sdr` verify local functions")


def _submit_freestanding_runtime_verify(
    pool: _TaskScheduler, sidra: str, z3_bin: str, repo_root: Path, run_mutants: bool = True
) -> None:
    """Verify freestanding runtime pure arithmetic kernels and unsigned/UInt16 SMT soundness."""
    rt_src = str(repo_root / "runtime" / "src")
    sidra_abs = str(Path(sidra).resolve())
    rc_types_path = repo_root / "runtime" / "src" / "rc_types.sdr"
    rc_mt_path = repo_root / "runtime" / "src" / "rc_mt.sdr"

    # 1. Live freestanding runtime modules (`runtime.sdr`, `sys_fs.sdr`, `rc_types.sdr`, `rc_mt.sdr`)
    def _verify_freestanding_mods() -> None:
        mod_specs = [
            ("runtime.sdr", repo_root / "runtime" / "src" / "runtime.sdr", 17, 29),
            ("sys_fs.sdr", repo_root / "runtime" / "src" / "sys_fs.sdr", 1, 2),
            ("rc_types.sdr", rc_types_path, 33, 44),
            ("rc_mt.sdr", rc_mt_path, 3, 3),
        ]
        jobs = [
            {
                "id": nm,
                "file": str(fp),
                "freestanding": True,
                "no_project": True,
                "src_root": rt_src,
            }
            for nm, fp, _min_fn, _min_pr in mod_specs
        ]
        res = _run_verify_batch(sidra_abs, z3_bin, jobs)
        for nm, _fp, min_fn, min_pr in mod_specs:
            ec, p = res[nm]
            assert ec == 0, f"freestanding {nm} verify failed:\n{p}"
            assert p["functions"] >= min_fn and p["proved"] >= min_pr and p["failed"] == 0 and p["unknown"] == 0, (
                f"unexpected freestanding {nm} verify summary: {p}"
            )
            if nm in ("runtime.sdr", "sys_fs.sdr"):
                _safe_print(f"PASS [freestanding_runtime_verify:{nm}]: {p['functions']} fns, {p['proved']} VCs proved")

    pool.submit(_verify_freestanding_mods, name="freestanding:runtime_mods", weight=7)

    if run_mutants:
        rc_kernel_path = repo_root / "runtime" / "src" / "rc_types" / "kernel.sdr"
        rc_kernel_base = rc_kernel_path.read_text(encoding="utf-8")
        rc_types_base = rc_types_path.read_text(encoding="utf-8")
        rc_k_mutants = [
            ("rc_st_inc_off_by_one", "= ((rc - 1) & 4294967295) < 2147483646", "= ((rc - 1) & 4294967295) < 2147483647", "rcIsStFastInc"),
            ("rc_st_dec_off_by_one", "    t != 0 && t < 2147483646", "    t != 0 && t < 2147483645", "rcIsStFastDec"),
            ("rc_mt_active_allows_zero", "= ((rc + 2147483647) & 4294967295) < 2147483647", "= ((rc + 2147483647) & 4294967295) <= 2147483647", "rcIsMtActive"),
            ("rc_mt_wf_allows_zero", "= ((rc + 1073741824) & 4294967295) < 1073741824", "= ((rc + 1073741824) & 4294967295) <= 1073741824", "rcIsMtWaitFreeFast"),
            ("rc_bytes_to_class_underalloc", "    else if (totalBytes <= 64) (totalBytes - 9) >>> 3", "    else if (totalBytes <= 64) (totalBytes - 10) >>> 3", "rcBytesToClass"),
            ("rc_alloc_zero_skips_reused", "= zeroInit && source == RasReusedMemory", "= false", "rcAllocNeedsZeroMemset"),
            ("rc_alloc_zero_double_zeroes_fresh", "= zeroInit && source == RasReusedMemory", "= zeroInit", "rcAllocNeedsZeroMemset"),
            ("rc_free_local_step_misses_neg_65536", "        if (raw <= -65536 || raw >= 65536) (0, raw)", "        if (raw < -65536 || raw >= 65536) (0, raw)", "rcFreeSmallLocalStep"),
            ("rc_free_local_step_breaks_conservation", "        if (raw <= -65536 || raw >= 65536) (0, raw)", "        if (raw <= -65536 || raw >= 65536) (0, 0)", "rcFreeSmallLocalStep"),
            ("rc_free_local_step_misses_empty_page", "        if (rem == 0) RlpaReturnIfEmpty", "        if (false) RlpaReturnIfEmpty", "rcFreeSmallLocalStep"),
            ("rc_free_local_step_misses_full_flag", "        else if (pageFlags == 8) RlpaMoveFullToPartial", "        else if (false) RlpaMoveFullToPartial", "rcFreeSmallLocalStep"),
        ]

        def _run_rc_k_mut_batch() -> None:
            jobs = [
                {
                    "id": mname,
                    "file": str(rc_kernel_path),
                    "no_project": True,
                    "no_cache": True,
                    "fn": [fn_nm],
                    **_make_batch_mutation(rc_kernel_path, rc_kernel_base, old_s, new_s, f"fs_rc_k:{mname}"),
                }
                for mname, old_s, new_s, fn_nm in rc_k_mutants
            ]
            res = _run_verify_batch(sidra_abs, z3_bin, jobs)
            for mname, _old_s, _new_s, fn_nm in rc_k_mutants:
                ec, dm = res[mname]
                assert ec != 0, f"RC kernel mutant {mname} unexpectedly proved:\n{dm}"
                assert dm["ok"] is False and any(
                    o.get("fn") == fn_nm
                    and o.get("status") == "failed"
                    and o.get("reason") == "counterexample_found"
                    for o in dm.get("obligations", [])
                ), (mname, dm)

        pool.submit(_run_rc_k_mut_batch, name="freestanding:rc_k_muts", weight=2)

        rc_mt_base = rc_mt_path.read_text(encoding="utf-8")
        rc_mt_mutants = [
            (
                "rc_mt_work_cap_overflow",
                "    else if (cap > 576460752303423487) 0\n    else cap * 2",
                "    else cap * 2",
                "rcMtWorkNextCap",
            ),
            (
                "rc_mt_skip_ptr_array",
                "= descId == rcDescPtrArray() || descId == rcDescPtrCell() || descId >= rcDescFirstUser()",
                "= descId == rcDescPtrCell() || descId >= rcDescFirstUser()",
                "rcMtNeedsChildScan",
            ),
            (
                "rc_desc_static_count_overflow",
                "= count >= 0 && count <= rcMaxStaticDescs()",
                "= count >= 0 && count <= rcMaxStaticDescs() + 1",
                "rcDescStaticCountValid",
            ),
            (
                "rc_desc_fast_slot_static_oob_1024",
                "= if (descId >= rcDescStaticBase() && descId < rcDropFnFastStaticCap()) descId",
                "= if (descId >= rcDescStaticBase() && descId <= rcDropFnFastStaticCap()) descId",
                "rcDescFastDropSlot",
            ),
            (
                "rc_desc_fast_slot_dyn_overlap",
                "        rcDropFnFastStaticCap() + (descId - rcDescDynBase())",
                "        descId - rcDescDynBase()",
                "rcDescFastDropSlot",
            ),
            (
                "rc_desc_owner_overlap_boundary",
                "= if (id >= rcDescStaticBase() && id < rcDescDynBase()) {",
                "= if (id >= rcDescStaticBase() && id <= rcDescDynBase()) {",
                "rcDescResolveOwner",
            ),
            (
                "rc_desc_static_id_overflows_into_dyn",
                "= rcDescStaticBase() + idx",
                "= rcDescDynBase() + idx",
                "rcDescStaticId",
            ),
            (
                "rc_desc_next_dyn_jumps_to_lastid",
                "= if (curDynCount >= rcMaxDynDescs()) 0 else rcDescDynBase() + curDynCount",
                "= if (curDynCount >= rcMaxDynDescs()) 0 else 1048575",
                "rcDescNextDynamicId",
            ),
            (
                "rc_desc_next_dyn_collides_static",
                "= if (curDynCount >= rcMaxDynDescs()) 0 else rcDescDynBase() + curDynCount",
                "= if (curDynCount >= rcMaxDynDescs()) 0 else rcDescStaticBase() + curDynCount",
                "rcDescNextDynamicId",
            ),
            (
                "rc_desc_next_dyn_ignores_exhaustion",
                "= if (curDynCount >= rcMaxDynDescs()) 0 else rcDescDynBase() + curDynCount",
                "= rcDescDynBase() + curDynCount",
                "rcDescNextDynamicId",
            ),
            (
                "rc_desc_fast_update_len_ignores_prev",
                "    let hi = if (prevStaticCount > newStaticCount) prevStaticCount else newStaticCount;",
                "    let hi = newStaticCount;",
                "rcDescStaticFastUpdateLen",
            ),
            (
                "rc_desc_fast_slot_action_clears_active",
                "= match rcDescResolveOwner(rcDescStaticId(idx), newStaticCount, 0) {\n    RdoStatic(sIdx) -> RdfaWriteStatic(sIdx),",
                "= match rcDescResolveOwner(rcDescStaticId(idx), newStaticCount, 0) {\n    RdoStatic(sIdx) -> RdfaClear,",
                "rcDescStaticFastSlotAction",
            ),
        ]

        def _run_rc_mt_and_large_map_mut_batch() -> None:
            old_lm = "= if (__rtUGt(payloadBytes, (-1) - 32 - 16383)) 0\n    else (payloadBytes + 32 + 16383) & (-16384)"
            new_lm = "= (payloadBytes + 32 + 16383) & (-16384)"
            jobs: list[dict] = [
                {
                    "id": "rc_large_map_mut",
                    "file": str(rc_types_path),
                    "freestanding": True,
                    "no_project": True,
                    "no_cache": True,
                    "src_root": rt_src,
                    "fn": ["rcLargeMapSize"],
                    **_make_batch_mutation(rc_types_path, rc_types_base, old_lm, new_lm, "rc_large_map_mut"),
                }
            ]
            for mname, old_s, new_s, fn_nm in rc_mt_mutants:
                jobs.append({
                    "id": f"mt:{mname}",
                    "file": str(rc_mt_path),
                    "freestanding": True,
                    "no_project": True,
                    "no_cache": True,
                    "src_root": rt_src,
                    "fn": [fn_nm],
                    **_make_batch_mutation(rc_mt_path, rc_mt_base, old_s, new_s, f"fs_rc_mt:{mname}"),
                })
            res = _run_verify_batch(sidra_abs, z3_bin, jobs)
            ec_lm, d_lm = res["rc_large_map_mut"]
            assert ec_lm != 0, f"rcLargeMapSize overflow mutant unexpectedly proved:\n{d_lm}"
            for mname, _old_s, _new_s, fn_nm in rc_mt_mutants:
                ec, dm = res[f"mt:{mname}"]
                assert ec != 0, f"rc_mt mutant {mname} unexpectedly proved:\n{dm}"
                assert dm["ok"] is False and any(
                    o.get("fn") == fn_nm
                    and o.get("status") == "failed"
                    and o.get("reason") == "counterexample_found"
                    for o in dm.get("obligations", [])
                ), (mname, dm)

        pool.submit(_run_rc_mt_and_large_map_mut_batch, name="freestanding:rc_mt_and_large_muts", weight=5)

    # 2. Positive & negative soundness checks for __rtULt..__rtURem and UInt16
    def _run_fs_unsigned_u16() -> None:
        with tempfile.TemporaryDirectory(prefix="sidra_fs_verify_") as td:
            td_p = Path(td)
            verify_cases: list[tuple[str, bool, str]] = [
                (
                    "fs_ok",
                    True,
                    "pub verified def u16Mask(x: Int): Int\n"
                    "    ensures r -> r == (x & 65535) && r >= 0 && r <= 65535\n"
                    "= __rtU16ToInt(__rtIntToU16(x))\n"
                    "pub verified def uRemBound(u: Int, d: Int): Int\n"
                    "    requires d != 0\n"
                    "    ensures r -> __rtULt(r, d)\n"
                    "= __rtURem(u, d)\n"
                    "pub verified def uDivRem64(u: Int): Int\n"
                    "    ensures r -> __rtULt(r, 64) && __rtUDiv(u, 64) == (u >>> 6) && __rtUDiv(u, 64) * 64 + r == u\n"
                    "= __rtURem(u, 64)\n"
                    "pub verified def uCmpNegGtZero(): Bool\n"
                    "    ensures r -> r\n"
                    "= __rtUGt(-1, 0) && !__rtULt(-1, 0)\n"
                    "pub verified def uDivRemAssert(x: Int): Int = {\n"
                    "    assert(__rtUDiv(x, 2) == (x >>> 1));\n"
                    "    assert(__rtURem(x, 2) == (x & 1));\n"
                    "    x\n"
                    "}\n",
                ),
                ("fs_bad_udiv", True, "pub verified def badDiv(a: Int, b: Int): Int = __rtUDiv(a, b)\n"),
                ("fs_bad_urem", True, "pub verified def badRem(a: Int, b: Int): Int = __rtURem(a, b)\n"),
                (
                    "fs_bad_helper_udiv",
                    True,
                    "def quotient(x: Int, d: Int): Int = __rtUDiv(x, d)\n"
                    "pub verified def caller(x: Int): Int\n"
                    "    ensures r -> r == -1\n"
                    "= quotient(x, 0)\n",
                ),
                (
                    "fs_bad_helper_urem",
                    True,
                    "def remHelper(x: Int, d: Int): Int = __rtURem(x, d)\n"
                    "pub verified def caller(x: Int): Int\n"
                    "    ensures r -> r == x\n"
                    "= remHelper(x, 0)\n",
                ),
                (
                    "fs_bad_req_udiv",
                    True,
                    "def callee(x: Int, d: Int): Int\n"
                    "    requires __rtUDiv(x, d) == -1\n"
                    "= x\n"
                    "pub verified def caller(x: Int): Int = callee(x, 0)\n",
                ),
                (
                    "fs_bad_req_urem",
                    True,
                    "def callee(x: Int, d: Int): Int\n"
                    "    requires __rtURem(x, d) == x\n"
                    "= x\n"
                    "pub verified def caller(x: Int): Int = callee(x, 0)\n",
                ),
                (
                    "fs_bad_req_udiv_refl",
                    True,
                    "def callee(x: Int, d: Int): Int\n"
                    "    requires __rtUDiv(x, d) == __rtUDiv(x, d)\n"
                    "= x\n"
                    "pub verified def caller(x: Int): Int = callee(x, 0)\n",
                ),
                (
                    "fs_bad_ens_udiv",
                    True,
                    "def callee(x: Int): Int\n"
                    "    ensures r -> r == __rtUDiv(x, 0)\n"
                    "= 0\n"
                    "pub verified def caller(x: Int): Int\n"
                    "    ensures r -> r == -1\n"
                    "= callee(x)\n",
                ),
                (
                    "fs_bad_assume_udiv",
                    True,
                    "pub verified def f(x: Int): Int\n"
                    "    ensures r -> r == x\n"
                    "= {\n"
                    "    assume(__rtUDiv(x, 0) == 1);\n"
                    "    x\n"
                    "}\n",
                ),
                (
                    "fs_ok_assume_udiv",
                    True,
                    "pub verified def f(x: Int, d: Int): Int\n"
                    "    ensures r -> r == 1\n"
                    "= {\n"
                    "    assume(d != 0 && __rtUDiv(x, d) == 1);\n"
                    "    __rtUDiv(x, d)\n"
                    "}\n",
                ),
                (
                    "fs_bad_ucmp",
                    True,
                    "pub verified def badCmp(): Bool\n"
                    "    ensures r -> r\n"
                    "= __rtULt(-1, 0)\n",
                ),
                (
                    "fs_bad_u16",
                    True,
                    "pub verified def badU16(x: Int): Int\n"
                    "    ensures r -> r == x\n"
                    "= __rtU16ToInt(__rtIntToU16(x))\n",
                ),
                (
                    "non_fs_u16_adt",
                    False,
                    "data UInt16 { U16Val(Int) }\n"
                    "pub verified def unwrap(u: UInt16): Int\n"
                    "    ensures r -> match u { U16Val(v) -> r == v }\n"
                    "= match u { U16Val(v) -> v }\n"
                    "def main(): Void = ()\n",
                ),
            ]
            jobs = []
            for cname, is_fs, src in verify_cases:
                fp = str(td_p / f"{cname}.sdr")
                jobs.append({
                    "id": cname,
                    "file": fp,
                    "freestanding": is_fs,
                    "no_project": True,
                    "overlays": [{"path": fp, "content": src}],
                })
            res = _run_verify_batch(sidra_abs, z3_bin, jobs)

            ec_ok, p_ok = res["fs_ok"]
            assert ec_ok == 0, f"fs_ok verify failed:\n{p_ok}"
            assert p_ok["functions"] == 5 and p_ok["proved"] >= 11 and p_ok["failed"] == 0 and p_ok["unknown"] == 0, (
                f"unexpected fs_ok summary: {p_ok}"
            )
            for neg_id in (
                "fs_bad_udiv", "fs_bad_urem", "fs_bad_helper_udiv", "fs_bad_helper_urem",
                "fs_bad_req_udiv_refl", "fs_bad_ens_udiv", "fs_bad_ucmp", "fs_bad_u16",
            ):
                ec_n, p_n = res[neg_id]
                assert ec_n != 0, f"expected {neg_id} to fail:\n{p_n}"
            for req_id in ("fs_bad_req_udiv", "fs_bad_req_urem"):
                ec_r, p_r = res[req_id]
                assert ec_r != 0, f"expected {req_id} to be rejected:\n{p_r}"
                assert p_r["proved"] == 0 and p_r["failed"] >= 2, f"expected both div_by_zero and requires to fail: {p_r}"
            ec_bass, p_bass = res["fs_bad_assume_udiv"]
            assert ec_bass != 0 and p_bass["failed"] >= 1, f"expected div_by_zero failure for bad assume: {p_bass}"
            ec_oass, p_oass = res["fs_ok_assume_udiv"]
            assert ec_oass == 0 and p_oass["failed"] == 0 and p_oass["unknown"] == 0 and p_oass["proved"] >= 3, (
                f"unexpected ok_assume summary: {p_oass}"
            )
            ec_nonfs, p_nonfs = res["non_fs_u16_adt"]
            assert ec_nonfs == 0, f"non-freestanding UInt16 ADT verify failed:\n{p_nonfs}"

            # Parity with Lean `multivariant_bidirectional_1gib_parity` (R3 P1):
            # exact 1 GiB `OneBlock(Block)` accepted; `Package(Block, UInt16)` and `OptBlock = Empty | Full(Block)` rejected
            one_block = td_p / "fs_one_block.sdr"
            one_block.write_text(
                "type Block = CArray N16384 (CArray N8192 Int)\n"
                "data OneBlock { OneBlock(Block) }\n"
                "pub def touch(x: OneBlock): Int = 0\n",
                encoding="utf-8",
                newline="\n",
            )
            r_ob = subprocess.run(
                [sidra_abs, "check", "--freestanding", "--no-project", str(one_block)],
                capture_output=True, text=True,
            )
            assert r_ob.returncode == 0, f"expected exact 1 GiB OneBlock to pass freestanding check:\n{r_ob.stdout}\n{r_ob.stderr}"

            for nm, body in [
                ("fs_pkg_overflow.sdr",
                 "type Block = CArray N16384 (CArray N8192 Int)\n"
                 "data Package { Package(Block, UInt16) }\n"
                 "pub def touch(x: Package): Int = 0\n"),
                ("fs_optblock_overflow.sdr",
                 "type Block = CArray N16384 (CArray N8192 Int)\n"
                 "data OptBlock { Empty, Full(Block) }\n"
                 "pub def touch(x: OptBlock): Int = 0\n"),
            ]:
                p = td_p / nm
                p.write_text(body, encoding="utf-8", newline="\n")
                r_ovf = subprocess.run(
                    [sidra_abs, "check", "--freestanding", "--no-project", str(p)],
                    capture_output=True, text=True,
                )
                assert r_ovf.returncode != 0 and "1 GiB" in (r_ovf.stdout + r_ovf.stderr), (
                    f"expected {nm} to fail freestanding 1 GiB check:\n{r_ovf.stdout}\n{r_ovf.stderr}"
                )

        _safe_print(
            "PASS [freestanding_runtime_verify]: unsigned/UInt16 positive, negative & isolation checks passed"
        )

    pool.submit(_run_fs_unsigned_u16, name="freestanding:unsigned_u16_soundness", weight=2)


def test_ergonomics_break_invariant_soundness(sidra: str, z3_bin: str) -> None:
    """PR #187 R1 regression: `break` reaches post-loop code so `invariant` MUST be preserved on `break`, while valid `break`/`?` verify."""
    with tempfile.TemporaryDirectory(prefix="sidra_r1_break_inv_") as td:
        tmp = Path(td)
        cases: list[tuple[str, str]] = [
            (
                "proof",
                "use std.str.intToStr\n"
                "verified def observe(): Int\n"
                "    ensures r -> r == 0\n"
                "= {\n"
                "    let x = cell 0;\n"
                "    while (@x == 0) invariant (@x == 0) {\n"
                "        x <- 1;\n"
                "        break\n"
                "    };\n"
                "    @x\n"
                "}\n"
                "def main(): Void = printLn(intToStr(observe()))\n",
            ),
            (
                "valid_break_verify",
                "verified def validBreak(stop: Bool): Int\n"
                "    ensures r -> r >= 0\n"
                "= {\n"
                "    let x = cell 0;\n"
                "    while (@x < 10) invariant (@x >= 0) decreases (10 - @x) {\n"
                "        if (stop) break;\n"
                "        x <- @x + 1\n"
                "    };\n"
                "    @x\n"
                "}\n"
                "def main(): Void = ()\n",
            ),
            (
                "verifiedcond",
                "verified def loop(b: Bool): Void = {\n"
                "    let i = cell (-1);\n"
                "    while ({ if (b) break; @i >= 0 }) invariant (@i == -1) decreases (@i) { i <- @i - 1 }\n"
                "}\n"
                "verified def loopControl(b: Bool): Void = {\n"
                "    let i = cell (-1);\n"
                "    while ({ @i >= 0 }) invariant (@i == -1) decreases (@i) { i <- @i - 1 }\n"
                "}\n"
                "def main(): Void = { loop(false); loopControl(false) }\n",
            ),
            (
                "r3_gate",
                "verified def run(): Void = {\n"
                "    let i = cell 4;\n"
                "    while ({ if (@i < 0) continue; if (@i > 1) { i <- @i - 2; true } else false })\n"
                "        invariant (@i >= 0 && @i <= 4)\n"
                "        decreases (@i) { i <- @i + 1 }\n"
                "}\n"
                "def main(): Void = run()\n",
            ),
            (
                "r3_gatezero",
                "verified def run(b: Bool): Void\n"
                "    requires !b\n"
                "= {\n"
                "    let i = cell (-1);\n"
                "    while ({ if (b) continue; @i >= 0 }) invariant (@i == -1) decreases (@i) { i <- @i - 1 }\n"
                "}\n"
                "def main(): Void = run(false)\n",
            ),
            (
                "r3_contexit",
                "verified def run(): Int = {\n"
                "    let i = cell 0;\n"
                "    while ({ if (@i < 2) { i <- @i + 1; continue }; false })\n"
                "        invariant (@i >= 0 && @i <= 2) decreases (2 - @i) { () };\n"
                "    @i\n"
                "}\n"
                "def main(): Void = ()\n",
            ),
            (
                "r3_contexit_nondec",
                "verified def run(): Int = {\n"
                "    let i = cell 0;\n"
                "    while ({ if (@i < 2) { i <- @i + 1; continue }; false })\n"
                "        invariant (@i >= 0 && @i <= 2) decreases (0) { () };\n"
                "    @i\n"
                "}\n"
                "def main(): Void = ()\n",
            ),
            (
                "r3_invhead",
                "verified def run(b: Bool): Int\n"
                "    requires !b\n"
                "= {\n"
                "    let x = cell 0;\n"
                "    while ({ x <- 1; break; true }) invariant (@x == 0) { () };\n"
                "    @x\n"
                "}\n"
                "def main(): Void = ()\n",
            ),
            (
                "r3_invheadcont",
                "verified def run(b: Bool): Int\n"
                "    requires !b\n"
                "= {\n"
                "    let x = cell 0;\n"
                "    while ({ if (b) continue; x <- 1; break; true }) invariant (@x == 0) { () };\n"
                "    @x\n"
                "}\n"
                "def main(): Void = ()\n",
            ),
            (
                "r3_invhead_ok",
                "verified def run(b: Bool): Int\n"
                "    requires !b\n"
                "    ensures r -> r == 0\n"
                "= {\n"
                "    let x = cell 0;\n"
                "    while ({ if (b) continue; break; true }) invariant (@x == 0) { x <- 1 };\n"
                "    @x\n"
                "}\n"
                "def main(): Void = ()\n",
            ),
        ]
        for tag, vname in [("r4_measureproof", "__sdr_dec_2"), ("r4_measurecontrol", "ordinary")]:
            cases.append((
                tag,
                "verified def score(): Int\n"
                "    ensures r -> r == 1\n"
                "= {\n"
                f"    let {vname} = 90;\n"
                "    let out = cell 1;\n"
                "    let i = cell 1;\n"
                "    while ({ if (@i < 0) break; @i > 0 })\n"
                "        invariant (@out == 1 && @i >= 0 && @i <= 1)\n"
                "        decreases (@i) {\n"
                f"            out <- {vname};\n"
                "            i <- @i - 1\n"
                "        };\n"
                "    @out\n"
                "}\n"
                "def main(): Void = ()\n",
            ))
        for tag, cond_src in [
            ("r4_normalfalse", "{ if (b) break; x <- 1; false }"),
            ("r4_falsecontrol", "{ x <- 1; false }"),
        ]:
            cases.append((
                tag,
                "verified def run(b: Bool): Int\n"
                "    requires !b\n"
                "    ensures r -> r == 1\n"
                "= {\n"
                "    let x = cell 0;\n"
                f"    while ({cond_src}) invariant (@x == 0) {{ () }};\n"
                "    @x\n"
                "}\n"
                "def main(): Void = ()\n",
            ))
        for tag, body_hdr, loop_hdr in [
            ("r5_frame", "", "while ({ if (b) break; false }) invariant (true) { () }"),
            ("r5_framecontrol", "", "while ({ if (b) break; false }) { () }"),
            ("r5_framemeasure", "    requires !b\n", "while ({ if (b) continue; false }) invariant (true) decreases (0) { () }"),
            ("r5_framemeasurenodec", "    requires !b\n", "while ({ if (b) continue; false }) invariant (true) { () }"),
        ]:
            cases.append((
                tag,
                "verified def savedFn(b: Bool): Int\n"
                f"{body_hdr}"
                "    ensures r -> r == 42\n"
                "= {\n"
                "    let saved = cell 42;\n"
                f"    {loop_hdr};\n"
                "    @saved\n"
                "}\n"
                "def main(): Void = ()\n",
            ))
        cases.append((
            "r6_framewrite",
            "verified def savedWrite(b: Bool): Int\n"
            "    ensures r -> r == 42\n"
            "= {\n"
            "    let s = cell 42;\n"
            "    while ({ if (b) { s <- 41; break }; false }) invariant (true) { () };\n"
            "    @s\n"
            "}\n"
            "def main(): Void = ()\n",
        ))

        jobs = []
        for tag, src in cases:
            fp = str(tmp / f"{tag}.sdr")
            jobs.append({"id": tag, "file": fp, "no_project": True, "overlays": [{"path": fp, "content": src}]})
        res = _run_verify_batch(sidra, z3_bin, jobs)

        for ok_tag in (
            "valid_break_verify", "verifiedcond", "r3_gate", "r3_gatezero", "r3_contexit",
            "r3_invhead_ok", "r4_normalfalse", "r4_falsecontrol",
            "r5_frame", "r5_framecontrol", "r5_framemeasure", "r5_framemeasurenodec",
        ):
            ec, dj = res[ok_tag]
            assert ec == 0, f"{ok_tag} verify failed:\n{dj}"

        for inv_tag in ("proof", "r3_invhead", "r3_invheadcont", "r4_measureproof", "r4_measurecontrol"):
            ec, dj = res[inv_tag]
            assert ec != 0 and "invariant" in json.dumps(dj), f"{inv_tag} must fail invariant check, got:\n{dj}"

        ec_dec, dj_dec = res["r3_contexit_nondec"]
        assert ec_dec != 0 and "decreases" in json.dumps(dj_dec), f"r3_contexit_nondec must fail decreases check:\n{dj_dec}"

        ec_fw, dj_fw = res["r6_framewrite"]
        assert ec_fw != 0, f"r6_framewrite unexpectedly passed verify:\n{dj_fw}"
    print("PASS [ergonomics_break_invariant_soundness]: break/cond-break/continue invariant & decreases soundness verified")


def test_verify_v2_phase1_qffp_and_json(sidra: str, runtime: str, z3_bin: str) -> None:
    """PR-V1: QF_FP IEEE-754 SMT theory + AI-native --json schema v2 + invariant checklist."""
    with tempfile.TemporaryDirectory(prefix="sidra_verify_v2_p1_") as td:
        tmp = Path(td)

        # 1. Positive IEEE-754 Float/Float32, RNE rounding, predicates, casts, arrays, and structs
        pos_f = tmp / "fp_positive.sdr"
        pos_src = (
            "use std.math.{abs, sqrt, floor, ceil, fma, isNaN, isInfinite, isFinite, isNaNF32, isInfiniteF32, isFiniteF32}\n"
            "\n"
            "data Rect { x: Float, y: Float, w: Float, h: Float }\n"
            "\n"
            "verified def minFloat(a: Float, b: Float): Float\n"
            "    requires !isNaN(a) && !isNaN(b)\n"
            "    ensures r -> r <= a && r <= b && !isNaN(r)\n"
            "= if (a <= b) a else b\n"
            "\n"
            "verified def maxFloat(a: Float, b: Float): Float\n"
            "    requires !isNaN(a) && !isNaN(b)\n"
            "    ensures r -> r >= a && r >= b && !isNaN(r)\n"
            "= if (a >= b) a else b\n"
            "\n"
            "verified def clampFloat(lo: Float, hi: Float, x: Float): Float\n"
            "    requires !isNaN(lo) && !isNaN(hi) && !isNaN(x) && lo <= hi\n"
            "    ensures r -> lo <= r && r <= hi\n"
            "= maxFloat(lo, minFloat(hi, x))\n"
            "\n"
            "verified def absManual(x: Float): Float\n"
            "    requires !isNaN(x)\n"
            "    ensures r -> r >= 0.0\n"
            "= if (x < 0.0) -x else x\n"
            "\n"
            "verified def mathOps(x: Float): Bool\n"
            "    requires isFinite(x)\n"
            "    ensures r -> r\n"
            "= abs(x) >= 0.0 && floor(x) <= x && x <= ceil(x)\n"
            "\n"
            "verified def sqrtNonNeg(x: Float): Float\n"
            "    requires x >= 0.0\n"
            "    ensures r -> r >= 0.0\n"
            "= sqrt(x)\n"
            "\n"
            "verified def ieeeRneAndSignedZero(): Bool\n"
            "    ensures r -> r\n"
            "= {\n"
            "    let zEq = (0.0 == -0.0);\n"
            "    let zBitsDiff = (floatToBits64(0.0) != floatToBits64(-0.0));\n"
            "    let rneDec = (0.1 + 0.2 != 0.3);\n"
            "    let rneAbsorb = (1.0 + 1.0e-20 == 1.0);\n"
            "    let f32TieEven = (floatToF32(16777217.0) == 16777216.0f32);\n"
            "    let fmaExact = (fma(2.0, 3.0, 4.0) == 10.0);\n"
            "    zEq && zBitsDiff && rneDec && rneAbsorb && f32TieEven && fmaExact\n"
            "}\n"
            "\n"
            "verified def intFloatRoundTrip(n: Int): Int\n"
            "    requires 0 <= n && n <= 1000\n"
            "    ensures r -> r == n\n"
            "= floatToInt(intToFloat(n))\n"
            "\n"
            "verified def bitsRoundTrip(x: Float): Bool\n"
            "    requires !isNaN(x)\n"
            "    ensures r -> r\n"
            "= bits64ToFloat(floatToBits64(x)) == x\n"
            "\n"
            "verified def f32Preds(x: Float32): Bool\n"
            "    requires isFiniteF32(x)\n"
            "    ensures r -> r\n"
            "= !isNaNF32(x) && !isInfiniteF32(x) && (x == x)\n"
            "\n"
            "verified def fpArrayZeroAndStore(x: Float): Float\n"
            "    requires isFinite(x)\n"
            "    ensures r -> r == x\n"
            "= {\n"
            "    let a: MutArray Float = arrayNewZeroed(2);\n"
            "    assert(arrayGet(a, 0) == 0.0);\n"
            "    arraySet(a, 1, x);\n"
            "    arrayGet(a, 1)\n"
            "}\n"
            "\n"
            "verified def makeRect(x: Float, y: Float, w: Float, h: Float): Rect\n"
            "    requires !isNaN(w) && !isNaN(h)\n"
            "    ensures r -> r.w >= 0.0 && r.h >= 0.0\n"
            "= Rect { x: x, y: y, w: maxFloat(0.0, w), h: maxFloat(0.0, h) }\n"
            "\n"
            "def main(): Void = ()\n"
        )
        pos_f.write_text(pos_src, encoding="utf-8", newline="\n")

        p1_sources: list[tuple[str, str, bool]] = [
            ("fp_positive", pos_src, False),
            (
                "fp_neg_nan",
                "verified def badAbs(x: Float): Float\n"
                "    ensures r -> r >= 0.0\n"
                "= if (x < 0.0) -x else x\n"
                "def main(): Void = ()\n",
                False,
            ),
            (
                "fp_neg_absorb",
                "use std.math.isFinite\n"
                "verified def badInc(x: Float): Float\n"
                "    requires isFinite(x)\n"
                "    ensures r -> r > x\n"
                "= x + 1.0\n"
                "def main(): Void = ()\n",
                False,
            ),
            (
                "fp_neg_overflow",
                "use std.math.isFinite\n"
                "verified def badDouble(x: Float): Float\n"
                "    requires isFinite(x)\n"
                "    ensures r -> isFinite(r)\n"
                "= x * 2.0\n"
                "def main(): Void = ()\n",
                False,
            ),
            (
                "fp_neg_ftoi",
                "verified def badFtoi(x: Float): Int\n"
                "    ensures r -> r == 0\n"
                "= floatToInt(x)\n"
                "def main(): Void = ()\n",
                False,
            ),
            (
                "fp_neg_nan_bits",
                "use std.math.{isNaN, isNaNF32, abs}\n"
                "verified def negNanSameBits(x: Float): Bool\n"
                "    requires isNaN(x)\n"
                "    ensures r -> r\n"
                "= floatToBits64(x) == floatToBits64(-x)\n"
                "\n"
                "verified def twoNanSameBits(x: Float, y: Float): Bool\n"
                "    requires isNaN(x) && isNaN(y)\n"
                "    ensures r -> r\n"
                "= floatToBits64(x) == floatToBits64(y)\n"
                "\n"
                "verified def absNanBits(x: Float): Bool\n"
                "    requires isNaN(x)\n"
                "    ensures r -> r\n"
                "= floatToBits64(abs(x)) == floatToBits64(x)\n"
                "\n"
                "verified def negNanF32(x: Float32): Bool\n"
                "    requires isNaNF32(x)\n"
                "    ensures r -> r\n"
                "= f32ToBits32(x) == f32ToBits32(-x)\n"
                "\n"
                "def main(): Void = ()\n",
                True,
            ),
            (
                "fp_neg_nan_uf",
                "use std.math.{isNaN, isNaNF32}\n"
                "def bitsOf(x: Float): Int = floatToBits64(x)\n"
                "def signOf(x: Float): Bool = floatToBits64(x) < 0\n"
                "def bitsOfF32(x: Float32): Int = f32ToBits32(x)\n"
                "\n"
                "verified def helperTwoNan(x: Float, y: Float): Bool\n"
                "    requires isNaN(x) && isNaN(y)\n"
                "    ensures r -> r\n"
                "= bitsOf(x) == bitsOf(y)\n"
                "\n"
                "verified def helperNegNan(x: Float): Bool\n"
                "    requires isNaN(x)\n"
                "    ensures r -> r\n"
                "= signOf(x) == signOf(-x)\n"
                "\n"
                "verified def helperNegNanF32(x: Float32): Bool\n"
                "    requires isNaNF32(x)\n"
                "    ensures r -> r\n"
                "= bitsOfF32(x) == bitsOfF32(-x)\n"
                "\n"
                "def main(): Void = ()\n",
                True,
            ),
            (
                "fp_quant_bits",
                "verified def quantBits(): Void\n"
                "    ensures forall (x: Float) -> floatToBits64(x) == floatToBits64(x)\n"
                "= ()\n"
                "def main(): Void = ()\n",
                True,
            ),
            (
                "fp_neg_f32_hint",
                "verified def badAbsF32(x: Float32): Float32\n"
                "    ensures r -> r >= 0.0f32\n"
                "= if (x < 0.0f32) -x else x\n"
                "def main(): Void = ()\n",
                True,
            ),
            (
                "fp_neg_struct",
                "data Rect { x: Float, y: Float, w: Float, h: Float }\n"
                "verified def badRectW(r: Rect): Float\n"
                "    ensures res -> res >= 0.0\n"
                "= r.w\n"
                "def main(): Void = ()\n",
                False,
            ),
            (
                "fp_neg_trans",
                "use std.math.sin\n"
                "verified def transSin(x: Float): Float\n"
                "    ensures r -> r >= -1.0\n"
                "= sin(x)\n"
                "def main(): Void = ()\n",
                False,
            ),
            (
                "json_missing_inv",
                "verified def loopNoInv(n: Int): Int\n"
                "    requires n >= 0\n"
                "    ensures r -> r == n\n"
                "= {\n"
                "    let i = cell 0;\n"
                "    let step = cell 1;\n"
                "    while (@i < n) decreases n - @i { i <- @i + @step };\n"
                "    @i\n"
                "}\n"
                "def main(): Void = ()\n",
                False,
            ),
            (
                "fp_shadow_isnan",
                "verified def isNaN(x: Float): Bool = false\n"
                "verified def checkShadow(x: Float): Bool\n"
                "    requires !isNaN(x)\n"
                "    ensures r -> r\n"
                "= (x == x)\n"
                "def main(): Void = ()\n",
                False,
            ),
            (
                "fp_order_a",
                "use std.math.isNaN\n"
                "data Box2 { w: Float, h: Float }\n"
                "verified def checkBox(b: Box2): Bool\n"
                "    requires !isNaN(b.w) && !isNaN(b.h) && b.w >= 0.0 && b.h >= 0.0\n"
                "    ensures r -> r\n"
                "= (b.w + b.h >= 0.0)\n"
                "def main(): Void = ()\n",
                False,
            ),
            (
                "fp_order_b",
                "use std.math.isNaN\n"
                "data Box2 { h: Float, w: Float }\n"
                "verified def checkBox(b: Box2): Bool\n"
                "    requires b.h >= 0.0 && b.w >= 0.0 && !isNaN(b.h) && !isNaN(b.w)\n"
                "    ensures r -> r\n"
                "= (b.w + b.h >= 0.0)\n"
                "def main(): Void = ()\n",
                False,
            ),
        ]
        p1_jobs: list[dict] = []
        for jid, src, no_cache in p1_sources:
            fp = str(tmp / f"{jid}.sdr")
            job: dict = {"id": jid, "file": fp, "no_project": True}
            if no_cache:
                job["no_cache"] = True
            if jid != "fp_positive":
                job["overlays"] = [{"path": fp, "content": src}]
            p1_jobs.append(job)
        p1_res = _run_verify_batch(sidra, z3_bin, p1_jobs)

        ec_pos, jp = p1_res["fp_positive"]
        assert ec_pos == 0, f"fp_positive failed:\n{jp}"
        assert jp["schema_version"] == 2, f"expected schema_version 2: {jp}"
        assert jp["ok"] is True and jp["failed"] == 0 and jp["unknown"] == 0 and jp["proved"] >= 14, jp
        assert len(jp["fn_summaries"]) == jp["functions"], jp
        assert all(fs["verdict"] == "proved" and fs["status"] == "proved" for fs in jp["fn_summaries"]), jp
        logics_seen = {ob.get("logic") for ob in jp["obligations"]}
        assert "QF_FP" in logics_seen, f"expected pure QF_FP logic in {logics_seen}"
        assert "QF_BVFP" in logics_seen, f"expected QF_BVFP logic in {logics_seen}"
        assert "QF_ABVFP" in logics_seen, f"expected QF_ABVFP logic in {logics_seen}"
        for ob in jp["obligations"]:
            assert ob["verdict"] == "proved" and ob["reason"] == "proved", ob
            assert "span" in ob and ob["span"]["line"] == ob["line"] and ob["span"]["end_byte"] >= ob["span"]["start_byte"], ob
            assert "source_line" in ob and len(ob["source_line"]) > 0, ob
            assert "suggested_action" not in ob, ob

        ec_nan, j_nan = p1_res["fp_neg_nan"]
        assert ec_nan == 1, f"badAbs must fail on NaN:\n{j_nan}"
        assert j_nan["ok"] is False and j_nan["failed"] == 1, j_nan
        ob_nan = j_nan["obligations"][0]
        assert ob_nan["status"] == "failed" and ob_nan["verdict"] == "refuted", ob_nan
        assert ob_nan["reason"] == "counterexample_found" and ob_nan["logic"] == "QF_FP", ob_nan
        assert ob_nan.get("counterexample", {}).get("x") == "NaN", ob_nan
        typed_nan = ob_nan.get("counterexample_typed", [])
        assert any(e["name"] == "x" and e["type"] == "Float" and e["value"] == "NaN" and e.get("is_special_float") is True for e in typed_nan), ob_nan
        assert ob_nan.get("suggested_action", {}).get("kind") == "add_float_precondition", ob_nan
        assert "x" in ob_nan["suggested_action"].get("vars", []), ob_nan
        assert j_nan["fn_summaries"][0]["verdict"] == "refuted", j_nan

        ec_abs, j_abs = p1_res["fp_neg_absorb"]
        assert ec_abs == 1 and j_abs["failed"] == 1 and "x" in j_abs["obligations"][0].get("counterexample", {}), j_abs
        ec_ovf, j_ovf = p1_res["fp_neg_overflow"]
        assert ec_ovf == 1 and j_ovf["failed"] == 1, j_ovf
        ec_ftoi, j_ftoi = p1_res["fp_neg_ftoi"]
        assert ec_ftoi == 1 and j_ftoi["failed"] == 1, j_ftoi

        ec_nb, j_nb = p1_res["fp_neg_nan_bits"]
        assert ec_nb == 1 and j_nb["ok"] is False and j_nb["proved"] == 0 and j_nb["failed"] == 4, j_nb
        assert all(ob["verdict"] == "refuted" and ob["logic"] == "QF_BVFP" for ob in j_nb["obligations"]), j_nb

        ec_nuf, j_nuf = p1_res["fp_neg_nan_uf"]
        assert ec_nuf == 1 and j_nuf["ok"] is False and j_nuf["proved"] == 0 and j_nuf["failed"] == 3, j_nuf
        assert all(ob["verdict"] == "refuted" and ob["logic"] == "QF_BVFP" for ob in j_nuf["obligations"]), j_nuf

        ec_qb, j_qb = p1_res["fp_quant_bits"]
        assert ec_qb == 1 and j_qb["proved"] == 0 and j_qb["unknown"] == 1, j_qb

        ec_f32h, j_f32h = p1_res["fp_neg_f32_hint"]
        assert ec_f32h == 1, j_f32h
        act_f32 = j_f32h["obligations"][0].get("suggested_action", {})
        assert act_f32.get("kind") == "add_float_precondition" and "isFiniteF32(x)" in act_f32.get("hint", "") and "isNaNF32(x)" in act_f32.get("hint", ""), j_f32h

        ec_st, j_st = p1_res["fp_neg_struct"]
        assert ec_st == 1 and "r.w" in j_st["obligations"][0].get("counterexample", {}), f"expected r.w in struct counterexample: {j_st}"

        ec_tr, j_tr = p1_res["fp_neg_trans"]
        assert ec_tr == 1 and j_tr["unknown"] == 1 and j_tr["obligations"][0]["verdict"] == "unknown", j_tr
        assert j_tr["obligations"][0]["reason"] == "unmodeled_expr", j_tr

        ec_lp, j_lp = p1_res["json_missing_inv"]
        assert ec_lp == 1 and any(o["reason"] == "missing_loop_invariant" and o.get("suggested_action", {}).get("kind") == "add_loop_invariant" for o in j_lp["obligations"]), j_lp

        ec_sh, j_sh = p1_res["fp_shadow_isnan"]
        assert ec_sh == 1 and j_sh["failed"] == 1, f"user-defined isNaN shadow must not behave as builtin fp.isNaN: {j_sh}"

        ec_oa, ra = p1_res["fp_order_a"]
        ec_ob, rb = p1_res["fp_order_b"]
        assert ec_oa == 0 and ec_ob == 0 and ra["ok"] is True and rb["ok"] is True and ra["proved"] == rb["proved"], (ra, rb)

        # 3c. Concurrency & proof-cache consistency (`SIDRA_JOBS=1` vs `SIDRA_JOBS=4`, cold vs warm cache)
        env1 = {**os.environ, "SIDRA_JOBS": "1", "XDG_CACHE_HOME": str(tmp / "cache")}
        env4 = {**os.environ, "SIDRA_JOBS": "4", "XDG_CACHE_HOME": str(tmp / "cache")}
        r_j1 = run([sidra, "verify", "--no-project", "--json", "--solver", z3_bin, str(pos_f)], env=env1)
        r_j4 = run([sidra, "verify", "--no-project", "--json", "--solver", z3_bin, str(pos_f)], env=env4)
        r_nc = run([sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(pos_f)], env=env4)
        assert r_j1.returncode == 0 and r_j4.returncode == 0 and r_nc.returncode == 0
        j1, j4, jnc = json.loads(r_j1.stdout), json.loads(r_j4.stdout), json.loads(r_nc.stdout)
        assert j1["proved"] == j4["proved"] == jnc["proved"] and j1["obligations"] == j4["obligations"], (j1, j4, jnc)

        # 3d. Cross-mode consistency: runtime execution under `--contracts=check` matches SMT predicates
        rt_f = tmp / "fp_runtime_consistency.sdr"
        rt_f.write_text(
            "use std.math.{isNaN, isInfinite, isFinite, isNaNF32, isInfiniteF32, isFiniteF32}\n"
            "def main(): Void = {\n"
            "    let nan64 = 0.0 / 0.0;\n"
            "    let inf64 = 1.0 / 0.0;\n"
            "    let ninf64 = -1.0 / 0.0;\n"
            "    assert(isNaN(nan64) && !isFinite(nan64) && !isInfinite(nan64));\n"
            "    assert(isInfinite(inf64) && isInfinite(ninf64) && !isFinite(inf64) && !isNaN(inf64));\n"
            "    assert(isFinite(0.0) && isFinite(-0.0) && isFinite(1.5) && !isNaN(1.5) && !isInfinite(1.5));\n"
            "    let nan32 = 0.0f32 / 0.0f32;\n"
            "    let inf32 = 1.0f32 / 0.0f32;\n"
            "    assert(isNaNF32(nan32) && !isFiniteF32(nan32) && !isInfiniteF32(nan32));\n"
            "    assert(isInfiniteF32(inf32) && !isFiniteF32(inf32));\n"
            "    assert(isFiniteF32(1.5f32) && !isNaNF32(1.5f32));\n"
            "    assert(floatToBits64(nan64) != floatToBits64(-nan64));\n"
            "    assert(f32ToBits32(nan32) != f32ToBits32(-nan32));\n"
            "    let bitsOf = (v: Float) -> floatToBits64(v);\n"
            "    let signOf = (v: Float) -> floatToBits64(v) < 0;\n"
            "    assert(bitsOf(nan64) != bitsOf(-nan64));\n"
            "    assert(signOf(nan64) != signOf(-nan64));\n"
            "    printLn(\"FP_OK\")\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        rt_bin = tmp / ("fp_rt.exe" if sys.platform == "win32" else "fp_rt")
        rb_rt = run([sidra, "build", "--no-project", "--contracts=check", "--runtime", runtime, "-o", str(rt_bin), str(rt_f)])
        assert rb_rt.returncode == 0, f"fp_runtime_consistency build failed:\n{rb_rt.stdout}\n{rb_rt.stderr}"
        rr_rt = run([str(rt_bin)])
        assert rr_rt.returncode == 0 and rr_rt.stdout.strip() == "FP_OK", f"fp_runtime_consistency run failed:\n{rr_rt.stdout}\n{rr_rt.stderr}"
    print("PASS [verify_v2_phase1_qffp_and_json]: QF_FP/QF_BVFP/QF_ABVFP IEEE-754 + JSON schema v2 + invariants verified")


def test_verify_v2_phase2_type_invariants(sidra: str, runtime: str, z3_bin: str) -> None:
    """PR-V2: `pub opaque data` type-level `invariant` contracts, soundness, runtime checks & invariants."""
    with tempfile.TemporaryDirectory(prefix="sidra_v2_p2_inv_") as td:
        tmp = Path(td)

        # 1. Cross-module Carafe-style Arena & NonEmptyRect (external automatic inheritance, zero manual requires)
        proj = tmp / "carafe_proj"
        (proj / "src").mkdir(parents=True)
        (proj / "sidra.toml").write_text('[package]\nname = "carafe_inv"\nversion = "0.1.0"\n', encoding="utf-8", newline="\n")
        (proj / "src" / "geom.sdr").write_text(
            "use std.math.isFinite\n\n"
            "pub opaque data Arena {\n"
            "    len: Int,\n"
            "    cap: Int,\n"
            "} : Eq\n"
            "    invariant a -> 0 <= a.len\n"
            "    invariant a -> a.len <= a.cap\n\n"
            "pub opaque data NonEmptyRect {\n"
            "    x: Float,\n"
            "    y: Float,\n"
            "    w: Float,\n"
            "    h: Float,\n"
            "} : Eq\n"
            "    invariant r -> isFinite(r.w) && isFinite(r.h) && r.w > 0.0 && r.h > 0.0\n\n"
            "pub def arenaEmpty(cap: Int): Arena\n"
            "    requires cap >= 0\n"
            "= Arena { len: 0, cap: cap }\n\n"
            "pub def arenaPush(a: Arena): Option Arena =\n"
            "    if (a.len < a.cap) Some(Arena { len: a.len + 1, cap: a.cap })\n"
            "    else None\n\n"
            "pub def arenaLen(a: Arena): Int = a.len\n"
            "pub def arenaCap(a: Arena): Int = a.cap\n\n"
            "pub def makeRect(x: Float, y: Float, w: Float, h: Float): NonEmptyRect\n"
            "    requires isFinite(w) && isFinite(h) && w > 0.0 && h > 0.0\n"
            "= NonEmptyRect { x: x, y: y, w: w, h: h }\n\n"
            "pub def rectWidth(r: NonEmptyRect): Float = r.w\n"
            "pub def rectHeight(r: NonEmptyRect): Float = r.h\n",
            encoding="utf-8",
            newline="\n",
        )
        (proj / "src" / "main.sdr").write_text(
            "use geom.{Arena, NonEmptyRect, arenaEmpty, arenaPush, arenaLen, arenaCap, makeRect, rectWidth, rectHeight}\n"
            "use std.math.isNaN\n\n"
            "pub def remaining(a: Arena): Int\n"
            "    ensures r -> r >= 0\n"
            "= arenaCap(a) - arenaLen(a)\n\n"
            "pub def remainingOpt(oa: Option Arena): Int\n"
            "    ensures r -> r >= 0\n"
            "= match oa {\n"
            "    Some(a) -> arenaCap(a) - arenaLen(a),\n"
            "    None -> 0,\n"
            "}\n\n"
            "pub def remainingCell(c: Cell Arena): Int\n"
            "    ensures r -> r >= 0\n"
            "= {\n"
            "    let a = @c;\n"
            "    arenaCap(a) - arenaLen(a)\n"
            "}\n\n"
            "pub def aspect(r: NonEmptyRect): Float\n"
            "    ensures a -> !isNaN(a)\n"
            "= rectWidth(r) / rectHeight(r)\n\n"
            "pub def main(): Void = {\n"
            "    let a = arenaEmpty(8);\n"
            "    let _ = remaining(a);\n"
            "    let _ = remainingOpt(arenaPush(a));\n"
            "    let _ = remainingCell(cell a);\n"
            "    let r = makeRect(0.0, 0.0, 10.0, 5.0);\n"
            "    let _ = aspect(r)\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        r_proj = run([sidra, "verify", "--json", "--no-cache", "--solver", z3_bin], cwd=proj)
        assert r_proj.returncode == 0, f"Carafe-style cross-module verify failed:\n{r_proj.stdout}\n{r_proj.stderr}"
        j_proj = json.loads(r_proj.stdout)
        assert j_proj["schema_version"] == 2 and j_proj["ok"] is True and j_proj["failed"] == 0 and j_proj["unknown"] == 0, j_proj
        assert j_proj["proved"] >= 10, j_proj

        # `sidra fmt` idempotence and `sidra doc` opaque hiding
        r_fmt = run([sidra, "fmt", "--stdout", str(proj / "src" / "geom.sdr")])
        assert r_fmt.returncode == 0, r_fmt.stderr
        fmt_copy = tmp / "geom_fmt.sdr"
        fmt_copy.write_text(r_fmt.stdout, encoding="utf-8", newline="\n")
        r_fmt_chk = run([sidra, "fmt", "--check", str(fmt_copy)])
        assert r_fmt_chk.returncode == 0, f"fmt not idempotent on opaque invariant:\n{r_fmt_chk.stderr}"
        r_doc = run([sidra, "doc", str(proj / "src" / "geom.sdr")], cwd=proj)
        assert r_doc.returncode == 0 and "pub opaque data Arena" in r_doc.stdout and "len:" not in r_doc.stdout, r_doc.stdout

        # 2, 3, 7a, 7d, 8b-lam, 8c-priv/rec/mut2 single-file verify checks batched together
        p2_batch_jobs: list[dict] = []

        def _add_p2_job(jid: str, fpath: Path, extra: dict | None = None) -> None:
            job: dict = {"id": jid, "file": str(fpath), "no_project": True, "no_cache": True}
            if extra:
                job.update(extra)
            p2_batch_jobs.append(job)

        # 2. Soundness: anti-circular self-proof, invalid return/call/Cell/MutArray writes, JSON v2 schema
        atk_f = tmp / "opaque_soundness.sdr"
        atk_f.write_text(
            "use std.math.isFinite\n\n"
            "pub opaque data Pos { val: Int }\n"
            "    invariant p -> p.val > 0\n\n"
            "pub opaque data PosF { w: Float }\n"
            "    invariant f -> isFinite(f.w) && f.w > 0.0\n\n"
            "def privId(p: Pos): Pos = p\n"
            "def privRaw(x: Int): Pos = Pos { val: x }\n"
            "def privDiv(p: Pos): Int = 100 / p.val\n"
            "pub def pubId(p: Pos): Pos = p\n"
            "pub def pubDiv(p: Pos): Int = 100 / p.val\n"
            "pub def badViaPub(): Pos = pubId(Pos { val: -1 })\n"
            "pub def badViaPriv(): Pos = privRaw(-5)\n"
            "pub def badCellWrite(c: Cell Pos): Void = { c <- Pos { val: 0 } }\n"
            "pub def badArrWrite(a: MutArray Pos): Void\n"
            "    requires arrayLen(a) > 0\n"
            "= arraySet(a, 0, Pos { val: -2 })\n"
            "pub def badOpt(x: Int): Option Pos = if (x >= 0) Some(Pos { val: x }) else None\n"
            "pub def goodOpt(x: Int): Option Pos = if (x > 0) Some(Pos { val: x }) else None\n"
            "pub def goodFixup(x: Int): Pos = {\n"
            "    let raw = Pos { val: x };\n"
            "    if (raw.val > 0) raw else Pos { val: 1 }\n"
            "}\n"
            "pub def badFloatNoGuard(w: Float): PosF = PosF { w: w }\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p2_job("atk", atk_f)
        _add_p2_job("iso", atk_f, {"fn": ["badViaPriv"]})

        unk_f = tmp / "opaque_unmodeled.sdr"
        unk_f.write_text(
            "use std.math.sin\n"
            "pub opaque data Wave { x: Float }\n"
            "    invariant w -> sin(w.x) >= -1.0\n"
            "pub def mkWave(x: Float): Wave = Wave { x: x }\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p2_job("unk", unk_f)

        # 3. Generic, nested, and recursive `pub opaque data` types
        gnr_f = tmp / "opaque_gen_nested_rec.sdr"
        gnr_f.write_text(
            "pub opaque data Tagged a {\n"
            "    payload: a,\n"
            "    weight: Int,\n"
            "} invariant t -> t.weight > 0\n\n"
            "pub opaque data Outer {\n"
            "    inner: Tagged Int,\n"
            "    bonus: Int,\n"
            "} invariant o -> o.bonus >= 0\n\n"
            "pub opaque data PosList {\n"
            "    head: Int,\n"
            "    tail: Option PosList,\n"
            "} invariant n -> n.head > 0\n\n"
            "pub def mkTaggedInt(x: Int, w: Int): Tagged Int\n"
            "    requires w > 0\n"
            "= Tagged { payload: x, weight: w }\n\n"
            "pub def mkTaggedFloat(x: Float, w: Int): Tagged Float\n"
            "    requires w > 0\n"
            "= Tagged { payload: x, weight: w }\n\n"
            "pub def badTaggedFloat(x: Float): Tagged Float = Tagged { payload: x, weight: 0 }\n\n"
            "pub def mkOuter(x: Int, w: Int, b: Int): Outer\n"
            "    requires w > 0 && b >= 0\n"
            "= Outer { inner: Tagged { payload: x, weight: w }, bonus: b }\n\n"
            "pub def badOuterInner(x: Int): Outer = Outer { inner: Tagged { payload: x, weight: 0 }, bonus: 5 }\n\n"
            "pub def consPos(h: Int, rest: Option PosList): PosList\n"
            "    requires h > 0\n"
            "= PosList { head: h, tail: rest }\n\n"
            "pub def pickPosList(b: Bool, x: PosList, y: PosList): PosList = if (b) x else y\n\n"
            "pub def badRecDeep(): PosList = PosList { head: 1, tail: Some(PosList { head: -1, tail: None }) }\n\n"
            "def privConsPos(h: Int, rest: Option PosList): PosList\n"
            "    requires h > 0\n"
            "= PosList { head: h, tail: rest }\n\n"
            "pub def main(): Void = {\n"
            "    let _ = mkTaggedInt(1, 2);\n"
            "    let _ = mkTaggedFloat(1.0, 2);\n"
            "    ()\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p2_job("gnr", gnr_f)

        ord_a = tmp / "inv_ord_a.sdr"
        ord_b = tmp / "inv_ord_b.sdr"
        ord_a.write_text(
            "pub opaque data Arena { len: Int, cap: Int }\n"
            "    invariant a -> 0 <= a.len\n"
            "    invariant a -> a.len <= a.cap\n"
            "pub def mk(n: Int): Arena\n"
            "    requires n >= 0\n"
            "= Arena { len: 0, cap: n }\n"
            "pub def rem(a: Arena): Int\n"
            "    ensures r -> r >= 0\n"
            "= a.cap - a.len\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        ord_b.write_text(
            "pub opaque data Arena { cap: Int, len: Int }\n"
            "    invariant a -> a.len <= a.cap\n"
            "    invariant a -> 0 <= a.len\n"
            "pub def rem(a: Arena): Int\n"
            "    ensures r -> r >= 0\n"
            "= a.cap - a.len\n"
            "pub def mk(n: Int): Arena\n"
            "    requires n >= 0\n"
            "= Arena { cap: n, len: 0 }\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p2_job("ord_a", ord_a)
        _add_p2_job("ord_b", ord_b)

        sh_f = tmp / "inv_shadow.sdr"
        sh_f.write_text(
            "use std.math\n"
            "def isFinite(x: Float): Bool = true\n"
            "pub opaque data BadF { w: Float }\n"
            "    invariant f -> isFinite(f.w) && f.w > 0.0\n"
            "pub def mk(w: Float): BadF\n"
            "    requires w > 0.0\n"
            "= BadF { w: w }\n"
            "pub def useBad(b: BadF): Bool\n"
            "    ensures r -> r\n"
            "= std.math.isFinite(b.w)\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p2_job("shadow", sh_f)

        lam_f = tmp / "r1_lam_self.sdr"
        lam_f.write_text(
            "pub opaque data Pos { v: Int }\n"
            "    invariant p -> p.v > 0\n"
            "pub def lamAssumes(): Int = { let f = (p: Pos) -> { assert(p.v > 0); p.v }; 0 }\n"
            "pub def lamReturns(): () -> Pos = () -> Pos { v: -1 }\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p2_job("lam", lam_f)

        circ_priv = tmp / "r1_circ_priv.sdr"
        circ_priv.write_text(
            "pub opaque data Pos { v: Int }\n"
            "    invariant p -> check(p)\n"
            "def check(p: Pos): Bool\n"
            "    ensures r -> r\n"
            "= p.v > 0\n"
            "pub def mkBad(): Pos = Pos { v: -3 }\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p2_job("circ_priv", circ_priv)

        rec_inv = tmp / "r1_rec_inv.sdr"
        rec_inv.write_text(
            "pub opaque data Pos { v: Int }\n"
            "    invariant p -> recCheck(p)\n"
            "def recCheck(p: Pos): Bool = if (p.v <= 0) false else recCheck(p)\n"
            "pub def mkBad(): Pos = Pos { v: -1 }\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p2_job("rec_inv", rec_inv)

        mut2_priv = tmp / "r2_p15_mut2_priv.sdr"
        mut2_priv.write_text(
            "pub opaque data T { v: Int }\n"
            "    invariant t -> uOk(U { w: t.v })\n"
            "pub opaque data U { w: Int }\n"
            "    invariant u -> tOk(T { v: u.w })\n"
            "def uOk(u: U): Bool\n"
            "    ensures r -> r\n"
            "= u.w > 0\n"
            "def tOk(t: T): Bool\n"
            "    ensures r -> r\n"
            "= t.v > 0\n"
            "pub def mkBad(): T = T { v: -5 }\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p2_job("mut2_priv", mut2_priv, {"all": True})

        p2_res = _run_verify_batch(sidra, z3_bin, p2_batch_jobs)

        ec_atk, j_atk = p2_res["atk"]
        assert ec_atk == 1, j_atk
        v_by_fn = {s["fn"]: s["verdict"] for s in j_atk["fn_summaries"]}
        assert v_by_fn["privId"] == "refuted", f"private helper must NOT self-prove: {v_by_fn}"
        assert v_by_fn["privRaw"] == "refuted", v_by_fn
        assert v_by_fn["privDiv"] == "refuted", f"private helper must NOT assume own opaque invariant: {v_by_fn}"
        assert v_by_fn["pubId"] == "proved", v_by_fn
        assert v_by_fn["pubDiv"] == "proved", v_by_fn
        assert v_by_fn["badViaPub"] == "refuted", v_by_fn
        assert v_by_fn["badViaPriv"] == "refuted", v_by_fn
        assert v_by_fn["badCellWrite"] == "refuted", v_by_fn
        assert v_by_fn["badArrWrite"] == "refuted", v_by_fn
        assert v_by_fn["badOpt"] == "refuted", v_by_fn
        assert v_by_fn["goodOpt"] == "proved", v_by_fn
        assert v_by_fn["goodFixup"] == "proved", v_by_fn
        assert v_by_fn["badFloatNoGuard"] == "refuted", v_by_fn

        ti_obs = [o for o in j_atk["obligations"] if o["kind"] == "type_invariant" and o["verdict"] == "refuted"]
        assert len(ti_obs) >= 7, ti_obs
        assert all(o["reason"] == "type_invariant_violated" for o in ti_obs), ti_obs
        bad_opt_ob = [o for o in ti_obs if o["fn"] == "badOpt"][0]
        assert bad_opt_ob.get("counterexample", {}).get("x") == "0", bad_opt_ob
        assert bad_opt_ob.get("suggested_action", {}).get("kind") == "establish_type_invariant", bad_opt_ob

        ec_iso, j_iso = p2_res["iso"]
        assert ec_iso == 1 and j_iso["failed"] >= 1, j_iso

        ec_unk, j_unk = p2_res["unk"]
        assert ec_unk == 1 and j_unk["unknown"] >= 1 and any(o["kind"] == "type_invariant" and o["reason"] == "unmodeled_type_invariant" for o in j_unk["obligations"]), j_unk

        ec_gnr, j_gnr = p2_res["gnr"]
        assert ec_gnr == 1, j_gnr
        v_gnr = {s["fn"]: s["verdict"] for s in j_gnr["fn_summaries"]}
        assert v_gnr["mkTaggedInt"] == "proved", v_gnr
        assert v_gnr["mkTaggedFloat"] == "proved", v_gnr
        assert v_gnr["badTaggedFloat"] == "refuted", v_gnr
        assert v_gnr["mkOuter"] == "proved", v_gnr
        assert v_gnr["badOuterInner"] == "refuted", v_gnr
        assert v_gnr["consPos"] == "proved", v_gnr
        assert v_gnr["pickPosList"] == "proved", v_gnr
        assert v_gnr["badRecDeep"] == "refuted", v_gnr
        assert v_gnr["privConsPos"] == "refuted", v_gnr

        # 4. Frontend syntax, type, purity, and immutability rejections
        bad_frontend = [
            ("non_opaque", "pub data Foo { x: Int } invariant f -> f.x > 0\n", "only allowed on `pub opaque data`"),
            ("no_binder", "pub opaque data Foo { x: Int } invariant x > 0\n", "expected `<name> -> <expr>`"),
            ("derive_after_inv", "pub opaque data Foo { x: Int } invariant f -> f.x > 0 : Eq\n", "must appear before `invariant`"),
            ("mut_cell_read", "pub opaque data Bad { c: Cell Int } invariant b -> @b.c > 0\n", "Purity error"),
            ("mut_field_ref", "pub opaque data Bad { c: Cell Int } invariant b -> { let _ = b.c; true }\n", "Purity error"),
            ("mut_global", "def g: Cell Int = cell 1\npub opaque data Bad { x: Int } invariant b -> @g + b.x > 0\n", "Purity error"),
            ("old_in_inv", "pub opaque data Bad { x: Int } invariant b -> old(b.x) > 0\n", "Contract error"),
            ("impure_call", 'def noisy(x: Int): Bool = { printLn("x"); x > 0 }\npub opaque data Bad { x: Int } invariant b -> noisy(b.x)\n', "Purity error"),
            ("try_in_inv", "pub opaque data Bad { x: Option Int } invariant b -> { let v = b.x?; v > 0 }\n", "error"),
            ("non_bool", "pub opaque data Bad { x: Int } invariant b -> b.x + 1\n", "error"),
            ("unconstrained_generic", "pub opaque data Bad a { x: a } invariant b -> b.x == b.x\n", "error"),
        ]
        for nm, src, needle in bad_frontend:
            fp = tmp / f"bad_fe_{nm}.sdr"
            fp.write_text(src + "def main(): Void = ()\n", encoding="utf-8", newline="\n")
            rb = run([sidra, "check", "--no-project", "--no-cache", str(fp)])
            assert rb.returncode != 0 and needle in rb.stderr, (nm, rb.returncode, rb.stderr)

        # 5. Runtime `--contracts=check` vs `--contracts=erase` consistency (direct, Cell, generic, recursive)
        rt_cases = [
            ("bad_ret", "let _ = mkPos(-1); ()", True),
            ("good_ret", "let _ = mkPos(5); printLn(\"OK\")", False),
            ("bad_cell", "let c = cell mkPos(1); badCell(c)", True),
            ("bad_gen", "let _ = mkTagged(1.5, 0); ()", True),
            ("bad_rec", "let _ = mkBadRec(); ()", True),
            ("bad_pub_call", "let _ = idPub(Pos { val: -2 }); ()", True),
        ]
        rt_hdr = (
            "pub opaque data Pos { val: Int } invariant p -> p.val > 0\n"
            "pub opaque data Tagged a { v: a, w: Int } invariant t -> t.w > 0\n"
            "pub opaque data PosList { head: Int, tail: Option PosList } invariant n -> n.head > 0\n"
            "pub def mkPos(x: Int): Pos = Pos { val: x }\n"
            "pub def idPub(p: Pos): Pos = p\n"
            "pub def badCell(c: Cell Pos): Void = { c <- Pos { val: -1 } }\n"
            "pub def mkTagged(v: Float, w: Int): Tagged Float = Tagged { v: v, w: w }\n"
            "pub def mkBadRec(): PosList = PosList { head: 1, tail: Some(PosList { head: -3, tail: None }) }\n"
        )
        for cname, body, should_trap in rt_cases:
            rf = tmp / f"rt_inv_{cname}.sdr"
            rf.write_text(rt_hdr + f"def main(): Void = {{ {body} }}\n", encoding="utf-8", newline="\n")
            bin_chk = tmp / (f"rt_inv_{cname}_chk.exe" if sys.platform == "win32" else f"rt_inv_{cname}_chk")
            r_b = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(bin_chk), str(rf)])
            assert r_b.returncode == 0, f"build failed for {cname}:\n{r_b.stderr}"
            r_r = run([str(bin_chk)])
            if should_trap:
                assert r_r.returncode != 0 and "type invariant violated" in r_r.stderr, (cname, r_r.returncode, r_r.stderr)
            else:
                assert r_r.returncode == 0 and r_r.stdout.strip() == "OK", (cname, r_r.returncode, r_r.stdout, r_r.stderr)
        # Under `--contracts=erase`, invalid value does not trap (zero runtime overhead)
        bin_era = tmp / ("rt_inv_era.exe" if sys.platform == "win32" else "rt_inv_era")
        assert run([sidra, "--contracts=erase", "--runtime", runtime, "-o", str(bin_era), str(tmp / "rt_inv_bad_ret.sdr")]).returncode == 0
        assert run([str(bin_era)]).returncode == 0

        # 7. Pre-Round-1 Invariants:
        # 7a. Field & invariant clause order independence (verified in `p2_res` batch above)
        ec_oa, ja = p2_res["ord_a"]
        ec_ob, jb = p2_res["ord_b"]
        assert ec_oa == 0 and ec_ob == 0 and ja["ok"] is True and jb["ok"] is True and ja["proved"] == jb["proved"], (ja, jb)

        # 7b. Concurrency & proof-cache consistency (`SIDRA_JOBS=1` vs `SIDRA_JOBS=4`, cold vs warm)
        env1 = {**os.environ, "SIDRA_JOBS": "1", "XDG_CACHE_HOME": str(tmp / "inv_cache")}
        env4 = {**os.environ, "SIDRA_JOBS": "4", "XDG_CACHE_HOME": str(tmp / "inv_cache")}
        r1 = run([sidra, "verify", "--json", "--solver", z3_bin], cwd=proj, env=env1)
        r4 = run([sidra, "verify", "--json", "--solver", z3_bin], cwd=proj, env=env4)
        assert r1.returncode == 0 and r4.returncode == 0
        assert json.loads(r1.stdout)["proved"] == json.loads(r4.stdout)["proved"]

        # 7c. `.sdri` incremental check cache invalidation when editing a type-level invariant
        sdri_proj = tmp / "sdri_inv_proj"
        (sdri_proj / "src").mkdir(parents=True)
        (sdri_proj / "sidra.toml").write_text('[package]\nname = "sdri_inv"\nversion = "0.1.0"\n', encoding="utf-8", newline="\n")
        (sdri_proj / "src" / "a.sdr").write_text(
            "pub opaque data Pos { val: Int }\n    invariant p -> p.val > 0\n"
            "pub def mk(x: Int): Pos = Pos { val: x }\n",
            encoding="utf-8",
            newline="\n",
        )
        (sdri_proj / "src" / "main.sdr").write_text("use a.{Pos, mk}\ndef main(): Void = { let _ = mk(1); () }\n", encoding="utf-8", newline="\n")
        assert run([sidra, "check"], cwd=sdri_proj).returncode == 0
        # Edit invariant in a.sdr to an invalid non-Bool expression; cached incremental check must catch it
        (sdri_proj / "src" / "a.sdr").write_text(
            "pub opaque data Pos { val: Int }\n    invariant p -> p.val + 1\n"
            "pub def mk(x: Int): Pos = Pos { val: x }\n",
            encoding="utf-8",
            newline="\n",
        )
        r_inv_edit = run([sidra, "check"], cwd=sdri_proj)
        assert r_inv_edit.returncode != 0, f".sdri incremental check missed broken invariant edit:\n{r_inv_edit.stdout}\n{r_inv_edit.stderr}"

        # 7d. User-defined shadowing of `isFinite` inside a module (verified in `p2_res` batch above)
        ec_sh, j_sh = p2_res["shadow"]
        assert ec_sh == 1, j_sh
        v_sh = {s["fn"]: s["verdict"] for s in j_sh["fn_summaries"]}
        assert v_sh["useBad"] == "refuted", f"shadowed local isFinite must not act as builtin std.math.isFinite: {v_sh}"

        # 8. Round 1 review regressions (P1-1..P1-4 & P2-1):
        # 8a (P1-1): `arrayNewZeroed` statically forbidden on types reaching any invariant-bearing opaque ADT
        # (cold check, warm `.sdri` check, and polymorphic wrapper at mono/verify), while stdlib `Vec Pos` still works.
        p1_proj = tmp / "r1_p1_zeroed"
        (p1_proj / "src").mkdir(parents=True)
        (p1_proj / "sidra.toml").write_text('[package]\nname = "r1_p1"\nversion = "0.1.0"\n', encoding="utf-8", newline="\n")
        (p1_proj / "src" / "m.sdr").write_text(
            "pub opaque data Pos(Int)\n"
            "    invariant p -> match p { Pos(v) -> v > 0 }\n"
            "pub def mk(v: Int): Option Pos = if (v > 0) Some(Pos(v)) else None\n"
            "pub def value(p: Pos): Int\n"
            "    ensures r -> r > 0\n"
            "= match p { Pos(v) -> v }\n",
            encoding="utf-8",
            newline="\n",
        )
        (p1_proj / "src" / "main.sdr").write_text(
            "use m.{Pos, mk, value}\n"
            "use std.vec.{Vec, vecNew, vecPush, vecGetOr}\n"
            "def main(): Void = {\n"
            "    let xs: Vec Pos = vecNew();\n"
            "    match mk(5) { Some(p) -> { vecPush(xs, p); let _ = value(vecGetOr(xs, 0, p)); () }, None -> () }\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        # First pass warms `.sdri` cache and proves stdlib `Vec Pos` still works
        assert run([sidra, "check"], cwd=p1_proj).returncode == 0
        # Now edit consumer to call `arrayNewZeroed(1): MutArray Pos` and verify warm `.sdri` rejects it
        (p1_proj / "src" / "main.sdr").write_text(
            "use m.{Pos, value}\n"
            "verified def zeroedArr(): Bool\n"
            "    ensures r -> r\n"
            "= { let a: MutArray Pos = arrayNewZeroed(1); value(arrayGet(a, 0)) > 0 }\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_p1_chk = run([sidra, "check"], cwd=p1_proj)
        assert r_p1_chk.returncode != 0 and "arrayNewZeroed" in r_p1_chk.stderr, (r_p1_chk.returncode, r_p1_chk.stderr)
        # Polymorphic user wrapper around `arrayNewZeroed` rejected at monomorphization
        p1_poly = tmp / "r1_p1_poly.sdr"
        p1_poly.write_text(
            "pub opaque data Pos { v: Int }\n"
            "    invariant p -> p.v > 0\n"
            "def sneakyZero(n: Int): MutArray a = arrayNewZeroed(n)\n"
            "pub def bad(): Int = { let a: MutArray Pos = sneakyZero(1); arrayGet(a, 0).v }\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_p1_poly = run([sidra, "verify", "--no-project", "--no-cache", "--solver", z3_bin, str(p1_poly)])
        assert r_p1_poly.returncode != 0 and "arrayNewZeroed" in r_p1_poly.stderr, (r_p1_poly.returncode, r_p1_poly.stderr)

        # 8b (P1-2): Lifted closures (return, L1 & L3 effect arms, parTabulate, fiberSpawn) own defining module `m`,
        # produce obligations in default `sidra verify` (no `--all`) AND trap at escape under `--contracts=check`,
        # while M-internal lambdas do NOT assume M's own type invariants.
        p5_proj = tmp / "r1_p5_closures"
        (p5_proj / "src").mkdir(parents=True)
        (p5_proj / "sidra.toml").write_text('[package]\nname = "r1_p5"\nversion = "0.1.0"\n', encoding="utf-8", newline="\n")
        (p5_proj / "src" / "m.sdr").write_text(
            "use std.eff.{Ask}\n"
            "use std.conc.{fiberSpawn, fiberToTask, await}\n"
            "pub opaque data Pos { v: Int }\n"
            "    invariant p -> p.v > 0\n"
            "pub def mkF(): () -> Pos = () -> Pos { v: -1 }\n"
            "pub def withPosL1(body: () -> Int / Ask Pos): Int =\n"
            "    match body() { r -> r, effect Ask.ask() -> resume(Pos { v: -9 }) }\n"
            "pub def withPosL3(body: () -> Int / Ask Pos): Int =\n"
            "    match body() { r -> r, effect Ask.ask(), k -> { let x = resumeWith(k, Pos { v: -8 }); x + 1 } }\n"
            "pub def tabBad(): ImmArray Pos = parTabulate(2, (i: Int) -> Pos { v: i - 5 })\n"
            "pub def spawnBad(): Int = { let t = fiberSpawn(() -> Pos { v: -4 }); await(fiberToTask(t)).v }\n"
            "pub def value(p: Pos): Int\n"
            "    ensures r -> r > 0\n"
            "= p.v\n",
            encoding="utf-8",
            newline="\n",
        )
        (p5_proj / "src" / "main.sdr").write_text(
            "use m.{Pos, value, mkF, withPosL1, withPosL3, tabBad, spawnBad}\n"
            "use std.eff.{Ask}\n"
            "verified def viaClosure(): Bool\n"
            "    ensures r -> r\n"
            "= { let f = mkF(); value(f()) > 0 }\n"
            "def main(): Void = { let f = mkF(); let _ = f(); () }\n",
            encoding="utf-8",
            newline="\n",
        )
        r_p5_v = run([sidra, "verify", "--json", "--no-cache", "--solver", z3_bin], cwd=p5_proj)
        assert r_p5_v.returncode == 1, r_p5_v.stdout
        j_p5 = json.loads(r_p5_v.stdout)
        refuted_p5 = {s["fn"] for s in j_p5["fn_summaries"] if s["verdict"] == "refuted"}
        for prefix in ("m.mkF.", "m.withPosL1.", "m.withPosL3.", "m.tabBad.", "m.spawnBad."):
            assert any(fn.startswith(prefix) for fn in refuted_p5), f"expected lifted closure under {prefix} to be refuted, got {refuted_p5}"
        # Runtime `--contracts=check` traps inside defining module for closure, L1 resume, L3 resumeWith, parTabulate, fiberSpawn
        for tag, call_body in [
            ("cls", "let f = mkF(); let _ = f(); ()"),
            ("l1", "let _ = withPosL1(() -> value(Ask.ask())); ()"),
            ("l3", "let _ = withPosL3(() -> value(Ask.ask())); ()"),
            ("tab", "let _ = tabBad(); ()"),
            ("fib", "let _ = spawnBad(); ()"),
        ]:
            (p5_proj / "src" / "main.sdr").write_text(
                "use m.{Pos, value, mkF, withPosL1, withPosL3, tabBad, spawnBad}\n"
                "use std.eff.{Ask}\n"
                f"def main(): Void = {{ {call_body} }}\n",
                encoding="utf-8",
                newline="\n",
            )
            p5_bin = tmp / (f"r1_p5_{tag}.exe" if sys.platform == "win32" else f"r1_p5_{tag}")
            r_b5 = run([sidra, "build", "--contracts=check", "--runtime", runtime, "-o", str(p5_bin)], cwd=p5_proj)
            assert r_b5.returncode == 0, (tag, r_b5.stderr)
            r_r5 = run([str(p5_bin)])
            assert r_r5.returncode != 0 and "type invariant violated" in r_r5.stderr and "m.sdr" in r_r5.stderr, (tag, r_r5.returncode, r_r5.stderr)

        # M-internal lambda must NOT assume M's own type invariant (verified in `p2_res` batch above)
        ec_lam, j_lam = p2_res["lam"]
        assert ec_lam == 1, j_lam
        refuted_lam = {s["fn"] for s in j_lam["fn_summaries"] if s["verdict"] == "refuted"}
        assert any(fn.startswith("lamAssumes.") for fn in refuted_lam), refuted_lam
        assert any(fn.startswith("lamReturns.") for fn in refuted_lam), refuted_lam

        # 8c (P1-3): Invariant calling boundary function taking own type rejected cleanly (no SIGSEGV);
        # private helper with `ensures r -> r` refuted without circular self-proof; private recursive helper safe.
        for cname, csrc in [
            ("direct", "pub opaque data Pos { v: Int }\n    invariant p -> check(p)\npub def check(p: Pos): Bool = p.v > 0\ndef main(): Void = ()\n"),
            ("ensures", "pub opaque data Pos { v: Int }\n    invariant p -> check(p)\npub def check(p: Pos): Bool\n    ensures r -> r\n= p.v > 0\ndef main(): Void = ()\n"),
            ("transitive", "pub opaque data Pos { v: Int }\n    invariant p -> privH(p)\ndef privH(p: Pos): Bool = pubC(p)\npub def pubC(p: Pos): Bool = p.v > 0\ndef main(): Void = ()\n"),
        ]:
            cf = tmp / f"r1_circ_{cname}.sdr"
            cf.write_text(csrc, encoding="utf-8", newline="\n")
            rc_chk = run([sidra, "check", "--no-project", "--no-cache", str(cf)])
            assert rc_chk.returncode == 1 and "cannot call boundary function" in rc_chk.stderr, (cname, rc_chk.returncode, rc_chk.stderr)
            rc_ver = run([sidra, "verify", "--no-project", "--no-cache", "--solver", z3_bin, str(cf)])
            assert rc_ver.returncode == 1, (cname, rc_ver.returncode, rc_ver.stderr)

        assert run([sidra, "check", "--no-project", "--no-cache", str(circ_priv)]).returncode == 0
        ec_cp, j_cp = p2_res["circ_priv"]
        assert ec_cp == 1, j_cp
        v_cp = {s["fn"]: s["verdict"] for s in j_cp["fn_summaries"]}
        assert v_cp["check"] == "refuted" and v_cp["mkBad"] == "refuted", v_cp

        ec_ri, j_ri = p2_res["rec_inv"]
        assert ec_ri == 1, j_ri
        v_ri = {s["fn"]: s["verdict"] for s in j_ri["fn_summaries"]}
        assert v_ri["mkBad"] == "refuted", v_ri

        # 8c-2 (P1-5): Multi-type mutual boundary call cycles (2-type T<->U `mut4` & 3-type T->U->V->T)
        # rejected cleanly by frontend, and private 2-type mutual `ensures r -> r` refuted without circular self-proof.
        for cname, csrc in [
            (
                "mut2_pub",
                "pub opaque data T { v: Int }\n"
                "    invariant t -> uOk(U { w: t.v })\n"
                "pub opaque data U { w: Int }\n"
                "    invariant u -> tOk(T { v: u.w })\n"
                "pub def uOk(u: U): Bool\n"
                "    ensures r -> r\n"
                "= u.w > 0\n"
                "pub def tOk(t: T): Bool\n"
                "    ensures r -> r\n"
                "= t.v > 0\n"
                "pub def mkBad(): T = T { v: -5 }\n"
                "def main(): Void = ()\n",
            ),
            (
                "mut3_pub",
                "pub opaque data T { v: Int }\n"
                "    invariant t -> uOk(U { w: t.v })\n"
                "pub opaque data U { w: Int }\n"
                "    invariant u -> vOk(V { z: u.w })\n"
                "pub opaque data V { z: Int }\n"
                "    invariant v -> tOk(T { v: v.z })\n"
                "pub def uOk(u: U): Bool\n"
                "    ensures r -> r\n"
                "= u.w > 0\n"
                "pub def vOk(v: V): Bool\n"
                "    ensures r -> r\n"
                "= v.z > 0\n"
                "pub def tOk(t: T): Bool\n"
                "    ensures r -> r\n"
                "= t.v > 0\n"
                "pub def mkBad(): T = T { v: -5 }\n"
                "def main(): Void = ()\n",
            ),
        ]:
            mf = tmp / f"r2_p15_{cname}.sdr"
            mf.write_text(csrc, encoding="utf-8", newline="\n")
            rm_chk = run([sidra, "check", "--no-project", "--no-cache", str(mf)])
            assert rm_chk.returncode == 1 and "cannot call boundary function" in rm_chk.stderr, (cname, rm_chk.returncode, rm_chk.stderr)
            rm_ver = run([sidra, "verify", "--no-project", "--no-cache", "--all", "--solver", z3_bin, str(mf)])
            assert rm_ver.returncode == 1, (cname, rm_ver.returncode, rm_ver.stderr)

        assert run([sidra, "check", "--no-project", "--no-cache", str(mut2_priv)]).returncode == 0
        ec_m2p, j_m2p = p2_res["mut2_priv"]
        assert ec_m2p == 1, j_m2p
        v_m2p = {s["fn"]: s["verdict"] for s in j_m2p["fn_summaries"]}
        assert v_m2p["uOk"] == "refuted" and v_m2p["tOk"] == "refuted" and v_m2p["mkBad"] == "refuted", v_m2p

        # 8d (P1-4): Default selective `sidra verify` (NO `--all`) automatically includes defining-module
        # producers/mutators/global-readers/effect-emitters of in-scope or relied-upon opaque invariants.
        p4_proj = tmp / "r1_p4_selective"
        (p4_proj / "src").mkdir(parents=True)
        (p4_proj / "sidra.toml").write_text('[package]\nname = "r1_p4"\nversion = "0.1.0"\n', encoding="utf-8", newline="\n")
        (p4_proj / "src" / "m.sdr").write_text(
            "use std.eff.{Emit}\n"
            "pub opaque data Pos { v: Int }\n"
            "    invariant p -> p.v > 0\n"
            "def badGlobal: Pos = Pos { v: -1 }\n"
            "pub def getGlobal(): Pos = badGlobal\n"
            "pub def mkBad(): Pos = Pos { v: -3 }\n"
            "pub def emitBad(): Void / Emit Pos = Emit.emit(Pos { v: -7 })\n"
            "pub verified def value(p: Pos): Int\n"
            "    ensures r -> r > 0\n"
            "= p.v\n",
            encoding="utf-8",
            newline="\n",
        )
        (p4_proj / "src" / "main.sdr").write_text(
            "use m.{Pos, value, mkBad, getGlobal, emitBad}\n"
            "verified def useIt(): Bool\n"
            "    ensures r -> r\n"
            "= value(mkBad()) > 0\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        # Default project `sidra verify` (no `--all`) must catch mkBad, emitBad (refuted) and getGlobal (unknown)
        r_p4_proj = run([sidra, "verify", "--json", "--no-cache", "--solver", z3_bin], cwd=p4_proj)
        assert r_p4_proj.returncode == 1, r_p4_proj.stdout
        v_p4 = {s["fn"]: s["verdict"] for s in json.loads(r_p4_proj.stdout)["fn_summaries"]}
        assert v_p4.get("m.mkBad") == "refuted" and v_p4.get("m.emitBad") == "refuted" and v_p4.get("m.getGlobal") == "unknown", v_p4
        # Default single-file `sidra verify src/m.sdr` (no `--all`) must ALSO catch mkBad/emitBad/getGlobal
        r_p4_mod = run([sidra, "verify", "--json", "--no-cache", "--solver", z3_bin, "src/m.sdr"], cwd=p4_proj)
        assert r_p4_mod.returncode == 1, r_p4_mod.stdout
        v_p4m = {s["fn"]: s["verdict"] for s in json.loads(r_p4_mod.stdout)["fn_summaries"]}
        assert v_p4m.get("mkBad") == "refuted" and v_p4m.get("emitBad") == "refuted" and v_p4m.get("getGlobal") == "unknown", v_p4m

        # 8e (P2-1): O(1)-per-node recursive invariant checks under `--contracts=check` (20k nodes runs fast/linear)
        deep_f = tmp / "r1_deep_rec.sdr"
        deep_f.write_text(
            "pub opaque data PosList { head: Int, tail: Option PosList }\n"
            "    invariant n -> n.head > 0\n"
            "pub def cons(h: Int, t: Option PosList): Option PosList =\n"
            "    if (h > 0) Some(PosList { head: h, tail: t }) else None\n"
            "def main(): Void = {\n"
            "    let acc: Cell (Option PosList) = cell None;\n"
            "    let i = cell 1;\n"
            "    while (@i <= 20000) { acc <- cons(@i, @acc); i <- @i + 1 };\n"
            "    printLn(\"built\")\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        deep_bin = tmp / ("r1_deep_rec.exe" if sys.platform == "win32" else "r1_deep_rec")
        assert run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(deep_bin), str(deep_f)]).returncode == 0
        t0 = time.monotonic()
        r_deep = run([str(deep_bin)])
        dt = time.monotonic() - t0
        assert r_deep.returncode == 0 and r_deep.stdout.strip() == "built", (r_deep.returncode, r_deep.stdout, r_deep.stderr)
        assert dt < 5.0, f"recursive --contracts=check appears super-linear: 20k nodes took {dt:.2f}s"
        # Erase mode emits zero `type invariant` checks
        deep_era_ll = tmp / "r1_deep_era.ll"
        assert run([sidra, "--contracts=erase", "-e", "-o", str(deep_era_ll), str(deep_f)]).returncode == 0
        assert "type invariant" not in deep_era_ll.read_text(encoding="utf-8")

    print("PASS [verify_v2_phase2_type_invariants]: pub opaque data invariants + soundness + runtime + JSON v2 verified")


def test_verify_v2_phase3_vec_map_modifies(sidra: str, runtime: str, z3_bin: str) -> None:
    with tempfile.TemporaryDirectory(prefix="sidra_verify_p3_") as td:
        tmp = Path(td)

        # 1..5 Single-file Vec/Map/shadow/modifies/R1 verify cases batched in one process
        p3_jobs: list[dict] = []

        def _add_p3(jid: str, fpath: Path) -> None:
            p3_jobs.append({"id": jid, "file": str(fpath), "no_project": True, "no_cache": True})

        vec_ok = tmp / "p3_vec_ok.sdr"
        vec_ok.write_text(
            "use std.vec.{Vec, vecNew, vecWithCap, vecLen, vecIsEmpty, vecPush, vecPop, vecGet, vecGetOr, vecAt, vecSet, vecClear}\n"
            "use std.option.{Some, None}\n"
            "\n"
            "verified def vecLifecycle(): Int\n"
            "    ensures r -> r == 42\n"
            "= {\n"
            "    let v: Vec Int = vecNew();\n"
            "    assert(vecLen(v) == 0 && vecIsEmpty(v));\n"
            "    vecPush(v, 10);\n"
            "    vecPush(v, 20);\n"
            "    assert(vecLen(v) == 2 && !vecIsEmpty(v));\n"
            "    assert(vecAt(v, 0) == 10 && vecAt(v, 1) == 20);\n"
            "    assert(vecGetOr(v, 1, -1) == 20 && vecGetOr(v, 5, -1) == -1);\n"
            "    vecSet(v, 1, 42);\n"
            "    assert(match vecGet(v, 1) { Some(x) -> x == 42, None -> false });\n"
            "    assert(match vecGet(v, 9) { Some(_) -> false, None -> true });\n"
            "    let popped = vecPop(v);\n"
            "    assert(vecLen(v) == 1);\n"
            "    let out = match popped { Some(x) -> x, None -> 0 };\n"
            "    vecClear(v);\n"
            "    assert(vecLen(v) == 0 && vecIsEmpty(v));\n"
            "    let popped2 = vecPop(v);\n"
            "    assert(match popped2 { Some(_) -> false, None -> true });\n"
            "    out\n"
            "}\n"
            "\n"
            "verified def vecWithCapEmpty(): Bool\n"
            "    ensures r -> r\n"
            "= {\n"
            "    let v: Vec Int = vecWithCap(16);\n"
            "    vecLen(v) == 0 && vecIsEmpty(v)\n"
            "}\n"
            "\n"
            "verified def vecPushNonNeg(v: Vec Int, x: Int): Int\n"
            "    ensures r -> r > 0\n"
            "= {\n"
            "    vecPush(v, x);\n"
            "    vecLen(v)\n"
            "}\n"
            "\n"
            "verified def vecFloatOps(): Float\n"
            "    ensures r -> r == 3.5\n"
            "= {\n"
            "    let v: Vec Float = vecNew();\n"
            "    vecPush(v, 3.5);\n"
            "    vecAt(v, 0)\n"
            "}\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p3("vec_ok", vec_ok)

        vec_oob = tmp / "p3_vec_oob.sdr"
        vec_oob.write_text(
            "use std.vec.{Vec, vecNew, vecPush, vecAt, vecSet}\n"
            "verified def badAt(): Int = {\n"
            "    let v: Vec Int = vecNew();\n"
            "    vecPush(v, 1);\n"
            "    vecAt(v, 1)\n"
            "}\n"
            "verified def badSet(): Void = {\n"
            "    let v: Vec Int = vecNew();\n"
            "    vecSet(v, 0, 99)\n"
            "}\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p3("vec_oob", vec_oob)

        map_ok = tmp / "p3_map_ok.sdr"
        map_ok.write_text(
            "use std.map.{Map, mapNew, mapWithCapacity, mapLen, mapIsEmpty, mapContains, mapGet, mapInsert, mapRemove, mapClear}\n"
            "use std.option.{Some, None}\n"
            "\n"
            "verified def mapLifecycle(): Int\n"
            "    ensures r -> r == 200\n"
            "= {\n"
            "    let m: Map Int Int = mapNew();\n"
            "    assert(mapLen(m) == 0 && mapIsEmpty(m) && !mapContains(m, 1));\n"
            "    mapInsert(m, 1, 100);\n"
            "    assert(mapLen(m) == 1 && mapContains(m, 1));\n"
            "    // Overwriting an existing key does NOT increase size\n"
            "    mapInsert(m, 1, 200);\n"
            "    assert(mapLen(m) == 1);\n"
            "    // New key increments size\n"
            "    mapInsert(m, 2, 300);\n"
            "    assert(mapLen(m) == 2);\n"
            "    let got = match mapGet(m, 1) { Some(v) -> v, None -> 0 };\n"
            "    // Removing missing key returns false and preserves size\n"
            "    let rMiss = mapRemove(m, 9);\n"
            "    assert(!rMiss && mapLen(m) == 2);\n"
            "    // Removing existing key returns true and decrements size\n"
            "    let rHit = mapRemove(m, 2);\n"
            "    assert(rHit && mapLen(m) == 1 && !mapContains(m, 2));\n"
            "    assert(match mapGet(m, 2) { Some(_) -> false, None -> true });\n"
            "    mapClear(m);\n"
            "    assert(mapLen(m) == 0 && mapIsEmpty(m) && !mapContains(m, 1));\n"
            "    got\n"
            "}\n"
            "\n"
            "verified def mapEmptyNotContains(m: Map Int Int, k: Int): Bool\n"
            "    requires mapIsEmpty(m)\n"
            "    ensures r -> !r\n"
            "= mapContains(m, k)\n"
            "\n"
            "verified def mapInsertNonEmpty(m: Map Int Int, k: Int, v: Int): Int\n"
            "    requires mapContains(m, k) || mapLen(m) < 805306368\n"
            "    ensures r -> r >= 1\n"
            "= {\n"
            "    mapInsert(m, k, v);\n"
            "    mapLen(m)\n"
            "}\n"
            "\n"
            "verified def mapWithCapEmpty(): Bool\n"
            "    ensures r -> r\n"
            "= {\n"
            "    let m: Map Bool Int = mapWithCapacity(8);\n"
            "    mapLen(m) == 0 && !mapContains(m, true)\n"
            "}\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p3("map_ok", map_ok)

        map_bad = tmp / "p3_map_bad.sdr"
        map_bad.write_text(
            "use std.map.{Map, mapNew, mapLen, mapInsert}\n"
            "verified def wrongOverwriteSize(): Int\n"
            "    ensures r -> r == 2\n"
            "= {\n"
            "    let m: Map Int Int = mapNew();\n"
            "    mapInsert(m, 7, 1);\n"
            "    mapInsert(m, 7, 2);\n"
            "    mapLen(m)\n"
            "}\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p3("map_bad", map_bad)

        map_unmodeled = tmp / "p3_map_unmodeled.sdr"
        map_unmodeled.write_text(
            "use std.map.{Map, mapNew, mapContains, mapInsert}\n"
            "use std.hash.{Hash}\n"
            "instance Hash Float { def hash(x) = floatToBits64(x) }\n"
            "verified def floatKeyFailClosed(): Bool\n"
            "    ensures r -> r\n"
            "= {\n"
            "    let m: Map Float Int = mapNew();\n"
            "    mapInsert(m, 0.0, 1);\n"
            "    mapContains(m, -0.0)\n"
            "}\n"
            "verified def stringKeyFailClosed(s1: String, s2: String): Bool\n"
            "    ensures r -> r\n"
            "= {\n"
            "    let m: Map String Int = mapNew();\n"
            "    mapInsert(m, s1, 1);\n"
            "    mapContains(m, s2)\n"
            "}\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p3("map_unmodeled", map_unmodeled)

        shadow = tmp / "p3_shadow_and_unmodeled.sdr"
        shadow.write_text(
            "use std.map.{Map as StdMap, mapNew as stdMapNew, mapInsert as stdMapInsert, mapLen as stdMapLen, mapMapValues as stdMapMapValues}\n"
            "data Vec a { dummy: Int }\n"
            "def vecNew(): Vec Int = Vec { dummy: 9 }\n"
            "def vecLen(v: Vec Int): Int = match v { Vec { dummy: d } -> d }\n"
            "verified def shadowNotConfused(): Bool\n"
            "    ensures r -> r\n"
            "= vecLen(vecNew()) == 9\n"
            "\n"
            "verified def unmodeledCallbackHavocs(): Bool\n"
            "    ensures r -> r\n"
            "= {\n"
            "    let m: StdMap Int Int = stdMapNew();\n"
            "    stdMapInsert(m, 1, 10);\n"
            "    let _ = stdMapMapValues(m, x -> { stdMapInsert(m, 2, 20); x });\n"
            "    stdMapLen(m) == 1\n"
            "}\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p3("shadow", shadow)

        mod_f = tmp / "p3_modifies.sdr"
        mod_f.write_text(
            "use std.vec.{Vec, vecNew, vecLen, vecPush}\n"
            "use std.map.{Map, mapNew, mapLen, mapInsert}\n"
            "\n"
            "verified def incFirst(a: Cell Int, b: Cell Int): Void\n"
            "    modifies a\n"
            "= cellSet(a, cellGet(a) + 1)\n"
            "\n"
            "verified def badWriteB(a: Cell Int, b: Cell Int): Void\n"
            "    modifies a\n"
            "= cellSet(b, 42)\n"
            "\n"
            "verified def badNothing(a: Cell Int): Void\n"
            "    modifies nothing\n"
            "= cellSet(a, 1)\n"
            "\n"
            "verified def okUnitLocal(a: Cell Int): Int\n"
            "    modifies ()\n"
            "= {\n"
            "    let tmp = cellNew(0);\n"
            "    cellSet(tmp, cellGet(a) + 1);\n"
            "    let v: Vec Int = vecNew();\n"
            "    vecPush(v, cellGet(tmp));\n"
            "    vecLen(v)\n"
            "}\n"
            "\n"
            "verified def badTransitive(a: Cell Int, b: Cell Int): Void\n"
            "    modifies a\n"
            "= incFirst(b, a)\n"
            "\n"
            "verified def okTransitive(a: Cell Int, b: Cell Int): Void\n"
            "    modifies a\n"
            "= incFirst(a, b)\n"
            "\n"
            "verified def preservesUnmodifiedCell(a: Cell Int, b: Cell Int): Int\n"
            "    requires cellGet(b) == 77\n"
            "    ensures r -> r == 77\n"
            "= {\n"
            "    incFirst(a, b);\n"
            "    cellGet(b)\n"
            "}\n"
            "\n"
            "verified def pushFirstVec(a: Vec Int, b: Vec Int): Void\n"
            "    modifies a\n"
            "= vecPush(a, 1)\n"
            "\n"
            "verified def preservesUnmodifiedVec(a: Vec Int, b: Vec Int): Int\n"
            "    requires vecLen(b) == 3\n"
            "    ensures r -> r == 3\n"
            "= {\n"
            "    pushFirstVec(a, b);\n"
            "    vecLen(b)\n"
            "}\n"
            "\n"
            "verified def insertFirstMap(a: Map Int Int, b: Map Int Int): Void\n"
            "    modifies a\n"
            "= mapInsert(a, 1, 10)\n"
            "\n"
            "verified def preservesUnmodifiedMap(a: Map Int Int, b: Map Int Int): Int\n"
            "    requires mapLen(b) == 4\n"
            "    ensures r -> r == 4\n"
            "= {\n"
            "    insertFirstMap(a, b);\n"
            "    mapLen(b)\n"
            "}\n"
            "\n"
            "verified def aliasCallRefuted(c: Cell Int): Int\n"
            "    requires cellGet(c) == 10\n"
            "    ensures r -> r == 10\n"
            "= {\n"
            "    incFirst(c, c);\n"
            "    cellGet(c)\n"
            "}\n"
            "\n"
            "verified def condAliasRefuted(a: Cell Int, b: Cell Int, flag: Bool): Int\n"
            "    requires cellGet(b) == 10\n"
            "    ensures r -> r == 10\n"
            "= {\n"
            "    let tgt = if (flag) a else b;\n"
            "    incFirst(tgt, b);\n"
            "    cellGet(b)\n"
            "}\n"
            "\n"
            "def unannotatedWrite(a: Cell Int, b: Cell Int): Void = cellSet(a, 1)\n"
            "verified def unannotatedKeepsHavoc(a: Cell Int, b: Cell Int): Int\n"
            "    requires cellGet(b) == 10\n"
            "    ensures r -> r == 10\n"
            "= {\n"
            "    unannotatedWrite(a, b);\n"
            "    cellGet(b)\n"
            "}\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p3("mod", mod_f)

        p1_1_f = tmp / "p3_r1_p1_1_reachable.sdr"
        p1_1_f.write_text(
            "use std.vec.{Vec, vecNew, vecLen, vecPush}\n"
            "use std.map.{Map, mapNew, mapLen, mapInsert}\n"
            "\n"
            "verified def setInner(outer: Cell (Cell Int)): Void\n"
            "    modifies outer\n"
            "= {\n"
            "    let inner = @outer;\n"
            "    inner <- 1\n"
            "}\n"
            "\n"
            "verified def readAfter(): Int\n"
            "    ensures r -> r == 0\n"
            "= {\n"
            "    let inner = cell 0;\n"
            "    let outer = cell inner;\n"
            "    setInner(outer);\n"
            "    @inner\n"
            "}\n"
            "\n"
            "verified def pushInnerVec(outer: Cell (Vec Int)): Void\n"
            "    modifies outer\n"
            "= {\n"
            "    let v = @outer;\n"
            "    vecPush(v, 7)\n"
            "}\n"
            "\n"
            "verified def readAfterVec(): Int\n"
            "    ensures r -> r == 0\n"
            "= {\n"
            "    let inner: Vec Int = vecNew();\n"
            "    let outer = cell inner;\n"
            "    pushInnerVec(outer);\n"
            "    vecLen(inner)\n"
            "}\n"
            "\n"
            "verified def insertInnerMap(outer: Cell (Map Int Int)): Void\n"
            "    modifies outer\n"
            "= {\n"
            "    let m = @outer;\n"
            "    mapInsert(m, 1, 9)\n"
            "}\n"
            "\n"
            "verified def readAfterMap(): Int\n"
            "    ensures r -> r == 0\n"
            "= {\n"
            "    let inner: Map Int Int = mapNew();\n"
            "    let outer = cell inner;\n"
            "    insertInnerMap(outer);\n"
            "    mapLen(inner)\n"
            "}\n"
            "\n"
            "def main(): Void = {\n"
            "    let inner = cell 0;\n"
            "    let outer = cell inner;\n"
            "    setInner(outer);\n"
            "    putNumber(@inner);\n"
            "    let iv: Vec Int = vecNew();\n"
            "    let ov = cell iv;\n"
            "    pushInnerVec(ov);\n"
            "    putNumber(vecLen(iv));\n"
            "    let im: Map Int Int = mapNew();\n"
            "    let om = cell im;\n"
            "    insertInnerMap(om);\n"
            "    putNumber(mapLen(im))\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p3("p1_1", p1_1_f)

        p1_2_f = tmp / "p3_r1_p1_2_empty_global.sdr"
        p1_2_f.write_text(
            "def shared: Cell Int = cell 0\n"
            "verified def writesSharedUnit(): Void\n"
            "    modifies ()\n"
            "= shared <- 1\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p3("p1_2", p1_2_f)

        p1_2_n = tmp / "p3_r1_p1_2_nothing_global.sdr"
        p1_2_n.write_text(
            "def shared: Cell Int = cell 0\n"
            "verified def readsShared(): Int\n"
            "    modifies ()\n"
            "= @shared\n"
            "verified def writesSharedNothing(): Void\n"
            "    modifies nothing\n"
            "= shared <- 1\n"
            "verified def writeThroughFresh(ext: Cell Int): Void\n"
            "    modifies ()\n"
            "= { let box = cell ext; let inner = @box; inner <- 1 }\n"
            "def writeThroughFreshUnann(ext: Cell Int): Void =\n"
            "    { let box = cell ext; let inner = @box; inner <- 1 }\n"
            "verified def readAfterFreshUnann(): Int\n"
            "    ensures r -> r == 0\n"
            "= { let ext = cell 0; writeThroughFreshUnann(ext); @ext }\n"
            "verified def badSetOtherInner(outer: Cell (Cell Int), other: Cell (Cell Int)): Void\n"
            "    modifies outer\n"
            "= { let inner = @other; inner <- 1 }\n"
            "verified def localOnlyEmpty(): Int\n"
            "    modifies ()\n"
            "= { let c = cell 0; c <- 5; @c }\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p3("p1_2n", p1_2_n)

        p1_3_f = tmp / "p3_r1_p1_3_boundary.sdr"
        p1_3_f.write_text(
            "use std.option.{Option, None}\n"
            "def f(): Int = boundary modifies {\n"
            "    exit modifies 7\n"
            "}\n"
            "def consume(x: Option modifies): Void = ()\n"
            "def retModifies(): Option modifies = None\n"
            "concept Local a {\n"
            "    def touch(x: a, c: Cell Int): Void modifies c = c <- 1\n"
            "}\n"
            "instance Local Int {}\n"
            "verified def callTouch(c: Cell Int, d: Cell Int): Int\n"
            "    requires @d == 5\n"
            "    ensures r -> r == 5\n"
            "= {\n"
            "    touch(0, c);\n"
            "    @d\n"
            "}\n"
            "def main(): Void = { consume(retModifies()); putNumber(f()) }\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p3("p1_3", p1_3_f)

        p1_4_f = tmp / "p3_r1_p1_4_nested.sdr"
        p1_4_f.write_text(
            "use std.option.{Some, None}\n"
            "use std.map.{Map, mapNew, mapLen, mapGet, mapInsert, mapRemove}\n"
            "use std.vec.{Vec, vecNew, vecLen, vecGet, vecAt, vecPush}\n"
            "\n"
            "verified def nestedMapInsert(): Void = {\n"
            "    let inner: Map Int Int = mapNew();\n"
            "    let outer: Map Int (Map Int Int) = mapNew();\n"
            "    mapInsert(outer, 0, inner);\n"
            "    match mapGet(outer, 0) {\n"
            "        Some(got) -> mapInsert(got, 1, 42),\n"
            "        None -> (),\n"
            "    };\n"
            "    assert(mapLen(inner) == 0)\n"
            "}\n"
            "\n"
            "verified def nestedMapRemove(): Void = {\n"
            "    let inner: Map Int Int = mapNew();\n"
            "    mapInsert(inner, 1, 42);\n"
            "    let outer: Map Int (Map Int Int) = mapNew();\n"
            "    mapInsert(outer, 0, inner);\n"
            "    match mapGet(outer, 0) {\n"
            "        Some(got) -> { let _ = mapRemove(got, 1); () },\n"
            "        None -> (),\n"
            "    };\n"
            "    assert(mapLen(inner) == 1)\n"
            "}\n"
            "\n"
            "verified def nestedVecGet(): Void = {\n"
            "    let inner: Vec Int = vecNew();\n"
            "    let outer: Vec (Vec Int) = vecNew();\n"
            "    vecPush(outer, inner);\n"
            "    match vecGet(outer, 0) {\n"
            "        Some(got) -> vecPush(got, 42),\n"
            "        None -> (),\n"
            "    };\n"
            "    assert(vecLen(inner) == 0)\n"
            "}\n"
            "\n"
            "verified def nestedVecAt(): Void = {\n"
            "    let inner: Vec Int = vecNew();\n"
            "    let outer: Vec (Vec Int) = vecNew();\n"
            "    vecPush(outer, inner);\n"
            "    let got = vecAt(outer, 0);\n"
            "    vecPush(got, 42);\n"
            "    assert(vecLen(inner) == 0)\n"
            "}\n"
            "\n"
            "def main(): Void = {\n"
            "    let im: Map Int Int = mapNew();\n"
            "    let om: Map Int (Map Int Int) = mapNew();\n"
            "    mapInsert(om, 0, im);\n"
            "    match mapGet(om, 0) { Some(g) -> mapInsert(g, 1, 42), None -> () };\n"
            "    putNumber(mapLen(im));\n"
            "    let iv: Vec Int = vecNew();\n"
            "    let ov: Vec (Vec Int) = vecNew();\n"
            "    vecPush(ov, iv);\n"
            "    match vecGet(ov, 0) { Some(g) -> vecPush(g, 42), None -> () };\n"
            "    putNumber(vecLen(iv))\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p3("p1_4", p1_4_f)

        p1_5_f = tmp / "p3_r1_p1_5_contracts.sdr"
        p1_5_f.write_text(
            "use std.option.{Some, None}\n"
            "use std.map.{Map, mapNew, mapLen, mapIsEmpty, mapContains, mapGet, mapInsert}\n"
            "use std.vec.{Vec, vecNew, vecLen, vecIsEmpty, vecGet, vecGetOr, vecAt, vecPush}\n"
            "\n"
            "verified def reqMapContains(m: Map Int Int): Bool\n"
            "    requires mapContains(m, 1)\n"
            "    ensures r -> r\n"
            "= mapLen(m) > 0 && !mapIsEmpty(m)\n"
            "\n"
            "verified def reqMapGetSome(m: Map Int Int): Bool\n"
            "    requires match mapGet(m, 1) { Some(x) -> x > 0, None -> false }\n"
            "    ensures r -> r\n"
            "= mapContains(m, 1)\n"
            "\n"
            "verified def reqVecReads(v: Vec Int): Int\n"
            "    requires vecLen(v) > 0 && !vecIsEmpty(v) && vecAt(v, 0) > 0 && vecGetOr(v, 0, 0) > 0\n"
            "    requires match vecGet(v, 0) { Some(x) -> x > 0, None -> false }\n"
            "    ensures r -> r > 0\n"
            "= vecAt(v, 0)\n"
            "\n"
            "def main(): Void = {\n"
            "    let m: Map Int Int = mapNew();\n"
            "    mapInsert(m, 1, 9);\n"
            "    if (reqMapContains(m) && reqMapGetSome(m)) putNumber(1) else putNumber(0);\n"
            "    let v: Vec Int = vecNew();\n"
            "    vecPush(v, 42);\n"
            "    putNumber(reqVecReads(v))\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p3("p1_5", p1_5_f)

        p3_res = _run_verify_batch(sidra, z3_bin, p3_jobs, timeout=90)

        ec, d_vok = p3_res["vec_ok"]
        assert ec == 0 and d_vok["ok"] is True, f"P3 vec_ok failed:\n{d_vok}"

        ec, d_voob = p3_res["vec_oob"]
        assert ec == 1 and d_voob["schema_version"] == 2, d_voob
        v_voob = {s["fn"]: s["verdict"] for s in d_voob["fn_summaries"]}
        assert v_voob["badAt"] == "refuted" and v_voob["badSet"] == "refuted", v_voob
        assert any(o["kind"] == "bounds" and o["verdict"] == "refuted" for o in d_voob["obligations"]), d_voob["obligations"]

        ec, d_mok = p3_res["map_ok"]
        assert ec == 0 and d_mok["ok"] is True, f"P3 map_ok failed:\n{d_mok}"

        ec, d_mbad = p3_res["map_bad"]
        assert ec == 1 and d_mbad["failed"] >= 1, d_mbad

        ec, d_munm = p3_res["map_unmodeled"]
        assert ec == 1 and d_munm["proved"] >= 0, d_munm
        munm_by_fn = {}
        for o in d_munm["obligations"]:
            munm_by_fn.setdefault(o["fn"].split(".")[-1], []).append(o)
        assert any(o["verdict"] in ("unknown", "refuted") for o in munm_by_fn["floatKeyFailClosed"]), d_munm
        assert not any(o["kind"] == "ensures" and o["verdict"] == "proved" for o in munm_by_fn["floatKeyFailClosed"]), d_munm
        assert any(o["verdict"] == "refuted" for o in munm_by_fn["stringKeyFailClosed"]), d_munm
        assert not any(o["kind"] == "ensures" and o["verdict"] == "proved" for o in munm_by_fn["stringKeyFailClosed"]), d_munm

        # 3. `Vec`/`Map` + PR-V2 `pub opaque data` `invariant` synergy
        inv_proj = tmp / "p3_inv_col"
        (inv_proj / "src").mkdir(parents=True)
        (inv_proj / "sidra.toml").write_text('[package]\nname = "p3_inv"\nversion = "0.1.0"\n', encoding="utf-8", newline="\n")
        (inv_proj / "src" / "pos.sdr").write_text(
            "use std.vec.{Vec, vecPush, vecSet}\n"
            "use std.map.{Map, mapInsert}\n"
            "pub opaque data Pos { v: Int }\n"
            "    invariant p -> p.v > 0\n"
            "pub def mkPos(x: Int): Pos\n"
            "    requires x > 0\n"
            "= Pos { v: x }\n"
            "pub def getVal(p: Pos): Int = p.v\n"
            "pub def pushGood(vs: Vec Pos): Void = vecPush(vs, Pos { v: 5 })\n"
            "pub def pushBad(vs: Vec Pos): Void = vecPush(vs, Pos { v: -1 })\n"
            "pub def insertBad(ms: Map Int Pos): Void = mapInsert(ms, 1, Pos { v: 0 })\n",
            encoding="utf-8",
            newline="\n",
        )
        (inv_proj / "src" / "main.sdr").write_text(
            "use std.vec.{Vec, vecAt, vecGet, vecPop}\n"
            "use std.map.{Map, mapGet}\n"
            "use std.option.{Some, None}\n"
            "use pos.{Pos, getVal}\n"
            "verified def readVecAt(vs: Vec Pos): Int\n"
            "    requires std.vec.vecLen(vs) > 0\n"
            "    ensures r -> r > 0\n"
            "= getVal(vecAt(vs, 0))\n"
            "verified def readMapGet(ms: Map Int Pos, k: Int): Int\n"
            "    ensures r -> r > 0\n"
            "= match mapGet(ms, k) { Some(p) -> getVal(p), None -> 1 }\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_inv = run([sidra, "verify", "--json", "--no-cache", "--solver", z3_bin], cwd=inv_proj)
        assert r_inv.returncode == 1, r_inv.stdout
        d_inv = json.loads(r_inv.stdout)
        v_inv = {s["fn"]: s["verdict"] for s in d_inv["fn_summaries"]}
        assert v_inv.get("pos.pushGood") == "proved" and v_inv.get("pos.pushBad") == "refuted" and v_inv.get("pos.insertBad") == "refuted", v_inv
        assert v_inv.get("readVecAt") == "proved" and v_inv.get("readMapGet") == "proved", v_inv

        ec, d_sh = p3_res["shadow"]
        assert ec == 1, d_sh
        v_sh = {s["fn"]: s["verdict"] for s in d_sh["fn_summaries"]}
        assert v_sh["shadowNotConfused"] == "proved" and v_sh["unmodeledCallbackHavocs"] == "refuted", v_sh

        ec, d_mod = p3_res["mod"]
        assert ec == 1, d_mod
        v_mod = {s["fn"]: s["verdict"] for s in d_mod["fn_summaries"]}
        assert v_mod["incFirst"] == "proved" and v_mod["badWriteB"] == "refuted" and v_mod["badNothing"] == "refuted", v_mod
        assert v_mod["okUnitLocal"] == "proved" and v_mod["badTransitive"] == "refuted" and v_mod["okTransitive"] == "proved", v_mod
        assert v_mod["preservesUnmodifiedCell"] == "proved" and v_mod["preservesUnmodifiedVec"] == "proved" and v_mod["preservesUnmodifiedMap"] == "proved", v_mod
        assert v_mod["aliasCallRefuted"] == "refuted" and v_mod["condAliasRefuted"] == "refuted" and v_mod["unannotatedKeepsHavoc"] == "refuted", v_mod
        frame_obs = [o for o in d_mod["obligations"] if o["kind"] == "frame_violation"]
        assert len(frame_obs) >= 3, d_mod["obligations"]
        for fo in frame_obs:
            assert fo["status"] == "failed" and fo["verdict"] == "refuted" and fo["reason"] == "frame_violation", fo
            assert fo["suggested_action"]["kind"] == "add_modifies_clause_or_remove_mutation", fo

        bad_param = tmp / "p3_mod_bad_param.sdr"
        bad_param.write_text("def f(a: Cell Int): Void modifies nope = ()\ndef main(): Void = ()\n", encoding="utf-8")
        assert run([sidra, "check", "--no-project", "--no-cache", str(bad_param)]).returncode != 0
        dup_mod = tmp / "p3_mod_dup.sdr"
        dup_mod.write_text("def f(a: Cell Int, b: Cell Int): Void modifies a modifies b = ()\ndef main(): Void = ()\n", encoding="utf-8")
        assert run([sidra, "check", "--no-project", "--no-cache", str(dup_mod)]).returncode != 0

        # 6. Cross-wave invariants: order independence, SIDRA_JOBS=1 vs 4, .sdri invalidation
        env1 = os.environ.copy()
        env1["SIDRA_JOBS"] = "1"
        env4 = os.environ.copy()
        env4["SIDRA_JOBS"] = "4"
        r_j1 = run([sidra, "verify", "--no-project", "--json", "--no-cache", "--solver", z3_bin, str(mod_f)], env=env1)
        r_j4 = run([sidra, "verify", "--no-project", "--json", "--no-cache", "--solver", z3_bin, str(mod_f)], env=env4)
        v_j1 = {s["fn"]: s["verdict"] for s in json.loads(r_j1.stdout)["fn_summaries"]}
        v_j4 = {s["fn"]: s["verdict"] for s in json.loads(r_j4.stdout)["fn_summaries"]}
        assert v_j1 == v_j4, (v_j1, v_j4)

        sdri_proj = tmp / "p3_sdri"
        sdri_cache = tmp / "p3_sdri_cache"
        (sdri_proj / "src").mkdir(parents=True)
        (sdri_proj / "sidra.toml").write_text('[package]\nname = "p3_sdri"\nversion = "0.1.0"\n', encoding="utf-8", newline="\n")
        lib_f = sdri_proj / "src" / "lib.sdr"
        main_f = sdri_proj / "src" / "main.sdr"
        sdri_env = os.environ.copy()
        sdri_env["SIDRA_CACHE_DIR"] = str(sdri_cache)
        sdri_env["SIDRA_CACHE_STATS"] = "1"

        def write_main(tag: int) -> None:
            main_f.write_text(
                "use lib.bump\n"
                "verified def client(a: Cell Int, b: Cell Int): Int\n"
                "    requires @b == 5\n"
                "    ensures r -> r == 5\n"
                "= { bump(a, b); @b }\n"
                f"def main(): Void = putNumber({tag})\n",
                encoding="utf-8",
                newline="\n",
            )

        lib_f.write_text("pub verified def bump(a: Cell Int, b: Cell Int): Void modifies a = a <- 1\n", encoding="utf-8", newline="\n")
        write_main(1)
        r_chk_miss = run([sidra, "check"], cwd=sdri_proj, env=sdri_env)
        assert r_chk_miss.returncode == 0 and "check=miss" in (r_chk_miss.stdout + r_chk_miss.stderr), (r_chk_miss.stdout, r_chk_miss.stderr)
        r_chk_hit = run([sidra, "check"], cwd=sdri_proj, env=sdri_env)
        assert r_chk_hit.returncode == 0 and "check=hit" in (r_chk_hit.stdout + r_chk_hit.stderr), (r_chk_hit.stdout, r_chk_hit.stderr)
        write_main(2)
        r_sdri_list = run([sidra, "check"], cwd=sdri_proj, env=sdri_env)
        assert r_sdri_list.returncode == 0 and "check=sdri_hit" in (r_sdri_list.stdout + r_sdri_list.stderr), (r_sdri_list.stdout, r_sdri_list.stderr)
        r_s1 = run([sidra, "verify", "--json", "--solver", z3_bin], cwd=sdri_proj, env=sdri_env)
        assert r_s1.returncode == 0 and json.loads(r_s1.stdout)["ok"] is True, r_s1.stdout

        lib_f.write_text("pub verified def bump(a: Cell Int, b: Cell Int): Void modifies a, b = a <- 1\n", encoding="utf-8", newline="\n")
        assert run([sidra, "check"], cwd=sdri_proj, env=sdri_env).returncode == 0
        r_s2 = run([sidra, "verify", "--json", "--solver", z3_bin], cwd=sdri_proj, env=sdri_env)
        assert r_s2.returncode == 1 and {s["fn"]: s["verdict"] for s in json.loads(r_s2.stdout)["fn_summaries"]}["client"] == "refuted", r_s2.stdout

        lib_f.write_text("pub verified def bump(a: Cell Int, b: Cell Int): Void modifies () = ()\n", encoding="utf-8", newline="\n")
        assert run([sidra, "check"], cwd=sdri_proj, env=sdri_env).returncode == 0
        write_main(3)
        r_sdri_empty = run([sidra, "check"], cwd=sdri_proj, env=sdri_env)
        assert r_sdri_empty.returncode == 0 and "check=sdri_hit" in (r_sdri_empty.stdout + r_sdri_empty.stderr), (r_sdri_empty.stdout, r_sdri_empty.stderr)
        r_s3 = run([sidra, "verify", "--json", "--solver", z3_bin], cwd=sdri_proj, env=sdri_env)
        assert r_s3.returncode == 0 and json.loads(r_s3.stdout)["ok"] is True, r_s3.stdout

        lib_f.write_text("pub verified def bump(a: Cell Int, b: Cell Int): Void = a <- 1\n", encoding="utf-8", newline="\n")
        assert run([sidra, "check"], cwd=sdri_proj, env=sdri_env).returncode == 0
        write_main(4)
        r_sdri_none = run([sidra, "check"], cwd=sdri_proj, env=sdri_env)
        assert r_sdri_none.returncode == 0 and "check=sdri_hit" in (r_sdri_none.stdout + r_sdri_none.stderr), (r_sdri_none.stdout, r_sdri_none.stderr)
        r_s4 = run([sidra, "verify", "--json", "--solver", z3_bin], cwd=sdri_proj, env=sdri_env)
        assert r_s4.returncode == 1 and {s["fn"]: s["verdict"] for s in json.loads(r_s4.stdout)["fn_summaries"]}["client"] == "refuted", r_s4.stdout

        # 7. Round 1 review regressions (P1-1 through P1-5)
        ec, d_p1_1 = p3_res["p1_1"]
        assert ec == 1, d_p1_1
        v_p1_1 = {s["fn"]: s["verdict"] for s in d_p1_1["fn_summaries"]}
        assert v_p1_1["setInner"] == "proved" and v_p1_1["pushInnerVec"] == "proved" and v_p1_1["insertInnerMap"] == "proved", v_p1_1
        assert v_p1_1["readAfter"] == "refuted" and v_p1_1["readAfterVec"] == "refuted" and v_p1_1["readAfterMap"] == "refuted", v_p1_1
        r_p1_1_nat = run([sidra, "run", "--dev", "--no-project", "--no-cache", str(p1_1_f)])
        assert r_p1_1_nat.returncode == 0 and r_p1_1_nat.stdout.strip() == "111", (r_p1_1_nat.stdout, r_p1_1_nat.stderr)

        ec, d_p1_2 = p3_res["p1_2"]
        assert ec == 1 and any(o["kind"] == "frame_violation" and o["verdict"] == "refuted" for o in d_p1_2["obligations"]), d_p1_2

        ec, d_p1_2n = p3_res["p1_2n"]
        assert ec == 1, d_p1_2n
        v_p1_2n = {s["fn"]: s["verdict"] for s in d_p1_2n["fn_summaries"]}
        assert v_p1_2n["readsShared"] == "proved" and v_p1_2n["writesSharedNothing"] == "refuted" and v_p1_2n["writeThroughFresh"] == "refuted", v_p1_2n
        assert any(o["kind"] == "frame_violation" and o["verdict"] == "refuted" and o["fn"] == "writeThroughFresh" for o in d_p1_2n["obligations"]), d_p1_2n["obligations"]
        assert v_p1_2n["readAfterFreshUnann"] == "refuted" and v_p1_2n["badSetOtherInner"] == "refuted" and v_p1_2n["localOnlyEmpty"] == "proved", v_p1_2n

        r_p1_3 = run([sidra, "run", "--dev", "--no-project", "--no-cache", str(p1_3_f)])
        assert r_p1_3.returncode == 0 and r_p1_3.stdout.strip() == "7", (r_p1_3.stdout, r_p1_3.stderr)
        ec, d_p1_3 = p3_res["p1_3"]
        assert ec == 0 and d_p1_3["ok"] is True, d_p1_3

        ec, d_p1_4 = p3_res["p1_4"]
        assert ec == 1, d_p1_4
        v_p1_4 = {s["fn"]: s["verdict"] for s in d_p1_4["fn_summaries"]}
        for fn in ("nestedMapInsert", "nestedMapRemove", "nestedVecGet", "nestedVecAt"):
            assert v_p1_4[fn] != "proved", (fn, v_p1_4)
        r_p1_4_nat = run([sidra, "run", "--dev", "--no-project", "--no-cache", str(p1_4_f)])
        assert r_p1_4_nat.returncode == 0 and r_p1_4_nat.stdout.strip() == "11", (r_p1_4_nat.stdout, r_p1_4_nat.stderr)

        r_p1_5_chk = run([sidra, "check", "--no-project", "--no-cache", str(p1_5_f)])
        assert r_p1_5_chk.returncode == 0, (r_p1_5_chk.stdout, r_p1_5_chk.stderr)
        ec, d_p1_5 = p3_res["p1_5"]
        assert ec == 0 and d_p1_5["ok"] is True, d_p1_5
        r_p1_5_rt = run([sidra, "run", "--dev", "--no-project", "--no-cache", "--contracts=check", str(p1_5_f)])
        assert r_p1_5_rt.returncode == 0 and r_p1_5_rt.stdout.strip() == "142", (r_p1_5_rt.stdout, r_p1_5_rt.stderr)

        # Mutators, non-scalar `Hash`/`Eq` map lookups, and user-defined impure `mapContains` MUST remain rejected in contracts
        for bad_idx, bad_src in enumerate([
            "use std.map.{Map, mapInsert}\nverified def f(m: Map Int Int): Void requires { mapInsert(m, 1, 2); true } = ()\ndef main(): Void = ()\n",
            "use std.map.{Map, mapRemove}\nverified def f(m: Map Int Int): Void requires mapRemove(m, 1) = ()\ndef main(): Void = ()\n",
            "use std.map.{Map, mapClear}\nverified def f(m: Map Int Int): Void requires { mapClear(m); true } = ()\ndef main(): Void = ()\n",
            "use std.vec.{Vec, vecPush}\nverified def f(v: Vec Int): Void requires { vecPush(v, 1); true } = ()\ndef main(): Void = ()\n",
            "use std.vec.{Vec, vecPop}\nverified def f(v: Vec Int): Void requires { let _ = vecPop(v); true } = ()\ndef main(): Void = ()\n",
            "use std.vec.{Vec, vecSet}\nverified def f(v: Vec Int): Void requires { vecSet(v, 0, 1); true } = ()\ndef main(): Void = ()\n",
            "use std.vec.{Vec, vecClear}\nverified def f(v: Vec Int): Void requires { vecClear(v); true } = ()\ndef main(): Void = ()\n",
            "def mapContains(x: Int): Bool = { let c = cell x; c <- 1; @c == 1 }\nverified def f(x: Int): Void requires mapContains(x) = ()\ndef main(): Void = ()\n",
            "use std.hash.Hash\nuse std.map.{Map, mapContains}\ndef hits: Cell Int = cell 0\ninstance Hash Float { def hash(x: Float): Int = { hits <- @hits + 1; 1 } }\nverified def f(m: Map Float Int): Void requires mapContains(m, 1.0) = ()\ndef main(): Void = ()\n",
            "use std.hash.Hash\nuse std.option.{Some, None}\nuse std.map.{Map, mapGet}\ndef hits: Cell Int = cell 0\ninstance Hash Float { def hash(x: Float): Int = { hits <- @hits + 1; 1 } }\nverified def f(m: Map Float Int): Void requires match mapGet(m, 1.0) { Some(_) -> true, None -> false } = ()\ndef main(): Void = ()\n",
        ]):
            bf = tmp / f"p3_r1_p1_5_bad_{bad_idx}.sdr"
            bf.write_text(bad_src, encoding="utf-8", newline="\n")
            rb = run([sidra, "check", "--no-project", "--no-cache", str(bf)])
            assert rb.returncode != 0, (bad_idx, rb.stdout, rb.stderr)

    print("PASS [verify_v2_phase3_vec_map_modifies]: Vec/Map SMT models + modifies frame conditions + soundness + JSON v2 verified")


def test_verify_v2_phase4_protocol_lean(sidra: str, runtime: str, z3_bin: str) -> None:
    with tempfile.TemporaryDirectory(prefix="sidra_verify_v2_p4_") as td:
        tmp = Path(td)
        p4_jobs: list[dict] = []

        def _add_p4(jid: str, fpath: Path, steps: int, no_vac: bool = False) -> None:
            job: dict = {
                "id": jid,
                "file": str(fpath),
                "no_project": True,
                "no_cache": True,
                "protocol": True,
                "steps": steps,
            }
            if no_vac:
                job["no_vacuity"] = True
            p4_jobs.append(job)

        # 4A-1: Positive bounded protocol (safe dual-slot toggle, 6 steps)
        safe_proto = tmp / "proto_safe.sdr"
        safe_proto.write_text(
            "data DualSlot { a: Int, b: Int }\n"
            "\n"
            "def protocolInit(): DualSlot = DualSlot { a: 0, b: 2 }\n"
            "\n"
            "def protocolStep_moveAtoB(s: DualSlot): DualSlot\n"
            "    requires s.a > 0\n"
            "= DualSlot { a: s.a - 1, b: s.b + 1 }\n"
            "\n"
            "def protocolStep_moveBtoA(s: DualSlot): DualSlot\n"
            "    requires s.b > 0\n"
            "= DualSlot { a: s.a + 1, b: s.b - 1 }\n"
            "\n"
            "def protocolInvariant(s: DualSlot): Bool =\n"
            "    s.a >= 0 && s.b >= 0 && s.a + s.b == 2\n"
            "\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p4("safe", safe_proto, 6)

        # 4A-2: Carafe-style 4-step layer bug (both action orders)
        layer_hdr = (
            "data LayerState { parentOpen: Bool, childOpen: Bool, parentClosedOnce: Bool, childStuck: Bool }\n"
            "\n"
            "def protocolInit(): LayerState =\n"
            "    LayerState { parentOpen: false, childOpen: false, parentClosedOnce: false, childStuck: false }\n\n"
        )
        layer_ftr = "\ndef protocolInvariant(s: LayerState): Bool = !s.childStuck\n"
        layer_actions_a = [
            "def protocolStep_openParent(s: LayerState): LayerState\n"
            "    requires !s.parentOpen && !s.parentClosedOnce\n"
            "= LayerState { parentOpen: true, childOpen: s.childOpen, parentClosedOnce: s.parentClosedOnce, childStuck: s.childStuck }\n",
            "def protocolStep_openChild(s: LayerState): LayerState\n"
            "    requires s.parentOpen && !s.childOpen\n"
            "= LayerState { parentOpen: true, childOpen: true, parentClosedOnce: s.parentClosedOnce, childStuck: s.childStuck }\n",
            "def protocolStep_closeParent(s: LayerState): LayerState\n"
            "    requires s.parentOpen && s.childOpen\n"
            "= LayerState { parentOpen: false, childOpen: s.childOpen, parentClosedOnce: true, childStuck: s.childStuck }\n",
            "def protocolStep_reopenParent(s: LayerState): LayerState\n"
            "    requires !s.parentOpen && s.parentClosedOnce\n"
            "= LayerState { parentOpen: true, childOpen: s.childOpen, parentClosedOnce: true, childStuck: s.childOpen }\n",
        ]
        for idx_ord, acts in enumerate((layer_actions_a, list(reversed(layer_actions_a)))):
            lf = tmp / f"proto_layer_{idx_ord}.sdr"
            lf.write_text(layer_hdr + "\n".join(acts) + layer_ftr, encoding="utf-8", newline="\n")
            _add_p4(f"layer_{idx_ord}", lf, 6)

        # 4A-3..4A-13 files
        arg_proto = tmp / "proto_args.sdr"
        arg_proto.write_text(
            "def protocolInit(): Int = 0\n"
            "\n"
            "def protocolStep_add(s: Int, delta: Int): Int\n"
            "    requires delta > 0 && delta <= 6\n"
            "= s + delta\n"
            "\n"
            "def protocolInvariant(s: Int): Bool = s <= 10\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p4("args", arg_proto, 6)

        dl_proto = tmp / "proto_deadlock.sdr"
        dl_proto.write_text(
            "def protocolInit(): Int = 0\n"
            "def protocolStep_trip(s: Int): Int\n"
            "    requires s == 0\n"
            "= 1\n"
            "def protocolInvariant(s: Int): Bool = s == 0\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p4("deadlock", dl_proto, 4)

        iso_proto = tmp / "proto_guard_iso.sdr"
        iso_proto.write_text(
            "def protocolInit(): Int = 0\n"
            "def protocolStep_a(s: Int): Int\n"
            "    requires s == 99\n"
            "= 100\n"
            "def protocolStep_b(s: Int): Int = s + 1\n"
            "def protocolInvariant(s: Int): Bool = s < 2\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p4("guard_iso", iso_proto, 4)

        bad_st_proto = tmp / "proto_unmodeled.sdr"
        bad_st_proto.write_text(
            "def protocolInit(): Cell Int = cell 0\n"
            "def protocolStep_inc(s: Cell Int): Cell Int = s\n"
            "def protocolInvariant(s: Cell Int): Bool = @s >= 0\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        p4_jobs.append({"id": "unmodeled", "file": str(bad_st_proto), "no_project": True, "no_cache": True, "protocol": True})

        init_bad_assert = tmp / "proto_r1_p1_1.sdr"
        init_bad_assert.write_text(
            "def protocolInit(): Int = 0\n"
            "def protocolStep_keep(s: Int): Int = {\n"
            "    assert(s > 0);\n"
            "    s\n"
            "}\n"
            "def protocolInvariant(s: Int): Bool = s != 0\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        for stp in (0, 1, 6):
            _add_p4(f"init_bad_{stp}", init_bad_assert, stp)

        bad_sigs = [
            ("step_in", "def protocolInit(): Int = 0\ndef protocolStep_keep(s: Bool): Int = 0\ndef protocolInvariant(s: Int): Bool = true\ndef main(): Void = ()\n"),
            ("inv_in", "def protocolInit(): Int = 0\ndef protocolStep_keep(s: Int): Int = s\ndef protocolInvariant(s: Bool): Bool = true\ndef main(): Void = ()\n"),
            ("step_ret", "def protocolInit(): Int = 0\ndef protocolStep_keep(s: Int): Bool = true\ndef protocolInvariant(s: Int): Bool = true\ndef main(): Void = ()\n"),
            ("inv_ret", "def protocolInit(): Int = 0\ndef protocolStep_keep(s: Int): Int = s\ndef protocolInvariant(s: Int): Int = 0\ndef main(): Void = ()\n"),
        ]
        for tag, src in bad_sigs:
            sf = tmp / f"proto_r1_p1_2_{tag}.sdr"
            sf.write_text(src, encoding="utf-8", newline="\n")
            for stp in (0, 1):
                _add_p4(f"badsig_{tag}_{stp}", sf, stp)

        opt_arg = tmp / "proto_r1_p1_3_opt.sdr"
        opt_arg.write_text(
            "use std.option.{Option, Some, None}\n"
            "def protocolInit(): Int = 0\n"
            "def protocolStep_apply(s: Int, x: Option Int): Int = match x {\n"
            "    Some(v) -> if (v == 7) 7 else s,\n"
            "    None -> s,\n"
            "}\n"
            "def protocolInvariant(s: Int): Bool = s != 7\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p4("opt_arg", opt_arg, 2)

        nested_arg = tmp / "proto_r1_p1_3_nested.sdr"
        nested_arg.write_text(
            "data Inner { x: Int }\n"
            "data Payload { inner: Inner }\n"
            "def protocolInit(): Int = 0\n"
            "def protocolStep_apply(s: Int, p: Payload): Int =\n"
            "    if (p.inner.x == 7) 7 else s\n"
            "def protocolInvariant(s: Int): Bool = s != 7\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p4("nested_arg", nested_arg, 2)

        guard_div = tmp / "proto_r1_p1_4_guard.sdr"
        guard_div.write_text(
            "def protocolInit(): Int = 0\n"
            "def protocolStep_bad(s: Int): Int\n"
            "    requires 1 / s != 0\n"
            "= s + 1\n"
            "def protocolInvariant(s: Int): Bool = s == 0\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p4("guard_div", guard_div, 1)

        body_div = tmp / "proto_r1_p1_4_body.sdr"
        body_div.write_text(
            "def protocolInit(): Int = 0\n"
            "def protocolStep_bad(s: Int): Int = 1 / s\n"
            "def protocolInvariant(s: Int): Bool = true\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p4("body_div", body_div, 1)

        seq_req = tmp / "proto_r2_p1_1_seq_req.sdr"
        seq_req.write_text(
            "def protocolInit(): Int = 0\n"
            "def protocolStep_div(s: Int): Int\n"
            "    requires s != 0\n"
            "    requires 1 / s != 0\n"
            "= s\n"
            "def protocolInvariant(s: Int): Bool = s == 0\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p4("seq_req", seq_req, 1, no_vac=True)

        seq_rec_split = tmp / "proto_r3_p1_record_split.sdr"
        seq_rec_split.write_text(
            "data Gate { enabled: Bool }\n"
            "def protocolInit(): Int = 0\n"
            "def protocolStep_div(s: Int): Int\n"
            "    requires (if (s == 0) Gate { enabled: false } else Gate { enabled: true }).enabled\n"
            "    requires 1 / s != 0\n"
            "= s\n"
            "def protocolInvariant(s: Int): Bool = s == 0\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p4("seq_rec_split", seq_rec_split, 1, no_vac=True)

        seq_rec_joined = tmp / "proto_r3_p1_record_joined.sdr"
        seq_rec_joined.write_text(
            "data Gate { enabled: Bool }\n"
            "def protocolInit(): Int = 0\n"
            "def protocolStep_div(s: Int): Int\n"
            "    requires (if (s == 0) Gate { enabled: false } else Gate { enabled: true }).enabled && 1 / s != 0\n"
            "= s\n"
            "def protocolInvariant(s: Int): Bool = s == 0\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p4("seq_rec_joined", seq_rec_joined, 1, no_vac=True)

        seq_rec_live_div = tmp / "proto_r3_p1_record_live_div.sdr"
        seq_rec_live_div.write_text(
            "data Gate { enabled: Bool }\n"
            "def protocolInit(): Int = 0\n"
            "def protocolStep_div(s: Int): Int\n"
            "    requires (if (s == 0) Gate { enabled: true } else Gate { enabled: false }).enabled\n"
            "    requires 1 / s != 0\n"
            "= s\n"
            "def protocolInvariant(s: Int): Bool = s == 0\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p4("seq_rec_live", seq_rec_live_div, 1)

        err_det = tmp / "proto_r2_p2_1_detail.sdr"
        err_det.write_text(
            "def protocolInit(): Int = 0\n"
            "def protocolStep_bad(s: Int): Int = {\n"
            "    assert(s == 0);\n"
            "    1 / s\n"
            "}\n"
            "def protocolInvariant(s: Int): Bool = true\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p4("err_det", err_det, 1)

        init_err = tmp / "proto_r2_p2_2_init_err.sdr"
        init_err.write_text(
            "def protocolInit(): Int = { assert(false); 0 }\n"
            "def protocolStep_noop(s: Int): Int = s\n"
            "def protocolInvariant(s: Int): Bool = true\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p4("init_err", init_err, 0)

        inv_err = tmp / "proto_r2_p2_2_inv_err.sdr"
        inv_err.write_text(
            "def protocolInit(): Int = 0\n"
            "def protocolStep_noop(s: Int): Int = s\n"
            "def protocolInvariant(s: Int): Bool = { assert(false); true }\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        _add_p4("inv_err", inv_err, 0)

        p4_res = _run_verify_batch(sidra, z3_bin, p4_jobs, timeout=90)

        ec, d_safe = p4_res["safe"]
        assert ec == 0 and d_safe["schema_version"] == 2 and d_safe["ok"] is True and d_safe["mode"] == "protocol", d_safe
        assert d_safe["proved"] == 1 and d_safe["failed"] == 0 and d_safe["unknown"] == 0, d_safe
        assert d_safe["obligations"][0]["reason"] == "protocol_proved_bounded", d_safe

        traces = []
        for idx_ord in (0, 1):
            ec, dl = p4_res[f"layer_{idx_ord}"]
            assert ec == 1 and dl["schema_version"] == 2 and dl["ok"] is False and dl["mode"] == "protocol", dl
            assert dl["failed"] == 1 and dl["obligations"][0]["verdict"] == "refuted", dl
            assert dl["obligations"][0]["reason"] == "protocol_invariant_violated", dl
            ce = dl["protocol_counterexample"]
            assert dl["obligations"][0]["protocol_counterexample"] == ce, dl
            ops = [step["op"] for step in ce]
            assert ops == ["init", "openParent", "openChild", "closeParent", "reopenParent"], ops
            assert [step["step"] for step in ce] == [0, 1, 2, 3, 4], ce
            assert ce[4]["state"]["childStuck"] == "true", ce[4]
            repro = dl["repro_snippet"]
            assert dl["obligations"][0]["repro_snippet"] == repro, dl
            traces.append(ops)
            if idx_ord == 0:
                lf0 = tmp / "proto_layer_0.sdr"
                repro_file = tmp / "proto_layer_repro.sdr"
                repro_file.write_text(lf0.read_text(encoding="utf-8") + "\n" + repro + "\n", encoding="utf-8", newline="\n")
                rr_chk = run([sidra, "check", "--no-project", "--no-cache", str(repro_file)])
                assert rr_chk.returncode == 0, (rr_chk.stdout, rr_chk.stderr)
                rr_run = run([sidra, "run", "--dev", "--no-project", "--no-cache", str(repro_file)])
                assert rr_run.returncode == 0 and "REPRODUCED: protocolInvariant violated at step 4" in rr_run.stdout, (
                    rr_run.stdout, rr_run.stderr
                )
        assert traces[0] == traces[1], traces

        ec, da = p4_res["args"]
        assert ec == 1, da
        cea = da["protocol_counterexample"]
        assert [s["op"] for s in cea] == ["init", "add", "add"], cea
        assert len(cea[1]["args"]) == 1 and len(cea[2]["args"]) == 1, cea
        arg_repro = tmp / "proto_args_repro.sdr"
        arg_repro.write_text(arg_proto.read_text(encoding="utf-8") + "\n" + da["repro_snippet"] + "\n", encoding="utf-8", newline="\n")
        rar = run([sidra, "run", "--dev", "--no-project", "--no-cache", str(arg_repro)])
        assert rar.returncode == 0 and "REPRODUCED: protocolInvariant violated at step 2" in rar.stdout, (
            rar.stdout, rar.stderr
        )

        ec, ddl = p4_res["deadlock"]
        assert ec == 1 and ddl["obligations"][0]["verdict"] == "refuted", ddl
        assert [s["op"] for s in ddl["protocol_counterexample"]] == ["init", "trip"], ddl

        ec, dis = p4_res["guard_iso"]
        assert ec == 1 and [s["op"] for s in dis["protocol_counterexample"]] == ["init", "b", "b"], dis

        ec, dbs = p4_res["unmodeled"]
        assert ec == 1 and dbs["obligations"][0]["verdict"] == "unknown" and dbs["obligations"][0]["reason"] == "unmodeled_protocol_state", dbs

        rneg = run([sidra, "verify", "--no-project", "--protocol", "--steps", "-1", str(safe_proto)])
        assert rneg.returncode != 0, (rneg.stdout, rneg.stderr)

        jobs_outs = []
        for jobs in ("1", "4"):
            env = {**os.environ, "SIDRA_JOBS": jobs}
            rj = run([sidra, "verify", "--no-project", "--protocol", "--steps", "6", "--json", "--no-cache", "--solver", z3_bin, str(tmp / "proto_layer_0.sdr")], env=env)
            assert rj.returncode == 1, (jobs, rj.stdout, rj.stderr)
            dj = json.loads(rj.stdout)
            jobs_outs.append((dj["ok"], dj["protocol_counterexample"], dj["repro_snippet"]))
        assert jobs_outs[0] == jobs_outs[1], jobs_outs

        for stp in (0, 1, 6):
            ec, d1 = p4_res[f"init_bad_{stp}"]
            assert ec == 1 and d1["ok"] is False and d1["obligations"][0]["verdict"] == "refuted", (stp, d1)
            assert d1["obligations"][0]["reason"] == "protocol_invariant_violated", (stp, d1)
            assert d1["counterexample_is_minimal"] is True, (stp, d1)
            assert [s["step"] for s in d1["protocol_counterexample"]] == [0], (stp, d1)

        for tag, _src in bad_sigs:
            for stp in (0, 1):
                ec, ds = p4_res[f"badsig_{tag}_{stp}"]
                assert ec == 1 and ds["obligations"][0]["verdict"] == "unknown" and ds["obligations"][0]["reason"] == "invalid_protocol_signature", (tag, stp, ds)

        ec, do = p4_res["opt_arg"]
        assert ec == 1 and do["protocol_counterexample"][1]["args"] == ["Some(7)"], do
        ro_rep = tmp / "proto_r1_p1_3_opt_repro.sdr"
        ro_rep.write_text(opt_arg.read_text(encoding="utf-8") + "\n" + do["repro_snippet"] + "\n", encoding="utf-8", newline="\n")
        ror = run([sidra, "run", "--dev", "--no-project", "--contracts=check", "--no-cache", str(ro_rep)])
        assert ror.returncode == 0 and "REPRODUCED: protocolInvariant violated at step 1" in ror.stdout, (ror.stdout, ror.stderr)

        ec, dn = p4_res["nested_arg"]
        assert ec == 1 and dn["protocol_counterexample"][1]["args"] == ["Payload { inner: Inner { x: 7 } }"], dn
        rn_rep = tmp / "proto_r1_p1_3_nested_repro.sdr"
        rn_rep.write_text(nested_arg.read_text(encoding="utf-8") + "\n" + dn["repro_snippet"] + "\n", encoding="utf-8", newline="\n")
        rnr = run([sidra, "run", "--dev", "--no-project", "--contracts=check", "--no-cache", str(rn_rep)])
        assert rnr.returncode == 0 and "REPRODUCED: protocolInvariant violated at step 1" in rnr.stdout, (rnr.stdout, rnr.stderr)

        ec, dg = p4_res["guard_div"]
        assert ec == 1 and dg["obligations"][0]["reason"] == "protocol_guard_error" and dg["obligations"][0]["kind"] == "protocol_guard_safety", dg

        ec, db = p4_res["body_div"]
        assert ec == 1 and db["obligations"][0]["reason"] == "protocol_step_error" and db["obligations"][0]["kind"] == "protocol_step_safety", db

        # 4A-11 (R1 P2-1): Minimization interrupted -> counterexample_is_minimal = False
        wrap_state = tmp / "z3_wrap_count.txt"
        wrap_state.write_text("0", encoding="utf-8")
        z3_wrap = tmp / "z3_min_unknown.sh"
        z3_wrap.write_text(
            "#!/bin/sh\n"
            "if [ \"$1\" = \"--version\" ]; then echo \"mock-min-unknown\"; exit 0; fi\n"
            f"CNT_FILE=\"{wrap_state}\"\n"
            "N=$(cat \"$CNT_FILE\")\n"
            "N=$((N + 1))\n"
            "echo \"$N\" > \"$CNT_FILE\"\n"
            "if [ \"$N\" -ge 3 ]; then echo \"unknown\"; exit 0; fi\n"
            f"exec \"{z3_bin}\" \"$@\"\n",
            encoding="utf-8",
            newline="\n",
        )
        z3_wrap.chmod(0o755)
        min_proto = tmp / "proto_r1_p2_1_min.sdr"
        min_proto.write_text(
            "def protocolInit(): Int = 0\n"
            "def protocolStep_inc(s: Int): Int = s + 1\n"
            "def protocolInvariant(s: Int): Bool = s < 2\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_min = run([sidra, "verify", "--no-project", "--protocol", "--steps", "6", "--json", "--no-cache", "--solver", str(z3_wrap), str(min_proto)])
        assert r_min.returncode == 1, (r_min.stdout, r_min.stderr)
        d_min = json.loads(r_min.stdout)
        assert d_min["obligations"][0]["verdict"] == "refuted" and d_min["counterexample_is_minimal"] is False, d_min

        ec, dsr = p4_res["seq_req"]
        assert ec == 0 and dsr["ok"] is True and dsr["obligations"][0]["reason"] == "protocol_proved_bounded", dsr

        for tag in ("seq_rec_split", "seq_rec_joined"):
            ec, drec = p4_res[tag]
            assert ec == 0 and drec["ok"] is True and drec["obligations"][0]["reason"] == "protocol_proved_bounded", (tag, drec)

        ec, dlive = p4_res["seq_rec_live"]
        assert ec == 1 and dlive["obligations"][0]["reason"] == "protocol_guard_error" and "div_by_zero" in dlive["obligations"][0]["message"], dlive

        ec, ded = p4_res["err_det"]
        assert ec == 1 and ded["obligations"][0]["reason"] == "protocol_step_error" and "div_by_zero" in ded["obligations"][0]["message"], ded

        ec, die = p4_res["init_err"]
        assert ec == 1 and die["obligations"][0]["reason"] == "protocol_init_error", die
        assert "repro_snippet" not in die and "repro_snippet" not in die["obligations"][0]["hint"], die
        assert "protocol_counterexample" not in die and "protocol_counterexample" not in die["obligations"][0]["hint"], die

        ec, dinve = p4_res["inv_err"]
        assert ec == 1 and dinve["obligations"][0]["reason"] == "protocol_invariant_error", dinve
        assert "repro_snippet" not in dinve and "repro_snippet" not in dinve["obligations"][0]["hint"], dinve

    print("PASS [verify_v2_phase4_protocol_lean]: --protocol BMC + shortest trace + repro_snippet verified")


def test_verify_v3_auto_infer(sidra: str, runtime: str, z3_bin: str) -> None:
    """Verify v3: sound-by-verification monotonic loop invariant/decreases & private helper auto-summaries."""
    with tempfile.TemporaryDirectory(prefix="sidra_verify_v3_") as td:
        tmp = Path(td)

        def diamond_src(pub_prefix: str) -> str:
            return f"""
{pub_prefix}def h0(x: Int): Int = if (x < 0) 0 else x
{pub_prefix}def h1(x: Int): Int = {{ let v = h0(x); if (v > 100) 100 else v }}
{pub_prefix}def h2(x: Int): Int = h1(x) + h1(x + 1)
{pub_prefix}def h3(x: Int): Int = h2(x) + h2(x + 2)
{pub_prefix}def h4(x: Int): Int = h3(x) + h3(x + 3)
{pub_prefix}def h5(x: Int): Int = h4(x) + h4(x + 4)
{pub_prefix}def h6(x: Int): Int = h5(x) + h5(x + 5)
{pub_prefix}def h7(x: Int): Int = h6(x) + h6(x + 6)
{pub_prefix}def h8(x: Int): Int = h7(x) + h7(x + 7)
{pub_prefix}def h9(x: Int): Int = h8(x) + h8(x + 8)
{pub_prefix}def h10(x: Int): Int = h9(x) + h9(x + 9)
verified def useDiamond(arr: ImmArray Int, x: Int): Int
    requires immArrayLen(arr) > 51200
= immArrayGet(arr, h10(x))
def main(): Void = ()
"""

        sum_up_to_src = """
verified def sumUpTo(n: Int): Int
    requires n >= 0 && n <= 1000
    ensures res -> res == n * (n + 1) / 2
= {
    let i = cell 0;
    let acc = cell 0;
    while (@i <= n)
        invariant @acc == @i * (@i - 1) / 2
    {
        acc <- @acc + @i;
        i <- @i + 1
    };
    @acc
}
def main(): Void = ()
"""
        (tmp / "loop_sum_up_to.sdr").write_text(sum_up_to_src, encoding="utf-8", newline="\n")

        v3_cases: list[tuple[str, str]] = [
            ("loop_inc", """
verified def sumArr(arr: ImmArray Int): Int = {
    let n = immArrayLen(arr);
    let i = cell 0;
    let acc = cell 0;
    while (@i < n) {
        acc <- @acc + immArrayGet(arr, @i);
        i <- @i + 1
    };
    @acc
}
verified def countToN(n: Int): Int
    requires n >= 0
    ensures res -> res == n
= {
    let i = cell 0;
    while (@i < n) {
        i <- @i + 1
    };
    @i
}
def main(): Void = ()
"""),
            ("loop_dec", """
verified def sumArrRev(arr: ImmArray Int): Int = {
    let n = immArrayLen(arr);
    let i = cell (n - 1);
    let acc = cell 0;
    while (@i >= 0) {
        acc <- @acc + immArrayGet(arr, @i);
        i <- @i - 1
    };
    @acc
}
def main(): Void = ()
"""),
            ("loop_stride2", """
verified def sumEvenIdx(arr: ImmArray Int): Int
    requires immArrayLen(arr) <= 1000
= {
    let n = immArrayLen(arr);
    let i = cell 0;
    let acc = cell 0;
    while (@i < n) {
        acc <- @acc + immArrayGet(arr, @i);
        i <- @i + 2
    };
    @acc
}
def main(): Void = ()
"""),
            ("loop_shapes", """
verified def zeroTrip(arr: ImmArray Int, start: Int): Int
    requires start >= 0
= {
    let i = cell start;
    let acc = cell 0;
    while (@i < immArrayLen(arr)) {
        acc <- @acc + immArrayGet(arr, @i);
        i <- @i + 1
    };
    @acc
}
verified def scanUntilZero(arr: ImmArray Int): Int = {
    let i = cell 0;
    while (@i < immArrayLen(arr) && immArrayGet(arr, @i) != 0) {
        i <- @i + 1
    };
    @i
}
verified def sumPos(arr: ImmArray Int): Int = {
    let i = cell 0;
    let acc = cell 0;
    while (@i < immArrayLen(arr)) {
        let v = immArrayGet(arr, @i);
        i <- @i + 1;
        if (v < 0) continue;
        acc <- @acc + v
    };
    @acc
}
verified def nestedSum(arr: ImmArray Int): Int = {
    let n = immArrayLen(arr);
    let i = cell 0;
    let acc = cell 0;
    while (@i < n) {
        let j = cell 0;
        while (@j < n) {
            acc <- @acc + immArrayGet(arr, @i) + immArrayGet(arr, @j);
            j <- @j + 1
        };
        i <- @i + 1
    };
    @acc
}
def main(): Void = ()
"""),
            ("loop_sum_up_to", sum_up_to_src),
            ("loop_oob", """
verified def sumOob(arr: ImmArray Int): Int
    requires immArrayLen(arr) <= 1000
= {
    let n = immArrayLen(arr);
    let i = cell 0;
    let acc = cell 0;
    while (@i <= n) {
        acc <- @acc + immArrayGet(arr, @i);
        i <- @i + 1
    };
    @acc
}
def main(): Void = ()
"""),
            ("loop_wrong_dir", """
verified def wrongDir(n: Int): Int
    requires n >= 0
= {
    let i = cell 0;
    while (@i < n)
        decreases n - @i
    {
        i <- @i - 1
    };
    @i
}
def main(): Void = ()
"""),
            ("loop_non_ind_not_overassumed", """
verified def findFirst(arr: ImmArray Int, target: Int): Int
    ensures res -> res >= -1 && res < immArrayLen(arr)
= {
    let i = cell 0;
    let found = cell -1;
    while (@i < immArrayLen(arr)) {
        if (immArrayGet(arr, @i) == target) {
            found <- @i;
            break
        };
        i <- @i + 1
    };
    @found
}
def main(): Void = ()
"""),
            ("loop_non_regression", """
verified def aliasLoop(n: Int): Int
    requires n >= 0
= {
    let i = cell 0;
    let j = i;
    while (@i < n) {
        j <- @j + 1
    };
    @i
}
verified def mixedStepLoop(n: Int): Int
    requires n >= 0
= {
    let i = cell 0;
    while (@i < n) {
        i <- @i + 2;
        i <- @i - 1
    };
    @i
}
verified def unboundedStride2(n: Int): Int
    requires n >= 0
= {
    let i = cell 0;
    while (@i < n) {
        i <- @i + 2
    };
    @i
}
def main(): Void = ()
"""),
            ("priv_clamp_chain", """
def myMin(a: Int, b: Int): Int = if (a <= b) a else b
def myMax(a: Int, b: Int): Int = if (a >= b) a else b
def myClamp(x: Int, lo: Int, hi: Int): Int
    requires lo <= hi
= myMin(hi, myMax(lo, x))
def wrap1(x: Int, hi: Int): Int
    requires hi >= 0
= myClamp(x, 0, hi)
def wrap2(x: Int, hi: Int): Int
    requires hi >= 0
= wrap1(x, hi)
def nonNeg(x: Int): Int = if (x < 0) 0 else x
def bucket(x: Int): Int = nonNeg(x) % 8
def masked(x: Int): Int = x & 7
verified def safeGet(arr: ImmArray Int, x: Int): Int
    requires immArrayLen(arr) >= 8
= {
    let idx = wrap2(x, immArrayLen(arr) - 1);
    immArrayGet(arr, idx) + immArrayGet(arr, bucket(x)) + immArrayGet(arr, masked(x))
}
def main(): Void = ()
"""),
            ("priv_clamp_bug", """
def clampBug(x: Int, lo: Int, hi: Int): Int
    requires lo <= hi
= if (x < lo) x else if (x > hi) hi else x
def wrapBug(x: Int, hi: Int): Int
    requires hi >= 0
= clampBug(x, 0, hi)
def wrapBug2(x: Int, hi: Int): Int
    requires hi >= 0
= wrapBug(x, hi)
verified def useClampBug(arr: ImmArray Int, x: Int): Int
    requires immArrayLen(arr) > 0
= immArrayGet(arr, wrapBug2(x, immArrayLen(arr) - 1))
def main(): Void = ()
"""),
            ("priv_out_of_domain", """
def myClamp(x: Int, lo: Int, hi: Int): Int
    requires lo <= hi
= if (x < lo) lo else if (x > hi) hi else x
verified def callerInEns(x: Int): Int
    ensures myClamp(x, 10, 0) >= 10 && myClamp(x, 10, 0) <= 0
= 0
def main(): Void = ()
"""),
            ("priv_diamond", diamond_src("")),
            ("pub_diamond", diamond_src("pub ")),
            ("r1_p1_1_req_zip", """
def idPos(y: Int): Int
    requires y >= 0
    ensures r -> r >= 0
= y
def h1(x: Int, y: Int): Int
    requires idPos(y) >= 0
= x
verified def badOob3(arr: ImmArray Int, x: Int, y: Int): Int
    requires immArrayLen(arr) > 0 && y >= 0
= immArrayGet(arr, h1(x, y))
def main(): Void = ()
"""),
            ("r1_p1_2_assert", """
def trustAssert(x: Int): Int = {
    assert(x >= 0);
    x
}
def wrapAssert(x: Int): Int = trustAssert(x)
verified def badOob(arr: ImmArray Int, x: Int): Int
    requires immArrayLen(arr) > 0
= immArrayGet(arr, wrapAssert(x))
def main(): Void = ()
"""),
            ("r1_p1_2_dead_callee", """
verified def dead(): Int
    requires false
    ensures r -> false
= 0
def viaDead(x: Int): Int = {
    let _ = dead();
    x
}
def wrapDead(x: Int): Int = viaDead(x)
verified def badOob2(arr: ImmArray Int, x: Int): Int
    requires immArrayLen(arr) > 0
= immArrayGet(arr, wrapDead(x))
def main(): Void = ()
"""),
            ("r1_p2_1_loop_assert", """
verified def wrapLoop(n: Int): Int
    requires n >= 0
    ensures r -> r >= 0
= {
    let i = cell 0;
    while (@i < n) {
        i <- @i + 2;
        assert(@i >= 0)
    };
    @i
}
def main(): Void = ()
"""),
            ("r1_boundaries", """
verified def leMaxSafe(): Int = {
    let i = cell 0;
    let maxI = 9223372036854775807;
    while (@i <= maxI) {
        i <- @i + 1
    };
    @i
}
verified def geMinSafe(): Int = {
    let i = cell 0;
    let minI = -9223372036854775807 - 1;
    while (@i >= minI) {
        i <- @i - 1
    };
    @i
}
verified def i32Loop(n: Int32): Int32
    requires n >= 0i32 && n <= 100i32
    ensures r -> r == n
= {
    let i = cell 0i32;
    while (@i < n) {
        i <- @i + 1i32
    };
    @i
}
verified def continueNoStep(n: Int, flag: Bool): Int
    requires n >= 0
= {
    let i = cell 0;
    while (@i < n) {
        if (flag) continue;
        i <- @i + 1
    };
    @i
}
def main(): Void = ()
"""),
        ]
        jobs = [
            {"id": cname, "file": str(tmp / f"{cname}.sdr"), "no_project": True, "no_cache": True,
             "overlays": [{"path": str(tmp / f"{cname}.sdr"), "content": csrc}]}
            for cname, csrc in v3_cases
        ]
        res = _run_verify_batch(sidra, z3_bin, jobs)

        ec, d = res["loop_inc"]
        assert ec == 0 and d["ok"] and any(o["kind"] == "decreases" and o["verdict"] == "proved" for o in d["obligations"]) and d["proved"] >= 4, d
        ec, d = res["loop_dec"]
        assert ec == 0 and d["ok"] and any(o["kind"] == "decreases" and o["verdict"] == "proved" for o in d["obligations"]) and d["proved"] >= 2, d
        ec, d = res["loop_stride2"]
        assert ec == 0 and d["ok"] and any(o["kind"] == "decreases" and o["verdict"] == "proved" for o in d["obligations"]) and d["proved"] >= 2, d
        ec, d = res["loop_shapes"]
        assert ec == 0 and d["ok"] and d["proved"] >= 6, d
        ec, d = res["loop_sum_up_to"]
        assert ec == 0 and d["ok"] and any(o["kind"] == "decreases" and o["verdict"] == "proved" for o in d["obligations"]) and d["proved"] >= 4, d
        ec, d = res["loop_oob"]
        assert ec == 1 and any(o["kind"] == "bounds" and o["verdict"] == "refuted" for o in d["obligations"]), d
        ec, d = res["loop_wrong_dir"]
        assert ec == 1 and any(o["kind"] == "decreases" and o["verdict"] == "refuted" for o in d["obligations"]), d
        ec, d = res["loop_non_ind_not_overassumed"]
        assert ec == 1 and any(o["kind"] == "ensures" and o["verdict"] == "refuted" for o in d["obligations"]), d
        ec, d = res["loop_non_regression"]
        assert ec == 0 and d["ok"] and d["failed"] == 0 and d["unknown"] == 0, d
        ec, d = res["priv_clamp_chain"]
        assert ec == 0 and d["ok"] and d["proved"] >= 4, d
        ec, d = res["priv_clamp_bug"]
        assert ec == 1 and any(o["kind"] == "bounds" and o["verdict"] == "refuted" for o in d["obligations"]), d
        ec, d = res["priv_out_of_domain"]
        assert ec == 1 and any(o["kind"] == "ensures" and o["verdict"] == "refuted" for o in d["obligations"]), d
        ec, d = res["priv_diamond"]
        assert ec == 0 and d["ok"], d
        ec, d = res["pub_diamond"]
        assert ec == 1 and not d["ok"] and any(o["verdict"] in ("refuted", "unknown") for o in d["obligations"]), d

        det_outs = []
        for jobs_env in ("1", "4"):
            env = {**os.environ, "SIDRA_JOBS": jobs_env}
            rj = run([sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(tmp / "loop_sum_up_to.sdr")], env=env)
            dj = json.loads(rj.stdout)
            det_outs.append((dj["ok"], dj["proved"], dj["failed"], dj["unknown"]))
        assert det_outs[0] == det_outs[1], det_outs

        for bname in ("r1_p1_1_req_zip", "r1_p1_2_assert", "r1_p1_2_dead_callee"):
            ec, d = res[bname]
            assert ec == 1 and any(o["kind"] == "bounds" and o["verdict"] == "refuted" for o in d["obligations"]), (bname, d)
        ec, d = res["r1_p2_1_loop_assert"]
        assert ec == 1 and not d["ok"] and any(o["verdict"] in ("refuted", "unknown") for o in d["obligations"]), d
        assert not any(o["kind"] == "decreases" and o["verdict"] == "proved" for o in d["obligations"]), d
        ec, d = res["r1_boundaries"]
        assert ec == 0 and d["ok"] and d["failed"] == 0 and d["unknown"] == 0, d
        assert not any(o["fn"] == "continueNoStep" and o["kind"] == "decreases" for o in d["obligations"]), d

        # Guard `_run_verify_batch` error-wrapper handling: a frontend/type error MUST fail
        # loudly by default and only pass when explicitly listed in `allow_error_ids`.
        err_probe_job = [{
            "id": "batch_err_guard",
            "file": str(tmp / "batch_err_guard.sdr"),
            "no_project": True,
            "no_cache": True,
            "overlays": [{"path": str(tmp / "batch_err_guard.sdr"), "content": "verified def bad(): Int = undefinedIdent123\ndef main(): Void = ()\n"}],
        }]
        saw_err_reject = False
        try:
            _run_verify_batch(sidra, z3_bin, err_probe_job)
        except AssertionError as exc:
            assert "unexpected verify --batch item error" in str(exc), str(exc)
            saw_err_reject = True
        assert saw_err_reject, "_run_verify_batch failed to reject result.error by default"
        err_allowed = _run_verify_batch(sidra, z3_bin, err_probe_job, allow_error_ids={"batch_err_guard"})
        ec_eg, d_eg = err_allowed["batch_err_guard"]
        assert ec_eg == 1 and d_eg["ok"] is False and "undefinedIdent123" in d_eg.get("error", ""), d_eg

    print("PASS [verify_v3_auto_infer]: monotonic loop invariant/decreases & private helper auto-summaries verified")


def test_verify_v4a_soundness_and_ux(sidra: str, runtime: str, z3_bin: str) -> None:
    """Wave V4-A regression tests:
    1. CalleeSound transitive closure re-verification for normal `specs` (2+ hops under `--verified-opt -O2`).
    2. Record-field payloadless enum ADT in `QF_BV` + counterexample decoding + pure derived `: Eq` alongside impure `Eq`.
    3. `sidra verify --help`, automatic project `[deps]`/self-package loading for single files, and `verify/` protocol auto-discovery.
    4. Counterexample readability: `QF_BVFP` ADT payload decoding, unfolded callee local filtering, and `--protocol` human-readable traces.
    """
    with tempfile.TemporaryDirectory(prefix="sidra_v4a_") as tmpdir:
        tmp = Path(tmpdir)

        def verify_json(name: str, src: str, extra: list[str] | None = None) -> tuple[subprocess.CompletedProcess, dict]:
            p = tmp / f"{name}.sdr"
            p.write_text(src, encoding="utf-8", newline="\n")
            cmd = [sidra, "verify", "--no-cache", "--json", "--solver", z3_bin, *(extra or []), str(p)]
            r = run(cmd)
            assert r.stdout.strip().startswith("{") or r.stdout.strip().startswith("["), (cmd, r.returncode, r.stdout, r.stderr)
            return r, json.loads(r.stdout)

        # 2a. Record-field payloadless enum ADT in QF_BV (exact repro_eff_status2.sdr + failing variant with decoded field)
        r, d = verify_json("v4a_enum_record_ok", """
pub data PricingStatus { PricingExact, PricingEstimated, PricingUnpriced }
pub data ModelPricing { longCtxThreshold: Int, status: PricingStatus }

pub verified def eff_direct(status: PricingStatus, longCtxThreshold: Int, modelCalls: Int): PricingStatus
    ensures r -> match status {
        PricingExact -> match r {
            PricingEstimated -> longCtxThreshold > 0 && modelCalls > 1,
            PricingExact -> !(longCtxThreshold > 0 && modelCalls > 1),
            PricingUnpriced -> false,
        },
        PricingEstimated -> match r { PricingEstimated -> true, _ -> false },
        PricingUnpriced -> match r { PricingUnpriced -> true, _ -> false },
    }
= {
    let effCalls = if (modelCalls > 0) modelCalls else 1;
    match status {
        PricingExact -> if (longCtxThreshold > 0 && effCalls > 1) PricingEstimated else PricingExact,
        PricingEstimated -> PricingEstimated,
        PricingUnpriced -> PricingUnpriced,
    }
}

pub verified def eff_record_let(pr: ModelPricing, modelCalls: Int): PricingStatus
    ensures r -> match pr.status {
        PricingExact -> match r {
            PricingEstimated -> pr.longCtxThreshold > 0 && modelCalls > 1,
            PricingExact -> !(pr.longCtxThreshold > 0 && modelCalls > 1),
            PricingUnpriced -> false,
        },
        PricingEstimated -> match r { PricingEstimated -> true, _ -> false },
        PricingUnpriced -> match r { PricingUnpriced -> true, _ -> false },
    }
= {
    let st = pr.status;
    let th = pr.longCtxThreshold;
    let effCalls = if (modelCalls > 0) modelCalls else 1;
    match st {
        PricingExact -> if (th > 0 && effCalls > 1) PricingEstimated else PricingExact,
        PricingEstimated -> PricingEstimated,
        PricingUnpriced -> PricingUnpriced,
    }
}

def main(): Void = ()
""")
        assert r.returncode == 0 and d["ok"] and d["proved"] == 2 and d["failed"] == 0 and d["unknown"] == 0, d

        r, d = verify_json("v4a_enum_record_fail", """
pub data PricingStatus { PricingExact, PricingEstimated, PricingUnpriced }
pub data ModelPricing { longCtxThreshold: Int, status: PricingStatus }
pub data Outer { pr: ModelPricing, tag: Int }

pub verified def eff_record_fail(pr: ModelPricing, modelCalls: Int): PricingStatus
    ensures r -> match pr.status {
        PricingExact -> match r {
            PricingEstimated -> pr.longCtxThreshold > 0 && modelCalls > 2,
            PricingExact -> !(pr.longCtxThreshold > 0 && modelCalls > 2),
            PricingUnpriced -> false,
        },
        PricingEstimated -> match r { PricingEstimated -> true, _ -> false },
        PricingUnpriced -> match r { PricingUnpriced -> true, _ -> false },
    }
= {
    let st = pr.status;
    let th = pr.longCtxThreshold;
    let effCalls = if (modelCalls > 0) modelCalls else 1;
    match st {
        PricingExact -> if (th > 0 && effCalls > 1) PricingEstimated else PricingExact,
        PricingEstimated -> PricingEstimated,
        PricingUnpriced -> PricingUnpriced,
    }
}

pub verified def fail_outer(o: Outer): PricingStatus
    ensures r -> match o.pr.status { PricingExact -> true, PricingEstimated -> match r { PricingUnpriced -> true, _ -> false }, PricingUnpriced -> true }
= o.pr.status

def main(): Void = ()
""")
        assert r.returncode == 1 and d["failed"] == 2, d
        by_fn = {ob["fn"]: ob for ob in d["obligations"]}
        ce_rec = by_fn["eff_record_fail"]["counterexample"]
        assert ce_rec.get("pr.status") == "PricingExact", by_fn["eff_record_fail"]
        ce_typed = {e["name"]: e for e in by_fn["eff_record_fail"]["counterexample_typed"]}
        assert ce_typed["pr.status"]["type"] == "PricingStatus" and ce_typed["pr.status"]["value"] == "PricingExact", ce_typed
        ce_out = by_fn["fail_outer"]["counterexample"]
        assert ce_out.get("o.pr.status") == "PricingEstimated", by_fn["fail_outer"]

        # 2b. Derived `: Eq` on payloadless enum stays pure even with `use std.str` and impure `instance Eq`
        r, d = verify_json("v4a_enum_eq_pure", """
use std.str
pub data PricingStatus { PricingExact, PricingEstimated, PricingUnpriced } : Eq
pub data UnitTag { UnitTag } : Eq
pub data ModelPricing { status: PricingStatus }
pub data ImpureT { x: Int }
instance Eq ImpureT {
    def (==)(a: ImpureT, b: ImpureT): Bool = {
        let c = cell 0;
        while (@c < 1) { c <- @c + 1 };
        a.x == b.x
    }
}

pub verified def statusCheck(pr: ModelPricing): Bool
    ensures r -> r == (pr.status == PricingExact && pr.status != PricingUnpriced)
= pr.status == PricingExact

pub verified def unitCheck(u: UnitTag): Bool
    ensures r -> r == (u == UnitTag)
= u == UnitTag

pub verified def mergePricingStatus(a: PricingStatus, b: PricingStatus): PricingStatus
    ensures r -> r == mergePricingStatus(b, a)
= match (a, b) {
    (PricingUnpriced, _) -> PricingUnpriced,
    (_, PricingUnpriced) -> PricingUnpriced,
    (PricingEstimated, _) -> PricingEstimated,
    (_, PricingEstimated) -> PricingEstimated,
    _ -> PricingExact,
}

def main(): Void = ()
""")
        assert r.returncode == 0 and d["ok"] and d["proved"] == 3 and d["failed"] == 0 and d["unknown"] == 0, d
        assert all(ob["logic"] in ("QF_BV", "QF_AUFBV") for ob in d["obligations"]), d

        # 3a. `sidra verify --help` prints dedicated subcommand usage
        r_help = run([sidra, "verify", "--help"])
        assert r_help.returncode == 0, (r_help.returncode, r_help.stdout, r_help.stderr)
        for flag in ("--protocol", "--steps", "--freestanding", "--all", "--fn", "--json", "--solver", "--timeout", "--no-implicit", "--no-cache", "--no-project"):
            assert flag in r_help.stdout, f"missing {flag} in verify --help:\n{r_help.stdout}"

        # 3b. Single-file `sidra verify` inside `sidra.toml` auto-loads self-package & `[deps]`,
        #     and `sidra verify --protocol` auto-discovers `verify/` scripts.
        dep_dir = tmp / "mydep"
        (dep_dir / "src").mkdir(parents=True)
        (dep_dir / "sidra.toml").write_text('[package]\nname = "mydep"\nversion = "0.1.0"\n', encoding="utf-8")
        (dep_dir / "src" / "helper.sdr").write_text(
            "pub def bump(n: Int): Int = if (n < 5) n + 1 else n\n",
            encoding="utf-8",
        )

        proj_dir = tmp / "mypkg"
        (proj_dir / "src").mkdir(parents=True)
        (proj_dir / "verify").mkdir(parents=True)
        (proj_dir / "sidra.toml").write_text(
            '[package]\nname = "mypkg"\nversion = "0.1.0"\n\n[deps]\nmydep = { path = "../mydep" }\n',
            encoding="utf-8",
        )
        (proj_dir / "src" / "core.sdr").write_text(
            "use mydep.helper.bump\n"
            "pub verified def stepUp(n: Int): Int\n"
            "    requires n >= 0 && n <= 5\n"
            "    ensures r -> r >= 0 && r <= 5\n"
            "= bump(n)\n",
            encoding="utf-8",
        )
        (proj_dir / "verify" / "alpha_protocol.sdr").write_text(
            "use mypkg.core.stepUp\n"
            "pub data St { count: Int }\n"
            "def protocolInit(): St = St { count: 0 }\n"
            "def protocolStep_inc(s: St): St = St { count: stepUp(s.count) }\n"
            "def protocolInvariant(s: St): Bool = s.count >= 0 && s.count <= 5\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
        )

        r_single = run([sidra, "verify", "--no-cache", "--json", "--solver", z3_bin, "src/core.sdr"], cwd=str(proj_dir))
        assert r_single.returncode == 0, (r_single.stdout, r_single.stderr)
        d_single = json.loads(r_single.stdout)
        assert d_single["ok"] and d_single["proved"] == 1 and d_single["failed"] == 0, d_single

        r_proto_file = run([sidra, "verify", "--no-cache", "--protocol", "--steps", "3", "--json", "--solver", z3_bin, "verify/alpha_protocol.sdr"], cwd=str(proj_dir))
        assert r_proto_file.returncode == 0, (r_proto_file.stdout, r_proto_file.stderr)
        d_pf = json.loads(r_proto_file.stdout)
        assert d_pf["ok"] and d_pf["mode"] == "protocol", d_pf

        r_proto_auto = run([sidra, "verify", "--no-cache", "--protocol", "--steps", "3", "--json", "--solver", z3_bin], cwd=str(proj_dir))
        assert r_proto_auto.returncode == 0, (r_proto_auto.stdout, r_proto_auto.stderr)
        d_pa = json.loads(r_proto_auto.stdout)
        assert d_pa["ok"] and d_pa["mode"] == "protocol", d_pa

        # Multi-script discovery emits valid JSON array
        (proj_dir / "verify" / "beta_protocol.sdr").write_text(
            "use mypkg.core.stepUp\n"
            "def protocolInit(): Int = 0\n"
            "def protocolStep_inc(s: Int): Int = stepUp(s)\n"
            "def protocolInvariant(s: Int): Bool = s >= 0 && s <= 5\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
        )
        r_proto_multi = run([sidra, "verify", "--no-cache", "--protocol", "--steps", "2", "--json", "--solver", z3_bin], cwd=str(proj_dir))
        assert r_proto_multi.returncode == 0, (r_proto_multi.stdout, r_proto_multi.stderr)
        d_pm = json.loads(r_proto_multi.stdout)
        assert isinstance(d_pm, list) and len(d_pm) == 2 and all(x["ok"] for x in d_pm), d_pm

        # P1-2: Multi-script `--protocol --json` when the 2nd script fails typechecking MUST emit valid JSON (no trailing comma)
        proj_err = tmp / "mypkg_batch_err"
        (proj_err / "src").mkdir(parents=True)
        (proj_err / "verify").mkdir(parents=True)
        (proj_err / "sidra.toml").write_text('[package]\nname = "mypkg_batch_err"\nversion = "0.1.0"\n', encoding="utf-8")
        (proj_err / "src" / "lib.sdr").write_text("pub def id(x: Int): Int = x\n", encoding="utf-8")
        (proj_err / "verify" / "alpha_protocol.sdr").write_text(
            "def protocolInit(): Int = 0\n"
            "def protocolStep_stay(s: Int): Int = s\n"
            "def protocolInvariant(s: Int): Bool = s == 0\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
        )
        (proj_err / "verify" / "beta_protocol.sdr").write_text(
            "def protocolInit(): Int = 0\n"
            "def protocolStep_stay(s: Int): Int = s\n"
            "def protocolInvariant(s: Int): Bool = s + 1\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
        )
        r_batch_err = run([sidra, "verify", "--no-cache", "--protocol", "--steps", "1", "--json", "--solver", z3_bin], cwd=str(proj_err))
        assert r_batch_err.returncode == 1, (r_batch_err.returncode, r_batch_err.stdout, r_batch_err.stderr)
        d_be = json.loads(r_batch_err.stdout)
        assert isinstance(d_be, list) and len(d_be) == 2 and d_be[0]["ok"] is True and d_be[1]["ok"] is False and "error" in d_be[1], d_be

        # P1-1: Without `verify/`, `sidra verify --protocol` smoothly falls back to `sidra.toml` default entry
        proj_legacy = tmp / "mypkg_legacy_entry"
        (proj_legacy / "src").mkdir(parents=True)
        (proj_legacy / "sidra.toml").write_text(
            '[package]\nname = "mypkg_legacy_entry"\nversion = "0.1.0"\nentry = "src/main.sdr"\n',
            encoding="utf-8",
        )
        (proj_legacy / "src" / "main.sdr").write_text(
            "def protocolInit(): Int = 0\n"
            "def protocolStep_stay(s: Int): Int = s\n"
            "def protocolInvariant(s: Int): Bool = s == 0\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
        )
        r_leg = run([sidra, "verify", "--no-cache", "--protocol", "--steps", "1", "--json", "--solver", z3_bin], cwd=str(proj_legacy))
        assert r_leg.returncode == 0, (r_leg.returncode, r_leg.stdout, r_leg.stderr)
        d_leg = json.loads(r_leg.stdout)
        assert d_leg["ok"] and d_leg["obligations"][0]["reason"] == "protocol_proved_bounded", d_leg

        # P2-1: Fallback discovery uses AST top-level declaration, ignoring comments and string literals
        proj2_dir = tmp / "mypkg2"
        (proj2_dir / "src").mkdir(parents=True)
        (proj2_dir / "verify").mkdir(parents=True)
        (proj2_dir / "sidra.toml").write_text('[package]\nname = "mypkg2"\nversion = "0.1.0"\n', encoding="utf-8")
        (proj2_dir / "src" / "lib.sdr").write_text("pub def noop(x: Int): Int = x\n", encoding="utf-8")
        (proj2_dir / "verify" / "alpha_helper.sdr").write_text(
            "// mentions protocolInit in a comment\n"
            "pub def hint(): String = \"protocolInit\"\n",
            encoding="utf-8",
        )
        (proj2_dir / "verify" / "zeta_sm_check.sdr").write_text(
            "def protocolInit(): Int = 0\n"
            "def protocolStep_stay(s: Int): Int = s\n"
            "def protocolInvariant(s: Int): Bool = s == 0\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
        )
        r_proto_fb = run([sidra, "verify", "--no-cache", "--protocol", "--steps", "2", "--json", "--solver", z3_bin], cwd=str(proj2_dir))
        assert r_proto_fb.returncode == 0, (r_proto_fb.returncode, r_proto_fb.stdout, r_proto_fb.stderr)
        assert json.loads(r_proto_fb.stdout)["ok"], r_proto_fb.stdout

        # R2 P1: Broken fallback script (syntax error after protocolInit or unterminated string) MUST fail closed
        proj_fb_err = tmp / "mypkg_fb_err"
        (proj_fb_err / "src").mkdir(parents=True)
        (proj_fb_err / "verify").mkdir(parents=True)
        (proj_fb_err / "sidra.toml").write_text('[package]\nname = "mypkg_fb_err"\nversion = "0.1.0"\n', encoding="utf-8")
        (proj_fb_err / "src" / "lib.sdr").write_text("pub def noop(x: Int): Int = x\n", encoding="utf-8")
        (proj_fb_err / "verify" / "alpha.sdr").write_text(
            "def protocolInit(): Int = 0\n"
            "def protocolStep_stay(s: Int): Int = s\n"
            "def protocolInvariant(s: Int): Bool = s == 0\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
        )
        (proj_fb_err / "verify" / "zeta.sdr").write_text(
            "def protocolInit(): Int = 0\n"
            "def protocolStep_stay(s: Int): Int = s\n"
            "def protocolInvariant(s: Int): Bool = s == 0\n"
            "def broken(): Int =\n",
            encoding="utf-8",
        )
        r_fb_err = run([sidra, "verify", "--no-cache", "--protocol", "--steps", "1", "--json", "--solver", z3_bin], cwd=str(proj_fb_err))
        assert r_fb_err.returncode == 1, (r_fb_err.returncode, r_fb_err.stdout, r_fb_err.stderr)
        d_fbe = json.loads(r_fb_err.stdout)
        assert isinstance(d_fbe, list) and len(d_fbe) == 2 and d_fbe[0]["ok"] is True and d_fbe[1]["ok"] is False and "error" in d_fbe[1], d_fbe

        # R2 P1 (sole broken file): MUST NOT silently fall back to default project entry and return 0
        (proj_fb_err / "verify" / "alpha.sdr").unlink()
        (proj_fb_err / "sidra.toml").write_text('[package]\nname = "mypkg_fb_err"\nversion = "0.1.0"\nentry = "src/main.sdr"\n', encoding="utf-8")
        (proj_fb_err / "src" / "main.sdr").write_text(
            "def protocolInit(): Int = 0\n"
            "def protocolStep_stay(s: Int): Int = s\n"
            "def protocolInvariant(s: Int): Bool = s == 0\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
        )
        r_fb_sole = run([sidra, "verify", "--no-cache", "--protocol", "--steps", "1", "--json", "--solver", z3_bin], cwd=str(proj_fb_err))
        assert r_fb_sole.returncode == 1, (r_fb_sole.returncode, r_fb_sole.stdout, r_fb_sole.stderr)

        # P2-6: Adjacent `src-extra/` vs nested `src/nested/` single-file verification inside a project
        proj_adj = tmp / "mypkg_adj"
        (proj_adj / "src" / "nested").mkdir(parents=True)
        (proj_adj / "src-extra").mkdir(parents=True)
        (proj_adj / "sidra.toml").write_text('[package]\nname = "mypkg_adj"\nversion = "0.1.0"\n', encoding="utf-8")
        (proj_adj / "src" / "base.sdr").write_text("pub def dbl(x: Int): Int = x + x\n", encoding="utf-8")
        (proj_adj / "src" / "nested" / "sub.sdr").write_text(
            "use base.dbl\n"
            "pub verified def dblPos(x: Int): Int\n"
            "    requires x > 0 && x < 100\n"
            "    ensures r -> r > 0\n"
            "= dbl(x)\n",
            encoding="utf-8",
        )
        (proj_adj / "src-extra" / "ext.sdr").write_text(
            "use mypkg_adj.base.dbl\n"
            "pub verified def extDbl(x: Int): Int\n"
            "    requires x > 0 && x < 100\n"
            "    ensures r -> r > 0\n"
            "= dbl(x)\n",
            encoding="utf-8",
        )
        r_nested = run([sidra, "verify", "--no-cache", "--json", "--solver", z3_bin, "src/nested/sub.sdr"], cwd=str(proj_adj))
        assert r_nested.returncode == 0 and json.loads(r_nested.stdout)["ok"], (r_nested.stdout, r_nested.stderr)
        r_extra = run([sidra, "verify", "--no-cache", "--json", "--solver", z3_bin, "src-extra/ext.sdr"], cwd=str(proj_adj))
        assert r_extra.returncode == 0 and json.loads(r_extra.stdout)["ok"], (r_extra.stdout, r_extra.stderr)

        # P2-2: Single-ctor positional ADT, nested single-ctor positional ADT, and tuple-payload ADT decoding
        r, d = verify_json("v4a_pos_and_tuple_adt_decode", """
pub data Wrapped { Wrapped(Int) }
pub data In { In(Int) }
pub data Out { Out(In) }
pub data PairVal { Empty, Pair((Int, Int)) }

pub verified def checkWrapped(w: Wrapped): Int
    ensures r -> r == 4
= match w { Wrapped(x) -> x }

pub verified def checkNested(o: Out): Int
    ensures r -> r == 1
= match o { Out(In(a)) -> a }

pub verified def checkPair(p: PairVal): Bool
    ensures r -> r
= match p { Empty -> true, Pair((a, b)) -> a == b }

def main(): Void = ()
""")
        assert r.returncode == 1 and d["failed"] == 3, d
        by_fn_pos = {ob["fn"]: ob["counterexample"] for ob in d["obligations"]}
        assert by_fn_pos["checkWrapped"].get("w", "").startswith("Wrapped(") and by_fn_pos["checkWrapped"]["w"] != "Wrapped(_)", by_fn_pos["checkWrapped"]
        assert by_fn_pos["checkNested"].get("o", "").startswith("Out(In(") and "_" not in by_fn_pos["checkNested"]["o"], by_fn_pos["checkNested"]
        assert by_fn_pos["checkPair"].get("p", "").startswith("Pair((") and "_" not in by_fn_pos["checkPair"]["p"], by_fn_pos["checkPair"]

        # R2 P2: Unprojected single-ctor positional ADT MUST NOT expose internal SMT tag `0` as `Int32`
        r, d = verify_json("v4a_solo_unprojected", """
pub data Solo { Sole(Int) }
pub verified def unproj(s: Solo): Int
    ensures r -> r == 5
= 4
def main(): Void = ()
""")
        assert r.returncode == 1 and d["failed"] == 1, d
        ob_solo = d["obligations"][0]
        assert ob_solo["counterexample"].get("s") == "Sole(_)", ob_solo
        st_solo = {e["name"]: e for e in ob_solo["counterexample_typed"]}
        assert st_solo["s"]["type"] == "Solo" and st_solo["s"]["value"] == "Sole(_)", st_solo

        # P2-3: Callee `requires`/`ensures`/`body` locals MUST NOT leak into caller counterexamples,
        # while caller parameter `x` and local `topVisible` stay visible.
        r, d = verify_json("v4a_callee_contract_local_filter", """
def helper(a: Int): Int
    requires { let reqHidden = a + 1; reqHidden > 0 }
    ensures res -> { let ensHidden = a + 2; res >= a && ensHidden > 0 }
= {
    let bodyHidden = a + 3;
    if (bodyHidden > 0) a else a
}

pub verified def probe(x: Int): Int
    requires x > 0 && x < 100
    ensures r -> r == 999
= {
    let topVisible = x + 1;
    let y = helper(x);
    if (y > 0) topVisible else x
}

def main(): Void = ()
""")
        assert r.returncode == 1 and d["failed"] == 1, d
        failed_obs = [ob for ob in d["obligations"] if ob["fn"] == "probe" and ob["verdict"] == "refuted"]
        assert len(failed_obs) == 1, d
        ce_p = failed_obs[0]["counterexample"]
        assert "x" in ce_p and "topVisible" in ce_p, ce_p
        for leaked in ("reqHidden", "ensHidden", "bodyHidden"):
            assert leaked not in ce_p, f"{leaked} leaked into counterexample: {ce_p}"

        # 4a. QF_BVFP ADT payload counterexample decoding & unfolded callee local filtering
        r, d = verify_json("v4a_adt_payload_and_callee_filter", """
pub data Align { AlignTop, AlignBottom(Float) }

def clampHeight(vpH: Float): Float = {
    let safeVpH = if (vpH > 0.0) vpH else 100.0;
    let cap = safeVpH * 0.5;
    cap
}

pub verified def checkAlign(align: Align, vpH: Float): Float
    requires vpH > 0.0 && vpH < 1000.0
    ensures r -> r >= 0.0
= {
    let lim = clampHeight(vpH);
    match align {
        AlignTop -> lim,
        AlignBottom(marginPx) -> lim - marginPx,
    }
}

def main(): Void = ()
""")
        assert r.returncode == 1 and d["failed"] == 1, d
        ob = d["obligations"][0]
        ce = ob["counterexample"]
        assert "align" in ce and ce["align"].startswith("AlignBottom(") and ce["align"].endswith(")"), ob
        assert "safeVpH" not in ce and "cap" not in ce, f"callee internal locals leaked: {ce}"
        typed_map = {e["name"]: e for e in ob["counterexample_typed"]}
        assert typed_map["align"]["type"] == "Align" and typed_map["align"]["value"].startswith("AlignBottom("), typed_map

        # 4b. Human-readable `--protocol` trace output
        p_viol = tmp / "v4a_proto_trace.sdr"
        p_viol.write_text(
            "pub data St { n: Int }\n"
            "def protocolInit(): St = St { n: 0 }\n"
            "def protocolStep_bump(s: St, d: Int): St\n"
            "    requires d > 0 && d <= 2\n"
            "= St { n: s.n + d }\n"
            "def protocolInvariant(s: St): Bool = s.n <= 2\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
        )
        r_tr = run([sidra, "verify", "--no-cache", "--protocol", "--steps", "3", "--solver", z3_bin, str(p_viol)])
        assert r_tr.returncode == 1, (r_tr.returncode, r_tr.stdout, r_tr.stderr)
        assert "Step 0 ->" in r_tr.stdout and "Action: bump(" in r_tr.stdout and "Violated:" in r_tr.stdout, r_tr.stdout

    print("PASS [verify_v4a_soundness_and_ux]: CalleeSound 2-hop, enum ADT QF_BV & :Eq purity, CLI/protocol discovery, and readable counterexamples verified")


def test_verify_v4b_protocol_power(sidra: str, runtime: str, z3_bin: str) -> None:
    """Wave V4-B regression tests:
    1. k-induction (`--protocol --induction [--steps K]`)
    2. `Vec` and `Map` protocol states (direct and nested in record)
    3. Action vacuity / reachability checking & R1/R2 regressions
    """
    with tempfile.TemporaryDirectory(prefix="sidra_v4b_") as tmpdir:
        tmp = Path(tmpdir)

        # --- 0. Help output & CLI validation ---
        r_help = run([sidra, "verify", "--help"])
        assert r_help.returncode == 0 and "--induction" in r_help.stdout and "--no-vacuity" in r_help.stdout, (
            r_help.returncode, r_help.stdout, r_help.stderr
        )
        p_dummy = tmp / "dummy.sdr"
        p_dummy.write_text(
            "def protocolInit(): Int = 0\n"
            "def protocolStep_inc(s: Int): Int = s + 1\n"
            "def protocolInvariant(s: Int): Bool = s >= 0\n"
            "def main(): Void = ()\n",
            encoding="utf-8", newline="\n",
        )
        r_k0 = run([sidra, "verify", "--no-project", "--no-cache", "--protocol", "--induction", "--steps", "0", "--solver", z3_bin, str(p_dummy)])
        assert r_k0.returncode != 0 and "must be >= 1" in (r_k0.stdout + r_k0.stderr), (r_k0.returncode, r_k0.stdout, r_k0.stderr)

        # Build all standard protocol & single-file verify jobs in one batch
        v4b_jobs: list[dict] = []

        def add_proto(name: str, src: str, extra: list[str] | None = None, write_disk: bool = False) -> None:
            fp = tmp / f"{name}.sdr"
            if write_disk:
                fp.write_text(src, encoding="utf-8", newline="\n")
            job: dict = {
                "id": name,
                "file": str(fp),
                "no_project": True,
                "no_cache": True,
                "protocol": True,
            }
            if not write_disk:
                job["overlays"] = [{"path": str(fp), "content": src}]
            v4b_jobs.append(_apply_cli_flags_to_batch_job(job, extra or []))

        dual_src = """
data DualSlot { a: Int, b: Int }
def protocolInit(): DualSlot = DualSlot { a: 0, b: 2 }
def protocolStep_moveAtoB(s: DualSlot): DualSlot
    requires s.a > 0
= DualSlot { a: s.a - 1, b: s.b + 1 }
def protocolStep_moveBtoA(s: DualSlot): DualSlot
    requires s.b > 0
= DualSlot { a: s.a + 1, b: s.b - 1 }
def protocolInvariant(s: DualSlot): Bool =
    s.a >= 0 && s.b >= 0 && s.a + s.b == 2
def main(): Void = ()
"""
        add_proto("ind1_dualslot", dual_src, ["--induction"], write_disk=True)

        k2_src = """
data TwoStep { a: Int, bad: Bool }
def protocolInit(): TwoStep = TwoStep { a: 0, bad: false }
def protocolStep_tick(s: TwoStep): TwoStep =
    TwoStep { a: 1, bad: s.a == 2 }
def protocolInvariant(s: TwoStep): Bool = !s.bad
def main(): Void = ()
"""
        add_proto("ind2_fail_at_1", k2_src, ["--induction", "--steps", "1"])
        add_proto("ind2_pass_at_2", k2_src, ["--induction", "--steps", "2"])

        base_fail_src = """
def protocolInit(): Int = 0
def protocolStep_inc(s: Int): Int = s + 1
def protocolInvariant(s: Int): Bool = s < 2
def main(): Void = ()
"""
        add_proto("ind_base_fail", base_fail_src, ["--induction", "--steps", "2"])

        weak_dual = """
data DualSlot { a: Int, b: Int }
def protocolInit(): DualSlot = DualSlot { a: 0, b: 2 }
def protocolStep_moveAtoB(s: DualSlot): DualSlot
    requires s.a > 0
= DualSlot { a: s.a - 1, b: s.b + 1 }
def protocolStep_moveBtoA(s: DualSlot): DualSlot
    requires s.b > 0
= DualSlot { a: s.a + 1, b: s.b - 1 }
def protocolInvariant(s: DualSlot): Bool = s.a <= 2
def main(): Void = ()
"""
        add_proto("ind_weak_dual", weak_dual, ["--induction"])

        vec_direct_src = """
use std.vec.{Vec, vecNew, vecLen, vecPush, vecPop}
def protocolInit(): Vec Int = vecNew()
def protocolStep_push(s: Vec Int, x: Int): Vec Int = {
    vecPush(s, x);
    s
}
def protocolStep_pop(s: Vec Int): Vec Int
    requires vecLen(s) > 0
= {
    let _ = vecPop(s);
    s
}
def protocolInvariant(s: Vec Int): Bool = vecLen(s) >= 0
def main(): Void = ()
"""
        add_proto("vec_direct_bmc", vec_direct_src, ["--steps", "4"])
        add_proto("vec_direct_ind", vec_direct_src, ["--induction"])

        nav_src = """
use std.vec.{Vec, vecNew, vecLen, vecPush, vecPop}
data NavState { stack: Vec Int, depth: Int }
def protocolInit(): NavState = NavState { stack: vecNew(), depth: 0 }
def protocolStep_push(s: NavState, page: Int): NavState = {
    if (page >= 0) {
        vecPush(s.stack, page);
        NavState { stack: s.stack, depth: s.depth + 1 }
    } else s
}
def protocolStep_pop(s: NavState): NavState
    requires vecLen(s.stack) > 0
= {
    let _ = vecPop(s.stack);
    NavState { stack: s.stack, depth: s.depth - 1 }
}
def protocolInvariant(s: NavState): Bool = vecLen(s.stack) == s.depth && s.depth >= 0
def main(): Void = ()
"""
        add_proto("vec_nav_bmc", nav_src, ["--steps", "4"])
        add_proto("vec_nav_ind", nav_src, ["--induction"])

        nav_bug_src = """
use std.vec.{Vec, vecNew, vecLen, vecPush, vecAt}
data NavState { stack: Vec Int, depth: Int }
def protocolInit(): NavState = NavState { stack: vecNew(), depth: 0 }
def protocolStep_push(s: NavState, page: Int): NavState = {
    vecPush(s.stack, page);
    NavState { stack: s.stack, depth: s.depth + 1 }
}
def protocolStep_peekBad(s: NavState): NavState = {
    let _ = vecAt(s.stack, 0);
    s
}
def protocolInvariant(s: NavState): Bool = vecLen(s.stack) == s.depth
def main(): Void = ()
"""
        add_proto("vec_nav_oob", nav_bug_src, ["--steps", "3"])

        vec_inv_bug_src = """
use std.vec.{Vec, vecNew, vecLen, vecPush}
def protocolInit(): Vec Int = vecNew()
def protocolStep_push(s: Vec Int, x: Int): Vec Int = {
    vecPush(s, x);
    s
}
def protocolInvariant(s: Vec Int): Bool = vecLen(s) < 2
def main(): Void = ()
"""
        add_proto("vec_inv_bug", vec_inv_bug_src, ["--steps", "4"])

        map_src = """
use std.map.{Map, mapNew, mapLen, mapContains, mapInsert, mapRemove}
data KvState { entries: Map Int Int, count: Int }
def protocolInit(): KvState = KvState { entries: mapNew(), count: 0 }
def protocolStep_put(s: KvState, k: Int, v: Int): KvState
    requires mapContains(s.entries, k) || mapLen(s.entries) < 805306368
= {
    let existed = mapContains(s.entries, k);
    mapInsert(s.entries, k, v);
    KvState { entries: s.entries, count: if (existed) s.count else s.count + 1 }
}
def protocolStep_del(s: KvState, k: Int): KvState
    requires mapLen(s.entries) > 0
= {
    let removed = mapRemove(s.entries, k);
    KvState { entries: s.entries, count: if (removed) s.count - 1 else s.count }
}
def protocolInvariant(s: KvState): Bool = mapLen(s.entries) == s.count && s.count >= 0
def main(): Void = ()
"""
        add_proto("map_kv_bmc", map_src, ["--steps", "4"])
        add_proto("map_kv_ind", map_src, ["--induction"])

        map_str_src = """
use std.map.{Map, mapNew, mapLen}
def protocolInit(): Map String Int = mapNew()
def protocolStep_noop(s: Map String Int): Map String Int = s
def protocolInvariant(s: Map String Int): Bool = mapLen(s) >= 0
def main(): Void = ()
"""
        add_proto("map_str_key", map_str_src, ["--steps", "2"])

        map_flt_src = """
use std.map.{Map, mapNew, mapLen}
use std.hash.Hash
instance Hash Float { def hash(x) = floatToBits64(x) }
def protocolInit(): Map Float Int = mapNew()
def protocolStep_noop(s: Map Float Int): Map Float Int = s
def protocolInvariant(s: Map Float Int): Bool = mapLen(s) >= 0
def main(): Void = ()
"""
        add_proto("map_flt_key", map_flt_src, ["--steps", "2"])

        map_direct_src = """
use std.map.{Map, mapNew, mapLen, mapContains, mapInsert, mapClear}
def protocolInit(): Map Int Int = mapNew()
def protocolStep_put(s: Map Int Int, k: Int, v: Int): Map Int Int
    requires mapContains(s, k) || mapLen(s) < 805306368
= {
    mapInsert(s, k, v);
    s
}
def protocolStep_clear(s: Map Int Int): Map Int Int = {
    mapClear(s);
    s
}
def protocolInvariant(s: Map Int Int): Bool = mapLen(s) >= 0
def main(): Void = ()
"""
        add_proto("map_direct_ind", map_direct_src, ["--induction"])

        dead_src = """
def protocolInit(): Int = 0
def protocolStep_inc(s: Int): Int
    requires s < 100
= s + 1
def protocolStep_dead(s: Int): Int
    requires false
= s - 1
def protocolInvariant(s: Int): Bool = s >= 0 && s <= 100
def main(): Void = ()
"""
        add_proto("vac_dead_bmc", dead_src, ["--steps", "4"])
        add_proto("vac_dead_ind", dead_src, ["--induction"])
        add_proto("vac_dead_novac", dead_src, ["--induction", "--no-vacuity"])

        unreach_src = """
def protocolInit(): Int = 0
def protocolStep_inc(s: Int): Int
    requires s < 2
= s + 1
def protocolStep_never(s: Int): Int
    requires s == 99
= 0
def protocolInvariant(s: Int): Bool = s >= 0 && s <= 2
def main(): Void = ()
"""
        add_proto("vac_unreach", unreach_src, ["--steps", "4"])

        dead_swapped = """
def protocolInit(): Int = 0
def protocolStep_dead(s: Int): Int
    requires false
= s - 1
def protocolStep_inc(s: Int): Int
    requires s < 100
= s + 1
def protocolInvariant(s: Int): Bool = s >= 0 && s <= 100
def main(): Void = ()
"""
        add_proto("vac_dead_swapped", dead_swapped, ["--steps", "4"])

        alias_specs = [
            ("vec_alias", """
use std.vec.{Vec, vecNew, vecLen, vecPush}
data State { a: Vec Int, b: Vec Int }
def protocolInit(): State = {
    let v = vecNew();
    State { a: v, b: v }
}
def protocolStep_tick(s: State): State = {
    vecPush(s.a, 1);
    s
}
def protocolInvariant(s: State): Bool = vecLen(s.b) == 0
def main(): Void = ()
""", "1"),
            ("map_alias", """
use std.map.{Map, mapNew, mapLen, mapInsert}
data State { a: Map Int Int, b: Map Int Int }
def protocolInit(): State = {
    let v = mapNew();
    State { a: v, b: v }
}
def protocolStep_tick(s: State): State = {
    mapInsert(s.a, 1, 1);
    s
}
def protocolInvariant(s: State): Bool = mapLen(s.b) == 0
def main(): Void = ()
""", "1"),
            ("alias_later", """
use std.vec.{Vec, vecNew, vecLen, vecPush, vecClear}
data State { a: Vec Int, b: Vec Int, shared: Bool }
def protocolInit(): State = State { a: vecNew(), b: vecNew(), shared: false }
def protocolStep_share(s: State): State = {
    vecClear(s.a);
    State { a: s.a, b: s.a, shared: true }
}
def protocolStep_tick(s: State): State
    requires s.shared
= {
    vecPush(s.a, 1);
    s
}
def protocolInvariant(s: State): Bool = vecLen(s.b) == 0
def main(): Void = ()
""", "2"),
        ]
        for aname, asrc, asteps in alias_specs:
            for mode_args in (["--steps", asteps], ["--induction", "--steps", asteps]):
                add_proto(f"r1_p1_1_{aname}_{asteps}_{int('--induction' in mode_args)}", asrc, mode_args)

        bad_cap_proto = """
use std.map.{Map, mapNew, mapLen, mapWithCapacity}
def protocolInit(): Map Int Int = mapNew()
def protocolStep_reserve(s: Map Int Int): Map Int Int = mapWithCapacity(805306369)
def protocolInvariant(s: Map Int Int): Bool = mapLen(s) == 0
def main(): Void = ()
"""
        for mode_args in (["--steps", "1"], ["--induction", "--steps", "1"]):
            add_proto(f"r1_p1_2_cap_{int('--induction' in mode_args)}", bad_cap_proto, mode_args)

        ok_cap_fp = str(tmp / "r1_p1_2_single.sdr")
        v4b_jobs.append({
            "id": "r1_p1_2_single",
            "file": ok_cap_fp,
            "no_project": True,
            "no_cache": True,
            "overlays": [{"path": ok_cap_fp, "content": """
use std.map.{Map, mapLen, mapWithCapacity}
verified def badCap(): Int = mapLen(mapWithCapacity(805306369))
verified def goodCap(): Int = mapLen(mapWithCapacity(16))
verified def zeroCap(): Int = mapLen(mapWithCapacity(0))
def main(): Void = ()
"""}],
        })

        add_proto("r1_p2_1_map_incons", """
use std.map.{Map, mapNew, mapLen, mapContains}
def protocolInit(): Map Int Int = mapNew()
def protocolStep_tick(s: Map Int Int, divisor: Int): Map Int Int = {
    if (mapLen(s) == 1 && mapContains(s, 0) && mapContains(s, 1)) {
        let _ = 1 / divisor;
        ()
    } else ();
    s
}
def protocolInvariant(s: Map Int Int): Bool = true
def main(): Void = ()
""", ["--induction"])

        add_proto("r1_p2_1_map_bool_incons", """
use std.map.{Map, mapNew, mapLen}
def protocolInit(): Map Bool Int = mapNew()
def protocolStep_tick(s: Map Bool Int, divisor: Int): Map Bool Int = {
    if (mapLen(s) == 3) {
        let _ = 1 / divisor;
        ()
    } else ();
    s
}
def protocolInvariant(s: Map Bool Int): Bool = true
def main(): Void = ()
""", ["--induction"])

        add_proto("r1_p2_1_map_cons_bug", """
use std.map.{Map, mapNew, mapLen, mapContains}
def protocolInit(): Map Int Int = mapNew()
def protocolStep_tick(s: Map Int Int, divisor: Int): Map Int Int = {
    if (mapLen(s) == 2 && mapContains(s, 0) && mapContains(s, 1)) {
        let _ = 1 / divisor;
        ()
    } else ();
    s
}
def protocolInvariant(s: Map Int Int): Bool = true
def main(): Void = ()
""", ["--induction"])

        exp_bound_src = """
def protocolInit(): Int = 0
def protocolStep_advance(s: Int): Int = 1
def protocolStep_finish(s: Int): Int
    requires s == 1
= 1
def protocolInvariant(s: Int): Bool = s == 0 || s == 1
def main(): Void = ()
"""
        add_proto("r1_p2_2_explicit", exp_bound_src, ["--induction", "--steps", "1"])
        add_proto("r1_p2_2_omitted", exp_bound_src, ["--induction"])

        add_proto("r2_p1_map_insert_full", """
use std.map.{Map, mapNew, mapInsert}
def protocolInit(): Map Int Int = mapNew()
def protocolStep_put(s: Map Int Int, k: Int): Map Int Int = {
    mapInsert(s, k, 1);
    s
}
def protocolInvariant(s: Map Int Int): Bool = true
def main(): Void = ()
""", ["--induction"])

        add_proto("r2_p1_map_overwrite_full", """
use std.map.{Map, mapNew, mapContains, mapInsert}
def protocolInit(): Map Int Int = mapNew()
def protocolStep_overwrite(s: Map Int Int, k: Int): Map Int Int
    requires mapContains(s, k)
= {
    mapInsert(s, k, 1);
    s
}
def protocolInvariant(s: Map Int Int): Bool = true
def main(): Void = ()
""", ["--induction", "--no-vacuity"])

        map_rem_card_src = """
use std.map.{Map, mapNew, mapLen, mapContains, mapRemove}
def protocolInit(): Map Int Int = mapNew()
def protocolStep_tick(s: Map Int Int, divisor: Int): Map Int Int = {
    let _ = mapRemove(s, 7);
    if (mapLen(s) == 1 && mapContains(s, 0) && mapContains(s, 1)) {
        let _ = 1 / divisor;
        ()
    } else ();
    s
}
def protocolInvariant(s: Map Int Int): Bool = true
def main(): Void = ()
"""
        for k_args in (["--induction", "--steps", "1"], ["--induction", "--steps", "2"]):
            add_proto(f"r2_p2_1_map_rem_{k_args[-1]}", map_rem_card_src, k_args)

        for cname, body_op in [
            ("rem", "let _ = mapRemove(s, 7);"),
            ("ins", "if (mapContains(s, 7) || mapLen(s) < 805306368) mapInsert(s, 7, 10) else ();"),
            ("noop", "()"),
        ]:
            sym_card_src = f"""
use std.map.{{Map, mapNew, mapLen, mapContains, mapRemove, mapInsert}}
def protocolInit(): Map Int Int = mapNew()
def protocolStep_tick(s: Map Int Int, x: Int, y: Int, divisor: Int): Map Int Int = {{
    {body_op}
    if (x != y && mapLen(s) == 1 && mapContains(s, x) && mapContains(s, y)) {{
        let _ = 1 / divisor;
        ()
    }} else ();
    s
}}
def protocolInvariant(s: Map Int Int): Bool = true
def main(): Void = ()
"""
            for kv in ("2", "3"):
                add_proto(f"final_p2_1_{cname}_k{kv}", sym_card_src, ["--induction", "--steps", kv])

        for nm, isrc in [
            ("imm_in_vec", """
use std.vec.{Vec, vecNew, vecLen}
def protocolInit(): Vec (ImmArray Int) = vecNew()
def protocolStep_tick(s: Vec (ImmArray Int)): Vec (ImmArray Int) = s
def protocolInvariant(s: Vec (ImmArray Int)): Bool = vecLen(s) == 0
def main(): Void = ()
"""),
            ("imm_in_map", """
use std.map.{Map, mapNew, mapLen}
def protocolInit(): Map Int (ImmArray Int) = mapNew()
def protocolStep_tick(s: Map Int (ImmArray Int)): Map Int (ImmArray Int) = s
def protocolInvariant(s: Map Int (ImmArray Int)): Bool = mapLen(s) == 0
def main(): Void = ()
"""),
        ]:
            add_proto(f"r1_p2_4_{nm}", isrc, ["--induction"])

        # Protocol `--fn` inductive-step action prioritization regression:
        # Base case passes (`x == 0`, both broken actions require `x > 0`), so 1-induction reaches
        # `runInductiveStep`:
        # 1) `--fn badB` checks `badB` before alphabetically earlier `badA` -> `failed_action == "badB"`;
        # 2) `--fn badA` checks `badA` first -> `failed_action == "badA"`;
        # 3) `--fn good` checks healthy `good` first and STILL checks remaining actions -> catches `badA`!
        prio_broken_src = """
data PrioSt { x: Int }
def protocolInit(): PrioSt = PrioSt { x: 0 }
def protocolStep_badA(s: PrioSt): PrioSt
    requires s.x > 0
= PrioSt { x: -1 }
def protocolStep_badB(s: PrioSt): PrioSt
    requires s.x > 0
= PrioSt { x: -2 }
def protocolStep_good(s: PrioSt): PrioSt = PrioSt { x: s.x }
def protocolInvariant(s: PrioSt): Bool = s.x >= 0
def main(): Void = ()
"""
        # 4) Only the LAST non-prioritized action fails (with distinct parameter signature):
        #    actions are sorted alphabetically (`good < okMid < zBadLast`), so prioritizing `good`
        #    runs phase 0 `good`, then phase 1 `okMid(s, delta)` (healthy) before reaching the
        #    final action `zBadLast(s, magic)` with exact counterexample argument `17`!
        prio_only_last_src = """
data PrioLastSt { x: Int }
def protocolInit(): PrioLastSt = PrioLastSt { x: 0 }
def protocolStep_good(s: PrioLastSt): PrioLastSt = PrioLastSt { x: s.x }
def protocolStep_okMid(s: PrioLastSt, delta: Int): PrioLastSt
    requires delta >= 0 && delta <= 10 && s.x <= 1000
= PrioLastSt { x: s.x + delta }
def protocolStep_zBadLast(s: PrioLastSt, magic: Int): PrioLastSt
    requires s.x > 0 && magic == 17
= PrioLastSt { x: -1 }
def protocolInvariant(s: PrioLastSt): Bool = s.x >= 0
def main(): Void = ()
"""
        add_proto("proto_fn_prio_badB", prio_broken_src, ["--induction", "--no-vacuity", "--fn", "badB"])
        add_proto("proto_fn_prio_badA", prio_broken_src, ["--induction", "--no-vacuity", "--fn", "badA"])
        add_proto("proto_fn_prio_sound_fallback", prio_broken_src, ["--induction", "--no-vacuity", "--fn", "good"])
        add_proto("proto_fn_prio_only_last_fails", prio_only_last_src, ["--induction", "--no-vacuity", "--fn", "good"])

        v4b_res = _run_verify_batch(sidra, z3_bin, v4b_jobs, timeout=120)

        ec, d = v4b_res["ind1_dualslot"]
        assert ec == 0 and d["ok"] is True and d["induction"] is True and d["induction_k"] == 1, d
        assert d["vacuity_checked"] is True and d["vacuous_actions"] == [], d
        assert d["obligations"][0]["reason"] == "protocol_proved_inductive" and d["obligations"][0]["verdict"] == "proved", d

        # Human-readable ∞ output check
        r_txt = run([sidra, "verify", "--no-project", "--no-cache", "--protocol", "--induction", "--solver", z3_bin, str(tmp / "ind1_dualslot.sdr")])
        assert r_txt.returncode == 0 and "VERIFIED PROTOCOL (INF)" in r_txt.stdout and "1-induction" in r_txt.stdout, (
            r_txt.returncode, r_txt.stdout, r_txt.stderr
        )

        ec, d1 = v4b_res["ind2_fail_at_1"]
        assert ec == 1 and d1["ok"] is False and d1["induction_k"] == 1 and d1["obligations"][0]["reason"] == "inductive_step_failed", d1
        assert d1["failed_action"] == "tick" and "repro_snippet" not in d1 and len(d1["protocol_counterexample"]) == 2, d1

        ec, d2 = v4b_res["ind2_pass_at_2"]
        assert ec == 0 and d2["ok"] is True and d2["induction_k"] == 2 and d2["obligations"][0]["reason"] == "protocol_proved_inductive", d2

        ec, db = v4b_res["ind_base_fail"]
        assert ec == 1 and db["ok"] is False and db["obligations"][0]["reason"] == "protocol_invariant_violated", db
        assert len(db["protocol_counterexample"]) == 3 and "repro_snippet" in db, db

        ec, dw = v4b_res["ind_weak_dual"]
        assert ec == 1 and dw["obligations"][0]["reason"] == "inductive_step_failed" and dw["failed_action"] == "moveBtoA" and "repro_snippet" not in dw, dw

        ec, dvb = v4b_res["vec_direct_bmc"]
        assert ec == 0 and dvb["ok"] is True and dvb["obligations"][0]["reason"] == "protocol_proved_bounded" and dvb["obligations"][0]["logic"] in ("QF_ABV", "QF_AUFBV"), dvb
        ec, dvi = v4b_res["vec_direct_ind"]
        assert ec == 0 and dvi["ok"] is True and dvi["obligations"][0]["reason"] == "protocol_proved_inductive" and dvi["obligations"][0]["logic"] in ("QF_LIA", "QF_ABV", "QF_AUFBV"), dvi

        ec, dnb = v4b_res["vec_nav_bmc"]
        assert ec == 0 and dnb["ok"] is True and dnb["obligations"][0]["logic"] in ("QF_ABV", "QF_AUFBV"), dnb
        ec, dni = v4b_res["vec_nav_ind"]
        assert ec == 0 and dni["ok"] is True and dni["obligations"][0]["reason"] == "protocol_proved_inductive", dni

        ec, dnbu = v4b_res["vec_nav_oob"]
        assert ec == 1 and dnbu["ok"] is False and dnbu["obligations"][0]["reason"] == "protocol_step_error", dnbu
        assert "Vec(len=0)" in json.dumps(dnbu["protocol_counterexample"]) or '"len": "0"' in json.dumps(dnbu["protocol_counterexample"]), dnbu

        ec, dvib = v4b_res["vec_inv_bug"]
        assert ec == 1 and dvib["ok"] is False and dvib["obligations"][0]["reason"] == "protocol_invariant_violated", dvib
        assert len(dvib["protocol_counterexample"]) == 3 and dvib["protocol_counterexample"][2]["state"] == {"kind": "Vec", "len": "2"}, dvib
        vec_repro_file = tmp / "vec_inv_bug_repro.sdr"
        vec_repro_file.write_text(vec_inv_bug_src.replace("def main(): Void = ()", "") + "\n" + dvib["repro_snippet"] + "\n", encoding="utf-8", newline="\n")
        rv_repro = run([sidra, "run", "--dev", "--no-project", "--no-cache", str(vec_repro_file)])
        assert rv_repro.returncode == 0 and "REPRODUCED: protocolInvariant violated at step 2" in rv_repro.stdout, (
            rv_repro.returncode, rv_repro.stdout, rv_repro.stderr
        )

        ec, dmb = v4b_res["map_kv_bmc"]
        assert ec == 0 and dmb["ok"] is True and dmb["obligations"][0]["logic"] in ("QF_ABV", "QF_AUFBV"), dmb
        ec, dmi = v4b_res["map_kv_ind"]
        assert ec == 0 and dmi["ok"] is True and dmi["obligations"][0]["reason"] == "protocol_proved_inductive", dmi

        ec, dms = v4b_res["map_str_key"]
        assert ec == 0 and dms["ok"] is True, dms
        ec, dmf0 = v4b_res["map_flt_key"]
        assert ec == 1 and dmf0["ok"] is False and dmf0["obligations"][0]["reason"] == "unmodeled_protocol_state", dmf0
        ec, dmd = v4b_res["map_direct_ind"]
        assert ec == 0 and dmd["ok"] is True and dmd["obligations"][0]["reason"] == "protocol_proved_inductive", dmd

        ec, dd_bmc = v4b_res["vac_dead_bmc"]
        assert ec == 1 and dd_bmc["ok"] is False and dd_bmc["vacuity_checked"] is True and dd_bmc["vacuous_actions"] == ["dead"], dd_bmc
        assert dd_bmc["obligations"][0]["reason"] == "vacuous_action" and "within 4 step(s)" in dd_bmc["obligations"][0]["message"], dd_bmc

        ec, dd_ind = v4b_res["vac_dead_ind"]
        assert ec == 1 and dd_ind["ok"] is False and dd_ind["vacuity_checked"] is True and dd_ind["vacuous_actions"] == ["dead"], dd_ind
        assert dd_ind["obligations"][0]["reason"] == "vacuous_action" and "within 6 step(s)" in dd_ind["obligations"][0]["message"], dd_ind

        if os.name == "posix":
            unk_wrapper = tmp / "z3_unk_depth1"
            unk_wrapper.write_text(
                f"""#!/bin/sh
out=$({json.dumps(z3_bin)} "$@")
rc=$?
smt_file=""
for a in "$@"; do smt_file="$a"; done
if [ -f "$smt_file" ] && grep -q "@@SDR_BEGIN_0@@" "$smt_file" && ! grep -q "v_proto_act_1" "$smt_file"; then
    printf '%s\\n' "$out" | awk '
        /@@SDR_CHECK_0@@/ {{ print; in_chk=1; next }}
        in_chk && ($0=="unsat" || $0=="sat") {{ print "unknown"; in_chk=0; next }}
        {{ print }}
    '
else
    printf '%s\\n' "$out"
fi
exit $rc
""",
                encoding="utf-8",
                newline="\n",
            )
            unk_wrapper.chmod(0o755)
            p_unk = tmp / "vac_dead_unk_retry.sdr"
            p_unk.write_text(dead_src, encoding="utf-8", newline="\n")
            ru_retry = run([
                sidra, "verify", "--no-project", "--no-cache", "--protocol", "--induction",
                "--json", "--solver", str(unk_wrapper), str(p_unk),
            ])
            assert ru_retry.returncode == 1, (ru_retry.stdout, ru_retry.stderr)
            du_retry = json.loads(ru_retry.stdout)
            assert du_retry["ok"] is False and du_retry["vacuity_checked"] is True and du_retry["vacuous_actions"] == ["dead"], du_retry
            assert du_retry["obligations"][0]["reason"] == "vacuous_action" and "within 6 step(s)" in du_retry["obligations"][0]["message"], du_retry

            unk_all_wrapper = tmp / "z3_unk_all_vac"
            unk_all_wrapper.write_text(
                f"""#!/bin/sh
out=$({json.dumps(z3_bin)} "$@")
rc=$?
smt_file=""
for a in "$@"; do smt_file="$a"; done
if [ -f "$smt_file" ] && grep -q "@@SDR_BEGIN_0@@" "$smt_file"; then
    printf '%s\\n' "$out" | awk '
        /@@SDR_CHECK_0@@/ {{ print; in_chk=1; next }}
        in_chk && ($0=="unsat" || $0=="sat") {{ print "unknown"; in_chk=0; next }}
        {{ print }}
    '
elif [ -f "$smt_file" ] && grep -q "v_proto_init_err_0" "$smt_file" && grep -q "v_proto_act_1" "$smt_file"; then
    printf 'unknown\\n'
else
    printf '%s\\n' "$out"
fi
exit $rc
""",
                encoding="utf-8",
                newline="\n",
            )
            unk_all_wrapper.chmod(0o755)
            p_unk_all = tmp / "vac_dead_unk_persist.sdr"
            p_unk_all.write_text(dead_src, encoding="utf-8", newline="\n")
            ru_persist = run([
                sidra, "verify", "--no-project", "--no-cache", "--protocol", "--induction",
                "--json", "--solver", str(unk_all_wrapper), str(p_unk_all),
            ])
            assert ru_persist.returncode == 1, (ru_persist.stdout, ru_persist.stderr)
            du_persist = json.loads(ru_persist.stdout)
            assert du_persist["ok"] is False and du_persist["vacuity_checked"] is True, du_persist
            assert du_persist["obligations"][0]["reason"] == "vacuity_check_unknown" and "dead" in du_persist["obligations"][0]["message"], du_persist

        ec, dd_nv = v4b_res["vac_dead_novac"]
        assert ec == 0 and dd_nv["ok"] is True and dd_nv["vacuity_checked"] is False and dd_nv["vacuous_actions"] == [], dd_nv
        assert dd_nv["obligations"][0]["reason"] == "protocol_proved_inductive", dd_nv

        ec, du = v4b_res["vac_unreach"]
        assert ec == 1 and du["vacuous_actions"] == ["never"] and du["obligations"][0]["reason"] == "vacuous_action" and "within 4 step(s)" in du["obligations"][0]["message"], du

        ec, dd_sw = v4b_res["vac_dead_swapped"]
        assert ec == 1 and dd_sw["vacuous_actions"] == dd_bmc["vacuous_actions"] and dd_sw["obligations"][0]["reason"] == dd_bmc["obligations"][0]["reason"], (dd_sw, dd_bmc)

        for aname, _asrc, asteps in alias_specs:
            for mode_args in (["--steps", asteps], ["--induction", "--steps", asteps]):
                ec, da = v4b_res[f"r1_p1_1_{aname}_{asteps}_{int('--induction' in mode_args)}"]
                assert ec == 1 and da["ok"] is False and "aliased" in da["obligations"][0]["message"], (aname, mode_args, da)

        for mode_args in (["--steps", "1"], ["--induction", "--steps", "1"]):
            ec, dc = v4b_res[f"r1_p1_2_cap_{int('--induction' in mode_args)}"]
            assert ec == 1 and dc["ok"] is False and dc["obligations"][0]["reason"] in ("protocol_step_error", "inductive_step_failed"), (mode_args, dc)
            assert "805306368" in dc["obligations"][0]["message"], (mode_args, dc)

        ec, ds_cap = v4b_res["r1_p1_2_single"]
        assert ec == 1, ds_cap
        by_fn_cap = {o["fn"]: o for o in ds_cap["obligations"] if o["kind"] == "bounds"}
        assert by_fn_cap["badCap"]["verdict"] == "refuted" and by_fn_cap["goodCap"]["verdict"] == "proved" and by_fn_cap["zeroCap"]["verdict"] == "proved", ds_cap

        ec, dmi1 = v4b_res["r1_p2_1_map_incons"]
        assert ec == 0 and dmi1["ok"] is True and dmi1["obligations"][0]["reason"] == "protocol_proved_inductive", dmi1
        ec, dmbi = v4b_res["r1_p2_1_map_bool_incons"]
        assert ec == 0 and dmbi["ok"] is True, dmbi
        ec, dmcb = v4b_res["r1_p2_1_map_cons_bug"]
        assert ec == 1 and dmcb["obligations"][0]["reason"] == "inductive_step_failed", dmcb

        ec, deb1 = v4b_res["r1_p2_2_explicit"]
        assert ec == 1 and deb1["vacuous_actions"] == ["finish"] and deb1["obligations"][0]["reason"] == "vacuous_action", deb1
        ec, deb_def = v4b_res["r1_p2_2_omitted"]
        assert ec == 0 and deb_def["ok"] is True and deb_def["vacuous_actions"] == [], deb_def

        unk_log = tmp / "z3-shallow-unk.log"
        unk_wrap = tmp / "z3-shallow-unk"
        unk_wrap.write_text(
            "#!/usr/bin/env python3\n"
            "import os, sys, subprocess\n"
            "args = sys.argv[1:]\n"
            "if '--version' in args:\n"
            "    print('mock-shallow-unk')\n"
            "    sys.exit(0)\n"
            "data = ''\n"
            "for a in args:\n"
            "    if not a.startswith('-') and os.path.isfile(a):\n"
            "        data += open(a, 'r', encoding='utf-8').read()\n"
            "is_act1 = ('v_proto_act_0 (_ bv1 32)' in data or 'v_proto_act_0 #x00000001' in data or '(= v_proto_act_0 1)' in data)\n"
            "is_shallow = is_act1 and 'v_proto_act_1' not in data and '(assert (and v_proto_steplive_0' in data\n"
            "is_deep = is_act1 and 'v_proto_act_1' in data and '(assert (or ' in data\n"
            f"if is_shallow:\n"
            f"    with open({str(unk_log)!r}, 'a', encoding='utf-8') as lf: lf.write('SHALLOW_UNKNOWN\\n')\n"
            f"    print('unknown')\n"
            f"    sys.exit(0)\n"
            f"if is_deep:\n"
            f"    with open({str(unk_log)!r}, 'a', encoding='utf-8') as lf: lf.write('DEEP_RETRY\\n')\n"
            f"r = subprocess.run([{z3_bin!r}, *args])\n"
            "sys.exit(r.returncode)\n",
            encoding="utf-8",
            newline="\n",
        )
        os.chmod(unk_wrap, 0o755)
        exp_p = tmp / "r1_p2_3_deep_retry.sdr"
        exp_p.write_text(exp_bound_src, encoding="utf-8", newline="\n")
        r_unk = run([sidra, "verify", "--no-project", "--no-cache", "--protocol", "--induction", "--json", "--solver", str(unk_wrap), str(exp_p)])
        assert r_unk.returncode == 0, (r_unk.stdout, r_unk.stderr)
        d_unk = json.loads(r_unk.stdout)
        assert d_unk["ok"] is True and d_unk["vacuity_checked"] is True and d_unk["vacuous_actions"] == [], d_unk
        unk_events = unk_log.read_text(encoding="utf-8").splitlines() if unk_log.exists() else []
        assert unk_events.count("SHALLOW_UNKNOWN") >= 1 and unk_events.count("DEEP_RETRY") >= 1, unk_events

        ec, dmf = v4b_res["r2_p1_map_insert_full"]
        assert ec == 1 and dmf["ok"] is False and dmf["obligations"][0]["reason"] == "inductive_step_failed" and "805306368" in dmf["obligations"][0]["message"], dmf
        ec, dmo = v4b_res["r2_p1_map_overwrite_full"]
        assert ec == 0 and dmo["ok"] is True and dmo["obligations"][0]["reason"] == "protocol_proved_inductive", dmo

        for kv in ("1", "2"):
            ec, drm = v4b_res[f"r2_p2_1_map_rem_{kv}"]
            assert ec == 0 and drm["ok"] is True and drm["obligations"][0]["reason"] == "protocol_proved_inductive", (kv, drm)
        for cname in ("rem", "ins", "noop"):
            for kv in ("2", "3"):
                ec, dsc = v4b_res[f"final_p2_1_{cname}_k{kv}"]
                assert ec == 0 and dsc["ok"] is True and dsc["obligations"][0]["reason"] == "protocol_proved_inductive", (cname, kv, dsc)
        for nm in ("imm_in_vec", "imm_in_map"):
            ec, di = v4b_res[f"r1_p2_4_{nm}"]
            assert ec == 1 and di["ok"] is False and di["obligations"][0]["reason"] == "unmodeled_protocol_state", (nm, di)

        for pname, want_act in (
            ("proto_fn_prio_badB", "badB"),
            ("proto_fn_prio_badA", "badA"),
            ("proto_fn_prio_sound_fallback", "badA"),
            ("proto_fn_prio_only_last_fails", "zBadLast"),
        ):
            ec, dp = v4b_res[pname]
            assert ec == 1 and dp["ok"] is False and dp["obligations"][0]["reason"] == "inductive_step_failed" and dp.get("failed_action") == want_act, (pname, want_act, dp)
        _, dp_last = v4b_res["proto_fn_prio_only_last_fails"]
        ce_last = dp_last.get("protocol_counterexample") or []
        assert len(ce_last) == 2 and ce_last[1].get("op") == "zBadLast", dp_last
        assert any(str(a) == "17" for a in (ce_last[1].get("args") or [])), dp_last

    print("PASS [verify_v4b_protocol_power]: k-induction, Vec/Map protocol state, and action vacuity checks verified")


def test_verify_v4c_real_equiv(sidra: str, runtime: str, z3_bin: str) -> None:
    """Wave V4-C regression tests:
    1. `--float-model real` (`QF_LRA`/`QF_NRA` geometric Real mode):
       - nested `maxFloat` layout/viewport clipping invariant (`QF_LRA`)
       - `lerp(a, b, t)` monotonicity & interval bounds (`QF_NRA`)
       - exact rational decimal literals (`0.1 + 0.2 == 0.3`)
       - `isFinite`/`isNaN`/`isInfinite`/`abs`/`fma` + signed `intToFloat`/`i32ToFloat`
       - division by zero still `refuted` (`div_by_zero`)
       - rational counterexample decoding (`1/3` / `-1/3`)
       - `floatToBits64`/`bits64ToFloat`/`sqrt`/non-finite fail closed (`unmodeled_expr`)
       - `--verified-opt` + `--float-model real` rejected
       - composes with `--protocol`
    2. `--equiv fastFn=specFn` (repeatable relational/differential equivalence):
       - positive: incremental layout/scroll update, records, ADTs, `Vec`, `Map`, `--float-model real`
       - positive: multiple repeatable `--equiv` pairs + `--json` schema v2
       - negative: off-by-one counterexample (`inputs`, `fast_result`, `spec_result`)
       - negative: fast path drops div-by-zero guard (`equiv_safety_violated`)
       - negative: fast path strengthens `requires` (`equiv_requires_strengthened`)
       - negative: arity/type mismatch & missing fn -> exit 1 diagnostic
       - fail-closed: aliased mutable params, ambient side effects, `assume(...)`
       - `--equiv` + `--protocol` rejected
    """
    import tempfile

    def run(cmd: list[str]) -> subprocess.CompletedProcess[str]:
        return subprocess.run(cmd, text=True, capture_output=True)

    with tempfile.TemporaryDirectory(prefix="sidra_verify_v4c_") as td:
        tmp = Path(td)

        # --- 1a. `--float-model real` geometry, nested maxFloat, lerp, exact decimals, math, casts ---
        geom_src = """
use std.math.{isFinite, isNaN, isInfinite, abs, fma}

def maxFloat(a: Float, b: Float): Float = if (a >= b) a else b
def minFloat(a: Float, b: Float): Float = if (a <= b) a else b
def clampFloat(x: Float, lo: Float, hi: Float): Float = minFloat(maxFloat(x, lo), hi)

verified def nestedViewportClip(x: Float, w: Float, pad: Float, vpW: Float): Float
    requires vpW >= 0.0 && pad >= 0.0 && w >= 0.0
    ensures r -> r >= 0.0 && r <= vpW
= {
    let inner = maxFloat(w, maxFloat(pad, 0.0));
    let clamped = clampFloat(maxFloat(x, inner - w), 0.0, vpW);
    clamped
}

verified def lerp(a: Float, b: Float, t: Float): Float
    requires t >= 0.0 && t <= 1.0 && a <= b
    ensures r -> r >= a && r <= b
= a + t * (b - a)

verified def lerpMono(a: Float, b: Float, t1: Float, t2: Float): Bool
    requires a <= b && t1 >= 0.0 && t1 <= t2 && t2 <= 1.0
    ensures r -> r
= (a + t1 * (b - a)) <= (a + t2 * (b - a))

verified def decimalExact(): Bool
    ensures r -> r
= (0.1 + 0.2) == 0.3

verified def realPredicatesAndMath(x: Float): Bool
    ensures r -> r
= isFinite(x) && !isNaN(x) && !isInfinite(x) && abs(x) >= 0.0 && fma(x, 2.0, 1.0) == (x * 2.0 + 1.0)

verified def intToFloatExact(n: Int): Float
    requires n >= -100 && n <= 100
    ensures r -> r >= -100.0 && r <= 100.0
= intToFloat(n)

def main(): Void = ()
"""
        geom_p = tmp / "geom_real.sdr"
        geom_p.write_text(geom_src, encoding="utf-8", newline="\n")
        rg = run([sidra, "verify", "--no-project", "--no-cache", "--float-model", "real", "--json", "--solver", z3_bin, str(geom_p)])
        assert rg.returncode == 0, (rg.stdout, rg.stderr)
        dg = json.loads(rg.stdout)
        assert dg["ok"] is True and dg["float_model"] == "real", dg
        logics_by_fn = {}
        for o in dg["obligations"]:
            logics_by_fn.setdefault(o["fn"], set()).add(o.get("logic"))
        assert logics_by_fn["nestedViewportClip"] & {"QF_LRA", "QF_UFLRA"}, logics_by_fn
        assert "QF_NRA" in logics_by_fn["lerp"], logics_by_fn
        assert "QF_NRA" in logics_by_fn["lerpMono"], logics_by_fn
        assert "QF_LRA" in logics_by_fn["decimalExact"], logics_by_fn

        # Default float model is `ieee`
        ri_def = run([sidra, "verify", "--no-project", "--no-cache", "--fn", "decimalExact", "--json", "--solver", z3_bin, str(geom_p)])
        di_def = json.loads(ri_def.stdout)
        assert di_def["float_model"] == "ieee", di_def

        # --- 1b. `--float-model real` div-by-zero still refuted & rational counterexample decoded ---
        div_src = """
verified def badDiv(a: Float, d: Float): Float = a / d
verified def okDiv(a: Float, d: Float): Float
    requires d != 0.0
= a / d
verified def badThird(x: Float): Bool
    ensures r -> r
= (3.0 * x) != 1.0
def main(): Void = ()
"""
        div_p = tmp / "div_real.sdr"
        div_p.write_text(div_src, encoding="utf-8", newline="\n")
        rd = run([sidra, "verify", "--no-project", "--no-cache", "--float-model", "real", "--json", "--solver", z3_bin, str(div_p)])
        assert rd.returncode == 1, (rd.stdout, rd.stderr)
        dd = json.loads(rd.stdout)
        assert dd["float_model"] == "real", dd
        by_fn_div = {}
        for o in dd["obligations"]:
            by_fn_div.setdefault(o["fn"], []).append(o)
        assert any(o["kind"] == "div_by_zero" and o["verdict"] == "refuted" for o in by_fn_div["badDiv"]), by_fn_div
        assert all(o["verdict"] == "proved" for o in by_fn_div["okDiv"]), by_fn_div
        bad_third = [o for o in by_fn_div["badThird"] if o["kind"] == "ensures"][0]
        assert bad_third["verdict"] == "refuted", bad_third
        assert bad_third["counterexample"]["x"] == "1/3", bad_third

        # --- 1c. `--float-model real` bitcasts and transcendental/sqrt fail closed ---
        unmod_src = """
use std.math.sqrt
verified def badBits(x: Float): Int
    ensures r -> r == floatToBits64(x)
= floatToBits64(x)
verified def badSqrt(x: Float): Float
    requires x >= 0.0
    ensures r -> r >= 0.0
= sqrt(x)
def main(): Void = ()
"""
        unmod_p = tmp / "unmod_real.sdr"
        unmod_p.write_text(unmod_src, encoding="utf-8", newline="\n")
        ru = run([sidra, "verify", "--no-project", "--no-cache", "--float-model", "real", "--json", "--solver", z3_bin, str(unmod_p)])
        assert ru.returncode == 1, (ru.stdout, ru.stderr)
        du = json.loads(ru.stdout)
        assert all(o["verdict"] == "unknown" and o["reason"] == "unmodeled_expr" for o in du["obligations"]), du

        # --- 1e. `--float-model real` composes with `--protocol` ---
        proto_real_src = """
def protocolInit(): Float = 0.0
def protocolStep_half(s: Float, x: Float): Float
    requires x >= 0.0 && x <= 10.0
= (s + x) * 0.5
def protocolInvariant(s: Float): Bool = s >= 0.0 && s <= 10.0
def main(): Void = ()
"""
        pr_p = tmp / "proto_real.sdr"
        pr_p.write_text(proto_real_src, encoding="utf-8", newline="\n")
        rpr = run([sidra, "verify", "--no-project", "--no-cache", "--protocol", "--induction", "--float-model", "real", "--json", "--solver", z3_bin, str(pr_p)])
        assert rpr.returncode == 0, (rpr.stdout, rpr.stderr)
        dpr = json.loads(rpr.stdout)
        assert dpr["ok"] is True and dpr["float_model"] == "real", dpr
        assert dpr["obligations"][0]["reason"] == "protocol_proved_inductive", dpr

        # --- 2a. `--equiv` positive: scalars, records, ADTs, Vec, Map, Real geometry, repeatable ---
        equiv_ok_src = """
use std.vec.{Vec, vecNew, vecPush}
use std.map.{Map, mapNew, mapInsert}

data Rect { x: Float, w: Float }
data Align { AlignStart, AlignEnd(Float) }

def clampScrollSpec(offset: Float, delta: Float, maxOff: Float): Float
    requires maxOff >= 0.0
= {
    let raw = offset + delta;
    let hi = if (raw > maxOff) maxOff else raw;
    if (hi < 0.0) 0.0 else hi
}

def clampScrollFast(offset: Float, delta: Float, maxOff: Float): Float
    requires maxOff >= 0.0
= {
    let raw = offset + delta;
    if (raw <= 0.0) 0.0
    else if (raw >= maxOff) maxOff
    else raw
}

def rectSpec(a: Rect, pad: Float): Rect = Rect { x: a.x + pad, w: a.w - (pad + pad) }
def rectFast(a: Rect, pad: Float): Rect = Rect { x: a.x + pad, w: a.w - pad - pad }

def alignSpec(flag: Bool, m: Float): Align = if (flag) AlignEnd(m + 0.0) else AlignStart
def alignFast(flag: Bool, m: Float): Align = if (!flag) AlignStart else AlignEnd(m)

def vecSpec(a: Int, b: Int): Vec Int = {
    let v = vecNew();
    vecPush(v, a);
    vecPush(v, b);
    v
}
def vecFast(a: Int, b: Int): Vec Int = {
    let v = vecNew();
    let x = a + 0;
    vecPush(v, x);
    vecPush(v, b);
    v
}

def mapSpec(k: Int, v: Int): Map Int Int = {
    let m = mapNew();
    mapInsert(m, k, v + 1);
    mapInsert(m, k, v);
    m
}
def mapFast(k: Int, v: Int): Map Int Int = {
    let m = mapNew();
    mapInsert(m, k, v);
    m
}

def main(): Void = ()
"""
        eq_ok_p = tmp / "equiv_ok.sdr"
        eq_ok_p.write_text(equiv_ok_src, encoding="utf-8", newline="\n")
        reo = run([
            sidra, "verify", "--no-project", "--no-cache", "--float-model", "real",
            "--equiv", "clampScrollFast=clampScrollSpec",
            "--equiv", "rectFast=rectSpec",
            "--equiv", "alignFast=alignSpec",
            "--equiv", "vecFast=vecSpec",
            "--equiv", "mapFast=mapSpec",
            "--json", "--solver", z3_bin, str(eq_ok_p),
        ])
        assert reo.returncode == 0, (reo.stdout, reo.stderr)
        deo = json.loads(reo.stdout)
        assert deo["ok"] is True and deo["mode"] == "equiv" and deo["float_model"] == "real", deo
        assert deo["proved"] == 5 and deo["failed"] == 0 and deo["unknown"] == 0, deo
        assert all(p["reason"] == "equiv_proved" for p in deo["pairs"]), deo

        # --- 2b. `--equiv` negative: off-by-one counterexample, dropped div-zero, stronger requires ---
        equiv_bad_src = """
def sumSpec(n: Int): Int
    requires n >= 0 && n <= 100
= n + 1
def sumFastOffByOne(n: Int): Int
    requires n >= 0 && n <= 100
= n + 2

def divSpec(a: Int, d: Int): Int = if (d == 0) 0 else a / d
def divFastUnsafe(a: Int, d: Int): Int = a / d

def reqSpec(x: Int): Int
    requires x >= 0
= x + 1
def reqFastStronger(x: Int): Int
    requires x > 0
= x + 1

def main(): Void = ()
"""
        eq_bad_p = tmp / "equiv_bad.sdr"
        eq_bad_p.write_text(equiv_bad_src, encoding="utf-8", newline="\n")
        reb = run([
            sidra, "verify", "--no-project", "--no-cache",
            "--equiv", "sumFastOffByOne=sumSpec",
            "--equiv", "divFastUnsafe=divSpec",
            "--equiv", "reqFastStronger=reqSpec",
            "--json", "--solver", z3_bin, str(eq_bad_p),
        ])
        assert reb.returncode == 1, (reb.stdout, reb.stderr)
        deb = json.loads(reb.stdout)
        assert deb["ok"] is False and deb["failed"] == 3, deb
        by_fast = {p["fast"].split(".")[-1]: p for p in deb["pairs"]}
        assert by_fast["sumFastOffByOne"]["reason"] == "equiv_counterexample", by_fast
        assert "n" in by_fast["sumFastOffByOne"]["inputs"], by_fast
        assert by_fast["sumFastOffByOne"]["fast_result"] != by_fast["sumFastOffByOne"]["spec_result"], by_fast
        assert by_fast["divFastUnsafe"]["reason"] == "equiv_safety_violated", by_fast
        assert by_fast["reqFastStronger"]["reason"] == "equiv_requires_strengthened", by_fast

        # --- 2c. `--equiv` signature mismatch & missing fn -> exit 1 diagnostic ---
        equiv_sig_src = """
def fInt(x: Int): Int = x
def fBool(x: Bool): Bool = x
def fTwo(x: Int, y: Int): Int = x + y
def main(): Void = ()
"""
        eq_sig_p = tmp / "equiv_sig.sdr"
        eq_sig_p.write_text(equiv_sig_src, encoding="utf-8", newline="\n")
        for pair in ("fInt=fBool", "fInt=fTwo", "missing=fInt"):
            rs = run([sidra, "verify", "--no-project", "--no-cache", "--equiv", pair, str(eq_sig_p)])
            assert rs.returncode == 1, (pair, rs.stdout, rs.stderr)

        # --- 2d. `--equiv` fail-closed: aliasing, ambient side effect, `assume` ---
        equiv_fc_src = """
use std.vec.{Vec, vecLen}
def aliasSpec(a: Vec Int, b: Vec Int): Int = vecLen(a) + vecLen(b)
def aliasFast(a: Vec Int, b: Vec Int): Int = vecLen(b) + vecLen(a)

def effSpec(x: Int): Int = { printLn("hi"); x }
def effFast(x: Int): Int = { printLn("hi"); x }

def assmSpec(x: Int): Int = x
def assmFast(x: Int): Int = { assume(x > 0); x }

def main(): Void = ()
"""
        eq_fc_p = tmp / "equiv_fc.sdr"
        eq_fc_p.write_text(equiv_fc_src, encoding="utf-8", newline="\n")
        rfc = run([
            sidra, "verify", "--no-project", "--no-cache",
            "--equiv", "aliasFast=aliasSpec",
            "--equiv", "effFast=effSpec",
            "--equiv", "assmFast=assmSpec",
            "--json", "--solver", z3_bin, str(eq_fc_p),
        ])
        assert rfc.returncode == 1, (rfc.stdout, rfc.stderr)
        dfc = json.loads(rfc.stdout)
        assert dfc["unknown"] == 3 and dfc["failed"] == 0 and dfc["proved"] == 0, dfc
        fc_by_fast = {p["fast"].split(".")[-1]: p for p in dfc["pairs"]}
        assert fc_by_fast["aliasFast"]["reason"] == "mutable_aliasing", fc_by_fast
        assert fc_by_fast["effFast"]["reason"] == "equiv_side_effect", fc_by_fast
        assert fc_by_fast["assmFast"]["reason"] == "equiv_assume_disallowed", fc_by_fast

        # --- 2e. `--equiv` + `--protocol` rejected ---
        r_ep = run([sidra, "verify", "--no-project", "--protocol", "--equiv", "a=b", str(eq_ok_p)])
        assert r_ep.returncode != 0, (r_ep.stdout, r_ep.stderr)

        # --- 3. Round 1 P1/P2/Nit regression tests ---
        # 3a. P1-1: unverified helper `ensures`, unguarded div helper, indirect `assume`, unmodeled `sqrt` wrapper
        p1_1_src = """
use std.math.sqrt

def bogusHelper(x: Int): Int
    ensures r -> r == x
= x + 1
def fastBogus(x: Int): Int = bogusHelper(x)
def specId(x: Int): Int = x

def divHelper(x: Int): Int = 10 / x
def fastUnsafeHelper(x: Int): Int = divHelper(x)
def fastGuardedHelper(x: Int): Int = if (x == 0) -1 else divHelper(x)
def specSafeDiv(x: Int): Int = if (x == 0) -1 else 10 / x

def assumeHelper(x: Int): Int = { assume(x > 0); x }
def fastAssumeHelper(x: Int): Int = assumeHelper(x)

def sqrtWrap(x: Float): Float = sqrt(x)
def fastSqrtWrap(x: Float): Float = sqrtWrap(x)
def specSqrtWrap(x: Float): Float = sqrtWrap(x)

def main(): Void = ()
"""
        p1_1_p = tmp / "r1_p1_1.sdr"
        p1_1_p.write_text(p1_1_src, encoding="utf-8", newline="\n")
        rp11 = run([
            sidra, "verify", "--no-project", "--no-cache", "--float-model", "real",
            "--equiv", "fastBogus=specId",
            "--equiv", "fastUnsafeHelper=specSafeDiv",
            "--equiv", "fastGuardedHelper=specSafeDiv",
            "--equiv", "fastAssumeHelper=specId",
            "--equiv", "fastSqrtWrap=specSqrtWrap",
            "--json", "--solver", z3_bin, str(p1_1_p),
        ])
        assert rp11.returncode == 1, (rp11.stdout, rp11.stderr)
        dp11 = json.loads(rp11.stdout)
        p11_by_fast = {p["fast"].split(".")[-1]: p for p in dp11["pairs"]}
        assert p11_by_fast["fastBogus"]["verdict"] == "refuted", p11_by_fast
        assert p11_by_fast["fastUnsafeHelper"]["reason"] == "equiv_safety_violated", p11_by_fast
        assert p11_by_fast["fastGuardedHelper"]["reason"] == "equiv_proved", p11_by_fast
        assert p11_by_fast["fastAssumeHelper"]["reason"] == "equiv_assume_disallowed", p11_by_fast
        assert p11_by_fast["fastSqrtWrap"]["verdict"] == "unknown", p11_by_fast

        # 3b. P1-2: self-contract checks (`spec.requires` div-zero, `fast.ensures` bogus)
        p1_2_src = """
def badReqSpec(x: Int): Int
    requires 10 / x > 0
= 7
def badReqFast(x: Int): Int
    requires 10 / x > 0
= 7

def badEnsSpec(x: Int): Int = x
def badEnsFast(x: Int): Int
    ensures r -> r == x + 1
= x

def main(): Void = ()
"""
        p1_2_p = tmp / "r1_p1_2.sdr"
        p1_2_p.write_text(p1_2_src, encoding="utf-8", newline="\n")
        rp12 = run([
            sidra, "verify", "--no-project", "--no-cache",
            "--equiv", "badReqFast=badReqSpec",
            "--equiv", "badEnsFast=badEnsSpec",
            "--json", "--solver", z3_bin, str(p1_2_p),
        ])
        assert rp12.returncode == 1, (rp12.stdout, rp12.stderr)
        dp12 = json.loads(rp12.stdout)
        p12_by_fast = {p["fast"].split(".")[-1]: p for p in dp12["pairs"]}
        assert p12_by_fast["badReqFast"]["reason"] == "spec_safety_violated", p12_by_fast
        assert p12_by_fast["badReqFast"]["inputs"].get("x") == "0", p12_by_fast
        assert p12_by_fast["badEnsFast"]["reason"] == "equiv_safety_violated", p12_by_fast

        # 3c. P1-3: Vec return aliasing vs input parameter root
        p1_3_src = """
use std.vec.{Vec, vecNew, vecLen}
def aliasRetSpec(v: Vec Int): Vec Int
    requires vecLen(v) == 0
= v
def aliasRetFast(v: Vec Int): Vec Int
    requires vecLen(v) == 0
= vecNew()
def aliasRetSame(v: Vec Int): Vec Int
    requires vecLen(v) == 0
= v
def main(): Void = ()
"""
        p1_3_p = tmp / "r1_p1_3.sdr"
        p1_3_p.write_text(p1_3_src, encoding="utf-8", newline="\n")
        rp13 = run([
            sidra, "verify", "--no-project", "--no-cache",
            "--equiv", "aliasRetFast=aliasRetSpec",
            "--equiv", "aliasRetSame=aliasRetSpec",
            "--json", "--solver", z3_bin, str(p1_3_p),
        ])
        assert rp13.returncode == 1, (rp13.stdout, rp13.stderr)
        dp13 = json.loads(rp13.stdout)
        p13_by_fast = {p["fast"].split(".")[-1]: p for p in dp13["pairs"]}
        assert p13_by_fast["aliasRetFast"]["reason"] == "equiv_counterexample", p13_by_fast
        assert "aliases" in p13_by_fast["aliasRetFast"]["spec_result"], p13_by_fast
        assert "fresh" in p13_by_fast["aliasRetFast"]["fast_result"], p13_by_fast
        assert p13_by_fast["aliasRetSame"]["reason"] == "equiv_proved", p13_by_fast

        # 3d. P1-4: String extensional equality (`__uf_strByteAt` declared)
        p1_4_src = """
def strIdFast(s: String): String = s
def strIdSpec(s: String): String = s
def strAbFast(): String = "ab"
def strAcSpec(): String = "ac"
def main(): Void = ()
"""
        p1_4_p = tmp / "r1_p1_4.sdr"
        p1_4_p.write_text(p1_4_src, encoding="utf-8", newline="\n")
        rp14 = run([
            sidra, "verify", "--no-project", "--no-cache",
            "--equiv", "strIdFast=strIdSpec",
            "--equiv", "strAbFast=strAcSpec",
            "--json", "--solver", z3_bin, str(p1_4_p),
        ])
        assert rp14.returncode == 1, (rp14.stdout, rp14.stderr)
        dp14 = json.loads(rp14.stdout)
        p14_by_fast = {p["fast"].split(".")[-1]: p for p in dp14["pairs"]}
        assert p14_by_fast["strIdFast"]["reason"] == "equiv_proved", p14_by_fast
        assert p14_by_fast["strAbFast"]["reason"] == "equiv_counterexample", p14_by_fast

        # 3e. P1-5 & Nit: Float32 Real literals, lossless widening, lossy narrowing fail-closed,
        # i32ToFloat/intToFloat/intToF32 INT_MIN, -1/3, -0.0 div, bits64ToFloat, true non-finite literal `1.0e999`, sci notation
        p1_5_src = """
verified def f32NarrowUnmodeled(): Float32
    ensures r -> r == 0.1f32
= floatToF32(0.1)

verified def f32WidenExact(): Bool
    ensures r -> r
= f32ToFloat(0.1f32) == 0.1

verified def f32DecExact(): Bool
    ensures r -> r
= (0.1f32 + 0.2f32) == 0.3f32

verified def i32MinCast(): Float
    ensures r -> r < 0.0
= i32ToFloat(-2147483648i32)

verified def i64MinCast(): Float
    ensures r -> r < 0.0
= intToFloat(-9223372036854775807 - 1)

verified def i64MinToF32Cast(): Float32
    ensures r -> r < 0.0f32
= intToF32(-9223372036854775807 - 1)

verified def sciDecExact(): Bool
    ensures r -> r
= (1.5e-2 + 2.5e-2) == 0.04

verified def negZeroDiv(): Float = 1.0 / (-0.0)

verified def negThird(x: Float): Bool
    ensures r -> r
= (3.0 * x) != -1.0

verified def badFromBits(b: Int): Float
    ensures r -> r == bits64ToFloat(b)
= bits64ToFloat(b)

verified def badOverflowLit(): Float
    ensures r -> r == r
= 1.0e999

def main(): Void = ()
"""
        p1_5_p = tmp / "r1_p1_5.sdr"
        p1_5_p.write_text(p1_5_src, encoding="utf-8", newline="\n")
        rp15 = run([sidra, "verify", "--no-project", "--no-cache", "--float-model", "real", "--json", "--solver", z3_bin, str(p1_5_p)])
        assert rp15.returncode == 1, (rp15.stdout, rp15.stderr)
        dp15 = json.loads(rp15.stdout)
        by_fn15 = {}
        for o in dp15["obligations"]:
            by_fn15.setdefault(o["fn"], []).append(o)
        assert all(o["verdict"] == "unknown" and o["reason"] == "unmodeled_expr" for o in by_fn15["f32NarrowUnmodeled"]), by_fn15
        assert all(o["verdict"] == "proved" for o in by_fn15["f32WidenExact"]), by_fn15
        assert all(o["verdict"] == "proved" for o in by_fn15["f32DecExact"]), by_fn15
        assert all(o["verdict"] == "proved" for o in by_fn15["i32MinCast"]), by_fn15
        assert all(o["verdict"] == "proved" for o in by_fn15["i64MinCast"]), by_fn15
        assert all(o["verdict"] == "proved" for o in by_fn15["i64MinToF32Cast"]), by_fn15
        assert all(o["verdict"] == "proved" for o in by_fn15["sciDecExact"]), by_fn15
        assert any(o["kind"] == "div_by_zero" and o["verdict"] == "refuted" for o in by_fn15["negZeroDiv"]), by_fn15
        nt = [o for o in by_fn15["negThird"] if o["kind"] == "ensures"][0]
        assert nt["verdict"] == "refuted" and nt["counterexample"]["x"] == "-1/3", nt
        assert all(o["verdict"] == "unknown" and o["reason"] == "unmodeled_expr" for o in by_fn15["badFromBits"]), by_fn15
        assert all(o["verdict"] == "unknown" and o["reason"] == "unmodeled_expr" for o in by_fn15["badOverflowLit"]), by_fn15

        # 3f. P2-1: structured diff witnesses for spec div-zero inputs, ADT payload, and Vec element
        p2_1_src = """
use std.vec.{Vec, vecNew, vecPush}
data Tag { A, B(Int) }

def specDivZero(x: Int): Int = 10 / x
def fastDivZero(x: Int): Int = 10 / x

def adtFast(x: Int): Tag = B(x)
def adtSpec(x: Int): Tag = B(x + 1)

def vecDiffFast(x: Int): Vec Int = { let v = vecNew(); vecPush(v, x); v }
def vecDiffSpec(x: Int): Vec Int = { let v = vecNew(); vecPush(v, x + 1); v }

def main(): Void = ()
"""
        p2_1_p = tmp / "r1_p2_1.sdr"
        p2_1_p.write_text(p2_1_src, encoding="utf-8", newline="\n")
        rp21 = run([
            sidra, "verify", "--no-project", "--no-cache",
            "--equiv", "fastDivZero=specDivZero",
            "--equiv", "adtFast=adtSpec",
            "--equiv", "vecDiffFast=vecDiffSpec",
            "--json", "--solver", z3_bin, str(p2_1_p),
        ])
        assert rp21.returncode == 1, (rp21.stdout, rp21.stderr)
        dp21 = json.loads(rp21.stdout)
        p21_by_fast = {p["fast"].split(".")[-1]: p for p in dp21["pairs"]}
        assert "B(_)" not in p21_by_fast["adtFast"]["fast_result"], p21_by_fast["adtFast"]
        assert "B(_)" not in p21_by_fast["adtFast"]["spec_result"], p21_by_fast["adtFast"]
        assert p21_by_fast["adtFast"]["fast_result"] != p21_by_fast["adtFast"]["spec_result"], p21_by_fast["adtFast"]
        assert "[0]=" in p21_by_fast["vecDiffFast"]["fast_result"], p21_by_fast["vecDiffFast"]
        assert "[0]=" in p21_by_fast["vecDiffFast"]["spec_result"], p21_by_fast["vecDiffFast"]
        assert p21_by_fast["vecDiffFast"]["fast_result"] != p21_by_fast["vecDiffFast"]["spec_result"], p21_by_fast["vecDiffFast"]

        # 3g. P2-2: `--float-model real` protocol counterexample omits native IEEE `repro_snippet`
        p2_2_src = """
def protocolInit(): Float = 0.0
def protocolStep_sum(s: Float): Float = 0.1 + 0.2
def protocolInvariant(s: Float): Bool = s != 0.3
def main(): Void = ()
"""
        p2_2_p = tmp / "r1_p2_2.sdr"
        p2_2_p.write_text(p2_2_src, encoding="utf-8", newline="\n")
        rp22 = run([sidra, "verify", "--no-project", "--no-cache", "--protocol", "--steps", "1", "--float-model", "real", "--json", "--solver", z3_bin, str(p2_2_p)])
        assert rp22.returncode == 1, (rp22.stdout, rp22.stderr)
        dp22 = json.loads(rp22.stdout)
        assert dp22["float_model"] == "real" and dp22["obligations"][0]["reason"] == "protocol_invariant_violated", dp22
        assert "repro_snippet" not in dp22 and "repro_snippet" not in dp22["obligations"][0], dp22
        assert "real" in dp22["obligations"][0]["hint"].lower(), dp22
        assert "protocol_counterexample" in dp22, dp22

        # --- 4. Round 2 regression tests (P1-1..P1-4, P2) ---
        # 4a. P1-1: unverified helper `modifies` frame condition stripped + Void helper assert & discarded sqrt
        r2_frame_src = """
use std.vec.{Vec, vecNew, vecLen, vecPush}
def badFrameHelper(v: Vec Int, a: Vec Int): Void
    modifies a
    ensures vecLen(v) == 0
= { vecPush(v, 3); () }
def frameFast(v: Vec Int): Int
    requires vecLen(v) == 0
= { let a: Vec Int = vecNew(); badFrameHelper(v, a); vecLen(v) }
def frameSpec(v: Vec Int): Int
    requires vecLen(v) == 0
= 0
def main(): Void = ()
"""
        r2_frame_p = tmp / "r2_frame.sdr"
        r2_frame_p.write_text(r2_frame_src, encoding="utf-8", newline="\n")
        rr2f = run([sidra, "verify", "--no-project", "--no-cache", "--equiv", "frameFast=frameSpec", "--json", "--solver", z3_bin, str(r2_frame_p)])
        assert rr2f.returncode == 1, (rr2f.stdout, rr2f.stderr)
        dr2f = json.loads(rr2f.stdout)
        assert dr2f["pairs"][0]["verdict"] != "proved", dr2f

        r2_void_src = """
use std.math.sqrt
def assertHelper(x: Int): Void = { assert(x != 0); () }
def assertFast(x: Int): Int = { assertHelper(x); 7 }
def assertGuarded(x: Int): Int = if (x == 0) 7 else { assertHelper(x); 7 }
def assertSpec(x: Int): Int = 7

def voidUnmodFast(x: Float): Void = { let _ = sqrt(x); () }
def voidUnmodSpec(x: Float): Void = ()
def main(): Void = ()
"""
        r2_void_p = tmp / "r2_void.sdr"
        r2_void_p.write_text(r2_void_src, encoding="utf-8", newline="\n")
        rr2v = run([
            sidra, "verify", "--no-project", "--no-cache", "--float-model", "real",
            "--equiv", "assertFast=assertSpec",
            "--equiv", "assertGuarded=assertSpec",
            "--equiv", "voidUnmodFast=voidUnmodSpec",
            "--json", "--solver", z3_bin, str(r2_void_p),
        ])
        assert rr2v.returncode == 1, (rr2v.stdout, rr2v.stderr)
        dr2v = json.loads(rr2v.stdout)
        r2v_by = {p["fast"].split(".")[-1]: p for p in dr2v["pairs"]}
        assert r2v_by["assertFast"]["reason"] == "equiv_safety_violated", r2v_by
        assert r2v_by["assertGuarded"]["reason"] == "equiv_proved", r2v_by
        assert r2v_by["voidUnmodFast"]["verdict"] == "unknown", r2v_by

        # 4b. P1-2: paired entry `decreases` check
        r2_dec_src = """
def decFast(x: Int): Int
    decreases x
= 7
def decSpec(x: Int): Int = 7
def main(): Void = ()
"""
        r2_dec_p = tmp / "r2_dec.sdr"
        r2_dec_p.write_text(r2_dec_src, encoding="utf-8", newline="\n")
        rr2d = run([sidra, "verify", "--no-project", "--no-cache", "--equiv", "decFast=decSpec", "--json", "--solver", z3_bin, str(r2_dec_p)])
        assert rr2d.returncode == 1, (rr2d.stdout, rr2d.stderr)
        dr2d = json.loads(rr2d.stdout)
        assert dr2d["pairs"][0]["reason"] == "equiv_safety_violated", dr2d
        assert "x" in dr2d["pairs"][0]["inputs"], dr2d

        # 4c. P1-3: alias mismatch on empty domain (`requires false`) is `equiv_proved`
        r2_alias_empty_src = """
use std.vec.{Vec, vecNew}
def aeFast(v: Vec Int): Vec Int
    requires false
= vecNew()
def aeSpec(v: Vec Int): Vec Int
    requires false
= v
def main(): Void = ()
"""
        r2_ae_p = tmp / "r2_ae.sdr"
        r2_ae_p.write_text(r2_alias_empty_src, encoding="utf-8", newline="\n")
        rr2a = run([sidra, "verify", "--no-project", "--no-cache", "--equiv", "aeFast=aeSpec", "--json", "--solver", z3_bin, str(r2_ae_p)])
        assert rr2a.returncode == 0, (rr2a.stdout, rr2a.stderr)
        dr2a = json.loads(rr2a.stdout)
        assert dr2a["pairs"][0]["reason"] == "equiv_proved", dr2a

        # 4d. P2: tuple element witness & mutated Vec parameter post-state witness
        r2_p2_src = """
use std.vec.{Vec, vecPush, vecLen}
def tupFast(x: Int): (Int, Int) = (x, x + 1)
def tupSpec(x: Int): (Int, Int) = (x, x + 2)

def heapFast(v: Vec Int): Int
    requires vecLen(v) == 0
= { vecPush(v, 1); 7 }
def heapSpec(v: Vec Int): Int
    requires vecLen(v) == 0
= { vecPush(v, 2); 7 }
def main(): Void = ()
"""
        r2_p2_p = tmp / "r2_p2.sdr"
        r2_p2_p.write_text(r2_p2_src, encoding="utf-8", newline="\n")
        rr2p2 = run([
            sidra, "verify", "--no-project", "--no-cache",
            "--equiv", "tupFast=tupSpec",
            "--equiv", "heapFast=heapSpec",
            "--json", "--solver", z3_bin, str(r2_p2_p),
        ])
        assert rr2p2.returncode == 1, (rr2p2.stdout, rr2p2.stderr)
        dr2p2 = json.loads(rr2p2.stdout)
        r2p2_by = {p["fast"].split(".")[-1]: p for p in dr2p2["pairs"]}
        assert r2p2_by["tupFast"]["fast_result"] and r2p2_by["tupFast"]["spec_result"], r2p2_by["tupFast"]
        assert r2p2_by["tupFast"]["fast_result"] != r2p2_by["tupFast"]["spec_result"], r2p2_by["tupFast"]
        assert "Vec(len=1, [0]=1)" in r2p2_by["heapFast"]["fast_result"], r2p2_by["heapFast"]
        assert "Vec(len=1, [0]=2)" in r2p2_by["heapFast"]["spec_result"], r2p2_by["heapFast"]

        # --- 5. Final review regressions: helper entry `decreases` & consistent witness queries ---
        r3_src = """
use std.vec.{Vec, vecNew, vecPush, vecLen}

def decHelperVal(x: Int): Int
    decreases x
= 7
def decHelperVoid(x: Int): Void
    decreases x
= ()
def callDecValFast(x: Int): Int = decHelperVal(x)
def callDecValGuarded(x: Int): Int = if (x < 0) 7 else decHelperVal(x)
def callDecVoidFast(x: Int): Int = { decHelperVoid(x); 7 }
def callDecSpec(x: Int): Int = 7

def bit0Fast(x: Int, v: Vec Int): Int
    requires vecLen(v) == 0
= { vecPush(v, 1); x }
def bit0Spec(x: Int, v: Vec Int): Int
    requires vecLen(v) == 0
= {
    if ((x & 255) == 0) vecPush(v, 2) else vecPush(v, 1);
    x + 1
}

def lenPostFast(v: Vec Int): Int
    requires vecLen(v) == 0
= { vecPush(v, 1); 7 }
def lenPostSpec(v: Vec Int): Int
    requires vecLen(v) == 0
= 7

def retVecPostFast(v: Vec Int): Vec Int
    requires vecLen(v) == 0
= { vecPush(v, 1); vecNew() }
def retVecPostSpec(v: Vec Int): Vec Int
    requires vecLen(v) == 0
= { vecPush(v, 2); vecNew() }

def main(): Void = ()
"""
        r3_p = tmp / "r3_final.sdr"
        r3_p.write_text(r3_src, encoding="utf-8", newline="\n")
        rr3 = run([
            sidra, "verify", "--no-project", "--no-cache",
            "--equiv", "callDecValFast=callDecSpec",
            "--equiv", "callDecValGuarded=callDecSpec",
            "--equiv", "callDecVoidFast=callDecSpec",
            "--equiv", "bit0Fast=bit0Spec",
            "--equiv", "lenPostFast=lenPostSpec",
            "--equiv", "retVecPostFast=retVecPostSpec",
            "--json", "--solver", z3_bin, str(r3_p),
        ])
        assert rr3.returncode == 1, (rr3.stdout, rr3.stderr)
        dr3 = json.loads(rr3.stdout)
        r3_by = {p["fast"].split(".")[-1]: p for p in dr3["pairs"]}
        assert r3_by["callDecValFast"]["reason"] == "equiv_safety_violated", r3_by["callDecValFast"]
        assert r3_by["callDecValGuarded"]["reason"] == "equiv_proved", r3_by["callDecValGuarded"]
        assert r3_by["callDecVoidFast"]["reason"] == "equiv_safety_violated", r3_by["callDecVoidFast"]
        # Consistent single-model witness: fast_result prefix matches inputs.x exactly
        b0 = r3_by["bit0Fast"]
        bx = int(b0["inputs"]["x"])
        assert b0["fast_result"].startswith(str(bx) + "; v'=Vec(len=1, [0]=1)"), b0
        assert b0["spec_result"].startswith(str(bx + 1) + "; v'=Vec(len=1, [0]=2)"), b0
        # Pure length diff & Vec-returning param post-state diff
        assert "Vec(len=1)" in r3_by["lenPostFast"]["fast_result"], r3_by["lenPostFast"]
        assert "Vec(len=0)" in r3_by["lenPostFast"]["spec_result"], r3_by["lenPostFast"]
        assert "v'=Vec(len=1, [0]=1)" in r3_by["retVecPostFast"]["fast_result"], r3_by["retVecPostFast"]
        assert "v'=Vec(len=1, [0]=2)" in r3_by["retVecPostFast"]["spec_result"], r3_by["retVecPostFast"]

    print("PASS [verify_v4c_real_equiv]: --float-model real and --equiv relational equivalence verified")


def test_verify_string_adt_and_eq(sidra: str, z3_bin: str) -> None:
    """Verify ADT match arms ignoring String payloads, String ==/!= modeling, and fail-closed boundaries."""
    with tempfile.TemporaryDirectory(prefix="sidra_verify_str_adt_") as td:
        tmp = Path(td)

        # Positive cases: ignored String payload in body/ensures, record ADT, AcpConfigConfirm, String ==/!=
        pos_src = """data Event { Click(String), Close }
data RecEvent { RClick { label: String }, RClose }
pub data AcpConfigConfirm {
    CfgConfirmed(String),
    CfgMissingCurrentValue,
    CfgMismatch(String),
}

verified def tagOf(ev: Event): Int
    ensures r -> r == (match ev { Click(_) -> 1, Close -> 0 })
= match ev {
    Click(_) -> 1,
    Close -> 0,
}

verified def tagOfUnusedBind(ev: Event): Int
    ensures r -> r == 0 || r == 1
= match ev {
    Click(s) -> 1,
    Close -> 0,
}

verified def tagOfRec(ev: RecEvent): Int
    ensures r -> r == (match ev { RClick { label: _ } -> 1, RClose -> 0 })
= match ev {
    RClick { label: _ } -> 1,
    RClose -> 0,
}

pub verified def evaluateAcpConfigConfirm(
    hasCurrentValue: Bool,
    confirmedNorm: String,
    requestedNorm: String
): AcpConfigConfirm
    ensures r -> match r {
        CfgConfirmed(_) -> hasCurrentValue && confirmedNorm != "" && confirmedNorm == requestedNorm,
        CfgMissingCurrentValue -> !hasCurrentValue || confirmedNorm == "",
        CfgMismatch(_) -> hasCurrentValue && confirmedNorm != "" && confirmedNorm != requestedNorm,
    }
=
    if (!hasCurrentValue || confirmedNorm == "") {
        CfgMissingCurrentValue
    } else if (confirmedNorm != requestedNorm) {
        CfgMismatch(confirmedNorm)
    } else {
        CfgConfirmed(confirmedNorm)
    }

verified def strEmptyEqLen(s: String): Bool
    ensures r -> r
= ((s == "") == (strLen(s) == 0)) && (("" == s) == (strLen(s) == 0))
  && ((s != "") == (strLen(s) != 0)) && (("" != s) == (strLen(s) != 0))

verified def strRefl(s: String): Bool
    ensures r -> r
= s == s

verified def strSym(a: String, b: String): Bool
    ensures r -> r
= (a == b) == (b == a)

verified def strLitEq(): Bool
    ensures r -> r
= "ab" == "ab"

verified def strLitNe(): Bool
    ensures r -> r
= "ab" != "ac"

def main(): Void = ()
"""
        pos_p = tmp / "str_adt_pos.sdr"
        pos_p.write_text(pos_src, encoding="utf-8", newline="\n")
        r_pos = run([sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(pos_p)])
        assert r_pos.returncode == 0, f"Positive String ADT / == tests failed:\n{r_pos.stdout}\n{r_pos.stderr}"
        d_pos = json.loads(r_pos.stdout)
        assert d_pos["ok"] is True and d_pos["failed"] == 0 and d_pos["unknown"] == 0, d_pos
        by_fn = {o["fn"].split(".")[-1]: o for o in d_pos["obligations"]}
        for name in (
            "tagOf",
            "tagOfUnusedBind",
            "tagOfRec",
            "evaluateAcpConfigConfirm",
            "strEmptyEqLen",
            "strRefl",
            "strSym",
            "strLitEq",
            "strLitNe",
        ):
            assert by_fn[name]["verdict"] == "proved", by_fn[name]

        # Negative soundness cases: false claims MUST be refuted
        ref_src = """data Event { Click(String), Close }

verified def badStrEq(a: String, b: String): Bool
    ensures r -> r
= a == b

verified def badStrLitEq(): Bool
    ensures r -> r
= "ab" == "ac"

verified def badEventTag(ev: Event): Int
    ensures r -> r == 1
= match ev {
    Click(_) -> 1,
    Close -> 0,
}

def main(): Void = ()
"""
        ref_p = tmp / "str_adt_ref.sdr"
        ref_p.write_text(ref_src, encoding="utf-8", newline="\n")
        r_ref = run([sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(ref_p)])
        assert r_ref.returncode == 1, f"Expected refutations:\n{r_ref.stdout}\n{r_ref.stderr}"
        d_ref = json.loads(r_ref.stdout)
        ref_by_fn = {o["fn"].split(".")[-1]: o for o in d_ref["obligations"]}
        for name in ("badStrEq", "badStrLitEq", "badEventTag"):
            assert ref_by_fn[name]["verdict"] == "refuted", ref_by_fn[name]

        # Check P1 regression cases: 64/65-byte literal ==/!=, strSlice & strConcat byte relations, and partial-literal fail-closed
        s64_a = "a" * 64
        s64_b = "a" * 63 + "b"
        s65_a = "a" * 65
        s65_b = "a" * 64 + "b"
        edge_pos_src = f"""verified def eq64(): Bool
    ensures r -> r
= "{s64_a}" == "{s64_a}"

verified def ne64(): Bool
    ensures r -> r
= "{s64_a}" != "{s64_b}"

verified def eq65(): Bool
    ensures r -> r
= "{s65_a}" == "{s65_a}"

verified def ne65(): Bool
    ensures r -> r
= "{s65_a}" != "{s65_b}"

verified def letLongNeEmpty(): Bool
    ensures r -> r
= {{
    let x = "{s65_a}";
    x != ""
}}

verified def sliceFullEq(s: String): Bool
    ensures r -> r
= strSlice(s, 0, strLen(s)) == s

verified def sliceLitEq(): Bool
    ensures r -> r
= strSlice("abcd", 1, 3) == "bc"

verified def concatRightEmpty(a: String): Bool
    ensures r -> r
= strConcat(a, "") == a

verified def concatLeftEmpty(b: String): Bool
    ensures r -> r
= strConcat("", b) == b

verified def concatLitEq(): Bool
    ensures r -> r
= strConcat("ab", "cd") == "abcd"

def main(): Void = ()
"""
        edge_pos_p = tmp / "str_edge_pos.sdr"
        edge_pos_p.write_text(edge_pos_src, encoding="utf-8", newline="\n")
        env_j1 = dict(os.environ, SIDRA_JOBS="1")
        env_j4 = dict(os.environ, SIDRA_JOBS="4")
        r_ep1 = run([sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(edge_pos_p)], env=env_j1)
        r_ep4 = run([sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(edge_pos_p)], env=env_j4)
        assert r_ep1.returncode == 0, f"String edge positive tests failed (jobs=1):\n{r_ep1.stdout}\n{r_ep1.stderr}"
        assert r_ep4.returncode == 0, f"String edge positive tests failed (jobs=4):\n{r_ep4.stdout}\n{r_ep4.stderr}"
        d_ep1 = json.loads(r_ep1.stdout)
        d_ep4 = json.loads(r_ep4.stdout)
        assert d_ep1["ok"] is True and d_ep1["failed"] == 0 and d_ep1["unknown"] == 0, d_ep1
        assert [(o["fn"], o["kind"], o["verdict"], o["reason"], o.get("logic")) for o in d_ep1["obligations"]] == [
            (o["fn"], o["kind"], o["verdict"], o["reason"], o.get("logic")) for o in d_ep4["obligations"]
        ], (d_ep1, d_ep4)

        edge_ref_src = f"""verified def badEq65(): Bool
    ensures r -> r
= "{s65_a}" == "{s65_b}"

verified def badNe65(): Bool
    ensures r -> r
= "{s65_a}" != "{s65_a}"

verified def badSliceLit(): Bool
    ensures r -> r
= strSlice("abcd", 1, 3) == "bd"

verified def badConcatLit(): Bool
    ensures r -> r
= strConcat("ab", "cd") == "abce"

verified def sameWithSuffix(suffix: String): Bool
    requires strLen(suffix) == 1
    ensures result -> result
= {{
    let first = strConcat("a", suffix);
    let second = strConcat("b", suffix);
    first == second
}}

verified def sameWithPrefix(prefix: String): Bool
    requires strLen(prefix) == 1
    ensures result -> result
= {{
    let first = strConcat(prefix, "a");
    let second = strConcat(prefix, "b");
    first == second
}}

verified def nonVacuousAfterConcat(a: String, b: String): Void
    requires strLen(a) == 2 && strLen(b) == 3
= {{
    let c = strConcat(a, b);
    let _ = strConcat("x", c);
    assert(false)
}}

verified def nonVacuousAfterSlice(s: String): Void
    requires strLen(s) == 5
= {{
    let sub = strSlice(s, 1, 4);
    let _ = strSlice(sub, 0, 2);
    assert(false)
}}

verified def nonVacuousAfterBoth(s: String): Void
    requires strLen(s) == 4
= {{
    let p = strSlice(s, 0, 2);
    let q = strSlice(s, 2, 4);
    let _ = strConcat(p, q);
    assert(false)
}}

def main(): Void = ()
"""
        edge_ref_p = tmp / "str_edge_ref.sdr"
        edge_ref_p.write_text(edge_ref_src, encoding="utf-8", newline="\n")
        r_er = run([sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(edge_ref_p)])
        assert r_er.returncode == 1, f"Expected edge refutations:\n{r_er.stdout}\n{r_er.stderr}"
        d_er = json.loads(r_er.stdout)
        er_by_fn = {}
        for o in d_er["obligations"]:
            er_by_fn.setdefault(o["fn"].split(".")[-1], []).append(o)
        for name in (
            "badEq65",
            "badNe65",
            "badSliceLit",
            "badConcatLit",
            "sameWithSuffix",
            "sameWithPrefix",
        ):
            assert any(o["verdict"] == "refuted" for o in er_by_fn[name]), er_by_fn[name]
            assert not any(o["kind"] == "ensures" and o["verdict"] == "proved" for o in er_by_fn[name]), er_by_fn[name]
        for name in (
            "nonVacuousAfterConcat",
            "nonVacuousAfterSlice",
            "nonVacuousAfterBoth",
        ):
            assert any(o["kind"] == "assert" and o["verdict"] == "refuted" for o in er_by_fn[name]), er_by_fn[name]

        edge_unk_src = f"""def mkLong(): String = "{s65_a}"

verified def letLongEq(): Bool
    ensures r -> r
= {{
    let a = "{s65_a}";
    let b = "{s65_a}";
    a == b
}}

verified def letLongSliceEq(): Bool
    ensures r -> r
= {{
    let a = "{s65_a}";
    strSlice(a, 0, 1) == "a"
}}

verified def ifBothLongEq(b: Bool): Bool
    ensures r -> r
= {{
    let x = if (b) "{s65_a}" else "{s65_a}";
    x == "{s65_a}"
}}

verified def ifLongShortEq(b: Bool): Bool
    ensures r -> r
= {{
    let x = if (b) "{s65_a}" else "short";
    if (b) x == "{s65_a}" else x == "short"
}}

verified def helperLongEq(): Bool
    ensures r -> r
= mkLong() == "{s65_a}"

verified def helperLongSelfEq(): Bool
    ensures r -> r
= mkLong() == mkLong()

verified def afterLongStillProved(s: String): Bool
    ensures r -> r
= strSlice(s, 0, strLen(s)) == s && strConcat(s, "") == s

def main(): Void = ()
"""
        edge_unk_p = tmp / "str_edge_unk.sdr"
        edge_unk_p.write_text(edge_unk_src, encoding="utf-8", newline="\n")
        r_eu = run([sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(edge_unk_p)])
        assert r_eu.returncode == 1, f"Expected edge unknowns:\n{r_eu.stdout}\n{r_eu.stderr}"
        d_eu = json.loads(r_eu.stdout)
        eu_by_fn = {}
        for o in d_eu["obligations"]:
            eu_by_fn.setdefault(o["fn"].split(".")[-1], []).append(o)
        # `letLongEq` compares two tracked literal bindings directly (`stStrLitVals`), so it now proves cleanly!
        assert all(o["verdict"] == "proved" for o in eu_by_fn["letLongEq"]), eu_by_fn["letLongEq"]
        for name in ("letLongSliceEq", "ifBothLongEq", "ifLongShortEq", "helperLongEq"):
            assert any(o["verdict"] == "unknown" and o["reason"] == "unmodeled_expr" for o in eu_by_fn[name]), eu_by_fn[name]
            assert all(o["verdict"] != "refuted" for o in eu_by_fn[name]), eu_by_fn[name]
        assert all(o["verdict"] != "refuted" for o in eu_by_fn["helperLongSelfEq"]), eu_by_fn["helperLongSelfEq"]
        assert all(o["verdict"] == "proved" for o in eu_by_fn["afterLongStillProved"]), eu_by_fn["afterLongStillProved"]

        # Fail-closed cases: literal String pattern & unmodeled payload operation stay `unknown`
        unk_src = """data Event { Click(String), Close }

def unmodeledStrOp(s: String): Bool = {
    let i = cell 0;
    let found = cell false;
    while (@i < strLen(s)) {
        if (strByteAt(s, @i) == 65) { found <- true };
        i <- @i + 1
    };
    @found
}

verified def strLitPat(ev: Event): Int
    ensures r -> r >= 0
= match ev {
    Click("a") -> 1,
    Click(_) -> 2,
    Close -> 0,
}

verified def useUnmodeledPayload(ev: Event): Bool
    ensures r -> r == true
= match ev {
    Click(s) -> unmodeledStrOp(s),
    Close -> true,
}

def main(): Void = ()
"""
        unk_p = tmp / "str_adt_unk.sdr"
        unk_p.write_text(unk_src, encoding="utf-8", newline="\n")
        r_unk = run([sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(unk_p)])
        assert r_unk.returncode == 1, f"Expected unknowns:\n{r_unk.stdout}\n{r_unk.stderr}"
        d_unk = json.loads(r_unk.stdout)
        unk_by_fn = {}
        for o in d_unk["obligations"]:
            unk_by_fn.setdefault(o["fn"].split(".")[-1], []).append(o)
        assert any(o["verdict"] == "unknown" and o["reason"] == "unmodeled_expr" for o in unk_by_fn["strLitPat"]), unk_by_fn["strLitPat"]
        assert any(o["verdict"] == "refuted" for o in unk_by_fn["useUnmodeledPayload"]), unk_by_fn["useUnmodeledPayload"]

        # PR #398 R1 regressions:
        # 1) Unmodeled String producers (intToStr, f-string interpolation, strTrim, pub callee)
        #    MUST fail closed to `unknown` rather than emitting spurious counterexamples.
        partial_src = """use std.str.intToStr
use std.str.strTrim

pub def greet(): String = "hello"

verified def intToStrEq(x: Int): Bool
    ensures r -> r
= intToStr(x) == intToStr(x)

verified def interpEq(x: Int): Bool
    ensures r -> r
= f"v{x}" == f"v{x}"

verified def trimLit(): Bool
    ensures r -> r
= strTrim("  a ") == "a"

verified def pubCallee(): Bool
    ensures r -> r
= greet() == "hello"

verified def boolToStrEq(b: Bool): Bool
    ensures r -> r
= (if (b) "true" else "false") == (if (b) "true" else "false")

verified def unrelatedLong(a: String, b: String): Bool
    requires a == b
    ensures r -> r
= {
    let msg = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    let _ = strLen(msg);
    b == a
}

verified def intToStrNeEmpty(x: Int): Bool
    ensures r -> r
= intToStr(x) != ""

def main(): Void = ()
"""
        partial_p = tmp / "str_r1_partial.sdr"
        partial_p.write_text(partial_src, encoding="utf-8", newline="\n")
        r_par = run([sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(partial_p)])
        assert r_par.returncode == 1, f"Expected unknown verdicts for partial strings:\n{r_par.stdout}\n{r_par.stderr}"
        d_par = json.loads(r_par.stdout)
        par_by_fn = {}
        for o in d_par["obligations"]:
            par_by_fn.setdefault(o["fn"].split(".")[-1], []).append(o)
        for name in ("intToStrEq", "interpEq", "trimLit", "pubCallee", "intToStrNeEmpty"):
            assert any(o["verdict"] == "unknown" and o["reason"] == "unmodeled_expr" for o in par_by_fn[name]), par_by_fn[name]
            assert all(o["verdict"] != "refuted" for o in par_by_fn[name]), par_by_fn[name]
        for name in ("boolToStrEq", "unrelatedLong"):
            assert all(o["verdict"] == "proved" for o in par_by_fn[name]), par_by_fn[name]

        # 2) Unbounded concat/slice overflow proofs (strLen(h) <= 2^47 well-formedness)
        ovf_src = """verified def concatSelfLen(a: String): Bool
    ensures r -> r
= strConcat(a, a) != "" || a == ""

verified def concatPrefix(a: String, b: String): Bool
    ensures r -> r
= strSlice(strConcat(a, b), 0, strLen(a)) == a

def main(): Void = ()
"""
        ovf_p = tmp / "str_r1_overflow.sdr"
        ovf_p.write_text(ovf_src, encoding="utf-8", newline="\n")
        r_ovf = run([sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(ovf_p)])
        assert r_ovf.returncode == 0, f"Expected overflow-free concat/slice proofs:\n{r_ovf.stdout}\n{r_ovf.stderr}"
        d_ovf = json.loads(r_ovf.stdout)
        assert d_ovf["ok"] is True and d_ovf["failed"] == 0 and d_ovf["unknown"] == 0, d_ovf

        # 3) Soundness probes (sound.sdr): every false claim MUST be refuted
        sound_src = """verified def badCommute(a: String, b: String): Bool
    ensures r -> r
= strConcat(a, b) == strConcat(b, a)

verified def badSliceShift(s: String): Bool
    requires strLen(s) >= 3
    ensures r -> r
= strSlice(s, 1, 3) == strSlice(s, 0, 2)

verified def badUtf8Len(): Bool
    ensures r -> r
= strLen("é") == 1

verified def badConcatNe(a: String): Bool
    ensures r -> r
= strConcat(a, "x") != strConcat(a, "x")

verified def badCellStr(b: Bool): Bool
    ensures r -> r
= {
    let c = cell "a";
    if (b) { c <- "b" };
    @c == "a"
}

verified def badEmptyNe(s: String): Bool
    ensures r -> r
= strConcat(s, "") != ""

verified def badSliceEmpty(s: String): Bool
    requires strLen(s) >= 1
    ensures r -> r
= strSlice(s, 0, 1) == ""

verified def badOptNe(a: String): Bool
    ensures r -> r
= Some(a) != Some(a)

verified def okReqNonVacuous(s: String, t: String): Void
    requires s == t && s != ""
= assert(false)

def main(): Void = ()
"""
        sound_p = tmp / "str_r1_sound.sdr"
        sound_p.write_text(sound_src, encoding="utf-8", newline="\n")
        r_snd = run([sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(sound_p)])
        assert r_snd.returncode == 1, f"Expected soundness refutations:\n{r_snd.stdout}\n{r_snd.stderr}"
        d_snd = json.loads(r_snd.stdout)
        snd_by_fn = {}
        for o in d_snd["obligations"]:
            snd_by_fn.setdefault(o["fn"].split(".")[-1], []).append(o)
        for name in (
            "badCommute",
            "badSliceShift",
            "badUtf8Len",
            "badConcatNe",
            "badEmptyNe",
            "badSliceEmpty",
            "badOptNe",
            "okReqNonVacuous",
        ):
            assert any(o["verdict"] == "refuted" for o in snd_by_fn[name]), snd_by_fn[name]
            assert not any(o["kind"] in ("ensures", "assert") and o["verdict"] == "proved" for o in snd_by_fn[name]), snd_by_fn[name]
        assert any(o["verdict"] == "unknown" for o in snd_by_fn["badCellStr"]), snd_by_fn["badCellStr"]
        assert not any(o["verdict"] == "proved" for o in snd_by_fn["badCellStr"]), snd_by_fn["badCellStr"]

    print("PASS [verify_string_adt_and_eq]: ignored String ADT payloads, String ==/!=, and fail-closed boundaries verified")


def test_verify_map_newtype_and_string_keys(sidra: str, runtime: str, z3_bin: str) -> None:
    with tempfile.TemporaryDirectory(prefix="sidra_verify_map_keys_") as td:
        tmp = Path(td)
        batch_jobs: list[dict] = []
        written_files: dict[str, Path] = {}

        def add_verify_job(name: str, src: str, extra: list[str] | None = None, write_disk: bool = False) -> Path:
            p = tmp / f"{name}.sdr"
            job: dict = {"id": name, "file": str(p), "no_project": True, "no_cache": True}
            if write_disk:
                p.write_text(src, encoding="utf-8", newline="\n")
                written_files[name] = p
            else:
                job["overlays"] = [{"path": str(p), "content": src}]
            if extra:
                job = _apply_cli_flags_to_batch_job(job, extra)
            batch_jobs.append(job)
            return p

        # 1) Transparent Newtype keys (`SymId`, `FactId`, nested `OuterId`, `Name(String)`)
        #    plus order-independence (FactId declared before SymId in second variant).
        for variant, decls in (
            (
                "order_ab",
                "pub data SymId(Int) : Eq\n"
                "instance Hash SymId { def hash(SymId(v)) = hash(v) }\n"
                "pub data FactId(Int) : Eq\n"
                "instance Hash FactId { def hash(FactId(v)) = hash(v) }\n",
            ),
            (
                "order_ba",
                "pub data FactId(Int) : Eq\n"
                "instance Hash FactId { def hash(FactId(v)) = hash(v) }\n"
                "pub data SymId(Int) : Eq\n"
                "instance Hash SymId { def hash(SymId(v)) = hash(v) }\n",
            ),
        ):
            src = (
                "use std.map.{Map, mapNew, mapLen, mapContains, mapGet, mapInsert, mapRemove, mapClear}\n"
                "use std.hash.{Hash, hash}\n"
                "use std.option.{Some, None}\n"
                + decls
                + "pub data OuterId(SymId) : Eq\n"
                "instance Hash OuterId { def hash(OuterId(s)) = hash(s) }\n"
                "pub data Name(String) : Eq\n"
                "instance Hash Name { def hash(Name(s)) = hash(s) }\n"
                "verified def symIdRoundtrip(a: SymId, b: SymId): Bool\n"
                "    requires a != b\n"
                "    ensures r -> r\n"
                "= {\n"
                "    let m: Map SymId Int = mapNew();\n"
                "    mapInsert(m, a, 11);\n"
                "    mapInsert(m, b, 22);\n"
                "    let v1 = match mapGet(m, a) { Some(v) -> v, None -> -1 };\n"
                "    let v2 = match mapGet(m, b) { Some(v) -> v, None -> -1 };\n"
                "    let rem = mapRemove(m, a);\n"
                "    mapLen(m) == 1 && rem && v1 == 11 && v2 == 22 && !mapContains(m, a)\n"
                "}\n"
                "verified def distinctNewtypeMaps(s: SymId, f: FactId): Bool\n"
                "    ensures r -> r\n"
                "= {\n"
                "    let ms: Map SymId Int = mapNew();\n"
                "    let mf: Map FactId Int = mapNew();\n"
                "    mapInsert(ms, s, 1);\n"
                "    mapInsert(mf, f, 2);\n"
                "    let ok1 = match mapGet(ms, s) { Some(v) -> v == 1, None -> false };\n"
                "    let ok2 = match mapGet(mf, f) { Some(v) -> v == 2, None -> false };\n"
                "    mapClear(ms);\n"
                "    ok1 && ok2 && mapLen(ms) == 0 && mapLen(mf) == 1\n"
                "}\n"
                "verified def nestedNewtypeKey(x: Int): Bool\n"
                "    ensures r -> r\n"
                "= {\n"
                "    let m: Map OuterId Int = mapNew();\n"
                "    mapInsert(m, OuterId(SymId(x)), 9);\n"
                "    match mapGet(m, OuterId(SymId(x))) { Some(v) -> v == 9, None -> false }\n"
                "}\n"
                "verified def nameNewtypeDistinct(): Bool\n"
                "    ensures r -> r\n"
                "= {\n"
                "    let m: Map Name Int = mapNew();\n"
                "    mapInsert(m, Name(\"alpha\"), 1);\n"
                "    mapInsert(m, Name(\"beta\"), 2);\n"
                "    mapInsert(m, Name(\"alpha\"), 3);\n"
                "    let va = match mapGet(m, Name(\"alpha\")) { Some(v) -> v, None -> -1 };\n"
                "    let vb = match mapGet(m, Name(\"beta\")) { Some(v) -> v, None -> -1 };\n"
                "    mapLen(m) == 2 && va == 3 && vb == 2 && !mapContains(m, Name(\"gamma\"))\n"
                "}\n"
                "def main(): Void = {\n"
                "    assert(symIdRoundtrip(SymId(1), SymId(2)));\n"
                "    assert(distinctNewtypeMaps(SymId(7), FactId(7)));\n"
                "    assert(nestedNewtypeKey(5));\n"
                "    assert(nameNewtypeDistinct());\n"
                "    printLn(\"OK\")\n"
                "}\n"
            )
            add_verify_job(f"newtype_ok_{variant}", src, write_disk=(variant == "order_ab"))

        # 2) `Map String Int` positive proofs (literals, >64B literals, concat/slice, conditional eq, branches, incomplete reflexivity)
        str_ok_src = """
use std.map.{Map, mapNew, mapLen, mapContains, mapGet, mapInsert, mapRemove}
use std.hash.{Hash, hash}
use std.option.{Some, None}
use std.str.intToStr

verified def strLitDistinctAndOverwrite(): Bool
    ensures r -> r
= {
    let m: Map String Int = mapNew();
    mapInsert(m, "foo", 1);
    mapInsert(m, "bar", 2);
    mapInsert(m, "foo", 3);
    let vf = match mapGet(m, "foo") { Some(v) -> v, None -> -1 };
    let vb = match mapGet(m, "bar") { Some(v) -> v, None -> -1 };
    let vg = match mapGet(m, "baz") { Some(_) -> 1, None -> 0 };
    mapLen(m) == 2 && vf == 3 && vb == 2 && vg == 0
}

verified def strLongLitExact(): Bool
    ensures r -> r
= {
    let l1 = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_1";
    let l2 = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_2";
    let l1b = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_1";
    let m: Map String Int = mapNew();
    mapInsert(m, l1, 10);
    mapInsert(m, l2, 20);
    let v1 = match mapGet(m, l1b) { Some(v) -> v, None -> -1 };
    mapLen(m) == 2 && v1 == 10
}

verified def strConcatSliceKey(): Bool
    ensures r -> r
= {
    let m: Map String Int = mapNew();
    mapInsert(m, strConcat("ab", "cd"), 77);
    let v1 = match mapGet(m, "abcd") { Some(v) -> v, None -> -1 };
    let v2 = match mapGet(m, strSlice("xxabcdyy", 2, 6)) { Some(v) -> v, None -> -1 };
    v1 == 77 && v2 == 77
}

verified def strParamEq(s1: String, s2: String): Bool
    requires s1 == s2
    ensures r -> r
= {
    let m: Map String Int = mapNew();
    mapInsert(m, s1, 42);
    match mapGet(m, s2) { Some(v) -> v == 42, None -> false }
}

verified def strBranchInsert(c: Bool): Bool
    ensures r -> r
= {
    let m: Map String Int = mapNew();
    if (c) { mapInsert(m, "k", 1) } else { mapInsert(m, "k", 2) };
    mapContains(m, "k") && mapLen(m) == 1
}

verified def strIncompleteReflexive(x: Int): Bool
    ensures r -> r
= {
    let k = intToStr(x);
    let m: Map String Int = mapNew();
    mapInsert(m, k, 5);
    let had = mapContains(m, k);
    let rem = mapRemove(m, k);
    had && rem && mapLen(m) == 0
}

verified def branchElseDropsKeyCongruence(m: Map String Int, k1: String, c: Bool): Bool
    requires mapContains(m, k1)
    ensures r -> r
= {
    if (c) { mapInsert(m, k1, 2) } else { () };
    mapContains(m, k1)
}

verified def branchThenInsertOnlyCheckAlias(c: Bool, k1: String, k2: String): Bool
    requires k1 == k2
    ensures r -> r
= {
    let m: Map String Int = mapNew();
    if (c) { mapInsert(m, k1, 2) } else { () };
    !c || mapContains(m, k2)
}

pub data NameP2(String) : Eq
instance Hash NameP2 { def hash(NameP2(s)) = hash(s) }

verified def nameEqCong(a: NameP2, b: NameP2): Bool
    requires a == b
    ensures r -> r
= {
    let m: Map NameP2 Int = mapNew();
    mapInsert(m, a, 9);
    match mapGet(m, b) { Some(v) -> v == 9, None -> false }
}

def main(): Void = {
    assert(strLitDistinctAndOverwrite());
    assert(strLongLitExact());
    assert(strConcatSliceKey());
    assert(strParamEq("hi", "hi"));
    assert(strBranchInsert(true));
    assert(strBranchInsert(false));
    assert(strIncompleteReflexive(123));
    let m0: Map String Int = mapNew();
    mapInsert(m0, "k1", 1);
    assert(branchElseDropsKeyCongruence(m0, "k1", true));
    assert(branchElseDropsKeyCongruence(m0, "k1", false));
    assert(branchThenInsertOnlyCheckAlias(true, "x", "x"));
    assert(branchThenInsertOnlyCheckAlias(false, "x", "x"));
    assert(nameEqCong(NameP2("alpha"), NameP2("alpha")));
    printLn("OK")
}
"""
        add_verify_job("str_map_ok", str_ok_src, write_disk=True)

        # 3) Negative tests: real shadowing/missing-key/distinct-literal/incomplete-key refutations
        neg_src = """
use std.map.{Map, mapNew, mapLen, mapContains, mapGet, mapInsert}
use std.hash.{Hash, hash}
use std.option.{Some, None}
use std.str.intToStr

pub data SymId(Int) : Eq
instance Hash SymId { def hash(SymId(v)) = hash(v) }

verified def badShadowedOverwrite(): Bool
    ensures r -> r
= {
    let m: Map String Int = mapNew();
    mapInsert(m, "a", 1);
    mapInsert(m, "a", 2);
    match mapGet(m, "a") { Some(v) -> v == 1, None -> false }
}

verified def badDistinctLen(a: String, b: String): Bool
    ensures r -> r
= {
    let m: Map String Int = mapNew();
    mapInsert(m, a, 1);
    mapInsert(m, b, 2);
    mapLen(m) == 2
}

verified def badLitAlias(): Bool
    ensures r -> r
= {
    let m: Map String Int = mapNew();
    mapInsert(m, "foo", 1);
    mapContains(m, "bar")
}

verified def badSymIdMissing(a: SymId, b: SymId): Bool
    ensures r -> r
= {
    let m: Map SymId Int = mapNew();
    mapInsert(m, a, 1);
    mapContains(m, b)
}

verified def badIncompleteCross(x: Int, s: String): Bool
    ensures r -> r
= {
    let m: Map String Int = mapNew();
    mapInsert(m, intToStr(x), 1);
    mapContains(m, s)
}

def main(): Void = ()
"""
        add_verify_job("map_neg", neg_src)

        # 4) Soundness: custom non-bijective Eq & impure Hash on Newtypes MUST fail closed!
        bad_eq_src = """
use std.map.{Map, mapNew, mapContains, mapInsert}
use std.hash.{Hash, hash}
data BadEqId(Int)
instance Eq BadEqId { def (==)(BadEqId(a), BadEqId(b)) = (a & 1) == (b & 1) }
instance Hash BadEqId { def hash(BadEqId(v)) = hash(v & 1) }
verified def badEqNoFalseProof(): Bool
    ensures r -> r
= {
    let m: Map BadEqId Int = mapNew();
    mapInsert(m, BadEqId(0), 10);
    !mapContains(m, BadEqId(2))
}
def main(): Void = ()
"""
        add_verify_job("bad_eq_newtype", bad_eq_src)

        bad_hash_src = """
use std.map.{Map, mapNew, mapContains, mapInsert}
use std.hash.{Hash, hash}
data ImpureHashId(Int) : Eq
def hits: Cell Int = cell 0
instance Hash ImpureHashId { def hash(ImpureHashId(v)) = { hits <- @hits + 1; hash(v) } }
verified def badHashNoFalseProof(): Bool
    ensures r -> r
= {
    let m: Map ImpureHashId Int = mapNew();
    mapInsert(m, ImpureHashId(1), 10);
    mapContains(m, ImpureHashId(1))
}
def main(): Void = ()
"""
        add_verify_job("bad_hash_newtype", bad_hash_src)

        # P1-1 regressions: impure Eq, multi-let impure Hash, and trapping Hash (div-zero / strByteAt) MUST fail closed
        impure_eq_src = """
use std.map.{Map, mapNew, mapContains, mapInsert}
use std.hash.{Hash, hash}
data ImpureEqId(Int)
def hits: Cell Int = cell 0
instance Eq ImpureEqId { def (==)(ImpureEqId(a), ImpureEqId(b)) = { hits <- @hits + 1; a == b } }
instance Hash ImpureEqId { def hash(ImpureEqId(v)) = hash(v) }
verified def impureEqNoFalseProof(): Bool
    ensures r -> r
= {
    let m: Map ImpureEqId Int = mapNew();
    mapInsert(m, ImpureEqId(1), 10);
    mapContains(m, ImpureEqId(1))
}
def main(): Void = ()
"""
        add_verify_job("impure_eq_newtype", impure_eq_src)

        multilet_hash_src = """
use std.map.{Map, mapNew, mapContains, mapInsert}
use std.hash.{Hash, hash}
data MultiLetHashId(Int) : Eq
def hits: Cell Int = cell 0
instance Hash MultiLetHashId {
    def hash(MultiLetHashId(v)) = {
        let t = { hits <- @hits + 1; hash(v) };
        let u = t + 1;
        u
    }
}
verified def multiLetHashNoFalseProof(): Bool
    ensures r -> r
= {
    let m: Map MultiLetHashId Int = mapNew();
    mapInsert(m, MultiLetHashId(1), 10);
    mapContains(m, MultiLetHashId(1))
}
def main(): Void = ()
"""
        add_verify_job("multilet_hash_newtype", multilet_hash_src)

        divzero_hash_src = """
use std.map.{Map, mapNew, mapContains, mapInsert}
use std.hash.Hash
data DivZeroId(Int) : Eq
instance Hash DivZeroId { def hash(DivZeroId(v)) = 1 / v }
verified def divZeroHashNoFalseProof(): Bool
    ensures r -> r
= {
    let m: Map DivZeroId Int = mapNew();
    mapInsert(m, DivZeroId(0), 10);
    mapContains(m, DivZeroId(0))
}
def main(): Void = ()
"""
        add_verify_job("divzero_hash_newtype", divzero_hash_src)

        strbyte_hash_src = """
use std.map.{Map, mapNew, mapContains, mapInsert}
use std.hash.Hash
data StrByteHashId(Int) : Eq
instance Hash StrByteHashId { def hash(StrByteHashId(v)) = strByteAt("x", v) }
verified def strByteHashNoFalseProof(): Bool
    ensures r -> r
= {
    let m: Map StrByteHashId Int = mapNew();
    mapInsert(m, StrByteHashId(5), 10);
    mapContains(m, StrByteHashId(5))
}
def main(): Void = ()
"""
        add_verify_job("strbyte_hash_newtype", strbyte_hash_src)

        # 5) Symbol table `--protocol --induction` (both valid proof & buggy counterexample)
        symtab_ok_src = """
use std.map.{Map, mapNew, mapLen, mapContains, mapInsert, mapRemove}
use std.hash.{Hash, hash}

pub data SymId(Int) : Eq
instance Hash SymId { def hash(SymId(v)) = hash(v) }

data SymTab {
    byName: Map String SymId,
    count: Int,
}

def protocolInit(): SymTab = SymTab { byName: mapNew(), count: 0 }

def protocolStep_define(s: SymTab, name: String, id: SymId): SymTab
    requires mapContains(s.byName, name) || mapLen(s.byName) < 805306368
= {
    let existed = mapContains(s.byName, name);
    mapInsert(s.byName, name, id);
    SymTab { byName: s.byName, count: if (existed) s.count else s.count + 1 }
}

def protocolStep_undef(s: SymTab, name: String): SymTab
    requires mapLen(s.byName) > 0
= {
    let removed = mapRemove(s.byName, name);
    SymTab { byName: s.byName, count: if (removed) s.count - 1 else s.count }
}

def protocolInvariant(s: SymTab): Bool =
    mapLen(s.byName) == s.count && s.count >= 0

def main(): Void = ()
"""
        add_verify_job("symtab_proto_ind", symtab_ok_src, ["--protocol", "--induction"])

        # Buggy symbol table (increments count even when shadowing existing name)
        symtab_bug_src = symtab_ok_src.replace(
            "count: if (existed) s.count else s.count + 1",
            "count: s.count + 1",
        ).replace("let existed = mapContains(s.byName, name);\n    ", "")
        symtab_bug_p = tmp / "symtab_proto_bug.sdr"
        symtab_bug_p.write_text(symtab_bug_src, encoding="utf-8", newline="\n")
        batch_jobs.append({"id": "symtab_proto_bug", "file": str(symtab_bug_p), "no_project": True, "no_cache": True, "protocol": True, "induction": True})
        batch_jobs.append({"id": "symtab_proto_bug_bmc", "file": str(symtab_bug_p), "no_project": True, "no_cache": True, "protocol": True, "steps": 2})

        # 6) Cross-function `--equiv` with `Map String Int` (cross-key congruence linking)
        equiv_src = """
use std.map.{Map, mapNew, mapLen, mapInsert, mapContains}

def fastPut(m: Map String Int): Void
    requires mapContains(m, "ab") || mapLen(m) < 805306368
= mapInsert(m, "ab", 7)

def specPut(m: Map String Int): Void
    requires mapContains(m, "ab") || mapLen(m) < 805306368
= mapInsert(m, strConcat("a", "b"), 7)

def badPut(m: Map String Int): Void
    requires mapContains(m, "ab") || mapLen(m) < 805306368
= mapInsert(m, "cd", 7)

def main(): Void = ()
"""
        equiv_p = tmp / "str_map_equiv.sdr"
        equiv_p.write_text(equiv_src, encoding="utf-8", newline="\n")
        batch_jobs.append({"id": "str_map_equiv_ok", "file": str(equiv_p), "no_project": True, "no_cache": True, "equiv": ["fastPut=specPut"]})
        batch_jobs.append({"id": "str_map_equiv_bad", "file": str(equiv_p), "no_project": True, "no_cache": True, "equiv": ["fastPut=badPut"]})

        res = _run_verify_batch(sidra, z3_bin, batch_jobs)

        for variant in ("order_ab", "order_ba"):
            ec, d = res[f"newtype_ok_{variant}"]
            assert ec == 0 and d["ok"] is True and d["failed"] == 0 and d["unknown"] == 0, (variant, d)
        r_run = run([sidra, "run", "--no-project", "--no-cache", "--contracts=check", str(written_files["newtype_ok_order_ab"])])
        assert r_run.returncode == 0 and r_run.stdout.strip() == "OK", (r_run.stdout, r_run.stderr)

        ec_sok, d_sok = res["str_map_ok"]
        assert ec_sok == 0 and d_sok["ok"] is True and d_sok["failed"] == 0 and d_sok["unknown"] == 0, d_sok
        r_sok_run = run([sidra, "run", "--no-project", "--no-cache", "--contracts=check", str(written_files["str_map_ok"])])
        assert r_sok_run.returncode == 0 and r_sok_run.stdout.strip() == "OK", (r_sok_run.stdout, r_sok_run.stderr)

        ec_neg, d_neg = res["map_neg"]
        assert ec_neg == 1 and d_neg["ok"] is False, d_neg
        neg_by_fn = {}
        for o in d_neg["obligations"]:
            neg_by_fn.setdefault(o["fn"].split(".")[-1], []).append(o)
        for nm in ("badShadowedOverwrite", "badDistinctLen", "badLitAlias", "badSymIdMissing", "badIncompleteCross"):
            assert any(o["verdict"] == "refuted" for o in neg_by_fn[nm]), (nm, neg_by_fn[nm])
            assert not any(o["kind"] == "ensures" and o["verdict"] == "proved" for o in neg_by_fn[nm]), (nm, neg_by_fn[nm])

        for jid in ("bad_eq_newtype", "bad_hash_newtype", "impure_eq_newtype", "multilet_hash_newtype", "divzero_hash_newtype", "strbyte_hash_newtype"):
            ec_b, d_b = res[jid]
            assert (
                ec_b == 1
                and d_b["ok"] is False
                and d_b["proved"] == 0
                and any(o["verdict"] in ("refuted", "unknown") for o in d_b["obligations"])
            ), (jid, d_b)

        # Also verify `sidra check` rejects impure Hash Newtype in `requires`!
        bad_hash_req = tmp / "bad_hash_req.sdr"
        bad_hash_req.write_text(
            "use std.map.{Map, mapContains}\n"
            "use std.hash.{Hash, hash}\n"
            "data ImpureReqId(Int) : Eq\n"
            "def hits: Cell Int = cell 0\n"
            "instance Hash ImpureReqId { def hash(ImpureReqId(v)) = { hits <- @hits + 1; hash(v) } }\n"
            "verified def f(m: Map ImpureReqId Int): Void requires mapContains(m, ImpureReqId(1)) = ()\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_bhr = run([sidra, "check", "--no-project", "--no-cache", str(bad_hash_req)])
        assert r_bhr.returncode != 0, (r_bhr.stdout, r_bhr.stderr)

        # P2-2 regression: generalized `instance Hash a` with impure body rejected in `requires`
        gen_hash_req = tmp / "gen_hash_req.sdr"
        gen_hash_req.write_text(
            "use std.map.{Map, mapContains}\n"
            "use std.hash.Hash\n"
            "data GenId(Int) : Eq\n"
            "def hits: Cell Int = cell 0\n"
            "instance Hash a { def hash(_: a) = { hits <- @hits + 1; 0 } }\n"
            "verified def f(m: Map GenId Int): Void requires mapContains(m, GenId(1)) = ()\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_ghr = run([sidra, "check", "--no-project", "--no-cache", str(gen_hash_req)])
        assert r_ghr.returncode != 0, (r_ghr.stdout, r_ghr.stderr)

        # P1-3 regression: cold + warm `.sdri` cache consistency for `std.hash.hashString` in `requires`
        cache_dir = tmp / "str_hash_cache_proj"
        (cache_dir / "src").mkdir(parents=True, exist_ok=True)
        (cache_dir / "sidra.toml").write_text(
            '[package]\nname = "str_hash_cache_proj"\nversion = "0.1.0"\n',
            encoding="utf-8",
            newline="\n",
        )
        (cache_dir / "src" / "helper.sdr").write_text(
            "use std.map.{Map, mapContains}\n"
            "use std.hash.Hash\n"
            "pub def hasKey(m: Map String Int, k: String): Bool\n"
            "    requires mapContains(m, k)\n"
            "= true\n",
            encoding="utf-8",
            newline="\n",
        )
        cache_main = cache_dir / "src" / "main.sdr"
        cache_main.write_text(
            "use std.map.{Map, mapNew, mapContains, mapInsert}\n"
            "use std.hash.Hash\n"
            "use helper.hasKey\n"
            "pub def useHasKey(m: Map String Int, k: String): Bool\n"
            "    requires mapContains(m, k)\n"
            "= hasKey(m, k)\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        sidra_abs = str(Path(sidra).resolve())
        r_hc1 = run([sidra_abs, "check"], cwd=cache_dir)
        assert r_hc1.returncode == 0, (r_hc1.stdout, r_hc1.stderr)
        # Modify `main.sdr` so `sidra check` rechecks `main` against the warm `.sdri` cache of `std.hash` & `helper`.
        cache_main.write_text(
            "use std.map.{Map, mapNew, mapContains, mapInsert}\n"
            "use std.hash.Hash\n"
            "use helper.hasKey\n"
            "pub def useHasKey(m: Map String Int, k: String): Bool\n"
            "    requires mapContains(m, k)\n"
            "= hasKey(m, k)\n"
            "pub def useHasKey2(m: Map String Int, k: String): Bool\n"
            "    requires mapContains(m, k)\n"
            "= mapContains(m, k)\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_hc2 = run([sidra_abs, "check"], cwd=cache_dir)
        assert r_hc2.returncode == 0, (r_hc2.stdout, r_hc2.stderr)

        ec_st, d_st = res["symtab_proto_ind"]
        assert ec_st == 0 and d_st["ok"] is True, d_st
        assert d_st["obligations"][0]["reason"] == "protocol_proved_inductive", d_st

        ec_stb, d_stb = res["symtab_proto_bug"]
        assert ec_stb == 1 and d_stb["ok"] is False, d_stb
        assert d_stb["obligations"][0]["reason"] == "inductive_step_failed", d_stb
        assert d_stb.get("protocol_counterexample"), d_stb
        assert d_stb["obligations"][0].get("protocol_counterexample"), d_stb

        # P1-4 regression: BMC counterexample for `String`-keyed protocol decodes `protocol_counterexample` AND runnable `repro_snippet`
        ec_bmc, d_stb_bmc = res["symtab_proto_bug_bmc"]
        assert ec_bmc == 1 and d_stb_bmc["ok"] is False, d_stb_bmc
        ce_steps = d_stb_bmc.get("protocol_counterexample") or []
        assert ce_steps, d_stb_bmc
        define_keys = [st["args"][0] for st in ce_steps if st.get("op") == "define" and st.get("args")]
        assert len(define_keys) >= 2 and define_keys[0] == define_keys[1], (define_keys, ce_steps)
        repro_bmc = d_stb_bmc.get("repro_snippet", "")
        assert repro_bmc and repro_bmc.count("protocolStep_define") >= 2, repro_bmc
        repro_src = symtab_bug_src.replace("def main(): Void = ()", repro_bmc)
        repro_file = tmp / "symtab_proto_bug_repro.sdr"
        repro_file.write_text(repro_src, encoding="utf-8", newline="\n")
        r_repro = run([sidra, "run", "--no-project", "--no-cache", str(repro_file)])
        assert r_repro.returncode == 0 and "REPRODUCED:" in r_repro.stdout and "protocolInvariant violated" in r_repro.stdout, (
            r_repro.stdout, r_repro.stderr
        )

        ec_eq_ok, d_eq_ok = res["str_map_equiv_ok"]
        assert ec_eq_ok == 0 and d_eq_ok["ok"] is True, d_eq_ok
        ec_eq_bad, d_eq_bad = res["str_map_equiv_bad"]
        assert ec_eq_bad == 1 and d_eq_bad["ok"] is False, d_eq_bad
        assert any(o["verdict"] == "refuted" for o in d_eq_bad["obligations"]), d_eq_bad

    print("PASS [verify_map_newtype_and_string_keys]: transparent Newtype keys, Map String congruence, soundness, and symbol table protocol verified")


def test_verify_bound_adt(sidra: str, runtime: str, z3_bin: str) -> None:
    """Test P1-5: `sidra verify --bound-adt D` bounded recursive ADT counterexample search."""
    with tempfile.TemporaryDirectory(prefix="sidra_verify_bound_adt_") as td:
        tmp = Path(td)

        def verify_json(name: str, src: str, extra_args: list[str] | None = None):
            p = tmp / f"{name}.sdr"
            p.write_text(src, encoding="utf-8", newline="\n")
            cmd = [sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin]
            if extra_args:
                cmd.extend(extra_args)
            cmd.append(str(p))
            r = run(cmd)
            return r, json.loads(r.stdout), p

        def verify_text(name: str, src: str, extra_args: list[str] | None = None):
            p = tmp / f"{name}.sdr"
            p.write_text(src, encoding="utf-8", newline="\n")
            cmd = [sidra, "verify", "--no-project", "--no-cache", "--solver", z3_bin]
            if extra_args:
                cmd.extend(extra_args)
            cmd.append(str(p))
            return run(cmd)

        def materialize_ce(expr: str) -> str:
            import re
            return re.sub(r"(?<![A-Za-z0-9_])_(?![A-Za-z0-9_])", "0", expr)

        def run_repro(name: str, src_with_main: str):
            p = tmp / f"{name}.sdr"
            p.write_text(src_with_main, encoding="utf-8", newline="\n")
            return run([sidra, "run", "--no-project", "--no-cache", "--contracts=check", "--runtime", runtime, str(p)])

        # 1) CLI validation & TCB guards
        simple_p = tmp / "cli_simple.sdr"
        simple_p.write_text("verified def okInt(x: Int): Int\n    ensures r -> r == x\n= x\ndef main(): Void = ()\n", encoding="utf-8", newline="\n")
        for bad_args in [
            ["verify", "--bound-adt", "0", str(simple_p)],
            ["verify", "--bound-adt", "-1", str(simple_p)],
            ["verify", "--bound-adt", "9", str(simple_p)],
            ["verify", "--bound-adt", "abc", str(simple_p)],
            ["verify", "--bound-adt", str(simple_p)],
            ["verify", "--bound-adt=0", str(simple_p)],
            ["verify", "--bound-adt", "3", "--protocol", str(simple_p)],
            ["build", "--bound-adt", "3", str(simple_p)],
        ]:
            rb = run([sidra, "--no-project", *bad_args])
            assert rb.returncode != 0, f"Expected CLI error for {bad_args}, got 0: {rb.stdout}\n{rb.stderr}"

        # 2) Non-recursive `Int` function with `--bound-adt 3` stays unbounded `proved`
        r_nr, d_nr, _ = verify_json("nonrec_int", "verified def idInt(x: Int): Int\n    ensures r -> r == x\n= x\ndef main(): Void = ()\n", ["--bound-adt", "3"])
        assert r_nr.returncode == 0 and d_nr["ok"] is True, d_nr
        assert d_nr["bound_adt"] == 3 and d_nr["proved"] >= 1 and d_nr["proved_bounded"] == 0, d_nr
        assert all(o["verdict"] == "proved" for o in d_nr["obligations"]), d_nr

        # 3) Regular `verified def` on recursive `List Int`:
        #    - Default (no `--bound-adt`) fails closed (`unknown` or non-proved)
        #    - `--bound-adt 3` reports strictly `proved_bounded` (JSON + text), never `proved`
        list_len_src = """
data MyList {
    MyNil,
    MyCons(Int, MyList),
}

verified def myLen(xs: MyList): Int
    ensures r -> r >= 0
= match xs {
    MyNil -> 0,
    MyCons(_, rest) -> 1 + myLen(rest),
}

def main(): Void = ()
"""
        r_def, d_def, _ = verify_json("list_len_default", list_len_src)
        assert r_def.returncode == 1 and d_def["ok"] is False, d_def
        assert d_def["proved_bounded"] == 0 and d_def["bound_adt"] == 0, d_def

        r_bd, d_bd, _ = verify_json("list_len_bounded", list_len_src, ["--bound-adt", "3"])
        assert r_bd.returncode == 0 and d_bd["ok"] is True, d_bd
        assert d_bd["bound_adt"] == 3 and d_bd["proved"] == 0 and d_bd["proved_bounded"] >= 1, d_bd
        assert all(o["status"] == "proved_bounded" and o["verdict"] == "proved_bounded" and o["reason"] == "bounded_adt_exhaustive" for o in d_bd["obligations"]), d_bd
        assert d_bd["fn_summaries"][0]["verdict"] == "proved_bounded", d_bd
        r_bd_txt = verify_text("list_len_bounded_txt", list_len_src, ["--bound-adt", "3"])
        assert r_bd_txt.returncode == 0 and "BOUNDED" in r_bd_txt.stdout and "proved_bounded" in r_bd_txt.stdout, (r_bd_txt.stdout, r_bd_txt.stderr)

        # 4) `--equiv` on `List Int`: default fails closed; `--bound-adt 3` proves bounded & catches drift (reproduced natively)
        list_equiv_src = """
use std.str.intToStr

data MyList {
    MyNil,
    MyCons(Int, MyList),
}

def lenSpec(xs: MyList): Int = match xs {
    MyNil -> 0,
    MyCons(_, r) -> 1 + lenSpec(r),
}

def lenFast(xs: MyList): Int = match xs {
    MyNil -> 0,
    MyCons(_, MyCons(_, r)) -> 2 + lenFast(r),
    MyCons(_, r) -> 1 + lenFast(r),
}

def lenBuggy(xs: MyList): Int = match xs {
    MyNil -> 0,
    MyCons(_, MyCons(_, MyCons(_, r))) -> 2 + lenBuggy(r),
    MyCons(_, r) -> 1 + lenBuggy(r),
}

def main(): Void = ()
"""
        r_eq_def, d_eq_def, _ = verify_json("list_equiv_default", list_equiv_src, ["--equiv", "lenFast=lenSpec"])
        assert r_eq_def.returncode == 1 and d_eq_def["ok"] is False and d_eq_def["unknown"] >= 1, d_eq_def

        r_eq_ok, d_eq_ok, _ = verify_json("list_equiv_ok", list_equiv_src, ["--bound-adt", "3", "--equiv", "lenFast=lenSpec"])
        assert r_eq_ok.returncode == 0 and d_eq_ok["ok"] is True, d_eq_ok
        assert d_eq_ok["bound_adt"] == 3 and d_eq_ok["proved"] == 0 and d_eq_ok["proved_bounded"] == 1, d_eq_ok
        assert d_eq_ok["pairs"][0]["verdict"] == "proved_bounded" and d_eq_ok["pairs"][0]["reason"] == "bounded_adt_exhaustive", d_eq_ok

        r_eq_ok_txt = verify_text("list_equiv_ok_txt", list_equiv_src, ["--bound-adt", "3", "--equiv", "lenFast=lenSpec"])
        assert r_eq_ok_txt.returncode == 0 and "BOUNDED" in r_eq_ok_txt.stdout and "proved_bounded" in r_eq_ok_txt.stdout, (r_eq_ok_txt.stdout, r_eq_ok_txt.stderr)

        # Drift ONLY appears at depth >= 3! At depth 2 `lenBuggy == lenSpec` is `proved_bounded`; at depth 3 it is `refuted`!
        r_eq_d2, d_eq_d2, _ = verify_json("list_equiv_d2", list_equiv_src, ["--bound-adt", "2", "--equiv", "lenBuggy=lenSpec"])
        assert r_eq_d2.returncode == 0 and d_eq_d2["ok"] is True and d_eq_d2["proved_bounded"] == 1, d_eq_d2

        r_eq_d3, d_eq_d3, _ = verify_json("list_equiv_d3", list_equiv_src, ["--bound-adt", "3", "--equiv", "lenBuggy=lenSpec"])
        assert r_eq_d3.returncode == 1 and d_eq_d3["ok"] is False and d_eq_d3["failed"] == 1, d_eq_d3
        p_d3 = d_eq_d3["pairs"][0]
        assert p_d3["verdict"] == "refuted" and p_d3["reason"] == "equiv_counterexample", p_d3
        ce_xs = p_d3["inputs"]["xs"]
        assert "MyCons" in ce_xs and ce_xs.count("MyCons") >= 3, p_d3
        # Reproduce exact counterexample natively with `--contracts=check`
        repro_list_src = list_equiv_src.replace(
            "def main(): Void = ()",
            f"def main(): Void = {{\n    let xs = {materialize_ce(ce_xs)};\n    let f = lenBuggy(xs);\n    let s = lenSpec(xs);\n    printLn(intToStr(f) + \"!=\" + intToStr(s));\n    if (f != s) printLn(\"REPRODUCED\")\n}}",
        )
        rr_list = run_repro("list_equiv_repro", repro_list_src)
        assert rr_list.returncode == 0 and "REPRODUCED" in rr_list.stdout, (rr_list.stdout, rr_list.stderr)

        # 5) `--equiv` on recursive AST `Expr`: detects subtle simplification drift & reproduces natively
        expr_equiv_src = """
data Expr {
    Lit(Int),
    Neg(Expr),
    Add(Expr, Expr),
}

def evalExpr(e: Expr): Int = match e {
    Lit(n) -> n,
    Neg(x) -> 0 - evalExpr(x),
    Add(a, b) -> evalExpr(a) + evalExpr(b),
}

def evalOptOk(e: Expr): Int = match e {
    Lit(n) -> n,
    Neg(Neg(x)) -> evalOptOk(x),
    Neg(x) -> 0 - evalOptOk(x),
    Add(Lit(0), b) -> evalOptOk(b),
    Add(a, b) -> evalOptOk(a) + evalOptOk(b),
}

def evalOptBug(e: Expr): Int = match e {
    Lit(n) -> n,
    Neg(Add(a, b)) -> (0 - evalOptBug(a)) + evalOptBug(b),
    Neg(x) -> 0 - evalOptBug(x),
    Add(a, b) -> evalOptBug(a) + evalOptBug(b),
}

def main(): Void = ()
"""
        r_ex_ok, d_ex_ok, _ = verify_json("expr_equiv_ok", expr_equiv_src, ["--bound-adt", "2", "--timeout", "60000", "--equiv", "evalOptOk=evalExpr"])
        assert r_ex_ok.returncode == 0 and d_ex_ok["ok"] is True and d_ex_ok["proved_bounded"] == 1, d_ex_ok

        r_ex_bad, d_ex_bad, _ = verify_json("expr_equiv_bad", expr_equiv_src, ["--bound-adt", "3", "--equiv", "evalOptBug=evalExpr"])
        assert r_ex_bad.returncode == 1 and d_ex_bad["ok"] is False and d_ex_bad["failed"] == 1, d_ex_bad
        ce_e = d_ex_bad["pairs"][0]["inputs"]["e"]
        assert "Neg(" in ce_e and "Add(" in ce_e, d_ex_bad
        repro_expr_src = expr_equiv_src.replace(
            "def main(): Void = ()",
            f"def main(): Void = {{\n    let e = {materialize_ce(ce_e)};\n    if (evalOptBug(e) != evalExpr(e)) printLn(\"REPRODUCED\")\n}}",
        )
        rr_expr = run_repro("expr_equiv_repro", repro_expr_src)
        assert rr_expr.returncode == 0 and "REPRODUCED" in rr_expr.stdout, (rr_expr.stdout, rr_expr.stderr)

        # 6) PR #396-style nested recursive `Type` with `List Type`: catches subtle rule drift at depth 3!
        ty_equiv_src = """
data TyList {
    TyNil,
    TyCons(Ty, TyList),
}

data Ty {
    TyInt,
    TyVar(Int),
    TyArr(Ty, Ty),
    TyApp(Int, TyList),
}

def matchArgsSpec(xs: TyList, ys: TyList): Bool = match (xs, ys) {
    (TyNil, TyNil) -> true,
    (TyCons(x, xr), TyCons(y, yr)) -> matchSpec(x, y) && matchArgsSpec(xr, yr),
    _ -> false,
}

def matchSpec(a: Ty, b: Ty): Bool = match (a, b) {
    (TyInt, TyInt) -> true,
    (TyVar(i), TyVar(j)) -> i == j,
    (TyArr(a1, a2), TyArr(b1, b2)) -> matchSpec(a1, b1) && matchSpec(a2, b2),
    (TyApp(h1, as1), TyApp(h2, as2)) -> h1 == h2 && matchArgsSpec(as1, as2),
    _ -> false,
}

def matchArgsFast(xs: TyList, ys: TyList): Bool = match (xs, ys) {
    (TyNil, TyNil) -> true,
    (TyCons(x, xr), TyCons(y, yr)) -> matchFast(x, y) && matchArgsFast(xr, yr),
    _ -> false,
}

def matchFast(a: Ty, b: Ty): Bool = match (a, b) {
    (TyInt, TyInt) -> true,
    (TyVar(i), TyVar(j)) -> i == j,
    (TyArr(a1, a2), TyArr(b1, b2)) -> matchFast(a1, b1) && matchFast(a2, b2),
    // Subtle drift: forgets to compare arrow result type inside nested `TyApp`!
    (TyApp(h1, TyCons(TyArr(p1, _), TyNil)), TyApp(h2, TyCons(TyArr(p2, _), TyNil))) -> h1 == h2 && matchFast(p1, p2),
    (TyApp(h1, as1), TyApp(h2, as2)) -> h1 == h2 && matchArgsFast(as1, as2),
    _ -> false,
}

def main(): Void = ()
"""
        r_ty_bad, d_ty_bad, _ = verify_json("type_equiv_bad", ty_equiv_src, ["--bound-adt", "3", "--equiv", "matchFast=matchSpec"])
        assert r_ty_bad.returncode == 1 and d_ty_bad["ok"] is False and d_ty_bad["failed"] == 1, d_ty_bad
        p_ty = d_ty_bad["pairs"][0]
        assert p_ty["verdict"] == "refuted" and p_ty["reason"] == "equiv_counterexample", p_ty
        ce_a = p_ty["inputs"]["a"]
        ce_b = p_ty["inputs"]["b"]
        assert "TyApp(" in ce_a and "TyArr(" in ce_a, p_ty
        repro_ty_src = ty_equiv_src.replace(
            "def main(): Void = ()",
            f"def main(): Void = {{\n    let a = {materialize_ce(ce_a)};\n    let b = {materialize_ce(ce_b)};\n    if (matchFast(a, b) != matchSpec(a, b)) printLn(\"REPRODUCED\")\n}}",
        )
        rr_ty = run_repro("type_equiv_repro", repro_ty_src)
        assert rr_ty.returncode == 0 and "REPRODUCED" in rr_ty.stdout, (rr_ty.stdout, rr_ty.stderr)

        # 7) Returning recursive ADT (`Expr -> Expr`) in `--equiv`
        expr_ret_src = """
data Expr {
    Lit(Int),
    Neg(Expr),
    Add(Expr, Expr),
}

def simpSpec(e: Expr): Expr = match e {
    Lit(n) -> Lit(n),
    Neg(x) -> Neg(simpSpec(x)),
    Add(a, b) -> Add(simpSpec(a), simpSpec(b)),
}

def simpOk(e: Expr): Expr = match e {
    Lit(n) -> Lit(n),
    Neg(x) -> Neg(simpOk(x)),
    Add(a, b) -> Add(simpOk(a), simpOk(b)),
}

def simpBug(e: Expr): Expr = match e {
    Lit(n) -> Lit(n),
    Neg(Lit(n)) -> Lit(n),
    Neg(x) -> Neg(simpBug(x)),
    Add(a, b) -> Add(simpBug(a), simpBug(b)),
}

def main(): Void = ()
"""
        r_er_ok, d_er_ok, _ = verify_json("expr_ret_ok", expr_ret_src, ["--bound-adt", "2", "--equiv", "simpOk=simpSpec"])
        assert r_er_ok.returncode == 0 and d_er_ok["ok"] is True and d_er_ok["proved_bounded"] == 1, d_er_ok

        r_er_bad, d_er_bad, _ = verify_json("expr_ret_bad", expr_ret_src, ["--bound-adt", "2", "--equiv", "simpBug=simpSpec"])
        assert r_er_bad.returncode == 1 and d_er_bad["ok"] is False and d_er_bad["failed"] == 1, d_er_bad
        assert d_er_bad["pairs"][0]["verdict"] == "refuted", d_er_bad

        # 8) Fail-closed negative cases (must return `unknown`, never vacuous `proved_bounded`!)
        stream_src = """
data Stream {
    Stream(Int, Stream),
}

verified def headStream(s: Stream): Int
    ensures r -> r > 0
= match s {
    Stream(h, _) -> h,
}

def main(): Void = ()
"""
        r_st, d_st, _ = verify_json("stream_uninhabited", stream_src, ["--bound-adt", "3"])
        assert r_st.returncode == 1 and d_st["ok"] is False and d_st["proved_bounded"] == 0, d_st

        spin_src = """
data MyList {
    MyNil,
    MyCons(Int, MyList),
}

verified def spin(xs: MyList): Int
    ensures r -> r >= 0
= match xs {
    MyNil -> 0,
    MyCons(_, _) -> 1 + spin(xs),
}

def main(): Void = ()
"""
        r_sp, d_sp, _ = verify_json("spin_nonterm", spin_src, ["--bound-adt", "3"])
        assert r_sp.returncode == 1 and d_sp["ok"] is False and d_sp["proved_bounded"] == 0 and d_sp["unknown"] >= 1, d_sp

        nonreg_src = """
data Bad a {
    Done,
    More(Bad (a, a)),
}

def idBadA(x: Bad Int): Bad Int = match x {
    Done -> Done,
    More(y) -> More(y),
}

def idBadB(x: Bad Int): Bad Int = x

def main(): Void = ()
"""
        r_nrg, d_nrg, _ = verify_json("nonreg_adt", nonreg_src, ["--bound-adt", "3", "--equiv", "idBadA=idBadB"])
        assert r_nrg.returncode == 1 and d_nrg["ok"] is False and d_nrg["proved_bounded"] == 0, d_nrg

        # 9) P1-1 regression: constructed/merged outputs exceeding input height D MUST NOT be clamped to D
        wrap_cons_src = """
data MyList {
    MyNil,
    MyCons(Int, MyList),
}

def wrapCons(flag: Bool, xs: MyList): MyList =
    if (flag) MyCons(0, xs) else xs

def isLen3(xs: MyList): Bool = match xs {
    MyCons(_, MyCons(_, MyCons(_, MyNil))) -> true,
    _ -> false,
}

verified def wrapCanReachLen3(flag: Bool, xs: MyList): Bool
    ensures r -> !r
= isLen3(wrapCons(flag, xs))

def wrapConsFast(flag: Bool, xs: MyList): MyList =
    if (flag) MyCons(0, xs) else xs

def wrapConsBug(flag: Bool, xs: MyList): MyList =
    if (flag) MyCons(0, MyCons(1, xs)) else xs

def main(): Void = ()
"""
        # At bound-adt 2, input xs can be MyCons(_, MyCons(_, MyNil)) (len 2), so wrapCons(true, xs) has len 3!
        # Must refute `!r`, never silently clamp wrapCons output to depth 2 and fake proved_bounded!
        r_wc, d_wc, _ = verify_json("p1_1_wrap_cons", wrap_cons_src, ["--bound-adt", "2"])
        assert r_wc.returncode == 1 and d_wc["ok"] is False and d_wc["failed"] == 1 and d_wc["proved_bounded"] == 0, d_wc
        r_wce_ok, d_wce_ok, _ = verify_json("p1_1_wrap_equiv_ok", wrap_cons_src, ["--bound-adt", "2", "--equiv", "wrapConsFast=wrapCons"])
        assert r_wce_ok.returncode == 0 and d_wce_ok["ok"] is True and d_wce_ok["proved_bounded"] == 1, d_wce_ok
        r_wce_bad, d_wce_bad, _ = verify_json("p1_1_wrap_equiv_bad", wrap_cons_src, ["--bound-adt", "2", "--equiv", "wrapConsBug=wrapCons"])
        assert r_wce_bad.returncode == 1 and d_wce_bad["ok"] is False and d_wce_bad["failed"] == 1, d_wce_bad

        # Also check Option-wrapped constructed output doesn't clamp inner MyList to D
        opt_wrap_src = """
use std.option.{Option, Some, None}

data MyList {
    MyNil,
    MyCons(Int, MyList),
}

def wrapOpt(xs: MyList): Option MyList = Some(MyCons(0, xs))

verified def optWrapNotLen3(xs: MyList): Bool
    ensures r -> !r
= match wrapOpt(xs) {
    None -> false,
    Some(MyCons(_, MyCons(_, MyCons(_, MyNil)))) -> true,
    Some(_) -> false,
}

def main(): Void = ()
"""
        r_ow, d_ow, _ = verify_json("p1_1_opt_wrap", opt_wrap_src, ["--bound-adt", "2"])
        assert r_ow.returncode == 1 and d_ow["ok"] is False and d_ow["failed"] == 1 and d_ow["proved_bounded"] == 0, d_ow

        # 10) P1-2 regression: non-recursive wrappers around uninhabited `Stream` must fail closed
        opt_stream_src = """
use std.option.{Option, Some, None}

data Stream {
    Stream(Int, Stream),
}

verified def headOpt(o: Option Stream): Int
    ensures r -> r > 0
= match o {
    None -> 1,
    Some(Stream(h, _)) -> h,
}

def main(): Void = ()
"""
        r_os, d_os, _ = verify_json("p1_2_opt_stream", opt_stream_src, ["--bound-adt", "3"])
        assert r_os.returncode == 1 and d_os["ok"] is False and d_os["proved_bounded"] == 0, d_os

        box_stream_src = """
data Stream {
    Stream(Int, Stream),
}

data Box {
    Box(Stream),
}

verified def headBox(b: Box): Int
    ensures r -> r > 0
= match b {
    Box(Stream(h, _)) -> h,
}

def main(): Void = ()
"""
        r_bs, d_bs, _ = verify_json("p1_2_box_stream", box_stream_src, ["--bound-adt", "3"])
        assert r_bs.returncode == 1 and d_bs["ok"] is False and d_bs["proved_bounded"] == 0, d_bs

        cell_stream_src = """
data Stream {
    Stream(Int, Stream),
}

def cellA(c: Cell Stream): Int = match cellGet(c) {
    Stream(h, _) -> h,
}

def cellB(c: Cell Stream): Int = match cellGet(c) {
    Stream(h, _) -> h,
}

def main(): Void = ()
"""
        r_cs, d_cs, _ = verify_json("p1_2_cell_stream", cell_stream_src, ["--bound-adt", "3", "--equiv", "cellA=cellB"])
        assert r_cs.returncode == 1 and d_cs["ok"] is False and d_cs["proved_bounded"] == 0, d_cs

        opt_stream_eq_src = """
use std.option.{Option, Some, None}

data Stream {
    Stream(Int, Stream),
}

def optA(o: Option Stream): Int = match o {
    None -> 0,
    Some(Stream(h, _)) -> h,
}

def optB(o: Option Stream): Int = match o {
    None -> 0,
    Some(Stream(h, _)) -> h,
}

def main(): Void = ()
"""
        r_ose, d_ose, _ = verify_json("p1_2_opt_stream_equiv", opt_stream_eq_src, ["--bound-adt", "3", "--equiv", "optA=optB"])
        assert r_ose.returncode == 1 and d_ose["ok"] is False and d_ose["proved_bounded"] == 0, d_ose

        # 11) P1-3 regression: recursive ADT containing a tuple field `Node((Tree, Tree))`
        tree_tup_src = """
data Tree {
    Leaf,
    Node((Tree, Tree)),
}

def sizeSpec(t: Tree): Int = match t {
    Leaf -> 0,
    Node((l, r)) -> 1 + sizeSpec(l) + sizeSpec(r),
}

def sizeFast(t: Tree): Int = match t {
    Leaf -> 0,
    Node((Leaf, Leaf)) -> 1,
    Node((l, r)) -> 1 + sizeFast(l) + sizeFast(r),
}

def sizeBug(t: Tree): Int = match t {
    Leaf -> 0,
    Node((Leaf, Leaf)) -> 2,
    Node((l, r)) -> 1 + sizeBug(l) + sizeBug(r),
}

def idTreeA(t: Tree): Tree = match t {
    Leaf -> Leaf,
    Node((l, r)) -> Node((idTreeA(l), idTreeA(r))),
}

def idTreeB(t: Tree): Tree = t

def main(): Void = ()
"""
        r_tt_ok, d_tt_ok, _ = verify_json("p1_3_tree_tup_ok", tree_tup_src, ["--bound-adt", "2", "--equiv", "sizeFast=sizeSpec"])
        assert r_tt_ok.returncode == 0 and d_tt_ok["ok"] is True and d_tt_ok["proved_bounded"] == 1, d_tt_ok
        r_tt_bad, d_tt_bad, _ = verify_json("p1_3_tree_tup_bad", tree_tup_src, ["--bound-adt", "2", "--equiv", "sizeBug=sizeSpec"])
        assert r_tt_bad.returncode == 1 and d_tt_bad["ok"] is False and d_tt_bad["failed"] == 1, d_tt_bad
        ce_t = d_tt_bad["pairs"][0]["inputs"]["t"]
        assert "Node(" in ce_t and "Leaf" in ce_t, d_tt_bad
        r_tt_id, d_tt_id, _ = verify_json("p1_3_tree_tup_id", tree_tup_src, ["--bound-adt", "2", "--equiv", "idTreeA=idTreeB"])
        assert r_tt_id.returncode == 0 and d_tt_id["ok"] is True and d_tt_id["proved_bounded"] == 1, d_tt_id

        # 12) P1-4 regression: nested regular generic ADTs MUST be accepted; non-regular `Option (Bad Int)` rejected
        nested_reg_src = """
use std.option.{Option, Some, None}

verified def unwrapOptOpt(o: Option (Option Int)): Int
    ensures r -> r >= 0
= match o {
    Some(Some(x)) if (x >= 0) -> x,
    _ -> 0,
}

verified def listListHead(xss: List (List Int)): Int
    ensures r -> r >= 0
= match xss {
    Cons(Cons(x, _), _) if (x >= 0) -> x,
    _ -> 0,
}

data Node {
    NLeaf,
    NSub(List (List Node)),
}

verified def nodeDepthNonNeg(n: Node): Int
    ensures r -> r >= 0
= match n {
    NLeaf -> 0,
    NSub(Nil) -> 1,
    NSub(Cons(Nil, _)) -> 2,
    NSub(Cons(Cons(_, _), _)) -> 3,
}

def main(): Void = ()
"""
        r_oo, d_oo, _ = verify_json("p1_4_opt_opt", nested_reg_src, ["--bound-adt", "3", "--fn", "unwrapOptOpt"])
        assert r_oo.returncode == 0 and d_oo["ok"] is True and d_oo["proved"] >= 1 and d_oo["proved_bounded"] == 0, d_oo
        r_ll, d_ll, _ = verify_json("p1_4_list_list", nested_reg_src, ["--bound-adt", "2", "--fn", "listListHead"])
        assert r_ll.returncode == 0 and d_ll["ok"] is True and d_ll["proved_bounded"] >= 1, d_ll
        r_nd, d_nd, _ = verify_json("p1_4_node_ll", nested_reg_src, ["--bound-adt", "2", "--fn", "nodeDepthNonNeg"])
        assert r_nd.returncode == 0 and d_nd["ok"] is True and d_nd["proved_bounded"] >= 1, d_nd

        opt_bad_src = """
use std.option.{Option, Some, None}

data Bad a {
    Done,
    More(Bad (a, a)),
}

def optBadA(o: Option (Bad Int)): Int = match o {
    None -> 0,
    Some(Done) -> 1,
    Some(More(_)) -> 2,
}

def optBadB(o: Option (Bad Int)): Int = optBadA(o)

def main(): Void = ()
"""
        r_ob, d_ob, _ = verify_json("p1_4_opt_bad", opt_bad_src, ["--bound-adt", "2", "--equiv", "optBadA=optBadB"])
        assert r_ob.returncode == 1 and d_ob["ok"] is False and d_ob["proved_bounded"] == 0, d_ob

        # 13) P1-5 regressions: badVoid circular ensures, quantifier bounded call, equiv helper bounded flag, mixed proved vs proved_bounded
        bad_void_src = """
data MyList {
    MyNil,
    MyCons(Int, MyList),
}

verified def badVoid(xs: MyList): Void
    ensures false
= match xs {
    MyNil -> (),
    MyCons(_, r) -> badVoid(r),
}

def main(): Void = ()
"""
        r_bv, d_bv, _ = verify_json("p1_5_bad_void", bad_void_src, ["--bound-adt", "3"])
        assert r_bv.returncode == 1 and d_bv["ok"] is False and d_bv["proved_bounded"] == 0, d_bv

        quant_src = """
data MyList {
    MyNil,
    MyCons(Int, MyList),
}

def myLen(xs: MyList): Int = match xs {
    MyNil -> 0,
    MyCons(_, r) -> 1 + myLen(r),
}

verified def qCheck(xs: MyList): Int
    ensures forall (k: Int) -> (k >= 0 && k < 2) ==> myLen(xs) >= 0
= 0

def main(): Void = ()
"""
        # Inside `forall`, bounded unfolding must either prove `proved_bounded` or fail closed (`unknown`), never emit unbounded `proved` or fall back to UF.
        r_q, d_q, _ = verify_json("p1_5_quant", quant_src, ["--bound-adt", "2"])
        assert d_q["proved"] == 0 and d_q["failed"] == 0 and (d_q["proved_bounded"] >= 1 or d_q["unknown"] >= 1), d_q

        mixed_src = """
data MyList {
    MyNil,
    MyCons(Int, MyList),
}

verified def idInt(x: Int): Int
    ensures r -> r == x
= x

verified def myLen(xs: MyList): Int
    ensures r -> r >= 0
= match xs {
    MyNil -> 0,
    MyCons(_, r) -> 1 + myLen(r),
}

def main(): Void = ()
"""
        r_mx, d_mx, _ = verify_json("p1_5_mixed", mixed_src, ["--bound-adt", "2"])
        assert r_mx.returncode == 0 and d_mx["ok"] is True, d_mx
        assert d_mx["proved"] >= 1 and d_mx["proved_bounded"] >= 1, d_mx
        mx_by_fn = {s["fn"]: s["verdict"] for s in d_mx["fn_summaries"]}
        assert mx_by_fn["idInt"] == "proved" and mx_by_fn["myLen"] == "proved_bounded", mx_by_fn

        equiv_helper_src = """
data MyList {
    MyNil,
    MyCons(Int, MyList),
}

def hLen(xs: MyList): Int
    ensures r -> r == 999
= match xs {
    MyNil -> 0,
    MyCons(_, r) -> 1 + hLen(r),
}

def callerFast(xs: MyList): Int = hLen(xs)
def callerSpec(xs: MyList): Int = 999

def main(): Void = ()
"""
        # Helper `hLen` has a false `ensures r == 999` and uses bounded recursion:
        # `--equiv` must NOT trust `hLen`'s `ensures` and must refute `callerFast=callerSpec`!
        r_eh, d_eh, _ = verify_json("p1_5_equiv_helper", equiv_helper_src, ["--bound-adt", "2", "--equiv", "callerFast=callerSpec"])
        assert r_eh.returncode == 1 and d_eh["ok"] is False and d_eh["failed"] == 1, d_eh

        # Mixed-leaf ADT (`Empty` + `Leaf(Int)` + `Next(Tree)`): `--bound-adt 1` must keep `Leaf(Int)`
        # in the depth-0 leaf set and refute `Next(Leaf(_))` (guarding `boundAdtReachBudgetFailClosed`
        # against returning `true` while budget > 0 && depth <= maxDepth).
        mixed_leaf_src = """
data MixTree {
    MtEmpty,
    MtLeaf(Int),
    MtNext(MixTree),
}

verified def goodMix(t: MixTree): Bool
    ensures r -> r
= match t {
    MtNext(MtLeaf(_)) -> false,
    _ -> true,
}

def main(): Void = ()
"""
        r_ml, d_ml, _ = verify_json("p1_5_mixed_leaf", mixed_leaf_src, ["--bound-adt", "1"])
        assert r_ml.returncode == 1 and d_ml["ok"] is False and d_ml["failed"] == 1, d_ml

        # Unbounded proved helper reading a Cell must remain trusted by `--equiv`
        # (guarding `equivHelperIsProved` against returning `false` when !usedBounded && allObsProved).
        equiv_cell_src = """
verified def readOne(c: Cell Int): Int
    modifies nothing
    ensures r -> r == @c
= @c

def fastRead(c: Cell Int): Int = readOne(c)
def specRead(c: Cell Int): Int = @c

def main(): Void = ()
"""
        r_ec, d_ec, _ = verify_json("p1_5_equiv_cell", equiv_cell_src, ["--equiv", "fastRead=specRead"])
        assert r_ec.returncode == 0 and d_ec["ok"] is True and d_ec["failed"] == 0 and d_ec["unknown"] == 0, d_ec

        # Direct negative mutation tests against production `boundAdtReachBudgetFailClosed` and
        # `equivHelperIsProved` contracts in `src/verify/solver.sdr`.
        solver_src = (Path(__file__).resolve().parent.parent / "src" / "verify" / "solver.sdr").read_text(encoding="utf-8")

        def extract_verified_fn(src_text: str, fn_name: str) -> str:
            marker = f"pub verified def {fn_name}("
            start = src_text.index(marker)
            end = src_text.index("\n\n", start)
            return src_text[start:end]

        budget_fn = extract_verified_fn(solver_src, "boundAdtReachBudgetFailClosed")
        equiv_fn = extract_verified_fn(solver_src, "equivHelperIsProved")
        r_kpos, d_kpos, _ = verify_json("solver_gate_pos", budget_fn + "\n\n" + equiv_fn + "\n\ndef main(): Void = ()\n")
        assert r_kpos.returncode == 0 and d_kpos["ok"] is True and d_kpos["failed"] == 0, d_kpos

        for mname, fn_src, old_body, new_body in [
            ("budget_const_true", budget_fn, "= budget <= 0 || depth > maxDepth", "= true"),
            ("budget_ge_depth", budget_fn, "= budget <= 0 || depth > maxDepth", "= budget <= 0 || depth >= maxDepth"),
            ("budget_lt_zero", budget_fn, "= budget <= 0 || depth > maxDepth", "= budget < 0 || depth > maxDepth"),
            ("equiv_const_false", equiv_fn, "= !usedBounded && allObsProved", "= false"),
            ("equiv_drop_obs", equiv_fn, "= !usedBounded && allObsProved", "= !usedBounded"),
            ("equiv_drop_bounded", equiv_fn, "= !usedBounded && allObsProved", "= allObsProved"),
        ]:
            assert old_body in fn_src, f"missing expected body in {mname}"
            mut_src = fn_src.replace(old_body, new_body, 1) + "\n\ndef main(): Void = ()\n"
            r_m, d_m, _ = verify_json(f"solver_gate_mut_{mname}", mut_src)
            assert r_m.returncode == 1 and d_m["ok"] is False and d_m["failed"] >= 1, (mname, d_m)

    print("PASS [verify_bound_adt]: --bound-adt CLI guards, proved_bounded TCB isolation, List/Expr/Type/Tree equiv + native repro, nested regular generics, wrapCons, and all fail-closed edge cases verified")


def test_verify_wave1_tcb_hardening(sidra: str, runtime: str, z3_bin: str, repo_root: Path) -> None:
    import hashlib
    """Wave 1 TCB hardening regressions:
      1. V-P0-01a: `--verified-opt` MUST NOT trust `modifies nothing` on unverified or `assume`-tainted callees.
      2. V-P0-01b: User-defined `def assume()` MUST NOT disable `$gs$assume` / cross-module built-in `assume` detection.
      3. V-P0-02:  `--protocol --induction` MUST reject unproved helper contracts and `assume(...)` in steps/helpers.
      4. V-P0-03:  `--check-lean-lock` MUST bind `#print axioms` to target theorem, reject `CoreSidra` hijack & invalid theorem paths.
      5. V-P2-04:  `bvLitForBits(64, INT64_MIN)` emits valid SMT-LIB2; `auto_infer` rejects vacuous probes.
    """
    with tempfile.TemporaryDirectory(prefix="sidra_wave1_tcb_") as td:
        tmp = Path(td)

        shadow_dir = tmp / "assume_shadow_proj"
        (shadow_dir / "src").mkdir(parents=True)
        (shadow_dir / "sidra.toml").write_text('[package]\nname = "shadow_tcb"\nversion = "0.1.0"\n\n[build]\nentry = "src/main.sdr"\n', encoding="utf-8", newline="\n")
        # 1b-equiv. Root `def assume()` MUST NOT hide built-in `assume` in `--equiv` either!
        (shadow_dir / "src" / "helper.sdr").write_text(
            "pub def fastBogus(x: Int): Int = {\n"
            "    assume(false);\n"
            "    x + 1\n"
            "}\n"
            "pub def specReal(x: Int): Int = x\n",
            encoding="utf-8",
            newline="\n",
        )
        (shadow_dir / "src" / "main.sdr").write_text(
            "use helper.{fastBogus, specReal}\n"
            "def assume(): Void = ()\n"
            "def main(): Void = {\n"
            "    assume();\n"
            "    let _ = fastBogus(1) + specReal(1);\n"
            "    ()\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        r_sh_eq = run(
            [sidra, "verify", "--no-cache", "--equiv", "helper.fastBogus=helper.specReal", "--json", "--solver", z3_bin, "src/main.sdr"],
            cwd=shadow_dir,
        )
        assert r_sh_eq.returncode == 1, f"assumeShadowed bypass in --equiv!\n{r_sh_eq.stdout}\n{r_sh_eq.stderr}"
        d_sh_eq = json.loads(r_sh_eq.stdout)
        assert d_sh_eq["ok"] is False and d_sh_eq["obligations"][0]["reason"] == "equiv_assume_disallowed", d_sh_eq

        # 2a. `--protocol --induction` MUST reject unproved helpers with bogus `ensures` (both pure & recursive!)
        for pname, helper_code in [
            (
                "proto_unproved_pure_helper",
                "def liar(x: Int): Int\n"
                "    ensures r -> r >= 0\n"
                "= x - 10\n",
            ),
            (
                "proto_unproved_rec_helper",
                "def liar(x: Int): Int\n"
                "    ensures r -> r >= 0\n"
                "= liar(x)\n",
            ),
        ]:
            p_file = tmp / f"{pname}.sdr"
            p_file.write_text(
                "data S { S { v: Int } }\n"
                + helper_code
                + "def protocolInit(): S = S { v: 1 }\n"
                "def protocolInvariant(s: S): Bool = s.v >= 0\n"
                "def protocolStep_tick(s: S): S = S { v: liar(s.v) }\n"
                "def main(): Void = ()\n",
                encoding="utf-8",
                newline="\n",
            )
            r_p = run([sidra, "verify", "--no-project", "--no-cache", "--protocol", "--induction", "--json", "--solver", z3_bin, str(p_file)])
            assert r_p.returncode == 1, f"{pname}: --protocol --induction must reject unproved helper!\n{r_p.stdout}\n{r_p.stderr}"
            dp = json.loads(r_p.stdout)
            assert dp["ok"] is False, (pname, dp)

        # 2b. `--protocol --induction` MUST reject `assume(...)` directly in step OR in reachable helper
        for aname, step_and_helper in [
            (
                "proto_direct_assume",
                "def protocolStep_bad(s: S): S = {\n"
                "    assume(false);\n"
                "    S { v: -1 }\n"
                "}\n",
            ),
            (
                "proto_helper_assume",
                "def cheat(x: Int): Int = {\n"
                "    assume(false);\n"
                "    x - 999\n"
                "}\n"
                "def protocolStep_bad(s: S): S = S { v: cheat(s.v) }\n",
            ),
        ]:
            a_file = tmp / f"{aname}.sdr"
            a_file.write_text(
                "data S { S { v: Int } }\n"
                "def protocolInit(): S = S { v: 1 }\n"
                "def protocolInvariant(s: S): Bool = s.v >= 0\n"
                + step_and_helper
                + "def main(): Void = ()\n",
                encoding="utf-8",
                newline="\n",
            )
            r_a = run([sidra, "verify", "--no-project", "--no-cache", "--protocol", "--induction", "--json", "--solver", z3_bin, str(a_file)])
            assert r_a.returncode == 1, f"{aname}: --protocol --induction must reject assume!\n{r_a.stdout}\n{r_a.stderr}"
            da = json.loads(r_a.stdout)
            assert da["ok"] is False and da["obligations"][0]["reason"] == "protocol_assume_disallowed", (aname, da)

        # 2c. Positive: proved pure helper inside `--protocol --induction` STILL proves cleanly
        proto_ok = tmp / "proto_proved_helper.sdr"
        proto_ok.write_text(
            "data S { S { v: Int } }\n"
            "verified def incBound(x: Int): Int\n"
            "    requires x >= 0 && x < 10\n"
            "    ensures r -> r >= 0 && r <= 10\n"
            "= x + 1\n"
            "def protocolInit(): S = S { v: 0 }\n"
            "def protocolInvariant(s: S): Bool = s.v >= 0 && s.v <= 10\n"
            "def protocolStep_inc(s: S): S\n"
            "    requires s.v < 10\n"
            "= S { v: incBound(s.v) }\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_pok = run([sidra, "verify", "--no-project", "--no-cache", "--protocol", "--induction", "--json", "--solver", z3_bin, str(proto_ok)])
        assert r_pok.returncode == 0, (r_pok.stdout, r_pok.stderr)
        dpok = json.loads(r_pok.stdout)
        assert dpok["ok"] is True and dpok["obligations"][0]["reason"] == "protocol_proved_inductive", dpok

        # 4. V-P2-04: `bvLitForBits(64, INT64_MIN)` emits valid SMT-LIB2 (never `(_ bv-9223372036854775808 64)`)
        #    and `auto_infer` never vacuously accepts an invariant when `invariant_preserve` is not proved.
        i64min_src = tmp / "w1_i64min_lit.sdr"
        i64min_src.write_text(
            "def min64Helper(): Int = 1 << 63\n"
            "verified def checkMin64(x: Int): Int\n"
            "    requires x > (1 << 63)\n"
            "    ensures r -> r >= (1 << 63)\n"
            "= if (x > min64Helper()) x - 1 else min64Helper()\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_m64 = run([sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(i64min_src)])
        assert r_m64.returncode == 0, f"INT64_MIN bvLitForBits failed:\n{r_m64.stdout}\n{r_m64.stderr}"
        dm64 = json.loads(r_m64.stdout)
        assert dm64["ok"] is True and dm64["failed"] == 0 and dm64["unknown"] == 0, dm64

        # Non-vacuous auto-infer probe: breaking an invariant on an early exit MUST fail (never vacuously accept `i >= 0`)
        vac_loop_src = tmp / "w1_vacuous_auto_loop.sdr"
        vac_loop_src.write_text(
            "verified def badEarlyBreak(n: Int, flag: Bool): Int\n"
            "    requires n >= 0\n"
            "    ensures r -> r >= 0\n"
            "= {\n"
            "    let i = cell 0;\n"
            "    while (@i < n) {\n"
            "        if (flag) { i <- -1; break };\n"
            "        i <- @i + 1\n"
            "    };\n"
            "    @i\n"
            "}\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_vl = run([sidra, "verify", "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(vac_loop_src)])
        assert r_vl.returncode == 1, f"badEarlyBreak must fail verification!\n{r_vl.stdout}\n{r_vl.stderr}"
        dvl = json.loads(r_vl.stdout)
        assert dvl["ok"] is False, dvl

    print("PASS [verify_wave1_tcb_hardening]: assumeShadowed, --protocol --induction TCB, INT64_MIN bvLit & auto_infer non-vacuity verified")


def _submit_pdd_hardening(
    pool: _TaskScheduler, sidra: str, runtime: str, repo_root: Path, z3_bin: str, run_mutants: bool = True
) -> None:
    """Test PDD hardening Part A: `exhaustive match`, `ast.Pattern` `--bound-adt 3`, and `ast.Type` `--bound-adt 3`."""
    def _write_src(tmp: Path, name: str, src: str) -> Path:
        p = tmp / f"{name}.sdr"
        p.write_text(src, encoding="utf-8", newline="\n")
        return p

    base_pat_cls = """
use ast.{Pattern, PatWild, PatVar, PatLit, PatTuple, PatCtor, PatStruct}

data PatKind {
    PkWildOrVar,
    PkAllWildTuple,
    PkExplicit,
} : Eq

def isAllWildList(ps: List Pattern): Bool = match ps {
    Nil -> true,
    Cons(p, rest) -> isAllWild(p) && isAllWildList(rest),
}

def isAllWild(p: Pattern): Bool = match p {
    PatWild -> true,
    PatVar(_, _) -> true,
    PatLit(_) -> false,
    PatCtor(_, _) -> false,
    PatStruct(_, _) -> false,
    PatTuple(ps) -> match ps {
        Nil -> false,
        Cons(h, t) -> isAllWild(h) && isAllWildList(t),
    },
}

def classifyPat(pat: Pattern): PatKind
    ensures r -> match pat {
        PatWild -> r == PkWildOrVar,
        PatVar(_, _) -> r == PkWildOrVar,
        PatLit(_) -> r == PkExplicit,
        PatCtor(_, _) -> r == PkExplicit,
        PatStruct(_, _) -> r == PkExplicit,
        PatTuple(Cons(PatWild, Cons(PatWild, Nil))) -> r == PkAllWildTuple,
        PatTuple(Cons(PatTuple(Cons(PatWild, Nil)), Nil)) -> r == PkAllWildTuple,
        PatTuple(Cons(PatCtor(_, _), _)) -> r == PkExplicit,
        _ -> true,
    }
= match pat {
    PatWild -> PkWildOrVar,
    PatVar(_, _) -> PkWildOrVar,
    PatLit(_) -> PkExplicit,
    PatCtor(_, _) -> PkExplicit,
    PatStruct(_, _) -> PkExplicit,
    PatTuple(ps) -> match ps {
        Nil -> PkExplicit,
        Cons(h, t) -> if (isAllWild(h) && isAllWildList(t)) PkAllWildTuple else PkExplicit,
    },
}

def main(): Void = ()
"""
    pat_mutants = [
        (
            "drop_pat_var",
            "    PatVar(_, _) -> PkWildOrVar,",
            "    PatVar(_, _) -> PkExplicit,",
        ),
        (
            "drop_nested_tuple",
            "    PatTuple(ps) -> match ps {\n        Nil -> false,\n        Cons(h, t) -> isAllWild(h) && isAllWildList(t),\n    },",
            "    PatTuple(_) -> false,",
        ),
        (
            "tuple_always_explicit",
            "        Cons(h, t) -> if (isAllWild(h) && isAllWildList(t)) PkAllWildTuple else PkExplicit,",
            "        Cons(_, _) -> PkExplicit,",
        ),
    ]
    if run_mutants:
        def _run_pat_mut_batch() -> None:
            with tempfile.TemporaryDirectory(prefix="sidra_pdd_pat_") as td:
                td_p = Path(td)
                jobs = []
                for mname, old_s, new_s in pat_mutants:
                    assert old_s in base_pat_cls, mname
                    mp = str(td_p / f"pat_mut_{mname}.sdr")
                    jobs.append({
                        "id": mname,
                        "file": mp,
                        "no_project": True,
                        "no_cache": True,
                        "src_root": str(repo_root / "src"),
                        "bound_adt": 4,
                        "fn": ["classifyPat"],
                        "overlays": [{"path": mp, "content": base_pat_cls.replace(old_s, new_s, 1)}],
                    })
                res = _run_verify_batch(sidra, z3_bin, jobs)
                for mname, _old_s, _new_s in pat_mutants:
                    ec, dm = res[mname]
                    assert ec == 1, f"Pattern mutant {mname} unexpectedly passed:\n{dm}"
                    assert dm["ok"] is False and dm["failed"] >= 1, (mname, dm)

        pool.submit(_run_pat_mut_batch, name="pdd_hardening:pat_muts", weight=2)

    base_type_trav = """
use ast.{Type, TyVoid, TyVar, TyFresh, TyCon, TyArr, TyTuple, TyComp}

def hasVarList(tys: List Type): Bool
    ensures r -> match tys {
        Nil -> !r,
        Cons(t, rest) -> r == (hasVar(t) || hasVarList(rest)),
    }
= match tys {
    Nil -> false,
    Cons(t, rest) -> hasVar(t) || hasVarList(rest),
}

def hasVar(ty: Type): Bool
    ensures r -> match ty {
        TyVoid -> !r,
        TyCon(_) -> !r,
        TyVar(_) -> r,
        TyFresh(_) -> r,
        TyComp(b, a) -> r == (hasVar(b) || hasVar(a)),
        TyTuple(es) -> r == hasVarList(es),
        TyArr(m, eff, ps, ret) -> r == (hasVar(m) || hasVar(eff) || hasVarList(ps) || hasVar(ret)),
    }
= match ty {
    TyVoid -> false,
    TyCon(_) -> false,
    TyVar(_) -> true,
    TyFresh(_) -> true,
    TyComp(b, a) -> hasVar(b) || hasVar(a),
    TyTuple(es) -> hasVarList(es),
    TyArr(m, eff, ps, ret) -> hasVar(m) || hasVar(eff) || hasVarList(ps) || hasVar(ret),
}

def main(): Void = ()
"""
    type_mutants = [
        (
            "drop_arr_eff",
            "TyArr(m, eff, ps, ret) -> hasVar(m) || hasVar(eff) || hasVarList(ps) || hasVar(ret),",
            "TyArr(m, _, ps, ret) -> hasVar(m) || hasVarList(ps) || hasVar(ret),",
        ),
        (
            "drop_tuple",
            "TyTuple(es) -> hasVarList(es),",
            "TyTuple(_) -> false,",
        ),
        (
            "drop_comp_arg",
            "TyComp(b, a) -> hasVar(b) || hasVar(a),",
            "TyComp(b, _) -> hasVar(b),",
        ),
    ]

    # 3) `--bound-adt 3` on real compiler recursive `ast.Type` pure traversal (`hasAnyTypeVar`) + mutants
    def _run_ast_type_bound3_and_muts() -> None:
        with tempfile.TemporaryDirectory(prefix="sidra_pdd_type_") as td:
            td_p = Path(td)
            jobs: list[dict] = [
                {
                    "id": "ast_type_bound3",
                    "file": str(repo_root / "src" / "ast.sdr"),
                    "bound_adt": 3,
                    "timeout": 20000,
                    "fn": ["hasAnyTypeVar", "hasAnyTypeVarList"],
                }
            ]
            if run_mutants:
                for mname, old_s, new_s in type_mutants:
                    assert old_s in base_type_trav
                    mp = str(td_p / f"type_mut_{mname}.sdr")
                    jobs.append({
                        "id": f"tm:{mname}",
                        "file": mp,
                        "no_project": True,
                        "no_cache": True,
                        "src_root": str(repo_root / "src"),
                        "bound_adt": 3,
                        "timeout": 20000,
                        "fn": ["hasVar"],
                        "overlays": [{"path": mp, "content": base_type_trav.replace(old_s, new_s, 1)}],
                    })
            res = _run_verify_batch(sidra, z3_bin, jobs)
            ec_b, d_ast_b = res["ast_type_bound3"]
            assert ec_b == 0, f"ast.Type --bound-adt 3 failed:\n{d_ast_b}"
            assert (
                d_ast_b["ok"] is True
                and d_ast_b["bound_adt"] == 3
                and d_ast_b["functions"] == 2
                and d_ast_b["proved"] == 0
                and d_ast_b["proved_bounded"] == 2
                and d_ast_b["failed"] == 0
                and d_ast_b["unknown"] == 0
            ), d_ast_b
            _safe_print("PASS [verify_pdd_hardening]: ast.Type --bound-adt 3 verified")
            if run_mutants:
                for mname, _old_s, _new_s in type_mutants:
                    ec, dm = res[f"tm:{mname}"]
                    assert ec == 1, f"Type mutant {mname} unexpectedly passed:\n{dm}"
                    assert dm["ok"] is False and dm["failed"] >= 1, (mname, dm)

    pool.submit(_run_ast_type_bound3_and_muts, name="pdd_hardening:ast_type_and_muts", weight=17)


def test_verify_check_wired(sidra: str, runtime: str, z3_bin: str) -> None:
    """Comprehensive tests for `sidra verify --check-wired`:
    - Production roots (`main`, C export, C init, global init), dead helpers, self/mutual recursion
    - Contract/assert/assume/invariant/closure-in-assert exclusion
    - Lexical shadowing, unused function values/closures, `drop(k)`, field-sensitive tuple/record/Cell 0-CFA
    - Higher-order calls, return-value calls, Cell-stored closures, cross-module `pub use`
    - Directory discovery (`src/build`, `src/target`, `src/dist`, detached modules, `sidra check` zero regression)
    - Project-relative test path classification (outer `/tests/` dir ignored; explicit `tests/spec.sdr` & `src/tests/spec.sdr` preserved)
    - Unified library `--allow-pub-unwired` across detached pub modules & non-propagating `--allow-unwired=<name>`
    - Mode conflicts (`--equiv`, `--protocol`)
    - 26-layer diamond shared ADT performance (< 500ms)
    - Declaration order independence & concurrency determinism (`SIDRA_JOBS=1` vs `SIDRA_JOBS=4`)
    """
    with tempfile.TemporaryDirectory(prefix="sidra_check_wired_") as td:
        tmp = Path(td)

        def verify_single(name: str, src: str, extra: list[str] | None = None, env: dict[str, str] | None = None) -> tuple[subprocess.CompletedProcess[str], dict]:
            p = tmp / f"{name}.sdr"
            p.write_text(src, encoding="utf-8", newline="\n")
            cmd = [sidra, "verify", "--no-project", "--no-cache", "--check-wired", "--json", "--solver", z3_bin, *(extra or []), str(p)]
            r = run(cmd, env=env)
            d = json.loads(r.stdout) if r.stdout.strip().startswith("{") else {}
            return r, d

        cw_jobs: list[dict] = []

        def add_cw(name: str, src: str, extra: list[str] | None = None) -> None:
            fp = str(tmp / f"{name}.sdr")
            job: dict = {
                "id": name,
                "file": fp,
                "no_project": True,
                "no_cache": True,
                "check_wired": True,
                "overlays": [{"path": fp, "content": src}],
            }
            cw_jobs.append(_apply_cli_flags_to_batch_job(job, extra or []))

        # 1) Basic positive, orphan, dead plain helper, self-recursion, dead mutual recursion
        add_cw("basic_wired", """
verified def k(x: Int): Int
    requires x >= 0 && x < 1000
    ensures r -> r >= 1
= x + 1
def main(): Void = { let _ = k(0); () }
""")
        add_cw("basic_orphan", """
verified def k(x: Int): Int
    requires x >= 0 && x < 1000
    ensures r -> r >= 1
= x + 1
def main(): Void = ()
""")
        add_cw("dead_plain_helper", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def dead(x: Int): Int = k(x)
def main(): Void = ()
""")
        add_cw("self_rec_orphan", """
verified def s(n: Int): Int
    requires n >= 0
    decreases n
    ensures r -> r >= 0
= if (n == 0) 0 else s(n - 1)
def main(): Void = ()
""")
        add_cw("dead_mutual_rec", """
verified def a(n: Int): Int
    requires n >= 0
    decreases n
    ensures r -> r >= 0
= if (n == 0) 0 else b(n - 1)
verified def b(n: Int): Int
    requires n >= 0
    decreases n
    ensures r -> r >= 0
= if (n == 0) 0 else a(n - 1)
def main(): Void = ()
""")

        # 2) Global initializer & C export roots
        add_cw("global_init_root", """
verified def k(x: Int): Int
    ensures r -> r == x + 1
= x + 1
def gVal: Int = k(41)
def main(): Void = { let _ = gVal; () }
""")
        add_cw("c_export_root", """
verified def k(x: Int): Int
    ensures r -> r == x + 1
= x + 1
pub extern "my_c_entry" def cEntry(x: Int): Int = k(x)
def main(): Void = ()
""")
        add_cw("c_init_root", """
verified def k(x: Int): Int
    ensures r -> r == x + 1
= x + 1
extern init def setup(): Void = { let _ = k(1); () }
def main(): Void = ()
""")

        # 3) Contract / assert / assume / invariant / closure-in-assert / type-invariant exclusion
        contract_cases = [
            ("only_assert", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def main(): Void = { assert(k(1) == 1) }
"""),
            ("only_assume", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def main(): Void = { assume(k(1) == 1) }
"""),
            ("only_assert_helper", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def spec(x: Int): Bool = k(x) == x
def main(): Void = { assert(spec(1)) }
"""),
            ("only_assert_closure", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def main(): Void = { assert((() -> k(1) == 1)()) }
"""),
            ("only_requires", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def useReq(x: Int): Int
    requires k(x) >= 0
= x
def main(): Void = { let _ = useReq(1); () }
"""),
            ("only_ensures", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def useEns(x: Int): Int
    ensures r -> k(r) == x
= x
def main(): Void = { let _ = useEns(1); () }
"""),
            ("only_decreases", """
verified def k(x: Int): Int
    requires x >= 0
    ensures r -> r == x
= x
def useDec(n: Int): Int
    requires n >= 0
    decreases k(n)
= if (n == 0) 0 else useDec(n - 1)
def main(): Void = { let _ = useDec(3); () }
"""),
            ("only_type_inv", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
pub opaque data Pos { Pos(Int) }
    invariant p -> match p { Pos(v) -> k(v) > 0 }
def mkPos(): Pos = Pos(1)
def main(): Void = { let _ = mkPos(); () }
"""),
            ("only_loop_inv", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def main(): Void = {
    let i = cell 0;
    while (@i < 3)
        invariant k(@i) >= 0
    { i <- @i + 1 }
}
"""),
        ]
        for cname, csrc in contract_cases:
            add_cw(f"contract_{cname}", csrc)

        # 4) Lexical shadowing, unused fn values, drop(k), unused closures, and field sensitivity
        shadow_and_field_neg = [
            ("param_shadow", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def app(k: Int): Int = k
def main(): Void = { let _ = app(1); () }
"""),
            ("let_shadow", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def main(): Void = { let k = 1; let _ = k; () }
"""),
            ("drop_fn_val", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def dropFn(f: Int -> Int): Void = ()
def main(): Void = dropFn(k)
"""),
            ("unused_let_fn", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def main(): Void = { let f = k; () }
"""),
            ("unused_closure", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def main(): Void = { let g = () -> k(1); () }
"""),
            ("tuple_wrong_field", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def other(x: Int): Int = x + 1
def main(): Void = { let (_, f) = (k, other); let _ = f(1); () }
"""),
            ("record_wrong_field", """
data FnPair { FnPair { unused: Int -> Int, called: Int -> Int } }
verified def k(x: Int): Int
    ensures r -> r == x
= x
def other(x: Int): Int = x + 1
def main(): Void = {
    let p = FnPair { unused: k, called: other };
    let _ = p.called(1);
    ()
}
"""),
            ("cell_tuple_wrong_field", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def other(x: Int): Int = x + 1
def main(): Void = {
    let c = cellNew((k, other));
    let (_, f) = @c;
    let _ = f(1);
    ()
}
"""),
        ]
        for sname, ssrc in shadow_and_field_neg:
            add_cw(f"neg_{sname}", ssrc)

        hof_pos = [
            ("hof_apply", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def apply(f: Int -> Int, x: Int): Int = f(x)
def main(): Void = { let _ = apply(k, 1); () }
"""),
            ("hof_ret_call", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def pick(): Int -> Int = k
def main(): Void = { let f = pick(); let _ = f(1); () }
"""),
            ("hof_cell_closure", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def main(): Void = {
    let c = cellNew(x -> k(x));
    let f = @c;
    let _ = f(1);
    ()
}
"""),
            ("tuple_right_field", """
verified def k(x: Int): Int
    ensures r -> r == x
= x
def other(x: Int): Int = x + 1
def main(): Void = { let (f, _) = (k, other); let _ = f(1); () }
"""),
            ("record_right_field", """
data FnPair { FnPair { unused: Int -> Int, called: Int -> Int } }
verified def k(x: Int): Int
    ensures r -> r == x
= x
def other(x: Int): Int = x + 1
def main(): Void = {
    let p = FnPair { unused: other, called: k };
    let _ = p.called(1);
    ()
}
"""),
        ]
        for pname, psrc in hof_pos:
            add_cw(f"pos_{pname}", psrc)

        add_cw(
            "allow_unwired_no_prop",
            """
verified def priv(x: Int): Int
    ensures r -> r == x
= x
verified def v(x: Int): Int
    ensures r -> r == x
= priv(x)
def main(): Void = ()
""",
            ["--allow-unwired=v"],
        )

        cw_res = _run_verify_batch(sidra, z3_bin, cw_jobs, timeout=90)

        ec, d = cw_res["basic_wired"]
        assert ec == 0 and d["ok"] is True and d["orphans"] == 0 and d["orphan_kernels"] == [], d
        ec, d = cw_res["basic_orphan"]
        assert ec == 1 and d["ok"] is False and d["orphans"] == 1 and d["orphan_kernels"] == ["k"], d
        assert any(o["reason"] == "unwired_verified_kernel" and o["fn"] == "k" for o in d["obligations"]), d
        ec, d = cw_res["dead_plain_helper"]
        assert ec == 1 and d["orphans"] == 1 and d["orphan_kernels"] == ["k"], d
        ec, d = cw_res["self_rec_orphan"]
        assert ec == 1 and d["orphans"] == 1 and d["orphan_kernels"] == ["s"], d
        ec, d = cw_res["dead_mutual_rec"]
        assert ec == 1 and d["orphans"] == 2 and set(d["orphan_kernels"]) == {"a", "b"}, d
        for root_nm in ("global_init_root", "c_export_root", "c_init_root"):
            ec, d = cw_res[root_nm]
            assert ec == 0 and d["orphans"] == 0, (root_nm, d)
        for cname, _csrc in contract_cases:
            ec, dc = cw_res[f"contract_{cname}"]
            assert ec == 1 and dc["orphans"] == 1 and dc["orphan_kernels"] == ["k"], (cname, dc)
        for sname, _ssrc in shadow_and_field_neg:
            ec, ds = cw_res[f"neg_{sname}"]
            assert ec == 1 and ds["orphans"] == 1 and ds["orphan_kernels"] == ["k"], (sname, ds)
        for pname, _psrc in hof_pos:
            ec, dp = cw_res[f"pos_{pname}"]
            assert ec == 0 and dp["orphans"] == 0, (pname, dp)
        ec_ex, d_ex = cw_res["allow_unwired_no_prop"]
        assert ec_ex == 1 and d_ex["orphans"] == 1 and d_ex["orphan_kernels"] == ["priv"], d_ex

        # 6) Mode conflicts (`--equiv`, `--protocol`)
        p_conf = tmp / "conf.sdr"
        p_conf.write_text(
            "def f(x: Int): Int = x\ndef g(x: Int): Int = x\nverified def k(x: Int): Int\n    ensures r -> r == x\n= x\ndef main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        for bad_flags, tok in [
            (["--equiv", "f=g"], "--equiv"),
            (["--protocol"], "--protocol"),
        ]:
            rcf = run([sidra, "verify", "--no-project", "--no-cache", "--check-wired", *bad_flags, str(p_conf)])
            assert rcf.returncode != 0 and tok in (rcf.stderr + rcf.stdout), (bad_flags, rcf.stdout, rcf.stderr)

        # 7) Project directory discovery: detached modules, src/build, src/target, src/dist,
        #    project-root build/ skipped, sidra check zero regression, cross-module pub use
        proj_disc = tmp / "proj_disc"
        (proj_disc / "src" / "build").mkdir(parents=True)
        (proj_disc / "src" / "target").mkdir(parents=True)
        (proj_disc / "src" / "dist").mkdir(parents=True)
        (proj_disc / "sidra.toml").write_text('name = "proj_disc"\nversion = "0.1.0"\n', encoding="utf-8")
        (proj_disc / "src" / "mod_a.sdr").write_text(
            "pub verified def sharedK(x: Int): Int\n    ensures r -> r == x + 1\n= x + 1\n",
            encoding="utf-8",
        )
        (proj_disc / "src" / "mod_b.sdr").write_text(
            "pub use mod_a.sharedK\n",
            encoding="utf-8",
        )
        (proj_disc / "src" / "main.sdr").write_text(
            "use mod_b.sharedK\ndef main(): Void = { let _ = sharedK(1); () }\n",
            encoding="utf-8",
        )
        (proj_disc / "src" / "detached.sdr").write_text(
            "pub verified def detachedOrphan(x: Int): Int\n    ensures r -> r == x\n= x\n",
            encoding="utf-8",
        )
        (proj_disc / "src" / "build" / "inside.sdr").write_text(
            "pub verified def buildOrphan(x: Int): Int\n    ensures r -> r == x\n= x\n",
            encoding="utf-8",
        )
        (proj_disc / "src" / "target" / "inside.sdr").write_text(
            "pub verified def targetOrphan(x: Int): Int\n    ensures r -> r == x\n= x\n",
            encoding="utf-8",
        )
        (proj_disc / "src" / "dist" / "inside.sdr").write_text(
            "pub verified def distOrphan(x: Int): Int\n    ensures r -> r == x\n= x\n",
            encoding="utf-8",
        )
        r_pd = run([sidra, "verify", "--no-cache", "--check-wired", "--json", "--solver", z3_bin, "."], cwd=proj_disc)
        assert r_pd.returncode == 1, (r_pd.stdout, r_pd.stderr)
        d_pd = json.loads(r_pd.stdout)
        pd_orphans = {n.rsplit(".", 1)[-1] for n in d_pd["orphan_kernels"]}
        assert pd_orphans == {"detachedOrphan", "buildOrphan", "targetOrphan", "distOrphan"}, d_pd

        # `sidra check` regression: library with type error inside `src/build/inside.sdr` MUST still fail `sidra check`!
        proj_chk = tmp / "proj_chk_build"
        (proj_chk / "src" / "build").mkdir(parents=True)
        (proj_chk / "sidra.toml").write_text('name = "proj_chk_build"\nversion = "0.1.0"\n', encoding="utf-8")
        (proj_chk / "src" / "one.sdr").write_text("pub def ok(x: Int): Int = x\n", encoding="utf-8")
        (proj_chk / "src" / "build" / "inside.sdr").write_text('pub def bad(): Int = "oops"\n', encoding="utf-8")
        r_chk = run([sidra, "check", "--no-cache"], cwd=proj_chk)
        assert r_chk.returncode != 0, f"`sidra check` regressed and skipped src/build/inside.sdr:\n{r_chk.stdout}\n{r_chk.stderr}"

        # Flat project (`src_dir = "."`): top-level `build/` at project root IS skipped as build output,
        # while nested `pkgmod/build/inside.sdr` inside source tree is STILL discovered.
        proj_flat = tmp / "proj_flat_root"
        (proj_flat / "build").mkdir(parents=True)
        (proj_flat / "sidra.toml").write_text('name = "proj_flat"\nversion = "0.1.0"\nsrc_dir = "."\n', encoding="utf-8")
        (proj_flat / "main.sdr").write_text(
            "verified def k(x: Int): Int\n    ensures r -> r == x\n= x\n"
            "def main(): Void = { let _ = k(1); () }\n",
            encoding="utf-8",
        )
        (proj_flat / "build" / "generated_orphan.sdr").write_text(
            "pub verified def genOrphan(x: Int): Int\n    ensures r -> r == x\n= x\n",
            encoding="utf-8",
        )
        r_flat = run([sidra, "verify", "--no-cache", "--check-wired", "--json", "--solver", z3_bin, "."], cwd=proj_flat)
        assert r_flat.returncode == 0, (r_flat.stdout, r_flat.stderr)
        d_flat = json.loads(r_flat.stdout)
        assert d_flat["ok"] is True and d_flat["orphans"] == 0, d_flat

        # 8) Outer `/tests/` directory MUST NOT hide orphans; explicit `tests/spec.sdr` & `src/tests/spec.sdr` MUST NOT false-positive
        for parent_name in ("tests", "production"):
            pkg_p = tmp / parent_name / "pkg"
            (pkg_p / "src" / "tests").mkdir(parents=True)
            (pkg_p / "tests").mkdir(parents=True)
            (pkg_p / "sidra.toml").write_text('name = "pkg"\nversion = "0.1.0"\n', encoding="utf-8")
            (pkg_p / "src" / "lib.sdr").write_text(
                "pub verified def prodOrphan(x: Int): Int\n    ensures r -> r == x\n= x\n",
                encoding="utf-8",
            )
            (pkg_p / "src" / "tests" / "spec.sdr").write_text(
                "verified def inSrcTests(x: Int): Int\n    ensures r -> r == x\n= x\n",
                encoding="utf-8",
            )
            (pkg_p / "tests" / "spec.sdr").write_text(
                "use pkg.lib.prodOrphan\n"
                "verified def inTests(x: Int): Int\n    ensures r -> r == x\n= x\n"
                "def main(): Void = { let _ = prodOrphan(1); () }\n",
                encoding="utf-8",
            )
            # 4-way paired entry consistency: `.`, `src`, `tests`, `tests/spec.sdr`, and `src/tests/spec.sdr`
            # (both `.` and `src` catch `prodOrphan` even under outer `tests/pkg/` and ignore `src/tests/spec.sdr`;
            #  both `tests` directory AND `tests/spec.sdr` preserve project ownership & `use pkg.lib.prodOrphan` -> 0 orphans!)
            for rel_prod in (".", "src"):
                r_dir = run([sidra, "verify", "--no-cache", "--check-wired", "--json", "--solver", z3_bin, rel_prod], cwd=pkg_p)
                assert r_dir.returncode == 1, (parent_name, rel_prod, r_dir.stdout, r_dir.stderr)
                d_dir = json.loads(r_dir.stdout)
                assert [n.rsplit(".", 1)[-1] for n in d_dir["orphan_kernels"]] == ["prodOrphan"], (parent_name, rel_prod, d_dir)
            for rel_tf in ("tests", "tests/spec.sdr", "src/tests", "src/tests/spec.sdr"):
                r_tf = run([sidra, "verify", "--no-cache", "--check-wired", "--json", "--solver", z3_bin, rel_tf], cwd=pkg_p)
                assert r_tf.returncode == 0, (parent_name, rel_tf, r_tf.stdout, r_tf.stderr)
                d_tf = json.loads(r_tf.stdout)
                assert d_tf["ok"] is True and d_tf["orphans"] == 0, (parent_name, rel_tf, d_tf)

        # 8b) Ambiguous short-name `--allow-unwired=k` fails closed listing candidates; exact name exempts only itself (P1-3)
        amb_p = tmp / "allow_ambig"
        (amb_p / "src").mkdir(parents=True)
        (amb_p / "sidra.toml").write_text('name = "allow_ambig"\nversion = "0.1.0"\n', encoding="utf-8")
        (amb_p / "src" / "one.sdr").write_text(
            "pub verified def k(x: Int): Int\n    ensures r -> r == x\n= x\n",
            encoding="utf-8",
        )
        (amb_p / "src" / "two.sdr").write_text(
            "pub verified def k(x: Int): Int\n    ensures r -> r == x\n= x\n",
            encoding="utf-8",
        )
        (amb_p / "src" / "main.sdr").write_text("def main(): Void = ()\n", encoding="utf-8")
        r_amb0 = run([sidra, "verify", "--no-cache", "--check-wired", "--json", "--solver", z3_bin, "."], cwd=amb_p)
        assert r_amb0.returncode == 1 and set(json.loads(r_amb0.stdout)["orphan_kernels"]) == {"one.k", "two.k"}, r_amb0.stdout
        r_amb_short = run([sidra, "verify", "--no-cache", "--check-wired", "--allow-unwired=k", "--json", "--solver", z3_bin, "."], cwd=amb_p)
        assert r_amb_short.returncode != 0, f"Ambiguous short --allow-unwired=k must fail closed:\n{r_amb_short.stdout}\n{r_amb_short.stderr}"
        amb_err = r_amb_short.stderr + r_amb_short.stdout
        assert "ambiguous" in amb_err and "one.k" in amb_err and "two.k" in amb_err, amb_err
        r_amb_exact = run([sidra, "verify", "--no-cache", "--check-wired", "--allow-unwired=one.k", "--json", "--solver", z3_bin, "."], cwd=amb_p)
        assert r_amb_exact.returncode == 1, (r_amb_exact.stdout, r_amb_exact.stderr)
        assert json.loads(r_amb_exact.stdout)["orphan_kernels"] == ["two.k"], r_amb_exact.stdout

        # 8c) Ordinary user functions starting with `closure` (`worker.closureCaller -> worker.closureKernel`)
        #     MUST NOT be misclassified as same-origin lifted closures (P1-6)
        cls_nm_p = tmp / "closure_name_origin"
        (cls_nm_p / "src").mkdir(parents=True)
        (cls_nm_p / "sidra.toml").write_text('name = "closure_name_origin"\nversion = "0.1.0"\n', encoding="utf-8")
        (cls_nm_p / "src" / "worker.sdr").write_text(
            "verified def closureKernel(x: Int): Int\n    ensures r -> r == x + 1\n= x + 1\n"
            "pub def closureCaller(x: Int): Int = closureKernel(x)\n",
            encoding="utf-8",
        )
        (cls_nm_p / "src" / "main.sdr").write_text(
            "use worker.closureCaller\ndef main(): Void = { let _ = closureCaller(6); () }\n",
            encoding="utf-8",
        )
        r_cn = run([sidra, "verify", "--no-cache", "--check-wired", "--json", "--solver", z3_bin, "."], cwd=cls_nm_p)
        assert r_cn.returncode == 0, f"worker.closureCaller -> worker.closureKernel misclassified as same-origin:\n{r_cn.stdout}\n{r_cn.stderr}"
        assert json.loads(r_cn.stdout)["orphans"] == 0, r_cn.stdout

        # 8d) External production directory `tools/` containing `tools/main.sdr` preserves `$root.main` entry identity
        #     AND project package graph (`use pkg.lib.helper`), while still scanning unimported sibling modules (R2 P1-1)
        tools_p = tmp / "ext_tools_proj"
        (tools_p / "src").mkdir(parents=True)
        (tools_p / "tools").mkdir(parents=True)
        (tools_p / "sidra.toml").write_text('name = "ext_tools_proj"\nversion = "0.1.0"\n', encoding="utf-8")
        (tools_p / "src" / "lib.sdr").write_text(
            "pub def helper(x: Int): Int = x + 1\n",
            encoding="utf-8",
        )
        (tools_p / "tools" / "main.sdr").write_text(
            "use ext_tools_proj.lib.helper\n"
            "verified def toolK(x: Int): Int\n"
            "    ensures r -> r == x + 1\n"
            "= x + 1\n"
            "def main(): Void = { let _ = helper(toolK(1)); () }\n",
            encoding="utf-8",
        )
        for tools_arg in ("tools", "tools/main.sdr"):
            r_tl = run([sidra, "verify", "--no-cache", "--check-wired", "--json", "--solver", z3_bin, tools_arg], cwd=tools_p)
            assert r_tl.returncode == 0, (tools_arg, r_tl.stdout, r_tl.stderr)
            d_tl = json.loads(r_tl.stdout)
            assert d_tl["ok"] is True and d_tl["orphans"] == 0 and d_tl["functions"] == 1, (tools_arg, d_tl)
        # Adding an unimported sibling `tools/unused.sdr` with an orphan kernel must be caught by `tools`
        # while `tools/main.sdr`'s own `toolK` stays wired via `$root.main`!
        (tools_p / "tools" / "unused.sdr").write_text(
            "pub verified def toolOrphan(x: Int): Int\n"
            "    ensures r -> r == x\n"
            "= x\n",
            encoding="utf-8",
        )
        r_tl_dir2 = run([sidra, "verify", "--no-cache", "--check-wired", "--json", "--solver", z3_bin, "tools"], cwd=tools_p)
        assert r_tl_dir2.returncode == 1, (r_tl_dir2.stdout, r_tl_dir2.stderr)
        d_tl_dir2 = json.loads(r_tl_dir2.stdout)
        assert [n.rsplit(".", 1)[-1] for n in d_tl_dir2["orphan_kernels"]] == ["toolOrphan"], d_tl_dir2
        r_tl_file2 = run([sidra, "verify", "--no-cache", "--check-wired", "--json", "--solver", z3_bin, "tools/main.sdr"], cwd=tools_p)
        assert r_tl_file2.returncode == 0 and json.loads(r_tl_file2.stdout)["orphans"] == 0, r_tl_file2.stdout

        # 9) Library mode `--allow-pub-unwired`: unified root & exemption semantics for `sample.sdr` vs `one.sdr` (R2 P1-2)
        #    and attached private kernel in `sample.sdr` must NOT be promoted to root
        for first_mod in ("sample.sdr", "one.sdr"):
            lib_p = tmp / f"lib_{first_mod[:-4]}"
            (lib_p / "src").mkdir(parents=True)
            (lib_p / "sidra.toml").write_text('name = "sample"\nversion = "0.1.0"\n', encoding="utf-8")
            (lib_p / "src" / first_mod).write_text("pub def hello(x: Int): Int = x\n", encoding="utf-8")
            (lib_p / "src" / "api.sdr").write_text(
                "verified def priv(x: Int): Int\n    ensures r -> r == x + 1\n= x + 1\n"
                "pub verified def applyApi(x: Int): Int\n    ensures r -> r == x + 1\n= priv(x)\n",
                encoding="utf-8",
            )
            r_lib = run([sidra, "verify", "--no-cache", "--check-wired", "--allow-pub-unwired", "--json", "--solver", z3_bin, "."], cwd=lib_p)
            assert r_lib.returncode == 0, (first_mod, r_lib.stdout, r_lib.stderr)
            d_lib = json.loads(r_lib.stdout)
            assert d_lib["ok"] is True and d_lib["orphans"] == 0, (first_mod, d_lib)
            # Adding an attached private orphan in the entry/first module AND a detached private orphan in `api.sdr`
            # must BOTH still fail under `--allow-pub-unwired`
            (lib_p / "src" / first_mod).write_text(
                "pub def hello(x: Int): Int = x\n"
                "verified def attachedDead(x: Int): Int\n    ensures r -> r == x\n= x\n",
                encoding="utf-8",
            )
            (lib_p / "src" / "api.sdr").write_text(
                "verified def priv(x: Int): Int\n    ensures r -> r == x + 1\n= x + 1\n"
                "verified def trulyDead(x: Int): Int\n    ensures r -> r == x\n= x\n"
                "pub verified def applyApi(x: Int): Int\n    ensures r -> r == x + 1\n= priv(x)\n",
                encoding="utf-8",
            )
            r_lib2 = run([sidra, "verify", "--no-cache", "--check-wired", "--allow-pub-unwired", "--json", "--solver", z3_bin, "."], cwd=lib_p)
            assert r_lib2.returncode == 1, (first_mod, r_lib2.stdout, r_lib2.stderr)
            d_lib2 = json.loads(r_lib2.stdout)
            assert {n.rsplit(".", 1)[-1] for n in d_lib2["orphan_kernels"]} == {"attachedDead", "trulyDead"}, (first_mod, d_lib2)

        # 10) 26-layer diamond shared ADT performance regression (must finish in < 500ms, R2 P1-4)
        diamond_lines = []
        for lvl in range(26):
            diamond_lines.append(f"data L{lvl} {{ L{lvl}A(L{lvl + 1}), L{lvl}B(L{lvl + 1}), L{lvl}Leaf }}")
        diamond_lines.append("data L26 { L26Leaf }")
        diamond_lines.append(
            "verified def inc(x: Int): Int\n"
            "    ensures r -> r == x + 1\n"
            "= x + 1\n"
            "def main(): Void = {\n"
            "    let _ = L0Leaf;\n"
            "    let _ = inc(1);\n"
            "    ()\n"
            "}\n"
        )
        p_dia = tmp / "diamond26.sdr"
        p_dia.write_text("\n".join(diamond_lines), encoding="utf-8", newline="\n")
        t0 = time.monotonic()
        r_dia = run([sidra, "verify", "--no-project", "--no-cache", "--check-wired", "--json", "--solver", z3_bin, str(p_dia)])
        dt_ms = (time.monotonic() - t0) * 1000.0
        assert r_dia.returncode == 0, (r_dia.stdout, r_dia.stderr)
        d_dia = json.loads(r_dia.stdout)
        assert d_dia["ok"] is True and d_dia["orphans"] == 0, d_dia
        assert dt_ms < 500.0, f"26-layer diamond ADT --check-wired took {dt_ms:.1f}ms (expected < 500ms)"

        # 11) Declaration-order independence & concurrency determinism (SIDRA_JOBS=1 vs 4)
        order_a = """
verified def k1(x: Int): Int
    ensures r -> r == x + 1
= x + 1
verified def k2(x: Int): Int
    ensures r -> r == x + 2
= x + 2
def main(): Void = { let _ = k1(1); () }
"""
        order_b = """
def main(): Void = { let _ = k1(1); () }
verified def k2(x: Int): Int
    ensures r -> r == x + 2
= x + 2
verified def k1(x: Int): Int
    ensures r -> r == x + 1
= x + 1
"""
        ra, da = verify_single("ord_a", order_a, env={**os.environ, "SIDRA_JOBS": "1"})
        rb, db = verify_single("ord_b", order_b, env={**os.environ, "SIDRA_JOBS": "4"})
        assert ra.returncode == 1 and rb.returncode == 1
        assert da["orphan_kernels"] == ["k2"] and db["orphan_kernels"] == ["k2"], (da, db)

    print(f"PASS [verify_check_wired]: roots, contracts, shadowing, field-sensitive tuple/record/Cell 0-CFA, discovery, test paths, library --allow-pub-unwired, conflicts, 26-layer diamond ({dt_ms:.0f}ms < 500ms), order/concurrency invariants verified")


def test_verify_simd_and_oz_kernels(sidra: str, z3_bin: str, repo_root: Path) -> None:
    """Positive proofs + negative mutants (using exact production contracts) for std.simd & Core -Oz verified kernels."""
    def extract_prod_fn(src_text: str, fn_name: str) -> str:
        marker = f"pub verified def {fn_name}("
        start = src_text.index(marker)
        tail = src_text[start:]
        lines = tail.splitlines()
        out = []
        for idx, line in enumerate(lines):
            if idx > 0 and line == "":
                break
            out.append(line)
        return "\n".join(out)

    simd_src = (repo_root / "stdlib" / "std" / "simd.sdr").read_text(encoding="utf-8")
    core_src = (repo_root / "src" / "core.sdr").read_text(encoding="utf-8")

    with tempfile.TemporaryDirectory(prefix="sidra_verify_simd_oz_") as td:
        tmp = Path(td)

        # 1. Production std.simd & Core -Oz decision kernels verify cleanly with zero unknowns.
        #    Preserve all 3 filtered repo-root `--check-wired --fn <cfn> .` checks in the same
        #    batch (`coreCache` loads `.` once and reuses it across all 3 filtered wiring passes).
        core_fns = ["coEffectiveDirMaxCost", "coDirInlineBudgetAllows", "coreNeedsDevTailRecLowering"]
        pos_jobs: list[dict] = [
            {"id": "std.simd", "file": "std.simd", "no_cache": True, "timeout": 60000},
            *(
                {
                    "id": f"core_oz:{cfn}",
                    "file": ".",
                    "no_cache": True,
                    "check_wired": True,
                    "fn": [cfn],
                }
                for cfn in core_fns
            ),
        ]
        pos_res = _run_verify_batch(sidra, z3_bin, pos_jobs, cwd=repo_root)
        ec_simd, d_simd = pos_res["std.simd"]
        assert ec_simd == 0, f"std.simd verify failed:\n{d_simd}"
        assert d_simd["ok"] is True and d_simd["failed"] == 0 and d_simd["unknown"] == 0, d_simd
        for cfn in core_fns:
            ec_cfn, d_cfn = pos_res[f"core_oz:{cfn}"]
            assert ec_cfn == 0, f"{cfn} --check-wired failed:\n{d_cfn}"
            assert (
                d_cfn["ok"] is True
                and d_cfn["failed"] == 0
                and d_cfn["unknown"] == 0
                and d_cfn["functions"] == 1
                and d_cfn.get("check_wired") is True
                and d_cfn.get("orphans") == 0
                and d_cfn.get("orphan_kernels") == []
            ), (cfn, d_cfn)

        # 2. Negative mutants reusing exact production contracts (strictly mutating body after `\n= `, preserving contract header verbatim)
        def make_mutant(prod_src: str, fn_name: str, old_body: str, new_body: str, prefix: str = "") -> str:
            block = extract_prod_fn(prod_src, fn_name)
            m_eq = re.search(r"\n[ \t]*= ", block)
            assert m_eq is not None, f"body separator not found in {fn_name}:\n{block}"
            eq_idx = m_eq.start()
            contract_hdr = block[:eq_idx]
            body_part = block[eq_idx:]
            assert old_body in body_part, f"old body not found in {fn_name} body:\n{body_part}"
            mutated_body = body_part.replace(old_body, new_body, 1)
            assert mutated_body != body_part, f"body mutation was a no-op in {fn_name}"
            mutated = contract_hdr + mutated_body
            assert mutated[:eq_idx] == contract_hdr, f"contract header unexpectedly modified in {fn_name}"
            return (prefix + "\n" + mutated if prefix else mutated).strip() + "\n"

        simd_range_prefix = "use std.simd.simdRangeValid\n"
        co_budget_prefix = extract_prod_fn(core_src, "coInlineBudgetAllows") + "\n\n" + extract_prod_fn(core_src, "coEffectiveDirMaxCost") + "\n"

        mutants = [
            # simdRotMask: wrong mask & OOB-zeroing (fails modular equivalence)
            ("mut_rot_mask_oob", "simdRotMask", make_mutant(simd_src, "simdRotMask", "= amt & (width - 1)", "= amt & width")),
            ("mut_rot_mask_oob_zero", "simdRotMask", make_mutant(simd_src, "simdRotMask", "= amt & (width - 1)", "= if (amt < 0 || amt >= width) 0 else amt")),
            # simdAlignRightShift16: off-by-one shift immediate
            ("mut_align_right_shift_off_by_one", "simdAlignRightShift16", make_mutant(simd_src, "simdAlignRightShift16", "= 16 - k", "= 15 - k")),
            # simdPack2U32ToI64: overlapping shift & upper-bit leakage when hi == 0
            ("mut_pack_2u32_overlap", "simdPack2U32ToI64", make_mutant(simd_src, "simdPack2U32ToI64", "= (lo & 0xFFFFFFFF) | ((hi & 0xFFFFFFFF) << 32)", "= (lo & 0xFFFFFFFF) | ((hi & 0xFFFFFFFF) << 31)")),
            ("mut_pack_2u32_hi_leak", "simdPack2U32ToI64", make_mutant(simd_src, "simdPack2U32ToI64", "= (lo & 0xFFFFFFFF) | ((hi & 0xFFFFFFFF) << 32)", "= (lo & 0xFFFFFFFF) | (((hi | 1) & 0xFFFFFFFF) << 32)")),
            # simdPack4U8ToU32: truncated top byte & upper-32-bit leakage
            ("mut_pack_4u8_trunc", "simdPack4U8ToU32", make_mutant(simd_src, "simdPack4U8ToU32", "| ((b3 & 255) << 24)", "| ((b3 & 127) << 24)")),
            ("mut_pack_4u8_hi_bits", "simdPack4U8ToU32", make_mutant(simd_src, "simdPack4U8ToU32", "| ((b3 & 255) << 24)", "| ((b3 & 255) << 24) | (1 << 32)")),
            # simdRange4Valid: omitted 4th lane & always-false completeness failure
            ("mut_range4_drop_lane3", "simdRange4Valid", make_mutant(simd_src, "simdRange4Valid", "&& simdRangeValid(len, off3, width)", "&& simdRangeValid(len, off2, width)", simd_range_prefix)),
            ("mut_range4_always_false", "simdRange4Valid", make_mutant(simd_src, "simdRange4Valid", "= simdRangeValid(len, off0, width)\n    && simdRangeValid(len, off1, width)\n    && simdRangeValid(len, off2, width)\n    && simdRangeValid(len, off3, width)", "= false", simd_range_prefix)),
            # simdStridedRangeValid: short lane count & always-rejecting multi-lane completeness failure
            ("mut_strided_range_short_count", "simdStridedRangeValid", make_mutant(simd_src, "simdStridedRangeValid", "(count - 1) * stride <= len - width - base)", "(count - 2) * stride <= len - width - base)")),
            ("mut_strided_range_always_false_multi", "simdStridedRangeValid", make_mutant(simd_src, "simdStridedRangeValid", "= stride >= 0 && base >= 0 && len >= width && base <= len - width\n    && (count == 1 || (stride <= 144115188075855871 && (count - 1) * stride <= len - width - base))", "= count == 1 && stride >= 0 && base >= 0 && len >= width && base <= len - width")),
            # 64B SIMD bitmask, batch, UTF-8/UTF-16, lowest-bit order, Nth-bit rank conservation & 4x16 segment-rank kernels
            ("mut_pack_4u16_shift", "simdPack4U16ToI64", make_mutant(simd_src, "simdPack4U16ToI64", "<< 48", "<< 47")),
            ("mut_tail_mask64_short", "simdTailMask64", make_mutant(simd_src, "simdTailMask64", "(1 << rem) - 1", "(1 << (rem - 1)) - 1", "use std.bits.popCount")),
            ("mut_scan_batch63_wrap", "simdScanBatchEnd63", make_mutant(simd_src, "simdScanBatchEnd63", "if (groups > 63) 63", "if (groups > 64) 64")),
            ("mut_utf8_u16_sign", "simdUtf8ToUtf16Units", make_mutant(simd_src, "simdUtf8ToUtf16Units", "+ lead4Count", "- lead4Count")),
            ("mut_blk_off_strict", "simdBlockOffsetValid", make_mutant(simd_src, "simdBlockOffsetValid", "bytesRangeValid(len, off, 0)", "bytesRangeValid(len, off, 1)", "use std.bytes.bytesRangeValid")),
            ("mut_clear_low16_mask", "simdClearLowestBit16", make_mutant(simd_src, "simdClearLowestBit16", "mask16 & (mask16 - 1)", "mask16 & (mask16 - 2)")),
            ("mut_clear_low16_bit1_first", "simdClearLowestBit16", make_mutant(simd_src, "simdClearLowestBit16", "= mask16 & (mask16 - 1)", "= if ((mask16 & 2) != 0) mask16 ^ 2 else mask16 & (mask16 - 1)")),
            ("mut_select_nth_plus1", "simdSelectNthBit16", make_mutant(simd_src, "simdSelectNthBit16", "trailingZeros(cur)", "trailingZeros(cur) + 1", "use std.bits.{popCount, trailingZeros}\nuse std.simd.simdClearLowestBit16")),
            ("mut_select4x16_off", "simdSelectBlock4x16", make_mutant(simd_src, "simdSelectBlock4x16", "(2, 32, r2)", "(2, 16, r2)")),
            ("mut_select4x16_rank", "simdSelectBlock4x16", make_mutant(simd_src, "simdSelectBlock4x16", "(3, 48, r2 - c2)", "(3, 48, r2)")),
            ("mut_nth_step_drop_seen", "simdFindNthStep", make_mutant(simd_src, "simdFindNthStep", "seen + blockCount", "blockCount")),
            ("mut_nth_step_bad_rank", "simdFindNthStep", make_mutant(simd_src, "simdFindNthStep", "(true, rem, relOff, seen)", "(true, nth, relOff, seen)")),
            ("mut_nth_step_bad_adv", "simdFindNthStep", make_mutant(simd_src, "simdFindNthStep", "relOff + width", "relOff + 1")),
            # Wave 1 ByteScan kernels: cursor clamp, forward step, 4x16 first/last select, 64-bit drain, reverse step, U8 threshold, any3 normalizer, memmem window & dual-load step
            ("mut_clamp_neg", "simdClampCursor", make_mutant(simd_src, "simdClampCursor", "if (pos <= 0) 0", "if (pos <= 0) -1")),
            ("mut_clamp_hi", "simdClampCursor", make_mutant(simd_src, "simdClampCursor", "else if (pos >= len) len", "else if (pos > len) pos")),
            ("mut_fwd_step_skip65", "simdForwardStep", make_mutant(simd_src, "simdForwardStep", "(true, off + width)", "(true, off + width + 1)", "use std.bytes.bytesRangeValid")),
            ("mut_fwd_step_strict_lt", "simdForwardStep", make_mutant(simd_src, "simdForwardStep", "if (off <= len - width)", "if (off < len - width)", "use std.bytes.bytesRangeValid")),
            ("mut_sel_first_plus1", "simdSelectFirst4x16", make_mutant(simd_src, "simdSelectFirst4x16", "else trailingZeros(p64)", "else trailingZeros(p64) + 1", "use std.bits.trailingZeros\nuse std.simd.simdPack4U16ToI64")),
            ("mut_sel_first_zero", "simdSelectFirst4x16", make_mutant(simd_src, "simdSelectFirst4x16", "if (p64 == 0) -1", "if (p64 == 0) 0", "use std.bits.trailingZeros\nuse std.simd.simdPack4U16ToI64")),
            ("mut_sel_last_off1", "simdSelectLast4x16", make_mutant(simd_src, "simdSelectLast4x16", "63 - leadingZeros(p64)", "62 - leadingZeros(p64)", "use std.bits.leadingZeros\nuse std.simd.simdPack4U16ToI64")),
            ("mut_sel_last_tz", "simdSelectLast4x16", make_mutant(simd_src, "simdSelectLast4x16", "63 - leadingZeros(p64)", "trailingZeros(p64)", "use std.bits.{leadingZeros, trailingZeros}\nuse std.simd.simdPack4U16ToI64")),
            ("mut_drain64_zero_rem", "simdDrainMask64Step", make_mutant(simd_src, "simdDrainMask64Step", "bits & (bits - 1)", "0", "use std.bits.{popCount, trailingZeros}")),
            ("mut_drain64_plus1", "simdDrainMask64Step", make_mutant(simd_src, "simdDrainMask64Step", "trailingZeros(bits)", "trailingZeros(bits) + 1", "use std.bits.{popCount, trailingZeros}")),
            ("mut_rev_strict_gt", "simdRevStepBase", make_mutant(simd_src, "simdRevStepBase", "if (curEnd >= width)", "if (curEnd > width)")),
            ("mut_rev_plus1", "simdRevStepBase", make_mutant(simd_src, "simdRevStepBase", "(true, curEnd - width)", "(true, curEnd - width + 1)")),
            ("mut_thresh_zero", "simdThresholdClass", make_mutant(simd_src, "simdThresholdClass", "if (bound <= 0)", "if (bound < 0)")),
            ("mut_thresh_255", "simdThresholdClass", make_mutant(simd_src, "simdThresholdClass", "else if (bound > 255)", "else if (bound >= 255)")),
            ("mut_norm3_drop_b3", "simdNormalizeAny3", make_mutant(simd_src, "simdNormalizeAny3", "else if (d3) (2, b1, b3, 0)", "else if (d3) (1, b1, 0, 0)")),
            ("mut_norm3_no_dedup", "simdNormalizeAny3", make_mutant(simd_src, "simdNormalizeAny3", "let d2 = v2 && b2 != b1;", "let d2 = v2;")),
            ("mut_memmem_plan_oob", "simdMemmemPlan", make_mutant(simd_src, "simdMemmemPlan", "if (needleLen < 0 || start > hayLen)", "if (needleLen < 0)", "use std.simd.simdClampCursor")),
            ("mut_memmem_plan_shift0", "simdMemmemPlan", make_mutant(simd_src, "simdMemmemPlan", "(0, s0, s0)", "(0, hayLen, hayLen)", "use std.simd.simdClampCursor")),
            ("mut_memmem_plan_shift1", "simdMemmemPlan", make_mutant(simd_src, "simdMemmemPlan", "(1, s0, hayLen - 1)", "(1, hayLen - 1, hayLen - 1)", "use std.simd.simdClampCursor")),
            ("mut_memmem_plan_shift2", "simdMemmemPlan", make_mutant(simd_src, "simdMemmemPlan", "(2, s0, hayLen - needleLen)", "(2, hayLen - needleLen, hayLen - needleLen)", "use std.simd.simdClampCursor")),
            ("mut_memmem_blk_oob", "simdMemmemBlockValid", make_mutant(simd_src, "simdMemmemBlockValid", "(blockWidth - 1) <= (hayLen - needleLen) - off", "(blockWidth - 2) <= (hayLen - needleLen) - off", "use std.bytes.bytesRangeValid")),
            ("mut_memmem_step_skip", "simdMemmemBlockStep", make_mutant(simd_src, "simdMemmemBlockStep", "(true, off + blockWidth)", "(true, off + blockWidth + 1)", "use std.bytes.bytesRangeValid\nuse std.simd.simdMemmemBlockValid")),
            # Core -Oz inline budget & dev tailrec lowering: compact overriding sizeOnly, constant cost 1, enabling WasmGC -Oz joinrec
            ("mut_dir_max_cost_compact_override", "coEffectiveDirMaxCost", make_mutant(core_src, "coEffectiveDirMaxCost", "= if (isSizeOnly) 2 else if (isCompact) 8 else maxCostNonCompact", "= if (isCompact) 8 else if (isSizeOnly) 2 else maxCostNonCompact")),
            ("mut_dir_inline_const_cost_1", "coDirInlineBudgetAllows", make_mutant(core_src, "coDirInlineBudgetAllows", "= coInlineBudgetAllows(\n    cost,", "= coInlineBudgetAllows(\n    1,", co_budget_prefix)),
            ("mut_dev_tailrec_enables_wasmgc_oz", "coreNeedsDevTailRecLowering", make_mutant(core_src, "coreNeedsDevTailRecLowering", "= !runInline && (!isEscapeDisabled || isRepl)", "= !runInline")),
        ]

        # Loop rank-conservation mutant (`rem - 1 -> rem - 2` in simdSelectNthBit16): must refute rank-conservation `invariant_preserve`
        nth_rem2_src = make_mutant(
            simd_src,
            "simdSelectNthBit16",
            "rem - 1",
            "rem - 2",
            "use std.bits.{popCount, trailingZeros}\nuse std.simd.simdClearLowestBit16",
        )
        mut_jobs: list[dict] = []
        for mname, _target_fn, src in mutants:
            fp = str(tmp / f"{mname}.sdr")
            mut_jobs.append({
                "id": mname,
                "file": fp,
                "no_project": True,
                "no_cache": True,
                "overlays": [{"path": fp, "content": src}],
            })
        fp_rem2 = str(tmp / "mut_select_nth_rem2.sdr")
        mut_jobs.append({
            "id": "mut_select_nth_rem2",
            "file": fp_rem2,
            "no_project": True,
            "no_cache": True,
            "timeout": 15000,
            "overlays": [{"path": fp_rem2, "content": nth_rem2_src}],
        })
        mut_res = _run_verify_batch(sidra, z3_bin, mut_jobs)
        for mname, target_fn, _src in mutants:
            ec, dm = mut_res[mname]
            assert ec != 0, f"Mutant {mname} unexpectedly verified:\n{dm}"
            refuted = [
                o for o in dm.get("obligations", [])
                if o.get("fn") == target_fn and o.get("kind") == "ensures" and o.get("verdict") == "refuted"
            ]
            assert refuted, f"Mutant {mname} did not refute `ensures` on `{target_fn}`: {dm}"

        ec_rem2, dm_rem2 = mut_res["mut_select_nth_rem2"]
        assert ec_rem2 != 0, f"Mutant mut_select_nth_rem2 unexpectedly verified:\n{dm_rem2}"
        assert dm_rem2.get("unknown", 0) == 0, dm_rem2
        refuted_rank = [
            o for o in dm_rem2.get("obligations", [])
            if o.get("fn") == "simdSelectNthBit16"
            and o.get("kind") == "invariant_preserve"
            and o.get("verdict") == "refuted"
            and "popCount(m ^ cur) + rem == target" in o.get("source_line", "")
        ]
        assert refuted_rank, f"Mutant mut_select_nth_rem2 did not refute rank-conservation invariant_preserve: {dm_rem2}"

    print(f"PASS [verify_simd_and_oz_kernels]: production std.simd + 3 Core kernels + {len(mutants) + 1} negative mutants (ensures & rank-invariant refuted) verified")


def test_verify_state_for_entry_soundness(sidra: str, runtime: str, z3_bin: str, repo_root: Path) -> None:
    """PR #451 R2 soundness regression: non-direct state `for` entries (early exit,
    shadowed same-name outer var, prefix/branch cell writes, multi-arg mid-way exit,
    nested boundaries, zero-param loops, all-exit entries, unmodeled `if` conditions)
    plus `--contracts=check` runtime parity and protocol mutation checks."""
    with tempfile.TemporaryDirectory(prefix="sidra_state_for_entry_") as td:
        tmp = Path(td)

        # 1. Negative cases must be rejected statically AND fail at runtime under --contracts=check.
        neg_cases = [
            (
                "entry2_early_exit",
                """
pub verified def early(flag: Bool): Int
    ensures r -> r == 0
= boundary done {
    for (i = if (flag) exit done 9 else 42) { 0 }
}
def main(): Void = printLn(f"{early(true)}")
""",
                "ensures",
            ),
            (
                "same_shadow_outer",
                """
pub verified def same(flag: Bool): Int
    ensures r -> r == 0
= {
    let i = 0;
    boundary out {
        for (i = if (flag) exit out 0 else 42)
            invariant i == 0
        { i }
    }
}
def main(): Void = printLn(f"{same(false)}")
""",
                "invariant_init",
            ),
            (
                "entry6_prefix_write",
                """
use std.option.{Option, Some, None}
pub verified def early(x: Option Int): Option Int = {
    let c = cell 0;
    let _ = for (i = { c <- 7; x? }) invariant true { i };
    assert(@c == 0);
    Some(@c)
}
def main(): Void = printLn(f"{early(Some(1)) ?? (-1)}")
""",
                "assert",
            ),
            (
                "multi_arg_mid_exit_bad",
                """
pub verified def mid(flag: Bool): Int
    ensures r -> r == 32
= {
    let c = cell 0;
    boundary done {
        for (a = { c <- 1; 10 }, b = if (flag) exit done @c else { c <- 2; 20 })
            invariant a == 10 && b == 20 && @c == 2
        { a + b + @c }
    }
}
def main(): Void = printLn(f"{mid(true)}")
""",
                "ensures",
            ),
            (
                "nested_boundary_bad",
                """
pub verified def nested(a: Bool, b: Bool): Int
    ensures r -> if (a) r == 1 else r == 3
= boundary outerB {
    boundary innerB {
        for (i = if (a) exit outerB 1 else if (b) exit innerB 2 else 3)
            invariant i == 3
        { i }
    }
}
def main(): Void = printLn(f"{nested(false, true)}")
""",
                "ensures",
            ),
            (
                "cross_boundary_exit_bad",
                """
pub verified def cross(flag: Bool): Int
    ensures r -> r == 7
= {
    let c = cell 0;
    boundary outer {
        boundary inner {
            for (i = if (flag) exit inner 9 else { c <- 7; 0 })
                invariant @c == 7
            { exit outer @c }
        }
    }
}
def main(): Void = printLn(f"{cross(true)}")
""",
                "ensures",
            ),
            (
                "branch3_zero_param_cross_bad",
                """
pub verified def select(a: Bool): Int
    ensures r -> r == 7
= boundary out {
    if (a) for () invariant true { exit out 7 } else exit out 9
}
def main(): Void = printLn(f"{select(false)}")
""",
                "ensures",
            ),
            (
                "branch2_mixed_entry_body_exit_bad",
                """
pub verified def check(a: Bool, b: Bool): Int
    ensures r -> r != 9
= boundary done {
    if (a) for (i = if (b) exit done 1 else 2)
        invariant i == 2
        { exit done 7 }
    else 9
}
def main(): Void = printLn(f"{check(false, false)}")
""",
                "ensures",
            ),
            (
                "path_nested_no_write_bad",
                """
pub verified def guard(a: Bool): Int
    ensures r -> r != 9
= boundary outer {
    boundary inner {
        for (i = if (a) exit inner 9 else 0)
            invariant i == 0
        { exit outer 7 }
    }
}
def main(): Void = printLn(f"{guard(true)}")
""",
                "ensures",
            ),
            (
                "user_param_named_unmodeled_cond",
                """
pub verified def id(unmodeled_cond: Int): Int
    ensures r -> r == 0
= unmodeled_cond
def main(): Void = printLn(f"{id(1)}")
""",
                "ensures",
            ),
            (
                "alljump_wrong_post_concrete_fail",
                """
pub verified def pickBad(n: Int, pred: Int -> Bool): Int
    ensures r -> r == 8
= boundary done {
    match pred(n) {
        true -> exit done 7,
        false -> exit done 7,
    }
}
def main(): Void = printLn(f"{pickBad(0, x -> x == 0)}")
""",
                "ensures",
            ),
            (
                "vec_pop_stale_len_rejected",
                """
use std.math.sin
use std.vec.{Vec, vecNew, vecPush, vecLen, vecPop}
pub verified def probe(n: Int): Int = {
    let v: Vec Int = vecNew();
    vecPush(v, 42);
    boundary outer {
        let _ = boundary inner {
            match (sin(intToFloat(n)) > 0.0) {
                true -> { let _ = vecPop(v); exit inner 7 },
                false -> exit outer 8,
            }
        };
        assert(vecLen(v) == 1);
        exit outer 8
    }
}
def main(): Void = printLn(f"{probe(1)}")
""",
                "assert",
            ),
            (
                "map_remove_stale_len_rejected",
                """
use std.math.sin
use std.map.{Map, mapNew, mapInsert, mapRemove, mapLen}
pub verified def probe(n: Int): Int = {
    let m: Map Int Int = mapNew();
    mapInsert(m, 1, 42);
    boundary outer {
        let _ = boundary inner {
            match (sin(intToFloat(n)) > 0.0) {
                true -> { let _ = mapRemove(m, 1); exit inner 7 },
                false -> exit outer 8,
            }
        };
        assert(mapLen(m) == 1);
        exit outer 8
    }
}
def main(): Void = printLn(f"{probe(1)}")
""",
                "assert",
            ),
            (
                "map_remove_stale_dom_rejected",
                """
use std.math.sin
use std.map.{Map, mapNew, mapInsert, mapRemove, mapContains}
pub verified def probe(n: Int): Int = {
    let m: Map Int Int = mapNew();
    mapInsert(m, 1, 42);
    boundary outer {
        let _ = boundary inner {
            match (sin(intToFloat(n)) > 0.0) {
                true -> { let _ = mapRemove(m, 1); exit inner 7 },
                false -> exit outer 8,
            }
        };
        assert(mapContains(m, 1));
        exit outer 8
    }
}
def main(): Void = printLn(f"{probe(1)}")
""",
                "assert",
            ),
            (
                "common_local_let_wrong_post",
                """
pub verified def pickBad(n: Int, pred: Int -> Bool): Int
    ensures r -> r == 8
= boundary done {
    let k = 7;
    match pred(n) {
        true -> exit done k,
        false -> exit done k,
    }
}
def main(): Void = printLn(f"{pickBad(0, x -> x == 0)}")
""",
                "ensures",
            ),
            (
                "cellhalf_mixed_wrong_post",
                """
use std.math.sin
pub verified def probe(n: Int): Int
    ensures r -> r == 8
= {
    let c = cell 0;
    let _ = boundary done {
        match (sin(intToFloat(n)) > 0.0) {
            true -> { c <- 7; exit done 1 },
            false -> { c <- 7; 2 },
        }
    };
    @c
}
def main(): Void = printLn(f"{probe(0)}")
""",
                "ensures",
            ),
        ]

        # Prepare all static verify cases (16 neg + 2 sin + 4 unmodeled-match + 1 pos) in a single batch.
        onlyzero_src = (
            "use std.math.sin\n"
            "pub verified def opaque(n: Int): Int\n"
            "    requires n == 0\n"
            "    ensures r -> r == 3\n"
            "= {\n"
            "    let c = cell 0;\n"
            "    let _ = boundary done {\n"
            "        for (i = if (sin(intToFloat(n)) > 0.0) { c <- 9; exit done 1 } else { c <- 3; 42 })\n"
            "            invariant @c == 3 && i == 42\n"
            "        { i }\n"
            "    };\n"
            "    @c\n"
            "}\n"
        )
        sinok_src = (
            "use std.math.sin\n"
            "pub verified def opaque(n: Int): Int\n"
            "    ensures r -> r == 3 || r == 9\n"
            "= {\n"
            "    let c = cell 0;\n"
            "    let _ = boundary done {\n"
            "        for (i = if (sin(intToFloat(n)) > 0.0) { c <- 9; exit done 1 } else { c <- 3; 42 })\n"
            "            invariant @c == 3 && i == 42\n"
            "        { i }\n"
            "    };\n"
            "    @c\n"
            "}\n"
        )
        unk_cases = [
            (
                "matchall_diff_unknown",
                "pub verified def probe(n: Int, f: Int -> Bool): Int\n"
                "    ensures r -> r == 7\n"
                "= boundary done {\n"
                "    for () invariant true {\n"
                "        match f(n) {\n"
                "            true -> exit done 7,\n"
                "            false -> exit done 9,\n"
                "        }\n"
                "    }\n"
                "}\n",
            ),
            (
                "matchhalf_mixed_unknown",
                "pub verified def probe(n: Int, f: Int -> Bool): Int\n"
                "    ensures r -> r == 7\n"
                "= boundary done {\n"
                "    for () invariant true {\n"
                "        match f(n) {\n"
                "            true -> exit done 7,\n"
                "            false -> 9,\n"
                "        }\n"
                "    }\n"
                "}\n",
            ),
            (
                "vecloop_pop_one_arm_unknown",
                "use std.math.sin\n"
                "use std.vec.{Vec, vecNew, vecPush, vecPop, vecLen}\n"
                "pub verified def probe(n: Int): Int\n"
                "    ensures r -> r == 1\n"
                "= {\n"
                "    let v: Vec Int = vecNew();\n"
                "    vecPush(v, 42);\n"
                "    let _ = boundary done {\n"
                "        for () invariant true {\n"
                "            match (sin(intToFloat(n)) > 0.0) {\n"
                "                true -> { let _ = vecPop(v); exit done 7 },\n"
                "                false -> exit done 7,\n"
                "            }\n"
                "        }\n"
                "    };\n"
                "    vecLen(v)\n"
                "}\n",
            ),
            (
                "cellhalf_diff_val_unknown",
                "use std.math.sin\n"
                "pub verified def probe(n: Int): Int\n"
                "    ensures r -> r == 7\n"
                "= {\n"
                "    let c = cell 0;\n"
                "    let _ = boundary done {\n"
                "        match (sin(intToFloat(n)) > 0.0) {\n"
                "            true -> { c <- 7; exit done 1 },\n"
                "            false -> { c <- 9; 2 },\n"
                "        }\n"
                "    };\n"
                "    @c\n"
                "}\n",
            ),
        ]
        pos_src = (repo_root / "tests/cases/verify/state_for_entry_ok.sdr").read_text(encoding="utf-8")
        pos_run = tmp / "state_for_entry_pos_run.sdr"
        pos_run.write_text(
            pos_src
            + "\ndef main(): Void = {\n"
            + "    if (earlyOk(true) != 9 || earlyOk(false) != 0) panic(\"earlyOk\");\n"
            + "    if (sameOk(true) != 0 || sameOk(false) != 42) panic(\"sameOk\");\n"
            + "    if ((entryWriteOk(Some(1)) ?? (-1)) != 7) panic(\"entryWriteOk\");\n"
            + "    if (zeroParamOk() != 4) panic(\"zeroParamOk\");\n"
            + "    if (multiArgMidExitOk(true) != 1 || multiArgMidExitOk(false) != 32) panic(\"multiArg\");\n"
            + "    if (nestedBoundaryOk(true, false) != 1 || nestedBoundaryOk(false, true) != 2 || nestedBoundaryOk(false, false) != 3) panic(\"nested\");\n"
            + "    if (neverEntersOk(true) != 1 || neverEntersOk(false) != 2) panic(\"neverEnters\");\n"
            + "    if (branchWriteIsolatedOk(true) != 9 || branchWriteIsolatedOk(false) != 2) panic(\"branchWrite\");\n"
            + "    if (twoEnterWritesOk(true, false) != 99 || twoEnterWritesOk(false, true) != 1 || twoEnterWritesOk(false, false) != 2) panic(\"twoEnter\");\n"
            + "    if (crossOk(true) != 9 || crossOk(false) != 7) panic(\"crossOk\");\n"
            + "    if (branch3Ok(true) != 7 || branch3Ok(false) != 9) panic(\"branch3Ok\");\n"
            + "    if (branch2Ok(true, true) != 1 || branch2Ok(true, false) != 7 || branch2Ok(false, false) != 9) panic(\"branch2Ok\");\n"
            + "    if (crossNormalAndExitOk(true, 0) != 9 || crossNormalAndExitOk(false, 0) != 3 || crossNormalAndExitOk(false, 3) != 7) panic(\"crossNormal\");\n"
            + "    if (allJumpCommonOk(0, x -> x == 0) != 7 || allJumpCommonOk(0, x -> x != 0) != 7) panic(\"allJump\");\n"
            + "    if (sameBothLoopOk(0, x -> x == 0) != 7 || sameBothLoopOk(0, x -> x != 0) != 7) panic(\"sameBoth\");\n"
            + "    if (vecPopSingleEdgeOk(0) != 8 || vecPopSingleEdgeOk(1) != 8) panic(\"vecPopSingle\");\n"
            + "    if (mapRemoveSingleEdgeOk(0) != 8 || mapRemoveSingleEdgeOk(1) != 8) panic(\"mapRemoveSingle\");\n"
            + "    if (commonLocalLetOk(0, x -> x == 0) != 7 || commonLocalLetOk(0, x -> x != 0) != 7) panic(\"commonLocalLet\");\n"
            + "    if (cellHalfSameWriteOk(0) != 7 || cellHalfSameWriteOk(1) != 7) panic(\"cellHalfSame\");\n"
            + "    printLn(\"STATE_FOR_ENTRY_OK\")\n"
            + "}\n",
            encoding="utf-8",
        )

        sfe_jobs: list[dict] = []
        neg_paths: list[tuple[str, Path, str]] = []
        for name, src, expected_kind in neg_cases:
            p = tmp / f"{name}.sdr"
            p.write_text(src.strip() + "\n", encoding="utf-8")
            neg_paths.append((name, p, expected_kind))
            sfe_jobs.append({"id": f"neg:{name}", "file": str(p), "no_project": True, "no_cache": True})
        oz_fp = str(tmp / "onlyzero_sin.sdr")
        sok_fp = str(tmp / "sinok.sdr")
        sfe_jobs.append({"id": "onlyzero_sin", "file": oz_fp, "no_project": True, "no_cache": True, "overlays": [{"path": oz_fp, "content": onlyzero_src}]})
        sfe_jobs.append({"id": "sinok", "file": sok_fp, "no_project": True, "no_cache": True, "overlays": [{"path": sok_fp, "content": sinok_src}]})
        for unk_name, unk_src in unk_cases:
            up_fp = str(tmp / f"{unk_name}.sdr")
            sfe_jobs.append({"id": f"unk:{unk_name}", "file": up_fp, "no_project": True, "no_cache": True, "overlays": [{"path": up_fp, "content": unk_src}]})
        sfe_jobs.append({"id": "pos_run", "file": str(pos_run), "no_project": True, "no_cache": True})

        sfe_res = _run_verify_batch(sidra, z3_bin, sfe_jobs)
        for name, p, expected_kind in neg_paths:
            ec, dv = sfe_res[f"neg:{name}"]
            assert ec != 0, f"{name} unexpectedly verified:\n{dv}"
            refuted = [o for o in dv.get("obligations", []) if o.get("verdict") == "refuted" and o.get("kind") == expected_kind]
            assert refuted, f"{name} did not refute {expected_kind}: {dv}"

            exe = tmp / f"{name}_checked"
            rb = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(exe), str(p)])
            assert rb.returncode == 0, f"{name} --contracts=check build failed:\n{rb.stdout}\n{rb.stderr}"
            rr = run([str(exe)])
            assert rr.returncode != 0, f"{name} --contracts=check unexpectedly succeeded at runtime: {rr.stdout}"

        # 2. Unmodeled branch condition (transcendental `sin`): must NOT fabricate a concrete
        #    counterexample on `onlyzero` (report `unknown` / `unmodeled_branch_cond`), while still
        #    proving `sinok` whose postcondition holds on both branches.
        ec_oz, dv_oz = sfe_res["onlyzero_sin"]
        assert ec_oz != 0, f"onlyzero_sin unexpectedly proved:\n{dv_oz}"
        assert dv_oz["failed"] == 0 and dv_oz["unknown"] >= 1, dv_oz
        assert any(o.get("reason") == "unmodeled_branch_cond" for o in dv_oz.get("obligations", [])), dv_oz

        ec_sok, dv_sok = sfe_res["sinok"]
        assert ec_sok == 0, f"sinok failed verify:\n{dv_sok}"
        assert dv_sok["ok"] is True and dv_sok["failed"] == 0 and dv_sok["unknown"] == 0, dv_sok

        # 2b. Unmodeled match jumping to join
        for unk_name, _unk_src in unk_cases:
            ec_u, du = sfe_res[f"unk:{unk_name}"]
            assert ec_u != 0, f"{unk_name} unexpectedly proved:\n{du}"
            assert du["failed"] == 0 and du["unknown"] >= 1, (unk_name, du)
            assert any(o.get("reason") == "join_path_incomplete" for o in du.get("obligations", [])), (unk_name, du)

        # 3. Positive cases must verify statically AND pass at runtime under --contracts=check.
        ec_pos, dv_pos = sfe_res["pos_run"]
        assert ec_pos == 0, f"positive state_for_entry suite failed verify:\n{dv_pos}"
        assert dv_pos["ok"] is True and dv_pos["failed"] == 0 and dv_pos["unknown"] == 0 and dv_pos["proved"] >= 30, dv_pos

        exe_pos = tmp / "state_for_entry_pos_checked"
        rb_pos = run([sidra, "--contracts=check", "--runtime", runtime, "-o", str(exe_pos), str(pos_run)])
        assert rb_pos.returncode == 0, f"positive --contracts=check build failed:\n{rb_pos.stdout}\n{rb_pos.stderr}"
        rr_pos = run([str(exe_pos)])
        assert rr_pos.returncode == 0 and rr_pos.stdout.strip() == "STATE_FOR_ENTRY_OK", (rr_pos.returncode, rr_pos.stdout, rr_pos.stderr)

        # 4. Real transition mutation probes on verify/loop_entry_protocol.sdr (preserving
        #    protocolInvariant verbatim, mutating only the action transitions).
        proto_path = repo_root / "verify/loop_entry_protocol.sdr"
        proto_base = proto_path.read_text(encoding="utf-8")
        proto_mutants = [
            (
                "outer_exit_enters_header",
                "loopEntryStepOuter(s.lpInner, 1, 1, true)",
                "loopEntryStepHeader(s.lpInner, s.lpInner.lesParamCount, true)",
                "outerExit",
            ),
            (
                "arity_mismatch_enters_clean",
                "loopEntryStepHeader(s.lpInner, 0, true)",
                "loopEntryStepHeader(s.lpInner, s.lpInner.lesParamCount, true)",
                "arityMismatch",
            ),
            (
                "cross_boundary_truncates_at_loop",
                "joinJumpTargetDeltaLen(0, 3, true, 1)",
                "joinJumpTargetDeltaLen(1, 3, true, 1)",
                "crossBoundaryDelta",
            ),
            (
                "incomplete_join_reports_concrete",
                "satVerdictWithApprox(false, diffAct == JpmaApproxFresh)",
                "satVerdictWithApprox(false, false)",
                "incompleteJoinMerge",
            ),
            (
                "container_meta_ignores_len",
                "joinContainerMergePlan(true, false, true, false, true)",
                "joinContainerMergePlan(true, false, true, true, true)",
                "containerMetaDiverge",
            ),
        ]
        le_jobs: list[dict] = [
            {
                "id": "proto_pos",
                "file": str(proto_path),
                "no_project": True,
                "no_cache": True,
                "src_root": str(repo_root),
                "protocol": True,
                "induction": True,
            }
        ]
        for mname, old_s, new_s, expected_action in proto_mutants:
            assert proto_base.count(old_s) == 1, f"protocol mutant anchor count!=1 for {mname}"
            assert old_s != new_s, f"protocol mutant {mname} was a no-op"
            le_jobs.append({
                "id": f"pm:{mname}",
                "file": str(proto_path),
                "timeout": 30000,
                "no_project": True,
                "no_cache": True,
                "src_root": str(repo_root),
                "protocol": True,
                "induction": True,
                "no_vacuity": True,
                "fn": [expected_action],
                "replacements": [{"path": str(proto_path), "old": old_s, "new": new_s}],
            })
        le_res = _run_verify_batch(sidra, z3_bin, le_jobs)
        ec_pp, dp_pos = le_res["proto_pos"]
        assert ec_pp == 0, f"loop_entry_protocol positive failed:\n{dp_pos}"
        assert dp_pos["ok"] is True and dp_pos["vacuity_checked"] is True and dp_pos["vacuous_actions"] == [], dp_pos
        for mname, _old_s, _new_s, expected_action in proto_mutants:
            ec_m, dm = le_res[f"pm:{mname}"]
            assert ec_m == 1, f"loop_entry_protocol mutant {mname} unexpectedly passed:\n{dm}"
            assert dm["ok"] is False and dm["obligations"][0]["reason"] in (
                "inductive_step_failed", "protocol_invariant_violated", "protocol_inductive_invariant",
            ), (mname, dm)
            assert expected_action in dm["obligations"][0].get("message", "") or expected_action in str(dm), (mname, expected_action, dm)

    pos_fn_count = dv_pos.get("functions", 0)
    print(f"PASS [verify_state_for_entry_soundness]: {len(neg_cases)} neg + {pos_fn_count} pos cases (static + --contracts=check parity) + unmodeled_cond + {len(proto_mutants)} real protocol transition mutants verified")


def test_verify_filewriter_and_sys_mem(sidra: str, z3_bin: str, repo_root: Path) -> None:
    """Cold Z3 verification + negative kernel & protocol transition mutants for
    `sys.fs.FileWriter` (including direct-write partial progress) and `sys.mem`."""
    def extract_prod_fn(src_text: str, fn_name: str) -> str:
        marker = f"pub verified def {fn_name}("
        start = src_text.index(marker)
        lines = src_text[start:].splitlines()
        out = []
        for idx, line in enumerate(lines):
            if idx > 0 and line == "":
                break
            out.append(line)
        return "\n".join(out)

    def make_mutant(prod_src: str, fn_name: str, old_body: str, new_body: str, prefix: str = "") -> str:
        block = extract_prod_fn(prod_src, fn_name)
        eq_idx = block.index("\n= ")
        contract_hdr = block[:eq_idx]
        body_part = block[eq_idx:]
        assert old_body in body_part, f"old body not found in {fn_name} body:\n{body_part}"
        mutated_body = body_part.replace(old_body, new_body, 1)
        assert mutated_body != body_part, f"body mutation was a no-op in {fn_name}"
        mutated = contract_hdr + mutated_body
        assert mutated[:eq_idx] == contract_hdr, f"contract header unexpectedly modified in {fn_name}"
        return (prefix + "\n" + mutated if prefix else mutated).strip() + "\n"

    fs_src = (repo_root / "stdlib" / "sys" / "fs.sdr").read_text(encoding="utf-8")
    mem_src = (repo_root / "stdlib" / "sys" / "mem.sdr").read_text(encoding="utf-8")
    proto_path = repo_root / "verify" / "file_writer_protocol.sdr"
    proto_src = proto_path.read_text(encoding="utf-8")

    with tempfile.TemporaryDirectory(prefix="sidra_verify_fw_mem_") as td:
        tmp = Path(td)

        # 1. Production sys.fs, sys.mem, and FileWriter inductive protocol (+ kernel & protocol mutants)
        #    verified cold in batched single-process runs sharing stdlib `.sdri` and the `z3 -in` pool.
        outcome_prefix = (
            "use sys.fs.{fileWriterWritePlan, fileWriterFlushAfterWrite, fileWriterDirectWriteResult}"
        )
        open_plan_prefix = (
            "use sys.fs.{fileWriterModeValid, fileWriterExplicitModeValid}"
        )
        mutants = [
            ("mut_fw_plan_drop_tail", "fileWriterWritePlan", make_mutant(fs_src, "fileWriterWritePlan", "(4, fill, bufCap, 0, writeLen - fill)", "(4, fill, bufCap, 0, writeLen - fill - 1)")),
            ("mut_fw_plan_closed_ok", "fileWriterWritePlan", make_mutant(fs_src, "fileWriterWritePlan", "if (closed) (0, 0, bufUsed, 0, 0)", "if (closed) (1, 0, bufUsed, 0, 0)")),
            ("mut_fw_flush_shift0", "fileWriterFlushAfterWrite", make_mutant(fs_src, "fileWriterFlushAfterWrite", "else (written, rem)", "else (0, rem)")),
            ("mut_fw_flush_drop1", "fileWriterFlushAfterWrite", make_mutant(fs_src, "fileWriterFlushAfterWrite", "let rem = bufUsed - written;", "let rem = if (bufUsed > written) bufUsed - written - 1 else 0;")),
            ("mut_fw_direct_full_acc", "fileWriterDirectWriteResult", make_mutant(fs_src, "fileWriterDirectWriteResult", "(written, directLen - written,", "(directLen, 0,")),
            ("mut_fw_direct_drop_acc", "fileWriterDirectWriteResult", make_mutant(fs_src, "fileWriterDirectWriteResult", "(written, directLen - written,", "(0, directLen,")),
            ("mut_fw_direct_short_ok", "fileWriterDirectWriteResult", make_mutant(fs_src, "fileWriterDirectWriteResult", "osOk && written == directLen)", "osOk)")),
            # Production post-flush continuation kernel mutants:
            # - cross-boundary flush partial fail (e.g. 40000+30000 flushing 3 B) erroneously permitting tail copy
            # - direct pre-flush partial fail erroneously permitting out-of-order direct write
            ("mut_fw_postflush_cross_tail_on_short", "fileWriterPostFlushAction", make_mutant(fs_src, "fileWriterPostFlushAction", "if (copyFillOk && flushOk && flushWritten == bufCap) 2 else 0", "if (copyFillOk) 2 else 0")),
            ("mut_fw_postflush_direct_on_preflush_fail", "fileWriterPostFlushAction", make_mutant(fs_src, "fileWriterPostFlushAction", "if (bufUsed == 0 || (flushOk && flushWritten == bufUsed)) 1 else 0", "1")),
            # Production stage-obs kernel mutant: passing unexecuted flushOk=true on unfull act==2
            ("mut_fw_stageobs_small_flush_leak", "fileWriterStageObs", make_mutant(fs_src, "fileWriterStageObs", "if (!copyFillOk || fillNextUsed < bufCap) (copyFillOk, false, 0, false, 0, false)", "if (!copyFillOk || fillNextUsed < bufCap) (copyFillOk, flushOk, 0, false, 0, false)")),
            # Production unified write-outcome kernel mutants:
            # - unfull act==2 depending on unexecuted flushOk
            # - exact-fill act==2 depending on unexecuted directOsOk
            # - cross-boundary overcount, exact-fill ok-on-fail, pre-flush overcount, tail-copy overcount
            ("mut_fw_outcome_small_dep_flush", "fileWriterWriteOutcome", make_mutant(fs_src, "fileWriterWriteOutcome", "} else (fillNextUsed, 0, fillLen, 0, true)", "} else if (flushOk) (fillNextUsed, 0, fillLen, 0, true) else (bufUsed, 0, 0, writeLen, false)", outcome_prefix)),
            ("mut_fw_outcome_exact_dep_direct", "fileWriterWriteOutcome", make_mutant(fs_src, "fileWriterWriteOutcome", "(remUsed, flushWritten, fillLen, 0, flushOk && remUsed == 0)", "(remUsed, flushWritten, fillLen, 0, flushOk && remUsed == 0 && directOsOk)", outcome_prefix)),
            ("mut_fw_outcome_cross_overcount", "fileWriterWriteOutcome", make_mutant(fs_src, "fileWriterWriteOutcome", "if (!flushOk || remUsed > 0) (remUsed, flushWritten, fillLen, tailLen, false)", "if (!flushOk || remUsed > 0) (remUsed, flushWritten, writeLen, 0, false)", outcome_prefix)),
            ("mut_fw_outcome_exact_fill_ok", "fileWriterWriteOutcome", make_mutant(fs_src, "fileWriterWriteOutcome", "(remUsed, flushWritten, fillLen, 0, flushOk && remUsed == 0)", "(remUsed, flushWritten, fillLen, 0, true)", outcome_prefix)),
            ("mut_fw_outcome_preflush_overcount", "fileWriterWriteOutcome", make_mutant(fs_src, "fileWriterWriteOutcome", "(remUsed, flushWritten, 0, writeLen, false)", "(remUsed, flushWritten, writeLen, 0, false)", outcome_prefix)),
            ("mut_fw_outcome_tail_copy_full", "fileWriterWriteOutcome", make_mutant(fs_src, "fileWriterWriteOutcome", "else if (!copyTailOk) (0, fillNextUsed, fillLen, tailLen, false)", "else if (!copyTailOk) (0, fillNextUsed, writeLen, 0, false)", outcome_prefix)),
            # Production open-phase plan kernel mutants (O_TRUNC before fchmod, exclusive truncation, exclusive explicit mode skipping private temp staging)
            ("mut_fw_open_trunc_before_fchmod", "fileWriterOpenPlan", make_mutant(fs_src, "fileWriterOpenPlan", "else if (mode >= 0) (true, false, true, true, false)", "else if (mode >= 0) (true, true, true, false, false)", open_plan_prefix)),
            ("mut_fw_open_excl_trunc", "fileWriterOpenPlan", make_mutant(fs_src, "fileWriterOpenPlan", "else if (exclusive) (true, false, mode >= 0, false, mode >= 0)", "else if (exclusive) (true, true, mode >= 0, false, mode >= 0)", open_plan_prefix)),
            ("mut_fw_open_excl_no_private_tmp", "fileWriterOpenPlan", make_mutant(fs_src, "fileWriterOpenPlan", "else if (exclusive) (true, false, mode >= 0, false, mode >= 0)", "else if (exclusive) (true, false, mode >= 0, false, false)", open_plan_prefix)),
            ("mut_fw_close_used1", "fileWriterCloseState", make_mutant(fs_src, "fileWriterCloseState", "else (true, 0, remBufAfterFlush,", "else (true, 1, remBufAfterFlush,", "use sys.fs.fileWriterWritePlan")),
            ("mut_fw_close_drop_lost", "fileWriterCloseState", make_mutant(fs_src, "fileWriterCloseState", "else (true, 0, remBufAfterFlush,", "else (true, 0, 0,", "use sys.fs.fileWriterWritePlan")),
            ("mut_fw_close_ok_on_rem", "fileWriterCloseState", make_mutant(fs_src, "fileWriterCloseState", "flushOk && osCloseOk && remBufAfterFlush == 0)", "osCloseOk)", "use sys.fs.fileWriterWritePlan")),
            ("mut_fw_mode_oob", "fileWriterModeValid", make_mutant(fs_src, "fileWriterModeValid", "mode <= 4095", "mode <= 4096")),
            ("mut_fw_expmode_neg", "fileWriterExplicitModeValid", make_mutant(fs_src, "fileWriterExplicitModeValid", "mode >= 0", "mode >= -1")),
            ("mut_fw_slice_no_count", "fileWriterSliceValid", make_mutant(fs_src, "fileWriterSliceValid", "= bytesRangeValid(totalLen, off, count)", "= off >= 0 && count >= 0 && off <= totalLen", "use std.bytes.bytesRangeValid")),
            ("mut_mem_probe_zero", "memProbeOption", make_mutant(mem_src, "memProbeOption", "if (status == 0 && rawBytes >= 0) Some(rawBytes) else None", "if (status == 0 && rawBytes > 0) Some(rawBytes) else None", "use std.option.{Option, Some, None}")),
            ("mut_mem_probe_field_unavail", "memProbeOption", make_mutant(mem_src, "memProbeOption", "if (status == 0 && rawBytes >= 0) Some(rawBytes) else None", "if (status >= 0 && rawBytes >= 0) Some(rawBytes) else None", "use std.option.{Option, Some, None}")),
            ("mut_mem_probe_ignore_status", "memProbeOption", make_mutant(mem_src, "memProbeOption", "if (status == 0 && rawBytes >= 0) Some(rawBytes) else None", "if (rawBytes >= 0) Some(rawBytes) else None", "use std.option.{Option, Some, None}")),
            ("mut_mem_pagesize_low", "memNormalizePageSize", make_mutant(mem_src, "memNormalizePageSize", "if (raw < 4096) 4096 else raw", "if (raw <= 0) 4096 else raw")),
        ]
        fw_k_jobs: list[dict] = [
            {"id": "mod:sys.fs", "file": "sys.fs", "no_cache": True, "timeout": 15000},
            {"id": "mod:sys.mem", "file": "sys.mem", "no_cache": True, "timeout": 15000},
        ]
        for mname, _target_fn, src in mutants:
            fp = str(tmp / f"{mname}.sdr")
            fw_k_jobs.append({
                "id": f"km:{mname}",
                "file": fp,
                "no_project": True,
                "no_cache": True,
                "overlays": [{"path": fp, "content": src}],
            })
        fw_k_res = _run_verify_batch(sidra, z3_bin, fw_k_jobs)
        for mod_name in ("sys.fs", "sys.mem"):
            ec_m, d_mod = fw_k_res[f"mod:{mod_name}"]
            assert ec_m == 0, f"{mod_name} verify failed:\n{d_mod}"
            assert d_mod["ok"] is True and d_mod["failed"] == 0 and d_mod["unknown"] == 0, (mod_name, d_mod)
        for mname, target_fn, _src in mutants:
            ec, dm = fw_k_res[f"km:{mname}"]
            assert ec != 0, f"Mutant {mname} unexpectedly verified:\n{dm}"
            refuted = [
                o for o in dm.get("obligations", [])
                if o.get("fn") == target_fn and o.get("kind") == "ensures" and o.get("verdict") == "refuted"
            ]
            assert refuted and dm.get("unknown", 0) == 0, f"Mutant {mname} did not cleanly refute ensures on {target_fn}: {dm}"

        # 3. Negative inductive protocol transition mutants (verifying exact protocolInvariant/refuted verdict & action)
        proto_mutants = [
            (
                "proto_direct_partial_drop_progress",
                "    FileWriterProtoState {\n        closed: false,\n        bufUsed: nextUsed,\n        persistedBytes: s.persistedBytes + persistedDelta,\n        lostOnCloseBytes: s.lostOnCloseBytes,\n        acceptedBytes: s.acceptedBytes + accLen,\n        writeOutcomeAccountingOk:\n            s.writeOutcomeAccountingOk\n            && postAct == 1\n            && !writeOk\n            && nextUsed == 0",
                "    FileWriterProtoState {\n        closed: false,\n        bufUsed: nextUsed,\n        persistedBytes: s.persistedBytes + persistedDelta,\n        lostOnCloseBytes: s.lostOnCloseBytes,\n        acceptedBytes: s.acceptedBytes,\n        writeOutcomeAccountingOk:\n            s.writeOutcomeAccountingOk\n            && postAct == 1\n            && !writeOk\n            && nextUsed == 0",
                "writeDirectPartialFail",
            ),
            (
                "proto_direct_partial_count_full",
                "    FileWriterProtoState {\n        closed: false,\n        bufUsed: nextUsed,\n        persistedBytes: s.persistedBytes + persistedDelta,\n        lostOnCloseBytes: s.lostOnCloseBytes,\n        acceptedBytes: s.acceptedBytes + accLen,\n        writeOutcomeAccountingOk:\n            s.writeOutcomeAccountingOk\n            && postAct == 1\n            && !writeOk\n            && nextUsed == 0",
                "    FileWriterProtoState {\n        closed: false,\n        bufUsed: nextUsed,\n        persistedBytes: s.persistedBytes + persistedDelta,\n        lostOnCloseBytes: s.lostOnCloseBytes,\n        acceptedBytes: s.acceptedBytes + writeLen,\n        writeOutcomeAccountingOk:\n            s.writeOutcomeAccountingOk\n            && postAct == 1\n            && !writeOk\n            && nextUsed == 0",
                "writeDirectPartialFail",
            ),
            (
                "proto_exact_fill_drop_buf",
                "    FileWriterProtoState {\n        closed: false,\n        bufUsed: nextUsed,\n        persistedBytes: s.persistedBytes + persistedDelta,\n        lostOnCloseBytes: s.lostOnCloseBytes,\n        acceptedBytes: s.acceptedBytes + accLen,\n        writeOutcomeAccountingOk:\n            s.writeOutcomeAccountingOk\n            && postAct == 0\n            && !writeOk\n            && accLen == writeLen",
                "    FileWriterProtoState {\n        closed: false,\n        bufUsed: 0,\n        persistedBytes: s.persistedBytes + persistedDelta,\n        lostOnCloseBytes: s.lostOnCloseBytes,\n        acceptedBytes: s.acceptedBytes + accLen,\n        writeOutcomeAccountingOk:\n            s.writeOutcomeAccountingOk\n            && postAct == 0\n            && !writeOk\n            && accLen == writeLen",
                "writeExactFillFlushFail",
            ),
            (
                "proto_cross_count_full",
                "    FileWriterProtoState {\n        closed: false,\n        bufUsed: nextUsed,\n        persistedBytes: s.persistedBytes + persistedDelta,\n        lostOnCloseBytes: s.lostOnCloseBytes,\n        acceptedBytes: s.acceptedBytes + accLen,\n        writeOutcomeAccountingOk:\n            s.writeOutcomeAccountingOk\n            && postAct == 0\n            && !writeOk\n            && accLen == cap - s.bufUsed",
                "    FileWriterProtoState {\n        closed: false,\n        bufUsed: nextUsed,\n        persistedBytes: s.persistedBytes + persistedDelta,\n        lostOnCloseBytes: s.lostOnCloseBytes,\n        acceptedBytes: s.acceptedBytes + writeLen,\n        writeOutcomeAccountingOk:\n            s.writeOutcomeAccountingOk\n            && postAct == 0\n            && !writeOk\n            && accLen == cap - s.bufUsed",
                "writeCrossFlushFail",
            ),
            (
                "proto_close_drop_lost",
                "    let (nextClosed, nextUsed, lostBytes, closeOk) = fileWriterCloseState(false, remUsed, false, osCloseOk);\n    FileWriterProtoState {\n        closed: nextClosed,\n        bufUsed: nextUsed,\n        persistedBytes: s.persistedBytes + written,\n        lostOnCloseBytes: s.lostOnCloseBytes + lostBytes,",
                "    let (nextClosed, nextUsed, lostBytes, closeOk) = fileWriterCloseState(false, remUsed, false, osCloseOk);\n    FileWriterProtoState {\n        closed: nextClosed,\n        bufUsed: nextUsed,\n        persistedBytes: s.persistedBytes + written,\n        lostOnCloseBytes: s.lostOnCloseBytes,",
                "closeShortFlushFail",
            ),
        ]
        fw_p_jobs: list[dict] = [
            {
                "id": "proto_pos",
                "file": str(proto_path),
                "no_project": True,
                "no_cache": True,
                "protocol": True,
                "induction": True,
                "timeout": 60000,
            }
        ]
        for pm_name, old_s, new_s, expected_action in proto_mutants:
            assert proto_src.count(old_s) == 1, f"anchor count != 1 for {pm_name}"
            fw_p_jobs.append({
                "id": f"pm:{pm_name}",
                "file": str(proto_path),
                "no_project": True,
                "no_cache": True,
                "protocol": True,
                "induction": True,
                "no_vacuity": True,
                "timeout": 30000,
                "fn": [expected_action],
                "replacements": [{"path": str(proto_path), "old": old_s, "new": new_s}],
            })
        fw_p_res = _run_verify_batch(sidra, z3_bin, fw_p_jobs)
        ec_pr, d_proto = fw_p_res["proto_pos"]
        assert ec_pr == 0, f"file_writer_protocol verify failed:\n{d_proto}"
        assert d_proto["ok"] is True and d_proto["failed"] == 0 and d_proto["unknown"] == 0 and d_proto["vacuous_actions"] == [], d_proto
        for pm_name, _old_s, _new_s, expected_action in proto_mutants:
            ec, dm = fw_p_res[f"pm:{pm_name}"]
            assert ec != 0, f"Protocol mutant {pm_name} unexpectedly verified:\n{dm}"
            refuted = [
                o for o in dm.get("obligations", [])
                if o.get("fn") == "protocolInvariant"
                and o.get("kind") in ("protocol_invariant", "protocol_inductive_step")
                and o.get("verdict") == "refuted"
                and o.get("reason") in ("inductive_step_failed", "protocol_invariant_violated", "protocol_inductive_invariant")
            ]
            assert refuted and dm.get("ok") is False and dm.get("unknown", 0) == 0, (pm_name, dm)
            assert refuted[0].get("failed_action") == expected_action or expected_action in str(refuted[0]), (pm_name, expected_action, refuted[0])

    print(f"PASS [verify_filewriter_and_sys_mem]: sys.fs + sys.mem + file_writer_protocol + {len(mutants)} kernel mutants + {len(proto_mutants)} protocol mutants verified")


if __name__ == "__main__":
    raise SystemExit(main())

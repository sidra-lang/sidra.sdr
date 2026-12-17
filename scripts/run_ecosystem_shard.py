#!/usr/bin/env python3
"""Run a shard of Sidra ecosystem repositories with bounded concurrency and clean per-repo logs."""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Any


def run_target(idx: int, target: dict[str, Any], work_root: Path, result_dir: Path, per_worker_jobs: int) -> tuple[str, bool, float, str]:
    label = target["label"]
    repo = target["repo"]
    branch = target["default_branch"]
    repo_dir = work_root / f"{idx}_{repo}"
    safe = re.sub(r"[^A-Za-z0-9._-]+", "_", label)
    t0 = time.monotonic()
    logs: list[str] = []

    clone = subprocess.run(
        [
            "git", "clone", "--depth", "1", "--branch", branch,
            f"https://github.com/sidra-lang/{repo}.git", str(repo_dir),
        ],
        capture_output=True,
        text=True,
    )
    if clone.returncode != 0:
        dt = time.monotonic() - t0
        logs.append(clone.stdout)
        logs.append(clone.stderr)
        (result_dir / f"{safe}.json").write_text(
            json.dumps({
                "label": label,
                "repo": repo,
                "os": target["os"],
                "sha": "-",
                "outcome": "failure",
                "duration_s": round(dt, 1),
            }),
            encoding="utf-8",
        )
        return label, False, dt, "\n".join(x for x in logs if x)

    sha = subprocess.check_output(
        ["git", "-C", str(repo_dir), "rev-parse", "--short", "HEAD"],
        text=True,
    ).strip()

    # Give each concurrent worker its own SIDRA_HOME (symlinking bin/lib from ~/.sidra)
    # so concurrent `sidra fetch` / bare git cache operations never race.
    env = os.environ.copy()
    base_sidra_home = Path(env.get("SIDRA_HOME") or (Path.home() / ".sidra"))
    iso_home = (work_root / f"{idx}_sidra_home").resolve()
    iso_home.mkdir(parents=True, exist_ok=True)
    for sub in ("bin", "lib"):
        src = base_sidra_home / sub
        dst = iso_home / sub
        if src.exists() and not dst.exists():
            os.symlink(src, dst)
    env["SIDRA_HOME"] = str(iso_home)
    env.setdefault("SIDRA_JOBS", str(per_worker_jobs))

    res = subprocess.run(
        ["bash", "-c", target["cmd"]],
        cwd=str(repo_dir),
        env=env,
        capture_output=True,
        text=True,
    )
    dt = time.monotonic() - t0
    ok = res.returncode == 0
    if res.stdout:
        logs.append(res.stdout)
    if res.stderr:
        logs.append(res.stderr)

    (result_dir / f"{safe}.json").write_text(
        json.dumps({
            "label": label,
            "repo": repo,
            "os": target["os"],
            "sha": sha,
            "outcome": "success" if ok else "failure",
            "duration_s": round(dt, 1),
        }),
        encoding="utf-8",
    )
    return label, ok, dt, "\n".join(logs)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--env-var", default="SHARD_TARGETS", help="Env var holding JSON target array")
    parser.add_argument("--workers", type=int, default=2, help="Parallel repos per shard")
    parser.add_argument("--result-dir", type=Path, default=Path("result"))
    parser.add_argument("--work-dir", type=Path, default=Path("eco_work"))
    args = parser.parse_args()

    if args.env_var not in os.environ:
        print(f"FAIL: required ecosystem target env var '{args.env_var}' is not set.", file=sys.stderr)
        return 1
    try:
        targets: list[dict[str, Any]] = json.loads(os.environ[args.env_var])
    except json.JSONDecodeError as exc:
        print(f"FAIL: invalid JSON in '{args.env_var}': {exc}", file=sys.stderr)
        return 1
    if not isinstance(targets, list) or not targets:
        print(f"FAIL: '{args.env_var}' must be a non-empty JSON list of ecosystem targets.", file=sys.stderr)
        return 1
    args.result_dir.mkdir(parents=True, exist_ok=True)
    args.work_dir.mkdir(parents=True, exist_ok=True)

    workers = max(1, min(args.workers, len(targets) or 1))
    cpus = os.cpu_count() or 4
    per_worker_jobs = max(1, cpus // workers)
    failed: list[str] = []

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [
            pool.submit(run_target, idx, t, args.work_dir, args.result_dir, per_worker_jobs)
            for idx, t in enumerate(targets)
        ]
        for fut in concurrent.futures.as_completed(futs):
            label, ok, dt, out = fut.result()
            status = "PASS" if ok else "FAIL"
            print(f"::group::Ecosystem ({label}) — {status} ({dt:.1f}s)")
            if out:
                print(out.rstrip())
            print("::endgroup::")
            sys.stdout.flush()
            if not ok:
                failed.append(label)

    if failed:
        print(f"Ecosystem targets failed: {failed}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

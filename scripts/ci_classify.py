#!/usr/bin/env python3
"""Classify changed files into CI fast/heavy execution lanes.

Ensures push/schedule/workflow_dispatch runs full coverage while pull_request
runs only the lanes whose dependency surface is touched (or explicitly requested
via PR labels), while never silently skipping required status checks.
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

DOCS_ONLY_RE = re.compile(
    r"^(?:README\.md|AGENTS\.md|AGENT_GUIDE\.md|LICENSE|CHANGELOG\.md|docs/|.*\.md$)"
)

LEAN_RE = re.compile(
    r"^(?:"
    r"formal/"
    r"|runtime/"
    r"|src/(?:core\.sdr|core/|codegen\.sdr|codegen/|infer\.sdr|infer/|verify\.sdr|verify/|ast\.sdr|unique_container\.sdr|scope_region\.sdr|build_cache\.sdr)"
    r"|Makefile$"
    r"|bootstrap/"
    r"|sidra\.toml$"
    r"|sidra\.lock$"
    r"|\.github/(?:workflows/ci\.yml|actions/)"
    r"|scripts/ci_classify\.py$"
    r"|tests/(?:scope_alloc|pointer_array_scope|warm33|owned_container|public_container_alias|container_cert_edges|guarded_container|retained_pointer_array|scope_region.*|scanned_region)\.sdr$"
    r")"
)

SANITIZER_RE = re.compile(
    r"^(?:"
    r"runtime/"
    r"|src/(?:codegen\.sdr|codegen/|core\.sdr|core/|unique_container\.sdr|scope_region\.sdr)"
    r"|stdlib/(?:std/(?:conc|fiber|simd)\.sdr|sys/)"
    r"|tests/(?:run_sanitizers\.sh|gc_stress.*|scoped_pointer_registry\.c|scanned_region_registry\.c|conc_monitor_eval\.c|scope_alloc\.sdr|pointer_array_scope\.sdr|warm33\.sdr|owned_container\.sdr|container_cert_edges\.sdr|guarded_container\.sdr|scope_region\.sdr|scanned_region\.sdr|sys_poll_test\.sdr|fiber_.*)"
    r"|Makefile$"
    r"|bootstrap/"
    r"|\.github/(?:workflows/ci\.yml|actions/)"
    r"|scripts/ci_classify\.py$"
    r")"
)

SMT_RE = re.compile(
    r"^(?:"
    r"src/(?:verify\.sdr|verify/|core\.sdr|core/|infer\.sdr|infer/|parser\.sdr|ast\.sdr|sidra\.sdr|loader\.sdr|sdri_cache\.sdr|build_cache\.sdr|cache_bin\.sdr)"
    r"|runtime/src/"
    r"|stdlib/"
    r"|tests/test_verify\.py$"
    r"|Makefile$"
    r"|\.github/(?:workflows/ci\.yml|actions/)"
    r"|scripts/ci_classify\.py$"
    r")"
)

WINDOWS_RE = re.compile(
    r"^(?:"
    r"runtime/"
    r"|tests/"
    r"|src/(?:codegen\.sdr|codegen/|sidra\.sdr|pkg\.sdr|host_ffi\.sdr|loader\.sdr|sdri_cache\.sdr|build_cache\.sdr|dev_cgu_cache\.sdr|cache_bin\.sdr)"
    r"|stdlib/sys/"
    r"|Makefile$"
    r"|scripts/package_release\.sh$"
    r"|scripts/ci_classify\.py$"
    r"|\.github/(?:workflows/ci\.yml|actions/)"
    r")"
)

MACOS_RE = re.compile(
    r"^(?:"
    r"runtime/"
    r"|scripts/package_release\.sh$"
    r")"
)

# Fail-closed Ecosystem rule: any `src/` file triggers Ecosystem CI EXCEPT pure tooling/guide-only files.
ECOSYSTEM_SRC_EXEMPT_RE = re.compile(
    r"^src/(?:fmt\.sdr|doc\.sdr|repl\.sdr|lsp\.sdr|guide_bundle\.sdr)$"
)

ECOSYSTEM_NON_SRC_RE = re.compile(
    r"^(?:"
    r"stdlib/"
    r"|runtime/"
    r"|Makefile$"
    r"|sidra\.toml$"
    r"|sidra\.lock$"
    r"|bootstrap/"
    r"|scripts/(?:gen_stdlib\.py|ecosystem_discover\.py|run_ecosystem_shard\.py)$"
    r"|\.github/(?:ecosystem\.json|workflows/ecosystem\.yml|workflows/ci\.yml|actions/)"
    r")"
)


def matches_ecosystem(path: str) -> bool:
    if path.startswith("src/"):
        return not bool(ECOSYSTEM_SRC_EXEMPT_RE.match(path))
    return bool(ECOSYSTEM_NON_SRC_RE.match(path))


def classify(
    event_name: str,
    files: list[str],
    labels: set[str],
) -> dict[str, bool]:
    # Non-PR events (push to main, nightly schedule, workflow_dispatch) run full CI coverage.
    # Ecosystem CI has its own workflow for push/schedule/workflow_dispatch, so avoid running it twice.
    if event_name != "pull_request":
        return {
            "run_core": True,
            "run_lean": True,
            "run_sanitizers": True,
            "run_smt": True,
            "run_windows": True,
            "run_macos": True,
            "run_ecosystem": False,
            "need_build_x64": True,
            "need_build_arm64": True,
        }

    run_all = "run-all" in labels
    if run_all or not files:
        # Fail-closed when file list is empty or `run-all` label is present.
        return {
            "run_core": True,
            "run_lean": True,
            "run_sanitizers": True,
            "run_smt": True,
            "run_windows": True,
            "run_macos": True,
            "run_ecosystem": True,
            "need_build_x64": True,
            "need_build_arm64": True,
        }

    any_non_doc = any(not DOCS_ONLY_RE.match(f) for f in files)
    any_non_doc_or_formal = any(
        (not DOCS_ONLY_RE.match(f)) and (not f.startswith("formal/"))
        for f in files
    )

    run_core = any_non_doc_or_formal
    run_lean = ("run-formal" in labels) or any(LEAN_RE.match(f) for f in files)
    run_sanitizers = ("run-sanitizers" in labels) or any(SANITIZER_RE.match(f) for f in files)
    run_smt = ("run-verify" in labels) or any(SMT_RE.match(f) for f in files)
    run_windows = ("run-windows" in labels) or any(WINDOWS_RE.match(f) for f in files)
    run_macos = ("run-macos" in labels) or any(MACOS_RE.match(f) for f in files)
    run_ecosystem = ("run-ecosystem" in labels) or any(matches_ecosystem(f) for f in files)

    # Pure docs PR: skip everything cleanly (docs check already ran in this job).
    if not any_non_doc and not (
        {"run-formal", "run-sanitizers", "run-verify", "run-windows", "run-macos", "run-ecosystem"} & labels
    ):
        run_core = run_lean = run_sanitizers = run_smt = run_windows = run_macos = run_ecosystem = False

    need_build_x64 = run_core or run_lean or run_sanitizers or run_ecosystem
    need_build_arm64 = run_core or run_smt

    return {
        "run_core": run_core,
        "run_lean": run_lean,
        "run_sanitizers": run_sanitizers,
        "run_smt": run_smt,
        "run_windows": run_windows,
        "run_macos": run_macos,
        "run_ecosystem": run_ecosystem,
        "need_build_x64": need_build_x64,
        "need_build_arm64": need_build_arm64,
    }


def fetch_pr_files(repo: str, pr_number: str) -> list[str]:
    out = subprocess.check_output(
        ["gh", "api", f"repos/{repo}/pulls/{pr_number}/files", "--paginate", "--jq", ".[].filename"],
        text=True,
    )
    return [line.strip() for line in out.splitlines() if line.strip()]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--event", default=os.environ.get("EVENT_NAME", "pull_request"))
    parser.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY", ""))
    parser.add_argument("--pr", default=os.environ.get("PR_NUMBER", ""))
    parser.add_argument("--labels", default=os.environ.get("PR_LABELS", ""))
    parser.add_argument("--files", nargs="*", default=None, help="Explicit changed files (for testing)")
    parser.add_argument("--github-output", type=Path, default=None)
    parser.add_argument("--summary", type=Path, default=None)
    args = parser.parse_args()

    labels = {lb.strip() for lb in args.labels.split(",") if lb.strip()}
    if args.files is not None:
        files = list(args.files)
    elif args.event == "pull_request" and args.repo and args.pr:
        files = fetch_pr_files(args.repo, args.pr)
    else:
        files = []

    result = classify(args.event, files, labels)

    if args.github_output:
        with args.github_output.open("a", encoding="utf-8") as fh:
            for k, v in result.items():
                fh.write(f"{k}={'true' if v else 'false'}\n")

    lines = [
        f"### CI Lane Classification (`{args.event}`)",
        "",
        "| Lane | Enabled |",
        "|---|---|",
    ]
    for k, v in result.items():
        icon = "yes" if v else "skip"
        lines.append(f"| `{k}` | {icon} |")
    if files:
        preview = ", ".join(f"`{f}`" for f in files[:15])
        if len(files) > 15:
            preview += f" (+{len(files) - 15} more)"
        lines.append("")
        lines.append(f"Changed files ({len(files)}): {preview}")
    if labels:
        lines.append(f"PR labels: {', '.join(f'`{lb}`' for lb in sorted(labels))}")

    summary_md = "\n".join(lines) + "\n"
    print(summary_md)
    if args.summary:
        with args.summary.open("a", encoding="utf-8") as fh:
            fh.write(summary_md)

    return 0


if __name__ == "__main__":
    raise SystemExit(main())

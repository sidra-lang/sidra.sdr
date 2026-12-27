#!/usr/bin/env python3
"""Classify changed files into CI fast/heavy execution lanes.

Ensures push/schedule/workflow_dispatch runs full coverage while pull_request
runs only the lanes whose dependency surface is touched (or explicitly requested
via PR labels), while failing closed on incomplete diffs, renames, truncation,
or unrecognized compiler files.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path

PR_FILES_API_LIMIT = 3000

DOCS_ONLY_RE = re.compile(
    r"^(?:README\.md|AGENTS\.md|AGENT_GUIDE\.md|LICENSE|CHANGELOG\.md|docs/|.*\.md$)"
)

LEAN_RE = re.compile(
    r"^(?:"
    r"formal/"
    r"|runtime/"
    r"|stdlib/"
    r"|src/(?:core\.sdr|core/|codegen\.sdr|codegen/|infer\.sdr|infer/|verify\.sdr|verify/|smt\.sdr|ast\.sdr|builtins\.sdr|call_graph\.sdr|diag\.sdr|unique_container\.sdr|scope_region\.sdr|build_cache\.sdr|sidra\.sdr|stdlib_bundle\.sdr|sym\.sdr)"
    r"|Makefile$"
    r"|bootstrap/"
    r"|sidra\.toml$"
    r"|sidra\.lock$"
    r"|\.github/(?:workflows/ci\.yml|actions/)"
    r"|scripts/ci_classify\.py$"
    r"|tests/run_tests\.sh$"
    r"|tests/(?:scope_alloc|pointer_array_scope|warm33|owned_container|public_container_alias|container_cert_edges|guarded_container|retained_pointer_array|scope_region.*|scanned_region)\.sdr$"
    r")"
)

SANITIZER_RE = re.compile(
    r"^(?:"
    r"runtime/"
    r"|src/(?:codegen\.sdr|codegen/|core\.sdr|core/|builtins\.sdr|unique_container\.sdr|scope_region\.sdr)"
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
    r"src/(?:verify\.sdr|verify/|smt\.sdr|core\.sdr|core/|infer\.sdr|infer/|lexer\.sdr|parser\.sdr|ast\.sdr|builtins\.sdr|call_graph\.sdr|diag\.sdr|doctest\.sdr|sidra\.sdr|loader\.sdr|pkg\.sdr|host_ffi\.sdr|sdri_cache\.sdr|build_cache\.sdr|cache_bin\.sdr|cache_store\.sdr|cache_store/|stdlib_bundle\.sdr|unique_container\.sdr|scope_region\.sdr)"
    r"|runtime/src/"
    r"|stdlib/"
    r"|tools/ir_stack_verify(?:\.sdr|/)"
    r"|verify/"
    r"|tests/test_verify\.py$"
    r"|Makefile$"
    r"|\.github/(?:workflows/ci\.yml|actions/)"
    r"|scripts/ci_classify\.py$"
    r")"
)

SMT_MUTANTS_RE = re.compile(
    r"^(?:"
    r"src/(?:verify\.sdr|verify/|smt\.sdr)"
    r"|verify/"
    r"|tests/test_verify\.py$"
    r"|tools/ir_stack_verify(?:\.sdr|/)"
    r"|\.github/(?:workflows/ci\.yml|actions/)"
    r"|scripts/ci_classify\.py$"
    r")"
)

LEAN_SELF_HOSTED_RE = re.compile(
    r"^(?:"
    r"formal/"
    r"|runtime/"
    r"|src/(?:core\.sdr|core/|codegen\.sdr|codegen/|unique_container\.sdr|scope_region\.sdr)"
    r"|Makefile$"
    r"|bootstrap/"
    r"|\.github/(?:workflows/ci\.yml|actions/)"
    r"|scripts/ci_classify\.py$"
    r")"
)

WINDOWS_RE = re.compile(
    r"^(?:"
    r"runtime/"
    r"|tests/"
    r"|tools/ir_stack_verify(?:\.sdr|/)"
    r"|src/(?:codegen\.sdr|codegen/|sidra\.sdr|pkg\.sdr|host_ffi\.sdr|loader\.sdr|sdri_cache\.sdr|build_cache\.sdr|dev_cgu_cache\.sdr|cache_bin\.sdr|cache_store\.sdr|cache_store/)"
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
    r"^src/(?:fmt\.sdr|doc\.sdr|doc/|repl\.sdr|lsp\.sdr|lsp/|bench\.sdr|guide_bundle\.sdr)$"
    r"|^src/(?:doc|lsp)/"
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


def _all_enabled(
    include_ecosystem: bool,
    include_ecosystem_macos: bool,
    *,
    include_macos: bool = True,
) -> dict[str, bool]:
    return {
        "run_core": True,
        "run_lean": True,
        "run_lean_self_hosted": True,
        "run_sanitizers": True,
        "run_smt": True,
        "run_smt_mutants": True,
        "run_smt_d2": True,
        "run_windows": True,
        "run_macos": include_macos,
        "run_ecosystem": include_ecosystem,
        "run_ecosystem_macos": include_ecosystem_macos,
        "need_build_x64": True,
        "need_build_arm64": True,
        "platform_subset_only": False,
    }


def classify(
    event_name: str,
    files: list[str],
    labels: set[str],
    *,
    truncated: bool = False,
) -> dict[str, bool]:
    # Non-PR events:
    # - `push` to `main`: runs full Linux x64/arm64 + Windows + Lean (full) + Sanitizers + SMT (full)
    #   + Linux Ecosystem reusing `sidra-stage2-linux-x86_64` (A10, zero duplicate build!),
    #   while detaching `darwin-arm64` from `push main` sync blocking (B7; runs on Nightly/manual/runtime PRs).
    # - `schedule` (Nightly) / `workflow_dispatch`: runs full 4-platform coverage incl. `darwin-arm64`
    #   (Ecosystem CI runs its own scheduled/manual workflow for full downstream incl. macOS).
    if event_name == "push":
        return _all_enabled(include_ecosystem=True, include_ecosystem_macos=False, include_macos=False)
    if event_name != "pull_request":
        return _all_enabled(include_ecosystem=False, include_ecosystem_macos=False, include_macos=True)

    run_all = "run-all" in labels
    if run_all or truncated or not files:
        # Fail-closed when file list is empty, truncated, or `run-all` label is present.
        return _all_enabled(include_ecosystem=True, include_ecosystem_macos=True, include_macos=True)

    any_non_doc = any(not DOCS_ONLY_RE.match(f) for f in files)
    any_non_doc_or_formal = any(
        (not DOCS_ONLY_RE.match(f)) and (not f.startswith("formal/"))
        for f in files
    )

    run_core = any_non_doc_or_formal
    run_lean = ("run-formal" in labels) or any(LEAN_RE.match(f) for f in files)
    run_lean_self_hosted = run_lean and (
        ("run-formal" in labels) or any(LEAN_SELF_HOSTED_RE.match(f) for f in files)
    )
    run_sanitizers = ("run-sanitizers" in labels) or any(SANITIZER_RE.match(f) for f in files)
    run_smt = ("run-verify" in labels) or any(SMT_RE.match(f) for f in files)
    run_smt_mutants = run_smt and (
        ("run-verify" in labels) or any(SMT_MUTANTS_RE.match(f) for f in files)
    )
    # B5: full-compiler `--contracts=check` runtime build (`_run_d2`) runs on `main` /
    # Nightly / `workflow_dispatch`, verify-surface PRs (`SMT_MUTANTS_RE`), or `run-verify` / `run-all`.
    run_smt_d2 = run_smt and (
        ("run-verify" in labels) or any(SMT_MUTANTS_RE.match(f) for f in files)
    )
    run_windows = ("run-windows" in labels) or any(WINDOWS_RE.match(f) for f in files)
    run_macos = ("run-macos" in labels) or any(MACOS_RE.match(f) for f in files)
    run_ecosystem = ("run-ecosystem" in labels) or any(matches_ecosystem(f) for f in files)
    run_ecosystem_macos = run_ecosystem and ("run-macos" in labels)

    # Pure docs PR: skip everything cleanly unless an explicit `run-*` label was attached.
    explicit_opt_in = {
        "run-formal", "run-sanitizers", "run-verify",
        "run-windows", "run-macos", "run-ecosystem",
    } & labels
    if not any_non_doc and not explicit_opt_in:
        run_core = run_lean = run_lean_self_hosted = run_sanitizers = False
        run_smt = run_smt_mutants = run_smt_d2 = False
        run_windows = run_macos = run_ecosystem = run_ecosystem_macos = False

    need_build_x64 = run_core or run_lean or run_sanitizers or run_ecosystem
    need_build_arm64 = run_core or run_smt

    return {
        "run_core": run_core,
        "run_lean": run_lean,
        "run_lean_self_hosted": run_lean_self_hosted,
        "run_sanitizers": run_sanitizers,
        "run_smt": run_smt,
        "run_smt_mutants": run_smt_mutants,
        "run_smt_d2": run_smt_d2,
        "run_windows": run_windows,
        "run_macos": run_macos,
        "run_ecosystem": run_ecosystem,
        "run_ecosystem_macos": run_ecosystem_macos,
        "need_build_x64": need_build_x64,
        "need_build_arm64": need_build_arm64,
        "platform_subset_only": True,
    }


def collect_git_diff_files(base_sha: str, head_sha: str) -> tuple[list[str], bool]:
    """Return all changed paths (including both old and new paths on rename via --no-renames)
    between the merge-base of base_sha..head_sha and head_sha.

    Returns (files, truncated_or_incomplete). If merge-base cannot be resolved reliably,
    returns ([], True) so classification fails closed to full coverage.
    """
    def _ensure_merge_base() -> str | None:
        res = subprocess.run(
            ["git", "merge-base", base_sha, head_sha],
            capture_output=True,
            text=True,
        )
        if res.returncode == 0 and res.stdout.strip():
            return res.stdout.strip()
        return None

    mb = _ensure_merge_base()
    if mb is None:
        # Deepen shallow history once to locate the true merge-base of the pinned event commits.
        subprocess.run(
            ["git", "fetch", "--no-tags", "--depth=200", "origin", base_sha, head_sha],
            capture_output=True,
            text=True,
        )
        mb = _ensure_merge_base()
    if mb is None:
        is_shallow = subprocess.run(
            ["git", "rev-parse", "--is-shallow-repository"],
            capture_output=True,
            text=True,
        )
        if is_shallow.returncode == 0 and is_shallow.stdout.strip() == "true":
            subprocess.run(
                ["git", "fetch", "--no-tags", "--unshallow", "origin"],
                capture_output=True,
                text=True,
            )
            mb = _ensure_merge_base()
    if mb is None:
        print(
            f"WARNING: unable to resolve git merge-base for {base_sha}..{head_sha}; failing closed to all lanes.",
            file=sys.stderr,
        )
        return [], True

    diff = subprocess.run(
        ["git", "diff", "--no-renames", "--name-only", "-z", mb, head_sha],
        capture_output=True,
        check=True,
    )
    raw = diff.stdout.decode("utf-8", errors="surrogateescape")
    files = sorted({p for p in raw.split("\0") if p})
    return files, False


def fetch_pr_files(repo: str, pr_number: str) -> tuple[list[str], bool]:
    """Fetch PR files via GitHub API, including previous_filename on renames and detecting 3000-file truncation."""
    out = subprocess.check_output(
        [
            "gh", "api",
            f"repos/{repo}/pulls/{pr_number}/files?per_page=100",
            "--paginate",
            "--slurp",
        ],
        text=True,
    )
    pages = json.loads(out)
    items: list[dict] = []
    for page in pages:
        if isinstance(page, list):
            items.extend(page)
        elif isinstance(page, dict):
            items.append(page)

    truncated = len(items) >= PR_FILES_API_LIMIT
    paths: set[str] = set()
    for item in items:
        fn = item.get("filename")
        if fn:
            paths.add(fn)
        prev = item.get("previous_filename")
        if prev:
            paths.add(prev)
    return sorted(paths), truncated


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--event", default=os.environ.get("EVENT_NAME", "pull_request"))
    parser.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY", ""))
    parser.add_argument("--pr", default=os.environ.get("PR_NUMBER", ""))
    parser.add_argument("--base", default=os.environ.get("PR_BASE_SHA", ""))
    parser.add_argument("--head", default=os.environ.get("PR_HEAD_SHA", ""))
    parser.add_argument("--labels", default=os.environ.get("PR_LABELS", ""))
    parser.add_argument("--files", nargs="*", default=None, help="Explicit changed files (for testing)")
    parser.add_argument("--github-output", type=Path, default=None)
    parser.add_argument("--summary", type=Path, default=None)
    args = parser.parse_args()

    labels = {lb.strip() for lb in args.labels.split(",") if lb.strip()}
    truncated = False
    if args.files is not None:
        files = list(args.files)
    elif args.event == "pull_request" and args.base and args.head:
        files, truncated = collect_git_diff_files(args.base, args.head)
    elif args.event == "pull_request" and args.repo and args.pr:
        files, truncated = fetch_pr_files(args.repo, args.pr)
    else:
        files = []

    result = classify(args.event, files, labels, truncated=truncated)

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
    if truncated:
        lines.append("")
        lines.append("> Diff was truncated or merge-base unavailable — failed closed to all lanes.")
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

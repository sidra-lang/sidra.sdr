"""Unit tests for scripts/ci_classify.py lane classification and Windows PR gating."""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import ci_classify as clf


def main() -> None:
    # push to main runs full Linux + SMT + Lean + Sanitizers + Windows + Linux Ecosystem (no macOS)
    push_res = clf.classify("push", [], set())
    assert push_res["run_windows"] is True
    assert push_res["run_core"] is True
    assert push_res["run_smt"] is True
    assert push_res["run_lean"] is True
    assert push_res["run_sanitizers"] is True
    assert push_res["run_ecosystem"] is True
    assert push_res["run_macos"] is False
    assert push_res["platform_subset_only"] is False

    # schedule runs full 4-platform coverage including Windows and macOS
    sched_res = clf.classify("schedule", [], set())
    assert sched_res["run_windows"] is True
    assert sched_res["run_macos"] is True
    assert sched_res["platform_subset_only"] is False

    # Ordinary compiler / core / verify / test PRs skip Windows
    for path in (
        "src/codegen.sdr",
        "src/codegen/pco.sdr",
        "src/core/pipeline.sdr",
        "src/verify.sdr",
        "src/sidra.sdr",
        "tests/run_tests.sh",
        "tests/test_verify.py",
    ):
        res = clf.classify("pull_request", [path], set())
        assert res["run_core"] is True, path
        assert res["run_windows"] is False, f"expected Windows skipped for {path}, got {res}"

    # Platform / runtime / CI / script / Windows-specific PRs keep Windows enabled
    for path in (
        "runtime/sdr_pal.c",
        "runtime/src/runtime.sdr",
        "stdlib/sys/fs.sdr",
        "src/host_ffi.sdr",
        "src/pkg.sdr",
        "src/loader.sdr",
        "Makefile",
        "scripts/ci_classify.py",
        "scripts/package_release.sh",
        ".github/workflows/ci.yml",
        ".github/actions/build-sidra/action.yml",
        "tests/suites/fmt_init_lsp.sdr",
        "tests/win_path_test.sdr",
    ):
        res = clf.classify("pull_request", [path], set())
        assert res["run_windows"] is True, f"expected Windows enabled for {path}, got {res}"

    # Opt-in `run-windows` label forces Windows on non-platform PRs
    lbl_res = clf.classify("pull_request", ["src/core/pipeline.sdr"], {"run-windows"})
    assert lbl_res["run_windows"] is True

    # Pure docs PR skips all lanes unless opted in
    docs_res = clf.classify("pull_request", ["README.md", "docs/intro.md"], set())
    assert not any(v for k, v in docs_res.items() if k != "platform_subset_only")

    print("PASS [test_ci_classify]: all CI lane classification invariants verified.")


if __name__ == "__main__":
    main()

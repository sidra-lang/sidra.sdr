#!/usr/bin/env python3
"""Regression & invariant suite for early reachability pruning before Core opt and --dev codegen."""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path


def run_cmd(
    args: list[str],
    cwd: str | None = None,
    env_extra: dict[str, str] | None = None,
    timeout: int = 60,
) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    return subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)


def must_ok(
    label: str,
    args: list[str],
    cwd: str | None = None,
    env_extra: dict[str, str] | None = None,
    timeout: int = 60,
) -> subprocess.CompletedProcess[str]:
    res = run_cmd(args, cwd=cwd, env_extra=env_extra, timeout=timeout)
    if res.returncode != 0:
        raise AssertionError(
            f"[{label}] command failed (rc={res.returncode}): {' '.join(args)}\n"
            f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )
    return res


def test_dev_and_release_pruning_and_roots(sidra: str, runtime: str, exe_ext: str) -> None:
    """Verify --dev and --release prune dead fns/globals while retaining --export, extern C export, extern init, and trapping shadowed globals."""
    src = """use std.str.intToStr

def deadPrivateFn(x: Int): Int = x * 31337
def deadPureGlobal: Int = 777777

def sideLog: Cell Int = cell 0

def mapNew(k: Int): Int = if (k <= 0) 10 else 1 + mapNew(k - 1)

def unreadShadowedTrap: Int = mapNew(5000)

def ctorHelper(): Int = {
    sideLog <- @sideLog + 5;
    5
}

extern init def myInitCtor(): Void = {
    let _ = ctorHelper();
    ()
}

extern "c_exported_early_dce" def exportedToC(x: Int): Int = x + 100

def keepViaExportFlag(x: Int): Int = x + 200

def main(): Void = printLn("LOG:" + intToStr(@sideLog))
"""
    with tempfile.TemporaryDirectory(prefix="sidra_early_dce_roots_") as td:
        p = Path(td) / "roots.sdr"
        p.write_text(src, encoding="utf-8")
        for mode_name, opt_flags in [("dev", ["--dev"]), ("release", ["--release"])]:
            ll = Path(td) / f"roots_{mode_name}.ll"
            must_ok(
                f"{mode_name}_emit_ll",
                [sidra, *opt_flags, "--no-project", "--no-cache", "-e", "--export", "keepViaExportFlag", str(p), "-o", str(ll)],
            )
            ir = ll.read_text(encoding="utf-8")
            assert "deadPrivateFn" not in ir, f"[{mode_name}] deadPrivateFn must be pruned"
            assert "deadPureGlobal" not in ir, f"[{mode_name}] deadPureGlobal must be pruned"
            assert "c_exported_early_dce" in ir, f"[{mode_name}] extern C export must be retained"
            assert "keepViaExportFlag" in ir, f"[{mode_name}] --export root must be retained"
            assert "myInitCtor" in ir, f"[{mode_name}] extern init ctor must be retained"
            assert "unreadShadowedTrap" in ir, f"[{mode_name}] user-shadowed mapNew trapping global must be retained"

            out_bin = Path(td) / f"roots_{mode_name}{exe_ext}"
            must_ok(
                f"{mode_name}_build",
                [sidra, "build", *opt_flags, "--no-project", "--no-cache", "--runtime", runtime, "--export", "keepViaExportFlag", str(p), "-o", str(out_bin)],
            )
            run = must_ok(f"{mode_name}_run", [str(out_bin)])
            assert run.stdout.strip() == "LOG:5", f"[{mode_name}] expected LOG:5, got {run.stdout!r}"


def test_nomain_and_static_archive_dev_release(sidra: str, runtime: str) -> None:
    """Verify --no-main and static archive (.a) builds retain pub/extern/--export roots and prune dead private helpers in both --dev and --release."""
    src = """def deadLibHelper(x: Int): Int = x * 99991
def deadLibPureGlobal: Int = 888888

def liveHelper(x: Int): Int = x * 3
extern "lib_c_entry" def libCEntry(x: Int): Int = liveHelper(x) + 1
pub def pubApiFn(x: Int): Int = x + 7
def explicitExportFn(x: Int): Int = x + 11
"""
    with tempfile.TemporaryDirectory(prefix="sidra_early_dce_lib_") as td:
        p = Path(td) / "mylib.sdr"
        p.write_text(src, encoding="utf-8")
        for mode_name, opt_flags in [("dev", ["--dev"]), ("release", ["--release"])]:
            ll = Path(td) / f"mylib_{mode_name}.ll"
            must_ok(
                f"nomain_{mode_name}_ll",
                [sidra, *opt_flags, "--no-project", "--no-cache", "--no-main", "--export", "explicitExportFn", "-e", str(p), "-o", str(ll)],
            )
            ir = ll.read_text(encoding="utf-8")
            assert "deadLibHelper" not in ir, f"[nomain_{mode_name}] deadLibHelper must be pruned"
            assert "deadLibPureGlobal" not in ir, f"[nomain_{mode_name}] deadLibPureGlobal must be pruned"
            assert "lib_c_entry" in ir, f"[nomain_{mode_name}] extern C export must be retained"
            assert "pubApiFn" in ir, f"[nomain_{mode_name}] root pub def must be retained"
            assert "explicitExportFn" in ir, f"[nomain_{mode_name}] --export root must be retained"

            arc = Path(td) / f"libmylib_{mode_name}.a"
            must_ok(
                f"archive_{mode_name}",
                [sidra, *opt_flags, "--no-project", "--no-cache", "--no-main", "--runtime", runtime, "--export", "explicitExportFn", str(p), "-o", str(arc)],
            )
            assert arc.exists() and arc.stat().st_size > 0, f"[archive_{mode_name}] missing archive"


def test_open_world_flags_stay_unpruned(sidra: str) -> None:
    """Verify -c, --emit-bc, and --dump-core remain open-world unpruned."""
    src = """def deadOpenWorldFn(x: Int): Int = x + 42
def main(): Void = printLn("OPEN_OK")
"""
    with tempfile.TemporaryDirectory(prefix="sidra_early_dce_open_") as td:
        p = Path(td) / "open.sdr"
        p.write_text(src, encoding="utf-8")

        # --dump-core leaves Core/IR unpruned in both --dev and --release
        for mode_name, opt_flags in [("dev", ["--dev"]), ("release", ["--release"])]:
            dc = Path(td) / f"open_{mode_name}.sdrcore"
            ll = Path(td) / f"open_{mode_name}.ll"
            must_ok(
                f"dump_core_{mode_name}",
                [sidra, *opt_flags, "--no-project", "--no-cache", "--dump-core", str(dc), "-e", str(p), "-o", str(ll)],
            )
            assert dc.exists() and dc.stat().st_size > 0, f"[dump_core_{mode_name}] missing Core dump"
            assert "deadOpenWorldFn" in ll.read_text(encoding="utf-8"), f"[dump_core_{mode_name}] expected unpruned IR alongside --dump-core"

        # -c and --emit-bc remain open-world unpruned (keep deadOpenWorldFn symbol in .o / .bc)
        obj = Path(td) / "open.o"
        must_ok("compile_only_dev", [sidra, "--dev", "--no-project", "--no-cache", "-c", str(p), "-o", str(obj)])
        assert obj.exists() and b"deadOpenWorldFn" in obj.read_bytes(), "[compile_only_dev] expected unpruned deadOpenWorldFn in -c object"

        bc = Path(td) / "open.bc"
        must_ok("emit_bc_dev", [sidra, "--dev", "--no-project", "--no-cache", "--emit-bc", str(p), "-o", str(bc)])
        assert bc.exists() and b"deadOpenWorldFn" in bc.read_bytes(), "[emit_bc_dev] expected unpruned deadOpenWorldFn in --emit-bc bitcode"

        # -g debug builds remain unpruned (consistent with linker dead-strip suppression under -g)
        dbg_ll = Path(td) / "open_dbg.ll"
        must_ok("debug_unpruned", [sidra, "-g", "--no-project", "--no-cache", "-e", str(p), "-o", str(dbg_ll)])
        assert "deadOpenWorldFn" in dbg_ll.read_text(encoding="utf-8"), "[debug_unpruned] expected -g build to retain deadOpenWorldFn"


def test_trapping_and_contract_impure_globals(sidra: str, runtime: str, exe_ext: str) -> None:
    """Verify trapping globals and contract-checked failing global initializers are NOT pruned as pure in --dev or --release."""
    trap_src = """def zero(): Int = 0
def unreadTrapDiv: Int = 10 / zero()
def main(): Void = printLn("OK")
"""
    contract_src = """def mustPos(x: Int): Int
    requires x > 0
= x + 1

def unreadBadContract: Int = mustPos(0)
def main(): Void = printLn("SHOULD_NOT_REACH")
"""
    with tempfile.TemporaryDirectory(prefix="sidra_early_dce_impure_") as td:
        tp = Path(td) / "trap.sdr"
        tp.write_text(trap_src, encoding="utf-8")
        for mode_name, opt_flags in [("dev", ["--dev"]), ("release", ["--release"])]:
            ll = Path(td) / f"trap_{mode_name}.ll"
            must_ok(f"trap_{mode_name}_ll", [sidra, *opt_flags, "--no-project", "--no-cache", "-e", str(tp), "-o", str(ll)])
            assert "unreadTrapDiv" in ll.read_text(encoding="utf-8"), f"[trap_{mode_name}] trapping global must not be pruned"

        cp = Path(td) / "ctr.sdr"
        cp.write_text(contract_src, encoding="utf-8")
        for mode_name, opt_flags in [("dev", ["--dev"]), ("release", ["--release"])]:
            out_bin = Path(td) / f"ctr_{mode_name}{exe_ext}"
            must_ok(
                f"ctr_{mode_name}_build",
                [sidra, "build", *opt_flags, "--contracts=check", "--no-project", "--no-cache", "--runtime", runtime, str(cp), "-o", str(out_bin)],
            )
            res = run_cmd([str(out_bin)])
            assert res.returncode != 0, f"[ctr_{mode_name}] expected contract failure in unread global init, got rc=0 stdout={res.stdout!r}"


def test_sidra_test_entry(sidra: str, runtime: str) -> None:
    """Verify `sidra test` runs cleanly with early pruning on a project containing unused helpers."""
    with tempfile.TemporaryDirectory(prefix="sidra_early_dce_testproj_") as td:
        root = Path(td)
        (root / "sidra.toml").write_text(
            'name = "dce_test_proj"\nversion = "0.1.0"\nsrc_dir = "src"\ntests = ["tests/spec.sdr"]\n',
            encoding="utf-8",
        )
        (root / "src").mkdir()
        (root / "tests").mkdir()
        (root / "src/lib.sdr").write_text(
            "pub def usedAdd(a: Int, b: Int): Int = a + b\n"
            "def unusedPrivHelper(x: Int): Int = x * 12345\n"
            "def unusedPureConst: Int = 99999\n",
            encoding="utf-8",
        )
        (root / "tests/spec.sdr").write_text(
            "use lib.usedAdd\n"
            "def test_add(): Void = {\n"
            '    if (usedAdd(20, 22) != 42) panic("bad sum")\n'
            "}\n"
            "def main(): Void = test_add()\n",
            encoding="utf-8",
        )
        cache_dir = root / "cache"
        cache_dir.mkdir()
        must_ok(
            "sidra_test",
            [sidra, "test", "--no-cache", "--runtime", runtime],
            cwd=str(root),
            env_extra={"XDG_CACHE_HOME": str(cache_dir)},
        )


def test_incremental_dev_pruned_refs_and_fast_hit(sidra: str, runtime: str, exe_ext: str) -> None:
    """Verify incremental --dev cache:
    1. Cold --dev prunes unused cross-module fns & pure globals;
    2. Body-only edit in a module that ALSO has unused pure globals & dead helpers hits dev_fast_hit=1;
    3. Editing a live fn to call a previously-pruned cross-module fn or read a pruned global or trigger a pruned mono spec falls back cleanly and links/runs correctly.
    """
    with tempfile.TemporaryDirectory(prefix="sidra_early_dce_incdev_") as td:
        root = Path(td)
        cache_dir = root / "cache"
        cache_dir.mkdir()
        (root / "sidra.toml").write_text(
            'name = "inc_dce"\nversion = "0.1.0"\nentry = "src/main.sdr"\n',
            encoding="utf-8",
        )
        src_dir = root / "src"
        src_dir.mkdir()
        # Ensure >16 concrete functions so multi-CGU + dev_cgu_cache activate
        pad_fns = "\n".join(f"pub def pad{i}(x: Int): Int = x + {i}" for i in range(1, 18))
        pad_calls = " + ".join(f"pad{i}(0)" for i in range(1, 18))
        (src_dir / "pad.sdr").write_text(pad_fns + "\n", encoding="utf-8")
        (src_dir / "beta.sdr").write_text(
            "pub def liveBeta(x: Int): Int = x + 1\n"
            "pub def deadBetaFn(x: Int): Int = x * 100\n"
            "pub def deadBetaConst: Int = 555\n",
            encoding="utf-8",
        )
        alpha_p = src_dir / "alpha.sdr"
        alpha_v1 = (
            "use beta.{liveBeta, deadBetaFn}\n"
            "use std.control.{map}\n"
            "def deadAlphaConst: Int = 999\n"
            "def deadAlphaFn(x: Int): Int = deadBetaFn(x)\n"
            "pub def compute(x: Int): Int = liveBeta(x)\n"
        )
        alpha_p.write_text(alpha_v1, encoding="utf-8")
        (src_dir / "main.sdr").write_text(
            "use std.str.intToStr\n"
            "use alpha.compute\n"
            "use pad.{pad1, pad2, pad3, pad4, pad5, pad6, pad7, pad8, pad9, pad10, pad11, pad12, pad13, pad14, pad15, pad16, pad17}\n"
            f"def main(): Void = printLn(intToStr(compute(10) + ({pad_calls})))\n",
            encoding="utf-8",
        )
        out_bin = root / f"app{exe_ext}"
        env = {"XDG_CACHE_HOME": str(cache_dir), "SIDRA_CACHE_STATS": "1"}

        # 0. Cold --dev build (populates DevCguSnapshot with pruned graph)
        must_ok("inc_cold", [sidra, "build", "--dev", "--runtime", runtime, "-o", str(out_bin)], cwd=str(root), env_extra=env)
        assert must_ok("inc_cold_run", [str(out_bin)]).stdout.strip() == str(11 + sum(range(1, 18)))

        # 1. Body-only edit in alpha.sdr (keeps deadAlphaConst & deadAlphaFn calling deadBetaFn untouched!)
        # Must stay on fast path (dev_fast_hit=1) and NOT false-miss due to pruned deadAlphaConst/deadAlphaFn!
        alpha_p.write_text(alpha_v1.replace("liveBeta(x)", "liveBeta(x) + 1"), encoding="utf-8")
        r1 = must_ok("inc_body_edit", [sidra, "build", "--dev", "--runtime", runtime, "-o", str(out_bin)], cwd=str(root), env_extra=env)
        assert "dev_fast_hit=1" in r1.stderr, f"[inc_body_edit] expected dev_fast_hit=1, stderr:\n{r1.stderr}"
        assert must_ok("inc_body_run", [str(out_bin)]).stdout.strip() == str(12 + sum(range(1, 18)))

        # 2. Edit alpha.compute to call previously-pruned beta.deadBetaFn -> must cleanly fall back and link!
        alpha_p.write_text(alpha_v1.replace("liveBeta(x)", "deadBetaFn(x)"), encoding="utf-8")
        must_ok("inc_revive_fn", [sidra, "build", "--dev", "--runtime", runtime, "-o", str(out_bin)], cwd=str(root), env_extra=env)
        assert must_ok("inc_revive_fn_run", [str(out_bin)]).stdout.strip() == str(1000 + sum(range(1, 18)))

        # 3. Edit alpha.compute to read previously-pruned pure global deadAlphaConst (and beta.deadBetaConst) -> must cleanly fall back and link!
        alpha_p.write_text(alpha_v1.replace("liveBeta(x)", "deadAlphaConst + x"), encoding="utf-8")
        must_ok("inc_revive_local_glob", [sidra, "build", "--dev", "--runtime", runtime, "-o", str(out_bin)], cwd=str(root), env_extra=env)
        assert must_ok("inc_revive_local_glob_run", [str(out_bin)]).stdout.strip() == str(1009 + sum(range(1, 18)))

        alpha_p.write_text(
            alpha_v1.replace("use beta.{liveBeta, deadBetaFn}", "use beta.{liveBeta, deadBetaFn, deadBetaConst}")
                    .replace("liveBeta(x)", "deadBetaConst + x"),
            encoding="utf-8",
        )
        must_ok("inc_revive_cross_glob", [sidra, "build", "--dev", "--runtime", runtime, "-o", str(out_bin)], cwd=str(root), env_extra=env)
        assert must_ok("inc_revive_cross_glob_run", [str(out_bin)]).stdout.strip() == str(565 + sum(range(1, 18)))

        # 4. Edit alpha.compute to instantiate previously-uninstantiated std.control.map -> must cleanly fall back and link!
        alpha_p.write_text(
            alpha_v1.replace("liveBeta(x)", "match map([x], n -> n + 7) { Cons(h, _) -> h, Nil -> 0 }"),
            encoding="utf-8",
        )
        must_ok("inc_revive_mono", [sidra, "build", "--dev", "--runtime", runtime, "-o", str(out_bin)], cwd=str(root), env_extra=env)
        assert must_ok("inc_revive_mono_run", [str(out_bin)]).stdout.strip() == str(17 + sum(range(1, 18)))


def test_incremental_dev_pruned_global_dep_invalidation(sidra: str, runtime: str, exe_ext: str) -> None:
    """Verify `--dev` incremental cache invalidates when a pruned global's transitive dependency
    becomes impure (printLn / panic / div-by-zero / --contracts=check / recursion / chain /
    cross-module / chained pruned globals / user-shadowed mapNew / reversed order / simultaneous edit),
    while preserving `dev_fast_hit=1` when the dependency remains pure.
    """
    # 1. Core effect matrix (printLn, panic, trapping div, --contracts=check, recursion, pure control)
    #    plus warm no-edit rebuild (`project_hit=1`) and `--no-cache` parity across JOBS=1/4.
    cases = [
        ("panic", 'if (x == 2) panic("INIT_TRAP") else x + 1', False, None, False),
        ("div", "10 / (x - 2)", False, None, False),
        ("contract", "{ assert(x != 2); x + 1 }", True, None, False),
        ("pure_edit", "x + 2", False, "MAIN", True),
    ]
    for jobs in ("1", "4"):
        for label, expr, use_contracts, expected_out, expect_fast in cases:
            with tempfile.TemporaryDirectory(prefix=f"sidra_early_dce_pglob_{label}_j{jobs}_") as td:
                root = Path(td)
                src = root / "src"
                src.mkdir()
                cache_dir = root / "cache"
                cache_dir.mkdir()
                (root / "sidra.toml").write_text(
                    'name = "pglob_repro"\nversion = "0.1.0"\nentry = "src/main.sdr"\n',
                    encoding="utf-8",
                )
                (src / "main.sdr").write_text(
                    'use alpha.compute\ndef main(): Void = if (compute(10) == 11) printLn("MAIN") else printLn("BAD")\n',
                    encoding="utf-8",
                )
                alpha_p = src / "alpha.sdr"
                base_alpha = (
                    "def setup(x: Int): Int = x + 1\n"
                    "def unread: Int = setup(2)\n"
                    "pub def compute(x: Int): Int = x + 1\n"
                )
                edited_alpha = base_alpha.replace("x + 1", expr, 1)
                env = {
                    "SIDRA_JOBS": jobs,
                    "SIDRA_CACHE_STATS": "1",
                    "SIDRA_CACHE_DIR": str(cache_dir),
                    "XDG_CACHE_HOME": str(cache_dir),
                }
                extra_flags = ["--contracts=check"] if use_contracts else []
                out_bin = root / f"app{exe_ext}"

                # Cold build
                alpha_p.write_text(base_alpha, encoding="utf-8")
                must_ok(f"{label}_j{jobs}_cold", [sidra, "build", "--dev", "--runtime", runtime, *extra_flags, "-o", str(out_bin)], cwd=str(root), env_extra=env)
                assert must_ok(f"{label}_j{jobs}_cold_run", [str(out_bin)]).stdout.strip() == "MAIN"

                # Edited build (warm cache)
                alpha_p.write_text(edited_alpha, encoding="utf-8")
                b_edit = must_ok(f"{label}_j{jobs}_edit", [sidra, "build", "--dev", "--runtime", runtime, *extra_flags, "-o", str(out_bin)], cwd=str(root), env_extra=env)
                if expect_fast:
                    assert "dev_fast_hit=1" in b_edit.stderr, f"[{label}_j{jobs}] pure edit should stay on dev_fast_hit=1, stderr:\n{b_edit.stderr}"
                else:
                    assert "dev_fast_hit=1" not in b_edit.stderr, f"[{label}_j{jobs}] impure pruned-global dep must NOT hit dev_fast_hit=1, stderr:\n{b_edit.stderr}"
                r_edit = run_cmd([str(out_bin)])

                # Warm no-edit rebuild (`project_hit=1` / zero-edit)
                b_warm = must_ok(f"{label}_j{jobs}_warm", [sidra, "build", "--dev", "--runtime", runtime, *extra_flags, "-o", str(out_bin)], cwd=str(root), env_extra=env)
                r_warm = run_cmd([str(out_bin)])

                # Clean `--no-cache` oracle
                clean_bin = root / f"app_clean{exe_ext}"
                must_ok(f"{label}_j{jobs}_clean", [sidra, "build", "--dev", "--no-cache", "--runtime", runtime, *extra_flags, "-o", str(clean_bin)], cwd=str(root), env_extra=env)
                r_clean = run_cmd([str(clean_bin)])

                if expected_out is not None:
                    assert r_edit.returncode == 0 and r_edit.stdout.strip() == expected_out, f"[{label}_j{jobs}_edit] expected {expected_out!r}, got rc={r_edit.returncode} out={r_edit.stdout!r}"
                    assert r_warm.returncode == 0 and r_warm.stdout.strip() == expected_out, f"[{label}_j{jobs}_warm] expected {expected_out!r}, got rc={r_warm.returncode} out={r_warm.stdout!r}"
                    assert r_clean.returncode == 0 and r_clean.stdout.strip() == expected_out, f"[{label}_j{jobs}_clean] expected {expected_out!r}, got rc={r_clean.returncode} out={r_clean.stdout!r}"
                else:
                    assert r_edit.returncode != 0, f"[{label}_j{jobs}_edit] expected non-zero trap/panic exit, got rc=0 out={r_edit.stdout!r}"
                    assert r_warm.returncode != 0, f"[{label}_j{jobs}_warm] expected non-zero trap/panic exit after warm rebuild (stderr={b_warm.stderr!r}), got rc=0 out={r_warm.stdout!r}"
                    assert r_clean.returncode != 0, f"[{label}_j{jobs}_clean] expected non-zero trap/panic exit, got rc=0"

    # 2. Structural & transitive dependency variants:
    #    indirect chain, cross-module pruned global, chained pruned globals, user-shadowed mapNew,
    #    reversed declaration order, simultaneous edit of setup+compute, and pure sibling-fn edit control.
    variants = ["chain", "cross", "chained_globs", "mapNew", "reverse", "simultaneous", "sibling_pure"]
    for kind in variants:
        with tempfile.TemporaryDirectory(prefix=f"sidra_early_dce_pglob_v_{kind}_") as td:
            root = Path(td)
            src = root / "src"
            src.mkdir()
            cache_dir = root / "cache"
            cache_dir.mkdir()
            (root / "sidra.toml").write_text(
                'name = "pglob_var"\nversion = "0.1.0"\nentry = "src/main.sdr"\n',
                encoding="utf-8",
            )
            init_fn = "def setup(x: Int): Int = x + 1\n"
            g_decl = "def unread: Int = setup(2)\n"
            live_fn = "pub def compute(x: Int): Int = x + 1\n"
            main_src = 'use alpha.compute\ndef main(): Void = if (compute(10) > 0) printLn("MAIN") else printLn("BAD")\n'

            if kind == "chain":
                alpha_v1 = init_fn + "def helper(x: Int): Int = setup(x)\n" + "def unread: Int = helper(2)\n" + live_fn
            elif kind == "cross":
                main_src = "use alpha.setup\n" + g_decl + main_src
                alpha_v1 = "pub " + init_fn + live_fn
            elif kind == "chained_globs":
                alpha_v1 = init_fn + "def g1: Int = setup(2)\ndef g2: Int = g1 + 1\n" + live_fn
            elif kind == "mapNew":
                alpha_v1 = "def mapNew(x: Int): Int = x + 1\ndef unread: Int = mapNew(2)\n" + live_fn
            elif kind == "reverse":
                alpha_v1 = live_fn + g_decl + init_fn
            else:
                alpha_v1 = init_fn + g_decl + live_fn

            if kind == "mapNew":
                alpha_v2 = alpha_v1.replace("def mapNew(x: Int): Int = x + 1", 'def mapNew(x: Int): Int = if (x == 2) panic("INIT_TRAP") else x + 1')
            elif kind == "simultaneous":
                alpha_v2 = (
                    alpha_v1
                    .replace("def setup(x: Int): Int = x + 1", 'def setup(x: Int): Int = if (x == 2) panic("INIT_TRAP") else x + 1')
                    .replace("pub def compute(x: Int): Int = x + 1", "pub def compute(x: Int): Int = x + 2")
                )
            elif kind == "sibling_pure":
                alpha_v2 = alpha_v1.replace("pub def compute(x: Int): Int = x + 1", "pub def compute(x: Int): Int = x + 2")
            else:
                alpha_v2 = alpha_v1.replace("def setup(x: Int): Int = x + 1", 'def setup(x: Int): Int = if (x == 2) panic("INIT_TRAP") else x + 1')

            (src / "main.sdr").write_text(main_src, encoding="utf-8")
            alpha_p = src / "alpha.sdr"
            alpha_p.write_text(alpha_v1, encoding="utf-8")
            env = {
                "SIDRA_CACHE_STATS": "1",
                "SIDRA_CACHE_DIR": str(cache_dir),
                "XDG_CACHE_HOME": str(cache_dir),
            }
            out_bin = root / f"app{exe_ext}"
            must_ok(f"var_{kind}_cold", [sidra, "build", "--dev", "--runtime", runtime, "-o", str(out_bin)], cwd=str(root), env_extra=env)
            assert must_ok(f"var_{kind}_cold_run", [str(out_bin)]).stdout.strip() == "MAIN"

            alpha_p.write_text(alpha_v2, encoding="utf-8")
            b_edit = must_ok(f"var_{kind}_edit", [sidra, "build", "--dev", "--runtime", runtime, "-o", str(out_bin)], cwd=str(root), env_extra=env)
            if kind == "sibling_pure":
                got = must_ok(f"var_{kind}_edit_run", [str(out_bin)]).stdout.strip()
                assert "dev_fast_hit=1" in b_edit.stderr, f"[var_{kind}] pure sibling edit should keep dev_fast_hit=1, stderr:\n{b_edit.stderr}"
                assert got == "MAIN", f"[var_{kind}] expected MAIN, got {got!r}"
            else:
                assert "dev_fast_hit=1" not in b_edit.stderr, f"[var_{kind}] trapping pruned-global dep must not hit dev_fast_hit=1, stderr:\n{b_edit.stderr}"
                r_edit = run_cmd([str(out_bin)])
                assert r_edit.returncode != 0, f"[var_{kind}] expected non-zero trap exit, got rc=0 out={r_edit.stdout!r}"


def test_order_and_jobs_invariance(sidra: str) -> None:
    """Verify declaration-order independence and SIDRA_JOBS=1 vs SIDRA_JOBS=4 identical IR for --dev and --release."""
    decls_a = [
        "def deadA(x: Int): Int = x * 11",
        "def deadG1: Int = 101",
        "def liveHelper(x: Int): Int = x + 3",
        "def deadB(x: Int): Int = deadA(x) + deadG1",
        "def liveG: Int = liveHelper(5)",
    ]
    decls_b = list(reversed(decls_a))
    tail = "use std.str.intToStr\ndef main(): Void = printLn(intToStr(liveG))\n"

    with tempfile.TemporaryDirectory(prefix="sidra_early_dce_inv_") as td:
        pa = Path(td) / "ord_a.sdr"
        pb = Path(td) / "ord_b.sdr"
        pa.write_text("\n".join(decls_a) + "\n" + tail, encoding="utf-8")
        pb.write_text("\n".join(decls_b) + "\n" + tail, encoding="utf-8")

        for mode_name, opt_flags in [("dev", ["--dev"]), ("release", ["--release"])]:
            ll_a1 = Path(td) / f"a1_{mode_name}.ll"
            ll_a4 = Path(td) / f"a4_{mode_name}.ll"
            ll_b1 = Path(td) / f"b1_{mode_name}.ll"
            must_ok(f"j1_{mode_name}", [sidra, *opt_flags, "--no-project", "--no-cache", "-e", str(pa), "-o", str(ll_a1)], env_extra={"SIDRA_JOBS": "1"})
            must_ok(f"j4_{mode_name}", [sidra, *opt_flags, "--no-project", "--no-cache", "-e", str(pa), "-o", str(ll_a4)], env_extra={"SIDRA_JOBS": "4"})
            must_ok(f"ordb_{mode_name}", [sidra, *opt_flags, "--no-project", "--no-cache", "-e", str(pb), "-o", str(ll_b1)], env_extra={"SIDRA_JOBS": "1"})

            t_a1 = ll_a1.read_text(encoding="utf-8")
            t_a4 = ll_a4.read_text(encoding="utf-8")
            t_b1 = ll_b1.read_text(encoding="utf-8")
            assert t_a1 == t_a4, f"[{mode_name}] SIDRA_JOBS=1 vs SIDRA_JOBS=4 IR mismatch"
            for tok in ("deadA", "deadB", "deadG1"):
                assert tok not in t_a1 and tok not in t_b1, f"[{mode_name}] expected {tok} pruned in both declaration orders"
            assert "liveG" in t_a1 and "liveG" in t_b1, f"[{mode_name}] expected liveG retained in both declaration orders"


def main() -> None:
    sidra = sys.argv[1] if len(sys.argv) > 1 else "./build/sidra2"
    runtime = os.environ.get("SIDRA_RUNTIME", "./build/libsidra_runtime.a")
    exe_ext = os.environ.get("EXE_EXT", ".exe" if os.name == "nt" else "")
    sidra = str(Path(sidra).resolve())
    runtime = str(Path(runtime).resolve())

    test_dev_and_release_pruning_and_roots(sidra, runtime, exe_ext)
    test_nomain_and_static_archive_dev_release(sidra, runtime)
    test_open_world_flags_stay_unpruned(sidra)
    test_trapping_and_contract_impure_globals(sidra, runtime, exe_ext)
    test_sidra_test_entry(sidra, runtime)
    test_incremental_dev_pruned_refs_and_fast_hit(sidra, runtime, exe_ext)
    test_incremental_dev_pruned_global_dep_invalidation(sidra, runtime, exe_ext)
    test_order_and_jobs_invariance(sidra)
    print("PASS [early_dce]: --dev/--release pruning, roots/exports/ctors/nomain/archive, impure/contract globals, sidra test, open-world -c/--emit-bc/--dump-core, incremental dev pruned-ref & pruned-global-dep invalidation, order & J=1/J=4 invariance verified")


if __name__ == "__main__":
    main()

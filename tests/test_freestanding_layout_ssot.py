#!/usr/bin/env python3
"""Regression & invariant suite for single-source-of-truth `core.layout` and freestanding validation."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def run_cmd(args: list[str], cwd: str | None = None, env_extra: dict[str, str] | None = None, timeout: int = 30) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    return subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)


def assert_3modes(
    sidra: str,
    z3_bin: str | None,
    name: str,
    src: str,
    expect_ok: bool,
    expect_substr: str = "",
    freestanding: bool = True,
    jobs: int | None = None,
) -> None:
    with tempfile.TemporaryDirectory(prefix=f"sidra_layout_{name}_") as td:
        p = Path(td) / "probe.sdr"
        ll = Path(td) / "probe.ll"
        p.write_text(src, encoding="utf-8")
        fs = ["--freestanding"] if freestanding else []
        env_extra = {"SIDRA_JOBS": str(jobs)} if jobs is not None else None
        modes: list[tuple[str, list[str]]] = [
            ("check", [sidra, "check", *fs, "--no-project", "--no-cache", str(p)]),
            ("build-e", [sidra, "build", *fs, "--no-project", "--no-cache", "-O2", "-e", "-o", str(ll), str(p)]),
        ]
        if z3_bin is not None:
            modes.insert(1, ("verify", [sidra, "verify", *fs, "--no-project", "--no-cache", "--json", "--solver", z3_bin, str(p)]))

        for mname, cmd in modes:
            res = run_cmd(cmd, env_extra=env_extra, timeout=20)
            out = res.stdout + res.stderr
            if expect_ok:
                assert res.returncode == 0, f"[{name}] {mname} expected OK, got rc={res.returncode}:\n{out}"
            else:
                assert res.returncode != 0, f"[{name}] {mname} expected FAIL, got OK:\n{out}"
                if expect_substr:
                    assert expect_substr in out, f"[{name}] {mname} expected {expect_substr!r} in:\n{out}"


def test_freestanding_multimod_repeat(sidra: str, z3_bin: str | None) -> None:
    """Verify repeated multi-module freestanding validation consistency (freestanding disables check cache)."""
    for label, inner_n, expect_ok in [("ok_1024", 1024, True), ("ovf_1025", 1025, False)]:
        with tempfile.TemporaryDirectory(prefix=f"sidra_layout_fs_mm_{label}_") as td:
            root = Path(td)
            (root / "sidra.toml").write_text('[package]\nname = "fs_mm_test"\nversion = "0.1.0"\n', encoding="utf-8")
            src_dir = root / "src"
            src_dir.mkdir()
            (src_dir / "defs.sdr").write_text(
                f"pub data Holder {{ buf: CArray N65536 (CArray N{inner_n} (Option Int)) }}\n",
                encoding="utf-8",
            )
            (src_dir / "main.sdr").write_text(
                "use defs.Holder\n"
                "pub def useHolder(h: Holder): Int = 0\n"
                "def main(): Void = ()\n",
                encoding="utf-8",
            )
            for run_idx in range(2):
                r_chk = run_cmd([sidra, "check", "--freestanding", "--src-root", str(src_dir), str(src_dir / "main.sdr")], cwd=str(root))
                r_ir = run_cmd(
                    [sidra, "build", "--freestanding", "--src-root", str(src_dir), "-O2", "-e", "-o", str(root / f"out_{run_idx}.ll"), str(src_dir / "main.sdr")],
                    cwd=str(root),
                )
                checks = [("check", r_chk), ("build-e", r_ir)]
                if z3_bin is not None:
                    r_ver = run_cmd(
                        [sidra, "verify", "--freestanding", "--src-root", str(src_dir), "--json", "--solver", z3_bin, str(src_dir / "main.sdr")],
                        cwd=str(root),
                    )
                    checks.append(("verify", r_ver))
                for mname, r in checks:
                    out = r.stdout + r.stderr
                    if expect_ok:
                        assert r.returncode == 0, f"[fs-mm-{label}-run{run_idx}] {mname} expected OK:\n{out}"
                    else:
                        assert r.returncode != 0 and "1 GiB" in out, f"[fs-mm-{label}-run{run_idx}] {mname} expected 1 GiB err:\n{out}"


def test_normal_mode_simd_sdri_cache(sidra: str) -> None:
    """Verify real incremental `.sdri` cache stats (`miss -> hit -> sdri_hit`) and invalidation on partial Simd edit."""
    for jobs in (1, 4):
        with tempfile.TemporaryDirectory(prefix=f"sidra_layout_sdri_j{jobs}_") as td:
            root = Path(td)
            (root / "sidra.toml").write_text('[package]\nname = "simd_sdri_test"\nversion = "0.1.0"\n', encoding="utf-8")
            src_dir = root / "src"
            src_dir.mkdir()
            cache_dir = root / "cache"
            env_extra = {"SIDRA_CACHE_DIR": str(cache_dir), "SIDRA_CACHE_STATS": "1", "SIDRA_JOBS": str(jobs)}
            (src_dir / "defs.sdr").write_text("pub data Holder { x: Simd L4 Int }\n", encoding="utf-8")
            (src_dir / "main.sdr").write_text(
                "use defs.Holder\npub def take(h: Holder): Int = 0\ndef main(): Void = ()\n",
                encoding="utf-8",
            )
            r0 = run_cmd([sidra, "check"], cwd=str(root), env_extra=env_extra)
            assert r0.returncode == 0 and "check=miss" in (r0.stdout + r0.stderr), f"[sdri j={jobs} r0]:\n{r0.stdout}\n{r0.stderr}"

            r1 = run_cmd([sidra, "check"], cwd=str(root), env_extra=env_extra)
            assert r1.returncode == 0 and "check=hit" in (r1.stdout + r1.stderr), f"[sdri j={jobs} r1]:\n{r1.stdout}\n{r1.stderr}"

            (src_dir / "main.sdr").write_text(
                "use defs.Holder\npub def take(h: Holder): Int = 1\ndef main(): Void = ()\n",
                encoding="utf-8",
            )
            r2 = run_cmd([sidra, "check"], cwd=str(root), env_extra=env_extra)
            assert r2.returncode == 0 and "check=sdri_hit" in (r2.stdout + r2.stderr), f"[sdri j={jobs} r2]:\n{r2.stdout}\n{r2.stderr}"

            (src_dir / "defs.sdr").write_text("pub data Holder { x: Simd L4 Bool }\n", encoding="utf-8")
            r3 = run_cmd([sidra, "check"], cwd=str(root), env_extra=env_extra)
            out3 = r3.stdout + r3.stderr
            assert r3.returncode != 0 and "Invalid SIMD vector type" in out3, f"[sdri j={jobs} r3]:\n{out3}"


def test_direct_layout_api_invariants(sidra: str, repo_root: Path) -> None:
    """Directly test `core.layout` API: ptrSize=4/8 isolation, self-loop & D0->D16 SCC linear work, nocarr reachability, and failure rollback."""
    rt_env = os.environ.get("SIDRA_RUNTIME", "")
    rt_lib = Path(rt_env).resolve() if rt_env else (repo_root / "build" / "libsidra_runtime.a")
    if not rt_lib.exists():
        return
    exe_ext = os.environ.get("EXE_EXT", "")
    parsec_src = os.environ.get("PARSEC_PKG_SRC", "")
    with tempfile.TemporaryDirectory(prefix="sidra_layout_api_") as td:
        src = Path(td) / "api_probe.sdr"
        out_bin = Path(td) / f"api_probe{exe_ext}"
        src.write_text(
            'use ast.{Type, TyCon, TyVar, TyComp, ScmMono}\n'
            'use core.layout.{newLayoutEnvFromAdtReg, newLayoutValidateState, validateTypeLayoutIn, mayReachLayoutIn}\n'
            'use infer.unify.{AdtInfo, VariantInfo}\n'
            'use std.str.intToStr\n'
            'use std.map.{mapNew, mapInsert, mapLen}\n'
            'def arr(n: String, a: Type): Type = TyComp(TyComp(TyCon("CArray"), TyCon(n)), a)\n'
            'def mkV(n: String, tag: Int, fs: List Type): VariantInfo = VariantInfo {\n'
            '    vname: n, tag: tag, fieldNames: None, fieldTypes: fs, ctorScm: ScmMono(TyCon(n))\n'
            '}\n'
            'def resTag(r: Result Void String): String = match r { Ok(_) -> "ok", Err(s) -> s }\n'
            'def main(): Void = {\n'
            '    let reg = mapNew();\n'
            '    mapInsert(reg, "Holder", AdtInfo {\n'
            '        adtName: "Holder", typeParams: Nil,\n'
            '        variants: [mkV("Holder", 0, [arr("N65536", arr("N2049", TyCon("Ptr")))])],\n'
            '        isCStruct: false, isOpaque: false,\n'
            '    });\n'
            '    let env = newLayoutEnvFromAdtReg(reg, ["Holder"], true);\n'
            '    let st = newLayoutValidateState();\n'
            '    let r4 = resTag(validateTypeLayoutIn(env, st, TyCon("Holder"), 4, false));\n'
            '    let r8same = resTag(validateTypeLayoutIn(env, st, TyCon("Holder"), 8, false));\n'
            '    let r8fresh = resTag(validateTypeLayoutIn(env, newLayoutValidateState(), TyCon("Holder"), 8, false));\n'
            '    printLn("ptr4=" + r4);\n'
            '    printLn("ptr8_same=" + r8same);\n'
            '    printLn("ptr8_fresh=" + r8fresh);\n'
            '    // 1. Self-loop leaf D0 -> D0 under 16-layer diamond\n'
            '    let dreg = mapNew();\n'
            '    let names = cell ["D0"];\n'
            '    mapInsert(dreg, "D0", AdtInfo {\n'
            '        adtName: "D0", typeParams: ["a"],\n'
            '        variants: [mkV("End", 0, [arr("N4", TyVar("a"))]), mkV("Next", 1, [TyComp(TyCon("D0"), TyVar("a"))])],\n'
            '        isCStruct: false, isOpaque: false,\n'
            '    });\n'
            '    let i = cell 1;\n'
            '    while (@i <= 16) {\n'
            '        let nm = "D" + intToStr(@i);\n'
            '        let prev = TyComp(TyCon("D" + intToStr(@i - 1)), TyVar("a"));\n'
            '        mapInsert(dreg, nm, AdtInfo {\n'
            '            adtName: nm, typeParams: ["a"],\n'
            '            variants: [mkV(nm, 0, [prev, prev])],\n'
            '            isCStruct: false, isOpaque: false,\n'
            '        });\n'
            '        names <- Cons(nm, @names);\n'
            '        i <- @i + 1\n'
            '    };\n'
            '    let denv = newLayoutEnvFromAdtReg(dreg, @names, true);\n'
            '    let dst = newLayoutValidateState();\n'
            '    let rd16 = resTag(validateTypeLayoutIn(denv, dst, TyComp(TyCon("D16"), TyCon("Int")), 8, false));\n'
            '    printLn("d16=" + rd16 + " work=" + intToStr(@dst.lvsTotalWork) + " cached=" + intToStr(mapLen(dst.lvsValidated)));\n'
            '    // 2. Whole-SCC back-edge D0 -> D16 under 16-layer diamond (R2 P1-2)\n'
            '    mapInsert(dreg, "D0", AdtInfo {\n'
            '        adtName: "D0", typeParams: ["a"],\n'
            '        variants: [mkV("End", 0, [arr("N4", TyVar("a"))]), mkV("Next", 1, [TyComp(TyCon("D16"), TyVar("a"))])],\n'
            '        isCStruct: false, isOpaque: false,\n'
            '    });\n'
            '    let senv = newLayoutEnvFromAdtReg(dreg, @names, true);\n'
            '    let sst = newLayoutValidateState();\n'
            '    let rscc = resTag(validateTypeLayoutIn(senv, sst, TyComp(TyCon("D16"), TyCon("Int")), 8, false));\n'
            '    printLn("scc16=" + rscc + " work=" + intToStr(@sst.lvsTotalWork) + " cached=" + intToStr(mapLen(sst.lvsValidated)));\n'
            '    // 3. No-CArray whole-SCC back-edge D0 -> D16 must report mayReachLayout=false\n'
            '    mapInsert(dreg, "D0", AdtInfo {\n'
            '        adtName: "D0", typeParams: ["a"],\n'
            '        variants: [mkV("End", 0, [TyVar("a")]), mkV("Next", 1, [TyComp(TyCon("D16"), TyVar("a"))])],\n'
            '        isCStruct: false, isOpaque: false,\n'
            '    });\n'
            '    let nenv = newLayoutEnvFromAdtReg(dreg, @names, true);\n'
            '    let nreach = mayReachLayoutIn(nenv, TyComp(TyCon("D16"), TyCon("Int")));\n'
            '    printLn("nocarr_reach=" + (if (nreach) "true" else "false"));\n'
            '    // 4. Transactional rollback preserves committed C while discarding failing A<->B\n'
            '    let rreg = mapNew();\n'
            '    mapInsert(rreg, "C", AdtInfo {\n'
            '        adtName: "C", typeParams: Nil,\n'
            '        variants: [mkV("C", 0, [arr("N4", TyCon("Int"))])],\n'
            '        isCStruct: false, isOpaque: false,\n'
            '    });\n'
            '    mapInsert(rreg, "A", AdtInfo {\n'
            '        adtName: "A", typeParams: ["a"],\n'
            '        variants: [mkV("ToB", 0, [TyComp(TyCon("B"), TyVar("a"))]), mkV("Bad", 1, [arr("Int", TyVar("a"))])],\n'
            '        isCStruct: false, isOpaque: false,\n'
            '    });\n'
            '    mapInsert(rreg, "B", AdtInfo {\n'
            '        adtName: "B", typeParams: ["a"],\n'
            '        variants: [mkV("ToA", 0, [TyComp(TyCon("A"), TyVar("a"))])],\n'
            '        isCStruct: false, isOpaque: false,\n'
            '    });\n'
            '    let renv = newLayoutEnvFromAdtReg(rreg, ["C", "A", "B"], true);\n'
            '    let rst = newLayoutValidateState();\n'
            '    let rc0 = resTag(validateTypeLayoutIn(renv, rst, TyCon("C"), 8, false));\n'
            '    let ra1 = resTag(validateTypeLayoutIn(renv, rst, TyComp(TyCon("A"), TyCon("Int")), 8, false));\n'
            '    let rb2 = resTag(validateTypeLayoutIn(renv, rst, TyComp(TyCon("B"), TyCon("Int")), 8, false));\n'
            '    let wBeforeC2 = @rst.lvsTotalWork;\n'
            '    let rc2 = resTag(validateTypeLayoutIn(renv, rst, TyCon("C"), 8, false));\n'
            '    let wAfterC2 = @rst.lvsTotalWork;\n'
            '    printLn("rb=" + rc0 + "|" + rc2 + "|cached=" + intToStr(mapLen(rst.lvsValidated)) + "|active=" + intToStr(mapLen(rst.lvsActiveAdtCount)) + "|c_hit=" + (if (wBeforeC2 == wAfterC2) "1" else "0") + "|a_err=" + (if (ra1 == "ok") "0" else "1") + "|b_err=" + (if (rb2 == "ok") "0" else "1"));\n'
            '    // 5. Deep finite non-recursive Box^65 (CArray N1 Int) cold vs warm invariance (R3 P1)\n'
            '    let breg = mapNew();\n'
            '    mapInsert(breg, "Box", AdtInfo {\n'
            '        adtName: "Box", typeParams: ["a"],\n'
            '        variants: [mkV("Box", 0, [TyVar("a")])],\n'
            '        isCStruct: false, isOpaque: false,\n'
            '    });\n'
            '    let benv = newLayoutEnvFromAdtReg(breg, ["Box"], true);\n'
            '    let bone = TyComp(TyCon("Box"), arr("N1", TyCon("Int")));\n'
            '    let bcur = cell bone;\n'
            '    let bi = cell 1;\n'
            '    while (@bi < 65) { bcur <- TyComp(TyCon("Box"), @bcur); bi <- @bi + 1 };\n'
            '    let bst = newLayoutValidateState();\n'
            '    let bcold = resTag(validateTypeLayoutIn(benv, bst, @bcur, 8, false));\n'
            '    let w1 = @bst.lvsTotalWork;\n'
            '    let c1 = mapLen(bst.lvsValidated);\n'
            '    let a1 = mapLen(bst.lvsActiveAdtCount);\n'
            '    let bshort = resTag(validateTypeLayoutIn(benv, bst, bone, 8, false));\n'
            '    let bwarm = resTag(validateTypeLayoutIn(benv, bst, @bcur, 8, false));\n'
            '    printLn("finite65=" + bcold + "|" + bshort + "|" + bwarm + "|w=" + intToStr(w1) + "/" + intToStr(@bst.lvsTotalWork) + "|c=" + intToStr(c1) + "/" + intToStr(mapLen(bst.lvsValidated)) + "|a=" + intToStr(a1) + "/" + intToStr(mapLen(bst.lvsActiveAdtCount)));\n'
            '    // 6. Deep finite HKT Apply^65 and Apply^128 cold vs warm invariance (R4 P1)\n'
            '    let areg = mapNew();\n'
            '    mapInsert(areg, "Apply", AdtInfo {\n'
            '        adtName: "Apply", typeParams: ["f", "a"],\n'
            '        variants: [mkV("Apply", 0, [TyComp(TyVar("f"), TyVar("a"))])],\n'
            '        isCStruct: false, isOpaque: false,\n'
            '    });\n'
            '    mapInsert(areg, "Leaf", AdtInfo {\n'
            '        adtName: "Leaf", typeParams: ["a"],\n'
            '        variants: [mkV("Leaf", 0, [TyVar("a")])],\n'
            '        isCStruct: false, isOpaque: false,\n'
            '    });\n'
            '    let aenv = newLayoutEnvFromAdtReg(areg, ["Apply", "Leaf"], true);\n'
            '    let mkApply = (d: Int) -> {\n'
            '        let x = cell TyCon("Leaf");\n'
            '        let k = cell 0;\n'
            '        while (@k < d) { x <- TyComp(TyCon("Apply"), @x); k <- @k + 1 };\n'
            '        TyComp(@x, arr("N1", TyCon("Int")))\n'
            '    };\n'
            '    let probeApply = (n: Int) -> {\n'
            '        let ast = newLayoutValidateState();\n'
            '        let longT = mkApply(n);\n'
            '        let shortT = mkApply(if (n > 64) n - 64 else 1);\n'
            '        let rCold = resTag(validateTypeLayoutIn(aenv, ast, longT, 8, false));\n'
            '        let aw1 = @ast.lvsTotalWork;\n'
            '        let ac1 = mapLen(ast.lvsValidated);\n'
            '        let aa1 = mapLen(ast.lvsActiveAdtCount);\n'
            '        let rShort = resTag(validateTypeLayoutIn(aenv, ast, shortT, 8, false));\n'
            '        let rWarm = resTag(validateTypeLayoutIn(aenv, ast, longT, 8, false));\n'
            '        printLn("apply" + intToStr(n) + "=" + rCold + "|" + rShort + "|" + rWarm + "|w=" + intToStr(aw1) + "/" + intToStr(@ast.lvsTotalWork) + "|c=" + intToStr(ac1) + "/" + intToStr(mapLen(ast.lvsValidated)) + "|a=" + intToStr(aa1) + "/" + intToStr(mapLen(ast.lvsActiveAdtCount)))\n'
            '    };\n'
            '    probeApply(65);\n'
            '    probeApply(128)\n'
            '}\n',
            encoding="utf-8",
        )
        build_cmd = [sidra, "build", "--no-cache", "--dev", "--runtime", str(rt_lib)]
        if parsec_src:
            build_cmd.extend(["--no-project", "--src-root", str(repo_root / "src"), "--pkg", f"parsec={parsec_src}"])
        build_cmd.extend([str(src), "-o", str(out_bin)])
        r_b = run_cmd(build_cmd, cwd=str(repo_root), timeout=60)
        assert r_b.returncode == 0, f"api_probe build failed:\n{r_b.stdout}\n{r_b.stderr}"
        r_run = run_cmd([str(out_bin)], timeout=20)
        assert r_run.returncode == 0, f"api_probe exec failed:\n{r_run.stdout}\n{r_run.stderr}"
        lines = [ln.strip() for ln in r_run.stdout.splitlines() if ln.strip()]
        assert lines[0] == "ptr4=ok", lines
        assert "1 GiB" in lines[1] and lines[1] == "ptr8_same=" + lines[2].split("=", 1)[1], lines
        assert lines[3] == "d16=ok work=17 cached=17", lines
        assert lines[4] == "scc16=ok work=17 cached=17", lines
        assert lines[5] == "nocarr_reach=false", lines
        assert lines[6] == "rb=ok|ok|cached=1|active=0|c_hit=1|a_err=1|b_err=1", lines
        assert lines[7] == "finite65=ok|ok|ok|w=65/65|c=65/65|a=0/0", lines
        assert lines[8] == "apply65=ok|ok|ok|w=66/66|c=66/66|a=0/0", lines
        assert lines[9] == "apply128=ok|ok|ok|w=129/129|c=129/129|a=0/0", lines


def main() -> int:
    if len(sys.argv) < 2:
        print("usage: test_freestanding_layout_ssot.py <sidra-bin>", file=sys.stderr)
        return 2
    sidra = str(Path(sys.argv[1]).resolve())
    repo_root = Path(__file__).resolve().parent.parent
    z3_bin = shutil.which("z3")

    cases = 0

    # 1. Non-regular recursion termination & fail-closed budget BEFORE sizing
    for label, field, ok, sub in [
        ("grow_simd", "Simd L4 Int", False, "exceeded concrete expansion limit"),
        ("grow_carray", "CArray N4 Int", False, "exceeded concrete expansion limit"),
        ("grow_nolayout", "Int", True, ""),
    ]:
        assert_3modes(
            sidra, z3_bin, label,
            f"data Grow a {{ v: {field}, next: Grow (Option a) }}\ndef useIt(x: Grow Int): Int = 0\ndef main(): Void = ()\n",
            ok, sub,
        )
        cases += 1

    # Mutual non-regular without layout passes
    assert_3modes(
        sidra, z3_bin, "mutual_nonreg_nolayout",
        "data MA a { Xa(MB (Option a)) }\ndata MB a { Xb(MA (Option a)) }\ndef useIt(x: MA Int): Int = 0\ndef main(): Void = ()\n",
        True,
    )
    cases += 1

    # Branching non-regular recursion (P1-2): tuple ((a,a)), Duo a a, and finite exponential Bin18
    # must fail closed fast with bounded memory, while non-layout controls pass immediately.
    assert_3modes(
        sidra, z3_bin, "grow_pair_layout",
        "data Grow a { v: CArray N4 Int, next: Grow ((a, a)) }\ndef take(g: Grow Int): Int = 0\ndef main(): Void = ()\n",
        False, "exceeded concrete type size limit",
    )
    assert_3modes(
        sidra, z3_bin, "grow_duo_layout",
        "data Duo a b { l: a, r: b }\ndata Grow a { v: CArray N4 Int, next: Grow (Duo a a) }\ndef take(g: Grow Int): Int = 0\ndef main(): Void = ()\n",
        False, "exceeded concrete type size limit",
    )
    assert_3modes(
        sidra, z3_bin, "grow_pair_nolayout",
        "data Grow a { v: Int, next: Grow ((a, a)) }\ndef take(g: Grow Int): Int = 0\ndef main(): Void = ()\n",
        True,
    )
    assert_3modes(
        sidra, z3_bin, "grow_duo_nolayout",
        "data Duo a b { l: a, r: b }\ndata Grow a { v: Int, next: Grow (Duo a a) }\ndef take(g: Grow Int): Int = 0\ndef main(): Void = ()\n",
        True,
    )
    bin_lines = ["data X0 a { end: CArray N1 Int }"] + [f"data X{i} a {{ next: X{i-1} ((a, a)) }}" for i in range(1, 19)]
    assert_3modes(
        sidra, z3_bin, "bin18_bounded",
        "\n".join(bin_lines) + "\ndef take(x: X18 Int): Int = 0\ndef main(): Void = ()\n",
        False, "exceeded concrete type size limit",
    )
    cases += 5

    # 2. DAG sharing linearity: acyclic diamonds (D28, A24, Box128) AND cyclic-leaf diamonds (P1-1)
    # including declaration-order & parameter-order independence + mutual cyclic leaves.
    d_lines = ["data D0 a { v: Simd L4 a }"] + [f"data D{i} a {{ l: D{i-1} a, r: D{i-1} a }}" for i in range(1, 29)]
    assert_3modes(sidra, z3_bin, "diamond_d28", "\n".join(d_lines) + "\ndef useIt(x: D28 Int): Int = 0\ndef main(): Void = ()\n", True)
    a_lines = ["data A0 { v: CArray N4 Int }"] + [f"data A{i} {{ l: A{i-1}, r: A{i-1} }}" for i in range(1, 25)]
    assert_3modes(sidra, z3_bin, "diamond_a24", "\n".join(a_lines) + "\ndef useIt(x: A24): Int = 0\ndef main(): Void = ()\n", True)
    ty128 = "Box (" * 128 + "a" + ")" * 128
    assert_3modes(sidra, z3_bin, "box128", f"data Box a {{ v: a }}\ndata Wrap a {{ v: {ty128} }}\ndef useIt(x: Wrap Int): Int = 0\ndef main(): Void = ()\n", True)
    cyc_lines = ["data D0 a { End(CArray N4 a), Next(D0 a) }"] + [f"data D{i} a {{ l: D{i-1} a, r: D{i-1} a }}" for i in range(1, 19)]
    cyc_body = "\n".join(cyc_lines) + "\n"
    for ord_name, tail in [
        ("ab18", "type A = D0 Int\ntype B = D18 Int\ndef main(): Void = ()\n"),
        ("ba18", "type B = D18 Int\ntype A = D0 Int\ndef main(): Void = ()\n"),
        ("twins18", "def pair(x: D0 Int, y: D18 Int): Int = 0\ndef main(): Void = ()\n"),
        ("twinsrev18", "def pair(y: D18 Int, x: D0 Int): Int = 0\ndef main(): Void = ()\n"),
    ]:
        for jobs in (1, 4):
            assert_3modes(sidra, z3_bin, f"cyc_leaf_{ord_name}_j{jobs}", cyc_body + tail, True, jobs=jobs)
            cases += 1
    # Mutual cyclic leaf under 16-layer diamond (both orders) + failing outer mutual cycle (must never falsely cache)
    mcyc_lines = [
        "data M0 a { End0(CArray N4 a), To1(M1 a) }",
        "data M1 a { To0(M0 a) }",
        "data D1 a { l: M0 a, r: M0 a }",
    ] + [f"data D{i} a {{ l: D{i-1} a, r: D{i-1} a }}" for i in range(2, 17)]
    mcyc_body = "\n".join(mcyc_lines) + "\n"
    assert_3modes(sidra, z3_bin, "mutual_cyc_leaf_ab16", mcyc_body + "type A = M0 Int\ntype B = D16 Int\ndef main(): Void = ()\n", True)
    assert_3modes(sidra, z3_bin, "mutual_cyc_leaf_ba16", mcyc_body + "type B = D16 Int\ntype A = M0 Int\ndef main(): Void = ()\n", True)
    assert_3modes(
        sidra, z3_bin, "mutual_cyc_bad_outer",
        "data A a { ToB(B a), Bad(CArray a Int) }\ndata B a { ToA(A a) }\ntype T1 = A Int\ntype T2 = B Int\ndef main(): Void = ()\n",
        False, "Invalid CArray length marker",
    )
    # Non-layout cyclic leaf under 20-layer diamond (tests transactional DFS in `mayReachLayoutIn`)
    nlcyc_lines = ["data L0 a { End(a), Next(L0 a) }"] + [f"data L{i} a {{ l: L{i-1} a, r: L{i-1} a }}" for i in range(1, 21)]
    assert_3modes(sidra, z3_bin, "nolayout_cyc_leaf_20", "\n".join(nlcyc_lines) + "\ndef useIt(x: L20 Int): Int = 0\ndef main(): Void = ()\n", True)
    cases += 7

    # Whole-SCC back-edge diamond (R2 P1-2): D0 -> D16 with CArray, back-edge-first, invalid CArray, and no-CArray
    scc_lines = ["data D0 a { End(CArray N4 a), Next(D16 a) }"] + [f"data D{i} a {{ l: D{i-1} a, r: D{i-1} a }}" for i in range(1, 17)]
    scc_src = "\n".join(scc_lines) + "\ndef useIt(x: D16 Int): Int = 0\ndef main(): Void = ()\n"
    for jobs in (1, 4):
        assert_3modes(sidra, z3_bin, f"scc16_j{jobs}", scc_src, True, jobs=jobs)
        cases += 1
    assert_3modes(sidra, z3_bin, "scc16_firstback", scc_src.replace("End(CArray N4 a), Next(D16 a)", "Next(D16 a), End(CArray N4 a)"), True)
    assert_3modes(sidra, z3_bin, "scc16_bad", scc_src.replace("End(CArray N4 a), Next(D16 a)", "Next(D16 a), End(CArray a Int)"), False, "Invalid CArray length marker")
    assert_3modes(sidra, z3_bin, "scc16_nocarr", scc_src.replace("CArray N4 a", "a"), True)
    cases += 3

    # Separate validation key vs storage key for `TyArr` (R2 P1-1): Good before/after Bad across tuples, ADT fields, wrappers, and params
    arr_cases = [
        ("arr_tuple_gb", "type Good = (() -> Int, Int)\ntype Bad = (() -> CArray N65536 (CArray N2049 Int), Int)\ndef main(): Void = ()\n", False, "1 GiB"),
        ("arr_tuple_bg", "type Bad = (() -> CArray N65536 (CArray N2049 Int), Int)\ntype Good = (() -> Int, Int)\ndef main(): Void = ()\n", False, "1 GiB"),
        ("arr_tuple_ok", "type Good = (() -> Int, Int)\ntype Ok2 = (() -> CArray N65536 (CArray N2048 Int), Int)\ndef main(): Void = ()\n", True, ""),
        ("arr_field_gb", "data Both { f0: Wrap (() -> Int), f1: Wrap (() -> CArray N65536 (CArray N2049 Int)) }\ndata Wrap a { val: a }\ndef main(): Void = ()\n", False, "1 GiB"),
        ("arr_field_bg", "data Both { f0: Wrap (() -> CArray N65536 (CArray N2049 Int)), f1: Wrap (() -> Int) }\ndata Wrap a { val: a }\ndef main(): Void = ()\n", False, "1 GiB"),
        ("arr_param_gb", "data Wrap a { val: a }\ndef f(a: Wrap (Int -> Int), b: Wrap (CArray N65536 (CArray N2049 Int) -> Int)): Int = 0\ndef main(): Void = ()\n", False, "1 GiB"),
        ("arr_param_bg", "data Wrap a { val: a }\ndef f(b: Wrap (CArray N65536 (CArray N2049 Int) -> Int), a: Wrap (Int -> Int)): Int = 0\ndef main(): Void = ()\n", False, "1 GiB"),
    ]
    for label, src, ok, sub in arr_cases:
        for jobs in (1, 4):
            assert_3modes(sidra, z3_bin, f"{label}_j{jobs}", src, ok, sub, jobs=jobs)
            cases += 1

    # Wide tuple diagnostic short-circuit (R2 P2): 4096-element tuple must emit bounded error with at most 1 ellipsis
    with tempfile.TemporaryDirectory(prefix="sidra_layout_wide_") as td:
        wf = Path(td) / "wide4608.sdr"
        wf.write_text(f"type W = ({', '.join(['Int'] * 4608)})\ndef main(): Void = ()\n", encoding="utf-8")
        rw = run_cmd([sidra, "check", "--freestanding", "--no-project", "--no-cache", str(wf)], timeout=15)
        outw = rw.stdout + rw.stderr
        assert rw.returncode != 0 and "exceeded concrete type size limit" in outw, outw
        assert len(outw.encode("utf-8")) < 1024 and outw.count("...") == 1, f"wide tuple diag not truncated: len={len(outw)} ellipses={outw.count('...')}\n{outw}"
    cases += 1

    # Finite non-recursive deep nesting (R3 P1): Box^65 / Box^128 order independence for CArray, Simd, and swapped fields
    box_hdr = "data Box a { val: a }\ntype B8 a = Box (Box (Box (Box (Box (Box (Box (Box a)))))))\n"
    b65_ca = "B8 (B8 (B8 (B8 (B8 (B8 (B8 (B8 (Box (CArray N1 Int)))))))))"
    b65_simd = "B8 (B8 (B8 (B8 (B8 (B8 (B8 (B8 (Box (Simd L4 Int)))))))))"
    b128_ca = "B8 (B8 (B8 (B8 (B8 (B8 (B8 (B8 (B8 (B8 (B8 (B8 (B8 (B8 (B8 (B8 (CArray N1 Int))))))))))))))))"
    b65_bad = "B8 (B8 (B8 (B8 (B8 (B8 (B8 (B8 (Box (CArray N0 Int)))))))))"
    finite_nest_cases = [
        ("box65_ca_short_first", f"{box_hdr}type One = Box (CArray N1 Int)\ntype Many = {b65_ca}\ndef main(): Void = ()\n", True, ""),
        ("box65_ca_long_first", f"{box_hdr}type Many = {b65_ca}\ntype One = Box (CArray N1 Int)\ndef main(): Void = ()\n", True, ""),
        ("box65_ca_only", f"{box_hdr}type Many = {b65_ca}\ndef main(): Void = ()\n", True, ""),
        ("box128_ca_only", f"{box_hdr}type Many = {b128_ca}\ndef main(): Void = ()\n", True, ""),
        ("box65_pair_ca_fwd", f"{box_hdr}data Pair {{ a: Box (CArray N1 Int), b: {b65_ca} }}\ndef main(): Void = ()\n", True, ""),
        ("box65_pair_ca_rev", f"{box_hdr}data Pair {{ a: {b65_ca}, b: Box (CArray N1 Int) }}\ndef main(): Void = ()\n", True, ""),
        ("box65_simd_short_first", f"{box_hdr}type One = Box (Simd L4 Int)\ntype Many = {b65_simd}\ndef main(): Void = ()\n", True, ""),
        ("box65_simd_long_first", f"{box_hdr}type Many = {b65_simd}\ntype One = Box (Simd L4 Int)\ndef main(): Void = ()\n", True, ""),
        ("box65_pair_simd_fwd", f"{box_hdr}data Pair {{ a: Box (Simd L4 Int), b: {b65_simd} }}\ndef main(): Void = ()\n", True, ""),
        ("box65_pair_simd_rev", f"{box_hdr}data Pair {{ a: {b65_simd}, b: Box (Simd L4 Int) }}\ndef main(): Void = ()\n", True, ""),
        ("box65_bad_short_first", f"{box_hdr}type One = Box (CArray N1 Int)\ntype Many = {b65_bad}\ndef main(): Void = ()\n", False, "Invalid CArray length marker"),
        ("box65_bad_long_first", f"{box_hdr}type Many = {b65_bad}\ntype One = Box (CArray N1 Int)\ndef main(): Void = ()\n", False, "Invalid CArray length marker"),
    ]
    for label, src, ok, sub in finite_nest_cases:
        for jobs in (1, 4):
            assert_3modes(sidra, z3_bin, f"{label}_j{jobs}", src, ok, sub, jobs=jobs)
            cases += 1

    # Finite higher-kinded deep nesting (R4 P1): Apply^65 / Apply^128 / LiftApply^65 order independence + impredicative HKT growth guard
    app_hdr = "data Apply f a { value: f a }\ntype A8 f = Apply (Apply (Apply (Apply (Apply (Apply (Apply (Apply f)))))))\n"
    a64_opt = "A8 (A8 (A8 (A8 (A8 (A8 (A8 (A8 Option)))))))"
    a65_ca = f"Apply ({a64_opt}) (CArray N1 Int)"
    a128_opt = f"A8 (A8 (A8 (A8 (A8 (A8 (A8 (A8 ({a64_opt}))))))))"
    a128_ca = f"Apply ({a128_opt}) (CArray N1 Int)"
    a65_simd = f"Apply ({a64_opt}) (Simd L4 Int)"
    a65_plain = f"Apply ({a64_opt}) Int"
    a128_plain = f"Apply ({a128_opt}) Int"
    a65_bad = f"Apply ({a64_opt}) (CArray N0 Int)"
    lift_hdr = "data LiftApply f a { value: f (Option a) }\ntype L8 f = LiftApply (LiftApply (LiftApply (LiftApply (LiftApply (LiftApply (LiftApply (LiftApply f)))))))\n"
    l65_ca = "LiftApply (L8 (L8 (L8 (L8 (L8 (L8 (L8 (L8 Option)))))))) (CArray N1 Int)"
    hkt_nest_cases = [
        ("apply65_ca_short_first", f"{app_hdr}type One = Apply Option (CArray N1 Int)\ntype Many = {a65_ca}\ndef main(): Void = ()\n", True, ""),
        ("apply65_ca_long_first", f"{app_hdr}type Many = {a65_ca}\ntype One = Apply Option (CArray N1 Int)\ndef main(): Void = ()\n", True, ""),
        ("apply65_ca_only", f"{app_hdr}type Many = {a65_ca}\ndef main(): Void = ()\n", True, ""),
        ("apply128_ca_short_first", f"{app_hdr}type Short = Apply ({a64_opt}) (CArray N1 Int)\ntype Many = {a128_ca}\ndef main(): Void = ()\n", True, ""),
        ("apply128_ca_long_first", f"{app_hdr}type Many = {a128_ca}\ntype Short = Apply ({a64_opt}) (CArray N1 Int)\ndef main(): Void = ()\n", True, ""),
        ("apply128_ca_only", f"{app_hdr}type Many = {a128_ca}\ndef main(): Void = ()\n", True, ""),
        ("apply65_simd_fields_fwd", f"{app_hdr}data Pair {{ a: Apply Option (Simd L4 Int), b: {a65_simd} }}\ndef main(): Void = ()\n", True, ""),
        ("apply65_simd_fields_rev", f"{app_hdr}data Pair {{ a: {a65_simd}, b: Apply Option (Simd L4 Int) }}\ndef main(): Void = ()\n", True, ""),
        ("apply65_plain_only", f"{app_hdr}type Many = {a65_plain}\ndef main(): Void = ()\n", True, ""),
        ("apply128_plain_only", f"{app_hdr}type Many = {a128_plain}\ndef main(): Void = ()\n", True, ""),
        ("apply65_bad_short_first", f"{app_hdr}type One = Apply Option (CArray N1 Int)\ntype Many = {a65_bad}\ndef main(): Void = ()\n", False, "Invalid CArray length marker"),
        ("apply65_bad_long_first", f"{app_hdr}type Many = {a65_bad}\ntype One = Apply Option (CArray N1 Int)\ndef main(): Void = ()\n", False, "Invalid CArray length marker"),
        ("lift65_ca_short_first", f"{lift_hdr}type One = LiftApply Option (CArray N1 Int)\ntype Many = {l65_ca}\ndef main(): Void = ()\n", True, ""),
        ("lift65_ca_long_first", f"{lift_hdr}type Many = {l65_ca}\ntype One = LiftApply Option (CArray N1 Int)\ndef main(): Void = ()\n", True, ""),
        ("hkt_grow_via_apply_bad", f"{app_hdr}data GrowApply a {{ Next(Apply GrowApply (Option a)), Leaf(CArray N1 Int) }}\ndef useIt(x: GrowApply Int): Int = 0\ndef main(): Void = ()\n", False, "exceeded concrete expansion limit"),
    ]
    for label, src, ok, sub in hkt_nest_cases:
        for jobs in (1, 4):
            assert_3modes(sidra, z3_bin, f"{label}_j{jobs}", src, ok, sub, jobs=jobs)
            cases += 1

    # 3. Exact Core ADT representation & 1 GiB boundaries across all target element classes
    boundaries = [
        ("option_int", "", "Option Int", 1024, 1025),
        ("option_ptr", "", "Option Ptr", 2048, 2049),
        ("flag_enum", "data Flag { Red, Blue }\n", "Flag", 16384, 16385),
        ("rec_node", "data Node { x: Int, y: Int, next: Cell (Option Node) }\n", "Node", 2048, 2049),
        ("uint16", "", "UInt16", 8192, 8193),
        ("int", "", "Int", 2048, 2049),
        ("tuple_2int", "", "(Int, Int)", 1024, 1025),
        ("simd_l4_int", "", "Simd L4 Int", 512, 513),
    ]
    for label, decl, elem_ty, ok_n, bad_n in boundaries:
        assert_3modes(sidra, z3_bin, f"bound_{label}_ok", f"{decl}def useIt(x: CArray N65536 (CArray N{ok_n} ({elem_ty}))): Int = 0\ndef main(): Void = ()\n", True)
        assert_3modes(sidra, z3_bin, f"bound_{label}_ovf", f"{decl}def useIt(x: CArray N65536 (CArray N{bad_n} ({elem_ty}))): Int = 0\ndef main(): Void = ()\n", False, "1 GiB")
        cases += 2

    # Unboxed 64B chain (S5) vs Boxed 128B->8B (S6)
    s_lines = ["data S0 { v: UInt16 }"] + [f"data S{i} {{ l: S{i-1}, r: S{i-1} }}" for i in range(1, 6)]
    assert_3modes(sidra, z3_bin, "s5_64b_ok", "\n".join(s_lines) + "\ndef useIt(x: CArray N65536 (CArray N256 S5)): Int = 0\ndef main(): Void = ()\n", True)
    assert_3modes(sidra, z3_bin, "s5_64b_ovf", "\n".join(s_lines) + "\ndef useIt(x: CArray N65536 (CArray N257 S5)): Int = 0\ndef main(): Void = ()\n", False, "1 GiB")
    s6_lines = s_lines + ["data S6 { l: S5, r: S5 }"]
    assert_3modes(sidra, z3_bin, "s6_boxed_ok", "\n".join(s6_lines) + "\ndef useIt(x: CArray N65536 (CArray N2048 S6)): Int = 0\ndef main(): Void = ()\n", True)
    assert_3modes(sidra, z3_bin, "s6_boxed_ovf", "\n".join(s6_lines) + "\ndef useIt(x: CArray N65536 (CArray N2049 S6)): Int = 0\ndef main(): Void = ()\n", False, "1 GiB")
    cases += 4

    # Boxed sum (768 MiB per variant -> ok), single-ctor 1 GiB (OneBlock -> ok),
    # tagged 1 GiB sum (OptBlock -> 1 GiB + 8B -> ovf), and single-ctor 1.5 GiB (PairBig -> ovf)
    assert_3modes(
        sidra, z3_bin, "oneblock_1gib_ok",
        "type Block = CArray N16384 (CArray N8192 Int)\ndata OneBlock { OneBlock(Block) }\ndef useIt(x: OneBlock): Int = 0\ndef main(): Void = ()\n",
        True,
    )
    assert_3modes(
        sidra, z3_bin, "optblock_1gib_tag_ovf",
        "type Block = CArray N16384 (CArray N8192 Int)\ndata OptBlock { Empty, Full(Block) }\ndef useIt(x: OptBlock): Int = 0\ndef main(): Void = ()\n",
        False, "1 GiB",
    )
    cases += 2
    for ord_label, sum_decl, pair_decl in [
        ("ord1", "data SumBig { A(CArray N65536 (CArray N1500 Int)), B(CArray N65536 (CArray N1500 Int)) }", "data PairBig { a: CArray N65536 (CArray N1500 Int), b: CArray N65536 (CArray N1500 Int) }"),
        ("ord2", "data SumBig { B(CArray N65536 (CArray N1500 Int)), A(CArray N65536 (CArray N1500 Int)) }", "data PairBig { b: CArray N65536 (CArray N1500 Int), a: CArray N65536 (CArray N1500 Int) }"),
    ]:
        assert_3modes(sidra, z3_bin, f"sumbig_{ord_label}", f"{sum_decl}\ndef useIt(x: SumBig): Int = 0\ndef main(): Void = ()\n", True)
        assert_3modes(sidra, z3_bin, f"pairbig_{ord_label}", f"{pair_decl}\ndef useIt(x: PairBig): Int = 0\ndef main(): Void = ()\n", False, "1 GiB")
        cases += 2

    # Tuple diamond & unused type alias 1 GiB boundary
    assert_3modes(sidra, z3_bin, "tuple_1gib_ok", "type T0 = CArray N65536 (CArray N128 Int)\ntype T1 = (T0, T0)\ntype T2 = (T1, T1)\ntype T3 = (T2, T2)\ntype T4 = (T3, T3)\ndef useIt(x: T4): Int = 0\ndef main(): Void = ()\n", True)
    assert_3modes(sidra, z3_bin, "tuple_2gib_ovf", "type T0 = CArray N65536 (CArray N128 Int)\ntype T1 = (T0, T0)\ntype T2 = (T1, T1)\ntype T3 = (T2, T2)\ntype T4 = (T3, T3)\ntype T5 = (T4, T4)\ndef useIt(x: T5): Int = 0\ndef main(): Void = ()\n", False, "1 GiB")
    assert_3modes(sidra, z3_bin, "alias_ovf", "type BigArr = CArray N65536 (CArray N2049 Int)\ndef main(): Void = ()\n", False, "1 GiB")
    cases += 3

    # 4. Declaration & field order independence: 64 & 65 sibling Pack fields with Starter none/before/after & reversed fields
    for count in (64, 65):
        fields_fwd = ", ".join(f"f{i}: Pack N{i+1}" for i in range(count))
        fields_rev = ", ".join(f"f{i}: Pack N{i+1}" for i in reversed(range(count)))
        base = "data Pack n { v: CArray n Int }\n"
        starter = "data Starter { a: Pack N1 }\n"
        for ord_name, body in [
            ("none", base + f"data Wide {{ {fields_fwd} }}\n"),
            ("before", base + starter + f"data Wide {{ {fields_fwd} }}\n"),
            ("after", base + f"data Wide {{ {fields_fwd} }}\n" + starter),
            ("rev_fields", base + f"data Wide {{ {fields_rev} }}\n"),
        ]:
            assert_3modes(sidra, z3_bin, f"wide_{count}_{ord_name}", body + "def main(): Void = ()\n", True)
            cases += 1

    # 5. Higher-kinded non-regular ADTs (Ribbon + Apply + Flip) & argument-rotating Shift / mutual ShiftA<->ShiftB
    hkt_cases = [
        ("ribbon_option", "data Ribbon f a { End(f a), Next(Ribbon f (Option a)) }\ndef useIt(x: Ribbon Option Int): Int = 0\ndef main(): Void = ()\n", True, ""),
        ("ribbon_apply_option", "data Apply f a { value: f a }\ndata Ribbon h a { End(h Option a), Next(Ribbon h (Option a)) }\ndef useIt(x: Ribbon Apply Int): Int = 0\ndef main(): Void = ()\n", True, ""),
        ("ribbon_apply_opt_partial", "data Apply f a { value: f a }\ndata Ribbon f a { End(f a), Next(Ribbon f (Option a)) }\ndef useIt(x: Ribbon (Apply Option) Int): Int = 0\ndef main(): Void = ()\n", True, ""),
        ("ribbon_apply_pack_bad", "data Pack n { v: CArray n Int }\ndata Apply f a { value: f a }\ndata Ribbon h a { End(h Pack a), Next(Ribbon h (Option a)) }\ndef useIt(x: Ribbon Apply Int): Int = 0\ndef main(): Void = ()\n", False, "Invalid CArray length marker"),
        ("ribbon_packconst_bad", "data PackConst a { v: CArray N4 Int }\ndata Ribbon f a { End(f a), Next(Ribbon f (Option a)) }\ndef useIt(x: Ribbon PackConst Int): Int = 0\ndef main(): Void = ()\n", False, "exceeded concrete expansion limit"),
        ("flip_either_ok", "data Either a b { Left(a), Right(b) }\ndata Flip f a b { v: f b a }\ndata Ribbon h a { End(h a), Next(Ribbon h (Option a)) }\ndef useIt(x: Ribbon (Flip Either Int) Int): Int = 0\ndef main(): Void = ()\n", True, ""),
        ("flip_pack2_bad", "data Pack2 a n { v: CArray n a }\ndata Flip f a b { v: f b a }\ndata Ribbon h a { End(h a), Next(Ribbon h (Option a)) }\ndef useIt(x: Ribbon (Flip Pack2 Int) Int): Int = 0\ndef main(): Void = ()\n", False, "Invalid CArray length marker"),
        ("flip_carray_bad", "data Flip f a b { v: f b a }\ndata Ribbon h a { End(h a), Next(Ribbon h (Option a)) }\ndef useIt(x: Ribbon (Flip CArray Int) Int): Int = 0\ndef main(): Void = ()\n", False, "Invalid CArray length marker"),
        ("shift_bad", "data Shift a b { End(CArray a Int), Step(Shift b a) }\ndef useIt(x: Shift N4 Int): Int = 0\ndef main(): Void = ()\n", False, "Invalid CArray length marker"),
        ("shift_ok", "data Shift a b { End(CArray a Int), Step(Shift b a) }\ndef useIt(x: Shift N4 N4): Int = 0\ndef main(): Void = ()\n", True, ""),
        ("mutual_shift_bad", "data ShiftA a b { Ea(CArray a Int), Sa(ShiftB b a) }\ndata ShiftB a b { Eb(CArray a Int), Sb(ShiftA b a) }\ndef useIt(x: ShiftA N4 Int): Int = 0\ndef main(): Void = ()\n", False, "Invalid CArray length marker"),
        ("mutual_shift_ok", "data ShiftA a b { Ea(CArray a Int), Sa(ShiftB b a) }\ndata ShiftB a b { Eb(CArray a Int), Sb(ShiftA b a) }\ndef useIt(x: ShiftA N4 N4): Int = 0\ndef main(): Void = ()\n", True, ""),
        ("adt_bad_simd", "data BadSimd a { v: Simd a Int }\ndef useIt(x: BadSimd Int): Int = 0\ndef main(): Void = ()\n", False, "Invalid SIMD vector type"),
    ]
    for label, src, ok, sub in hkt_cases:
        assert_3modes(sidra, z3_bin, label, src, ok, sub)
        cases += 1

    # 6. Partial Simd marker validation & user-defined shadowing (normal mode)
    assert_3modes(sidra, z3_bin, "simd_partial_bad_lane", "def f(x: Simd Int a): Int = 0\ndef main(): Void = ()\n", False, "Invalid SIMD vector type", freestanding=False)
    assert_3modes(sidra, z3_bin, "simd_partial_bad_elem", "def f(x: Simd n Bool): Int = 0\ndef main(): Void = ()\n", False, "Invalid SIMD vector type", freestanding=False)
    assert_3modes(sidra, z3_bin, "simd_partial_bad_comp", "def f(x: Simd (Option a) Int): Int = 0\ndef main(): Void = ()\n", False, "Invalid SIMD vector type", freestanding=False)
    assert_3modes(sidra, z3_bin, "shadow_carray_uint16_simd", "data CArray n { val: n }\ndata UInt16 { v: Int }\ndata Simd a b { x: a, y: b }\ndef useIt(a: CArray Int, b: UInt16, c: Simd Bool String): Int = 0\ndef main(): Void = ()\n", True, freestanding=False)
    cases += 4

    # 7. Concurrency consistency (SIDRA_JOBS=1 vs 4) & cross-module .sdri cache consistency
    for jobs in (1, 4):
        assert_3modes(
            sidra, z3_bin, f"jobs_{jobs}_ribbon_apply",
            "data Apply f a { value: f a }\ndata Ribbon h a { End(h Option a), Next(Ribbon h (Option a)) }\ndef useIt(x: Ribbon Apply Int): Int = 0\ndef main(): Void = ()\n",
            True, jobs=jobs,
        )
        assert_3modes(
            sidra, z3_bin, f"jobs_{jobs}_option_ovf",
            "def useIt(x: CArray N65536 (CArray N1025 (Option Int))): Int = 0\ndef main(): Void = ()\n",
            False, "1 GiB", jobs=jobs,
        )
        cases += 2

    test_freestanding_multimod_repeat(sidra, z3_bin)
    test_normal_mode_simd_sdri_cache(sidra)
    test_direct_layout_api_invariants(sidra, repo_root)
    cases += 5

    # 8. Verified kernel in `src/core/layout.sdr`
    if z3_bin is not None:
        r_lk = run_cmd([sidra, "verify", "--json", "--solver", z3_bin, "--src-root", str(repo_root), str(repo_root / "src" / "core" / "layout.sdr")])
        assert r_lk.returncode == 0, f"core/layout.sdr verify failed:\n{r_lk.stdout}\n{r_lk.stderr}"
        lk_json = json.loads(r_lk.stdout)
        assert lk_json["ok"] is True and lk_json["failed"] == 0 and lk_json["unknown"] == 0 and lk_json["proved"] >= 1, lk_json
        cases += 1

    print(f"test_freestanding_layout_ssot: {cases} test groups passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

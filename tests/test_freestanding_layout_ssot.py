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


def test_cross_module_cache(sidra: str, z3_bin: str | None) -> None:
    """Verify cold vs warm `.sdri` cache consistency across multi-module freestanding projects."""
    for label, inner_n, expect_ok in [("ok_1024", 1024, True), ("ovf_1025", 1025, False)]:
        with tempfile.TemporaryDirectory(prefix=f"sidra_layout_cache_{label}_") as td:
            root = Path(td)
            (root / "sidra.toml").write_text('[package]\nname = "fs_cache_test"\nversion = "0.1.0"\n', encoding="utf-8")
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
            for run_idx in range(2):  # run 0 = cold cache, run 1 = warm cache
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
                        assert r.returncode == 0, f"[cache-{label}-run{run_idx}] {mname} expected OK:\n{out}"
                    else:
                        assert r.returncode != 0 and "1 GiB" in out, f"[cache-{label}-run{run_idx}] {mname} expected 1 GiB err:\n{out}"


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

    # 2. DAG sharing linearity (28-layer Simd diamond, 24-layer CArray diamond, 128-layer Box chain)
    d_lines = ["data D0 a { v: Simd L4 a }"] + [f"data D{i} a {{ l: D{i-1} a, r: D{i-1} a }}" for i in range(1, 29)]
    assert_3modes(sidra, z3_bin, "diamond_d28", "\n".join(d_lines) + "\ndef useIt(x: D28 Int): Int = 0\ndef main(): Void = ()\n", True)
    a_lines = ["data A0 { v: CArray N4 Int }"] + [f"data A{i} {{ l: A{i-1}, r: A{i-1} }}" for i in range(1, 25)]
    assert_3modes(sidra, z3_bin, "diamond_a24", "\n".join(a_lines) + "\ndef useIt(x: A24): Int = 0\ndef main(): Void = ()\n", True)
    ty128 = "Box (" * 128 + "a" + ")" * 128
    assert_3modes(sidra, z3_bin, "box128", f"data Box a {{ v: a }}\ndata Wrap a {{ v: {ty128} }}\ndef useIt(x: Wrap Int): Int = 0\ndef main(): Void = ()\n", True)
    cases += 3

    # 3. Exact Core ADT representation & 1 GiB boundaries across all target element classes
    boundaries = [
        ("option_int", "", "Option Int", 1024, 1025),
        ("option_ptr", "", "Option Ptr", 2048, 2049),
        ("flag_enum", "data Flag { Red, Blue }\n", "Flag", 4096, 4097),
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

    test_cross_module_cache(sidra, z3_bin)
    cases += 2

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

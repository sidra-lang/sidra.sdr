#!/usr/bin/env python3
"""End-to-end & adversarial test suite for Sidra contracts (M1) and SMT static verifier (M2)."""

from __future__ import annotations

import json
import os
import shlex
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def run(cmd: list[str], env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, capture_output=True, text=True, env=env)


def fn_ir_block(ir_text: str, fn_name: str) -> str:
    marker = f"@{fn_name}("
    pos = 0
    start = -1
    while True:
        idx = ir_text.find(marker, pos)
        if idx == -1:
            break
        line_start = ir_text.rfind("\n", 0, idx) + 1
        if ir_text[line_start:idx].startswith("define "):
            start = line_start
            break
        pos = idx + 1
    assert start != -1, f"definition of @{fn_name} not found in IR"
    end = ir_text.find("\n}", start)
    assert end != -1, f"end of @{fn_name} not found in IR"
    return ir_text[start:end + 2]


import concurrent.futures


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
            "concept Sneaky a { sneak: a -> Bool }\n"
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
            "concept Pos a { pos: a -> Int }\n"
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

        # sidra fmt preserves 4-space contract indent & `ensures r ->` idempotently
        fmt_src = tmp / "fmt_contracts.sdr"
        fmt_src.write_text(
            "pub def clampNonNeg(x: Int): Int\n"
            "    requires x > -100\n"
            "    ensures r -> r >= 0\n"
            "= if (x < 0) 0 else x\n",
            encoding="utf-8",
            newline="\n",
        )
        r_fmt = run([sidra, "fmt", "--stdout", str(fmt_src)])
        assert r_fmt.returncode == 0, f"fmt failed: {r_fmt.stderr}"
        assert "    requires x > -100\n    ensures r -> r >= 0\n" in r_fmt.stdout, f"fmt mangled contracts:\n{r_fmt.stdout}"
        r_fmt_chk = run([sidra, "fmt", "--check", str(fmt_src)])
        assert r_fmt_chk.returncode == 0, f"fmt not idempotent on contracts:\n{r_fmt.stdout}"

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
                "concept Bad a { bad: a -> Int }\n"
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
            "pub instance SafeDiv Int {\n"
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
        assert r_fmt1.returncode == 0 and "        invariant cellGet(i) >= 0" in r_fmt1.stdout, f"A6 fmt indent wrong:\n{r_fmt1.stdout}\n{r_fmt1.stderr}"
        a6_fmt2 = tmp / "a6_fmt2.sdr"
        a6_fmt2.write_text(r_fmt1.stdout, encoding="utf-8", newline="\n")
        r_fmt2 = run([sidra, "fmt", "--stdout", str(a6_fmt2)])
        assert r_fmt2.returncode == 0 and r_fmt2.stdout == r_fmt1.stdout, f"A6 fmt not idempotent:\n{r_fmt1.stdout}\n---\n{r_fmt2.stdout}"
        print("PASS [smt_verify_a1_a6_polish]: A1 runtime 3-path, A5 duplicate decreases, A6 loc_count/doc/fmt verified")


def _run_d1(sidra: str, sidra_abs: str, runtime: str, runtime_abs: str, repo_root: Path, z3_bin: str) -> None:
    with tempfile.TemporaryDirectory(prefix="sidra_verify_sec_") as td:
        tmp = Path(td)
        # D1: Production verified kernels in-place inside host compiler modules + `--fn` filter
        # ------------------------------------------------------------------
        host_kernel_specs = [
            (
                repo_root / "src" / "diag.sdr",
                ["clampOffset", "clampSpanEnd", "hexDigitUpperByte", "hexNibbleVal"],
            ),
            (
                repo_root / "src" / "codegen.sdr",
                ["alignUp8", "alignUp16", "bitmapWordIdx", "bitmapBitMask"],
            ),
            (
                repo_root / "src" / "codegen" / "wasmgc.sdr",
                [
                    "uleb32Next", "uleb32Byte", "uleb32Len",
                    "sleb32Done", "sleb32Next", "sleb32Byte", "sleb32Len",
                    "sleb64Done", "sleb64Next", "sleb64Byte", "sleb64Len",
                ],
            ),
            (
                repo_root / "src" / "core.sdr",
                [
                    "coFreshNextId", "coFreshBatchEnd", "coFlatTotalArity",
                    "coSpecSlotStepArity", "coAnfInFloatPrefix", "coPatSeqStatus", "coInlineBudgetAllows",
                ],
            ),
        ]
        total_vk_proved = 0
        for host_path, fn_names in host_kernel_specs:
            fn_args: list[str] = []
            for fn_nm in fn_names:
                fn_args.extend(["--fn", fn_nm])
            r_vk = run([sidra, "verify", "--json", "--solver", z3_bin, "--src-root", str(repo_root), *fn_args, str(host_path)])
            assert r_vk.returncode == 0, f"D1 {host_path.name} verify failed:\n{r_vk.stdout}\n{r_vk.stderr}"
            vk_json = json.loads(r_vk.stdout)
            assert vk_json["ok"] is True and vk_json["failed"] == 0 and vk_json["unknown"] == 0 and vk_json["proved"] >= len(fn_names), (
                f"D1 unexpected {host_path.name} summary: {vk_json}"
            )
            total_vk_proved += vk_json["proved"]
        assert total_vk_proved >= 40, f"D1 expected >= 40 proved kernel obligations across host modules, got {total_vk_proved}"
        r_vk_sub = run([
            sidra, "verify", "--json", "--solver", z3_bin, "--src-root", str(repo_root),
            "--fn", "clampOffset", str(repo_root / "src" / "diag.sdr"),
        ])
        assert r_vk_sub.returncode == 0
        vk_sub_json = json.loads(r_vk_sub.stdout)
        assert vk_sub_json["ok"] is True and vk_sub_json["functions"] == 1 and vk_sub_json["proved"] >= 1
        r_vk_miss = run([
            sidra, "verify", "--json", "--solver", z3_bin, "--src-root", str(repo_root),
            "--fn", "definitely_not_a_real_fn_xyz", str(repo_root / "src" / "diag.sdr"),
        ])
        assert r_vk_miss.returncode != 0, f"D1 --fn nonexistent should fail, got 0:\n{r_vk_miss.stdout}"
        print(f"PASS [d1_verified_kernels]: {total_vk_proved} obligations proved in-place across 4 compiler host modules, --fn filter verified")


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
        assert "@plusOne(" in d4b_caller_blk, (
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
            "concept Exotic a { exoticVal: a -> Int }\n"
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

        # Unmodeled Float return MUST report `unknown` without a fabricated counterexample, and failed counterexamples hide `.tmp*`/`.iff_*`
        e4_unmod = tmp / "e4_unmod_no_fake_ce.sdr"
        e4_unmod.write_text(
            "def halfFloat(x: Float): Float\n"
            "    ensures r -> r == x\n"
            "= x\n"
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

        # Adversarial `--verified-opt`: unproved trapping/diverging helper MUST NOT unlock `@llvm.assume` in caller
        e5_vopt_adv = tmp / "e5_vopt_unproved_helper.sdr"
        e5_vopt_adv.write_text(
            "def unprovedPure(x: Int): Int = 100 / x\n"
            "def victimCaller(): Int = {\n"
            "    let v = unprovedPure(0);\n"
            "    assert(v == unprovedPure(0));\n"
            "    v\n"
            "}\n"
            "def main(): Void = { let _ = victimCaller(); () }\n",
            encoding="utf-8",
            newline="\n",
        )
        e5_vopt_ll = tmp / "e5_vopt.ll"
        r_e5_ir = run([sidra, "--verified-opt", "--solver", z3_bin, "-e", "-o", str(e5_vopt_ll), str(e5_vopt_adv)])
        assert r_e5_ir.returncode == 0
        e5_vic_blk = fn_ir_block(e5_vopt_ll.read_text(encoding="utf-8"), "victimCaller")
        assert "call void @llvm.assume" not in e5_vic_blk, f"E5 unproved pure helper leaked @llvm.assume!\n{e5_vic_blk}"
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
        r_e8 = run([sidra, "verify", "--json", "--solver", z3_bin, str(e8_intr)])
        assert r_e8.returncode == 0, f"E8 intrinsics & stdlib contracts verify failed:\n{r_e8.stdout}\n{r_e8.stderr}"
        assert json.loads(r_e8.stdout)["ok"] is True

        # Unguarded `strByteAt(s, 0)` without `strLen(s) > 0` MUST fail bounds check
        e8_oob = tmp / "e8_str_oob.sdr"
        e8_oob.write_text("def badFirst(s: String): Int = strByteAt(s, 0)\ndef main() = ()\n", encoding="utf-8")
        assert run([sidra, "verify", "--json", "--solver", z3_bin, str(e8_oob)]).returncode == 1

        # Verify `stdlib/std/char.sdr` and `stdlib/std/bits.sdr` directly!
        for std_rel in ["stdlib/std/char.sdr", "stdlib/std/bits.sdr"]:
            r_std = run([sidra, "verify", "--json", "--solver", z3_bin, str(repo_root / std_rel)])
            assert r_std.returncode == 0 and json.loads(r_std.stdout)["ok"] is True, (
                f"E8 stdlib `{std_rel}` verify failed:\n{r_std.stdout}\n{r_std.stderr}"
            )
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
            "concept Exotic a { rank: a -> Int }\n"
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
        # E19: Verifier aliasing precision + HKT/SIMD seeding + multi-module pkg + stdlib verified
        # ------------------------------------------------------------------
        e19_alias_pos = tmp / "e19_alias_pos.sdr"
        e19_alias_pos.write_text(
            "use std.list.listMap\n"
            "use std.bytes.{Bytes, bytesPushByte}\n"
            "use std.vec.{Vec, vecLen}\n"
            "\n"
            "verified def mapInc(xs: List Int): List Int = listMap(xs, (x: Int) -> x + 1)\n"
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
        r_e19_ap = run([sidra, "verify", "--json", "--solver", z3_bin, str(e19_alias_pos)])
        assert r_e19_ap.returncode == 0, f"E19 positive aliasing check failed:\n{r_e19_ap.stdout}\n{r_e19_ap.stderr}"
        j_e19_ap = json.loads(r_e19_ap.stdout)
        assert j_e19_ap["ok"] is True and j_e19_ap["failed"] == 0 and j_e19_ap["unknown"] == 0, f"E19 unexpected summary: {j_e19_ap}"

        # Soundness: homologous two-Cell container passed to callee whose ensures reads heap MUST reject with aliasing,
        # AND two distinct unknown Cell parameters passed to callee with ensures MUST reject with aliasing.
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
        r_e19_an1 = run([sidra, "verify", "--json", "--solver", z3_bin, str(e19_alias_neg1)])
        assert r_e19_an1.returncode == 1 and "aliasing" in r_e19_an1.stdout, (
            f"E19 intra-param homologous Cell aliasing soundness check must fail:\n{r_e19_an1.stdout}\n{r_e19_an1.stderr}"
        )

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
        r_e19_an2 = run([sidra, "verify", "--json", "--solver", z3_bin, str(e19_alias_neg2)])
        assert r_e19_an2.returncode == 1 and "aliasing" in r_e19_an2.stdout, (
            f"E19 cross-param unknown Cell container aliasing soundness check must fail:\n{r_e19_an2.stdout}\n{r_e19_an2.stderr}"
        )

        # P1-1a: Scalar-only `ensures` on unknown multi-Cell container MUST still emit `aliasing`!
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
        r_e19_p11a = run([sidra, "verify", "--json", "--solver", z3_bin, str(e19_p11a)])
        assert r_e19_p11a.returncode == 1 and "aliasing" in r_e19_p11a.stdout, (
            f"E19 P1-1a scalar ensures aliasing soundness check must fail:\n{r_e19_p11a.stdout}\n{r_e19_p11a.stderr}"
        )

        # P1-1b: Contract-less intra-param aliasing container in `--verified-opt` MUST NOT drop div-by-zero trap!
        e19_p11b = tmp / "e19_p11b_vopt_trap.sdr"
        e19_p11b.write_text(
            "use std.str.intToStr\n"
            "data PairCell { MkPair(Cell Int, Cell Int) }\n"
            "def hide(p: PairCell): PairCell = if (true) p else { let c = cellNew(0); MkPair(c, c) }\n"
            "def inner(p: PairCell): Int = match p {\n"
            "    MkPair(a, b) -> { cellSet(a, 1); cellSet(b, 2); 10 / (2 - cellGet(a)) }\n"
            "}\n"
            "def main(): Void = {\n"
            "    let c = cellNew(0);\n"
            "    let p = hide(MkPair(c, c));\n"
            "    printLn(intToStr(inner(p)))\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        e19_p11b_bin = tmp / ("e19_p11b.exe" if sys.platform == "win32" else "e19_p11b")
        r_e19_p11b_b = run([sidra, "--verified-opt", "--solver", z3_bin, "--runtime", runtime, "-O2", "-o", str(e19_p11b_bin), str(e19_p11b)])
        assert r_e19_p11b_b.returncode == 0, f"E19 P1-1b build failed:\n{r_e19_p11b_b.stdout}\n{r_e19_p11b_b.stderr}"
        r_e19_p11b_r = run([str(e19_p11b_bin)])
        assert r_e19_p11b_r.returncode != 0 and "division or remainder by zero" in (r_e19_p11b_r.stdout + r_e19_p11b_r.stderr), (
            f"E19 P1-1b must preserve safe runtime div_by_zero trap:\nrc={r_e19_p11b_r.returncode}\nout={r_e19_p11b_r.stdout}\nerr={r_e19_p11b_r.stderr}"
        )

        # P1-2: MutArray vs unknown ImmArray (cross-param & intra-param) MUST reject `aliasing`, while two ImmArray pass!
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
        r_e19_p12_c = run([sidra, "verify", "--fn", "badCross", "--json", "--solver", z3_bin, str(e19_p12)])
        assert r_e19_p12_c.returncode == 1 and "aliasing" in r_e19_p12_c.stdout, (
            f"E19 P1-2 cross MutArray+arrayFreeze(m) must fail aliasing:\n{r_e19_p12_c.stdout}\n{r_e19_p12_c.stderr}"
        )
        r_e19_p12_co = run([sidra, "verify", "--fn", "badCrossOpt", "--json", "--solver", z3_bin, str(e19_p12)])
        assert r_e19_p12_co.returncode == 1 and "aliasing" in r_e19_p12_co.stdout, (
            f"E19 P1-2 cross MutArray+unknown ImmArray must fail aliasing:\n{r_e19_p12_co.stdout}\n{r_e19_p12_co.stderr}"
        )
        r_e19_p12_i = run([sidra, "verify", "--fn", "badIntra", "--json", "--solver", z3_bin, str(e19_p12)])
        assert r_e19_p12_i.returncode == 1 and "aliasing" in r_e19_p12_i.stdout, (
            f"E19 P1-2 intra PairMutImm must fail aliasing:\n{r_e19_p12_i.stdout}\n{r_e19_p12_i.stderr}"
        )
        r_e19_p12_ok = run([sidra, "verify", "--fn", "okImmOnly", "--json", "--solver", z3_bin, str(e19_p12)])
        assert r_e19_p12_ok.returncode == 0 and json.loads(r_e19_p12_ok.stdout)["failed"] == 0, (
            f"E19 P1-2 two ImmArrays must pass cleanly:\n{r_e19_p12_ok.stdout}\n{r_e19_p12_ok.stderr}"
        )

        # P1-A: Array of Cell (MutArray (Cell Int) / ImmArray (Cell Int)) MUST detect repeatable Cell slots!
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
        r_e19_p1a_m = run([sidra, "verify", "--fn", "callMutCells", "--json", "--solver", z3_bin, str(e19_p1a)])
        assert r_e19_p1a_m.returncode == 1 and "aliasing" in r_e19_p1a_m.stdout, (
            f"E19 P1-A MutArray(Cell Int) must fail aliasing:\n{r_e19_p1a_m.stdout}\n{r_e19_p1a_m.stderr}"
        )
        r_e19_p1a_i = run([sidra, "verify", "--fn", "callImmCells", "--json", "--solver", z3_bin, str(e19_p1a)])
        assert r_e19_p1a_i.returncode == 1 and "aliasing" in r_e19_p1a_i.stdout, (
            f"E19 P1-A ImmArray(Cell Int) must fail aliasing:\n{r_e19_p1a_i.stdout}\n{r_e19_p1a_i.stderr}"
        )

        # P1-B: Known duplicate Cell inside single ADT / nested Cell((MkBox(c), MkBox(c))) MUST fail aliasing,
        # AND `--verified-opt` preserves div-by-zero trap, while known read-only MkPairImm(ro, ro) passes!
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
        r_e19_p1b_dp = run([sidra, "verify", "--fn", "badDirectPair", "--json", "--solver", z3_bin, str(e19_p1b)])
        assert r_e19_p1b_dp.returncode == 1 and "aliasing" in r_e19_p1b_dp.stdout, (
            f"E19 P1-B MkPair(c, c) must fail aliasing:\n{r_e19_p1b_dp.stdout}\n{r_e19_p1b_dp.stderr}"
        )
        r_e19_p1b_nc = run([sidra, "verify", "--fn", "badNestedCell", "--json", "--solver", z3_bin, str(e19_p1b)])
        assert r_e19_p1b_nc.returncode == 1 and "aliasing" in r_e19_p1b_nc.stdout, (
            f"E19 P1-B cellNew((MkBox(c), MkBox(c))) must fail aliasing:\n{r_e19_p1b_nc.stdout}\n{r_e19_p1b_nc.stderr}"
        )
        r_e19_p1b_imm = run([sidra, "verify", "--fn", "okDupImm", "--json", "--solver", z3_bin, str(e19_p1b)])
        assert r_e19_p1b_imm.returncode == 0 and json.loads(r_e19_p1b_imm.stdout)["failed"] == 0, (
            f"E19 P1-B MkPairImm(ro, ro) must pass cleanly:\n{r_e19_p1b_imm.stdout}\n{r_e19_p1b_imm.stderr}"
        )
        e19_p1b_vopt = tmp / "e19_p1b_vopt_dup.sdr"
        e19_p1b_vopt.write_text(
            "use std.str.intToStr\n"
            "data PairCell { MkPair(Cell Int, Cell Int) }\n"
            "def inner(p: PairCell): Int = match p {\n"
            "    MkPair(a, b) -> { cellSet(a, 1); cellSet(b, 2); 10 / (2 - cellGet(a)) }\n"
            "}\n"
            "def main(): Void = { let c = cellNew(0); printLn(intToStr(inner(MkPair(c, c)))) }\n",
            encoding="utf-8",
            newline="\n",
        )
        e19_p1b_vbin = tmp / ("e19_p1b_vopt.exe" if sys.platform == "win32" else "e19_p1b_vopt")
        r_p1b_vb = run([sidra, "--verified-opt", "--solver", z3_bin, "--runtime", runtime, "-O2", "-o", str(e19_p1b_vbin), str(e19_p1b_vopt)])
        assert r_p1b_vb.returncode == 0, f"E19 P1-B vopt build failed:\n{r_p1b_vb.stdout}\n{r_p1b_vb.stderr}"
        r_p1b_vr = run([str(e19_p1b_vbin)])
        assert r_p1b_vr.returncode != 0 and "division or remainder by zero" in (r_p1b_vr.stdout + r_p1b_vr.stderr), (
            f"E19 P1-B --verified-opt must preserve div_by_zero trap on MkPair(c, c): rc={r_p1b_vr.returncode}\n{r_p1b_vr.stderr}"
        )

        # P2-E: Constraint solver recursive binding of nested unbound seed vars (e.g. `instance Mark (Box a)`)
        e19_p2e = tmp / "e19_p2e_nested_seed.sdr"
        e19_p2e.write_text(
            "data Box a { MkBox(a) }\n"
            "concept Mark a { def markVal(x: a): Int }\n"
            "instance Mark (Box a) { def markVal(x) = 1 }\n"
            "verified def checkMark(x: t): Int = markVal(x)\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e19_p2e = run([sidra, "verify", "--json", "--solver", z3_bin, str(e19_p2e)])
        assert r_e19_p2e.returncode == 0, f"E19 P2-E nested seed failed:\n{r_e19_p2e.stdout}\n{r_e19_p2e.stderr}"
        j_e19_p2e = json.loads(r_e19_p2e.stdout)
        assert j_e19_p2e["ok"] is True and j_e19_p2e["unknown"] == 0, f"E19 P2-E expected ok=true, unknown=0: {j_e19_p2e}"

        # Task A.2: HKT (* -> *, e.g. Functor) & SIMD concept generic seeding
        e19_seed = tmp / "e19_poly_seed.sdr"
        e19_seed.write_text(
            "use std.control.{Functor, fmap}\n"
            "use std.simd.{SimdLane, lanes}\n"
            "\n"
            "verified def mapBump(fa: f Int): f Int = fmap(fa, (x: Int) -> x + 1)\n"
            "simdLaneCnt: forall n e. (SimdLane n e) => Simd n e -> Int\n"
            "verified def simdLaneCnt(v) = lanes(v)\n",
            encoding="utf-8",
            newline="\n",
        )
        r_e19_seed = run([sidra, "verify", "--json", "--solver", z3_bin, str(e19_seed)])
        assert r_e19_seed.returncode == 0, f"E19 HKT/SIMD generic seeding failed:\n{r_e19_seed.stdout}\n{r_e19_seed.stderr}"
        j_e19_seed = json.loads(r_e19_seed.stdout)
        assert j_e19_seed["ok"] is True and j_e19_seed["failed"] == 0 and j_e19_seed["unknown"] == 0, (
            f"E19 expected ok with 0 unknown on HKT/SIMD seeding: {j_e19_seed}"
        )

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
        r_e19_pkg = subprocess.run([sidra_abs, "verify", "--json", "--solver", z3_bin], cwd=e19_pkg, capture_output=True, text=True)
        assert r_e19_pkg.returncode == 0, f"E19 multi-module pkg verify failed:\n{r_e19_pkg.stdout}\n{r_e19_pkg.stderr}"
        j_e19_pkg = json.loads(r_e19_pkg.stdout)
        assert j_e19_pkg["ok"] is True and j_e19_pkg["functions"] >= 2, f"E19 unexpected pkg verify JSON: {j_e19_pkg}"
        r_e19_pkg_fn = subprocess.run([sidra_abs, "verify", "--all", "--fn", "badDiv", "--json", "--solver", z3_bin], cwd=e19_pkg, capture_output=True, text=True)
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
        r_dual_all = subprocess.run(
            [sidra_abs, "verify", "--all", "--dump-core", str(dual_dump), "--json", "--solver", z3_bin],
            cwd=e19_dual, capture_output=True, text=True,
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
        r_dual_fn = subprocess.run(
            [sidra_abs, "verify", "--all", "--fn", "libDiv", "--json", "--solver", z3_bin],
            cwd=e19_dual, capture_output=True, text=True,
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
        r_p2d_ver = subprocess.run([sidra_abs, "verify", "--solver", z3_bin], cwd=e19_p2d, capture_output=True, text=True)
        assert r_p2d_ver.returncode != 0, f"E19 P2-D `sidra verify` must fail on missing explicit entry:\n{r_p2d_ver.stdout}\n{r_p2d_ver.stderr}"

        # R2-P1-1: Direct/indirect recursive ADT through MutArray AND mutually recursive ADT TreeA <-> TreeB MUST flag aliasing!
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
        r_r2_p11_t = run([sidra, "verify", "--fn", "visitTree", "--json", "--solver", z3_bin, str(e19_r2_p11)])
        assert r_r2_p11_t.returncode == 1 and "aliasing" in r_r2_p11_t.stdout, (
            f"E19 R2-P1-1 Tree via MutArray Tree must fail aliasing:\n{r_r2_p11_t.stdout}\n{r_r2_p11_t.stderr}"
        )
        r_r2_p11_m = run([sidra, "verify", "--fn", "visitMutTree", "--json", "--solver", z3_bin, str(e19_r2_p11)])
        assert r_r2_p11_m.returncode == 1 and "aliasing" in r_r2_p11_m.stdout, (
            f"E19 R2-P1-1 mutual recursive TreeA/TreeB must fail aliasing:\n{r_r2_p11_m.stdout}\n{r_r2_p11_m.stderr}"
        )

        # R2-P1-2: Known constructor wrapping ImmArray (Cell Int) MUST trigger unknownOut -> aliasing, while SimpleBag(ImmArray Int) passes!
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
        r_r2_p12_b = run([sidra, "verify", "--fn", "constructed", "--json", "--solver", z3_bin, str(e19_r2_p12)])
        assert r_r2_p12_b.returncode == 1 and "aliasing" in r_r2_p12_b.stdout, (
            f"E19 R2-P1-2 boxed(Wrap(ImmArray (Cell Int))) must fail aliasing:\n{r_r2_p12_b.stdout}\n{r_r2_p12_b.stderr}"
        )
        r_r2_p12_x = run([sidra, "verify", "--fn", "cross", "--json", "--solver", z3_bin, str(e19_r2_p12)])
        assert r_r2_p12_x.returncode == 1 and "aliasing" in r_r2_p12_x.stdout, (
            f"E19 R2-P1-2 cross(Wrap(ImmArray (Cell Int)), Cell Int) must fail aliasing:\n{r_r2_p12_x.stdout}\n{r_r2_p12_x.stderr}"
        )
        r_r2_p12_s = run([sidra, "verify", "--fn", "scalarOnly", "--json", "--solver", z3_bin, str(e19_r2_p12)])
        assert r_r2_p12_s.returncode == 0 and json.loads(r_r2_p12_s.stdout)["failed"] == 0, (
            f"E19 R2-P1-2 scalarOnly(SimpleBag(ImmArray Int)) must pass cleanly:\n{r_r2_p12_s.stdout}\n{r_r2_p12_s.stderr}"
        )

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
                r_sr_all = subprocess.run(
                    [sidra_abs, "verify", "--src-root", sr_flag, "--all", "--dump-core", str(sr_dump), "--json", "--solver", z3_bin, entry_arg],
                    cwd=run_cwd, capture_output=True, text=True,
                )
                assert r_sr_all.returncode == 0, f"E19 R3 `{dir_name}/{label}` --all failed:\n{r_sr_all.stdout}\n{r_sr_all.stderr}"
                j_sr_all = json.loads(r_sr_all.stdout)
                assert j_sr_all["functions"] == 2 and j_sr_all["proved"] >= 2 and j_sr_all["failed"] == 0, (
                    f"E19 R3 `{dir_name}/{label}` expected 2 fns & >=2 proved: {j_sr_all}"
                )
                assert "nested.helper.square" in sr_dump.read_text(encoding="utf-8"), (
                    f"E19 R3 `{dir_name}/{label}` `--dump-core` missing nested.helper.square"
                )
                r_sr_fn = subprocess.run(
                    [sidra_abs, "verify", "--src-root", sr_flag, "--fn", "square", "--json", "--solver", z3_bin, entry_arg],
                    cwd=run_cwd, capture_output=True, text=True,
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
            r_dep = subprocess.run(
                [
                    sidra_abs, "verify", "--src-root", ".", "--pkg", f"dep={dep_path}",
                    "--all", "--dump-core", str(dep_dump), "--json", "--solver", z3_bin, "entry.sdr",
                ],
                cwd=ext_root / "pkg", capture_output=True, text=True,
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



def _run_d2(sidra: str, runtime: str, repo_root: Path) -> None:
    with tempfile.TemporaryDirectory(prefix="sidra_d2_") as td2:
        tmp2 = Path(td2)
        checked_bin = tmp2 / ("sidra_checked.exe" if sys.platform == "win32" else "sidra_checked")
        r_chk_build = run([
            sidra, "--contracts=check", "--src-root", str(repo_root),
            "--runtime", runtime, "-O2", "-o", str(checked_bin),
            str(repo_root / "src" / "sidra.sdr"),
        ])
        assert r_chk_build.returncode == 0, f"D2 sidra_checked build failed:\n{r_chk_build.stdout}\n{r_chk_build.stderr}"
        # Verify contracts are genuinely live (not erased) in sidra_checked
        bin_bytes = checked_bin.read_bytes()
        assert b"Contract error:" in bin_bytes, "D2 sidra_checked binary missing live 'Contract error:' strings!"
        # Self-check the entire compiler under live runtime contracts
        r_self = run([str(checked_bin), "check", "--src-root", str(repo_root), str(repo_root / "src" / "sidra.sdr")])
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
        r_nat = run([str(checked_bin), "-O2", "-e", "-o", str(tmp2 / "mini.ll"), str(mini)])
        assert r_nat.returncode == 0, f"D2 native codegen failed:\n{r_nat.stdout}\n{r_nat.stderr}"
        mini_ll_txt = (tmp2 / "mini.ll").read_text(encoding="utf-8")
        assert "foldLoop$spec$" in mini_ll_txt and "$flat$" in mini_ll_txt, (
            "D2 sidra_checked -O2 missing live $spec$ / $flat$ optimization!"
        )
        r_wgc = run([str(checked_bin), "-O2", "--target", "wasm-gc", "-o", str(tmp2 / "mini.wasm"), str(mini)])
        assert r_wgc.returncode == 0, f"D2 wasm-gc codegen failed:\n{r_wgc.stdout}\n{r_wgc.stderr}"
        r_js = run([str(checked_bin), "-O2", "--target", "js", "-o", str(tmp2 / "mini.mjs"), str(mini)])
        assert r_js.returncode == 0, f"D2 js codegen failed:\n{r_js.stdout}\n{r_js.stderr}"
        print("PASS [d2_sidra_checked]: live contracts embedded, self-check + native/wasm-gc/js codegen passed")


def _verify_one_stdlib(sidra: str, z3_bin: str, sf: Path) -> None:
    mod_key = f"{sf.parent.name}.{sf.stem}"
    r_sf = run([sidra, "verify", "--json", "--solver", z3_bin, mod_key])
    assert r_sf.returncode == 0, f"stdlib verify failed for {mod_key}:\n{r_sf.stdout}\n{r_sf.stderr}"
    j_sf = json.loads(r_sf.stdout)
    assert j_sf["ok"] is True and j_sf["failed"] == 0 and j_sf["unknown"] == 0, (
        f"stdlib module {mod_key} not clean under sidra verify: {j_sf}"
    )


def _run_shared_calls(sidra: str, z3_bin: str) -> None:
    with tempfile.TemporaryDirectory(prefix="sidra_shared_calls_") as td:
        f = Path(td) / "probe.sdr"
        defs = ["def f0(x: Int): Int = x + 1"]
        for i in range(1, 21):
            defs.append(f"def f{i}(x: Int): Int = f{i-1}(x) + f{i-1}(x)")

        def verify(body: str, solver: str = z3_bin) -> dict:
            f.write_text("\n".join(defs + [body]) + "\n", encoding="utf-8")
            r = subprocess.run([sidra, "verify", "--no-project", str(f), "--json", "--solver", solver],
                               capture_output=True, text=True, timeout=15)
            assert r.stdout.strip(), r.stderr
            return json.loads(r.stdout)

        empty = verify("verified def probe(x: Int): Int = f20(x)", str(f.parent / "absent"))
        assert empty["ok"] and empty["functions"] == 1 and empty["obligations"] == [], empty
        for offset in (0, 1):
            result = verify(f"verified def probe(x: Int): Int\n"
                            f"    ensures r -> r == (x + 1) * 1048576 + {offset}\n= f20(x)")
            assert result["proved" if offset == 0 else "failed"] == 1, result

        # Each arm must have its own defining equations. A hit on a discarded
        # branch or a different argument can lose precision or prove a false VC.
        branch = verify("verified def probe(x: Int, b: Bool): Int\n"
                        "    ensures r -> r == (if (b) x + 1 else x + 2)\n"
                        "= if (b) f0(x) else f0(x + 1)")
        assert branch["proved"] == 1, branch
        req = verify("def partial(x: Int): Int\n    requires x > 0\n= x\n"
                     "verified def probe(x: Int): Int = partial(x) + partial(x)")
        assert req["failed"] == 2, req
        sibling = verify("verified def probe(x: Int, b: Bool): Int\n"
                         "    ensures r -> r == x + 1\n= if (b) f0(x) else f0(x)")
        assert sibling["proved"] == 1, sibling
        # Distinct actuals exhaust the optional unfolding budget. Neither
        # depth nor breadth exhaustion can discharge caller obligations.
        defs = ["def u0(x: Int): Int = x"]
        for i in range(1, 16):
            defs.append(f"def u{i}(x: Int): Int = u{i-1}(x + 1) + u{i-1}(x - 1)")
        wide = verify("verified def probe(x: Int): Int = u15(x)", str(f.parent / "absent"))
        assert wide["ok"] and wide["obligations"] == [], wide
        defs = ["def d0(x: Int): Int = x"]
        defs.extend(f"def d{i}(x: Int): Int = d{i-1}(x)" for i in range(1, 81))
        limited = verify("def positive(x: Int): Int\n    requires x > 0\n= x\n"
                         "verified def probe(x: Int, b: Bool): Int = { let y = d80(x); assert(b); positive(0) + y }")
        assert limited["failed"] == 2 and not limited["ok"], limited

        # Postconditions alone can form a binary tree even for trivial
        # bodies. Check both the zero-VC path and mandatory checks after it.
        defs = ["def p0(x: Int): Int = x + 1"]
        for i in range(1, 21):
            defs.append(f"def p{i}(x: Int): Int\n    ensures r -> p{i-1}(x) == p{i-1}(x)\n= x")
        post = verify("verified def probe(x: Int): Int = p20(x)", str(f.parent / "absent"))
        assert post["ok"] and post["obligations"] == [], post
        limited = verify("def positive(x: Int): Int\n    requires x > 0\n= x\n"
                         "verified def probe(x: Int): Int\n    ensures r -> false\n"
                         "= { let y = p20(x); let z = positive(0); y / z }")
        assert {o["kind"] for o in limited["obligations"] if o["status"] == "failed"} == {
            "requires", "div_by_zero", "ensures"}, limited

        # Check actual solver input (including a negative VC, so the test
        # cannot pass by skipping the formula). Use real Z3 on all platforms.
        solver = z3_bin
        capture = f.parent / "vc.smt2"
        if os.name == "posix":
            wrapper = f.parent / "capture"
            wrapper.write_text(f'#!/bin/sh\ncp "$2" {shlex.quote(str(capture))}\n'
                               f'exec {shlex.quote(z3_bin)} "$@"\n', encoding="utf-8")
            wrapper.chmod(0o700)
            solver = str(wrapper)
        for quantified in (False, True):
            defs = ["def f0(x: Int): Int = x + 1"]
            for i in range(1, 11):
                call = f"f{i-1}(x+x+x+x)"
                defs.append(f"def f{i}(x: Int): Int = " + (call if quantified else f"{call} + {call}"))
            spec = "forall (j: Int) -> f10(j) == 0" if quantified else "r == 0"
            body = "x" if quantified else "f10(x)"
            bad = verify(f"verified def probe(x: Int): Int\n    ensures r -> {spec}\n= {body}", solver)
            assert bad["failed"] == 1 and bad["unknown"] == 0, bad
            if os.name == "posix":
                assert capture.stat().st_size < 32768, capture.stat().st_size
                if quantified:
                    assert "(let " in capture.read_text(encoding="utf-8")
            good = ("forall (j: Int) -> f10(j) == j * 1048576 + 1" if quantified
                    else "r == (x * 1048576 + 1) * 1024")
            result = verify(f"verified def probe(x: Int): Int\n    ensures r -> {good}\n= {body}")
            assert result["proved"] == 1 and result["ok"], result

        defs = ["def inc(x: Int): Int = x + 1"]
        for delta in (1, 2):
            scoped = verify("verified def probe(x: Int): Int\n"
                            "    ensures r -> forall (i: Int) -> forall (j: Int) -> "
                            f"inc(i+j) == i+j+{delta}\n= x")
            assert scoped["proved" if delta == 1 else "failed"] == 1, scoped
        # Quantified local lets also duplicate expressions without any
        # function calls. Exercise the inline size bound independently.
        defs = []
        lets = "".join(f"let t{i+1} = t{i}+t{i}+t{i}+t{i}; " for i in range(9))
        local = verify("verified def probe(x: Int): Int\n"
                       f"    ensures r -> forall (t0: Int) -> {{ {lets}t9 == t0 * 262144 }}\n= x", solver)
        assert local["proved"] == 1 and local["ok"], local
        if os.name == "posix":
            assert capture.stat().st_size < 32768, capture.stat().st_size

        # Below and above the 4096-byte scalar sharing threshold, both
        # decreases checks must retain their own definitions and heap reads.
        for terms in (2, 240):
            padding = " + 0" * terms
            for step in (1, 0):
                loop = verify("verified def down(): Int = {\n"
                              "    let i = cell 4;\n"
                              "    while (@i > 0) invariant @i >= 0\n"
                              f"        decreases @i{padding}\n"
                              f"    {{ i <- @i - {step} }}; @i\n}}")
                assert [(o["kind"], o["status"]) for o in loop["obligations"]] == [
                    ("invariant_init", "proved"), ("decreases", "proved"),
                    ("decreases", "proved" if step else "failed"), ("invariant_preserve", "proved"),
                ], loop

        # A measure helper can allocate a return symbol even for a small
        # term. Passing a cell to it must not havoc that cell in the body.
        helper = verify("def measure(x: Int, c: Cell Int): Int\n"
                        "    ensures r -> r == x\n= x\n"
                        "verified def down(): Int = {\n"
                        "    let i = cell 4;\n"
                        "    while (@i > 0) invariant @i >= 0 decreases measure(@i, i)\n"
                        "    { assert(@i > 0); i <- @i - 1 }; @i\n}")
        assert helper["ok"] and helper["proved"] == 5, helper

        # A guard may name a large subexpression too. Its definition is
        # needed both when the guard fails and when the match result merges.
        padding = " + 0" * 240
        for fallback in (0, 2):
            guarded = verify("verified def select(x: Int): Int\n"
                             "    ensures r -> r == (if (x > 0) 1 else 0)\n"
                             f"= match x {{ _ if (x{padding} > 0) -> 1, "
                             f"_ -> {{ assert(x <= 0); {fallback} }} }}")
            assert [(o["kind"], o["status"]) for o in guarded["obligations"]] == [
                ("assert", "proved"), ("ensures", "proved" if fallback == 0 else "failed"),
            ], guarded
        # An unevaluated guard must not discharge an unrelated VC, even
        # after an unconditional arm or when its own pattern does not match.
        for arms in ("_ -> 1, _ if ({ assume(false); true }) -> 0, _ -> 0",
                     "0 -> 1, _ if ({ assume(false); true }) -> 0, _ -> 0",
                     "0 if ({ assume(false); true }) -> 0, _ -> 1"):
            skipped = verify("verified def select(x: Int): Int\n    ensures r -> r != 1\n"
                             f"= match x {{ {arms} }}")
            assert skipped["failed"] == 1 and skipped["unknown"] == 0, skipped
        print("PASS [shared_calls]: bounded expansion, scoped sharing, loop measures and match guards")


def _run_auto_concept_seeding(sidra: str, z3_bin: str) -> None:
    with tempfile.TemporaryDirectory(prefix="sidra_verify_auto_seed_") as tmp:
        td = Path(tmp)
        idx = [0]

        def verify_src(src: str, fn_name: str, extra_args: list[str] | None = None):
            idx[0] += 1
            p = td / f"ac_{idx[0]}.sdr"
            p.write_text(src)
            cmd = [sidra, "verify", "--no-project", "--no-cache", "--solver", z3_bin, "--fn", fn_name, "--json"]
            if extra_args:
                cmd.extend(extra_args)
            cmd.append(str(p))
            r = run(cmd)
            assert r.stdout.strip(), f"empty stdout (rc={r.returncode}): {r.stderr}"
            return r.returncode, json.loads(r.stdout), p

        # 1. Exact Astra P1-1 repro: NonInt excludes Int; Pick has Int (0) and Bool (1)
        #    ensures r == 0 must fail on probe_Bool; ensures r == 1 must prove on probe_Bool.
        rc0, j0, _ = verify_src(
            "auto concept NonInt a {}\n"
            "instance !NonInt Int\n"
            "concept Pick a { def pick(x: a): Int }\n"
            "instance Pick Int { def pick(x) = 0 }\n"
            "instance Pick Bool { def pick(x) = 1 }\n"
            "pub verified def (NonInt a, Pick a) => probe(x: a): Int\n"
            "    ensures r -> r == 0\n"
            "= pick(x)\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc0 != 0 and j0["failed"] == 1 and j0["proved"] == 0 and j0["unknown"] == 0, j0
        assert [o["fn"] for o in j0["obligations"]] == ["probe_Bool"], j0

        rc1, j1, _ = verify_src(
            "auto concept NonInt a {}\n"
            "instance !NonInt Int\n"
            "concept Pick a { def pick(x: a): Int }\n"
            "instance Pick Int { def pick(x) = 0 }\n"
            "instance Pick Bool { def pick(x) = 1 }\n"
            "pub verified def (NonInt a, Pick a) => probe(x: a): Int\n"
            "    ensures r -> r == 1\n"
            "= pick(x)\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc1 == 0 and j1["proved"] == 1 and j1["failed"] == 0 and j1["unknown"] == 0, j1
        assert [o["fn"] for o in j1["obligations"]] == ["probe_Bool"], j1

        # 2. Swapped constraint order (Pick a, NonInt a)
        rc2, j2, _ = verify_src(
            "auto concept NonInt a {}\n"
            "instance !NonInt Int\n"
            "concept Pick a { def pick(x: a): Int }\n"
            "instance Pick Int { def pick(x) = 0 }\n"
            "instance Pick Bool { def pick(x) = 1 }\n"
            "pub verified def (Pick a, NonInt a) => probe(x: a): Int\n"
            "    ensures r -> r == 1\n"
            "= pick(x)\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc2 == 0 and j2["proved"] == 1 and [o["fn"] for o in j2["obligations"]] == ["probe_Bool"], j2

        # 3. Superclass exclusion: SuperAuto excludes Int, ChildAuto extends SuperAuto
        rc3, j3, _ = verify_src(
            "auto concept SuperAuto a {}\n"
            "instance !SuperAuto Int\n"
            "auto concept (SuperAuto a) => ChildAuto a {}\n"
            "concept Pick a { def pick(x: a): Int }\n"
            "instance Pick Int { def pick(x) = 0 }\n"
            "instance Pick Bool { def pick(x) = 1 }\n"
            "pub verified def (ChildAuto a, Pick a) => probe(x: a): Int\n"
            "    ensures r -> r == 1\n"
            "= pick(x)\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc3 == 0 and j3["proved"] == 1 and [o["fn"] for o in j3["obligations"]] == ["probe_Bool"], j3

        # 4. Structural recursion through ADT Box a (without vs with explicit positive override)
        rc4, j4, _ = verify_src(
            "data Box a { val: a }\n"
            "auto concept NonInt a {}\n"
            "instance !NonInt Int\n"
            "concept Pick a { def pick(x: a): Int }\n"
            "instance Pick Int { def pick(x) = 0 }\n"
            "instance Pick Bool { def pick(x) = 1 }\n"
            "pub verified def (NonInt (Box a), Pick a) => probe(x: a): Int\n"
            "    ensures r -> r == 1\n"
            "= pick(x)\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc4 == 0 and j4["proved"] == 1 and [o["fn"] for o in j4["obligations"]] == ["probe_Bool"], j4

        rc5, j5, _ = verify_src(
            "data Box a { val: a }\n"
            "auto concept NonInt a {}\n"
            "instance !NonInt Int\n"
            "instance NonInt (Box Int)\n"
            "concept Pick a { def pick(x: a): Int }\n"
            "instance Pick Int { def pick(x) = 0 }\n"
            "instance Pick Bool { def pick(x) = 1 }\n"
            "pub verified def (NonInt (Box a), Pick a) => probe(x: a): Int\n"
            "    ensures r -> r == 0\n"
            "= pick(x)\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc5 == 0 and j5["proved"] == 1 and [o["fn"] for o in j5["obligations"]] == ["probe_Int"], j5

        # 5. Closure parameter with capability var: probe(f: a -> a, x: a)
        rc6, j6, _ = verify_src(
            "auto concept NonInt a {}\n"
            "instance !NonInt Int\n"
            "concept Pick a { def pick(x: a): Int }\n"
            "instance Pick Int { def pick(x) = 0 }\n"
            "instance Pick Bool { def pick(x) = 1 }\n"
            "pub verified def (NonInt a, Pick a) => probe(f: a -> a, x: a): Int\n"
            "    ensures r -> r == 1\n"
            "= pick(f(x))\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc6 == 0 and j6["proved"] == 1 and [o["fn"] for o in j6["obligations"]] == ["probe_Bool"], j6

        # 6. Auto-concept prerequisite on an ordinary instance: instance (NonInt a) => Pick (Box a)
        rc7, j7, _ = verify_src(
            "data Box a { val: a }\n"
            "auto concept NonInt a {}\n"
            "instance !NonInt Int\n"
            "concept Pick a { def pick(x: a): Int }\n"
            "instance (NonInt a) => Pick (Box a) { def pick(b) = 1 }\n"
            "pub verified def (Pick a) => probe(x: a): Int\n"
            "    ensures r -> r == 1\n"
            "= pick(x)\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc7 == 0 and j7["proved"] == 1 and [o["fn"] for o in j7["obligations"]] == ["probe_$A$Box$B$Bool$E"], j7

        # 7. Builtin Send constraint skips Cell Int and picks Bool
        rc8, j8, _ = verify_src(
            "concept Pick a { def pick(x: a): Int }\n"
            "instance Pick (Cell Int) { def pick(c) = 0 }\n"
            "instance Pick Bool { def pick(x) = 1 }\n"
            "pub verified def (Send a, Pick a) => probe(x: a): Int\n"
            "    ensures r -> r == 1\n"
            "= pick(x)\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc8 == 0 and j8["proved"] == 1 and [o["fn"] for o in j8["obligations"]] == ["probe_Bool"], j8

        # 8. Unsatisfiable auto + ordinary constraints fail closed with unknown (never prove invalid Int seed)
        rc9, j9, _ = verify_src(
            "auto concept NonInt a {}\n"
            "instance !NonInt Int\n"
            "concept OnlyInt a { def onlyInt(x: a): Int }\n"
            "instance OnlyInt Int { def onlyInt(x) = 0 }\n"
            "pub verified def (NonInt a, OnlyInt a) => dead(x: a): Int\n"
            "    ensures r -> r == 0\n"
            "= onlyInt(x)\n"
            "def main(): Void = ()\n",
            "dead",
        )
        assert rc9 != 0 and j9["unknown"] == 1 and j9["proved"] == 0 and j9["failed"] == 0, j9

        # 9. Multi-param unusedPoly picks String + Bool (not Int)
        rc10, j10, _ = verify_src(
            "auto concept NonInt a {}\n"
            "instance !NonInt Int\n"
            "concept Tag a { def tag(x: a): Int }\n"
            "instance Tag String { def tag(s) = strLen(s) }\n"
            "pub verified def (Tag a, NonInt b) => unusedPoly(x: a, y: b): Int\n"
            "    ensures r -> r == tag(x)\n"
            "= tag(x)\n"
            "def main(): Void = ()\n",
            "unusedPoly",
            ["--all"],
        )
        assert rc10 == 0 and j10["proved"] == 1 and [o["fn"] for o in j10["obligations"]] == ["unusedPoly_String_Bool"], j10

        # 10. R2 P1-1: Instance method capturing non-Send global (`$builtin.InstAuto`) must reject `Pick Int` and select `Pick Bool`
        r2_p11_base = (
            "def state: Cell Int = cell 0\n"
            "concept Pick a { def pick(x: a): Int, def tag(x: a): Int }\n"
            "instance Pick Int { def pick(x) = @state, def tag(x) = 0 }\n"
            "instance Pick Bool { def pick(x) = 1, def tag(x) = 1 }\n"
            "def need(f: () ->[Send] Int): Int = f()\n"
        )
        rc11, j11, _ = verify_src(
            r2_p11_base
            + "pub verified def (Pick a, Send a) => probe(x: a): Int\n"
            + "    ensures r -> r == 0\n"
            + "= { let _ = need(() -> pick(x)); tag(x) }\n"
            + "def main(): Void = ()\n",
            "probe",
        )
        assert rc11 != 0 and j11["failed"] == 1 and j11["proved"] == 0 and j11["unknown"] == 0, j11
        assert [o["fn"] for o in j11["obligations"]] == ["probe_Bool"], j11

        rc12, j12, _ = verify_src(
            r2_p11_base
            + "pub verified def (Send a, Pick a) => probe(x: a): Int\n"
            + "    ensures r -> r == 1\n"
            + "= { let _ = need(() -> pick(x)); tag(x) }\n"
            + "def main(): Void = ()\n",
            "probe",
        )
        assert rc12 == 0 and j12["proved"] == 1 and j12["failed"] == 0 and j12["unknown"] == 0, j12
        assert [o["fn"] for o in j12["obligations"]] == ["probe_Bool"], j12

        # Removing Pick Bool leaves only capturing Pick Int -> must fail closed with unknown=1
        rc13, j13, _ = verify_src(
            "def state: Cell Int = cell 0\n"
            "concept Pick a { def pick(x: a): Int, def tag(x: a): Int }\n"
            "instance Pick Int { def pick(x) = @state, def tag(x) = 0 }\n"
            "def need(f: () ->[Send] Int): Int = f()\n"
            "pub verified def (Pick a, Send a) => probe(x: a): Int\n"
            "    ensures r -> r == 0\n"
            "= { let _ = need(() -> pick(x)); tag(x) }\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc13 != 0 and j13["unknown"] == 1 and j13["proved"] == 0 and j13["failed"] == 0, j13

        # Indirect capture via another concept instance (Pick Int -> Aux Int -> @state)
        rc14, j14, _ = verify_src(
            "def state: Cell Int = cell 0\n"
            "concept Aux a { def auxRead(x: a): Int }\n"
            "instance Aux Int { def auxRead(x) = @state }\n"
            "concept Pick a { def pick(x: a): Int, def tag(x: a): Int }\n"
            "instance Pick Int { def pick(x) = auxRead(x), def tag(x) = 0 }\n"
            "instance Pick Bool { def pick(x) = 1, def tag(x) = 1 }\n"
            "def need(f: () ->[Send] Int): Int = f()\n"
            "pub verified def (Pick a, Send a) => probe(x: a): Int\n"
            "    ensures r -> r == 1\n"
            "= { let _ = need(() -> pick(x)); tag(x) }\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc14 == 0 and j14["proved"] == 1 and [o["fn"] for o in j14["obligations"]] == ["probe_Bool"], j14

        # Control: pure Pick Int without @state allows probe_Int
        rc15, j15, _ = verify_src(
            "concept Pick a { def pick(x: a): Int, def tag(x: a): Int }\n"
            "instance Pick Int { def pick(x) = 0, def tag(x) = 0 }\n"
            "instance Pick Bool { def pick(x) = 1, def tag(x) = 1 }\n"
            "def need(f: () ->[Send] Int): Int = f()\n"
            "pub verified def (Pick a, Send a) => probe(x: a): Int\n"
            "    ensures r -> r == 0\n"
            "= { let _ = need(() -> pick(x)); tag(x) }\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc15 == 0 and j15["proved"] == 1 and [o["fn"] for o in j15["obligations"]] == ["probe_Int"], j15

        # 11. R2 P1-2: Higher-kinded type parameter must NEVER be seeded with kind-* scalar (e.g. `Int Bool`)
        rc16, j16, _ = verify_src(
            "data Box a { value: a }\n"
            "auto concept Good a {}\n"
            "instance !Good Int\n"
            "pub verified def (Good (f a)) => probe(x: f a): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc16 != 0 and j16["unknown"] == 1 and j16["proved"] == 0 and j16["failed"] == 0, j16

        # With explicit positive instance `instance Good (Box Bool)` -> legal `probe_Box_Bool` proved
        rc17, j17, _ = verify_src(
            "data Box a { value: a }\n"
            "auto concept Good a {}\n"
            "instance !Good Int\n"
            "instance Good (Box Bool)\n"
            "pub verified def (Good (f a)) => probe(x: f a): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc17 == 0 and j17["proved"] == 1 and [o["fn"] for o in j17["obligations"]] == ["probe_Box_Bool"], j17

        # With concrete call site `probe(Box { value: true })` -> legal `probe_Box_Bool` proved
        rc18, j18, _ = verify_src(
            "data Box a { value: a }\n"
            "auto concept Good a {}\n"
            "instance !Good Int\n"
            "pub verified def (Good (f a)) => probe(x: f a): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = { let _ = probe(Box { value: true }); () }\n",
            "probe",
        )
        assert rc18 == 0 and j18["proved"] == 1 and [o["fn"] for o in j18["obligations"]] == ["probe_Box_Bool"], j18

        # Binary HKT `f a Bool` without instance/call site -> fail closed with unknown=1
        rc19, j19, _ = verify_src(
            "data Box a { value: a }\n"
            "auto concept Good a {}\n"
            "instance !Good Int\n"
            "pub verified def (Good (f a Bool)) => probe(x: f a Bool): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc19 != 0 and j19["unknown"] == 1 and j19["proved"] == 0 and j19["failed"] == 0, j19

        # Unconstrained HKT `probe(x: f a)` without call site -> fail closed with unknown=1
        rc20, j20, _ = verify_src(
            "data Box a { value: a }\n"
            "pub verified def probe(x: f a): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc20 != 0 and j20["unknown"] == 1 and j20["proved"] == 0 and j20["failed"] == 0, j20

        # 12. R3 P1-1: Order-independent auto-concept seeding with HKT constructor
        for order in ("Good (f Bool), Hint (f Bool)", "Hint (f Bool), Good (f Bool)"):
            rc_ok, j_ok, _ = verify_src(
                "data Box a { value: a }\n"
                "auto concept Good a {}\n"
                "auto concept Hint a {}\n"
                "instance Hint (Box Bool)\n"
                f"pub verified def ({order}) => probe(x: f Bool): Int\n"
                "    ensures r -> r == 0\n"
                "= 0\n"
                "def main(): Void = ()\n",
                "probe",
            )
            assert rc_ok == 0 and j_ok["proved"] == 1 and j_ok["unknown"] == 0 and [o["fn"] for o in j_ok["obligations"]] == ["probe_Box"], (order, j_ok)

        # Wrong postcondition with Good first must fail on probe_Box (not unknown)
        rc21, j21, _ = verify_src(
            "data Box a { value: a }\n"
            "auto concept Good a {}\n"
            "auto concept Hint a {}\n"
            "instance Hint (Box Bool)\n"
            "pub verified def (Good (f Bool), Hint (f Bool)) => probe(x: f Bool): Int\n"
            "    ensures r -> r == 1\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc21 != 0 and j21["failed"] == 1 and j21["unknown"] == 0 and [o["fn"] for o in j21["obligations"]] == ["probe_Box"], j21

        # Same with `(Good (f a), Hint (f a))` + `instance Hint (Box Bool)`
        rc22, j22, _ = verify_src(
            "data Box a { value: a }\n"
            "auto concept Good a {}\n"
            "auto concept Hint a {}\n"
            "instance Hint (Box Bool)\n"
            "pub verified def (Good (f a), Hint (f a)) => probe(x: f a): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc22 == 0 and j22["proved"] == 1 and j22["unknown"] == 0 and [o["fn"] for o in j22["obligations"]] == ["probe_Box_Bool"], j22

        # Both Good and Hint have positive instances, Good's positive instance rejected by !Hint -> defers and picks Box
        rc23, j23, _ = verify_src(
            "data Box a { value: a }\n"
            "data Other a { value: a }\n"
            "auto concept Good a {}\n"
            "auto concept Hint a {}\n"
            "instance Good (Other Bool)\n"
            "instance !Hint (Other a)\n"
            "instance Hint (Box Bool)\n"
            "pub verified def (Good (f Bool), Hint (f Bool)) => probe(x: f Bool): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc23 == 0 and j23["proved"] == 1 and j23["unknown"] == 0 and [o["fn"] for o in j23["obligations"]] == ["probe_Box"], j23

        # Negative instance `!Good (Box a)` prevents adopting Hint (Box Bool) -> unknown=1
        rc24, j24, _ = verify_src(
            "data Box a { value: a }\n"
            "auto concept Good a {}\n"
            "auto concept Hint a {}\n"
            "instance !Good (Box a)\n"
            "instance Hint (Box Bool)\n"
            "pub verified def (Good (f Bool), Hint (f Bool)) => probe(x: f Bool): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc24 != 0 and j24["unknown"] == 1 and j24["proved"] == 0 and j24["failed"] == 0, j24

        # 13. R3 P1-2: Indirect instantiation via another polymorphic caller must not leave stale `unknown`
        rc25, j25, _ = verify_src(
            "data Box a { value: a }\n"
            "pub verified def probe(x: f Bool): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "pub def wrap(y: a): Int = probe(Box { value: true })\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc25 == 0 and j25["proved"] == 1 and j25["failed"] == 0 and j25["unknown"] == 0, j25
        assert [o["fn"] for o in j25["obligations"]] == ["probe_Box"], j25

        # Indirect instantiation with `f a` and multiple polymorphic callers (`Box`, `More`) -> 2 proved, 0 unknown
        rc26, j26, _ = verify_src(
            "data Box a { value: a }\n"
            "data More a { value: a }\n"
            "pub verified def probe(x: f a): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "pub def wrap1(y: a): Int = probe(Box { value: y })\n"
            "pub def wrap2(y: a): Int = probe(More { value: y })\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc26 == 0 and j26["proved"] == 2 and j26["failed"] == 0 and j26["unknown"] == 0, j26
        assert sorted(o["fn"] for o in j26["obligations"]) == ["probe_Box_Int", "probe_More_Int"], j26

        # Indirect instantiation with failing postcondition -> failed=1, unknown=0
        rc27, j27, _ = verify_src(
            "data Box a { value: a }\n"
            "pub verified def probe(x: f Bool): Int\n"
            "    ensures r -> r == 1\n"
            "= 0\n"
            "pub def wrap(y: a): Int = probe(Box { value: true })\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc27 != 0 and j27["failed"] == 1 and j27["proved"] == 0 and j27["unknown"] == 0, j27
        assert [o["fn"] for o in j27["obligations"]] == ["probe_Box"], j27

        # 14. R3 P2-1 soundness control: Higher-kinded ADT param `Higher f` (`Higher : (* -> *) -> *`) must not hit star fast path
        rc28, j28, _ = verify_src(
            "data Higher f { h: f Int }\n"
            "pub verified def probe(x: Higher f): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc28 != 0 and j28["unknown"] == 1 and j28["proved"] == 0 and j28["failed"] == 0, j28

        # 15. R4 P1-1: Eager concrete constraint pruning & unconstrained var partitioning
        #     5-param `(Good a, Any a)` with `!Good Int` must not exhaust search budget in either order.
        r4_p1_1_good_first = (
            "auto concept Any a {}\n"
            "auto concept Good a {}\n"
            "instance !Good Int\n"
            "pub verified def (Good a, Any a) => probe(xa: a, xb: b, xc: c, xd: d, xe: e): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n"
        )
        rc29, j29, _ = verify_src(r4_p1_1_good_first, "probe")
        assert rc29 == 0 and j29["proved"] == 1 and j29["failed"] == 0 and j29["unknown"] == 0, j29
        assert [o["fn"] for o in j29["obligations"]] == ["probe_Bool_Int_Int_Int_Int"], j29

        rc30, j30, _ = verify_src(
            r4_p1_1_good_first.replace("(Good a, Any a)", "(Any a, Good a)"),
            "probe",
        )
        assert rc30 == 0 and j30["proved"] == 1 and j30["failed"] == 0 and j30["unknown"] == 0, j30
        assert [o["fn"] for o in j30["obligations"]] == ["probe_Bool_Int_Int_Int_Int"], j30

        rc31, j31, _ = verify_src(
            r4_p1_1_good_first.replace("r == 0", "r == 1"),
            "probe",
        )
        assert rc31 != 0 and j31["failed"] == 1 and j31["proved"] == 0 and j31["unknown"] == 0, j31
        assert [o["fn"] for o in j31["obligations"]] == ["probe_Bool_Int_Int_Int_Int"], j31

        # 6 and 10 independent constrained params with `!Good Int` -> all Bool without hitting step/depth limits
        rc32, j32, _ = verify_src(
            "auto concept Good a {}\n"
            "instance !Good Int\n"
            "pub verified def (Good a, Good b, Good c, Good d, Good e, Good f) => "
            "probe(xa: a, xb: b, xc: c, xd: d, xe: e, xf: f): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc32 == 0 and j32["proved"] == 1 and j32["failed"] == 0 and j32["unknown"] == 0, j32
        assert [o["fn"] for o in j32["obligations"]] == ["probe_Bool_Bool_Bool_Bool_Bool_Bool"], j32

        rc33, j33, _ = verify_src(
            "auto concept Good a {}\n"
            "instance !Good Int\n"
            "pub verified def (Good a1, Good a2, Good a3, Good a4, Good a5, Good a6, Good a7, Good a8, Good a9, Good a10) => "
            "probe(x1: a1, x2: a2, x3: a3, x4: a4, x5: a5, x6: a6, x7: a7, x8: a8, x9: a9, x10: a10): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc33 == 0 and j33["proved"] == 1 and j33["failed"] == 0 and j33["unknown"] == 0, j33

        # 5-param `$builtin.InstAuto` backtrack with 4 unrelated params must not blow up 7^4
        rc34, j34, _ = verify_src(
            "def g: Cell Int = cell 0\n"
            "concept Pick a { def pick(x: a): Int }\n"
            "instance Pick Int { def pick(x) = @g }\n"
            "instance Pick Bool { def pick(x) = 1 }\n"
            "def needSend(f: () ->[Send] Int): Int = f()\n"
            "pub verified def (Send a, Pick a) => probe(xa: a, xb: b, xc: c, xd: d, xe: e): Int\n"
            "    ensures r -> r == 0\n"
            "= needSend(() -> pick(xa))\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc34 != 0 and j34["failed"] == 1 and j34["proved"] == 0 and j34["unknown"] == 0, j34
        assert [o["fn"] for o in j34["obligations"]] == ["probe_Bool_Int_Int_Int_Int"], j34

        # 16. R4 P1-2: Transitive `CArray` / `Simd` ADT field layout constraints in both fast & regular seeding + freestanding verify
        r4_p1_2_pack = (
            "data Pack n { x: CArray n Int }\n"
            "concept Tag a { def tag(x: a): Int }\n"
            "instance Tag Int { def tag(x) = 0 }\n"
            "instance Tag N4 { def tag(x) = 1 }\n"
            "pub verified def (Tag n) => probe(x: Pack n, y: n): Int\n"
            "    ensures r -> r == 0\n"
            "= tag(y)\n"
            "def main(): Void = ()\n"
        )
        rc35, j35, _ = verify_src(r4_p1_2_pack, "probe", ["--freestanding"])
        assert rc35 != 0 and j35["failed"] == 1 and j35["proved"] == 0 and j35["unknown"] == 0, j35
        assert [o["fn"] for o in j35["obligations"]] == ["probe_N4"], j35

        rc36, j36, _ = verify_src(r4_p1_2_pack.replace("r == 0", "r == 1"), "probe", ["--freestanding"])
        assert rc36 == 0 and j36["proved"] == 1 and j36["failed"] == 0 and j36["unknown"] == 0, j36
        assert [o["fn"] for o in j36["obligations"]] == ["probe_N4"], j36

        # Only illegal `Tag Int` candidate -> fail closed with `unknown=1`
        rc37, j37, _ = verify_src(
            "data Pack n { x: CArray n Int }\n"
            "concept Tag a { def tag(x: a): Int }\n"
            "instance Tag Int { def tag(x) = 0 }\n"
            "pub verified def (Tag n) => probe(x: Pack n, y: n): Int\n"
            "    ensures r -> r == 0\n"
            "= tag(y)\n"
            "def main(): Void = ()\n",
            "probe",
            ["--freestanding"],
        )
        assert rc37 != 0 and j37["unknown"] == 1 and j37["proved"] == 0 and j37["failed"] == 0, j37

        # Nested wrapper ADT (`Outer n { p: Option (Pack n) }`) must still reject `Int` and select `N4`
        rc38, j38, _ = verify_src(
            "data Pack n { x: CArray n Int }\n"
            "data Outer n { p: Option (Pack n) }\n"
            "concept Tag a { def tag(x: a): Int }\n"
            "instance Tag Int { def tag(x) = 0 }\n"
            "instance Tag N4 { def tag(x) = 1 }\n"
            "pub verified def (Tag n) => probe(x: Outer n, y: n): Int\n"
            "    ensures r -> r == 0\n"
            "= tag(y)\n"
            "def main(): Void = ()\n",
            "probe",
            ["--freestanding"],
        )
        assert rc38 != 0 and j38["failed"] == 1 and j38["proved"] == 0 and j38["unknown"] == 0, j38
        assert [o["fn"] for o in j38["obligations"]] == ["probe_N4"], j38

        # Unconstrained `Pack n` must NOT hit the simple-star fast path -> fail closed with `unknown=1`
        rc39, j39, _ = verify_src(
            "data Pack n { x: CArray n Int }\n"
            "pub verified def probe(x: Pack n): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
            ["--freestanding"],
        )
        assert rc39 != 0 and j39["unknown"] == 1 and j39["proved"] == 0 and j39["failed"] == 0, j39

        # Explicit illegal freestanding witness `Pack Int` must be rejected by `verify --freestanding` just like `check`
        idx[0] += 1
        p_bad_wit = td / f"ac_{idx[0]}.sdr"
        p_bad_wit.write_text(r4_p1_2_pack + "def witness(x: Pack Int, y: Int): Int = probe(x, y)\n")
        r_bad_wit = run([
            sidra, "verify", "--freestanding", "--no-project", "--no-cache",
            "--solver", z3_bin, "--fn", "probe", "--json", str(p_bad_wit),
        ])
        assert r_bad_wit.returncode != 0 and "Invalid CArray length marker 'Int'" in (r_bad_wit.stderr + r_bad_wit.stdout), (
            f"expected freestanding CArray layout error, got rc={r_bad_wit.returncode}\nstdout={r_bad_wit.stdout}\nstderr={r_bad_wit.stderr}"
        )

        # Explicit legal freestanding witness `Pack N4` verifies `probe_N4` (`failed=1`)
        rc40, j40, _ = verify_src(
            r4_p1_2_pack + "def witness(x: Pack N4, y: N4): Int = probe(x, y)\n",
            "probe",
            ["--freestanding"],
        )
        assert rc40 != 0 and j40["failed"] == 1 and j40["proved"] == 0 and j40["unknown"] == 0, j40
        assert [o["fn"] for o in j40["obligations"]] == ["probe_N4"], j40

        # Non-freestanding `Simd` wrapped inside an ADT: reject `Int`, select `L4`; unconstrained returns `unknown=1`
        rc41, j41, _ = verify_src(
            "data VecWrap l e { v: Simd l e }\n"
            "concept Tag a { def tag(x: a): Int }\n"
            "instance Tag Int { def tag(x) = 0 }\n"
            "instance Tag L4 { def tag(x) = 1 }\n"
            "pub verified def (Tag l) => probe(x: VecWrap l Int32, y: l): Int\n"
            "    ensures r -> r == 0\n"
            "= tag(y)\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc41 != 0 and j41["failed"] == 1 and j41["proved"] == 0 and j41["unknown"] == 0, j41
        assert [o["fn"] for o in j41["obligations"]] == ["probe_L4"], j41

        rc42, j42, _ = verify_src(
            "data VecWrap l e { v: Simd l e }\n"
            "pub verified def probe(x: VecWrap l e): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc42 != 0 and j42["unknown"] == 1 and j42["proved"] == 0 and j42["failed"] == 0, j42

        # 17. R5 P1-1: Instance-keyed recursive & mutually recursive ADT layout checking + fail-closed non-regular bound
        r5_shift = (
            "data Shift n m { End(CArray n Int), Next(Shift m n) }\n"
            "concept Tag a { def tag(x: a): Int }\n"
            "instance Tag Int { def tag(x) = 0 }\n"
            "instance Tag N4 { def tag(x) = 1 }\n"
            "pub verified def (Tag n) => probe(x: Shift N4 n, y: n): Int\n"
            "    ensures r -> r == 0\n"
            "= tag(y)\n"
            "def main(): Void = ()\n"
        )
        rc43, j43, _ = verify_src(r5_shift, "probe", ["--freestanding"])
        assert rc43 != 0 and j43["failed"] == 1 and j43["proved"] == 0 and j43["unknown"] == 0, j43
        assert [o["fn"] for o in j43["obligations"]] == ["probe_N4"], j43

        rc44, j44, _ = verify_src(r5_shift.replace("r == 0", "r == 1"), "probe", ["--freestanding"])
        assert rc44 == 0 and j44["proved"] == 1 and j44["failed"] == 0 and j44["unknown"] == 0, j44
        assert [o["fn"] for o in j44["obligations"]] == ["probe_N4"], j44

        # Explicit illegal `Shift N4 Int` witness rejected by both `check --freestanding` and `verify --freestanding`
        idx[0] += 1
        p_shift_bad = td / f"ac_{idx[0]}.sdr"
        p_shift_bad.write_text(r5_shift + "def witness(x: Shift N4 Int, y: Int): Int = probe(x, y)\n")
        r_shift_chk = run([sidra, "check", "--freestanding", "--no-project", "--no-cache", str(p_shift_bad)])
        assert r_shift_chk.returncode != 0 and "Invalid CArray length marker 'Int'" in (r_shift_chk.stderr + r_shift_chk.stdout), (
            f"expected freestanding check to reject Shift N4 Int: {r_shift_chk.stdout}\n{r_shift_chk.stderr}"
        )
        r_shift_ver = run([
            sidra, "verify", "--freestanding", "--no-project", "--no-cache",
            "--solver", z3_bin, "--fn", "probe", "--json", str(p_shift_bad),
        ])
        assert r_shift_ver.returncode != 0 and "Invalid CArray length marker 'Int'" in (r_shift_ver.stderr + r_shift_ver.stdout), (
            f"expected freestanding verify to reject Shift N4 Int: {r_shift_ver.stdout}\n{r_shift_ver.stderr}"
        )

        # Mutually recursive argument-swapping ADTs A <-> B
        rc45, j45, _ = verify_src(
            "data A n m { End(CArray n Int), Next(B m n) }\n"
            "data B n m { Back(A n m) }\n"
            "concept Tag a { def tag(x: a): Int }\n"
            "instance Tag Int { def tag(x) = 0 }\n"
            "instance Tag N4 { def tag(x) = 1 }\n"
            "pub verified def (Tag n) => probe(x: A N4 n, y: n): Int\n"
            "    ensures r -> r == 0\n"
            "= tag(y)\n"
            "def main(): Void = ()\n",
            "probe",
            ["--freestanding"],
        )
        assert rc45 != 0 and j45["failed"] == 1 and j45["proved"] == 0 and j45["unknown"] == 0, j45
        assert [o["fn"] for o in j45["obligations"]] == ["probe_N4"], j45

        # 6-parameter rotation `Rot`
        rc46, j46, _ = verify_src(
            "data Rot a b c d e f { End(CArray a Int), Step(Rot b c d e f a) }\n"
            "concept Tag a { def tag(x: a): Int }\n"
            "instance Tag Int { def tag(x) = 0 }\n"
            "instance Tag N4 { def tag(x) = 1 }\n"
            "pub verified def (Tag n) => probe(x: Rot N4 N4 N4 N4 N4 n, y: n): Int\n"
            "    ensures r -> r == 0\n"
            "= tag(y)\n"
            "def main(): Void = ()\n",
            "probe",
            ["--freestanding"],
        )
        assert rc46 != 0 and j46["failed"] == 1 and j46["proved"] == 0 and j46["unknown"] == 0, j46
        assert [o["fn"] for o in j46["obligations"]] == ["probe_N4"], j46

        # Non-regular `CArray`-reaching recursion must fail closed (`unknown=1`, never falsely `proved`)
        rc47, j47, _ = verify_src(
            "data NonReg n { End(CArray N4 Int), Next(NonReg (Option n)) }\n"
            "pub verified def probe(x: NonReg n): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
            ["--freestanding"],
        )
        assert rc47 != 0 and j47["unknown"] == 1 and j47["proved"] == 0 and j47["failed"] == 0, j47

        # Non-freestanding `Simd` argument-swapping recursion
        rc48, j48, _ = verify_src(
            "data ShiftS n m { End(Simd n Int), Next(ShiftS m n) }\n"
            "concept Tag a { def tag(x: a): Int }\n"
            "instance Tag Int { def tag(x) = 0 }\n"
            "instance Tag L2 { def tag(x) = 1 }\n"
            "pub verified def (Tag n) => probe(x: ShiftS L2 n, y: n): Int\n"
            "    ensures r -> r == 0\n"
            "= tag(y)\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc48 != 0 and j48["failed"] == 1 and j48["proved"] == 0 and j48["unknown"] == 0, j48
        assert [o["fn"] for o in j48["obligations"]] == ["probe_L2"], j48

        # 18. R5 P1-2: Higher-kinded field application (`Apply f n { value: f n }`) for both `CArray` and `Simd`
        r5_apply_carray = (
            "data Pack n { x: CArray n Int }\n"
            "data Apply f n { value: f n }\n"
            "concept Tag a { def tag(x: a): Int }\n"
            "instance Tag Int { def tag(x) = 0 }\n"
            "instance Tag N4 { def tag(x) = 1 }\n"
            "pub verified def (Tag n) => probe(x: Apply Pack n, y: n): Int\n"
            "    ensures r -> r == 0\n"
            "= tag(y)\n"
            "def main(): Void = ()\n"
        )
        rc49, j49, _ = verify_src(r5_apply_carray, "probe", ["--freestanding"])
        assert rc49 != 0 and j49["failed"] == 1 and j49["proved"] == 0 and j49["unknown"] == 0, j49
        assert [o["fn"] for o in j49["obligations"]] == ["probe_N4"], j49

        rc50, j50, _ = verify_src(r5_apply_carray.replace("r == 0", "r == 1"), "probe", ["--freestanding"])
        assert rc50 == 0 and j50["proved"] == 1 and j50["failed"] == 0 and j50["unknown"] == 0, j50
        assert [o["fn"] for o in j50["obligations"]] == ["probe_N4"], j50

        rc51, j51, _ = verify_src(
            "data PackS n { x: Simd n Int }\n"
            "data Apply f n { value: f n }\n"
            "concept Tag a { def tag(x: a): Int }\n"
            "instance Tag Int { def tag(x) = 0 }\n"
            "instance Tag L2 { def tag(x) = 1 }\n"
            "pub verified def (Tag n) => probe(x: Apply PackS n, y: n): Int\n"
            "    ensures r -> r == 0\n"
            "= tag(y)\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc51 != 0 and j51["failed"] == 1 and j51["proved"] == 0 and j51["unknown"] == 0, j51
        assert [o["fn"] for o in j51["obligations"]] == ["probe_L2"], j51

        # 19. R5 P1-3: Normal-mode user-declared `data CArray n { val: Simd n Int }` must undergo field layout check
        rc52, j52, _ = verify_src(
            "data CArray n { val: Simd n Int }\n"
            "concept Tag a { def tag(x: a): Int }\n"
            "instance Tag Int { def tag(x) = 0 }\n"
            "instance Tag L2 { def tag(x) = 1 }\n"
            "pub verified def (Tag n) => probe(x: CArray n, y: n): Int\n"
            "    ensures r -> r == 0\n"
            "= tag(y)\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc52 != 0 and j52["failed"] == 1 and j52["proved"] == 0 and j52["unknown"] == 0, j52
        assert [o["fn"] for o in j52["obligations"]] == ["probe_L2"], j52

        # Normal-mode user `CArray` with only illegal `Tag Int` -> `unknown=1`
        rc53, j53, _ = verify_src(
            "data CArray n { val: Simd n Int }\n"
            "concept Tag a { def tag(x: a): Int }\n"
            "instance Tag Int { def tag(x) = 0 }\n"
            "pub verified def (Tag n) => probe(x: CArray n, y: n): Int\n"
            "    ensures r -> r == 0\n"
            "= tag(y)\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc53 != 0 and j53["unknown"] == 1 and j53["proved"] == 0 and j53["failed"] == 0, j53

        # Plain normal-mode user `data CArray n { val: n }` (no Simd) works like any ordinary ADT
        rc54, j54, _ = verify_src(
            "data CArray n { val: n }\n"
            "pub verified def probe(x: CArray n): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc54 == 0 and j54["proved"] == 1 and j54["failed"] == 0 and j54["unknown"] == 0, j54
        assert [o["fn"] for o in j54["obligations"]] == ["probe_Int"], j54

        # 20. R5 P1-4: Layout-constrained type vars (`Simd L8 a` / `VecWrap L8 a`) must be included in constrained var set
        r5_simd_l8 = (
            "auto concept Good a {}\n"
            "instance !Good Int\n"
            "pub verified def (Good b) => probe(x: Simd L8 a, y: b): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n"
        )
        rc55, j55, _ = verify_src(r5_simd_l8, "probe")
        assert rc55 == 0 and j55["proved"] == 1 and j55["failed"] == 0 and j55["unknown"] == 0, j55
        assert [o["fn"] for o in j55["obligations"]] == ["probe_Bool_Int32"], j55

        rc56, j56, _ = verify_src(r5_simd_l8.replace("r == 0", "r == 1"), "probe")
        assert rc56 != 0 and j56["failed"] == 1 and j56["proved"] == 0 and j56["unknown"] == 0, j56
        assert [o["fn"] for o in j56["obligations"]] == ["probe_Bool_Int32"], j56

        # Unconstrained `Simd L8 a` and wrapped `VecWrap L8 a` also discover `Int32`
        rc57, j57, _ = verify_src(
            "pub verified def probe(x: Simd L8 a): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc57 == 0 and j57["proved"] == 1 and j57["failed"] == 0 and j57["unknown"] == 0, j57
        assert [o["fn"] for o in j57["obligations"]] == ["probe_Int32"], j57

        rc58, j58, _ = verify_src(
            "data VecWrap l e { v: Simd l e }\n"
            "auto concept Good a {}\n"
            "instance !Good Int\n"
            "pub verified def (Good b) => probe(x: VecWrap L8 a, y: b): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
        )
        assert rc58 == 0 and j58["proved"] == 1 and j58["failed"] == 0 and j58["unknown"] == 0, j58
        assert [o["fn"] for o in j58["obligations"]] == ["probe_Bool_Int32"], j58

        # 21. R5 P1-5: Incremental `$builtin.InstAuto`/`$builtin.InstCap` pruning independent of instance declaration order
        r5_inst_order = (
            "auto concept Any a {}\n"
            "def state: Cell Int = cell 0\n"
            "concept Pick a { def pick(x: a): Int, def tag(x: a): Int }\n"
            "instance Pick Bool { def pick(x) = 1, def tag(x) = 1 }\n"
            "instance Pick Int { def pick(x) = @state, def tag(x) = 0 }\n"
            "def need(f: () ->[Send] Int): Int = f()\n"
            "pub verified def (Pick a, Send a, Any b, Any c, Any d) => probe(x: a, xb: b, xc: c, xd: d): Int\n"
            "    ensures r -> r == 0\n"
            "= { let _ = need(() -> pick(x)); tag(x) }\n"
            "def main(): Void = ()\n"
        )
        rc59, j59, _ = verify_src(r5_inst_order, "probe")
        assert rc59 != 0 and j59["failed"] == 1 and j59["proved"] == 0 and j59["unknown"] == 0, j59
        assert [o["fn"] for o in j59["obligations"]] == ["probe_Bool_Int_Int_Int"], j59

        rc60, j60, _ = verify_src(r5_inst_order.replace("r == 0", "r == 1"), "probe")
        assert rc60 == 0 and j60["proved"] == 1 and j60["failed"] == 0 and j60["unknown"] == 0, j60
        assert [o["fn"] for o in j60["obligations"]] == ["probe_Bool_Int_Int_Int"], j60

        rc61, j61, _ = verify_src(
            r5_inst_order.replace(
                "instance Pick Bool { def pick(x) = 1, def tag(x) = 1 }\n"
                "instance Pick Int { def pick(x) = @state, def tag(x) = 0 }\n",
                "instance Pick Int { def pick(x) = @state, def tag(x) = 0 }\n"
                "instance Pick Bool { def pick(x) = 1, def tag(x) = 1 }\n",
            ),
            "probe",
        )
        assert rc61 != 0 and j61["failed"] == 1 and j61["proved"] == 0 and j61["unknown"] == 0, j61
        assert [o["fn"] for o in j61["obligations"]] == ["probe_Bool_Int_Int_Int"], j61

        # 22. R5 P2-1: 256-layer linear ADT chain `P255 -> ... -> P0 -> Simd L4 a` completes cleanly in linear time
        chain_lines = ["data P0 a { val: Simd L4 a }"]
        for ci in range(1, 256):
            chain_lines.append(f"data P{ci} a {{ val: P{ci - 1} a }}")
        chain_lines += [
            "pub verified def probe(x: P255 a): Int",
            "    ensures r -> r == 0",
            "= 0",
            "def main(): Void = ()",
        ]
        rc62, j62, _ = verify_src("\n".join(chain_lines) + "\n", "probe")
        assert rc62 == 0 and j62["proved"] == 1 and j62["failed"] == 0 and j62["unknown"] == 0, j62
        assert [o["fn"] for o in j62["obligations"]] == ["probe_Int"], j62

        # 23. R6 P1-1: 64 sibling `Pack` fields must NOT trip recursion limit or depend on `Starter` declaration order
        wide_fields = ", ".join(f"f{i}: Pack N{i + 1}" for i in range(64))
        wide_variants = [
            "data Pack n { v: CArray n Int }\ndata Wide { " + wide_fields + " }\ndef main(): Void = ()\n",
            "data Pack n { v: CArray n Int }\ndata Starter { a: Pack N1 }\ndata Wide { " + wide_fields + " }\ndef main(): Void = ()\n",
            "data Pack n { v: CArray n Int }\ndata Wide { " + wide_fields + " }\ndata Starter { a: Pack N1 }\ndef main(): Void = ()\n",
        ]
        for wi, wsrc in enumerate(wide_variants):
            idx[0] += 1
            pw = td / f"ac_wide_{wi}_{idx[0]}.sdr"
            pw.write_text(wsrc)
            r_wchk = run([sidra, "check", "--freestanding", "--no-project", "--no-cache", str(pw)])
            assert r_wchk.returncode == 0, f"R6 P1-1 Wide variant {wi} check failed:\n{r_wchk.stdout}\n{r_wchk.stderr}"
            r_wir = run([sidra, "build", "--freestanding", "--no-project", "--no-cache", "-O2", "-e", "-o", str(td / f"wide_{wi}.ll"), str(pw)])
            assert r_wir.returncode == 0, f"R6 P1-1 Wide variant {wi} IR failed:\n{r_wir.stdout}\n{r_wir.stderr}"

        rc63, j63, _ = verify_src(
            "data Pack n { v: CArray n Int }\n"
            "data Wide a { last: a, " + wide_fields + " }\n"
            "pub verified def probe(x: Wide a): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
            ["--freestanding"],
        )
        assert rc63 == 0 and j63["proved"] == 1 and j63["failed"] == 0 and j63["unknown"] == 0, j63
        assert [o["fn"] for o in j63["obligations"]] == ["probe_Int"], j63

        # 24. R6 P1-2: HKT non-regular ADT instantiated with ordinary `Option` (`Ribbon Option Int`) must pass
        idx[0] += 1
        p_rib_opt = td / f"ac_rib_opt_{idx[0]}.sdr"
        p_rib_opt.write_text(
            "data Ribbon f a { End(f a), Next(Ribbon f (Option a)) }\n"
            "def useIt(x: Ribbon Option Int): Int = 0\n"
            "def main(): Void = ()\n"
        )
        r_rchk = run([sidra, "check", "--freestanding", "--no-project", "--no-cache", str(p_rib_opt)])
        assert r_rchk.returncode == 0, f"R6 P1-2 Ribbon Option Int check failed:\n{r_rchk.stdout}\n{r_rchk.stderr}"
        r_rir = run([sidra, "build", "--freestanding", "--no-project", "--no-cache", "-O2", "-e", "-o", str(td / "rib_opt.ll"), str(p_rib_opt)])
        assert r_rir.returncode == 0, f"R6 P1-2 Ribbon Option Int IR failed:\n{r_rir.stdout}\n{r_rir.stderr}"

        rc64, j64, _ = verify_src(
            "data Ribbon f a { End(f a), Next(Ribbon f (Option a)) }\n"
            "pub verified def probe(x: Ribbon Option a): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
            ["--freestanding"],
        )
        assert rc64 == 0 and j64["proved"] == 1 and j64["failed"] == 0 and j64["unknown"] == 0, j64
        assert [o["fn"] for o in j64["obligations"]] == ["probe_Int"], j64

        # Control: `Ribbon` instantiated with layout-bearing `PackConst` must STILL fail closed (`unknown=1`)
        rc65, j65, _ = verify_src(
            "data PackConst a { x: CArray N4 Int }\n"
            "data Ribbon f a { End(f a), Next(Ribbon f (Option a)) }\n"
            "pub verified def probe(x: Ribbon PackConst a): Int\n"
            "    ensures r -> r == 0\n"
            "= 0\n"
            "def main(): Void = ()\n",
            "probe",
            ["--freestanding"],
        )
        assert rc65 != 0 and j65["unknown"] == 1 and j65["proved"] == 0 and j65["failed"] == 0, j65

        # 25. R6 P1-3: Concept-argument layouts (`Any (Simd n Int)`, `Any (Pack n)`, `Any (CArray n Int)`) must prune incrementally in both instance orders
        r6_p1_3_simd = (
            "auto concept Any a {}\n"
            "concept Tag a { def tag(x: a): Int }\n"
            "instance Tag L2 { def tag(x) = 1 }\n"
            "instance Tag Int { def tag(x) = 0 }\n"
            "pub verified def (Tag n, Any (Simd n Int), Any b, Any c, Any d) => probe(y: n, xb: b, xc: c, xd: d): Int\n"
            "    ensures r -> r == 0\n"
            "= tag(y)\n"
            "def main(): Void = ()\n"
        )
        for src_v in [
            r6_p1_3_simd,
            r6_p1_3_simd.replace(
                "instance Tag L2 { def tag(x) = 1 }\ninstance Tag Int { def tag(x) = 0 }\n",
                "instance Tag Int { def tag(x) = 0 }\ninstance Tag L2 { def tag(x) = 1 }\n",
            ),
        ]:
            rc_t, j_t, _ = verify_src(src_v, "probe")
            assert rc_t != 0 and j_t["failed"] == 1 and j_t["proved"] == 0 and j_t["unknown"] == 0, j_t
            assert [o["fn"] for o in j_t["obligations"]] == ["probe_L2_Int_Int_Int"], j_t
            rc_p, j_p, _ = verify_src(src_v.replace("r == 0", "r == 1"), "probe")
            assert rc_p == 0 and j_p["proved"] == 1 and j_p["failed"] == 0 and j_p["unknown"] == 0, j_p

        r6_p1_3_pack = (
            "data Pack n { v: Simd n Int }\n"
            "auto concept Any a {}\n"
            "concept Tag a { def tag(x: a): Int }\n"
            "instance Tag L2 { def tag(x) = 1 }\n"
            "instance Tag Int { def tag(x) = 0 }\n"
            "pub verified def (Tag n, Any (Pack n), Any b, Any c, Any d) => probe(y: n, xb: b, xc: c, xd: d): Int\n"
            "    ensures r -> r == 0\n"
            "= tag(y)\n"
            "def main(): Void = ()\n"
        )
        rc66, j66, _ = verify_src(r6_p1_3_pack, "probe")
        assert rc66 != 0 and j66["failed"] == 1 and j66["proved"] == 0 and j66["unknown"] == 0, j66
        assert [o["fn"] for o in j66["obligations"]] == ["probe_L2_Int_Int_Int"], j66

        r6_p1_3_carray = (
            "auto concept Any a {}\n"
            "concept Tag a { def tag(x: a): Int }\n"
            "instance Tag N4 { def tag(x) = 1 }\n"
            "instance Tag Int { def tag(x) = 0 }\n"
            "pub verified def (Tag n, Any (CArray n Int), Any b, Any c, Any d) => probe(y: n, xb: b, xc: c, xd: d): Int\n"
            "    ensures r -> r == 0\n"
            "= tag(y)\n"
            "def main(): Void = ()\n"
        )
        rc67, j67, _ = verify_src(r6_p1_3_carray, "probe", ["--freestanding"])
        assert rc67 != 0 and j67["failed"] == 1 and j67["proved"] == 0 and j67["unknown"] == 0, j67
        assert [o["fn"] for o in j67["obligations"]] == ["probe_N4_Int_Int_Int"], j67

        # 26. R6 P1-4: Partially concrete `Simd n a` rejects invalid lane `Simd Int a` immediately in both instance orders
        r6_p1_4 = (
            "auto concept Any a {}\n"
            "concept Tag a { def tag(x: a): Int }\n"
            "instance Tag L2 { def tag(x) = 1 }\n"
            "instance Tag Int { def tag(x) = 0 }\n"
            "pub verified def (Tag n, Any b, Any c, Any d) => probe(x: Simd n a, y: n, xb: b, xc: c, xd: d): Int\n"
            "    ensures r -> r == 0\n"
            "= tag(y)\n"
            "def main(): Void = ()\n"
        )
        for src_v in [
            r6_p1_4,
            r6_p1_4.replace(
                "instance Tag L2 { def tag(x) = 1 }\ninstance Tag Int { def tag(x) = 0 }\n",
                "instance Tag Int { def tag(x) = 0 }\ninstance Tag L2 { def tag(x) = 1 }\n",
            ),
        ]:
            rc_t, j_t, _ = verify_src(src_v, "probe")
            assert rc_t != 0 and j_t["failed"] == 1 and j_t["proved"] == 0 and j_t["unknown"] == 0, j_t
            assert [o["fn"] for o in j_t["obligations"]] == ["probe_L2_Int_Int_Int_Int"], j_t
            rc_p, j_p, _ = verify_src(src_v.replace("r == 0", "r == 1"), "probe")
            assert rc_p == 0 and j_p["proved"] == 1 and j_p["failed"] == 0 and j_p["unknown"] == 0, j_p

        # 27. R6 P1-5: Nested `CArray n (CArray n Int)` > 1 GiB must backtrack from `N65536` to `N4` in both instance orders
        r6_p1_5 = (
            "concept Tag a { def tag(x: a): Int }\n"
            "instance Tag N4 { def tag(x) = 1 }\n"
            "instance Tag N65536 { def tag(x) = 0 }\n"
            "pub verified def (Tag n) => probe(x: CArray n (CArray n Int), y: n): Int\n"
            "    ensures r -> r == 0\n"
            "= tag(y)\n"
            "def main(): Void = ()\n"
        )
        for src_v in [
            r6_p1_5,
            r6_p1_5.replace(
                "instance Tag N4 { def tag(x) = 1 }\ninstance Tag N65536 { def tag(x) = 0 }\n",
                "instance Tag N65536 { def tag(x) = 0 }\ninstance Tag N4 { def tag(x) = 1 }\n",
            ),
        ]:
            rc_t, j_t, _ = verify_src(src_v, "probe", ["--freestanding"])
            assert rc_t != 0 and j_t["failed"] == 1 and j_t["proved"] == 0 and j_t["unknown"] == 0, j_t
            assert [o["fn"] for o in j_t["obligations"]] == ["probe_N4"], j_t
            rc_p, j_p, _ = verify_src(src_v.replace("r == 0", "r == 1"), "probe", ["--freestanding"])
            assert rc_p == 0 and j_p["proved"] == 1 and j_p["failed"] == 0 and j_p["unknown"] == 0, j_p

        # Explicit oversized witness still errors with 1 GiB diagnostic in both `check` and `verify`
        idx[0] += 1
        p_big_wit = td / f"ac_big_wit_{idx[0]}.sdr"
        p_big_wit.write_text(r6_p1_5 + "def witness(x: CArray N65536 (CArray N65536 Int), y: N65536): Int = probe(x, y)\n")
        r_big_chk = run([sidra, "check", "--freestanding", "--no-project", "--no-cache", str(p_big_wit)])
        assert r_big_chk.returncode != 0 and "1 GiB" in (r_big_chk.stderr + r_big_chk.stdout), (
            f"expected 1 GiB error in check:\n{r_big_chk.stdout}\n{r_big_chk.stderr}"
        )
        r_big_ver = run([
            sidra, "verify", "--freestanding", "--no-project", "--no-cache",
            "--solver", z3_bin, "--fn", "probe", "--json", str(p_big_wit),
        ])
        assert r_big_ver.returncode != 0 and "1 GiB" in (r_big_ver.stderr + r_big_ver.stdout), (
            f"expected 1 GiB error in verify:\n{r_big_ver.stdout}\n{r_big_ver.stderr}"
        )

        print("PASS [auto_concept_seeding]: all 82 verified polymorphic auto-concept, InstAuto, HKT, pruning & layout regressions passed")


def main() -> int:
    if len(sys.argv) < 2:
        print("usage: test_verify.py <sidra-bin>", file=sys.stderr)
        return 2
    sidra = sys.argv[1]
    runtime = os.environ.get("SIDRA_RUNTIME", "./build/libsidra_runtime.a")
    repo_root = Path(__file__).resolve().parent.parent
    sidra_abs = str(Path(sidra).resolve())
    runtime_abs = str(Path(runtime).resolve())

    default_jobs = max(1, min((os.cpu_count() or 2) // 2, 4))
    jobs = max(1, int(os.environ.get("SIDRA_VERIFY_JOBS") or default_jobs))

    z3_bin = shutil.which("z3")
    if not z3_bin:
        _run_m1(sidra, sidra_abs, runtime, runtime_abs, repo_root)
        print("SKIP [smt_verify]: z3 not installed in PATH")
        return 0

    stdlib_files = sorted(
        list((repo_root / "stdlib" / "std").glob("*.sdr"))
        + list((repo_root / "stdlib" / "sys").glob("*.sdr"))
    )

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        futs = [
            pool.submit(_run_shared_calls, sidra, z3_bin),
            pool.submit(_run_auto_concept_seeding, sidra, z3_bin),
            pool.submit(_run_m1, sidra, sidra_abs, runtime, runtime_abs, repo_root),
            pool.submit(_run_m2, sidra, sidra_abs, runtime, runtime_abs, repo_root, z3_bin),
            pool.submit(_run_d1, sidra, sidra_abs, runtime, runtime_abs, repo_root, z3_bin),
            pool.submit(_run_d3_d4, sidra, sidra_abs, runtime, runtime_abs, repo_root, z3_bin),
            pool.submit(_run_e1_e8, sidra, sidra_abs, runtime, runtime_abs, repo_root, z3_bin),
            pool.submit(_run_e9_e18, sidra, sidra_abs, runtime, runtime_abs, repo_root, z3_bin),
            pool.submit(_run_e19_main, sidra, sidra_abs, runtime, runtime_abs, repo_root, z3_bin),
            pool.submit(_run_d2, sidra, runtime, repo_root),
        ]
        stdlib_futs = [
            pool.submit(_verify_one_stdlib, sidra, z3_bin, sf)
            for sf in stdlib_files
        ]
        for f in futs:
            f.result()
        for f in stdlib_futs:
            f.result()
        print("PASS [e19_verifier_precision_multimod_and_stdlib]")

    # Use the source file to select generic list functions as verification roots.
    nth = run([sidra, "verify", "--json", "--solver", z3_bin, str(repo_root / "stdlib/std/list.sdr"),
               "--fn", "listNth", "--fn", "dropPrefix"])
    assert nth.returncode == 0, (nth.stdout, nth.stderr)
    kinds = {o["kind"] for o in json.loads(nth.stdout)["obligations"] if o["status"] == "proved"}
    assert {"invariant_init", "invariant_preserve", "decreases", "requires", "ensures"} <= kinds, nth.stdout

    test_b1_tailrec_contract_loop(sidra, runtime)
    test_d1_param_pat_verify(sidra, z3_bin)
    test_stage1b_builtin_verify_collision(sidra, z3_bin)
    test_freestanding_runtime_verify(sidra, z3_bin, repo_root)
    test_ergonomics_break_invariant_soundness(sidra, z3_bin)

    return 0


def test_b1_tailrec_contract_loop(sidra: str, runtime: str) -> None:
    """B1 regression: direct self-tail-recursive functions run in O(1) stack under --dev and --contracts=check."""
    with tempfile.TemporaryDirectory(prefix="sidra_b1_tailrec_") as td:
        tmp = Path(td)
        ok_src = tmp / "b1_tailrec_ok.sdr"
        ok_src.write_text(
            "use std.str.{intToStr}\n"
            "use std.list.{listLen, listRev, listFold}\n"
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
            "    let n = listLen(xs);\n"
            "    let rev = listRev(xs);\n"
            "    let revLen = listLen(rev);\n"
            "    let tot = listFold(rev, 0, (acc: Int, _: Int) -> acc + 1);\n"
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
                import resource

                def _limit_stack_512k() -> None:
                    _, hard = resource.getrlimit(resource.RLIMIT_STACK)
                    lim = 512 * 1024 if hard == resource.RLIM_INFINITY or hard >= 512 * 1024 else hard
                    resource.setrlimit(resource.RLIMIT_STACK, (lim, hard))

                r_run = subprocess.run([str(bin_path)], capture_output=True, text=True, preexec_fn=_limit_stack_512k)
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
    """Stage 1B: `sidra verify std.actor` resolves deterministically to `<builtin>/std.actor` even when a local file `std.actor` exists."""
    with tempfile.TemporaryDirectory(prefix="sidra_s1b_verify_col_") as td:
        local_file = Path(td) / "std.actor"
        local_file.write_text(
            "pub verified def localMarker(x: Int): Int\n"
            "    ensures r -> r == x\n"
            "= x\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        sidra_abs = str(Path(sidra).resolve())
        r_mod = subprocess.run([sidra_abs, "verify", "--json", "--solver", z3_bin, "std.actor"], cwd=td, capture_output=True, text=True)
        assert r_mod.returncode == 0, f"verify std.actor failed: {r_mod.stdout}\n{r_mod.stderr}"
        p_mod = json.loads(r_mod.stdout)
        assert p_mod["file"] == "<builtin>/std.actor", f"expected <builtin>/std.actor, got {p_mod}"
        r_rel = subprocess.run([sidra_abs, "verify", "--json", "--solver", z3_bin, "./std.actor"], cwd=td, capture_output=True, text=True)
        assert r_rel.returncode == 0, f"verify ./std.actor failed: {r_rel.stdout}\n{r_rel.stderr}"
        p_rel = json.loads(r_rel.stdout)
        assert p_rel["file"] == "./std.actor" and p_rel["functions"] == 1 and p_rel["proved"] >= 1, f"unexpected ./std.actor result: {p_rel}"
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
            r_bdir = subprocess.run([sidra_abs, "verify", "--json", "--solver", z3_bin, "<builtin>/local_ok.sdr"], cwd=td, capture_output=True, text=True)
            assert r_bdir.returncode == 0, f"verify <builtin>/local_ok.sdr failed: {r_bdir.stdout}\n{r_bdir.stderr}"
            p_bdir = json.loads(r_bdir.stdout)
            assert p_bdir["functions"] == 1 and p_bdir["proved"] >= 1, f"expected disk <builtin>/local_ok.sdr to be verified, got {p_bdir}"
        print("PASS [stage1b_builtin_verify_collision]: `verify std.actor` resolves deterministically to <builtin>/std.actor while `./std.actor` and disk `<builtin>/local_ok.sdr` verify local functions")


def test_freestanding_runtime_verify(sidra: str, z3_bin: str, repo_root: Path) -> None:
    """Verify freestanding runtime pure arithmetic kernels and unsigned/UInt16 SMT soundness."""
    rt_src = str(repo_root / "runtime" / "src")
    sidra_abs = str(Path(sidra).resolve())

    # 1. Verify live freestanding runtime modules (`runtime.sdr` & `sys_fs.sdr`)
    r_rt = subprocess.run(
        [sidra_abs, "verify", "--freestanding", "--no-project", "--src-root", rt_src,
         "--json", "--solver", z3_bin, str(repo_root / "runtime" / "src" / "runtime.sdr")],
        capture_output=True, text=True,
    )
    assert r_rt.returncode == 0, f"freestanding runtime.sdr verify failed:\n{r_rt.stdout}\n{r_rt.stderr}"
    p_rt = json.loads(r_rt.stdout)
    assert p_rt["functions"] >= 17 and p_rt["proved"] >= 29 and p_rt["failed"] == 0 and p_rt["unknown"] == 0, (
        f"unexpected freestanding runtime.sdr verify summary: {p_rt}"
    )

    r_fs = subprocess.run(
        [sidra_abs, "verify", "--freestanding", "--no-project", "--src-root", rt_src,
         "--json", "--solver", z3_bin, str(repo_root / "runtime" / "src" / "sys_fs.sdr")],
        capture_output=True, text=True,
    )
    assert r_fs.returncode == 0, f"freestanding sys_fs.sdr verify failed:\n{r_fs.stdout}\n{r_fs.stderr}"
    p_fs = json.loads(r_fs.stdout)
    assert p_fs["functions"] >= 3 and p_fs["proved"] >= 4 and p_fs["failed"] == 0 and p_fs["unknown"] == 0, (
        f"unexpected freestanding sys_fs.sdr verify summary: {p_fs}"
    )

    # 2. Positive & negative soundness checks for __rtULt..__rtURem and UInt16
    with tempfile.TemporaryDirectory(prefix="sidra_fs_verify_") as td:
        ok_f = Path(td) / "fs_ok.sdr"
        ok_f.write_text(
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
            encoding="utf-8",
            newline="\n",
        )
        r_ok = subprocess.run(
            [sidra_abs, "verify", "--freestanding", "--no-project", "--json", "--solver", z3_bin, str(ok_f)],
            capture_output=True, text=True,
        )
        assert r_ok.returncode == 0, f"fs_ok verify failed:\n{r_ok.stdout}\n{r_ok.stderr}"
        p_ok = json.loads(r_ok.stdout)
        assert p_ok["functions"] == 5 and p_ok["proved"] >= 11 and p_ok["failed"] == 0 and p_ok["unknown"] == 0, (
            f"unexpected fs_ok summary: {p_ok}"
        )

        # Negative: unguarded __rtUDiv must fail implicit div_by_zero
        bad_div = Path(td) / "fs_bad_udiv.sdr"
        bad_div.write_text(
            "pub verified def badDiv(a: Int, b: Int): Int = __rtUDiv(a, b)\n",
            encoding="utf-8",
            newline="\n",
        )
        r_bdiv = subprocess.run(
            [sidra_abs, "verify", "--freestanding", "--no-project", "--solver", z3_bin, str(bad_div)],
            capture_output=True, text=True,
        )
        assert r_bdiv.returncode != 0, f"expected unguarded __rtUDiv to fail div_by_zero:\n{r_bdiv.stdout}\n{r_bdiv.stderr}"

        # Negative: unguarded __rtURem must fail implicit div_by_zero
        bad_rem = Path(td) / "fs_bad_urem.sdr"
        bad_rem.write_text(
            "pub verified def badRem(a: Int, b: Int): Int = __rtURem(a, b)\n",
            encoding="utf-8",
            newline="\n",
        )
        r_brem = subprocess.run(
            [sidra_abs, "verify", "--freestanding", "--no-project", "--solver", z3_bin, str(bad_rem)],
            capture_output=True, text=True,
        )
        assert r_brem.returncode != 0, f"expected unguarded __rtURem to fail div_by_zero:\n{r_brem.stdout}\n{r_brem.stderr}"

        # Negative (R1 P1 regression): unverified helper wrapping __rtUDiv/__rtURem must NOT unfold
        # into SMT-LIB2 total `bvudiv(x, 0) = -1` / `bvurem(x, 0) = x` and falsely prove caller postconditions
        bad_helper_div = Path(td) / "fs_bad_helper_udiv.sdr"
        bad_helper_div.write_text(
            "def quotient(x: Int, d: Int): Int = __rtUDiv(x, d)\n"
            "pub verified def caller(x: Int): Int\n"
            "    ensures r -> r == -1\n"
            "= quotient(x, 0)\n",
            encoding="utf-8",
            newline="\n",
        )
        r_bhdiv = subprocess.run(
            [sidra_abs, "verify", "--freestanding", "--no-project", "--solver", z3_bin, str(bad_helper_div)],
            capture_output=True, text=True,
        )
        assert r_bhdiv.returncode != 0, f"expected unverified __rtUDiv helper not to prove r == -1:\n{r_bhdiv.stdout}\n{r_bhdiv.stderr}"

        bad_helper_rem = Path(td) / "fs_bad_helper_urem.sdr"
        bad_helper_rem.write_text(
            "def remHelper(x: Int, d: Int): Int = __rtURem(x, d)\n"
            "pub verified def caller(x: Int): Int\n"
            "    ensures r -> r == x\n"
            "= remHelper(x, 0)\n",
            encoding="utf-8",
            newline="\n",
        )
        r_bhrem = subprocess.run(
            [sidra_abs, "verify", "--freestanding", "--no-project", "--solver", z3_bin, str(bad_helper_rem)],
            capture_output=True, text=True,
        )
        assert r_bhrem.returncode != 0, f"expected unverified __rtURem helper not to prove r == x:\n{r_bhrem.stdout}\n{r_bhrem.stderr}"

        # Negative (R2 P1 regression): callee `requires __rtUDiv(x, d) == -1` / `requires __rtURem(x, d) == x`
        # called with `d = 0` must fail BOTH `div_by_zero` AND `requires` (no SMT-LIB2 zero-divisor leak),
        # even when callee is not `verified`
        bad_req_div = Path(td) / "fs_bad_req_udiv.sdr"
        bad_req_div.write_text(
            "def callee(x: Int, d: Int): Int\n"
            "    requires __rtUDiv(x, d) == -1\n"
            "= x\n"
            "pub verified def caller(x: Int): Int = callee(x, 0)\n",
            encoding="utf-8",
            newline="\n",
        )
        r_breq = subprocess.run(
            [sidra_abs, "verify", "--freestanding", "--no-project", "--json", "--solver", z3_bin, str(bad_req_div)],
            capture_output=True, text=True,
        )
        assert r_breq.returncode != 0, f"expected callee requires __rtUDiv(x, 0) == -1 to be rejected:\n{r_breq.stdout}\n{r_breq.stderr}"
        p_breq = json.loads(r_breq.stdout)
        assert p_breq["proved"] == 0 and p_breq["failed"] >= 2, f"expected both div_by_zero and requires to fail: {p_breq}"

        bad_req_rem = Path(td) / "fs_bad_req_urem.sdr"
        bad_req_rem.write_text(
            "def callee(x: Int, d: Int): Int\n"
            "    requires __rtURem(x, d) == x\n"
            "= x\n"
            "pub verified def caller(x: Int): Int = callee(x, 0)\n",
            encoding="utf-8",
            newline="\n",
        )
        r_breq_rem = subprocess.run(
            [sidra_abs, "verify", "--freestanding", "--no-project", "--json", "--solver", z3_bin, str(bad_req_rem)],
            capture_output=True, text=True,
        )
        assert r_breq_rem.returncode != 0, f"expected callee requires __rtURem(x, 0) == x to be rejected:\n{r_breq_rem.stdout}\n{r_breq_rem.stderr}"
        p_breq_rem = json.loads(r_breq_rem.stdout)
        assert p_breq_rem["proved"] == 0 and p_breq_rem["failed"] >= 2, f"expected both div_by_zero and requires to fail: {p_breq_rem}"

        # Also check reflexive `requires __rtUDiv(x, d) == __rtUDiv(x, d)` with `d = 0`
        bad_req_refl = Path(td) / "fs_bad_req_udiv_refl.sdr"
        bad_req_refl.write_text(
            "def callee(x: Int, d: Int): Int\n"
            "    requires __rtUDiv(x, d) == __rtUDiv(x, d)\n"
            "= x\n"
            "pub verified def caller(x: Int): Int = callee(x, 0)\n",
            encoding="utf-8",
            newline="\n",
        )
        r_brefl = subprocess.run(
            [sidra_abs, "verify", "--freestanding", "--no-project", "--solver", z3_bin, str(bad_req_refl)],
            capture_output=True, text=True,
        )
        assert r_brefl.returncode != 0, f"expected reflexive requires __rtUDiv(x, 0) to fail div_by_zero:\n{r_brefl.stdout}\n{r_brefl.stderr}"

        # Also check unverified callee `ensures r -> r == __rtUDiv(x, 0)` does NOT let caller prove `r == -1`
        bad_ens_div = Path(td) / "fs_bad_ens_udiv.sdr"
        bad_ens_div.write_text(
            "def callee(x: Int): Int\n"
            "    ensures r -> r == __rtUDiv(x, 0)\n"
            "= 0\n"
            "pub verified def caller(x: Int): Int\n"
            "    ensures r -> r == -1\n"
            "= callee(x)\n",
            encoding="utf-8",
            newline="\n",
        )
        r_bens = subprocess.run(
            [sidra_abs, "verify", "--freestanding", "--no-project", "--solver", z3_bin, str(bad_ens_div)],
            capture_output=True, text=True,
        )
        assert r_bens.returncode != 0, f"expected unverified callee ensures __rtUDiv(x, 0) not to prove r == -1:\n{r_bens.stdout}\n{r_bens.stderr}"

        # Negative (R3 P2 regression): `assume(__rtUDiv(x, 0) == 1)` must check domain (`div_by_zero`)
        bad_assume_div = Path(td) / "fs_bad_assume_udiv.sdr"
        bad_assume_div.write_text(
            "pub verified def f(x: Int): Int\n"
            "    ensures r -> r == x\n"
            "= {\n"
            "    assume(__rtUDiv(x, 0) == 1);\n"
            "    x\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        r_bass = subprocess.run(
            [sidra_abs, "verify", "--freestanding", "--no-project", "--json", "--solver", z3_bin, str(bad_assume_div)],
            capture_output=True, text=True,
        )
        assert r_bass.returncode != 0, f"expected assume(__rtUDiv(x, 0) == 1) to fail div_by_zero:\n{r_bass.stdout}\n{r_bass.stderr}"
        p_bass = json.loads(r_bass.stdout)
        assert p_bass["failed"] >= 1, f"expected div_by_zero failure for bad assume: {p_bass}"

        # Positive (R3 P2 regression): guarded `assume(d != 0 && __rtUDiv(x, d) == 1)` checks domain and trusts predicate
        ok_assume_div = Path(td) / "fs_ok_assume_udiv.sdr"
        ok_assume_div.write_text(
            "pub verified def f(x: Int, d: Int): Int\n"
            "    ensures r -> r == 1\n"
            "= {\n"
            "    assume(d != 0 && __rtUDiv(x, d) == 1);\n"
            "    __rtUDiv(x, d)\n"
            "}\n",
            encoding="utf-8",
            newline="\n",
        )
        r_oass = subprocess.run(
            [sidra_abs, "verify", "--freestanding", "--no-project", "--json", "--solver", z3_bin, str(ok_assume_div)],
            capture_output=True, text=True,
        )
        assert r_oass.returncode == 0, f"expected guarded assume(__rtUDiv) to succeed:\n{r_oass.stdout}\n{r_oass.stderr}"
        p_oass = json.loads(r_oass.stdout)
        assert p_oass["failed"] == 0 and p_oass["unknown"] == 0 and p_oass["proved"] >= 3, f"unexpected ok_assume summary: {p_oass}"

        # Parity with Lean `multivariant_bidirectional_1gib_parity` (R3 P1):
        # exact 1 GiB `OneBlock(Block)` accepted; `Package(Block, UInt16)` and `OptBlock = Empty | Full(Block)` rejected
        one_block = Path(td) / "fs_one_block.sdr"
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
            p = Path(td) / nm
            p.write_text(body, encoding="utf-8", newline="\n")
            r_ovf = subprocess.run(
                [sidra_abs, "check", "--freestanding", "--no-project", str(p)],
                capture_output=True, text=True,
            )
            assert r_ovf.returncode != 0 and "1 GiB" in (r_ovf.stdout + r_ovf.stderr), (
                f"expected {nm} to fail freestanding 1 GiB check:\n{r_ovf.stdout}\n{r_ovf.stderr}"
            )

        # Negative: signed confusion (__rtULt(-1, 0) must be false, NOT true)
        bad_cmp = Path(td) / "fs_bad_ucmp.sdr"
        bad_cmp.write_text(
            "pub verified def badCmp(): Bool\n"
            "    ensures r -> r\n"
            "= __rtULt(-1, 0)\n",
            encoding="utf-8",
            newline="\n",
        )
        r_bcmp = subprocess.run(
            [sidra_abs, "verify", "--freestanding", "--no-project", "--solver", z3_bin, str(bad_cmp)],
            capture_output=True, text=True,
        )
        assert r_bcmp.returncode != 0, f"expected __rtULt(-1, 0) ensures r -> r to be refuted:\n{r_bcmp.stdout}\n{r_bcmp.stderr}"

        # Negative: UInt16 truncation loses high bits (cannot equal arbitrary Int x)
        bad_u16 = Path(td) / "fs_bad_u16.sdr"
        bad_u16.write_text(
            "pub verified def badU16(x: Int): Int\n"
            "    ensures r -> r == x\n"
            "= __rtU16ToInt(__rtIntToU16(x))\n",
            encoding="utf-8",
            newline="\n",
        )
        r_bu16 = subprocess.run(
            [sidra_abs, "verify", "--freestanding", "--no-project", "--solver", z3_bin, str(bad_u16)],
            capture_output=True, text=True,
        )
        assert r_bu16.returncode != 0, f"expected UInt16 unguarded round-trip to be refuted:\n{r_bu16.stdout}\n{r_bu16.stderr}"

        # Isolation: non-freestanding user ADT named `UInt16` still verifies cleanly as an ADT
        non_fs = Path(td) / "non_fs_u16_adt.sdr"
        non_fs.write_text(
            "data UInt16 { U16Val(Int) }\n"
            "pub verified def unwrap(u: UInt16): Int\n"
            "    ensures r -> match u { U16Val(v) -> r == v }\n"
            "= match u { U16Val(v) -> v }\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_nonfs = subprocess.run(
            [sidra_abs, "verify", "--no-project", "--json", "--solver", z3_bin, str(non_fs)],
            capture_output=True, text=True,
        )
        assert r_nonfs.returncode == 0, f"non-freestanding UInt16 ADT verify failed:\n{r_nonfs.stdout}\n{r_nonfs.stderr}"

    print(
        f"PASS [freestanding_runtime_verify]: runtime.sdr ({p_rt['functions']} fns, {p_rt['proved']} VCs) "
        f"& sys_fs.sdr ({p_fs['functions']} fns, {p_fs['proved']} VCs) proved + unsigned/UInt16 negative & isolation checks"
    )


def test_ergonomics_break_invariant_soundness(sidra: str, z3_bin: str) -> None:
    """PR #187 R1 regression: `break` reaches post-loop code so `invariant` MUST be preserved on `break`, while valid `break`/`?` verify."""
    with tempfile.TemporaryDirectory(prefix="sidra_r1_break_inv_") as td:
        tmp = Path(td)
        # Repro proof.sdr: x <- 1; break breaks invariant (@x == 0) and must NOT prove ensures r -> r == 0.
        bad_brk = tmp / "proof.sdr"
        bad_brk.write_text(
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
            encoding="utf-8",
            newline="\n",
        )
        r_bad = subprocess.run(
            [sidra, "verify", "--no-project", "--solver", z3_bin, str(bad_brk)],
            capture_output=True, text=True,
        )
        assert r_bad.returncode != 0 and "invariant" in (r_bad.stdout + r_bad.stderr), (
            f"expected break violating invariant to be rejected:\n{r_bad.stdout}\n{r_bad.stderr}"
        )

        # Valid break loop where invariant holds on break path & decreases holds on back-edge.
        ok_brk = tmp / "valid_break_verify.sdr"
        ok_brk.write_text(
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
            encoding="utf-8",
            newline="\n",
        )
        r_ok = subprocess.run(
            [sidra, "verify", "--no-project", "--json", "--solver", z3_bin, str(ok_brk)],
            capture_output=True, text=True,
        )
        assert r_ok.returncode == 0, f"validBreak verify failed:\n{r_ok.stdout}\n{r_ok.stderr}"

        # PR #187 R2 regression: `while ({ if (b) break; @i >= 0 }) decreases (@i)` must evaluate
        # the original condition BEFORE checking `decreases >= 0` (0 iterations when i = -1).
        vc_cond = tmp / "verifiedcond.sdr"
        vc_cond.write_text(
            "verified def loop(b: Bool): Void = {\n"
            "    let i = cell (-1);\n"
            "    while ({ if (b) break; @i >= 0 }) invariant (@i == -1) decreases (@i) { i <- @i - 1 }\n"
            "}\n"
            "verified def loopControl(b: Bool): Void = {\n"
            "    let i = cell (-1);\n"
            "    while ({ @i >= 0 }) invariant (@i == -1) decreases (@i) { i <- @i - 1 }\n"
            "}\n"
            "def main(): Void = { loop(false); loopControl(false) }\n",
            encoding="utf-8",
            newline="\n",
        )
        r_vc = subprocess.run(
            [sidra, "verify", "--no-project", "--json", "--solver", z3_bin, str(vc_cond)],
            capture_output=True, text=True,
        )
        assert r_vc.returncode == 0, f"verifiedcond verify failed:\n{r_vc.stdout}\n{r_vc.stderr}"

        # PR #187 R3 regressions:
        # 1. gate.sdr: cond sets i <- 2 and returns true, body sets i <- 3; decreases must fail (2 -> 3)
        gate_bad = tmp / "r3_gate.sdr"
        gate_bad.write_text(
            "verified def run(): Void = {\n"
            "    let i = cell 4;\n"
            "    while ({ if (@i < 0) continue; if (@i > 1) { i <- @i - 2; true } else false })\n"
            "        invariant (@i >= 0 && @i <= 4)\n"
            "        decreases (@i) { i <- @i + 1 }\n"
            "}\n"
            "def main(): Void = run()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_gate = subprocess.run(
            [sidra, "verify", "--no-project", "--json", "--solver", z3_bin, str(gate_bad)],
            capture_output=True, text=True,
        )
        assert r_gate.returncode != 0 and "decreases" in (r_gate.stdout + r_gate.stderr), (
            f"r3_gate must fail decreases check (2 -> 3), got:\n{r_gate.stdout}\n{r_gate.stderr}"
        )

        # 2. gatezero.sdr & contexit.sdr: decreases is only checked when cond evaluates to true (not continue/false)
        gate_zero = tmp / "r3_gatezero.sdr"
        gate_zero.write_text(
            "verified def run(b: Bool): Void\n"
            "    requires !b\n"
            "= {\n"
            "    let i = cell (-1);\n"
            "    while ({ if (b) continue; @i >= 0 }) invariant (@i == -1) decreases (@i) { i <- @i - 1 }\n"
            "}\n"
            "def main(): Void = run(false)\n",
            encoding="utf-8",
            newline="\n",
        )
        r_gz = subprocess.run(
            [sidra, "verify", "--no-project", "--json", "--solver", z3_bin, str(gate_zero)],
            capture_output=True, text=True,
        )
        assert r_gz.returncode == 0, f"r3_gatezero verify failed:\n{r_gz.stdout}\n{r_gz.stderr}"

        cont_exit = tmp / "r3_contexit.sdr"
        cont_exit.write_text(
            "verified def run(): Int = {\n"
            "    let i = cell 0;\n"
            "    while ({ if (@i < 2) { i <- @i + 1; continue }; false })\n"
            "        invariant (@i >= 0 && @i <= 2) decreases (0) { () };\n"
            "    @i\n"
            "}\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_ce = subprocess.run(
            [sidra, "verify", "--no-project", "--json", "--solver", z3_bin, str(cont_exit)],
            capture_output=True, text=True,
        )
        assert r_ce.returncode == 0, f"r3_contexit verify failed:\n{r_ce.stdout}\n{r_ce.stderr}"

        # 3. invhead.sdr & invheadcont.sdr: both must identically reject invariant after x <- 1; break in cond,
        # and a valid cond-break keeping invariant must still verify with post-loop ensures.
        for tag, cond_src in [
            ("r3_invhead", "{ x <- 1; break; true }"),
            ("r3_invheadcont", "{ if (b) continue; x <- 1; break; true }"),
        ]:
            ih_p = tmp / f"{tag}.sdr"
            ih_p.write_text(
                "verified def run(b: Bool): Int\n"
                "    requires !b\n"
                "= {\n"
                "    let x = cell 0;\n"
                f"    while ({cond_src}) invariant (@x == 0) {{ () }};\n"
                "    @x\n"
                "}\n"
                "def main(): Void = ()\n",
                encoding="utf-8",
                newline="\n",
            )
            r_ih = subprocess.run(
                [sidra, "verify", "--no-project", "--json", "--solver", z3_bin, str(ih_p)],
                capture_output=True, text=True,
            )
            assert r_ih.returncode != 0 and "invariant" in (r_ih.stdout + r_ih.stderr), (
                f"{tag} must fail invariant check, got:\n{r_ih.stdout}\n{r_ih.stderr}"
            )

        ih_ok = tmp / "r3_invhead_ok.sdr"
        ih_ok.write_text(
            "verified def run(b: Bool): Int\n"
            "    requires !b\n"
            "    ensures r -> r == 0\n"
            "= {\n"
            "    let x = cell 0;\n"
            "    while ({ if (b) continue; break; true }) invariant (@x == 0) { x <- 1 };\n"
            "    @x\n"
            "}\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_ih_ok = subprocess.run(
            [sidra, "verify", "--no-project", "--json", "--solver", z3_bin, str(ih_ok)],
            capture_output=True, text=True,
        )
        assert r_ih_ok.returncode == 0, f"r3_invhead_ok verify failed:\n{r_ih_ok.stdout}\n{r_ih_ok.stderr}"

        # PR #187 R4 regressions:
        # 1. measureproof vs measurecontrol: synthetic `.sdr_dec_*` must not shadow user `__sdr_dec_2`
        for tag, vname in [("r4_measureproof", "__sdr_dec_2"), ("r4_measurecontrol", "ordinary")]:
            mp = tmp / f"{tag}.sdr"
            mp.write_text(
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
                encoding="utf-8",
                newline="\n",
            )
            r_mp = subprocess.run(
                [sidra, "verify", "--no-project", "--json", "--solver", z3_bin, str(mp)],
                capture_output=True, text=True,
            )
            assert r_mp.returncode != 0 and "invariant" in (r_mp.stdout + r_mp.stderr), (
                f"{tag} must reject invariant violation (out <- 90), got:\n{r_mp.stdout}\n{r_mp.stderr}"
            )

        # 2. normalfalse vs falsecontrol: natural `cond == false` exit must NOT trigger invariant failure
        for tag, cond_src in [
            ("r4_normalfalse", "{ if (b) break; x <- 1; false }"),
            ("r4_falsecontrol", "{ x <- 1; false }"),
        ]:
            nf = tmp / f"{tag}.sdr"
            nf.write_text(
                "verified def run(b: Bool): Int\n"
                "    requires !b\n"
                "    ensures r -> r == 1\n"
                "= {\n"
                "    let x = cell 0;\n"
                f"    while ({cond_src}) invariant (@x == 0) {{ () }};\n"
                "    @x\n"
                "}\n"
                "def main(): Void = ()\n",
                encoding="utf-8",
                newline="\n",
            )
            r_nf = subprocess.run(
                [sidra, "verify", "--no-project", "--json", "--solver", z3_bin, str(nf)],
                capture_output=True, text=True,
            )
            assert r_nf.returncode == 0, f"{tag} verify failed:\n{r_nf.stdout}\n{r_nf.stderr}"

        # PR #187 R5 regressions: `$gs$inv_brk`, `$gs$dec_nonneg`, `$gs$dec_step` must NOT trigger
        # opaque havoc on unrelated outer `Cell` bindings (`frame.sdr`, `framemeasure.sdr`, & controls).
        for tag, body_hdr, loop_hdr in [
            ("r5_frame", "", "while ({ if (b) break; false }) invariant (true) { () }"),
            ("r5_framecontrol", "", "while ({ if (b) break; false }) { () }"),
            ("r5_framemeasure", "    requires !b\n", "while ({ if (b) continue; false }) invariant (true) decreases (0) { () }"),
            ("r5_framemeasurenodec", "    requires !b\n", "while ({ if (b) continue; false }) invariant (true) { () }"),
        ]:
            fp = tmp / f"{tag}.sdr"
            fp.write_text(
                "verified def savedFn(b: Bool): Int\n"
                f"{body_hdr}"
                "    ensures r -> r == 42\n"
                "= {\n"
                "    let saved = cell 42;\n"
                f"    {loop_hdr};\n"
                "    @saved\n"
                "}\n"
                "def main(): Void = ()\n",
                encoding="utf-8",
                newline="\n",
            )
            r_fp = subprocess.run(
                [sidra, "verify", "--no-project", "--json", "--solver", z3_bin, str(fp)],
                capture_output=True, text=True,
            )
            assert r_fp.returncode == 0, f"{tag} verify failed:\n{r_fp.stdout}\n{r_fp.stderr}"

        # PR #187 R6 negative control: when a tracked Cell IS modified inside loop condition,
        # stale postcondition must still be rejected (`framewrite.sdr`).
        fw = tmp / "r6_framewrite.sdr"
        fw.write_text(
            "verified def savedWrite(b: Bool): Int\n"
            "    ensures r -> r == 42\n"
            "= {\n"
            "    let s = cell 42;\n"
            "    while ({ if (b) { s <- 41; break }; false }) invariant (true) { () };\n"
            "    @s\n"
            "}\n"
            "def main(): Void = ()\n",
            encoding="utf-8",
            newline="\n",
        )
        r_fw = subprocess.run(
            [sidra, "verify", "--no-project", "--json", "--solver", z3_bin, str(fw)],
            capture_output=True, text=True,
        )
        assert r_fw.returncode != 0, f"r6_framewrite unexpectedly passed verify:\n{r_fw.stdout}\n{r_fw.stderr}"
    print("PASS [ergonomics_break_invariant_soundness]: break/cond-break/continue invariant & decreases soundness verified")


if __name__ == "__main__":
    raise SystemExit(main())

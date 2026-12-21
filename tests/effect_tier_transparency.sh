#!/bin/sh
# PR E: Performance Tier Transparency
# Covers:
# 1. Single-source AST tier & promotion reason classification + LSP Hover & Inlay Hints
#    (match ... effect arms L1/L2-Abort/L3-Fiber/L3-CPS, reify L2-Lexical/L2-Abort/L3-CPS,
#    boundary Tier A L2-Lexical vs Tier B L2-Abort, arm order independence)
# 2. Whole-program post-specialization report (`--report-effects` & `--report-effects=json`,
#    concrete instances, Fiber->CPS context promotion, budget_fallback, SIDRA_JOBS=1 vs 4
#    byte-for-byte determinism, warm-cache replay, JS target report)
# 3. Reusable warning/lint infrastructure (`-W`, `-Wno-`, `-D`, `sidra.toml [lints]`)
#    covering existing (`deprecated`, `style`, `unused-result`) + new (`effect-accidental-l3`,
#    `effect-l3`), check-cache isolation, shadowing safety, and zero-regression on compiler/stdlib.
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
PYTHON="${SIDRA_TEST_PYTHON:-${PYTHON:-}}"
if [ -z "$PYTHON" ]; then
    if command -v python3 >/dev/null 2>&1 && python3 --version >/dev/null 2>&1; then
        PYTHON="python3"
    else
        PYTHON="python"
    fi
fi

TEST_DIR="$(cd "$(dirname "$0")" && pwd)"
"$PYTHON" - "$SIDRA_BIN" "$SIDRA_RUNTIME" "$TEST_DIR" << 'PYEOF'
import contextlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

sidra_bin = os.path.abspath(sys.argv[1])
sidra_rt = os.path.abspath(sys.argv[2])
test_dir = os.path.abspath(sys.argv[3])
sys.path.insert(0, test_dir)
from test_lsp import LspClient as BaseLspClient  # noqa: E402


class LspClient(BaseLspClient):
    def __init__(self, cwd: str) -> None:
        super().__init__(sidra_bin, cwd)

    def __enter__(self) -> "LspClient":
        return self

    def __exit__(self, exc_type, exc, tb) -> None:
        if self.proc.poll() is None:
            self.proc.terminate()
            try:
                self.proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait(timeout=5)


def run_cmd(args: list[str], cwd: Path, env_extra: dict[str, str] | None = None) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["SIDRA_RUNTIME"] = sidra_rt
    if env_extra:
        env.update(env_extra)
    return subprocess.run(
        [sidra_bin] + args,
        cwd=str(cwd),
        env=env,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
    )


def find_pos(src: str, needle: str, occurrence: int = 0) -> tuple[int, int]:
    start = 0
    idx = -1
    for _ in range(occurrence + 1):
        idx = src.find(needle, start)
        assert idx >= 0, f"could not find {needle!r} (occ={occurrence})"
        start = idx + 1
    line = src.count("\n", 0, idx)
    col = idx - (src.rfind("\n", 0, idx) + 1)
    return (line, col)


checks = 0
def ok(msg: str) -> None:
    global checks
    checks += 1


with tempfile.TemporaryDirectory(prefix="sidra_eff_tier_") as td:
    root = Path(td)
    cache_dir = root / "cache"
    cache_dir.mkdir()
    base_env = {"SIDRA_CACHE_DIR": str(cache_dir)}

    # =========================================================================
    # 1. LSP Hover & Inlay Hints (O(AST), zero monomorphization)
    # =========================================================================
    lsp_dir = root / "lsp_proj"
    (lsp_dir / "src").mkdir(parents=True)
    (lsp_dir / "sidra.toml").write_text('name = "lsp_proj"\nversion = "0.1.0"\n', encoding="utf-8")

    lsp_src = """use std.eff.{State, Fail, Yield, Choice, Missing}
use std.result.{Result, Ok, Err}
use std.option.{Option, Some, None}
use std.list.{listAppend, listMap, listLen}
use std.control.forEach

def hL1(f: () -> Int / State Int): Int =
    match f() {
        v -> v,
        effect State.get() -> resume(1),
        effect State.put(_) -> resume(()),
    }

def hL1Swapped(f: () -> Int / State Int): Int =
    match f() {
        v -> v,
        effect State.put(_) -> resume(()),
        effect State.get() -> resume(1),
    }

def hL2Abort(f: () -> Int / Fail String): Result Int String =
    match f() {
        v -> Ok(v),
        effect Fail.fail(e) -> Err(e),
    }

def hL3Explicit(f: () -> Int / Yield Int): Int =
    match f() {
        v -> v,
        effect Yield.yield(x), k -> resumeWith(k, ()),
    }

def hL3Accidental(f: () -> Int / State Int): Int =
    match f() {
        v -> v,
        effect State.get() -> {
            let r = resume(1);
            r + 1
        },
        effect State.put(_) -> resume(()),
    }

def hL3MultiChoice(f: () -> Int / Choice): List Int =
    match f() {
        v -> [v],
        effect Choice.flip() -> listAppend(resume(true), resume(false)),
        effect Choice.empty() -> Nil,
    }

def hL3MultiClosure(f: () -> Int / Choice): Int =
    match f() {
        v -> v,
        effect Choice.flip() -> listLen(listMap([true, false], b -> resume(b))),
        effect Choice.empty() -> 0,
    }

def hL3MultiExplicit(f: () -> Int / Yield Int): Int =
    match f() {
        v -> v,
        effect Yield.yield(x), multi k -> resumeWith(k, ()) + resumeWith(k, ()),
    }

def useReifyLexicalRes(bad: Bool): Result Int String =
    reify {
        if (bad) Fail.fail("oops");
        42
    }

def failHelper(): Int / Fail String = Fail.fail("from_helper")

def useReifyAbortRes(): Result Int String =
    reify {
        failHelper() + 1
    }

def useReifyLexicalTry(r: Result Int String): Result Int String =
    reify {
        let v = r?;
        v + 1
    }

def useReifyLexicalOpt(bad: Bool): Option Int =
    reify {
        if (bad) Missing.missing();
        7
    }

def useReifyList(): List Int =
    reify {
        let x = [1, 2]?;
        x * 10
    }

def useBoundaryLexical(x: Int): Int =
    boundary done {
        if (x < 0) exit done 0;
        x + 1
    }

def useBoundaryAbort(xs: List Int): Int =
    boundary done {
        forEach(xs, x -> if (x < 0) exit done (-1));
        1
    }
"""
    lsp_file = lsp_dir / "src" / "main.sdr"
    lsp_file.write_text(lsp_src, encoding="utf-8")

    with LspClient(str(lsp_dir)) as client:
        uri = lsp_file.as_uri()
        init_resp = client.request("initialize", {"rootUri": lsp_dir.as_uri(), "capabilities": {}})
        assert "result" in init_resp, init_resp
        client.notify_raw("initialized", {})
        client.notify_raw("textDocument/didOpen", {
            "textDocument": {"uri": uri, "languageId": "sidra", "version": 1, "text": lsp_src},
        })
        client.sync()
        diags = []
        for n in client.notifications:
            if n.get("method") == "textDocument/publishDiagnostics" and n.get("params", {}).get("uri") == uri:
                diags = n["params"].get("diagnostics", [])
        # Default check should warn ONLY on hL3Accidental (effect-accidental-l3)
        diag_msgs = [d.get("message", "") for d in diags]
        assert any("effect-accidental-l3" in m or "accidentally promotes" in m for m in diag_msgs), f"expected accidental-l3 diag in LSP: {diag_msgs}"
        assert all(d.get("severity") == 2 for d in diags), f"expected only warning severity in LSP: {diags}"
        ok("lsp_default_accidental_l3_warning")

        def hover_at(needle: str, occ: int = 0) -> str:
            ln, col = find_pos(lsp_src, needle, occ)
            resp = client.request("textDocument/hover", {
                "textDocument": {"uri": uri},
                "position": {"line": ln, "character": col},
            })
            res = resp.get("result")
            assert res is not None and "contents" in res, f"missing hover at {needle!r}: {resp}"
            return res["contents"]["value"]

        # L1 hover + swapped arm order independence
        h1 = hover_at("State.get()", 0)
        assert "L1 (Tail-Resumptive)" in h1 and "Runtime Cost" in h1 and "Promotion Reason" in h1, h1
        h1_swap = hover_at("State.get()", 1)
        assert "L1 (Tail-Resumptive)" in h1_swap, h1_swap
        ok("lsp_hover_l1_and_order_independence")

        # L2-Abort hover
        h2 = hover_at("Fail.fail", 0)
        assert "L2-Abort" in h2 and "aborts without calling 'resume'" in h2, h2
        ok("lsp_hover_l2_abort")

        # L3-Fiber explicit `, k` hover
        h3e = hover_at("Yield.yield(x), k")
        assert "L3-Fiber" in h3e and "explicit continuation binder" in h3e, h3e
        ok("lsp_hover_l3_explicit")

        # L3-Fiber accidental implicit `resume` hover
        h3a = hover_at("State.get()", 2)
        assert "L3-Fiber" in h3a and "non-tail 'resume' inside 'let' binding" in h3a, h3a
        ok("lsp_hover_l3_accidental_reason")

        # L3-CPS multi-shot implicit, closure capture, and explicit `, multi k`
        h3m = hover_at("Choice.flip()", 0)
        assert "L3-CPS" in h3m and "called multiple times" in h3m, h3m
        h3mc = hover_at("Choice.flip()", 1)
        assert "L3-CPS" in h3mc and "captured in closure" in h3mc, h3mc
        h3me = hover_at("Yield.yield(x), multi k")
        assert "L3-CPS" in h3me and "explicit ', multi k'" in h3me, h3me
        ok("lsp_hover_l3_cps_witnesses")

        # Reify hover: L2-Lexical vs L2-Abort vs L3-CPS
        hr_lex = hover_at("reify {", 0)
        assert "L2-Lexical" in hr_lex and "fused into lexical L2 boundary" in hr_lex, hr_lex
        hr_ab = hover_at("reify {", 1)
        assert "L2-Abort" in hr_ab and "L2 abortive 'Fail' handler" in hr_ab, hr_ab
        hr_try_lex = hover_at("reify {", 2)
        assert "L2-Lexical" in hr_try_lex and "fused into lexical L2 boundary" in hr_try_lex, hr_try_lex
        hr_opt = hover_at("reify {", 3)
        assert "L2-Lexical" in hr_opt and "fused into lexical L2 boundary" in hr_opt, hr_opt
        hr_list = hover_at("reify {", 4)
        assert "L3-CPS" in hr_list and "multi-shot 'Choice'" in hr_list, hr_list
        ok("lsp_hover_reify_tiers")

        # Boundary hover: Tier A L2-Lexical vs Tier B L2-Abort
        hb_lex = hover_at("boundary done", 0)
        assert "L2-Lexical" in hb_lex and "non-escaping lexical boundary" in hb_lex, hb_lex
        hb_ab = hover_at("boundary done", 1)
        assert "L2-Abort" in hb_ab and "label captured in closure" in hb_ab, hb_ab
        ok("lsp_hover_boundary_tiers")

        # Inlay Hints: suppress L1 & L2-Lexical; highlight L2 abort / L3 fiber / L3 multi-shot CPS
        total_lines = lsp_src.count("\n") + 1
        hints_resp = client.request("textDocument/inlayHint", {
            "textDocument": {"uri": uri},
            "range": {"start": {"line": 0, "character": 0}, "end": {"line": total_lines, "character": 0}},
        })
        hints = hints_resp.get("result")
        assert isinstance(hints, list), f"expected inlay hint list: {hints}"
        tier_hints = [(h["position"]["line"], h["label"], h.get("tooltip", "")) for h in hints if "/* " in h.get("label", "")]
        by_line: dict[int, list[str]] = {}
        for ln, lbl, _ in tier_hints:
            by_line.setdefault(ln, []).append(lbl)

        l1_line = find_pos(lsp_src, "def hL1(")[0]
        l1_end = find_pos(lsp_src, "def hL1Swapped(")[0]
        assert all(not (l1_line <= ln < l1_end) for ln, _, _ in tier_hints), f"L1 handler should have zero tier inlay hints: {tier_hints}"

        reify_lex_line = find_pos(lsp_src, "reify {", 0)[0]
        assert reify_lex_line not in by_line, f"L2-Lexical reify should be suppressed: {by_line.get(reify_lex_line)}"

        reify_ab_line = find_pos(lsp_src, "reify {", 1)[0]
        assert any("L2 abort" in l for l in by_line.get(reify_ab_line, [])), f"L2-Abort reify missing hint: {by_line}"

        reify_list_line = find_pos(lsp_src, "reify {", 4)[0]
        assert any("L3 multi-shot CPS" in l for l in by_line.get(reify_list_line, [])), f"L3-CPS reify missing hint: {by_line}"

        bnd_lex_line = find_pos(lsp_src, "boundary done", 0)[0]
        assert bnd_lex_line not in by_line, f"Tier A boundary should be suppressed: {by_line.get(bnd_lex_line)}"

        bnd_ab_line = find_pos(lsp_src, "boundary done", 1)[0]
        assert any("L2 abort" in l for l in by_line.get(bnd_ab_line, [])), f"Tier B boundary missing hint: {by_line}"

        l3_arm_line = find_pos(lsp_src, "effect Yield.yield(x), k")[0]
        assert any("L3 fiber" in l for l in by_line.get(l3_arm_line, [])), f"L3 fiber arm missing hint: {by_line}"

        l3_cps_arm_line = find_pos(lsp_src, "effect Choice.flip()", 0)[0]
        assert any("L3 multi-shot CPS" in l for l in by_line.get(l3_cps_arm_line, [])), f"L3 CPS arm missing hint: {by_line}"
        ok("lsp_inlay_hints_suppression_and_highlights")

    # =========================================================================
    # 2. Whole-Program `--report-effects` & `--report-effects=json`
    #    (instances, Fiber->CPS promotion, budget_fallback, SIDRA_JOBS=1 vs 4)
    # =========================================================================
    rep_dir = root / "rep_proj"
    rep_dir.mkdir()
    rep_src = """use std.eff.{State, Fail, Yield, Choice, runState, runFail, collectYield, runChoice}
use std.list.listLen

effect AskFiber {
    def fetch(): Int,
}

def runAskFiber(f: () -> Int / AskFiber): Int =
    match f() {
        v -> v,
        effect AskFiber.fetch(), k -> resumeWith(k, 7),
    }

def yieldUnderChoice(): Int / Choice = {
    let ys = collectYield(() -> {
        let b = Choice.flip();
        if (b) Yield.yield("hi") else Yield.yield("lo")
    });
    listLen(ys)
}

def main(): Int = {
    let (a, _) = runState(10, () -> { State.put(State.get() + 5); State.get() });
    let _ = runFail(() -> { if (a < 0) Fail.fail("neg"); a });
    let f1 = runAskFiber(() -> AskFiber.fetch() + 1);
    let cs = runChoice(() -> yieldUnderChoice());
    a + f1 + listLen(cs)
}
"""
    rep_file = rep_dir / "report_demo.sdr"
    rep_file.write_text(rep_src, encoding="utf-8")
    out_bin = rep_dir / "report_demo_bin"

    # Run with SIDRA_JOBS=1 and SIDRA_JOBS=4 for text & json determinism
    r_txt_1 = run_cmd(["build", "--no-cache", "--report-effects", "-o", str(out_bin), str(rep_file)], rep_dir, {**base_env, "SIDRA_JOBS": "1"})
    assert r_txt_1.returncode == 0, f"report-effects text failed: {r_txt_1.stderr}"
    r_txt_4 = run_cmd(["build", "--no-cache", "--report-effects", "-o", str(out_bin), str(rep_file)], rep_dir, {**base_env, "SIDRA_JOBS": "4"})
    assert r_txt_4.returncode == 0, f"report-effects text jobs=4 failed: {r_txt_4.stderr}"
    assert r_txt_1.stdout == r_txt_4.stdout, f"text report nondeterministic:\n1:\n{r_txt_1.stdout}\n4:\n{r_txt_4.stdout}"
    assert "Effect Report (" in r_txt_1.stdout and "budget_fallback: false" in r_txt_1.stdout, r_txt_1.stdout
    assert "Promoted Handlers:" in r_txt_1.stdout and "L3-Fiber -> L3-CPS" in r_txt_1.stdout, r_txt_1.stdout
    ok("report_effects_text_and_jobs_determinism")

    r_json_1 = run_cmd(["build", "--no-cache", "--report-effects=json", "-o", str(out_bin), str(rep_file)], rep_dir, {**base_env, "SIDRA_JOBS": "1"})
    assert r_json_1.returncode == 0, f"report-effects json failed: {r_json_1.stderr}"
    r_json_4 = run_cmd(["build", "--no-cache", "--report-effects=json", "-o", str(out_bin), str(rep_file)], rep_dir, {**base_env, "SIDRA_JOBS": "4"})
    assert r_json_4.returncode == 0, f"report-effects json jobs=4 failed: {r_json_4.stderr}"
    assert r_json_1.stdout == r_json_4.stdout, f"json report nondeterministic:\n1:\n{r_json_1.stdout}\n4:\n{r_json_4.stdout}"

    jrep = json.loads(r_json_1.stdout.strip())
    assert jrep["budget_fallback"] is False and jrep["spec_budget_limit"] == 4096, jrep
    inst_pairs = {(i["effect"], tuple(i["targs"]), i["tier"]) for i in jrep["instances"]}
    assert ("std.eff.State", ("Int",), "L1") in inst_pairs, inst_pairs
    assert ("std.eff.Fail", ("String",), "L2") in inst_pairs, inst_pairs
    assert ("AskFiber", (), "L3-Fiber") in inst_pairs, inst_pairs
    assert ("std.eff.Choice", (), "L3-CPS") in inst_pairs, inst_pairs
    assert ("std.eff.Yield", ("String",), "L3-CPS") in inst_pairs, inst_pairs
    proms = jrep["promoted_handlers"]
    assert any(
        p["effect"] == "std.eff.Yield" and p["targs"] == ["String"]
        and p["local_tier"] == "L3-Fiber" and p["final_tier"] == "L3-CPS"
        for p in proms
    ), f"expected Yield [String] Fiber->CPS promotion: {proms}"
    ok("report_effects_json_instances_and_promotion")

    # Warm-cache replay must still emit `--report-effects=json`
    r_json_warm = run_cmd(["build", "--report-effects=json", "-o", str(out_bin), str(rep_file)], rep_dir, base_env)
    assert r_json_warm.returncode == 0 and r_json_warm.stdout == r_json_1.stdout, f"warm cache swallowed report: {r_json_warm.stdout!r}"
    ok("report_effects_warm_cache_replay")

    # Pure program emits valid empty report
    pure_file = rep_dir / "pure_only.sdr"
    pure_file.write_text("def main(): Int = 42\n", encoding="utf-8")
    r_pure = run_cmd(["build", "--no-cache", "--report-effects=json", "-o", str(rep_dir / "pure_bin"), str(pure_file)], rep_dir, base_env)
    assert r_pure.returncode == 0, r_pure.stderr
    jpure = json.loads(r_pure.stdout.strip())
    assert jpure["instances"] == [] and jpure["promoted_handlers"] == [] and jpure["budget_fallback"] is False, jpure
    ok("report_effects_pure_program")

    # JS target report (all L3 effects promoted to L3-CPS on JS backend)
    r_js = run_cmd(["build", "--no-cache", "--target", "js", "--report-effects=json", "-o", str(rep_dir / "report_demo.mjs"), str(rep_file)], rep_dir, base_env)
    assert r_js.returncode == 0, r_js.stderr
    jjs = json.loads(r_js.stdout.strip())
    js_inst = {(i["effect"], tuple(i["targs"]), i["tier"]) for i in jjs["instances"]}
    assert ("AskFiber", (), "L3-CPS") in js_inst, js_inst
    ok("report_effects_js_target")

    # =========================================================================
    # 3. Reusable `-W` / `-Wno-` / `-D` Lint Flags, Effect Lints & `sidra.toml [lints]`
    # =========================================================================
    lint_dir = root / "lint_proj"
    lint_dir.mkdir()

    # 3a. Accidental L3 vs explicit `, k` vs multi-shot vs shadowing `resume`
    acc_file = lint_dir / "accidental_l3.sdr"
    acc_file.write_text("""use std.eff.{State, Yield, Choice}
use std.list.listAppend

def accidental(f: () -> Int / State Int): Int =
    match f() {
        v -> v,
        effect State.get() -> {
            let r = resume(1);
            r + 1
        },
        effect State.put(_) -> resume(()),
    }

def explicitOneShot(f: () -> Int / Yield Int): Int =
    match f() {
        v -> v,
        effect Yield.yield(_), k -> resumeWith(k, ()),
    }

def multiShotImplicit(f: () -> Int / Choice): List Int =
    match f() {
        v -> [v],
        effect Choice.flip() -> listAppend(resume(true), resume(false)),
        effect Choice.empty() -> Nil,
    }

def shadowedResume(f: () -> Int / State Int): Int =
    match f() {
        v -> v,
        effect State.get() -> {
            let resume = (x: Int) -> x + 1;
            let a = resume(1);
            a + 2
        },
        effect State.put(_) -> resume(()),
    }

def main(): Int = 0
""", encoding="utf-8")

    # Default: warns ONLY once (on `accidental`), silent on explicit `, k`, multi-shot, and shadowed `resume`
    rc_def = run_cmd(["check", "--json", str(acc_file)], lint_dir, base_env)
    assert rc_def.returncode == 0, rc_def.stdout + rc_def.stderr
    jdef = json.loads(rc_def.stdout.strip())
    assert jdef["ok"] is True and len(jdef["warnings"]) == 1, jdef
    assert "warning[effect-accidental-l3]" in jdef["warnings"][0], jdef["warnings"]
    ok("lint_default_accidental_l3_only_no_false_positives")

    # `-Wno-effect-accidental-l3` suppresses it (and must not hit stale check cache!)
    rc_no = run_cmd(["check", "--json", "-Wno-effect-accidental-l3", str(acc_file)], lint_dir, base_env)
    assert rc_no.returncode == 0, rc_no.stdout + rc_no.stderr
    jno = json.loads(rc_no.stdout.strip())
    assert jno["ok"] is True and len(jno["warnings"]) == 0, jno
    ok("lint_wno_effect_accidental_l3_and_cache_isolation")

    # `-Deffect-accidental-l3` promotes to error in both `check --json` and `build`
    rc_deny = run_cmd(["check", "--json", "-Deffect-accidental-l3", str(acc_file)], lint_dir, base_env)
    assert rc_deny.returncode == 1, rc_deny.stdout + rc_deny.stderr
    jdeny = json.loads(rc_deny.stdout.strip())
    assert jdeny["ok"] is False and any("error[effect-accidental-l3]" in e for e in jdeny["errors"]), jdeny

    rb_deny = run_cmd(["build", "-Deffect-accidental-l3", "-o", str(lint_dir / "acc_bin"), str(acc_file)], lint_dir, base_env)
    assert rb_deny.returncode != 0 and "error[effect-accidental-l3]" in rb_deny.stderr, rb_deny.stderr
    ok("lint_deny_effect_accidental_l3_check_and_build")

    # `-Weffect-l3` warns on explicit `, k`, multi-shot, accidental, and `reify` on `List`, NOT on L1/L2
    l3_file = lint_dir / "l3_cases.sdr"
    l3_file.write_text("""use std.eff.{State, Fail, Yield, Choice}
use std.result.{Result, Ok, Err}
use std.list.listAppend

def cleanL1(f: () -> Int / State Int): Int =
    match f() {
        effect State.get() -> resume(0),
        effect State.put(_) -> resume(()),
    }

def cleanL2Reify(b: Bool): Result Int String =
    reify {
        if (b) Fail.fail("err");
        1
    }

def explicitL3(f: () -> Int / Yield Int): Int =
    match f() {
        effect Yield.yield(_), k -> resumeWith(k, ()),
    }

def reifyL3(): List Int =
    reify {
        let x = [1, 2]?;
        x
    }

def main(): Int = 0
""", encoding="utf-8")

    # Default on clean explicit L3 + reify List: 0 warnings!
    rc_l3_def = run_cmd(["check", "--json", str(l3_file)], lint_dir, base_env)
    assert rc_l3_def.returncode == 0
    jl3_def = json.loads(rc_l3_def.stdout.strip())
    assert jl3_def["ok"] is True and len(jl3_def["warnings"]) == 0, jl3_def

    # `-Weffect-l3`: warns on explicitL3 and reifyL3 (2 warnings), NOT on cleanL1 or cleanL2Reify
    rc_l3_w = run_cmd(["check", "--json", "-Weffect-l3", str(l3_file)], lint_dir, base_env)
    assert rc_l3_w.returncode == 0
    jl3_w = json.loads(rc_l3_w.stdout.strip())
    assert jl3_w["ok"] is True and len(jl3_w["warnings"]) == 2, jl3_w
    assert all("warning[effect-l3]" in w for w in jl3_w["warnings"]), jl3_w["warnings"]

    # `-Deffect-l3`: errors out
    rc_l3_d = run_cmd(["check", "--json", "-Deffect-l3", str(l3_file)], lint_dir, base_env)
    assert rc_l3_d.returncode == 1
    jl3_d = json.loads(rc_l3_d.stdout.strip())
    assert jl3_d["ok"] is False and len(jl3_d["errors"]) == 2, jl3_d
    ok("lint_effect_l3_opt_in_and_deny")

    # 3b. Existing lint categories (`style`, `unused-result`, `deprecated`) with `-Wno-` & `-D`
    existing_file = lint_dir / "existing_lints.sdr"
    existing_file.write_text("""use std.result.{Result, Ok, Err}
data Boxed { MkBoxed(Int) }
def mkRes(): Result Int String = Ok(1)
def useUnused(): Int = {
    let unusedR = mkRes();
    let c = cellNew(1);
    cellGet(c)
}
def main(): Int = useUnused()
""", encoding="utf-8")

    re_def = run_cmd(["check", "--json", str(existing_file)], lint_dir, base_env)
    assert re_def.returncode == 0
    je_def = json.loads(re_def.stdout.strip())
    ws_def = "\n".join(je_def["warnings"])
    assert "warning[style]" in ws_def and "warning[unused-result]" in ws_def and "warning[deprecated]" in ws_def, je_def["warnings"]

    re_no = run_cmd(["check", "--json", "-Wno-style", "-Wno-unused-result", "-Wno-deprecated", str(existing_file)], lint_dir, base_env)
    assert re_no.returncode == 0
    je_no = json.loads(re_no.stdout.strip())
    assert je_no["warnings"] == [], je_no["warnings"]

    re_d_style = run_cmd(["check", "--json", "-Dstyle", str(existing_file)], lint_dir, base_env)
    assert re_d_style.returncode == 1
    assert any("error[style]" in e for e in json.loads(re_d_style.stdout.strip())["errors"])

    re_d_unused = run_cmd(["check", "--json", "-Dunused-result", str(existing_file)], lint_dir, base_env)
    assert re_d_unused.returncode == 1
    assert any("error[unused-result]" in e for e in json.loads(re_d_unused.stdout.strip())["errors"])

    re_d_dep = run_cmd(["check", "--json", "-Ddeprecated", str(existing_file)], lint_dir, base_env)
    assert re_d_dep.returncode == 1
    assert any("error[deprecated]" in e for e in json.loads(re_d_dep.stdout.strip())["errors"])
    ok("lint_existing_categories_allow_warn_deny")

    # Unknown lint rejected cleanly
    r_bad = run_cmd(["check", "-Wnot-a-real-lint", str(pure_file)], lint_dir, base_env)
    assert r_bad.returncode != 0 and "Unknown lint 'not-a-real-lint'" in r_bad.stderr, r_bad.stderr
    ok("lint_unknown_rejected")

    # 3c. `sidra.toml [lints]` + CLI override precedence
    toml_proj = root / "toml_lint_proj"
    (toml_proj / "src").mkdir(parents=True)
    (toml_proj / "sidra.toml").write_text(
        'name = "toml_lint_proj"\nversion = "0.1.0"\n\n[lints]\neffect-l3 = "deny"\n',
        encoding="utf-8",
    )
    (toml_proj / "src" / "main.sdr").write_text("""def main(): Int = {
    let xs: List Int = reify { [1, 2]? + 1 };
    match xs { Cons(h, _) -> h, Nil -> 0 }
}
""", encoding="utf-8")

    # `sidra check` fails due to `[lints] effect-l3 = "deny"`
    rt_deny = run_cmd(["check", "--json"], toml_proj, base_env)
    assert rt_deny.returncode == 1, rt_deny.stdout + rt_deny.stderr
    assert any("error[effect-l3]" in e for e in json.loads(rt_deny.stdout.strip())["errors"])

    # CLI `-Wno-effect-l3` overrides `sidra.toml [lints]`
    rt_over = run_cmd(["check", "--json", "-Wno-effect-l3"], toml_proj, base_env)
    assert rt_over.returncode == 0, rt_over.stdout + rt_over.stderr
    assert json.loads(rt_over.stdout.strip())["warnings"] == []

    # `sidra build` also respects `[lints]` and CLI override
    rt_b_deny = run_cmd(["build", "-o", str(toml_proj / "out_bin")], toml_proj, base_env)
    assert rt_b_deny.returncode != 0 and "error[effect-l3]" in rt_b_deny.stderr, rt_b_deny.stderr

    rt_b_over = run_cmd(["build", "-Wno-effect-l3", "-o", str(toml_proj / "out_bin")], toml_proj, base_env)
    assert rt_b_over.returncode == 0, rt_b_over.stderr
    ok("lint_sidra_toml_and_cli_override")

    # =========================================================================
    # 4. R2 Regressions: P1-1 (Cache & Cross-Pkg Lint Consistency),
    #    P1-2 (Delegated & Opaque Custom Reify), P1-3 (Distinct Promoted Sites),
    #    P1-4 (Many-Arm Single-Op Linear LSP Summary)
    # =========================================================================

    # 4a. P1-1a: Repeated `build -Deffect-l3` and allow->deny/warn warm cache across targets
    p11_proj = root / "p11_repeat"
    (p11_proj / "src").mkdir(parents=True)
    (p11_proj / "sidra.toml").write_text('name = "p11_repeat"\nversion = "0.1.0"\n', encoding="utf-8")
    (p11_proj / "src" / "main.sdr").write_text(
        "def main(): Int = {\n    let xs: List Int = reify { [1, 2]? };\n    match xs { Cons(n, _) -> n, Nil -> 0 }\n}\n",
        encoding="utf-8",
    )
    p11_cache = root / "p11_cache"
    p11_cache.mkdir()
    p11_env = {"SIDRA_CACHE_DIR": str(p11_cache)}
    for _ in range(3):
        r_rep = run_cmd(["build", "-Deffect-l3", "-o", str(p11_proj / "app")], p11_proj, p11_env)
        assert r_rep.returncode != 0 and "error[effect-l3]" in r_rep.stderr, r_rep.stderr
    for tgt_args in [["build", "--dev", "-o", str(p11_proj / "app_dev")], ["build", "--target", "js", "-o", str(p11_proj / "app.mjs")]]:
        tc_dir = root / ("p11_c_" + tgt_args[1].replace("-", "_"))
        tc_dir.mkdir()
        tenv = {"SIDRA_CACHE_DIR": str(tc_dir)}
        assert run_cmd(tgt_args + ["-Wno-effect-l3"], p11_proj, tenv).returncode == 0
        for _ in range(2):
            rd = run_cmd(tgt_args + ["-Deffect-l3"], p11_proj, tenv)
            assert rd.returncode != 0 and "error[effect-l3]" in rd.stderr, rd.stderr
        rw = run_cmd(tgt_args + ["-Weffect-l3"], p11_proj, tenv)
        assert rw.returncode == 0 and "warning[effect-l3]" in rw.stderr, rw.stderr
        rw_nc = run_cmd(tgt_args + ["-Weffect-l3", "--no-cache"], p11_proj, tenv)
        assert rw_nc.returncode == 0 and "warning[effect-l3]" in rw_nc.stderr, rw_nc.stderr
    ok("p1_1_repeated_build_and_warm_cache_lint_consistency")

    # 4b. P1-1b: Cross-package `-Wno-all` prewarm -> `-D` / `-W` check consistency
    cross_proj = root / "cross_pkg"
    (cross_proj / "src").mkdir(parents=True)
    (cross_proj / "lib" / "dep_box" / "src").mkdir(parents=True)
    (cross_proj / "sidra.toml").write_text(
        'name = "cross_pkg"\nversion = "0.1.0"\n\n[deps]\ndep_box = { path = "lib/dep_box" }\n',
        encoding="utf-8",
    )
    (cross_proj / "lib" / "dep_box" / "sidra.toml").write_text(
        'name = "dep_box"\nversion = "0.1.0"\n',
        encoding="utf-8",
    )
    (cross_proj / "src" / "main.sdr").write_text("use dep_box.work\ndef main(): Int = work()\n", encoding="utf-8")
    for lkey, dep_body in [
        ("effect-l3", "pub def work(): Int = {\n    let xs: List Int = reify { [1, 2]? };\n    match xs { Cons(n, _) -> n, Nil -> 0 }\n}\n"),
        ("deprecated", "pub def work(): Int = cellGet(cellNew(3))\n"),
        ("unused-result", "use std.result.{Result, Ok}\npub def work(): Int = { let ignored: Result Int String = Ok(1); 3 }\n"),
        ("style", "pub data Box { MkBox(Int) }\npub def work(): Int = 3\n"),
    ]:
        (cross_proj / "lib" / "dep_box" / "src" / "dep_box.sdr").write_text(dep_body, encoding="utf-8")
        cenv = {"SIDRA_CACHE_DIR": str(root / ("cross_c_" + lkey))}
        os.makedirs(cenv["SIDRA_CACHE_DIR"], exist_ok=True)
        assert run_cmd(["check", "--json", "-Wno-all"], cross_proj, cenv).returncode == 0
        rd = run_cmd(["check", "--json", "-D" + lkey], cross_proj, cenv)
        assert rd.returncode == 1 and any(f"error[{lkey}]" in e for e in json.loads(rd.stdout.strip())["errors"]), (lkey, rd.stdout)
        rw = run_cmd(["check", "--json", "-W" + lkey], cross_proj, cenv)
        assert rw.returncode == 0 and any(f"warning[{lkey}]" in w for w in json.loads(rw.stdout.strip())["warnings"]), (lkey, rw.stdout)
    ok("p1_1_cross_pkg_meta_cache_lint_consistency")

    # 4c. P1-2: Delegated custom `Reify` (stdlib `collectYield` & local helper) + opaque custom `Reify`
    p12_dir = root / "p12_reify"
    (p12_dir / "src").mkdir(parents=True)
    (p12_dir / "sidra.toml").write_text('name = "p12_reify"\nversion = "0.1.0"\n', encoding="utf-8")
    p12_src = """use std.eff.{Reify, Reflect, Yield, collectYield}
data OutList (List Int)
instance Reflect OutList Void (Yield Int) {
    def reflect(w) = ()
}
instance Reify OutList Void (Yield Int) {
    def reify(body) = OutList(collectYield(body))
}
effect Pick { def pick(): Int }
data Wrap a (a)
instance Reflect (Wrap a) a Pick {
    def reflect(w) = match w { Wrap(x) -> x }
}
def runPick(body: () -> a / {Pick | e}): Wrap a / e =
    match body() { v -> Wrap(v), effect Pick.pick(), k -> resumeWith(k, 7) }
instance Reify (Wrap a) a Pick {
    def reify(body) = runPick(body)
}
effect OpaqueEff { def op(): Int }
data OpaqueBox (Int)
instance Reflect OpaqueBox Int OpaqueEff {
    def reflect(b) = match b { OpaqueBox(n) -> n }
}
instance Reify OpaqueBox Int OpaqueEff {
    def reify(body) = OpaqueBox(0)
}
def tYield(): OutList = reify { Yield.yield(2) }
def tWrap(): Wrap Int = reify { Pick.pick() }
def tOpaque(): OpaqueBox = reify { 1 }
def main(): Int = 0
"""
    p12_file = p12_dir / "src" / "main.sdr"
    p12_file.write_text(p12_src, encoding="utf-8")
    r_p12 = run_cmd(["check", "--no-cache", "--json", "-Deffect-l3", str(p12_file)], p12_dir, base_env)
    assert r_p12.returncode == 1, r_p12.stdout
    jp12 = json.loads(r_p12.stdout.strip())
    assert any("reify 'OutList'" in e for e in jp12["errors"]), jp12["errors"]
    assert any("reify 'Wrap'" in e for e in jp12["errors"]), jp12["errors"]
    assert not any("OpaqueBox" in e for e in jp12["errors"]), jp12["errors"]
    with LspClient(str(p12_dir)) as client:
        uri = p12_file.as_uri()
        client.request("initialize", {"rootUri": p12_dir.as_uri(), "capabilities": {}})
        client.notify_raw("initialized", {})
        client.notify_raw("textDocument/didOpen", {"textDocument": {"uri": uri, "languageId": "sidra", "version": 1, "text": p12_src}})
        client.sync()
        def hov(needle: str) -> str:
            ln, col = find_pos(p12_src, needle)
            return client.request("textDocument/hover", {"textDocument": {"uri": uri}, "position": {"line": ln, "character": col + 2}})["result"]["contents"]["value"]
        assert "L3-Fiber" in hov("reify { Yield.yield(2) }")
        assert "L3-Fiber" in hov("reify { Pick.pick() }")
        h_opq = hov("reify { 1 }")
        assert "Unknown (Opaque Custom Reify)" in h_opq and "L2-Abort" not in h_opq, h_opq
        inlays = client.request("textDocument/inlayHint", {
            "textDocument": {"uri": uri},
            "range": {"start": {"line": 0, "character": 0}, "end": {"line": p12_src.count("\n") + 1, "character": 0}},
        })["result"]
        opq_line = find_pos(p12_src, "reify { 1 }")[0]
        assert not any(h["position"]["line"] == opq_line and "/* " in h.get("label", "") for h in inlays), inlays
    ok("p1_2_delegated_and_opaque_custom_reify")

    # 4d. P1-3: Two independent promoted handlers in the same function keep distinct `site` entries
    twice_file = rep_dir / "twice.sdr"
    twice_file.write_text(
        "effect Ping { def ping(): Int }\n"
        "def main(): Int = {\n"
        "    let a = match Ping.ping() { v -> v, effect Ping.ping(), k -> resumeWith(k, 1) };\n"
        "    let b = match Ping.ping() { v -> v, effect Ping.ping(), k -> resumeWith(k, 2) };\n"
        "    a + b\n"
        "}\n",
        encoding="utf-8",
    )
    r_tw_json = run_cmd(["build", "--target", "js", "--no-cache", "--report-effects=json", "-o", str(rep_dir / "twice.mjs"), str(twice_file)], rep_dir, base_env)
    assert r_tw_json.returncode == 0, r_tw_json.stderr
    jtw = json.loads(r_tw_json.stdout.strip())
    assert len(jtw["promoted_handlers"]) == 2 and [p["site"] for p in jtw["promoted_handlers"]] == [0, 1], jtw
    r_tw_txt = run_cmd(["build", "--target", "js", "--no-cache", "--report-effects", "-o", str(rep_dir / "twice.mjs"), str(twice_file)], rep_dir, base_env)
    assert r_tw_txt.returncode == 0 and "2 promoted handler(s)" in r_tw_txt.stdout and "main#0:" in r_tw_txt.stdout and "main#1:" in r_tw_txt.stdout, r_tw_txt.stdout
    ok("p1_3_distinct_promoted_handler_sites")

    # 4e. P1-4: Many-arm single-operation handler stays linear in LSP Hover & Inlay Hints
    p14_dir = root / "p14_many_arms"
    (p14_dir / "src").mkdir(parents=True)
    (p14_dir / "sidra.toml").write_text('name = "p14_many_arms"\nversion = "0.1.0"\n', encoding="utf-8")
    p14_src = (
        "effect Pick { def pick(n: Int): Int }\n"
        "def main(): Int = match Pick.pick(42) {\n"
        + "".join(f"    effect Pick.pick({i}) -> resume(1),\n" for i in range(256))
        + "    effect Pick.pick(_) -> resume(2),\n}\n"
    )
    p14_file = p14_dir / "src" / "main.sdr"
    p14_file.write_text(p14_src, encoding="utf-8")
    with LspClient(str(p14_dir)) as client:
        uri = p14_file.as_uri()
        client.request("initialize", {"rootUri": p14_dir.as_uri(), "capabilities": {}})
        client.notify_raw("initialized", {})
        client.notify_raw("textDocument/didOpen", {"textDocument": {"uri": uri, "languageId": "sidra", "version": 1, "text": p14_src}})
        client.sync()
        ln, col = find_pos(p14_src, "Pick.pick(_)")
        h_last = client.request("textDocument/hover", {"textDocument": {"uri": uri}, "position": {"line": ln, "character": col}})["result"]["contents"]["value"]
        assert "L1 (Tail-Resumptive)" in h_last, h_last
        inlays = client.request("textDocument/inlayHint", {
            "textDocument": {"uri": uri},
            "range": {"start": {"line": 0, "character": 0}, "end": {"line": p14_src.count("\n") + 1, "character": 0}},
        })["result"]
        assert not any("/* " in h.get("label", "") for h in inlays), inlays
    ok("p1_4_many_arm_single_op_linear_summary")

    # 4f. R3 P1-1: Incremental `--dev` dirty-module edits must enforce denied lints while preserving `dev_fast_hit=1` on valid edits
    for lint_kind, clean_body, dirty_body in [
        ("unused-result", "let _ = test(n); n", "let v = test(n); n"),
        ("deprecated", "let v = cell n; @v", "let v = cellNew(n); cellGet(v)"),
        ("effect-l3", "n", "let xs: List Int = reify { [1, 2]? }; match xs { Cons(x, _) -> x, Nil -> n }"),
    ]:
        for jobs in ["1", "4"]:
            ddir = root / f"r3_dev_{lint_kind}_{jobs}"
            (ddir / "src").mkdir(parents=True)
            (ddir / "sidra.toml").write_text('name = "demo"\nversion = "0.1.0"\n', encoding="utf-8")
            (ddir / "src" / "main.sdr").write_text("use sub.work\ndef main(): Int = work(1)\n", encoding="utf-8")
            sub_f = ddir / "src" / "sub.sdr"
            dev_env = {**base_env, "SIDRA_JOBS": jobs, "SIDRA_CACHE_STATS": "1", "SIDRA_CACHE_DIR": str(ddir / "cache")}
            sub_f.write_text(f"def test(n: Int): Result Int String = Ok(n)\npub def work(n: Int): Int = {{ {clean_body} }}\n", encoding="utf-8")
            r0 = run_cmd(["build", "--dev", f"-D{lint_kind}", "-o", str(ddir / "out")], ddir, dev_env)
            assert r0.returncode == 0, f"{lint_kind}/{jobs} cold failed: {r0.stderr}"
            sub_f.write_text(f"def test(n: Int): Result Int String = Ok(n)\npub def work(n: Int): Int = {{ {clean_body} + 1 }}\n", encoding="utf-8")
            r_valid = run_cmd(["build", "--dev", f"-D{lint_kind}", "-o", str(ddir / "out")], ddir, dev_env)
            assert r_valid.returncode == 0 and "dev_fast_hit=1" in r_valid.stderr, f"{lint_kind}/{jobs} valid tweak lost dev_fast_hit: {r_valid.stderr}"
            sub_f.write_text(f"def test(n: Int): Result Int String = Ok(n)\npub def work(n: Int): Int = {{ {dirty_body} }}\n", encoding="utf-8")
            r_dirty = run_cmd(["build", "--dev", f"-D{lint_kind}", "-o", str(ddir / "out")], ddir, dev_env)
            assert r_dirty.returncode == 1 and f"error[{lint_kind}]" in r_dirty.stderr, f"{lint_kind}/{jobs} dirty missed deny: {r_dirty.returncode} {r_dirty.stderr}"
            r_rep = run_cmd(["build", "--dev", f"-D{lint_kind}", "-o", str(ddir / "out")], ddir, dev_env)
            assert r_rep.returncode == 1 and f"error[{lint_kind}]" in r_rep.stderr, f"{lint_kind}/{jobs} repeat missed deny: {r_rep.returncode} {r_rep.stderr}"
    ok("r3_p1_1_dev_dirty_module_deny_enforcement")

    # 4g. R3 P1-2: Parameterized `Reify` instances distinguish full type arguments independent of declaration order
    inst_a = (
        "instance Reflect (Output Int) Void (Yield Int) {\n"
        "    def reflect(w) = ()\n"
        "}\n"
        "instance Reify (Output Int) Void (Yield Int) {\n"
        "    def reify(body) = { let xs = collectYield(body); Output(match xs { Cons(n, _) -> n, Nil -> 0 }) }\n"
        "}\n"
    )
    inst_b = (
        "instance Reflect (Output String) Void End {\n"
        "    def reflect(w) = ()\n"
        "}\n"
        "instance Reify (Output String) Void End {\n"
        "    def reify(body) = match body() { () -> Output(\"ok\"), effect End.stop(e) -> Output(e) }\n"
        "}\n"
    )
    inst_hdr = (
        "use std.eff.{Reify, Reflect, Yield, collectYield}\n"
        "data Output t (t)\n"
        "effect End { def stop(s: String): Never }\n"
    )
    for ord_name, insts in [("ab", inst_a + inst_b), ("ba", inst_b + inst_a)]:
        for kind, body, exp_ok, exp_tier in [
            ("y", "def test(): Output Int = reify { Yield.yield(2) }\ndef main(): Int = match test() { Output(n) -> n }\n", False, "L3-Fiber"),
            ("f", "def test(): Output String = reify { End.stop(\"err\"); () }\ndef main(): Int = match test() { Output(s) -> strLen(s) }\n", True, "L2-Abort"),
        ]:
            case_dir = root / f"r3_inst_{ord_name}{kind}"
            (case_dir / "src").mkdir(parents=True)
            (case_dir / "sidra.toml").write_text(f'name = "r3_{ord_name}{kind}"\nversion = "0.1.0"\n', encoding="utf-8")
            src = inst_hdr + insts + body
            sf = case_dir / "src" / "main.sdr"
            sf.write_text(src, encoding="utf-8")
            rc = run_cmd(["check", "--json", "--no-cache", "-Deffect-l3", str(sf)], case_dir, base_env)
            jc = json.loads(rc.stdout.strip())
            assert jc["ok"] is exp_ok and (rc.returncode == (0 if exp_ok else 1)), f"{ord_name}{kind}: {jc}"
            with LspClient(str(case_dir)) as client:
                uri = sf.as_uri()
                client.request("initialize", {"rootUri": case_dir.as_uri(), "capabilities": {}})
                client.notify_raw("initialized", {})
                client.notify_raw("textDocument/didOpen", {"textDocument": {"uri": uri, "languageId": "sidra", "version": 1, "text": src}})
                client.sync()
                ln, col = find_pos(src, "reify {")
                hv = client.request("textDocument/hover", {"textDocument": {"uri": uri}, "position": {"line": ln, "character": col + 2}})["result"]["contents"]["value"]
                assert exp_tier in hv, f"{ord_name}{kind} expected {exp_tier} in hover: {hv}"
    ok("r3_p1_2_reify_full_type_arg_matching_order_independent")

print(f"PASS [effect_tier_transparency]: all {checks} checks passed!")
PYEOF

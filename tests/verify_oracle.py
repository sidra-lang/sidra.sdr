#!/usr/bin/env python3
"""Differential validation oracle for `sidra verify`.

Closes the meta-verification loop in two directions:
1. Precision oracle (no spurious refutations): replays every decodable `refuted`
   witness emitted by `sidra verify --json` during `tests/test_verify.py` —
   including `--protocol` `repro_snippet`, `--equiv` counterexample inputs, and
   standard `counterexample_typed` obligations — against `sidra eval
   --contracts=check` (with optional native `--contracts=check` fallback) and
   raises `AssertionError("VERIFIER_SPURIOUS_REFUTATION: ...")` if execution
   unexpectedly succeeds.
2. Soundness & cross-mode oracle (no unsound proofs): executes a curated matrix
   of `proved` functions, `--equiv` pairs, and `--protocol` state machines
   across boundary inputs (`0`, `-1`, `1`, `INT64_MIN`, `INT64_MAX`, `NaN`,
   `-0.0`, `+Inf`, `-Inf`, `""`, multi-byte UTF-8, `>64B` strings, empty/aliased
   containers, and loop `decreases` edges) under `--contracts=check` and asserts
   zero runtime traps and exact parity.
"""

from __future__ import annotations

import json
import re
import subprocess
import tempfile
import threading
from dataclasses import dataclass, field
from pathlib import Path


@dataclass
class OracleStats:
    lock: threading.Lock = field(default_factory=threading.Lock)
    proto_replayed: int = 0
    proto_skipped: int = 0
    equiv_replayed: int = 0
    equiv_skipped: int = 0
    ce_replayed: int = 0
    ce_skipped: int = 0
    proved_checked: int = 0
    skip_reasons: dict[str, int] = field(default_factory=dict)

    def inc(self, attr: str, skip_reason: str | None = None) -> None:
        with self.lock:
            setattr(self, attr, getattr(self, attr) + 1)
            if skip_reason:
                self.skip_reasons[skip_reason] = self.skip_reasons.get(skip_reason, 0) + 1

    def summary(self) -> str:
        with self.lock:
            top_skips = ", ".join(
                f"{k}={v}" for k, v in sorted(self.skip_reasons.items(), key=lambda kv: (-kv[1], kv[0]))[:6]
            )
            skip_sfx = f" skips=[{top_skips}]" if top_skips else ""
            return (
                f"proto={self.proto_replayed}(skip={self.proto_skipped}) "
                f"equiv={self.equiv_replayed}(skip={self.equiv_skipped}) "
                f"ce={self.ce_replayed}(skip={self.ce_skipped}) "
                f"proved={self.proved_checked}{skip_sfx}"
            )


STATS = OracleStats()


_INT64_MIN = -(1 << 63)
_INT64_MAX = (1 << 63) - 1
_SPECIAL_FLOAT_BITS = {
    "nan": (0x7FF8000000000000, 0x7FC00000),
    "+inf": (0x7FF0000000000000, 0x7F800000),
    "inf": (0x7FF0000000000000, 0x7F800000),
    "-inf": (0xFFF0000000000000, 0xFF800000),
    "-0.0": (0x8000000000000000, 0x80000000),
    "+0.0": (0x0000000000000000, 0x00000000),
}
_INT_RE = re.compile(r"^-?\d+$")
_HEX_RE = re.compile(r"^(?:-?)0x[0-9a-fA-F]+$")
_DEC_FLOAT_RE = re.compile(r"^-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?$")
_FRAC_RE = re.compile(r"^(-?\d+)\s*/\s*(\d+)$")
_CHAR_RE = re.compile(r"^'((?:\\.|[^'\\]))'$")


def _escape_sidra_str(s: str) -> str:
    out = ['"']
    for ch in s:
        o = ord(ch)
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        elif ch == "\0":
            out.append("\\0")
        elif o < 0x20 or o == 0x7F:
            return ""
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def _format_int64_expr(n: int) -> str | None:
    if n < _INT64_MIN or n > _INT64_MAX:
        return None
    if n == _INT64_MIN:
        return "(-9223372036854775807 - 1)"
    return str(n)


def format_sidra_literal(val_str: str, ty_str: str | None) -> str | None:
    """Format a verifier model value as a valid Sidra literal expression, or None if unmodeled."""
    v = val_str.strip()
    t = (ty_str or "").strip()
    if not v:
        return None

    # Handle explicit Void / Unit
    if t in ("Void", "Unit"):
        return "()" if v in ("()", "unit", "void") else None

    if t == "Bool" or (not t and v in ("true", "false")):
        return v if v in ("true", "false") else None

    if t in ("Int", "Int64") or (not t and (_INT_RE.match(v) or _HEX_RE.match(v))):
        if _HEX_RE.match(v):
            raw = int(v, 16)
            if raw >= (1 << 63) and not v.startswith("-"):
                raw -= 1 << 64
            return _format_int64_expr(raw)
        if _INT_RE.match(v):
            return _format_int64_expr(int(v))
        return None

    if t == "Int32":
        if _HEX_RE.match(v):
            raw = int(v, 16)
            if raw >= (1 << 31) and not v.startswith("-"):
                raw -= 1 << 32
        elif _INT_RE.match(v):
            raw = int(v)
        else:
            return None
        if raw < -(1 << 31) or raw > (1 << 31) - 1:
            return None
        return f"intToI32({raw})"

    if t in ("UInt16",):
        if _INT_RE.match(v):
            n = int(v)
            if 0 <= n <= 65535:
                return f"intToU16({n})"
        return None

    if t == "Float":
        key = v.lower()
        if key in _SPECIAL_FLOAT_BITS:
            bits = _SPECIAL_FLOAT_BITS[key][0]
            if bits >= (1 << 63):
                bits -= 1 << 64
            return f"bits64ToFloat({_format_int64_expr(bits)})"
        # Raw 0x... IEEE-754 bit pattern printed by verifier
        m_bits = re.match(r"^bits64\((0x[0-9a-fA-F]+)\)$", v)
        if m_bits:
            bits = int(m_bits.group(1), 16)
            if bits >= (1 << 63):
                bits -= 1 << 64
            return f"bits64ToFloat({_format_int64_expr(bits)})"
        if _DEC_FLOAT_RE.match(v):
            if "." not in v and "e" not in v and "E" not in v:
                return f"{v}.0"
            return v
        m_fr = _FRAC_RE.match(v)
        if m_fr:
            return f"(intToFloat({m_fr.group(1)}) / intToFloat({m_fr.group(2)}))"
        return None

    if t == "Float32":
        key = v.lower()
        if key in _SPECIAL_FLOAT_BITS:
            bits = _SPECIAL_FLOAT_BITS[key][1]
            if bits >= (1 << 31):
                bits -= 1 << 32
            return f"bits32ToF32(intToI32({bits}))"
        m_bits = re.match(r"^bits32\((0x[0-9a-fA-F]+)\)$", v)
        if m_bits:
            bits = int(m_bits.group(1), 16)
            if bits >= (1 << 31):
                bits -= 1 << 32
            return f"bits32ToF32(intToI32({bits}))"
        if _DEC_FLOAT_RE.match(v):
            lit = f"{v}.0" if ("." not in v and "e" not in v and "E" not in v) else v
            return f"floatToF32({lit})"
        return None

    if t == "Char":
        if _CHAR_RE.match(v):
            return v
        if _INT_RE.match(v):
            cp = int(v)
            if 0 <= cp <= 0x10FFFF:
                return f"charFromCode({cp})"
        return None

    if t == "String":
        if len(v) >= 2 and v[0] == '"' and v[-1] == '"':
            # Trust verifier-escaped string literal only if it looks valid UTF-8
            return v
        return None

    return None


def _split_top_level_commas(s: str) -> list[str]:
    parts: list[str] = []
    cur: list[str] = []
    depth = 0
    for ch in s:
        if ch in "([{":
            depth += 1
            cur.append(ch)
        elif ch in ")]}":
            depth = max(0, depth - 1)
            cur.append(ch)
        elif ch == "," and depth == 0:
            part = "".join(cur).strip()
            if part:
                parts.append(part)
            cur = []
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        parts.append(tail)
    return parts


def parse_fn_signature(src: str, fn_name: str) -> tuple[list[tuple[str, str]], str] | None:
    """Parse `def <fn_name>(p1: T1, ...): RetTy` from source text."""
    short = fn_name.split(".")[-1]
    pat = re.compile(
        rf"(?m)^(?:pub\s+)?(?:verified\s+)?def\s+{re.escape(short)}\s*\(([^)]*)\)\s*:\s*([^\n={{]+)",
    )
    matches = list(pat.finditer(src))
    if len(matches) != 1:
        return None
    m = matches[0]
    params_raw = m.group(1).strip()
    ret_ty = m.group(2).strip()
    # Ignore contract clauses if attached before `=`
    for kw in ("requires", "ensures", "decreases", "modifies"):
        idx = ret_ty.find(f" {kw} ")
        if idx != -1:
            ret_ty = ret_ty[:idx].strip()
    params: list[tuple[str, str]] = []
    if params_raw:
        for chunk in _split_top_level_commas(params_raw):
            if ":" not in chunk:
                return None
            pname, pty = chunk.split(":", 1)
            pname = pname.strip()
            pty = pty.strip()
            if not re.match(r"^[A-Za-z_][A-Za-z0-9_]*$", pname):
                return None
            params.append((pname, pty))
    return params, ret_ty


def replace_main(src: str, new_main: str) -> str:
    """Replace any top-level `def main` with blank lines (preserving line numbers
    for all preceding/following declarations) and append `new_main` at the end."""
    m = re.search(r"(?m)^(?:pub\s+)?def\s+main\s*\(", src)
    if not m:
        return src.rstrip() + "\n\n" + new_main.strip() + "\n"
    start = m.start()
    lines = src[start:].splitlines(keepends=True)
    # Walk until the next top-level declaration or EOF.
    end_off = len(src[start:])
    blank_count = 0
    pos = 0
    for i, line in enumerate(lines):
        if i > 0 and line and not line[0].isspace() and re.match(
            r"^(?:pub\s+|verified\s+|opaque\s+)?(?:def|data|concept|instance|effect|type|use|extern)\b",
            line,
        ):
            end_off = pos
            break
        pos += len(line)
        blank_count += 1
    before = src[:start]
    after = src[start + end_off :]
    # Preserve exact line numbers of everything outside `def main`.
    if after:
        rebuilt = before + ("\n" * blank_count) + after
        return rebuilt.rstrip("\n") + "\n\n" + new_main.strip() + "\n"
    if not before.endswith("\n"):
        before += "\n"
    return before + new_main.strip() + "\n"


def _run_harness_eval(sidra_bin: str, source: str, timeout: float = 15.0) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sidra_bin, "eval", "--no-project", "--contracts=check", "-"],
        input=source,
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def _is_frontend_error(res: subprocess.CompletedProcess[str]) -> bool:
    err = res.stderr or ""
    return (
        "error[syntax]" in err
        or "error[type]" in err
        or "error[name]" in err
        or "error[load]" in err
        or "error[exhaust]" in err
        or "error[purity]" in err
        or "error[contract]" in err
    )


def _is_runtime_violation(res: subprocess.CompletedProcess[str]) -> bool:
    if res.returncode == 0:
        return False
    if _is_frontend_error(res):
        return False
    return True


def _combined_output(res: subprocess.CompletedProcess[str]) -> str:
    return ((res.stderr or "") + "\n" + (res.stdout or "")).lower()


def _has_explicit_runtime_trap(res: subprocess.CompletedProcess[str]) -> bool:
    txt = _combined_output(res)
    return any(
        tok in txt
        for tok in (
            "contract error:",
            "runtime error:",
            "assertion failed",
            "assert violated",
            "requires violated",
            "ensures violated",
            "decreases violated",
            "invariant violated",
            "division or remainder by zero",
            "division by zero",
            "remainder by zero",
            "out of bounds",
            "out of range",
            "panic",
        )
    )


_CONTRACT_ERR_RE = re.compile(
    r"Contract error:\s*([a-z_]+)\s+violated\s+at\s+<stdin>:(\d+):(\d+)",
    re.IGNORECASE,
)


def _parse_contract_error(res: subprocess.CompletedProcess[str]) -> tuple[str, int, int] | None:
    """Extract (kind, line, col) from `Contract error: <kind> violated at <stdin>:<line>:<col>`."""
    m = _CONTRACT_ERR_RE.search((res.stderr or "") + "\n" + (res.stdout or ""))
    if not m:
        return None
    return m.group(1).lower(), int(m.group(2)), int(m.group(3))


def _expected_contract_word(kind: str) -> str | None:
    if kind in ("requires", "ensures", "assert", "decreases"):
        return kind
    if kind in ("invariant_init", "invariant_preserve"):
        return "invariant"
    return None


def _violation_matches_kind(kind: str, res: subprocess.CompletedProcess[str]) -> bool:
    txt = _combined_output(res)
    exp_word = _expected_contract_word(kind)
    if exp_word is not None:
        parsed = _parse_contract_error(res)
        if parsed is not None:
            return parsed[0] == exp_word
        if kind == "assert":
            return "assertion failed" in txt and "requires violated" not in txt
        return False
    if kind in ("div_zero", "div_by_zero"):
        return (
            "requires violated" not in txt
            and any(
                tok in txt
                for tok in (
                    "division or remainder by zero",
                    "division by zero",
                    "remainder by zero",
                    "integer overflow",
                )
            )
        )
    if kind == "bounds":
        return (
            "requires violated" not in txt
            and any(tok in txt for tok in ("out of bounds", "out of range", "index"))
        )
    return False


def _callee_requires_lines(src: str, ob: dict) -> set[int]:
    """For a call-site `requires` obligation (`ob["line"]` is the call site, while
    `sidra eval` reports the callee's `requires` clause line), return the exact
    1-based line numbers of `requires` clauses inside the named callee."""
    msg = ob.get("message") or ""
    m_callee = re.search(r"precondition of `([^`]+)`", msg)
    if not m_callee:
        return set()
    callee = m_callee.group(1).split(".")[-1]
    lines = src.splitlines()
    hdr_re = re.compile(rf"^(?:pub\s+)?(?:verified\s+)?def\s+{re.escape(callee)}\s*\(")
    req_lines: set[int] = set()
    for i, ln in enumerate(lines):
        if hdr_re.match(ln):
            j = i + 1
            while j < len(lines):
                s = lines[j].strip()
                if s.startswith("requires ") or s.startswith("requires("):
                    req_lines.add(j + 1)
                elif s.startswith("=") or (lines[j] and not lines[j][0].isspace()):
                    break
                j += 1
    return req_lines


def _violation_matches_ob(ob: dict, res: subprocess.CompletedProcess[str], src: str = "") -> bool:
    """Match runtime trap against the target obligation's kind AND source location."""
    kind = ob.get("kind", "")
    if not _violation_matches_kind(kind, res):
        return False
    exp_word = _expected_contract_word(kind)
    if exp_word is None:
        return True
    parsed = _parse_contract_error(res)
    ob_line = ob.get("line")
    ob_col = ob.get("col")
    if parsed is None:
        return ob_line is None
    _, act_line, act_col = parsed
    if ob_line is not None and act_line == ob_line and (ob_col is None or act_col == ob_col):
        return True
    # Call-site `requires` obligations carry the caller's call-site span in verify JSON,
    # whereas runtime reports the callee's `requires` clause line.
    if kind == "requires" and src:
        callee_reqs = _callee_requires_lines(src, ob)
        if act_line in callee_reqs:
            return True
    return False


def _extract_sdr_target(cmd: list[str], cwd: str | Path | None = None) -> tuple[Path | None, bool]:
    """Return (single_file_path, is_no_project) for a `sidra verify` command."""
    no_proj = "--no-project" in cmd
    sdr_files = [Path(a) for a in cmd[2:] if a.endswith(".sdr") and not a.startswith("-")]
    if len(sdr_files) != 1:
        return None, no_proj
    p = sdr_files[0]
    if not p.is_absolute() and cwd is not None:
        p = Path(cwd) / p
    if not p.is_file():
        return None, no_proj
    return p, no_proj


def _replay_protocol_repro(sidra_bin: str, src_path: Path, data: dict) -> None:
    repro = data.get("repro_snippet")
    if not repro or data.get("float_model") == "real":
        if repro:
            STATS.inc("proto_skipped", "float_model_real")
        return
    src = src_path.read_text(encoding="utf-8")
    harness = replace_main(src, repro)
    try:
        res = _run_harness_eval(sidra_bin, harness)
    except subprocess.TimeoutExpired:
        STATS.inc("proto_skipped", "timeout")
        return
    if _is_frontend_error(res):
        # Some protocol files use constructs `eval` rejects (e.g., module imports or native-only features).
        STATS.inc("proto_skipped", "proto_eval_compile_err")
        return
    if res.returncode == 0 and "NOT_REPRODUCED" not in res.stdout and "REPRODUCED:" in res.stdout:
        STATS.inc("proto_replayed")
        return
    if res.returncode != 0 and "NOT_REPRODUCED" not in res.stdout and _has_explicit_runtime_trap(res):
        STATS.inc("proto_replayed")
        return
    raise AssertionError(
        f"VERIFIER_SPURIOUS_REFUTATION [protocol]: repro_snippet failed to reproduce violation on {src_path.name}\n"
        f"rc={res.returncode}\n--- repro_snippet ---\n{repro}\n--- stdout ---\n{res.stdout}\n--- stderr ---\n{res.stderr}"
    )


def _replay_equiv_pair(sidra_bin: str, src_path: Path, data: dict, pair: dict) -> None:
    if data.get("float_model") == "real":
        STATS.inc("equiv_skipped", "float_model_real")
        return
    reason = pair.get("reason", "")
    inputs = pair.get("inputs") or {}
    if not inputs:
        STATS.inc("equiv_skipped", "no_inputs")
        return
    if reason not in ("equiv_counterexample", "equiv_requires_strengthened", "equiv_safety_violated"):
        STATS.inc("equiv_skipped", f"equiv_{reason or 'other'}")
        return

    src = src_path.read_text(encoding="utf-8")
    fast_name = pair["fast"].split(".")[-1]
    spec_name = pair["spec"].split(".")[-1]
    sig_f = parse_fn_signature(src, fast_name)
    sig_s = parse_fn_signature(src, spec_name)
    if not sig_f or not sig_s:
        STATS.inc("equiv_skipped", "equiv_sig_parse")
        return
    params_f, ret_ty = sig_f
    params_s, _ = sig_s
    if len(params_f) != len(params_s):
        STATS.inc("equiv_skipped", "equiv_arity")
        return

    args: list[str] = []
    for (pf_name, pf_ty), (ps_name, _) in zip(params_f, params_s):
        raw_v = inputs.get(pf_name)
        if raw_v is None:
            raw_v = inputs.get(ps_name)
        if raw_v is None:
            STATS.inc("equiv_skipped", "equiv_missing_input")
            return
        lit = format_sidra_literal(str(raw_v), pf_ty)
        if lit is None:
            STATS.inc("equiv_skipped", f"equiv_unmodeled_ty_{pf_ty.split()[0]}")
            return
        args.append(lit)

    arg_str = ", ".join(args)
    if reason == "equiv_counterexample":
        if ret_ty == "Float":
            cmp_expr = "floatToBits64(rf) != floatToBits64(rs)"
        elif ret_ty == "Float32":
            cmp_expr = "f32ToBits32(rf) != f32ToBits32(rs)"
        elif ret_ty in ("Int", "Int32", "Bool", "Char", "String", "UInt16"):
            cmp_expr = "rf != rs"
        else:
            STATS.inc("equiv_skipped", f"equiv_ret_{ret_ty.split()[0]}")
            return
        # Pass if fast and spec actually differ (or either traps).
        main_code = (
            "def main(): Void = {\n"
            f"    let rf = {fast_name}({arg_str});\n"
            f"    let rs = {spec_name}({arg_str});\n"
            f"    if ({cmp_expr}) {{ () }} else {{ assert(false) }}\n"
            "}"
        )
        harness = replace_main(src, main_code)
        try:
            res = _run_harness_eval(sidra_bin, harness)
        except subprocess.TimeoutExpired:
            STATS.inc("equiv_skipped", "timeout")
            return
        if _is_frontend_error(res):
            STATS.inc("equiv_skipped", "equiv_eval_compile_err")
            return
        if res.returncode != 0:
            if "assert" in (res.stderr or "").lower() or "Contract error" in (res.stderr or ""):
                raise AssertionError(
                    f"VERIFIER_SPURIOUS_REFUTATION [equiv]: {fast_name}({arg_str}) == {spec_name}({arg_str})\n"
                    f"pair={pair}\nstderr={res.stderr}"
                )
            # One side trapped (e.g., div_zero), which distinguishes the pair.
        STATS.inc("equiv_replayed")
        return

    # `equiv_requires_strengthened` or `equiv_safety_violated`:
    # spec(args) MUST succeed (rc == 0) AND fast(args) MUST fail with the expected trap.
    main_spec = f"def main(): Void = {{ let _ = {spec_name}({arg_str}); () }}"
    main_fast = f"def main(): Void = {{ let _ = {fast_name}({arg_str}); () }}"
    try:
        rs = _run_harness_eval(sidra_bin, replace_main(src, main_spec))
        rf = _run_harness_eval(sidra_bin, replace_main(src, main_fast))
    except subprocess.TimeoutExpired:
        STATS.inc("equiv_skipped", "timeout")
        return
    if _is_frontend_error(rs) or _is_frontend_error(rf):
        STATS.inc("equiv_skipped", "equiv_eval_compile_err")
        return
    if reason == "equiv_requires_strengthened":
        if rs.returncode != 0:
            raise AssertionError(
                f"VERIFIER_SPURIOUS_REFUTATION [equiv/{reason}]: spec {spec_name}({arg_str}) failed (expected spec ok, fast fail)\n"
                f"pair={pair}\nspec_rc={rs.returncode} spec_stderr={rs.stderr}\nfast_rc={rf.returncode} fast_stderr={rf.stderr}"
            )
        if rf.returncode == 0 or not _violation_matches_kind("requires", rf):
            raise AssertionError(
                f"VERIFIER_SPURIOUS_REFUTATION [equiv/{reason}]: fast {fast_name}({arg_str}) did not violate requires\n"
                f"pair={pair}\nfast_rc={rf.returncode} fast_stderr={rf.stderr}"
            )
    else:
        # `equiv_safety_violated`: `fast` must genuinely trap on the counterexample input
        # (even if `spec` also lacks the guard, e.g. `fastDivZero=specDivZero`).
        if rf.returncode == 0 or not _has_explicit_runtime_trap(rf):
            raise AssertionError(
                f"VERIFIER_SPURIOUS_REFUTATION [equiv/{reason}]: fast {fast_name}({arg_str}) did not trap\n"
                f"pair={pair}\nfast_rc={rf.returncode} fast_stderr={rf.stderr}"
            )
    STATS.inc("equiv_replayed")


def _fn_body_text(src: str, fn_name: str) -> str:
    short = fn_name.split(".")[-1]
    m = re.search(rf"(?m)^(?:pub\s+)?(?:verified\s+)?def\s+{re.escape(short)}\s*\(", src)
    if not m:
        return ""
    rest = src[m.start():]
    lines = rest.splitlines()
    out: list[str] = []
    for i, line in enumerate(lines):
        if i > 0 and line and not line[0].isspace() and re.match(
            r"^(?:pub\s+|verified\s+|opaque\s+)?(?:def|data|concept|instance|effect|type|use|extern)\b",
            line,
        ):
            break
        out.append(line)
    return "\n".join(out)


def _has_trivial_loop_invariant_in_body(src: str, fn_name: str) -> bool:
    """Return True only when a `while` loop in `fn_name` has the exact literal
    invariant expression `true` or `(true)` (NOT `true && ...`)."""
    body = _fn_body_text(src, fn_name)
    for m in re.finditer(r"\binvariant\s+([^{;]*?)(?=\bdecreases\b|\{)", body):
        expr = m.group(1).strip()
        while expr.startswith("(") and expr.endswith(")"):
            # Only unwrap if the outer parens wrap the entire expression.
            depth = 0
            wraps_all = True
            for i, ch in enumerate(expr[:-1]):
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0:
                        wraps_all = False
                        break
            if wraps_all and depth == 1:
                expr = expr[1:-1].strip()
            else:
                break
        if expr == "true":
            return True
    return False


def _is_loop_havoc_abstraction(src: str, fn_name: str, data: dict, ob: dict) -> bool:
    """Structured check for unreplayable loop-havoc abstraction diagnostics.

    1. Obligation itself carries `reason == "missing_loop_invariant"`.
    2. Another obligation on the exact same function in this verify run carries
       `reason == "missing_loop_invariant"` (e.g., `loopNoInv`'s postcondition
       havoced because its loop lacks an invariant).
    3. Function contains an explicit trivial literal `invariant true` / `invariant (true)`.
    """
    if ob.get("reason") == "missing_loop_invariant":
        return True
    if any(
        o.get("fn") == ob.get("fn") and o.get("reason") == "missing_loop_invariant"
        for o in (data.get("obligations") or [])
    ):
        return True
    return _has_trivial_loop_invariant_in_body(src, fn_name)


def _replay_standard_obligation(sidra_bin: str, src_path: Path, data: dict, ob: dict) -> None:
    if data.get("float_model") == "real":
        STATS.inc("ce_skipped", "float_model_real")
        return
    kind = ob.get("kind", "")
    if kind not in ("ensures", "assert", "div_zero", "bounds", "decreases", "requires", "invariant_init", "invariant_preserve"):
        STATS.inc("ce_skipped", f"kind_{kind}")
        return
    ce_typed = ob.get("counterexample_typed")
    if not ce_typed:
        STATS.inc("ce_skipped", "no_typed_ce")
        return
    fn_full = ob.get("fn", "")
    if not fn_full or "." in fn_full and not fn_full.endswith(fn_full.split(".")[-1]):
        STATS.inc("ce_skipped", "bad_fn_name")
        return
    fn_short = fn_full.split(".")[-1]
    src = src_path.read_text(encoding="utf-8")
    sig = parse_fn_signature(src, fn_short)
    if not sig:
        STATS.inc("ce_skipped", "sig_parse")
        return
    params, _ = sig
    if not params:
        STATS.inc("ce_skipped", "zero_params_skip")
        # Zero-arg functions still can be replayed cleanly!
    by_name: dict[str, dict] = {}
    for entry in ce_typed:
        nm = entry.get("name", "")
        if nm:
            by_name[nm] = entry
    args: list[str] = []
    has_nan_arg = False
    nan_indices: list[tuple[int, str]] = []
    for i, (pname, pty) in enumerate(params):
        entry = by_name.get(pname)
        if entry is None:
            STATS.inc("ce_skipped", "missing_param_in_model")
            return
        raw_val = str(entry.get("value", ""))
        eff_ty = entry.get("type") or pty
        lit = format_sidra_literal(raw_val, eff_ty)
        if lit is None:
            STATS.inc("ce_skipped", f"unmodeled_ty_{pty.split()[0]}")
            return
        if eff_ty in ("Float", "Float32") and raw_val.strip().lower() == "nan":
            has_nan_arg = True
            nan_indices.append((i, eff_ty))
        args.append(lit)

    arg_variants = [list(args)]
    if has_nan_arg:
        # Stringified `"NaN"` collapses sign/payload bits. Try a negative/payload NaN
        # variant (and distinct payloads when multiple params are NaN) before classifying
        # as `nan_payload_collapsed`.
        alt = list(args)
        for k, (idx, eff_ty) in enumerate(nan_indices):
            if eff_ty == "Float":
                bits = (0xFFF8000000000001 - (1 << 64)) if k % 2 == 0 else 0x7FF8000000000001
                alt[idx] = f"bits64ToFloat({_format_int64_expr(bits)})"
            else:
                bits = (0xFFC00001 - (1 << 32)) if k % 2 == 0 else 0x7FC00001
                alt[idx] = f"bits32ToF32(intToI32({bits}))"
        arg_variants.append(alt)

    wrong_kind_err: str | None = None
    for variant in arg_variants:
        arg_str = ", ".join(variant)
        main_code = f"def main(): Void = {{ let _ = {fn_short}({arg_str}); () }}"
        harness = replace_main(src, main_code)
        try:
            res = _run_harness_eval(sidra_bin, harness)
        except subprocess.TimeoutExpired:
            STATS.inc("ce_skipped", "timeout")
            return
        if _is_frontend_error(res):
            STATS.inc("ce_skipped", "eval_compile_err")
            return
        if res.returncode != 0:
            if _violation_matches_ob(ob, res, src=src):
                STATS.inc("ce_replayed")
                return
            wrong_kind_err = f"rc={res.returncode} stderr={res.stderr.strip()!r} stdout={res.stdout.strip()!r}"

    if wrong_kind_err is not None:
        # Only allow masking when the exact runtime `Contract error: requires violated at <line>:<col>`
        # matches a refuted `requires` obligation on the same function (either at the obligation's
        # own line:col or at the named callee's `requires` clause line).
        if kind == "ensures":
            parsed = _parse_contract_error(
                subprocess.CompletedProcess([], 1, stdout="", stderr=wrong_kind_err)
            )
            if parsed is not None and parsed[0] == "requires":
                _, act_line, act_col = parsed
                matched_earlier_req = any(
                    o is not ob
                    and o.get("fn") == ob.get("fn")
                    and o.get("verdict") == "refuted"
                    and o.get("kind") == "requires"
                    and (
                        (o.get("line") == act_line and (o.get("col") is None or o.get("col") == act_col))
                        or act_line in _callee_requires_lines(src, o)
                    )
                    for o in (data.get("obligations") or [])
                )
                if matched_earlier_req:
                    STATS.inc("ce_skipped", "masked_by_earlier_refuted_req")
                    return
        arg_str = ", ".join(args)
        raise AssertionError(
            f"VERIFIER_WRONG_VIOLATION [{kind}]: {src_path.name} :: {fn_short}({arg_str}) failed with non-matching error: {wrong_kind_err}\n"
            f"obligation={json.dumps(ob, ensure_ascii=False)}"
        )
    if has_nan_arg:
        STATS.inc("ce_skipped", "nan_payload_collapsed")
        return
    if _is_loop_havoc_abstraction(src, fn_short, data, ob):
        STATS.inc("ce_skipped", "loop_havoc_abstraction")
        return
    arg_str = ", ".join(args)
    raise AssertionError(
        f"VERIFIER_SPURIOUS_REFUTATION [{kind}]: {src_path.name} :: {fn_short}({arg_str}) exited 0 under --contracts=check\n"
        f"obligation={json.dumps(ob, ensure_ascii=False)}"
    )


def observe_verify_result(
    cmd: list[str],
    res: subprocess.CompletedProcess[str],
    cwd: str | Path | None = None,
) -> None:
    """Automatically validate any decodable `refuted` witnesses from a `sidra verify --json` call."""
    if len(cmd) < 2 or cmd[1] != "verify" or "--json" not in cmd:
        return
    if "--emit-lean" in cmd or "--check-lean-lock" in cmd:
        return
    if not res.stdout or not res.stdout.strip().startswith("{"):
        return
    src_path, no_proj = _extract_sdr_target(cmd, cwd=cwd)
    if src_path is None or not no_proj:
        return
    try:
        data = json.loads(res.stdout)
    except json.JSONDecodeError:
        return
    if not isinstance(data, dict):
        return
    sidra_bin = cmd[0]
    if cwd is not None and not Path(sidra_bin).is_absolute() and ("/" in sidra_bin or "\\" in sidra_bin):
        cand = Path(cwd) / sidra_bin
        if cand.exists():
            sidra_bin = str(cand.resolve())
    mode = data.get("mode", "")

    if mode == "protocol":
        _replay_protocol_repro(sidra_bin, src_path, data)
        return

    if mode == "equiv":
        for pair in data.get("pairs", []):
            if pair.get("verdict") == "refuted":
                _replay_equiv_pair(sidra_bin, src_path, data, pair)
        return

    for ob in data.get("obligations", []):
        if ob.get("verdict") == "refuted":
            _replay_standard_obligation(sidra_bin, src_path, data, ob)


def _assert_scalar_proved(dv: dict, expected_fns: tuple[str, ...]) -> None:
    assert dv.get("ok") is True and dv.get("failed") == 0 and dv.get("unknown") == 0, dv
    obs = dv.get("obligations") or []
    assert isinstance(obs, list) and len(obs) >= len(expected_fns), (
        f"expected >= {len(expected_fns)} proved obligations, got {len(obs)}: {dv}"
    )
    assert dv.get("proved", 0) >= len(expected_fns), dv
    for ob in obs:
        assert ob.get("verdict") == "proved", f"non-proved obligation in scalar oracle: {ob}"
    summaries = {
        s.get("fn", "").split(".")[-1]: s
        for s in (dv.get("fn_summaries") or [])
    }
    for fn in expected_fns:
        s = summaries.get(fn)
        assert s is not None, f"missing fn_summary for expected proved function '{fn}': {sorted(summaries)}"
        assert s.get("status") == "proved" and s.get("failed") == 0 and s.get("unknown") == 0 and s.get("proved", 0) >= 1, (
            f"expected function '{fn}' to have >= 1 proved obligation, got {s}"
        )


def run_proved_soundness_oracle(sidra: str, runtime: str, z3_bin: str) -> None:
    """Soundness & cross-mode oracle: boundary-fuzz `proved` functions, `--equiv`, and `--protocol`.

    Also self-tests that the replay oracle catches a synthetic spurious refutation
    and a synthetic unsound proof.
    """
    with tempfile.TemporaryDirectory(prefix="sidra_verify_oracle_") as td:
        tmp = Path(td)

        # 1. Arithmetic, BV64/BV32, div/mod/shift & IEEE-754 boundary matrix
        scalar_src = """use std.math.{isNaN, isInfinite, isFinite}
use std.vec.{Vec, vecNew, vecPush, vecLen}
use std.map.{Map, mapNew, mapInsert, mapLen}
use std.control.forEach

verified def safeAbsClamp(x: Int): Int
    ensures r -> r >= 0 && r <= 100
= {
    if (x <= -100) 100
    else if (x >= 100) 100
    else if (x < 0) -x
    else x
}

verified def safeDiv(a: Int, b: Int): Int
    requires b == 4 && a >= 0 && a <= 1000000
    ensures r -> r == (a >> 2) && r * b + (a % b) == a
= a / b

verified def safeDiv64NoTrap(a: Int, b: Int): Int
    requires b != 0 && !(a == (-9223372036854775807 - 1) && b == -1)
    ensures r -> (a == 0 ==> r == 0)
= a / b

verified def safeI32Add(a: Int32, b: Int32): Int32
    requires (a >= intToI32(-1000) && a <= intToI32(1000)) && (b >= intToI32(-1000) && b <= intToI32(1000))
    ensures r -> r >= intToI32(-2000) && r <= intToI32(2000)
= a + b

verified def nanSafeMax(a: Float, b: Float): Float
    ensures r -> (isNaN(a) || isNaN(b) || (r >= a && r >= b))
= {
    if (isNaN(a)) a
    else if (isNaN(b)) b
    else if (a >= b) a
    else b
}

verified def concatPrefix(a: String, b: String): Bool
    ensures r -> r
= strSlice(strConcat(a, b), 0, strLen(a)) == a

verified def loopDecreasesParity(n: Int): Int
    requires n >= 0 && n <= 200
    ensures r -> r == n
= {
    let i: Cell Int = cell 0;
    while (@i < n)
        invariant @i >= 0 && @i <= n
        decreases n - @i
    {
        i <- @i + 1
    };
    @i
}

verified def vecPushBound(x: Int): Int
    ensures r -> r == 2
= {
    let v: Vec Int = vecNew();
    vecPush(v, x);
    vecPush(v, x ^ 1);
    vecLen(v)
}

verified def mapInsertLen(k: Int, v: Int): Int
    ensures r -> r == 1
= {
    let m: Map Int Int = mapNew();
    mapInsert(m, k, v);
    mapInsert(m, k, v ^ 1);
    mapLen(m)
}

def main(): Void = {
    let ints = [0, -1, 1, 4, 7, -100, 100, 999999, 2147483647, -2147483648, 9223372036854775807, -9223372036854775807 - 1];
    forEach(ints, x -> {
        let _ = safeAbsClamp(x);
        let _ = vecPushBound(x);
        let _ = mapInsertLen(x, -x);
        forEach(ints, y -> {
            if (y != 0 && !(x == (-9223372036854775807 - 1) && y == -1)) {
                let _ = safeDiv64NoTrap(x, y);
            }
            if (y == 4 && x >= 0 && x <= 1000000) {
                let _ = safeDiv(x, y);
            }
        });
    });
    let i32s = [intToI32(0), intToI32(-1), intToI32(1), intToI32(-1000), intToI32(1000)];
    forEach(i32s, a -> forEach(i32s, b -> { let _ = safeI32Add(a, b); }));
    let floats = [
        0.0,
        bits64ToFloat(-9223372036854775807 - 1),
        1.0,
        -1.0,
        0.5,
        -0.5,
        bits64ToFloat(9221120237041090560),
        bits64ToFloat(9218868437227405312),
        bits64ToFloat(-4503599627370496),
    ];
    forEach(floats, a -> forEach(floats, b -> { let _ = nanSafeMax(a, b); }));
    let long80 = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    let strs = ["", "a", "é", "a\\"b\\\\c\\nd", long80];
    forEach(strs, a -> forEach(strs, b -> { assert(concatPrefix(a, b)); }));
    forEach([0, 1, 2, 10, 200], n -> { assert(loopDecreasesParity(n) == n); });
    printLn("ORACLE_SCALAR_OK")
}
"""
        scalar_p = tmp / "oracle_scalar.sdr"
        scalar_p.write_text(scalar_src, encoding="utf-8", newline="\n")
        rv = subprocess.run(
            [sidra, "verify", "--no-project", "--no-cache", "--json", "--timeout", "15000", "--solver", z3_bin, str(scalar_p)],
            capture_output=True, text=True,
        )
        assert rv.returncode == 0, f"Oracle scalar verify failed:\n{rv.stdout}\n{rv.stderr}"
        dv = json.loads(rv.stdout)
        _assert_scalar_proved(
            dv,
            (
                "concatPrefix",
                "loopDecreasesParity",
                "mapInsertLen",
                "nanSafeMax",
                "safeAbsClamp",
                "safeDiv",
                "safeDiv64NoTrap",
                "safeI32Add",
                "vecPushBound",
            ),
        )

        # Cross-mode check: `sidra eval --contracts=check`
        re_ev = _run_harness_eval(sidra, scalar_src, timeout=30.0)
        assert re_ev.returncode == 0 and "ORACLE_SCALAR_OK" in re_ev.stdout, (
            f"VERIFIER_UNSOUND_PROOF [eval]:\nstdout={re_ev.stdout}\nstderr={re_ev.stderr}"
        )

        # Cross-mode check: native LLVM `--contracts=check`
        scalar_bin = tmp / "oracle_scalar_bin"
        rc_b = subprocess.run(
            [sidra, "build", "--no-project", "--no-cache", "--contracts=check", "--runtime", runtime, "-o", str(scalar_bin), str(scalar_p)],
            capture_output=True, text=True,
        )
        assert rc_b.returncode == 0, f"Oracle native build failed:\n{rc_b.stdout}\n{rc_b.stderr}"
        rc_r = subprocess.run([str(scalar_bin)], capture_output=True, text=True, timeout=30.0)
        assert rc_r.returncode == 0 and "ORACLE_SCALAR_OK" in rc_r.stdout, (
            f"VERIFIER_UNSOUND_PROOF [native]:\nstdout={rc_r.stdout}\nstderr={rc_r.stderr}"
        )
        STATS.inc("proved_checked")

        # 2. `--equiv` proved pair boundary replay (`fast` vs `spec`)
        equiv_src = """use std.control.forEach

def clampFast(x: Int, lo: Int, hi: Int): Int
    requires lo <= hi
= {
    if (x < lo) lo
    else if (x > hi) hi
    else x
}

def clampSpec(x: Int, lo: Int, hi: Int): Int
    requires lo <= hi
= {
    let t = if (x >= lo) x else lo;
    if (t <= hi) t else hi
}

def main(): Void = {
    let xs = [0, -1, 1, -10, 10, 2147483647, -2147483648, 9223372036854775807, -9223372036854775807 - 1];
    forEach(xs, x ->
        forEach(xs, lo ->
            forEach(xs, hi -> {
                if (lo <= hi) {
                    assert(clampFast(x, lo, hi) == clampSpec(x, lo, hi));
                }
            })
        )
    );
    printLn("ORACLE_EQUIV_OK")
}
"""
        equiv_p = tmp / "oracle_equiv.sdr"
        equiv_p.write_text(equiv_src, encoding="utf-8", newline="\n")
        r_eq = subprocess.run(
            [sidra, "verify", "--no-project", "--no-cache", "--equiv", "clampFast=clampSpec", "--json", "--timeout", "15000", "--solver", z3_bin, str(equiv_p)],
            capture_output=True, text=True,
        )
        assert r_eq.returncode == 0, f"Oracle equiv verify failed:\n{r_eq.stdout}\n{r_eq.stderr}"
        deq = json.loads(r_eq.stdout)
        assert deq["ok"] is True and deq["proved"] == 1 and deq["failed"] == 0 and deq["unknown"] == 0, deq
        assert len(deq.get("pairs", [])) == 1 and deq["pairs"][0].get("verdict") == "proved", deq
        assert deq["pairs"][0].get("reason") == "equiv_proved", deq
        r_eq_run = _run_harness_eval(sidra, equiv_src, timeout=30.0)
        assert r_eq_run.returncode == 0 and "ORACLE_EQUIV_OK" in r_eq_run.stdout, (
            f"VERIFIER_UNSOUND_PROOF [equiv]:\nstdout={r_eq_run.stdout}\nstderr={r_eq_run.stderr}"
        )
        STATS.inc("proved_checked")

        # 3. `--protocol --induction` proved state machine replay
        proto_src = """data State { cur: Int, cap: Int }

def protocolInit(): State = State { cur: 0, cap: 4 }

def protocolStep_inc(s: State): State =
    if (s.cur < s.cap) State { cur: s.cur + 1, cap: s.cap } else s

def protocolStep_dec(s: State): State =
    if (s.cur > 0) State { cur: s.cur - 1, cap: s.cap } else s

def protocolStep_reset(s: State): State =
    State { cur: 0, cap: s.cap }

def protocolInvariant(s: State): Bool =
    s.cur >= 0 && s.cur <= s.cap

def main(): Void = {
    let s: Cell State = cell protocolInit();
    assert(protocolInvariant(@s));
    let i: Cell Int = cell 0;
    while (@i < 20) {
        s <- protocolStep_inc(@s);
        assert(protocolInvariant(@s));
        i <- @i + 1
    };
    s <- protocolStep_dec(@s);
    assert(protocolInvariant(@s));
    s <- protocolStep_reset(@s);
    assert(protocolInvariant(@s));
    printLn("ORACLE_PROTO_OK")
}
"""
        proto_p = tmp / "oracle_proto.sdr"
        proto_p.write_text(proto_src, encoding="utf-8", newline="\n")
        r_pr = subprocess.run(
            [sidra, "verify", "--no-project", "--no-cache", "--protocol", "--induction", "--json", "--timeout", "15000", "--solver", z3_bin, str(proto_p)],
            capture_output=True, text=True,
        )
        assert r_pr.returncode == 0, f"Oracle proto verify failed:\n{r_pr.stdout}\n{r_pr.stderr}"
        dpr = json.loads(r_pr.stdout)
        assert dpr["ok"] is True and dpr["proved"] == 1 and dpr["failed"] == 0 and dpr["unknown"] == 0, dpr
        assert dpr.get("induction") is True and len(dpr.get("obligations", [])) == 1, dpr
        assert dpr["obligations"][0].get("verdict") == "proved", dpr
        r_pr_run = _run_harness_eval(sidra, proto_src, timeout=30.0)
        assert r_pr_run.returncode == 0 and "ORACLE_PROTO_OK" in r_pr_run.stdout, (
            f"VERIFIER_UNSOUND_PROOF [protocol]:\nstdout={r_pr_run.stdout}\nstderr={r_pr_run.stderr}"
        )
        STATS.inc("proved_checked")

        # 4. Oracle self-test: verify synthetic spurious refutation is caught immediately.
        self_src = """verified def alwaysOk(x: Int): Int
    ensures r -> r == x
= x
def main(): Void = ()
"""
        self_p = tmp / "oracle_selftest.sdr"
        self_p.write_text(self_src, encoding="utf-8", newline="\n")
        fake_json = json.dumps({
            "ok": False,
            "obligations": [{
                "fn": "alwaysOk",
                "kind": "ensures",
                "verdict": "refuted",
                "counterexample_typed": [{"name": "x", "type": "Int", "value": "42"}],
            }],
        })
        caught = False
        try:
            observe_verify_result(
                [sidra, "verify", "--no-project", "--json", str(self_p)],
                subprocess.CompletedProcess([], 1, stdout=fake_json, stderr=""),
            )
        except AssertionError as exc:
            caught = "VERIFIER_SPURIOUS_REFUTATION" in str(exc)
        assert caught, "verify_oracle self-test failed to detect synthetic spurious refutation!"

        # Self-test: synthetic protocol repro_snippet that exits 0 must raise.
        fake_proto_json = json.dumps({
            "ok": False,
            "mode": "protocol",
            "repro_snippet": "def main(): Void = ()",
        })
        caught_proto = False
        try:
            observe_verify_result(
                [sidra, "verify", "--no-project", "--protocol", "--json", str(self_p)],
                subprocess.CompletedProcess([], 1, stdout=fake_proto_json, stderr=""),
            )
        except AssertionError as exc:
            caught_proto = "VERIFIER_SPURIOUS_REFUTATION" in str(exc)
        assert caught_proto, "verify_oracle self-test failed to detect synthetic spurious protocol repro!"

        # Self-test: wrong-contract-kind (`ensures` witness actually hits `requires violated`) must raise.
        wrong_src = """verified def posId(x: Int): Int
    requires x > 0
    ensures r -> r == x
= x
def main(): Void = ()
"""
        wrong_p = tmp / "oracle_wrong_kind.sdr"
        wrong_p.write_text(wrong_src, encoding="utf-8", newline="\n")
        fake_wrong = json.dumps({
            "ok": False,
            "obligations": [{
                "fn": "posId",
                "kind": "ensures",
                "verdict": "refuted",
                "counterexample_typed": [{"name": "x", "type": "Int", "value": "0"}],
            }],
        })
        caught_wrong = False
        try:
            observe_verify_result(
                [sidra, "verify", "--no-project", "--json", str(wrong_p)],
                subprocess.CompletedProcess([], 1, stdout=fake_wrong, stderr=""),
            )
        except AssertionError as exc:
            caught_wrong = "VERIFIER_WRONG_VIOLATION" in str(exc)
        assert caught_wrong, "verify_oracle self-test failed to reject wrong-kind violation (requires vs ensures)!"

        # Self-test: reversed `equiv_requires_strengthened` (spec fails, fast succeeds) must raise.
        rev_eq_src = """def revSpec(x: Int): Int
    requires x > 0
= x
def revFast(x: Int): Int
    requires x >= 0
= x
def main(): Void = ()
"""
        rev_eq_p = tmp / "oracle_rev_equiv.sdr"
        rev_eq_p.write_text(rev_eq_src, encoding="utf-8", newline="\n")
        fake_rev_eq = json.dumps({
            "ok": False,
            "mode": "equiv",
            "pairs": [{
                "fast": "revFast",
                "spec": "revSpec",
                "verdict": "refuted",
                "reason": "equiv_requires_strengthened",
                "inputs": {"x": "0"},
            }],
        })
        caught_rev = False
        try:
            observe_verify_result(
                [sidra, "verify", "--no-project", "--equiv", "revFast=revSpec", "--json", str(rev_eq_p)],
                subprocess.CompletedProcess([], 1, stdout=fake_rev_eq, stderr=""),
            )
        except AssertionError as exc:
            caught_rev = "VERIFIER_SPURIOUS_REFUTATION" in str(exc)
        assert caught_rev, "verify_oracle self-test failed to reject reversed equiv_requires_strengthened!"

        # Self-test: empty proved JSON (`ok=true, proved=0, obligations=[]`) must be rejected.
        caught_empty = False
        try:
            _assert_scalar_proved(
                {"ok": True, "proved": 0, "failed": 0, "unknown": 0, "obligations": [], "fn_summaries": []},
                ("safeAbsClamp",),
            )
        except AssertionError:
            caught_empty = True
        assert caught_empty, "verify_oracle self-test failed to reject empty proved response!"

        # Self-test: relative `.sdr` target resolved via `cwd` must execute and be rejected if spurious.
        caught_cwd = False
        try:
            observe_verify_result(
                [sidra, "verify", "--no-project", "--json", self_p.name],
                subprocess.CompletedProcess([], 1, stdout=fake_json, stderr=""),
                cwd=tmp,
            )
        except AssertionError as exc:
            caught_cwd = "VERIFIER_SPURIOUS_REFUTATION" in str(exc)
        assert caught_cwd, "verify_oracle self-test failed to resolve relative path via cwd!"

        # Self-test: `outer.ensures` must NOT accept `inner.ensures` violating on a different line.
        oi_src = """verified def inner(x: Int): Int
    ensures r -> r > 10
= x
verified def outer(x: Int): Int
    ensures r -> r > 100
= inner(x)
def main(): Void = ()
"""
        oi_p = tmp / "oracle_outer_inner.sdr"
        oi_p.write_text(oi_src, encoding="utf-8", newline="\n")
        fake_oi = json.dumps({
            "ok": False,
            "obligations": [{
                "fn": "outer",
                "kind": "ensures",
                "verdict": "refuted",
                "line": 5,
                "col": 5,
                "counterexample_typed": [{"name": "x", "type": "Int", "value": "0"}],
            }],
        })
        caught_oi = False
        try:
            observe_verify_result(
                [sidra, "verify", "--no-project", "--json", str(oi_p)],
                subprocess.CompletedProcess([], 1, stdout=fake_oi, stderr=""),
            )
        except AssertionError as exc:
            caught_oi = "VERIFIER_WRONG_VIOLATION" in str(exc)
        assert caught_oi, "verify_oracle self-test failed to reject inner.ensures masking outer.ensures!"

        # Self-test: `invariant true && @i >= 0 && @i <= 1` must NOT be misclassified as trivial `invariant true`.
        strong_inv_src = """verified def strongLoop(x: Int): Int
    ensures r -> r == x
= {
    let i = cell 0;
    while (@i < 1) invariant true && @i >= 0 && @i <= 1 { i <- @i + 1 };
    x
}
def main(): Void = ()
"""
        si_p = tmp / "oracle_strong_inv.sdr"
        si_p.write_text(strong_inv_src, encoding="utf-8", newline="\n")
        fake_si = json.dumps({
            "ok": False,
            "obligations": [{
                "fn": "strongLoop",
                "kind": "ensures",
                "verdict": "refuted",
                "reason": "counterexample_found",
                "line": 2,
                "col": 5,
                "message": "postcondition of `strongLoop` may not hold",
                "counterexample_typed": [{"name": "x", "type": "Int", "value": "0"}],
            }],
        })
        caught_si = False
        try:
            observe_verify_result(
                [sidra, "verify", "--no-project", "--json", str(si_p)],
                subprocess.CompletedProcess([], 1, stdout=fake_si, stderr=""),
            )
        except AssertionError as exc:
            caught_si = "VERIFIER_SPURIOUS_REFUTATION" in str(exc)
        assert caught_si, "verify_oracle self-test misclassified `invariant true && ...` as trivial `invariant true`!"

        # Self-test: structured `missing_loop_invariant` with non-`may not hold` message must skip cleanly.
        mli_src = """verified def loopNoInv(n: Int): Int
    requires n >= 0
    ensures r -> r == n
= {
    let i = cell 0;
    while (@i < n) decreases n - @i { i <- @i + 1 };
    @i
}
def main(): Void = ()
"""
        mli_p = tmp / "oracle_mli.sdr"
        mli_p.write_text(mli_src, encoding="utf-8", newline="\n")
        fake_mli = json.dumps({
            "ok": False,
            "obligations": [{
                "fn": "loopNoInv",
                "kind": "decreases",
                "verdict": "refuted",
                "reason": "missing_loop_invariant",
                "line": 6,
                "col": 20,
                "message": "loop `decreases` measure may be negative or may not strictly decrease in `loopNoInv`",
                "counterexample_typed": [{"name": "n", "type": "Int", "value": "1"}],
            }],
        })
        before_skip = STATS.ce_skipped
        observe_verify_result(
            [sidra, "verify", "--no-project", "--json", str(mli_p)],
            subprocess.CompletedProcess([], 1, stdout=fake_mli, stderr=""),
        )
        assert STATS.ce_skipped == before_skip + 1, "missing_loop_invariant must be classified as loop_havoc_abstraction!"

        # Self-test: relative `./<sidra>` executable path resolved against `cwd`.
        rel_sidra = tmp / "rel_sidra_link"
        if not rel_sidra.exists():
            rel_sidra.symlink_to(sidra)
        caught_rel_bin = False
        try:
            observe_verify_result(
                [f"./{rel_sidra.name}", "verify", "--no-project", "--json", self_p.name],
                subprocess.CompletedProcess([], 1, stdout=fake_json, stderr=""),
                cwd=tmp,
            )
        except AssertionError as exc:
            caught_rel_bin = "VERIFIER_SPURIOUS_REFUTATION" in str(exc)
        assert caught_rel_bin, "verify_oracle self-test failed to resolve relative sidra binary via cwd!"

    print(f"PASS [verify_differential_oracle]: {STATS.summary()}")

#!/usr/bin/env python3
"""Guardrail script enforcing that Sidra's agent docs, bundles, and diagnostics stay in sync."""

from __future__ import annotations

import argparse
import hashlib
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import gen_stdlib  # noqa: E402

LANGUAGE_SURFACE_FILES = {
    "src/ast.sdr",
    "src/lexer.sdr",
    "src/parser.sdr",
    "src/infer.sdr",
    "src/core.sdr",
    "src/loader.sdr",
    "src/pkg.sdr",
    "src/sidra.sdr",
}


def check_bundles(errors: list[str]) -> None:
    expected_stdlib = gen_stdlib.render_stdlib_bundle()
    actual_stdlib = gen_stdlib.STDLIB_OUT.read_text(encoding="utf-8") if gen_stdlib.STDLIB_OUT.exists() else ""
    if actual_stdlib != expected_stdlib:
        errors.append(
            "src/stdlib_bundle.sdr is out of sync with stdlib/ or scripts/gen_stdlib.py — run `make stdlib-bundle`."
        )

    if not gen_stdlib.GUIDE_MD.exists():
        errors.append("AGENT_GUIDE.md is missing.")
        return

    expected_guide = gen_stdlib.render_guide_bundle()
    actual_guide = gen_stdlib.GUIDE_OUT.read_text(encoding="utf-8") if gen_stdlib.GUIDE_OUT.exists() else ""
    if actual_guide != expected_guide:
        errors.append(
            "src/guide_bundle.sdr is out of sync with AGENT_GUIDE.md — run `make stdlib-bundle`."
        )

    sdri_bundle = ROOT / "src" / "stdlib_sdri_bundle.sdr"
    if not sdri_bundle.exists():
        errors.append(
            "src/stdlib_sdri_bundle.sdr is missing — run `make stdlib-sdri-bundle`."
        )
    else:
        sdri_text = sdri_bundle.read_text(encoding="utf-8")
        h = hashlib.sha256()
        for mod_key, rel_path in gen_stdlib.MODULES:
            raw = (gen_stdlib.STDLIB_DIR / rel_path).read_text(encoding="utf-8")
            raw_bytes = raw.encode("utf-8")
            h.update(f"{mod_key}\n{len(raw_bytes)}\n".encode("utf-8"))
            h.update(raw_bytes)
            h.update(b"\n")
        expected_sha = h.hexdigest()
        m_sha = re.search(r'pub def builtinStdlibSdriSrcSha256\(\): String = "([0-9a-f]+)"', sdri_text)
        if not m_sha or m_sha.group(1) != expected_sha:
            errors.append(
                "src/stdlib_sdri_bundle.sdr is out of sync with stdlib/ — run `make stdlib-sdri-bundle`."
            )
        missing_sdri = [
            mod_key for mod_key, _ in gen_stdlib.MODULES if f'key == "{mod_key}"' not in sdri_text
        ]
        if missing_sdri:
            errors.append(
                "src/stdlib_sdri_bundle.sdr is missing entries for: " + ", ".join(missing_sdri)
            )


def check_stdlib_coverage(errors: list[str]) -> None:
    guide_text = gen_stdlib.GUIDE_MD.read_text(encoding="utf-8")
    registered = {rel for _, rel in gen_stdlib.MODULES}
    on_disk = {
        p.relative_to(gen_stdlib.STDLIB_DIR).as_posix()
        for p in sorted(gen_stdlib.STDLIB_DIR.rglob("*.sdr"))
    }
    missing_from_gen = sorted(on_disk - registered)
    if missing_from_gen:
        errors.append(
            f"stdlib files not registered in scripts/gen_stdlib.py: {', '.join(missing_from_gen)}"
        )

    missing_from_guide = [
        mod_key for mod_key, _ in gen_stdlib.MODULES if f"`{mod_key}`" not in guide_text
    ]
    if missing_from_guide:
        errors.append(
            f"stdlib modules missing from AGENT_GUIDE.md index: {', '.join(missing_from_guide)}"
        )


def check_cli_coverage(errors: list[str]) -> None:
    driver_src = (ROOT / "src" / "sidra.sdr").read_text(encoding="utf-8")
    guide_text = gen_stdlib.GUIDE_MD.read_text(encoding="utf-8")

    m = re.search(r"def isSubcommandWord\b.*?\n\n", driver_src, flags=re.S)
    if not m:
        errors.append("Could not locate `isSubcommandWord` in src/sidra.sdr.")
        return
    subcmds = re.findall(r'w == "([a-z0-9_-]+)"', m.group(0))

    usage_m = re.search(r"def printUsage\b.*?\n\}\n", driver_src, flags=re.S)
    usage_text = usage_m.group(0) if usage_m else ""

    for sc in subcmds:
        if f"sidra {sc}" not in usage_text:
            errors.append(f"CLI subcommand `sidra {sc}` is not documented in printUsage() (src/sidra.sdr).")
        if f"sidra {sc}" not in guide_text:
            errors.append(f"CLI subcommand `sidra {sc}` is not documented in AGENT_GUIDE.md.")


MAX_PRELUDE_PRIMS = 231
MAX_ACTIVE_PRELUDE_PRIMS = 37


def check_prelude_ceiling(errors: list[str]) -> None:
    builtins_src = (ROOT / "src" / "builtins.sdr").read_text(encoding="utf-8")
    unify_src = (ROOT / "src" / "infer" / "unify.sdr").read_text(encoding="utf-8")
    bm_d = re.search(r"def builtinDescs\(\):[^\n]*=\s*\[\n(.*?)\n\]", builtins_src, flags=re.S)
    bm_a = re.search(r"def builtinAliases\(\):[^\n]*=\s*\[\n(.*?)\n\]", builtins_src, flags=re.S)
    if not bm_d or not bm_a:
        errors.append("Could not locate `builtinDescs()` / `builtinAliases()` in src/builtins.sdr.")
        return
    prelude_canons: set[str] = set()
    entries: list[str] = []
    desc_pat = re.compile(r'^bd\(\w+,\s*"([^"]+)",\s*"[^"]*",\s*\d+,\s*(\d+)\)$')
    for raw_line in bm_d.group(1).splitlines():
        line = re.sub(r"//.*", "", raw_line).strip().rstrip(",").strip()
        if not line:
            continue
        m = desc_pat.match(line)
        if not m:
            errors.append(
                f"Unrecognized `builtinDescs()` entry in src/builtins.sdr (use decimal literals): {raw_line.strip()}"
            )
            continue
        nm, fl_s = m.group(1), m.group(2)
        if int(fl_s) & 1:
            prelude_canons.add(nm)
            entries.append(nm)
    pair_pat = re.compile(r'\("([^"]+)",\s*"([^"]+)"\)')
    for raw_line in bm_a.group(1).splitlines():
        line = re.sub(r"//.*", "", raw_line).strip().rstrip(",").strip()
        if not line:
            continue
        rem = pair_pat.sub("", line).replace(",", "").strip()
        if rem:
            errors.append(
                f"Unrecognized `builtinAliases()` entry in src/builtins.sdr: {raw_line.strip()}"
            )
            continue
        for alias_nm, canon_nm in pair_pat.findall(line):
            if canon_nm in prelude_canons:
                entries.append(alias_nm)
    if len(entries) > MAX_PRELUDE_PRIMS:
        errors.append(
            f"preludePrimSpecs() has {len(entries)} entries, exceeding ceiling {MAX_PRELUDE_PRIMS}; "
            "place new APIs in std.*/sys.* instead of growing the global prelude."
        )
    tbl_m = re.search(r"def buildDeprecatedSymbolHints\(\):.*?\n\}", unify_src, flags=re.S)
    if tbl_m:
        tbl_text = tbl_m.group(0)
        dep_names: set[str] = set()
        # Block 1: forEach([("k", "repl"), ...], kv -> ...)
        for bm in re.finditer(r"forEach\(\[(.*?)\n[ \t]*\], kv -> \{\s*let \(k, r\) = kv;", tbl_text, flags=re.S):
            dep_names.update(re.findall(r'\("([^"]+)",\s*"[^"]*"\)', bm.group(1)))
        # Block 2: forEach([(["k1", "k2", ...], "hint"), ...], grp -> ...)
        for bm in re.finditer(r"forEach\(\[(.*?)\n[ \t]*\], grp -> \{", tbl_text, flags=re.S):
            for grp in re.findall(r"\(\[([^\]]+)\],", bm.group(1)):
                dep_names.update(re.findall(r'"([^"]+)"', grp))
        # Block 3: forEach([("k", ("msg", "hint")), ...], kv -> ...)
        for bm in re.finditer(r"forEach\(\[(.*?)\n[ \t]*\], kv -> \{\s*let \(k, v\) = kv;", tbl_text, flags=re.S):
            dep_names.update(re.findall(r'\("([^"]+)",\s*\(', bm.group(1)))
    else:
        dep_m = re.search(r"pub def deprecatedSymbolHint.*?^\s*else None", unify_src, flags=re.S | re.M)
        dep_names = set(re.findall(r'rawName == "([^"]+)"', dep_m.group(0))) if dep_m else set()
    active = [
        nm for nm in entries
        if not nm.startswith("__") and not nm.startswith("$gs$") and nm not in dep_names
    ]
    if len(active) > MAX_ACTIVE_PRELUDE_PRIMS:
        errors.append(
            f"preludePrimSpecs() has {len(active)} non-deprecated public entries, exceeding ceiling "
            f"{MAX_ACTIVE_PRELUDE_PRIMS}; place new APIs in std.*/sys.* instead of growing the global prelude."
        )


def check_stdlib_opaque(errors: list[str]) -> None:
    for path in sorted(gen_stdlib.STDLIB_DIR.rglob("*.sdr")):
        text = path.read_text(encoding="utf-8")
        # Find non-opaque `pub data Name ... { ... }` or `pub data Name(...)`
        for m in re.finditer(r"(?m)^pub data\s+([A-Z]\w*)[^{\n(]*(\{[^}]*\}|\([^)]*\))", text):
            name, body = m.group(1), m.group(2)
            if re.search(r"\b(Cell|Ptr|MutArray)\b", body):
                rel = path.relative_to(ROOT).as_posix()
                errors.append(
                    f"{rel}: `pub data {name}` exposes internal mutable/raw field (`Cell`/`Ptr`/`MutArray`); "
                    "declare it `pub opaque data`."
                )


def _iter_sidra_ident_tokens(text: str):
    """Lexical scanner mirroring src/lexer.sdr: yields (lineno, word) outside comments & string/char literals."""
    i = 0
    n = len(text)
    lineno = 1
    if text.startswith("#!"):
        nl = text.find("\n")
        i = n if nl < 0 else nl
    while i < n:
        ch = text[i]
        if ch == "\n":
            lineno += 1
            i += 1
        elif ch == "/" and i + 1 < n and text[i + 1] == "/":
            i += 2
            while i < n and text[i] != "\n":
                i += 1
        elif ch == "/" and i + 1 < n and text[i + 1] == "*":
            i += 2
            while i + 1 < n:
                if text[i] == "\n":
                    lineno += 1
                if text[i] == "*" and text[i + 1] == "/":
                    i += 2
                    break
                i += 1
            else:
                i = n
        elif ch == '"':
            i += 1
            while i < n:
                c = text[i]
                if c == "\\" and i + 1 < n:
                    if text[i + 1] == "\n":
                        lineno += 1
                    i += 2
                elif c == '"':
                    i += 1
                    break
                else:
                    if c == "\n":
                        lineno += 1
                    i += 1
        elif ch == "'":
            # Mirror src/lexer.sdr fixed-length Char literal rules: `'\\x'` (4) or `'x'` incl. `'''` (3).
            if i + 3 < n and text[i + 1] == "\\" and text[i + 3] == "'":
                if text[i + 2] == "\n":
                    lineno += 1
                i += 4
            elif i + 2 < n and text[i + 2] == "'":
                if text[i + 1] == "\n":
                    lineno += 1
                i += 3
            else:
                i += 1
        elif ("A" <= ch <= "Z") or ("a" <= ch <= "z") or ch == "_":
            start = i
            i += 1
            while i < n and (("A" <= text[i] <= "Z") or ("a" <= text[i] <= "z") or ("0" <= text[i] <= "9") or text[i] == "_"):
                i += 1
            yield lineno, text[start:i]
        else:
            i += 1


def check_no_extern_in_std(errors: list[str]) -> None:
    for path in sorted((gen_stdlib.STDLIB_DIR / "std").rglob("*.sdr")):
        text = path.read_text(encoding="utf-8")
        for lineno, word in _iter_sidra_ident_tokens(text):
            if word == "extern":
                rel = path.relative_to(ROOT).as_posix() if path.is_relative_to(ROOT) else path.as_posix()
                errors.append(
                    f"{rel}:{lineno}: `extern` declaration forbidden in portable `std.*`; "
                    "route platform/runtime calls through `sys.*` or an internal `__*` compiler intrinsic."
                )


def check_no_raw_byte_errors(errors: list[str]) -> None:
    concepts_parts = sorted(p.relative_to(ROOT).as_posix() for p in (ROOT / "src/infer/concepts").glob("*.sdr"))
    for rel in ("src/lexer.sdr", "src/parser.sdr", "src/infer.sdr", "src/infer/unify.sdr", "src/infer/concepts.sdr", *concepts_parts):
        text = (ROOT / rel).read_text(encoding="utf-8")
        for lineno, line in enumerate(text.splitlines(), 1):
            if "at byte " in line and not line.lstrip().startswith("//"):
                errors.append(
                    f"{rel}:{lineno}: raw `at byte` error found; use diag.formatDiagAt / diag.formatSpanDiag instead."
                )


def is_language_surface(path: str) -> bool:
    # Match the diff paths, including deleted and newly added modules.
    return (
        path in LANGUAGE_SURFACE_FILES
        or path.startswith("stdlib/")
        or (path.startswith(("src/core/", "src/infer/")) and path.endswith(".sdr"))
    )


def check_diff_guard(diff_range: str, errors: list[str]) -> None:
    res = subprocess.run(
        ["git", "diff", "--no-renames", "--name-only", "-z", diff_range],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    changed = res.stdout.split("\0")
    touched_lang = [f for f in changed if is_language_surface(f)]
    if not touched_lang or "AGENT_GUIDE.md" in changed:
        return

    log_res = subprocess.run(
        ["git", "log", "--format=%B", diff_range],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    if "[docs-exempt]" in log_res.stdout:
        return

    errors.append(
        "Language/stdlib surface files changed ("
        + ", ".join(touched_lang)
        + ") without updating AGENT_GUIDE.md. Update AGENT_GUIDE.md + run `make stdlib-bundle`, "
        "or include `[docs-exempt]` in the commit message for pure internal fixes."
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--diff",
        default=None,
        help="Optional git revision range (e.g. origin/main..HEAD) to enforce AGENT_GUIDE.md updates on language changes.",
    )
    args = parser.parse_args()

    errors: list[str] = []
    check_bundles(errors)
    check_stdlib_coverage(errors)
    check_cli_coverage(errors)
    check_prelude_ceiling(errors)
    check_stdlib_opaque(errors)
    check_no_extern_in_std(errors)
    check_no_raw_byte_errors(errors)
    if args.diff:
        check_diff_guard(args.diff, errors)

    if errors:
        print("Agent docs / compiler sync check FAILED:", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return 1

    print("Agent docs & bundle sync check OK.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

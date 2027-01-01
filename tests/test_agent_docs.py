"""Exercise the PR diff guard against real add, rename, and deletion diffs."""
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_agent_docs as docs


def main():
    for directory in ("src/core", "src/infer"):
        for module in (docs.ROOT / directory).glob("*.sdr"):
            assert docs.is_language_surface(module.relative_to(docs.ROOT).as_posix())
    assert not docs.is_language_surface("src/core/README.md")
    assert not docs.is_language_surface("src/codegen/js.sdr")

    with TemporaryDirectory() as tmp, patch.object(docs, "ROOT", Path(tmp)):
        def git(*args):
            subprocess.run(
                ["git", "-c", "user.name=Test", "-c", "user.email=test@example.org", *args],
                cwd=tmp, check=True, stdout=subprocess.DEVNULL,
            )

        def check_commit(message, expected=None):
            git("add", "-A")
            git("commit", "--no-gpg-sign", "-m", message)
            errors = []
            docs.check_diff_guard("HEAD^..HEAD", errors)
            if expected:
                assert len(errors) == 1 and expected in errors[0], errors
            else:
                assert not errors, errors

        git("init", "-q")
        git("commit", "--allow-empty", "--no-gpg-sign", "-m", "base")
        module = docs.ROOT / "src/core/future.sdr"
        module.parent.mkdir(parents=True)
        module.write_text("def f() = 1\n")
        check_commit("add", "src/core/future.sdr")
        moved = module.rename(docs.ROOT / "other.sdr")
        check_commit("move outside core", "src/core/future.sdr")
        moved.rename(module)
        check_commit("restore [docs-exempt]")
        module.unlink()
        check_commit("delete", "src/core/future.sdr")
        module.write_text("def f() = 2\n")
        (docs.ROOT / "AGENT_GUIDE.md").touch()
        check_commit("document new module")

    # Fail-closed prelude ceiling checks (migrated from tests/builtins_registry_parity.sh)
    cur_b = (docs.ROOT / "src/builtins.sdr").read_text(encoding="utf-8")
    unify_src = (docs.ROOT / "src/infer/unify.sdr").read_text(encoding="utf-8")

    def run_ceiling(builtins_text):
        with TemporaryDirectory() as td:
            root = Path(td)
            (root / "src" / "infer").mkdir(parents=True)
            (root / "src" / "builtins.sdr").write_text(builtins_text, encoding="utf-8")
            (root / "src" / "infer" / "unify.sdr").write_text(unify_src, encoding="utf-8")
            with patch.object(docs, "ROOT", root):
                errs = []
                docs.check_prelude_ceiling(errs)
                return errs

    assert run_ceiling(cur_b) == [], run_ceiling(cur_b)

    desc_anchor = "def builtinDescs(): List BuiltinDesc = [\n"
    e_expr = run_ceiling(cur_b.replace(desc_anchor, desc_anchor + '    bd(BiProbe, "probe", "Int -> Int", 0, 1 + 32),\n', 1))
    assert any("Unrecognized `builtinDescs()`" in e and "1 + 32" in e for e in e_expr), e_expr

    e_lit = run_ceiling(cur_b.replace(desc_anchor, desc_anchor + '    bd(BiProbe, "probe", "Int -> Int", 0, 33),\n', 1))
    assert any("232" in e for e in e_lit) and any("38" in e for e in e_lit), e_lit

    alias_anchor = "def builtinAliases(): List (String, String) = [\n"
    e_alias = run_ceiling(cur_b.replace(alias_anchor, alias_anchor + "    badAliasEntry(),\n", 1))
    assert any("Unrecognized `builtinAliases()`" in e for e in e_alias), e_alias


if __name__ == "__main__":
    main()

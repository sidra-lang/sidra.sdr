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


if __name__ == "__main__":
    main()

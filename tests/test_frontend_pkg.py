"""Cross-module visibility, source diagnostics and package edit regressions."""

import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest

from test_lsp import LspClient


SIDRA = str(Path(os.environ.get("SIDRA_BIN", "build/sidra2")).resolve())
SEND = """def state = cell 1
concept ReadG a {
    def readG(x: a): Int
}
instance ReadG Int {
    def readG(x: Int): Int = @state + x
}
def main(): Void = {
    let _ = parTabulate(2, (x: Int) -> readG(x));
    ()
}
"""


class Project(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.app = self.root / "app"
        self.src = self.app / "src"
        self.src.mkdir(parents=True)
        self.manifest = self.app / "sidra.toml"
        self.manifest.write_bytes(b'# keep me\r\nname = "app"\r\nentry = "src/main.sdr"\r\n')
        self.lock = self.app / "sidra.lock"
        self.main = self.src / "main.sdr"

    def cli(self, *args, status=0):
        env = dict(os.environ, SIDRA_HOME=str(self.root / "home"),
                   SIDRA_CACHE_DIR=str(self.root / "cache"), SIDRA_CACHE_STATS="1")
        result = subprocess.run([SIDRA, *args], cwd=self.app, env=env,
                                capture_output=True, encoding="utf-8", timeout=30)
        self.assertEqual(result.returncode, status, result.stdout + result.stderr)
        return result

    def test_reexports(self):
        (self.src / "a.sdr").write_text("pub def onlyA(): Int = 11\n")
        (self.src / "b.sdr").write_text("pub def onlyB(): Int = 22\n")
        (self.src / "bridge.sdr").write_text("pub use facade.*\n")
        facade = self.src / "facade.sdr"
        for private, hidden in [("use a.onlyA", "onlyA"), ("use a.*", "onlyA"),
                                ("use a.{onlyA as localA}", "localA")]:
            for public, visible in [("pub use b.*", "onlyB"), ("pub use b.onlyB", "onlyB"),
                                    ("pub use b.onlyB as shared", "shared")]:
                with self.subTest(private=private, public=public):
                    facade.write_text(f"{private}\n{public}\npub def local(): Int = {hidden}()\n")
                    self.main.write_text(f"use bridge.{{local, {visible}}}\ndef main(): Int = local() + {visible}()\n")
                    self.cli("check")
                    self.main.write_text(f"use bridge.{hidden}\ndef main(): Int = {hidden}()\n")
                    cold = self.cli("check", "--no-cache", status=1)
                    self.assertIn(f"item '{hidden}' not found", cold.stderr)
                    warm = self.cli("check", status=1)
                    self.assertIn(cold.stderr.strip(), warm.stderr)

    def test_reexport_target_survives_private_shadow(self):
        (self.src / "a.sdr").write_text("pub def pick(): Int = 1\n")
        (self.src / "b.sdr").write_text('pub def pick(): String = "b"\n')
        self.main.write_text("use facade.pick\ndef main(): Int = pick()\n")
        facade = self.src / "facade.sdr"
        facade.write_text("pub use a.pick\nuse b.pick\n")
        self.cli("check")
        facade.write_text("pub use a.{pick}\nuse b.*\n")
        self.assertIn("check=sdri_hit", self.cli("check").stderr)
        self.cli("check", "--no-cache")

    def test_removing_pub_invalidates_downstream_import(self):
        (self.src / "a.sdr").write_text("pub def onlyA(): Int = 1\n")
        (self.src / "b.sdr").write_text("pub def onlyB(): Int = 2\n")
        facade = self.src / "facade.sdr"
        facade.write_text("pub use a.onlyA\npub use b.*\n")
        self.main.write_text("use facade.onlyA\ndef main(): Int = onlyA()\n")
        self.cli("check")
        facade.write_text("use a.onlyA\npub use b.*\n")
        warm = self.cli("check", status=1)
        cold = self.cli("check", "--no-cache", status=1)
        self.assertIn("item 'onlyA' not found", cold.stderr)
        self.assertIn(cold.stderr.strip(), warm.stderr)

    def test_import_positions(self):
        (self.src / "a.sdr").write_text("def secret(): Int = 1\n")
        for clause, token in [("a.secret as hidden", "secret"), ("a.{secret}", "secret"),
                              ("a.missing", "missing"), ("missing.*", "missing"),
                              ("missing.{}", "missing")]:
            with self.subTest(clause=clause):
                self.main.write_text(f"// comment\n\nuse {clause}\ndef main(): Int = 1\n")
                error = self.cli("check", status=1).stderr
                self.assertIn(f"main.sdr:3:{5 + clause.index(token)}: error[import]", error)
                self.assertIn("near:", error)
                self.assertNotIn("at byte ", error)

    def test_cli_lsp_spans(self):
        (self.src / "lib.sdr").write_text("data Secret { Hidden }\n")
        for path, text, token, line, message in [
            (self.main, "// comment\n\nuse std.str.{intToStr, missingSymbol}\n", "missingSymbol", 2, "not found"),
            (self.main, SEND, "parTabulate", 8, "No instance of 'Send'"),
            (self.src / "dep.sdr", "\nuse std.str.{/* 🪐 */ absent as a}\n", "absent", 1, "not found"),
            (self.src / "dep.sdr", "use lib\n// lib.Secret\npub type Box = /* 🌐 */ lib.Secret\n",
             "lib.Secret", 2, "cannot access private item 'Secret'"),
            (self.src / "dep.sdr", "use lib as l\npub def f(x: l.Secret): Int = 1\n",
             "l.Secret", 1, "cannot access private item 'Secret'"),
        ]:
            with self.subTest(token=token):
                path.write_text(text, encoding="utf-8")
                opened = text if path == self.main else "use dep.*\ndef main(): Int = 1\n"
                self.main.write_text(opened, encoding="utf-8")
                prefix = text.splitlines()[line].split(token)[0]
                start = len(prefix.encode("utf-16-le")) // 2
                col = len(prefix.encode("utf-8")) + 1
                error = json.loads(self.cli("check", "--json", status=1).stdout)["error"]
                self.assertIn(f"{path.name}:{line + 1}:{col}: error[", error)
                self.assertIn(message, error)
                self.assertIn("near:", error)
                self.assertNotIn("at byte ", error)
                client = LspClient(SIDRA, str(self.app), ["--stdio"])
                try:
                    client.request("initialize", {"rootUri": self.app.as_uri(), "capabilities": {}})
                    client.notify("initialized", {})
                    uri = self.main.as_uri()
                    client.notify("textDocument/didOpen", {"textDocument": {
                        "uri": uri, "version": 1, "languageId": "sidra", "text": opened}})
                    client.sync()
                    batches = client.diags_for(path.as_uri())
                    self.assertTrue(batches, client.notifications)
                    diag = next(d for d in batches[-1] if message in d["message"])
                    self.assertEqual(diag["range"], {
                        "start": {"line": line, "character": start},
                        "end": {"line": line, "character": start + len(token)},
                    })
                finally:
                    client.proc.terminate()
                    client.proc.wait(timeout=5)
                    for stream in (client.proc.stdin, client.proc.stdout, client.proc.stderr):
                        stream.close()

    def test_qualified_type_uses_after_edit(self):
        (self.src / "lib.sdr").write_text("data Secret { Hidden }\npub data Public { Pub }\n")
        self.main.write_text("use dep.*\ndef main(): Int = 1\n")
        dep = self.src / "dep.sdr"
        body = "use lib as m\npub type Box = Option m.Public\npub def f(x: m.Public): Int = 1\n"
        dep.write_text(body)
        self.cli("check")
        dep.write_text(body.replace("m.Public", "m.Secret"))
        warm = json.loads(self.cli("check", "--json", status=1).stdout)["errors"]
        cold = json.loads(self.cli("check", "--json", "--no-cache", status=1).stdout)["errors"]
        self.assertEqual(warm, cold)
        # The constraint-prefix parser backtracks over Option m.Secret.
        # Each real source use must still produce exactly one diagnostic.
        self.assertEqual(len(warm), 2)
        self.assertIn("dep.sdr:2:23: error[import]", warm[0])
        self.assertIn("dep.sdr:3:14: error[import]", warm[1])

    def test_failed_add(self):
        broken = self.root / "broken"
        broken.mkdir()
        (broken / "sidra.toml").write_text("name = [\n")
        before = self.manifest.read_bytes()
        for args in [("broken", "--path", "../broken"),
                     ((self.root / "absent.git").as_uri(), "--rev", "deadbeef", "--as", "bad")]:
            with self.subTest(args=args):
                self.cli("add", *args, status=1)
                self.assertEqual(self.manifest.read_bytes(), before)
                self.assertFalse(self.lock.exists())
                self.cli("fetch")

    def git_dep(self, name):
        dep = self.root / name
        dep.mkdir()
        (dep / "sidra.toml").write_text(f'name = "{name}"\n')
        subprocess.run(["git", "init", "-q"], cwd=dep, check=True)
        subprocess.run(["git", "add", "sidra.toml"], cwd=dep, check=True)
        subprocess.run(["git", "-c", "user.name=test", "-c", "user.email=test@example.org",
                        "commit", "--no-gpg-sign", "-qm", "init"], cwd=dep, check=True)
        rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=dep, text=True).strip()
        return dep.as_uri(), "--as", name, "--rev", rev

    def cycle(self):
        lib = self.root / "lib"
        lib.mkdir()
        (lib / "sidra.toml").write_text('name = "lib"\n[deps]\napp = { path = "../app/src/.." }\n')
        self.cli("add", "lib", "--path", "../lib")

    def cycle_sources(self):
        self.cycle()
        lib_src = self.root / "lib" / "src"
        lib_src.mkdir()
        (lib_src / "lib.sdr").write_text("use app.number\npub def read(): Int = number()\n")
        library = self.src / "app.sdr"
        library.write_text("pub def number(): Int = 42\n")
        return library

    def test_cycle_imports_root_library_not_entry(self):
        library = self.cycle_sources()
        program = ("use lib.read\nuse std.str.intToStr\n"
                   "def main(): Void = printLn(intToStr(read()))\n")
        self.main.write_text(program)
        tests = self.app / "tests"
        tests.mkdir()
        (tests / "run.sdr").write_text(program)
        # A harness-only search root must not override the package's library.
        (tests / "app.sdr").write_text("pub def number(): Int = 99\ndef main(): Void = ()\n")
        runtime = str(Path(os.environ.get("SIDRA_RUNTIME", "build/libsidra_runtime.a")).resolve())
        exe = self.app / ("out.exe" if os.name == "nt" else "out")
        self.cli("check")
        self.cli("check", "--no-cache")
        self.cli("check", "--src-root", ".", "src/main.sdr")
        self.cli("build", "--runtime", runtime, "-o", str(exe))
        self.assertEqual(subprocess.check_output([exe], text=True, timeout=10), "42\n")
        self.assertIn("42", self.cli("test", "--runtime", runtime).stdout.splitlines())

        # Now the source modules really do form a cycle.
        library.write_text("use lib.read\npub def number(): Int = read()\n")
        for flags in [(), ("--no-cache",)]:
            error = self.cli("check", *flags, status=1).stderr
            self.assertIn("Circular dependency detected involving module", error)

    def check_shared_model(self, model, foreign, body, expected):
        self.cycle()
        lib_src = self.root / "lib" / "src"
        lib_src.mkdir()
        (lib_src / "lib.sdr").write_text(foreign)
        (self.src / "model.sdr").write_text(model)
        tests = self.app / "tests"
        tests.mkdir()
        runtime = str(Path(os.environ.get("SIDRA_RUNTIME", "build/libsidra_runtime.a")).resolve())
        exe = self.app / ("out.exe" if os.name == "nt" else "out")
        for prefix in ("app.model", "model"):
            with self.subTest(prefix=prefix):
                program = "use std.str.intToStr\nuse " + prefix + body
                self.main.write_text(program)
                (tests / "run.sdr").write_text(program)
                self.cli("check")
                self.cli("check", "--no-cache")
                self.cli("build", "--runtime", runtime, "-o", str(exe))
                self.assertEqual(subprocess.check_output([exe], text=True, timeout=10).strip(), expected)
                self.assertIn(expected, self.cli("test", "--runtime", runtime).stdout.splitlines())

    def test_cycle_short_import_in_package_directory(self):
        self.cycle()
        nested = self.src / "app"
        nested.mkdir()
        (nested / "model.sdr").write_text("pub def number(): Int = 42\n")
        lib = self.root / "lib" / "src" / "lib.sdr"
        lib.parent.mkdir()
        tests = self.app / "tests"
        tests.mkdir()
        program = ("use model.number\nuse lib.read\nuse std.str.intToStr\n"
                   "def main(): Void = printLn(intToStr(number() + read()))\n")
        self.main.write_text(program)
        (tests / "run.sdr").write_text(program)
        runtime = str(Path(os.environ.get("SIDRA_RUNTIME", "build/libsidra_runtime.a")).resolve())
        exe = self.app / ("out.exe" if os.name == "nt" else "out")

        # Loading the library module through another package must be optional.
        for phase, extra in [("alone", ""), ("also_imported", "use app.model.number\n"),
                             ("alone_again", "")]:
            with self.subTest(phase=phase):
                lib.write_text(extra + "pub def read(): Int = 0\n")
                self.cli("check")
                self.cli("check", "--no-cache")
                self.cli("build", "--runtime", runtime, "-o", str(exe))
                self.assertEqual(subprocess.check_output([exe], text=True, timeout=10).strip(), "42")
                self.assertIn("42", self.cli("test", "--runtime", runtime).stdout.splitlines())

        # The short name can still be shadowed by a distinct test helper.
        (tests / "model.sdr").write_text("pub def number(): Int = 9\ndef main(): Void = ()\n")
        lib.write_text("use app.model.number\npub def read(): Int = number()\n")
        self.assertIn("51", self.cli("test", "--runtime", runtime).stdout.splitlines())

    def test_cycle_shared_global(self):
        self.check_shared_model(
            "def n = cell 0\npub def inc(): Int = { n <- @n + 1; @n }\n",
            "use app.model.inc\npub def read(): Int = inc()\n",
            ".inc\nuse lib.read\ndef main(): Void = { let a = inc(); let b = read(); "
            "printLn(intToStr(a * 10 + b)) }\n",
            "12",
        )

    def test_cycle_shared_adt(self):
        self.check_shared_model(
            "pub data Box { val: Int }\npub def get(x: Box): Int = x.val\n",
            "use app.model.Box\npub def make(): Box = Box { val: 42 }\n",
            ".get\nuse lib.make\ndef main(): Void = printLn(intToStr(get(make())))\n",
            "42",
        )

    def test_cycle_root_id_collision(self):
        library = self.cycle_sources()
        other = self.root / "other"
        (other / "src").mkdir(parents=True)
        (other / "sidra.toml").write_text('name = "__self_app"\n')
        (other / "src" / "__self_app.sdr").write_text("pub def otherNumber(): Int = 7\n")
        self.cli("add", "other", "--path", "../other")
        self.main.write_text("use lib.read\nuse other.otherNumber\ndef main(): Int = read() + otherNumber()\n")
        self.cli("check")
        # A missing library cannot be satisfied by a public entry declaration.
        library.unlink()
        self.main.write_text("use lib.read\npub def number(): Int = 0\ndef main(): Int = read()\n")
        self.assertIn("item 'number' not found", self.cli("check", status=1).stderr)

    def assert_stable_lock(self):
        first = self.lock.read_bytes() if self.lock.exists() else None
        self.cli("fetch")
        self.assertEqual(self.lock.read_bytes() if self.lock.exists() else None, first)

    def test_cycle_remove_missing(self):
        self.cycle()
        with self.manifest.open("a") as f:
            f.write('gone = { path = "../gone" }\n')
        self.cli("remove", "gone")
        self.assertNotIn("gone", self.manifest.read_text())
        self.assertFalse(self.lock.exists())
        self.assert_stable_lock()

    def test_cycle_remove_remote(self):
        self.cycle()
        for name in ("one", "two"):
            self.cli("add", *self.git_dep(name))
        self.cli("remove", "one")
        self.assertNotIn('name = "one"', self.lock.read_text())
        self.assertIn('name = "two"', self.lock.read_text())
        self.assert_stable_lock()

    def test_last_remote_removed(self):
        self.cli("add", *self.git_dep("one"))
        self.assertIn('name = "one"', self.lock.read_text())
        self.cli("remove", "one")
        self.assertNotIn("one", self.lock.read_text())
        self.assert_stable_lock()

    @unittest.skipIf(os.name == "nt", "requires unprivileged symlinks")
    def test_linked_project_files(self):
        target = self.root / "manifest"
        self.manifest.rename(target)
        self.manifest.symlink_to("../manifest")
        tracked = self.root / "tracked.lock"
        tracked.write_bytes(b"version = 2\n")
        self.lock.symlink_to(tracked)
        self.cli("add", *self.git_dep("one"))
        self.assertIn("one =", target.read_text())
        self.assertIn('name = "one"', tracked.read_text())
        tracked.write_bytes(b"version = 2\n")
        self.cli("fetch")
        self.assertIn('name = "one"', tracked.read_text())
        self.cli("remove", "one")
        self.assertNotIn("one", tracked.read_text())
        self.assertEqual(os.readlink(self.manifest), "../manifest")
        self.assertEqual(os.readlink(self.lock), str(tracked))
        self.assert_stable_lock()

    @unittest.skipIf(os.name == "nt", "requires unprivileged symlinks")
    def test_dangling_project_links(self):
        args = self.git_dep("one")
        original = self.manifest.read_bytes()
        self.lock.symlink_to("../absent")
        for cmd in [("add", *args), ("fetch",)]:
            self.assertIn("sidra.lock", self.cli(*cmd, status=1).stderr)
            self.assertEqual(os.readlink(self.lock), "../absent")
            self.assertFalse((self.root / "absent").exists())
            self.assertEqual(self.manifest.read_bytes(), original)
        self.lock.unlink()
        self.manifest.rename(self.root / "sidra.toml")
        self.manifest.symlink_to("../absent")
        self.assertIn("sidra.toml", self.cli("add", *args, status=1).stderr)
        self.assertEqual(os.readlink(self.manifest), "../absent")
        self.assertEqual((self.root / "sidra.toml").read_bytes(), original)
        self.assertFalse(self.lock.exists())

    @unittest.skipUnless(sys.platform == "darwin", "uses a user-immutable manifest")
    def test_lock_rollback_on_manifest_write_error(self):
        args = self.git_dep("dep")
        before = self.manifest.read_bytes()
        tracked = self.root / "tracked.lock"
        for previous, linked in [(None, False), (b"# existing lock\nversion = 2\n", False),
                                 (b"# linked lock\r\nversion = 2\r\n", True)]:
            if linked:
                self.lock.unlink()
                tracked.write_bytes(previous)
                self.lock.symlink_to(tracked)
            elif previous is not None:
                self.lock.write_bytes(previous)
            os.chflags(self.manifest, stat.UF_IMMUTABLE)
            try:
                result = self.cli("add", *args, status=1)
                self.assertIn("failed to atomically write file", result.stderr)
            finally:
                os.chflags(self.manifest, 0)
            self.assertEqual(self.manifest.read_bytes(), before)
            self.assertEqual(self.lock.read_bytes() if self.lock.exists() else None, previous)
            if linked:
                self.assertEqual(os.readlink(self.lock), str(tracked))
                self.assertEqual(tracked.read_bytes(), previous)
            self.assert_stable_lock()

    def test_failed_replace_and_remove(self):
        for name in ["good", "other"]:
            dep = self.root / name
            dep.mkdir()
            (dep / "sidra.toml").write_text(f'name = "{name}"\n')
            self.cli("add", name, "--path", "../" + name)
        self.assertIn(b"# keep me", self.manifest.read_bytes())
        self.lock.write_bytes(b"# keep this lock\n")
        before = self.manifest.read_bytes(), self.lock.read_bytes()
        broken = self.root / "broken"
        broken.mkdir()
        (broken / "sidra.toml").write_text("name = [\n")
        self.cli("add", "good", "--path", "../broken", status=1)
        self.assertEqual((self.manifest.read_bytes(), self.lock.read_bytes()), before)
        self.cli("fetch")
        (self.root / "other" / "sidra.toml").write_text("name = [\n")
        for args in [("remove", "good"), ("update",)]:
            with self.subTest(args=args):
                self.cli(*args, status=1)
                self.assertEqual((self.manifest.read_bytes(), self.lock.read_bytes()), before)

    def test_stdlib_hermetic_vs_user_state_module(self):
        # Builtin std.* modules (e.g. std.eff via std.codec) must never resolve
        # expression chains like `State.get()` against user srcRoots, [deps], or -L.
        wire = self.root / "wire"
        (wire / "src").mkdir(parents=True)
        (wire / "sidra.toml").write_text('name = "wire"\nversion = "0.1.0"\nsrc_dir = "src"\n')
        (wire / "src" / "node_protocol.sdr").write_text(
            "use std.codec.{Value, VStr}\n"
            "pub def show(v: Value): String = match v { VStr(s) -> s, _ -> \"\" }\n"
        )
        self.cli("add", "wire", "--path", "../wire")

        # Exercise both lowercase `state.sdr` (case-collision on macOS/Windows APFS/NTFS)
        # and exact-case `State.sdr` (on case-sensitive Linux filesystems).
        for mod_name in ("state", "State"):
            # On case-insensitive FS, removing the prior file keeps the directory clean.
            for old in ("state.sdr", "State.sdr"):
                p = self.src / old
                if p.exists():
                    p.unlink()
            with self.subTest(mod_name=mod_name):
                (self.src / f"{mod_name}.sdr").write_text(
                    "use wire.node_protocol.show\n"
                    "use std.codec.VStr\n"
                    "pub def render(): String = show(VStr(\"ok\"))\n"
                )
                self.main.write_text(
                    f"use {mod_name}.render\n"
                    "def main(): String = render()\n"
                )
                for jobs in ("1", "4"):
                    env = dict(os.environ, SIDRA_HOME=str(self.root / "home"),
                               SIDRA_CACHE_DIR=str(self.root / "cache"),
                               SIDRA_JOBS=jobs)
                    res = subprocess.run([SIDRA, "check", "--no-cache"], cwd=self.app, env=env,
                                         capture_output=True, encoding="utf-8", timeout=30)
                    self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
                self.cli("check")
                warm = self.cli("check")
                self.assertIn("check=hit", warm.stderr)
                # Touch entry body to confirm .sdri incremental cache also hits cleanly.
                self.main.write_text(
                    f"use {mod_name}.render\n"
                    "def main(): String = render() + \"!\"\n"
                )
                inc = self.cli("check")
                self.assertIn("check=sdri_hit", inc.stderr)

        # Builtin stdlib must also never resolve against root `[deps]` or `--src-root`
        # even if a dependency or search root exposes a `State.sdr` file.
        broken_dep = self.root / "broken_state"
        (broken_dep / "src").mkdir(parents=True)
        (broken_dep / "sidra.toml").write_text('name = "State"\nversion = "0.1.0"\nsrc_dir = "src"\n')
        (broken_dep / "src" / "State.sdr").write_text("syntax error {{{{\n")
        self.cli("add", "State", "--path", "../broken_state")
        self.main.write_text(
            "use std.codec.{Value, VStr}\n"
            "def main(): String = match VStr(\"ok\") { VStr(s) -> s, _ -> \"\" }\n"
        )
        self.cli("check", "--no-cache")
        self.cli("check", "--no-cache", "--no-project", "--src-root", str(broken_dep / "src"), "src/main.sdr")

    def test_expr_chain_shadowing_no_false_cycle(self):
        # Local bindings (ExFor, ExLetElse, ExHandle), module-level defs/effects,
        # and explicit imports must not create phantom module dependencies on `src/state.sdr`.
        (self.src / "helper.sdr").write_text(
            "use std.eff.{State, runState}\n"
            "pub data Rec { id: Int }\n"
            "pub effect MyEff { def ping(r: Rec): Int }\n"
            "def state: Rec = Rec { id: 1 }\n"
            "pub def compute(): Int = {\n"
            "    let a = state.id;\n"
            "    let total = cell a;\n"
            "    for state in [Rec { id: 2 }, Rec { id: 3 }] {\n"
            "        total <- @total + state.id\n"
            "    };\n"
            "    let Some(state) = Some(Rec { id: 4 }) else { panic(\"none\") };\n"
            "    total <- @total + state.id;\n"
            "    let b = match MyEff.ping(Rec { id: 5 }) {\n"
            "        x -> x,\n"
            "        effect MyEff.ping(state) -> resume(state.id),\n"
            "    };\n"
            "    let (c, _) = runState(6, () -> State.get());\n"
            "    @total + b + c\n"
            "}\n"
        )
        (self.src / "state.sdr").write_text(
            "use helper.compute\n"
            "pub def value(): Int = compute()\n"
        )
        self.main.write_text(
            "use state.value\n"
            "def main(): Int = value()\n"
        )
        self.cli("check", "--no-cache")
        self.cli("check")
        self.assertIn("check=hit", self.cli("check").stderr)
        self.main.write_text(
            "use state.value\n"
            "def main(): Int = value() + 1\n"
        )
        self.assertIn("check=sdri_hit", self.cli("check").stderr)

    def test_case_exact_module_resolution_and_glob_effect(self):
        # Glob-imported `effect State` calling `State.get()` must not case-insensitively
        # resolve `src/state.sdr` as a ghost module `State` on macOS/Windows.
        (self.src / "eff_def.sdr").write_text(
            "pub effect State { def get(): Int }\n"
        )
        (self.src / "helper.sdr").write_text(
            "use eff_def.*\n"
            "pub def readState(): Int / State = State.get()\n"
        )
        (self.src / "state.sdr").write_text(
            "use helper.readState\n"
            "use eff_def.State\n"
            "pub def callRead(): Int / State = readState()\n"
        )
        self.main.write_text(
            "use state.callRead\n"
            "use eff_def.State\n"
            "def main(): Int = match callRead() {\n"
            "    x -> x,\n"
            "    effect State.get() -> resume(42),\n"
            "}\n"
        )
        self.cli("check", "--no-cache")
        self.cli("check")
        warm = self.cli("check")
        self.assertIn("check=hit", warm.stderr)
        # Wrong-cased explicit import must fail with module not found on all platforms.
        self.main.write_text(
            "use State.callRead\n"
            "def main(): Int = 0\n"
        )
        err = self.cli("check", "--no-cache", status=1).stderr
        self.assertIn("item 'callRead' not found in module 'State'", err)

    def test_explicit_use_required_and_local_upper_shadowing(self):
        # Cross-module references require explicit `use` in the referencing file;
        # unimported module paths emit `error[import]` + `hint: add 'use ...'`
        # regardless of whether another module imports them, and local uppercase
        # constructors/functions shadow cleanly instead of resolving unimported modules.
        runtime = str(Path(os.environ.get("SIDRA_RUNTIME", "build/libsidra_runtime.a")).resolve())
        exe = self.app / ("out.exe" if os.name == "nt" else "out")
        (self.src / "sub").mkdir(exist_ok=True)
        (self.src / "sub" / "mod.sdr").write_text(
            "pub data Boxed { v: Int }\n"
            "pub def mkBoxed(v: Int): Boxed = Boxed { v: v }\n"
            "pub def value(): Int = 42\n"
        )
        (self.src / "State.sdr").write_text("pub data Flag { n: Int }\npub def value(): Int = 42\npub def other(): Int = 5\n")

        # 1. Unimported local/stdlib module paths in expressions & types fail with `hint: add 'use ...'`
        #    even when another module in the same project imports them.
        for label, helper_src, main_src, exp_mod, exp_hint in [
            (
                "local_unimported",
                "pub def get(): Int = State.value()\n",
                "use helper.get\ndef main(): Int = get()\n",
                "module 'State' is not imported",
                "hint: add 'use State' or 'use State.value'",
            ),
            (
                "local_imported_only_in_other_mod",
                "pub def get(): Int = State.value()\n",
                "use State.other\nuse helper.get\ndef main(): Int = get() + other()\n",
                "module 'State' is not imported",
                "hint: add 'use State' or 'use State.value'",
            ),
            (
                "nested_submod_unimported",
                "pub def get(): Int = sub.mod.value()\n",
                "use helper.get\ndef main(): Int = get()\n",
                "module 'sub.mod' is not imported",
                "hint: add 'use sub.mod' or 'use sub.mod.value'",
            ),
            (
                "stdlib_unimported",
                "pub def get(): List Int = std.list.listRev([1, 2])\n",
                "use helper.get\ndef main(): List Int = get()\n",
                "module 'std.list' is not imported",
                "hint: add 'use std.list' or 'use std.list.listRev'",
            ),
            (
                "qual_type_unimported",
                "pub def get(x: sub.mod.Boxed): Int = x.v\n",
                "use helper.get\ndef main(): Int = 0\n",
                "module 'sub.mod' is not imported",
                "hint: add 'use sub.mod' or 'use sub.mod.Boxed'",
            ),
        ]:
            with self.subTest(unimported=label):
                (self.src / "helper.sdr").write_text(helper_src)
                self.main.write_text(main_src)
                for jobs in ("1", "4"):
                    env = dict(os.environ, SIDRA_HOME=str(self.root / "home"),
                               SIDRA_CACHE_DIR=str(self.root / "cache"),
                               SIDRA_JOBS=jobs)
                    res = subprocess.run([SIDRA, "check", "--no-cache"], cwd=self.app, env=env,
                                         capture_output=True, encoding="utf-8", timeout=30)
                    self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
                    self.assertIn(exp_mod, res.stderr)
                    self.assertIn(exp_hint, res.stderr)

        # 2. Explicit `use sub.mod` enables both `mod.value()` and `sub.mod.value()` (and types),
        #    while `use sub.mod as sm` enables `sm.value()` and `sub.mod.value()`, independent of `use` order.
        for use_order in ("sub_first", "helper_first"):
            with self.subTest(use_order=use_order):
                (self.src / "helper.sdr").write_text(
                    "use sub.mod\n"
                    "pub def get(b: sub.mod.Boxed): Int = mod.value() + sub.mod.value() + b.v\n"
                )
                uses = ("use sub.mod as sm\nuse helper.get\n"
                        if use_order == "sub_first" else
                        "use helper.get\nuse sub.mod as sm\n")
                self.main.write_text(uses + "def main(): Int = get(sm.mkBoxed(1)) - sm.value() - 1\n")
                self.cli("check", "--no-cache")
                self.cli("build", "--no-cache", "--dev", "--runtime", runtime, "-o", str(exe))
                rc = subprocess.run([exe], cwd=self.app, timeout=10).returncode
                self.assertEqual(rc, 42)

        # 3. Cross-mode parity: `check`, `build -e`, and `eval` all reject unimported module paths identically.
        (self.src / "helper.sdr").write_text("pub def get(): List Int = std.list.listRev([1, 2])\n")
        self.main.write_text("use helper.get\ndef main(): List Int = get()\n")
        for cmd in (["check", "--no-cache"], ["build", "--no-cache", "-e", "-o", str(self.app / "out.ll")]):
            with self.subTest(cross_mode=cmd[0]):
                err = self.cli(*cmd, status=1).stderr
                self.assertIn("module 'std.list' is not imported", err)
                self.assertIn("hint: add 'use std.list' or 'use std.list.listRev'", err)
        ev = self.cli("eval", "std.list.listRev([1, 2])", status=1)
        self.assertIn("module 'std.list' is not imported", ev.stderr)
        self.assertIn("hint: add 'use std.list' or 'use std.list.listRev'", ev.stderr)

        # 4. Local uppercase constructors/functions shadow cleanly instead of hijacking to State.sdr.
        for kind, decl, exp_err in [
            ("ctor", "data Tag { State }", "not a struct variant"),
            ("func", "def State(): Int = 1", "non-struct type"),
        ]:
            with self.subTest(shadow=kind):
                (self.src / "helper.sdr").write_text(decl + "\npub def get(): Int = State.value()\n")
                self.main.write_text("use State.other\nuse helper.get\ndef main(): Int = get() + other()\n")
                err = self.cli("check", "--no-cache", status=1).stderr
                self.assertIn(exp_err, err)

        # 5. Retired `Functor`/`fmap` are no longer mapped into `std.control.*` in prelude.
        (self.src / "helper.sdr").write_text("pub def get(x: Int): Int = fmap(x)\n")
        self.main.write_text("use helper.get\ndef main(): Int = get(1)\n")
        err_fmap = self.cli("check", "--no-cache", status=1).stderr
        self.assertIn("undefined name `fmap`", err_fmap)
        self.assertNotIn("std.control.fmap", err_fmap)

    def test_repl_synthetic_scope_isolation(self):
        # REPL synthetic declarations/type annotations must resolve prelude and
        # transitively re-exported canonical types without leaking unimported
        # module paths into user input.
        env = dict(os.environ, SIDRA_HOME=str(self.root / "home"),
                   SIDRA_CACHE_DIR=str(self.root / "cache"))

        def run_repl(lines, cwd, extra_args=()):
            script = "\n".join(lines) + "\n:q\n"
            res = subprocess.run(
                [SIDRA, "repl", *extra_args],
                cwd=cwd,
                env=env,
                input=script,
                capture_output=True,
                encoding="utf-8",
                timeout=30,
            )
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            return res.stdout, res.stderr

        # 1. Prelude `range` / `Range` round-trips across REPL lines, while explicit
        #    user reference to unimported `std.iter.Range` is still rejected.
        out1, err1 = run_repl([
            "let xs = range(0, 3)",
            "xs",
            "let y: std.iter.Range = xs",
        ], self.app, ("--no-project",))
        self.assertIn("Range {", out1, out1 + err1)
        self.assertIn("module 'std.iter' is not imported", err1, out1 + err1)
        self.assertIn("hint: add 'use std.iter'", err1, out1 + err1)

        # 2. Transitively re-exported type `hidden.Box` via `use facade.make` works
        #    for saved bindings (even after shadowing `make` with `let make = 99` or
        #    aliasing `other as hidden`), while direct user references to `hidden` are
        #    rejected before `use`.
        sess_dir = self.root / "repl_facade"
        sess_dir.mkdir()
        (sess_dir / "hidden.sdr").write_text(
            "pub data Box { v: Int }\n"
            "pub def make(): Box = Box { v: 42 }\n"
        )
        (sess_dir / "other.sdr").write_text(
            "pub data Box { label: String }\n"
            "pub def mkOther(): Box = Box { label: \"other\" }\n"
        )
        (sess_dir / "facade.sdr").write_text("pub use hidden.{Box, make}\n")
        out2, err2 = run_repl([
            "use facade.make",
            "let box = make()",
            "box.v",
            "hidden.make()",
            "let b: hidden.Box = box",
            "let make = 99",
            "(box.v, make)",
            "use other as hidden",
            "let ob: hidden.Box = hidden.mkOther()",
            "(box.v, ob.label)",
        ], sess_dir, ("--no-project",))
        self.assertIn("=> 42 : Int", out2, out2 + err2)
        self.assertIn("=> (42, 99) : (Int, Int)", out2, out2 + err2)
        self.assertIn("=> (42, \"other\") : (Int, String)", out2, out2 + err2)
        self.assertIn("module 'hidden' is not imported", err2, out2 + err2)
        self.assertIn("hint: add 'use hidden' or 'use hidden.make'", err2, out2 + err2)
        self.assertIn("hint: add 'use hidden' or 'use hidden.Box'", err2, out2 + err2)

        # 3. Unimported `std.option.isSome` and `std.result.isOk` are rejected before `use`
        #    and succeed after explicit `use`.
        out3, err3 = run_repl([
            "std.option.isSome(Some(2))",
            "std.result.isOk(Ok(3))",
            "let opt: std.option.Option Int = None",
            "use std.option",
            "use std.result",
            "std.option.isSome(Some(2))",
            "std.result.isOk(Ok(3))",
        ], self.app, ("--no-project",))
        self.assertIn("module 'std.option' is not imported", err3, out3 + err3)
        self.assertIn("hint: add 'use std.option' or 'use std.option.isSome'", err3, out3 + err3)
        self.assertIn("module 'std.result' is not imported", err3, out3 + err3)
        self.assertIn("hint: add 'use std.result' or 'use std.result.isOk'", err3, out3 + err3)
        self.assertIn("hint: add 'use std.option' or 'use std.option.Option'", err3, out3 + err3)
        self.assertEqual(out3.count("=> true : Bool"), 2, out3 + err3)

        # 4. Shadowing an imported alias/item/module used by an earlier saved declaration
        #    keeps the saved declaration working while still rejecting unimported user paths.
        for label, setup_lines, shadow_line, call_line, expected_val, blocked_line in [
            (
                "item_alias",
                ["use std.str.intToStr as txt", "def display(n: Int): String = txt(n)"],
                "let txt = 42",
                "(display(4), txt)",
                '=> ("4", 42) : (String, Int)',
                "std.str.intToStr(4)",
            ),
            (
                "item_single",
                ["use std.str.intToStr", "def display(n: Int): String = intToStr(n)"],
                "let intToStr = 42",
                "(display(4), intToStr)",
                '=> ("4", 42) : (String, Int)',
                "std.str.intToStr(4)",
            ),
            (
                "mod_full_path",
                ["use std.str", "def display(n: Int): String = std.str.intToStr(n)"],
                "let str = 42",
                "(display(4), str)",
                '=> ("4", 42) : (String, Int)',
                "std.str.intToStr(4)",
            ),
        ]:
            with self.subTest(repl_shadow_saved_decl=label):
                o4, e4 = run_repl(
                    setup_lines + [shadow_line, call_line, blocked_line],
                    self.app,
                    ("--no-project",),
                )
                self.assertIn(expected_val, o4, o4 + e4)
                self.assertIn("module 'std.str' is not imported", e4, o4 + e4)
                self.assertIn("hint: add 'use std.str' or 'use std.str.intToStr'", e4, o4 + e4)

        # 5. `:load`ed declaration using a session import survives subsequent shadowing,
        #    while direct user access to the shadowed module remains rejected.
        load_f = sess_dir / "disp.sdr"
        load_f.write_text("def display(n: Int): String = txt(n)\n")
        o5, e5 = run_repl([
            "use std.str.intToStr as txt",
            f":load {load_f}",
            "let txt = 42",
            "(display(4), txt)",
            "std.str.intToStr(4)",
        ], sess_dir, ("--no-project",))
        self.assertIn('=> ("4", 42) : (String, Int)', o5, o5 + e5)
        self.assertIn("module 'std.str' is not imported", e5, o5 + e5)

        # 6. Saving a declaration whose type annotation uses a module alias (`spare.Box`)
        #    must NEVER probe or load an unrelated same-named file `spare.sdr` from disk.
        alias_dir = self.root / "repl_alias_no_probe"
        alias_dir.mkdir()
        (alias_dir / "hidden.sdr").write_text(
            "pub data Box { v: Int }\n"
            "pub def make(): Box = Box { v: 42 }\n"
            "pub concept Marker a { def mark(x: a): Int }\n"
        )
        (alias_dir / "spare.sdr").write_text(
            "use hidden.{Box, Marker}\n"
            "instance Marker Box { def mark(x: Box): Int = 71 }\n"
        )
        o6, e6 = run_repl([
            "use hidden as spare",
            "use hidden.mark",
            "mark(spare.make())",
            "def get(x: spare.Box): Int = x.v",
            "get(spare.make())",
            "mark(spare.make())",
        ], alias_dir, ("--no-project",))
        self.assertIn("=> 42 : Int", o6, o6 + e6)
        self.assertNotIn("=> 71 : Int", o6, o6 + e6)
        self.assertGreaterEqual(e6.count("No instance of"), 2, o6 + e6)

    def test_repl_weak_var_and_saved_def_session(self):
        # Verify REPL Option B tightened ambiguous weak-constraint rejection,
        # saved-def root-scope precedence over prelude (P1-1), atomic `:load` /
        # `:reload` validation without stale-AST shadowing (P1-2), multiline
        # lex-error block integrity (P1-3), glob shadowing, private stdlib
        # isolation for saved `for`/`?`/`boundary` defs, self-recursive `let`
        # lambdas, panic recovery, and SIDRA_JOBS=1 vs 4 determinism.
        def run_repl(lines, cwd, jobs="1"):
            env = dict(
                os.environ,
                SIDRA_HOME=str(self.root / "home"),
                SIDRA_CACHE_DIR=str(self.root / "cache"),
                SIDRA_JOBS=jobs,
            )
            res = subprocess.run(
                [SIDRA, "repl", "--no-project"],
                cwd=cwd,
                env=env,
                input="\n".join(lines) + "\n:q\n",
                capture_output=True,
                encoding="utf-8",
                timeout=30,
            )
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            return res.stdout, res.stderr

        # 1. Option B: ambiguous active weak constraints are rejected immediately
        #    at expression / `let` / `:type` / `def` prompts (zero side-effect
        #    leakage), while `let c = cell None`, explicit type disambiguation,
        #    unique weak constraint resolution, and polymorphic `def`s keep working.
        ambig_prefix = [
            "concept Conv a b { def conv(x: a): b }",
            'instance Conv Int String { def conv(x: Int): String = "s" }',
            "instance Conv Int Bool { def conv(x: Int): Bool = true }",
            "let c = cell None",
        ]
        for label, extra_lines, expected_out, expected_err in [
            (
                "eager_ambig",
                ["c <- Some(conv(1))"],
                None,
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "deferred_lambda_rejected_immediately",
                [
                    "let ticks = cell 0",
                    "let f = { ticks <- 1; () -> { c <- Some(conv(1)); () } }",
                    "@ticks",
                ],
                "=> 0 : Int",
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "type_cmd_ambig_lambda",
                [":type (() -> { c <- Some(conv(1)); () })"],
                None,
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "def_capturing_ambig_weak_tv",
                ["def callConv(): Void = { c <- Some(conv(1)); () }"],
                None,
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "def_prim_shadow_ambig_weak_tv",
                [
                    "let ticks = cell 0",
                    "def strLen(): Void = { ticks <- 1; c <- Some(conv(1)); () }",
                    '@ticks',
                ],
                "=> 0 : Int",
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "nested_option_lambda_ambig",
                [
                    "let ticks = cell 0",
                    "let f = { ticks <- 1; () -> { c <- Some(Some(conv(1))); () } }",
                    "@ticks",
                ],
                "=> 0 : Int",
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "nested_list_lambda_ambig",
                [
                    "let ticks = cell 0",
                    "let f = { ticks <- 1; () -> { c <- Some([conv(1)]); () } }",
                    "@ticks",
                ],
                "=> 0 : Int",
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "nested_tuple_lambda_ambig",
                [
                    "let ticks = cell 0",
                    "let f = { ticks <- 1; () -> { c <- Some((conv(1), 1)); () } }",
                    "@ticks",
                ],
                "=> 0 : Int",
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "nested_direct_ambig",
                ["c <- Some(Some(conv(1)))"],
                None,
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "nested_type_cmd_ambig",
                [":type (() -> { c <- Some(Some(conv(1))); () })"],
                None,
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "nested_def_ambig",
                ["def f(): Void = { c <- Some(Some(conv(1))); () }"],
                None,
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "local_let_nested_option_ambig",
                [
                    "let ticks = cell 0",
                    "let f = { let k = () -> { c <- Some(Some(conv(1))); () }; ticks <- 1; k }",
                    "f()",
                    "@ticks",
                ],
                "=> 0 : Int",
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "local_let_nested_type_ambig",
                [":type { let k = () -> { c <- Some(Some(conv(1))); () }; k }"],
                None,
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "local_let_nested_call_ambig",
                [
                    "let ticks = cell 0",
                    "{ let k = () -> { c <- Some(Some(conv(1))); () }; ticks <- 1; k() }",
                    "@ticks",
                ],
                "=> 0 : Int",
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "local_let_nested_list_ambig",
                [
                    "let ticks = cell 0",
                    "let f = { let k = () -> { c <- Some([conv(1)]); () }; ticks <- 1; k }",
                    "@ticks",
                ],
                "=> 0 : Int",
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "local_let_nested_pair_ambig",
                [
                    "let ticks = cell 0",
                    "let f = { let k = () -> { c <- Some((conv(1), 1)); () }; ticks <- 1; k }",
                    "@ticks",
                ],
                "=> 0 : Int",
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "self_rec_nested_option_ambig",
                [
                    "let ticks = cell 0",
                    "let rec = (n: Int) -> if (n == 0) { ticks <- 1; c <- Some(Some(conv(1))); () } else rec(n - 1)",
                    "rec(0)",
                    "@ticks",
                ],
                "=> 0 : Int",
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "self_rec_nested_list_ambig",
                [
                    "let ticks = cell 0",
                    "let rec = (n: Int) -> if (n == 0) { ticks <- 1; c <- Some([conv(1)]); () } else rec(n - 1)",
                    "@ticks",
                ],
                "=> 0 : Int",
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "self_rec_nested_pair_ambig",
                [
                    "let ticks = cell 0",
                    "let rec = (n: Int) -> if (n == 0) { ticks <- 1; c <- Some((conv(1), 1)); () } else rec(n - 1)",
                    "@ticks",
                ],
                "=> 0 : Int",
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "grouped_multi_def_ambig",
                [
                    "let ticks = cell 0",
                    "def bad(): Void = { ticks <- 1; c <- Some(conv(1)); () } def tag(): Int = 11",
                    "tag()",
                    "@ticks",
                ],
                "=> 0 : Int",
                "error[type]: Ambiguous constraint 'Conv'",
            ),
            (
                "unsatisfied_weak_constraint",
                ['c <- Some(conv("a"))'],
                None,
                "error[type]: Unsatisfied constraint 'Conv'",
            ),
        ]:
            with self.subTest(option_b=label):
                o1, e1 = run_repl(ambig_prefix + extra_lines, self.app, jobs="1")
                o4, e4 = run_repl(ambig_prefix + extra_lines, self.app, jobs="4")
                self.assertEqual((o1, e1), (o4, e4))
                self.assertIn(expected_err, e1, o1 + e1)
                self.assertNotIn("unknown function", e1, o1 + e1)
                if expected_out is not None:
                    self.assertIn(expected_out, o1, o1 + e1)
                if label == "grouped_multi_def_ambig":
                    self.assertIn("undefined name `tag`", e1, o1 + e1)
                if label == "local_let_nested_option_ambig":
                    self.assertIn("undefined name `f`", e1, o1 + e1)
                if label == "self_rec_nested_option_ambig":
                    self.assertIn("undefined name `rec`", e1, o1 + e1)

        # Unaffected valid weak-var, nested annotated/unique-instance (including
        # local `let` closures and self-recursive lambdas), multi-cell weak-tv
        # isolation, local polymorphic `let`, multi-def, and polymorphic-def workflows.
        ok_script = ambig_prefix + [
            "{ let s: String = conv(1); c <- Some(s) }",
            "@c",
            "let cn = cell None",
            "let fnAnn = () -> { let v: Bool = conv(1); cn <- Some(Some(v)); () }",
            "fnAnn()",
            "@cn",
            "let cnLoc = cell None",
            "let fnLocAnn = { let k = () -> { let v: Bool = conv(1); cnLoc <- Some(Some(v)); () }; k }",
            "fnLocAnn()",
            "@cnLoc",
            "let cnRec = cell None",
            "let recAnn = (n: Int) -> if (n == 0) { let v: Bool = conv(1); cnRec <- Some(Some(v)); () } else recAnn(n - 1)",
            "recAnn(1)",
            "@cnRec",
            "concept Solo a b { def solo(x: a): b }",
            'instance Solo Int String { def solo(x: Int): String = "uniq" }',
            "let sc = cell None",
            "sc <- Some(solo(1))",
            "@sc",
            "let other = cell None",
            "let scn = cell None",
            "let fnUniq = () -> { scn <- Some(Some(solo(1))); () }",
            "fnUniq()",
            "@scn",
            "let scnLoc = cell None",
            "let fnLocUniq = { let k = () -> { scnLoc <- Some(Some(solo(1))); () }; k }",
            "fnLocUniq()",
            "@scnLoc",
            "let scnRec = cell None",
            "let recUniq = (n: Int) -> if (n == 0) { scnRec <- Some(Some(solo(1))); () } else recUniq(n - 1)",
            "recUniq(1)",
            "@scnRec",
            "other <- Some(42)",
            "@other",
            'let locPoly = { let m = (x) -> x == x; (m(1), m("a")) }',
            "def (Conv Int b) => polyConv(): b = conv(1)",
            "let ps: String = polyConv()",
            "let pb: Bool = polyConv()",
            "def multiA(): Int = 5 def multiB(): Int = 6",
            "(multiA(), multiB())",
        ]
        o_ok1, e_ok1 = run_repl(ok_script, self.app, jobs="1")
        o_ok4, e_ok4 = run_repl(ok_script, self.app, jobs="4")
        self.assertEqual((o_ok1, e_ok1), (o_ok4, e_ok4))
        self.assertEqual(e_ok1.strip(), "", o_ok1 + e_ok1)
        self.assertIn('=> Some("s")', o_ok1, o_ok1)
        self.assertEqual(o_ok1.count("=> Some(Some(true))"), 3, o_ok1)
        self.assertIn('=> Some("uniq")', o_ok1, o_ok1)
        self.assertEqual(o_ok1.count('=> Some(Some("uniq"))'), 3, o_ok1)
        self.assertIn("=> Some(42) : std.option.Option Int", o_ok1, o_ok1)
        self.assertIn("let locPoly : (Bool, Bool) = (true, true)", o_ok1, o_ok1)
        self.assertIn('let ps : String = "s"', o_ok1, o_ok1)
        self.assertIn("let pb : Bool = true", o_ok1, o_ok1)
        self.assertIn("=> (5, 6) : (Int, Int)", o_ok1, o_ok1)

        # 2. P1-1: saved `def` and pure-def `:load` shadow prelude (`len`, `map`, `range`).
        sess_dir = self.root / "repl_saved_defs"
        sess_dir.mkdir()
        o_len, e_len = run_repl([
            "def len(xs: List Int): Int = 99",
            "len([1, 2])",
            ":info len",
            ":type len",
            "def wrap(): Int = len([3])",
            "wrap()",
            "def map(): Int = 101",
            "map()",
            "def range(): Int = 202",
            "range()",
        ], sess_dir, jobs="4")
        self.assertEqual(e_len.strip(), "", o_len + e_len)
        self.assertEqual(o_len.count("=> 99 : Int"), 2, o_len)
        self.assertIn("def len : (List Int) -> Int", o_len)
        self.assertIn("len : (List Int) -> Int", o_len)
        self.assertIn("=> 101 : Int", o_len)
        self.assertIn("=> 202 : Int", o_len)

        len_load = sess_dir / "lenload.sdr"
        len_load.write_text("def len(xs: List Int): Int = 81\n")
        o_ll, e_ll = run_repl([f":load {len_load}", "len([1, 2])"], sess_dir, jobs="4")
        self.assertEqual(e_ll.strip(), "", o_ll + e_ll)
        self.assertIn("=> 81 : Int", o_ll)

        # R2 P1-1: `:load` files defining primitive-shadowing defs (`strLen`) and
        # callers work across `:load`, `:info`, and `:reload`; `:load` with nested
        # ambiguous weak constraint is rejected atomically.
        str_load = sess_dir / "stringSize.sdr"
        str_load.write_text("def strLen(x: String): Int = 99\n")
        o_sl, e_sl = run_repl([
            f":load {str_load}",
            'strLen("abc")',
            ":info strLen",
            ":reload",
            'strLen("abc")',
        ], sess_dir, jobs="4")
        self.assertEqual(e_sl.strip(), "", o_sl + e_sl)
        self.assertEqual(o_sl.count("=> 99 : Int"), 2, o_sl)
        self.assertIn("def strLen : (String) -> Int", o_sl)

        pair_load = sess_dir / "pairString.sdr"
        pair_load.write_text('def strLen(x: String): Int = 99\ndef probe(): Int = strLen("abc")\n')
        o_pl, e_pl = run_repl([f":load {pair_load}", "probe()"], sess_dir, jobs="4")
        self.assertEqual(e_pl.strip(), "", o_pl + e_pl)
        self.assertIn("=> 99 : Int", o_pl)

        bad_nested = sess_dir / "badNested.sdr"
        bad_nested.write_text("def f(): Void = { c <- Some(Some(conv(1))); () }\n")
        o_bn, e_bn = run_repl(ambig_prefix + [f":load {bad_nested}", ":reload"], sess_dir, jobs="4")
        self.assertNotIn("Loaded ", o_bn, o_bn + e_bn)
        self.assertIn("error[type]: Ambiguous constraint 'Conv'", e_bn, o_bn + e_bn)
        self.assertIn("no file loaded yet", e_bn, o_bn + e_bn)

        # R2 P1-2: `def` followed by multi-import `use` (`std.str` and local module)
        # keeps the user's `def` without leaking any synthetic placeholder.
        o_um, e_um = run_repl([
            'def intToStr(n: Int): String = "my"',
            "use std.str.{intToStr, strTrim}",
            '(intToStr(2), strTrim("  hi "))',
        ], sess_dir, jobs="4")
        self.assertEqual(e_um.strip(), "", o_um + e_um)
        self.assertIn('=> ("my", "hi") : (String, String)', o_um)

        (self.src / "mylib.sdr").write_text("pub def f(): Int = 1\npub def g(): Int = 2\n")
        o_ug = subprocess.run(
            [SIDRA, "repl"],
            cwd=self.app,
            env=dict(
                os.environ,
                SIDRA_HOME=str(self.root / "home"),
                SIDRA_CACHE_DIR=str(self.root / "cache"),
                SIDRA_JOBS="4",
            ),
            input="def f(): Int = 99\nuse mylib.{f, g}\n(f(), g())\n:q\n",
            capture_output=True,
            encoding="utf-8",
            timeout=30,
        )
        self.assertEqual(o_ug.returncode, 0, o_ug.stdout + o_ug.stderr)
        self.assertEqual(o_ug.stderr.strip(), "", o_ug.stdout + o_ug.stderr)
        self.assertIn("=> (99, 2) : (Int, Int)", o_ug.stdout)

        # 3. P1-2: `:load` validates new file definitions without stale-AST override
        #    and commits atomically (rejected files keep prior state and lastFile).
        bad_type = sess_dir / "badtype.sdr"
        bad_type.write_text("def pick(): Int = false\ndef extra(): Int = 42\n")
        o_bt, e_bt = run_repl([
            "def pick(): Int = 1",
            f":load {bad_type}",
            "pick()",
            "extra()",
            ":reload",
        ], sess_dir, jobs="4")
        self.assertNotIn("Loaded ", o_bt, o_bt + e_bt)
        self.assertIn("=> 1 : Int", o_bt, o_bt + e_bt)
        self.assertIn("has type `Bool`, expected `Int`", e_bt, o_bt + e_bt)
        self.assertIn("undefined name `extra`", e_bt, o_bt + e_bt)
        self.assertIn("no file loaded yet", e_bt, o_bt + e_bt)

        dup_load = sess_dir / "dupreload.sdr"
        dup_load.write_text("def pick(): Int = 20\n")
        o_dup, e_dup = run_repl([
            "def pick(): Int = 1",
            f":load {dup_load}",
            "pick()",
            ":reload",
            "pick()",
        ], sess_dir, jobs="4")
        self.assertEqual(e_dup.strip(), "", o_dup + e_dup)
        self.assertEqual(o_dup.count("=> 20 : Int"), 2, o_dup)

        # 4. P1-3: lex errors inside multiline blocks never execute subsequent body
        #    lines as standalone top-level statements; invalid string escapes recover.
        for label, bad_stmt in [
            ("defBlock", "  let n = 12x;"),
            ("escapeBlock", '  let s = "bad\\q";'),
        ]:
            with self.subTest(multiline_lex=label):
                o_ml, e_ml = run_repl([
                    "let x = cell 0",
                    "def demo(): Void = {",
                    bad_stmt,
                    "  x <- 99",
                    "}",
                    "@x",
                ], sess_dir, jobs="4")
                self.assertIn("=> 0 : Int", o_ml, o_ml + e_ml)
                self.assertNotIn("=> 99 : Int", o_ml, o_ml + e_ml)
                self.assertIn("error[lex]:", e_ml, o_ml + e_ml)

        o_esc, e_esc = run_repl(['"bad\\z"', "42"], sess_dir, jobs="4")
        self.assertIn("=> 42 : Int", o_esc, o_esc + e_esc)
        self.assertIn("error[lex]:", e_esc, o_esc + e_esc)

        # 5. Glob shadowing, mixed `:load` (data + aliased def) surviving shadow +
        #    orphan check + `:reload`, saved `for`/`?`/`boundary` defs with private
        #    stdlib isolation, self-recursive `let` lambda, multiline comment,
        #    panic recovery (distinct sentinel 777), and `:reset`.
        mixed = sess_dir / "mixed.sdr"
        mixed.write_text(
            "pub data Tag { v: Int }\n"
            "pub def showTag(t: Tag): String = txt(t.v)\n"
        )
        o2, e2 = run_repl([
            "use std.str.*",
            "let intToStr = 99",
            'strLen("hello")',
            "use std.str.intToStr as txt",
            f":load {mixed}",
            "let txt = 42",
            "(showTag(Tag { v: 7 }), txt)",
            "use std.show.{Show, show}",
            "instance Show Tag { def show(t: Tag): String = showTag(t) }",
            "show(Tag { v: 8 })",
            ":reload",
            "showTag(Tag { v: 9 })",
            "let fact = (n: Int) -> if (n <= 1) 1 else n * fact(n - 1)",
            "fact(5)",
            "/* multiline",
            "   comment */ 10 + 20",
            "def sumFor(xs: List Int): Int = { let s = cell 0; for k in xs { s <- @s + k }; @s }",
            "sumFor([1, 2, 3, 4])",
            "def tryOk(r: Result Int String): Result Int String = Ok(r? + 1)",
            "tryOk(Ok(41))",
            "def bndVal(): Int = boundary done { exit done 77 }",
            "bndVal()",
            "std.iter.range(0, 2)",
            "let mc = cell 1",
            '{ mc <- 777; panic("boom") }',
            "@mc",
            ":reset",
            "mc",
        ], sess_dir, jobs="4")
        self.assertIn("=> 5 : Int", o2, o2 + e2)
        self.assertIn('=> ("7", 42) : (String, Int)', o2, o2 + e2)
        self.assertIn('=> "8" : String', o2, o2 + e2)
        self.assertIn('=> "9" : String', o2, o2 + e2)
        self.assertIn("=> 120 : Int", o2, o2 + e2)
        self.assertIn("=> 30 : Int", o2, o2 + e2)
        self.assertIn("=> 10 : Int", o2, o2 + e2)
        self.assertIn("=> Ok(42) : std.result.Result Int String", o2, o2 + e2)
        self.assertIn("=> 77 : Int", o2, o2 + e2)
        self.assertIn("=> 777 : Int", o2, o2 + e2)
        self.assertIn("`txt(t.v)` has type `(Int) -> _`, expected `Int`", e2, o2 + e2)
        self.assertIn("module 'std.iter' is not imported", e2, o2 + e2)
        self.assertIn("Session reset.", o2, o2 + e2)
        self.assertIn("boom", e2, o2 + e2)
        self.assertIn("undefined name `mc`", e2, o2 + e2)

    def test_for_loop_invariant_outer_scope_module(self):
        # `for state in ... invariant (state.ok())` requires explicit `use state`,
        # and once imported evaluates `invariant` in the outer scope.
        runtime = str(Path(os.environ.get("SIDRA_RUNTIME", "build/libsidra_runtime.a")).resolve())
        exe = self.app / ("out.exe" if os.name == "nt" else "out")
        (self.src / "state.sdr").write_text("pub def ok(): Bool = true\n")
        body = (
            "def main(): Int = {\n"
            "    let acc = cell 0;\n"
            "    for state in [1, 2] invariant (state.ok()) {\n"
            "        acc <- @acc + state\n"
            "    };\n"
            "    @acc\n"
            "}\n"
        )
        self.main.write_text(body)
        err = self.cli("check", "--no-cache", status=1).stderr
        self.assertIn("module 'state' is not imported", err)
        self.assertIn("hint: add 'use state' or 'use state.ok'", err)

        self.main.write_text("use state\n" + body)
        self.cli("check", "--no-cache")
        self.cli("build", "--no-cache", "--dev", "--contracts=check", "--runtime", runtime, "-o", str(exe))
        rc = subprocess.run([exe], cwd=self.app, timeout=10).returncode
        self.assertEqual(rc, 3)

    def test_lsp_overlay_case_exact_on_disk_and_unsaved(self):
        # Opening an on-disk `src/state.sdr` in LSP must never satisfy `State` on
        # case-insensitive filesystems, while truly unsaved exact-case overlays still work.
        for case in ("wrong", "unsaved", "unsaved_wrong", "glob"):
            with self.subTest(case=case):
                proj = self.root / f"lsp_case_{case}"
                src = proj / "src"
                src.mkdir(parents=True)
                (proj / "sidra.toml").write_text('name = "app"\nversion = "0.1.0"\n')
                main_f = src / "main.sdr"
                mod_f = src / "state.sdr"
                if case == "glob":
                    (src / "eff_def.sdr").write_text("pub effect State { def get(): Int }\n")
                    (src / "helper.sdr").write_text(
                        "use eff_def.*\npub def readState(): Int / State = State.get()\n"
                    )
                    mod_txt = "use helper.readState\nuse eff_def.State\npub def value(): Int / State = readState()\n"
                    main_txt = (
                        "use state.value\nuse eff_def.State\n"
                        "def main(): Int = match value() { v -> v, effect State.get() -> resume(42) }\n"
                    )
                else:
                    mod_txt = "pub def value(): Int = 42\n"
                    mod_ref = "State" if case in ("wrong", "unsaved_wrong") else "state"
                    main_txt = f"use {mod_ref}.value\ndef main(): Int = value()\n"
                if not case.startswith("unsaved"):
                    mod_f.write_text(mod_txt)
                main_f.write_text(main_txt)

                client = LspClient(SIDRA, str(proj), ["--stdio"])
                def notify(kind, path, text, ver):
                    item = {"uri": path.as_uri(), "version": ver}
                    if kind == "didOpen":
                        item.update({"text": text, "languageId": "sidra"})
                    params = {"textDocument": item}
                    if kind == "didChange":
                        params["contentChanges"] = [{"text": text}]
                    client.notifications.clear()
                    client.notify("textDocument/" + kind, params)
                    client.sync()
                    batches = client.diags_for(main_f.as_uri())
                    return [d["message"] for d in batches[-1]] if batches else None

                try:
                    client.request("initialize", {"rootUri": proj.as_uri(), "capabilities": {}})
                    client.notify("initialized", {})
                    d1 = notify("didOpen", main_f, main_txt, 1)
                    d2 = notify("didOpen", mod_f, mod_txt, 1)
                    d3 = notify("didChange", main_f, main_txt + "// edit1\n", 2)
                    d4 = notify("didClose", mod_f, "", 2)
                    d5 = notify("didChange", main_f, main_txt + "// edit2\n", 3)
                finally:
                    client.proc.terminate()
                    client.proc.wait(timeout=5)
                    for stream in (client.proc.stdin, client.proc.stdout, client.proc.stderr):
                        stream.close()

                if case == "glob":
                    for msgs in (d1, d3, d5):
                        self.assertEqual(msgs, [])
                    for msgs in (d2, d4):
                        if msgs is not None:
                            self.assertEqual(msgs, [])
                elif case in ("wrong", "unsaved_wrong"):
                    for msgs in (d1, d3, d5):
                        self.assertIsNotNone(msgs)
                        self.assertTrue(any("not found in module 'State'" in m for m in msgs), msgs)
                    for msgs in (d2, d4):
                        if msgs is not None:
                            self.assertTrue(any("not found in module 'State'" in m for m in msgs), msgs)
                else:
                    self.assertIsNotNone(d1)
                    self.assertTrue(any("not found in module 'state'" in m for m in d1), d1)
                    self.assertEqual(d2, [])
                    self.assertEqual(d3, [])
                    self.assertIsNotNone(d4)
                    self.assertTrue(any("not found in module 'state'" in m for m in d4), d4)
                    self.assertIsNotNone(d5)
                    self.assertTrue(any("not found in module 'state'" in m for m in d5), d5)

    def test_case_rename_invalidates_project_build_cache_and_neg_probe_hits(self):
        # 1. Warm builds for glob `effect State` + lowercase `src/state.sdr` must hit
        #    `project_hit=1` (negative probe `src/State.sdr` uses exact-case check).
        runtime = str(Path(os.environ.get("SIDRA_RUNTIME", "build/libsidra_runtime.a")).resolve())
        out_bin = self.app / ("out.exe" if os.name == "nt" else "out")
        (self.src / "eff_def.sdr").write_text("pub effect State { def get(): Int }\n")
        (self.src / "helper.sdr").write_text("use eff_def.*\npub def readState(): Int / State = State.get()\n")
        (self.src / "state.sdr").write_text(
            "use helper.readState\nuse eff_def.State\npub def value(): Int / State = readState()\n"
        )
        self.main.write_text(
            "use state.value\nuse eff_def.State\n"
            "def main(): Int = match value() { v -> v, effect State.get() -> resume(42) }\n"
        )
        modes = [
            ("check", ["check"], "check=hit"),
            ("dev", ["build", "--dev", "--runtime", runtime, "-o", str(out_bin)], "project_hit=1"),
            ("opt", ["build", "-O2", "--runtime", runtime, "-o", str(out_bin)], "project_hit=1"),
            ("js", ["build", "--target", "js", "-o", str(self.app / "out.mjs")], "project_hit=1"),
            ("wgc", ["build", "--target", "wasm-gc", "-o", str(self.app / "out.wasm")], "project_hit=1"),
        ]
        for mode, args, expected_hit in modes:
            with self.subTest(neg_probe_hit=mode):
                self.cli(*args)
                warm = self.cli(*args)
                self.assertIn(expected_hit, warm.stderr)

        # 2. Renaming only the case of a leaf module file or its parent directory must
        #    invalidate all build/check caches instead of returning stale `project_hit=1`.
        lib_dir = self.src / "lib"
        lib_dir.mkdir()
        target = lib_dir / "state.sdr"
        target.write_text("pub def value(): Int = 42\n")
        self.main.write_text("use lib.state.value\ndef main(): Int = value()\n")
        for variant in ("leaf", "parent"):
            old_p, new_p = (target, lib_dir / "State.sdr") if variant == "leaf" else (lib_dir, self.src / "Lib")
            for mode, args, expected_hit in modes:
                with self.subTest(rename=variant, mode=mode):
                    self.cli(*args)
                    warm = self.cli(*args)
                    self.assertIn(expected_hit, warm.stderr)
                    old_p.rename(new_p)
                    try:
                        self.cli(*args, status=1)
                        self.cli(*args, "--no-cache", status=1)
                    finally:
                        new_p.rename(old_p)
                    self.cli(*args)

    def test_external_root_case_alias_preserves_cache_hits(self):
        # Exact-case validation must stop at each package's `srcRoot` boundary so an
        # external env/home prefix alias (e.g. `MK_SUB_HOME` vs `mk_sub_home` on APFS,
        # or Windows 8.3 `RUNNER~1`) never breaks `sdri_hit` / `check=hit` / `project_hit=1`,
        # while intra-package renames under `srcRoot` still invalidate cleanly.
        dep = self.root / "extdep"
        (dep / "src").mkdir(parents=True)
        (dep / "sidra.toml").write_text('name = "extdep"\nversion = "0.1.0"\n')
        (dep / "src" / "api.sdr").write_text("pub def readVal(): Int = 7\n")
        subprocess.run(["git", "init", "-q"], cwd=dep, check=True)
        subprocess.run(["git", "add", "."], cwd=dep, check=True)
        subprocess.run(["git", "-c", "user.name=test", "-c", "user.email=test@example.org",
                        "commit", "--no-gpg-sign", "-qm", "init"], cwd=dep, check=True)
        subprocess.run(["git", "tag", "v0.1.0"], cwd=dep, check=True)

        # Create physical `SIDRA_HOME` directory with uppercase spelling and pass
        # lowercase spelling in `SIDRA_HOME` when the filesystem is case-insensitive.
        upper_home = self.root / "MK_SUB_HOME"
        upper_home.mkdir()
        lower_home = self.root / "mk_sub_home"
        home_to_use = lower_home if lower_home.exists() else upper_home

        (self.src / "lib").mkdir()
        sub = self.src / "lib" / "state.sdr"
        sub.write_text("pub def localVal(): Int = 35\n")
        self.manifest.write_text(
            'name = "app"\nversion = "0.1.0"\nentry = "src/main.sdr"\n'
            f'[deps]\nextdep = {{ git = "{dep.as_uri()}", version = "0.1.0" }}\n'
        )
        self.main.write_text(
            "use lib.state.localVal\n"
            "use extdep.api.readVal\n"
            "def main(): Int = localVal() + readVal()\n"
        )
        runtime = str(Path(os.environ.get("SIDRA_RUNTIME", "build/libsidra_runtime.a")).resolve())
        out_bin = self.app / ("out.exe" if os.name == "nt" else "out")
        env = dict(os.environ, SIDRA_HOME=str(home_to_use),
                   SIDRA_CACHE_DIR=str(self.root / "cache_alias"),
                   SIDRA_CACHE_STATS="1", SIDRA_JOBS="1")

        def run_cmd(*args, status=0):
            r = subprocess.run([SIDRA, *args], cwd=self.app, env=env,
                               capture_output=True, encoding="utf-8", timeout=35)
            self.assertEqual(r.returncode, status, r.stdout + r.stderr)
            return r

        run_cmd("check")
        self.main.write_text(
            "use lib.state.localVal\n"
            "use extdep.api.readVal\n"
            "def main(): Int = localVal() + readVal() + 0\n"
        )
        r_sdri = run_cmd("check")
        self.assertIn("check=sdri_hit", r_sdri.stderr)
        r_hit = run_cmd("check")
        self.assertIn("check=hit", r_hit.stderr)

        # Native dev build under aliased SIDRA_HOME hits `project_hit=1`, yet renaming
        # `lib/state.sdr` inside `srcRoot` still invalidates cleanly.
        run_cmd("build", "--dev", "--runtime", runtime, "-o", str(out_bin))
        r_proj = run_cmd("build", "--dev", "--runtime", runtime, "-o", str(out_bin))
        self.assertIn("project_hit=1", r_proj.stderr)
        renamed = self.src / "lib" / "State.sdr"
        sub.rename(renamed)
        try:
            run_cmd("build", "--dev", "--runtime", runtime, "-o", str(out_bin), status=1)
        finally:
            renamed.rename(sub)
        run_cmd("build", "--dev", "--runtime", runtime, "-o", str(out_bin))


if __name__ == "__main__":
    SIDRA = str(Path(sys.argv.pop(1)).resolve())
    unittest.main()

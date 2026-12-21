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


if __name__ == "__main__":
    SIDRA = str(Path(sys.argv.pop(1)).resolve())
    unittest.main()

#!/usr/bin/env python3
"""End-to-end JSON-RPC 2.0 stdio test suite for `sidra lsp`."""

from __future__ import annotations

import concurrent.futures
import json
import os
import subprocess
import sys
import tempfile
import threading
from pathlib import Path


class LspClient:
    def __init__(self, sidra_bin: str, cwd: str, extra_args: list[str] | None = None) -> None:
        cmd = [sidra_bin, "lsp"] + (extra_args or [])
        self.proc = subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            cwd=cwd,
        )
        self._stderr_chunks: list[bytes] = []
        self._stderr_thread = threading.Thread(target=self._drain_stderr, daemon=True)
        self._stderr_thread.start()
        self.next_id = 1
        self.notifications: list[dict] = []

    def _drain_stderr(self) -> None:
        assert self.proc.stderr is not None
        while True:
            chunk = self.proc.stderr.read(4096)
            if not chunk:
                break
            self._stderr_chunks.append(chunk)

    def encode_msg(self, payload: dict) -> bytes:
        body = json.dumps(payload).encode("utf-8")
        return f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body

    def send(self, payload: dict) -> None:
        assert self.proc.stdin is not None
        self.proc.stdin.write(self.encode_msg(payload))
        self.proc.stdin.flush()

    def send_burst(self, payloads: list[dict]) -> None:
        assert self.proc.stdin is not None
        self.proc.stdin.write(b"".join(self.encode_msg(p) for p in payloads))
        self.proc.stdin.flush()

    def read_message(self) -> dict:
        assert self.proc.stdout is not None
        content_len = None
        while True:
            line = self.proc.stdout.readline()
            if not line:
                self._stderr_thread.join(timeout=0.5)
                stderr_out = b"".join(self._stderr_chunks).decode("utf-8", errors="replace")
                raise RuntimeError(f"Unexpected EOF from sidra lsp (stderr={stderr_out!r})")
            decoded = line.decode("ascii").strip()
            if decoded == "":
                if content_len is not None:
                    break
                continue
            if ":" in decoded:
                k, v = decoded.split(":", 1)
                if k.strip().lower() == "content-length":
                    content_len = int(v.strip())
        assert content_len is not None
        body = self.proc.stdout.read(content_len)
        return json.loads(body.decode("utf-8"))

    def wait_response(self, req_id: int) -> dict:
        while True:
            resp = self.read_message()
            if "id" in resp and resp["id"] == req_id:
                return resp
            self.notifications.append(resp)

    def request(self, method: str, params: dict | None = None) -> dict:
        req_id = self.next_id
        self.next_id += 1
        msg: dict = {"jsonrpc": "2.0", "id": req_id, "method": method}
        if params is not None:
            msg["params"] = params
        self.send(msg)
        return self.wait_response(req_id)

    def notify_raw(self, method: str, params: dict | None = None) -> None:
        msg: dict = {"jsonrpc": "2.0", "method": method}
        if params is not None:
            msg["params"] = params
        self.send(msg)

    def sync(self) -> None:
        self.request("workspace/symbol", {"query": "__sync__"})

    def sync_clear(self) -> None:
        self.sync()
        self.notifications.clear()

    def diags_for(self, uri: str) -> list[list[dict]]:
        return [
            n["params"]["diagnostics"]
            for n in self.notifications
            if n.get("method") == "textDocument/publishDiagnostics"
            and n.get("params", {}).get("uri") == uri
        ]

    def notify(self, method: str, params: dict | None = None) -> None:
        if method in ("textDocument/didOpen", "textDocument/didChange", "textDocument/didClose"):
            self.request("workspace/symbol", {"query": "__sync__"})
            self.notifications = [
                n for n in self.notifications
                if n.get("method") != "textDocument/publishDiagnostics"
            ]
        self.notify_raw(method, params)

    def wait_notification(self, method: str) -> dict:
        for i, n in enumerate(self.notifications):
            if n.get("method") == method:
                return self.notifications.pop(i)
        while True:
            msg = self.read_message()
            if msg.get("method") == method:
                return msg
            self.notifications.append(msg)

    def wait_diag_for(self, uri: str) -> list[dict]:
        # Drain matching diagnostic notification for `uri`
        for i, n in enumerate(self.notifications):
            if n.get("method") == "textDocument/publishDiagnostics" and n.get("params", {}).get("uri") == uri:
                self.notifications.pop(i)
                return n["params"]["diagnostics"]
        while True:
            msg = self.read_message()
            if msg.get("method") == "textDocument/publishDiagnostics" and msg.get("params", {}).get("uri") == uri:
                return msg["params"]["diagnostics"]
            self.notifications.append(msg)


def path_to_uri(p: Path) -> str:
    return p.resolve().as_uri()


def main() -> int:
    sidra_bin = sys.argv[1] if len(sys.argv) > 1 else os.environ.get("SIDRA_BIN", "build/sidra2")
    sidra_bin = str(Path(sidra_bin).resolve())

    # 0. CLI argument validation: reject unknown flags & positional args immediately (no hang), accept --stdio
    bad_flag = subprocess.run([sidra_bin, "lsp", "--bogus"], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=5)
    assert bad_flag.returncode != 0 and "--bogus" in bad_flag.stderr, f"expected error on --bogus: {bad_flag}"
    bad_pos = subprocess.run([sidra_bin, "lsp", "extra.sdr"], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=5)
    assert bad_pos.returncode != 0 and "extra.sdr" in bad_pos.stderr, f"expected error on positional arg: {bad_pos}"

    with tempfile.TemporaryDirectory(prefix="sidra_lsp_test_") as td:
        root = Path(td)
        helper_path = root / "helper.sdr"
        helper_src = (
            "/// A boxed integer wrapper.\n"
            "pub data Boxed {\n"
            "    Wrap(Int),\n"
            "    Empty,\n"
            "}\n"
            "\n"
            "/// Multiply an integer by two.\n"
            "pub def doubleVal(n: Int): Int = n * 2\n"
        )
        helper_path.write_text(helper_src, encoding="utf-8")

        main_path = root / "main.sdr"
        main_src = (
            "use std.str.{intToStr}\n"
            "use helper.{Boxed, Wrap, Empty, doubleVal}\n"
            "\n"
            "/// A 2D integer point.\n"
            "pub data Point { x: Int, y: Int }\n"
            "\n"
            "pub data Shape {\n"
            "    Circle(Int),\n"
            "    Rect { w: Int, h: Int },\n"
            "}\n"
            "\n"
            "pub concept Describable a {\n"
            "    def describe(x: a): String\n"
            "}\n"
            "\n"
            "/// Add two integers together.\n"
            "def addNums(a: Int, b: Int): Int = a + b\n"
            "\n"
            "def unwrapBox(bx: Boxed): Int = match bx {\n"
            "    Wrap(val) -> val + 1,\n"
            "    Empty -> 0,\n"
            "}\n"
            "\n"
            "def main(): Void = {\n"
            "    let (px, py) = (10, 20);\n"
            "    let total = addNums(px, doubleVal(py)) + unwrapBox(Wrap(5));\n"
            "    printLn(intToStr(total))\n"
            "}\n"
        )
        main_path.write_text(main_src, encoding="utf-8")

        main_uri = path_to_uri(main_path)
        helper_uri = path_to_uri(helper_path)

        client = LspClient(sidra_bin, str(root), extra_args=["--stdio"])

        # 1. initialize + initialized
        init_resp = client.request("initialize", {
            "processId": os.getpid(),
            "rootUri": path_to_uri(root),
            "capabilities": {},
        })
        assert "result" in init_resp, f"initialize failed: {init_resp}"
        caps = init_resp["result"]["capabilities"]
        assert caps["hoverProvider"] is True
        assert caps["definitionProvider"] is True
        assert caps["referencesProvider"] is True
        assert caps["renameProvider"]["prepareProvider"] is True
        assert caps["inlayHintProvider"] is True
        assert "quickfix" in caps["codeActionProvider"]["codeActionKinds"]
        assert caps["documentSymbolProvider"] is True
        assert caps["documentFormattingProvider"] is True
        assert caps["completionProvider"]["triggerCharacters"] == ["."]
        assert init_resp["result"]["serverInfo"]["name"] == "sidra-lsp"
        client.notify("initialized", {})

        # Initializers resolve in the outer scope, even when a later binding
        # shadows the name used by an earlier initializer.
        loop_uri = path_to_uri(root / "state_loop.sdr")
        loop_src = (
            "def sum(seed: Int): Int =\n"
            "    for (acc = seed, seed = 3) {\n"
            "        if (seed > 0) continue(acc + seed, seed - 1) else acc\n"
            "    }\n"
        )
        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": loop_uri, "languageId": "sidra", "version": 1, "text": loop_src},
        })
        assert client.wait_diag_for(loop_uri) == []
        for col, expected in [(15, [0, 1]), (21, [1, 2, 2, 2])]:
            response = client.request("textDocument/references", {
                "textDocument": {"uri": loop_uri}, "position": {"line": 1, "character": col},
                "context": {"includeDeclaration": True},
            })
            assert sorted(r["range"]["start"]["line"] for r in response["result"]) == expected, response
        client.notify("textDocument/didClose", {"textDocument": {"uri": loop_uri}})
        client.wait_diag_for(loop_uri)
        client.notifications.clear()

        # 2. didOpen valid file -> 0 diagnostics
        client.notify("textDocument/didOpen", {
            "textDocument": {
                "uri": main_uri,
                "languageId": "sidra",
                "version": 1,
                "text": main_src,
            }
        })
        diag_ok = client.wait_notification("textDocument/publishDiagnostics")
        assert diag_ok["params"]["uri"] == main_uri
        assert diag_ok["params"]["diagnostics"] == [], f"expected 0 diagnostics, got: {diag_ok}"

        # 3. documentSymbol (and word-boundary selectionRange)
        sym_resp = client.request("textDocument/documentSymbol", {
            "textDocument": {"uri": main_uri},
        })
        syms = sym_resp["result"]
        sym_names = [s["name"] for s in syms]
        for expected in ("Point", "Shape", "Describable", "addNums", "unwrapBox", "main"):
            assert expected in sym_names, f"missing symbol {expected!r} in {sym_names}"
        shape_sym = next(s for s in syms if s["name"] == "Shape")
        variant_names = [c["name"] for c in shape_sym.get("children", [])]
        assert "Circle" in variant_names and "Rect" in variant_names, f"missing Shape variants: {variant_names}"
        desc_sym = next(s for s in syms if s["name"] == "Describable")
        method_names = [c["name"] for c in desc_sym.get("children", [])]
        assert "describe" in method_names, f"missing concept method: {method_names}"
        add_sym = next(s for s in syms if s["name"] == "addNums")
        assert add_sym["selectionRange"]["start"] == {"line": 16, "character": 4}, f"unexpected selectionRange: {add_sym}"

        # 4. hover on `addNums` call (line 25, col 18) -> inferred type + `///` doc
        hover_add = client.request("textDocument/hover", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 25, "character": 18},
        })
        assert hover_add["result"] is not None, "hover on addNums returned null"
        hover_add_md = hover_add["result"]["contents"]["value"]
        assert "Int" in hover_add_md and "Add two integers together." in hover_add_md, f"unexpected hover: {hover_add_md}"

        # 4b. hover on `doubleVal` call (line 25, col 31) -> cross-file inferred type + `///` doc
        hover_dbl = client.request("textDocument/hover", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 25, "character": 31},
        })
        assert hover_dbl["result"] is not None, "hover on doubleVal returned null"
        hover_dbl_md = hover_dbl["result"]["contents"]["value"]
        assert "Int" in hover_dbl_md and "Multiply an integer by two." in hover_dbl_md, f"unexpected hover: {hover_dbl_md}"

        # 4c. hover on `total` in `intToStr(total)` (line 26, col 22) -> inferred `Int`
        hover_tot = client.request("textDocument/hover", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 26, "character": 22},
        })
        assert hover_tot["result"] is not None, "hover on total returned null"
        assert "Int" in hover_tot["result"]["contents"]["value"], f"unexpected hover on total: {hover_tot}"

        # 5. definition: top-level, cross-file fn, local param, local let, match pattern var, destructured let, cross-file pattern ctor
        def_add = client.request("textDocument/definition", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 25, "character": 18},
        })
        assert def_add["result"]["uri"] == main_uri
        assert def_add["result"]["range"]["start"]["line"] == 16, f"unexpected addNums def: {def_add}"

        def_dbl = client.request("textDocument/definition", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 25, "character": 31},
        })
        assert def_dbl["result"]["uri"] == helper_uri
        assert def_dbl["result"]["range"]["start"]["line"] == 7, f"unexpected doubleVal def: {def_dbl}"

        # Local param `a` in `def addNums(a: Int, b: Int): Int = a + b` (line 16, col 35 -> col 12)
        def_param = client.request("textDocument/definition", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 16, "character": 35},
        })
        assert def_param["result"]["uri"] == main_uri
        assert def_param["result"]["range"]["start"] == {"line": 16, "character": 12}, f"unexpected param def: {def_param}"

        # Local `let total` usage on line 26, col 22 -> line 25, col 8
        def_let = client.request("textDocument/definition", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 26, "character": 22},
        })
        assert def_let["result"]["uri"] == main_uri
        assert def_let["result"]["range"]["start"] == {"line": 25, "character": 8}, f"unexpected let def: {def_let}"

        # Match pattern binder `val` usage on line 19, col 18 -> line 19, col 9
        def_patvar = client.request("textDocument/definition", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 19, "character": 18},
        })
        assert def_patvar["result"]["uri"] == main_uri
        assert def_patvar["result"]["range"]["start"] == {"line": 19, "character": 9}, f"unexpected patvar def: {def_patvar}"

        # Destructured `let (px, py)` usage `px` on line 25, col 25 -> line 24, col 9
        def_destr = client.request("textDocument/definition", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 25, "character": 25},
        })
        assert def_destr["result"]["uri"] == main_uri
        assert def_destr["result"]["range"]["start"] == {"line": 24, "character": 9}, f"unexpected destructured let def: {def_destr}"

        # Cross-module pattern constructor `Wrap` on line 19, col 5 -> helper.sdr line 1
        def_ctor = client.request("textDocument/definition", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 19, "character": 5},
        })
        assert def_ctor["result"] is not None, "cross-module pattern ctor definition returned null"
        assert def_ctor["result"]["uri"] == helper_uri, f"expected {helper_uri}, got {def_ctor}"
        assert def_ctor["result"]["range"]["start"]["line"] == 1, f"unexpected Boxed/Wrap def: {def_ctor}"

        # 6. completion: `std.`, `sys.`, `std.str.`, local defs, and preludePrimSpecs (`MutArray`, `immArrayGet`, no `__conc*`)
        comp_src = main_src + "\ndef _c1() = std.\ndef _c2() = sys.\ndef _c3() = std.str.\ndef _c4() = add\ndef _c5() = arrayN\ndef _c6() = immArray\ndef _c7() = ptrA\ndef _c8() = __conc\n"
        client.notify("textDocument/didChange", {
            "textDocument": {"uri": main_uri, "version": 2},
            "contentChanges": [{"text": comp_src}],
        })
        _ = client.wait_notification("textDocument/publishDiagnostics")

        comp_std = client.request("textDocument/completion", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 29, "character": 16},
        })
        std_labels = {it["label"] for it in comp_std["result"]["items"]}
        assert {"str", "codec", "list", "vec", "map", "option", "result"}.issubset(std_labels)
        assert "json" not in std_labels and "toml" not in std_labels

        comp_sys = client.request("textDocument/completion", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 30, "character": 16},
        })
        sys_labels = {it["label"] for it in comp_sys["result"]["items"]}
        assert {"io", "fs", "env", "proc"}.issubset(sys_labels)

        comp_str = client.request("textDocument/completion", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 31, "character": 20},
        })
        str_labels = {it["label"] for it in comp_str["result"]["items"]}
        assert {"intToStr", "strStartsWith", "strJoin"}.issubset(str_labels)

        comp_local = client.request("textDocument/completion", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 32, "character": 15},
        })
        local_labels = {it["label"] for it in comp_local["result"]["items"]}
        assert "addNums" in local_labels

        comp_arr = client.request("textDocument/completion", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 33, "character": 18},
        })
        arr_item = next(it for it in comp_arr["result"]["items"] if it["label"] == "arrayNew")
        assert "MutArray" in arr_item["detail"], f"expected MutArray in arrayNew detail, got: {arr_item}"

        comp_imm = client.request("textDocument/completion", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 34, "character": 20},
        })
        imm_labels = {it["label"] for it in comp_imm["result"]["items"]}
        assert "immArrayGet" in imm_labels and not any(l.startswith("__") for l in imm_labels)

        comp_dep = client.request("textDocument/completion", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 35, "character": 16},
        })
        dep_labels = {it["label"] for it in comp_dep["result"]["items"]}
        assert "ptrAllocBytes" not in dep_labels, f"deprecated prelude alias leaked into LSP completion: {dep_labels}"

        comp_intr = client.request("textDocument/completion", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 36, "character": 18},
        })
        intr_labels = {it["label"] for it in comp_intr["result"]["items"]}
        assert not any(l.startswith("__conc") for l in intr_labels), f"stdlib-only intrinsic leaked into LSP completion: {intr_labels}"

        # 7. UTF-8 (CJK + 4-byte emoji surrogate pair) & CRLF position accuracy
        crlf_path = root / "utf8_crlf.sdr"
        # Line 0: `def greet(n: Int): Int = n + 1\r\n`
        # Line 1: `def main(): Void = { let _ = "你好🚀"; let v = greet(7); () }\r\n`
        # UTF-16 columns on line 1:
        # `def main(): Void = { let _ = "` -> 30 chars
        # `你` (1) + `好` (1) + `🚀` (2) = 4 UTF-16 units -> col 34
        # `"; let v = ` -> 11 chars -> `greet` starts at UTF-16 col 45!
        crlf_src = "def greet(n: Int): Int = n + 1\r\ndef main(): Void = { let _ = \"你好🚀\"; let v = greet(7); () }\r\n"
        crlf_path.write_bytes(crlf_src.encode("utf-8"))
        crlf_uri = path_to_uri(crlf_path)
        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": crlf_uri, "languageId": "sidra", "version": 1, "text": crlf_src},
        })
        diag_crlf = client.wait_diag_for(crlf_uri)
        assert diag_crlf == [], f"unexpected CRLF diagnostics: {diag_crlf}"
        def_utf8 = client.request("textDocument/definition", {
            "textDocument": {"uri": crlf_uri},
            "position": {"line": 1, "character": 46},
        })
        assert def_utf8["result"] is not None, "UTF-8/CRLF definition returned null"
        assert def_utf8["result"]["range"]["start"]["line"] == 0, f"unexpected UTF-8/CRLF def: {def_utf8}"

        # 8. didChange with type error -> publishDiagnostics with exact line & severity 1
        client.notifications.clear()
        bad_src = (
            "def main(): Void = {\n"
            "    let bad: Int = \"oops\";\n"
            "    ()\n"
            "}\n"
        )
        client.notify("textDocument/didChange", {
            "textDocument": {"uri": main_uri, "version": 3},
            "contentChanges": [{"text": bad_src}],
        })
        diags = client.wait_diag_for(main_uri)
        assert len(diags) == 1 and diags[0]["severity"] == 1 and diags[0]["source"] == "sidra"
        assert diags[0]["range"]["start"]["line"] == 1
        assert "Int" in diags[0]["message"] and "String" in diags[0]["message"]

        # 9. didChange back to valid -> clears diagnostics
        client.notify("textDocument/didChange", {
            "textDocument": {"uri": main_uri, "version": 4},
            "contentChanges": [{"text": main_src}],
        })
        diag_clear = client.wait_diag_for(main_uri)
        assert diag_clear == []

        # 10. unknown method -> -32601
        unk = client.request("sidra/nonExistentMethod", {})
        assert unk["error"]["code"] == -32601

        # 11. didClose removes cached doc state (subsequent hover returns null)
        client.notify("textDocument/didClose", {"textDocument": {"uri": main_uri}})
        _ = client.wait_diag_for(main_uri)
        hover_after_close = client.request("textDocument/hover", {
            "textDocument": {"uri": main_uri},
            "position": {"line": 25, "character": 18},
        })
        assert hover_after_close["result"] is None, f"expected null hover after didClose, got: {hover_after_close}"

        # 11b. Project `tests/spec.sdr` importing own package (`use demo_lib.hello`) -> 0 diagnostics, cross-file def, no sidra.lock written
        proj_dir = root / "demo_lib_proj"
        (proj_dir / "src").mkdir(parents=True)
        (proj_dir / "tests").mkdir(parents=True)
        (proj_dir / "sidra.toml").write_text('name = "demo_lib"\nversion = "0.1.0"\n', encoding="utf-8")
        lib_path = proj_dir / "src" / "demo_lib.sdr"
        lib_path.write_text("/// Return 42.\npub def hello(): Int = 42\n", encoding="utf-8")
        spec_path = proj_dir / "tests" / "spec.sdr"
        spec_src = "use demo_lib.hello\n\ndef main(): Void = {\n    let v = hello();\n    ()\n}\n"
        spec_path.write_text(spec_src, encoding="utf-8")
        spec_uri = path_to_uri(spec_path)
        lib_uri = path_to_uri(lib_path)
        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": spec_uri, "languageId": "sidra", "version": 1, "text": spec_src},
        })
        diag_spec = client.wait_diag_for(spec_uri)
        assert diag_spec == [], f"expected 0 diagnostics for self-pkg test import, got: {diag_spec}"
        assert not (proj_dir / "sidra.lock").exists(), "LSP must not write sidra.lock during read-only analysis"
        def_self = client.request("textDocument/definition", {
            "textDocument": {"uri": spec_uri},
            "position": {"line": 3, "character": 13},
        })
        assert def_self["result"] is not None and def_self["result"]["uri"] == lib_uri, f"expected def in {lib_uri}, got: {def_self}"

        # 11c. Multi-file unsaved in-memory overlay & dependency diagnostic URI attribution
        ov_dir = root / "overlay_proj"
        ov_dir.mkdir(parents=True)
        a_path = ov_dir / "a.sdr"
        b_path = ov_dir / "b.sdr"
        a_disk = "pub def value(): Int = 42\n"
        b_src = "use a.value\n\ndef main(): Void = {\n    let s: String = value();\n    ()\n}\n"
        a_path.write_text(a_disk, encoding="utf-8")
        b_path.write_text(b_src, encoding="utf-8")
        a_uri = path_to_uri(a_path)
        b_uri = path_to_uri(b_path)

        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": a_uri, "languageId": "sidra", "version": 1, "text": a_disk},
        })
        assert client.wait_diag_for(a_uri) == []
        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": b_uri, "languageId": "sidra", "version": 1, "text": b_src},
        })
        b_diags_init = client.wait_diag_for(b_uri)
        assert len(b_diags_init) == 1 and "Int" in b_diags_init[0]["message"], f"expected Int/String mismatch in b.sdr, got: {b_diags_init}"

        # Unsaved edit to a.sdr changes return type to String -> b.sdr diagnostics automatically clear!
        client.notifications.clear()
        a_unsaved_ok = "pub def value(): String = \"ok\"\n"
        client.notify("textDocument/didChange", {
            "textDocument": {"uri": a_uri, "version": 2},
            "contentChanges": [{"text": a_unsaved_ok}],
        })
        assert client.wait_diag_for(a_uri) == []
        assert client.wait_diag_for(b_uri) == [], "expected b.sdr diagnostics to clear using unsaved a.sdr overlay"

        # Unsaved type error in a.sdr -> error attributed to a.sdr URI, b.sdr stays clean
        client.notifications.clear()
        a_unsaved_err = "pub def value(): String = 999\n"
        client.notify("textDocument/didChange", {
            "textDocument": {"uri": a_uri, "version": 3},
            "contentChanges": [{"text": a_unsaved_err}],
        })
        a_err_diags = client.wait_diag_for(a_uri)
        assert len(a_err_diags) == 1 and a_err_diags[0]["range"]["start"]["line"] == 0, f"expected error on a.sdr: {a_err_diags}"
        b_clean = client.wait_diag_for(b_uri)
        assert b_clean == [], f"expected dependency error attributed to a.sdr rather than b.sdr, got: {b_clean}"

        # 11d. Directory symlink project: unsaved overlay still hits canonical path & preserves client symlink URI
        real_proj = root / "real_sym_proj"
        (real_proj / "src").mkdir(parents=True)
        (real_proj / "sidra.toml").write_text('name = "sym_proj"\nversion = "0.1.0"\n', encoding="utf-8")
        (real_proj / "src" / "dep.sdr").write_text("pub def msg(): Int = 1\n", encoding="utf-8")
        app_src = "use dep.msg\n\ndef main(): Void = {\n    let s: String = msg();\n    ()\n}\n"
        (real_proj / "src" / "app.sdr").write_text(app_src, encoding="utf-8")
        link_proj = root / "link_sym_proj"
        os.symlink(real_proj, link_proj)
        # Deliberately construct non-resolved symlink URIs (just like VS Code opening a symlinked folder)
        dep_link_uri = "file://" + str(link_proj / "src" / "dep.sdr")
        app_link_uri = "file://" + str(link_proj / "src" / "app.sdr")

        client.notifications.clear()
        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": dep_link_uri, "languageId": "sidra", "version": 1, "text": "pub def msg(): Int = 1\n"},
        })
        assert client.wait_diag_for(dep_link_uri) == []
        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": app_link_uri, "languageId": "sidra", "version": 1, "text": app_src},
        })
        app_init = client.wait_diag_for(app_link_uri)
        assert len(app_init) == 1 and "Int" in app_init[0]["message"], f"expected Int/String error via symlink, got: {app_init}"

        # Unsaved edit via symlink URI updates canonical overlay -> app.sdr via symlink clears!
        # Also shift `msg` to line 2 in the unsaved buffer so definition verifies BOTH symlink URI & unsaved range!
        client.notifications.clear()
        client.notify("textDocument/didChange", {
            "textDocument": {"uri": dep_link_uri, "version": 2},
            "contentChanges": [{"text": "// shifted in unsaved buffer\n\npub def msg(): String = \"ok\"\n"}],
        })
        assert client.wait_diag_for(dep_link_uri) == []
        assert client.wait_diag_for(app_link_uri) == [], "expected symlinked app.sdr to clear via canonicalized overlay"
        def_sym = client.request("textDocument/definition", {
            "textDocument": {"uri": app_link_uri},
            "position": {"line": 3, "character": 22},
        })
        assert def_sym["result"] is not None, "symlink cross-file definition returned null"
        assert def_sym["result"]["uri"] == dep_link_uri, f"expected symlink URI {dep_link_uri}, got {def_sym}"
        assert def_sym["result"]["range"]["start"]["line"] == 2, f"expected unsaved buffer line 2, got {def_sym}"

        # Unsaved error in symlinked dep.sdr -> diagnostic preserves client's symlink URI
        client.notifications.clear()
        client.notify("textDocument/didChange", {
            "textDocument": {"uri": dep_link_uri, "version": 3},
            "contentChanges": [{"text": "pub def msg(): String = 123\n"}],
        })
        dep_link_err = client.wait_diag_for(dep_link_uri)
        assert len(dep_link_err) == 1 and dep_link_err[0]["range"]["start"]["line"] == 0, f"expected error on symlink URI {dep_link_uri}: {dep_link_err}"
        assert client.wait_diag_for(app_link_uri) == []

        # 11e. Scope-aware references & rename (shadowing, sibling functions, struct fields, cross-file & unsaved overlay)
        ref_dir = root / "refactor_proj"
        ref_dir.mkdir(parents=True)
        lib_ref_path = ref_dir / "geom.sdr"
        lib_ref_src = (
            "pub data Vec2 { x: Int, y: Int }\n"
            "pub data Other { x: Int }\n"
            "pub data Color {\n"
            "    Red,\n"
            "    Blue(Int),\n"
            "}\n"
            "pub def scale(v: Vec2, factor: Int): Int = v.x * factor + v.y\n"
        )
        app_ref_path = ref_dir / "app.sdr"
        app_ref_src = (
            "use geom.{Vec2, Other, Color, Red, Blue, scale}\n"
            "\n"
            "def scopedShadow(): Int = {\n"
            "    let x = 1;\n"
            "    let y = x + 2;\n"
            "    let x = 10;\n"
            "    x + y\n"
            "}\n"
            "\n"
            "def siblingScope(): Int = {\n"
            "    let x = 99;\n"
            "    x\n"
            "}\n"
            "\n"
            "def useGeom(c: Color): Int = {\n"
            "    let p = Vec2 { x: 3, y: 4 };\n"
            "    let o = Other { x: 5 };\n"
            "    let explicit: Int = p.x + o.x;\n"
            "    let res = scale(p, 2) + explicit;\n"
            "    match c {\n"
            "        Red -> res,\n"
            "        Blue(n) -> res + n,\n"
            "    }\n"
            "}\n"
        )
        lib_ref_path.write_text(lib_ref_src, encoding="utf-8")
        app_ref_path.write_text(app_ref_src, encoding="utf-8")
        lib_ref_uri = path_to_uri(lib_ref_path)
        app_ref_uri = path_to_uri(app_ref_path)

        client.notifications.clear()
        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": lib_ref_uri, "languageId": "sidra", "version": 1, "text": lib_ref_src},
        })
        assert client.wait_diag_for(lib_ref_uri) == []
        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": app_ref_uri, "languageId": "sidra", "version": 1, "text": app_ref_src},
        })
        assert client.wait_diag_for(app_ref_uri) == []

        # References on outer `x` (line 3, col 8: `let x = 1;`): only line 3 & line 4 (NOT line 5/6 or sibling line 10/11)
        refs_outer_incl = client.request("textDocument/references", {
            "textDocument": {"uri": app_ref_uri},
            "position": {"line": 3, "character": 8},
            "context": {"includeDeclaration": True},
        })
        outer_lines = sorted(r["range"]["start"]["line"] for r in refs_outer_incl["result"])
        assert outer_lines == [3, 4], f"expected outer x refs on lines [3, 4], got {refs_outer_incl}"

        refs_outer_excl = client.request("textDocument/references", {
            "textDocument": {"uri": app_ref_uri},
            "position": {"line": 3, "character": 8},
            "context": {"includeDeclaration": False},
        })
        outer_excl_lines = sorted(r["range"]["start"]["line"] for r in refs_outer_excl["result"])
        assert outer_excl_lines == [4], f"expected outer x refs (excl decl) on [4], got {refs_outer_excl}"

        # References on inner shadowed `x` (line 5, col 8): only lines 5 & 6
        refs_inner = client.request("textDocument/references", {
            "textDocument": {"uri": app_ref_uri},
            "position": {"line": 5, "character": 8},
            "context": {"includeDeclaration": True},
        })
        inner_lines = sorted(r["range"]["start"]["line"] for r in refs_inner["result"])
        assert inner_lines == [5, 6], f"expected inner x refs on [5, 6], got {refs_inner}"

        # References on Vec2.x field (line 17, col 26: `p.x`): geom.sdr decl + v.x + app.sdr Vec2{x:3} + p.x (NOT Other.x!)
        refs_field = client.request("textDocument/references", {
            "textDocument": {"uri": app_ref_uri},
            "position": {"line": 17, "character": 26},
            "context": {"includeDeclaration": True},
        })
        field_uris_lines = sorted((r["uri"], r["range"]["start"]["line"]) for r in refs_field["result"])
        assert (lib_ref_uri, 0) in field_uris_lines and (lib_ref_uri, 6) in field_uris_lines, f"missing geom.sdr Vec2.x refs: {field_uris_lines}"
        assert (app_ref_uri, 15) in field_uris_lines and (app_ref_uri, 17) in field_uris_lines, f"missing app.sdr Vec2.x refs: {field_uris_lines}"
        assert (lib_ref_uri, 1) not in field_uris_lines and (app_ref_uri, 16) not in field_uris_lines, f"Other.x leaked into Vec2.x refs: {field_uris_lines}"

        # prepareRename: rejects keyword `let`, accepts `scale`
        prep_kw = client.request("textDocument/prepareRename", {
            "textDocument": {"uri": app_ref_uri},
            "position": {"line": 3, "character": 5},
        })
        assert prep_kw["result"] is None, f"expected null prepareRename on keyword 'let', got {prep_kw}"

        prep_scale = client.request("textDocument/prepareRename", {
            "textDocument": {"uri": app_ref_uri},
            "position": {"line": 18, "character": 16},
        })
        assert prep_scale["result"] is not None and prep_scale["result"]["placeholder"] == "scale", f"unexpected prepareRename: {prep_scale}"

        # rename: rejects keyword and invalid identifier with -32602
        bad_ren_kw = client.request("textDocument/rename", {
            "textDocument": {"uri": app_ref_uri},
            "position": {"line": 18, "character": 16},
            "newName": "match",
        })
        assert "error" in bad_ren_kw and bad_ren_kw["error"]["code"] == -32602, f"expected -32602 for keyword rename: {bad_ren_kw}"

        bad_ren_id = client.request("textDocument/rename", {
            "textDocument": {"uri": app_ref_uri},
            "position": {"line": 18, "character": 16},
            "newName": "123bad",
        })
        assert "error" in bad_ren_id and bad_ren_id["error"]["code"] == -32602, f"expected -32602 for invalid ident rename: {bad_ren_id}"

        # Cross-file rename of `scale` -> `scaleVec` across geom.sdr and app.sdr
        ren_scale = client.request("textDocument/rename", {
            "textDocument": {"uri": app_ref_uri},
            "position": {"line": 18, "character": 16},
            "newName": "scaleVec",
        })
        changes_scale = ren_scale["result"]["changes"]
        assert lib_ref_uri in changes_scale and app_ref_uri in changes_scale, f"expected cross-file rename edits: {changes_scale}"
        assert len(changes_scale[lib_ref_uri]) == 1 and changes_scale[lib_ref_uri][0]["newText"] == "scaleVec"
        assert len(changes_scale[app_ref_uri]) == 2, f"expected import + call edits in app.sdr, got: {changes_scale[app_ref_uri]}"

        # Cross-file rename of enum variant `Blue` -> `Cyan`
        ren_var = client.request("textDocument/rename", {
            "textDocument": {"uri": app_ref_uri},
            "position": {"line": 21, "character": 10},
            "newName": "Cyan",
        })
        changes_var = ren_var["result"]["changes"]
        assert lib_ref_uri in changes_var and app_ref_uri in changes_var, f"expected cross-file variant rename: {changes_var}"

        # Unsaved overlay cross-file rename: add another call to `scale` in unsaved app.sdr buffer
        app_ref_unsaved = app_ref_src + "\ndef extraCall(v: Vec2): Int = scale(v, 3)\n"
        client.notify("textDocument/didChange", {
            "textDocument": {"uri": app_ref_uri, "version": 2},
            "contentChanges": [{"text": app_ref_unsaved}],
        })
        assert client.wait_diag_for(app_ref_uri) == []
        ren_overlay = client.request("textDocument/rename", {
            "textDocument": {"uri": lib_ref_uri},
            "position": {"line": 6, "character": 9},
            "newName": "scaleVec",
        })
        assert len(ren_overlay["result"]["changes"][app_ref_uri]) == 3, f"expected 3 edits in unsaved overlay app.sdr, got: {ren_overlay}"

        # 11f. Inlay Hints: inferred `let` types (skipping explicit annotations) & function call parameter names
        hints_resp = client.request("textDocument/inlayHint", {
            "textDocument": {"uri": app_ref_uri},
            "range": {"start": {"line": 14, "character": 0}, "end": {"line": 23, "character": 0}},
        })
        hints = hints_resp["result"]
        type_hints = [(h["position"]["line"], h["label"]) for h in hints if h["kind"] == 1]
        param_hints = [(h["position"]["line"], h["label"]) for h in hints if h["kind"] == 2]
        assert any(l == 15 and "Vec2" in lbl for l, lbl in type_hints), f"expected Vec2 inlay hint on line 15: {type_hints}"
        assert any(l == 18 and "Int" in lbl for l, lbl in type_hints), f"expected Int inlay hint on line 18: {type_hints}"
        assert not any(l == 17 for l, _ in type_hints), f"explicitly annotated `let explicit: Int` on line 17 must not get type hint: {type_hints}"
        assert (18, "v:") in param_hints and (18, "factor:") in param_hints, f"expected parameter hints v: and factor: on line 18: {param_hints}"

        # 11g. Code Actions (Quick Fixes): unused var prefix `_`, missing match arm skeleton, auto-import
        qa_dir = root / "quickfix_proj"
        qa_dir.mkdir(parents=True)
        (qa_dir / "myutil.sdr").write_text("pub def magicNum(): Int = 77\n", encoding="utf-8")

        # 11g-1: Unused variable -> prefix `_`
        unused_path = qa_dir / "unused.sdr"
        unused_src = "def f(): Int = {\n    let temp = 42;\n    1\n}\n"
        unused_path.write_text(unused_src, encoding="utf-8")
        unused_uri = path_to_uri(unused_path)
        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": unused_uri, "languageId": "sidra", "version": 1, "text": unused_src},
        })
        assert client.wait_diag_for(unused_uri) == []
        ca_unused = client.request("textDocument/codeAction", {
            "textDocument": {"uri": unused_uri},
            "range": {"start": {"line": 1, "character": 8}, "end": {"line": 1, "character": 12}},
            "context": {"diagnostics": []},
        })
        unused_actions = ca_unused["result"]
        assert any("_temp" in a["edit"]["changes"][unused_uri][0]["newText"] for a in unused_actions), f"expected _temp quickfix: {unused_actions}"

        # 11g-2: Missing match branch skeleton
        match_path = qa_dir / "missing_match.sdr"
        match_src = (
            "data Toggle { On, Off }\n"
            "def f(t: Toggle): Void = match t {\n"
            "    On -> (),\n"
            "}\n"
        )
        match_path.write_text(match_src, encoding="utf-8")
        match_uri = path_to_uri(match_path)
        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": match_uri, "languageId": "sidra", "version": 1, "text": match_src},
        })
        match_diags = client.wait_diag_for(match_uri)
        assert len(match_diags) == 1 and "Off" in match_diags[0]["message"], f"expected missing Off diag: {match_diags}"
        ca_match = client.request("textDocument/codeAction", {
            "textDocument": {"uri": match_uri},
            "range": match_diags[0]["range"],
            "context": {"diagnostics": match_diags},
        })
        match_actions = ca_match["result"]
        assert any("Off -> ()" in a["edit"]["changes"][match_uri][0]["newText"] for a in match_actions), f"expected missing match arm quickfix: {match_actions}"

        # 11g-3: Missing symbol auto-import (both builtin std.str and sibling myutil)
        imp_path = qa_dir / "missing_imp.sdr"
        imp_src = "def f(): String = intToStr(1)\n"
        imp_path.write_text(imp_src, encoding="utf-8")
        imp_uri = path_to_uri(imp_path)
        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": imp_uri, "languageId": "sidra", "version": 1, "text": imp_src},
        })
        imp_diags = client.wait_diag_for(imp_uri)
        assert len(imp_diags) == 1 and "intToStr" in imp_diags[0]["message"], f"expected undefined intToStr diag: {imp_diags}"
        ca_imp = client.request("textDocument/codeAction", {
            "textDocument": {"uri": imp_uri},
            "range": imp_diags[0]["range"],
            "context": {"diagnostics": imp_diags},
        })
        imp_actions = ca_imp["result"]
        assert any("use std.str.intToStr" in a["edit"]["changes"][imp_uri][0]["newText"] for a in imp_actions), f"expected std.str.intToStr auto-import: {imp_actions}"

        imp2_src = "def f(): Int = magicNum()\n"
        client.notify("textDocument/didChange", {
            "textDocument": {"uri": imp_uri, "version": 2},
            "contentChanges": [{"text": imp2_src}],
        })
        imp2_diags = client.wait_diag_for(imp_uri)
        assert len(imp2_diags) == 1 and "magicNum" in imp2_diags[0]["message"]
        ca_imp2 = client.request("textDocument/codeAction", {
            "textDocument": {"uri": imp_uri},
            "range": imp2_diags[0]["range"],
            "context": {"diagnostics": imp2_diags},
        })
        imp2_actions = ca_imp2["result"]
        assert any("use myutil.magicNum" in a["edit"]["changes"][imp_uri][0]["newText"] for a in imp2_actions), f"expected myutil.magicNum auto-import: {imp2_actions}"

        # 11h. Regression tests: variable capture rejection, same-name aliased imports across modules, nested module auto-import
        def apply_edits(text: str, edits: list[dict]) -> str:
            # Apply LSP TextEdits in reverse document order
            lines = text.splitlines(keepends=True)
            def pos_to_idx(l: int, c: int) -> int:
                return sum(len(lines[i]) for i in range(l)) + c
            indexed = sorted(
                ((pos_to_idx(e["range"]["start"]["line"], e["range"]["start"]["character"]),
                  pos_to_idx(e["range"]["end"]["line"], e["range"]["end"]["character"]),
                  e["newText"]) for e in edits),
                key=lambda x: (x[0], x[1]),
                reverse=True,
            )
            out = text
            for s, e, nt in indexed:
                out = out[:s] + nt + out[e:]
            return out

        # 11h-1: Variable capture rejection on rename (forward capture, reverse capture, duplicate param)
        cap_path = qa_dir / "capture.sdr"
        cap_src = (
            "def f(x: Int): Int = {\n"
            "    let y = 9;\n"
            "    x + y\n"
            "}\n"
            "def g(a: Int, b: Int): Int = a + b\n"
        )
        cap_path.write_text(cap_src, encoding="utf-8")
        cap_uri = path_to_uri(cap_path)
        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": cap_uri, "languageId": "sidra", "version": 1, "text": cap_src},
        })
        assert client.wait_diag_for(cap_uri) == []
        # Rename param `x` -> `y` (would be captured by `let y = 9`)
        cap_fwd = client.request("textDocument/rename", {
            "textDocument": {"uri": cap_uri},
            "position": {"line": 0, "character": 6},
            "newName": "y",
        })
        assert "error" in cap_fwd and cap_fwd["error"]["code"] == -32602, f"expected -32602 on forward capture: {cap_fwd}"
        # Rename `let y` -> `x` (would capture param `x` in `x + y`)
        cap_rev = client.request("textDocument/rename", {
            "textDocument": {"uri": cap_uri},
            "position": {"line": 1, "character": 8},
            "newName": "x",
        })
        assert "error" in cap_rev and cap_rev["error"]["code"] == -32602, f"expected -32602 on reverse capture: {cap_rev}"
        # Rename param `a` -> `b` (duplicate parameter)
        cap_dup = client.request("textDocument/rename", {
            "textDocument": {"uri": cap_uri},
            "position": {"line": 4, "character": 6},
            "newName": "b",
        })
        assert "error" in cap_dup and cap_dup["error"]["code"] == -32602, f"expected -32602 on duplicate param: {cap_dup}"

        # 11h-2: Cross-file same-named imports with explicit `as` aliases (`use a.{load as loadA}` + `use b.{load as loadB}`)
        al_dir = root / "alias_proj"
        al_dir.mkdir(parents=True)
        ma_path = al_dir / "a.sdr"
        mb_path = al_dir / "b.sdr"
        mmain_path = al_dir / "main.sdr"
        ma_src = "pub def load(): Int = 1\n"
        mb_src = "pub def load(): Int = 2\n"
        mmain_src = (
            "use a.{load as loadA}\n"
            "use b.{load as loadB}\n"
            "def main(): Int = loadA() + loadB()\n"
        )
        ma_path.write_text(ma_src, encoding="utf-8")
        mb_path.write_text(mb_src, encoding="utf-8")
        mmain_path.write_text(mmain_src, encoding="utf-8")
        ma_uri = path_to_uri(ma_path)
        mb_uri = path_to_uri(mb_path)
        mmain_uri = path_to_uri(mmain_path)
        client.notifications.clear()
        for u, t in ((ma_uri, ma_src), (mb_uri, mb_src), (mmain_uri, mmain_src)):
            client.notify("textDocument/didOpen", {
                "textDocument": {"uri": u, "languageId": "sidra", "version": 1, "text": t},
            })
            assert client.wait_diag_for(u) == []

        # References on `a.load` must NOT include `b.sdr` or line 1 (`use b.{load as loadB}`)
        refs_a = client.request("textDocument/references", {
            "textDocument": {"uri": ma_uri},
            "position": {"line": 0, "character": 8},
            "context": {"includeDeclaration": True},
        })
        refs_a_uris = {r["uri"] for r in refs_a["result"]}
        assert mb_uri not in refs_a_uris, f"b.sdr leaked into a.load references: {refs_a}"
        mmain_ref_lines = sorted(r["range"]["start"]["line"] for r in refs_a["result"] if r["uri"] == mmain_uri)
        assert mmain_ref_lines == [0, 2], f"expected a.load refs in main.sdr on lines [0, 2], got {refs_a}"

        # Rename `a.load` -> `fetchA`: only rewrites `a.sdr` and `load` in `use a.{load as loadA}`, preserving `loadA` and leaving `b` untouched!
        ren_a = client.request("textDocument/rename", {
            "textDocument": {"uri": ma_uri},
            "position": {"line": 0, "character": 8},
            "newName": "fetchA",
        })
        ch_a = ren_a["result"]["changes"]
        assert mb_uri not in ch_a, f"b.sdr must not be edited when renaming a.load: {ch_a}"
        new_ma = apply_edits(ma_src, ch_a[ma_uri])
        new_mmain = apply_edits(mmain_src, ch_a[mmain_uri])
        assert new_ma == "pub def fetchA(): Int = 1\n", f"unexpected renamed a.sdr: {new_ma!r}"
        assert new_mmain == (
            "use a.{fetchA as loadA}\n"
            "use b.{load as loadB}\n"
            "def main(): Int = loadA() + loadB()\n"
        ), f"unexpected renamed main.sdr: {new_mmain!r}"
        # Verify renamed files typecheck cleanly with 0 diagnostics!
        client.notifications.clear()
        client.notify("textDocument/didChange", {"textDocument": {"uri": ma_uri, "version": 2}, "contentChanges": [{"text": new_ma}]})
        assert client.wait_diag_for(ma_uri) == []
        client.notify("textDocument/didChange", {"textDocument": {"uri": mmain_uri, "version": 2}, "contentChanges": [{"text": new_mmain}]})
        assert client.wait_diag_for(mmain_uri) == []

        # 11h-3: Nested module auto-import quick fix (`src/nested/helper.sdr` -> `use nested.helper.widgetMagic`) + verify 0 diagnostics after applying!
        nest_dir = root / "nested_imp_proj"
        (nest_dir / "src" / "nested").mkdir(parents=True)
        (nest_dir / "sidra.toml").write_text('name = "nested_imp"\nversion = "0.1.0"\n', encoding="utf-8")
        (nest_dir / "src" / "nested" / "helper.sdr").write_text("pub def widgetMagic(): Int = 88\n", encoding="utf-8")
        nmain_path = nest_dir / "src" / "main.sdr"
        nmain_src = "def main(): Int = widgetMagic()\n"
        nmain_path.write_text(nmain_src, encoding="utf-8")
        nmain_uri = path_to_uri(nmain_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": nmain_uri, "languageId": "sidra", "version": 1, "text": nmain_src},
        })
        ndiags = client.wait_diag_for(nmain_uri)
        assert len(ndiags) == 1 and "widgetMagic" in ndiags[0]["message"]
        ca_nest = client.request("textDocument/codeAction", {
            "textDocument": {"uri": nmain_uri},
            "range": ndiags[0]["range"],
            "context": {"diagnostics": ndiags},
        })
        nest_act = next(
            (a for a in ca_nest["result"] if "use nested.helper.widgetMagic" in a["edit"]["changes"][nmain_uri][0]["newText"]),
            None,
        )
        assert nest_act is not None, f"expected nested.helper auto-import quickfix, got: {ca_nest}"
        fixed_nmain = apply_edits(nmain_src, nest_act["edit"]["changes"][nmain_uri])
        client.notify("textDocument/didChange", {
            "textDocument": {"uri": nmain_uri, "version": 2},
            "contentChanges": [{"text": fixed_nmain}],
        })
        assert client.wait_diag_for(nmain_uri) == [], f"applied nested auto-import still has diagnostics! source:\n{fixed_nmain}"

        # 11h-4: Recursive type self-reference preserved when includeDeclaration=False, and type rename does NOT touch unrelated expression bodies
        rec_path = qa_dir / "rec_type.sdr"
        rec_src = (
            "use std.option.{Option, Some, None}\n"
            "data Node { val: Int, next: Option Node }\n"
            "def f(n: Node): Int = n.val\n"
        )
        rec_path.write_text(rec_src, encoding="utf-8")
        rec_uri = path_to_uri(rec_path)
        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": rec_uri, "languageId": "sidra", "version": 1, "text": rec_src},
        })
        assert client.wait_diag_for(rec_uri) == []
        refs_rec_excl = client.request("textDocument/references", {
            "textDocument": {"uri": rec_uri},
            "position": {"line": 1, "character": 6},
            "context": {"includeDeclaration": False},
        })
        rec_excl_positions = sorted((r["range"]["start"]["line"], r["range"]["start"]["character"]) for r in refs_rec_excl["result"])
        assert (1, 35) in rec_excl_positions and (2, 9) in rec_excl_positions, f"expected recursive self-ref (1,35) & sig ref (2,9), got {rec_excl_positions}"
        assert (1, 5) not in rec_excl_positions, f"declaration header (1,5) must be excluded when includeDeclaration=False: {rec_excl_positions}"

        # 11h-5: Top-level same-module rename collision rejected (-32602)
        col_path = qa_dir / "collision.sdr"
        col_src = "def first(): Int = 1\ndef second(): Int = 2\ndef main(): Int = first() + second()\n"
        col_path.write_text(col_src, encoding="utf-8")
        col_uri = path_to_uri(col_path)
        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": col_uri, "languageId": "sidra", "version": 1, "text": col_src},
        })
        assert client.wait_diag_for(col_uri) == []
        col_ren = client.request("textDocument/rename", {
            "textDocument": {"uri": col_uri},
            "position": {"line": 0, "character": 5},
            "newName": "second",
        })
        assert "error" in col_ren and col_ren["error"]["code"] == -32602, f"expected -32602 on top-level collision: {col_ren}"

        # 11h-6: `UseAlias` (`use m1.load as loadA`), multi-line `UseMulti` with comments (`use m1.{\n // comment\n load as chosen,\n}`),
        # and multi-line string containing `use m1.load as example` (must NOT be modified!)
        ml_dir = root / "multiline_alias_proj"
        ml_dir.mkdir(parents=True)
        m1_path = ml_dir / "m1.sdr"
        u1_path = ml_dir / "u1.sdr"
        u2_path = ml_dir / "u2.sdr"
        m1_src = "pub def load(): Int = 7\n"
        u1_src = (
            "use m1.load as loadA\n"
            "def f(): Int = {\n"
            "    let doc = \"example:\\nuse m1.load as example\\n\";\n"
            "    let _ = doc;\n"
            "    loadA()\n"
            "}\n"
        )
        u2_src = (
            "use m1.{\n"
            "    // comment before imported symbol\n"
            "    load as chosen,\n"
            "}\n"
            "def g(): Int = chosen()\n"
        )
        m1_path.write_text(m1_src, encoding="utf-8")
        u1_path.write_text(u1_src, encoding="utf-8")
        u2_path.write_text(u2_src, encoding="utf-8")
        m1_uri = path_to_uri(m1_path)
        u1_uri = path_to_uri(u1_path)
        u2_uri = path_to_uri(u2_path)
        client.notifications.clear()
        for u, t in ((m1_uri, m1_src), (u1_uri, u1_src), (u2_uri, u2_src)):
            client.notify("textDocument/didOpen", {
                "textDocument": {"uri": u, "languageId": "sidra", "version": 1, "text": t},
            })
            assert client.wait_diag_for(u) == []
        ren_ml = client.request("textDocument/rename", {
            "textDocument": {"uri": m1_uri},
            "position": {"line": 0, "character": 8},
            "newName": "loadV2",
        })
        ch_ml = ren_ml["result"]["changes"]
        new_m1 = apply_edits(m1_src, ch_ml[m1_uri])
        new_u1 = apply_edits(u1_src, ch_ml[u1_uri])
        new_u2 = apply_edits(u2_src, ch_ml[u2_uri])
        assert new_m1 == "pub def loadV2(): Int = 7\n", f"unexpected m1: {new_m1!r}"
        assert new_u1 == (
            "use m1.loadV2 as loadA\n"
            "def f(): Int = {\n"
            "    let doc = \"example:\\nuse m1.load as example\\n\";\n"
            "    let _ = doc;\n"
            "    loadA()\n"
            "}\n"
        ), f"unexpected u1 (string literal must NOT be modified!): {new_u1!r}"
        assert new_u2 == (
            "use m1.{\n"
            "    // comment before imported symbol\n"
            "    loadV2 as chosen,\n"
            "}\n"
            "def g(): Int = chosen()\n"
        ), f"unexpected u2: {new_u2!r}"
        client.notifications.clear()
        for u, t in ((m1_uri, new_m1), (u1_uri, new_u1), (u2_uri, new_u2)):
            client.notify("textDocument/didChange", {"textDocument": {"uri": u, "version": 2}, "contentChanges": [{"text": t}]})
            assert client.wait_diag_for(u) == []

        # 11h-7: Module lexical scope & glob (`use m.*`) conflict checks:
        # (a) Unaliased `use m2.load` + `def fetchA` in same module -> rejected (-32602)
        # (b) Explicit alias `use m2.load as loadA` + `def fetchA` in same module -> allowed!
        ms_dir = root / "modsub_conflict_proj"
        ms_dir.mkdir(parents=True)
        m2_path = ms_dir / "m2.sdr"
        ms_user_path = ms_dir / "ms_user.sdr"
        m2_src = "pub def load(): Int = 7\n"
        ms_conflict_src = (
            "use m2.load\n"
            "def fetchA(): Int = 93\n"
            "pub def run(): Int = load() + fetchA()\n"
        )
        m2_path.write_text(m2_src, encoding="utf-8")
        ms_user_path.write_text(ms_conflict_src, encoding="utf-8")
        m2_uri = path_to_uri(m2_path)
        ms_user_uri = path_to_uri(ms_user_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": m2_uri, "languageId": "sidra", "version": 1, "text": m2_src}})
        assert client.wait_diag_for(m2_uri) == []
        client.notify("textDocument/didOpen", {"textDocument": {"uri": ms_user_uri, "languageId": "sidra", "version": 1, "text": ms_conflict_src}})
        assert client.wait_diag_for(ms_user_uri) == []

        # (a) Same module conflict -> must reject with -32602
        ren_ms_bad = client.request("textDocument/rename", {
            "textDocument": {"uri": m2_uri},
            "position": {"line": 0, "character": 8},
            "newName": "fetchA",
        })
        assert "error" in ren_ms_bad and ren_ms_bad["error"]["code"] == -32602, f"expected -32602 on unaliased conflict: {ren_ms_bad}"

        # (c) Explicit alias `use m2.load as loadA` + `def fetchA` in same module -> allowed!
        ms_alias_src = (
            "use m2.load as loadA\n"
            "def fetchA(): Int = 93\n"
            "pub def run(): Int = loadA() + fetchA()\n"
        )
        client.notifications.clear()
        client.notify("textDocument/didChange", {"textDocument": {"uri": ms_user_uri, "version": 3}, "contentChanges": [{"text": ms_alias_src}]})
        assert client.wait_diag_for(ms_user_uri) == []
        ren_ms_al = client.request("textDocument/rename", {
            "textDocument": {"uri": m2_uri},
            "position": {"line": 0, "character": 8},
            "newName": "fetchA",
        })
        assert "result" in ren_ms_al and ms_user_uri in ren_ms_al["result"]["changes"], f"expected aliased rename allowed: {ren_ms_al}"
        new_ms_al = apply_edits(ms_alias_src, ren_ms_al["result"]["changes"][ms_user_uri])
        assert "use m2.fetchA as loadA" in new_ms_al and "loadA() + fetchA()" in new_ms_al, f"unexpected aliased rename: {new_ms_al!r}"

        # (d) `use m2.*` (`UseGlob`) + `def fetchA` in same scope -> rejected (-32602)
        extra_path = ms_dir / "extra.sdr"
        extra_src = "pub def fetchA(): Int = 93\n"
        extra_path.write_text(extra_src, encoding="utf-8")
        ms_open_target_src = (
            "use m2.*\n"
            "def fetchA(): Int = 93\n"
            "pub def run(): Int = load() + fetchA()\n"
        )
        client.notifications.clear()
        client.notify("textDocument/didChange", {"textDocument": {"uri": ms_user_uri, "version": 4}, "contentChanges": [{"text": ms_open_target_src}]})
        assert client.wait_diag_for(ms_user_uri) == []
        ren_open_tgt = client.request("textDocument/rename", {
            "textDocument": {"uri": m2_uri},
            "position": {"line": 0, "character": 8},
            "newName": "fetchA",
        })
        assert "error" in ren_open_tgt and ren_open_tgt["error"]["code"] == -32602, f"expected -32602 on use m2.* conflict: {ren_open_tgt}"

        # (e) `use m2.load` + `use extra.*` (exporting `fetchA`) in same scope -> rejected (-32602)
        ms_open_extra_src = (
            "use m2.load\n"
            "use extra.*\n"
            "pub def run(): Int = load() + fetchA()\n"
        )
        client.notifications.clear()
        client.notify("textDocument/didChange", {"textDocument": {"uri": ms_user_uri, "version": 5}, "contentChanges": [{"text": ms_open_extra_src}]})
        assert client.wait_diag_for(ms_user_uri) == []
        ren_open_ext = client.request("textDocument/rename", {
            "textDocument": {"uri": m2_uri},
            "position": {"line": 0, "character": 8},
            "newName": "fetchA",
        })
        assert "error" in ren_open_ext and ren_open_ext["error"]["code"] == -32602, f"expected -32602 on use extra.* conflict: {ren_open_ext}"

        # (f) Re-exported conflict via `bridge_ext.sdr` (`pub use extra.fetchA`): `use m2.load; use bridge_ext.*` -> rejected (-32602)
        bridge_ext_path = ms_dir / "bridge_ext.sdr"
        bridge_ext_path.write_text("pub use extra.fetchA\n", encoding="utf-8")
        ms_reexp_ext_src = (
            "use m2.load\n"
            "use bridge_ext.*\n"
            "pub def run(): Int = load() + fetchA()\n"
        )
        client.notifications.clear()
        client.notify("textDocument/didChange", {"textDocument": {"uri": ms_user_uri, "version": 6}, "contentChanges": [{"text": ms_reexp_ext_src}]})
        assert client.wait_diag_for(ms_user_uri) == []
        ren_reexp_ext = client.request("textDocument/rename", {
            "textDocument": {"uri": m2_uri},
            "position": {"line": 0, "character": 8},
            "newName": "fetchA",
        })
        assert "error" in ren_reexp_ext and ren_reexp_ext["error"]["code"] == -32602, f"expected -32602 on re-exported use bridge_ext.* conflict: {ren_reexp_ext}"

        # (g) Re-exported target via `bridge_tgt.sdr` (`pub use m2.load`): `use bridge_tgt.*; def fetchA() = 93` -> rejected (-32602)
        bridge_tgt_path = ms_dir / "bridge_tgt.sdr"
        bridge_tgt_path.write_text("pub use m2.load\n", encoding="utf-8")
        ms_reexp_tgt_src = (
            "use bridge_tgt.*\n"
            "def fetchA(): Int = 93\n"
            "pub def run(): Int = load() + fetchA()\n"
        )
        client.notifications.clear()
        client.notify("textDocument/didChange", {"textDocument": {"uri": ms_user_uri, "version": 7}, "contentChanges": [{"text": ms_reexp_tgt_src}]})
        assert client.wait_diag_for(ms_user_uri) == []
        ren_reexp_tgt = client.request("textDocument/rename", {
            "textDocument": {"uri": m2_uri},
            "position": {"line": 0, "character": 8},
            "newName": "fetchA",
        })
        assert "error" in ren_reexp_tgt and ren_reexp_tgt["error"]["code"] == -32602, f"expected -32602 on re-exported use bridge_tgt.* conflict: {ren_reexp_tgt}"

        # Helper list to run all post-LSP `sidra run --dev --no-cache` / `sidra check` checks in parallel at the end
        run_env = os.environ.copy()
        if "SIDRA_RUNTIME" in run_env and run_env["SIDRA_RUNTIME"]:
            run_env["SIDRA_RUNTIME"] = os.path.abspath(run_env["SIDRA_RUNTIME"])
        abs_sidra_bin = os.path.abspath(sidra_bin)
        pending_checks: list[tuple[list[str], str, str | None, str]] = []

        def queue_run_check(run_dir: Path, main_file: str, expected_stdout: str, fail_msg: str) -> None:
            pending_checks.append((
                [abs_sidra_bin, "run", "--dev", "--no-cache", str(run_dir / main_file)],
                str(run_dir),
                expected_stdout,
                fail_msg,
            ))

        def queue_static_check(chk_dir: Path, main_file: str, fail_msg: str) -> None:
            pending_checks.append((
                [abs_sidra_bin, "check", str(chk_dir / main_file)],
                str(chk_dir),
                None,
                fail_msg,
            ))

        # (h) Unaliased re-export propagation: `bridge_tgt.sdr` (`pub use m2.load`) + `use bridge_tgt.load` -> rename to `freshName` updates m2, bridge_tgt, AND `use bridge_tgt.load`, compiles & runs -> `7`
        bridge_tgt_uri = path_to_uri(bridge_tgt_path)
        ms_use_reexp_src = (
            "use std.str.intToStr\n"
            "use bridge_tgt.load\n"
            "def main(): Void = printLn(intToStr(load()))\n"
        )
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": bridge_tgt_uri, "languageId": "sidra", "version": 1, "text": "pub use m2.load\n"}})
        assert client.wait_diag_for(bridge_tgt_uri) == []
        client.notify("textDocument/didChange", {"textDocument": {"uri": ms_user_uri, "version": 8}, "contentChanges": [{"text": ms_use_reexp_src}]})
        assert client.wait_diag_for(ms_user_uri) == []
        ren_prop = client.request("textDocument/rename", {
            "textDocument": {"uri": m2_uri},
            "position": {"line": 0, "character": 8},
            "newName": "freshName",
        })
        assert "result" in ren_prop, f"expected unaliased re-export rename to succeed: {ren_prop}"
        ch_prop = ren_prop["result"]["changes"]
        new_m2_prop = apply_edits(m2_src, ch_prop[m2_uri])
        new_bt_prop = apply_edits("pub use m2.load\n", ch_prop[bridge_tgt_uri])
        new_usr_prop = apply_edits(ms_use_reexp_src, ch_prop[ms_user_uri])
        assert new_bt_prop == "pub use m2.freshName\n", f"unexpected bridge_tgt: {new_bt_prop!r}"
        assert new_usr_prop == "use std.str.intToStr\nuse bridge_tgt.freshName\ndef main(): Void = printLn(intToStr(freshName()))\n", f"expected `use bridge_tgt.load` updated too, got: {new_usr_prop!r}"
        run_h_dir = root / "run_reexp_prop"
        run_h_dir.mkdir(parents=True)
        (run_h_dir / "m2.sdr").write_text(new_m2_prop, encoding="utf-8")
        (run_h_dir / "bridge_tgt.sdr").write_text(new_bt_prop, encoding="utf-8")
        (run_h_dir / "user.sdr").write_text(new_usr_prop, encoding="utf-8")
        queue_run_check(run_h_dir, "user.sdr", "7", "renamed unaliased re-export failed to run")

        # (i) Aliased re-export stops propagation: `bridge_api.sdr` (`pub use m2.load as api`) + `use bridge_api.api; def fetchA() = 93` -> rename `m2.load` -> `fetchA` SUCCEEDS without false conflict, compiles & runs -> `100`
        bridge_api_path = ms_dir / "bridge_api.sdr"
        bridge_api_src = "pub use m2.load as api\n"
        bridge_api_path.write_text(bridge_api_src, encoding="utf-8")
        bridge_api_uri = path_to_uri(bridge_api_path)
        ms_use_api_src = (
            "use std.str.intToStr\n"
            "use bridge_api.api\n"
            "def fetchA(): Int = 93\n"
            "def main(): Void = printLn(intToStr(api() + fetchA()))\n"
        )
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": bridge_api_uri, "languageId": "sidra", "version": 1, "text": bridge_api_src}})
        assert client.wait_diag_for(bridge_api_uri) == []
        client.notifications.clear()
        client.notify("textDocument/didChange", {"textDocument": {"uri": ms_user_uri, "version": 9}, "contentChanges": [{"text": ms_use_api_src}]})
        assert client.wait_diag_for(ms_user_uri) == []
        client.notify("textDocument/didClose", {"textDocument": {"uri": bridge_tgt_uri}})
        _ = client.wait_diag_for(bridge_tgt_uri)
        bridge_tgt_path.unlink()
        ren_api = client.request("textDocument/rename", {
            "textDocument": {"uri": m2_uri},
            "position": {"line": 0, "character": 8},
            "newName": "fetchA",
        })
        assert "result" in ren_api, f"expected aliased re-export rename to succeed without false conflict: {ren_api}"
        ch_api = ren_api["result"]["changes"]
        assert ms_user_uri not in ch_api, f"downstream `use bridge_api.api` must not be modified: {ch_api}"
        new_m2_api = apply_edits(m2_src, ch_api[m2_uri])
        new_bapi = apply_edits(bridge_api_src, ch_api[bridge_api_uri])
        assert new_m2_api == "pub def fetchA(): Int = 7\n" and new_bapi == "pub use m2.fetchA as api\n", f"unexpected edits: {new_m2_api!r}, {new_bapi!r}"
        client.notifications.clear()
        client.notify("textDocument/didChange", {"textDocument": {"uri": m2_uri, "version": 2}, "contentChanges": [{"text": new_m2_api}]})
        assert client.wait_diag_for(m2_uri) == []
        client.notify("textDocument/didChange", {"textDocument": {"uri": bridge_api_uri, "version": 2}, "contentChanges": [{"text": new_bapi}]})
        assert client.wait_diag_for(bridge_api_uri) == []
        assert client.wait_diag_for(ms_user_uri) == []
        run_i_dir = root / "run_reexp_api"
        run_i_dir.mkdir(parents=True)
        (run_i_dir / "m2.sdr").write_text(new_m2_api, encoding="utf-8")
        (run_i_dir / "bridge_api.sdr").write_text(new_bapi, encoding="utf-8")
        (run_i_dir / "user.sdr").write_text(ms_use_api_src, encoding="utf-8")
        queue_run_check(run_i_dir, "user.sdr", "100", "renamed aliased re-export failed to run")

        # (j) Same-spelling explicit alias stops propagation: `bridge_same.sdr` (`pub use m2.load as load`) + `use bridge_same.load`
        same_dir = root / "same_alias_proj"
        same_dir.mkdir(parents=True)
        sa_m2_path = same_dir / "m2.sdr"
        sa_br_path = same_dir / "bridge_same.sdr"
        sa_usr_path = same_dir / "user.sdr"
        sa_m2_src = "pub def load(): Int = 7\n"
        sa_br_src = "pub use m2.load as load\n"
        sa_usr_src = (
            "use std.str.intToStr\n"
            "use bridge_same.load\n"
            "def main(): Void = printLn(intToStr(load()))\n"
        )
        sa_m2_path.write_text(sa_m2_src, encoding="utf-8")
        sa_br_path.write_text(sa_br_src, encoding="utf-8")
        sa_usr_path.write_text(sa_usr_src, encoding="utf-8")
        sa_m2_uri = path_to_uri(sa_m2_path)
        sa_br_uri = path_to_uri(sa_br_path)
        sa_usr_uri = path_to_uri(sa_usr_path)
        client.notifications.clear()
        for u, t in ((sa_m2_uri, sa_m2_src), (sa_br_uri, sa_br_src), (sa_usr_uri, sa_usr_src)):
            client.notify("textDocument/didOpen", {"textDocument": {"uri": u, "languageId": "sidra", "version": 1, "text": t}})
            assert client.wait_diag_for(u) == []
        ren_same = client.request("textDocument/rename", {
            "textDocument": {"uri": sa_m2_uri},
            "position": {"line": 0, "character": 8},
            "newName": "freshName",
        })
        assert "result" in ren_same, f"expected same-spelling alias rename to succeed: {ren_same}"
        ch_same = ren_same["result"]["changes"]
        assert sa_usr_uri not in ch_same, f"downstream `use bridge_same.load` / `load()` must NOT be edited when bridge pins `as load`: {ch_same}"
        new_sa_m2 = apply_edits(sa_m2_src, ch_same[sa_m2_uri])
        new_sa_br = apply_edits(sa_br_src, ch_same[sa_br_uri])
        assert new_sa_m2 == "pub def freshName(): Int = 7\n" and new_sa_br == "pub use m2.freshName as load\n", f"unexpected same-alias edits: {new_sa_m2!r}, {new_sa_br!r}"
        run_j_dir = root / "run_same_alias"
        run_j_dir.mkdir(parents=True)
        (run_j_dir / "m2.sdr").write_text(new_sa_m2, encoding="utf-8")
        (run_j_dir / "bridge_same.sdr").write_text(new_sa_br, encoding="utf-8")
        (run_j_dir / "user.sdr").write_text(sa_usr_src, encoding="utf-8")
        queue_run_check(run_j_dir, "user.sdr", "7", "renamed same-spelling alias failed to run")

        # (k) Two-hop explicit alias round-trip (`load -> api -> load`): `hop1` (`pub use m2.load as api`), `hop2` (`pub use hop1.api as load`), `user` (`use hop2.load`)
        hop_dir = root / "two_hop_alias_proj"
        hop_dir.mkdir(parents=True)
        h_m2_path = hop_dir / "m2.sdr"
        h_1_path = hop_dir / "hop1.sdr"
        h_2_path = hop_dir / "hop2.sdr"
        h_usr_path = hop_dir / "user.sdr"
        h_m2_src = "pub def load(): Int = 7\n"
        h_1_src = "pub use m2.load as api\n"
        h_2_src = "pub use hop1.api as load\n"
        h_usr_src = (
            "use std.str.intToStr\n"
            "use hop2.load\n"
            "def main(): Void = printLn(intToStr(load()))\n"
        )
        h_m2_path.write_text(h_m2_src, encoding="utf-8")
        h_1_path.write_text(h_1_src, encoding="utf-8")
        h_2_path.write_text(h_2_src, encoding="utf-8")
        h_usr_path.write_text(h_usr_src, encoding="utf-8")
        h_m2_uri = path_to_uri(h_m2_path)
        h_1_uri = path_to_uri(h_1_path)
        h_2_uri = path_to_uri(h_2_path)
        h_usr_uri = path_to_uri(h_usr_path)
        client.notifications.clear()
        for u, t in ((h_m2_uri, h_m2_src), (h_1_uri, h_1_src), (h_2_uri, h_2_src), (h_usr_uri, h_usr_src)):
            client.notify("textDocument/didOpen", {"textDocument": {"uri": u, "languageId": "sidra", "version": 1, "text": t}})
            assert client.wait_diag_for(u) == []
        ren_hop = client.request("textDocument/rename", {
            "textDocument": {"uri": h_m2_uri},
            "position": {"line": 0, "character": 8},
            "newName": "freshName",
        })
        assert "result" in ren_hop, f"expected two-hop alias rename to succeed: {ren_hop}"
        ch_hop = ren_hop["result"]["changes"]
        assert h_2_uri not in ch_hop and h_usr_uri not in ch_hop, f"hop2/user must NOT be edited across explicit alias chain: {ch_hop}"
        new_h_m2 = apply_edits(h_m2_src, ch_hop[h_m2_uri])
        new_h_1 = apply_edits(h_1_src, ch_hop[h_1_uri])
        assert new_h_m2 == "pub def freshName(): Int = 7\n" and new_h_1 == "pub use m2.freshName as api\n", f"unexpected two-hop edits: {new_h_m2!r}, {new_h_1!r}"
        run_k_dir = root / "run_two_hop_alias"
        run_k_dir.mkdir(parents=True)
        (run_k_dir / "m2.sdr").write_text(new_h_m2, encoding="utf-8")
        (run_k_dir / "hop1.sdr").write_text(new_h_1, encoding="utf-8")
        (run_k_dir / "hop2.sdr").write_text(h_2_src, encoding="utf-8")
        (run_k_dir / "user.sdr").write_text(h_usr_src, encoding="utf-8")
        queue_run_check(run_k_dir, "user.sdr", "7", "renamed two-hop alias failed to run")

        # (l) Qualified access with whitespace / comments between `.` and ident: `m2. load()`, `m2./*source*/load()`, `m2./*load*/load()`
        qws_dir = root / "qual_ws_proj"
        qws_dir.mkdir(parents=True)
        q_m2_path = qws_dir / "m2.sdr"
        q_usr_path = qws_dir / "user.sdr"
        q_m2_src = "pub def load(): Int = 7\n"
        q_usr_src = (
            "use std.str.intToStr\n"
            "use m2\n"
            "def main(): Void = printLn(intToStr(m2. load() + m2./*source*/load() + m2./*load*/load()))\n"
        )
        q_m2_path.write_text(q_m2_src, encoding="utf-8")
        q_usr_path.write_text(q_usr_src, encoding="utf-8")
        q_m2_uri = path_to_uri(q_m2_path)
        q_usr_uri = path_to_uri(q_usr_path)
        client.notifications.clear()
        for u, t in ((q_m2_uri, q_m2_src), (q_usr_uri, q_usr_src)):
            client.notify("textDocument/didOpen", {"textDocument": {"uri": u, "languageId": "sidra", "version": 1, "text": t}})
            assert client.wait_diag_for(u) == []
        ren_qws = client.request("textDocument/rename", {
            "textDocument": {"uri": q_m2_uri},
            "position": {"line": 0, "character": 8},
            "newName": "freshName",
        })
        assert "result" in ren_qws, f"expected qualified whitespace/comment rename to succeed: {ren_qws}"
        ch_qws = ren_qws["result"]["changes"]
        new_q_m2 = apply_edits(q_m2_src, ch_qws[q_m2_uri])
        new_q_usr = apply_edits(q_usr_src, ch_qws[q_usr_uri])
        assert "m2. freshName()" in new_q_usr and "m2./*source*/freshName()" in new_q_usr and "m2./*load*/freshName()" in new_q_usr, f"unexpected qualified rename: {new_q_usr!r}"
        run_l_dir = root / "run_qual_ws"
        run_l_dir.mkdir(parents=True)
        (run_l_dir / "m2.sdr").write_text(new_q_m2, encoding="utf-8")
        (run_l_dir / "user.sdr").write_text(new_q_usr, encoding="utf-8")
        queue_run_check(run_l_dir, "user.sdr", "21", "renamed qualified ws/comment calls failed to run")

        # (m) Qualified type annotation `use a` + `def valOf(x: a.Marker): Int = x.val` -> rename `a.Marker` -> `NewMarker` rewrites `a.Marker` and runs -> `7`
        qt_dir = root / "qual_type_proj"
        qt_dir.mkdir(parents=True)
        qt_a_path = qt_dir / "a.sdr"
        qt_u_path = qt_dir / "user.sdr"
        qt_a_src = (
            "pub data Marker { ValMarker { val: Int } }\n"
            "pub def mk(): Marker = ValMarker { val: 7 }\n"
        )
        qt_u_src = (
            "use std.str.intToStr\n"
            "use a\n"
            "def valOf(x: a.Marker): Int = x.val\n"
            "def main(): Void = printLn(intToStr(valOf(a.mk())))\n"
        )
        qt_a_path.write_text(qt_a_src, encoding="utf-8")
        qt_u_path.write_text(qt_u_src, encoding="utf-8")
        qt_a_uri = path_to_uri(qt_a_path)
        qt_u_uri = path_to_uri(qt_u_path)
        client.notifications.clear()
        for u, t in ((qt_a_uri, qt_a_src), (qt_u_uri, qt_u_src)):
            client.notify("textDocument/didOpen", {"textDocument": {"uri": u, "languageId": "sidra", "version": 1, "text": t}})
            assert client.wait_diag_for(u) == []
        ren_qt = client.request("textDocument/rename", {
            "textDocument": {"uri": qt_a_uri},
            "position": {"line": 0, "character": 9},
            "newName": "NewMarker",
        })
        assert "result" in ren_qt, f"expected qualified type rename to succeed: {ren_qt}"
        ch_qt = ren_qt["result"]["changes"]
        new_qt_a = apply_edits(qt_a_src, ch_qt[qt_a_uri])
        new_qt_u = apply_edits(qt_u_src, ch_qt[qt_u_uri])
        assert "def valOf(x: a.NewMarker): Int = x.val" in new_qt_u, f"expected `a.Marker` rewritten to `a.NewMarker`, got: {new_qt_u!r}"
        run_m_dir = root / "run_qual_type"
        run_m_dir.mkdir(parents=True)
        (run_m_dir / "a.sdr").write_text(new_qt_a, encoding="utf-8")
        (run_m_dir / "user.sdr").write_text(new_qt_u, encoding="utf-8")
        queue_run_check(run_m_dir, "user.sdr", "7", "renamed qualified type annotation failed to run")

        # (n) Qualified type paths with line comment + newline (`a.// source\nMarker`) and block comment containing target text (`a./* a.Marker */Marker`)
        qtc_dir = root / "qual_type_comment_proj"
        qtc_dir.mkdir(parents=True)
        qtc_a_path = qtc_dir / "a.sdr"
        qtc_u_path = qtc_dir / "user.sdr"
        qtc_a_src = (
            "pub data Marker { ValMarker { val: Int } }\n"
            "pub def mk(): Marker = ValMarker { val: 7 }\n"
        )
        qtc_u_src = (
            "use std.str.intToStr\n"
            "use a\n"
            "def valOf1(x: a.// source\n"
            "Marker): Int = x.val\n"
            "def valOf2(x: a./* a.Marker */Marker): Int = x.val\n"
            "def main(): Void = printLn(intToStr(valOf1(a.mk()) + valOf2(a.mk())))\n"
        )
        qtc_a_path.write_text(qtc_a_src, encoding="utf-8")
        qtc_u_path.write_text(qtc_u_src, encoding="utf-8")
        qtc_a_uri = path_to_uri(qtc_a_path)
        qtc_u_uri = path_to_uri(qtc_u_path)
        client.notifications.clear()
        for u, t in ((qtc_a_uri, qtc_a_src), (qtc_u_uri, qtc_u_src)):
            client.notify("textDocument/didOpen", {"textDocument": {"uri": u, "languageId": "sidra", "version": 1, "text": t}})
            assert client.wait_diag_for(u) == []
        ren_qtc = client.request("textDocument/rename", {
            "textDocument": {"uri": qtc_a_uri},
            "position": {"line": 0, "character": 9},
            "newName": "NewMarker",
        })
        assert "result" in ren_qtc, f"expected commented qualified type rename to succeed: {ren_qtc}"
        ch_qtc = ren_qtc["result"]["changes"]
        new_qtc_a = apply_edits(qtc_a_src, ch_qtc[qtc_a_uri])
        new_qtc_u = apply_edits(qtc_u_src, ch_qtc[qtc_u_uri])
        assert "a.// source\nNewMarker" in new_qtc_u and "a./* a.Marker */NewMarker" in new_qtc_u, f"unexpected commented qualified type rename: {new_qtc_u!r}"
        run_n_dir = root / "run_qual_type_comment"
        run_n_dir.mkdir(parents=True)
        (run_n_dir / "a.sdr").write_text(new_qtc_a, encoding="utf-8")
        (run_n_dir / "user.sdr").write_text(new_qtc_u, encoding="utf-8")
        queue_run_check(run_n_dir, "user.sdr", "14", "renamed commented qualified type failed to run")

        # (o) Module and function share the same name: `use load` + `load.load()` -> rename `load.load` -> `freshName` updates ONLY second `load` and runs -> `7`
        samemod_dir = root / "same_mod_fn_proj"
        samemod_dir.mkdir(parents=True)
        sm_m_path = samemod_dir / "load.sdr"
        sm_u_path = samemod_dir / "user.sdr"
        sm_m_src = "pub def load(): Int = 7\n"
        sm_u_src = (
            "use std.str.intToStr\n"
            "use load\n"
            "def main(): Void = printLn(intToStr(load.load()))\n"
        )
        sm_m_path.write_text(sm_m_src, encoding="utf-8")
        sm_u_path.write_text(sm_u_src, encoding="utf-8")
        sm_m_uri = path_to_uri(sm_m_path)
        sm_u_uri = path_to_uri(sm_u_path)
        client.notifications.clear()
        for u, t in ((sm_m_uri, sm_m_src), (sm_u_uri, sm_u_src)):
            client.notify("textDocument/didOpen", {"textDocument": {"uri": u, "languageId": "sidra", "version": 1, "text": t}})
            assert client.wait_diag_for(u) == []
        ren_sm = client.request("textDocument/rename", {
            "textDocument": {"uri": sm_m_uri},
            "position": {"line": 0, "character": 8},
            "newName": "freshName",
        })
        assert "result" in ren_sm, f"expected same-name module/fn rename to succeed: {ren_sm}"
        ch_sm = ren_sm["result"]["changes"]
        new_sm_m = apply_edits(sm_m_src, ch_sm[sm_m_uri])
        new_sm_u = apply_edits(sm_u_src, ch_sm[sm_u_uri])
        assert new_sm_m == "pub def freshName(): Int = 7\n" and "load.freshName()" in new_sm_u and "use load\n" in new_sm_u, f"unexpected load.load() rename: {new_sm_m!r}, {new_sm_u!r}"
        run_o_dir = root / "run_same_mod_fn"
        run_o_dir.mkdir(parents=True)
        (run_o_dir / "load.sdr").write_text(new_sm_m, encoding="utf-8")
        (run_o_dir / "user.sdr").write_text(new_sm_u, encoding="utf-8")
        queue_run_check(run_o_dir, "user.sdr", "7", "renamed load.load() failed to run")

        # (p) Value parameter name shares spelling with type name: `pub def number(Marker: Int): Int = Marker + 1` (untouched) & `pub def idMarker(Marker: Marker): Marker = Marker` (only type positions renamed)
        pt_dir = root / "param_vs_type_proj"
        pt_dir.mkdir(parents=True)
        pt_path = pt_dir / "main.sdr"
        pt_src = (
            "use std.str.intToStr\n"
            "pub data Marker { ValMarker { val: Int } }\n"
            "pub def number(Marker: Int): Int = Marker + 1\n"
            "pub def idMarker(Marker: Marker): Marker = Marker\n"
            "def main(): Void = printLn(intToStr(number(6) + idMarker(ValMarker { val: 10 }).val))\n"
        )
        pt_path.write_text(pt_src, encoding="utf-8")
        pt_uri = path_to_uri(pt_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": pt_uri, "languageId": "sidra", "version": 1, "text": pt_src}})
        assert client.wait_diag_for(pt_uri) == []
        ren_pt = client.request("textDocument/rename", {
            "textDocument": {"uri": pt_uri},
            "position": {"line": 1, "character": 9},
            "newName": "NewMarker",
        })
        assert "result" in ren_pt, f"expected param-vs-type rename to succeed: {ren_pt}"
        new_pt = apply_edits(pt_src, ren_pt["result"]["changes"][pt_uri])
        assert "pub data NewMarker { ValMarker { val: Int } }" in new_pt, f"expected data renamed: {new_pt!r}"
        assert "pub def number(Marker: Int): Int = Marker + 1" in new_pt, f"value parameter `Marker` in number() must NOT be renamed: {new_pt!r}"
        assert "pub def idMarker(Marker: NewMarker): NewMarker = Marker" in new_pt, f"only type annotations in idMarker() should be renamed: {new_pt!r}"
        run_p_dir = root / "run_param_vs_type"
        run_p_dir.mkdir(parents=True)
        (run_p_dir / "main.sdr").write_text(new_pt, encoding="utf-8")
        queue_run_check(run_p_dir, "main.sdr", "17", "renamed param-vs-type program failed to run")

        # (q) Field rename in struct match pattern with comment & same-named binder: `Point { /* x */ x: x } -> x` -> `Point { /* x */ coord: x } -> x`, compiles & runs -> `7`
        fp_dir = root / "field_pat_proj"
        fp_dir.mkdir(parents=True)
        fp_path = fp_dir / "main.sdr"
        fp_src = (
            "use std.str.intToStr\n"
            "data Point { Point { x: Int, y: Int } }\n"
            "def getX(p: Point): Int = match p {\n"
            "    Point { /* x */ x: x } -> x,\n"
            "}\n"
            "def main(): Void = printLn(intToStr(getX(Point { x: 7, y: 2 })))\n"
        )
        fp_path.write_text(fp_src, encoding="utf-8")
        fp_uri = path_to_uri(fp_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": fp_uri, "languageId": "sidra", "version": 1, "text": fp_src}})
        assert client.wait_diag_for(fp_uri) == []
        ren_fp = client.request("textDocument/rename", {
            "textDocument": {"uri": fp_uri},
            "position": {"line": 1, "character": 21},
            "newName": "coord",
        })
        assert "result" in ren_fp, f"expected field pattern rename to succeed: {ren_fp}"
        new_fp = apply_edits(fp_src, ren_fp["result"]["changes"][fp_uri])
        assert "Point { /* x */ coord: x } -> x," in new_fp, f"comment and local binder `x` must be preserved verbatim, got: {new_fp!r}"
        assert "Point { coord: 7, y: 2 }" in new_fp, f"struct init field must be renamed: {new_fp!r}"
        run_q_dir = root / "run_field_pat"
        run_q_dir.mkdir(parents=True)
        (run_q_dir / "main.sdr").write_text(new_fp, encoding="utf-8")
        queue_run_check(run_q_dir, "main.sdr", "7", "renamed field pattern program failed to run")

        # (r) Shorthand struct pattern field rename: `Point { x } -> x` expands to `Point { coord: x } -> x`, compiles & runs -> `7`
        sh_dir = root / "field_shorthand_proj"
        sh_dir.mkdir(parents=True)
        sh_path = sh_dir / "main.sdr"
        sh_src = (
            "use std.str.intToStr\n"
            "data Point { Point { x: Int, y: Int } }\n"
            "def getX(p: Point): Int = match p {\n"
            "    Point { x } -> x,\n"
            "}\n"
            "def main(): Void = printLn(intToStr(getX(Point { x: 7, y: 2 })))\n"
        )
        sh_path.write_text(sh_src, encoding="utf-8")
        sh_uri = path_to_uri(sh_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": sh_uri, "languageId": "sidra", "version": 1, "text": sh_src}})
        assert client.wait_diag_for(sh_uri) == []
        ren_sh = client.request("textDocument/rename", {
            "textDocument": {"uri": sh_uri},
            "position": {"line": 1, "character": 21},
            "newName": "coord",
        })
        assert "result" in ren_sh, f"expected shorthand field pattern rename to succeed: {ren_sh}"
        new_sh = apply_edits(sh_src, ren_sh["result"]["changes"][sh_uri])
        assert "Point { coord: x } -> x," in new_sh, f"shorthand `Point {{ x }}` must expand to `Point {{ coord: x }}`, got: {new_sh!r}"
        run_r_dir = root / "run_field_shorthand"
        run_r_dir.mkdir(parents=True)
        (run_r_dir / "main.sdr").write_text(new_sh, encoding="utf-8")
        queue_run_check(run_r_dir, "main.sdr", "7", "renamed shorthand field pattern failed to run")

        # (s) Nested struct pattern with same-named field on a different type: `Both { p: Point { x: left }, q: Other { x: right } }` -> renames ONLY `Point.x`, leaves `Other.x` untouched, runs -> `10`
        nf_dir = root / "nested_field_pat_proj"
        nf_dir.mkdir(parents=True)
        nf_path = nf_dir / "main.sdr"
        nf_src = (
            "use std.str.intToStr\n"
            "data Point { Point { x: Int } }\n"
            "data Other { Other { x: Int } }\n"
            "data Both { Both { p: Point, q: Other } }\n"
            "def total(b: Both): Int = match b {\n"
            "    Both { p: Point { x: left }, q: Other { x: right } } -> left + right,\n"
            "}\n"
            "def main(): Void = printLn(intToStr(total(Both { p: Point { x: 7 }, q: Other { x: 3 } })))\n"
        )
        nf_path.write_text(nf_src, encoding="utf-8")
        nf_uri = path_to_uri(nf_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": nf_uri, "languageId": "sidra", "version": 1, "text": nf_src}})
        assert client.wait_diag_for(nf_uri) == []
        ren_nf = client.request("textDocument/rename", {
            "textDocument": {"uri": nf_uri},
            "position": {"line": 1, "character": 21},
            "newName": "coord",
        })
        assert "result" in ren_nf, f"expected nested struct pattern rename to succeed: {ren_nf}"
        new_nf = apply_edits(nf_src, ren_nf["result"]["changes"][nf_uri])
        assert "Both { p: Point { coord: left }, q: Other { x: right } } -> left + right," in new_nf, f"only Point.x should be renamed, Other.x untouched: {new_nf!r}"
        assert "Both { p: Point { coord: 7 }, q: Other { x: 3 } }" in new_nf, f"only Point init field should be renamed: {new_nf!r}"
        run_s_dir = root / "run_nested_field_pat"
        run_s_dir.mkdir(parents=True)
        (run_s_dir / "main.sdr").write_text(new_nf, encoding="utf-8")
        queue_run_check(run_s_dir, "main.sdr", "10", "renamed nested field pattern failed to run")

        # (t) Parenthesized pattern `(Point { x }) -> x`, unit tuple `((), Point { x }) -> x`, and `let Point { x } = p; x` destructuring
        adv_dir = root / "adv_field_pat_proj"
        adv_dir.mkdir(parents=True)
        adv_path = adv_dir / "main.sdr"
        adv_src = (
            "use std.str.intToStr\n"
            "data Point { Point { x: Int } }\n"
            "def fParen(p: Point): Int = match p {\n"
            "    (Point { x }) -> x,\n"
            "}\n"
            "def fUnitTup(p: Point): Int = match ((), p) {\n"
            "    ((), Point { x }) -> x,\n"
            "}\n"
            "def fLet(p: Point): Int = {\n"
            "    let Point { x } = p;\n"
            "    x\n"
            "}\n"
            "def main(): Void = {\n"
            "    let p = Point { x: 7 };\n"
            "    printLn(intToStr(fParen(p) + fUnitTup(p) + fLet(p)))\n"
            "}\n"
        )
        adv_path.write_text(adv_src, encoding="utf-8")
        adv_uri = path_to_uri(adv_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": adv_uri, "languageId": "sidra", "version": 1, "text": adv_src}})
        assert client.wait_diag_for(adv_uri) == []
        ren_adv = client.request("textDocument/rename", {
            "textDocument": {"uri": adv_uri},
            "position": {"line": 1, "character": 21},
            "newName": "coord",
        })
        assert "result" in ren_adv, f"expected parenthesized/unit-tuple/let field rename to succeed: {ren_adv}"
        new_adv = apply_edits(adv_src, ren_adv["result"]["changes"][adv_uri])
        assert "(Point { coord: x }) -> x," in new_adv, f"parenthesized pattern mismatch: {new_adv!r}"
        assert "((), Point { coord: x }) -> x," in new_adv, f"unit tuple pattern mismatch: {new_adv!r}"
        assert "let Point { coord: x } = p;" in new_adv, f"let destructuring mismatch: {new_adv!r}"
        run_t_dir = root / "run_adv_field_pat"
        run_t_dir.mkdir(parents=True)
        (run_t_dir / "main.sdr").write_text(new_adv, encoding="utf-8")
        queue_run_check(run_t_dir, "main.sdr", "21", "renamed paren/unit-tuple/let field patterns failed to run")

        # (u) Cursor-initiated rename inside patterns:
        #   (u1) cursor on `Other { x: right }` field label -> renames `Other.x`, leaves `Point.x` untouched, runs -> `10`
        #   (u2) cursor on `Point { x: x } -> x` LEFT of `:` -> renames `Point.x` field (NOT local `x`), runs -> `7`
        #   (u3) cursor on `Point { x: x } -> x` RIGHT of `:` -> renames local binder `x` (NOT field `Point.x`), runs -> `7`
        u1_line = "    Both { p: Point { x: left }, q: Other { x: right } } -> left + right,"
        other_x_col = u1_line.index("Other { x:") + len("Other { ")
        ren_u1 = client.request("textDocument/rename", {
            "textDocument": {"uri": nf_uri},
            "position": {"line": 5, "character": other_x_col},
            "newName": "otherCoord",
        })
        assert "result" in ren_u1, f"expected cursor-on-Other.x rename to succeed: {ren_u1}"
        new_u1 = apply_edits(nf_src, ren_u1["result"]["changes"][nf_uri])
        assert "data Point { Point { x: Int } }" in new_u1 and "data Other { Other { otherCoord: Int } }" in new_u1, f"expected ONLY Other.x renamed: {new_u1!r}"
        assert "Both { p: Point { x: left }, q: Other { otherCoord: right } } -> left + right," in new_u1, f"unexpected u1 pattern: {new_u1!r}"
        run_u1_dir = root / "run_cursor_other_x"
        run_u1_dir.mkdir(parents=True)
        (run_u1_dir / "main.sdr").write_text(new_u1, encoding="utf-8")
        queue_run_check(run_u1_dir, "main.sdr", "10", "u1 failed")

        u23_dir = root / "cursor_pat_x_x_proj"
        u23_dir.mkdir(parents=True)
        u23_path = u23_dir / "main.sdr"
        u23_src = (
            "use std.str.intToStr\n"
            "data Point { Point { x: Int } }\n"
            "def getX(p: Point): Int = match p {\n"
            "    Point { x: x } -> x,\n"
            "}\n"
            "def main(): Void = printLn(intToStr(getX(Point { x: 7 })))\n"
        )
        u23_path.write_text(u23_src, encoding="utf-8")
        u23_uri = path_to_uri(u23_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": u23_uri, "languageId": "sidra", "version": 1, "text": u23_src}})
        assert client.wait_diag_for(u23_uri) == []
        pat_line = "    Point { x: x } -> x,"
        left_x_col = pat_line.index("x: x")
        right_x_col = pat_line.index(": x") + 2
        # (u2) cursor on field label `x` (left of `:`)
        ren_u2 = client.request("textDocument/rename", {
            "textDocument": {"uri": u23_uri},
            "position": {"line": 3, "character": left_x_col},
            "newName": "coord",
        })
        assert "result" in ren_u2, f"expected cursor-on-field-label rename to succeed: {ren_u2}"
        new_u2 = apply_edits(u23_src, ren_u2["result"]["changes"][u23_uri])
        assert "data Point { Point { coord: Int } }" in new_u2 and "Point { coord: x } -> x," in new_u2 and "Point { coord: 7 }" in new_u2, f"unexpected u2 edits: {new_u2!r}"
        run_u2_dir = root / "run_cursor_left_x"
        run_u2_dir.mkdir(parents=True)
        (run_u2_dir / "main.sdr").write_text(new_u2, encoding="utf-8")
        queue_run_check(run_u2_dir, "main.sdr", "7", "u2 failed")
        # (u3) cursor on local binder `x` (right of `:`)
        ren_u3 = client.request("textDocument/rename", {
            "textDocument": {"uri": u23_uri},
            "position": {"line": 3, "character": right_x_col},
            "newName": "valX",
        })
        assert "result" in ren_u3, f"expected cursor-on-local-binder rename to succeed: {ren_u3}"
        new_u3 = apply_edits(u23_src, ren_u3["result"]["changes"][u23_uri])
        assert "data Point { Point { x: Int } }" in new_u3 and "Point { x: valX } -> valX," in new_u3 and "Point { x: 7 }" in new_u3, f"unexpected u3 edits: {new_u3!r}"
        run_u3_dir = root / "run_cursor_right_x"
        run_u3_dir.mkdir(parents=True)
        (run_u3_dir / "main.sdr").write_text(new_u3, encoding="utf-8")
        queue_run_check(run_u3_dir, "main.sdr", "7", "u3 failed")

        # (v) Local rename initiated from arm body on shorthand struct pattern (`Point { x } -> x` & `let Point { x } = p; x`): expands to `Point { x: fresh } -> fresh` preserving field `x`, compiles & runs -> `14`
        v_dir = root / "local_shorthand_rename_proj"
        v_dir.mkdir(parents=True)
        v_path = v_dir / "main.sdr"
        v_src = (
            "use std.str.intToStr\n"
            "data Point { Point { x: Int } }\n"
            "def fMatch(p: Point): Int = match p {\n"
            "    Point { x } -> x,\n"
            "}\n"
            "def fLet(p: Point): Int = {\n"
            "    let Point { x } = p;\n"
            "    x\n"
            "}\n"
            "def main(): Void = printLn(intToStr(fMatch(Point { x: 7 }) + fLet(Point { x: 7 })))\n"
        )
        v_path.write_text(v_src, encoding="utf-8")
        v_uri = path_to_uri(v_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": v_uri, "languageId": "sidra", "version": 1, "text": v_src}})
        assert client.wait_diag_for(v_uri) == []
        # Rename local `x` from `-> x` body in fMatch
        ren_v1 = client.request("textDocument/rename", {
            "textDocument": {"uri": v_uri},
            "position": {"line": 3, "character": "    Point { x } -> x,".index("-> x") + 3},
            "newName": "fresh",
        })
        assert "result" in ren_v1, f"expected body-initiated shorthand local rename to succeed: {ren_v1}"
        new_v1 = apply_edits(v_src, ren_v1["result"]["changes"][v_uri])
        assert "Point { x: fresh } -> fresh," in new_v1 and "data Point { Point { x: Int } }" in new_v1, f"unexpected v1 edits: {new_v1!r}"
        # Also rename local `x` from `let Point { x } = p; x` body
        ren_v2 = client.request("textDocument/rename", {
            "textDocument": {"uri": v_uri},
            "position": {"line": 7, "character": 4},
            "newName": "freshLet",
        })
        assert "result" in ren_v2, f"expected let-shorthand local rename to succeed: {ren_v2}"
        new_v2 = apply_edits(v_src, ren_v2["result"]["changes"][v_uri])
        assert "let Point { x: freshLet } = p;\n    freshLet\n" in new_v2 and "data Point { Point { x: Int } }" in new_v2, f"unexpected v2 edits: {new_v2!r}"
        run_v1_dir = root / "run_local_shorthand_match"
        run_v1_dir.mkdir(parents=True)
        (run_v1_dir / "main.sdr").write_text(new_v1, encoding="utf-8")
        queue_run_check(run_v1_dir, "main.sdr", "14", "v1 failed")
        run_v2_dir = root / "run_local_shorthand_let"
        run_v2_dir.mkdir(parents=True)
        (run_v2_dir / "main.sdr").write_text(new_v2, encoding="utf-8")
        queue_run_check(run_v2_dir, "main.sdr", "14", "v2 failed")

        # (w) Tuple pattern with preceding struct field of same name: `(Point { x: left }, x) -> left + x` -> rename local `x` from body edits ONLY tuple `PatVar("x")`, NOT `Point`'s `x:`, compiles & runs -> `10`
        w_dir = root / "tuple_patvar_span_proj"
        w_dir.mkdir(parents=True)
        w_path = w_dir / "main.sdr"
        w_src = (
            "use std.str.intToStr\n"
            "data Point { Point { x: Int } }\n"
            "def addIt(p: Point, v: Int): Int = match (p, v) {\n"
            "    (Point { x: left }, x) -> left + x,\n"
            "}\n"
            "def main(): Void = printLn(intToStr(addIt(Point { x: 7 }, 3)))\n"
        )
        w_path.write_text(w_src, encoding="utf-8")
        w_uri = path_to_uri(w_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": w_uri, "languageId": "sidra", "version": 1, "text": w_src}})
        assert client.wait_diag_for(w_uri) == []
        w_line = "    (Point { x: left }, x) -> left + x,"
        ren_w = client.request("textDocument/rename", {
            "textDocument": {"uri": w_uri},
            "position": {"line": 3, "character": w_line.index("left + x") + 7},
            "newName": "fresh",
        })
        assert "result" in ren_w, f"expected tuple PatVar rename to succeed: {ren_w}"
        new_w = apply_edits(w_src, ren_w["result"]["changes"][w_uri])
        assert "(Point { x: left }, fresh) -> left + fresh," in new_w, f"Point.x label must NOT be renamed when renaming tuple PatVar `x`: {new_w!r}"
        run_w_dir = root / "run_tuple_patvar"
        run_w_dir.mkdir(parents=True)
        (run_w_dir / "main.sdr").write_text(new_w, encoding="utf-8")
        queue_run_check(run_w_dir, "main.sdr", "10", "w failed")

        # (x) Irrefutable parameter pattern destructuring: hover, definition, inlayHint (no `$pat$`), and rename
        x_dir = root / "param_pat_lsp"
        x_dir.mkdir(parents=True)
        x_path = x_dir / "main.sdr"
        x_src = (
            "use std.str.intToStr\n"
            "data Path a (a)\n"
            "data Point { x: Int, y: Int }\n"
            "def combine(Path(uid): Path Int, Point { x, y }: Point, scale: Int): Int =\n"
            "    (uid + x + y) * scale\n"
            "def main(): Void = printLn(intToStr(combine(Path(10), Point { x: 2, y: 3 }, 4)))\n"
        )
        x_path.write_text(x_src, encoding="utf-8")
        x_uri = path_to_uri(x_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": x_uri, "languageId": "sidra", "version": 1, "text": x_src}})
        assert client.wait_diag_for(x_uri) == []
        # Hover on `uid` in body resolves its binding
        hov_uid = client.request("textDocument/hover", {
            "textDocument": {"uri": x_uri},
            "position": {"line": 4, "character": 6},
        })
        assert hov_uid.get("result") is not None, f"expected hover on pattern-bound param `uid`: {hov_uid}"
        # Go-to-definition from `scale` in body jumps to `scale` in param list (after pattern params!)
        def_scale = client.request("textDocument/definition", {
            "textDocument": {"uri": x_uri},
            "position": {"line": 4, "character": 21},
        })
        def_res = def_scale.get("result")
        def_loc = def_res[0] if isinstance(def_res, list) else def_res
        assert def_loc and def_loc["range"]["start"]["line"] == 3, f"expected definition on param after pattern params: {def_scale}"
        # Inlay hints on call `combine(Path(10), Point { x: 2, y: 3 }, 4)` must NOT leak `$pat$`
        ih_x = client.request("textDocument/inlayHint", {
            "textDocument": {"uri": x_uri},
            "range": {"start": {"line": 0, "character": 0}, "end": {"line": 6, "character": 0}},
        })
        ih_labels = [h.get("label", "") for h in (ih_x.get("result") or [])]
        assert not any("$pat$" in str(lbl) for lbl in ih_labels), f"inlay hints leaked synthetic $pat$ name: {ih_labels}"
        assert any(str(lbl) == "scale:" for lbl in ih_labels), f"expected inlay hint for plain param `scale:` after pattern params: {ih_labels}"
        # Rename `uid` inside `Path(uid)` updates both pattern and body
        ren_uid = client.request("textDocument/rename", {
            "textDocument": {"uri": x_uri},
            "position": {"line": 4, "character": 6},
            "newName": "userId",
        })
        assert "result" in ren_uid, f"expected rename on pattern param `uid` to succeed: {ren_uid}"
        new_x = apply_edits(x_src, ren_uid["result"]["changes"][x_uri])
        assert "Path(userId): Path Int" in new_x and "(userId + x + y) * scale" in new_x, f"unexpected pattern param rename result: {new_x!r}"

        # (y) Constructor references & rename inside direct and nested parameter patterns (P2 #6)
        y_dir = root / "param_pat_ctor_lsp"
        y_dir.mkdir(parents=True)
        y_path = y_dir / "main.sdr"
        y_src = (
            "use std.str.intToStr\n"
            "data Box { Wrap(Int) }\n"
            "data Outer { Out(Box) }\n"
            "def score(Wrap(v): Box): Int = v\n"
            "def deepScore(Out(Wrap(v)): Outer): Int = v * 2\n"
            "def main(): Void = printLn(intToStr(score(Wrap(10)) + deepScore(Out(Wrap(5)))))\n"
        )
        y_path.write_text(y_src, encoding="utf-8")
        y_uri = path_to_uri(y_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": y_uri, "languageId": "sidra", "version": 1, "text": y_src}})
        assert client.wait_diag_for(y_uri) == []
        wrap_col = "data Box { Wrap(Int) }".index("Wrap")
        refs_wrap = client.request("textDocument/references", {
            "textDocument": {"uri": y_uri},
            "position": {"line": 1, "character": wrap_col},
            "context": {"includeDeclaration": True},
        })
        ref_lines = sorted(r["range"]["start"]["line"] for r in (refs_wrap.get("result") or []))
        assert 3 in ref_lines and 4 in ref_lines, f"expected Wrap references in direct (line 3) and nested (line 4) param patterns, got lines {ref_lines}: {refs_wrap}"
        ren_wrap = client.request("textDocument/rename", {
            "textDocument": {"uri": y_uri},
            "position": {"line": 1, "character": wrap_col},
            "newName": "Pack",
        })
        assert "result" in ren_wrap, f"expected Wrap constructor rename to succeed: {ren_wrap}"
        new_y = apply_edits(y_src, ren_wrap["result"]["changes"][y_uri])
        assert "data Box { Pack(Int) }" in new_y, f"missing renamed decl: {new_y!r}"
        assert "def score(Pack(v): Box): Int = v" in new_y, f"missing renamed direct param pattern ctor: {new_y!r}"
        assert "def deepScore(Out(Pack(v)): Outer): Int = v * 2" in new_y, f"missing renamed nested param pattern ctor: {new_y!r}"
        assert "score(Pack(10)) + deepScore(Out(Pack(5)))" in new_y, f"missing renamed call-site ctors: {new_y!r}"
        run_y_dir = root / "run_param_pat_ctor_rename"
        run_y_dir.mkdir(parents=True)
        (run_y_dir / "main.sdr").write_text(new_y, encoding="utf-8")
        queue_run_check(run_y_dir, "main.sdr", "20", "renamed param-pat ctor failed to run")

        # (z) Shadowed `ensures x -> x >= 0` binder with destructured `Box(x): Box`: definition + rename + `sidra check` (Round 2 P2 #5)
        z_dir = root / "ensures_shadow_lsp"
        z_dir.mkdir(parents=True)
        z_path = z_dir / "main.sdr"
        z_src = (
            "data Box (Int)\n"
            "def value(Box(x): Box): Int\n"
            "    ensures x -> x >= 0\n"
            "= 0\n"
            "def main(): Void = { let _ = value(Box(7)); () }\n"
        )
        z_path.write_text(z_src, encoding="utf-8")
        z_uri = path_to_uri(z_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": z_uri, "languageId": "sidra", "version": 1, "text": z_src}})
        assert client.wait_diag_for(z_uri) == []
        ens_line = "    ensures x -> x >= 0"
        lhs_x_col = ens_line.index("x ->")
        rhs_x_col = ens_line.index("x >= 0")
        def_ens = client.request("textDocument/definition", {
            "textDocument": {"uri": z_uri},
            "position": {"line": 2, "character": rhs_x_col},
        })
        def_ens_res = def_ens.get("result")
        def_ens_loc = def_ens_res[0] if isinstance(def_ens_res, list) else def_ens_res
        assert def_ens_loc and def_ens_loc["range"]["start"]["line"] == 2 and def_ens_loc["range"]["start"]["character"] == lhs_x_col, (
            f"expected definition on ensures RHS `x` to jump to LHS binder at col {lhs_x_col}, got: {def_ens}"
        )
        ren_ens = client.request("textDocument/rename", {
            "textDocument": {"uri": z_uri},
            "position": {"line": 2, "character": rhs_x_col},
            "newName": "out",
        })
        assert "result" in ren_ens, f"expected rename on ensures RHS `x` to succeed: {ren_ens}"
        new_z = apply_edits(z_src, ren_ens["result"]["changes"][z_uri])
        assert "def value(Box(x): Box): Int" in new_z, f"parameter `Box(x)` should stay untouched: {new_z!r}"
        assert "    ensures out -> out >= 0" in new_z, f"both sides of `ensures x -> x >= 0` must rename to `out`: {new_z!r}"
        chk_z_dir = root / "check_ensures_shadow_rename"
        chk_z_dir.mkdir(parents=True)
        (chk_z_dir / "main.sdr").write_text(new_z, encoding="utf-8")
        queue_static_check(chk_z_dir, "main.sdr", "renamed shadowed ensures file failed `sidra check`")

        # Second chained definition + rename after updating document (`ensures out -> out >= 0` -> `finalOut`, Round 3 P2 #3)
        client.notifications.clear()
        client.notify("textDocument/didChange", {
            "textDocument": {"uri": z_uri, "version": 2},
            "contentChanges": [{"text": new_z}],
        })
        assert client.wait_diag_for(z_uri) == []
        ens_line2 = "    ensures out -> out >= 0"
        lhs_out_col = ens_line2.index("out ->")
        rhs_out_col = ens_line2.index("out >= 0")
        def_ens2 = client.request("textDocument/definition", {
            "textDocument": {"uri": z_uri},
            "position": {"line": 2, "character": rhs_out_col},
        })
        def_ens2_res = def_ens2.get("result")
        def_ens2_loc = def_ens2_res[0] if isinstance(def_ens2_res, list) else def_ens2_res
        assert def_ens2_loc and def_ens2_loc["range"]["start"]["line"] == 2 and def_ens2_loc["range"]["start"]["character"] == lhs_out_col, (
            f"expected 2nd definition on non-shadowed ensures RHS `out` to jump to LHS binder at col {lhs_out_col}, got: {def_ens2}"
        )
        ren_ens2 = client.request("textDocument/rename", {
            "textDocument": {"uri": z_uri},
            "position": {"line": 2, "character": rhs_out_col},
            "newName": "finalOut",
        })
        assert "result" in ren_ens2, f"expected 2nd chained rename on `out` to succeed: {ren_ens2}"
        new_z2 = apply_edits(new_z, ren_ens2["result"]["changes"][z_uri])
        assert "def value(Box(x): Box): Int" in new_z2, f"parameter `Box(x)` should stay untouched on 2nd rename: {new_z2!r}"
        assert "    ensures finalOut -> finalOut >= 0" in new_z2, f"2nd rename must update both sides of `ensures out -> out >= 0`: {new_z2!r}"
        chk_z2_dir = root / "check_ensures_shadow_rename_2"
        chk_z2_dir.mkdir(parents=True)
        (chk_z2_dir / "main.sdr").write_text(new_z2, encoding="utf-8")
        queue_static_check(chk_z2_dir, "main.sdr", "2nd renamed ensures file failed `sidra check`")

        # (aa) LSP hover on `(KnownLabel l) => ...` must render `(KnownLabel l)` without leaking `$builtin.` (Round 5 P2 #2)
        aa_dir = root / "knownlabel_hover_lsp"
        aa_dir.mkdir(parents=True)
        aa_path = aa_dir / "main.sdr"
        aa_src = (
            "use std.generic.{Field, fieldName}\n"
            "pub def (KnownLabel l) => labelOf(f: Field l Int): String = fieldName(f)\n"
            "def main(): Void = ()\n"
        )
        aa_path.write_text(aa_src, encoding="utf-8")
        aa_uri = path_to_uri(aa_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": aa_uri, "languageId": "sidra", "version": 1, "text": aa_src}})
        assert client.wait_diag_for(aa_uri) == []
        hov_kl = client.request("textDocument/hover", {
            "textDocument": {"uri": aa_uri},
            "position": {"line": 1, "character": aa_src.splitlines()[1].index("labelOf")},
        })
        hov_kl_text = str(((hov_kl.get("result") or {}).get("contents") or ""))
        assert "(KnownLabel l)" in hov_kl_text and "$builtin." not in hov_kl_text, (
            f"expected hover with `(KnownLabel l)` and no `$builtin.` leak, got: {hov_kl}"
        )

        # (aa2) LSP hover on arrow capability constraints (`->[Pod]`, `->[Send, Pod]`, `(Pod c) => ... ->[c]`)
        #       must preserve capability annotations on both declarations and call sites (PR #229 P2-1).
        aa2_dir = root / "arrow_cap_hover_lsp"
        aa2_dir.mkdir(parents=True)
        aa2_path = aa2_dir / "main.sdr"
        aa2_src = (
            "pub auto concept Pod a {}\n"
            "pub def run(f: Int ->[Pod] Int): Int = f(1)\n"
            "pub def runBoth(f: Int ->[Send, Pod] Int): Int = f(1)\n"
            "pub def (Pod c) => runPoly(f: Int ->[c] Int): Int = f(1)\n"
            "def main(): Void = { let _ = run(x -> x); let _ = runBoth(x -> x); let _ = runPoly(x -> x); () }\n"
        )
        aa2_path.write_text(aa2_src, encoding="utf-8")
        aa2_uri = path_to_uri(aa2_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": aa2_uri, "languageId": "sidra", "version": 1, "text": aa2_src}})
        assert client.wait_diag_for(aa2_uri) == []
        aa2_lines = aa2_src.splitlines()
        hov_run_decl = client.request("textDocument/hover", {
            "textDocument": {"uri": aa2_uri},
            "position": {"line": 1, "character": aa2_lines[1].index("run")},
        })
        hov_run_decl_text = str(((hov_run_decl.get("result") or {}).get("contents") or ""))
        assert "->[Pod]" in hov_run_decl_text, f"expected `->[Pod]` on decl hover, got: {hov_run_decl}"
        hov_run_call = client.request("textDocument/hover", {
            "textDocument": {"uri": aa2_uri},
            "position": {"line": 4, "character": aa2_lines[4].index("run(")},
        })
        hov_run_call_text = str(((hov_run_call.get("result") or {}).get("contents") or ""))
        assert "->[Pod]" in hov_run_call_text, f"expected `->[Pod]` on call hover, got: {hov_run_call}"
        hov_both_decl = client.request("textDocument/hover", {
            "textDocument": {"uri": aa2_uri},
            "position": {"line": 2, "character": aa2_lines[2].index("runBoth")},
        })
        hov_both_text = str(((hov_both_decl.get("result") or {}).get("contents") or ""))
        assert "->[" in hov_both_text and "Send" in hov_both_text and "Pod" in hov_both_text, (
            f"expected `->[Send, Pod]` on runBoth hover, got: {hov_both_decl}"
        )
        hov_poly_decl = client.request("textDocument/hover", {
            "textDocument": {"uri": aa2_uri},
            "position": {"line": 3, "character": aa2_lines[3].index("runPoly")},
        })
        hov_poly_text = str(((hov_poly_decl.get("result") or {}).get("contents") or ""))
        assert "(Pod c) =>" in hov_poly_text and "->[c]" in hov_poly_text, (
            f"expected `(Pod c) => ... ->[c]` on runPoly hover, got: {hov_poly_decl}"
        )

        # (aa3) LSP hover on return arrows (`ret(): Int ->[Send] Int`), nested higher-order param arrows
        #       (`gn(f: (Int ->[Pod] Int) -> Int)`), and aliased arrow caps (PR #229 R2 P2-1).
        aa3_dir = root / "nested_arrow_cap_hover_lsp"
        aa3_dir.mkdir(parents=True)
        aa3_path = aa3_dir / "main.sdr"
        aa3_src = (
            "pub auto concept Pod a {}\n"
            "pub type SendFn = Int ->[Send] Int\n"
            "pub def ret(): Int ->[Send] Int = x -> x\n"
            "pub def retAlias(): SendFn = x -> x\n"
            "pub def gn(f: (Int ->[Pod] Int) -> Int): Int = f(x -> x)\n"
            "def main(): Void = { let _ = ret()(1); let _ = retAlias()(1); let _ = gn(f -> f(1)); () }\n"
        )
        aa3_path.write_text(aa3_src, encoding="utf-8")
        aa3_uri = path_to_uri(aa3_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": aa3_uri, "languageId": "sidra", "version": 1, "text": aa3_src}})
        assert client.wait_diag_for(aa3_uri) == []
        aa3_lines = aa3_src.splitlines()
        for label, line_idx, needle_tok, expect_substr in [
            ("ret decl", 2, "ret", "->[Send]"),
            ("ret call", 5, "ret(", "->[Send]"),
            ("retAlias decl", 3, "retAlias", "->[Send]"),
            ("gn decl", 4, "gn", "->[Pod]"),
            ("gn call", 5, "gn(", "->[Pod]"),
        ]:
            hov = client.request("textDocument/hover", {
                "textDocument": {"uri": aa3_uri},
                "position": {"line": line_idx, "character": aa3_lines[line_idx].index(needle_tok)},
            })
            hov_text = str(((hov.get("result") or {}).get("contents") or ""))
            assert expect_substr in hov_text, f"expected `{expect_substr}` on {label} hover, got: {hov}"

        # (aa4) LSP hover preserves `->[Send]` through 17+ type alias layers and nested parameterized aliases
        #       (PR #229 R3 P2-1).
        aa4_dir = root / "deep_alias_arrow_cap_hover_lsp"
        aa4_dir.mkdir(parents=True)
        aa4_path = aa4_dir / "main.sdr"
        aa4_alias_lines = [f"pub type A{i} = A{i + 1}" for i in range(16)]
        aa4_alias_lines.append("pub type A16 = Int ->[Send] Int")
        aa4_alias_lines.append("pub type Id a = a")
        aa4_alias_lines.append("pub def mk(): A0 = x -> x")
        aa4_alias_lines.append("pub def mkId(): Id (Id (Int ->[Send] Int)) = x -> x")
        aa4_alias_lines.append("def main(): Void = { let _ = mk()(1); let _ = mkId()(1); () }")
        aa4_src = "\n".join(aa4_alias_lines) + "\n"
        aa4_path.write_text(aa4_src, encoding="utf-8")
        aa4_uri = path_to_uri(aa4_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": aa4_uri, "languageId": "sidra", "version": 1, "text": aa4_src}})
        assert client.wait_diag_for(aa4_uri) == []
        aa4_lines = aa4_src.splitlines()
        mk_line = len(aa4_lines) - 3
        mkid_line = len(aa4_lines) - 2
        main_line = len(aa4_lines) - 1
        for label, line_idx, needle_tok, expect_substr in [
            ("mk decl (17-alias chain)", mk_line, "mk", "->[Send]"),
            ("mk call (17-alias chain)", main_line, "mk(", "->[Send]"),
            ("mkId decl (nested Id (Id ...))", mkid_line, "mkId", "->[Send]"),
            ("mkId call (nested Id (Id ...))", main_line, "mkId(", "->[Send]"),
        ]:
            hov = client.request("textDocument/hover", {
                "textDocument": {"uri": aa4_uri},
                "position": {"line": line_idx, "character": aa4_lines[line_idx].index(needle_tok)},
            })
            hov_text = str(((hov.get("result") or {}).get("contents") or ""))
            assert expect_substr in hov_text, f"expected `{expect_substr}` on {label} hover, got: {hov}"

        # (aa5) LSP hover formats sealed opaque closure capabilities (`$Cap:Pod+Send`) as readable
        #       `->[Pod, Send]` and hides internal `$Cap:*` mode args on ModeAdts (PR #229 R5 P2-1).
        aa5_dir = root / "sealed_cap_hover_lsp"
        aa5_dir.mkdir(parents=True)
        aa5_path = aa5_dir / "main.sdr"
        aa5_src = (
            "pub auto concept Pod a {}\n"
            "pub data Box { val: Cell (() ->[Send] Int) }\n"
            "pub def dual: Cell (() ->[Send, Pod] Int) = cell (() -> 1)\n"
            "pub def projected = dual\n"
            "pub def box: Box = Box { val: cell (() -> 1) }\n"
            "pub def boxInferred = Box { val: cell (() -> 1) }\n"
            "def main(): Void = {\n"
            "    let p = projected;\n"
            "    let b = box;\n"
            "    let bi = boxInferred;\n"
            "    let _ = (@p)();\n"
            "    let _ = (@(b.val))();\n"
            "    let _ = (@(bi.val))();\n"
            "    ()\n"
            "}\n"
        )
        aa5_path.write_text(aa5_src, encoding="utf-8")
        aa5_uri = path_to_uri(aa5_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": aa5_uri, "languageId": "sidra", "version": 1, "text": aa5_src}})
        assert client.wait_diag_for(aa5_uri) == []
        aa5_lines = aa5_src.splitlines()
        for label, line_idx, needle_tok, expect_substr in [
            ("dual decl", 2, "dual", "->[Send, Pod]"),
            ("projected decl", 3, "projected", "->[Pod, Send]"),
            ("projected ref", 7, "projected", "->[Pod, Send]"),
            ("box decl", 4, "box", "box: Box"),
            ("box ref", 8, "box", "box: Box"),
            ("boxInferred decl", 5, "boxInferred", "boxInferred: Box"),
            ("boxInferred ref", 9, "boxInferred", "boxInferred: Box"),
        ]:
            hov = client.request("textDocument/hover", {
                "textDocument": {"uri": aa5_uri},
                "position": {"line": line_idx, "character": aa5_lines[line_idx].index(needle_tok)},
            })
            hov_text = str(((hov.get("result") or {}).get("contents") or ""))
            assert "$Cap" not in hov_text and "$PureCap" not in hov_text, (
                f"internal capability marker leaked on {label} hover: {hov_text}"
            )
            assert expect_substr in hov_text, f"expected `{expect_substr}` on {label} hover, got: {hov}"

        # (ab) Ordinary identifiers `open` and `mod` must be renameable (no longer reserved keywords)
        ab_dir = root / "open_mod_ident_lsp"
        ab_dir.mkdir(parents=True)
        ab_path = ab_dir / "main.sdr"
        ab_src = (
            "def open(mod: Int): Int = mod\n"
            "def main(): Void = { let _ = open(1); () }\n"
        )
        ab_path.write_text(ab_src, encoding="utf-8")
        ab_uri = path_to_uri(ab_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": ab_uri, "languageId": "sidra", "version": 1, "text": ab_src}})
        assert client.wait_diag_for(ab_uri) == []
        prep_open = client.request("textDocument/prepareRename", {
            "textDocument": {"uri": ab_uri},
            "position": {"line": 0, "character": 4},
        })
        assert prep_open.get("result") is not None, f"expected prepareRename on `open` to succeed, got: {prep_open}"
        prep_mod = client.request("textDocument/prepareRename", {
            "textDocument": {"uri": ab_uri},
            "position": {"line": 0, "character": 9},
        })
        assert prep_mod.get("result") is not None, f"expected prepareRename on `mod` to succeed, got: {prep_mod}"

        # (ac) Deprecated prelude symbol emits LSP Warning (severity == 2) diagnostics on successful check
        ac_dir = root / "dep_warn_lsp"
        ac_dir.mkdir(parents=True)
        ac_path = ac_dir / "main.sdr"
        ac_src = (
            "def main(): Void = { let _ = cellNew(1); () }\n"
        )
        ac_path.write_text(ac_src, encoding="utf-8")
        ac_uri = path_to_uri(ac_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": ac_uri, "languageId": "sidra", "version": 1, "text": ac_src}})
        ac_diags = client.wait_diag_for(ac_uri)
        assert len(ac_diags) == 1, f"expected 1 deprecation warning diagnostic, got: {ac_diags}"
        assert ac_diags[0].get("severity") == 2, f"expected severity 2 (Warning), got: {ac_diags[0]}"
        assert "deprecated" in ac_diags[0].get("message", ""), f"expected deprecation message, got: {ac_diags[0]}"

        # (ad) Ergonomics features: Record Update, `?` Auto From, `for ... in ...` + `break`/`continue` + contextual `in`
        ad_dir = root / "ergonomics_lsp"
        ad_dir.mkdir(parents=True)
        ad_path = ad_dir / "main.sdr"
        ad_src = (
            "/// Two-dimensional integer point.\n"
            "data Pt { px: Int, py: Int }\n"
            "data ErrA { EA }\n"
            "data ErrB { EB }\n"
            "instance From ErrA ErrB { def from(e: ErrA): ErrB = EB }\n"
            "def in(v: Int): Int = v + 1\n"
            "def mkErr(b: Bool): Result Int ErrA = if (b) Ok(5) else Err(EA)\n"
            "def run(pts: List Pt): Result Int ErrB = {\n"
            "    let acc = cell 0;\n"
            "    for Pt { px: x0, py: y0 } in pts {\n"
            "        let p2 = Pt { ..Pt { px: x0, py: y0 }, px: in(x0) };\n"
            "        if (p2.px == 2) continue;\n"
            "        let delta = mkErr(true)?;\n"
            "        if (y0 > 10) break;\n"
            "        acc <- @acc + p2.px + delta\n"
            "    };\n"
            "    Ok(@acc)\n"
            "}\n"
            "def main(): Void = ()\n"
        )
        ad_path.write_text(ad_src, encoding="utf-8")
        ad_uri = path_to_uri(ad_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": ad_uri, "languageId": "sidra", "version": 1, "text": ad_src}})
        assert client.wait_diag_for(ad_uri) == [], "expected zero diagnostics for valid ergonomics program"

        ad_lines = ad_src.splitlines()
        # Hover on `Pt` in `Pt { ..Pt ... }` (line 10)
        hov_rec_upd = client.request("textDocument/hover", {
            "textDocument": {"uri": ad_uri},
            "position": {"line": 10, "character": ad_lines[10].index("Pt { ..")},
        })
        assert "Two-dimensional integer point" in str(((hov_rec_upd.get("result") or {}).get("contents") or "")), (
            f"expected record update hover doc comment, got: {hov_rec_upd}"
        )

        # Go-to-definition from `Pt` in `for Pt { ... }` (line 9)
        def_for_pt = client.request("textDocument/definition", {
            "textDocument": {"uri": ad_uri},
            "position": {"line": 9, "character": ad_lines[9].index("Pt {")},
        })
        def_res = def_for_pt.get("result")
        def_loc = def_res[0] if isinstance(def_res, list) else def_res
        assert def_loc and def_loc["range"]["start"]["line"] == 1, f"expected def at line 1, got: {def_for_pt}"

        # References for `px` should include decl (line 1), `for Pt { px: ... }` (line 9), `Pt { .., px: ... }` (line 10), and `p2.px` (line 11 & 14)
        refs_px = client.request("textDocument/references", {
            "textDocument": {"uri": ad_uri},
            "position": {"line": 1, "character": ad_lines[1].index("px")},
            "context": {"includeDeclaration": True},
        })
        px_lines = sorted({loc["range"]["start"]["line"] for loc in (refs_px.get("result") or [])})
        assert 9 in px_lines and 10 in px_lines and 11 in px_lines, f"expected px refs across for pat & record update, got: {px_lines}"

        # Rename on `y0` (bound by `for Pt { ..., py: y0 }`) and contextual fn `in` (line 5 & line 10)
        ren_y0 = client.request("textDocument/rename", {
            "textDocument": {"uri": ad_uri},
            "position": {"line": 13, "character": ad_lines[13].index("y0")},
            "newName": "yVal",
        })
        y0_edits = (ren_y0.get("result") or {}).get("changes", {}).get(ad_uri, [])
        y0_lines = sorted({ed["range"]["start"]["line"] for ed in y0_edits})
        assert y0_lines == [9, 10, 13], f"expected rename edits on lines [9, 10, 13], got: {y0_edits}"

        ren_in = client.request("textDocument/rename", {
            "textDocument": {"uri": ad_uri},
            "position": {"line": 5, "character": ad_lines[5].index("in(")},
            "newName": "incOne",
        })
        in_edits = (ren_in.get("result") or {}).get("changes", {}).get(ad_uri, [])
        in_lines = sorted({ed["range"]["start"]["line"] for ed in in_edits})
        assert in_lines == [5, 10], f"expected contextual `in` rename only on fn & call [5, 10] (not `for .. in`), got: {in_edits}"

        # Negative LSP diagnostics for cross-lambda break & missing From
        ae_path = ad_dir / "bad.sdr"
        ae_src = (
            "def call(f: () -> Void): Void = f()\n"
            "def main(): Void = for x in [1, 2] { call(() -> break) }\n"
        )
        ae_path.write_text(ae_src, encoding="utf-8")
        ae_uri = path_to_uri(ae_path)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": ae_uri, "languageId": "sidra", "version": 1, "text": ae_src}})
        ae_diags = client.wait_diag_for(ae_uri)
        assert len(ae_diags) >= 1 and "break" in ae_diags[0].get("message", ""), f"expected cross-lambda break diagnostic, got: {ae_diags}"

        # Cross-module `for flag in [1] invariant (flag())`: invariant `flag()` must resolve to `helper.flag`, not loop var `flag`
        sc_dir = ad_dir / "for_scope"
        sc_dir.mkdir(exist_ok=True)
        sc_helper = sc_dir / "helper.sdr"
        sc_helper_src = "/// Cross-module helper predicate.\npub def flag(): Bool = true\n"
        sc_helper.write_text(sc_helper_src, encoding="utf-8")
        sc_main = sc_dir / "main.sdr"
        sc_main_src = (
            "use helper.flag\n"
            "def main(): Void = for flag in [1] invariant (flag()) { let _ = flag; () }\n"
        )
        sc_main.write_text(sc_main_src, encoding="utf-8")
        sc_main_uri = path_to_uri(sc_main)
        client.notifications.clear()
        client.notify("textDocument/didOpen", {"textDocument": {"uri": sc_main_uri, "languageId": "sidra", "version": 1, "text": sc_main_src}})
        assert client.wait_diag_for(sc_main_uri) == [], "expected zero diagnostics for cross-module for invariant"
        sc_line = sc_main_src.splitlines()[1]
        def_flag_inv = client.request("textDocument/definition", {
            "textDocument": {"uri": sc_main_uri},
            "position": {"line": 1, "character": sc_line.index("flag()")},
        })
        sc_def_res = def_flag_inv.get("result")
        sc_def_loc = sc_def_res[0] if isinstance(sc_def_res, list) else sc_def_res
        assert sc_def_loc and sc_def_loc["uri"] == path_to_uri(sc_helper), (
            f"expected invariant `flag()` to resolve to helper.sdr, got: {def_flag_inv}"
        )
        def_flag_body = client.request("textDocument/definition", {
            "textDocument": {"uri": sc_main_uri},
            "position": {"line": 1, "character": sc_line.index("_ = flag") + 4},
        })
        sc_body_res = def_flag_body.get("result")
        sc_body_loc = sc_body_res[0] if isinstance(sc_body_res, list) else sc_body_res
        assert sc_body_loc and sc_body_loc["uri"] == sc_main_uri, (
            f"expected body `flag` to resolve to local binder in main.sdr, got: {def_flag_body}"
        )

        # S1 P1 & P2 regression: LSP completion filters deprecated stdlib symbols across
        # qualified module exports, `use` paths, explicit/aliased/glob scope imports,
        # preserves user-defined shadows, and discovers nested stdlib submodules.
        s1_dir = ad_dir / "s1_comp"
        s1_dir.mkdir(exist_ok=True)
        s1_cases = [
            (
                "qualified.sdr",
                "use std.option.unwrapOr\ndef main(): Int = std.option.unwrapOr(Some(3), 0)\n",
                1,
                "std.option.unw",
                set(),
                {"unwrapOr", "andThenOption"},
            ),
            (
                "import_opt.sdr",
                "use std.option.unwrapOr\ndef main(): Int = unwrapOr(Some(3), 0)\n",
                0,
                "std.option.unw",
                set(),
                {"unwrapOr", "andThenOption"},
            ),
            (
                "local_import.sdr",
                "use std.option.unwrapOr\nuse std.option.{unwrapOr as myOptOr, mapOption}\nuse std.option.unwrapOr as myOptOr2\nuse std.option.*\ndef main(): Int = unwrapOr(Some(3), 0)\n",
                4,
                "unw",
                set(),
                {"unwrapOr", "andThenOption"},
            ),
            (
                "alias_import.sdr",
                "use std.option.{unwrapOr as myOptOr, mapOption as myMapOpt}\nuse std.option.unwrapOr as myOptOr2\ndef main(): Void = { let _ = myMapOpt(Some(1), x -> x); () }\n",
                2,
                "my",
                {"myMapOpt"},
                {"myOptOr", "myOptOr2"},
            ),
            (
                "mod_alias.sdr",
                "use std.option as opt\ndef main(): Void = { let _ = opt.mapOption(Some(1), x -> x); () }\n",
                1,
                "opt.",
                {"mapOption", "isSome", "isNone"},
                {"unwrapOr", "andThenOption"},
            ),
            (
                "control_all.sdr",
                "use std.control.map\ndef main(): Void = { let _ = std.control.map([1], x -> x); () }\n",
                1,
                "std.control.",
                {"map", "foldl", "filter", "forEach", "Mappable", "Foldable"},
                {"Functor", "Applicative", "Monad", "fmap", "pure", "ap", "tryFoldl", "tryForEach", "tryMap", "$op$gt_gt_eq", "$op$lt_dollar_gt", "$op$lt_star_gt", "$op$gt_gt"},
            ),
            (
                "shadow.sdr",
                "def unwrapOr(n: Int): Int = n\ndef main(): Int = unwrapOr(1)\n",
                1,
                "unw",
                {"unwrapOr"},
                set(),
            ),
        ]
        for fname, fsrc, fline, fkey, must_have, must_not_have in s1_cases:
            fp = s1_dir / fname
            fp.write_text(fsrc, encoding="utf-8")
            furi = path_to_uri(fp)
            client.notifications.clear()
            client.notify("textDocument/didOpen", {"textDocument": {"uri": furi, "languageId": "sidra", "version": 1, "text": fsrc}})
            _ = client.wait_diag_for(furi)
            fchar = fsrc.splitlines()[fline].index(fkey) + len(fkey)
            cres = client.request("textDocument/completion", {
                "textDocument": {"uri": furi},
                "position": {"line": fline, "character": fchar},
            })
            clabels = {it["label"] for it in cres["result"]["items"]}
            assert must_have.issubset(clabels), (
                f"[s1_comp:{fname}] missing expected completion labels {must_have - clabels} in {sorted(clabels)}"
            )
            leaked = must_not_have.intersection(clabels)
            assert not leaked, (
                f"[s1_comp:{fname}] leaked forbidden/deprecated completion labels {sorted(leaked)} in {sorted(clabels)}"
            )

        # 11b. textDocument/formatting (2-space + same-line `{`, clean [], syntax error null, empty [])
        fmt_uri = path_to_uri(root / "fmt_lsp.sdr")
        dirty_fmt_src = (
            "def add(x: Int,y: Int): Int =\n"
            "{\n"
            "    if (x>0)\n"
            "    {\n"
            "        x+y\n"
            "    }\n"
            "    else\n"
            "    {\n"
            "        y\n"
            "    }\n"
            "}\n"
        )
        expected_fmt_src = (
            "def add(x: Int, y: Int): Int = {\n"
            "  if (x > 0) {\n"
            "    x + y\n"
            "  }\n"
            "  else {\n"
            "    y\n"
            "  }\n"
            "}\n"
        )
        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": fmt_uri, "languageId": "sidra", "version": 1, "text": dirty_fmt_src},
        })
        fmt_res = client.request("textDocument/formatting", {
            "textDocument": {"uri": fmt_uri},
            "options": {"tabSize": 2, "insertSpaces": True},
        })
        edits = fmt_res["result"]
        assert isinstance(edits, list) and len(edits) == 1, f"expected single TextEdit, got: {fmt_res}"
        assert edits[0]["newText"] == expected_fmt_src, f"unexpected formatting output:\n{edits[0]['newText']!r}"
        assert edits[0]["range"]["start"] == {"line": 0, "character": 0}
        assert edits[0]["range"]["end"] == {"line": 11, "character": 0}

        # Already formatted document returns []
        client.notify("textDocument/didChange", {
            "textDocument": {"uri": fmt_uri, "version": 2},
            "contentChanges": [{"text": expected_fmt_src}],
        })
        fmt_clean = client.request("textDocument/formatting", {
            "textDocument": {"uri": fmt_uri},
            "options": {"tabSize": 2, "insertSpaces": True},
        })
        assert fmt_clean["result"] == [], f"expected [] for clean document, got: {fmt_clean}"

        # Syntax-broken document safely returns null
        client.notify("textDocument/didChange", {
            "textDocument": {"uri": fmt_uri, "version": 3},
            "contentChanges": [{"text": "def broken(x: Int = {\n"}],
        })
        fmt_bad = client.request("textDocument/formatting", {
            "textDocument": {"uri": fmt_uri},
            "options": {"tabSize": 2, "insertSpaces": True},
        })
        assert fmt_bad["result"] is None, f"expected null for syntax-error document, got: {fmt_bad}"

        # Empty document returns []
        empty_uri = path_to_uri(root / "empty_fmt.sdr")
        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": empty_uri, "languageId": "sidra", "version": 1, "text": ""},
        })
        fmt_empty = client.request("textDocument/formatting", {
            "textDocument": {"uri": empty_uri},
            "options": {"tabSize": 2, "insertSpaces": True},
        })
        assert fmt_empty["result"] == [], f"expected [] for empty document, got: {fmt_empty}"

        # CRLF + lone CR + LF + mixed + UTF-16 emoji + LSP 3.17 applyEdit semantics
        def apply_lsp_edit(doc_text: str, edit: dict) -> str:
            # Build line-start offsets per LSP 3.17 (\r\n, \r, \n)
            line_starts = [0]
            i = 0
            n = len(doc_text)
            while i < n:
                ch = doc_text[i]
                if ch == "\r":
                    if i + 1 < n and doc_text[i + 1] == "\n":
                        i += 2
                    else:
                        i += 1
                    line_starts.append(i)
                elif ch == "\n":
                    i += 1
                    line_starts.append(i)
                else:
                    i += 1

            def pos_to_idx(pos: dict) -> int:
                ln = pos["line"]
                ch_u16 = pos["character"]
                if ln >= len(line_starts):
                    return n
                start = line_starts[ln]
                limit = line_starts[ln + 1] if ln + 1 < len(line_starts) else n
                # Exclude line terminator from line content clamp
                if limit > start and doc_text[limit - 1] == "\n":
                    limit -= 1
                    if limit > start and doc_text[limit - 1] == "\r":
                        limit -= 1
                elif limit > start and doc_text[limit - 1] == "\r":
                    limit -= 1
                idx = start
                u16 = 0
                while idx < limit and u16 < ch_u16:
                    w = 2 if ord(doc_text[idx]) > 0xFFFF else 1
                    u16 += w
                    idx += 1
                return idx

            s = pos_to_idx(edit["range"]["start"])
            e = pos_to_idx(edit["range"]["end"])
            return doc_text[:s] + edit["newText"] + doc_text[e:]

        crlf_fmt_uri = path_to_uri(root / "crlf_fmt.sdr")
        crlf_cases = [
            ("def a():Int=1\r\ndef b():Int=2\r\n", {"line": 2, "character": 0}, "def a(): Int = 1\ndef b(): Int = 2\n"),
            ("def a():Int=1\r\n\"中文😀\"", {"line": 1, "character": 6}, "def a(): Int = 1\n\"中文😀\"\n"),
            ("def x():String=\"中文😀\"", {"line": 0, "character": 21}, "def x(): String = \"中文😀\"\n"),
            ("def a():Int=1\rprintLn(\"once\")", {"line": 1, "character": 15}, "def a(): Int = 1 printLn(\"once\")\n"),
            ("def a():Int=1\r\ndef b():Int=2\rdef c():String=\"😀中\"\ndef d():Int=4", {"line": 3, "character": 13}, "def a(): Int = 1\ndef b(): Int = 2 def c(): String = \"😀中\"\ndef d(): Int = 4\n"),
        ]
        for idx, (csrc, exp_end, exp_text) in enumerate(crlf_cases, start=1):
            client.notify("textDocument/didOpen", {
                "textDocument": {"uri": crlf_fmt_uri, "languageId": "sidra", "version": idx, "text": csrc},
            })
            cres = client.request("textDocument/formatting", {
                "textDocument": {"uri": crlf_fmt_uri},
                "options": {"tabSize": 2, "insertSpaces": True},
            })
            cedits = cres["result"]
            assert isinstance(cedits, list) and len(cedits) == 1, f"crlf case {idx}: expected 1 edit, got {cres}"
            assert cedits[0]["range"]["end"] == exp_end, f"crlf case {idx}: bad end {cedits[0]['range']['end']} != {exp_end}"
            assert cedits[0]["newText"] == exp_text, f"crlf case {idx}: bad text {cedits[0]['newText']!r} != {exp_text!r}"
            assert apply_lsp_edit(csrc, cedits[0]) == exp_text, f"crlf case {idx}: applyEdit left stale suffix!"

        # P1-1: `exit done` followed by standalone `{ ... }`, `for/match ... else exit done`, & call followed by standalone `{ ... }`
        for idx, p1_src in enumerate([
            "def work(stop: Bool): Void = boundary done {\n  if (stop) exit done\n  {\n    printLn(\"work\")\n  }\n}\n",
            "def main(): Void = {\n  printLn(\"first\")\n  {\n    printLn(\"second\")\n  }\n}\n",
            "def work(go: Bool): Void = boundary done {\n  for x in if (go) [1, 2] else exit done\n  {\n    printLn(\"body\")\n  }\n  {\n    printLn(\"after\")\n  }\n}\n",
            "def work(stop: Bool): Void = boundary done {\n  match if (stop) printLn(\"going\") else exit done\n  {\n    _ -> printLn(\"body\"),\n  }\n}\n",
        ], start=1):
            p1_uri = path_to_uri(root / f"fmt_p1_{idx}.sdr")
            client.notify("textDocument/didOpen", {
                "textDocument": {"uri": p1_uri, "languageId": "sidra", "version": 1, "text": p1_src},
            })
            p1_res = client.request("textDocument/formatting", {
                "textDocument": {"uri": p1_uri},
                "options": {"tabSize": 2, "insertSpaces": True},
            })
            assert p1_res["result"] == [], f"p1_1 lsp case {idx} unexpectedly modified newline-sensitive block: {p1_res}"

        # 12. shutdown -> requests return -32600; exit -> rc == 0
        shut = client.request("shutdown")
        assert shut["result"] is None
        post_shut = client.request("textDocument/hover", {
            "textDocument": {"uri": crlf_uri},
            "position": {"line": 0, "character": 4},
        })
        assert post_shut["error"]["code"] == -32600, f"expected -32600 after shutdown, got: {post_shut}"
        client.notify("exit")
        rc = client.proc.wait(timeout=10)
        assert rc == 0, f"expected exit code 0, got {rc}"

        def _exec_pending(item: tuple[list[str], str, str | None, str]) -> None:
            cmd, cwd, expected_stdout, fail_msg = item
            res = subprocess.run(cmd, cwd=cwd, env=run_env, capture_output=True, text=True, timeout=60)
            assert res.returncode == 0, f"{fail_msg}: rc={res.returncode} stdout={res.stdout!r} stderr={res.stderr!r}"
            if expected_stdout is not None:
                assert res.stdout.strip() == expected_stdout, (
                    f"{fail_msg}: expected {expected_stdout!r}, got rc={res.returncode} stdout={res.stdout!r} stderr={res.stderr!r}"
                )

        if pending_checks:
            workers = min(8, max(2, os.cpu_count() or 4), len(pending_checks))
            with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
                futs = [pool.submit(_exec_pending, item) for item in pending_checks]
                for fut in concurrent.futures.as_completed(futs):
                    fut.result()

    print("PASS [sidra_lsp]: JSON-RPC stdio round-trip (diagnostics, hover, definition, references, prepareRename/rename, inlayHint, codeAction, documentSymbol, completion, UTF-8/CRLF, didClose, shutdown) verified!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

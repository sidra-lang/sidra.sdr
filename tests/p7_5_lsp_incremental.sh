#!/bin/sh
# P7.5: End-to-end tests for LSP in-memory incremental frontend, PkgSpec cache invalidation,
# burst didChange coalescing, red-light nav degradation, and multi-diagnostic publishing.
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
PYTHON="${SIDRA_TEST_PYTHON:-${PYTHON:-}}"
if [ -z "$PYTHON" ]; then
    if command -v python3 >/dev/null 2>&1 && python3 --version >/dev/null 2>&1; then
        PYTHON="python3"
    else
        PYTHON="python"
    fi
fi

"$PYTHON" - "$SIDRA_BIN" << 'PYEOF'
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

sidra_bin = os.path.abspath(sys.argv[1])


class LspClient:
    def __init__(self, cwd: str) -> None:
        self.proc = subprocess.Popen(
            [sidra_bin, "lsp"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            cwd=cwd,
        )
        self.next_id = 1
        self.notifications: list[dict] = []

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
                stderr_out = self.proc.stderr.read().decode("utf-8", errors="replace") if self.proc.stderr else ""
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

    def request(self, method: str, params: dict | None = None) -> dict:
        req_id = self.next_id
        self.next_id += 1
        msg: dict = {"jsonrpc": "2.0", "id": req_id, "method": method}
        if params is not None:
            msg["params"] = params
        self.send(msg)
        return self.wait_response(req_id)

    def wait_response(self, req_id: int) -> dict:
        while True:
            resp = self.read_message()
            if resp.get("id") == req_id:
                return resp
            self.notifications.append(resp)

    def notify(self, method: str, params: dict | None = None) -> None:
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

    def wait_diag_for(self, uri: str) -> list[dict]:
        for i, n in enumerate(self.notifications):
            if n.get("method") == "textDocument/publishDiagnostics" and n.get("params", {}).get("uri") == uri:
                self.notifications.pop(i)
                return n["params"]["diagnostics"]
        while True:
            msg = self.read_message()
            if msg.get("method") == "textDocument/publishDiagnostics" and msg.get("params", {}).get("uri") == uri:
                return msg["params"]["diagnostics"]
            self.notifications.append(msg)


def run_cli_check_json(cwd: Path, entry: Path | None = None, src_root: Path | None = None) -> dict:
    cmd = [sidra_bin, "check", "--no-cache", "--json"]
    if src_root is not None:
        cmd.extend(["--src-root", str(src_root)])
    if entry is not None:
        cmd.append(str(entry))
    res = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True)
    return json.loads(res.stdout.strip())


with tempfile.TemporaryDirectory(prefix="sidra_p75_lsp_") as td:
    root = Path(td)

    # =========================================================================
    # 1 & 2. 4-tab multi-module incremental didChange, error+warn multi-diag,
    #        BFS cross-module interface break/recover, CLI parity & red-light nav
    # =========================================================================
    proj = root / "multi_proj"
    (proj / "src").mkdir(parents=True)
    (proj / "sidra.toml").write_text('name = "multi_proj"\nversion = "0.1.0"\n', encoding="utf-8")

    core_p = proj / "src" / "core.sdr"
    mid_p = proj / "src" / "mid.sdr"
    app_p = proj / "src" / "app.sdr"
    unrel_p = proj / "src" / "unrelated.sdr"

    core_v1 = (
        "/// Compute incremented integer.\n"
        "pub def calc(x: Int): Int = x + 1\n"
    )
    mid_v1 = (
        "use core.calc\n"
        "pub def relay(x: Int) = calc(x)\n"
    )
    app_v1 = (
        "use mid.relay\n"
        "use core.calc\n"
        "/// Helper doc.\n"
        "pub def helperFn(n: Int): Int = calc(n)\n"
        "pub def main(): Int = relay(10) + helperFn(2)\n"
    )
    unrel_v1 = "pub def standalone(): Int = 99\n"

    core_p.write_text(core_v1, encoding="utf-8")
    mid_p.write_text(mid_v1, encoding="utf-8")
    app_p.write_text(app_v1, encoding="utf-8")
    unrel_p.write_text(unrel_v1, encoding="utf-8")

    core_u = core_p.resolve().as_uri()
    mid_u = mid_p.resolve().as_uri()
    app_u = app_p.resolve().as_uri()
    unrel_u = unrel_p.resolve().as_uri()

    client = LspClient(str(proj))
    init_resp = client.request("initialize", {"rootUri": proj.resolve().as_uri()})
    assert init_resp["result"]["serverInfo"]["name"] == "sidra-lsp"
    client.notify("initialized", {})

    for u, txt in ((core_u, core_v1), (mid_u, mid_v1), (app_u, app_v1), (unrel_u, unrel_v1)):
        client.notify("textDocument/didOpen", {
            "textDocument": {"uri": u, "languageId": "sidra", "version": 1, "text": txt},
        })
        assert client.wait_diag_for(u) == []

    # 1a. Safe body-only didChange in core.sdr
    client.sync_clear()
    core_safe = "/// Compute incremented integer.\npub def calc(x: Int): Int = x + 2\n"
    client.notify("textDocument/didChange", {
        "textDocument": {"uri": core_u, "version": 2},
        "contentChanges": [{"text": core_safe}],
    })
    assert client.wait_diag_for(core_u) == []
    assert client.wait_diag_for(mid_u) == []
    assert client.wait_diag_for(app_u) == []
    # Unrelated tab must NOT be needlessly re-checked
    client.sync()
    assert client.diags_for(unrel_u) == [], f"unrelated tab should not be re-checked: {client.notifications}"

    # 1b. Red-light syntax error in core.sdr -> parity with `sidra check --no-cache`
    client.sync_clear()
    core_syn = "pub def calc(x: Int): Int = (\n"
    client.notify("textDocument/didChange", {
        "textDocument": {"uri": core_u, "version": 3},
        "contentChanges": [{"text": core_syn}],
    })
    d_syn = client.wait_diag_for(core_u)
    assert len(d_syn) == 1 and d_syn[0]["severity"] == 1 and d_syn[0]["code"] == "syntax", d_syn
    assert client.wait_diag_for(app_u) == []

    # Compare with `sidra check --no-cache --json` on disk copy
    core_p.write_text(core_syn, encoding="utf-8")
    cli_syn = run_cli_check_json(proj, core_p)
    assert not cli_syn["ok"] and "syntax" in cli_syn["error"]
    cli_syn_line = int(cli_syn["error"].split(":", 3)[1])
    assert d_syn[0]["range"]["start"]["line"] + 1 == cli_syn_line, (d_syn, cli_syn)
    core_p.write_text(core_v1, encoding="utf-8")

    # 1c. Red-light type error + warning in same file (multi-diag error + warning together!)
    client.sync_clear()
    core_err_warn = (
        "data LegacyBox { MkLegacyBox(Int) }\n"
        "pub def calc(x: Int): Int = \"not_int\"\n"
    )
    client.notify("textDocument/didChange", {
        "textDocument": {"uri": core_u, "version": 4},
        "contentChanges": [{"text": core_err_warn}],
    })
    d_ew = client.wait_diag_for(core_u)
    sevs = sorted(d["severity"] for d in d_ew)
    assert 1 in sevs and 2 in sevs, f"expected both error (1) and warning (2), got: {d_ew}"
    assert any(d["severity"] == 1 and d["range"]["start"]["line"] == 1 for d in d_ew), d_ew

    # Restore core_v1 -> clears all errors & warnings!
    client.sync_clear()
    client.notify("textDocument/didChange", {
        "textDocument": {"uri": core_u, "version": 5},
        "contentChanges": [{"text": core_v1}],
    })
    assert client.wait_diag_for(core_u) == []
    assert client.wait_diag_for(mid_u) == []
    assert client.wait_diag_for(app_u) == []

    # 1d. Cross-module interface change in core.sdr -> BFS cascade breaks app.sdr!
    client.sync_clear()
    core_iface_chg = (
        "/// Compute string.\n"
        "pub def calc(x: Int): String = \"bad\"\n"
    )
    client.notify("textDocument/didChange", {
        "textDocument": {"uri": core_u, "version": 6},
        "contentChanges": [{"text": core_iface_chg}],
    })
    assert client.wait_diag_for(core_u) == []
    assert client.wait_diag_for(mid_u) == []
    app_err = client.wait_diag_for(app_u)
    assert len(app_err) == 1 and app_err[0]["severity"] == 1, f"expected type error in app.sdr, got: {app_err}"

    # Verify CLI parity on disk for app.sdr
    core_p.write_text(core_iface_chg, encoding="utf-8")
    cli_app_err = run_cli_check_json(proj, app_p, proj / "src")
    assert not cli_app_err["ok"] and "error[type]" in cli_app_err["error"], cli_app_err
    core_p.write_text(core_v1, encoding="utf-8")

    # 1e. Recover core.sdr -> clears app.sdr red squiggles!
    client.sync_clear()
    client.notify("textDocument/didChange", {
        "textDocument": {"uri": core_u, "version": 7},
        "contentChanges": [{"text": core_v1}],
    })
    assert client.wait_diag_for(core_u) == []
    assert client.wait_diag_for(mid_u) == []
    assert client.wait_diag_for(app_u) == []

    # 2a. Cross-module definition into untouched core.sdr after incremental didChange on app.sdr
    client.sync_clear()
    app_v2 = (
        "use mid.relay\n"
        "use core.calc\n"
        "/// Helper doc.\n"
        "pub def helperFn(n: Int): Int = calc(n + 1)\n"
        "pub def main(): Int = relay(10) + helperFn(2)\n"
    )
    client.notify("textDocument/didChange", {
        "textDocument": {"uri": app_u, "version": 2},
        "contentChanges": [{"text": app_v2}],
    })
    assert client.wait_diag_for(app_u) == []
    def_cross = client.request("textDocument/definition", {
        "textDocument": {"uri": app_u},
        "position": {"line": 3, "character": 33},  # `calc`
    })
    assert def_cross["result"] is not None and def_cross["result"]["uri"] == core_u, def_cross
    hov_cross = client.request("textDocument/hover", {
        "textDocument": {"uri": app_u},
        "position": {"line": 3, "character": 33},
    })
    assert hov_cross["result"] is not None and "Compute incremented integer" in hov_cross["result"]["contents"]["value"], hov_cross

    # 2b. Red-light graceful degradation for hover / definition / completion, then fix & check latest symbol
    client.sync_clear()
    app_red = (
        "use mid.relay\n"
        "use core.calc\n"
        "pub def helperFn(n: Int): Int = \"broken\"\n"
        "pub def main(): Int = relay(10) + helperFn(2)\n"
    )
    client.notify("textDocument/didChange", {
        "textDocument": {"uri": app_u, "version": 3},
        "contentChanges": [{"text": app_red}],
    })
    assert len(client.wait_diag_for(app_u)) >= 1
    hov_red = client.request("textDocument/hover", {
        "textDocument": {"uri": app_u},
        "position": {"line": 3, "character": 35},  # `helperFn`
    })
    assert "result" in hov_red
    def_red = client.request("textDocument/definition", {
        "textDocument": {"uri": app_u},
        "position": {"line": 3, "character": 35},
    })
    assert "result" in def_red
    comp_red = client.request("textDocument/completion", {
        "textDocument": {"uri": app_u},
        "position": {"line": 3, "character": 24},
    })
    assert "result" in comp_red and "items" in comp_red["result"]

    # Fix with shifted lines and new signature -> hover & definition must reflect LATEST symbol!
    client.sync_clear()
    app_v3 = (
        "use mid.relay\n"
        "use core.calc\n"
        "\n"
        "// shifted down 2 lines with new signature\n"
        "pub def helperFn(n: Int, bonus: Int): Int = calc(n) + bonus\n"
        "pub def main(): Int = relay(10) + helperFn(2, 3)\n"
    )
    client.notify("textDocument/didChange", {
        "textDocument": {"uri": app_u, "version": 4},
        "contentChanges": [{"text": app_v3}],
    })
    assert client.wait_diag_for(app_u) == []
    hov_fixed = client.request("textDocument/hover", {
        "textDocument": {"uri": app_u},
        "position": {"line": 5, "character": 35},
    })
    assert hov_fixed["result"] is not None and "(Int, Int) -> Int" in hov_fixed["result"]["contents"]["value"], hov_fixed
    def_fixed = client.request("textDocument/definition", {
        "textDocument": {"uri": app_u},
        "position": {"line": 5, "character": 35},
    })
    assert def_fixed["result"] is not None and def_fixed["result"]["range"]["start"]["line"] == 4, def_fixed

    # =========================================================================
    # 3. Modifying sidra.toml automatically invalidates PkgSpec cache
    # =========================================================================
    ext_dep = root / "extra_dep"
    (ext_dep / "src").mkdir(parents=True)
    (ext_dep / "sidra.toml").write_text('name = "extra_dep"\nversion = "0.1.0"\n', encoding="utf-8")
    (ext_dep / "src" / "extra_dep.sdr").write_text("pub def magic(): Int = 777\n", encoding="utf-8")

    pkg_proj = root / "pkg_inv_proj"
    (pkg_proj / "src").mkdir(parents=True)
    toml_p = pkg_proj / "sidra.toml"
    toml_p.write_text('name = "pkg_inv_proj"\nversion = "0.1.0"\n', encoding="utf-8")
    main_p = pkg_proj / "src" / "main.sdr"
    main_src = "use extra_dep.magic\ndef main(): Int = magic()\n"
    main_p.write_text(main_src, encoding="utf-8")
    main_u = main_p.resolve().as_uri()

    client.sync_clear()
    client.notify("textDocument/didOpen", {
        "textDocument": {"uri": main_u, "languageId": "sidra", "version": 1, "text": main_src},
    })
    d_miss = client.wait_diag_for(main_u)
    assert len(d_miss) == 1 and "extra_dep" in d_miss[0]["message"], f"expected missing extra_dep, got: {d_miss}"

    # Update sidra.toml on disk to add `extra_dep` -> trigger didChange -> PkgSpec cache invalidates!
    toml_p.write_text(
        f'name = "pkg_inv_proj"\nversion = "0.1.0"\n\n[deps]\nextra_dep = {{ path = "{ext_dep}" }}\n',
        encoding="utf-8",
    )
    client.sync_clear()
    client.notify("textDocument/didChange", {
        "textDocument": {"uri": main_u, "version": 2},
        "contentChanges": [{"text": main_src + "// touched\n"}],
    })
    assert client.wait_diag_for(main_u) == [], "expected PkgSpec cache invalidation after sidra.toml change"

    # =========================================================================
    # 4. Burst coalescing: 5 consecutive didChange notifications coalesce to 1 check
    # =========================================================================
    burst_dir = root / "burst_proj"
    burst_dir.mkdir(parents=True)
    burst_p = burst_dir / "burst.sdr"
    burst_init = "pub def f(x: Int): Int = x\n"
    burst_p.write_text(burst_init, encoding="utf-8")
    burst_u = burst_p.resolve().as_uri()

    client.sync_clear()
    client.notify("textDocument/didOpen", {
        "textDocument": {"uri": burst_u, "languageId": "sidra", "version": 1, "text": burst_init},
    })
    assert client.wait_diag_for(burst_u) == []

    # 4a. Burst 5 didChanges at once -> only 1 publishDiagnostics emitted (matching v6!)
    client.sync_clear()
    burst_msgs = [
        {
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": {"uri": burst_u, "version": 2},
                "contentChanges": [{"text": "pub def f(x: Int): Int = \"e2\"\n"}],
            },
        },
        {
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": {"uri": burst_u, "version": 3},
                "contentChanges": [{"text": "pub def f(x: Int): Int = \"e3\"\n"}],
            },
        },
        {
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": {"uri": burst_u, "version": 4},
                "contentChanges": [{"text": "pub def f(x: Int): Int = \"e4\"\n"}],
            },
        },
        {
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": {"uri": burst_u, "version": 5},
                "contentChanges": [{"text": "pub def f(x: Int): Int = \"e5\"\n"}],
            },
        },
        {
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": {"uri": burst_u, "version": 6},
                "contentChanges": [{"text": "\n\n\npub def f(x: Int): Int = \"final_e6\"\n"}],
            },
        },
    ]
    client.send_burst(burst_msgs)
    final_d = client.wait_diag_for(burst_u)
    client.sync()
    all_burst_diags = [final_d] + client.diags_for(burst_u)
    assert len(all_burst_diags) == 1, f"expected 5 burst didChanges to coalesce into 1 diag notification, got {len(all_burst_diags)}: {all_burst_diags}"
    assert len(final_d) == 1 and final_d[0]["range"]["start"]["line"] == 3, f"expected v6 line 3 error, got: {final_d}"

    # 4b. Burst 3 didChanges + immediate hover in SAME write -> flushes before hover without deadlock
    client.sync_clear()
    hover_id = client.next_id
    client.next_id += 1
    client.send_burst([
        {
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": {"uri": burst_u, "version": 7},
                "contentChanges": [{"text": "pub def f(x: Int): Int = \"e7\"\n"}],
            },
        },
        {
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": {"uri": burst_u, "version": 8},
                "contentChanges": [{"text": "pub def f(x: Int): String = \"ok8\"\n"}],
            },
        },
        {
            "jsonrpc": "2.0",
            "id": hover_id,
            "method": "textDocument/hover",
            "params": {
                "textDocument": {"uri": burst_u},
                "position": {"line": 0, "character": 8},
            },
        },
    ])
    hov_burst = client.wait_response(hover_id)
    assert hov_burst["result"] is not None and "(Int) -> String" in hov_burst["result"]["contents"]["value"], hov_burst
    assert client.wait_diag_for(burst_u) == []

    # =========================================================================
    # 5. Stale foreign diagnostic clears with no ghost squiggles
    # =========================================================================
    ghost_dir = root / "ghost_proj"
    ghost_dir.mkdir(parents=True)
    dep_p = ghost_dir / "dep.sdr"
    caller_p = ghost_dir / "caller.sdr"
    dep_p.write_text("pub def g(): Int = \"bad\"\n", encoding="utf-8")
    caller_src = "use dep.g\ndef main(): Int = g()\n"
    caller_p.write_text(caller_src, encoding="utf-8")
    dep_u = dep_p.resolve().as_uri()
    caller_u = caller_p.resolve().as_uri()

    client.sync_clear()
    client.notify("textDocument/didOpen", {
        "textDocument": {"uri": caller_u, "languageId": "sidra", "version": 1, "text": caller_src},
    })
    assert len(client.wait_diag_for(dep_u)) == 1
    assert client.wait_diag_for(caller_u) == []

    dep_p.write_text("pub def g(): Int = 1\n", encoding="utf-8")
    client.sync_clear()
    client.notify("textDocument/didChange", {
        "textDocument": {"uri": caller_u, "version": 2},
        "contentChanges": [{"text": caller_src + "\n"}],
    })
    assert client.wait_diag_for(caller_u) == []
    assert client.wait_diag_for(dep_u) == [], "expected stale foreign diagnostic on dep.sdr to clear"

    shut = client.request("shutdown")
    assert shut["result"] is None
    client.notify("exit")
    rc = client.proc.wait(timeout=5)
    assert rc == 0, f"expected clean exit 0, got {rc}"

print("PASS [p75_lsp_incremental]: 4-tab incremental, error+warn multi-diag, red-light nav, sidra.toml cache invalidation, burst coalescing & ghost-diag clearing verified")
PYEOF

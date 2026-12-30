#!/bin/sh
set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
PYTHON="${PYTHON:-python3}"
EXE_EXT="${EXE_EXT:-}"
CC="${CC:-clang}"

"$PYTHON" - "$SIDRA_BIN" "$SIDRA_RUNTIME" "$EXE_EXT" "$CC" << 'PYEOF'
import concurrent.futures
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sidra_bin = Path(sys.argv[1]).resolve()
sidra_rt = Path(sys.argv[2]).resolve()
exe_ext = sys.argv[3]
real_cc = shutil.which(sys.argv[4]) or sys.argv[4]
real_z3 = shutil.which("z3")

def run_cmd(cmd, cwd=None, env=None, check=True, timeout=120):
    r = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)
    if check and r.returncode != 0:
        raise AssertionError(
            f"Command failed (rc={r.returncode}): {cmd}\n"
            f"--- stdout ---\n{r.stdout}\n--- stderr ---\n{r.stderr}"
        )
    return r

def make_multi_mod_project(root: Path):
    (root / "src").mkdir(parents=True, exist_ok=True)
    (root / "sidra.toml").write_text(
        'name = "cas_wave_a"\nversion = "0.1.0"\nentry = "src/main.sdr"\n',
        encoding="utf-8",
    )
    for i in range(1, 5):
        (root / "src" / f"m{i}.sdr").write_text(
            f"pub def compute{i}(x: Int): Int = {{\n"
            f"    for (k = 0, acc = x) {{\n"
            f"        if (k < 10) continue(k + 1, acc + k * {i + 1}) else acc\n"
            f"    }}\n"
            f"}}\n",
            encoding="utf-8",
        )
    (root / "src" / "main.sdr").write_text(
        "use std.str.intToStr\n"
        "use m1.compute1\n"
        "use m2.compute2\n"
        "use m3.compute3\n"
        "use m4.compute4\n"
        "def main(): Void = {\n"
        "    let s = compute1(1) + compute2(2) + compute3(3) + compute4(4);\n"
        "    printLn(intToStr(s))\n"
        "}\n",
        encoding="utf-8",
    )

def make_verify_source(path: Path, edit_fn3: bool = False, fail_fn3: bool = False):
    lines = []
    for i in range(8):
        if i == 3 and fail_fn3:
            lines.append(
                f"pub verified def fn_{i}(x: Int): Int\n"
                f"    requires x >= 0 && x <= 1000\n"
                f"    ensures r -> r > x + 100\n"
                f"= x + {i + 1}\n"
            )
        elif i == 3 and edit_fn3:
            lines.append(
                f"pub verified def fn_{i}(x: Int): Int\n"
                f"    requires x >= 0 && x <= 1000\n"
                f"    ensures r -> r == x + 99\n"
                f"= x + 99\n"
            )
        else:
            lines.append(
                f"pub verified def fn_{i}(x: Int): Int\n"
                f"    requires x >= 0 && x <= 1000\n"
                f"    ensures r -> r == x + {i + 1}\n"
                f"= x + {i + 1}\n"
            )
    lines.append("def main(): Void = ()\n")
    path.write_text("\n".join(lines), encoding="utf-8")

# =============================================================================
# Windows Native Path: CAS reuse + SIDRA_NO_CAS + Verify Root GC + Jobserver Lock & Termination Recovery
# =============================================================================
if os.name == "nt":
    with tempfile.TemporaryDirectory(prefix="sidra_ma_win_") as tmp_s:
        tmp = Path(tmp_s).resolve()
        win_cas = tmp / "win_cas"
        win_js = tmp / "win_js"
        wt0 = tmp / "wt_0"
        wt1 = tmp / "wt_1"
        make_multi_mod_project(wt0)
        make_multi_mod_project(wt1)

        def win_env(idx: int, extra=None):
            h = tmp / f"whome_{idx}"
            h.mkdir(exist_ok=True)
            env = dict(os.environ)
            env["USERPROFILE"] = str(h)
            env["SIDRA_HOME"] = str(h / ".sidra")
            env["SIDRA_CACHE_DIR"] = str(win_cas)
            env["SIDRA_JOBSERVER_DIR"] = str(win_js)
            env["SIDRA_MAX_GLOBAL_JOBS"] = "2"
            env["SIDRA_CACHE_STATS"] = "1"
            env["SIDRA_CACHE_NO_AUTO_GC"] = "1"
            env.pop("XDG_CACHE_HOME", None)
            env.pop("SIDRA_NO_CAS", None)
            if extra:
                env.update(extra)
            return env

        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            f0 = pool.submit(run_cmd, [str(sidra_bin), "build", "--release", "--runtime", str(sidra_rt), "-o", str(wt0 / f"app0{exe_ext}")], wt0, win_env(0))
            f1 = pool.submit(run_cmd, [str(sidra_bin), "build", "--release", "--runtime", str(sidra_rt), "-o", str(wt1 / f"app1{exe_ext}")], wt1, win_env(1))
            f0.result()
            f1.result()
        assert run_cmd([str(wt0 / f"app0{exe_ext}")], cwd=wt0).stdout.strip() == "640"
        assert run_cmd([str(wt1 / f"app1{exe_ext}")], cwd=wt1).stdout.strip() == "640"

        wt2 = tmp / "wt_2"
        make_multi_mod_project(wt2)
        r_warm = run_cmd(
            [str(sidra_bin), "build", "--release", "--runtime", str(sidra_rt), "-o", str(wt2 / f"app2{exe_ext}")],
            cwd=wt2, env=win_env(2),
        )
        assert "cgu_miss=0" in r_warm.stderr, f"expected cgu_miss=0 on Windows cross-wt CAS hit: {r_warm.stderr}"

        r_nocas = run_cmd(
            [str(sidra_bin), "build", "--release", "--runtime", str(sidra_rt), "-o", str(wt2 / f"app2_nc{exe_ext}")],
            cwd=wt2, env=win_env(2, {"SIDRA_NO_CAS": "1"}),
        )
        assert "cgu_hit=0" in r_nocas.stderr, f"expected cgu_hit=0 under SIDRA_NO_CAS=1: {r_nocas.stderr}"

        # Windows LockFileEx contention + abrupt process kill recovery on jobserver slot_0.lock
        if real_z3 is None:
            print("SKIP [windows_lockfileex_recovery]: z3 not found on PATH")
            print("PASS [multi_agent_cas_jobserver_windows]: cross-wt CAS and SIDRA_NO_CAS=1 OK (LockFileEx test skipped without z3)")
        else:
            vspec = tmp / "win_spec.sdr"
            make_verify_source(vspec)
            kill_js = tmp / "win_kill_js"
            hang_bat = tmp / "z3-hang.cmd"
            marker = tmp / "win_alive.txt"
            hang_py = tmp / "z3_hang.py"
            hang_py.write_text(
                f"import pathlib, subprocess, sys, time\n"
                f"if '--version' in sys.argv:\n"
                f"    r = subprocess.run([r'{real_z3}', '--version'], capture_output=True, text=True)\n"
                f"    sys.stdout.write(r.stdout)\n"
                f"    sys.exit(r.returncode)\n"
                f"pathlib.Path(r'{marker}').write_text('alive')\n"
                f"time.sleep(30)\n",
                encoding="utf-8",
            )
            hang_bat.write_text(f'@"{sys.executable}" "{hang_py}" %*\r\n', encoding="utf-8")
            win_slot_env = win_env(3, {"SIDRA_JOBSERVER_DIR": str(kill_js), "SIDRA_MAX_GLOBAL_JOBS": "1", "SIDRA_JOBS": "1"})
            p_hang = subprocess.Popen(
                [str(sidra_bin), "verify", "--no-project", "--no-cache", "--json", "--solver", str(hang_bat), str(vspec)],
                cwd=tmp,
                env=win_slot_env,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            deadline = time.monotonic() + 15.0
            while not marker.exists() and time.monotonic() < deadline:
                time.sleep(0.05)
            assert marker.exists(), "Windows hanging verify failed to reach solver stage"
            assert p_hang.poll() is None, "Windows hanging verify exited prematurely before slot contention check"
            # Verify a second process actually blocks while slot_0.lock is held by p_hang
            blocked = False
            try:
                subprocess.run(
                    [str(sidra_bin), "verify", "--no-project", "--no-cache", "--json", "--solver", real_z3, str(vspec)],
                    cwd=tmp, env=win_slot_env, capture_output=True, text=True, timeout=1.5,
                )
            except subprocess.TimeoutExpired:
                blocked = True
            assert blocked, "Windows second verify was not blocked while slot_0.lock was held!"
            p_hang.kill()
            p_hang.wait(timeout=10)

            r_rec = run_cmd(
                [str(sidra_bin), "verify", "--no-project", "--no-cache", "--json", "--solver", real_z3, str(vspec)],
                cwd=tmp,
                env=win_slot_env,
                timeout=30,
            )
            assert json.loads(r_rec.stdout)["ok"] is True
            print("PASS [multi_agent_cas_jobserver_windows]: cross-wt CAS, SIDRA_NO_CAS=1, LockFileEx contention & kill recovery OK")
    sys.exit(0)

import fcntl

def try_probe_slot_free(slot_path: Path) -> bool:
    if not slot_path.exists():
        return True
    fd = os.open(str(slot_path), os.O_RDWR)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        fcntl.flock(fd, fcntl.LOCK_UN)
        return True
    except BlockingIOError:
        return False
    finally:
        os.close(fd)

with tempfile.TemporaryDirectory(prefix="sidra_ma_cas_js_") as tmp_s:
    tmp = Path(tmp_s).resolve()

    # =========================================================================
    # 1. 4 Independent Worktrees Concurrent Build: Single-Flight + Global CAS
    # =========================================================================
    shared_cache = tmp / "shared_cas"
    shared_js = tmp / "shared_js"
    cc_log_dir = tmp / "cc_logs"
    cc_log_dir.mkdir()
    cc_wrap = tmp / "cc_spy"
    cc_wrap.write_text(
        f"#!/bin/sh\n"
        f"is_compile=0\n"
        f"for arg in \"$@\"; do\n"
        f"  if [ \"$arg\" = \"-c\" ]; then is_compile=1; break; fi\n"
        f"done\n"
        f"if [ \"$is_compile\" = \"1\" ]; then\n"
        f"  \"{sys.executable}\" -c 'import os, time, pathlib; "
        f"d = pathlib.Path(os.environ[\"CC_LOG_DIR\"]); "
        f"(d / f\"cc_{{os.getpid()}}_{{time.time_ns()}}.log\").write_text(\"c\"); "
        f"time.sleep(0.18)'\n"
        f"fi\n"
        f"exec \"{real_cc}\" \"$@\"\n",
        encoding="utf-8",
    )
    cc_wrap.chmod(0o755)

    wts = []
    for i in range(5):
        wt = tmp / f"wt_{i}"
        make_multi_mod_project(wt)
        wts.append(wt)

    def build_wt(idx: int, extra_env=None):
        wt = wts[idx]
        home = tmp / f"iso_home_{idx}"
        home.mkdir(exist_ok=True)
        out_bin = wt / f"app_{idx}{exe_ext}"
        env = dict(os.environ)
        env["HOME"] = str(home)
        env["SIDRA_HOME"] = str(home / ".sidra")
        env["SIDRA_CACHE_DIR"] = str(shared_cache)
        env["SIDRA_JOBSERVER_DIR"] = str(shared_js)
        env["SIDRA_MAX_GLOBAL_JOBS"] = "4"
        env["SIDRA_CACHE_STATS"] = "1"
        env["SIDRA_CACHE_NO_AUTO_GC"] = "1"
        env["SIDRA_JOBS"] = "2"
        env["CC"] = str(cc_wrap)
        env["CC_LOG_DIR"] = str(cc_log_dir)
        env.pop("XDG_CACHE_HOME", None)
        env.pop("SIDRA_NO_CAS", None)
        if extra_env:
            env.update(extra_env)
        t0 = time.monotonic()
        r = run_cmd(
            [str(sidra_bin), "build", "--release", "--runtime", str(sidra_rt), "-o", str(out_bin)],
            cwd=wt,
            env=env,
        )
        dt = time.monotonic() - t0
        out = run_cmd([str(out_bin)], cwd=wt, env=env).stdout.strip()
        return r, dt, out, out_bin

    # 1a. Cold concurrent build across 4 worktrees with 4 isolated HOMEs
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        futs = [pool.submit(build_wt, i) for i in range(4)]
        cold_results = [f.result() for f in futs]

    cold_outputs = [res[2] for res in cold_results]
    assert len(set(cold_outputs)) == 1 and cold_outputs[0] == "640", f"unexpected outputs: {cold_outputs}"
    cold_cc_calls = len(list(cc_log_dir.glob("cc_*.log")))
    m_tot = re.search(r"cgu_total=(\d+)", cold_results[0][0].stderr)
    assert m_tot, f"missing cgu_total in stderr: {cold_results[0][0].stderr}"
    cgu_total = int(m_tot.group(1))
    assert cgu_total >= 4, f"expected multi-CGU build (>=4), got {cgu_total}"
    assert cold_cc_calls == cgu_total, (
        f"Single-Flight must deduplicate concurrent cold CGU builds to exactly {cgu_total} cc calls, "
        f"got {cold_cc_calls} (4*cgu_total={4 * cgu_total})"
    )

    # Clear log dir, then build a brand-new 5th worktree (wt_4, fresh isolated HOME) -> 0 clang -c calls!
    for p in cc_log_dir.glob("cc_*.log"):
        p.unlink()
    r_wt4, dt_wt4, out_wt4, _ = build_wt(4)
    warm_cc_calls = len(list(cc_log_dir.glob("cc_*.log")))
    assert out_wt4 == "640", f"unexpected wt_4 output: {out_wt4}"
    assert warm_cc_calls == 0, f"expected 0 CGU clang compiles on 5th worktree CAS hit, got {warm_cc_calls}"
    assert "cgu_miss=0" in r_wt4.stderr, f"expected cgu_miss=0 on 5th worktree, got: {r_wt4.stderr}"

    # Verify LLVM IR emitted by wt_0 and wt_4 are byte-identical
    ir0 = run_cmd([str(sidra_bin), "build", "-e", "--no-cache"], cwd=wts[0], env=dict(os.environ, SIDRA_CACHE_DIR=str(shared_cache))).stdout
    ir4 = run_cmd([str(sidra_bin), "build", "-e", "--no-cache"], cwd=wts[4], env=dict(os.environ, SIDRA_CACHE_DIR=str(shared_cache))).stdout
    assert ir0 == ir4, "IR across worktrees differs!"

    # Verify SIDRA_NO_CAS=1 disables CAS reads/writes completely
    for p in cc_log_dir.glob("cc_*.log"):
        p.unlink()
    r_nocas, _, out_nocas, _ = build_wt(4, extra_env={"SIDRA_NO_CAS": "1"})
    nocas_cc_calls = len(list(cc_log_dir.glob("cc_*.log")))
    assert out_nocas == "640"
    assert nocas_cc_calls == cgu_total, f"SIDRA_NO_CAS=1 must recompile all {cgu_total} CGUs, got {nocas_cc_calls}"
    print(
        f"PASS [multi_worktree_cas_single_flight]: 4-wt cold cc_calls={cold_cc_calls}/{4 * cgu_total} "
        f"(exact {cgu_total}), 5th-wt warm cc_calls=0 ({dt_wt4:.2f}s), SIDRA_NO_CAS=1 disabled ({nocas_cc_calls})"
    )

    # =========================================================================
    # 2. 4 Independent Directories Concurrent `sidra verify`: Verify CAS + Per-Key SF + Cross-Batching (P1-5)
    # =========================================================================
    if real_z3 is None:
        print("SKIP [verify_cas_and_jobserver]: z3 not found on PATH")
        sys.exit(0)

    v_cache = tmp / "verify_cas"
    v_js = tmp / "verify_js"
    z3_log_dir = tmp / "z3_logs"
    z3_log_dir.mkdir()
    z3_spy = tmp / "z3-spy"
    z3_spy.write_text(
        f"#!{sys.executable}\n"
        f"import os, pathlib, subprocess, sys, time\n"
        f"if '--version' in sys.argv:\n"
        f"    r = subprocess.run(['{real_z3}', '--version'], capture_output=True, text=True)\n"
        f"    sys.stdout.write(r.stdout)\n"
        f"    sys.stderr.write(r.stderr)\n"
        f"    sys.exit(r.returncode)\n"
        f"log_dir = pathlib.Path(os.environ['Z3_LOG_DIR'])\n"
        f"script = pathlib.Path(sys.argv[-1]).read_text(encoding='utf-8') if len(sys.argv) > 1 and pathlib.Path(sys.argv[-1]).is_file() else ''\n"
        f"(log_dir / f'z3_{{os.getpid()}}_{{time.time_ns()}}.log').write_text(script, encoding='utf-8')\n"
        f"delay = float(os.environ.get('Z3_DELAY_SEC', '0.18'))\n"
        f"if delay > 0:\n"
        f"    time.sleep(delay)\n"
        f"r = subprocess.run(['{real_z3}', *sys.argv[1:]])\n"
        f"sys.exit(r.returncode)\n",
        encoding="utf-8",
    )
    z3_spy.chmod(0o755)

    vwts = []
    for i in range(5):
        d = tmp / f"vwt_{i}"
        d.mkdir()
        make_verify_source(d / "spec.sdr")
        vwts.append(d)

    def run_verify_dir(idx: int, extra_args=None, extra_env=None, expect_ok=True):
        d = vwts[idx]
        home = tmp / f"viso_home_{idx}"
        home.mkdir(exist_ok=True)
        env = dict(os.environ)
        env["HOME"] = str(home)
        env["SIDRA_HOME"] = str(home / ".sidra")
        env["SIDRA_CACHE_DIR"] = str(v_cache)
        env["SIDRA_JOBSERVER_DIR"] = str(v_js)
        env["SIDRA_MAX_GLOBAL_JOBS"] = "4"
        env["SIDRA_JOBS"] = "1"
        env["Z3_LOG_DIR"] = str(z3_log_dir)
        env["Z3_DELAY_SEC"] = "0.18"
        env.pop("XDG_CACHE_HOME", None)
        env.pop("SIDRA_NO_CAS", None)
        if extra_env:
            env.update(extra_env)
        cmd = [str(sidra_bin), "verify", "--no-project", "--json", "--solver", str(z3_spy)]
        if extra_args:
            cmd.extend(extra_args)
        cmd.append(str(d / "spec.sdr"))
        t0 = time.monotonic()
        r = run_cmd(cmd, cwd=d, env=env, check=False)
        dt = time.monotonic() - t0
        assert r.returncode == (0 if expect_ok else 1), f"unexpected verify rc={r.returncode}: {r.stdout}\n{r.stderr}"
        return json.loads(r.stdout), dt

    def count_z3_checks(log_dir: Path) -> int:
        total = 0
        for p in log_dir.glob("z3_*.log"):
            txt = p.read_text(encoding="utf-8")
            total += txt.count("(check-sat")
        return total

    # 2a. 4 concurrent cold verify processes across 4 isolated dirs/HOMEs -> exact 8 total VCs solved!
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        vfuts = [pool.submit(run_verify_dir, i) for i in range(4)]
        vcold = [f.result() for f in vfuts]
    for data, _ in vcold:
        assert data["ok"] is True and data["proved"] == 8 and data["failed"] == 0 and data["unknown"] == 0, data
    vcold_checks = count_z3_checks(z3_log_dir)
    assert vcold_checks == 8, f"Expected exact 8 VCs solved across 4 concurrent cold verifies, got {vcold_checks}"

    # 2b. P1-5 Cross-batching regression: SIDRA_JOBS=1 vs SIDRA_JOBS=2 on identical 8 cold VCs -> exact 8 total VCs solved!
    mixed_cache = tmp / "mixed_batch_cas"
    mixed_logs = tmp / "mixed_z3_logs"
    mixed_logs.mkdir()
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        f_j1 = pool.submit(run_verify_dir, 0, None, {"SIDRA_CACHE_DIR": str(mixed_cache), "SIDRA_JOBS": "1", "Z3_LOG_DIR": str(mixed_logs), "Z3_DELAY_SEC": "0.22"})
        f_j2 = pool.submit(run_verify_dir, 1, None, {"SIDRA_CACHE_DIR": str(mixed_cache), "SIDRA_JOBS": "2", "Z3_LOG_DIR": str(mixed_logs), "Z3_DELAY_SEC": "0.22"})
        d_j1, _ = f_j1.result()
        d_j2, _ = f_j2.result()
    assert d_j1["ok"] and d_j1["proved"] == 8 and d_j2["ok"] and d_j2["proved"] == 8
    mixed_checks = count_z3_checks(mixed_logs)
    assert mixed_checks == 8, f"P1-5 regression: SIDRA_JOBS=1 vs 2 solved {mixed_checks} VCs instead of exact 8!"

    # 2c. 5th fresh directory hits global verify CAS with 0 Z3 invocations!
    for p in z3_log_dir.glob("z3_*.log"):
        p.unlink()
    vwarm_data, dt_vwarm = run_verify_dir(4)
    assert vwarm_data["ok"] is True and vwarm_data["proved"] == 8
    assert len(list(z3_log_dir.glob("z3_*.log"))) == 0, "expected 0 Z3 invocations on cross-dir warm verify CAS"

    # 2d. Edit ONLY 1 function (fn_3) -> precisely 1 VC re-proved (7/8 hit CAS!)
    make_verify_source(vwts[4] / "spec.sdr", edit_fn3=True)
    vedit_data, _ = run_verify_dir(4)
    assert vedit_data["ok"] is True and vedit_data["proved"] == 8
    edit_logs = list(z3_log_dir.glob("z3_*.log"))
    assert len(edit_logs) == 1 and count_z3_checks(z3_log_dir) == 1, f"expected exact 1 VC after editing 1 fn, got {len(edit_logs)}"

    # 2e. Failing proof is NEVER cached
    for p in z3_log_dir.glob("z3_*.log"):
        p.unlink()
    make_verify_source(vwts[4] / "spec.sdr", fail_fn3=True)
    vf1, _ = run_verify_dir(4, expect_ok=False)
    vf2, _ = run_verify_dir(4, expect_ok=False)
    assert vf1["failed"] == 1 and vf2["failed"] == 1
    assert len(list(z3_log_dir.glob("z3_*.log"))) >= 2, "failed obligations must never be cached"

    # 2f. SIDRA_NO_CAS=1 disables verify CAS
    for p in z3_log_dir.glob("z3_*.log"):
        p.unlink()
    make_verify_source(vwts[4] / "spec.sdr", edit_fn3=True)
    vnocas, _ = run_verify_dir(4, extra_env={"SIDRA_NO_CAS": "1"})
    assert vnocas["ok"] is True and count_z3_checks(z3_log_dir) == 8

    # 2g. R2 P1-1 + P2 Regressions: Bounded Claim Window (ulimit -n 64 with 80 cold VCs,
    #     default ulimit -n 256 with 300 cold VCs) + Same-Wave Duplicate Proof Key (exact 1 check-sat)
    import resource

    def make_n_cold_vcs(path: Path, n: int):
        body = [
            f"pub verified def c_{i}(x: Int): Int\n"
            f"    requires x >= 0 && x <= 1000\n"
            f"    ensures r -> r == x + {i + 1}\n"
            f"= x + {i + 1}\n"
            for i in range(n)
        ]
        body.append("def main(): Void = ()\n")
        path.write_text("\n".join(body), encoding="utf-8")

    # (i) Low-fd ulimit -n 64 with 80 distinct cold VCs (single worker, single global slot)
    lowfd_src = tmp / "lots80.sdr"
    make_n_cold_vcs(lowfd_src, 80)
    lowfd_cache = tmp / "lowfd_cas"
    lowfd_env = dict(os.environ,
        SIDRA_CACHE_DIR=str(lowfd_cache), SIDRA_JOBSERVER_DIR=str(tmp / "lowfd_js"),
        SIDRA_MAX_GLOBAL_JOBS="1", SIDRA_JOBS="1", SIDRA_CACHE_NO_AUTO_GC="1",
    )
    lowfd_env.pop("XDG_CACHE_HOME", None)
    lowfd_env.pop("SIDRA_NO_CAS", None)
    r_fd64 = subprocess.run(
        [str(sidra_bin), "verify", "--no-project", "--json", "--solver", real_z3, str(lowfd_src)],
        cwd=tmp, env=lowfd_env, capture_output=True, text=True, timeout=90,
        preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_NOFILE, (64, max(64, resource.getrlimit(resource.RLIMIT_NOFILE)[1]))),
    )
    assert r_fd64.returncode == 0, f"R2 P1-1 regression at ulimit -n 64 (80 VCs):\n{r_fd64.stdout}\n{r_fd64.stderr}"
    d_fd64 = json.loads(r_fd64.stdout)
    assert d_fd64["ok"] is True and d_fd64["proved"] == 80 and d_fd64["failed"] == 0, d_fd64

    # (i-b) Low-fd ulimit -n 64 with DEFAULT multi-worker parallelism (unset SIDRA_JOBS & SIDRA_MAX_GLOBAL_JOBS)
    #       3 consecutive fresh cold roots with real Z3 must ALL pass with zero EMFILE!
    for run_idx in range(3):
        def_cache = tmp / f"lowfd_def_cas_{run_idx}"
        def_js = tmp / f"lowfd_def_js_{run_idx}"
        def_env = dict(os.environ,
            SIDRA_CACHE_DIR=str(def_cache), SIDRA_JOBSERVER_DIR=str(def_js),
            SIDRA_CACHE_NO_AUTO_GC="1",
        )
        for k in ("XDG_CACHE_HOME", "SIDRA_NO_CAS", "SIDRA_JOBS", "SIDRA_MAX_GLOBAL_JOBS"):
            def_env.pop(k, None)
        r_fd64_def = subprocess.run(
            [str(sidra_bin), "verify", "--no-project", "--json", "--solver", real_z3, str(lowfd_src)],
            cwd=tmp, env=def_env, capture_output=True, text=True, timeout=90,
            preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_NOFILE, (64, max(64, resource.getrlimit(resource.RLIMIT_NOFILE)[1]))),
        )
        assert r_fd64_def.returncode == 0, (
            f"Final P1 regression at ulimit -n 64 default-parallel run {run_idx + 1}/3:\n"
            f"{r_fd64_def.stdout}\n{r_fd64_def.stderr}"
        )
        d_fd64_def = json.loads(r_fd64_def.stdout)
        assert d_fd64_def["ok"] is True and d_fd64_def["proved"] == 80 and d_fd64_def["failed"] == 0, d_fd64_def

    # (i-c) ulimit -n 94 with SIDRA_JOBS=12, SIDRA_MAX_GLOBAL_JOBS=12, 80 cold VCs x3 (real Z3)
    for run_idx in range(3):
        r94_env = dict(os.environ,
            SIDRA_CACHE_DIR=str(tmp / f"lowfd94_12_cas_{run_idx}"),
            SIDRA_JOBSERVER_DIR=str(tmp / f"lowfd94_12_js_{run_idx}"),
            SIDRA_JOBS="12",
            SIDRA_MAX_GLOBAL_JOBS="12",
            SIDRA_CACHE_NO_AUTO_GC="1",
        )
        for k in ("XDG_CACHE_HOME", "SIDRA_NO_CAS"):
            r94_env.pop(k, None)
        r_fd94_12 = subprocess.run(
            [str(sidra_bin), "verify", "--no-project", "--json", "--solver", real_z3, str(lowfd_src)],
            cwd=tmp, env=r94_env, capture_output=True, text=True, timeout=90,
            preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_NOFILE, (94, max(94, resource.getrlimit(resource.RLIMIT_NOFILE)[1]))),
        )
        assert r_fd94_12.returncode == 0, (
            f"Final FD-budget regression at ulimit -n 94 (JOBS=12, SLOTS=12) run {run_idx + 1}/3:\n"
            f"{r_fd94_12.stdout}\n{r_fd94_12.stderr}"
        )
        d_fd94_12 = json.loads(r_fd94_12.stdout)
        assert d_fd94_12["ok"] is True and d_fd94_12["proved"] == 80 and d_fd94_12["failed"] == 0, d_fd94_12

    # (ii) macOS default ulimit -n 256 with 300 distinct cold VCs (single worker, single global slot)
    lots300_src = tmp / "lots300.sdr"
    make_n_cold_vcs(lots300_src, 300)
    lots300_cache = tmp / "lots300_cas"
    lots300_env = dict(os.environ,
        SIDRA_CACHE_DIR=str(lots300_cache), SIDRA_JOBSERVER_DIR=str(tmp / "lots300_js"),
        SIDRA_MAX_GLOBAL_JOBS="1", SIDRA_JOBS="1", SIDRA_CACHE_NO_AUTO_GC="1",
    )
    lots300_env.pop("XDG_CACHE_HOME", None)
    lots300_env.pop("SIDRA_NO_CAS", None)
    r_fd256 = subprocess.run(
        [str(sidra_bin), "verify", "--no-project", "--json", "--solver", real_z3, str(lots300_src)],
        cwd=tmp, env=lots300_env, capture_output=True, text=True, timeout=120,
        preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_NOFILE, (256, max(256, resource.getrlimit(resource.RLIMIT_NOFILE)[1]))),
    )
    assert r_fd256.returncode == 0, f"R2 P1-1 regression at ulimit -n 256 (300 VCs):\n{r_fd256.stdout}\n{r_fd256.stderr}"
    d_fd256 = json.loads(r_fd256.stdout)
    assert d_fd256["ok"] is True and d_fd256["proved"] == 300 and d_fd256["failed"] == 0, d_fd256

    # (iii) Same-wave duplicate proof key (repeat2.sdr pattern) -> exact 1 check-sat!
    rep_src = tmp / "repeat2.sdr"
    rep_src.write_text(
        "pub verified def a(): Int\n    ensures r -> r == 1\n= 1\n"
        "pub verified def b(): Int\n    ensures r -> r == 1\n= 1\n"
        "def main(): Void = ()\n",
        encoding="utf-8",
    )
    rep_logs = tmp / "rep_z3_logs"
    rep_logs.mkdir()
    rep_cache = tmp / "rep_cas"
    rep_env = dict(os.environ,
        SIDRA_CACHE_DIR=str(rep_cache), SIDRA_JOBSERVER_DIR=str(tmp / "rep_js"),
        SIDRA_MAX_GLOBAL_JOBS="1", SIDRA_JOBS="1", SIDRA_CACHE_NO_AUTO_GC="1",
        Z3_LOG_DIR=str(rep_logs), Z3_DELAY_SEC="0.0",
    )
    rep_env.pop("XDG_CACHE_HOME", None)
    rep_env.pop("SIDRA_NO_CAS", None)
    r_rep = run_cmd([str(sidra_bin), "verify", "--no-project", "--json", "--solver", str(z3_spy), str(rep_src)], cwd=tmp, env=rep_env)
    d_rep = json.loads(r_rep.stdout)
    rep_checks = count_z3_checks(rep_logs)
    assert d_rep["ok"] is True and d_rep["proved"] == 2 and rep_checks == 1, \
        f"Same-wave duplicate proof key must solve once: proved={d_rep['proved']}, checks={rep_checks}"

    print(
        f"PASS [verify_global_cas_single_flight]: 4-dir cold checks={vcold_checks}/8, "
        f"mixed JOBS=1/2 checks={mixed_checks}/8, 5th-dir warm=0 ({dt_vwarm * 1000:.1f}ms), 1-fn edit=1, "
        f"low-fd(64/80, 94/80@12 & 256/300) OK, same-wave dup checks={rep_checks}/1"
    )

    # =========================================================================
    # 3. P1-3 Regression: Unified Verify Root (Alias Isolation) + Pure-Verify Two-Tier GC
    # =========================================================================
    p13_home = tmp / "p13_home"
    p13_sh = p13_home / ".sidra"
    p13_spec = vwts[0] / "spec.sdr"

    def p13_env(override_cache_dir=None):
        e = dict(os.environ)
        e["HOME"] = str(p13_home)
        e["SIDRA_HOME"] = str(p13_sh)
        e["SIDRA_CACHE_NO_AUTO_GC"] = "1"
        e.pop("XDG_CACHE_HOME", None)
        e.pop("SIDRA_NO_CAS", None)
        if override_cache_dir is not None:
            e["SIDRA_CACHE_DIR"] = str(override_cache_dir)
        else:
            e.pop("SIDRA_CACHE_DIR", None)
        return e

    # 3a. Alias isolation: SIDRA_CACHE_DIR = $SIDRA_HOME/cache/build vs default $SIDRA_HOME/cache/verify
    alias_build_dir = p13_sh / "cache" / "build"
    run_cmd([str(sidra_bin), "verify", "--no-project", "--json", "--solver", real_z3, str(p13_spec)], env=p13_env(alias_build_dir))
    alias_proofs = list((alias_build_dir / "verify").rglob("*.proved"))
    assert len(alias_proofs) == 8, f"expected 8 proofs in alias build/verify, got {len(alias_proofs)}"
    st_alias = run_cmd([str(sidra_bin), "cache", "status"], env=p13_env(alias_build_dir)).stdout
    assert "verify: 8 files" in st_alias, f"P1-3 regression: status missed alias verify dir:\n{st_alias}"

    # Populate default $SIDRA_HOME/cache/verify (unset SIDRA_CACHE_DIR)
    run_cmd([str(sidra_bin), "verify", "--no-project", "--json", "--solver", real_z3, str(p13_spec)], env=p13_env(None))
    default_proofs = list((p13_sh / "cache" / "verify").rglob("*.proved"))
    assert len(default_proofs) == 8, f"expected 8 proofs in default cache/verify, got {len(default_proofs)}"

    # Running `cache clean --verify` with SIDRA_CACHE_DIR=$SIDRA_HOME/cache/build must clean ONLY alias dir, preserving default!
    run_cmd([str(sidra_bin), "cache", "clean", "--verify"], env=p13_env(alias_build_dir))
    assert len(list((alias_build_dir / "verify").rglob("*.proved")) if (alias_build_dir / "verify").exists() else []) == 0, \
        "P1-3 regression: clean --verify did not clean explicit alias dir"
    assert len(list((p13_sh / "cache" / "verify").rglob("*.proved"))) == 8, \
        "P1-3 regression: clean --verify under alias SIDRA_CACHE_DIR wiped default cache/verify!"

    # 3b. Pure-verify (NO `build/` directory exists!): Tier-2 `--max-age 1s` AND Tier-3 `--max-mb 1` must both reclaim!
    pv_home = tmp / "pure_verify_home"
    pv_sh = pv_home / ".sidra"
    pv_env = dict(os.environ, HOME=str(pv_home), SIDRA_HOME=str(pv_sh), SIDRA_CACHE_NO_AUTO_GC="1")
    pv_env.pop("XDG_CACHE_HOME", None)
    pv_env.pop("SIDRA_CACHE_DIR", None)
    pv_env.pop("SIDRA_NO_CAS", None)
    run_cmd([str(sidra_bin), "verify", "--no-project", "--json", "--solver", real_z3, str(p13_spec)], env=pv_env)
    assert not (pv_sh / "cache" / "build").exists(), "pure verify must not require build/ directory"
    pv_proofs = list((pv_sh / "cache" / "verify").rglob("*.proved"))
    assert len(pv_proofs) == 8
    old_t = time.time() - 15.0
    for pf in pv_proofs:
        os.utime(pf, (old_t, old_t))
    run_cmd([str(sidra_bin), "cache", "gc", "--max-age", "1s"], env=pv_env)
    rem_t2 = list((pv_sh / "cache" / "verify").rglob("*.proved")) if (pv_sh / "cache" / "verify").exists() else []
    assert len(rem_t2) == 0, f"P1-3 regression: pure-verify Tier-2 GC left {len(rem_t2)} expired proofs!"

    # Tier-3 `--max-mb 1` without any `build/` directory
    t3_dir = pv_sh / "cache" / "verify" / "aa"
    t3_dir.mkdir(parents=True, exist_ok=True)
    f_old = t3_dir / ("a" * 64 + ".proved")
    f_new = t3_dir / ("b" * 64 + ".proved")
    f_old.write_bytes(b"x" * 700_000)
    f_new.write_bytes(b"y" * 700_000)
    os.utime(f_old, (time.time() - 120, time.time() - 120))
    run_cmd([str(sidra_bin), "cache", "gc", "--max-mb", "1"], env=pv_env)
    assert not f_old.exists() and f_new.exists(), "P1-3 regression: pure-verify Tier-3 watermark failed to evict oldest entry!"
    print("PASS [verify_root_and_pure_verify_gc]: alias isolation, pure-verify Tier-2 TTL & Tier-3 --max-mb OK")

    # =========================================================================
    # 4. Machine-Global Jobserver: 6 Procs @ Cap=4 + SIGKILL Instant Slot Free + P1-1 Nested & 3-Lock Tests
    # =========================================================================
    js_dir = tmp / "js_stress"
    js_state = tmp / "js_conc_state.json"
    js_lock = tmp / "js_conc.lock"
    js_state.write_text('{"active": 0, "max": 0, "total": 0}', encoding="utf-8")

    z3_meter = tmp / "z3-meter"
    z3_meter.write_text(
        f"#!{sys.executable}\n"
        f"import fcntl, json, os, pathlib, subprocess, sys, time\n"
        f"if '--version' in sys.argv:\n"
        f"    r = subprocess.run(['{real_z3}', '--version'], capture_output=True, text=True)\n"
        f"    sys.stdout.write(r.stdout)\n"
        f"    sys.exit(r.returncode)\n"
        f"mode = os.environ.get('METER_MODE', 'normal')\n"
        f"if mode == 'hang':\n"
        f"    marker_dir = pathlib.Path(os.environ['HANG_MARKER_DIR'])\n"
        f"    (marker_dir / f'alive_{{os.getpid()}}').write_text(str(os.getpid()))\n"
        f"    time.sleep(30)\n"
        f"    sys.exit(0)\n"
        f"lock_p = os.environ['JS_LOCK']\n"
        f"state_p = pathlib.Path(os.environ['JS_STATE'])\n"
        f"def bump(delta):\n"
        f"    with open(lock_p, 'a+') as lf:\n"
        f"        fcntl.flock(lf.fileno(), fcntl.LOCK_EX)\n"
        f"        st = json.loads(state_p.read_text(encoding='utf-8'))\n"
        f"        st['active'] += delta\n"
        f"        if delta > 0:\n"
        f"            st['total'] += 1\n"
        f"            if st['active'] > st['max']:\n"
        f"                st['max'] = st['active']\n"
        f"        state_p.write_text(json.dumps(st), encoding='utf-8')\n"
        f"        fcntl.flock(lf.fileno(), fcntl.LOCK_UN)\n"
        f"bump(1)\n"
        f"try:\n"
        f"    time.sleep(float(os.environ.get('METER_SLEEP', '0.20')))\n"
        f"    r = subprocess.run(['{real_z3}', *sys.argv[1:]])\n"
        f"    rc = r.returncode\n"
        f"finally:\n"
        f"    bump(-1)\n"
        f"sys.exit(rc)\n",
        encoding="utf-8",
    )
    z3_meter.chmod(0o755)

    js_src = tmp / "js_spec.sdr"
    make_verify_source(js_src)

    def run_js_worker(idx: int):
        env = dict(os.environ)
        env["SIDRA_JOBSERVER_DIR"] = str(js_dir)
        env["SIDRA_MAX_GLOBAL_JOBS"] = "4"
        env["SIDRA_JOBS"] = "4"
        env["JS_LOCK"] = str(js_lock)
        env["JS_STATE"] = str(js_state)
        env["METER_MODE"] = "normal"
        r = run_cmd(
            [str(sidra_bin), "verify", "--no-project", "--no-cache", "--json", "--solver", str(z3_meter), str(js_src)],
            cwd=tmp,
            env=env,
            timeout=90,
        )
        d = json.loads(r.stdout)
        assert d["ok"] is True and d["proved"] == 8, d
        return d

    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        for f in [pool.submit(run_js_worker, i) for i in range(6)]:
            f.result()

    st = json.loads(js_state.read_text(encoding="utf-8"))
    assert st["active"] == 0 and st["max"] <= 4 and st["max"] >= 2 and st["total"] == 24, f"unexpected cap stats: {st}"

    # 4b. SIGKILL slot recovery + direct flock slot availability check
    js_kill_dir = tmp / "js_kill"
    hang_markers = tmp / "hang_markers"
    hang_markers.mkdir()
    hang_env = dict(os.environ)
    hang_env["SIDRA_JOBSERVER_DIR"] = str(js_kill_dir)
    hang_env["SIDRA_MAX_GLOBAL_JOBS"] = "2"
    hang_env["SIDRA_JOBS"] = "1"
    hang_env["METER_MODE"] = "hang"
    hang_env["HANG_MARKER_DIR"] = str(hang_markers)

    procs = [
        subprocess.Popen(
            [str(sidra_bin), "verify", "--no-project", "--no-cache", "--json", "--solver", str(z3_meter), str(js_src)],
            cwd=tmp, env=hang_env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True,
        )
        for _ in range(2)
    ]
    deadline = time.monotonic() + 15.0
    while len(list(hang_markers.glob("alive_*"))) < 2 and time.monotonic() < deadline:
        time.sleep(0.05)
    assert len(list(hang_markers.glob("alive_*"))) == 2
    assert not try_probe_slot_free(js_kill_dir / "slot_0.lock") and not try_probe_slot_free(js_kill_dir / "slot_1.lock")

    for p in procs:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    for p in procs:
        p.wait(timeout=5)

    # Immediately verify BOTH physical slot files are free after SIGKILL
    assert try_probe_slot_free(js_kill_dir / "slot_0.lock") and try_probe_slot_free(js_kill_dir / "slot_1.lock"), \
        "slot locks were not released immediately by OS kernel after SIGKILL"

    t_rec0 = time.monotonic()
    rec_env = dict(os.environ, SIDRA_JOBSERVER_DIR=str(js_kill_dir), SIDRA_MAX_GLOBAL_JOBS="2", SIDRA_JOBS="1",
                   Z3_LOG_DIR=str(z3_log_dir), Z3_DELAY_SEC="0.0")
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        for f in [
            pool.submit(run_cmd, [str(sidra_bin), "verify", "--no-project", "--no-cache", "--json", "--solver", str(z3_spy), str(js_src)], tmp, rec_env, True, 30)
            for _ in range(2)
        ]:
            assert json.loads(f.result().stdout)["ok"] is True
    dt_rec = time.monotonic() - t_rec0
    assert dt_rec < 15.0

    # 4c. P1-1a: 2 slots, SIDRA_JOBS=2, `sidra test -j 2 --timeout 10` where 2 tests each run `sidra verify --no-cache` with 2 batches -> ZERO DEADLOCK!
    p11_dir = tmp / "p11_nested"
    p11_dir.mkdir()
    p11_js = tmp / "p11_js"
    (p11_dir / "sidra.toml").write_text('name = "p11_nest"\nversion = "0.1.0"\n', encoding="utf-8")
    (p11_dir / "tests").mkdir()
    (p11_dir / "tests" / "nested.sdr").write_text(
        "use sys.proc.{command, run, Exited}\n"
        "use sys.env.getEnv\n"
        "def runChildVerify(): Void = {\n"
        "    let sidra = getEnv(\"P11_SIDRA\") ?? \"\";\n"
        "    let spec = getEnv(\"P11_SPEC\") ?? \"\";\n"
        "    let solver = getEnv(\"P11_SOLVER\") ?? \"\";\n"
        "    match run(command(sidra, [\"verify\", \"--no-project\", \"--no-cache\", \"--solver\", solver, spec])) {\n"
        "        Ok(out) -> assert(out.status == Exited(0)),\n"
        "        Err(_) -> assert(false),\n"
        "    }\n"
        "}\n"
        "def test_nested_a(): Void = runChildVerify()\n"
        "def test_nested_b(): Void = runChildVerify()\n",
        encoding="utf-8",
    )
    p11_env = dict(os.environ,
        SIDRA_JOBSERVER_DIR=str(p11_js), SIDRA_MAX_GLOBAL_JOBS="2", SIDRA_JOBS="2",
        SIDRA_CACHE_DIR=str(tmp / "p11_cache"), SIDRA_CACHE_NO_AUTO_GC="1",
        P11_SIDRA=str(sidra_bin), P11_SPEC=str(js_src), P11_SOLVER=real_z3,
    )
    run_cmd([str(sidra_bin), "test", "-j", "2", "--timeout", "15", "--runtime", str(sidra_rt)], cwd=p11_dir, env=p11_env, timeout=45)

    # 4d. P1-1b: 1 slot, single test spawns 2 parallel child `sidra verify --no-cache` -> strict max_concurrent == 1 (ZERO over-subscription!)
    p11b_state = tmp / "p11b_state.json"
    p11b_lock = tmp / "p11b_conc.lock"
    p11b_state.write_text('{"active": 0, "max": 0, "total": 0}', encoding="utf-8")
    p11b_dir = tmp / "p11b_oversub"
    p11b_dir.mkdir()
    (p11b_dir / "sidra.toml").write_text('name = "p11b_os"\nversion = "0.1.0"\n', encoding="utf-8")
    (p11b_dir / "tests").mkdir()
    (p11b_dir / "tests" / "par_child.sdr").write_text(
        "use sys.proc.{command, spawn, childWait, Exited}\n"
        "use sys.env.getEnv\n"
        "def test_two_children_one_slot(): Void = {\n"
        "    let sidra = getEnv(\"P11_SIDRA\") ?? \"\";\n"
        "    let spec = getEnv(\"P11_SPEC\") ?? \"\";\n"
        "    let solver = getEnv(\"P11_SOLVER\") ?? \"\";\n"
        "    let cmd = command(sidra, [\"verify\", \"--no-project\", \"--no-cache\", \"--solver\", solver, spec]);\n"
        "    match (spawn(cmd), spawn(cmd)) {\n"
        "        (Ok(c1), Ok(c2)) -> {\n"
        "            match (childWait(c1), childWait(c2)) {\n"
        "                (Ok(Exited(0)), Ok(Exited(0))) -> (),\n"
        "                _ -> assert(false),\n"
        "            }\n"
        "        },\n"
        "        _ -> assert(false),\n"
        "    }\n"
        "}\n",
        encoding="utf-8",
    )
    p11b_env = dict(os.environ,
        SIDRA_JOBSERVER_DIR=str(tmp / "p11b_js"), SIDRA_MAX_GLOBAL_JOBS="1", SIDRA_JOBS="1",
        SIDRA_CACHE_DIR=str(tmp / "p11b_cache"), SIDRA_CACHE_NO_AUTO_GC="1",
        JS_LOCK=str(p11b_lock), JS_STATE=str(p11b_state), METER_MODE="normal", METER_SLEEP="0.25",
        P11_SIDRA=str(sidra_bin), P11_SPEC=str(js_src), P11_SOLVER=str(z3_meter),
    )
    run_cmd([str(sidra_bin), "test", "-j", "1", "--timeout", "20", "--runtime", str(sidra_rt)], cwd=p11b_dir, env=p11b_env, timeout=45)
    st11b = json.loads(p11b_state.read_text(encoding="utf-8"))
    assert st11b["max"] == 1 and st11b["total"] == 2 and st11b["active"] == 0, f"P1-1b over-subscription under 1 slot: {st11b}"

    # 4e. P1-1c: 1 slot, running test invokes `sidra cache clean --verify` concurrently with external cold `sidra build` -> ZERO 3-lock deadlock!
    p11c_cache = tmp / "p11c_cache"
    p11c_js = tmp / "p11c_js"
    p11c_test_dir = tmp / "p11c_test"
    p11c_test_dir.mkdir()
    (p11c_test_dir / "sidra.toml").write_text('name = "p11c_t"\nversion = "0.1.0"\n', encoding="utf-8")
    (p11c_test_dir / "tests").mkdir()
    (p11c_test_dir / "tests" / "clean_test.sdr").write_text(
        "use sys.proc.{command, run, Exited}\n"
        "use sys.env.getEnv\n"
        "def test_clean_under_1slot(): Void = {\n"
        "    let sidra = getEnv(\"P11_SIDRA\") ?? \"\";\n"
        "    match run(command(sidra, [\"cache\", \"clean\", \"--verify\"])) {\n"
        "        Ok(out) -> assert(out.status == Exited(0)),\n"
        "        Err(_) -> assert(false),\n"
        "    }\n"
        "}\n",
        encoding="utf-8",
    )
    p11c_build_dir = tmp / "p11c_build"
    make_multi_mod_project(p11c_build_dir)
    p11c_env = dict(os.environ,
        SIDRA_CACHE_DIR=str(p11c_cache), SIDRA_JOBSERVER_DIR=str(p11c_js),
        SIDRA_MAX_GLOBAL_JOBS="1", SIDRA_JOBS="1", SIDRA_CACHE_NO_AUTO_GC="1",
        P11_SIDRA=str(sidra_bin),
    )
    # Pre-compile the test binary once so both test execution & external cold build overlap cleanly
    run_cmd([str(sidra_bin), "test", "--no-run", "--runtime", str(sidra_rt)], cwd=p11c_test_dir, env=p11c_env)
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        ft = pool.submit(run_cmd, [str(sidra_bin), "test", "-j", "1", "--timeout", "15", "--runtime", str(sidra_rt)], p11c_test_dir, p11c_env, True, 30)
        fb = pool.submit(run_cmd, [str(sidra_bin), "build", "--release", "--runtime", str(sidra_rt), "-o", str(p11c_build_dir / "out")], p11c_build_dir, p11c_env, True, 30)
        ft.result()
        fb.result()

    print(
        f"PASS [global_jobserver_stress]: 6 procs @ cap=4 -> max={st['max']} (total={st['total']}), "
        f"SIGKILL 2-slot instant recovery ({dt_rec:.2f}s), P1-1 nested/1-slot/3-lock all OK"
    )

    # =========================================================================
    # 5. P1-2 Regression (macOS): Apple App Bundle Link Must Hold Jobserver Slot
    # =========================================================================
    if sys.platform == "darwin":
        ap_dir = tmp / "apple_probe_proj"
        (ap_dir / "src").mkdir(parents=True)
        (ap_dir / "sidra.toml").write_text(
            'name = "ap_probe"\nversion = "0.1.0"\nentry = "src/main.sdr"\n'
            '[target.macos-app]\nbundle_id = "com.sidra.approbe"\nmin_os = "14.0"\ncodesign = "none"\n',
            encoding="utf-8",
        )
        (ap_dir / "src" / "main.sdr").write_text('def main(): Void = printLn("ok")\n', encoding="utf-8")
        ap_js = tmp / "ap_js"
        ap_log = tmp / "ap_probe.log"
        ap_cc = tmp / "ap_clang_probe"
        ap_cc.write_text(
            f"#!{sys.executable}\n"
            f"import fcntl, os, pathlib, subprocess, sys\n"
            f"args = sys.argv[1:]\n"
            f"kind = 'compile' if '-c' in args else 'link'\n"
            f"slot = pathlib.Path(os.environ['SIDRA_JOBSERVER_DIR']) / 'slot_0.lock'\n"
            f"busy = False\n"
            f"if slot.exists():\n"
            f"    fd = os.open(str(slot), os.O_RDWR)\n"
            f"    try:\n"
            f"        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)\n"
            f"        fcntl.flock(fd, fcntl.LOCK_UN)\n"
            f"    except BlockingIOError:\n"
            f"        busy = True\n"
            f"    finally:\n"
            f"        os.close(fd)\n"
            f"with open(os.environ['AP_LOG'], 'a', encoding='utf-8') as f:\n"
            f"    f.write(f'{{kind}}={{busy}}\\n')\n"
            f"r = subprocess.run(['{real_cc}', *args])\n"
            f"sys.exit(r.returncode)\n",
            encoding="utf-8",
        )
        ap_cc.chmod(0o755)
        ap_env = dict(os.environ,
            CC=str(ap_cc), AP_LOG=str(ap_log),
            SIDRA_JOBSERVER_DIR=str(ap_js), SIDRA_MAX_GLOBAL_JOBS="1", SIDRA_JOBS="1",
        )
        run_cmd(
            [str(sidra_bin), "build", "--target", "macos-app", "--no-cache", "--runtime", str(sidra_rt), "-o", str(tmp / "ApProbe.app")],
            cwd=ap_dir, env=ap_env,
        )
        lines = [ln.strip() for ln in ap_log.read_text(encoding="utf-8").splitlines() if ln.strip()]
        assert "compile=True" in lines and "link=True" in lines, f"P1-2 regression: expected slot_0 busy during BOTH compile and link, got {lines}"
        print(f"PASS [apple_link_jobserver_probe]: macos-app slot_0 busy verified on compile & link ({lines})")

    # =========================================================================
    # 6. Wave 1: Cross-$HOME Jobserver Sharing via XDG_CACHE_HOME (+ Fallback Isolation)
    # =========================================================================
    w1_xdg = tmp / "w1_shared_xdg"
    w1_js_state = tmp / "w1_js_state.json"
    w1_js_lock = tmp / "w1_js.lock"
    w1_js_state.write_text('{"active": 0, "max": 0, "total": 0}', encoding="utf-8")

    def run_xdg_js_agent(idx: int):
        agent_home = tmp / f"w1_agent_home_{idx}"
        agent_home.mkdir(exist_ok=True)
        env = dict(os.environ)
        env["HOME"] = str(agent_home)
        env["SIDRA_HOME"] = str(agent_home / ".sidra")
        env["XDG_CACHE_HOME"] = str(w1_xdg)
        env.pop("SIDRA_JOBSERVER_DIR", None)
        env.pop("SIDRA_CACHE_DIR", None)
        env.pop("SIDRA_NO_CAS", None)
        env["SIDRA_MAX_GLOBAL_JOBS"] = "1"
        env["SIDRA_JOBS"] = "1"
        env["JS_LOCK"] = str(w1_js_lock)
        env["JS_STATE"] = str(w1_js_state)
        env["METER_MODE"] = "normal"
        env["METER_SLEEP"] = "0.22"
        r = run_cmd(
            [str(sidra_bin), "verify", "--no-project", "--no-cache", "--json", "--solver", str(z3_meter), str(js_src)],
            cwd=tmp, env=env, timeout=90,
        )
        d = json.loads(r.stdout)
        assert d["ok"] is True and d["proved"] == 8, d
        return agent_home

    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        ah0, ah1 = [f.result() for f in [pool.submit(run_xdg_js_agent, 0), pool.submit(run_xdg_js_agent, 1)]]
    w1_st = json.loads(w1_js_state.read_text(encoding="utf-8"))
    assert w1_st["max"] == 1 and w1_st["total"] == 2 and w1_st["active"] == 0, f"cross-HOME XDG jobserver over-subscribed: {w1_st}"
    assert (w1_xdg / "sidra" / "jobserver" / "slot_0.lock").is_file(), "expected slot_0.lock under $XDG_CACHE_HOME/sidra/jobserver"
    assert not (ah0 / ".sidra" / "jobserver").exists() and not (ah1 / ".sidra" / "jobserver").exists(), (
        "must not split jobserver into per-agent $SIDRA_HOME/jobserver when XDG_CACHE_HOME is set"
    )

    # Fallback without XDG_CACHE_HOME & without SIDRA_HOME -> $HOME/.cache/sidra/jobserver
    fb_home = tmp / "w1_fb_home"
    fb_home.mkdir()
    fb_env = dict(os.environ, HOME=str(fb_home), SIDRA_MAX_GLOBAL_JOBS="1", SIDRA_JOBS="1")
    for k in ("XDG_CACHE_HOME", "SIDRA_HOME", "SIDRA_JOBSERVER_DIR", "SIDRA_CACHE_DIR", "SIDRA_NO_CAS"):
        fb_env.pop(k, None)
    run_cmd([str(sidra_bin), "verify", "--no-project", "--no-cache", "--json", "--solver", real_z3, str(js_src)], cwd=tmp, env=fb_env)
    assert (fb_home / ".cache" / "sidra" / "jobserver" / "slot_0.lock").is_file(), "expected fallback slot_0.lock under $HOME/.cache/sidra/jobserver"
    assert not (fb_home / ".sidra" / "jobserver").exists(), "deprecated $HOME/.sidra/jobserver must not be created"
    print("PASS [w1_cross_home_jobserver_sharing]: XDG_CACHE_HOME/sidra/jobserver cap=1 across distinct HOMEs + ~/.cache fallback OK")

    # =========================================================================
    # 7. Wave 1: Same-Content Different-Path Binary Fingerprint Unification & Multi-Exe Liveness
    # =========================================================================
    fp_cache = tmp / "w1_fp_cache"
    fp_home = tmp / "w1_fp_home"
    copy_a = tmp / "w1_copy_a" / f"sidra{exe_ext}"
    copy_b = tmp / "w1_copy_b" / f"sidra{exe_ext}"
    copy_a.parent.mkdir()
    copy_b.parent.mkdir()
    shutil.copy2(sidra_bin, copy_a)
    shutil.copy2(sidra_bin, copy_b)
    fp_env = dict(os.environ, HOME=str(fp_home), SIDRA_HOME=str(fp_home / ".sidra"), SIDRA_CACHE_DIR=str(fp_cache),
                  SIDRA_CACHE_STATS="1", SIDRA_CACHE_NO_AUTO_GC="1")
    fp_env.pop("XDG_CACHE_HOME", None)
    fp_env.pop("SIDRA_NO_CAS", None)

    run_cmd([str(copy_a), "check"], cwd=wts[0], env=fp_env)
    r_copy_b = run_cmd([str(copy_b), "check"], cwd=wts[1], env=fp_env)
    assert "check=hit" in r_copy_b.stderr, f"byte-identical compiler at different path must hit check=hit: {r_copy_b.stderr}"
    fp_gens = [p for p in (fp_cache / "gen").iterdir() if p.is_dir() and p.name.startswith("g_")]
    assert len(fp_gens) == 1, f"byte-identical compiler copies must share 1 genId, got {fp_gens}"
    meta_txt = (fp_gens[0] / ".meta").read_text(encoding="utf-8")
    assert str(copy_a) in meta_txt and str(copy_b) in meta_txt, f".meta must track both paths:\n{meta_txt}"

    # Create a distinct-content compiler to inspect status/gc after deleting copy_a (must stay [live] via copy_b!)
    other_bin = tmp / "w1_other_bin" / f"sidra{exe_ext}"
    other_bin.parent.mkdir()
    shutil.copy2(sidra_bin, other_bin)
    if sys.platform == "darwin":
        subprocess.run(["codesign", "--force", "--sign", "-", "--identifier", "com.sidra.test.w1other", str(other_bin)], check=True, capture_output=True)
    else:
        with open(other_bin, "ab") as fh:
            fh.write(b"\n#SIDRA_TEST_W1_OTHER\n")
    copy_a.unlink()
    st_still_live = run_cmd([str(other_bin), "cache", "status"], env=fp_env).stdout
    assert "0 dead" in st_still_live and "[live]" in st_still_live, f"gen must stay [live] via copy_b after copy_a deleted:\n{st_still_live}"
    copy_b.unlink()
    st_now_dead = run_cmd([str(other_bin), "cache", "status"], env=fp_env).stdout
    assert "1 dead" in st_now_dead and "[dead]" in st_now_dead, f"gen must become [dead] once all copies deleted:\n{st_now_dead}"
    print("PASS [w1_content_fingerprint_unification]: same-content copies share 1 genId, hit check=hit & multi-exe liveness OK")

    # =========================================================================
    # 8. Wave 1: Cross-Different-Binary Shared `build/cgu/` Object Reuse
    # =========================================================================
    xb_cache = tmp / "w1_xbin_cache"
    xb_cc_logs = tmp / "w1_xbin_cc_logs"
    xb_cc_logs.mkdir()
    bin_x1 = tmp / "w1_xbin_1" / f"sidra{exe_ext}"
    bin_x2 = tmp / "w1_xbin_2" / f"sidra{exe_ext}"
    bin_x1.parent.mkdir()
    bin_x2.parent.mkdir()
    shutil.copy2(sidra_bin, bin_x1)
    shutil.copy2(sidra_bin, bin_x2)
    if sys.platform == "darwin":
        subprocess.run(["codesign", "--force", "--sign", "-", "--identifier", "com.sidra.test.w1x1", str(bin_x1)], check=True, capture_output=True)
        subprocess.run(["codesign", "--force", "--sign", "-", "--identifier", "com.sidra.test.w1x2", str(bin_x2)], check=True, capture_output=True)
    else:
        with open(bin_x1, "ab") as fh:
            fh.write(b"\n#SIDRA_TEST_W1_X1\n")
        with open(bin_x2, "ab") as fh:
            fh.write(b"\n#SIDRA_TEST_W1_X2\n")

    xb_env = dict(os.environ, SIDRA_CACHE_DIR=str(xb_cache), SIDRA_JOBSERVER_DIR=str(shared_js),
                  SIDRA_MAX_GLOBAL_JOBS="4", SIDRA_CACHE_STATS="1", SIDRA_CACHE_NO_AUTO_GC="1",
                  CC=str(cc_wrap), CC_LOG_DIR=str(xb_cc_logs))
    xb_env.pop("XDG_CACHE_HOME", None)
    xb_env.pop("SIDRA_NO_CAS", None)

    out_x1 = tmp / f"xbin_app1{exe_ext}"
    out_x2 = tmp / f"xbin_app2{exe_ext}"
    run_cmd([str(bin_x1), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(out_x1)], cwd=wts[0], env=xb_env)
    assert run_cmd([str(out_x1)], cwd=wts[0]).stdout.strip() == "640"
    assert len(list((xb_cache / "cgu").rglob("cgu_*.o"))) >= 4, "expected shared cgu_*.o files under build/cgu/"
    for p in xb_cc_logs.glob("cc_*.log"):
        p.unlink()

    r_x2 = run_cmd([str(bin_x2), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(out_x2)], cwd=wts[1], env=xb_env)
    assert run_cmd([str(out_x2)], cwd=wts[1]).stdout.strip() == "640"
    xb_gens = [p for p in (xb_cache / "gen").iterdir() if p.is_dir() and p.name.startswith("g_")]
    assert len(xb_gens) == 2, f"expected 2 distinct compiler gens for distinct binaries, got {xb_gens}"
    xb_cc_calls = len(list(xb_cc_logs.glob("cc_*.log")))
    assert xb_cc_calls == 0 and "cgu_miss=0" in r_x2.stderr, (
        f"different compiler binary emitting identical IR must hit shared build/cgu/ with 0 clang -c calls, got calls={xb_cc_calls}, stderr={r_x2.stderr}"
    )
    print("PASS [w1_cross_binary_cgu_reuse]: distinct compiler binaries (2 gens) reused 100% shared build/cgu/ objects (0 clang -c)")

    # =========================================================================
    # 9. Wave 1: `--contracts=check` Cross-Worktree Cache Hit + Relative-Path Diagnostic
    # =========================================================================
    cc_chk_cache = tmp / "w1_contracts_cache"
    cc_chk_logs = tmp / "w1_contracts_cc_logs"
    cc_chk_logs.mkdir()
    cwt_a = tmp / "w1_contracts_wt_a"
    cwt_b = tmp / "w1_contracts_wt_b"
    for cwt in (cwt_a, cwt_b):
        (cwt / "src").mkdir(parents=True)
        (cwt / "sidra.toml").write_text('name = "cchk_demo"\nversion = "0.1.0"\nentry = "src/main.sdr"\n', encoding="utf-8")
        (cwt / "src" / "lib.sdr").write_text(
            "pub def requirePos(x: Int): Int\n"
            "    requires x > 0\n"
            "= x + 1\n",
            encoding="utf-8",
        )
        (cwt / "src" / "main.sdr").write_text(
            "use sys.env.getEnv\n"
            "use std.str.intToStr\n"
            "use lib.requirePos\n"
            "def main(): Void = {\n"
            "    let x = match getEnv(\"FAIL_CONTRACT\") { Some(\"1\") -> -5, _ -> 10 };\n"
            "    printLn(intToStr(requirePos(x)))\n"
            "}\n",
            encoding="utf-8",
        )

    cchk_env = dict(os.environ, SIDRA_CACHE_DIR=str(cc_chk_cache), SIDRA_JOBSERVER_DIR=str(shared_js),
                    SIDRA_MAX_GLOBAL_JOBS="4", SIDRA_CACHE_STATS="1", SIDRA_CACHE_NO_AUTO_GC="1",
                    CC=str(cc_wrap), CC_LOG_DIR=str(cc_chk_logs))
    cchk_env.pop("XDG_CACHE_HOME", None)
    cchk_env.pop("SIDRA_NO_CAS", None)

    cbin_a = cwt_a / f"cchk_a{exe_ext}"
    cbin_b = cwt_b / f"cchk_b{exe_ext}"
    run_cmd([str(sidra_bin), "build", "--dev", "--contracts=check", "--runtime", str(sidra_rt), "-o", str(cbin_a)], cwd=cwt_a, env=cchk_env)
    assert run_cmd([str(cbin_a)], cwd=cwt_a).stdout.strip() == "11"
    for p in cc_chk_logs.glob("cc_*.log"):
        p.unlink()

    r_cwt_b = run_cmd([str(sidra_bin), "build", "--dev", "--contracts=check", "--runtime", str(sidra_rt), "-o", str(cbin_b)], cwd=cwt_b, env=cchk_env)
    assert run_cmd([str(cbin_b)], cwd=cwt_b).stdout.strip() == "11"
    cchk_calls = len(list(cc_chk_logs.glob("cc_*.log")))
    assert cchk_calls == 0 and "cgu_miss=0" in r_cwt_b.stderr and "dev_fast_hit=1" in r_cwt_b.stderr, (
        f"--contracts=check cross-worktree must hit dev_fast_hit=1 & 0 clang -c calls, got calls={cchk_calls}, stderr={r_cwt_b.stderr}"
    )
    r_fail_b = run_cmd([str(cbin_b)], cwd=cwt_b, env=dict(os.environ, FAIL_CONTRACT="1"), check=False)
    diag_txt = r_fail_b.stdout + r_fail_b.stderr
    assert r_fail_b.returncode != 0 and "Contract error: requires violated at src/lib.sdr:2:" in diag_txt, (
        f"expected relative-path contract diagnostic, got rc={r_fail_b.returncode}: {diag_txt!r}"
    )
    assert str(cwt_a) not in diag_txt and cwt_a.name not in diag_txt, (
        f"contract diagnostic leaked sibling worktree absolute path: {diag_txt!r}"
    )
    print("PASS [w1_contracts_check_cross_wt]: --contracts=check cross-wt dev_fast_hit=1, 0 clang -c & relative src/lib.sdr:2 diagnostic OK")

    # =========================================================================
    # 10. R1 P1-1: Shared `build/cgu/` Isolation Under `CCC_OVERRIDE_OPTIONS` (Both Directions)
    # =========================================================================
    env_iso_cache = tmp / "r1_p1_1_cache"
    env_iso_proj = tmp / "r1_p1_1_proj"
    (env_iso_proj / "src").mkdir(parents=True)
    (env_iso_proj / "sidra.toml").write_text('name = "p1_1_env"\nversion = "0.1.0"\nentry = "src/main.sdr"\n', encoding="utf-8")
    (env_iso_proj / "src" / "main.sdr").write_text('def main(): Void = printLn("ok")\n', encoding="utf-8")

    # Direction A->B: compiler bin_x1 builds with CCC_OVERRIDE_OPTIONS=+-fsanitize=address,
    # then distinct compiler bin_x2 builds WITHOUT it sharing the same SIDRA_CACHE_DIR.
    base_p11_env = dict(os.environ,
        SIDRA_CACHE_DIR=str(env_iso_cache), SIDRA_JOBSERVER_DIR=str(shared_js),
        SIDRA_LTO="0", SIDRA_CACHE_STATS="1", SIDRA_CACHE_NO_AUTO_GC="1",
        CC=real_cc,
    )
    for k in ("XDG_CACHE_HOME", "SIDRA_NO_CAS", "CCC_OVERRIDE_OPTIONS", "CFLAGS", "LDFLAGS"):
        base_p11_env.pop(k, None)

    asan_env = dict(base_p11_env, CCC_OVERRIDE_OPTIONS="+-fsanitize=address")
    out_asan_1 = tmp / f"p11_asan_1{exe_ext}"
    r_asan_1 = run_cmd([str(bin_x1), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(out_asan_1)], cwd=env_iso_proj, env=asan_env, check=False)
    if r_asan_1.returncode == 0:
        assert run_cmd([str(out_asan_1)], cwd=env_iso_proj).stdout.strip() == "ok"
        assert not (env_iso_cache / "cgu").exists() or not any((env_iso_cache / "cgu").rglob("cgu_*.o")), (
            "P1-1: build with CCC_OVERRIDE_OPTIONS must NOT publish objects into shared build/cgu/!"
        )
        out_norm = tmp / f"p11_norm{exe_ext}"
        r_norm = run_cmd([str(bin_x2), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(out_norm)], cwd=env_iso_proj, env=base_p11_env)
        assert run_cmd([str(out_norm)], cwd=env_iso_proj).stdout.strip() == "ok"
        assert "cgu_hit=0" in r_norm.stderr, f"P1-1: normal build unexpectedly hit ASan CGU: {r_norm.stderr}"

        # Direction B->A: now build/cgu/ is populated with normal objects; running with CCC_OVERRIDE_OPTIONS must NOT reuse them
        out_asan_2 = tmp / f"p11_asan_2{exe_ext}"
        r_asan_2 = run_cmd([str(bin_x1), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(out_asan_2)], cwd=env_iso_proj, env=asan_env)
        assert "cgu_hit=0" in r_asan_2.stderr and "dev_fast_hit=1" not in r_asan_2.stderr, (
            f"P1-1: CCC_OVERRIDE_OPTIONS build unexpectedly reused normal cached objects: {r_asan_2.stderr}"
        )
        assert run_cmd([str(out_asan_2)], cwd=env_iso_proj).stdout.strip() == "ok"
        print("PASS [r1_p1_1_backend_env_isolation]: CCC_OVERRIDE_OPTIONS isolated in both A->B and B->A directions")
    else:
        # Fallback if host CC lacks ASan runtime (e.g. non-clang): test with harmless -D override or dummy CCC_OVERRIDE_OPTIONS
        ov_env = dict(base_p11_env, CCC_OVERRIDE_OPTIONS="+-D_SIDRA_TEST_OV=1")
        out_ov = tmp / f"p11_ov{exe_ext}"
        r_ov = run_cmd([str(bin_x1), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(out_ov)], cwd=env_iso_proj, env=ov_env)
        assert "cgu_hit=0" in r_ov.stderr
        assert not (env_iso_cache / "cgu").exists() or not any((env_iso_cache / "cgu").rglob("cgu_*.o"))
        print("PASS [r1_p1_1_backend_env_isolation]: CCC_OVERRIDE_OPTIONS fail-closed isolation verified")

    # =========================================================================
    # 11. R1 P1-2 & P2-1: 8-Way Concurrent `.meta` Zero Lost Updates + Protected Installed Path + Byte Cap
    # =========================================================================
    import threading
    for rnd in range(3):
        c8_cache = tmp / f"r1_p1_2_conc_{rnd}"
        c8_home = tmp / f"r1_p1_2_home_{rnd}"
        c8_bins = []
        for idx in range(8):
            bp = tmp / f"r1_p1_2_c{rnd}_{idx}" / f"sidra{exe_ext}"
            bp.parent.mkdir()
            shutil.copy2(sidra_bin, bp)
            c8_bins.append(bp)
        barrier = threading.Barrier(8)
        c8_env = dict(os.environ, HOME=str(c8_home), SIDRA_HOME=str(c8_home / ".sidra"),
                      SIDRA_CACHE_DIR=str(c8_cache), SIDRA_CACHE_NO_AUTO_GC="1")
        c8_env.pop("XDG_CACHE_HOME", None)
        c8_env.pop("SIDRA_NO_CAS", None)

        def run_c8(bp: Path):
            barrier.wait()
            run_cmd([str(bp), "check"], cwd=wts[0], env=c8_env)

        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
            for f in [pool.submit(run_c8, bp) for bp in c8_bins]:
                f.result()

        c8_gens = [p for p in (c8_cache / "gen").iterdir() if p.is_dir() and p.name.startswith("g_")]
        assert len(c8_gens) == 1, f"round {rnd}: expected 1 shared gen, got {c8_gens}"
        meta_lines = (c8_gens[0] / ".meta").read_text(encoding="utf-8").splitlines()
        recorded = {ln.split("\t", 1)[1] for ln in meta_lines if ln.startswith("exe\t")}
        for bp in c8_bins:
            assert str(bp) in recorded, f"P1-2 concurrent round {rnd}: lost path {bp} in .meta (recorded {len(recorded)}/8)"

    # (11b) Installed path protection against 18 temporary non-installed copies
    inst_home = tmp / "r1_p1_2_inst_home"
    inst_cache = tmp / "r1_p1_2_inst_cache"
    inst_bin = inst_home / ".sidra" / "bin" / f"sidra{exe_ext}"
    inst_bin.parent.mkdir(parents=True)
    shutil.copy2(sidra_bin, inst_bin)
    inst_env = dict(os.environ, HOME=str(inst_home), SIDRA_HOME=str(inst_home / ".sidra"),
                    SIDRA_CACHE_DIR=str(inst_cache), SIDRA_CACHE_NO_AUTO_GC="1",
                    SIDRA_CACHE_GEN_GRACE_SECS="0")
    inst_env.pop("XDG_CACHE_HOME", None)
    inst_env.pop("SIDRA_NO_CAS", None)
    run_cmd([str(inst_bin), "check"], cwd=wts[0], env=inst_env)

    temp_copies = []
    for k in range(18):
        # Also test moderately long directory paths (~160 chars) for P2-1 byte-cap readability
        tp = tmp / f"r1_p1_2_tmp_{k:02d}_{'x' * 120}" / f"sidra{exe_ext}"
        tp.parent.mkdir(parents=True)
        shutil.copy2(sidra_bin, tp)
        temp_copies.append(tp)
        run_cmd([str(tp), "check"], cwd=wts[0], env=inst_env)

    # Delete all 18 temporary copies; installed binary remains!
    for tp in temp_copies:
        tp.unlink()

    inst_gens = [p for p in (inst_cache / "gen").iterdir() if p.is_dir() and p.name.startswith("g_")]
    assert len(inst_gens) == 1
    meta_bytes = (inst_gens[0] / ".meta").read_bytes()
    assert len(meta_bytes) <= 32768, f"P2-1: .meta exceeded 32768 bytes ({len(meta_bytes)})"
    assert str(inst_bin) in meta_bytes.decode("utf-8"), "P1-2: 18 temp copies evicted installed binary path from .meta!"

    st_inst = run_cmd([str(bin_x1), "cache", "status"], env=inst_env).stdout
    assert "0 dead" in st_inst and "[live,installed]" in st_inst, (
        f"P1-2: installed generation must remain [live,installed] after 18 temp copies deleted:\n{st_inst}"
    )
    run_cmd([str(bin_x1), "cache", "gc", "--keep-gens", "1"], env=inst_env)
    assert inst_gens[0].exists(), "P1-2: cache gc deleted live installed generation!"
    run_cmd([str(bin_x1), "cache", "clean"], env=inst_env)
    assert not (inst_cache / "gen").exists(), "P1-2/P2-1: cache clean left behind gen/ or .meta.lock!"
    print("PASS [r1_p1_2_meta_concurrent_and_installed_retention]: 3x 8-way concurrent zero-loss + 18 temp copies never evict installed + byte-cap & clean OK")

    # =========================================================================
    # 12. R1 P1-3: `tests/lib_tool_cache.sh` Invalidates On In-Place CC Content Mutation
    # =========================================================================
    tool_cc = tmp / "tool_cc_wrap"
    tool_log = tmp / "tool_cc_invocations.log"
    tool_cc.write_text(
        f"#!/bin/sh\n"
        f"echo v1 >> \"{tool_log}\"\n"
        f"exec \"{real_cc}\" \"$@\"\n",
        encoding="utf-8",
    )
    tool_cc.chmod(0o755)
    repo_root_dir = Path.cwd()
    # Run inside a tiny temp workdir that points to repo's tools/ and lib_tool_cache.sh
    t12_work = tmp / "r1_p1_3_work"
    t12_work.mkdir()
    (t12_work / "tools").symlink_to(repo_root_dir / "tools", target_is_directory=True)
    lib_tc = repo_root_dir / "tests" / "lib_tool_cache.sh"
    t12_env = dict(os.environ,
        SIDRA_BIN=str(sidra_bin), SIDRA_RUNTIME=str(sidra_rt),
        CC=str(tool_cc), PYTHON=sys.executable, EXE_EXT=exe_ext,
        TMP_DIR=str(t12_work), SIDRA_CACHE_DIR=str(tmp / "r1_p1_3_cas"),
        SIDRA_CACHE_NO_AUTO_GC="1",
    )
    t12_env.pop("XDG_CACHE_HOME", None)
    t12_env.pop("SIDRA_NO_CAS", None)

    r_t1 = run_cmd(
        ["sh", "-c", f'. "{lib_tc}" && build_cached_test_tool ir_stack_verify tools/ir_stack_verify.sdr tools/ir_stack_verify OUT && printf "%s\\n" "$OUT"'],
        cwd=t12_work, env=t12_env,
    )
    bin_v1 = r_t1.stdout.strip().splitlines()[-1]
    assert (t12_work / bin_v1).is_file(), f"P1-3: expected cached tool binary at {t12_work / bin_v1}"
    calls_after_v1 = len(tool_log.read_text(encoding="utf-8").splitlines())
    assert calls_after_v1 > 0

    # Warm hit with unchanged CC -> same binary path, 0 CC invocations
    r_t1_warm = run_cmd(
        ["sh", "-c", f'. "{lib_tc}" && build_cached_test_tool ir_stack_verify tools/ir_stack_verify.sdr tools/ir_stack_verify OUT && printf "%s\\n" "$OUT"'],
        cwd=t12_work, env=t12_env,
    )
    bin_v1_warm = r_t1_warm.stdout.strip().splitlines()[-1]
    assert bin_v1_warm == bin_v1, f"P1-3: expected warm hit path {bin_v1}, got {bin_v1_warm}"
    assert len(tool_log.read_text(encoding="utf-8").splitlines()) == calls_after_v1, "P1-3: warm tool hit unexpectedly invoked CC!"

    # Mutate CC wrapper IN-PLACE (same path!) -> must invalidate tool cache and produce new binary path!
    tool_cc.write_text(
        f"#!/bin/sh\n"
        f"echo v2 >> \"{tool_log}\"\n"
        f"exec \"{real_cc}\" \"$@\"\n",
        encoding="utf-8",
    )
    tool_cc.chmod(0o755)
    r_t2 = run_cmd(
        ["sh", "-c", f'. "{lib_tc}" && build_cached_test_tool ir_stack_verify tools/ir_stack_verify.sdr tools/ir_stack_verify OUT && printf "%s\\n" "$OUT"'],
        cwd=t12_work, env=t12_env,
    )
    bin_v2 = r_t2.stdout.strip().splitlines()[-1]
    assert bin_v2 != bin_v1 and (t12_work / bin_v2).is_file(), f"P1-3: in-place CC mutation reused stale tool binary {bin_v1}!"
    assert "v2" in tool_log.read_text(encoding="utf-8"), "P1-3: in-place CC mutation did not rebuild with updated CC!"
    print(f"PASS [r1_p1_3_tool_cache_cc_in_place_mutation]: warm hit=0 CC calls, in-place CC mutation invalidated {Path(bin_v1).name} -> {Path(bin_v2).name}")
PYEOF

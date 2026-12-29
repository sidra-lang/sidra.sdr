#!/bin/sh
set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
PYTHON="${PYTHON:-python3}"
EXE_EXT="${EXE_EXT:-}"
CC="${CC:-clang}"

"$PYTHON" - "$SIDRA_BIN" "$SIDRA_RUNTIME" "$EXE_EXT" "$CC" << 'PYEOF'
import concurrent.futures
import fcntl
import json
import os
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

if os.name == "nt":
    print("SKIP [multi_agent_cas_jobserver]: POSIX shell wrapper test skipped on Windows")
    sys.exit(0)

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
            f"    let acc = cell x;\n"
            f"    let k = cell 0;\n"
            f"    while (@k < 10) {{\n"
            f"        acc <- @acc + @k * {i + 1};\n"
            f"        k <- @k + 1\n"
            f"    }};\n"
            f"    @acc\n"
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
    # Measure single-worktree CGU count via cgu_total from stderr
    import re
    m_tot = re.search(r"cgu_total=(\d+)", cold_results[0][0].stderr)
    assert m_tot, f"missing cgu_total in stderr: {cold_results[0][0].stderr}"
    cgu_total = int(m_tot.group(1))
    assert cgu_total >= 4, f"expected multi-CGU build (>=4), got {cgu_total}"
    assert cold_cc_calls < 4 * cgu_total, (
        f"Single-Flight did not deduplicate concurrent cold CGU builds: "
        f"cold_cc_calls={cold_cc_calls} vs 4*cgu_total={4 * cgu_total}"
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
        f"(cgu_total={cgu_total}), 5th-wt warm cc_calls=0 ({dt_wt4:.2f}s), SIDRA_NO_CAS=1 disabled ({nocas_cc_calls})"
    )

    # =========================================================================
    # 2. 4 Independent Directories Concurrent `sidra verify`: Verify CAS + SF + 1-fn invalidation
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
        f"delay = float(os.environ.get('Z3_DELAY_SEC', '0.12'))\n"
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

    # 2a. 4 concurrent cold verify processes across 4 isolated dirs/HOMEs -> Single-Flight deduplicates!
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        vfuts = [pool.submit(run_verify_dir, i) for i in range(4)]
        vcold = [f.result() for f in vfuts]
    for data, _ in vcold:
        assert data["ok"] is True and data["proved"] >= 8 and data["failed"] == 0 and data["unknown"] == 0, data
    vcold_calls = len(list(z3_log_dir.glob("z3_*.log")))
    assert vcold_calls < 4, f"Verify Single-Flight did not deduplicate 4 concurrent cold runs: z3_calls={vcold_calls}"

    # 2b. 5th fresh directory hits global verify CAS with 0 Z3 invocations!
    for p in z3_log_dir.glob("z3_*.log"):
        p.unlink()
    vwarm_data, dt_vwarm = run_verify_dir(4)
    assert vwarm_data["ok"] is True and vwarm_data["proved"] >= 8
    vwarm_calls = len(list(z3_log_dir.glob("z3_*.log")))
    assert vwarm_calls == 0, f"expected 0 Z3 invocations on cross-dir warm verify CAS, got {vwarm_calls}"

    # 2c. Edit ONLY 1 function (fn_3) -> precisely 1 VC re-proved (7/8 hit CAS!)
    make_verify_source(vwts[4] / "spec.sdr", edit_fn3=True)
    vedit_data, _ = run_verify_dir(4)
    assert vedit_data["ok"] is True and vedit_data["proved"] >= 8
    edit_logs = list(z3_log_dir.glob("z3_*.log"))
    assert len(edit_logs) == 1, f"expected exactly 1 Z3 call after editing 1 fn, got {len(edit_logs)}"
    # Ensure the single Z3 call did NOT re-run a batch of 8 checks (no (push 1) batching, just 1 check-sat)
    edit_script = edit_logs[0].read_text(encoding="utf-8")
    assert "(push 1)" not in edit_script, f"expected singleton re-verify of edited fn, got batch:\n{edit_script}"

    # 2d. Failing proof is NEVER cached
    for p in z3_log_dir.glob("z3_*.log"):
        p.unlink()
    make_verify_source(vwts[4] / "spec.sdr", fail_fn3=True)
    vf1, _ = run_verify_dir(4, expect_ok=False)
    vf2, _ = run_verify_dir(4, expect_ok=False)
    assert vf1["failed"] == 1 and vf2["failed"] == 1
    fail_logs = list(z3_log_dir.glob("z3_*.log"))
    assert len(fail_logs) >= 2, f"failed obligations must never be cached, got {len(fail_logs)} z3 calls"

    # 2e. SIDRA_NO_CAS=1 disables verify CAS
    for p in z3_log_dir.glob("z3_*.log"):
        p.unlink()
    make_verify_source(vwts[4] / "spec.sdr", edit_fn3=True)
    vnocas, _ = run_verify_dir(4, extra_env={"SIDRA_NO_CAS": "1"})
    assert vnocas["ok"] is True and len(list(z3_log_dir.glob("z3_*.log"))) >= 1

    # 2f. `sidra cache status` & `sidra cache clean --verify` cover verify proofs
    cache_env = dict(os.environ, SIDRA_CACHE_DIR=str(v_cache), SIDRA_HOME=str(tmp / "viso_home_4/.sidra"))
    st_out = run_cmd([str(sidra_bin), "cache", "status"], env=cache_env).stdout
    assert "verify:" in st_out, f"expected verify: in cache status:\n{st_out}"
    run_cmd([str(sidra_bin), "cache", "clean", "--verify"], env=cache_env)
    remaining_proofs = list((v_cache / "verify").rglob("*.proved")) if (v_cache / "verify").exists() else []
    assert len(remaining_proofs) == 0, f"cache clean --verify left proofs behind: {remaining_proofs}"

    print(
        f"PASS [verify_global_cas_single_flight]: 4-dir cold z3_calls={vcold_calls}/4, "
        f"5th-dir warm z3_calls=0 ({dt_vwarm * 1000:.1f}ms), 1-fn edit z3_calls=1, cache clean --verify OK"
    )

    # =========================================================================
    # 3. Machine-Global Jobserver: 6 Concurrent Processes @ SIDRA_MAX_GLOBAL_JOBS=4 + SIGKILL Recovery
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
        f"    time.sleep(0.22)\n"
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
        assert d["ok"] is True and d["proved"] >= 8, d
        return d

    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        jsfuts = [pool.submit(run_js_worker, i) for i in range(6)]
        for f in jsfuts:
            f.result()

    st = json.loads(js_state.read_text(encoding="utf-8"))
    assert st["active"] == 0, f"active count leaked: {st}"
    assert st["max"] <= 4, f"GLOBAL JOBSERVER CAP VIOLATED! max_observed={st['max']} > 4 ({st})"
    assert st["max"] >= 2, f"expected concurrent slots (>=2), got {st}"
    assert st["total"] >= 12, f"expected >=12 metered solver runs across 6 processes, got {st}"

    # 3b. SIGKILL slot recovery: fill all 2 slots with hanging processes, SIGKILL both `sidra`
    # leaders, verify OS kernel instantly releases slots for fresh processes.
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
            cwd=tmp,
            env=hang_env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            start_new_session=True,
        )
        for _ in range(2)
    ]
    deadline = time.monotonic() + 15.0
    while len(list(hang_markers.glob("alive_*"))) < 2 and time.monotonic() < deadline:
        time.sleep(0.05)
    assert len(list(hang_markers.glob("alive_*"))) == 2, "hanging workers failed to acquire both slots"

    # SIGKILL the entire process group of both hanging sidra processes!
    for p in procs:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    for p in procs:
        p.wait(timeout=5)

    # Immediately verify both slots are free and usable with zero stale-lock delay!
    t_rec0 = time.monotonic()
    rec_env = dict(os.environ)
    rec_env["SIDRA_JOBSERVER_DIR"] = str(js_kill_dir)
    rec_env["SIDRA_MAX_GLOBAL_JOBS"] = "2"
    rec_env["SIDRA_JOBS"] = "1"
    rec_env["Z3_LOG_DIR"] = str(z3_log_dir)
    rec_env["Z3_DELAY_SEC"] = "0.0"
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        rfuts = [
            pool.submit(
                run_cmd,
                [str(sidra_bin), "verify", "--no-project", "--no-cache", "--json", "--solver", str(z3_spy), str(js_src)],
                tmp,
                rec_env,
                True,
                30,
            )
            for _ in range(2)
        ]
        for f in rfuts:
            rd = json.loads(f.result().stdout)
            assert rd["ok"] is True and rd["proved"] >= 8
    dt_rec = time.monotonic() - t_rec0
    assert dt_rec < 15.0, f"SIGKILL slot recovery too slow ({dt_rec:.2f}s)"

    print(
        f"PASS [global_jobserver_stress]: 6 procs @ cap=4 -> max_concurrent={st['max']} (<=4), "
        f"total_invocations={st['total']}, SIGKILL 2-slot instant recovery OK ({dt_rec:.2f}s)"
    )
PYEOF

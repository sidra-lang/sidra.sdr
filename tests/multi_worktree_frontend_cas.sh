#!/bin/sh
set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-build/libsidra_runtime.a}"
PYTHON="${PYTHON:-python3}"
EXE_EXT="${EXE_EXT:-}"

"$PYTHON" - "$SIDRA_BIN" "$SIDRA_RUNTIME" "$EXE_EXT" << 'PYEOF'
import concurrent.futures
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sidra_bin = Path(sys.argv[1]).resolve()
sidra_rt = Path(sys.argv[2]).resolve()
exe_ext = sys.argv[3]


def run_cmd(cmd, cwd=None, env=None, check=True, timeout=180):
    r = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)
    if check and r.returncode != 0:
        raise AssertionError(
            f"Command failed (rc={r.returncode}): {cmd}\n"
            f"--- stdout ---\n{r.stdout}\n--- stderr ---\n{r.stderr}"
        )
    return r


def make_project(root: Path, n_mods: int = 8):
    (root / "src").mkdir(parents=True, exist_ok=True)
    (root / "sidra.toml").write_text(
        'name = "wb_frontend_cas"\nversion = "0.1.0"\nentry = "src/main.sdr"\n',
        encoding="utf-8",
    )
    (root / "src" / "base_math.sdr").write_text(
        "pub def scaleBase(x: Int): Int = x * 3 + 7\n"
        "pub def biasBase(x: Int): Int = x + 11\n",
        encoding="utf-8",
    )
    for i in range(1, n_mods + 1):
        (root / "src" / f"m{i}.sdr").write_text(
            "use base_math.{scaleBase, biasBase}\n"
            f"pub def compute{i}(x: Int): Int = scaleBase(x + {i}) + biasBase(x * {i + 1})\n"
            f"pub def combine{i}(x: Int): Int = compute{i}(x) + compute{i}(x + 1)\n",
            encoding="utf-8",
        )
    uses = "\n".join(f"use m{i}.combine{i}" for i in range(1, n_mods + 1))
    expr = " + ".join(f"combine{i}({i})" for i in range(1, n_mods + 1))
    (root / "src" / "main.sdr").write_text(
        "use std.str.intToStr\n"
        f"{uses}\n"
        f"pub def totalSum(): Int = {expr}\n"
        "def main(): Void = printLn(intToStr(totalSum()))\n",
        encoding="utf-8",
    )


def make_env(home_dir: Path, cache_dir: Path, extra=None):
    env = dict(os.environ)
    env["SIDRA_HOME"] = str(home_dir)
    env["SIDRA_CACHE_DIR"] = str(cache_dir)
    env["SIDRA_CACHE_STATS"] = "1"
    env["SIDRA_CACHE_NO_AUTO_GC"] = "1"
    env["SIDRA_NO_COLOR"] = "1"
    env.pop("XDG_CACHE_HOME", None)
    env.pop("SIDRA_NO_CAS", None)
    if extra:
        env.update(extra)
    return env


with tempfile.TemporaryDirectory(prefix="sidra_wb_fcas_") as tmp_s:
    tmp = Path(tmp_s).resolve()
    cas = tmp / "cas"
    home = tmp / "home"
    wts = [tmp / f"wt_{i}" for i in range(5)]
    for wt in wts:
        make_project(wt, n_mods=8)
    env = make_env(home, cas)

    # =========================================================================
    # 1. Cross-worktree multi-tip ring & per-worktree tip (zero clobbering)
    # =========================================================================
    r0 = run_cmd([str(sidra_bin), "check"], cwd=wts[0], env=env)
    assert "check=miss" in r0.stderr, f"expected cold check=miss, got: {r0.stderr}"

    # Unmodified sibling worktree hits exact check=hit immediately
    r1_clean = run_cmd([str(sidra_bin), "check"], cwd=wts[1], env=env)
    assert "check=hit" in r1_clean.stderr, f"expected cross-wt check=hit, got: {r1_clean.stderr}"

    # wt_1 edits m1.sdr, wt_2 edits m2.sdr -> BOTH must hit sdri_hit dirty_mods=1 (base anchor preserved!)
    m1_p = wts[1] / "src" / "m1.sdr"
    m1_p.write_text(m1_p.read_text(encoding="utf-8").replace("x + 1", "x + 101"), encoding="utf-8")
    r1_edit = run_cmd([str(sidra_bin), "check"], cwd=wts[1], env=env)
    assert "check=sdri_hit dirty_mods=1 " in r1_edit.stderr, f"wt_1 edit expected dirty_mods=1, got: {r1_edit.stderr}"

    m2_p = wts[2] / "src" / "m2.sdr"
    m2_p.write_text(m2_p.read_text(encoding="utf-8").replace("x + 2", "x + 202"), encoding="utf-8")
    r2_edit = run_cmd([str(sidra_bin), "check"], cwd=wts[2], env=env)
    assert "check=sdri_hit dirty_mods=1 " in r2_edit.stderr, (
        f"wt_2 edit must pick pinned base anchor (dirty_mods=1, not 2), got: {r2_edit.stderr}"
    )

    # Re-running wt_0, wt_1, wt_2 with 0 new edits MUST ALL be exact check=hit (zero ping-pong clobbering!)
    for idx in (0, 1, 2):
        r_again = run_cmd([str(sidra_bin), "check"], cwd=wts[idx], env=env)
        assert "check=hit" in r_again.stderr, f"wt_{idx} 0-edit re-check clobbered! got: {r_again.stderr}"
    print("PASS [t1_cross_wt_multi_tip_zero_clobber]")

    # =========================================================================
    # 2. Concurrent single-file edits across 4 worktrees + concurrent cold SF
    # =========================================================================
    # 2a. Concurrent edits to distinct files m3 & m4 in wt_3 & wt_4
    m3_p = wts[3] / "src" / "m3.sdr"
    m4_p = wts[4] / "src" / "m4.sdr"
    m3_p.write_text(m3_p.read_text(encoding="utf-8").replace("x + 3", "x + 303"), encoding="utf-8")
    m4_p.write_text(m4_p.read_text(encoding="utf-8").replace("x + 4", "x + 404"), encoding="utf-8")
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        f3 = pool.submit(run_cmd, [str(sidra_bin), "check"], wts[3], env)
        f4 = pool.submit(run_cmd, [str(sidra_bin), "check"], wts[4], env)
        r3, r4 = f3.result(), f4.result()
    assert "check=sdri_hit dirty_mods=1 " in r3.stderr, f"conc wt_3 expected dirty_mods=1: {r3.stderr}"
    assert "check=sdri_hit dirty_mods=1 " in r4.stderr, f"conc wt_4 expected dirty_mods=1: {r4.stderr}"
    # Both must immediately hit exact check=hit afterwards
    assert "check=hit" in run_cmd([str(sidra_bin), "check"], cwd=wts[3], env=env).stderr
    assert "check=hit" in run_cmd([str(sidra_bin), "check"], cwd=wts[4], env=env).stderr

    # 2b. Concurrent cold check on identical base worktrees -> Single-Flight deduplication
    sf_cas = tmp / "cas_sf"
    sf_wt_a = tmp / "sf_wt_a"
    sf_wt_b = tmp / "sf_wt_b"
    make_project(sf_wt_a, n_mods=10)
    make_project(sf_wt_b, n_mods=10)
    sf_env = make_env(home, sf_cas)
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        fa = pool.submit(run_cmd, [str(sidra_bin), "check"], sf_wt_a, sf_env)
        fb = pool.submit(run_cmd, [str(sidra_bin), "check"], sf_wt_b, sf_env)
        ra, rb = fa.result(), fb.result()
    combined = ra.stderr + "\n" + rb.stderr
    assert "check=hit" in combined, f"expected concurrent cold Single-Flight peer hit, got:\n{combined}"
    print("PASS [t2_concurrent_edits_and_cold_single_flight]")

    # =========================================================================
    # 3. Closure-scoped per-module CAS (`cmod` / `bmod`) on new file & sig edit
    # =========================================================================
    # Adding a brand-new module changes `discoverModKeys` -> `chkKey` changes -> `sdri` misses,
    # but ALL 9 existing untouched root modules must hit closure-scoped `cmod`!
    new_mod = wts[1] / "src" / "extra_leaf.sdr"
    new_mod.write_text("pub def extraVal(x: Int): Int = x * 5 + 1\n", encoding="utf-8")
    r_new = run_cmd([str(sidra_bin), "check"], cwd=wts[1], env=env)
    m_cmod = re.search(r"check_mod_hit=(\d+)\s+check_mod_miss=(\d+)", r_new.stderr)
    assert m_cmod is not None, f"expected check_mod_hit stats on new-file check, got: {r_new.stderr}"
    cmod_hits = int(m_cmod.group(1))
    assert cmod_hits >= 8, f"expected >=8 untouched root modules hitting cmod CAS, got {cmod_hits}: {r_new.stderr}"
    new_mod.unlink()

    # Signature change in m1 (and caller main) invalidates ONLY m1 & main, reusing base_math + m2..m8!
    sig_wt = tmp / "wt_sig"
    make_project(sig_wt, n_mods=8)
    (sig_wt / "src" / "m1.sdr").write_text(
        "use base_math.{scaleBase, biasBase}\n"
        "pub data SigTag { TagVal(Int) }\n"
        "pub def compute1(x: Int, y: Int): Int = scaleBase(x + 1) + biasBase(y * 2)\n"
        "pub def combine1(x: Int): Int = match TagVal(x) { TagVal(v) -> compute1(v, v + 1) }\n",
        encoding="utf-8",
    )
    r_sig = run_cmd([str(sidra_bin), "check"], cwd=sig_wt, env=env)
    m_sig = re.search(r"check_mod_hit=(\d+)\s+check_mod_miss=(\d+)", r_sig.stderr)
    assert m_sig is not None, f"expected check_mod_hit stats on ADT/sig edit fallback, got: {r_sig.stderr}"
    assert int(m_sig.group(1)) >= 8, f"expected >=8 untouched modules hitting cmod on m1 ADT edit, got: {r_sig.stderr}"

    # Verify type error in edited module is strictly caught (never falsely cached as OK!)
    bad_wt = tmp / "wt_bad"
    make_project(bad_wt, n_mods=8)
    (bad_wt / "src" / "m1.sdr").write_text(
        "use base_math.{scaleBase, biasBase}\n"
        'pub def compute1(x: Int): Int = "not_an_int"\n'
        "pub def combine1(x: Int): Int = compute1(x)\n",
        encoding="utf-8",
    )
    r_bad = run_cmd([str(sidra_bin), "check"], cwd=bad_wt, env=env, check=False)
    assert r_bad.returncode != 0, f"expected type error failure, got rc=0: {r_bad.stdout}\n{r_bad.stderr}"
    print("PASS [t3_closure_scoped_mod_cas_and_strict_invalidation]")

    # =========================================================================
    # 4. Cross-flag, cross-generation, and SIDRA_NO_CAS=1 isolation
    # =========================================================================
    # 4a. Cross-flag invalidation (`--contracts=check` vs default `--contracts=erase`)
    r_cc1 = run_cmd([str(sidra_bin), "check", "--contracts=check"], cwd=wts[0], env=env)
    assert "check=miss" in r_cc1.stderr, f"expected miss on first --contracts=check, got: {r_cc1.stderr}"
    r_cc2 = run_cmd([str(sidra_bin), "check", "--contracts=check"], cwd=wts[0], env=env)
    assert "check=hit" in r_cc2.stderr, f"expected hit on second --contracts=check, got: {r_cc2.stderr}"
    # Default `--contracts=erase` must STILL hit its own exact slot
    r_ce = run_cmd([str(sidra_bin), "check"], cwd=wts[0], env=env)
    assert "check=hit" in r_ce.stderr, f"expected default --contracts=erase still hitting, got: {r_ce.stderr}"

    # 4b. Cross-generation isolation (distinct compiler binary copy -> new genId, zero cross-gen stale hit)
    alt_bin = tmp / f"sidra_alt{exe_ext}"
    shutil.copy2(sidra_bin, alt_bin)
    os.chmod(alt_bin, 0o755)
    r_alt = run_cmd([str(alt_bin), "check"], cwd=wts[0], env=env)
    assert "check=miss" in r_alt.stderr, f"expected cross-generation miss for copied compiler binary, got: {r_alt.stderr}"
    gen_dirs = [p for p in (cas / "gen").iterdir() if p.is_dir() and p.name.startswith("g_")]
    assert len(gen_dirs) >= 2, f"expected >=2 isolated compiler generation dirs, got: {gen_dirs}"

    # 4c. SIDRA_NO_CAS=1 completely bypasses both reads and writes
    nocas_dir = tmp / "cas_disabled"
    env_nocas_warm = make_env(home, cas, {"SIDRA_NO_CAS": "1"})
    r_nc_warm = run_cmd([str(sidra_bin), "check"], cwd=wts[0], env=env_nocas_warm)
    assert "check=hit" not in r_nc_warm.stderr and "check=sdri_hit" not in r_nc_warm.stderr, (
        f"SIDRA_NO_CAS=1 must bypass warm cache, got: {r_nc_warm.stderr}"
    )
    env_nocas_empty = make_env(home, nocas_dir, {"SIDRA_NO_CAS": "1"})
    run_cmd([str(sidra_bin), "check"], cwd=wts[0], env=env_nocas_empty)
    assert not nocas_dir.exists() or not any(nocas_dir.rglob("*")), (
        f"SIDRA_NO_CAS=1 must not write any CAS files, found: {list(nocas_dir.rglob('*'))}"
    )
    print("PASS [t4_cross_flag_cross_gen_and_no_cas_isolation]")

    # =========================================================================
    # 5. Cross-worktree `build --dev` multi-tip ring (zero bucket ping-pong)
    # =========================================================================
    dev_cas = tmp / "cas_dev"
    dev_env = make_env(home, dev_cas)
    dev_wts = [tmp / f"dev_wt_{i}" for i in range(3)]
    for wt in dev_wts:
        make_project(wt, n_mods=14)
    b0 = tmp / f"dev0{exe_ext}"
    b1 = tmp / f"dev1{exe_ext}"
    b2 = tmp / f"dev2{exe_ext}"
    b1_re = tmp / f"dev1_re{exe_ext}"

    run_cmd([str(sidra_bin), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(b0)], cwd=dev_wts[0], env=dev_env)
    out0 = run_cmd([str(b0)]).stdout.strip()

    # wt_1 edits m1, wt_2 edits m2 (distinct modules/buckets)
    p_d1 = dev_wts[1] / "src" / "m1.sdr"
    p_d2 = dev_wts[2] / "src" / "m2.sdr"
    p_d1.write_text(p_d1.read_text(encoding="utf-8").replace("x + 1", "x + 51"), encoding="utf-8")
    p_d2.write_text(p_d2.read_text(encoding="utf-8").replace("x + 2", "x + 62"), encoding="utf-8")

    rd1 = run_cmd([str(sidra_bin), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(b1)], cwd=dev_wts[1], env=dev_env)
    assert "dev_fast_hit=1 dirty_mods=1" in rd1.stderr, f"dev wt_1 expected dev_fast_hit=1 dirty_mods=1, got: {rd1.stderr}"
    out1 = run_cmd([str(b1)]).stdout.strip()
    assert out1 != out0, f"expected edited binary output to change: {out1} == {out0}"

    rd2 = run_cmd([str(sidra_bin), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(b2)], cwd=dev_wts[2], env=dev_env)
    assert "dev_fast_hit=1 dirty_mods=1" in rd2.stderr, (
        f"dev wt_2 must reuse base anchor instead of bucket clobbering, got: {rd2.stderr}"
    )
    out2 = run_cmd([str(b2)]).stdout.strip()
    assert out2 != out0 and out2 != out1, f"expected distinct output for wt_2: {out0}, {out1}, {out2}"

    # Re-building wt_1 with 0 new edits MUST hit dev_fast_hit=1 dirty_mods=0 via devtip!
    rd1_re = run_cmd([str(sidra_bin), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(b1_re)], cwd=dev_wts[1], env=dev_env)
    assert "dev_fast_hit=1 dirty_mods=0" in rd1_re.stderr, f"dev wt_1 0-edit re-run clobbered! got: {rd1_re.stderr}"
    assert run_cmd([str(b1_re)]).stdout.strip() == out1
    print("PASS [t5_cross_wt_dev_fast_multi_tip_zero_clobber]")

    # =========================================================================
    # 6. `cache status`, `cache gc`, and `cache clean --proj` governance
    # =========================================================================
    # Verify Wave B artifacts are present under 2-hex shards
    ring_files = list(cas.rglob("chkring_*.ring"))
    tip_files = list(cas.rglob("chktip_*.tip"))
    cmod_files = list(cas.rglob("cmod_*.sdrmeta"))
    assert ring_files and tip_files and cmod_files, (
        f"expected chkring, chktip, and cmod artifacts in {cas}: "
        f"ring={len(ring_files)} tip={len(tip_files)} cmod={len(cmod_files)}"
    )

    st = run_cmd([str(sidra_bin), "cache", "status"], cwd=wts[0], env=env)
    assert "generations (" in st.stdout and "total:" in st.stdout, f"unexpected cache status: {st.stdout}"

    # Remove alt_bin so its generation becomes dead, then `cache gc` must reclaim it cleanly
    alt_bin.unlink()
    gc_r = run_cmd([str(sidra_bin), "cache", "gc"], cwd=wts[0], env=env)
    assert "Reclaimed" in gc_r.stdout, f"unexpected cache gc output: {gc_r.stdout}"

    # `cache clean --proj` must remove all chkring/chktip/cmod/sdri/chk entries cleanly
    cl_r = run_cmd([str(sidra_bin), "cache", "clean", "--proj"], cwd=wts[0], env=env)
    assert "Cleaned" in cl_r.stdout, f"unexpected cache clean output: {cl_r.stdout}"
    assert not list(cas.rglob("chkring_*.ring")), "chkring files should be cleaned by `cache clean --proj`"
    assert not list(cas.rglob("chktip_*.tip")), "chktip files should be cleaned by `cache clean --proj`"
    assert not list(cas.rglob("cmod_*.sdrmeta")), "cmod files should be cleaned by `cache clean --proj`"
    print("PASS [t6_cache_status_gc_clean_governance]")

print("ALL multi_worktree_frontend_cas TESTS PASSED")
PYEOF

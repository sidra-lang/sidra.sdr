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

    # 4b. Content-hash generation unification & cross-generation isolation:
    #     - byte-identical copy shares the same genId and hits `check=hit`
    #     - distinct-content compiler binary creates a new genId with zero cross-gen stale hit
    same_bin = tmp / f"sidra_same{exe_ext}"
    shutil.copy2(sidra_bin, same_bin)
    os.chmod(same_bin, 0o755)
    r_same = run_cmd([str(same_bin), "check"], cwd=wts[0], env=env)
    assert "check=hit" in r_same.stderr, f"expected same-content compiler copy to share genId and hit, got: {r_same.stderr}"

    alt_bin = tmp / f"sidra_alt{exe_ext}"
    shutil.copy2(sidra_bin, alt_bin)
    os.chmod(alt_bin, 0o755)
    if sys.platform == "darwin":
        subprocess.run(
            ["codesign", "--force", "--sign", "-", "--identifier", "com.sidra.test.mwt_alt", str(alt_bin)],
            check=True,
            capture_output=True,
        )
    else:
        with open(alt_bin, "ab") as fh:
            fh.write(b"\n#SIDRA_TEST_MWT_ALT\n")
    r_alt = run_cmd([str(alt_bin), "check"], cwd=wts[0], env=env)
    assert "check=miss" in r_alt.stderr, f"expected cross-generation miss for distinct-content compiler binary, got: {r_alt.stderr}"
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

    # =========================================================================
    # 7. Cross-mode stage safety: `build --dev` TypedOnly `bmod` NEVER satisfies
    #    `sidra check` CoreChecked stage (`fnPtrTyped(local)` & multi-shot `resume`)
    # =========================================================================
    core_cases = [
        (
            "fnptr_local",
            "use sys.ffi.fnPtrTyped\n"
            "def main(): Void = { let f = (x: Int) -> x + 1; let _ = fnPtrTyped(f); () }\n",
            [],
            "top-level or extern",
        ),
        (
            "double_shot",
            "effect Ask { def ask(): Int }\n"
            "def main(): Int = match Ask.ask() { effect Ask.ask() -> { let _ = resume(1); resume(2) } }\n",
            ["-Wno-all"],
            "error[effect]: multi-shot effect continuations are not supported",
        ),
    ]
    for case_name, main_src, extra_flags, expected_err in core_cases:
        for jobs in ("1", "4"):
            for bmod_mode in ("keep", "drop"):
                cdir = tmp / f"t7_{case_name}_j{jobs}_{bmod_mode}"
                ccas = cdir / "cas"
                cenv = make_env(home, ccas, {"SIDRA_JOBS": jobs})
                wt_a = cdir / "wt_a"
                wt_b = cdir / "wt_b"
                for w in (wt_a, wt_b):
                    (w / "src").mkdir(parents=True, exist_ok=True)
                    (w / "sidra.toml").write_text(
                        f'name = "t7_{case_name}"\nversion = "0.1.0"\nentry = "src/main.sdr"\n',
                        encoding="utf-8",
                    )
                    (w / "src" / "main.sdr").write_text(main_src, encoding="utf-8")
                rb = run_cmd(
                    [str(sidra_bin), "build", "--dev", *extra_flags, "--runtime", str(sidra_rt), "-o", str(cdir / f"app{exe_ext}")],
                    cwd=wt_a,
                    env=cenv,
                    check=False,
                )
                assert rb.returncode != 0, f"{case_name} j={jobs}: build --dev must reject invalid Core program"
                assert expected_err in rb.stderr, f"{case_name} j={jobs}: unexpected build error: {rb.stderr}"
                assert list(ccas.rglob("bmod_*.sdrbuild")), f"{case_name} j={jobs}: build --dev must have published bmod"
                if bmod_mode == "drop":
                    for f in ccas.rglob("bmod_*.sdrbuild"):
                        f.unlink()
                rc1 = run_cmd([str(sidra_bin), "check", *extra_flags], cwd=wt_b, env=cenv, check=False)
                rc2 = run_cmd([str(sidra_bin), "check", *extra_flags], cwd=wt_b, env=cenv, check=False)
                rc_nc = run_cmd([str(sidra_bin), "check", "--no-cache", *extra_flags], cwd=wt_b, env=cenv, check=False)
                for label, res in (("check1", rc1), ("check2", rc2), ("check_nocache", rc_nc)):
                    assert res.returncode != 0, (
                        f"{case_name} j={jobs} bmod={bmod_mode} {label}: must fail Core check, got rc=0\n"
                        f"stdout={res.stdout}\nstderr={res.stderr}"
                    )
                    assert expected_err in res.stderr, (
                        f"{case_name} j={jobs} bmod={bmod_mode} {label}: missing '{expected_err}' in stderr:\n"
                        f"{res.stderr}"
                    )
    print("PASS [t7_p1_build_dev_bmod_never_skips_check_core]")

    # =========================================================================
    # 8. ConceptQueryDep (`qdeps`) invalidation when a downstream-only instance
    #    is deleted while the caller module & its entire dep closure stay identical
    # =========================================================================
    for jobs in ("1", "4"):
        qdir = tmp / f"t8_qdeps_j{jobs}"
        qcas = qdir / "cas"
        qenv = make_env(home, qcas, {"SIDRA_JOBS": jobs})
        qa = qdir / "wt_a"
        qb = qdir / "wt_b"
        for w in (qa, qb):
            (w / "src").mkdir(parents=True, exist_ok=True)
            (w / "sidra.toml").write_text(
                'name = "t8_qdeps"\nversion = "0.1.0"\nentry = "src/main.sdr"\n',
                encoding="utf-8",
            )
            (w / "src" / "iface.sdr").write_text(
                "pub concept Score a { def score(x: a): Int }\n",
                encoding="utf-8",
            )
            (w / "src" / "user.sdr").write_text(
                "use iface.{Score, score}\n"
                "pub def callScore(x: Int): Int = score(x)\n",
                encoding="utf-8",
            )
            (w / "src" / "main.sdr").write_text(
                "use iface.Score\n"
                "instance Score Int { def score(x: Int): Int = x + 1 }\n"
                "use user.callScore\n"
                "def main(): Void = { let _ = callScore(41); () }\n",
                encoding="utf-8",
            )
        run_cmd([str(sidra_bin), "check"], cwd=qa, env=qenv)
        assert list(qcas.rglob("cmod_*.sdrmeta")), "expected cmod entry after cold check"

        # Only downstream main.sdr provided `instance Score Int`; keep iface.sdr and user.sdr identical
        # while adding added.sdr so `.sdri` misses and `cmod` for user.sdr is probed.
        (qb / "src" / "added.sdr").write_text(
            "pub def extraVal(x: Int): Int = x * 2\n",
            encoding="utf-8",
        )
        (qb / "src" / "main.sdr").write_text(
            "use user.callScore\n"
            "use added.extraVal\n"
            "def main(): Void = { let _ = callScore(extraVal(20)); () }\n",
            encoding="utf-8",
        )
        rq_cached = run_cmd([str(sidra_bin), "check"], cwd=qb, env=qenv, check=False)
        rq_nc = run_cmd([str(sidra_bin), "check", "--no-cache"], cwd=qb, env=qenv, check=False)
        assert rq_cached.returncode != 0 and rq_nc.returncode != 0, (
            f"t8 j={jobs}: deleted downstream instance must fail under cached check too! "
            f"cached={rq_cached.returncode} nc={rq_nc.returncode}"
        )
        for label, res in (("cached", rq_cached), ("nocache", rq_nc)):
            assert "No instance of 'iface.Score' for (Int)" in res.stderr, (
                f"t8 j={jobs} {label}: expected missing instance error, got:\n{res.stderr}"
            )
    print("PASS [t8_qdeps_instance_deletion_invalidation]")

    # =========================================================================
    # 9. Concurrent ring write serialization (zero lost tips + fail-closed lock),
    #    20x un-staggered & 5x staggered heterogeneous 3xA + 3xB SF deduplication
    # =========================================================================
    # 9a. 7 concurrent distinct worktrees writing chkring under shared base anchor
    rdir = tmp / "t9_ring"
    rcas = rdir / "cas"
    renv = make_env(home, rcas)
    r_base = rdir / "wt_base"
    make_project(r_base, n_mods=8)
    run_cmd([str(sidra_bin), "check"], cwd=r_base, env=renv)
    r_workers = []
    for i in range(1, 8):
        w = rdir / f"wt_{i}"
        make_project(w, n_mods=8)
        mp = w / "src" / f"m{i}.sdr"
        mp.write_text(mp.read_text(encoding="utf-8").replace(f"x + {i}", f"x + {i * 1000}"), encoding="utf-8")
        r_workers.append(w)
    with concurrent.futures.ThreadPoolExecutor(max_workers=7) as ex:
        futs = [ex.submit(run_cmd, [str(sidra_bin), "check"], w, renv) for w in r_workers]
        for fut in futs:
            res = fut.result()
            assert "check=sdri_hit dirty_mods=1 " in res.stderr, f"expected dirty_mods=1, got: {res.stderr}"
    rings = list(rcas.rglob("chkring_*.ring"))
    assert len(rings) == 1, f"expected 1 chkring file, found {len(rings)}"
    ring_lines = [ln for ln in rings[0].read_text(encoding="utf-8").splitlines() if ln.strip() and not ln.startswith("#")]
    assert len(ring_lines) == 8, (
        f"concurrent ring writers lost updates! expected 8 distinct entries (1 base + 7 tips), got {len(ring_lines)}"
    )
    assert len(set(ring_lines)) == 8, "duplicate entries in chkring after concurrent updates"

    # 9a-2. Fail-closed ring lock: if ring_locks is blocked by a regular file, private tip still updates
    #       and existing shared ring entries are preserved without unlocked clobbering.
    ring_lock_dirs = [p for p in rcas.rglob("ring_locks") if p.is_dir()]
    assert len(ring_lock_dirs) == 1, f"expected 1 ring_locks dir under {rcas}, found {ring_lock_dirs}"
    ring_lock_dir = ring_lock_dirs[0]
    shutil.rmtree(ring_lock_dir)
    ring_lock_dir.write_text("blocked", encoding="utf-8")
    before_ring_text = rings[0].read_text(encoding="utf-8")
    w_fc = rdir / "wt_failclosed"
    make_project(w_fc, n_mods=8)
    mp_fc = w_fc / "src" / "m8.sdr"
    mp_fc.write_text(mp_fc.read_text(encoding="utf-8").replace("x + 8", "x + 8888"), encoding="utf-8")
    r_fc1 = run_cmd([str(sidra_bin), "check"], cwd=w_fc, env=renv)
    assert "check=sdri_hit dirty_mods=1 " in r_fc1.stderr, f"fail-closed run 1 failed: {r_fc1.stderr}"
    assert rings[0].read_text(encoding="utf-8") == before_ring_text, "ring must not be modified unlocked when ring_locks unavailable"
    r_fc2 = run_cmd([str(sidra_bin), "check"], cwd=w_fc, env=renv)
    assert "check=hit" in r_fc2.stderr, f"private worktree tip must still give exact hit when ring lock unavailable: {r_fc2.stderr}"
    ring_lock_dir.unlink()

    # 9b. Un-staggered heterogeneous 3xA + 3xB concurrent cold check (20 consecutive rounds)
    for rnd in range(20):
        hdir = tmp / f"t9_hetero_r{rnd}"
        hcas = hdir / "cas"
        henv = make_env(home, hcas)
        h_wts = []
        for i in range(6):
            w = hdir / f"wt_{i}"
            make_project(w, n_mods=8)
            if i >= 3:
                mp = w / "src" / "m1.sdr"
                mp.write_text(
                    "pub data TagB { TagB1, TagB2 }\n" + mp.read_text(encoding="utf-8"),
                    encoding="utf-8",
                )
            h_wts.append(w)
        with concurrent.futures.ThreadPoolExecutor(max_workers=6) as ex:
            futs = [ex.submit(run_cmd, [str(sidra_bin), "check"], w, henv) for w in h_wts]
            h_res = [fut.result() for fut in futs]
        h_misses = sum(1 for r in h_res if "check=miss" in r.stderr)
        h_sdri = sum(1 for r in h_res if "check=sdri_hit" in r.stderr)
        h_exact = sum(1 for r in h_res if "check=hit" in r.stderr)
        assert h_misses + h_sdri <= 2 and h_exact >= 4, (
            f"t9b round {rnd}: heterogeneous 3xA+3xB cold SF should run at most 2 builds and >=4 exact hits, "
            f"got miss={h_misses} sdri={h_sdri} exact={h_exact}:\n"
            + "\n---\n".join(r.stderr for r in h_res)
        )

    # 9c. Staggered heterogeneous 3xA -> ring published -> 3xB (5 consecutive rounds):
    #     B picks A's `.sdri`, hits `SdriFallback`, and MUST compete for SF ownership (zero unlocked duplicate cold runs).
    for rnd in range(5):
        sdir = tmp / f"t9_stagger_r{rnd}"
        scas = sdir / "cas"
        senv = make_env(home, scas)
        s_wts = []
        for i in range(6):
            w = sdir / f"wt_{i}"
            make_project(w, n_mods=8)
            if i >= 3:
                mp = w / "src" / "m1.sdr"
                mp.write_text(
                    "pub data TagB { TagB1, TagB2 }\n" + mp.read_text(encoding="utf-8"),
                    encoding="utf-8",
                )
            s_wts.append(w)

        def run_staggered(w_path):
            if w_path in s_wts[3:]:
                deadline = time.monotonic() + 15.0
                while not list(scas.rglob("chkring_*.ring")):
                    if time.monotonic() >= deadline:
                        raise TimeoutError("group A did not publish chkring")
                    time.sleep(0.001)
            return run_cmd([str(sidra_bin), "check"], cwd=w_path, env=senv)

        with concurrent.futures.ThreadPoolExecutor(max_workers=6) as ex:
            futs = [ex.submit(run_staggered, w) for w in s_wts]
            s_res = [fut.result() for fut in futs]
        s_misses = sum(1 for r in s_res if "check=miss" in r.stderr)
        s_sdri = sum(1 for r in s_res if "check=sdri_hit" in r.stderr)
        s_exact = sum(1 for r in s_res if "check=hit" in r.stderr)
        assert s_misses + s_sdri <= 2 and s_exact >= 4, (
            f"t9c stagger round {rnd}: expected <=2 builds and >=4 exact hits, "
            f"got miss={s_misses} sdri={s_sdri} exact={s_exact}:\n"
            + "\n---\n".join(r.stderr for r in s_res)
        )
    print("PASS [t9_concurrent_ring_and_hetero_sf]")

    # =========================================================================
    # 10. Diamond DAG invalidation & ineligible module metric partition
    #     (unannotated private helper counted in build_mod_skip, NOT miss)
    # =========================================================================
    ddir = tmp / "t10_diamond"
    dcas = ddir / "cas"
    denv = make_env(home, dcas)
    dw0 = ddir / "wt_0"
    dw1 = ddir / "wt_1"
    for w in (dw0, dw1):
        (w / "src").mkdir(parents=True, exist_ok=True)
        (w / "sidra.toml").write_text(
            'name = "t10_diamond"\nversion = "0.1.0"\nentry = "src/main.sdr"\n',
            encoding="utf-8",
        )
        (w / "src" / "leaf.sdr").write_text("pub def leafVal(): Int = 10\n", encoding="utf-8")
        (w / "src" / "left.sdr").write_text("use leaf.leafVal\npub def leftVal(): Int = leafVal() + 1\n", encoding="utf-8")
        (w / "src" / "right.sdr").write_text("use leaf.leafVal\npub def rightVal(): Int = leafVal() + 2\n", encoding="utf-8")
        (w / "src" / "priv_unann.sdr").write_text(
            "def helperPriv(x) = x + 5\n"
            "pub def fromPriv(n: Int): Int = helperPriv(n)\n",
            encoding="utf-8",
        )
        (w / "src" / "main.sdr").write_text(
            "use std.str.intToStr\n"
            "use left.leftVal\n"
            "use right.rightVal\n"
            "use priv_unann.fromPriv\n"
            "def main(): Void = {\n"
            "    let bump = 0;\n"
            "    printLn(intToStr(leftVal() + rightVal() + fromPriv(3) + bump))\n"
            "}\n",
            encoding="utf-8",
        )
    db0 = ddir / f"b0{exe_ext}"
    db1 = ddir / f"b1{exe_ext}"
    db2 = ddir / f"b2{exe_ext}"
    run_cmd([str(sidra_bin), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(db0)], cwd=dw0, env=denv)
    assert run_cmd([str(db0)]).stdout.strip() == "31"

    # Edit main.sdr in wt_0: leaf, left, right hit (3), main misses (1), priv_unann skipped (1)
    mp0 = dw0 / "src" / "main.sdr"
    mp0.write_text(mp0.read_text(encoding="utf-8").replace("let bump = 0;", "let bump = 9;"), encoding="utf-8")
    rw_warm = run_cmd([str(sidra_bin), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(db1)], cwd=dw0, env=denv)
    assert run_cmd([str(db1)]).stdout.strip() == "40"
    assert "build_mod_hit=3 build_mod_miss=1 build_mod_skip=1" in rw_warm.stderr, (
        f"unannotated private helper must be counted in build_mod_skip (not miss), got: {rw_warm.stderr}"
    )

    # Edit leaf.sdr in sibling wt_1: diamond propagation updates both left & right
    (dw1 / "src" / "leaf.sdr").write_text("pub def leafVal(): Int = 100\n", encoding="utf-8")
    run_cmd([str(sidra_bin), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(db2)], cwd=dw1, env=denv)
    assert run_cmd([str(db2)]).stdout.strip() == "211"
    print("PASS [t10_chain_diamond_dag_and_ineligible_skip_count]")

print("ALL multi_worktree_frontend_cas TESTS PASSED")
PYEOF

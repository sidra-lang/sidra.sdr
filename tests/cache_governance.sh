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

def run_cmd(cmd, cwd=None, env=None, check=True):
    r = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise AssertionError(
            f"Command failed (rc={r.returncode}): {cmd}\n"
            f"--- stdout ---\n{r.stdout}\n--- stderr ---\n{r.stderr}"
        )
    return r

def make_env(home_dir: Path, cache_dir: Path = None, extra=None):
    env = dict(os.environ)
    env["SIDRA_HOME"] = str(home_dir)
    env["SIDRA_NO_COLOR"] = "1"
    env.pop("XDG_CACHE_HOME", None)
    if cache_dir is not None:
        env["SIDRA_CACHE_DIR"] = str(cache_dir)
    else:
        env.pop("SIDRA_CACHE_DIR", None)
    if extra:
        env.update(extra)
    return env

def create_project(root: Path, with_c_helper: bool = False):
    (root / "src").mkdir(parents=True, exist_ok=True)
    toml = (
        'name = "cg_demo"\n'
        'version = "0.1.0"\n'
        'entry = "src/main.sdr"\n'
    )
    if with_c_helper:
        (root / "csrc").mkdir(parents=True, exist_ok=True)
        (root / "csrc" / "helper.c").write_text(
            "long long cg_c_add(long long a, long long b) { return a + b; }\n",
            encoding="utf-8",
        )
        toml += '\n[target.native]\nc_sources = ["csrc/helper.c"]\n'
    (root / "sidra.toml").write_text(toml, encoding="utf-8")
    (root / "src" / "math_util.sdr").write_text(
        "pub def scale(x: Int): Int = x * 3 + 1\n",
        encoding="utf-8",
    )
    if with_c_helper:
        main_src = (
            "use std.str.intToStr\n"
            "use math_util.scale\n"
            'extern "cg_c_add" def cgCAdd(a: Int, b: Int): Int\n'
            "def main(): Void = printLn(intToStr(cgCAdd(scale(10), 11)))\n"
        )
    else:
        main_src = (
            "use std.str.intToStr\n"
            "use math_util.scale\n"
            "def main(): Void = printLn(intToStr(scale(10) + 11))\n"
        )
    (root / "src" / "main.sdr").write_text(main_src, encoding="utf-8")

SHARD_RE = re.compile(r"^[0-9a-f]{2}$")
GEN_RE = re.compile(r"^g_[0-9a-f]{16}$")

with tempfile.TemporaryDirectory(prefix="sidra_cache_gov_") as tmp_s:
    tmp = Path(tmp_s).resolve()
    proj = tmp / "proj"
    create_project(proj, with_c_helper=True)
    # Wait >2s so source file mtime/ctime clear fast_hash's 2000ms racy-mtime guard
    # and `stat_v1.idx` is deterministically flushed even on fast Windows runners.
    time.sleep(2.2)

    # ------------------------------------------------------------------
    # 1. 2-hex sharding layout, generation isolation, warm hits & unified single-file root
    # ------------------------------------------------------------------
    home1 = tmp / "home1"
    cache1 = tmp / "cache1"
    bin1 = tmp / f"app1{exe_ext}"
    env1 = make_env(home1, cache1, {"SIDRA_CACHE_STATS": "1", "SIDRA_CACHE_NO_AUTO_GC": "1"})

    # Cold check + cold build (--dev populates sdri, devcgu, sdrbuild, cgu, deps, native)
    run_cmd([str(sidra_bin), "check"], cwd=proj, env=env1)
    r_cold = run_cmd([str(sidra_bin), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(bin1)], cwd=proj, env=env1)
    r_exec = run_cmd([str(bin1)], cwd=proj, env=env1)
    assert r_exec.stdout.strip() == "42", f"unexpected output: {r_exec.stdout!r}"

    # Verify generation directory structure & 2-hex sharding invariants
    gen_parent = cache1 / "gen"
    assert gen_parent.is_dir(), f"missing gen dir at {gen_parent}"
    gen_dirs = [p for p in gen_parent.iterdir() if p.is_dir() and GEN_RE.match(p.name)]
    assert len(gen_dirs) == 1, f"expected 1 generation dir, got {gen_dirs}"
    g0 = gen_dirs[0]
    assert (g0 / ".meta").is_file(), "missing .meta in generation dir"
    assert (g0 / ".heartbeat").is_file(), "missing .heartbeat in generation dir"
    assert (cache1 / "stat_v1.idx").is_file(), "missing stat_v1.idx at build cache root"

    sharded_roots = [
        g0 / "cgu",
        g0 / "proj" / "deps",
        g0 / "proj" / "sdrbuild",
        g0 / "proj" / "sdri",
        g0 / "proj" / "sdrmeta",
        cache1 / "native",
    ]
    for sr in sharded_roots:
        assert sr.is_dir(), f"expected sharded root {sr}"
        top_files = [p for p in sr.iterdir() if p.is_file()]
        assert not top_files, f"unexpected flat files directly in {sr}: {top_files}"
        shard_dirs = [p for p in sr.iterdir() if p.is_dir()]
        assert shard_dirs, f"expected at least one 2-hex shard dir in {sr}"
        for sd in shard_dirs:
            assert SHARD_RE.match(sd.name), f"non-2-hex shard dir in {sr}: {sd.name}"
            for f in sd.iterdir():
                assert f.is_file(), f"unexpected nested dir in shard {sd}: {f}"

    # Verify warm check hit + warm project build hit + warm native hit
    r_warm_chk = run_cmd([str(sidra_bin), "check"], cwd=proj, env=env1)
    assert "check=hit" in r_warm_chk.stderr, f"expected check=hit, got: {r_warm_chk.stderr}"
    r_warm_bld = run_cmd([str(sidra_bin), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(bin1)], cwd=proj, env=env1)
    assert "project_hit=1" in r_warm_bld.stderr, f"expected project_hit=1, got: {r_warm_bld.stderr}"

    # Delete output binary only -> dev_fast_hit=1 + native_hit=1
    bin1.unlink()
    r_relink = run_cmd([str(sidra_bin), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(bin1)], cwd=proj, env=env1)
    assert "dev_fast_hit=1" in r_relink.stderr and "native_hit=1" in r_relink.stderr, (
        f"expected dev_fast_hit=1 and native_hit=1, got: {r_relink.stderr}"
    )

    # Single-file compilation must respect SIDRA_CACHE_DIR (no pollution of SIDRA_HOME/cache/cgu)
    single_src = tmp / "single.sdr"
    single_src.write_text('def main(): Void = printLn("single-ok")\n', encoding="utf-8")
    single_bin = tmp / f"single{exe_ext}"
    run_cmd([str(sidra_bin), "--runtime", str(sidra_rt), "-o", str(single_bin), str(single_src)], cwd=tmp, env=env1)
    assert run_cmd([str(single_bin)], env=env1).stdout.strip() == "single-ok"
    assert not (home1 / "cache" / "cgu").exists(), "single-file compile polluted SIDRA_HOME/cache/cgu!"
    assert not (home1 / "cache" / "proj").exists(), "single-file compile polluted SIDRA_HOME/cache/proj!"

    # --no-cache must create ZERO files in a fresh SIDRA_CACHE_DIR
    nocache_dir = tmp / "nocache_dir"
    nc_bin = tmp / f"nc_app{exe_ext}"
    run_cmd(
        [str(sidra_bin), "build", "--dev", "--no-cache", "--runtime", str(sidra_rt), "-o", str(nc_bin)],
        cwd=proj,
        env=make_env(home1, nocache_dir),
    )
    assert not nocache_dir.exists() or not any(nocache_dir.rglob("*")), (
        f"--no-cache polluted SIDRA_CACHE_DIR: {list(nocache_dir.rglob('*'))}"
    )

    # ------------------------------------------------------------------
    # 2. Tier 1: Compiler Generation Isolation, Status, Dead Pruning & Installed Protection
    # ------------------------------------------------------------------
    home_gen = tmp / "home_gen"
    (home_gen / "bin").mkdir(parents=True, exist_ok=True)
    bin_installed = home_gen / "bin" / f"sidra{exe_ext}"
    bin_wt_a = tmp / "wt_a" / f"sidra{exe_ext}"
    bin_wt_b = tmp / "wt_b" / f"sidra{exe_ext}"
    bin_wt_c = tmp / "wt_c" / f"sidra{exe_ext}"
    bin_wt_a.parent.mkdir(parents=True, exist_ok=True)
    bin_wt_b.parent.mkdir(parents=True, exist_ok=True)
    bin_wt_c.parent.mkdir(parents=True, exist_ok=True)
    for dst in (bin_installed, bin_wt_a, bin_wt_b, bin_wt_c):
        shutil.copy2(sidra_bin, dst)

    env_g = make_env(home_gen, None, {"SIDRA_CACHE_NO_AUTO_GC": "1"})
    for b in (bin_installed, bin_wt_a, bin_wt_b, bin_wt_c):
        run_cmd([str(b), "check"], cwd=proj, env=env_g)

    gen_root = home_gen / "cache" / "build" / "gen"
    all_gens = sorted(p for p in gen_root.iterdir() if p.is_dir() and GEN_RE.match(p.name))
    assert len(all_gens) == 4, f"expected 4 distinct compiler generations, got {len(all_gens)}"

    # Map each exe path to its generation dir
    exe_to_gen = {}
    for gd in all_gens:
        meta_txt = (gd / ".meta").read_text(encoding="utf-8")
        for ln in meta_txt.splitlines():
            if ln.startswith("exe\t"):
                exe_to_gen[Path(ln.split("\t", 1)[1]).resolve()] = gd
    assert len(exe_to_gen) == 4, f"expected 4 mapped gens, got {exe_to_gen}"

    # Verify status shows [current], [live,installed], [live]
    st_out = run_cmd([str(bin_wt_c), "cache", "status"], env=env_g).stdout
    assert "[current]" in st_out and "[live,installed]" in st_out and "[live]" in st_out, (
        f"unexpected status output:\n{st_out}"
    )

    # Delete wt_a binary -> its generation becomes provably [dead]
    bin_wt_a.unlink()
    st_dead = run_cmd([str(bin_wt_c), "cache", "status"], env=env_g).stdout
    assert "1 dead" in st_dead and "[dead]" in st_dead, f"expected 1 dead gen in status:\n{st_dead}"

    # Dry-run GC reports tier-1 reclamation without removing wt_a's generation
    gc_dry = run_cmd([str(bin_wt_c), "cache", "gc", "--dry-run"], env=env_g).stdout
    assert "Would reclaim" in gc_dry and "tier-1 (generations): 1 gen(s)" in gc_dry, (
        f"unexpected dry-run output:\n{gc_dry}"
    )
    assert exe_to_gen[bin_wt_a.resolve()].exists(), "--dry-run must not delete dead generation"

    # Real GC with --keep-gens 1 prunes dead wt_a AND excess non-installed wt_b,
    # while ALWAYS preserving [current] (wt_c) AND [live,installed] (home_gen/bin/sidra)!
    # Ensure wt_b heartbeat is older than wt_c so wt_b is the excess one.
    old_ts = time.time() - 7200
    os.utime(exe_to_gen[bin_wt_b.resolve()] / ".heartbeat", (old_ts, old_ts))
    gc_real = run_cmd([str(bin_wt_c), "cache", "gc", "--keep-gens", "1"], env=env_g).stdout
    assert "tier-1 (generations): 2 gen(s)" in gc_real, f"expected 2 pruned gens, got:\n{gc_real}"
    assert not exe_to_gen[bin_wt_a.resolve()].exists(), "dead wt_a gen should be pruned"
    assert not exe_to_gen[bin_wt_b.resolve()].exists(), "excess wt_b gen should be pruned under --keep-gens 1"
    assert exe_to_gen[bin_wt_c.resolve()].exists(), "current wt_c gen must be preserved"
    assert exe_to_gen[bin_installed.resolve()].exists(), "installed $SIDRA_HOME/bin/sidra gen must be protected!"

    # Overwriting installed binary (simulating `make install`) marks old installed gen dead;
    # auto-GC respects grace window when grace > age, and prunes when grace == 0.
    old_inst_gen = exe_to_gen[bin_installed.resolve()]
    with open(bin_installed, "ab") as fh:
        fh.write(b"\x00")
    st_superseded = run_cmd([str(bin_wt_c), "cache", "status"], env=env_g).stdout
    assert "[dead]" in st_superseded, f"superseded installed gen must become [dead]:\n{st_superseded}"

    # Auto-GC with 600s grace must NOT delete recently-used dead gen
    run_cmd(
        [str(bin_wt_c), "check"],
        cwd=proj,
        env=make_env(home_gen, None, {
            "SIDRA_CACHE_GC_INTERVAL_SECS": "0",
            "SIDRA_CACHE_GEN_GRACE_SECS": "600",
        }),
    )
    assert old_inst_gen.exists(), "auto-GC violated in-flight grace window for dead generation"

    # Auto-GC with grace=0 automatically reclaims superseded dead generation
    run_cmd(
        [str(bin_wt_c), "check"],
        cwd=proj,
        env=make_env(home_gen, None, {
            "SIDRA_CACHE_GC_INTERVAL_SECS": "0",
            "SIDRA_CACHE_GEN_GRACE_SECS": "0",
        }),
    )
    assert not old_inst_gen.exists(), "auto-GC failed to reclaim superseded dead generation after grace window"

    # ------------------------------------------------------------------
    # 3. Tier 2: Throttled Lazy Touch (Zero Write on Hot Hit) + Idle TTL Decay
    # ------------------------------------------------------------------
    chk_files = list((g0 / "proj" / "sdrmeta").rglob("chk_*.sdrmeta"))
    assert len(chk_files) == 1, f"expected 1 chk_*.sdrmeta file, got {chk_files}"
    chk_f = chk_files[0]

    # Set mtime to 2 hours ago (< 1 day throttle) -> hot hit must NOT touch mtime!
    two_h_ago = int(time.time()) - 7200
    os.utime(chk_f, (two_h_ago, two_h_ago))
    mt_before_hot = chk_f.stat().st_mtime
    r_hot = run_cmd(
        [str(sidra_bin), "check"],
        cwd=proj,
        env=make_env(home1, cache1, {
            "SIDRA_CACHE_STATS": "1",
            "SIDRA_CACHE_NO_AUTO_GC": "1",
            "SIDRA_CACHE_TOUCH_INTERVAL_SECS": "86400",
        }),
    )
    assert "check=hit" in r_hot.stderr, f"expected check=hit, got: {r_hot.stderr}"
    mt_after_hot = chk_f.stat().st_mtime
    assert abs(mt_after_hot - mt_before_hot) < 1.0, (
        f"hot hit unexpectedly modified mtime ({mt_before_hot} -> {mt_after_hot}) within throttle window!"
    )

    # Set mtime to 2 days ago (> 1 day throttle, < 14 day TTL) -> hit MUST lazy-touch mtime to ~now!
    two_d_ago = int(time.time()) - 2 * 86400
    os.utime(chk_f, (two_d_ago, two_d_ago))
    r_lazy = run_cmd(
        [str(sidra_bin), "check"],
        cwd=proj,
        env=make_env(home1, cache1, {
            "SIDRA_CACHE_STATS": "1",
            "SIDRA_CACHE_NO_AUTO_GC": "1",
            "SIDRA_CACHE_TOUCH_INTERVAL_SECS": "86400",
        }),
    )
    assert "check=hit" in r_lazy.stderr
    assert chk_f.stat().st_mtime > time.time() - 60, (
        f"lazy touch did not refresh mtime after >1d idle: {chk_f.stat().st_mtime}"
    )

    # Plant an idle 20-day-old cache file in a 2-hex shard -> 14d TTL expires it while keeping active chk_f!
    stale_shard = g0 / "cgu" / "ff"
    stale_shard.mkdir(parents=True, exist_ok=True)
    stale_file = stale_shard / "cgu_ffffffffffffffffffffffff.o"
    stale_file.write_bytes(b"X" * 4096)
    twenty_d_ago = int(time.time()) - 20 * 86400
    os.utime(stale_file, (twenty_d_ago, twenty_d_ago))

    r_ttl = run_cmd([str(sidra_bin), "cache", "gc", "--max-age", "14d"], env=env1).stdout
    assert not stale_file.exists(), "20-day idle file should be expired by 14d TTL"
    assert chk_f.exists(), "freshly lazy-touched active file must survive 14d TTL"
    assert "tier-2 (idle TTL):" in r_ttl, f"expected tier-2 summary in output:\n{r_ttl}"

    # ------------------------------------------------------------------
    # 4. Tier 3: High-Watermark Safety Backstop (Oldest-First Eviction)
    # ------------------------------------------------------------------
    t3_dir = g0 / "cgu" / "aa"
    t3_dir.mkdir(parents=True, exist_ok=True)
    now_s = int(time.time())
    t3_files = []
    for idx in range(6):
        p = t3_dir / f"cgu_aa000000000000000000000{idx}.o"
        p.write_bytes(b"Z" * (400 * 1024))  # 400 KiB each => 2.4 MiB total
        mt = now_s - (6 - idx) * 300
        os.utime(p, (mt, mt))
        t3_files.append(p)

    # Cap at 1 MB -> target 75% (768 KiB) => oldest files evicted, newest survives!
    r_t3 = run_cmd([str(sidra_bin), "cache", "gc", "--max-mb", "1"], env=env1).stdout
    assert "tier-3 (watermark/disk):" in r_t3, f"expected tier-3 trigger in output:\n{r_t3}"
    assert not t3_files[0].exists(), "oldest file should be evicted by Tier-3 watermark"
    assert t3_files[-1].exists(), "newest file should survive Tier-3 watermark"

    # ------------------------------------------------------------------
    # 5. Safe Legacy Pre-Sharding Flat Reclamation (Zero Collateral Damage)
    # ------------------------------------------------------------------
    home_leg = tmp / "home_leg"
    leg_cache = home_leg / "cache"
    leg_build = leg_cache / "build"
    (leg_build / "cgu").mkdir(parents=True, exist_ok=True)
    (leg_build / "proj" / "sdrbuild").mkdir(parents=True, exist_ok=True)
    (leg_build / "proj" / "sdri").mkdir(parents=True, exist_ok=True)
    (leg_build / "proj" / "sdrmeta").mkdir(parents=True, exist_ok=True)
    (leg_build / "native").mkdir(parents=True, exist_ok=True)
    (leg_cache / "cgu").mkdir(parents=True, exist_ok=True)
    (leg_cache / "proj" / "sdrbuild").mkdir(parents=True, exist_ok=True)
    (leg_cache / "p" / "demo_pkg").mkdir(parents=True, exist_ok=True)

    # Allowlisted legacy flat files (MUST be reclaimed)
    leg_reclaim = [
        leg_build / "cgu" / "cgu_0123456789abcdef01234567.o",
        leg_build / "cgu" / "cgu_s_0123456789abcdef01234567.ref",
        leg_build / "proj" / "p_0123456789abcdef01234567.deps",
        leg_build / "proj" / "sdrbuild" / "bpkg_0123456789abcdef01234567.sdrbuild",
        leg_build / "proj" / "sdri" / "sdri_0123456789abcdef01234567.sdri",
        leg_build / "proj" / "sdrmeta" / "chk_0123456789abcdef01234567.sdrmeta",
        leg_build / "native" / "nat_0123456789abcdef01234567.o",
        leg_cache / "cgu" / "cgu_fedcba9876543210fedcba98.o",
        leg_cache / "proj" / "sdrbuild" / "bmod_fedcba9876543210fedcba98.sdrbuild",
    ]
    for lf in leg_reclaim:
        lf.write_bytes(b"LEGACY_DATA" * 128)

    # Protected non-cache files (MUST NEVER be deleted!)
    user_file = leg_build / "cgu" / "user_notes.txt"
    user_file.write_text("do not delete me\n", encoding="utf-8")
    pkg_file = leg_cache / "p" / "demo_pkg" / "lib.sdr"
    pkg_file.write_text("pub def keep(): Int = 1\n", encoding="utf-8")
    sym_target = tmp / "outside_target.txt"
    sym_target.write_text("outside\n", encoding="utf-8")
    sym_link = leg_cache / "cgu" / "cgu_aaaaaaaaaaaaaaaaaaaaaaaa.o"
    has_symlink = False
    if os.name != "nt":
        sym_link.symlink_to(sym_target)
        has_symlink = True

    env_leg = make_env(home_leg, None, {"SIDRA_CACHE_NO_AUTO_GC": "1"})
    st_leg = run_cmd([str(sidra_bin), "cache", "status"], env=env_leg).stdout
    assert "legacy (pre-sharding flat): 9 files" in st_leg, f"unexpected legacy status:\n{st_leg}"

    gc_leg = run_cmd([str(sidra_bin), "cache", "gc"], env=env_leg).stdout
    assert "legacy (flat cache): 9 file(s)" in gc_leg, f"unexpected legacy gc output:\n{gc_leg}"
    for lf in leg_reclaim:
        assert not lf.exists(), f"legacy cache file was not reclaimed: {lf}"
    assert user_file.exists() and user_file.read_text(encoding="utf-8") == "do not delete me\n", (
        "sidra cache gc deleted an unrelated user file!"
    )
    assert pkg_file.exists(), "sidra cache gc deleted a downloaded package in cache/p/!"
    if has_symlink:
        assert sym_link.is_symlink() and sym_target.exists(), "sidra cache gc must never unlink or follow symlinks!"

    # ------------------------------------------------------------------
    # 6. Concurrency Safety (4 Parallel Builds + Concurrent Auto-GC Lock Contention)
    # ------------------------------------------------------------------
    conc_home = tmp / "conc_home"
    conc_cache = tmp / "conc_cache"
    conc_env = make_env(conc_home, conc_cache, {
        "SIDRA_CACHE_GC_INTERVAL_SECS": "0",
        "SIDRA_CACHE_GEN_GRACE_SECS": "600",
    })
    def worker(wid: int):
        out_b = tmp / f"conc_bin_{wid}{exe_ext}"
        run_cmd(
            [str(sidra_bin), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(out_b)],
            cwd=proj,
            env=conc_env,
        )
        return run_cmd([str(out_b)], env=conc_env).stdout.strip()

    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        results = list(pool.map(worker, range(4)))
    assert results == ["42", "42", "42", "42"], f"parallel build mismatch: {results}"
    assert not (conc_cache / ".gc_lock").exists(), "stale .gc_lock left behind after concurrent auto-GC"
    leftover_tmps = [p for p in conc_cache.rglob("*") if ".sdr_tmp_" in p.name or ".tmp." in p.name]
    assert not leftover_tmps, f"leftover temp files after parallel builds: {leftover_tmps}"

    # ------------------------------------------------------------------
    # 7. `sidra cache clean` Backwards Compatibility & Custom-Root User File Protection (P1-2)
    # ------------------------------------------------------------------
    run_cmd([str(sidra_bin), "check"], cwd=proj, env=env_leg)
    r_cln = run_cmd([str(sidra_bin), "cache", "clean"], env=env_leg).stdout
    assert "Cleaned " in r_cln, f"unexpected clean output: {r_cln}"
    assert pkg_file.exists(), "default cache clean must preserve cache/p/"
    assert not (leg_build / "gen").exists(), "default cache clean must remove build/gen when only Sidra gens existed"
    run_cmd([str(sidra_bin), "cache", "clean", "--all"], env=env_leg)
    assert not pkg_file.exists(), "cache clean --all must remove cache/p/"

    # Custom SIDRA_CACHE_DIR with user directories/files must preserve 4/4 user files under `cache clean`
    cust_cache = tmp / "custom_clean_root"
    run_cmd([str(sidra_bin), "check"], cwd=proj, env=make_env(home1, cust_cache, {"SIDRA_CACHE_NO_AUTO_GC": "1"}))
    cust_keep = [
        cust_cache / "gen" / "sources" / "main.c",
        cust_cache / "native" / "src" / "main.c",
        cust_cache / "cgu" / "README",
        cust_cache / "proj" / "notes",
    ]
    for ck in cust_keep:
        ck.parent.mkdir(parents=True, exist_ok=True)
        ck.write_text("user content\n", encoding="utf-8")
    run_cmd([str(sidra_bin), "cache", "clean"], env=make_env(home1, cust_cache))
    for ck in cust_keep:
        assert ck.exists(), f"custom-root cache clean deleted user file: {ck}"
    # Verified Sidra gen dirs must still have been cleaned
    remaining_real_gens = [p for p in (cust_cache / "gen").iterdir() if p.is_dir() and GEN_RE.match(p.name)]
    assert not remaining_real_gens, f"expected Sidra gens to be cleaned, got: {remaining_real_gens}"

    # ------------------------------------------------------------------
    # 8. P1-1: Intermediate Directory Symlink Traversal Prevention (Legacy GC & Auto-GC)
    # ------------------------------------------------------------------
    if os.name != "nt":
        sym_home = tmp / "sym_mid_home"
        pkg_demo_sdri = sym_home / "cache" / "p" / "demo" / "sdri"
        pkg_demo_sdri.mkdir(parents=True, exist_ok=True)
        pkg_target_file = pkg_demo_sdri / "sdri_0123456789abcdef01234567.sdri"
        pkg_target_file.write_bytes(b"PKG_DATA" * 64)
        mid_cache = tmp / "mid_sym_cache"
        mid_cache.mkdir(parents=True, exist_ok=True)
        (mid_cache / "proj").symlink_to(sym_home / "cache" / "p" / "demo")
        run_cmd([str(sidra_bin), "cache", "gc"], env=make_env(sym_home, mid_cache))
        assert pkg_target_file.exists(), "P1-1: legacy GC traversed intermediate symlink `proj -> cache/p/demo`!"

        # Auto-GC intermediate symlink inside a real generation (`gen/<g>/proj -> ext_pkg`)
        auto_sym_cache = tmp / "auto_sym_cache"
        run_cmd([str(sidra_bin), "check"], cwd=proj, env=make_env(sym_home, auto_sym_cache, {"SIDRA_CACHE_NO_AUTO_GC": "1"}))
        g_auto = next(p for p in (auto_sym_cache / "gen").iterdir() if p.is_dir() and GEN_RE.match(p.name))
        shutil.rmtree(g_auto / "proj")
        ext_pkg = tmp / "ext_pkg_target"
        (ext_pkg / "sdri" / "aa").mkdir(parents=True, exist_ok=True)
        old16 = int(time.time()) - 16 * 86400
        ext_src = ext_pkg / "sdri" / "aa" / "source.sdr"
        ext_sdri = ext_pkg / "sdri" / "aa" / "sdri_0123456789abcdef01234567.sdri"
        for ef in (ext_src, ext_sdri):
            ef.write_text("keep\n", encoding="utf-8")
            os.utime(ef, (old16, old16))
        (g_auto / "proj").symlink_to(ext_pkg)
        stamp_p = auto_sym_cache / ".gc_stamp"
        if stamp_p.exists():
            stamp_p.unlink()
        run_cmd(
            [str(sidra_bin), "check"],
            cwd=proj,
            env=make_env(sym_home, auto_sym_cache, {"SIDRA_CACHE_GC_INTERVAL_SECS": "0"}),
        )
        assert ext_src.exists() and ext_sdri.exists(), "P1-1: auto-GC traversed intermediate symlink `gen/<g>/proj`!"

    # ------------------------------------------------------------------
    # 9. P1-2: Strict Ownership, Non-Regular FIFO, Unverified Gen & Arbitrary Trash Preservation
    # ------------------------------------------------------------------
    own_cache = tmp / "own_cache"
    run_cmd([str(sidra_bin), "check"], cwd=proj, env=make_env(home1, own_cache, {"SIDRA_CACHE_NO_AUTO_GC": "1"}))
    old16 = int(time.time()) - 16 * 86400
    own_keep = [
        own_cache / "native" / "aa" / "notes.md",
        own_cache / "gen" / ".trash_accounting" / "budget.csv",
        own_cache / "gen" / "g_123456789abcdef0" / "sources" / "foo.sdr",
        own_cache / "cgu" / "notes.tmp.md",
    ]
    for okp in own_keep:
        okp.parent.mkdir(parents=True, exist_ok=True)
        okp.write_text("preserve\n", encoding="utf-8")
        os.utime(okp, (old16, old16))
    fifo_path = own_cache / "cgu" / "cgu_0123456789abcdef01234567.o"
    has_fifo = False
    if os.name != "nt" and hasattr(os, "mkfifo"):
        os.mkfifo(fifo_path)
        has_fifo = True

    # Trigger both auto-GC and explicit `sidra cache gc`
    run_cmd(
        [str(sidra_bin), "check"],
        cwd=proj,
        env=make_env(home1, own_cache, {"SIDRA_CACHE_GC_INTERVAL_SECS": "0", "SIDRA_CACHE_GEN_GRACE_SECS": "0"}),
    )
    run_cmd([str(sidra_bin), "cache", "gc", "--max-age", "0"], env=make_env(home1, own_cache))
    for okp in own_keep:
        assert okp.exists(), f"P1-2: GC deleted foreign/unverified file: {okp}"
    if has_fifo:
        assert os.path.exists(fifo_path), "P1-2: GC deleted non-regular FIFO file!"

    # ------------------------------------------------------------------
    # 10. P2: Overflow-Checked `--max-age`, `--max-gb`, `--max-mb`
    # ------------------------------------------------------------------
    ovf_cache = tmp / "ovf_cache"
    run_cmd([str(sidra_bin), "check"], cwd=proj, env=make_env(home1, ovf_cache, {"SIDRA_CACHE_NO_AUTO_GC": "1"}))
    before_ovf = sorted(str(p) for p in ovf_cache.rglob("*.sdrmeta"))
    assert before_ovf, "expected sdrmeta files before overflow test"
    for bad_args in (
        ["cache", "gc", "--max-age", "18014398509481984d"],
        ["cache", "gc", "--max-gb", "999999999999"],
        ["cache", "gc", "--max-mb", "999999999999999"],
    ):
        r_bad = run_cmd([str(sidra_bin)] + bad_args, env=make_env(home1, ovf_cache), check=False)
        assert r_bad.returncode != 0, f"P2: expected overflow rejection for {bad_args}, got rc=0"
    after_ovf = sorted(str(p) for p in ovf_cache.rglob("*.sdrmeta"))
    assert after_ovf == before_ovf, "P2: overflowing GC option deleted fresh cache files!"

    # ------------------------------------------------------------------
    # 11. P1-3 & P1-4: OS RW Lock In-Flight Build Protection & Crash/Epoch-0 Lock Resilience
    # ------------------------------------------------------------------
    if os.name != "nt":
        race_home = tmp / "race_home"
        race_cache = tmp / "race_cache"
        real_cc = os.environ.get("CC", "clang")
        cc_wrap = tmp / "cc_pause_wrap.sh"
        cc_wrap.write_text(
            "#!/bin/sh\n"
            "# Pause ONLY on link step (no `-c` flag) when PAUSE_READY/PAUSE_GO are set\n"
            "is_compile=0\n"
            'for a in "$@"; do\n'
            '  if [ "$a" = "-c" ]; then is_compile=1; fi\n'
            "done\n"
            'if [ "$is_compile" -eq 0 ] && [ -n "${PAUSE_READY:-}" ] && [ -n "${PAUSE_GO:-}" ]; then\n'
            '  touch "$PAUSE_READY"\n'
            '  while [ ! -f "$PAUSE_GO" ]; do sleep 0.05; done\n'
            "fi\n"
            f'exec "{real_cc}" "$@"\n',
            encoding="utf-8",
        )
        cc_wrap.chmod(0o755)

        bins_r = []
        for tag in ("ra", "rb", "rc", "rd"):
            bp = tmp / f"rbin_{tag}" / f"sidra{exe_ext}"
            bp.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(sidra_bin, bp)
            bins_r.append(bp)

        # (11a) 4 non-installed generations: A pauses mid-link, B/C/D trigger auto-GC -> A must finish cleanly!
        ready_a = tmp / "ready_a"
        go_a = tmp / "go_a"
        out_ra = tmp / f"out_ra{exe_ext}"
        env_ra = make_env(race_home, race_cache, {
            "CC": str(cc_wrap),
            "PAUSE_READY": str(ready_a),
            "PAUSE_GO": str(go_a),
        })
        proc_a = subprocess.Popen(
            [str(bins_r[0]), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(out_ra)],
            cwd=proj,
            env=env_ra,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        t0 = time.monotonic()
        while not ready_a.exists():
            assert proc_a.poll() is None, f"proc_a exited early: {proc_a.communicate()}"
            assert time.monotonic() - t0 < 30, "timed out waiting for proc_a to reach link pause"
            time.sleep(0.05)

        # B, C check; expire .gc_stamp; D checks with auto-GC enabled
        for b in (bins_r[1], bins_r[2]):
            run_cmd([str(b), "check"], cwd=proj, env=make_env(race_home, race_cache, {"SIDRA_CACHE_NO_AUTO_GC": "1"}))
        st_f = race_cache / ".gc_stamp"
        if st_f.exists():
            st_f.unlink()
        run_cmd(
            [str(bins_r[3]), "check"],
            cwd=proj,
            env=make_env(race_home, race_cache, {"SIDRA_CACHE_GC_INTERVAL_SECS": "0"}),
        )
        go_a.touch()
        out_a_stdout, out_a_stderr = proc_a.communicate(timeout=30)
        assert proc_a.returncode == 0, f"P1-3 (4-gen race): build A failed!\nstdout={out_a_stdout}\nstderr={out_a_stderr}"
        assert run_cmd([str(out_ra)]).stdout.strip() == "42"

        # (11b) Same-gen warm-hit + disk-pressure auto-GC + blocking manual `gc --max-age 0` serialization
        for obj in race_cache.rglob("*.o"):
            ts120 = int(time.time()) - 120
            os.utime(obj, (ts120, ts120))
        out_ra.unlink()
        ready_w = tmp / "ready_w"
        go_w = tmp / "go_w"
        env_rw = make_env(race_home, race_cache, {
            "CC": str(cc_wrap),
            "PAUSE_READY": str(ready_w),
            "PAUSE_GO": str(go_w),
        })
        proc_w = subprocess.Popen(
            [str(bins_r[0]), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(out_ra)],
            cwd=proj,
            env=env_rw,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        t0 = time.monotonic()
        while not ready_w.exists():
            assert proc_w.poll() is None, f"proc_w exited early: {proc_w.communicate()}"
            assert time.monotonic() - t0 < 30, "timed out waiting for proc_w link pause"
            time.sleep(0.05)

        # Concurrent check with extreme disk-free floor must NOT delete A's warm `.o` files
        run_cmd(
            [str(bins_r[0]), "check"],
            cwd=proj,
            env=make_env(race_home, race_cache, {
                "SIDRA_CACHE_GC_INTERVAL_SECS": "0",
                "SIDRA_CACHE_MIN_FREE_GB": "999999",
            }),
        )
        # Concurrent manual `sidra cache gc --max-age 0` must block on LOCK_EX until proc_w finishes
        proc_gc = subprocess.Popen(
            [str(bins_r[0]), "cache", "gc", "--max-age", "0"],
            env=make_env(race_home, race_cache),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        time.sleep(0.3)
        assert proc_gc.poll() is None, f"P1-3/P1-4: manual gc did not wait for in-flight build LOCK_SH: {proc_gc.communicate()}"

        go_w.touch()
        w_out, w_err = proc_w.communicate(timeout=30)
        assert proc_w.returncode == 0, f"P1-3 (warm+disk+gc race): build failed!\nstdout={w_out}\nstderr={w_err}"
        assert run_cmd([str(out_ra)]).stdout.strip() == "42"
        gc_out, gc_err = proc_gc.communicate(timeout=30)
        assert proc_gc.returncode == 0, f"manual gc failed after build released lock: {gc_out}\n{gc_err}"

        # (11c) P1-4: Epoch-0 `.cache.lock` never wedges auto-GC, and SIGKILL of lock holder releases immediately
        lock_file = race_cache / ".cache.lock"
        os.utime(lock_file, (0, 0))
        if (race_cache / ".gc_stamp").exists():
            (race_cache / ".gc_stamp").unlink()
        run_cmd(
            [str(bins_r[0]), "check"],
            cwd=proj,
            env=make_env(race_home, race_cache, {"SIDRA_CACHE_GC_INTERVAL_SECS": "0"}),
        )
        assert (race_cache / ".gc_stamp").exists(), "P1-4: epoch-0 .cache.lock wedged auto-GC!"

        # Spawn a child holding flock(LOCK_EX), backdate lock mtime by 601s, SIGKILL it -> GC immediately proceeds
        holder = subprocess.Popen(
            [
                sys.executable,
                "-c",
                "import fcntl, os, sys, time; "
                "fd = os.open(sys.argv[1], os.O_CREAT | os.O_RDWR, 0o600); "
                "fcntl.flock(fd, fcntl.LOCK_EX); "
                "open(sys.argv[2], 'w').close(); "
                "time.sleep(60)",
                str(lock_file),
                str(tmp / "holder_ready"),
            ]
        )
        t0 = time.monotonic()
        while not (tmp / "holder_ready").exists():
            assert time.monotonic() - t0 < 10
            time.sleep(0.02)
        os.utime(lock_file, (int(time.time()) - 601, int(time.time()) - 601))
        holder.kill()
        holder.wait(timeout=5)
        r_after_kill = run_cmd([str(bins_r[0]), "cache", "gc"], env=make_env(race_home, race_cache))
        assert r_after_kill.returncode == 0

        # ------------------------------------------------------------------
        # 12. R2 Boundary Closures: Lock Fail-Closed (0400), `.meta` FIFO Non-Blocking, Trailing-Slash Symlink Root
        # ------------------------------------------------------------------
        # (12a) `.cache.lock` mode 0400 must fail closed on explicit `gc`/`clean` and silently skip auto-GC
        if os.geteuid() != 0:
            fc_cache = tmp / "failclosed_cache"
            fc_bin = tmp / f"fc_app{exe_ext}"
            run_cmd(
                [str(sidra_bin), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(fc_bin)],
                cwd=proj,
                env=make_env(race_home, fc_cache, {"SIDRA_CACHE_NO_AUTO_GC": "1"}),
            )
            fc_objs_before = sorted(str(p) for p in fc_cache.rglob("*.o"))
            assert fc_objs_before, "expected cached .o files before 0400 lock test"
            fc_lock = fc_cache / ".cache.lock"
            assert fc_lock.exists(), "expected .cache.lock after cached build"
            fc_lock.chmod(0o400)
            try:
                r_fc_gc = run_cmd([str(sidra_bin), "cache", "gc", "--max-age", "0"], env=make_env(race_home, fc_cache), check=False)
                assert r_fc_gc.returncode != 0, f"expected fail-closed gc on 0400 lock, got rc=0: {r_fc_gc.stdout}"
                r_fc_cln = run_cmd([str(sidra_bin), "cache", "clean"], env=make_env(race_home, fc_cache), check=False)
                assert r_fc_cln.returncode != 0, f"expected fail-closed clean on 0400 lock, got rc=0: {r_fc_cln.stdout}"
                # Auto-GC with expired stamp must silently skip without deleting 20-day-old cache files
                old20 = int(time.time()) - 20 * 86400
                for p in fc_cache.rglob("*.o"):
                    os.utime(p, (old20, old20))
                if (fc_cache / ".gc_stamp").exists():
                    (fc_cache / ".gc_stamp").unlink()
                run_cmd(
                    [str(sidra_bin), "check"],
                    cwd=proj,
                    env=make_env(race_home, fc_cache, {"SIDRA_CACHE_GC_INTERVAL_SECS": "0"}),
                )
                fc_objs_after = sorted(str(p) for p in fc_cache.rglob("*.o"))
                assert fc_objs_after == fc_objs_before, (
                    f"lock failure must not delete cache objects: {fc_objs_before} -> {fc_objs_after}"
                )
            finally:
                fc_lock.chmod(0o600)

        # (12b) FIFO named `.meta` inside a `g_<16hex>` directory must NEVER block `status`, `gc`, or `clean`
        if hasattr(os, "mkfifo"):
            fifo_meta_cache = tmp / "fifo_meta_cache"
            fifo_gen_dir = fifo_meta_cache / "gen" / "g_fedcba9876543210"
            fifo_gen_dir.mkdir(parents=True, exist_ok=True)
            fifo_meta = fifo_gen_dir / ".meta"
            os.mkfifo(fifo_meta)
            for subcmd in (["cache", "status"], ["cache", "gc"], ["cache", "clean"]):
                r_fm = subprocess.run(
                    [str(sidra_bin)] + subcmd,
                    env=make_env(race_home, fifo_meta_cache),
                    capture_output=True,
                    text=True,
                    timeout=10,
                )
                assert r_fm.returncode == 0, f"{subcmd} failed on .meta FIFO: {r_fm.stdout}\n{r_fm.stderr}"
            assert os.path.exists(fifo_meta), ".meta FIFO in unverified gen dir must be preserved"

        # (12c) `SIDRA_CACHE_DIR=/path/to/symlink/` (trailing slash) must NOT follow the symlink root
        real_target = tmp / "real_target_dir"
        (real_target / "cgu").mkdir(parents=True, exist_ok=True)
        target_obj = real_target / "cgu" / "cgu_0123456789abcdef01234567.o"
        target_obj.write_bytes(b"KEEP_TARGET_OBJ" * 32)
        sym_root = tmp / "sym_cache_root"
        sym_root.symlink_to(real_target, target_is_directory=True)
        for trail in (str(sym_root) + "/", str(sym_root) + "///"):
            env_trail = make_env(race_home, None, {"SIDRA_CACHE_DIR": trail})
            r_tg = run_cmd([str(sidra_bin), "cache", "gc"], env=env_trail, check=False)
            assert r_tg.returncode != 0, f"expected gc to reject symlink root '{trail}', got rc=0: {r_tg.stdout}"
            r_tc = run_cmd([str(sidra_bin), "cache", "clean"], env=env_trail, check=False)
            assert r_tc.returncode != 0, f"expected clean to reject symlink root '{trail}', got rc=0: {r_tc.stdout}"
            assert target_obj.exists(), f"trailing-slash symlink root '{trail}' traversed into real target!"

    # ------------------------------------------------------------------
    # 13. Standard XDG Cache Resolution (`SIDRA_CACHE_DIR` > `XDG_CACHE_HOME` > `$HOME/.cache/sidra`)
    #     & Deprecated `$HOME/.sidra/cache` Non-Write + Safe Reclamation
    # ------------------------------------------------------------------
    def make_xdg_env(user_home: Path, xdg_cache=None, sidra_home=None, sidra_cache_dir=None, extra=None):
        env = dict(os.environ)
        env["HOME"] = str(user_home)
        env["USERPROFILE"] = str(user_home)
        env["SIDRA_NO_COLOR"] = "1"
        for k in ("XDG_CACHE_HOME", "SIDRA_HOME", "SIDRA_CACHE_DIR"):
            env.pop(k, None)
        if xdg_cache is not None:
            env["XDG_CACHE_HOME"] = str(xdg_cache)
        if sidra_home is not None:
            env["SIDRA_HOME"] = str(sidra_home)
        if sidra_cache_dir is not None:
            env["SIDRA_CACHE_DIR"] = str(sidra_cache_dir)
        if extra:
            env.update(extra)
        return env

    # (13a) Default XDG fallback `$HOME/.cache/sidra` with pre-existing deprecated `$HOME/.sidra/cache`
    xdg_user_home = tmp / "xdg_user_home"
    dep_cache = xdg_user_home / ".sidra" / "cache"
    (dep_cache / "p" / "demo_pkg").mkdir(parents=True, exist_ok=True)
    dep_pkg = dep_cache / "p" / "demo_pkg" / "lib.sdr"
    dep_pkg.write_text("pub def keep(): Int = 1\n", encoding="utf-8")
    (dep_cache / "build" / "cgu").mkdir(parents=True, exist_ok=True)
    dep_old_obj = dep_cache / "build" / "cgu" / "cgu_0123456789abcdef01234567.o"
    dep_old_obj.write_bytes(b"OLD_FLAT_OBJ" * 64)
    dep_user_note = dep_cache / "build" / "cgu" / "user_keep.txt"
    dep_user_note.write_text("keep me\n", encoding="utf-8")
    (dep_cache / "scripts").mkdir(parents=True, exist_ok=True)
    dep_old_script = dep_cache / "scripts" / "s_0123456789abcdef01234567.deps"
    dep_old_script.write_text("V\t1\n", encoding="utf-8")

    env_xdg_default = make_xdg_env(xdg_user_home, extra={"SIDRA_CACHE_NO_AUTO_GC": "1"})
    run_cmd([str(sidra_bin), "check"], cwd=proj, env=env_xdg_default)
    run_cmd(
        [str(sidra_bin), "eval", "--no-project", "--dev", "--native", "--runtime", str(sidra_rt), 'printLn("xdg-ok")'],
        cwd=tmp,
        env=env_xdg_default,
    )
    default_xdg_root = xdg_user_home / ".cache" / "sidra"
    assert (default_xdg_root / "build" / "gen").is_dir(), f"expected build cache in {default_xdg_root / 'build' / 'gen'}"
    assert (default_xdg_root / "scripts").is_dir() and any((default_xdg_root / "scripts").iterdir()), (
        f"expected script cache in {default_xdg_root / 'scripts'}"
    )
    # Deprecated `$HOME/.sidra/cache` must receive ZERO new build/gen or script files
    assert not (dep_cache / "build" / "gen").exists(), "wrote new generation into deprecated ~/.sidra/cache/build/gen!"
    assert list((dep_cache / "scripts").iterdir()) == [dep_old_script], (
        f"wrote new script into deprecated ~/.sidra/cache/scripts: {list((dep_cache / 'scripts').iterdir())}"
    )

    st_xdg = run_cmd([str(sidra_bin), "cache", "status"], env=env_xdg_default).stdout
    first_hdr = st_xdg.splitlines()[0] if st_xdg.splitlines() else ""
    if os.name == "nt":
        assert default_xdg_root.as_posix().lower() in st_xdg.replace("\\", "/").lower(), (
            f"status should display XDG cache root:\n{st_xdg}"
        )
        assert not ("\\" in first_hdr and "/" in first_hdr), f"mixed path separators in cache status header: {first_hdr!r}"
    else:
        assert str(default_xdg_root) in st_xdg, f"status should display XDG cache root:\n{st_xdg}"
    assert "legacy (" in st_xdg, f"status should report deprecated ~/.sidra/cache legacy entries:\n{st_xdg}"

    # `gc --keep-legacy` preserves deprecated home cache; plain `gc` reclaims allowlisted entries safely
    run_cmd([str(sidra_bin), "cache", "gc", "--keep-legacy"], env=env_xdg_default)
    assert dep_old_obj.exists() and dep_old_script.exists(), "--keep-legacy must preserve deprecated home cache"
    gc_xdg = run_cmd([str(sidra_bin), "cache", "gc"], env=env_xdg_default).stdout
    assert "legacy (flat cache):" in gc_xdg, f"expected legacy reclamation in gc output:\n{gc_xdg}"
    assert not dep_old_obj.exists() and not dep_old_script.exists(), "deprecated home cache entries should be reclaimed by gc"
    assert dep_pkg.exists(), "gc must NEVER delete downloaded packages in ~/.sidra/cache/p/"
    assert dep_user_note.exists(), "gc must NEVER delete unrelated user files in deprecated ~/.sidra/cache/"

    # `clean --all` reaches `~/.sidra/cache/p/` even when active cache is XDG `~/.cache/sidra`
    run_cmd([str(sidra_bin), "cache", "clean", "--all"], env=env_xdg_default)
    assert not dep_pkg.exists(), "cache clean --all must clean ~/.sidra/cache/p/"

    # (13b) `XDG_CACHE_HOME` overrides both `$HOME/.cache/sidra` and `$SIDRA_HOME/cache`
    xdg_custom_base = tmp / "custom_xdg_base"
    xdg_sidra_home = tmp / "xdg_custom_shome"
    env_xdg_custom = make_xdg_env(
        xdg_user_home,
        xdg_cache=xdg_custom_base,
        sidra_home=xdg_sidra_home,
        extra={"SIDRA_CACHE_NO_AUTO_GC": "1"},
    )
    run_cmd([str(sidra_bin), "check"], cwd=proj, env=env_xdg_custom)
    run_cmd(
        [str(sidra_bin), "eval", "--no-project", "--dev", "--native", "--runtime", str(sidra_rt), 'printLn("xdg-custom")'],
        cwd=tmp,
        env=env_xdg_custom,
    )
    assert (xdg_custom_base / "sidra" / "build" / "gen").is_dir(), "XDG_CACHE_HOME/sidra/build/gen missing"
    assert (xdg_custom_base / "sidra" / "scripts").is_dir(), "XDG_CACHE_HOME/sidra/scripts missing"
    assert not (xdg_sidra_home / "cache" / "build").exists(), "XDG_CACHE_HOME should take precedence over SIDRA_HOME/cache"

    # (13c) Relative `XDG_CACHE_HOME` is ignored per XDG Base Directory Spec -> falls back to `$HOME/.cache/sidra`
    xdg_rel_home = tmp / "xdg_rel_home"
    env_xdg_rel = make_xdg_env(xdg_rel_home, xdg_cache="relative/xdg/dir", extra={"SIDRA_CACHE_NO_AUTO_GC": "1"})
    run_cmd([str(sidra_bin), "check"], cwd=proj, env=env_xdg_rel)
    assert (xdg_rel_home / ".cache" / "sidra" / "build" / "gen").is_dir(), (
        "relative XDG_CACHE_HOME should be ignored in favor of $HOME/.cache/sidra"
    )
    assert not (proj / "relative").exists(), "relative XDG_CACHE_HOME must not create local directory"

    # (13d) `SIDRA_CACHE_DIR` takes highest precedence over `XDG_CACHE_HOME`
    xdg_overridden_base = tmp / "xdg_overridden_base"
    explicit_cache_dir = tmp / "explicit_sidra_cache_dir"
    env_explicit = make_xdg_env(
        xdg_user_home,
        xdg_cache=xdg_overridden_base,
        sidra_cache_dir=explicit_cache_dir,
        extra={"SIDRA_CACHE_NO_AUTO_GC": "1"},
    )
    run_cmd([str(sidra_bin), "check"], cwd=proj, env=env_explicit)
    assert (explicit_cache_dir / "gen").is_dir(), "SIDRA_CACHE_DIR must take precedence over XDG_CACHE_HOME"
    assert not (xdg_overridden_base / "sidra" / "build").exists(), "SIDRA_CACHE_DIR should prevent writes to XDG_CACHE_HOME/sidra/build"

    # ------------------------------------------------------------------
    # 14. Auto-GC Byte-Cap Enforcement (`SIDRA_CACHE_MAX_MB`), Deterministic LRU Tie-Breaking,
    #     Stale `watch-live` Cleanup & Concurrent Cap Safety
    # ------------------------------------------------------------------
    cap_home = tmp / "cap_home"
    cap_xdg = tmp / "cap_xdg"
    cap_build = cap_xdg / "sidra" / "build"
    cap_bin = tmp / f"cap_app{exe_ext}"
    env_cap_seed = make_xdg_env(cap_home, xdg_cache=cap_xdg, extra={"SIDRA_CACHE_NO_AUTO_GC": "1"})
    run_cmd([str(sidra_bin), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(cap_bin)], cwd=proj, env=env_cap_seed)
    g_cap = next(p for p in (cap_build / "gen").iterdir() if p.is_dir() and GEN_RE.match(p.name))

    # Plant 8 recent (10s..80s old, all INSIDE 600s grace window!) 300 KiB `.o` files (2.4 MiB total)
    cap_cgu_dir = g_cap / "cgu" / "bb"
    cap_cgu_dir.mkdir(parents=True, exist_ok=True)
    now_cap = int(time.time())
    cap_planted = []
    for idx in range(8):
        fp = cap_cgu_dir / f"cgu_bb000000000000000000000{idx}.o"
        fp.write_bytes(b"C" * (300 * 1024))
        mt = now_cap - (8 - idx) * 10
        os.utime(fp, (mt, mt))
        cap_planted.append(fp)

    # Also plant one stale (20m old) and one fresh (5s old) `watch-live/` binary
    wl_dir = cap_xdg / "sidra" / "watch-live"
    wl_dir.mkdir(parents=True, exist_ok=True)
    wl_stale = wl_dir / f"w_99999_0{exe_ext}"
    wl_fresh = wl_dir / f"w_99999_1{exe_ext}"
    wl_stale.write_bytes(b"W" * 4096)
    wl_fresh.write_bytes(b"W" * 4096)
    os.utime(wl_stale, (now_cap - 1200, now_cap - 1200))
    os.utime(wl_fresh, (now_cap - 5, now_cap - 5))

    # Trigger normal auto-GC during build with SIDRA_CACHE_MAX_MB=1 and default 600s grace:
    # oldest planted files MUST be evicted down to ~75% (768 KiB) while newest & active build survive!
    cap_bin.unlink()
    env_cap_auto = make_xdg_env(
        cap_home,
        xdg_cache=cap_xdg,
        extra={
            "SIDRA_CACHE_MAX_MB": "1",
            "SIDRA_CACHE_GC_INTERVAL_SECS": "0",
            "SIDRA_CACHE_GEN_GRACE_SECS": "600",
        },
    )
    run_cmd([str(sidra_bin), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(cap_bin)], cwd=proj, env=env_cap_auto)
    assert run_cmd([str(cap_bin)], env=env_cap_auto).stdout.strip() == "42"
    assert not cap_planted[0].exists() and not cap_planted[1].exists(), (
        "auto-GC failed to evict oldest recent files when over SIDRA_CACHE_MAX_MB=1!"
    )
    assert cap_planted[-1].exists(), "newest planted file should survive 75% watermark target"
    assert not wl_stale.exists(), "auto-GC should reclaim stale watch-live binary older than 10m"
    assert wl_fresh.exists(), "auto-GC must preserve fresh watch-live binary"

    # (14b) `SIDRA_CACHE_MAX_MB=0` disables byte cap
    cap_zero_dir = g_cap / "cgu" / "cc"
    cap_zero_dir.mkdir(parents=True, exist_ok=True)
    zero_files = []
    for idx in range(5):
        fp = cap_zero_dir / f"cgu_cc000000000000000000000{idx}.o"
        fp.write_bytes(b"D" * (400 * 1024))
        zero_files.append(fp)
    env_cap_zero = make_xdg_env(
        cap_home,
        xdg_cache=cap_xdg,
        extra={"SIDRA_CACHE_MAX_MB": "0", "SIDRA_CACHE_MIN_FREE_GB": "0"},
    )
    run_cmd([str(sidra_bin), "cache", "gc"], env=env_cap_zero)
    for zf in zero_files:
        assert zf.exists(), f"SIDRA_CACHE_MAX_MB=0 should disable byte-cap eviction, but deleted {zf}"

    # (14c) Deterministic tie-breaking when mtimes are identical (use a clean cache dir)
    tie_xdg = tmp / "tie_xdg"
    env_tie = make_xdg_env(cap_home, xdg_cache=tie_xdg, extra={"SIDRA_CACHE_NO_AUTO_GC": "1"})
    run_cmd([str(sidra_bin), "check"], cwd=proj, env=env_tie)
    g_tie = next(p for p in (tie_xdg / "sidra" / "build" / "gen").iterdir() if p.is_dir() and GEN_RE.match(p.name))
    tie_dir = g_tie / "cgu" / "dd"
    tie_dir.mkdir(parents=True, exist_ok=True)
    same_ts = int(time.time()) - 5
    tie_files = []
    for idx in range(5):
        fp = tie_dir / f"cgu_dd000000000000000000000{idx}.o"
        fp.write_bytes(b"T" * (400 * 1024))
        os.utime(fp, (same_ts, same_ts))
        tie_files.append(fp)
    run_cmd(
        [str(sidra_bin), "cache", "gc", "--max-mb", "1"],
        env=make_xdg_env(cap_home, xdg_cache=tie_xdg, extra={"SIDRA_CACHE_MIN_FREE_GB": "0"}),
    )
    assert not tie_files[0].exists(), "lowest lexical filename should be evicted first on tied mtime"
    assert tie_files[-1].exists(), "highest lexical filename should survive on tied mtime"

    # (14d) Concurrent auto-GC under `SIDRA_CACHE_MAX_MB=1` with 4 parallel builds
    conc_cap_xdg = tmp / "conc_cap_xdg"
    conc_cap_env = make_xdg_env(
        cap_home,
        xdg_cache=conc_cap_xdg,
        extra={"SIDRA_CACHE_MAX_MB": "1", "SIDRA_CACHE_GC_INTERVAL_SECS": "0"},
    )
    def cap_worker(wid: int):
        out_b = tmp / f"conc_cap_bin_{wid}{exe_ext}"
        run_cmd(
            [str(sidra_bin), "build", "--dev", "--runtime", str(sidra_rt), "-o", str(out_b)],
            cwd=proj,
            env=conc_cap_env,
        )
        return run_cmd([str(out_b)], env=conc_cap_env).stdout.strip()

    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        cap_results = list(pool.map(cap_worker, range(4)))
    assert cap_results == ["42", "42", "42", "42"], f"concurrent cap build mismatch: {cap_results}"

    # ------------------------------------------------------------------
    # 15. R1 Regressions:
    #     (15a) P1-1: `scripts/` count/byte eviction & tmp sweep strictly preserve user files, dirs & symlinks
    #     (15b) P1-2: XDG root & `~/.sidra/cache` resolving to same physical dir must NEVER self-deadlock on `cache gc`
    #     (15c) P1-3: Active `sidra run --watch` binary aged >600s survives auto-GC/gc/clean; reclaimed after SIGKILL
    # ------------------------------------------------------------------
    # (15a) P1-1: Plant foreign files/dirs/symlinks matching loose `s_*`, `e_*`, `*.tmp.*` names in `scripts/`
    p11_home = tmp / "p11_home"
    p11_xdg = tmp / "p11_xdg"
    p11_scripts = p11_xdg / "sidra" / "scripts"
    p11_scripts.mkdir(parents=True, exist_ok=True)
    old_20m = int(time.time()) - 1200
    p11_keep_files = [
        p11_scripts / "s_user_notes.txt",
        p11_scripts / "e_custom_data.bin",
        p11_scripts / "user.tmp.txt",
        p11_scripts / "s_keep_dir" / "nested.txt",
        p11_scripts / "e_keep_dir" / "nested.txt",
        p11_scripts / "dir.tmp.1" / "nested.txt",
    ]
    for kf in p11_keep_files:
        kf.parent.mkdir(parents=True, exist_ok=True)
        kf.write_bytes(b"KEEP_USER_DATA" * 4096)
        os.utime(kf, (old_20m, old_20m))
        if kf.parent != p11_scripts:
            os.utime(kf.parent, (old_20m, old_20m))
    p11_sym_target = tmp / "p11_outside.txt"
    p11_sym_target.write_text("outside-keep\n", encoding="utf-8")
    p11_sym = p11_scripts / "s_0123456789abcdef01234567.v0123456789ab_1_0"
    if os.name != "nt":
        p11_sym.symlink_to(p11_sym_target)
    # Plant: (i) 25h-aged genuine Sidra script tmp binary & `.dSYM` (MUST be reclaimed),
    # (ii) 650s-aged active script tmp binary & `.deps.tmp` (MUST survive 24h threshold),
    # (iii) 25h-aged non-binary `.sdr_tmp_*.dSYM` & `*.deps.tmp.*.dSYM` dirs (MUST survive).
    old_25h = int(time.time()) - 25 * 3600
    age_650s = int(time.time()) - 650
    p11_stale_tmp = p11_scripts / "s_0123456789abcdef01234567.tmp.99999"
    p11_stale_tmp.write_bytes(b"TMP" * 64)
    os.utime(p11_stale_tmp, (old_25h, old_25h))
    p11_stale_tmp_dsym = p11_scripts / "s_0123456789abcdef01234567.tmp.99999.dSYM" / "inner.txt"
    p11_stale_tmp_dsym.parent.mkdir(parents=True, exist_ok=True)
    p11_stale_tmp_dsym.write_text("dsym\n", encoding="utf-8")
    os.utime(p11_stale_tmp_dsym.parent, (old_25h, old_25h))

    p11_active_tmp_bin = p11_scripts / "s_0123456789abcdef01234567.tmp.99998"
    p11_active_tmp_deps = p11_scripts / "s_0123456789abcdef01234567.deps.tmp.99998"
    for af in (p11_active_tmp_bin, p11_active_tmp_deps):
        af.write_bytes(b"ACTIVE_RUN" * 16)
        os.utime(af, (age_650s, age_650s))

    p11_nonbin_dsym_keep = [
        p11_scripts / ".sdr_tmp_42_2.dSYM" / "personal" / "notes.txt",
        p11_scripts / "s_0123456789abcdef01234567.deps.tmp.42.dSYM" / "personal" / "notes.txt",
    ]
    for dk in p11_nonbin_dsym_keep:
        dk.parent.mkdir(parents=True, exist_ok=True)
        dk.write_text("preserve\n", encoding="utf-8")
        os.utime(dk.parent.parent, (old_25h, old_25h))

    env_p11 = make_xdg_env(
        p11_home,
        xdg_cache=p11_xdg,
        extra={"SIDRA_CACHE_MAX_MB": "1", "SIDRA_SCRIPT_CACHE_MAX": "2", "SIDRA_CACHE_GC_INTERVAL_SECS": "0"},
    )
    run_cmd([str(sidra_bin), "check"], cwd=proj, env=env_p11)
    for k in range(4):
        run_cmd(
            [str(sidra_bin), "eval", "--no-project", "--dev", "--native", "--runtime", str(sidra_rt), f'printLn("p11_{k}")'],
            cwd=tmp,
            env=env_p11,
        )
    for kf in p11_keep_files + p11_nonbin_dsym_keep:
        assert kf.exists(), f"P1-1/P1-C: script cache eviction deleted unrelated user file/dir: {kf}"
    if os.name != "nt":
        assert p11_sym.is_symlink() and p11_sym_target.exists(), "P1-1: script eviction unlinked or followed symlink!"
    assert not p11_stale_tmp.exists(), "P1-1: genuine >24h stale Sidra script tmp file should be reclaimed"
    assert not p11_stale_tmp_dsym.parent.exists(), "P1-C: genuine >24h stale script tmp binary .dSYM should be reclaimed"
    assert p11_active_tmp_bin.exists() and p11_active_tmp_deps.exists(), (
        "P1-B: 650s-aged active script tmp files must survive conservative 24h cleanup window"
    )

    # (15a-posix) P1-A: On POSIX, literal `\` in XDG_CACHE_HOME/SIDRA_HOME must NOT be rewritten to `/`
    if os.name != "nt":
        bs_root = tmp / "p1a_bs"
        bs_lit = bs_root / "a\\b"
        bs_split = bs_root / "a" / "b"
        bs_lit_obj = bs_lit / "sidra" / "build" / "native" / "aa" / ("nat_" + "a" * 24 + ".o")
        bs_split_obj = bs_split / "sidra" / "build" / "native" / "aa" / ("nat_" + "a" * 24 + ".o")
        bs_lit_obj.parent.mkdir(parents=True, exist_ok=True)
        bs_split_obj.parent.mkdir(parents=True, exist_ok=True)
        bs_lit_obj.write_bytes(b"LIT" * 64)
        bs_split_obj.write_bytes(b"SPLIT" * 64)
        env_bs = make_xdg_env(bs_root / "home", xdg_cache=bs_lit, extra={"SIDRA_CACHE_NO_AUTO_GC": "1"})
        run_cmd([str(sidra_bin), "check"], cwd=proj, env=env_bs)
        run_cmd([str(sidra_bin), "cache", "clean", "--native"], env=env_bs)
        assert (bs_lit / "sidra" / "build" / "gen").is_dir(), "P1-A: check did not write to literal backslash XDG dir"
        assert not (bs_split / "sidra" / "build" / "gen").exists(), "P1-A: check wrote to wrong split-slash dir!"
        assert not bs_lit_obj.exists(), "P1-A: clean --native did not clean literal backslash XDG dir"
        assert bs_split_obj.exists(), "P1-A: clean --native deleted file in unrelated split-slash dir!"

    # (15b) P1-2: XDG root and `$HOME/.sidra/cache` resolving to same physical dir (symlink / parent symlink / `..` alias)
    p12_home = tmp / "p12_home"
    p12_real_cache = p12_home / ".sidra" / "cache"
    p12_real_cache.mkdir(parents=True, exist_ok=True)
    env_p12_cases = []
    if os.name != "nt":
        # Direct symlink: `$XDG_CACHE_HOME/sidra -> $HOME/.sidra/cache`
        p12_sym_xdg = tmp / "p12_sym_xdg"
        p12_sym_xdg.mkdir(parents=True, exist_ok=True)
        (p12_sym_xdg / "sidra").symlink_to(p12_real_cache, target_is_directory=True)
        env_p12_cases.append(("symlink", make_xdg_env(p12_home, xdg_cache=p12_sym_xdg, extra={"SIDRA_CACHE_NO_AUTO_GC": "1"})))

        # Parent symlink: `link_home -> real_home` + `xdg_link_base/sidra -> real_home/.sidra/cache`
        p12_same_base = tmp / "p12_same_base"
        (p12_same_base / "real_home" / ".sidra" / "cache").mkdir(parents=True, exist_ok=True)
        (p12_same_base / "link_home").symlink_to(p12_same_base / "real_home", target_is_directory=True)
        (p12_same_base / "xdg_link_base").mkdir(parents=True, exist_ok=True)
        (p12_same_base / "xdg_link_base" / "sidra").symlink_to(
            p12_same_base / "real_home" / ".sidra" / "cache", target_is_directory=True
        )
        env_p12_cases.append((
            "parent_symlink",
            make_xdg_env(
                p12_same_base / "link_home",
                xdg_cache=p12_same_base / "xdg_link_base",
                extra={"SIDRA_CACHE_NO_AUTO_GC": "1"},
            ),
        ))
    # Cross-platform `..` alias: `$HOME/.sidra/cache` vs `$SIDRA_HOME` containing `..`
    p12_dot_sub = p12_home / ".sidra" / "sub"
    p12_dot_sub.mkdir(parents=True, exist_ok=True)
    env_p12_dot = make_xdg_env(
        p12_home,
        sidra_home=p12_dot_sub / "..",
        extra={"SIDRA_CACHE_NO_AUTO_GC": "1"},
    )
    run_cmd([str(sidra_bin), "check"], cwd=proj, env=env_p12_dot)
    gc_p12_dot = subprocess.run(
        [str(sidra_bin), "cache", "gc"],
        env=env_p12_dot,
        capture_output=True,
        text=True,
        timeout=10,
    )
    assert gc_p12_dot.returncode == 0, f"P1-2 (dotdot) gc failed: {gc_p12_dot.stdout}\n{gc_p12_dot.stderr}"

    for case_name, env_p12 in env_p12_cases:
        run_cmd([str(sidra_bin), "check"], cwd=proj, env=env_p12)
        st_p12 = subprocess.run(
            [str(sidra_bin), "cache", "status"],
            env=env_p12,
            capture_output=True,
            text=True,
            timeout=10,
        )
        assert st_p12.returncode == 0, f"P1-2 ({case_name}) status failed: {st_p12.stderr}"
        assert "legacy (" not in st_p12.stdout, (
            f"P1-2 ({case_name}): same physical dir should not be listed as deprecated legacy:\n{st_p12.stdout}"
        )
        gc_p12 = subprocess.run(
            [str(sidra_bin), "cache", "gc"],
            env=env_p12,
            capture_output=True,
            text=True,
            timeout=10,
        )
        assert gc_p12.returncode == 0, f"P1-2 ({case_name}) gc failed/deadlocked: {gc_p12.stdout}\n{gc_p12.stderr}"
        p12_gens = list((Path(env_p12["XDG_CACHE_HOME"]) / "sidra" / "build" / "gen").glob("g_*"))
        assert len(p12_gens) == 1, f"P1-2 ({case_name}): gc self-deleted active generation! {p12_gens}"

    # (15c) P1-3: Active `sidra run --watch` binary aged >600s survives auto-GC, `cache gc --max-age 0`, and `cache clean`;
    #             after SIGKILL of the watch process, auto-GC reclaims the dead orphan binary + lock cleanly!
    if os.name != "nt":
        p13_home = tmp / "p13_home"
        p13_xdg = tmp / "p13_xdg"
        p13_ready = tmp / "p13_watch_ready"
        p13_stop = tmp / "p13_watch_stop"
        p13_script = tmp / "p13_watch_app.sdr"
        p13_script.write_text(
            "use sys.fs.{writeFile, fileExists}\n"
            "use sys.time.sleepMs\n"
            "def main(): Void = {\n"
            f'    let _ = writeFile("{p13_ready.as_posix()}", "ready\\n");\n'
            "    let ticks = cell 0;\n"
            f'    while (!fileExists("{p13_stop.as_posix()}") && @ticks < 150) {{ sleepMs(100); ticks <- @ticks + 1 }}\n'
            "}\n",
            encoding="utf-8",
        )
        env_p13_watch = make_xdg_env(p13_home, xdg_cache=p13_xdg, extra={"SIDRA_CACHE_NO_AUTO_GC": "1"})
        watch_proc = subprocess.Popen(
            [str(sidra_bin), "run", "--watch", "--no-project", "--dev", "--runtime", str(sidra_rt), str(p13_script)],
            cwd=tmp,
            env=env_p13_watch,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        try:
            t0 = time.monotonic()
            while not p13_ready.exists():
                assert watch_proc.poll() is None, f"P1-3: watch exited early: {watch_proc.communicate()}"
                assert time.monotonic() - t0 < 30, "P1-3: timed out waiting for watch child ready marker"
                time.sleep(0.05)

            wl_p13_dir = p13_xdg / "sidra" / "watch-live"
            wl_bins = [p for p in wl_p13_dir.iterdir() if p.is_file() and p.name.startswith("w_") and not p.name.endswith(".lock")]
            wl_locks = [p for p in wl_p13_dir.iterdir() if p.is_file() and p.name.endswith(".lock")]
            assert len(wl_bins) == 1 and len(wl_locks) == 1, f"P1-3: expected 1 watch bin + 1 lock, got {wl_bins}, {wl_locks}"
            active_wbin = wl_bins[0]
            active_wlock = wl_locks[0]

            # Backdate active watch binary & lock by 650s (> 600s kStaleTmpAgeMs!)
            age_650 = int(time.time()) - 650
            os.utime(active_wbin, (age_650, age_650))
            os.utime(active_wlock, (age_650, age_650))

            # Trigger auto-GC, `cache gc --max-age 0`, AND `cache clean` while watch is STILL LIVE
            env_p13_gc = make_xdg_env(p13_home, xdg_cache=p13_xdg, extra={"SIDRA_CACHE_GC_INTERVAL_SECS": "0"})
            run_cmd([str(sidra_bin), "check"], cwd=proj, env=env_p13_gc)
            assert active_wbin.exists() and active_wlock.exists(), "P1-3: auto-GC deleted live watch binary aged >600s!"
            run_cmd([str(sidra_bin), "cache", "gc", "--max-age", "0"], env=env_p13_gc)
            assert active_wbin.exists() and active_wlock.exists(), "P1-3: cache gc --max-age 0 deleted live watch binary!"
            run_cmd([str(sidra_bin), "cache", "clean", "--scripts"], env=env_p13_gc)
            assert active_wbin.exists() and active_wlock.exists(), "P1-3: cache clean --scripts deleted live watch binary!"
        finally:
            # Simulate hard crash (SIGKILL) of watch parent, and signal child to exit cleanly so zero orphan procs remain
            watch_proc.kill()
            watch_proc.wait(timeout=5)
            p13_stop.write_text("stop\n", encoding="utf-8")

        # Now the watch process is dead -> kernel released LOCK_SH -> auto-GC MUST reclaim orphan binary + lock!
        env_p13_after = make_xdg_env(p13_home, xdg_cache=p13_xdg, extra={"SIDRA_CACHE_GC_INTERVAL_SECS": "0"})
        run_cmd([str(sidra_bin), "check"], cwd=proj, env=env_p13_after)
        assert not active_wbin.exists(), "P1-3: auto-GC failed to reclaim dead watch binary after SIGKILL!"
        assert not active_wlock.exists(), "P1-3: auto-GC failed to reclaim dead watch lock after SIGKILL!"

    # (15d) Tier-2 unlink failure must NOT enqueue expired non-temp files into Tier-3 survivors
    if os.name != "nt" and os.geteuid() != 0:
        t2_home = tmp / "t2_fail_home"
        t2_bcache = tmp / "t2_fail_build"
        t2_nat_exp_dir = t2_bcache / "native" / "aa"
        t2_nat_fresh_dir = t2_bcache / "native" / "bb"
        t2_nat_exp_dir.mkdir(parents=True)
        t2_nat_fresh_dir.mkdir(parents=True)
        t2_exp_file = t2_nat_exp_dir / "nat_000000000000000000000001.o"
        t2_fresh_file = t2_nat_fresh_dir / "nat_000000000000000000000002.o"
        t2_exp_file.write_bytes(b"x" * (2 * 1024 * 1024))
        old_ts = int(time.time()) - 2 * 86400
        os.utime(t2_exp_file, (old_ts, old_ts))
        env_t2 = make_xdg_env(t2_home, extra={"SIDRA_CACHE_DIR": str(t2_bcache), "SIDRA_CACHE_NO_AUTO_GC": "1"})
        try:
            t2_nat_exp_dir.chmod(0o555)
            # Case A: only expired read-only 2 MiB object under 1 MiB cap -> Tier-2 fails, Tier-3 must NOT run
            r_t2a = run_cmd([str(sidra_bin), "cache", "gc", "--max-age", "1d", "--max-mb", "1"], env=env_t2).stdout
            assert "tier-3 (watermark/disk):" not in r_t2a, f"T2-fail (Case A): expired unlink-failed file entered Tier-3:\n{r_t2a}"
            assert t2_exp_file.exists(), "T2-fail (Case A): read-only expired file should remain"
            # Case B (control): add fresh 2 MiB object -> Tier-3 MUST enqueue & evict only the fresh file
            t2_nat_fresh_dir.mkdir(parents=True, exist_ok=True)
            t2_fresh_file.write_bytes(b"y" * (2 * 1024 * 1024))
            r_t2b = run_cmd([str(sidra_bin), "cache", "gc", "--max-age", "1d", "--max-mb", "1"], env=env_t2).stdout
            assert "tier-3 (watermark/disk): 1 file(s)" in r_t2b, f"T2-fail (Case B): expected Tier-3 to evict only the fresh file:\n{r_t2b}"
            assert not t2_fresh_file.exists(), "T2-fail (Case B): fresh file should have been evicted by Tier-3"
            assert t2_exp_file.exists(), "T2-fail (Case B): read-only expired file should remain"
        finally:
            t2_nat_exp_dir.chmod(0o755)

    # (15e) Cross-generation content-addressed CGU `.o` promotion (A1):
    #       A freshly linked compiler copy (new exe path/inode -> new gen ID) reuses identical
    #       LLVM IR CGU `.o` files from a verified sibling generation with zero clang recompilation,
    #       while preserving Tier-1 self-containment (deleting gen A leaves gen B's promoted `.o` intact)
    #       and never following symlinks or reading from unverified gen dirs.
    sib_home = tmp / "sib_home"
    sib_cache = tmp / "sib_cache"
    sib_bin_a = tmp / "sib_comp_a" / f"sidra{exe_ext}"
    sib_bin_b = tmp / "sib_comp_b" / f"sidra{exe_ext}"
    sib_bin_a.parent.mkdir(parents=True, exist_ok=True)
    sib_bin_b.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(sidra_bin, sib_bin_a)
    shutil.copy2(sidra_bin, sib_bin_b)
    sib_out_a = tmp / f"sib_app_a{exe_ext}"
    sib_out_b = tmp / f"sib_app_b{exe_ext}"
    env_sib = make_env(sib_home, sib_cache, {"SIDRA_CACHE_STATS": "1", "SIDRA_CACHE_NO_AUTO_GC": "1"})
    r_sib_a = run_cmd([str(sib_bin_a), "build", "--release", "--runtime", str(sidra_rt), "-o", str(sib_out_a)], cwd=proj, env=env_sib)
    assert run_cmd([str(sib_out_a)], cwd=proj, env=env_sib).stdout.strip() == "42"
    gens_after_a = [p for p in (sib_cache / "gen").iterdir() if p.is_dir() and GEN_RE.match(p.name)]
    assert len(gens_after_a) == 1, f"expected 1 gen after build A, got {gens_after_a}"
    gen_a = gens_after_a[0]
    r_sib_b = run_cmd([str(sib_bin_b), "build", "--release", "--runtime", str(sidra_rt), "-o", str(sib_out_b)], cwd=proj, env=env_sib)
    assert run_cmd([str(sib_out_b)], cwd=proj, env=env_sib).stdout.strip() == "42"
    m_cgu = re.search(r"cgu_hit=(\d+)\s+cgu_miss=(\d+)", r_sib_b.stderr)
    assert m_cgu and int(m_cgu.group(1)) > 0 and int(m_cgu.group(2)) == 0, (
        f"A1 sibling-gen CGU promotion expected cgu_hit>0 cgu_miss=0, got:\n{r_sib_b.stderr}"
    )
    gens_after_b = [p for p in (sib_cache / "gen").iterdir() if p.is_dir() and GEN_RE.match(p.name)]
    assert len(gens_after_b) == 2, f"expected 2 gens after build B, got {gens_after_b}"
    gen_b = [p for p in gens_after_b if p != gen_a][0]
    # Deleting gen_a must leave gen_b completely self-contained (promoted copies, not symlinks)
    shutil.rmtree(gen_a)
    sib_out_b.unlink()
    r_sib_b2 = run_cmd([str(sib_bin_b), "build", "--release", "--runtime", str(sidra_rt), "-o", str(sib_out_b)], cwd=proj, env=env_sib)
    m_cgu2 = re.search(r"cgu_hit=(\d+)\s+cgu_miss=(\d+)", r_sib_b2.stderr)
    assert (m_cgu2 and int(m_cgu2.group(2)) == 0) or "project_hit=1" in r_sib_b2.stderr, (
        f"gen B lost self-containment after deleting gen A:\n{r_sib_b2.stderr}"
    )
    assert run_cmd([str(sib_out_b)], cwd=proj, env=env_sib).stdout.strip() == "42"

    # (15e-2) Unverified sibling gen dirs (empty `.meta` or mismatched `gen` ID) MUST NOT be promoted from
    for bad_tag, bad_meta in [
        ("empty_meta", ""),
        ("wrong_gen", "#sidra-gen-v1\ngen\tg_0000000000000000\nexe\t/tmp/fake\nfp\tabcdef\n"),
    ]:
        bad_cache = tmp / f"sib_bad_{bad_tag}"
        bad_out = tmp / f"sib_bad_{bad_tag}_out{exe_ext}"
        fake_gen = bad_cache / "gen" / "g_deadbeefdeadbeef"
        shutil.copytree(gen_b / "cgu", fake_gen / "cgu")
        (fake_gen / ".meta").write_text(bad_meta, encoding="utf-8")
        r_bad = run_cmd(
            [str(sib_bin_a), "build", "--release", "--runtime", str(sidra_rt), "-o", str(bad_out)],
            cwd=proj,
            env=make_env(sib_home, bad_cache, {"SIDRA_CACHE_STATS": "1", "SIDRA_CACHE_NO_AUTO_GC": "1"}),
        )
        m_bad = re.search(r"cgu_hit=(\d+)\s+cgu_miss=(\d+)", r_bad.stderr)
        assert m_bad and int(m_bad.group(1)) == 0 and int(m_bad.group(2)) > 0, (
            f"A1 P1-3 ({bad_tag}): promoted from unverified sibling gen! stderr:\n{r_bad.stderr}"
        )

    # (15e-3) SIDRA_TARGET_CPU=native MUST disable cross-generation CGU promotion (microarchitecture safety)
    nat_cache = tmp / "sib_native_cpu_cache"
    nat_out_a = tmp / f"sib_nat_a{exe_ext}"
    nat_out_b = tmp / f"sib_nat_b{exe_ext}"
    env_nat = make_env(sib_home, nat_cache, {
        "SIDRA_CACHE_STATS": "1",
        "SIDRA_CACHE_NO_AUTO_GC": "1",
        "SIDRA_TARGET_CPU": "native",
    })
    run_cmd([str(sib_bin_a), "build", "--release", "--runtime", str(sidra_rt), "-o", str(nat_out_a)], cwd=proj, env=env_nat)
    r_nat_b = run_cmd([str(sib_bin_b), "build", "--release", "--runtime", str(sidra_rt), "-o", str(nat_out_b)], cwd=proj, env=env_nat)
    m_nat = re.search(r"cgu_hit=(\d+)\s+cgu_miss=(\d+)", r_nat_b.stderr)
    assert m_nat and int(m_nat.group(1)) == 0 and int(m_nat.group(2)) > 0, (
        f"A1 P1-3 (SIDRA_TARGET_CPU=native): must not promote across sibling gens! stderr:\n{r_nat_b.stderr}"
    )

print("PASS [cache_governance]: XDG resolution, 2-hex sharding, Tier-1 generations/installed protection, Tier-2 lazy-touch/TTL/watch-live, Tier-3 byte-cap/auto-GC/tie-break, O_NOFOLLOW symlinks, strict ownership/FIFO/custom-clean, OS RW lock fail-closed/in-flight safety, overflow checks, R1 regressions, sibling-gen CGU promotion & concurrency verified")
PYEOF

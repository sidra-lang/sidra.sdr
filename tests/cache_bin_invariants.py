"""End-to-end cache codec corruption recovery and 5-invariant regression suite."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys

compiler, runtime, temp_s, exe_ext = sys.argv[1:5]
root = Path(temp_s) / "cache_bin_inv"
dep = root / "dep"
app = root / "app"
cache = root / "cache"
(dep / "src").mkdir(parents=True)
(app / "src").mkdir(parents=True)
cache.mkdir(parents=True)

(dep / "sidra.toml").write_text('name = "invdep"\nversion = "0.1.0"\n', encoding="utf-8")
(dep / "src" / "invdep.sdr").write_text(
    '''pub data LocalBox { lbCell: Cell Int }
instance !Send LocalBox

pub data PairA { pa: Int, pb: Int }
pub data PairB { pb: Int, pa: Int }

pub concept TagScore a {
    def score(x: a): Int
}
instance TagScore PairA { def score(p) = p.pa * 10 + p.pb }
instance TagScore PairB { def score(p) = p.pa * 10 + p.pb }

pub verified def safeDouble(n: Int): Int
    requires n >= 0 && n < 1000
    ensures r -> r == n + n
= n + n

// User-defined shadowing of a common helper name inside dep
pub def id(x: Int): Int = x + 1
''',
    encoding="utf-8",
)

(app / "sidra.toml").write_text(
    '''name = "invapp"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
invdep = { path = "../dep" }
''',
    encoding="utf-8",
)

# Deep diamond DAG sharing expression to check linear caching & roundtrip
dag_lines = ["pub def diamondDag(x: Int): Int = {", "    let v0 = x + 1;"]
for i in range(1, 20):
    dag_lines.append(f"    let v{i} = (v{i-1} ^ {i}) + (v{i-1} & 7);")
dag_lines.append("    v19")
dag_lines.append("}")
(app / "src" / "dag.sdr").write_text("\n".join(dag_lines) + "\n", encoding="utf-8")

(app / "src" / "shadow.sdr").write_text(
    '''use invdep.{PairA, PairB, score, safeDouble, id}

// Local shadowing of imported `id`
def id(x: Int): Int = x * 2

pub def evalAll(n: Int): Int =
    score(PairA { pa: 3, pb: 4 }) + score(PairB { pb: 4, pa: 3 }) + safeDouble(n) + id(n) + invdep.id(n)
''',
    encoding="utf-8",
)

(app / "src" / "main.sdr").write_text(
    '''use std.str.intToStr
use dag.diamondDag
use shadow.evalAll

def main(): Void = printLn(intToStr(evalAll(5) + diamondDag(3)))
''',
    encoding="utf-8",
)


def run(*args, jobs=1, cwd=app, expect_ok=True):
    env = dict(
        os.environ,
        SIDRA_CACHE_DIR=str(cache),
        SIDRA_CACHE_STATS="1",
        SIDRA_CACHE_NO_AUTO_GC="1",
        SIDRA_JOBS=str(jobs),
    )
    r = subprocess.run([compiler, *args], cwd=cwd, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if expect_ok:
        assert r.returncode == 0, (args, r.stdout)
    return r


def stat_int(log: str, key: str) -> int:
    m = re.search(rf"{re.escape(key)}=(\d+)", log)
    assert m is not None, f"missing {key} in stats:\n{log}"
    return int(m.group(1))


# 1. Cold & warm cross-module consistency across JOBS=1 vs JOBS=4 + check/-e agreement
run("check", jobs=1)
# Body-only comment edit in root module exercises warm .sdri incremental check hit
orig_main = (app / "src" / "main.sdr").read_text(encoding="utf-8")
(app / "src" / "main.sdr").write_text(orig_main + "// warm sdri check\n", encoding="utf-8")
log_sdri_warm = run("check", jobs=4).stdout
assert "check=sdri_hit" in log_sdri_warm, log_sdri_warm
(app / "src" / "main.sdr").write_text(orig_main, encoding="utf-8")
run("check", jobs=4)

ir1 = root / "app_j1.ll"
ir4 = root / "app_j4.ll"
ir_nc = root / "app_nc.ll"
run("build", "-e", "-o", str(ir1), jobs=1)
log_warm = run("build", "-e", "-o", str(ir4), jobs=4).stdout
assert stat_int(log_warm, "build_mod_hit") > 0, log_warm
assert stat_int(log_warm, "build_mod_miss") == 0, log_warm
run("build", "--no-cache", "-e", "-o", str(ir_nc), jobs=1)
assert ir1.read_bytes() == ir4.read_bytes() == ir_nc.read_bytes(), "JOBS=1/4/no-cache IR mismatch"

# Build & run --dev binary (populates .sdri, .sdrcgu, .sdrbuild)
bin_dev = root / f"app_dev{exe_ext}"
run("build", "--dev", "--contracts=check", "--runtime", runtime, "-o", str(bin_dev), jobs=4)
expected_out = subprocess.check_output([str(bin_dev)], text=True).strip()

# Negative !Send instance must be actively rejected on cached dependency
bad_send = app / "src" / "shadow.sdr"
orig_shadow = bad_send.read_text(encoding="utf-8")
bad_send.write_text(
    orig_shadow + "\ndef (Send a) => needSend(x: a): Int = 0\ndef badSend(b: invdep.LocalBox): Int = needSend(b)\n",
    encoding="utf-8",
)
r_bad = run("check", jobs=4, expect_ok=False)
assert r_bad.returncode != 0 and "Send" in r_bad.stdout, r_bad.stdout
bad_send.write_text(orig_shadow, encoding="utf-8")
run("check", jobs=4)

# 2. Cross-mode check: verify (if z3 is installed) agrees on cached module
if shutil.which("z3") or shutil.which("bitwuzla"):
    run("verify", str(dep / "src" / "invdep.sdr"), cwd=dep)

# 3. Order independence: swap declaration & instance order in invdep.sdr -> identical output
orig_dep = (dep / "src" / "invdep.sdr").read_text(encoding="utf-8")
swapped_dep = orig_dep.replace(
    "instance TagScore PairA { def score(p) = p.pa * 10 + p.pb }\n"
    "instance TagScore PairB { def score(p) = p.pa * 10 + p.pb }",
    "instance TagScore PairB { def score(p) = p.pa * 10 + p.pb }\n"
    "instance TagScore PairA { def score(p) = p.pa * 10 + p.pb }",
)
assert swapped_dep != orig_dep
(dep / "src" / "invdep.sdr").write_text(swapped_dep, encoding="utf-8")
run("check", jobs=4)
run("build", "--dev", "--contracts=check", "--runtime", runtime, "-o", str(bin_dev), jobs=4)
assert subprocess.check_output([str(bin_dev)], text=True).strip() == expected_out
(dep / "src" / "invdep.sdr").write_text(orig_dep, encoding="utf-8")
run("build", "--dev", "--contracts=check", "--runtime", runtime, "-o", str(bin_dev), jobs=4)

# 4. On-disk corruption & wrong-version recovery for .sdri, .sdrbuild, .sdrcgu
sdri_files = list(cache.rglob("*.sdri"))
sdrbuild_files = list(cache.rglob("*.sdrbuild"))
sdrcgu_files = list(cache.rglob("*.sdrcgu"))
assert sdri_files and sdrbuild_files and sdrcgu_files, (sdri_files, sdrbuild_files, sdrcgu_files)

# Truncate / corrupt magic version on disk and assert every file actually changed
for p in sdri_files:
    raw = p.read_bytes()
    mut = raw[: len(raw) // 2]
    assert mut != raw
    p.write_bytes(mut)
for p in sdrbuild_files:
    raw = p.read_bytes()
    if b"#sdrbuild-v10\t" in raw:
        mut = raw.replace(b"#sdrbuild-v10\t", b"#sdrbuild-v5\t", 1)
    elif b"#sdrbuild-v9\t" in raw:
        mut = raw.replace(b"#sdrbuild-v9\t", b"#sdrbuild-v5\t", 1)
    elif b"#sdrbuild-v8\t" in raw:
        mut = raw.replace(b"#sdrbuild-v8\t", b"#sdrbuild-v5\t", 1)
    elif b"#sdrbuild-v7\t" in raw:
        mut = raw.replace(b"#sdrbuild-v7\t", b"#sdrbuild-v5\t", 1)
    else:
        mut = raw.replace(b"#sdrbuild-v6\t", b"#sdrbuild-v5\t", 1)
    assert mut != raw
    p.write_bytes(mut)
for p in sdrcgu_files:
    raw = p.read_bytes()
    mut = raw[:-3]
    assert mut != raw
    p.write_bytes(mut)

# First post-corruption build must explicitly miss corrupted .sdrbuild files and rebuild cleanly
ir_after = root / "app_after.ll"
log_miss = run("build", "-e", "-o", str(ir_after), jobs=4).stdout
assert stat_int(log_miss, "build_mod_hit") == 0, log_miss
assert stat_int(log_miss, "build_mod_miss") > 0, log_miss
assert ir_after.read_bytes() == ir1.read_bytes(), "post-corruption rebuild IR diverged"

# Subsequent build must hit the freshly rebuilt cache cleanly
log_rehit = run("build", "-e", "-o", str(ir_after), jobs=4).stdout
assert stat_int(log_rehit, "build_mod_hit") > 0, log_rehit
assert stat_int(log_rehit, "build_mod_miss") == 0, log_rehit

run("check", jobs=4)
run("build", "--dev", "--contracts=check", "--runtime", runtime, "-o", str(bin_dev), jobs=4)
assert subprocess.check_output([str(bin_dev)], text=True).strip() == expected_out

print(f"PASS [cache_bin_invariants]: output={expected_out}")

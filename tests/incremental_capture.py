"""Cross-target frontend reuse with transitive global captures."""
from pathlib import Path
import os
import re
import subprocess
import sys

compiler, temp = sys.argv[1:]
root = Path(temp) / "capture cache"
lib = root / "lib"
src = root / "src"
src.mkdir(parents=True)
(lib / "src").mkdir(parents=True)
manifest = root / "sidra.toml"
main = src / "main.sdr"
upstream = lib / "src" / "api.sdr"
base = '''name = "sample"
entry = "src/main.sdr"
[deps]
helper = { path = "lib" }
'''
manifest.write_text(base)
(lib / "sidra.toml").write_text('name = "helper"\n')
upstream.write_text('''def state: Cell Int = cell 41
pub def read(): Int = @state
pub def constant(): Int = 7
''')
# Exercise parallel inference's enriched seeds as well as the sequential path.
(src / "leaf.sdr").write_text('use helper.api.read\npub def value(): Int = read()\n')
main.write_text('''use helper.api.constant
use leaf.value
def main(): Int = value() - constant()
''' + ''.join(f'def f{i}(x: Int): Int = x + {i}\n' for i in range(80)))


def run(*args, jobs=4, success=True):
    env = dict(os.environ, SIDRA_CACHE_DIR=str(root / "cache"),
               SIDRA_CACHE_STATS="1", SIDRA_JOBS=str(jobs))
    result = subprocess.run([compiler, *args], cwd=root, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = result.stdout
    assert (result.returncode == 0) == success, (args, out)
    assert "project_hit=1" not in out, (args, out)
    return out


run("build", "--target", "wasm-gc", "-o", "first.wasm")
run("check")
ir = ("build", "-e", "-o", "app.ll")
log = run(*ir)
assert "build_mod_hit=2" in log and "mod_sig_fallback=1" not in log, log
assert re.search(r"capture_recheck=[1-9]", log), log
expected = (root / "app.ll").read_bytes()
for jobs in (1, 4):
    log = run(*ir, jobs=jobs)
    assert "build_mod_hit=2" in log and "mod_sig_fallback=1" not in log, log
    assert (root / "app.ll").read_bytes() == expected
    run(*ir, "--no-cache", jobs=jobs)
    assert (root / "app.ll").read_bytes() == expected
upstream.write_text(upstream.read_text().replace("41", "42"))
log = run(*ir)
assert "build_mod_hit=0 " in log, log
edited = (root / "app.ll").read_bytes()
assert edited != expected
run(*ir, "--no-cache", jobs=1)
assert (root / "app.ll").read_bytes() == edited
main.write_text(main.read_text().replace("constant()", 'constant() + "bad"'))
log = run(*ir, success=False)
assert "mod_infer_error=1" in log and "build_pkg_hit=0 " in log and "build_mod_hit=0 " in log, log
print("PASS [cross_target_global_capture]")

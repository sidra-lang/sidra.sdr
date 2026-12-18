"""Cross-target frontend reuse and Apple output receipts. All inputs are disposable."""
from pathlib import Path
import os
import plistlib
import re
import subprocess
import sys

compiler, runtime, temp = sys.argv[1:]
root = Path(temp) / "bundle cache"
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


def run(*args, jobs=4, hit=False, success=True):
    env = dict(os.environ, SIDRA_CACHE_DIR=str(root / "cache"),
               SIDRA_CACHE_STATS="1", SIDRA_JOBS=str(jobs))
    if sys.platform == "darwin":
        env["CC"] = "/usr/bin/clang"
    result = subprocess.run([compiler, *args], cwd=root, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = result.stdout
    assert (result.returncode == 0) == success, (args, out)
    assert ("project_hit=1" in out) == hit, (args, hit, out)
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
if sys.platform != "darwin":
    sys.exit(0)

assets = root / "Assets"
assets.mkdir()
resource = assets / "one.bin"
resource.write_bytes(b"one\0abc")
header = root / "local.h"
header.write_text("#define VALUE 1\n")
(root / "helper.c").write_text('#include "local.h"\nint helper(void) { return VALUE; }\n')
plist = root / "Custom.plist"
info = dict(CFBundleExecutable="Demo", CFBundleIdentifier="org.example.demo",
            CFBundleVersion="1", CFBundlePackageType="APPL")
plist.write_bytes(plistlib.dumps(info))
main.write_text("def main(): Int = 1\n")


def bundle(target, rt, extension=False):
    suffix = ".appex" if extension else ".app"
    out = root / ("Demo" + suffix)
    contents = out if extension else out / "Contents"
    binary = contents / "Demo" if extension else contents / "MacOS" / "Demo"
    dest = (contents if extension else contents / "Resources") / "Assets"
    ent = root / "sample.entitlements"
    ent.write_bytes(plistlib.dumps({}))
    config = "ios" if extension else "macos"
    manifest.write_text(base + f'''
[target.{config}]
bundle_name = "Demo"
resources = ["Assets"]
info_plist = "Custom.plist"
entitlements = "sample.entitlements"
c_sources = ["helper.c"]
codesign = "-"
''' + ('is_extension = true\nframeworks = ["UIKit", "Foundation"]\n' if extension else ''))
    build = ("build", "--target", target, "--runtime", str(rt), "-o", out.name)
    run(*build, jobs=1)
    snapshot = {p: (p.stat().st_mtime_ns, p.read_bytes()) for p in out.rglob("*") if p.is_file()}
    run(*build, hit=True)
    assert all((p.stat().st_mtime_ns, p.read_bytes()) == v for p, v in snapshot.items())
    main.write_text(main.read_text().replace("1", "2"))
    run(*build)
    if not extension:  # Extensions enter through NSExtensionMain and omit main.
        assert binary.read_bytes() != snapshot[binary][1]
    info["CFBundleVersion"] += "1"
    plist.write_bytes(plistlib.dumps(info))
    run(*build)
    assert (contents / "Info.plist").read_bytes() == plist.read_bytes()
    resource.write_bytes(b"two\0xyz")
    run(*build)
    assert (dest / resource.name).read_bytes() == resource.read_bytes()
    resource.unlink()
    run(*build)
    assert not (dest / resource.name).exists()
    header.write_text("#define VALUE 2\n")
    run(*build)
    run(*build, jobs=1, hit=True)
    for path in (binary, contents / "_CodeSignature" / "CodeResources"):
        original = path.read_bytes()
        st = path.stat()
        path.write_bytes(bytes([original[0] ^ 1]) + original[1:])
        os.utime(path, ns=(st.st_atime_ns, st.st_mtime_ns))
        run(*build)
        assert path.read_bytes() == original
    (out / "extra").write_text("unexpected")
    run(*build)
    assert not (out / "extra").exists()
    run(*build, hit=True)
    ent.write_bytes(plistlib.dumps({"com.apple.security.get-task-allow": True}))
    run(*build)
    run(*build, hit=True)
    # Incomplete receipts and separately requested outputs both require a build.
    for dep in (root / "cache").rglob("p_*.deps"):
        dep.write_bytes(dep.read_bytes()[:120])
    run(*build)
    run(*build, hit=True)
    run(*build, "--dump-core", "dump.txt")
    assert (root / "dump.txt").stat().st_size
    run(*build, "--no-cache")
    subprocess.run(["codesign", "--verify", "--deep", "--strict", out], check=True)
    print("PASS [bundle_receipt]", target)


bundle("macos-app", runtime)
sim = Path(runtime).with_name("libsidra_runtime_ios_sim.a")
if sim.is_file() and Path("/Applications/Xcode.app/Contents/Developer").is_dir():
    main.write_text("def main(): Int = 1\n")
    resource.write_bytes(b"one\0abc")
    header.write_text("#define VALUE 1\n")
    info["CFBundlePackageType"] = "XPC!"
    plist.write_bytes(plistlib.dumps(info))
    bundle("ios-sim-app", sim, True)

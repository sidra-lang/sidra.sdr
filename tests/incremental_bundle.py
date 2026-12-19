"""Project-level reuse and recovery of Apple bundles in disposable projects."""
from pathlib import Path
import json
import os
import plistlib
import subprocess
import sys

if sys.platform != "darwin":
    sys.exit(0)

compiler, runtime, temp = sys.argv[1:]
root = Path(temp) / "bundle cache"
src = root / "src"
src.mkdir(parents=True)
manifest = root / "sidra.toml"
main = src / "main.sdr"
base = 'name = "sample"\nentry = "src/main.sdr"\n'


def run(*args, jobs=4, hit=False, success=True, overrides=None):
    env = dict(os.environ, SIDRA_CACHE_DIR=str(root / "cache"),
               SIDRA_CACHE_STATS="1", SIDRA_JOBS=str(jobs))
    env["CC"] = "/usr/bin/clang"
    env.update(overrides or {})
    result = subprocess.run([compiler, *args], cwd=root, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = result.stdout
    assert (result.returncode == 0) == success, (args, out)
    assert ("project_hit=1" in out) == hit, (args, hit, out)
    return out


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
    # Deleting both landmarks leaves the resource directory and signature.
    # Ownership must survive a simultaneous input change, but not a different
    # directory at the same output path.
    binary.unlink()
    (contents / "Info.plist").unlink()
    resource.write_bytes(b"recovered")
    run(*build)
    assert binary.is_file() and (contents / "Info.plist").is_file()
    assert (dest / resource.name).read_bytes() == b"recovered"
    run(*build, hit=True)
    saved = out.with_suffix(".saved")
    out.rename(saved)
    out.mkdir()
    # Even a copied marker from the old output does not identify this directory.
    attr = "org.sidra.build-owner.v1"
    marker = subprocess.check_output(["/usr/bin/xattr", "-p", attr, saved], text=True).strip()
    subprocess.run(["/usr/bin/xattr", "-w", attr, marker, out], check=True)
    sentinel = out / "unrelated"
    sentinel.write_bytes(b"keep")
    assert "Refusing to replace" in run(*build, success=False)
    assert sentinel.read_bytes() == b"keep"
    sentinel.unlink()
    out.rmdir()
    saved.rename(out)
    resource.unlink()
    run(*build)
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

# A newly created header can precede the last selected system header even
# though none of the paths in the original depfile changed.
manifest.write_text(base + """
[target.macos]
bundle_name = "Probe"
c_sources = ["helper.c"]
frameworks = ["Foundation", "CoreGraphics"]
""")
probe = ("build", "--target", "macos-app", "--runtime", runtime, "-o", "Probe.app")
main.write_text('extern "myDigits" def digits(): Int\ndef main(): Int = digits()\n')
(root / "helper.c").write_text('#include "nested/outer.h"\nlong long myDigits(void) { return FLT_DIG; }\n')
nested = root / "nested"
nested.mkdir()
(nested / "outer.h").write_text('#line 10 "generated.h"\n#define HEADER "float.h"\n#include HEADER\n')
exe = root / "Probe.app/Contents/MacOS/Probe"
run(*probe)
run(*probe, hit=True)
assert subprocess.run([exe]).returncode == 6
shadow = nested / "float.h"
shadow.write_text("#define FLT_DIG 37\n")
run(*probe, jobs=1)
assert subprocess.run([exe]).returncode == 37
run(*probe, hit=True)
shadow.unlink()
run(*probe)
assert subprocess.run([exe]).returncode == 6
print("PASS [bundle_header_shadow]")

# A system header may probe for optional includes internally. Use the
# selected SDK (including versioned Xcode installations). Xcode 16's
# compiler shim rejects synthetic SDKROOT aliases before Clang runs.
saved_sdk = os.environ.get("SDKROOT")
try:
    os.environ["SDKROOT"] = subprocess.check_output(
        ["xcrun", "--sdk", "macosx", "--show-sdk-path"], text=True
    ).strip()
    (root / "helper.c").write_text('#include <stdio.h>\nlong long myDigits(void) { return 7; }\n')
    run(*probe)
    run(*probe, hit=True)
    # Diagnostic system-header status propagates through quoted includes.
    # Optional lookups must still observe changes to the local directory.
    (root / "helper.c").write_text('#include "nested/vendor.h"\nlong long myDigits(void) {return VALUE;}\n')
    (nested / "vendor.h").write_text('#pragma clang system_header\n#include "impl.h"\n')
    (nested / "impl.h").write_text(
        '#if __has_include("config.h")\n#include "config.h"\n#else\n#define VALUE 6\n#endif\n')
    run(*probe)
    run(*probe, jobs=1, hit=True)
    assert subprocess.run([exe]).returncode == 6
    config = nested / "config.h"
    config.write_text("#define VALUE 37\n")
    run(*probe)
    assert subprocess.run([exe]).returncode == 37
    run(*probe, jobs=1, hit=True)
    run(*probe, "--no-cache")
    assert subprocess.run([exe]).returncode == 37
    config.unlink()
    run(*probe)
    assert subprocess.run([exe]).returncode == 6
    run(*probe, hit=True)
finally:
    if saved_sdk is None:
        del os.environ["SDKROOT"]
    else:
        os.environ["SDKROOT"] = saved_sdk
print("PASS [bundle_system_headers]")

# Include search and external header changes must be resolved by Clang.
external = root.parent / "outside"
deep = external / "detail"
deep.mkdir(parents=True)
helper = root / "helper.c"
helper.write_text('#if __has_include("detail/settings")\n#include "detail/settings"\n'
                  '#else\n#define VALUE 6\n#endif\nlong long myDigits(void) {return VALUE;}\n')
original = manifest.read_text()
settings = deep / "settings"
for flags in ('"-I", "../outside"', '"-iquote../outside"', '"-isystem", "../outside"'):
    manifest.write_text(original + f'c_flags = [{flags}]\n')
    run(*probe)
    run(*probe, hit=True)
    settings.write_text("#define VALUE 37\n")
    run(*probe)
    assert subprocess.run([exe]).returncode == 37
    run(*probe, jobs=1, hit=True)
    stamp = settings.stat()
    settings.write_text("#define VALUE 38\n")
    os.utime(settings, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
    run(*probe)
    assert subprocess.run([exe]).returncode == 38
    other = settings.rename(deep / "other")
    run(*probe)
    assert subprocess.run([exe]).returncode == 6
    run(*probe, hit=True)
    other.unlink()
    run(*probe, hit=True)

# Changing a parent alias can leave every previously hashed file intact.
alternate = root.parent / "alternate"
(alternate / "detail").mkdir(parents=True)
(alternate / "detail" / "settings").write_text("#define VALUE 35\n")
alias = root.parent / "alias"
alias.symlink_to(external)
manifest.write_text(original + 'c_flags = ["-I../alias/detail"]\n')
helper.write_text(helper.read_text().replace("detail/settings", "settings"))
run(*probe)
run(*probe, hit=True)
assert subprocess.run([exe]).returncode == 6
alias.unlink()
alias.symlink_to(alternate)
run(*probe)
assert subprocess.run([exe]).returncode == 35
alias.unlink()

manifest.write_text(original)
helper.write_text('#include "../outside/vendor.h"\nlong long myDigits(void) {return VALUE;}\n')
(external / "vendor.h").write_text('#pragma clang system_header\n#include "detail/impl.h"\n')
(deep / "impl.h").write_bytes((nested / "impl.h").read_bytes())
run(*probe)
run(*probe, hit=True)
(deep / "config.h").write_text("#define VALUE 41\n")
run(*probe)
assert subprocess.run([exe]).returncode == 41
run(*probe, hit=True)

# Unrelated files in include directories do not affect the objects.
settings.symlink_to(deep / "config.h")
run(*probe, hit=True)
settings.unlink()
helper.write_text("long long myDigits(void) {return 6;}\n")
print("PASS [bundle_external_headers]")

# The actual lookup escapes the directory of the including file. A parent
# that didn't exist in an earlier depfile must still change the receipt.
csrc = root / "csrc"
csrc.mkdir()
helper = csrc / "helper.c"
manifest_c = original.replace('"helper.c"', '"csrc/helper.c"')
parent = root / "config.h"
fallback = external / "sub"
fallback.mkdir()
(external / "config.h").write_text("#define VALUE 6\n")


def parent_lookup(source, path, flags=""):
    manifest.write_text(manifest_c + flags)
    helper.write_text(source + "\nlong long myDigits(void) {return VALUE;}\n")
    run(*probe)
    run(*probe, jobs=1, hit=True)
    assert subprocess.run([exe]).returncode == 6
    path.write_text("#define VALUE 37\n")
    run(*probe)
    expected = exe.read_bytes()
    assert subprocess.run([exe]).returncode == 37
    run(*probe, jobs=1, hit=True)
    run(*probe, "--no-cache")
    assert exe.read_bytes() == expected
    path.unlink()
    run(*probe)
    assert subprocess.run([exe]).returncode == 6


optional = '''#define CONFIG "../config.h"
#if __has_include(CONFIG)
#include CONFIG
#else
#define VALUE 6
#endif'''
parent_lookup(optional, parent)
for flag in ("-I", "-iquote", "-isystem"):
    parent_lookup('#include "../config.h"', parent,
                  f'c_flags = ["{flag}", "../outside/sub"]\n')
(external / "config.h").unlink()
(deep / "impl.h").write_text(optional)
parent_lookup('#include "../../outside/vendor.h"', external / "config.h")
print("PASS [bundle_parent_headers]")

# Native errors must stop the build before receipt lookup or linking.
manifest.write_text(manifest_c)
helper.write_text(optional + "\nlong long myDigits(void) {return VALUE + 1;}\n")
run(*probe)
run(*probe, hit=True)
parent.write_text('#error INVALID_NATIVE_CONFIGURATION\n')
err = run(*probe, success=False)
assert "error: INVALID_NATIVE_CONFIGURATION" in err, err
parent.unlink()
run(*probe, hit=True)
print("PASS [bundle_compile_failure]")

# A native object can change even when the entire preprocessor stream is
# identical. Exercise both the source and an inline function in a header.
for header_case in (False, True):
    body = csrc / "inline.h" if header_case else helper
    if header_case:
        helper.write_text('#include "inline.h"\nlong long myDigits(void) { return getColumn(); }\n')
    signature = "static inline long long getColumn" if header_case else "long long myDigits"
    for spaces in (2, 20):
        line = signature + "(void) { return" + " " * spaces + "__builtin_COLUMN(); }"
        body.write_text(line + "\n")
        run(*probe)
        assert subprocess.run([exe]).returncode == line.index("__builtin_COLUMN") + 1
        run(*probe, jobs=1, hit=True)
    expected = exe.read_bytes()
    run(*probe, "--no-cache")
    assert exe.read_bytes() == expected
run(*probe, "-g")
run(*probe, "-g", jobs=1, hit=True)
print("PASS [bundle_builtin_column]")

helper.write_text(r'''__asm__(".section __TEXT,__const\n.globl _versionByte\n_versionByte:\n.incbin \"payload.bin\"\n");
extern const unsigned char versionByte;
long long myDigits(void) {return versionByte;}
''')
for val in (6, 37):
    (root / "payload.bin").write_bytes(bytes([val]))
    run(*probe)
    assert subprocess.run([exe]).returncode == val
    run(*probe, jobs=1, hit=True)
expected = exe.read_bytes()
run(*probe, "--no-cache")
assert exe.read_bytes() == expected
print("PASS [bundle_incbin]")



# A change in a non-first translation unit must invalidate the whole bundle.
# Test each language with a common ABI. The same inputs hit across job counts.
sources = []
for i, suffix in enumerate(("c", "m", "cpp", "mm")):
    name = f"unit{i}.{suffix}"
    sources.append(f'"{name}"')
    linkage = 'extern "C" ' if suffix in ("cpp", "mm") else ''
    (root / name).write_text(f'#include "value{i}.h"\n{linkage}long long unit{i}(void) {{return N;}}\n')
    (root / f"value{i}.h").write_text("#define N 1\n")
helper.write_text("".join(f"long long unit{i}(void);\n" for i in range(4))
                  + "long long myDigits(void) {return unit0()+unit1()+unit2()+unit3();}\n")
manifest.write_text(manifest_c.replace('["csrc/helper.c"]', '[' + ', '.join(['"csrc/helper.c"', *sources]) + ']'))
run(*probe)
run(*probe, jobs=1, hit=True)
assert subprocess.run([exe]).returncode == 4
for i in range(4):
    (root / f"value{i}.h").write_text("#define N 2\n")
    run(*probe)
    assert subprocess.run([exe]).returncode == 5 + i
run(*probe, hit=True)
print("PASS [bundle_native_languages]")



def object_binding():
    # Observe the real compiler and linker via the simulator's xcrun driver.
    # Only the compile sees 37. The header has already reverted to 6 when
    # the driver gets control back. Use two files with the same basename.
    tools = root / "tools"
    tools.mkdir()
    wrapper = tools / "xcrun"
    wrapper.write_text("#!" + sys.executable + "\n" + r'''
import hashlib, json, os, subprocess, sys
from pathlib import Path
args = sys.argv[1:]
real = ["/usr/bin/xcrun", *args]
if "clang" not in args or "--find" in args:
    os.execv(real[0], real)
def identity(p):
    return [str(p), p.stat().st_ino, hashlib.sha256(p.read_bytes()).hexdigest()]
if "-c" in args:
    src = Path(args[args.index("-c") + 1])
    header = src.with_name("temporary.h")
    swap = src.name == "unit.c" and header.exists() and os.environ.get("FLIP") == "1"
    if swap:
        header.write_text("#define N 37\n")
    try:
        rc = subprocess.run(real).returncode
    finally:
        if swap:
            header.write_text("#define N 6\n")
    if rc:
        sys.exit(rc)
    if src.suffix != ".c":
        sys.exit(0)
    event = ["compile", str(src), identity(Path(args[args.index("-o") + 1]))]
else:
    event = ["link", args, [identity(Path(p)) for p in args if p.endswith(".o")]]
with open("trace", "a") as out:
    out.write(json.dumps(event) + "\n")
if event[0] == "link":
    os.execv(real[0], real)
''')
    wrapper.chmod(0o755)
    manifest.write_text(base + """
[target.ios]
bundle_name = "Bound"
c_sources = ["csrc/unit.c", "nested/unit.c"]
""")
    files = [csrc / "unit.c", nested / "unit.c"]
    files[0].write_text('#include "temporary.h"\nlong long myDigits(void) {return N;}\n')
    files[1].write_text("long long other(void) {return 2;}\n")
    h = csrc / "temporary.h"
    trace = root / "trace"
    cache = root / "binding-cache"
    cmd = ("build", "--target", "ios-sim-app", "--runtime", str(sim), "-o", "Bound.app")

    def observed(*extra, flip=False, hit=False, jobs=4):
        trace.write_text("")
        run(*cmd, *extra, hit=hit, jobs=jobs, overrides=dict(
            PATH=str(tools) + os.pathsep + os.environ["PATH"],
            SIDRA_CACHE_DIR=str(cache), FLIP=str(int(flip))))
        events = [json.loads(line) for line in trace.read_text().splitlines()]
        compiled = [(src, obj) for op, src, obj in events if op == "compile"]
        links = [(args, objs) for op, args, objs in events if op == "link"]
        assert len(compiled) == 2 and len(links) == int(not hit), events
        ordered = [dict(compiled)[str(p.resolve())] for p in files]
        if not hit:
            args, inputs = links[0]
            assert not any(s.endswith(".c") for s in args) and inputs[:2] == ordered, events
        if "--no-cache" not in extra:
            stamps = [p.read_bytes().split(b"\n", 1)[0].decode().split("\t")[1:]
                      for p in cache.rglob("p_*.deps")]
            assert [obj[2] for obj in ordered] in stamps, (ordered, stamps)
        assert not any(Path(obj[0]).exists() for obj in ordered)
        return (root / "Bound.app/Bound").read_bytes()

    h.write_text("#define N 6\n")
    six = observed("--no-cache")
    h.write_text("#define N 37\n")
    other = observed("--no-cache")
    assert six != other
    h.write_text("#define N 6\n")
    assert observed(flip=True) == other
    assert h.read_text() == "#define N 6\n"
    assert observed() == six
    assert observed(hit=True, jobs=1) == six
    print("PASS [bundle_native_object_binding]")


if sim.is_file() and Path("/Applications/Xcode.app/Contents/Developer").is_dir():
    object_binding()

# A pure Sidra bundle does not start native compilation on a hit.
manifest.write_text(base + '\n[target.macos]\nbundle_name = "Probe"\n')
main.write_text("def main(): Int = 19\n")
run(*probe)
run(*probe, hit=True)
assert subprocess.run([exe]).returncode == 19
print("PASS [bundle_pure_sidra]")

# --verified-opt must solve on every build even with the same solver path.
main.write_text("""verified def reqDiv(x: Int, d: Int): Int
    requires d > 0
= x / d
def main(): Int = reqDiv(10, 2)
""")
solver = root / "z3"
solver.write_text('#!/bin/sh\necho invoked >> "$0.calls"\necho unsat\n')
solver.chmod(0o755)
verified = (*probe, "--verified-opt", "--solver", str(solver))
calls = root / "z3.calls"
run(*verified)
before = calls.stat().st_size
run(*verified)
assert calls.stat().st_size > before
solver.unlink()
assert "failed to invoke SMT solver" in run(*verified, success=False)
print("PASS [bundle_verified_opt]")

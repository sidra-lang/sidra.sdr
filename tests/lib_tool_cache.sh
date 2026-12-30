#!/bin/sh
# Shared content-addressed builder for pure-Sidra test tools (`compiletest`, `ir_stack_verify`).
# Hashes tool sources (recursive), compiler binary, runtime archive, resolved CC executable
# content (both logical wrapper and realpath target), and effective toolchain/target env vars.
# Fails closed to an uncached `$TMP_DIR` build if `$CC` is not a single resolvable file.

build_cached_test_tool() {
    _bct_name="$1"
    _bct_entry="$2"
    _bct_submod_dir="$3"
    _bct_out_var="$4"

    _bct_py="${PYTHON:-python3}"
    _bct_cc="${CC:-clang}"
    _bct_ext="${EXE_EXT:-}"
    _bct_cache_dir="build/.test_tools"
    mkdir -p "$_bct_cache_dir"

    _bct_bin="$("$_bct_py" - "$_bct_name" "$_bct_entry" "$_bct_submod_dir" "$SIDRA_BIN" "$SIDRA_RUNTIME" "$_bct_cc" "$_bct_ext" "$_bct_cache_dir" "${TMP_DIR:-/tmp}" << 'PY'
import hashlib
import os
import pathlib
import platform
import shutil
import subprocess
import sys

try:
    import fcntl
except ImportError:
    fcntl = None

tool_name, entry_s, submod_s, sidra_s, rt_s, cc_raw, exe_ext, cache_dir_s, tmp_dir_s = sys.argv[1:10]

def resolve_cc_file(raw: str):
    if not raw or any(ch.isspace() for ch in raw.strip()):
        return None
    p = pathlib.Path(raw)
    if p.is_file():
        return p
    found = shutil.which(raw)
    if found and pathlib.Path(found).is_file():
        return pathlib.Path(found)
    return None

cc_path = resolve_cc_file(cc_raw)
sidra_path = pathlib.Path(sidra_s)
rt_path = pathlib.Path(rt_s)
entry_path = pathlib.Path(entry_s)

env_build = os.environ.copy()
env_build["SIDRA_LTO"] = "0"
env_build["CC"] = cc_raw

if cc_path is None or not sidra_path.is_file() or not rt_path.is_file() or not entry_path.is_file():
    out_uncached = pathlib.Path(tmp_dir_s) / f"{tool_name}_{os.getpid()}{exe_ext}"
    cmd = [
        sidra_s, "build", "--no-project", "--src-root", "tools",
        "-O2", "--runtime", rt_s, "-o", str(out_uncached), entry_s,
    ]
    r = subprocess.run(cmd, env=env_build, stdout=sys.stderr)
    if r.returncode != 0:
        sys.exit(r.returncode)
    print(str(out_uncached))
    sys.exit(0)

h = hashlib.sha256()
h.update(f"test-tool-v2|{tool_name}|lto=0|-O2|{platform.system()}|{platform.machine()}|".encode("utf-8"))
for k in (
    "SIDRA_TARGET_CPU",
    "MACOSX_DEPLOYMENT_TARGET",
    "IPHONEOS_DEPLOYMENT_TARGET",
    "SDKROOT",
    "DEVELOPER_DIR",
    "TOOLCHAINS",
    "CCC_OVERRIDE_OPTIONS",
    "CLANG_CONFIG_FILE",
    "CLANG_CONFIG_FILE_USER_DIR",
    "CLANG_CONFIG_FILE_SYSTEM_DIR",
    "CFLAGS",
    "LDFLAGS",
    "SIDRA_CFLAGS",
    "LIBRARY_PATH",
    "DYLD_FRAMEWORK_PATH",
    "DYLD_LIBRARY_PATH",
    "LD_PRELOAD",
    "ZERO_AR_DATE",
    "SOURCE_DATE_EPOCH",
):
    v = os.environ.get(k, "")
    h.update(f"\0E:{k}={v}".encode("utf-8"))

inputs = [entry_path]
submod_dir = pathlib.Path(submod_s)
if submod_dir.is_dir():
    inputs.extend(sorted(submod_dir.rglob("*.sdr")))
inputs.extend([sidra_path, rt_path, cc_path])
cc_real = cc_path.resolve()
if cc_real != cc_path and cc_real.is_file():
    inputs.append(cc_real)

for p in inputs:
    h.update(b"\0F:")
    h.update(str(p).encode("utf-8"))
    h.update(b"\0")
    h.update(p.read_bytes())

key = h.hexdigest()[:16]
cache_dir = pathlib.Path(cache_dir_s)
cache_dir.mkdir(parents=True, exist_ok=True)
dst = cache_dir / f"{tool_name}_{key}{exe_ext}"

def build_once():
    if dst.is_file() and os.access(dst, os.X_OK):
        return
    tmp_bin = cache_dir / f"{tool_name}_{key}.tmp.{os.getpid()}{exe_ext}"
    cmd = [
        sidra_s, "build", "--no-project", "--src-root", "tools",
        "-O2", "--runtime", rt_s, "-o", str(tmp_bin), entry_s,
    ]
    r = subprocess.run(cmd, env=env_build, stdout=sys.stderr)
    if r.returncode != 0:
        try:
            if tmp_bin.exists():
                tmp_bin.unlink()
        except OSError:
            pass
        sys.exit(r.returncode)
    os.replace(tmp_bin, dst)

if dst.is_file() and os.access(dst, os.X_OK):
    print(str(dst))
    sys.exit(0)

if fcntl is not None:
    lock_path = cache_dir / f"{tool_name}_{key}.lock"
    with open(lock_path, "a+") as lf:
        fcntl.flock(lf.fileno(), fcntl.LOCK_EX)
        try:
            build_once()
        finally:
            fcntl.flock(lf.fileno(), fcntl.LOCK_UN)
else:
    build_once()

print(str(dst))
PY
)"
    eval "$_bct_out_var=\"\$_bct_bin\""
}

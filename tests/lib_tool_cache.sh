#!/bin/sh
# Shared content-addressed builder for pure-Sidra test tools (`compiletest`, `ir_stack_verify`).
# Resolves bare `CC` strictly via `PATH`, requires a verified native executable binary
# (ELF / Mach-O / PE; scripts fail closed to `$TMP_DIR`), hashes tool sources, compiler binary,
# runtime archive, resolved CC binary content, and effective target/toolchain env vars.
# Samples inputs inside a per-tool lock and re-verifies the key before atomic publication.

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

NATIVE_MAGICS_4 = (
    b"\x7fELF",
    b"\xcf\xfa\xed\xfe",
    b"\xce\xfa\xed\xfe",
    b"\xfe\xed\xfa\xcf",
    b"\xfe\xed\xfa\xce",
    b"\xca\xfe\xba\xbe",
    b"\xca\xfe\xba\xbf",
    b"\xbe\xba\xfe\xca",
    b"\xbf\xba\xfe\xca",
)

def is_native_executable_binary(p: pathlib.Path) -> bool:
    try:
        real_p = p.resolve()
        if not real_p.is_file():
            return False
        with open(real_p, "rb") as f:
            hdr = f.read(4)
        if len(hdr) >= 2 and hdr[:2] == b"MZ":
            return True
        return len(hdr) == 4 and hdr in NATIVE_MAGICS_4
    except OSError:
        return False

def resolve_cc_native_file(raw: str):
    if not raw or any(ch.isspace() for ch in raw.strip()):
        return None
    if "/" in raw or "\\" in raw:
        p = pathlib.Path(raw)
        if p.is_file() and (os.name == "nt" or os.access(p, os.X_OK)):
            return p if is_native_executable_binary(p) else None
        if os.name == "nt" and "." not in p.name:
            p_exe = pathlib.Path(raw + ".exe")
            if p_exe.is_file():
                return p_exe if is_native_executable_binary(p_exe) else None
        return None
    # Bare command name: resolve strictly via PATH (never hit a non-executable decoy in CWD).
    found = shutil.which(raw)
    if not found:
        return None
    p = pathlib.Path(found)
    if not p.is_file():
        return None
    return p if is_native_executable_binary(p) else None

sidra_path = pathlib.Path(sidra_s)
rt_path = pathlib.Path(rt_s)
entry_path = pathlib.Path(entry_s)
submod_dir = pathlib.Path(submod_s)
cache_dir = pathlib.Path(cache_dir_s)
cache_dir.mkdir(parents=True, exist_ok=True)

env_build = os.environ.copy()
env_build["SIDRA_LTO"] = "0"
env_build["CC"] = cc_raw

TRACKED_ENV_KEYS = (
    "SIDRA_TARGET_ARCH",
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
    "DYLD_FALLBACK_LIBRARY_PATH",
    "DYLD_FALLBACK_FRAMEWORK_PATH",
    "LD_PRELOAD",
    "ZERO_AR_DATE",
    "SOURCE_DATE_EPOCH",
)

def compute_cache_key():
    cc_path = resolve_cc_native_file(cc_raw)
    if cc_path is None or not sidra_path.is_file() or not rt_path.is_file() or not entry_path.is_file():
        return None
    try:
        h = hashlib.sha256()
        h.update(f"test-tool-v3|{tool_name}|lto=0|-O2|{platform.system()}|{platform.machine()}|".encode("utf-8"))
        for k in TRACKED_ENV_KEYS:
            v = os.environ.get(k, "")
            h.update(f"\0E:{k}={v}".encode("utf-8"))

        inputs = [entry_path]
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
        return h.hexdigest()[:16]
    except OSError:
        return None

def build_into(out_path: pathlib.Path):
    cmd = [
        sidra_s, "build", "--no-project", "--src-root", "tools",
        "-O2", "--runtime", rt_s, "-o", str(out_path), entry_s,
    ]
    r = subprocess.run(cmd, env=env_build, stdout=sys.stderr)
    if r.returncode != 0:
        try:
            if out_path.exists():
                out_path.unlink()
        except OSError:
            pass
        sys.exit(r.returncode)

def build_uncached() -> str:
    out_uncached = pathlib.Path(tmp_dir_s) / f"{tool_name}_{os.getpid()}{exe_ext}"
    build_into(out_uncached)
    return str(out_uncached)

def build_under_lock():
    for _attempt in range(2):
        k1 = compute_cache_key()
        if k1 is None:
            return None
        dst = cache_dir / f"{tool_name}_{k1}{exe_ext}"
        if dst.is_file() and (os.name == "nt" or os.access(dst, os.X_OK)):
            return str(dst)
        tmp_bin = cache_dir / f"{tool_name}_{k1}.tmp.{os.getpid()}{exe_ext}"
        build_into(tmp_bin)
        k2 = compute_cache_key()
        if k2 == k1:
            os.replace(tmp_bin, dst)
            return str(dst)
        # Inputs changed during compilation: discard staging binary and never publish under k1.
        try:
            if tmp_bin.exists():
                tmp_bin.unlink()
        except OSError:
            pass
    return None

if fcntl is not None:
    lock_path = cache_dir / f"{tool_name}.build.lock"
    with open(lock_path, "a+") as lf:
        fcntl.flock(lf.fileno(), fcntl.LOCK_EX)
        try:
            result_bin = build_under_lock()
        finally:
            fcntl.flock(lf.fileno(), fcntl.LOCK_UN)
else:
    result_bin = build_under_lock()

if result_bin is None:
    result_bin = build_uncached()

print(result_bin)
PY
)"
    eval "$_bct_out_var=\"\$_bct_bin\""
}

#!/usr/bin/env python3
"""Verify optional LLVM archive symbol index (Archive map section only) and
generate libsidra_runtime_bc.meta binding a bitcode runtime archive to its
companion native archive SHA-256, its own SHA-256, host target key, and Clang
LLVM major tag."""
import hashlib
import os
import re
import shlex
import subprocess
import sys


def sha256_file(path: str) -> str:
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def verify_armap_symbol(llvm_nm: str, bc_lib: str, required_sym: str) -> bool:
    r = subprocess.run([llvm_nm, "--print-armap", bc_lib], capture_output=True, text=True)
    if r.returncode != 0:
        print(
            f"ERROR: {llvm_nm} --print-armap {bc_lib} failed (rc={r.returncode}): {r.stderr.strip()}",
            file=sys.stderr,
        )
        return False
    in_map = False
    sym_re = re.compile(rf"^_?{re.escape(required_sym)} in \S+\s*$")
    for raw in r.stdout.splitlines():
        line = raw.strip()
        if not in_map:
            if line == "Archive map":
                in_map = True
            continue
        if not line:
            break
        if line.endswith(":") and " in " not in line:
            break
        if sym_re.match(line):
            return True
    print(
        f"ERROR: {bc_lib} missing '{required_sym}' in Archive map index section",
        file=sys.stderr,
    )
    return False


def main() -> int:
    if len(sys.argv) not in (6, 7):
        print(
            "usage: gen_rt_bc_meta.py <cc> <native_rt.a> <arch-os> <meta_out> <bc_rt.a> [llvm_nm]",
            file=sys.stderr,
        )
        return 2
    cc, rt_lib, target, meta_out, bc_lib = sys.argv[1:6]
    llvm_nm = sys.argv[6] if len(sys.argv) == 7 else ""
    if llvm_nm:
        if not verify_armap_symbol(llvm_nm, bc_lib, "gc_init_with_stack"):
            for p in (bc_lib, meta_out):
                if os.path.exists(p):
                    os.remove(p)
            return 1
    native_hash = sha256_file(rt_lib)
    bc_hash = sha256_file(bc_lib)
    try:
        r = subprocess.run([cc, "--version"], capture_output=True, text=True)
    except FileNotFoundError:
        r = subprocess.run(shlex.split(cc) + ["--version"], capture_output=True, text=True)
    ver_txt = (r.stdout or "") + "\n" + (r.stderr or "")
    m_apple = re.search(r"Apple clang version (\d+)", ver_txt)
    m_llvm = re.search(r"clang version (\d+)", ver_txt)
    if m_apple:
        llvm_tag = f"apple-{m_apple.group(1)}"
    elif m_llvm:
        llvm_tag = m_llvm.group(1)
    else:
        print(
            f"ERROR: could not determine clang LLVM major version from {cc} --version",
            file=sys.stderr,
        )
        for p in (bc_lib, meta_out):
            if os.path.exists(p):
                os.remove(p)
        return 1
    tmp = meta_out + ".tmp"
    with open(tmp, "w", encoding="utf-8", newline="\n") as f:
        f.write(
            f"native_hash={native_hash}\n"
            f"bc_hash={bc_hash}\n"
            f"target={target}\n"
            f"llvm_major={llvm_tag}\n"
        )
    os.replace(tmp, meta_out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

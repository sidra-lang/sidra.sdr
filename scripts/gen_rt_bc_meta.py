#!/usr/bin/env python3
"""Generate libsidra_runtime_bc.meta binding a bitcode runtime archive to its
companion native archive hash, host target triple key, and Clang LLVM major tag."""
import hashlib
import os
import re
import shlex
import subprocess
import sys


def main() -> int:
    if len(sys.argv) != 6:
        print(
            "usage: gen_rt_bc_meta.py <cc> <native_rt.a> <arch-os> <meta_out> <bc_rt.a>",
            file=sys.stderr,
        )
        return 2
    cc, rt_lib, target, meta_out, bc_lib = sys.argv[1:6]
    with open(rt_lib, "rb") as f:
        native_hash = hashlib.sha256(f.read()).hexdigest()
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
        f.write(f"native_hash={native_hash}\ntarget={target}\nllvm_major={llvm_tag}\n")
    os.replace(tmp, meta_out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Bootstrap-safe compiler invocation wrapper for Stage-0 / pre-PR450 host compilers.

When the host/Stage-0 compiler already bundles `sys.rc.markImmortal`, this script
executes `<compiler> <args...>` directly in the repository root with zero overhead.
When compiling Stage 1 with an older bootstrap seed (`stage0.ll.xz` or pre-PR450
host compiler whose embedded `<builtin>/sys.rc` does not yet export `markImmortal`),
it stages a read-only workspace under `build/stage1_ws` where only `src/par_pool.sdr`'s
`use sys.rc.markImmortal` is replaced by a Stage-1 no-op stub so Stage 1 can build
the new `stdlib_bundle.sdr` cleanly without any compiler-side user-source special cases.
"""

import os
import shutil
import subprocess
import sys
from pathlib import Path

MARK_IMPORT = "use sys.rc.markImmortal"
MARK_STUB = "def (Send a) => markImmortal(_val: a): Void = ()"


def compiler_has_mark_immortal(compiler: str) -> bool:
    try:
        res = subprocess.run(
            [compiler, "doc", "sys.rc"],
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            text=True,
            timeout=15,
            check=False,
        )
        return res.returncode == 0 and "markImmortal" in res.stdout
    except Exception:
        return False


def resolve_cli_paths(args: list[str], repo_root: Path) -> list[str]:
    out: list[str] = []
    i = 0
    while i < len(args):
        a = args[i]
        if a in ("-o", "--runtime", "--runtime-bc", "--src-root") and i + 1 < len(args):
            out.append(a)
            p = Path(args[i + 1])
            out.append(str(p if p.is_absolute() else (repo_root / p).resolve()))
            i += 2
        else:
            out.append(a)
            i += 1
    return out


def write_bytes_if_changed(dst: Path, data: bytes) -> None:
    dst.parent.mkdir(parents=True, exist_ok=True)
    if dst.is_file() and not dst.is_symlink():
        try:
            if dst.read_bytes() == data:
                return
        except OSError:
            pass
    tmp = dst.with_name(f".{dst.name}.tmp.{os.getpid()}")
    tmp.write_bytes(data)
    os.replace(tmp, dst)


def sync_file(src: Path, dst: Path) -> None:
    write_bytes_if_changed(dst, src.read_bytes())


def stage_compat_workspace(repo_root: Path) -> Path:
    ws = repo_root / "build" / "stage1_ws"
    ws.mkdir(parents=True, exist_ok=True)
    for top in ("sidra.toml", "sidra.lock"):
        sp = repo_root / top
        dp = ws / top
        if sp.is_file():
            sync_file(sp, dp)
        elif dp.exists() or dp.is_symlink():
            dp.unlink(missing_ok=True)

    src_root = repo_root / "src"
    ws_src = ws / "src"
    expected: set[Path] = set()
    for base, dirs, files in os.walk(src_root):
        dirs[:] = [d for d in dirs if d != "__pycache__"]
        rel_base = Path(base).relative_to(src_root)
        for fn in files:
            rel_file = rel_base / fn
            sp = src_root / rel_file
            dp = ws_src / rel_file
            expected.add(dp)
            if rel_file.as_posix() == "par_pool.sdr":
                txt = sp.read_text(encoding="utf-8")
                if MARK_IMPORT not in txt:
                    raise SystemExit(f"stage0_build.py: expected '{MARK_IMPORT}' in {sp}")
                patched = txt.replace(MARK_IMPORT, MARK_STUB, 1)
                write_bytes_if_changed(dp, patched.encode("utf-8"))
            else:
                sync_file(sp, dp)

    # Remove stale files if any were deleted from src/
    if ws_src.is_dir():
        for base, _, files in os.walk(ws_src):
            for fn in files:
                p = Path(base) / fn
                if p not in expected:
                    p.unlink(missing_ok=True)
    return ws


def main() -> int:
    if len(sys.argv) < 3:
        sys.stderr.write("usage: stage0_build.py <compiler> <args...>\n")
        return 2
    repo_root = Path.cwd().resolve()
    compiler_raw = sys.argv[1]
    compiler_path = Path(compiler_raw)
    if compiler_path.is_file() or os.sep in compiler_raw or "/" in compiler_raw:
        compiler = str(compiler_path if compiler_path.is_absolute() else (repo_root / compiler_path).resolve())
    else:
        compiler = shutil.which(compiler_raw) or compiler_raw
    args = sys.argv[2:]

    if compiler_has_mark_immortal(compiler):
        return subprocess.run([compiler, *args]).returncode

    ws = stage_compat_workspace(repo_root)
    resolved_args = resolve_cli_paths(args, repo_root)
    return subprocess.run([compiler, *resolved_args], cwd=str(ws)).returncode


if __name__ == "__main__":
    raise SystemExit(main())

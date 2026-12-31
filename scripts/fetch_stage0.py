#!/usr/bin/env python3
"""Fetch, SHA-256 verify, and cache the locked prebuilt Stage-0 Sidra compiler.

Reads `bootstrap/stage0.json` (immutable release tag + per-platform archive
SHA-256 checksums), downloads the host archive into a local download cache
(when writable), verifies its SHA-256 digest, safely extracts `bin/` and `lib/`
into `<dest>` (default: `build/stage0`), and records `<dest>/.stage0_lock_stamp`.

Also supports:
  --verify-only         Verify `<dest>` matches `--lock` without network access.
  --update-lock <tag>   Refresh `bootstrap/stage0.json` from `<tag>`'s SHA256SUMS.txt.
"""

from __future__ import annotations

import argparse
import contextlib
import hashlib
import json
import os
import platform
import posixpath
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
import urllib.error
import urllib.request
import zipfile
from pathlib import Path

EXPECTED_PLATFORMS = (
    "darwin-arm64",
    "darwin-x86_64",
    "linux-arm64",
    "linux-x86_64",
    "windows-x86_64",
)
STAMP_NAME = ".stage0_lock_stamp"
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
USER_AGENT = "sidra-fetch-stage0/1"


def detect_platform() -> str:
    if os.environ.get("OS") == "Windows_NT" or sys.platform == "win32":
        os_name = "windows"
    elif sys.platform == "darwin":
        os_name = "darwin"
    elif sys.platform.startswith("linux"):
        os_name = "linux"
    else:
        raise SystemExit(f"fetch_stage0.py: unsupported host OS '{sys.platform}'")

    mach = platform.machine().lower()
    if mach in ("arm64", "aarch64"):
        arch = "arm64"
    elif mach in ("x86_64", "amd64"):
        arch = "x86_64"
    else:
        raise SystemExit(f"fetch_stage0.py: unsupported host architecture '{platform.machine()}'")

    return f"{os_name}-{arch}"


def default_cache_dir() -> Path | None:
    env_dir = os.environ.get("SIDRA_STAGE0_CACHE", "").strip()
    if env_dir:
        return Path(env_dir)
    xdg = os.environ.get("XDG_CACHE_HOME", "").strip()
    if xdg:
        return Path(xdg) / "sidra" / "stage0"
    home = Path.home()
    if str(home):
        return home / ".cache" / "sidra" / "stage0"
    return None


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def load_lock(lock_path: Path) -> dict:
    try:
        data = json.loads(lock_path.read_text(encoding="utf-8"))
    except OSError as exc:
        raise SystemExit(f"fetch_stage0.py: failed to read lockfile '{lock_path}': {exc}") from exc
    except json.JSONDecodeError as exc:
        raise SystemExit(f"fetch_stage0.py: invalid JSON in lockfile '{lock_path}': {exc}") from exc

    if data.get("schema_version") != 1:
        raise SystemExit(f"fetch_stage0.py: unsupported schema_version {data.get('schema_version')!r} in '{lock_path}'")
    for key in ("repo", "tag", "assets"):
        if not data.get(key):
            raise SystemExit(f"fetch_stage0.py: missing '{key}' in '{lock_path}'")
    return data


def asset_for_platform(lock: dict, plat: str) -> tuple[str, str, str, str]:
    repo = str(lock["repo"])
    tag = str(lock["tag"])
    assets = lock["assets"]
    if plat not in assets:
        avail = ", ".join(sorted(assets))
        raise SystemExit(f"fetch_stage0.py: platform '{plat}' not in lockfile (available: {avail})")
    entry = assets[plat]
    filename = str(entry.get("file", ""))
    expected_sha = str(entry.get("sha256", "")).lower()
    if not filename or "/" in filename or "\\" in filename or ".." in filename:
        raise SystemExit(f"fetch_stage0.py: invalid archive filename '{filename}' for '{plat}'")
    if not SHA256_RE.match(expected_sha):
        raise SystemExit(f"fetch_stage0.py: invalid sha256 '{expected_sha}' for '{plat}'")
    return repo, tag, filename, expected_sha


def expected_stamp(repo: str, tag: str, plat: str, filename: str, sha256: str) -> str:
    return f"{repo}|{tag}|{plat}|{filename}|{sha256}\n"


def stage0_bin_path(dest: Path, plat: str) -> Path:
    return dest / "bin" / ("sidra.exe" if plat.startswith("windows-") else "sidra")


def stage0_rt_path(dest: Path) -> Path:
    return dest / "lib" / "libsidra_runtime.a"


def is_valid_install(dest: Path, stamp: str, plat: str) -> bool:
    stamp_file = dest / STAMP_NAME
    if not stamp_file.is_file():
        return False
    try:
        if stamp_file.read_text(encoding="utf-8") != stamp:
            return False
    except OSError:
        return False

    bin_path = stage0_bin_path(dest, plat)
    rt_path = stage0_rt_path(dest)
    if not bin_path.is_file() or bin_path.stat().st_size == 0:
        return False
    if not plat.startswith("windows-") and not os.access(bin_path, os.X_OK):
        return False
    if not rt_path.is_file() or rt_path.stat().st_size == 0:
        return False
    return True


def asset_base_url(repo: str, tag: str) -> str:
    override = os.environ.get("SIDRA_STAGE0_BASE_URL", "").strip()
    if override:
        return override.rstrip("/")
    return f"https://github.com/{repo}/releases/download/{tag}"


def download_url(url: str, dst: Path) -> None:
    dst.parent.mkdir(parents=True, exist_ok=True)
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=120) as resp, dst.open("wb") as out:
            shutil.copyfileobj(resp, out, length=1024 * 1024)
        return
    except (urllib.error.URLError, TimeoutError, OSError) as urllib_exc:
        curl = shutil.which("curl")
        if not curl:
            raise SystemExit(f"fetch_stage0.py: failed to download {url}: {urllib_exc}") from urllib_exc
        res = subprocess.run(
            [curl, "-fsSL", "--retry", "3", "--retry-delay", "1", "-A", USER_AGENT, "-o", str(dst), url],
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode != 0:
            raise SystemExit(
                f"fetch_stage0.py: failed to download {url} (urllib: {urllib_exc}; curl rc={res.returncode}: {res.stderr.strip()})"
            ) from urllib_exc


def fetch_text(url: str) -> str:
    with tempfile.TemporaryDirectory(prefix="sidra-stage0-sums-") as td:
        tmp = Path(td) / "SHA256SUMS.txt"
        download_url(url, tmp)
        return tmp.read_text(encoding="utf-8")


def _safe_strip_top(member_name: str) -> str | None:
    norm = posixpath.normpath(member_name.replace("\\", "/"))
    while norm.startswith("./"):
        norm = norm[2:]
    if norm in ("", "."):
        return None
    if norm.startswith("/") or re.match(r"^[A-Za-z]:", norm):
        raise SystemExit(f"fetch_stage0.py: refusing absolute archive member '{member_name}'")
    parts = norm.split("/")
    if any(p == ".." for p in parts):
        raise SystemExit(f"fetch_stage0.py: refusing path traversal archive member '{member_name}'")
    if len(parts) == 1:
        return None
    return "/".join(parts[1:])


def extract_archive_safe(archive: Path, out_dir: Path, plat: str) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    if archive.name.endswith(".zip"):
        with zipfile.ZipFile(archive, "r") as zf:
            for info in zf.infolist():
                unix_mode = (info.external_attr >> 16) & 0o170000
                if unix_mode == 0o120000:
                    raise SystemExit(f"fetch_stage0.py: refusing symlink in zip archive: '{info.filename}'")
                rel = _safe_strip_top(info.filename)
                if rel is None:
                    continue
                target = out_dir.joinpath(*rel.split("/"))
                if info.is_dir():
                    target.mkdir(parents=True, exist_ok=True)
                else:
                    target.parent.mkdir(parents=True, exist_ok=True)
                    with zf.open(info, "r") as src, target.open("wb") as dst:
                        shutil.copyfileobj(src, dst)
    else:
        with tarfile.open(archive, "r:*") as tf:
            for member in tf.getmembers():
                if member.issym() or member.islnk() or member.isdev() or member.isfifo():
                    raise SystemExit(f"fetch_stage0.py: refusing unsafe tar member '{member.name}'")
                rel = _safe_strip_top(member.name)
                if rel is None:
                    continue
                target = out_dir.joinpath(*rel.split("/"))
                if member.isdir():
                    target.mkdir(parents=True, exist_ok=True)
                elif member.isfile():
                    target.parent.mkdir(parents=True, exist_ok=True)
                    src = tf.extractfile(member)
                    if src is None:
                        continue
                    with src, target.open("wb") as dst:
                        shutil.copyfileobj(src, dst)
                    if member.mode & 0o111:
                        try:
                            target.chmod(0o755)
                        except OSError:
                            pass

    bin_path = stage0_bin_path(out_dir, plat)
    rt_path = stage0_rt_path(out_dir)
    if not bin_path.is_file() or bin_path.stat().st_size == 0:
        raise SystemExit(f"fetch_stage0.py: extracted archive missing '{bin_path.relative_to(out_dir)}'")
    if not rt_path.is_file() or rt_path.stat().st_size == 0:
        raise SystemExit(f"fetch_stage0.py: extracted archive missing '{rt_path.relative_to(out_dir)}'")
    if not plat.startswith("windows-"):
        bin_path.chmod(stat.S_IRUSR | stat.S_IWUSR | stat.S_IXUSR | stat.S_IRGRP | stat.S_IXGRP | stat.S_IROTH | stat.S_IXOTH)


@contextlib.contextmanager
def file_lock(lock_path: Path, timeout_sec: float = 300.0):
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    deadline = time.monotonic() + timeout_sec
    fd = None
    while fd is None:
        try:
            fd = os.open(str(lock_path), os.O_CREAT | os.O_EXCL | os.O_WRONLY)
            os.write(fd, f"{os.getpid()}\n".encode("ascii"))
        except FileExistsError:
            try:
                age = time.time() - lock_path.stat().st_mtime
                if age > timeout_sec:
                    lock_path.unlink(missing_ok=True)
                    continue
            except OSError:
                continue
            if time.monotonic() >= deadline:
                raise SystemExit(f"fetch_stage0.py: timed out waiting for lock '{lock_path}'")
            time.sleep(0.1)
    try:
        yield
    finally:
        try:
            os.close(fd)
        except OSError:
            pass
        lock_path.unlink(missing_ok=True)


def install_stage0(lock_path: Path, dest: Path, plat: str, *, use_cache: bool, verify_only: bool) -> int:
    lock = load_lock(lock_path)
    repo, tag, filename, expected_sha = asset_for_platform(lock, plat)
    stamp = expected_stamp(repo, tag, plat, filename, expected_sha)

    if verify_only:
        if is_valid_install(dest, stamp, plat):
            print(f"Stage-0 verified: {tag} ({plat}) at {dest}")
            return 0
        sys.stderr.write(f"fetch_stage0.py: Stage-0 at '{dest}' is missing or does not match lock '{lock_path}' ({tag}, {plat})\n")
        return 1

    if is_valid_install(dest, stamp, plat):
        return 0

    lock_file = dest.parent / f".{dest.name}.lock"
    with file_lock(lock_file):
        if is_valid_install(dest, stamp, plat):
            return 0

        cache_dir = default_cache_dir() if use_cache else None
        cached_archive: Path | None = None
        if cache_dir is not None:
            candidate = cache_dir / filename
            if candidate.is_file():
                actual = sha256_file(candidate)
                if actual == expected_sha:
                    cached_archive = candidate
                else:
                    sys.stderr.write(
                        f"fetch_stage0.py: cached '{candidate}' SHA-256 mismatch "
                        f"(expected {expected_sha}, got {actual}); re-downloading.\n"
                    )
                    try:
                        candidate.unlink(missing_ok=True)
                    except OSError:
                        pass

        with tempfile.TemporaryDirectory(prefix=".stage0_dl_", dir=str(dest.parent)) as tmp_root_str:
            tmp_root = Path(tmp_root_str)
            if cached_archive is not None:
                archive_path = cached_archive
                print(f"Using cached Stage-0 {tag} ({plat}): {filename} (sha256 ok)")
            else:
                url = f"{asset_base_url(repo, tag)}/{filename}"
                archive_path = tmp_root / filename
                print(f"Fetching Stage-0 {tag} ({plat}) from {url} ...")
                download_url(url, archive_path)
                actual = sha256_file(archive_path)
                if actual != expected_sha:
                    raise SystemExit(
                        f"fetch_stage0.py: SHA-256 mismatch for '{filename}' "
                        f"(expected {expected_sha}, got {actual})"
                    )
                if cache_dir is not None:
                    try:
                        cache_dir.mkdir(parents=True, exist_ok=True)
                        tmp_cache = cache_dir / f".{filename}.{os.getpid()}.tmp"
                        shutil.copy2(archive_path, tmp_cache)
                        os.replace(tmp_cache, cache_dir / filename)
                    except OSError:
                        pass

            staging_dir = dest.parent / f".{dest.name}.staging.{os.getpid()}"
            if staging_dir.exists():
                shutil.rmtree(staging_dir, ignore_errors=True)
            try:
                extract_archive_safe(archive_path, staging_dir, plat)
                (staging_dir / STAMP_NAME).write_text(stamp, encoding="utf-8")

                backup_dir = dest.parent / f".{dest.name}.old.{os.getpid()}"
                if backup_dir.exists():
                    shutil.rmtree(backup_dir, ignore_errors=True)
                if dest.exists():
                    os.replace(dest, backup_dir)
                try:
                    os.replace(staging_dir, dest)
                except OSError:
                    if backup_dir.exists() and not dest.exists():
                        os.replace(backup_dir, dest)
                    raise
                if backup_dir.exists():
                    shutil.rmtree(backup_dir, ignore_errors=True)
            except BaseException:
                if staging_dir.exists():
                    shutil.rmtree(staging_dir, ignore_errors=True)
                raise

        print(f"Installed verified Stage-0 {tag} ({plat}) to {dest}")
    return 0


def update_lock(lock_path: Path, tag: str) -> int:
    repo = "sidra-lang/sidra.sdr"
    if lock_path.is_file():
        existing = json.loads(lock_path.read_text(encoding="utf-8"))
        repo = str(existing.get("repo") or repo)

    sums_url = f"{asset_base_url(repo, tag)}/SHA256SUMS.txt"
    print(f"Fetching checksums from {sums_url} ...")
    sums_text = fetch_text(sums_url)

    parsed: dict[str, str] = {}
    for line in sums_text.splitlines():
        line = line.strip()
        if not line:
            continue
        parts = line.split()
        if len(parts) < 2:
            continue
        digest = parts[0].lower()
        name = parts[1].lstrip("*")
        if not SHA256_RE.match(digest):
            raise SystemExit(f"fetch_stage0.py: invalid sha256 '{digest}' for '{name}' in SHA256SUMS.txt")
        parsed[name] = digest

    assets: dict[str, dict[str, str]] = {}
    missing: list[str] = []
    for plat in EXPECTED_PLATFORMS:
        ext = "zip" if plat.startswith("windows-") else "tar.gz"
        expected_name = f"sidra-{tag}-{plat}.{ext}"
        if expected_name not in parsed:
            missing.append(expected_name)
        else:
            assets[plat] = {"file": expected_name, "sha256": parsed[expected_name]}

    if missing:
        raise SystemExit(
            f"fetch_stage0.py: release '{tag}' SHA256SUMS.txt missing expected assets: {', '.join(missing)}"
        )

    payload = {
        "schema_version": 1,
        "repo": repo,
        "tag": tag,
        "assets": assets,
    }
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    tmp = lock_path.with_name(f".{lock_path.name}.tmp.{os.getpid()}")
    tmp.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp, lock_path)
    print(f"Updated {lock_path} to {tag} ({len(assets)} platforms).")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lock", type=Path, default=Path("bootstrap/stage0.json"))
    parser.add_argument("--dest", type=Path, default=Path("build/stage0"))
    parser.add_argument("--platform", default="", help="Override host platform (e.g. darwin-arm64)")
    parser.add_argument("--verify-only", action="store_true", help="Only verify existing install against lockfile")
    parser.add_argument("--no-cache", action="store_true", help="Do not read or write the user download cache")
    parser.add_argument("--update-lock", default="", metavar="TAG", help="Update lockfile from GitHub release TAG SHA256SUMS.txt")
    args = parser.parse_args()

    if args.update_lock:
        return update_lock(args.lock, args.update_lock)

    plat = args.platform.strip() or detect_platform()
    return install_stage0(
        args.lock,
        args.dest,
        plat,
        use_cache=not args.no_cache,
        verify_only=args.verify_only,
    )


if __name__ == "__main__":
    raise SystemExit(main())

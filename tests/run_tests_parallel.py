#!/usr/bin/env python3
"""Parallel section runner for tests/run_tests.sh.

Splits tests/run_tests.sh at top-level `# <N>. ...` section headers, runs the
shared setup once (including `sidra fetch` and locked package resolution), and
executes each section in an isolated TMP_DIR using a worker pool (longest
sections scheduled first).
"""

import concurrent.futures
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time

SECTION_RE = re.compile(r"^# (\d+)\.\s+(.*)$")
FINAL_ECHO_RE = re.compile(r'^echo\s+"All \$PASS end-to-end test suites passed!"\s*$')
PASS_MARKER_RE = re.compile(r"^__SIDRA_PASS_COUNT__=(\d+)\r?$")

PREAMBLE_ENV_BLOCK = r'''
printf '__ENV__CC=%s\n' "$CC"
printf '__ENV__UNAME_S=%s\n' "$UNAME_S"
printf '__ENV__UNAME_M=%s\n' "$UNAME_M"
printf '__ENV__SIDRA_BIN=%s\n' "$SIDRA_BIN"
printf '__ENV__SIDRA_RUNTIME=%s\n' "$SIDRA_RUNTIME"
printf '__ENV__HOST_CC_TARGET=%s\n' "$HOST_CC_TARGET"
printf '__ENV__HOST_CC_LIBS=%s\n' "$HOST_CC_LIBS"
printf '__ENV__HOST_CC_PTHREAD=%s\n' "$HOST_CC_PTHREAD"
printf '__ENV__EXE_EXT=%s\n' "$EXE_EXT"
printf '__ENV__IS_WIN=%s\n' "$IS_WIN"
printf '__ENV__FILE_URL_PREFIX=%s\n' "$FILE_URL_PREFIX"
printf '__ENV__PYTHON=%s\n' "$PYTHON"
printf '__ENV__SIDRA_TEST_PYTHON=%s\n' "$SIDRA_TEST_PYTHON"
printf '__ENV__PARSEC_PKG_SRC=%s\n' "$PARSEC_PKG_SRC"
printf '__ENV__JSON_PKG_SRC=%s\n' "$JSON_PKG_SRC"
printf '__ENV__TOML_PKG_SRC=%s\n' "$TOML_PKG_SRC"
'''

SECTION_HEADER = r'''#!/bin/sh
set -eu
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_gsa_sec.XXXXXX")"
if [ "${IS_WIN:-0}" = "1" ] && command -v cygpath >/dev/null 2>&1; then
    TMP_DIR="$(cygpath -m "$TMP_DIR")"
fi
trap 'rm -rf "$TMP_DIR"' EXIT
PASS=0
assert_eq() {
    name="$1"
    expected="$2"
    actual="$3"
    if [ "${IS_WIN:-0}" = "1" ]; then
        actual="$(printf '%s' "$actual" | tr -d '\r')"
    fi
    if [ "$expected" != "$actual" ]; then
        echo "FAIL [$name]: expected '$expected', got '$actual'" >&2
        exit 1
    fi
    echo "PASS [$name]: $actual"
    PASS=$((PASS + 1))
}
'''


def parse_run_tests(path: str):
    with open(path, "r", encoding="utf-8") as f:
        lines = f.read().splitlines()

    preamble_lines = []
    sections = []
    cur_title = None
    cur_lines = []

    for line in lines:
        m = SECTION_RE.match(line)
        if m:
            if cur_title is not None:
                sections.append((cur_title, cur_lines))
            cur_title = line
            cur_lines = [line]
        elif cur_title is None:
            preamble_lines.append(line)
        else:
            if FINAL_ECHO_RE.match(line.strip()):
                continue
            cur_lines.append(line)

    if cur_title is not None:
        sections.append((cur_title, cur_lines))

    # Keep only setup lines up to `PASS=0` in preamble
    setup_lines = []
    for line in preamble_lines:
        if line.strip() == "PASS=0":
            break
        setup_lines.append(line)

    return setup_lines, sections


def run_preamble(setup_lines, work_dir):
    script_path = os.path.join(work_dir, "setup.sh")
    with open(script_path, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(setup_lines) + "\n" + PREAMBLE_ENV_BLOCK)

    preamble_env = os.environ.copy()
    preamble_env["SIDRA_TEST_SERIAL"] = "1"
    preamble_env.pop("SIDRA_TEST_SHARD", None)
    res = subprocess.run(["sh", script_path], env=preamble_env, stdin=subprocess.DEVNULL, capture_output=True, text=True)
    if res.returncode != 0:
        sys.stderr.write(res.stdout)
        sys.stderr.write(res.stderr)
        sys.exit(res.returncode)

    env = os.environ.copy()
    for line in res.stdout.splitlines():
        if line.startswith("__ENV__"):
            k, _, v = line[len("__ENV__"):].partition("=")
            env[k] = v
    return env


def run_section(idx, title, body_lines, work_dir, base_env):
    script_path = os.path.join(work_dir, f"sec_{idx:03d}.sh")
    with open(script_path, "w", encoding="utf-8", newline="\n") as f:
        f.write(SECTION_HEADER)
        f.write("\n".join(body_lines))
        f.write('\necho "__SIDRA_PASS_COUNT__=$PASS"\n')

    t0 = time.monotonic()
    sec_timeout = int(os.environ.get("SIDRA_SECTION_TIMEOUT") or 600)
    out_path = os.path.join(work_dir, f"sec_{idx:03d}.out")
    err_path = os.path.join(work_dir, f"sec_{idx:03d}.err")
    with open(out_path, "w", encoding="utf-8") as fout, open(err_path, "w", encoding="utf-8") as ferr:
        proc = subprocess.Popen(
            ["sh", script_path],
            env=base_env,
            stdin=subprocess.DEVNULL,
            stdout=fout,
            stderr=ferr,
        )
        try:
            rc = proc.wait(timeout=sec_timeout)
            timed_out = False
        except subprocess.TimeoutExpired:
            proc.kill()
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                pass
            rc = 124
            timed_out = True
    dt = time.monotonic() - t0

    with open(out_path, "r", encoding="utf-8", errors="replace") as f:
        out_raw = f.read()
    with open(err_path, "r", encoding="utf-8", errors="replace") as f:
        err_raw = f.read()
    if timed_out:
        err_raw += f"\n[run_tests_parallel] SECTION TIMED OUT after {sec_timeout}s: {title}\n"

    pass_count = 0
    saw_marker = False
    out_lines = []
    for line in out_raw.splitlines():
        m = PASS_MARKER_RE.match(line)
        if m:
            pass_count = int(m.group(1))
            saw_marker = True
        else:
            out_lines.append(line)

    if rc == 0 and not saw_marker:
        rc = 1
        err_raw += f"\n[run_tests_parallel] SECTION EXITED WITHOUT COMPLETION MARKER: {title}\n"

    return idx, title, rc, dt, pass_count, "\n".join(out_lines), err_raw


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    if hasattr(sys.stderr, "reconfigure"):
        sys.stderr.reconfigure(encoding="utf-8", errors="replace")
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    os.chdir(repo_root)
    run_tests_path = os.path.join(repo_root, "tests", "run_tests.sh")
    setup_lines, sections = parse_run_tests(run_tests_path)

    cpu_cnt = os.cpu_count() or 4
    if os.name == "nt":
        default_jobs = min(max(cpu_cnt, 2), 6)
    elif cpu_cnt > 8:
        # Leave 1 core of scheduling headroom on high-core hosts so timing-sensitive
        # regression guards and Z3 queries don't starve under full parallel load.
        default_jobs = min(cpu_cnt - 1, 10)
    else:
        default_jobs = min(max(cpu_cnt, 2), 8)
    jobs = int(os.environ.get("SIDRA_TEST_JOBS") or default_jobs)
    jobs = max(1, jobs)

    work_dir = tempfile.mkdtemp(prefix="sidra_test_pool_")
    t_start = time.monotonic()
    try:
        base_env = run_preamble(setup_lines, work_dir)
        print(f"Running {len(sections)} test sections across {jobs} parallel workers...")
        sys.stdout.flush()

        skip_verify = os.environ.get("SIDRA_SKIP_VERIFY") == "1"
        filter_pat = (os.environ.get("SIDRA_TEST_FILTER") or "").strip().lower()
        parallel_sections = []
        matched_count = 0
        skipped_count = 0
        for idx, (title, body) in enumerate(sections):
            if filter_pat and filter_pat not in title.lower():
                continue
            matched_count += 1
            if any("test_verify.py" in line for line in body):
                if skip_verify:
                    skipped_count += 1
                    continue
            parallel_sections.append((idx, title, body))

        if filter_pat and not parallel_sections:
            if matched_count == 0:
                sys.stderr.write(f"FAIL [SIDRA_TEST_FILTER]: pattern '{filter_pat}' matched 0 test sections.\n")
            else:
                sys.stderr.write(
                    f"FAIL [SIDRA_TEST_FILTER]: pattern '{filter_pat}' matched {matched_count} test section(s), "
                    f"but all {skipped_count} were skipped (e.g. SIDRA_SKIP_VERIFY=1).\n"
                )
            sys.exit(1)

        # Longest Processing Time first to minimize tail latency.
        # Schedule `test_verify.py` first so it overlaps from t=0 with all other
        # suites, slice multi-part `--part K` external scripts to their actual
        # `_lt_want_part K` span, and weight compiler-module probe builds and
        # native compile/link invocations so heavy suites never stall the tail
        # or skew CI shards.
        ext_test_re = re.compile(r"\b(tests/[A-Za-z0-9_.-]+\.(?:sh|py|sdr))\b")
        part_cmd_re = re.compile(r"\b(tests/[A-Za-z0-9_.-]+\.sh)\s+--part\s+(\d+)\b")
        want_part_re = re.compile(r"\b_lt_want_part\s+(\d+)\b")
        compiler_mod_re = re.compile(
            r"\buse\s+(?:infer\.(?:concepts|unify|inferProgram)|core\.(?:pipeline|escape|ir|\{)|codegen(?:\.|\b)|parser(?:\.|\b))"
        )
        heavy_cmd_re = re.compile(
            r'(?:\$SIDRA_BIN|\bbin_path\b|\bsidra_bin\b|\bsidra\b).*(?:\bbuild\b|\btest\b|\brun\b|-O[0-3]|--target\b|--runtime\b|-o\s)'
        )
        check_cmd_re = re.compile(r"\bassert_check_(?:ok|err)\b")
        file_lines_cache = {}
        part_slices_cache = {}

        def _read_file_lines(rel_path: str):
            if rel_path not in file_lines_cache:
                full = os.path.join(repo_root, rel_path)
                try:
                    with open(full, "r", encoding="utf-8", errors="replace") as f:
                        file_lines_cache[rel_path] = f.read().splitlines()
                except OSError:
                    file_lines_cache[rel_path] = []
            return file_lines_cache[rel_path]

        def _script_part_lines(rel_path: str, part_num: int):
            key = (rel_path, part_num)
            if key not in part_slices_cache:
                lines = _read_file_lines(rel_path)
                starts = []
                for i, l in enumerate(lines):
                    m = want_part_re.search(l)
                    if m:
                        starts.append((i, int(m.group(1))))
                sliced = lines
                for k, (st, p) in enumerate(starts):
                    if p == part_num:
                        en = starts[k + 1][0] if k + 1 < len(starts) else len(lines)
                        sliced = lines[st:en]
                        break
                part_slices_cache[key] = sliced
            return part_slices_cache[key]

        def _is_verify_section(body) -> bool:
            return any("test_verify.py" in line for line in body)

        def _est_weight(item):
            title = item[1].lower()
            body = item[2]
            eff_lines = list(body)
            w = len(body)
            seen = set()
            for line in body:
                m_part = part_cmd_re.search(line)
                if m_part:
                    rel, part_num = m_part.group(1), int(m_part.group(2))
                    seen.add(rel)
                    sl = _script_part_lines(rel, part_num)
                    eff_lines.extend(sl)
                    w += len(sl) * 2
                for rel in ext_test_re.findall(line):
                    if rel in seen:
                        continue
                    seen.add(rel)
                    ls = _read_file_lines(rel)
                    eff_lines.extend(ls)
                    if rel.endswith(".py"):
                        w += len(ls) * 2 + 1000
                    elif rel.endswith(".sh"):
                        w += len(ls) * 2
                    else:
                        w += len(ls)

            n_heavy = 0
            n_check = 0
            n_compiler_imports = 0
            n_nocache_builds = 0
            for l in eff_lines:
                if heavy_cmd_re.search(l):
                    n_heavy += 1
                elif check_cmd_re.search(l):
                    n_check += 1
                if compiler_mod_re.search(l):
                    n_compiler_imports += 1
                if '"build"' in l and '"--no-cache"' in l:
                    n_nocache_builds += 1

            w += n_heavy * 120 + n_check * 15
            # Compiler-internal module probes compile large swaths of `src/`
            # (especially costly under Linux 4-vCPU `--dev --no-cache` builds).
            w += n_compiler_imports * 2000 + n_nocache_builds * 3000

            if any(
                k in title
                for k in (
                    "build cache coverage",
                    "ctfe & .rodata",
                    "fiber phase 2",
                    "trmc",
                    "sys.poll",
                    "incremental multi-cgu",
                    "record update",
                    "p4.3",
                    "elastic pool",
                    "typed-def `.sdrbuild`",
                    "p4.2 incremental",
                    "target & filter selection",
                    "portable stdlib",
                )
            ):
                w += 3000
            return w

        section_weights = {item[0]: _est_weight(item) for item in parallel_sections}
        parallel_sections.sort(
            key=lambda item: (_is_verify_section(item[2]), section_weights[item[0]]),
            reverse=True,
        )

        shard_spec = (os.environ.get("SIDRA_TEST_SHARD") or "").strip()
        if shard_spec:
            m_shard = re.match(r"^(\d+)/(\d+)$", shard_spec)
            if not m_shard:
                sys.stderr.write(
                    f"FAIL [SIDRA_TEST_SHARD]: expected '<index>/<total>' (1-based), got '{shard_spec}'.\n"
                )
                sys.exit(1)
            shard_idx = int(m_shard.group(1))
            shard_total = int(m_shard.group(2))
            if shard_total < 1 or shard_idx < 1 or shard_idx > shard_total:
                sys.stderr.write(
                    f"FAIL [SIDRA_TEST_SHARD]: invalid shard '{shard_spec}' (require 1 <= index <= total).\n"
                )
                sys.exit(1)
            if shard_total > 1:
                # Greedy LPT bin-packing across shards using realistic section weights.
                # Verify (`# 47`) is still sorted first within whichever shard owns it.
                bucket_loads = [0] * shard_total
                buckets = [[] for _ in range(shard_total)]
                for item in parallel_sections:
                    b = min(range(shard_total), key=lambda k: bucket_loads[k])
                    buckets[b].append(item)
                    bucket_loads[b] += section_weights[item[0]]
                parallel_sections = buckets[shard_idx - 1]
                print(
                    f"Shard {shard_idx}/{shard_total}: selected {len(parallel_sections)} test section(s)."
                )
                sys.stdout.flush()

        print_lock = threading.Lock()
        total_pass = 0
        failures = []
        timings = []

        def _verify_tokens() -> int:
            if len(parallel_sections) <= 1 or jobs <= 1:
                return 1
            if base_env.get("SIDRA_VERIFY_JOBS"):
                return max(1, min(int(base_env["SIDRA_VERIFY_JOBS"]), jobs))
            # Reserve 2 tokens on 4-core runners, 3 tokens on >=8-core hosts so
            # `# 47` overlaps from t=0 without oversubscribing host cores.
            return max(1, min(3, jobs // 2))

        def _env_for_section(body, cost):
            if _is_verify_section(body) and len(parallel_sections) > 1:
                sec_env = base_env.copy()
                sec_env["SIDRA_VERIFY_CONCURRENT"] = "1"
                if not sec_env.get("SIDRA_VERIFY_JOBS"):
                    sec_env["SIDRA_VERIFY_JOBS"] = str(cost)
                return sec_env
            return base_env

        # Weighted CPU-token gate: `# 47` reserves `verify_tokens` slots while
        # running its internal Z3/compiler pool, then returns all tokens immediately
        # upon completion so remaining sections use the full `jobs` worker pool.
        token_cv = threading.Condition()
        avail_tokens = [jobs]

        def _run_with_tokens(idx, title, body, cost):
            with token_cv:
                while avail_tokens[0] < cost:
                    token_cv.wait()
                avail_tokens[0] -= cost
            try:
                return run_section(idx, title, body, work_dir, _env_for_section(body, cost))
            finally:
                with token_cv:
                    avail_tokens[0] += cost
                    token_cv.notify_all()

        verify_cost = _verify_tokens()
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            futs = [
                pool.submit(
                    _run_with_tokens,
                    idx,
                    title,
                    body,
                    verify_cost if _is_verify_section(body) else 1,
                )
                for idx, title, body in parallel_sections
            ]
            for fut in concurrent.futures.as_completed(futs):
                idx, title, rc, dt, pass_count, stdout, stderr = fut.result()
                total_pass += pass_count
                timings.append((dt, title))
                with print_lock:
                    if stdout:
                        print(stdout)
                    if rc != 0:
                        if stderr:
                            sys.stderr.write(stderr)
                        sys.stderr.write(f"SECTION FAILED ({dt:.1f}s): {title}\n")
                        failures.append((title, rc))
                    sys.stdout.flush()
                    sys.stderr.flush()

        elapsed = time.monotonic() - t_start
        if os.environ.get("SIDRA_TEST_TIMING") == "1" and timings:
            print("\nSlowest sections:")
            for dt, title in sorted(timings, reverse=True)[:10]:
                print(f"  {dt:6.2f}s  {title}")
        if failures:
            sys.stderr.write(f"\n{len(failures)} test section(s) failed in {elapsed:.1f}s.\n")
            sys.exit(1)

        print(f"All {total_pass} end-to-end test suites passed! ({elapsed:.1f}s with {jobs} workers)")
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)


if __name__ == "__main__":
    main()

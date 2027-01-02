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
printf '__ENV__CT_ARGS=%s\n' "$CT_ARGS"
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
    preamble_env.pop("SIDRA_TEST_SUBSET", None)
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


def select_prebuilt_stage2_ll(repo_root: str, sidra_bin_path: str, explicit_stage2_ll: str):
    """Return an explicit or fresh local compiler LLVM IR path, or None if missing/stale.

    Checks `build/stage3.ll` before `build/stage2.ll` because 3-stage bootstrap emits
    `stage2.ll` before linking `build/sidra2` and emits `stage3.ll` after linking it.
    """
    explicit = (explicit_stage2_ll or "").strip()
    if explicit and os.path.isfile(explicit):
        return os.path.abspath(explicit)
    sidra_bin_mtime_ns = os.stat(sidra_bin_path).st_mtime_ns if os.path.isfile(sidra_bin_path) else 0
    for cand in (
        os.path.join(repo_root, "build", "stage3.ll"),
        os.path.join(repo_root, "build", "stage2.ll"),
    ):
        if os.path.isfile(cand) and os.stat(cand).st_mtime_ns >= sidra_bin_mtime_ns:
            return os.path.abspath(cand)
    return None


def assign_shard_sections(sorted_sections, shard_weights, shard_idx: int, shard_total: int):
    """Deterministic greedy LPT shard assignment using strictly static weights."""
    if shard_total <= 1:
        return list(sorted_sections)
    bucket_loads = [0] * shard_total
    buckets = [[] for _ in range(shard_total)]
    for item in sorted_sections:
        b = min(range(shard_total), key=lambda k: bucket_loads[k])
        buckets[b].append(item)
        bucket_loads[b] += shard_weights[item[0]]
    return buckets[shard_idx - 1]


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
        subset_mode = (os.environ.get("SIDRA_TEST_SUBSET") or "").strip().lower()
        if subset_mode not in ("", "all", "platform"):
            sys.stderr.write(
                f"FAIL [SIDRA_TEST_SUBSET]: expected 'all' or 'platform', got '{subset_mode}'.\n"
            )
            sys.exit(1)
        base_env["SIDRA_TEST_SUBSET"] = subset_mode
        platform_subset_re = re.compile(
            r"(?:"
            r"\b(?:runtime|gc|ffi|abi|win64|windows|darwin|macos|ios|apple|objc|fiber|netpoller|"
            r"sys\.(?:fs|net|proc|poll|io|ffi|time)|conc|actor|mvar|chan|atomic|simd|tlab|"
            r"freestanding|foreignptr|withstack|alloca|dwarf|lldb|dsym|"
            r"blocking|embed|noalloc|write.?barrier|safepoint|card.?table|symlink|junction|"
            r"cache.?governance|c_sources|thinlto|response\.rsp|pal|partabulate|immarray|"
            r"thread|mutex|socket|tcp|udp|mmap)\b"
            r"|^# (?:3|5|8|9|14|19|20|21|22|25|26|28|29|33|34|35|36|37|38|41|414|89|114|122|128|139|140|161|1612|1613|1614|1615|1616|1617|1618|168|173|177|178|183|1243)\."
            r")",
            re.IGNORECASE,
        )
        parallel_sections = []
        matched_count = 0
        skipped_count = 0
        for idx, (title, body) in enumerate(sections):
            if filter_pat and filter_pat not in title.lower():
                continue
            if subset_mode == "platform":
                # Keep platform-sensitive Runtime/GC/FFI/ABI/OS/Fiber/Concurrency/SIMD/Path/DWARF suites;
                # skip platform-independent portable IR (#181) and SMT verifier (#47) in platform subset.
                if (
                    title.startswith("# 181.")
                    or any("test_verify.py" in line for line in body)
                    or not platform_subset_re.search(title)
                ):
                    skipped_count += 1
                    continue
            matched_count += 1
            if any("test_verify.py" in line for line in body):
                if skip_verify:
                    skipped_count += 1
                    continue
            parallel_sections.append((idx, title, body))
        if subset_mode == "platform":
            print(
                f"Platform subset mode (SIDRA_TEST_SUBSET=platform): selected {len(parallel_sections)}/{len(sections)} platform-sensitive section(s)."
            )
            sys.stdout.flush()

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
        sidra_inv_re = re.compile(
            r'(?:\$\{?[A-Z0-9_]*SIDRA[A-Z0-9_]*\}?|\bbin_path\b|\bsidra_bin\b|\bsidra_exe\b|\[\s*(?:sidra|SIDRA|SIDRA_BIN)\s*,|\bsidra\s+(?:build|test|run|check|verify|doc|fmt|lsp|repl)\b)'
        )
        heavy_flag_re = re.compile(
            r'(?:\bbuild\b|\btest\b|\brun\b|\bverify\b|-O[0-3]|--target\b|--runtime\b|--keep-core\b|--dump-core\b|--dev\b|--release\b|-e\b|-o\s|"-o"|"-e"|\$CC\b|\bclang\b|\bnode\b)'
        )
        check_cmd_re = re.compile(r"\bassert_check_(?:ok|err)\b")
        assign_only_re = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*=")
        assign_exec_re = re.compile(r"\$\(|`|\bsubprocess\.|\brun_|\bmust_ok\b")
        sh_fn_re = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*)\s*\(\)\s*\{")
        py_fn_re = re.compile(r"^[ \t]*def\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(")
        sh_cmd_word_re = re.compile(
            r"^(?:if\s+!?\s*|!?\s*)?(?:[A-Za-z_][A-Za-z0-9_]*=(?:\"[^\"]*\"|'[^']*'|\S+)\s+)*([A-Za-z_][A-Za-z0-9_]*)\b"
        )
        py_call_re = re.compile(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\(")
        for_in_re = re.compile(r"^for\s+[A-Za-z_][A-Za-z0-9_]*\s+in\s+([^;]+);\s*do\b")
        darwin_if_re = re.compile(r'^if\s+\[\s*"\$UNAME_S"\s*=\s*"?Darwin"?\s*\];\s*then\b')
        is_darwin_host = sys.platform == "darwin"
        file_lines_cache = {}
        part_slices_cache = {}
        file_helpers_cache = {}

        def _read_file_lines(rel_path: str):
            if rel_path not in file_lines_cache:
                full = os.path.join(repo_root, rel_path)
                try:
                    with open(full, "r", encoding="utf-8", errors="replace") as f:
                        file_lines_cache[rel_path] = f.read().splitlines()
                except OSError:
                    file_lines_cache[rel_path] = []
            return file_lines_cache[rel_path]

        def _line_cmd_cost(line: str) -> int:
            s = line.strip()
            if not s or s.startswith("#"):
                return 0
            if assign_only_re.match(s) and not assign_exec_re.search(s):
                return 0
            if sidra_inv_re.search(s):
                if s.startswith("if ! ") or s.startswith("! "):
                    return 45
                if heavy_flag_re.search(s):
                    c = 180
                    if "--no-cache" in s:
                        c += 80
                    if "verify" in s and "--dump-core" in s:
                        c += 1800
                    if "--src-root src" in s or '"--src-root", "src"' in s:
                        c += 2500
                    return c
                return 45
            if "subprocess.run(" in s or "subprocess.check_output(" in s:
                return 180
            if check_cmd_re.search(s):
                return 25
            return 0

        def _get_file_helpers(rel_path: str):
            if rel_path in file_helpers_cache:
                return file_helpers_cache[rel_path]
            lines = _read_file_lines(rel_path)
            sh_helpers = {}
            py_helpers = {}
            n = len(lines)
            if rel_path.endswith(".sh"):
                i = 0
                while i < n:
                    m = sh_fn_re.match(lines[i])
                    if m:
                        fname = m.group(1)
                        j = i + 1
                        depth = lines[i].count("{") - lines[i].count("}")
                        while j < n and depth > 0:
                            depth += lines[j].count("{") - lines[j].count("}")
                            j += 1
                        cost = sum(_line_cmd_cost(bl) for bl in lines[i + 1 : j])
                        if "reject" in fname.lower() or "expect_err" in fname.lower():
                            cost = min(cost, 120)
                        if cost > 0:
                            sh_helpers[fname] = (cost, i, j)
                        i = j
                    else:
                        i += 1
                # One-level transitive expansion for shell helpers calling other shell helpers.
                for fname, (base_cost, st, en) in list(sh_helpers.items()):
                    extra = 0
                    for bl in lines[st + 1 : en]:
                        m_cmd = sh_cmd_word_re.match(bl.strip())
                        if m_cmd:
                            other = m_cmd.group(1)
                            if other != fname and other in sh_helpers:
                                extra += sh_helpers[other][0]
                    sh_helpers[fname] = (base_cost + extra, st, en)
            # Also scan Python helper functions (in `.py` scripts or embedded Python heredocs in `.sh`).
            if rel_path.endswith((".py", ".sh")):
                i = 0
                while i < n:
                    m = py_fn_re.match(lines[i])
                    if m and (rel_path.endswith(".py") or not lines[i].lstrip().startswith("def main(")):
                        fname = m.group(1)
                        indent = len(lines[i]) - len(lines[i].lstrip())
                        j = i + 1
                        while j < n:
                            lj = lines[j]
                            if lj.strip() and (len(lj) - len(lj.lstrip())) <= indent:
                                break
                            j += 1
                        cost = sum(_line_cmd_cost(bl) for bl in lines[i + 1 : j])
                        if cost > 0 and fname not in py_helpers:
                            py_helpers[fname] = (cost, i, j)
                        i = j
                    else:
                        i += 1
            file_helpers_cache[rel_path] = (sh_helpers, py_helpers)
            return sh_helpers, py_helpers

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
                st_off = 0
                for k, (st, p) in enumerate(starts):
                    if p == part_num:
                        en = starts[k + 1][0] if k + 1 < len(starts) else len(lines)
                        sliced = lines[st:en]
                        st_off = st
                        break
                part_slices_cache[key] = (sliced, st_off)
            return part_slices_cache[key]

        def _is_verify_section(body) -> bool:
            return any("test_verify.py" in line for line in body)

        def _score_lines(lines, sh_helpers, py_helpers, start_offset: int, seen_files, depth: int) -> int:
            def_ranges = [(st, en) for (_, st, en) in sh_helpers.values()]
            def_ranges.extend((st, en) for (_, st, en) in py_helpers.values())
            w = len(lines)
            n_comp_imports = 0
            skip_darwin_depth = 0
            loop_mult = 1
            for idx, l in enumerate(lines):
                abs_ln = start_offset + idx
                if any(st <= abs_ln < en for st, en in def_ranges):
                    continue
                s = l.strip()
                if not is_darwin_host:
                    if skip_darwin_depth > 0:
                        if s.startswith("if "):
                            skip_darwin_depth += 1
                        elif s == "fi":
                            skip_darwin_depth -= 1
                        continue
                    if darwin_if_re.match(s):
                        skip_darwin_depth = 1
                        continue
                if loop_mult == 1:
                    m_for = for_in_re.match(s)
                    if m_for:
                        words = m_for.group(1).strip().split()
                        if len(words) >= 2 and all("$" not in x and "*" not in x for x in words):
                            loop_mult = min(len(words), 6)
                elif s == "done":
                    loop_mult = 1
                if compiler_mod_re.search(l):
                    n_comp_imports += 1
                c = _line_cmd_cost(l)
                if c > 0:
                    w += c * loop_mult
                elif s and not s.startswith("#"):
                    if sh_helpers:
                        m_cmd = sh_cmd_word_re.match(s)
                        if m_cmd and m_cmd.group(1) in sh_helpers:
                            w += sh_helpers[m_cmd.group(1)][0] * loop_mult
                    if py_helpers:
                        for callee in py_call_re.findall(s):
                            if callee in py_helpers:
                                w += py_helpers[callee][0]
                if depth < 1:
                    for rel in ext_test_re.findall(l):
                        if rel in seen_files:
                            continue
                        seen_files.add(rel)
                        ls = _read_file_lines(rel)
                        if rel.endswith((".sh", ".py")):
                            sh_h, py_h = _get_file_helpers(rel)
                            w += _score_lines(ls, sh_h, py_h, 0, seen_files, depth + 1)
                        else:
                            w += len(ls)
                            if any(compiler_mod_re.search(x) for x in ls):
                                n_comp_imports += 2
            # Compiler-internal module probes compile `src/`, but cap multiple `use`
            # statements inside one probe so a single section cannot skew an entire shard.
            w += min(n_comp_imports, 4) * 1800
            return w

        sidra_bin_path = base_env.get("SIDRA_BIN") or os.path.join(repo_root, "build", "sidra2")
        explicit_stage2_ll = (os.environ.get("SIDRA_STAGE2_LL") or "").strip()
        prebuilt_stage2_ll = select_prebuilt_stage2_ll(repo_root, sidra_bin_path, explicit_stage2_ll)
        has_prebuilt_stage2_ll = prebuilt_stage2_ll is not None
        if prebuilt_stage2_ll is not None:
            base_env["SIDRA_STAGE2_LL"] = prebuilt_stage2_ll
            base_env.pop("SIDRA_REJECT_STALE_STAGE2_LL", None)
        else:
            # Unified stale-IR rejection across both single-consumer and dual-consumer runs:
            # sub-scripts must not silently reuse an older local build/stage{2,3}.ll.
            base_env.pop("SIDRA_STAGE2_LL", None)
            base_env["SIDRA_REJECT_STALE_STAGE2_LL"] = "1"
        # Measured lower-bound weights (approx. 500 pts/sec) from Linux x86_64 CI
        # timings (PR #430) & M5 multi-worker profiling so heavy sections that
        # under-score under static regexes never stall the tail or collide on the same shard.
        measured_slow_weights = {
            "# 1322. ": 67000,  # 133.5s
            "# 138. ": 47000,   # 93.1s
            "# 100. ": 34000,   # 68.2s
            "# 4133. ": 33000,  # 65.4s
            "# 4135. ": 25000,  # 48.9s
            "# 1243. ": 24000,  # Build Cache Part 4/4 (tail-drag guard)
            "# 156. ": 24000,   # lexical_boundary_let_else (static shard weight)
            "# 167. ": 22000,   # 43.1s
            "# 166. ": 22000,   # 42.6s
            "# 142. ": 22000,   # 42.6s
            "# 139. ": 20000,   # 3-tier sharded cache governance (tail-drag guard)
            "# 4136. ": 19000,  # 38.2s
            "# 1612. ": 19000,  # rc_pr421_r1_regressions.sdr (split from #161)
            "# 1613. ": 18000,  # rc_st_mt_spec_w1.sdr (split from #161)
            "# 1615. ": 18000,  # rc_borrow_fbip_w3.sdr (split from #161)
            "# 181. ": 17000,   # stack_lifetime_ir_tv (static shard weight)
            "# 152. ": 17000,   # 33.1s
            "# 178. ": 16000,   # 31.1s
            "# 113. ": 16000,   # 30.7s
            "# 155. ": 15000,   # 30.4s
            "# 88. ": 14500,    # 28.7s
            "# 39. ": 14500,    # 28.6s
            "# 510. ": 14500,   # 28.5s
            "# 114. ": 14000,   # 27.3s
            "# 161. ": 14000,   # rc_slab_w1.sdr (split from #161)
            "# 185. ": 13500,   # 26.8s
            "# 4134. ": 13500,  # 26.5s
            "# 115. ": 13000,   # 26.3s
            "# 173. ": 13000,   # 25.5s
            "# 137. ": 13000,   # sidra test --filter matrix
            "# 30. ": 12000,    # 24.2s
            "# 101. ": 12000,   # 24.2s
            "# 4. ": 11500,     # 23.1s
        }

        def _est_static_shard_weight(item):
            # Strictly independent of local build artifact existence/mtime so every CI
            # shard computes identical shard membership with zero gaps or duplicates.
            title, body = item[1], item[2]
            seen = set()
            w = 0
            for line in body:
                m_part = part_cmd_re.search(line)
                if m_part:
                    rel, part_num = m_part.group(1), int(m_part.group(2))
                    seen.add(rel)
                    sl, st_off = _script_part_lines(rel, part_num)
                    sh_h, py_h = _get_file_helpers(rel)
                    w += _score_lines(sl, sh_h, py_h, st_off, seen, 0)
            w += _score_lines(body, {}, {}, 0, seen, 0)
            for prefix, floor_w in measured_slow_weights.items():
                if title.startswith(prefix):
                    w = max(w, floor_w)
                    break
            return w

        shard_weights = {item[0]: _est_static_shard_weight(item) for item in parallel_sections}
        parallel_sections.sort(
            key=lambda item: (_is_verify_section(item[2]), shard_weights[item[0]], -item[0]),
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
                parallel_sections = assign_shard_sections(parallel_sections, shard_weights, shard_idx, shard_total)
                print(
                    f"Shard {shard_idx}/{shard_total}: selected {len(parallel_sections)} test section(s)."
                )
                sys.stdout.flush()

        # Intra-shard scheduling order MAY prioritize cold compiler-IR consumers without
        # altering cross-machine shard membership.
        def _local_run_weight(item):
            w = shard_weights[item[0]]
            title = item[1]
            if not has_prebuilt_stage2_ll and (title.startswith("# 156.") or title.startswith("# 181.")):
                w = max(w, 42000)
            return w

        parallel_sections.sort(
            key=lambda item: (_is_verify_section(item[2]), _local_run_weight(item), -item[0]),
            reverse=True,
        )

        if os.environ.get("SIDRA_TEST_LIST_SHARD") == "1":
            for _, title, _ in parallel_sections:
                print(f"__SHARD_SECTION__\t{title}")
            return

        print_lock = threading.Lock()
        total_pass = 0
        failures = []
        timings = []

        def _verify_tokens() -> int:
            if len(parallel_sections) <= 1 or jobs <= 1:
                return 1
            if base_env.get("SIDRA_VERIFY_JOBS"):
                return max(1, min(int(base_env["SIDRA_VERIFY_JOBS"]), jobs))
            # Reserve 2 tokens on 4-core runners, up to 5 tokens on >=8-core hosts so
            # `# 47` (1,000+ CPU-seconds of Z3 + D2 checked build) overlaps cleanly
            # without starving behind sibling sections or hitting the 600s section cap.
            return max(1, min(5, max(2, (jobs + 1) // 2)))

        def _needs_stage2_ll(title: str) -> bool:
            return title.startswith("# 156.") or title.startswith("# 181.")

        stage2_consumers = [item for item in parallel_sections if _needs_stage2_ll(item[1])]
        shared_stage2_lock = threading.Lock()
        shared_stage2_path = [prebuilt_stage2_ll]
        shared_stage2_err = [None]
        shared_stage2_attempted = [prebuilt_stage2_ll is not None]

        def _ensure_shared_stage2_ll():
            if len(stage2_consumers) < 2 or shared_stage2_path[0] is not None or shared_stage2_err[0] is not None:
                return shared_stage2_path[0], shared_stage2_err[0]
            with shared_stage2_lock:
                if shared_stage2_attempted[0]:
                    return shared_stage2_path[0], shared_stage2_err[0]
                shared_stage2_attempted[0] = True
                dst = os.path.join(work_dir, "shared_stage2.ll")
                tmp_dst = dst + ".tmp"
                sidra_bin = base_env.get("SIDRA_BIN") or os.path.join(repo_root, "build", "sidra2")
                sec_timeout = int(os.environ.get("SIDRA_SECTION_TIMEOUT") or 600)
                try:
                    res = subprocess.run(
                        [sidra_bin, "build", "-e", "-o", tmp_dst],
                        cwd=repo_root,
                        env=base_env,
                        stdin=subprocess.DEVNULL,
                        capture_output=True,
                        text=True,
                        timeout=sec_timeout,
                    )
                    if res.returncode == 0 and os.path.isfile(tmp_dst):
                        os.replace(tmp_dst, dst)
                        shared_stage2_path[0] = dst
                    else:
                        detail = (res.stderr or res.stdout or "").strip()
                        shared_stage2_err[0] = (
                            f"[run_tests_parallel] shared compiler IR emission failed (rc={res.returncode}): {detail}\n"
                        )
                except subprocess.TimeoutExpired:
                    shared_stage2_err[0] = (
                        f"[run_tests_parallel] shared compiler IR emission timed out after {sec_timeout}s\n"
                    )
                if shared_stage2_path[0] is None:
                    try:
                        if os.path.exists(tmp_dst):
                            os.unlink(tmp_dst)
                    except OSError:
                        pass
                return shared_stage2_path[0], shared_stage2_err[0]

        def _env_for_section(title, body, cost):
            sec_env = None
            if _is_verify_section(body) and len(parallel_sections) > 1:
                sec_env = base_env.copy()
                sec_env["SIDRA_VERIFY_CONCURRENT"] = "1"
                if not sec_env.get("SIDRA_VERIFY_JOBS"):
                    sec_env["SIDRA_VERIFY_JOBS"] = str(cost)
            if _needs_stage2_ll(title):
                ll_path, ll_err = _ensure_shared_stage2_ll()
                if ll_err is not None:
                    return None, ll_err
                if ll_path:
                    if sec_env is None:
                        sec_env = base_env.copy()
                    sec_env["SIDRA_STAGE2_LL"] = ll_path
                    sec_env.pop("SIDRA_REJECT_STALE_STAGE2_LL", None)
            return (sec_env if sec_env is not None else base_env), None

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
                t_prep = time.monotonic()
                sec_env, prep_err = _env_for_section(title, body, cost)
                if prep_err is not None:
                    return idx, title, 1, time.monotonic() - t_prep, 0, "", prep_err
                return run_section(idx, title, body, work_dir, sec_env)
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

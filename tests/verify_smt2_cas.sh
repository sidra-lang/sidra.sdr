#!/bin/sh
# 139d. Regression suite for raw SMT-LIB2 content-addressed verify CAS v2 & per-fn vcNextSym reset:
#   T1. Cross-binary (`bin_A` vs `bin_B` distinct SHA-256), cross-worktree, and
#       distinct solver path/inode (`z3-spy-a` vs `z3-spy-b`) reuse `unsat` proofs with 0 Z3 calls.
#   T2. Per-function `vcNextSym=0` invariance across preceding edits & `--fn` filtering,
#       plus raw SMT2 collision-freedom (`|0|` vs `0`, `x` vs `|x|`) and on-disk record validation.
#   T3. Timeout soundness: `unknown`/`timeout` never publishes stale entries; `unsat`
#       proved at 5000ms is reused at 15000ms and 2000ms with 0 Z3 calls.
#   T4. Same-wave duplicate `Sat` model preservation when `modelDecls` differ (`SIDRA_JOBS=1` & `4`).
#   T5. BV->NIA fallback binds a fresh `proofEntry` to the actual NIA solver/logic/body
#       (never inherits the BV key; fails closed when NIA `--version` fails; invalidates on Z3 version change).
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
PYTHON="${PYTHON:-python3}"

if ! command -v z3 >/dev/null 2>&1; then
    echo "SKIP [verify_smt2_cas]: z3 not found on PATH"
    exit 0
fi

REPO_ROOT="$(pwd)"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_verify_smt2_cas.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

case "$SIDRA_BIN" in
    /*) ;;
    *) SIDRA_BIN="$REPO_ROOT/$SIDRA_BIN" ;;
esac
case "$SIDRA_RUNTIME" in
    /*) ;;
    *) SIDRA_RUNTIME="$REPO_ROOT/$SIDRA_RUNTIME" ;;
esac

# Create two executable copies of sidra with guaranteed distinct SHA-256 digests.
BIN_A="$TMP_DIR/sidra_bin_a"
BIN_B="$TMP_DIR/sidra_bin_b"
cp "$SIDRA_BIN" "$BIN_A"
cp "$SIDRA_BIN" "$BIN_B"
chmod +x "$BIN_A" "$BIN_B"

if [ "$(uname -s)" = "Darwin" ] && command -v codesign >/dev/null 2>&1; then
    codesign --force --sign - --identifier com.sidra.test.bin.a "$BIN_A" 2>/dev/null || true
    codesign --force --sign - --identifier com.sidra.test.bin.b "$BIN_B" 2>/dev/null || true
else
    printf '\n# sidra-cas-cross-binary-marker-b\n' >> "$BIN_B"
fi

"$PYTHON" - "$BIN_A" "$BIN_B" "$SIDRA_BIN" "$SIDRA_RUNTIME" "$TMP_DIR" "$REPO_ROOT" << 'PYEOF'
import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import sys
from pathlib import Path

bin_a = Path(sys.argv[1])
bin_b = Path(sys.argv[2])
orig_bin = Path(sys.argv[3])
runtime_lib = Path(sys.argv[4])
tmp = Path(sys.argv[5])
repo_root = Path(sys.argv[6])


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


assert sha256_file(bin_a) != sha256_file(bin_b), "bin_a and bin_b must have distinct SHA-256 hashes"

real_z3 = shutil.which("z3")
assert real_z3, "z3 must be on PATH"


def make_z3_spy(path: Path, log_path: Path, force_unknown_below_ms: int = 0) -> Path:
    script = f"""#!/usr/bin/env python3
import os, re, subprocess, sys
args = sys.argv[1:]
if "--version" in args:
    p = subprocess.run([{real_z3!r}] + args)
    sys.exit(p.returncode)
file_args = [a for a in args if not a.startswith("-") and os.path.isfile(a)]
if file_args:
    data = "\\n".join(open(a, encoding="utf-8").read() for a in file_args)
    use_stdin = False
else:
    data = sys.stdin.read()
    use_stdin = True
n_checks = data.count("(check-sat")
with open({str(log_path)!r}, "a", encoding="utf-8") as lf:
    lf.write(f"call checks={{n_checks}}\\n")
timeout_ms = 0
for a in args:
    if a.startswith("-T:"):
        try:
            timeout_ms = int(a[3:]) * 1000
        except ValueError:
            pass
    elif a.startswith("-t:"):
        try:
            timeout_ms = int(a[3:])
        except ValueError:
            pass
m = re.search(r"\\(set-option :timeout (\\d+)\\)", data)
if m:
    timeout_ms = int(m.group(1))
if {force_unknown_below_ms} > 0 and timeout_ms > 0 and timeout_ms < {force_unknown_below_ms}:
    for _ in range(max(1, n_checks)):
        print("unknown")
    sys.exit(0)
if use_stdin:
    p = subprocess.run([{real_z3!r}] + args, input=data, text=True)
else:
    p = subprocess.run([{real_z3!r}] + args)
sys.exit(p.returncode)
"""
    path.write_text(script, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return path


def spy_checks(log_path: Path) -> int:
    if not log_path.exists():
        return 0
    total = 0
    for line in log_path.read_text(encoding="utf-8").splitlines():
        if line.startswith("call checks="):
            total += int(line.split("=", 1)[1])
    return total


def clear_log(log_path: Path) -> None:
    if log_path.exists():
        log_path.unlink()


def write_sample_project(root: Path) -> None:
    (root / "src").mkdir(parents=True, exist_ok=True)
    (root / "sidra.toml").write_text(
        '[package]\nname = "cas_demo"\nversion = "0.1.0"\n',
        encoding="utf-8",
    )
    (root / "src" / "a.sdr").write_text(
        "\n".join(
            f"pub verified def k_{i}(x: Int): Int\n"
            f"    requires x >= 0 && x <= 10000\n"
            f"    ensures r -> r == x + {i + 1}\n"
            f"= x + {i + 1}\n"
            for i in range(6)
        ),
        encoding="utf-8",
    )
    (root / "src" / "main.sdr").write_text(
        "use a.{k_0, k_1, k_2, k_3, k_4, k_5}\n\n"
        "def main(): Int = k_0(1) + k_1(1) + k_2(1) + k_3(1) + k_4(1) + k_5(1)\n",
        encoding="utf-8",
    )


def run_verify(binary: Path, cwd: Path, cache_dir: Path, extra_args: list[str], jobs: int = 1) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["SIDRA_CACHE_DIR"] = str(cache_dir)
    env["SIDRA_CACHE_STATS"] = "1"
    env["SIDRA_JOBS"] = str(jobs)
    env.pop("SIDRA_NO_CAS", None)
    return subprocess.run(
        [str(binary), "verify"] + extra_args,
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
    )


def parse_stats(stderr: str) -> tuple[int, int]:
    m = re.search(r"\[cache\] verify cached=(\d+) solved=(\d+)", stderr)
    assert m, f"missing [cache] verify stats in stderr:\n{stderr}"
    return int(m.group(1)), int(m.group(2))


# ---------------------------------------------------------------------------
# T1: Cross-binary + cross-worktree + distinct solver path/inode CAS sharing
# ---------------------------------------------------------------------------
cache_t1 = tmp / "cache_t1"
wt_a = tmp / "worktree_alpha"
wt_b = tmp / "worktree_beta"
write_sample_project(wt_a)
write_sample_project(wt_b)

log_a = tmp / "z3_a.log"
log_b = tmp / "z3_b.log"
spy_a = make_z3_spy(tmp / "z3-spy-a", log_a)
spy_b = make_z3_spy(tmp / "z3-spy-b", log_b)

# Cold run in worktree A with bin_A + spy_a
r_cold = run_verify(bin_a, wt_a, cache_t1, ["--solver", str(spy_a), "--check-wired", "."])
assert r_cold.returncode == 0, (r_cold.returncode, r_cold.stdout, r_cold.stderr)
cached_cold, solved_cold = parse_stats(r_cold.stderr)
assert cached_cold == 0 and solved_cold == 6, (cached_cold, solved_cold, r_cold.stderr)
assert spy_checks(log_a) == 6, spy_checks(log_a)
assert "cached=0, solved=6" in r_cold.stdout, r_cold.stdout

# Warm run in worktree B with bin_B (different SHA-256) + spy_b (different path/inode)
clear_log(log_b)
r_warm = run_verify(bin_b, wt_b, cache_t1, ["--solver", str(spy_b), "--check-wired", "."])
assert r_warm.returncode == 0, (r_warm.returncode, r_warm.stdout, r_warm.stderr)
cached_warm, solved_warm = parse_stats(r_warm.stderr)
assert cached_warm == 6 and solved_warm == 0, (cached_warm, solved_warm, r_warm.stderr)
assert spy_checks(log_b) == 0, f"expected 0 Z3 checks on cross-binary hit, got {spy_checks(log_b)}"
assert "cached=6, solved=0" in r_warm.stdout, r_warm.stdout

# JSON output must remain identical between cached and --no-cache runs.
r_json_hit = run_verify(bin_b, wt_b, cache_t1, ["--solver", str(spy_b), "--json", "."])
r_json_nocache = run_verify(bin_b, wt_b, cache_t1, ["--solver", str(spy_b), "--json", "--no-cache", "."])
assert r_json_hit.returncode == 0 and r_json_nocache.returncode == 0
assert json.loads(r_json_hit.stdout) == json.loads(r_json_nocache.stdout)
print("OK [verify_smt2_cas/T1_cross_binary_worktree_solver_inode_hit]")

# ---------------------------------------------------------------------------
# T2: Per-fn vcNextSym=0 invariance across edits/--fn & raw SMT2 non-collision
# ---------------------------------------------------------------------------
# Edit k_0 to introduce 5 extra local bindings; k_1..k_5 must still emit byte-identical SMT2.
a_src = (wt_b / "src" / "a.sdr").read_text(encoding="utf-8")
a_src_edited = a_src.replace(
    "pub verified def k_0(x: Int): Int\n    requires x >= 0 && x <= 10000\n    ensures r -> r == x + 1\n= x + 1\n",
    "pub verified def k_0(x: Int): Int\n    requires x >= 0 && x <= 10000\n    ensures r -> r == x + 1\n= {\n    let a1 = x;\n    let a2 = a1;\n    let a3 = a2;\n    let a4 = a3;\n    let a5 = a4;\n    a5 + 1\n}\n",
)
assert a_src_edited != a_src
(wt_b / "src" / "a.sdr").write_text(a_src_edited, encoding="utf-8")
clear_log(log_b)
r_edit = run_verify(bin_b, wt_b, cache_t1, ["--solver", str(spy_b), "--check-wired", "."])
assert r_edit.returncode == 0, (r_edit.returncode, r_edit.stdout, r_edit.stderr)
cached_edit, solved_edit = parse_stats(r_edit.stderr)
assert cached_edit == 5 and solved_edit == 1, (cached_edit, solved_edit, r_edit.stderr)
assert spy_checks(log_b) == 1, f"expected only 1 Z3 check for edited k_0, got {spy_checks(log_b)}"

# Filtered single-function run `--fn k_5` must hit the same CAS entry with 0 Z3 checks.
clear_log(log_b)
r_fn = run_verify(bin_b, wt_b, cache_t1, ["--solver", str(spy_b), "--fn", "k_5", "."])
assert r_fn.returncode == 0, (r_fn.returncode, r_fn.stdout, r_fn.stderr)
cached_fn, solved_fn = parse_stats(r_fn.stderr)
assert cached_fn == 1 and solved_fn == 0 and spy_checks(log_b) == 0, (cached_fn, solved_fn, spy_checks(log_b))

# Direct probe on verify.solver.session: raw SMT2 non-collision (`|0|` vs `0`, `x` vs `|x|`)
# and strict rejection of malformed on-disk `.proved` records (each disjoint field tested independently).
cache_probe = tmp / "cache_probe"
probe_code = """
use std.option.{Some, None}
use host_ffi.writeFileAtomicQuiet
use verify.solver.session.{solverSession, proofEntry, proofKey, hasProof, publishProof}

def main(): Void = {
    let s = solverSession("z3", None, true);
    let f_quoted_zero_unsat = "(declare-const |0| Int)\\n(assert (distinct |0| |0|))\\n";
    let f_int_zero_sat      = "(declare-const |0| Int)\\n(assert (distinct |0| 0))\\n";
    let f_quoted_x_raw      = "(declare-const x Int)\\n(assert (distinct x |x|))\\n";
    let f_plain_x_raw       = "(declare-const x Int)\\n(assert (distinct x x))\\n";

    let e1 = proofEntry(s, "z3", 5000, "QF_LIA", f_quoted_zero_unsat, true, false);
    let e2 = proofEntry(s, "z3", 5000, "QF_LIA", f_int_zero_sat, true, false);
    let e3 = proofEntry(s, "z3", 5000, "QF_LIA", f_quoted_x_raw, true, false);
    let e4 = proofEntry(s, "z3", 5000, "QF_LIA", f_plain_x_raw, true, false);

    publishProof(e1);
    publishProof(e4);

    let ok_e1 = hasProof(e1);
    let no_e2 = !hasProof(e2);
    let no_e3 = !hasProof(e3);
    let ok_e4 = hasProof(e4);

    // Check every disjoint field of on-disk record parsing independently:
    //   r1: equal-length wrong tag ("sat   ")
    //   r2: equal-length wrong key
    //   r3: equal-length wrong trailing byte ("X" instead of LF)
    //   r4: short by 1 byte (missing LF)
    //   r5: trailing non-LF extra byte
    //   r6: trailing extra LF (ends with LF, wrong length)
    //   r7: single-byte header separator mismatch ("unsatX" instead of "unsat ")
    let all_bad_rejected = match e1 {
        Some(pe) -> {
            writeFileAtomicQuiet(pe.pePath, "sat   " + pe.peKey + "\\n");
            let r1 = !hasProof(e1);
            writeFileAtomicQuiet(pe.pePath, "unsat 0000000000000000000000000000000000000000000000000000000000000000\\n");
            let r2 = !hasProof(e1);
            writeFileAtomicQuiet(pe.pePath, "unsat " + pe.peKey + "X");
            let r3 = !hasProof(e1);
            writeFileAtomicQuiet(pe.pePath, "unsat " + pe.peKey);
            let r4 = !hasProof(e1);
            writeFileAtomicQuiet(pe.pePath, "unsat " + pe.peKey + "\\nx");
            let r5 = !hasProof(e1);
            writeFileAtomicQuiet(pe.pePath, "unsat " + pe.peKey + "\\n\\n");
            let r6 = !hasProof(e1);
            writeFileAtomicQuiet(pe.pePath, "unsatX" + pe.peKey + "\\n");
            let r7 = !hasProof(e1);
            r1 && r2 && r3 && r4 && r5 && r6 && r7
        },
        None -> false,
    };

    if (ok_e1 && no_e2 && no_e3 && ok_e4 && all_bad_rejected) {
        printLn("RAW_CAS_PROBE_OK")
    } else {
        printLn("RAW_CAS_PROBE_FAIL")
    }
}
"""
probe_env = os.environ.copy()
probe_env["SIDRA_CACHE_DIR"] = str(cache_probe)
probe_env.pop("SIDRA_NO_CAS", None)
r_probe = subprocess.run(
    [str(orig_bin), "eval", "--runtime", str(runtime_lib), "-"],
    input=probe_code,
    cwd=str(repo_root),
    env=probe_env,
    capture_output=True,
    text=True,
    timeout=120,
)
assert r_probe.returncode == 0 and "RAW_CAS_PROBE_OK" in r_probe.stdout, (
    r_probe.returncode,
    r_probe.stdout,
    r_probe.stderr,
)
print("OK [verify_smt2_cas/T2_per_fn_reset_and_raw_non_collision]")

# ---------------------------------------------------------------------------
# T3: Timeout soundness (unknown never publishes; unsat reuses across timeouts)
# ---------------------------------------------------------------------------
cache_t3 = tmp / "cache_t3"
log_t3 = tmp / "z3_t3.log"
spy_t3 = make_z3_spy(tmp / "z3-spy-timeout", log_t3, force_unknown_below_ms=1000)

t3_file = tmp / "t3.sdr"
t3_file.write_text(
    "verified def double_pos(x: Int): Int\n"
    "    requires x >= 0 && x <= 1000\n"
    "    ensures r -> r == x + x\n"
    "= x * 2\n",
    encoding="utf-8",
)

# Short timeout yields `unknown` and writes 0 `.proved` files.
r_unk = run_verify(bin_a, tmp, cache_t3, ["--no-project", "--solver", str(spy_t3), "--timeout", "500", str(t3_file)])
assert r_unk.returncode != 0, (r_unk.returncode, r_unk.stdout, r_unk.stderr)
assert not list(cache_t3.rglob("*.proved")), "unknown verdict must never publish a .proved file"

# Larger timeout proves `unsat` cleanly.
clear_log(log_t3)
r_ok = run_verify(bin_a, tmp, cache_t3, ["--no-project", "--solver", str(spy_t3), "--timeout", "5000", str(t3_file)])
assert r_ok.returncode == 0, (r_ok.returncode, r_ok.stdout, r_ok.stderr)
assert spy_checks(log_t3) == 1, spy_checks(log_t3)

# Reuse across both larger (15000ms) and smaller (2000ms) timeouts with 0 Z3 calls.
for to_ms in ("15000", "2000"):
    clear_log(log_t3)
    r_hit = run_verify(bin_b, tmp, cache_t3, ["--no-project", "--solver", str(spy_t3), "--timeout", to_ms, str(t3_file)])
    assert r_hit.returncode == 0, (to_ms, r_hit.returncode, r_hit.stdout, r_hit.stderr)
    c_to, s_to = parse_stats(r_hit.stderr)
    assert c_to == 1 and s_to == 0 and spy_checks(log_t3) == 0, (to_ms, c_to, s_to, spy_checks(log_t3))
print("OK [verify_smt2_cas/T3_timeout_soundness]")

# ---------------------------------------------------------------------------
# T4: Same-wave duplicate Sat model preservation (`modelDecls` differ)
# ---------------------------------------------------------------------------
cache_t4 = tmp / "cache_t4"
t4_file = tmp / "t4_sat_dups.sdr"
t4_file.write_text(
    "verified def bad_one(x: Int): Int\n"
    "    ensures r -> r > x\n"
    "= x\n\n"
    "verified def bad_two(x: Int, extra_unused: Int): Int\n"
    "    ensures r -> r > x\n"
    "= x\n\n"
    "verified def bad_y(y: Int): Int\n"
    "    ensures r -> r > y\n"
    "= y\n",
    encoding="utf-8",
)

r_sat_ref = run_verify(
    bin_a,
    tmp,
    cache_t4,
    ["--no-project", "--no-cache", "--solver", "z3", "--json", str(t4_file)],
    jobs=1,
)
assert r_sat_ref.returncode != 0, (r_sat_ref.stdout, r_sat_ref.stderr)
ref_data = json.loads(r_sat_ref.stdout)
ref_by_fn = {ob["fn"]: ob for ob in ref_data["obligations"]}
assert "extra_unused" in ref_by_fn["bad_two"]["counterexample"], ref_by_fn["bad_two"]

for jobs in (1, 4):
    r_sat = run_verify(
        bin_a,
        tmp,
        cache_t4,
        ["--no-project", "--solver", "z3", "--json", str(t4_file)],
        jobs=jobs,
    )
    assert r_sat.returncode != 0, (jobs, r_sat.stdout, r_sat.stderr)
    data = json.loads(r_sat.stdout)
    assert data["failed"] == 3 and data["proved"] == 0, (jobs, data)
    by_fn = {ob["fn"]: ob for ob in data["obligations"]}
    assert set(by_fn.keys()) == {"bad_one", "bad_two", "bad_y"}, by_fn
    for fn_name in ("bad_one", "bad_two", "bad_y"):
        ce = by_fn[fn_name].get("counterexample")
        assert ce is not None and len(ce) > 0, f"jobs={jobs} dropped counterexample for {fn_name}: {by_fn[fn_name]}"
        assert set(ce.keys()) == set(ref_by_fn[fn_name]["counterexample"].keys()), (jobs, fn_name, ce, ref_by_fn[fn_name]["counterexample"])
    assert "x" in by_fn["bad_one"]["counterexample"], by_fn["bad_one"]
    assert "x" in by_fn["bad_two"]["counterexample"] and "extra_unused" in by_fn["bad_two"]["counterexample"], by_fn["bad_two"]
    assert "y" in by_fn["bad_y"]["counterexample"], by_fn["bad_y"]
    c_sat, _ = parse_stats(r_sat.stderr)
    assert c_sat == 0, f"sat fan-out must never count as cached unsat hit (jobs={jobs}): {r_sat.stderr}"
    assert not list(cache_t4.rglob("*.proved")), "sat queries must never publish .proved files"
print("OK [verify_smt2_cas/T4_same_wave_sat_model_preservation]")

# ---------------------------------------------------------------------------
# T5: BV->NIA fallback proofEntry attribution & solver version discipline
# ---------------------------------------------------------------------------
t5_dir = tmp / "t5_fallback"
t5_dir.mkdir(parents=True, exist_ok=True)
t5_file = t5_dir / "mul.sdr"
t5_file.write_text(
    "verified def twice(x: Int): Int\n"
    "    ensures r -> r == x + x\n"
    "= x * 2\n",
    encoding="utf-8",
)


def write_exec(p: Path, content: str) -> None:
    p.write_text(content, encoding="utf-8")
    p.chmod(p.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


# T5a: BV mock returns unknown, fallback Z3 --version fails -> 0 .proved files written, both runs solve QF_NIA.
t5a_bin = t5_dir / "bin_t5a"
t5a_bin.mkdir(parents=True, exist_ok=True)
t5a_cache = t5_dir / "cache_t5a"
t5a_trace = t5_dir / "trace_t5a.log"
write_exec(
    t5a_bin / "bitwuzla",
    f"#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then echo \"mock-BV-1\"; exit 0; fi\n"
    f"echo \"BV unknown\" >> \"{t5a_trace}\"\necho unknown\n",
)
write_exec(
    t5a_bin / "z3",
    f"#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then echo \"Z3 version requested\" >> \"{t5a_trace}\"; exit 1; fi\n"
    f"echo \"Z3 solve\" >> \"{t5a_trace}\"\nexec \"{real_z3}\" \"$@\"\n",
)
env_t5a = os.environ.copy()
env_t5a["PATH"] = f"{t5a_bin}:{os.environ.get('PATH', '')}"
env_t5a["SIDRA_CACHE_DIR"] = str(t5a_cache)
env_t5a["SIDRA_CACHE_STATS"] = "1"
env_t5a["SIDRA_JOBS"] = "1"
env_t5a.pop("SIDRA_NO_CAS", None)

for to_ms in ("2000", "9000"):
    t5a_trace.write_text("", encoding="utf-8")
    r_fb = subprocess.run(
        [str(bin_a), "verify", "--no-project", "--json", "--timeout", to_ms, str(t5_file)],
        cwd=str(t5_dir),
        env=env_t5a,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert r_fb.returncode == 0, (to_ms, r_fb.stdout, r_fb.stderr)
    fb_data = json.loads(r_fb.stdout)
    assert fb_data["obligations"][0]["logic"] == "QF_NIA", (to_ms, fb_data)
    tr = t5a_trace.read_text(encoding="utf-8")
    assert "BV unknown" in tr and "Z3 version requested" in tr and "Z3 solve" in tr, (to_ms, tr)
    assert not list(t5a_cache.rglob("*.proved")), f"fallback without Z3 version must not persist proofs: {list(t5a_cache.rglob('*.proved'))}"

# T5b: BV mock returns unknown, fallback Z3 has valid version -> persists ONLY exact NIA SHA-256 key,
# reuses on hit, and misses cleanly on Z3 version change.
t5b_bin = t5_dir / "bin_t5b"
t5b_bin.mkdir(parents=True, exist_ok=True)
t5b_cache = t5_dir / "cache_t5b"
t5b_trace = t5_dir / "trace_t5b.log"
t5b_smt_dump = t5_dir / "nia_emitted.smt2"
t5b_ver_file = t5_dir / "z3_ver.txt"
t5b_ver_file.write_text("mock-Z3-v1", encoding="utf-8")
write_exec(
    t5b_bin / "bitwuzla",
    f"#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then echo \"mock-BV-1\"; exit 0; fi\n"
    f"echo \"BV unknown\" >> \"{t5b_trace}\"\necho unknown\n",
)
write_exec(
    t5b_bin / "z3",
    f"#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then cat \"{t5b_ver_file}\"; echo; exit 0; fi\n"
    f"echo \"Z3 solve\" >> \"{t5b_trace}\"\n"
    f"for a in \"$@\"; do if [ -f \"$a\" ]; then cp \"$a\" \"{t5b_smt_dump}\"; fi; done\n"
    f"exec \"{real_z3}\" \"$@\"\n",
)
env_t5b = env_t5a.copy()
env_t5b["PATH"] = f"{t5b_bin}:{os.environ.get('PATH', '')}"
env_t5b["SIDRA_CACHE_DIR"] = str(t5b_cache)

# Cold run at 2000ms: BV unknown -> NIA solves once and persists 1 NIA .proved file.
t5b_trace.write_text("", encoding="utf-8")
r_b1 = subprocess.run(
    [str(bin_a), "verify", "--no-project", "--json", "--timeout", "2000", str(t5_file)],
    cwd=str(t5_dir),
    env=env_t5b,
    capture_output=True,
    text=True,
    timeout=120,
)
assert r_b1.returncode == 0, (r_b1.stdout, r_b1.stderr)
assert json.loads(r_b1.stdout)["obligations"][0]["logic"] == "QF_NIA"
tr_b1 = t5b_trace.read_text(encoding="utf-8")
assert "BV unknown" in tr_b1 and "Z3 solve" in tr_b1, tr_b1
proved_v1 = list(t5b_cache.rglob("*.proved"))
assert len(proved_v1) == 1, proved_v1

# Independently compute the expected v2 SHA-256 key directly from the emitted NIA SMT2 bytes.
emitted_nia = t5b_smt_dump.read_text(encoding="utf-8")
prefix_hdr = "(set-logic QF_NIA)\n"
suffix_chk = "(check-sat)\n"
assert emitted_nia.startswith(prefix_hdr) and emitted_nia.endswith(suffix_chk), emitted_nia
nia_body_lines = emitted_nia[len(prefix_hdr):-len(suffix_chk)].splitlines(keepends=True)
nia_raw_body = "".join(ln for ln in nia_body_lines if not ln.startswith("(set-option :timeout "))
expected_nia_key_v1 = hashlib.sha256(
    ("sidra-verify-v2\nz3\nmock-Z3-v1\nQF_NIA\n(check-sat)\n\n" + nia_raw_body).encode("utf-8")
).hexdigest()
assert proved_v1[0].name == f"{expected_nia_key_v1}.proved", (proved_v1[0].name, expected_nia_key_v1)
assert proved_v1[0].read_text(encoding="utf-8") == f"unsat {expected_nia_key_v1}\n"

# Warm run at 9000ms with same Z3 version: BV still unknown (not mis-cached under BV!), NIA hits CAS with 0 Z3 solve calls and reports QF_NIA.
t5b_trace.write_text("", encoding="utf-8")
r_b2 = subprocess.run(
    [str(bin_b), "verify", "--no-project", "--json", "--timeout", "9000", str(t5_file)],
    cwd=str(t5_dir),
    env=env_t5b,
    capture_output=True,
    text=True,
    timeout=120,
)
assert r_b2.returncode == 0, (r_b2.stdout, r_b2.stderr)
assert json.loads(r_b2.stdout)["obligations"][0]["logic"] == "QF_NIA"
tr_b2 = t5b_trace.read_text(encoding="utf-8")
assert "BV unknown" in tr_b2 and "Z3 solve" not in tr_b2, tr_b2

# Version change on fallback Z3 -> NIA key changes -> must re-solve and publish the exact v2 key file.
t5b_ver_file.write_text("mock-Z3-v2", encoding="utf-8")
t5b_trace.write_text("", encoding="utf-8")
r_b3 = subprocess.run(
    [str(bin_b), "verify", "--no-project", "--json", "--timeout", "9000", str(t5_file)],
    cwd=str(t5_dir),
    env=env_t5b,
    capture_output=True,
    text=True,
    timeout=120,
)
assert r_b3.returncode == 0, (r_b3.stdout, r_b3.stderr)
assert json.loads(r_b3.stdout)["obligations"][0]["logic"] == "QF_NIA"
tr_b3 = t5b_trace.read_text(encoding="utf-8")
assert "BV unknown" in tr_b3 and "Z3 solve" in tr_b3, tr_b3
proved_v2 = list(t5b_cache.rglob("*.proved"))
expected_nia_key_v2 = hashlib.sha256(
    ("sidra-verify-v2\nz3\nmock-Z3-v2\nQF_NIA\n(check-sat)\n\n" + nia_raw_body).encode("utf-8")
).hexdigest()
assert {p.name for p in proved_v2} == {f"{expected_nia_key_v1}.proved", f"{expected_nia_key_v2}.proved"}, (
    [p.name for p in proved_v2],
    expected_nia_key_v1,
    expected_nia_key_v2,
)
print("OK [verify_smt2_cas/T5_bv_to_nia_fallback_key_attribution]")
PYEOF

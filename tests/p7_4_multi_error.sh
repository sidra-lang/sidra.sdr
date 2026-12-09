#!/bin/sh
# Regression tests for P7.4 Multi-Error Recovery & Collection
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
ABS_SIDRA_BIN="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
if [ -f "$SIDRA_RUNTIME" ]; then
    SIDRA_RUNTIME="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
fi
EXE_EXT="${EXE_EXT:-}"
export SIDRA_RUNTIME

PYTHON="${PYTHON:-}"
if [ -z "$PYTHON" ]; then
    if command -v python3 >/dev/null 2>&1 && python3 --version >/dev/null 2>&1; then
        PYTHON="python3"
    else
        PYTHON="python"
    fi
fi

UNAME_S="$(uname -s)"
if [ "$UNAME_S" = "Darwin" ]; then
    export MACOSX_DEPLOYMENT_TARGET=14.0
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_p7_4_tests.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

"$PYTHON" - "$ABS_SIDRA_BIN" "$TMP_DIR" "$EXE_EXT" <<'PYEOF'
import hashlib
import json
import os
import subprocess
import sys

SIDRA_BIN = sys.argv[1]
TMP_DIR = sys.argv[2]
EXE_EXT = sys.argv[3]

HOME_DIR = os.path.join(TMP_DIR, "home")
CACHE_DIR = os.path.join(TMP_DIR, "cache")
os.makedirs(HOME_DIR, exist_ok=True)
os.makedirs(CACHE_DIR, exist_ok=True)


def base_env(extra=None):
    env = dict(os.environ)
    env["HOME"] = HOME_DIR
    env["SIDRA_HOME"] = HOME_DIR
    env["SIDRA_CACHE_DIR"] = CACHE_DIR
    env["SIDRA_NO_COLOR"] = "1"
    env.setdefault("SIDRA_JOBS", "1")
    if extra:
        env.update(extra)
    return env


def run_sidra(args, cwd=None, extra_env=None):
    return subprocess.run(
        [SIDRA_BIN] + args,
        cwd=cwd or TMP_DIR,
        env=base_env(extra_env),
        text=True,
        capture_output=True,
    )


def write_file(path, content):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(content)


def snap_sdri_files(proj_dir):
    out = {}
    for root, _, files in os.walk(proj_dir):
        for fn in sorted(files):
            if fn.endswith(".sdri") or fn == ".sdrmeta" or fn.endswith(".sdrmeta"):
                p = os.path.join(root, fn)
                with open(p, "rb") as f:
                    out[os.path.relpath(p, proj_dir)] = hashlib.sha256(f.read()).hexdigest()
    return out


# ---------------------------------------------------------------------------
# (a) Single file: 3 independent top-level syntax errors reported together
# ---------------------------------------------------------------------------
syn3_path = os.path.join(TMP_DIR, "syn3.sdr")
write_file(
    syn3_path,
    """def bad1(x: Int): Int = {
    let a = x + ;
    a
}

data Box = Box(Int

pub def okHelper(n: Int): Int = n + 1

def bad3(: Int): Int = 42

def main(): Int = okHelper(1)
""",
)

r_syn3_txt = run_sidra(["check", "--no-cache", syn3_path])
assert r_syn3_txt.returncode != 0, f"expected failure for syn3, got {r_syn3_txt.returncode}"
r_syn3_json = run_sidra(["check", "--no-cache", "--json", syn3_path])
assert r_syn3_json.returncode != 0
j_syn3 = json.loads(r_syn3_json.stdout)
assert j_syn3["ok"] is False, j_syn3
assert isinstance(j_syn3.get("errors"), list), j_syn3
assert len(j_syn3["errors"]) == 3, f"expected 3 syntax errors, got {len(j_syn3['errors'])}: {j_syn3}"
assert j_syn3["error"] == j_syn3["errors"][0], j_syn3
assert "\n\n".join(j_syn3["errors"]) == r_syn3_txt.stderr.strip(), (
    f"text vs json mismatch:\nTEXT:\n{r_syn3_txt.stderr}\nJSON:\n{j_syn3['errors']}"
)
assert any(":2:" in e for e in j_syn3["errors"]), j_syn3["errors"]
assert any(":6:" in e or ":8:" in e for e in j_syn3["errors"]), j_syn3["errors"]
assert any(":10:" in e for e in j_syn3["errors"]), j_syn3["errors"]
print("PASS [p74_a_syntax_3_errors]: 3 independent top-level syntax errors recovered")

# ---------------------------------------------------------------------------
# (b1) Single file: 3 independent type errors, zero TyError cascade
# ---------------------------------------------------------------------------
typ3_path = os.path.join(TMP_DIR, "typ3.sdr")
write_file(
    typ3_path,
    """def badExplicit(x: Int): Int = "wrong"

def callerOfExplicit(n: Int): Int = badExplicit(n) + 1

def badUnannot(x) = if (x > 0) 1 else "oops"

def callerOfUnannot(y: Int): Int = badUnannot(y)

def badThird(z: Int): Bool = z + 1

def main(): Int = 0
""",
)

r_typ3_txt = run_sidra(["check", "--no-cache", typ3_path])
assert r_typ3_txt.returncode != 0
r_typ3_json = run_sidra(["check", "--no-cache", "--json", typ3_path])
assert r_typ3_json.returncode != 0
j_typ3 = json.loads(r_typ3_json.stdout)
assert j_typ3["ok"] is False, j_typ3
assert len(j_typ3["errors"]) == 3, f"expected exactly 3 non-cascading type errors, got {len(j_typ3['errors'])}: {j_typ3['errors']}"
assert j_typ3["error"] == j_typ3["errors"][0]
assert "\n\n".join(j_typ3["errors"]) == r_typ3_txt.stderr.strip()
for e in j_typ3["errors"]:
    assert "callerOfExplicit" not in e, f"unexpected cascade in callerOfExplicit: {e}"
    assert "callerOfUnannot" not in e, f"unexpected cascade in callerOfUnannot: {e}"
print("PASS [p74_b1_single_file_type_3_errors_no_cascade]: 3 independent type errors without TyError cascade")

# ---------------------------------------------------------------------------
# (b2) Multi-module project: 3 independent type errors across modules, zero cascade
# ---------------------------------------------------------------------------
mproj = os.path.join(TMP_DIR, "multi_mod_typ")
write_file(
    os.path.join(mproj, "sidra.toml"),
    'name = "p74_multimod"\nversion = "0.1.0"\nentry = "src/main.sdr"\n',
)
write_file(
    os.path.join(mproj, "src", "alpha.sdr"),
    """pub def aExplicit(x: Int): Int = "bad_alpha"

pub def aUnannot(x) = if (x > 0) 1 else "bad_alpha_unannot"

pub def aGood(x: Int): Int = x + 1
""",
)
write_file(
    os.path.join(mproj, "src", "beta.sdr"),
    """use alpha.aExplicit
use alpha.aUnannot

pub def bCallerExplicit(x: Int): Int = aExplicit(x) + 2

pub def bCallerUnannot(x: Int): Int = aUnannot(x)

pub def bBad(flag: Bool): Int = if (flag) "str" else 1
""",
)
write_file(
    os.path.join(mproj, "src", "main.sdr"),
    """use alpha.aGood
use beta.bCallerExplicit
use beta.bCallerUnannot

def main(): Int = aGood(bCallerExplicit(1)) + bCallerUnannot(2)
""",
)

r_mproj_json = run_sidra(["check", "--no-cache", "--json"], cwd=mproj)
assert r_mproj_json.returncode != 0, f"expected failure for mproj, got 0: {r_mproj_json.stdout} {r_mproj_json.stderr}"
j_mproj = json.loads(r_mproj_json.stdout)
assert j_mproj["ok"] is False, j_mproj
assert len(j_mproj["errors"]) == 3, f"expected 3 cross-module type errors, got {len(j_mproj['errors'])}: {j_mproj['errors']}"
assert j_mproj["error"] == j_mproj["errors"][0]
for e in j_mproj["errors"]:
    assert "bCaller" not in e and "main.sdr" not in e, f"unexpected cascade error across modules: {e}"
print("PASS [p74_b2_multi_module_type_3_errors]: 3 cross-module type errors without cascade")

# ---------------------------------------------------------------------------
# (c) Determinism: SIDRA_JOBS=1 vs SIDRA_JOBS=4 identical across >=64 defs
# ---------------------------------------------------------------------------
par_path = os.path.join(TMP_DIR, "par_multi.sdr")
lines = [
    "data Color { Red, Green, Blue }",
    "",
]
for i in range(68):
    if i == 5:
        lines.append(f"def f{i}(x: Int): Int = \"err5\"")
    elif i == 10:
        lines.append(f"def f{i}(c: Color): Int = match c {{ Red -> 1 }}")
    elif i == 22:
        lines.append(f"def f{i}(x) = if (x > 0) 1 else \"err22\"")
    elif i == 41:
        lines.append(f'def f{i}(x: Int): Int = {{ let tmp: Int = "err41"; f22(x) + tmp }}')
    elif i == 55:
        lines.append(f"def f{i}(c: Color): Int = match c {{ Blue -> 3 }}")
    elif i == 64:
        lines.append(f"def f{i}(x: Int): Int = f5(x) + f22(x)")
    else:
        lines.append(f"def f{i}(x: Int): Int = x + {i}")
lines.append("def main(): Int = f64(1)")
write_file(par_path, "\n".join(lines) + "\n")

rj1 = run_sidra(["check", "--no-cache", "--json", par_path], extra_env={"SIDRA_JOBS": "1"})
rj4 = run_sidra(["check", "--no-cache", "--json", par_path], extra_env={"SIDRA_JOBS": "4"})
rj8 = run_sidra(["check", "--no-cache", "--json", par_path], extra_env={"SIDRA_JOBS": "8"})
rt1 = run_sidra(["check", "--no-cache", par_path], extra_env={"SIDRA_JOBS": "1"})
rt4 = run_sidra(["check", "--no-cache", par_path], extra_env={"SIDRA_JOBS": "4"})
rt8 = run_sidra(["check", "--no-cache", par_path], extra_env={"SIDRA_JOBS": "8"})

assert rj1.returncode != 0 and rj4.returncode != 0 and rj8.returncode != 0
assert rj1.stdout == rj4.stdout and rj1.stdout == rj8.stdout, f"JSON JOBS=1 vs JOBS=4/8 mismatch:\n{rj1.stdout}\nvs\n{rj4.stdout}\nvs\n{rj8.stdout}"
assert rt1.stderr == rt4.stderr and rt1.stderr == rt8.stderr, f"Text JOBS=1 vs JOBS=4/8 mismatch:\n{rt1.stderr}\nvs\n{rt4.stderr}\nvs\n{rt8.stderr}"

j_par = json.loads(rj1.stdout)
assert len(j_par["errors"]) >= 4, f"expected >=4 errors across Pass 6 & Pass 7, got {j_par['errors']}"
assert all("f64" not in e for e in j_par["errors"]), f"unexpected cascade in f64: {j_par['errors']}"
print(f"PASS [p74_c_parallel_determinism]: SIDRA_JOBS=1 vs SIDRA_JOBS=4 identical ({len(j_par['errors'])} errors)")

# ---------------------------------------------------------------------------
# (d) --json schema on ok:true ("errors": []) and (e) single-error parity
# ---------------------------------------------------------------------------
ok_path = os.path.join(TMP_DIR, "ok_only.sdr")
write_file(ok_path, "def main(): Int = 42\n")
r_ok_json = run_sidra(["check", "--no-cache", "--json", ok_path])
assert r_ok_json.returncode == 0, r_ok_json.stderr
j_ok = json.loads(r_ok_json.stdout)
assert j_ok["ok"] is True, j_ok
assert j_ok["errors"] == [], j_ok
assert "error" not in j_ok, j_ok

single_syn_path = os.path.join(TMP_DIR, "single_syn.sdr")
write_file(single_syn_path, "def broken(: Int): Int = 1\ndef main(): Int = 0\n")
r_ssyn_t = run_sidra(["check", "--no-cache", single_syn_path])
r_ssyn_j = run_sidra(["check", "--no-cache", "--json", single_syn_path])
assert r_ssyn_t.returncode != 0 and r_ssyn_j.returncode != 0
j_ssyn = json.loads(r_ssyn_j.stdout)
assert j_ssyn["ok"] is False
assert len(j_ssyn["errors"]) == 1, j_ssyn
assert j_ssyn["error"] == j_ssyn["errors"][0]
assert r_ssyn_t.stderr.strip() == j_ssyn["error"].strip()
assert "\n\n" not in r_ssyn_t.stderr.strip()

single_typ_path = os.path.join(TMP_DIR, "single_typ.sdr")
write_file(single_typ_path, 'def broken(x: Int): Int = "nope"\ndef main(): Int = 0\n')
r_styp_t = run_sidra(["check", "--no-cache", single_typ_path])
r_styp_j = run_sidra(["check", "--no-cache", "--json", single_typ_path])
assert r_styp_t.returncode != 0 and r_styp_j.returncode != 0
j_styp = json.loads(r_styp_j.stdout)
assert j_styp["ok"] is False
assert len(j_styp["errors"]) == 1, j_styp
assert j_styp["error"] == j_styp["errors"][0]
assert r_styp_t.stderr.strip() == j_styp["error"].strip()
assert "\n\n" not in r_styp_t.stderr.strip()
print("PASS [p74_d_e_json_schema_and_single_error]: --json errors schema & single-error byte format verified")

# ---------------------------------------------------------------------------
# (f) .sdri warm cache vs --no-cache parity & snapshot preservation
# ---------------------------------------------------------------------------
sdri_proj = os.path.join(TMP_DIR, "sdri_parity")
write_file(
    os.path.join(sdri_proj, "sidra.toml"),
    'name = "p74_sdri"\nversion = "0.1.0"\nentry = "src/main.sdr"\n',
)
base_clean = """pub def addOne(x: Int): Int = x + 1

pub def mulTwo(x: Int): Int = x * 2
"""
main_clean = """use helper.addOne
use helper.mulTwo

def main(): Int = addOne(mulTwo(3))
"""
write_file(os.path.join(sdri_proj, "src", "helper.sdr"), base_clean)
write_file(os.path.join(sdri_proj, "src", "main.sdr"), main_clean)

r_warm_init = run_sidra(["check", "--json"], cwd=sdri_proj)
assert r_warm_init.returncode == 0, r_warm_init.stderr
j_warm_init = json.loads(r_warm_init.stdout)
assert j_warm_init["ok"] is True and j_warm_init["errors"] == []
snap_before = snap_sdri_files(CACHE_DIR)
assert len(snap_before) > 0, f"expected .sdri snapshots to exist in {CACHE_DIR}"

cases = [
    (
        "single_syn",
        "pub def addOne(: Int): Int = 1\npub def mulTwo(x: Int): Int = x * 2\n",
        1,
    ),
    (
        "multi_syn_3",
        "pub def bad1(x: Int): Int = x + ;\npub def bad2(: Int): Int = 2\npub def bad3(y: Int): Int = y * ;\n",
        3,
    ),
    (
        "multi_typ_3",
        'pub def addOne(x: Int): Int = "t1"\npub def mulTwo(x) = if (x > 0) 1 else "t2"\npub def bad3(x: Int): Bool = x + 3\n',
        3,
    ),
]

for label, helper_src, exp_n in cases:
    write_file(os.path.join(sdri_proj, "src", "helper.sdr"), helper_src)
    rw_t = run_sidra(["check"], cwd=sdri_proj)
    rn_t = run_sidra(["check", "--no-cache"], cwd=sdri_proj)
    rw_j = run_sidra(["check", "--json"], cwd=sdri_proj)
    rn_j = run_sidra(["check", "--no-cache", "--json"], cwd=sdri_proj)
    assert rw_t.returncode == rn_t.returncode and rw_t.returncode != 0, label
    assert rw_j.returncode == rn_j.returncode and rw_j.returncode != 0, label
    assert rw_t.stderr == rn_t.stderr, f"{label} warm vs no-cache text mismatch:\n{rw_t.stderr}\nvs\n{rn_t.stderr}"
    assert rw_j.stdout == rn_j.stdout, f"{label} warm vs no-cache json mismatch:\n{rw_j.stdout}\nvs\n{rn_j.stdout}"
    jw = json.loads(rw_j.stdout)
    assert len(jw["errors"]) == exp_n, f"{label}: expected {exp_n} errors, got {jw['errors']}"
    assert snap_sdri_files(CACHE_DIR) == snap_before, f"{label}: .sdri snapshots mutated on failure!"

write_file(os.path.join(sdri_proj, "src", "helper.sdr"), base_clean)
r_recover = run_sidra(["check", "--json"], cwd=sdri_proj)
assert r_recover.returncode == 0, r_recover.stderr
assert json.loads(r_recover.stdout)["errors"] == []
print("PASS [p74_f_sdri_parity]: warm .sdri vs --no-cache parity & snapshot safety verified")

# ---------------------------------------------------------------------------
# (g) sidra build rejects errored programs and never enters codegen
# ---------------------------------------------------------------------------
build_out = os.path.join(TMP_DIR, f"should_not_exist{EXE_EXT}")
build_ll = os.path.join(TMP_DIR, "should_not_exist.ll")
rb_typ = run_sidra(["build", typ3_path, "-o", build_out])
assert rb_typ.returncode != 0, "sidra build must fail on errored program"
assert not os.path.exists(build_out), f"binary unexpectedly created: {build_out}"
assert not os.path.exists(build_ll), f"LL unexpectedly created: {build_ll}"
assert len(rb_typ.stderr.strip()) > 0, "expected error diagnostic from sidra build"
print("PASS [p74_g_build_gate]: sidra build exits non-zero and blocks codegen on TyError program")

# ---------------------------------------------------------------------------
# (h) Round 2 P1-1: Failing def does not pollute shared subst for later unannotated defs
# ---------------------------------------------------------------------------
fp_src = '''def bad(): Void = { let _ = later(0); "bad" }
def later(x) = if (x) 1 else 2
def main(): Int = later(true)
'''
fp_path = os.path.join(TMP_DIR, "forward_pollution.sdr")
write_file(fp_path, fp_src)
fp_large_path = os.path.join(TMP_DIR, "forward_pollution_par.sdr")
write_file(fp_large_path, fp_src + "\n".join(f"def pad{i}(x: Int): Int = x + {i}" for i in range(72)) + "\n")
for lbl, fpp in [("seq", fp_path), ("par", fp_large_path)]:
    outs = [run_sidra(["check", "--no-cache", "--json", fpp], extra_env={"SIDRA_JOBS": str(j)}) for j in (1, 4, 8)]
    assert len({(o.returncode, o.stdout) for o in outs}) == 1, f"jobs mismatch on {lbl}: {outs}"
    assert outs[0].returncode != 0
    jf = json.loads(outs[0].stdout)
    assert len(jf["errors"]) == 1, f"expected 1 non-polluting error on {lbl}, got {jf['errors']}"
    assert "later" in jf["errors"][0] and ":1:" in jf["errors"][0], jf["errors"]
print("PASS [p74_h_subst_rollback_no_pollution]: failed def rolls back shared subst cleanly")

# ---------------------------------------------------------------------------
# (i) Round 2 P1-2: Col-0 parser recovery through unclosed parens & unclosed concept/instance
# ---------------------------------------------------------------------------
su_path = os.path.join(TMP_DIR, "script_unclosed.sdr")
write_file(
    su_path,
    """let bad = (1 + ;
def broken(: Int): Int = 0
pub def brokenTwo(: Int): Int = 0
""",
)
cu_path = os.path.join(TMP_DIR, "concept_unclosed.sdr")
write_file(
    cu_path,
    """concept Broken a {
    def method(: a): Int
def broken(: Int): Int = 0
pub def brokenTwo(: Int): Int = 0
""",
)
for lbl, pth in [("script_unclosed", su_path), ("concept_unclosed", cu_path)]:
    r_su = run_sidra(["check", "--no-cache", "--json", pth])
    assert r_su.returncode != 0
    js = json.loads(r_su.stdout)
    assert len(js["errors"]) == 3, f"{lbl}: expected 3 recovered errors, got {js['errors']}"
print("PASS [p74_i_col0_unclosed_recovery]: col-0 top-level defs recover across unclosed parens & concept")

# ---------------------------------------------------------------------------
# (j) Round 2 P1-3: Multi-module loader reports sibling syntax errors deterministically
# ---------------------------------------------------------------------------
syn_mod = os.path.join(TMP_DIR, "syn_siblings")
write_file(os.path.join(syn_mod, "sidra.toml"), 'name = "syn_sib"\nversion = "0.1.0"\nentry = "src/main.sdr"\n')
write_file(os.path.join(syn_mod, "src", "alpha.sdr"), "pub def goodA(): Int = 1\n")
write_file(os.path.join(syn_mod, "src", "beta.sdr"), "pub def goodB(): Int = 2\n")
write_file(os.path.join(syn_mod, "src", "main.sdr"), "use alpha.goodA\nuse beta.goodB\ndef main(): Int = goodA() + goodB()\n")
assert run_sidra(["check", "--json"], cwd=syn_mod).returncode == 0
write_file(os.path.join(syn_mod, "src", "alpha.sdr"), "pub def goodA(: Int): Int = 0\n")
write_file(os.path.join(syn_mod, "src", "beta.sdr"), "pub def goodB(: Int): Int = 0\n")
ss_runs = []
for j in (1, 4, 8):
    rw = run_sidra(["check", "--json"], cwd=syn_mod, extra_env={"SIDRA_JOBS": str(j)})
    rc = run_sidra(["check", "--no-cache", "--json"], cwd=syn_mod, extra_env={"SIDRA_JOBS": str(j)})
    assert rw.returncode != 0 and rw.returncode == rc.returncode and rw.stdout == rc.stdout, f"jobs={j} mismatch"
    ss_runs.append(rw.stdout)
assert len(set(ss_runs)) == 1
jss = json.loads(ss_runs[0])
assert len(jss["errors"]) == 2 and "alpha.sdr" in jss["errors"][0] and "beta.sdr" in jss["errors"][1], jss["errors"]
print("PASS [p74_j_multimod_syntax_siblings]: sibling module parse errors reported deterministically")

# ---------------------------------------------------------------------------
# (k) Round 2 P1-4: Script Result->Option fallback does not retain bogus synthetic main error
# ---------------------------------------------------------------------------
st_src = '''use std.option.Some
let n = Some(1)?
printLn("ok")
def wrong(): Int = "bad"
def wrongTwo(): Bool = 1
'''
st_path = os.path.join(TMP_DIR, "script_opt_multi.sdr")
write_file(st_path, st_src)
st_par = os.path.join(TMP_DIR, "script_opt_multi_par.sdr")
write_file(st_par, st_src + "\n".join(f"def pad{i}(x: Int): Int = x + {i}" for i in range(72)) + "\n")
for lbl, pth in [("seq", st_path), ("par", st_par)]:
    outs = [run_sidra(["check", "--no-cache", "--json", pth], extra_env={"SIDRA_JOBS": str(j)}) for j in (1, 4, 8)]
    assert len({(o.returncode, o.stdout) for o in outs}) == 1
    jso = json.loads(outs[0].stdout)
    assert len(jso["errors"]) == 2, f"{lbl}: expected 2 errors without synthetic main Result noise, got {jso['errors']}"
    assert all("TryFrom" not in e and "$gs$script_ret_res" not in e for e in jso["errors"]), jso["errors"]
print("PASS [p74_k_script_option_multi]: script Option fallback keeps real errors cleanly")

# ---------------------------------------------------------------------------
# (l) Round 2 P2-6: Match tuple exhaustiveness only skips poisoned columns
# ---------------------------------------------------------------------------
pe_path = os.path.join(TMP_DIR, "poison_exhaustive.sdr")
write_file(
    pe_path,
    """data Color { Red, Blue }
def bad(x) = if (x > 0) 0 else "bad"
def missing(c: Color): Int = match (bad(0), c) { (_, Red) -> 1 }
def main(): Int = 0
""",
)
r_pe = run_sidra(["check", "--no-cache", "--json", pe_path])
assert r_pe.returncode != 0
j_pe = json.loads(r_pe.stdout)
assert len(j_pe["errors"]) == 2, j_pe["errors"]
assert any("Non-exhaustive pattern match" in e and "Blue" in e for e in j_pe["errors"]), j_pe["errors"]
print("PASS [p74_l_partial_poison_exhaustiveness]: non-poisoned tuple match columns checked")

# ---------------------------------------------------------------------------
# (m) Round 2 P2-5: diagLastError points to first error in LSP multi-error mode
# ---------------------------------------------------------------------------
lsp_helper = os.path.abspath("tests/test_lsp.py")
if os.path.isfile(lsp_helper):
    import importlib.util
    spec = importlib.util.spec_from_file_location("repo_lsp", lsp_helper)
    lsp_mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lsp_mod)
    lsp_dir = os.path.join(TMP_DIR, "lsp_first_err")
    os.makedirs(lsp_dir, exist_ok=True)
    lsp_file = os.path.join(lsp_dir, "test.sdr")
    write_file(
        lsp_file,
        'def broken(x: Int): Int = "bad"\ndef other(): Bool = 1\ndef main(): Int = 0\n'
        + "\n".join(f"def pad{i}(x: Int): Int = x + {i}" for i in range(72))
        + "\n",
    )
    from pathlib import Path
    uri = Path(lsp_file).resolve().as_uri()
    for j in (1, 4):
        prev_jobs = os.environ.get("SIDRA_JOBS")
        os.environ["SIDRA_JOBS"] = str(j)
        client = lsp_mod.LspClient(SIDRA_BIN, lsp_dir)
        try:
            client.request("initialize", {"rootUri": Path(lsp_dir).resolve().as_uri(), "capabilities": {}})
            client.notify("initialized", {})
            client.notify("textDocument/didOpen", {"textDocument": {"uri": uri, "languageId": "sidra", "version": 1, "text": Path(lsp_file).read_text(encoding="utf-8")}})
            noti = client.wait_notification("textDocument/publishDiagnostics")
            diags = noti["params"]["diagnostics"]
            assert len(diags) == 1 and diags[0]["range"]["start"]["line"] == 0, f"jobs={j}: expected first error line 0, got {diags}"
            assert '"bad"' in diags[0]["message"], diags
        finally:
            if prev_jobs is None:
                os.environ.pop("SIDRA_JOBS", None)
            else:
                os.environ["SIDRA_JOBS"] = prev_jobs
            client.proc.terminate()
            client.proc.wait(timeout=5)
    print("PASS [p74_m_lsp_first_error_record]: LSP multi-error diagnostic points to first error")

# ---------------------------------------------------------------------------
# (n) Round 3 P1: Closed concept/instance with col-0 method def does not emit extra '}' error
# ---------------------------------------------------------------------------
cc_path = os.path.join(TMP_DIR, "concept_closed_col0.sdr")
write_file(
    cc_path,
    """concept C a {
def bad(: a): Int
def good(x: a): Int
}
def main(): Int = 0
""",
)
ic_path = os.path.join(TMP_DIR, "instance_closed_col0.sdr")
write_file(
    ic_path,
    """concept C a { def good(x: a): Int }
instance C Int {
def broken(: Int): Int = 9
def good(x: Int): Int = x
}
def main(): Int = 0
""",
)
ctm_path = os.path.join(TMP_DIR, "concept_true_multi.sdr")
write_file(
    ctm_path,
    """concept C a {
def bad(: a): Int
def good(x: a): Int
}
def second(: Int): Int = 0
def main(): Int = 0
""",
)
for lbl, pth, exp_n in [("concept_closed_col0", cc_path, 1), ("instance_closed_col0", ic_path, 1), ("concept_true_multi", ctm_path, 2)]:
    r_c = run_sidra(["check", "--no-cache", "--json", pth])
    assert r_c.returncode != 0
    jc = json.loads(r_c.stdout)
    assert len(jc["errors"]) == exp_n, f"{lbl}: expected {exp_n} errors, got {jc['errors']}"
    assert all("found '}'" not in e for e in jc["errors"]), f"{lbl}: unexpected closing brace cascade: {jc['errors']}"
print("PASS [p74_n_closed_concept_instance_col0]: closed concept/instance with col-0 methods avoid brace cascade")

# ---------------------------------------------------------------------------
# (o) Round 3 P2-2: Nested tuple exhaustiveness recurses past poisoned elements
# ---------------------------------------------------------------------------
nt_path = os.path.join(TMP_DIR, "nested_poison_tuple.sdr")
write_file(
    nt_path,
    """data Color { Red, Blue }
def bad(x) = if (x > 0) 0 else "bad"
def missing(c: Color): Int = match ((bad(0), c), bad(0)) { ((_, Red), _) -> 1 }
def main(): Int = 0
""",
)
r_nt = run_sidra(["check", "--no-cache", "--json", nt_path])
assert r_nt.returncode != 0
j_nt = json.loads(r_nt.stdout)
assert len(j_nt["errors"]) == 2, j_nt["errors"]
assert any("Non-exhaustive pattern match" in e and "Blue" in e for e in j_nt["errors"]), j_nt["errors"]
print("PASS [p74_o_nested_poison_tuple_exhaustiveness]: nested tuple match checks non-poisoned elements")

# ---------------------------------------------------------------------------
# (p) Round 3 P2-1: Unmapped first error clears stale diagLastError() from later errors
# ---------------------------------------------------------------------------
if os.path.isfile(lsp_helper):
    mr_dir = os.path.join(TMP_DIR, "mixed_record_no_span")
    write_file(os.path.join(mr_dir, "sidra.toml"), 'name = "mr"\nversion = "0.1.0"\nentry = "src/main.sdr"\n')
    a_file = os.path.join(mr_dir, "src", "a.sdr")
    b_file = os.path.join(mr_dir, "src", "b.sdr")
    m_file = os.path.join(mr_dir, "src", "main.sdr")
    write_file(a_file, "pub def x(): Int = 1\n")
    write_file(b_file, "pub def y(: Int): Int = 2\n")
    write_file(m_file, "use a.x\nuse b.y\ndef main(): Int = x() + y()\n")
    from pathlib import Path
    os.chmod(a_file, 0)
    a_unreadable = False
    try:
        try:
            with open(a_file, "rb") as _probe:
                _probe.read(1)
        except OSError:
            a_unreadable = True
        if a_unreadable:
            for j in (1, 4):
                r_cli = run_sidra(["check", "--no-cache", "--json"], cwd=mr_dir, extra_env={"SIDRA_JOBS": str(j)})
                assert r_cli.returncode != 0
                j_mr = json.loads(r_cli.stdout)
                assert len(j_mr["errors"]) == 2 and "failed to open" in j_mr["errors"][0] and "b.sdr" in j_mr["errors"][1], j_mr
                prev_jobs = os.environ.get("SIDRA_JOBS")
                os.environ["SIDRA_JOBS"] = str(j)
                client = lsp_mod.LspClient(SIDRA_BIN, mr_dir)
                try:
                    client.request("initialize", {"rootUri": Path(mr_dir).resolve().as_uri(), "capabilities": {}})
                    client.notify("initialized", {})
                    client.notify("textDocument/didOpen", {"textDocument": {"uri": Path(m_file).resolve().as_uri(), "languageId": "sidra", "version": 1, "text": Path(m_file).read_text(encoding="utf-8")}})
                    noti = client.wait_notification("textDocument/publishDiagnostics")
                    diags = noti["params"]["diagnostics"]
                    assert len(diags) == 1 and diags[0]["range"]["start"]["line"] == 0 and diags[0]["range"]["start"]["character"] == 0, f"jobs={j}: stale range leaked: {diags}"
                    assert "failed to open" in diags[0]["message"], diags
                finally:
                    if prev_jobs is None:
                        os.environ.pop("SIDRA_JOBS", None)
                    else:
                        os.environ["SIDRA_JOBS"] = prev_jobs
                    client.proc.terminate()
                    client.proc.wait(timeout=5)
            print("PASS [p74_p_first_err_no_span_clears_last_diag]: unmapped first error clears stale diagLastError")
        else:
            print("PASS [p74_p_first_err_no_span_clears_last_diag]: chmod-0 unreadable probe unsupported on this platform; skipped")
    finally:
        os.chmod(a_file, 0o644)
PYEOF

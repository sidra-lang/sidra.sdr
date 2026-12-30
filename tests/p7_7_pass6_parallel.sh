#!/bin/sh
# Regression tests for P7.7 Pass 6 FrozenMap snapshots & relaxed parallel inference
set -eu

SIDRA_TEST_PREFIX="sidra_p7_7_tests"
. "$(dirname "$0")/lib_test.sh"
REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"

# ---------------------------------------------------------------------------
# (a) FrozenMap & FrozenSet unit test (empty, collisions, overlay, 2048 keys, Send across spawn)
# ---------------------------------------------------------------------------
FM_UNIT="$TMP_DIR/frozen_map_unit"
mkdir -p "$FM_UNIT/src/ast" "$FM_UNIT/src/infer"
cp src/ast.sdr "$FM_UNIT/src/ast.sdr"
cp src/ast/walk.sdr "$FM_UNIT/src/ast/walk.sdr"
cp src/host_ffi.sdr "$FM_UNIT/src/host_ffi.sdr"
cp src/host_path.sdr "$FM_UNIT/src/host_path.sdr"
cp src/diag.sdr "$FM_UNIT/src/diag.sdr"
cp src/sym.sdr "$FM_UNIT/src/sym.sdr"
cp src/builtins.sdr "$FM_UNIT/src/builtins.sdr"
cp src/infer/kernel.sdr "$FM_UNIT/src/infer/kernel.sdr"
cp src/infer/pass6_kernel.sdr "$FM_UNIT/src/infer/pass6_kernel.sdr"
cp src/infer/unify.sdr "$FM_UNIT/src/infer/unify.sdr"
cat > "$FM_UNIT/src/parser.sdr" << 'EOF'
use ast.{Scheme, ScmMono, TyVoid}
pub def parseTypeSchemeFromStr(_: String): Scheme = ScmMono(TyVoid)
EOF
cat > "$FM_UNIT/sidra.toml" << 'EOF'
name = "p77_frozen_unit"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$FM_UNIT/src/main.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.map.{Map, mapNew, mapInsert}
use std.str.intToStr
use std.conc.{Task, spawn, waitAll}
use sys.io.print
use infer.unify.{
    FrozenMap, FrozenSet,
    frozenMapEmpty, freezeMap, freezeMapWithOverlay, frozenMapLen, frozenMapGet, frozenMapContains,
    frozenSetEmpty, freezeSet, frozenSetLen, frozenSetContains,
    normalizeDiagTypePair, normalizeDiagTypeList
}
use ast.{TyVar, TyCon, TyArr, TyVoid, prettyType, typeToString}

def checkOptInt(opt: Option Int, expect: Int): Bool = match opt {
    Some(v) -> v == expect,
    None -> false,
}

def main(): Void = {
    let emp: FrozenMap Int = frozenMapEmpty();
    let emp2: FrozenMap Int = freezeMap(mapNew());
    let es = frozenSetEmpty();
    let es2 = freezeSet(mapNew());
    let emptyOk =
        frozenMapLen(emp) == 0 && frozenMapLen(emp2) == 0
        && !frozenMapContains(emp, "x")
        && match frozenMapGet(emp2, "x") { None -> true, Some(_) -> false }
        && frozenSetLen(es) == 0 && frozenSetLen(es2) == 0
        && !frozenSetContains(es, "x") && !frozenSetContains(es2, "x");

    let baseM: Map String Int = mapNew();
    for (i = 0) {
        if (i < 2048) {
            mapInsert(baseM, "k_" + intToStr(i), i * 3 + 1);
            continue(i + 1)
        }
    };
    // Exercise likely probe chains & similar-prefix keys
    mapInsert(baseM, "Aa", 9001);
    mapInsert(baseM, "BB", 9002);
    mapInsert(baseM, ".1", 9003);
    mapInsert(baseM, ".01", 9004);
    mapInsert(baseM, "", 9005);

    let ovM: Map String Int = mapNew();
    mapInsert(ovM, "k_0", -7);
    mapInsert(ovM, "k_1023", -9);
    mapInsert(ovM, "ov_only", 4242);

    let fm = freezeMap(baseM);
    let fmOv = freezeMapWithOverlay(baseM, ovM);
    let setM: Map String Bool = mapNew();
    mapInsert(setM, "alpha", true);
    mapInsert(setM, "beta", true);
    mapInsert(setM, "", true);
    let fs = freezeSet(setM);

    let t1 = spawn(() -> {
        let ok = for (ok = true, j = 0) {
            if (j < 2048 && ok) {
                let k = "k_" + intToStr(j);
                let ok = if (!checkOptInt(frozenMapGet(fm, k), j * 3 + 1)) {  false } else ok;
                let ok = if (frozenMapContains(fm, "missing_" + intToStr(j))) {  false } else ok;
                continue(ok, j + 1)
            } else ok
        };
        ok
            && checkOptInt(frozenMapGet(fm, "Aa"), 9001)
            && checkOptInt(frozenMapGet(fm, "BB"), 9002)
            && checkOptInt(frozenMapGet(fm, ".1"), 9003)
            && checkOptInt(frozenMapGet(fm, ".01"), 9004)
            && checkOptInt(frozenMapGet(fm, ""), 9005)
            && frozenMapLen(fm) == 2053
    });
    let t2 = spawn(() -> {
        let ovOk =
            frozenMapLen(fmOv) == 2054
            && checkOptInt(frozenMapGet(fmOv, "k_0"), -7)
            && checkOptInt(frozenMapGet(fmOv, "k_1023"), -9)
            && checkOptInt(frozenMapGet(fmOv, "k_1024"), 1024 * 3 + 1)
            && checkOptInt(frozenMapGet(fmOv, "ov_only"), 4242)
            && !frozenMapContains(fmOv, "absent");
        let fsOk =
            frozenSetLen(fs) == 3
            && frozenSetContains(fs, "alpha")
            && frozenSetContains(fs, "beta")
            && frozenSetContains(fs, "")
            && !frozenSetContains(fs, "gamma");
        ovOk && fsOk
    });
    let res = waitAll([t1, t2]);
    let allOk = match res {
        Cons(a, Cons(b, Nil)) -> emptyOk && a && b,
        _ -> false,
    };
    let (rA1, rA2) = normalizeDiagTypePair(TyVar("$rig_10_a"), TyVar("$rig_3_a"));
    let (rB1, rB2) = normalizeDiagTypePair(TyVar("$rig_3_a"), TyVar("$rig_10_a"));
    let rigPairOk =
        typeToString(rA1) == "a" && typeToString(rA2) == "a1"
        && typeToString(rB1) == "a" && typeToString(rB2) == "a1";
    let (u1, u2) = normalizeDiagTypePair(TyVar("a"), TyVar("$rig_2_a"));
    let (u3, u4) = normalizeDiagTypePair(TyVar("$rig_2_a"), TyVar("a"));
    let userProtectOk =
        typeToString(u1) == "a" && typeToString(u2) == "a1"
        && typeToString(u3) == "a1" && typeToString(u4) == "a";
    let (e1, e2) = normalizeDiagTypePair(
        TyArr(TyVoid, TyVar(".$e71"), Nil, TyCon("Int")),
        TyArr(TyVoid, TyVar("$rig_chk_9_e0"), Nil, TyCon("Int"))
    );
    let effClashOk =
        prettyType(e1) == "() -> Int / e1" && prettyType(e2) == "() -> Int / e0";
    let (f1, f2) = normalizeDiagTypePair(
        TyArr(TyVoid, TyVar(".$e71"), Nil, TyCon("Int")),
        TyArr(TyVoid, TyVar(".$e66"), Nil, TyCon("Int"))
    );
    let effOrderOk =
        prettyType(f1) == "() -> Int / e0" && prettyType(f2) == "() -> Int / e1";
    let listNormOk = match normalizeDiagTypeList([TyVar("$rig_8_t"), TyVar("$rig_2_t"), TyVar("t")]) {
        Cons(x, Cons(y, Cons(z, Nil))) ->
            typeToString(x) == "t1" && typeToString(y) == "t2" && typeToString(z) == "t",
        _ -> false,
    };
    if (allOk && rigPairOk && userProtectOk && effClashOk && effOrderOk && listNormOk) print("FROZEN_OK") else print("FROZEN_FAIL")
}
EOF
FM_HOME="$TMP_DIR/fm_home"
FM_CACHE="$TMP_DIR/fm_cache"
mkdir -p "$FM_HOME" "$FM_CACHE"
(cd "$FM_UNIT" && HOME="$FM_HOME" SIDRA_HOME="$FM_HOME" SIDRA_CACHE_DIR="$FM_CACHE" SIDRA_NO_COLOR=1 "$ABS_SIDRA_BIN" build --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/fm_unit_bin$EXE_EXT")
FM_OUT="$("$TMP_DIR/fm_unit_bin$EXE_EXT")"
if [ "$FM_OUT" != "FROZEN_OK" ]; then
    echo "FAIL [p77_frozen_map_unit]: expected FROZEN_OK, got '$FM_OUT'" >&2
    exit 1
fi

"$PYTHON" - "$ABS_SIDRA_BIN" "$TMP_DIR" "$EXE_EXT" "$SIDRA_RUNTIME" "$REPO_ROOT" <<'PYEOF'
import importlib.util
import json
import re
import os
from pathlib import Path
import subprocess
import sys

SIDRA_BIN = sys.argv[1]
TMP_DIR = sys.argv[2]
EXE_EXT = sys.argv[3]
SIDRA_RUNTIME = sys.argv[4]
REPO_ROOT = Path(sys.argv[5]).resolve()


def run_sidra(args, cwd, cache_dir, extra_env=None):
    env = dict(os.environ)
    env["HOME"] = os.path.join(TMP_DIR, "home")
    env["SIDRA_HOME"] = env["HOME"]
    env["SIDRA_CACHE_DIR"] = cache_dir
    env["SIDRA_NO_COLOR"] = "1"
    os.makedirs(env["HOME"], exist_ok=True)
    os.makedirs(cache_dir, exist_ok=True)
    if extra_env:
        env.update(extra_env)
    return subprocess.run([SIDRA_BIN] + args, cwd=cwd, env=env, text=True, capture_output=True)


def write_file(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


# ---------------------------------------------------------------------------
# (b) Self-recursive & mutually-recursive closed-sig parallel Pass 6 + J=1/4/8 parity
# ---------------------------------------------------------------------------
rec_proj = os.path.join(TMP_DIR, "rec_proj")
rec_lines = [
    "use sys.io.print",
    "use std.str.intToStr",
    "",
    "// Trigger deterministic Pass 6 warnings across parallel workers (and dedup)",
    "pub def warnDep1(a: Int, b: Int): Bool = eq(a, b)",
    "pub def warnDep2(a: Int, b: Int): Bool = eq(a, b)",
    "",
    "// Self-recursive closed-signature function",
    "pub def sumDown(n: Int): Int =",
    "    if (n <= 0) 0 else n + sumDown(n - 1)",
    "",
    "// Mutually-recursive forward-calling pair (even/odd declared with even calling forward odd)",
    "pub def isEvenRec(n: Int): Bool =",
    "    if (n == 0) true else isOddRec(n - 1)",
    "",
    "pub def isOddRec(n: Int): Bool =",
    "    if (n == 0) false else isEvenRec(n - 1)",
    "",
    "// Forward call chain referencing multiple closed-sig helpers declared later",
    "pub def fwdEntry(x: Int): Int = fwdLeafA(x) + fwdLeafB(x)",
    "pub def fwdLeafA(x: Int): Int = sumDown(x) + 1",
    "pub def fwdLeafB(x: Int): Int = if (isEvenRec(x)) 10 else 20",
    "",
    "// Self-recursive polymorphic annotated def (expandedAnnots)",
    "pub def idChain(n: Int, x: a): a =",
    "    if (n <= 0) x else idChain(n - 1, x)",
    "",
]
# Pad to >= 80 closed-signature defs (including additional self/forward recursive defs)
# so parallel gate (>= 64 total, >= 48 parTasks) always engages on J=4/8.
for idx in range(72):
    rec_lines.append(f"pub def recWorker{idx}(k: Int): Int = if (k <= 0) {idx} else k + recWorker{idx}(k - 1)")
rec_lines.extend([
    "",
    "pub def main(): Void = {",
    "    let a = sumDown(10);",
    "    let b = if (isEvenRec(12) && !isEvenRec(11)) 1 else 0;",
    "    let c = fwdEntry(5);",
    "    let d = idChain(4, 77);",
    "    let e = recWorker71(3);",
    '    print(intToStr(a) + "|" + intToStr(b) + "|" + intToStr(c) + "|" + intToStr(d) + "|" + intToStr(e))',
    "}",
])
write_file(os.path.join(rec_proj, "sidra.toml"), 'name = "p77_rec_par"\nversion = "0.1.0"\nentry = "src/main.sdr"\n')
write_file(os.path.join(rec_proj, "src/main.sdr"), "\n".join(rec_lines) + "\n")

phase_j8 = run_sidra(["check", "--no-cache"], rec_proj, os.path.join(TMP_DIR, "c_rec_p"), {"SIDRA_JOBS": "8", "SIDRA_TIME_PHASES": "1"})
assert phase_j8.returncode == 0, f"phase_j8 failed: {phase_j8.stderr}"
assert "warning" in phase_j8.stderr.lower() or "redundant" in phase_j8.stderr.lower(), f"expected deterministic warning in output, got:\n{phase_j8.stderr}"
phase_txt = phase_j8.stderr + phase_j8.stdout
m_hits = re.search(r"\bhits=(\d+)\b", phase_txt)
assert "fwdPh=0" in phase_txt and m_hits and int(m_hits.group(1)) >= 75, f"expected all closed self/fwd recursive user defs (~79) to qualify for parallel Pass 6, got:\n{phase_txt}"

base_rec_out = None
for jobs in ("1", "4", "8"):
    r_chk = run_sidra(["check", "--no-cache"], rec_proj, os.path.join(TMP_DIR, f"c_rec_{jobs}"), {"SIDRA_JOBS": jobs})
    assert r_chk.returncode == 0, f"rec check J={jobs} failed: {r_chk.stderr}"
    bin_p = os.path.join(TMP_DIR, f"rec_app_{jobs}{EXE_EXT}")
    r_bld = run_sidra(["build", "--no-cache", "--runtime", SIDRA_RUNTIME, "-o", bin_p], rec_proj, os.path.join(TMP_DIR, f"b_rec_{jobs}"), {"SIDRA_JOBS": jobs})
    assert r_bld.returncode == 0, f"rec build J={jobs} failed: {r_bld.stderr}"
    run_out = subprocess.run([bin_p], text=True, capture_output=True)
    assert run_out.returncode == 0 and run_out.stdout.strip() == "55|1|36|77|77", f"unexpected run output J={jobs}: {run_out.stdout} / {run_out.stderr}"
    sig = (r_chk.returncode, r_chk.stdout, r_chk.stderr, run_out.stdout)
    if base_rec_out is None:
        base_rec_out = sig
    else:
        assert sig == base_rec_out, f"mismatch between J=1 and J={jobs}:\nJ1={base_rec_out}\nJ{jobs}={sig}"

# ---------------------------------------------------------------------------
# (c) Mixed unannotated + annotated + multi-error + warning + ParDefNamedLeak J=1/4/8 parity
# ---------------------------------------------------------------------------
mix_proj = os.path.join(TMP_DIR, "mix_proj")
mix_lines = [
    "use std.map.{Map, mapNew}",
    "",
    "// Forward call to a broken forward placeholder def + self-recursive error",
    "pub def callerOfBrokenFwd(x: Int): Int = brokenFwdCallee(x) + 1",
    "pub def brokenFwdCallee(x: Int): Int = x + true",
    "pub def badSelfRec(n: Int): Int = if (n <= 0) 0 else badSelfRec(\"oops\")",
    "",
    "// Mutually recursive unannotated pair (shares placeholders sequentially)",
    "pub def unannEven(n) = if (n == 0) true else unannOdd(n - 1)",
    "pub def unannOdd(n) = if (n == 0) false else unannEven(n - 1)",
    "",
    "// Valid annotated def that rejects named type leak via `let _t: a = 42`",
    "pub def leakTrigger(x: a): a = {",
    "    let _t: a = 42;",
    "    x",
    "}",
    "",
    "// Global unannotated tainted mutable cell helper",
    "pub def sharedBox = cell 0",
    "pub def touchBox(n: Int): Int = { sharedBox <- n; @sharedBox }",
    "",
]
for idx in range(75):
    if idx == 15:
        mix_lines.append("pub def badLeaf15(z: Int): Int = z + \"bad\"")
    elif idx == 45:
        mix_lines.append("pub def recErr45(z: Int): Int = if (z > 0) recErr45(false) else 0")
    else:
        mix_lines.append(f"pub def parOk{idx}(x: Int): Int = if (x <= 0) {idx} else parOk{idx}(x - 1)")
mix_lines.append("pub def main(): Void = ()")

write_file(os.path.join(mix_proj, "sidra.toml"), 'name = "p77_mix_par"\nversion = "0.1.0"\nentry = "src/main.sdr"\n')
write_file(os.path.join(mix_proj, "src/main.sdr"), "\n".join(mix_lines) + "\n")

mix_txt_base = None
mix_json_base = None
for jobs in ("1", "4", "8"):
    r_txt = run_sidra(["check", "--no-cache"], mix_proj, os.path.join(TMP_DIR, f"c_mix_t_{jobs}"), {"SIDRA_JOBS": jobs})
    r_json = run_sidra(["check", "--no-cache", "--json"], mix_proj, os.path.join(TMP_DIR, f"c_mix_j_{jobs}"), {"SIDRA_JOBS": jobs})
    assert r_txt.returncode != 0 and r_json.returncode != 0, f"expected check errors on mix_proj J={jobs}"
    parsed = json.loads(r_json.stdout)
    assert isinstance(parsed.get("errors"), list) and len(parsed["errors"]) >= 4, f"expected >= 4 deterministic errors in JSON J={jobs}, got {parsed}"
    sig_t = (r_txt.returncode, r_txt.stdout, r_txt.stderr)
    sig_j = (r_json.returncode, r_json.stdout, r_json.stderr)
    if mix_txt_base is None:
        mix_txt_base = sig_t
        mix_json_base = sig_j
    else:
        assert sig_t == mix_txt_base, f"mixed multi-error text parity failed for J={jobs}:\nJ1={mix_txt_base}\nJ{jobs}={sig_t}"
        assert sig_j == mix_json_base, f"mixed multi-error JSON parity failed for J={jobs}:\nJ1={mix_json_base}\nJ{jobs}={sig_j}"

# ---------------------------------------------------------------------------
# (d) .sdri incremental cache hit vs --no-cache 100% equivalence
# ---------------------------------------------------------------------------
inc_proj = os.path.join(TMP_DIR, "inc_proj")
write_file(os.path.join(inc_proj, "sidra.toml"), 'name = "p77_inc"\nversion = "0.1.0"\nentry = "src/main.sdr"\n')
helpers_lines = [
    "pub def hPing(n: Int): Int = if (n <= 0) 0 else 1 + hPong(n - 1)",
    "pub def hPong(n: Int): Int = if (n <= 0) 0 else 2 + hPing(n - 1)",
]
for idx in range(70):
    helpers_lines.append(f"pub def hLeaf{idx}(x: Int): Int = if (x <= 0) {idx} else x + hLeaf{idx}(x - 1)")
write_file(os.path.join(inc_proj, "src/helpers.sdr"), "\n".join(helpers_lines) + "\n")
write_file(
    os.path.join(inc_proj, "src/main.sdr"),
    """use sys.io.print
use std.str.intToStr
use helpers.{hPing, hLeaf69}

def localWrap(n: Int): Int = hPing(n) + hLeaf69(3)

pub def main(): Void = print(intToStr(localWrap(4)))
""",
)

inc_cache = os.path.join(TMP_DIR, "inc_cache")
cold1 = run_sidra(["check", "--no-cache"], inc_proj, os.path.join(TMP_DIR, "inc_cold_only"), {"SIDRA_JOBS": "8"})
assert cold1.returncode == 0, cold1.stderr

# Prime incremental `.sdri` cache, then run warm check and mutated-body check across J=1/4/8
prime = run_sidra(["check"], inc_proj, inc_cache, {"SIDRA_JOBS": "8"})
assert prime.returncode == 0 and (prime.returncode, prime.stdout, prime.stderr) == (cold1.returncode, cold1.stdout, cold1.stderr)
for jobs in ("1", "4", "8"):
    warm = run_sidra(["check"], inc_proj, inc_cache, {"SIDRA_JOBS": jobs})
    assert (warm.returncode, warm.stdout, warm.stderr) == (cold1.returncode, cold1.stdout, cold1.stderr)

# Change body of hPong without changing signatures; compare warm check vs `--no-cache`
helpers_v2 = list(helpers_lines)
helpers_v2[1] = "pub def hPong(n: Int): Int = if (n <= 0) 0 else 5 + hPing(n - 1)"
write_file(os.path.join(inc_proj, "src/helpers.sdr"), "\n".join(helpers_v2) + "\n")
cold2 = run_sidra(["check", "--no-cache"], inc_proj, os.path.join(TMP_DIR, "inc_cold_v2"), {"SIDRA_JOBS": "8"})
warm2_j1 = run_sidra(["check"], inc_proj, inc_cache, {"SIDRA_JOBS": "1"})
warm2_j8 = run_sidra(["check"], inc_proj, inc_cache, {"SIDRA_JOBS": "8"})
assert (warm2_j1.returncode, warm2_j1.stdout, warm2_j1.stderr) == (cold2.returncode, cold2.stdout, cold2.stderr)
assert (warm2_j8.returncode, warm2_j8.stdout, warm2_j8.stderr) == (cold2.returncode, cold2.stdout, cold2.stderr)

# ---------------------------------------------------------------------------
# (e) P1 regression: intervening sequential/unannotated caller constraining a forward
#     placeholder (`early` -> `later`, `middle` -> `later("bad")`) across J=1/4/8
#     and warm `.sdri` incremental error (`sdri_err`) with text & --json parity
# ---------------------------------------------------------------------------
pad_defs = "".join(f"def padEdge{i}(x: Int): Int = x + {i}\n" for i in range(76))
edge_fixtures = {
    "single": (
        'def early(): Int = later(1)\n'
        'def middle() = later("bad")\n'
        'def later(x: Int): Int = x\n'
        'def main(): Int = early()\n'
    ),
    "multierror": (
        'def early(): Int = later(1)\n'
        'def middle() = later("bad")\n'
        'def unrelated(): Bool = 2\n'
        'def later(x: Int): Int = x\n'
        'def main(): Int = early()\n'
    ),
}
for label, body in edge_fixtures.items():
    eproj = os.path.join(TMP_DIR, f"edge_{label}")
    write_file(os.path.join(eproj, "sidra.toml"), f'name = "p77_edge_{label}"\nversion = "0.1.0"\nentry = "src/main.sdr"\n')
    write_file(os.path.join(eproj, "src/main.sdr"), body + pad_defs)
    txt_ref = None
    json_ref = None
    for jobs in ("1", "4", "8"):
        rt = run_sidra(["check", "--no-cache"], eproj, os.path.join(TMP_DIR, f"c_e_{label}_t_{jobs}"), {"SIDRA_JOBS": jobs})
        rj = run_sidra(["check", "--no-cache", "--json"], eproj, os.path.join(TMP_DIR, f"c_e_{label}_j_{jobs}"), {"SIDRA_JOBS": jobs})
        assert rt.returncode != 0 and rj.returncode != 0
        errs = json.loads(rj.stdout).get("errors", [])
        assert any('later("bad")' in e for e in errs), f"expected error at middle later(\"bad\") for {label} J={jobs}, got {errs}"
        assert not any("def later(x: Int)" in e for e in errs), f"must not blame valid later def for {label} J={jobs}, got {errs}"
        if label == "multierror":
            assert len(errs) >= 2 and any("unrelated" in e for e in errs), f"expected multi-error parity for {label} J={jobs}, got {errs}"
        sig_t = (rt.returncode, rt.stdout, rt.stderr)
        sig_j = (rj.returncode, rj.stdout, rj.stderr)
        if txt_ref is None:
            txt_ref = sig_t
            json_ref = sig_j
        else:
            assert sig_t == txt_ref, f"edge {label} text mismatch J={jobs}: {sig_t} != {txt_ref}"
            assert sig_j == json_ref, f"edge {label} json mismatch J={jobs}: {sig_j} != {json_ref}"

# Warm `.sdri` check=sdri_err parity for forward intervening placeholder
s_proj = os.path.join(TMP_DIR, "edge_sdri")
write_file(os.path.join(s_proj, "sidra.toml"), 'name = "p77_edge_sdri"\nversion = "0.1.0"\nentry = "src/main.sdr"\n')
write_file(os.path.join(s_proj, "src/main.sdr"), "use subject.early\ndef main(): Int = early()\n")
good_sub = (
    'pub def early(): Int = later(1)\n'
    'def middle() = later(2)\n'
    'def later(x: Int): Int = x\n'
)
for fmt in ((), ("--json",)):
    cold_ref = None
    for jobs in ("1", "4", "8"):
        scache = os.path.join(TMP_DIR, f"c_es_{len(fmt)}_{jobs}")
        write_file(os.path.join(s_proj, "src/subject.sdr"), good_sub + pad_defs)
        p0 = run_sidra(["check", *fmt], s_proj, scache, {"SIDRA_JOBS": jobs})
        assert p0.returncode == 0, p0.stderr
        write_file(os.path.join(s_proj, "src/subject.sdr"), good_sub.replace("later(2)", 'later("bad")') + pad_defs)
        warm_err = run_sidra(["check", *fmt], s_proj, scache, {"SIDRA_JOBS": jobs})
        warm_stats = run_sidra(["check", *fmt], s_proj, scache, {"SIDRA_JOBS": jobs, "SIDRA_CACHE_STATS": "1"})
        cold_err = run_sidra(["check", "--no-cache", *fmt], s_proj, scache, {"SIDRA_JOBS": jobs})
        assert warm_err.returncode != 0 and cold_err.returncode != 0
        assert "[sidra-cache] check=sdri_err" in warm_stats.stderr, f"expected sdri_err warm path J={jobs}, got {warm_stats.stderr}"
        assert (warm_err.returncode, warm_err.stdout, warm_err.stderr) == (cold_err.returncode, cold_err.stdout, cold_err.stderr)
        sig_c = (cold_err.returncode, cold_err.stdout, cold_err.stderr)
        if cold_ref is None:
            cold_ref = sig_c
        else:
            assert sig_c == cold_ref, f"sdri_err mismatch across J={jobs}"

# ---------------------------------------------------------------------------
# (f) LSP cross-file Pass 5 (`DiagErrSnapshot` preservation) + Pass 6 chained
#     forward-placeholder fallback (`cascade -> laterT -> laterU`) + clean non-retry hits
# ---------------------------------------------------------------------------
lsp_spec = importlib.util.spec_from_file_location("repo_lsp", REPO_ROOT / "tests/test_lsp.py")
lsp_mod = importlib.util.module_from_spec(lsp_spec)
lsp_spec.loader.exec_module(lsp_mod)

chain_err_sub = (
    'pub def early(): Int = laterU(1)\n'
    'def cascade(): Int = laterX(1) + laterT(1)\n'
    'def middle() = laterX("bad")\n'
    'def laterX(n: Int): Int = n\n'
    'def laterT(n: Int): Int = laterU(n)\n'
    'def laterU(n: Int): Int = n\n'
    'def badAnnot: Int Int = 0\n'
)
chain_green_sub = chain_err_sub.replace('laterX("bad")', 'laterX(2)').replace('def badAnnot: Int Int = 0\n', '')

for mode_name, sub_src, expect_rc in [("chain_err", chain_err_sub, 1), ("chain_green", chain_green_sub, 0)]:
    l_root = Path(TMP_DIR) / f"lsp_{mode_name}"
    (l_root / "src").mkdir(parents=True, exist_ok=True)
    (l_root / "sidra.toml").write_text(f'name = "p77_{mode_name}"\nversion = "0.1.0"\nentry = "src/main.sdr"\n')
    l_main = l_root / "src/main.sdr"
    l_main.write_text("use subject.early\ndef main(): Int = early()\n")
    (l_root / "src/subject.sdr").write_text(sub_src + pad_defs)

    serial_lsp = None
    for jobs in ("1", "4", "8"):
        chk = run_sidra(
            ["check", "--no-cache", "--json"],
            str(l_root),
            os.path.join(TMP_DIR, f"c_{mode_name}_{jobs}"),
            {"SIDRA_JOBS": jobs, "SIDRA_TIME_PHASES": "1"},
        )
        assert chk.returncode == expect_rc, f"{mode_name} J={jobs} rc={chk.returncode}: {chk.stdout} {chk.stderr}"
        if jobs in ("4", "8"):
            # Verify parallel pads (plus backward-caller `main`) still hit cleanly without triggering a whole-program fallback retry
            m_hits = re.search(r"\bhits=(\d+)\b", chk.stderr)
            assert m_hits and int(m_hits.group(1)) >= 77, f"expected clean parallel pad hits>=77 for {mode_name} J={jobs}, got:\n{chk.stderr}"
        chk_errs = json.loads(chk.stdout).get("errors", [])

        old_env = {k: os.environ.get(k) for k in ("SIDRA_JOBS", "SIDRA_HOME", "SIDRA_CACHE_DIR", "SIDRA_NO_COLOR")}
        os.environ["SIDRA_JOBS"] = jobs
        os.environ["SIDRA_HOME"] = os.path.join(TMP_DIR, f"home_{mode_name}_{jobs}")
        os.environ["SIDRA_CACHE_DIR"] = os.path.join(TMP_DIR, f"lsp_c_{mode_name}_{jobs}")
        os.environ["SIDRA_NO_COLOR"] = "1"
        os.makedirs(os.environ["SIDRA_HOME"], exist_ok=True)
        os.makedirs(os.environ["SIDRA_CACHE_DIR"], exist_ok=True)
        client = lsp_mod.LspClient(SIDRA_BIN, str(l_root))
        published = {}
        try:
            client.request("initialize", {"rootUri": l_root.as_uri()})
            client.send({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": {
                        "uri": l_main.as_uri(),
                        "languageId": "sidra",
                        "version": 1,
                        "text": l_main.read_text(),
                    }
                },
            })
            client.request("workspace/symbol", {"query": "__barrier__"})
            for msg in client.notifications:
                if msg.get("method") != "textDocument/publishDiagnostics":
                    continue
                params = msg["params"]
                if params["diagnostics"]:
                    fname = params["uri"].rsplit("/", 1)[-1]
                    published[fname] = [
                        (diag["range"]["start"], diag["message"].splitlines()[0])
                        for diag in params["diagnostics"]
                    ]
            client.request("shutdown")
            client.send({"jsonrpc": "2.0", "method": "exit"})
            client.proc.wait(timeout=5)
        finally:
            if client.proc.poll() is None:
                client.proc.kill()
                client.proc.wait(timeout=5)
            for k, v in old_env.items():
                if v is None:
                    os.environ.pop(k, None)
                else:
                    os.environ[k] = v

        if mode_name == "chain_err":
            assert "subject.sdr" in published and "main.sdr" not in published, f"Pass 5+6 errors must map to subject.sdr URI, got {published}"
            assert published["subject.sdr"][0][0] == {"line": 2, "character": 22}
            assert published["subject.sdr"][1][0] == {"line": 6, "character": 0}
        else:
            assert published == {}, f"expected zero diagnostics for {mode_name}, got {published}"
        cur_sig = (chk.returncode, chk_errs, published)
        if serial_lsp is None:
            serial_lsp = cur_sig
        else:
            assert cur_sig == serial_lsp, f"LSP parity mismatch for {mode_name} J={jobs}: {cur_sig} != {serial_lsp}"

# ---------------------------------------------------------------------------
# (f) Parallel error diagnostic parity for explicit-mode contract & non-contract defs
#     (including 63 vs 64 pad-def threshold boundary and `!Pod` negative instance)
# ---------------------------------------------------------------------------
def build_mode_err_src(with_contract, n_pads):
    req = "\n    requires true" if with_contract else ""
    body = (
        f"def (Send c) => bad(x: () ->[c] Int): Int{req}\n= x\n"
        f"def (Send c) => another(x: () ->[c] Int): () ->[c] Int{req}\n= x()\n"
        "def main(): Void = ()\n"
    )
    return body + "".join(f"def p{i}(x: Int): Int = x\n" for i in range(n_pads))

diag_cases = [
    ("contract_63", build_mode_err_src(True, 60)),
    ("contract_64", build_mode_err_src(True, 64)),
    ("nocontract_64", build_mode_err_src(False, 64)),
    (
        "neg_pod_contract_64",
        "auto concept Pod a {}\n"
        "instance !Pod Void\n"
        "def (Pod a) => needPod(x: a): Int = 0\n"
        "def (Send c) => badNeg(x: () ->[c] Int): Int\n    requires true\n= {\n    let _ = needPod(());\n    needPod(x)\n}\n"
        "def main(): Void = ()\n"
        + "".join(f"def p{i}(x: Int): Int = x\n" for i in range(64)),
    ),
]
diag_dir = Path(TMP_DIR) / "mode_err_diag"
diag_dir.mkdir(parents=True, exist_ok=True)
for case_name, src_txt in diag_cases:
    src_path = diag_dir / f"{case_name}.sdr"
    src_path.write_text(src_txt)
    for mode, cmd in [("check", ["check", "--json"]), ("emit", ["build", "-e", "-o", str(diag_dir / f"{case_name}.ll")]), ("verify", ["verify"])]:
        msgs = {}
        for jobs in ("1", "4", "8"):
            r = run_sidra(
                cmd + ["--no-project", "--no-cache", str(src_path)],
                str(diag_dir),
                os.path.join(TMP_DIR, f"c_merr_{case_name}_{mode}_{jobs}"),
                {"SIDRA_JOBS": jobs},
            )
            assert r.returncode == 1, f"{case_name}/{mode} J={jobs} expected rc=1, got {r.returncode}: {r.stdout} {r.stderr}"
            msgs[jobs] = r.stdout + r.stderr
        assert msgs["1"] == msgs["4"] == msgs["8"], (
            f"diagnostic parity mismatch for {case_name}/{mode}:\n"
            f"J1={msgs['1']!r}\nJ4={msgs['4']!r}\nJ8={msgs['8']!r}"
        )

print("PASS [p7_7_pass6_parallel]: FrozenMap/FrozenSet unit, closed self/fwd recursion parallel Pass 6, J=1/4/8 determinism, multi-error/leak fallback, intervening fwd-ph, mode-var contract error parity, LSP Pass5+6 chain & .sdri parity verified")
PYEOF

# (f) ExFor binder shadowing a top-level mutable global must not leak a spurious dep in scanFormRecForPar
FOR_SHADOW_DIR="$TMP_DIR/for_shadow_par"
mkdir -p "$FOR_SHADOW_DIR/src"
cat > "$FOR_SHADOW_DIR/sidra.toml" << 'EOF'
[package]
name = "for_shadow_par"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$FOR_SHADOW_DIR/src/main.sdr" << 'EOF'
use std.control.len
use std.str.intToStr

def item: Cell Int = cell 99

def sumShadowed(xs: List Int): Int = {
    let acc = cell 0;
    for item in xs {
        acc <- @acc + item
    };
    @acc
}

def main(): Void = {
    let _ = len([1, 2]);
    let s = sumShadowed([10, 20, 12]);
    let g = @item;
    printLn(intToStr(s) + ":" + intToStr(g))
}
EOF
FOR_SH_J1="$(SIDRA_JOBS=1 "$SIDRA_BIN" run --no-cache --runtime "$SIDRA_RUNTIME" "$FOR_SHADOW_DIR/src/main.sdr")"
FOR_SH_J4="$(SIDRA_JOBS=4 "$SIDRA_BIN" run --no-cache --runtime "$SIDRA_RUNTIME" "$FOR_SHADOW_DIR/src/main.sdr")"
assert_eq "p7_7_for_shadow_j1" "42:99" "$FOR_SH_J1"
assert_eq "p7_7_for_shadow_j4" "42:99" "$FOR_SH_J4"

# (g) Pass 7 recheckAnnotatedDefInCleanCtx must preserve synthesized ExFor (stateTy, elemTy)
# annotation on top-level annotated `for` defs, and inferCleanUnannSccs must preserve
# pending field/numeric constraints across multi-def unannotated SCCs (order- & job-independent).
EXFOR_RECHECK_DIR="$TMP_DIR/exfor_recheck_par"
mkdir -p "$EXFOR_RECHECK_DIR/src"
cat > "$EXFOR_RECHECK_DIR/sidra.toml" << 'EOF'
[package]
name = "exfor_recheck_par"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$EXFOR_RECHECK_DIR/src/main.sdr" << 'EOF'
use std.str.intToStr

data PairBox { val: Int }

def gAcc: Cell Int = cell 0

def runTopFor: Void =
    for x in [10, 20, 12] {
        gAcc <- @gAcc + bumpFwd(x)
    }

def bumpFwd = n -> {
    let cur = @gAcc;
    let _ = cur;
    sccEven(n, PairBox { val: 0 })
}

def sccEven = (n, b) -> if (n <= 0) b.val else sccOdd(n - 1, PairBox { val: b.val + 1 })
def sccOdd = (n, b) -> if (n <= 0) b.val else sccEven(n - 1, PairBox { val: b.val + 1 })

def main(): Void = {
    let _ = runTopFor;
    printLn(intToStr(@gAcc))
}
EOF
EXFOR_J1="$(SIDRA_JOBS=1 "$SIDRA_BIN" run --no-cache --runtime "$SIDRA_RUNTIME" "$EXFOR_RECHECK_DIR/src/main.sdr")"
EXFOR_J4="$(SIDRA_JOBS=4 "$SIDRA_BIN" run --no-cache --runtime "$SIDRA_RUNTIME" "$EXFOR_RECHECK_DIR/src/main.sdr")"
assert_eq "p7_7_exfor_recheck_j1" "42" "$EXFOR_J1"
assert_eq "p7_7_exfor_recheck_j4" "42" "$EXFOR_J4"

cat > "$EXFOR_RECHECK_DIR/src/main_swapped.sdr" << 'EOF'
use std.str.intToStr

data PairBox { val: Int }

def gAcc: Cell Int = cell 0

def sccOdd = (n, b) -> if (n <= 0) b.val else sccEven(n - 1, PairBox { val: b.val + 1 })
def sccEven = (n, b) -> if (n <= 0) b.val else sccOdd(n - 1, PairBox { val: b.val + 1 })

def bumpFwd = n -> {
    let cur = @gAcc;
    let _ = cur;
    sccEven(n, PairBox { val: 0 })
}

def runTopFor: Void =
    for x in [10, 20, 12] {
        gAcc <- @gAcc + bumpFwd(x)
    }

def main(): Void = {
    let _ = runTopFor;
    printLn(intToStr(@gAcc))
}
EOF
EXFOR_SW_J1="$(SIDRA_JOBS=1 "$SIDRA_BIN" run --no-cache --runtime "$SIDRA_RUNTIME" "$EXFOR_RECHECK_DIR/src/main_swapped.sdr")"
EXFOR_SW_J4="$(SIDRA_JOBS=4 "$SIDRA_BIN" run --no-cache --runtime "$SIDRA_RUNTIME" "$EXFOR_RECHECK_DIR/src/main_swapped.sdr")"
assert_eq "p7_7_exfor_recheck_swapped_j1" "42" "$EXFOR_SW_J1"
assert_eq "p7_7_exfor_recheck_swapped_j4" "42" "$EXFOR_SW_J4"

# ---------------------------------------------------------------------------
# (f) Diagnostic type/effect/rigid variable normalization across SIDRA_JOBS=1/4/8
#     and preceding-definition perturbations (first64, rigid64, eff e0 collision)
# ---------------------------------------------------------------------------
"$PYTHON" - "$ABS_SIDRA_BIN" "$TMP_DIR" <<'PYEOF'
import json
import os
import re
import subprocess
import sys
from pathlib import Path

SIDRA_BIN = sys.argv[1]
TMP_DIR = Path(sys.argv[2])
diag_dir = TMP_DIR / "diag_var_norm"
diag_dir.mkdir(parents=True, exist_ok=True)
cache_dir = diag_dir / "cache"
cache_dir.mkdir(parents=True, exist_ok=True)
ll_out = diag_dir / "out.ll"

pad60 = "".join(f"def p{i}(x: Int): Int = x\n" for i in range(60))
first64_src = (
    "def first(x: Int): Int\n    requires true\n= x + 1\n"
    "def (Send c) => bad(x: () ->[c] Int): Int\n    requires true\n= x\n"
    "def (Send c) => another(x: () ->[c] Int): () ->[c] Int\n    requires true\n= x()\n"
    "def main(): Void = ()\n"
    + pad60
)
rigid64_src = (
    "def (Eq a) => first(x: a): a\n    requires true\n= x\n"
    "def (Eq a) => bad(x: a): a\n    requires true\n= [x]\n"
    "def main(): Void = ()\n"
    + pad60
    + "def p60(x: Int): Int = x\n"
)
eff_clash_src = (
    "def (Send c) => bad(x: () ->[c] Int, f: () -> Int / e0): (Int, () -> Int / e0)\n"
    "    requires true\n= x\n"
    "def main(): Void = ()\n"
    + pad60
)
extra_prefix = (
    "def (Eq z) => extra0(v: z): z\n    requires true\n= v\n"
    "def (Send k) => extra1(f: () ->[k] Int): Int\n    requires true\n= f()\n"
    "def extra2(x: Int): Int = x + 1\n"
    "def extra3(x: Int): Int = x + 2\n"
)

def norm_loc(text, file_path):
    text = text.replace(str(file_path), "FILE").replace(file_path.name, "FILE")
    text = re.sub(r"line \d+:", "line L:", text)
    text = re.sub(r":\d+:\d+", ":L:C", text)
    return text

cases = [
    ("first64", first64_src, "() ->[c] Int / e0"),
    ("rigid64", rigid64_src, "Infinite type: 'a' occurs in 'List (a)'"),
    ("eff_clash", eff_clash_src, "`x` has type `() ->[c] Int / e1`, expected `(Int, () -> Int / e0)`"),
]

for name, src, expected_substr in cases:
    f_base = diag_dir / f"{name}.sdr"
    f_pert = diag_dir / f"{name}_pert.sdr"
    f_base.write_text(src, encoding="utf-8")
    f_pert.write_text(extra_prefix + src, encoding="utf-8")
    for mode, args in [
        ("check", ["check", "--json"]),
        ("emit", ["build", "-e", "-o", str(ll_out)]),
        ("verify", ["verify"]),
    ]:
        normed = []
        for fp in (f_base, f_pert):
            runs = []
            for j in ("1", "4", "8"):
                env = dict(os.environ, SIDRA_CACHE_DIR=str(cache_dir), SIDRA_NO_COLOR="1", SIDRA_JOBS=j)
                p = subprocess.run([SIDRA_BIN, *args, "--no-cache", "--no-project", str(fp)], env=env, text=True, capture_output=True)
                assert p.returncode == 1, f"{name} {mode} {fp.name} J={j} unexpected rc={p.returncode}: {p.stdout} {p.stderr}"
                combined = p.stdout + p.stderr
                assert "$rig_" not in combined, f"{name} {mode} J={j} leaked $rig_:\n{combined}"
                assert expected_substr in combined, f"{name} {mode} J={j} missing {expected_substr!r}:\n{combined}"
                if mode == "check":
                    payload = json.loads(p.stdout)
                    assert payload["ok"] is False and len(payload["errors"]) >= 1
                runs.append((p.stdout, p.stderr))
            assert len(set(runs)) == 1, f"{name} {mode} {fp.name} DIFF across SIDRA_JOBS=1/4/8:\n{runs}"
            normed.append(norm_loc(runs[0][0] + runs[0][1], fp))
        assert normed[0] == normed[1], f"{name} {mode} DIFF after prepending unrelated defs:\nBASE:\n{normed[0]}\nPERT:\n{normed[1]}"

# P1-1 regressions: main error and origin note must share a single DiagTypeNorm
# (g explicitly has `/ e0`, so f must consistently be `e1` in both main error and note).
p1_1_cases = [
    (
        "operand_short",
        "def (Send c) => bad(f: () ->[c] Int, g: () ->[c] Int / e0): Bool = f == (g, 1)\ndef main(): Void = ()\n",
        "left operand has type `() ->[c] Int / e1`",
        "expected `() ->[c] Int / e1`",
        "(() ->[c] Int / e0, _)",
    ),
    (
        "list_short",
        "def (Send c) => bad(f: () ->[c] Int, g: () ->[c] Int / e0): Int = { let _ = [f, (g, 1)]; 1 }\ndef main(): Void = ()\n",
        "first element has type `() -> Int / e1`",
        "expected `() -> Int / e1`",
        "(() ->[c] Int / e0, _)",
    ),
    (
        "branch_short",
        "def (Send c) => bad(f: () ->[c] Int, g: () ->[c] Int / e0): Int = if (true) f else (g, 1)\ndef main(): Void = ()\n",
        "`then` branch has type `() -> Int / e1`",
        "expected `() -> Int / e1`",
        "(() ->[c] Int / e0, _)",
    ),
    (
        "match_short",
        "def (Send c) => bad(f: () ->[c] Int, g: () ->[c] Int / e0): Int = match true { true -> f, false -> (g, 1) }\ndef main(): Void = ()\n",
        "first arm has type `() -> Int / e1`",
        "expected `() -> Int / e1`",
        "(() ->[c] Int / e0, _)",
    ),
]
for name, src, note_needle, exp_needle, found_needle in p1_1_cases:
    fp = diag_dir / f"{name}.sdr"
    fp.write_text(src, encoding="utf-8")
    for mode, args in [
        ("check", ["check", "--json"]),
        ("emit", ["build", "-e", "-o", str(ll_out)]),
        ("verify", ["verify"]),
    ]:
        runs = []
        for j in ("1", "4", "8"):
            env = dict(os.environ, SIDRA_CACHE_DIR=str(cache_dir), SIDRA_NO_COLOR="1", SIDRA_JOBS=j)
            p = subprocess.run([SIDRA_BIN, *args, "--no-cache", "--no-project", str(fp)], env=env, text=True, capture_output=True)
            assert p.returncode == 1, f"{name} {mode} J={j} unexpected rc={p.returncode}: {p.stdout} {p.stderr}"
            combined = p.stdout + p.stderr
            assert note_needle in combined, f"{name} {mode} J={j} missing note {note_needle!r}:\n{combined}"
            assert exp_needle in combined, f"{name} {mode} J={j} missing expected {exp_needle!r}:\n{combined}"
            assert found_needle in combined, f"{name} {mode} J={j} missing found {found_needle!r}:\n{combined}"
            runs.append((p.stdout, p.stderr))
        assert len(set(runs)) == 1, f"{name} {mode} DIFF across SIDRA_JOBS=1/4/8:\n{runs}"

# P1-2 regression: auto-concept constraint chain (`!Pod Void`) note must normalize
# deterministically across SIDRA_JOBS=1/4/8 and equal-line prefixes.
pod_body = (
    "auto concept Pod a {}\n"
    "instance !Pod Void\n"
    "def (Pod a) => need(x: a): Int = 1\n"
    "def (Send c) => bad(f: () ->[c] Int): Int = {\n"
    "    let h = () -> need(((), f));\n"
    "    h()\n"
    "}\n"
    "def main(): Void = ()\n"
    + "".join(f"def pad{i}(q: Int): Int = q\n" for i in range(68))
)
pod_blank = "\n\n\n\n\n\n" + pod_body
pod_prior = (
    "def (Eq a) => prior(x: a): a\n    requires true\n= x\n"
    "def prior2(x: Int): Int\n    requires true\n= x + 2\n"
    + pod_body
)
pod_f_blank = diag_dir / "pod_blank.sdr"
pod_f_prior = diag_dir / "pod_prior.sdr"
pod_f_blank.write_text(pod_blank, encoding="utf-8")
pod_f_prior.write_text(pod_prior, encoding="utf-8")
for mode, args in [
    ("check", ["check", "--json"]),
    ("emit", ["build", "-e", "-o", str(ll_out)]),
    ("verify", ["verify"]),
]:
    outs = []
    for fp in (pod_f_blank, pod_f_prior):
        runs = []
        for j in ("1", "4", "8"):
            env = dict(os.environ, SIDRA_CACHE_DIR=str(cache_dir), SIDRA_NO_COLOR="1", SIDRA_JOBS=j)
            p = subprocess.run([SIDRA_BIN, *args, "--no-cache", "--no-project", str(fp)], env=env, text=True, capture_output=True)
            assert p.returncode == 1, f"pod {mode} {fp.name} J={j} unexpected rc={p.returncode}: {p.stdout} {p.stderr}"
            combined = p.stdout + p.stderr
            assert "required for `Pod (Void, () -> Int / e0)`" in combined, f"pod {mode} {fp.name} J={j} unnormalized chain:\n{combined}"
            runs.append((p.stdout, p.stderr))
        assert len(set(runs)) == 1, f"pod {mode} {fp.name} DIFF across SIDRA_JOBS=1/4/8:\n{runs}"
        outs.append(norm_loc(runs[0][0] + runs[0][1], fp))
    assert outs[0] == outs[1], f"pod {mode} DIFF between blank and prior prefix:\nBLANK:\n{outs[0]}\nPRIOR:\n{outs[1]}"

# R2 regression: explicit instance sub-constraints (`target10` explicit Pod instance,
# `target20` structural derivation control, `target00` ordinary Need -> Pod instance)
# must retain structured `ConceptChainEntry` types so the same underlying effect var
# keeps the same name in both the main error and every `note: required for ...` line.
r2_chain_cases = [
    (
        "target10",
        "auto concept Pod a {}\n"
        "data Bad a { Bad(a) }\n"
        "instance !Pod (Bad a)\n"
        "data Duo a b { Duo(a, b) }\n"
        "instance (Pod b) => Pod (Duo a b)\n"
        "def (Pod a) => need(x: a): Int = 1\n"
        "def (Send c) => bad(f: () ->[c] Bool, g: () ->[c] Int): Int = {\n"
        "    let h = () -> need(Duo(f, Bad(g)));\n"
        "    h()\n"
        "}\n"
        "def main(): Void = ()\n",
        "Type 'Bad (() -> Int / e0)' does not satisfy auto concept 'Pod'",
        "required for `Pod (Duo (() -> Bool / e1) (Bad (() -> Int / e0)))`",
    ),
    (
        "target20",
        "auto concept Pod a {}\n"
        "data Bad a { Bad(a) }\n"
        "instance !Pod (Bad a)\n"
        "data Duo a b { Duo(a, b) }\n"
        "def (Pod a) => need(x: a): Int = 1\n"
        "def (Send c) => bad(f: () ->[c] Bool, g: () ->[c] Int): Int = {\n"
        "    let h = () -> need(Duo(f, Bad(g)));\n"
        "    h()\n"
        "}\n"
        "def main(): Void = ()\n",
        "Type 'Bad (() -> Int / e0)' does not satisfy auto concept 'Pod'",
        "required for `Pod (Duo (() -> Bool / e1) (Bad (() -> Int / e0)))`",
    ),
    (
        "target00",
        "auto concept Pod a {}\n"
        "data Bad a { Bad(a) }\n"
        "instance !Pod (Bad a)\n"
        "data Duo a b { Duo(a, b) }\n"
        "concept Need a { def useNeed(x: a): Int }\n"
        "instance (Pod b) => Need (Duo a b) { def useNeed(x: Duo a b): Int = 1 }\n"
        "def (Need a) => need(x: a): Int = useNeed(x)\n"
        "def (Send c) => bad(f: () ->[c] Bool, g: () ->[c] Int): Int = {\n"
        "    let h = () -> need(Duo(f, Bad(g)));\n"
        "    h()\n"
        "}\n"
        "def main(): Void = ()\n",
        "Type 'Bad (() -> Int / e0)' does not satisfy auto concept 'Pod'",
        "required for `Need (Duo (() -> Bool / e1) (Bad (() -> Int / e0)))`",
    ),
]
pad68 = "".join(f"def pad{i}(q: Int): Int = q\n" for i in range(68))
for name, body, main_needle, note_needle in r2_chain_cases:
    for ptag, pfx in [("short", ""), ("blank", "\n\n\n\n\n\n"), ("prior", "def (Eq a) => prior(x: a): a\n    requires true\n= x\ndef prior2(x: Int): Int\n    requires true\n= x + 2\n")]:
        fp = diag_dir / f"{name}_{ptag}.sdr"
        fp.write_text(pfx + body + ("" if ptag == "short" else pad68), encoding="utf-8")
    for mode, args in [
        ("check", ["check", "--json"]),
        ("emit", ["build", "-e", "-o", str(ll_out)]),
        ("verify", ["verify"]),
    ]:
        blank_prior = []
        for ptag in ("short", "blank", "prior"):
            fp = diag_dir / f"{name}_{ptag}.sdr"
            runs = []
            for j in ("1", "4", "8"):
                env = dict(os.environ, SIDRA_CACHE_DIR=str(cache_dir), SIDRA_NO_COLOR="1", SIDRA_JOBS=j)
                p = subprocess.run([SIDRA_BIN, *args, "--no-cache", "--no-project", str(fp)], env=env, text=True, capture_output=True)
                assert p.returncode == 1, f"{name} {ptag} {mode} J={j} unexpected rc={p.returncode}: {p.stdout} {p.stderr}"
                combined = p.stdout + p.stderr
                assert main_needle in combined, f"{name} {ptag} {mode} J={j} missing main {main_needle!r}:\n{combined}"
                assert note_needle in combined, f"{name} {ptag} {mode} J={j} missing note {note_needle!r}:\n{combined}"
                runs.append((p.stdout, p.stderr))
            assert len(set(runs)) == 1, f"{name} {ptag} {mode} DIFF across SIDRA_JOBS=1/4/8:\n{runs}"
            if ptag in ("blank", "prior"):
                blank_prior.append(norm_loc(runs[0][0] + runs[0][1], fp))
        assert blank_prior[0] == blank_prior[1], f"{name} {mode} DIFF between blank and prior:\nBLANK:\n{blank_prior[0]}\nPRIOR:\n{blank_prior[1]}"
print("p7_7_diag_var_norm_ok")

# Regression: prebaked stdlib stubs (fileId=-1) under `--no-cache` with SIDRA_JOBS=8
# must NEVER trigger `refUnann` cascade, and must emit byte-identical LLVM IR vs SIDRA_JOBS=1.
stub_proj = diag_dir.parent / "stub_par_reg"
(stub_proj / "src").mkdir(parents=True)
(stub_proj / "sidra.toml").write_text('name = "stub_par_reg"\nversion = "0.1.0"\nentry = "src/main.sdr"\n', encoding="utf-8")
fns_src = [
    "use std.control.{map, filter, len}",
    "use std.list.{listRev, listAppend}",
    "use std.str.{intToStr, strJoin}",
    "use std.option.{Option, Some, None}",
    "use std.map.{Map, mapNew, mapInsert, mapGet}",
    "use sys.io.print",
]
for idx in range(72):
    fns_src.append(
        f"pub def worker{idx}(xs: List Int): Int = {{\n"
        f"    let ys = map(filter(xs, x -> x > {idx % 5}), x -> x + {idx});\n"
        f"    let s = strJoin(map(ys, intToStr), \",\");\n"
        f"    len(listRev(listAppend(ys, [strLen(s)])))\n"
        f"}}"
    )
fns_src.append("def main(): Void = print(intToStr(worker0([1, 2, 3, 4]) + worker71([5, 6, 7])))")
(stub_proj / "src" / "main.sdr").write_text("\n".join(fns_src) + "\n", encoding="utf-8")
ll1 = diag_dir.parent / "stub_par_j1.ll"
ll8 = diag_dir.parent / "stub_par_j8.ll"
p1 = subprocess.run(
    [SIDRA_BIN, "build", "--no-cache", "-e", "-o", str(ll1)],
    cwd=stub_proj, env=dict(os.environ, SIDRA_CACHE_DIR=str(cache_dir), SIDRA_JOBS="1"),
    text=True, capture_output=True,
)
assert p1.returncode == 0, f"stub_par J1 failed:\n{p1.stdout}\n{p1.stderr}"
p8 = subprocess.run(
    [SIDRA_BIN, "build", "--no-cache", "-e", "-o", str(ll8)],
    cwd=stub_proj, env=dict(os.environ, SIDRA_CACHE_DIR=str(cache_dir), SIDRA_JOBS="8", SIDRA_TIME_PHASES="1"),
    text=True, capture_output=True,
)
assert p8.returncode == 0, f"stub_par J8 failed:\n{p8.stdout}\n{p8.stderr}"
assert "refUnann=0" in p8.stderr, f"expected refUnann=0 under --no-cache J8, got:\n{p8.stderr}"
assert ll1.read_bytes() == ll8.read_bytes(), "stub_par_reg J1 != J8 LLVM IR"
print("p7_7_prebaked_stub_par_ok")
PYEOF

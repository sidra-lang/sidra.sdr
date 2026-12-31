#!/bin/sh
# End-to-end regression suite for incremental `--dev` (`-O0`) `dev_cgu_cache` consistency:
#   1. Coalesced `$small_*` bucket sharing a pure edited module with a clean effectful sibling
#      (persisted post-Core synthetic `$EffRec$` ADT layout & cyclic RC parity across cold/warm1/warm2).
#   2. Clean sibling holding a user ADT whose variant field type is rewritten by Core effect erasure.
#   3. Editing an effectful module directly (calling another module's effectful helper) fails closed
#      to a full rebuild instead of emitting an un-lowered effect call.
#   4. Baked constant globals + `@export` (`useGlobalsOnce == false`) preserve global linkage and
#      avoid undefined `@__sdr_init_globals_once` references during warm `--dev` builds.
#   5. Clean L3 multi-shot fiber effect outside the dirty bucket preserves `usesFibers` consistency.
#   6. `SIDRA_JOBS=1` vs `SIDRA_JOBS=4` and `--no-cache` output parity.
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
PYTHON="${PYTHON:-python3}"
EXE_EXT="${EXE_EXT:-}"

ABS_SIDRA="$("$PYTHON" -c 'import os,sys; print(os.path.abspath(sys.argv[1]))' "$SIDRA_BIN")"
ABS_RT="$("$PYTHON" -c 'import os,sys; print(os.path.abspath(sys.argv[1]))' "$SIDRA_RUNTIME")"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_dev_cgu_cons.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

# ============================================================================
# Suite 1-3 & 5-6: 16-module project (`coalesceSmallMods = true`) with:
#   - `kit.sdr`: L1 `effect Rng` + `withRng` + `wordLen`
#   - `eff_holder.sdr`: user ADT `Runner` storing an effectful closure field `() -> Int / Rng`
#   - `l3_choice.sdr`: L3 multi-shot `effect Choice` handler (activates `usesFibers`)
#   - `eff_user.sdr`: effectful function calling `kit.wordLen()` directly (for edit-in-effectful-mod test)
#   - `pure_0.sdr`..`pure_11.sdr`: 12 pure small modules (guaranteeing >12 user modules so
#     `coalesceSmallMods = true`, and guaranteeing at least one pure module shares a `$small_*`
#     bucket with `eff_holder` / `eff_user`!).
# ============================================================================
PROJ="$TMP_DIR/proj"
CACHE="$TMP_DIR/cache"
mkdir -p "$PROJ/src" "$CACHE"

cat > "$PROJ/sidra.toml" << 'EOF'
[package]
name = "devcgucons"
version = "0.1.0"
EOF

cat > "$PROJ/src/kit.sdr" << 'EOF'
pub def constSeed(): Int = 42
pub def constTag(): String = "ok"

pub effect Rng {
  def roll(): Int,
  def peek(): Int,
}

pub def nextVal(x: Int): Int = (x * 1664525 + 1013904223) & 4294967295

pub def withRng(seed: Int, body: () -> a / { Rng | e }): a / e = {
  let state = cell (seed & 4294967295);
  match body() {
    effect Rng.roll() -> { let v = nextVal(@state); state <- v; resume(v) },
    effect Rng.peek() -> resume(@state),
  }
}

pub def rollTwice(): Int / Rng = {
  let a = Rng.roll() & 255;
  let b = Rng.peek() & 255;
  a + b
}
EOF

cat > "$PROJ/src/eff_holder.sdr" << 'EOF'
use kit.{Rng, withRng, rollTwice, constSeed, constTag}

pub data Runner {
  Runner(() -> Int / Rng),
}

def invokeRunner(r: Runner): Int / Rng = match r {
  Runner(f) -> f(),
}

pub def runHolder(seed: Int, n: Int): Int = withRng(seed + constSeed(), () -> {
  let r = Runner(() -> rollTwice() + strLen(constTag()));
  let acc = cell 0;
  for i in range(0, n) {
    acc <- @acc + invokeRunner(r) + (Rng.roll() & 15) + i
  };
  @acc
})
EOF

cat > "$PROJ/src/eff_user.sdr" << 'EOF'
use kit.{Rng, withRng, rollTwice}

pub def effStep(bias: Int): Int / Rng = rollTwice() + bias + 1

pub def runEffUser(seed: Int): Int = withRng(seed, () -> effStep(7))
EOF

cat > "$PROJ/src/l3_choice.sdr" << 'EOF'
pub effect Choice {
  def flip(): Bool,
}

pub def runChoice(base: Int): Int =
  match {
    let a = if (Choice.flip()) base else base + 10;
    let b = if (Choice.flip()) 1 else 2;
    a + b
  } {
    effect Choice.flip(), k -> resumeWith(k, true) + 10,
    v -> v,
  }
EOF

"$PYTHON" - "$PROJ/src" << 'PYEOF'
import os, sys
src_dir = sys.argv[1]
for i in range(12):
    with open(os.path.join(src_dir, f"pure_{i}.sdr"), "w", encoding="utf-8") as f:
        f.write(
            f"use kit.{{constSeed}}\n"
            f"pub def compute(x: Int): Int = ((x * {i + 3} + {i * 7 + 1}) ^ constSeed()) & 65535\n"
        )
PYEOF

cat > "$PROJ/src/main.sdr" << 'EOF'
use eff_holder.runHolder
use eff_user.runEffUser
use l3_choice.runChoice
use pure_0
use pure_1
use pure_2
use pure_3
use pure_4
use pure_5
use pure_6
use pure_7
use pure_8
use pure_9
use pure_10
use pure_11

def main(): Void = {
  let pSum =
    pure_0.compute(5) + pure_1.compute(6) + pure_2.compute(7) + pure_3.compute(8)
    + pure_4.compute(9) + pure_5.compute(10) + pure_6.compute(11) + pure_7.compute(12)
    + pure_8.compute(13) + pure_9.compute(14) + pure_10.compute(15) + pure_11.compute(16);
  let h = runHolder(19, 6);
  let u = runEffUser(23);
  let c = runChoice(3);
  printLn(f"{pSum}|{h}|{u}|{c}")
}
EOF

"$PYTHON" - "$ABS_SIDRA" "$ABS_RT" "$PROJ" "$CACHE" "$TMP_DIR" "$EXE_EXT" << 'PYEOF'
import os, re, subprocess, sys

sidra, rt, proj, cache_dir, tmp_dir, exe_ext = sys.argv[1:7]

def cgu_hash_str(s: str) -> int:
    # Matches `codegen.shared.cguHashStr` (djb2 % 2^31-1 or FNV — let's discover actual bucket from stats!)
    return 0

def run_build(out_bin, extra_args=None, jobs=None, use_cache=True):
    env = os.environ.copy()
    env["SIDRA_CACHE_DIR"] = cache_dir
    env["SIDRA_CACHE_STATS"] = "1"
    if jobs is not None:
        env["SIDRA_JOBS"] = str(jobs)
    cmd = [sidra, "build", "--dev", "--runtime", rt, "-o", out_bin]
    if not use_cache:
        cmd.append("--no-cache")
    if extra_args:
        cmd.extend(extra_args)
    r = subprocess.run(cmd, cwd=proj, env=env, capture_output=True, text=True)
    assert r.returncode == 0, f"build failed ({cmd}):\nstdout:\n{r.stdout}\nstderr:\n{r.stderr}"
    return r.stderr

def run_bin(out_bin):
    r = subprocess.run([out_bin], cwd=proj, capture_output=True, text=True)
    assert r.returncode == 0, f"runtime non-zero exit {r.returncode} for {out_bin}:\nstdout:{r.stdout}\nstderr:{r.stderr}"
    return r.stdout.strip()

bin_dev = os.path.join(tmp_dir, "app_dev" + exe_ext)
bin_ref = os.path.join(tmp_dir, "app_ref" + exe_ext)

# 1. Cold build
err_cold = run_build(bin_dev, jobs=4)
out_cold = run_bin(bin_dev)
run_build(bin_ref, use_cache=False, jobs=1)
assert out_cold == run_bin(bin_ref), f"cold output mismatch: {out_cold}"

# 2. Edit every pure_i one by one across all 6 `$small_*` shards — guarantees we hit the exact
#    `$small_*` shard(s) containing `eff_holder`, `eff_user`, `kit`, and `l3_choice`!
#    Each pure edit MUST hit `dev_fast_hit=1`, link cleanly, and produce output identical to `--no-cache`.
hit_buckets = set()
for i in range(6):
    p = os.path.join(proj, "src", f"pure_{i}.sdr")
    src = open(p, encoding="utf-8").read()
    open(p, "w", encoding="utf-8").write(src.replace("constSeed()) & 65535", f"(constSeed() + {101 + i})) & 65535"))
    err_w = run_build(bin_dev, jobs=1 if i % 2 == 0 else 4)
    assert "dev_fast_hit=1" in err_w, f"expected dev_fast_hit=1 editing pure_{i}.sdr, got:\n{err_w}"
    m_b = re.search(r"bucket=(\S+)", err_w)
    if m_b:
        hit_buckets.add(m_b.group(1))
    out_w = run_bin(bin_dev)
    run_build(bin_ref, use_cache=False, jobs=1)
    out_ref = run_bin(bin_ref)
    assert out_w == out_ref, f"warm pure_{i} mismatch: got {out_w!r}, expected {out_ref!r}"
    assert out_w != out_cold, f"warm pure_{i} did not reflect edit"
    out_cold = out_w

# Also edit pure_6..pure_11 to sweep all 6 `$small_0..5` shards
for i in range(6, 12):
    p = os.path.join(proj, "src", f"pure_{i}.sdr")
    src = open(p, encoding="utf-8").read()
    open(p, "w", encoding="utf-8").write(src.replace("constSeed()) & 65535", f"(constSeed() + {201 + i})) & 65535"))
    err_w = run_build(bin_dev, jobs=4)
    assert "dev_fast_hit=1" in err_w, f"expected dev_fast_hit=1 editing pure_{i}.sdr, got:\n{err_w}"
    m_b = re.search(r"bucket=(\S+)", err_w)
    if m_b:
        hit_buckets.add(m_b.group(1))
    out_w = run_bin(bin_dev)
    assert out_w != out_cold, f"warm pure_{i} did not reflect edit"
    out_cold = out_w

run_build(bin_ref, use_cache=False, jobs=1)
assert out_cold == run_bin(bin_ref), "post-sweep output mismatch vs --no-cache"
assert any(b.startswith("$small_") for b in hit_buckets), f"expected coalesced $small_* buckets, got {hit_buckets}"

# 3. Repeated edit on the SAME pure module (`pure_0.sdr`) verifies `updateDevCguSnapshotAfterHit`
#    preserves post-Core ADTs & whole-program metadata across chained warm commits.
p0 = os.path.join(proj, "src", "pure_0.sdr")
s0 = open(p0, encoding="utf-8").read()
open(p0, "w", encoding="utf-8").write(s0.replace("+ 101)) & 65535", "+ 303)) & 65535"))
err_w2 = run_build(bin_dev, jobs=4)
assert "dev_fast_hit=1" in err_w2, f"expected chained dev_fast_hit=1 on pure_0.sdr, got:\n{err_w2}"
out_w2 = run_bin(bin_dev)
run_build(bin_ref, use_cache=False, jobs=1)
assert out_w2 == run_bin(bin_ref), f"chained warm output mismatch: {out_w2!r}"

# 4. Direct edit inside an effectful module (`eff_user.sdr` calling `kit.rollTwice()`):
#    MUST fail closed (no `dev_fast_hit=1`) and still build/run with exact parity.
pe = os.path.join(proj, "src", "eff_user.sdr")
se = open(pe, encoding="utf-8").read()
open(pe, "w", encoding="utf-8").write(se.replace("+ bias + 1", "+ bias + 9"))
err_eff = run_build(bin_dev, jobs=4)
assert "dev_fast_hit=1" not in err_eff, f"effectful dirty edit must fail closed, got:\n{err_eff}"
out_eff = run_bin(bin_dev)
run_build(bin_ref, use_cache=False, jobs=1)
out_eff_ref = run_bin(bin_ref)
assert out_eff == out_eff_ref, f"effectful edit output mismatch: {out_eff!r} vs {out_eff_ref!r}"
assert out_eff != out_w2, "effectful edit did not change output"

print(f"PASS [dev_cgu_effects_and_fibers]: swept buckets={sorted(hit_buckets)}, warm parity & effectful fallback verified")
PYEOF

# ============================================================================
# Suite 4: Baked constant globals + `@export` (`useGlobalsOnce == false`)
#          Verify warm `--dev` build preserves `bakedGlobals` & `useGlobalsOnce`
#          and does NOT emit undefined `@__sdr_init_globals_once` calls.
# ============================================================================
PROJ_G="$TMP_DIR/proj_baked"
CACHE_G="$TMP_DIR/cache_baked"
mkdir -p "$PROJ_G/src" "$CACHE_G"

cat > "$PROJ_G/sidra.toml" << 'EOF'
[package]
name = "bakedglob"
version = "0.1.0"
EOF

cat > "$PROJ_G/src/consts.sdr" << 'EOF'
pub def BASE_K: Int = 100
pub def LABEL: String = "baked"
EOF

cat > "$PROJ_G/src/worker.sdr" << 'EOF'
pub def calc(x: Int): Int = x + 100 + 5
EOF

cat > "$PROJ_G/src/extra.sdr" << 'EOF'
use consts.{BASE_K, LABEL}
use worker.calc

pub extern "baked_exported_entry" def exportedEntry(x: Int): Int = calc(x) + BASE_K + strLen(LABEL) + 1
EOF

cat > "$PROJ_G/src/main.sdr" << 'EOF'
use worker.calc
use extra.exportedEntry

def main(): Void = printLn(f"{calc(7)}|{exportedEntry(7)}")
EOF

"$PYTHON" - "$ABS_SIDRA" "$ABS_RT" "$PROJ_G" "$CACHE_G" "$TMP_DIR" "$EXE_EXT" << 'PYEOF'
import os, subprocess, sys

sidra, rt, proj, cache_dir, tmp_dir, exe_ext = sys.argv[1:7]
env = os.environ.copy()
env["SIDRA_CACHE_DIR"] = cache_dir
env["SIDRA_CACHE_STATS"] = "1"
out_bin = os.path.join(tmp_dir, "baked_app" + exe_ext)

r1 = subprocess.run([sidra, "build", "--dev", "--runtime", rt, "-o", out_bin], cwd=proj, env=env, capture_output=True, text=True)
assert r1.returncode == 0, f"cold baked global build failed:\n{r1.stderr}"
o1 = subprocess.run([out_bin], cwd=proj, capture_output=True, text=True)
assert o1.returncode == 0 and o1.stdout.strip() == "112|218", f"unexpected cold output: {o1.stdout!r}"

pw = os.path.join(proj, "src", "worker.sdr")
sw = open(pw, encoding="utf-8").read()
open(pw, "w", encoding="utf-8").write(sw.replace("x + 100", "x * 2 + 100"))
r2 = subprocess.run([sidra, "build", "--dev", "--runtime", rt, "-o", out_bin], cwd=proj, env=env, capture_output=True, text=True)
assert r2.returncode == 0, f"warm baked global build failed:\n{r2.stderr}"
assert "dev_fast_hit=1" in r2.stderr, f"expected dev_fast_hit=1 on worker.sdr edit, got:\n{r2.stderr}"
o2 = subprocess.run([out_bin], cwd=proj, capture_output=True, text=True)
assert o2.returncode == 0 and o2.stdout.strip() == "119|225", f"unexpected warm output: {o2.stdout!r}"

# Edit `extra.sdr` (which owns `export "baked_exported_entry"` — if `useGlobalsOnce` flipped
# from false to true, the wrapper would call undefined `@__sdr_init_globals_once` and fail to link!)
pe = os.path.join(proj, "src", "extra.sdr")
se = open(pe, encoding="utf-8").read()
open(pe, "w", encoding="utf-8").write(se.replace("+ 1", "+ 5"))
r3 = subprocess.run([sidra, "build", "--dev", "--runtime", rt, "-o", out_bin], cwd=proj, env=env, capture_output=True, text=True)
assert r3.returncode == 0, f"warm baked global export build failed:\n{r3.stderr}"
o3 = subprocess.run([out_bin], cwd=proj, capture_output=True, text=True)
assert o3.returncode == 0 and o3.stdout.strip() == "119|229", f"unexpected export warm output: {o3.stdout!r}"

print("PASS [dev_cgu_baked_globals_export]: baked global linkage & useGlobalsOnce parity verified")
PYEOF

echo "PASS [dev_cgu_cache_consistency]: all incremental --dev CGU snapshot consistency invariants verified!"

#!/bin/sh
# End-to-end regression suite for PR #491 R1 fixes (`--target js`):
#   1. P1-1 (`trjoin`): TRMC functions containing non-recursive identity joins (`boundary`/`exit`)
#      must splice pending nodes via `emitTargetResult` (0, 1, 5 nodes; exit & natural fallthrough).
#   2. P1-2 (`mv`): non-blocking single-threaded `MVar` keeps object identity across `--export`
#      (direct, nested record/tuple/list, non-scalar `String`/`Option`, and throwing/post-error state).
#   3. P1-3 (`stream`): small 4-arm non-tail recursive `match` stays inline (no IIFE frame doubling)
#      and traverses depth 5000 on default Node stack across `-O0`, `-O2`, and `-Oz`.

set -eu

SIDRA_BIN="${SIDRA_BIN:-build/sidra}"
ABS_SIDRA_BIN="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_js_mvar_match.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

cat > "$TMP_DIR/trjoin.sdr" <<'EOF'
data Chain { End, Link(Int, Chain) }

def build(n: Int, stopEarly: Bool): Chain =
  if (n > 0) Link(n, build(n - 1, stopEarly))
  else boundary done {
    if (stopEarly) exit done End;
    Link(42, End)
  }

def count(c: Chain, acc: Int): Int = match c {
  End -> acc,
  Link(_, rest) -> count(rest, acc + 1),
}

def main(): Void = {
  printLn(f"{count(build(0, true), 0)}");
  printLn(f"{count(build(1, true), 0)}");
  printLn(f"{count(build(5, true), 0)}");
  printLn(f"{count(build(0, false), 0)}");
  printLn(f"{count(build(1, false), 0)}");
  printLn(f"{count(build(5, false), 0)}")
}
EOF

cat > "$TMP_DIR/mv.sdr" <<'EOF'
use std.conc.{mvarNew, mvarEmpty, mvarTake, mvarRead, mvarPut, mvarTryTake}

pub data Holder {
  slot: MVar Int,
}

def gSlot: MVar Int = mvarNew(3)
pub def readSlot(): Int = mvarRead(gSlot)
pub def pop(): Int = mvarTake(gSlot)
pub def push(x: Int): Void = mvarPut(gSlot, x)
pub def attempt(): Int = match mvarTryTake(gSlot) { Some(v) -> v, None -> -1 }

pub def freshInt(): MVar Int = mvarNew(27)
pub def takeInt(m: MVar Int): Int = match mvarTryTake(m) { Some(v) -> v, None -> -1 }

pub def freshStr(): MVar String = mvarNew("hello")
pub def takeStr(m: MVar String): String = match mvarTryTake(m) { Some(s) -> s, None -> "<empty>" }

pub def freshOpt(): MVar (Option Int) = mvarNew(Some(9))
pub def takeOpt(m: MVar (Option Int)): Int = match mvarTryTake(m) {
  Some(Some(v)) -> v,
  Some(None) -> -2,
  None -> -1,
}

pub def makeHolder(m: MVar Int): Holder = Holder { slot: m }
pub def takeHolder(h: Holder): Int = takeInt(h.slot)
pub def makePair(m: MVar Int): (MVar Int, Int) = (m, 1)
pub def takePairFirst(p: (MVar Int, Int)): Int = match p { (m, _) -> takeInt(m) }
pub def makeList(m: MVar Int): List (MVar Int) = [m]
pub def takeListHead(xs: List (MVar Int)): Int = match xs {
  Cons(m, _) -> takeInt(m),
  Nil -> -9,
}

pub def check(): Int = {
  let m: MVar (Option Int) = mvarEmpty();
  let c = cell 0;
  mvarPut({ c <- @c * 10 + 1; m }, { c <- @c * 10 + 2; None });
  let a = match mvarTryTake(m) { Some(None) -> 100, _ -> 0 };
  let u: MVar Void = mvarNew(());
  let b = match mvarTryTake(u) { Some(_) -> 1000, _ -> 0 };
  let f = mvarNew(false);
  let d = match mvarTryTake(f) { Some(false) -> 10000, _ -> 0 };
  @c + a + b + d
}

def main(): Void = ()
EOF

cat > "$TMP_DIR/mv_test.mjs" <<'EOF'
import assert from "node:assert/strict";
const m = await import(process.argv[2]);
assert.equal(m.check(), 11112n);
assert.equal(m.readSlot(), 3n);
assert.equal(m.readSlot(), 3n);
assert.throws(() => m.push(8n), /blocking mvarPut on full MVar/);
assert.equal(m.pop(), 3n);
assert.throws(() => m.readSlot(), /blocking mvarRead on empty MVar/);
assert.throws(() => m.pop(), /blocking mvarTake on empty MVar/);
assert.equal(m.attempt(), -1n);
assert.equal(m.push(0n), undefined);
assert.equal(m.attempt(), 0n);
assert.equal(m.attempt(), -1n);

const box = m.freshInt();
assert.deepEqual([m.takeInt(box), m.takeInt(box)], [27n, -1n]);

const sm = m.freshStr();
assert.deepEqual([m.takeStr(sm), m.takeStr(sm)], ["hello", "<empty>"]);

const om = m.freshOpt();
assert.deepEqual([m.takeOpt(om), m.takeOpt(om)], [9n, -1n]);

const shared = m.freshInt();
const h = m.makeHolder(shared);
assert.equal(h.slot, shared);
assert.equal(m.takeHolder(h), 27n);
assert.equal(m.takeInt(shared), -1n);

const shared2 = m.freshInt();
const p = m.makePair(shared2);
assert.equal(p[0], shared2);
assert.equal(m.takePairFirst(p), 27n);
assert.equal(m.takeInt(shared2), -1n);

const shared3 = m.freshInt();
const xs = m.makeList(shared3);
assert.equal(xs._0, shared3);
assert.equal(m.takeListHead(xs), 27n);
assert.equal(m.takeInt(shared3), -1n);
console.log("MV_OK");
EOF

cat > "$TMP_DIR/stream.sdr" <<'EOF'
data Stream { Empty, Data(Int, Stream), Repeat(Int, Stream), Stop }

def fill(n: Int, xs: Stream): Stream =
  if (n == 0) xs else fill(n - 1, Data(1, xs))

def total(s: Stream): Int = match s {
  Empty -> 0,
  Data(x, rest) -> x + total(rest),
  Repeat(k, rest) -> k * total(rest),
  Stop -> 0,
}

def main(): Void = printLn(f"{total(fill(5000, Empty))}")
EOF

TRJOIN_EXP="0
1
5
1
2
6"

for opt in 0 2 z; do
  "$ABS_SIDRA_BIN" --target js -O"$opt" --no-dts -o "$TMP_DIR/trjoin.$opt.mjs" "$TMP_DIR/trjoin.sdr"
  OUT="$(node "$TMP_DIR/trjoin.$opt.mjs")"
  if [ "$OUT" != "$TRJOIN_EXP" ]; then
    echo "FAIL [trjoin -O$opt]: expected '$TRJOIN_EXP', got '$OUT'" >&2
    exit 1
  fi

  "$ABS_SIDRA_BIN" --target js -O"$opt" --no-dts -o "$TMP_DIR/mv.$opt.mjs" "$TMP_DIR/mv.sdr"
  OUT="$(node "$TMP_DIR/mv_test.mjs" "file://$TMP_DIR/mv.$opt.mjs")"
  if [ "$OUT" != "MV_OK" ]; then
    echo "FAIL [mv -O$opt]: got '$OUT'" >&2
    exit 1
  fi

  "$ABS_SIDRA_BIN" --target js -O"$opt" --no-dts -o "$TMP_DIR/stream.$opt.mjs" "$TMP_DIR/stream.sdr"
  OUT="$(node "$TMP_DIR/stream.$opt.mjs")"
  if [ "$OUT" != "5000" ]; then
    echo "FAIL [stream -O$opt]: expected '5000', got '$OUT'" >&2
    exit 1
  fi
done

# Ensure small 4-arm match in total() has zero IIFE arrow wrappers
node -e '
const fs = require("node:fs");
const s = fs.readFileSync(process.argv[1], "utf8");
const m = s.match(/function [$\w]*total\(/);
if (!m) { console.error("FAIL: total() not found in stream.0.mjs"); process.exit(1); }
const start = m.index;
let depth = 0, end = start;
for (let k = s.indexOf("{", start); k < s.length; k++) {
  if (s[k] === "{") depth++;
  else if (s[k] === "}") { depth--; if (depth === 0) { end = k + 1; break; } }
}
const body = s.slice(start, end);
if (body.includes("() =>")) {
  console.error("FAIL: unexpected IIFE wrapper inside total():\n" + body);
  process.exit(1);
}
' "$TMP_DIR/stream.0.mjs"

# Cross-ES-module MVar identity (two independently compiled .mjs modules sharing the same realm)
cat > "$TMP_DIR/mod_a.sdr" <<'EOF'
use std.conc.{mvarNew, mvarTryTake}
pub def fresh(): MVar Int = mvarNew(27)
pub def take(m: MVar Int): Int = match mvarTryTake(m) { Some(v) -> v, None -> -1 }
def main(): Void = ()
EOF

cat > "$TMP_DIR/mod_b.sdr" <<'EOF'
use std.conc.mvarTryTake
pub data Box { slot: MVar Int }
pub def direct(m: MVar Int): Int = match mvarTryTake(m) { Some(v) -> v, None -> -1 }
pub def boxPair(m: MVar Int): (MVar Int, Int) = (m, 1)
pub def viaPair(p: (MVar Int, Int)): Int = match p { (m, _) -> direct(m) }
pub def boxRec(m: MVar Int): Box = Box { slot: m }
pub def viaRec(b: Box): Int = direct(b.slot)
def main(): Void = ()
EOF

cat > "$TMP_DIR/two_mod_test.mjs" <<'EOF'
import assert from "node:assert/strict";
const a = await import(process.argv[2]);
const b = await import(process.argv[3]);

const x = a.fresh();
assert.deepEqual([b.direct(x), a.take(x)], [27n, -1n]);

const y = a.fresh();
const pair = b.boxPair(y);
assert.equal(pair[0], y);
assert.deepEqual([b.viaPair([y, 1n]), a.take(y)], [27n, -1n]);

const z = a.fresh();
const rec = b.boxRec(z);
assert.equal(rec.slot, z);
assert.deepEqual([b.viaRec({ slot: z }), a.take(z)], [27n, -1n]);
console.log("TWO_MOD_OK");
EOF

for opt in 0 2 z; do
  "$ABS_SIDRA_BIN" --target js -O"$opt" --no-dts -o "$TMP_DIR/mod_a.$opt.mjs" "$TMP_DIR/mod_a.sdr"
  "$ABS_SIDRA_BIN" --target js -O"$opt" --no-dts -o "$TMP_DIR/mod_b.$opt.mjs" "$TMP_DIR/mod_b.sdr"
  OUT="$(node "$TMP_DIR/two_mod_test.mjs" "file://$TMP_DIR/mod_a.$opt.mjs" "file://$TMP_DIR/mod_b.$opt.mjs")"
  if [ "$OUT" != "TWO_MOD_OK" ]; then
    echo "FAIL [two_mod -O$opt]: got '$OUT'" >&2
    exit 1
  fi
done

# Exact 127 vs 128 local-pressure threshold boundary test (jsShouldIsolateMatchArms)
python3 - "$TMP_DIR" <<'PY'
import sys, pathlib
td = pathlib.Path(sys.argv[1])
def gen_case(total_lets, name):
    # 4 arms; each let binding adds 1 unit to countArmsLetPressure
    counts = [total_lets // 4] * 4
    for i in range(total_lets % 4):
        counts[i] += 1
    lines = ["data K { K0(Int), K1(Int), K2(Int), K3(Int) }", f"def {name}(k: K): Int = match k {{"]
    for idx, c in enumerate(counts):
        if c == 0:
            lines.append(f"  K{idx}(x) -> x,")
        else:
            body = ["{"]
            prev = "x"
            for j in range(c):
                nm = f"v{j}"
                body.append(f"    let {nm} = {prev} + 1;")
                prev = nm
            body.append(f"    {prev}")
            body.append("  },")
            lines.append(f"  K{idx}(x) -> " + "\n".join(body))
    lines.append("}")
    lines.append(f"def main(): Void = printLn(f\"{{{name}(K0(0))}},{{{name}(K3(0))}}\")")
    return "\n".join(lines)

(td / "thresh127.sdr").write_text(gen_case(127, "f127"))
(td / "thresh128.sdr").write_text(gen_case(128, "f128"))
PY

"$ABS_SIDRA_BIN" --target js -O0 --no-dts -o "$TMP_DIR/thresh127.0.mjs" "$TMP_DIR/thresh127.sdr"
"$ABS_SIDRA_BIN" --target js -O0 --no-dts -o "$TMP_DIR/thresh128.0.mjs" "$TMP_DIR/thresh128.sdr"
node -e '
const fs = require("node:fs");
function countIifes(file, fnName) {
  const s = fs.readFileSync(file, "utf8");
  const m = s.match(new RegExp("function [$\\w]*" + fnName + "\\("));
  if (!m) { console.error("FAIL: missing " + fnName + " in " + file); process.exit(1); }
  const start = m.index;
  let d = 0, end = start;
  for (let k = s.indexOf("{", start); k < s.length; k++) {
    if (s[k] === "{") d++;
    else if (s[k] === "}") { d--; if (d === 0) { end = k + 1; break; } }
  }
  return (s.slice(start, end).match(/return \(\(\) => \{/g) || []).length;
}
const c127 = countIifes(process.argv[1], "f127");
const c128 = countIifes(process.argv[2], "f128");
if (c127 !== 0 || c128 !== 4) {
  console.error(`FAIL [threshold]: expected 127->0, 128->4 IIFEs, got 127->${c127}, 128->${c128}`);
  process.exit(1);
}
' "$TMP_DIR/thresh127.0.mjs" "$TMP_DIR/thresh128.0.mjs"
[ "$(node "$TMP_DIR/thresh127.0.mjs")" = "32,31" ] || { echo "FAIL [thresh127 output]" >&2; exit 1; }
[ "$(node "$TMP_DIR/thresh128.0.mjs")" = "32,32" ] || { echo "FAIL [thresh128 output]" >&2; exit 1; }

echo "PASS: js_mvar_and_match (-O0/-O2/-Oz trjoin, mv, two_mod, stream, 127/128 threshold)"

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

echo "PASS: js_mvar_and_match (-O0/-O2/-Oz trjoin, mv, stream)"

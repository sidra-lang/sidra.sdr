#!/bin/sh
# End-to-end Verified Translation Validation across all Formal Pillars & Guardrails:
# 1. Maranget Pattern Match Exhaustiveness (eliminating Trap.matchFailure)
# 2. Full Concurrency (Task + MVar + Chan + !Send-state Actor) & Data-Race Freedom
# 3. Unfiltered Escape Analysis & Stack-Frame Region Memory Safety ((stack-allocs ...))
# 4. Live Codegen 40-bit GC Pointer Masks ((gc-masks ...)) & Differential Small-Step Evaluation (--eval)
# 5. Full E2E Language-Surface Suite + ~20,000-line Self-Hosted Compiler Translation Validation
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
CHECKER_BIN="${CHECKER_BIN:-./formal/.lake/build/bin/sidra-check}"
export SIDRA_RUNTIME

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_formal_verify.XXXXXX")"
SELF_HOSTED_PID=""
cleanup() {
    rc=$?
    if [ -n "$SELF_HOSTED_PID" ]; then
        kill "$SELF_HOSTED_PID" 2>/dev/null || true
        wait "$SELF_HOSTED_PID" 2>/dev/null || true
        SELF_HOSTED_PID=""
    fi
    rm -rf "$TMP_DIR"
    exit "$rc"
}
trap cleanup EXIT

# 0. Static anti-bypass guardrail: core/dump.sdr MUST NOT silently pre-filter escFnStackVars
if grep -qE 'checkStackVarInCoreDump|onlyDirectCellOpsDump' src/core/dump.sdr; then
    echo "FAIL [no_silent_escape_filter]: src/core/dump.sdr must emit raw escFnStackVars without pre-filtering!" >&2
    exit 1
fi
if ! grep -q 'isKnownCoreIntrinsic' src/core/dump.sdr; then
    echo "FAIL [fail_closed_intrinsic_allowlist]: src/core/dump.sdr must enforce isKnownCoreIntrinsic allowlist!" >&2
    exit 1
fi
echo "PASS [anti_bypass_guardrails]: raw unfiltered stack-allocs & fail-closed intrinsic allowlist enforced"

# Start Step 11 (full ~20k-line self-hosted compiler translation validation)
# in the background so it overlaps cleanly with Steps 1-10 AND Steps 12-18 on multi-core runners.
# On non-core/codegen PRs, CI sets `SIDRA_LEAN_SKIP_SELF_HOSTED=1` (B6); main/nightly/core/codegen PRs always run it.
SELF_HOSTED_LOG="$TMP_DIR/self_hosted_compiler.log"
if [ "${SIDRA_LEAN_SKIP_SELF_HOSTED:-0}" != "1" ]; then
    (
        child=""
        trap 'if [ -n "$child" ]; then kill "$child" 2>/dev/null || true; wait "$child" 2>/dev/null || true; fi; exit 143' TERM INT
        "$SIDRA_BIN" --src-root . --dump-core "$TMP_DIR/compiler.sdrcore" -e -o "$TMP_DIR/compiler.ll" src/sidra.sdr &
        child=$!
        wait "$child" || exit $?
        "$CHECKER_BIN" "$TMP_DIR/compiler.sdrcore" &
        child=$!
        wait "$child" || exit $?
    ) >"$SELF_HOSTED_LOG" 2>&1 &
    SELF_HOSTED_PID=$!
fi

# 1. Rich Core Sidra program (recursive ADT, generic Option, Concept, closure, stack-promoted while+Cell, exhaustive match)
cat > "$TMP_DIR/demo.sdr" << 'EOF'
use std.option.{Option, Some, None}

data Expr {
    Lit(Int),
    Add(Expr, Expr),
    Div(Expr, Expr),
}

concept Combine a {
    def combine(x: a, y: a): a
}

instance Combine Int {
    def combine(x, y) = x + y
}

def evalExpr(e: Expr): Option Int = match e {
    Lit(n) -> Some(n),
    Add(a, b) -> match (evalExpr(a), evalExpr(b)) {
        (Some(x), Some(y)) -> Some(combine(x, y)),
        _ -> None,
    },
    Div(a, b) -> match (evalExpr(a), evalExpr(b)) {
        (Some(x), Some(y)) -> if (y == 0) None else Some(x / y),
        _ -> None,
    },
}

def makeAdder(base: Int): Int -> Int = (x) -> base + x

def sumTo(n: Int): Int = {
    let acc = cellNew(0);
    let i = cellNew(1);
    for () {
        if (cellGet(i) <= n) {
            cellSet(acc, cellGet(acc) + cellGet(i));
            cellSet(i, cellGet(i) + 1);
            continue()
        }
    };
    cellGet(acc)
}

def main(): Void = {
    let f = makeAdder(10);
    let e = Add(Lit(f(5)), Div(Lit(84), Lit(2)));
    let r = match evalExpr(e) {
        Some(v) -> v + sumTo(5),
        None -> 0,
    };
    let _ = r;
    ()
}
EOF

"$SIDRA_BIN" --dump-core "$TMP_DIR/demo.sdrcore" -o "$TMP_DIR/demo" "$TMP_DIR/demo.sdr"
"$TMP_DIR/demo"
if ! grep -q '(fn-stack "sumTo" "acc" "i")' "$TMP_DIR/demo.sdrcore"; then
    echo "FAIL: expected sumTo stack-promoted cells (acc, i) in demo.sdrcore!" >&2
    exit 1
fi
if ! grep -q '(gc-masks' "$TMP_DIR/demo.sdrcore"; then
    echo "FAIL: expected live (gc-masks ...) section in demo.sdrcore!" >&2
    exit 1
fi
"$CHECKER_BIN" "$TMP_DIR/demo.sdrcore"

# 2. Negative type check: tampered literal type in Core IR must be rejected
if ! grep -q '(lit-int 84)' "$TMP_DIR/demo.sdrcore"; then
    echo "FAIL: expected (lit-int 84) in demo.sdrcore for negative type tamper test!" >&2
    exit 1
fi
sed 's/(lit-int 84)/(lit-bool true)/' "$TMP_DIR/demo.sdrcore" > "$TMP_DIR/demo_bad_ty.sdrcore"
if cmp -s "$TMP_DIR/demo.sdrcore" "$TMP_DIR/demo_bad_ty.sdrcore"; then
    echo "FAIL: negative type tamper sed produced no diff in demo_bad_ty.sdrcore!" >&2
    exit 1
fi
if "$CHECKER_BIN" "$TMP_DIR/demo_bad_ty.sdrcore" 2>/dev/null; then
    echo "FAIL: tampered Core IR literal type was accepted!" >&2
    exit 1
fi
echo "PASS [tampered_core_rejected]: Lean 4 checker rejected ill-typed Core IR"

# 3. Negative Pillar 1 check: deleting an ADT match arm in Core IR must be rejected by Maranget exhaustiveness verifier
python3 -c '
import sys
s = open(sys.argv[1]).read()
target = "(arm (pctor \"Expr\" 0 (pvar \"n\")) (make-data \"std.option.Option_Int\" 1 (var \"n\"))) "
assert target in s, "expected Lit arm in demo.sdrcore"
open(sys.argv[2], "w").write(s.replace(target, "", 1))
' "$TMP_DIR/demo.sdrcore" "$TMP_DIR/demo_nonexh.sdrcore"
if "$CHECKER_BIN" "$TMP_DIR/demo_nonexh.sdrcore" 2>/dev/null; then
    echo "FAIL: non-exhaustive Core IR match was accepted!" >&2
    exit 1
fi
echo "PASS [non_exhaustive_match_rejected]: Lean 4 Maranget verifier rejected non-exhaustive Core IR match"

# 3b. Negative Pillar 4 check: tampering live codegen GC pointer mask bits in (gc-masks ...) MUST be rejected!
python3 -c '
import sys
s = open(sys.argv[1]).read()
target = "(adt-masks \"Expr\" (vmask 0 (mask 0)) (vmask 1 (mask 6)) (vmask 2 (mask 6)))"
assert target in s, f"expected Expr gc-masks entry in demo.sdrcore"
# Drop pointer bit 2 (word 2 of Add(Expr, Expr)) so GC would miss the second child pointer
open(sys.argv[2], "w").write(s.replace(target, "(adt-masks \"Expr\" (vmask 0 (mask 0)) (vmask 1 (mask 2)) (vmask 2 (mask 6)))", 1))
# Forge bit 0 (tag word) as a pointer on Lit(Int)
open(sys.argv[3], "w").write(s.replace(target, "(adt-masks \"Expr\" (vmask 0 (mask 1)) (vmask 1 (mask 6)) (vmask 2 (mask 6)))", 1))
' "$TMP_DIR/demo.sdrcore" "$TMP_DIR/demo_bad_gcmask1.sdrcore" "$TMP_DIR/demo_bad_gcmask2.sdrcore"
if "$CHECKER_BIN" "$TMP_DIR/demo_bad_gcmask1.sdrcore" 2>/dev/null; then
    echo "FAIL: tampered GC pointer mask dropping pointer field bit was accepted!" >&2
    exit 1
fi
if "$CHECKER_BIN" "$TMP_DIR/demo_bad_gcmask2.sdrcore" 2>/dev/null; then
    echo "FAIL: tampered GC pointer mask setting tag-word bit 0 was accepted!" >&2
    exit 1
fi
echo "PASS [tampered_gc_masks_rejected]: Lean 4 LP64 GC layout oracle rejected wrong pointer masks"

# 4. Full Concurrent Core Sidra program (`Task` + `par` + `MVar` + `Chan` + `!Send`-state `Actor` + recursive `Tree` ADT)
cat > "$TMP_DIR/conc_demo.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.conc.{Task, spawn, await, par, MVar, mvarEmpty, mvarTake, mvarPut, Chan, chanNew, chanSend, chanRecv, chanClose, Actor, actorSpawn, actorAsk, actorSend}

data Tree {
    Leaf(Int),
    Node(Tree, Tree),
}

def sumTree(t: Tree): Int = match t {
    Leaf(n) -> n,
    Node(l, r) -> sumTree(l) + sumTree(r),
}

def makeAdder(base: Int): Int -> Int = (x) -> base + x

def applyTwice(f: Int -> Int, x: Int): Int = f(f(x))

def main(): Void = {
    let tree = Node(Leaf(10), Node(Leaf(20), Leaf(12)));
    let add5 = makeAdder(5);
    let mv: MVar Int = mvarEmpty();
    let ch: Chan Int = chanNew(4);

    // Sequential Actor encapsulating `!Send` mutable `Cell Int` state
    let counter: Actor (Cell Int) = actorSpawn(() -> cellNew(sumTree(tree)));

    // Spawned `shared` task captures `Tree`, `shared` closure `add5`, `MVar`, `Chan`,
    // and `Actor (Cell Int)`, plus mutates its own thread-local `Cell` via a `local` closure!
    let bg: Task Int = spawn(() -> {
        let localAcc = cellNew(0);
        let bumpLocal = (d: Int) -> cellSet(localAcc, cellGet(localAcc) + d);
        bumpLocal(applyTwice(add5, 0));
        mvarPut(mv, cellGet(localAcc));
        let _ = chanSend(ch, 15);
        chanClose(ch);
        actorSend(counter, (c) -> cellSet(c, cellGet(c) + 8));
        actorAsk(counter, (c) -> cellGet(c))
    });

    // Main thread simultaneously mutates its own `Cell` via `par`'s `local` left branch
    let mainCell = cellNew(1);
    let (leftRes, rightRes) = par(
        () -> {
            let step = (y: Int) -> {
                cellSet(mainCell, cellGet(mainCell) + y);
                cellGet(mainCell)
            };
            applyTwice(step, 4)
        },
        () -> applyTwice(add5, 30)
    );

    let fromMv = mvarTake(mv);
    let fromCh = match chanRecv(ch) {
        Some(v) -> v,
        None -> 0,
    };
    let total = await(bg) + leftRes + rightRes + fromMv + fromCh;
    let _ = total;
    ()
}
EOF

"$SIDRA_BIN" --dump-core "$TMP_DIR/conc_demo.sdrcore" -o "$TMP_DIR/conc_demo" "$TMP_DIR/conc_demo.sdr"
"$TMP_DIR/conc_demo"
"$CHECKER_BIN" "$TMP_DIR/conc_demo.sdrcore"

# 5. Negative Pillar 2a check: tampering a Cell-capturing `local` closure into `shared` MUST be rejected!
sed 's/(lam local/(lam shared/g' "$TMP_DIR/conc_demo.sdrcore" > "$TMP_DIR/conc_bad_mode.sdrcore"
if "$CHECKER_BIN" "$TMP_DIR/conc_bad_mode.sdrcore" 2>/dev/null; then
    echo "FAIL: Cell-capturing closure forged as 'shared' was accepted!" >&2
    exit 1
fi
echo "PASS [tampered_shared_capture_rejected]: Lean 4 checker rejected forged 'shared' closure capturing Cell"

# 6. Negative Pillar 2b check: spawning a `local` closure MUST be rejected!
sed 's/(lam shared () int/(lam local () int/' "$TMP_DIR/conc_demo.sdrcore" > "$TMP_DIR/conc_bad_spawn.sdrcore"
if "$CHECKER_BIN" "$TMP_DIR/conc_bad_spawn.sdrcore" 2>/dev/null; then
    echo "FAIL: spawning a 'local' closure was accepted!" >&2
    exit 1
fi
echo "PASS [tampered_local_spawn_rejected]: Lean 4 checker rejected spawning a 'local' closure"

# 7. Negative Pillar 3 check: forging stack-allocation `(fn-stack "main" "mainCell")` for a closure-captured Cell MUST be rejected!
python3 -c '
import sys
s = open(sys.argv[1]).read()
assert "(stack-allocs\n" in s
open(sys.argv[2], "w").write(s.replace("(stack-allocs\n", "(stack-allocs\n    (fn-stack \"main\" \"mainCell\")\n", 1))
' "$TMP_DIR/conc_demo.sdrcore" "$TMP_DIR/conc_bad_escape.sdrcore"
if "$CHECKER_BIN" "$TMP_DIR/conc_bad_escape.sdrcore" 2>/dev/null; then
    echo "FAIL: escaping closure-captured Cell forged in stack-allocs was accepted!" >&2
    exit 1
fi
echo "PASS [tampered_escaping_stack_alloc_rejected]: Lean 4 escape verifier rejected stack promotion of closure-captured Cell"

# Scope plans are emitted on the actual Core binding, including loop locals.
"$SIDRA_BIN" --dump-core "$TMP_DIR/scoped.sdrcore" -o "$TMP_DIR/scoped" tests/scope_alloc.sdr
test "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/scoped")" = SCOPE_ALLOC_OK
"$CHECKER_BIN" "$TMP_DIR/scoped.sdrcore"
python3 - "$TMP_DIR" <<'PYTHON'
from pathlib import Path
import sys

root = Path(sys.argv[1])
core = (root / "scoped.sdrcore").read_text()
for expected in ('(scope-let array (stack 104) "fixed"',
                 '(scope-let bytes (stack 16) "raw"', '(scope-let array (scratch 256) "temporary"',
                 '(scope-let string (scratch 256) "slice"',
                 '(let "pointers"',
                 '(scope-let array (stack 104) "collisionStack"',
                 '(scope-let array free "collisionHeap"'):
    assert expected in core, expected
for label, original, forged in (
    ("capacity", '(scope-let array (stack 104) "fixed"', '(scope-let array (stack 8) "fixed"'),
    ("capture", '(let "message"', '(scope-let string (scratch 256) "message"'),
    ("cross_iteration", '(let "escaping"', '(scope-let array (stack 12) "escaping"'),
    ("heap_pointer", '(let "pointers"', '(scope-let array (scratch 256) "pointers"'),
    ("pointer_stack", '(let "pointers"', '(scope-let aggregate-array (stack 256) "pointers"'),
):
    assert original in core, original
    (root / f"scoped_{label}.sdrcore").write_text(core.replace(original, forged))
for name in ("collisionStack", "collisionHeap"):
    assert core.count(f'(let "{name}"') == 1, name
# Two disjoint scopes may each be locally valid. The per-function plan table
# still requires their binding labels to be distinct.
duplicate = (
    '(fun "scopeDuplicate" () void (block '
    '(scope-let array (stack 104) "again" '
    '(apply-dir "$gs$scope$arrayNew" (lit-int 12) (lit-int 0)) (lit-unit)) '
    '(scope-let array (stack 104) "again" '
    '(apply-dir "$gs$scope$arrayNew" (lit-int 12) (lit-int 0)) (lit-unit))))'
)
(root / "scoped_duplicate.sdrcore").write_text(core.replace("(funs", "(funs " + duplicate, 1))
PYTHON
for case in capacity capture cross_iteration heap_pointer pointer_stack; do
    if "$CHECKER_BIN" "$TMP_DIR/scoped_$case.sdrcore" > "$TMP_DIR/scoped_$case.log" 2>&1; then
        echo "FAIL [scoped_$case]: tampered scope allocation accepted" >&2
        exit 1
    fi
    if ! grep -q 'invalid scope allocation' "$TMP_DIR/scoped_$case.log"; then
        cat "$TMP_DIR/scoped_$case.log" >&2
        exit 1
    fi
    echo "PASS [tampered_scoped_${case}_rejected]"
done

if "$CHECKER_BIN" "$TMP_DIR/scoped_duplicate.sdrcore" > "$TMP_DIR/scoped_duplicate.log" 2>&1; then
    echo "FAIL [scoped_duplicate]: duplicate scope labels accepted" >&2
    exit 1
fi
grep -q 'duplicate scope allocation binding' "$TMP_DIR/scoped_duplicate.log"
echo "PASS [duplicate_scoped_binding_rejected]"

"$SIDRA_BIN" verify --src-root . --fn scopeSlotLimit --fn fitsScopeSlot \
    --fn scalarWidth --fn fixedArraySlot src/core.sdr
"$SIDRA_BIN" verify --src-root . --fn escapeRank --fn joinEscape \
    --fn scopeBorrowPosition src/core/escape.sdr

cat > "$TMP_DIR/scoped_guard.sdr" <<'EOF'
use std.option.{Option, Some, None}

def guardedScope(value: Option Int, cutoff: Int): Int = {
    let outer = arrayNew(4, cutoff);
    match value {
        Some(n) if (n > cutoff) -> n,
        _ -> {
            let guardedTail = arrayNew(12, cutoff);
            arrayGet(guardedTail, 11) + arrayGet(outer, 0)
        },
    }
}

def main(): Void = {
    let ok = guardedScope(Some(7), 5) == 7 && guardedScope(Some(2), 5) == 10
        && guardedScope(None, 5) == 10;
    printLn(if (ok) "GUARDED_SCOPE_OK" else "GUARDED_SCOPE_BAD")
}
EOF
"$SIDRA_BIN" --dump-core "$TMP_DIR/scoped_guard.sdrcore" -o "$TMP_DIR/scoped_guard" "$TMP_DIR/scoped_guard.sdr"
test "$("$TMP_DIR/scoped_guard")" = GUARDED_SCOPE_OK
grep -Eq '\(scope-let array \(stack 104\) "(\$co\$[0-9]+\$)?guardedTail"' "$TMP_DIR/scoped_guard.sdrcore"
grep -Eq '\(scope-let array \(stack 104\) "__sdr_scope\$[0-9]+\$(\$co\$[0-9]+\$)?guardedTail"' "$TMP_DIR/scoped_guard.sdrcore"
"$CHECKER_BIN" "$TMP_DIR/scoped_guard.sdrcore"
echo "PASS [guarded_match_scoped_continuation]"

# Container certificates cover the live native plan and its original aliases.
"$SIDRA_BIN" --dump-core "$TMP_DIR/containers.sdrcore" -o "$TMP_DIR/containers" tests/owned_container.sdr
test "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/containers")" = OWNED_CONTAINER_OK
"$CHECKER_BIN" "$TMP_DIR/containers.sdrcore"
"$SIDRA_BIN" --dump-core "$TMP_DIR/container_aliases.sdrcore" -o "$TMP_DIR/container_aliases" tests/public_container_alias.sdr
test "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/container_aliases")" = PUBLIC_ALIAS_OK
"$CHECKER_BIN" "$TMP_DIR/container_aliases.sdrcore"
"$SIDRA_BIN" --dump-core "$TMP_DIR/container_edges.sdrcore" -o "$TMP_DIR/container_edges" tests/container_cert_edges.sdr
test "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/container_edges")" = CONTAINER_CERT_EDGES_OK
"$CHECKER_BIN" "$TMP_DIR/container_edges.sdrcore"
# Rename just one projection to produce the positive control for the forged certificate.
python3 - tests/container_cert_edges.sdr "$TMP_DIR/unique_projections.sdr" <<'PYTHON'
from pathlib import Path
import sys

src = Path(sys.argv[1]).read_text(encoding="utf-8")
old = "Pocket(_, c) -> c <- 42"
new = "Pocket(_, other) -> other <- 42"
count = src.count(old)
assert count == 1, f"expected exactly 1 occurrence of {old!r}, found {count}"
Path(sys.argv[2]).write_text(src.replace(old, new, 1), encoding="utf-8")
PYTHON
"$SIDRA_BIN" --dump-core "$TMP_DIR/unique_projections.sdrcore" -o "$TMP_DIR/unique_projections" "$TMP_DIR/unique_projections.sdr"
test "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/unique_projections")" = CONTAINER_CERT_EDGES_OK
"$CHECKER_BIN" "$TMP_DIR/unique_projections.sdrcore"
"$SIDRA_BIN" --dump-core "$TMP_DIR/guarded_container.sdrcore" -o "$TMP_DIR/guarded_container" tests/guarded_container.sdr
test "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/guarded_container")" = GUARD_OK
"$CHECKER_BIN" "$TMP_DIR/guarded_container.sdrcore"
python3 - "$TMP_DIR" <<'PYTHON'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
core = (root / "containers.sdrcore").read_text()
assert '(group "p" (owned "contents") (cell "size"))' in core
assert '(container "$gs$owned$0$0$addPocket" (params 0 0)' in core
for fn_name in (
    "$gs$borrow$0$std.map.mapInsertFast_Int_String",
    "$gs$borrow$0$std.map.mapInsertGrow_Int_String",
    "$gs$borrow$0$std.map.mapInsertFast_String_String",
    "$gs$borrow$0$std.map.mapInsertGrow_String_String",
):
    assert re.search(
        rf'\(container "{re.escape(fn_name)}" \(params 0\)[^\n]*\(slots "counts" "table"\)',
        core,
    ), f"missing borrow certificate for {fn_name}"
bad_mode, count = re.subn(r'(\(group "map" )\(cell ', r'\1(owned ', core, count=1)
assert count == 1
(root / "bad_container_scanned.sdrcore").write_text(bad_mode)
old_use = '(cell-set (var "contents") (var "grown"))'
stale = '(block ' + old_use + ' (apply-dir "$gs$scope$arrayLen$1" (var "old")) (lit-unit))'
lines = core.splitlines()
for i, line in enumerate(lines):
    if '(fun "$gs$owned$0$0$addPocket"' in line:
        assert old_use in line
        lines[i] = line.replace(old_use, stale, 1)
        break
else:
    raise AssertionError("expected a real owned resize")
(root / "bad_container_dangling.sdrcore").write_text("\n".join(lines) + "\n")
removed, count = re.subn(r'^    \(container "\$gs\$owned\$0\$0\$addPocket".*\n', '', core, count=1, flags=re.M)
assert count == 1
(root / "bad_container_missing.sdrcore").write_text(removed)

edges = (root / "container_edges.sdrcore").read_text()
for caller, project in [('nestedCaller', 'nestedProject'), ('nestedRebindCaller', 'nestedRebind')]:
    assert f'(container "{caller}" (params) (groups (group "p" (cell "contents") (cell "size")))' in edges
    assert f'(container "$gs$borrow$0${project}" (params 0)' in edges
    assert f'owned$0$0${project}' not in edges
assert not re.search(r'\(container "\$gs\$[^"]*\$branchTouch"', edges)
assert '(container "twin" (params) (groups (group "a" (owned "aa") (cell "an")) (group "b" (owned "ba") (cell "bn")))' in edges
assert re.search(r'\(container "mixed".*\(group "p" \(owned "contents"\) \(cell "size"\)\)', edges)
assert not re.search(r'\(container "mixed".*\(group "buf" \(owned ', edges)
assert '(container "main" (params) (groups (group "current" (owned "contents") (cell "size")))' in edges
assert re.search(r'\(fun "main" .*\(let "__glob\$globalPocket" \(let "contents"', edges)
lifted = re.search(r'\(container "(make\.inner\.closure[^"]*)" .*\(owned ', edges)
assert lifted and '$flat$' not in lifted[1]
assert re.search(r'\(fun "' + re.escape(lifted[1]) + r'" .*\$seed" int\)', edges)

unique = (root / "unique_projections.sdrcore").read_text()
borrower = '$gs$owned$0$0$branchTouch'
assert f'(container "{borrower}" (params 0 0)' in unique
lines = unique.splitlines()
for i, line in enumerate(lines):
    if f'(fun "{borrower}"' in line:
        assert '(pvar "c") wild' in line and 'wild (pvar "other")' in line
        # Keep the certificate's name sets consistent with both Core projections.
        lines[i] = line.replace('"other"', '"c"')
    if f'(container "{borrower}"' in line:
        assert ' "other"' in line
        lines[i] = line.replace(' "other"', '')
(root / "bad_container_branch_bind.sdrcore").write_text("\n".join(lines) + "\n")

guarded = (root / "guarded_container.sdrcore").read_text()
assert re.search(r'\(container "\$gs\$owned\$0\$0\$setLength" .*\(slots "lengthSlot" "__sdr_container\$[0-9]+\$lengthSlot"\)', guarded)
assert re.search(r'\(container "\$gs\$owned\$0\$0\$replaceItems" .*'
                 r'\(slots "storage" "__sdr_container\$[0-9]+\$storage"\) '
                 r'\(buffers "storage" "__sdr_container\$[0-9]+\$storage"\) '
                 r'\(moves "replacement" "__sdr_container\$[0-9]+\$replacement"\)', guarded)
PYTHON
for case in scanned dangling missing branch_bind; do
    if "$CHECKER_BIN" "$TMP_DIR/bad_container_$case.sdrcore" > "$TMP_DIR/bad_container_$case.log" 2>&1; then
        echo "FAIL [container_$case]: forged container certificate accepted" >&2
        exit 1
    fi
    grep -Eq 'invalid container ownership|missing container borrower certificate' "$TMP_DIR/bad_container_$case.log"
    echo "PASS [tampered_container_${case}_rejected]"
done
"$SIDRA_BIN" verify --src-root . --fn groupWidth --fn scalarBufferPosition \
    --fn byteCopyPosition --fn advanceBufferEpoch --fn joinBufferEpoch src/unique_container.sdr
"$SIDRA_BIN" verify --src-root . --fn containerCellFlagOffset --fn scopedPointerSlotFits \
    --dump-core "$TMP_DIR/pointer_layout.sdrcore" src/codegen/ir.sdr
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/pointer_layout.sdrcore"

sed 's/^= 2 <= fields \&\& fields <= 8$/= 1 <= fields \&\& fields <= 8/' \
    src/unique_container.sdr > "$TMP_DIR/container_wrong_width.sdr"
grep -q '^= 1 <= fields && fields <= 8$' "$TMP_DIR/container_wrong_width.sdr"
if "$SIDRA_BIN" verify --src-root . --fn groupWidth "$TMP_DIR/container_wrong_width.sdr" \
    > "$TMP_DIR/container_wrong_width.log" 2>&1; then
    echo "FAIL [container_width_lower_bound]: accepted a one-cell group" >&2
    exit 1
fi
grep -q 'ensures' "$TMP_DIR/container_wrong_width.log"
echo "PASS [container_width_lower_bound]"
(cd formal && lake env lean tests/container_execution.lean)
echo "PASS [container_execution_uses_core_operands]"

"$SIDRA_BIN" --dump-core "$TMP_DIR/pointer_arrays.sdrcore" -o "$TMP_DIR/pointer_arrays" tests/pointer_array_scope.sdr
test "$(SIDRA_GC_HEAP_WORDS=4096 SIDRA_THREADS=4 "$TMP_DIR/pointer_arrays")" = POINTER_ARRAY_SCOPE_OK
"$CHECKER_BIN" "$TMP_DIR/pointer_arrays.sdrcore"
python3 - "$TMP_DIR" <<'PYTHON'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
core = (root / "pointer_arrays.sdrcore").read_text()
# Pure Perceus RC manages aggregate pointer arrays via RC (`let "slots"`), while
# still emitting verified container borrow/group certificates and noscan array layouts.
assert '(let "slots"' in core
for fn_name in (
    "$gs$borrow$0$std.vec.vecPushFast_String",
    "$gs$borrow$0$std.vec.vecPush_String",
    "$gs$borrow$0$std.vec.vecPushFast_Token",
    "$gs$borrow$0$std.vec.vecPush_Token",
):
    assert re.search(
        rf'\(container "{re.escape(fn_name)}" \(params 0\)[^\n]*\(slots "arrCell" "lenCell"\)',
        core,
    ), f"missing borrow certificate for {fn_name}"
assert '(group "basket" (cell "contents") (cell "count"))' in core
noscan = re.search(r'^    \(array-layout "\$gs\$scope\$arrayNewZeroed[^"]*" noscan-array 8 \(slots\)\)$', core, re.M)
assert noscan, "expected native noscan array layout"
original = noscan.group()
for label, replacement in (
    ("stride", original.replace("noscan-array 8", "noscan-array 16")),
    ("forged_slot", original.replace("(slots)", "(slots 0)")),
    ("category", original.replace("noscan-array 8 (slots)", "pointer-array 8 (slots 0)")),
    ("absent_layout", ""),
):
    assert replacement != original
    (root / f"pointer_{label}.sdrcore").write_text(core.replace(original, replacement, 1))

lines = core.splitlines()
for i, line in enumerate(lines):
    if '(fun "escaping"' in line:
        assert '(let "returned"' in line
        lines[i] = line.replace('(let "returned"', '(scope-let aggregate-array free "returned"', 1)
        break
else:
    raise AssertionError("expected an escaping array allocation")
(root / "pointer_escape.sdrcore").write_text("\n".join(lines) + "\n")
PYTHON
for case in escape stride forged_slot category absent_layout; do
    if "$CHECKER_BIN" "$TMP_DIR/pointer_$case.sdrcore" > "$TMP_DIR/pointer_$case.log" 2>&1; then
        echo "FAIL [pointer_$case]: forged pointer array certificate accepted" >&2
        exit 1
    fi
    grep -Eq 'invalid container ownership|invalid scope allocation|invalid (scoped|container) array layout' "$TMP_DIR/pointer_$case.log"
    echo "PASS [tampered_pointer_${case}_rejected]"
done


# Native LLVM values and the Core ABI oracle agree past the old depth cutoff.
"$SIDRA_BIN" --dump-core "$TMP_DIR/warm33.sdrcore" -o "$TMP_DIR/warm33" tests/warm33.sdr
test "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/warm33")" = WARM33_OK
"$CHECKER_BIN" "$TMP_DIR/warm33.sdrcore"
python3 - "$TMP_DIR" <<'PYTHON'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
core = (root / "warm33.sdrcore").read_text()
for name in ("N31", "N32", "N33", "N34"):
    assert f'(adt-masks "{name}" (vmask 0 unboxed))' in core, name
    decl = re.search(r'\(extern "([^"]+)" \(\("p0" int\)\) \(mut-array \(adt "' + name + r'"\)\)\)', core)
    assert decl, name
    allocator = decl.group(1)
    layout = f'(array-layout "{allocator}" pointer-array 16 (slots 0 8))'
    assert layout in core, name
    if name == "N34":
        for case_name, forged in (
            ("gc_fallback", f'(array-layout "{allocator}" gc-array 0 (slots))'),
            ("bad_stride", f'(array-layout "{allocator}" pointer-array 24 (slots 0 8))'),
            ("missing_slot", f'(array-layout "{allocator}" pointer-array 16 (slots 0))'),
        ):
            (root / f"warm33_{case_name}.sdrcore").write_text(core.replace(layout, forged, 1))
PYTHON
for case_name in gc_fallback bad_stride missing_slot; do
    if "$CHECKER_BIN" "$TMP_DIR/warm33_${case_name}.sdrcore" > "$TMP_DIR/warm33_${case_name}.log" 2>&1; then
        echo "FAIL [deep_pointer_array_layout_${case_name}]: forged layout accepted" >&2
        exit 1
    fi
    grep -q 'invalid scoped array layout' "$TMP_DIR/warm33_${case_name}.log"
done
echo "PASS [deep_pointer_array_layout_matches_llvm]"

# Exercise a large, long-lived registered array across repeated collections.
"$SIDRA_BIN" --dump-core "$TMP_DIR/pointer_retained.sdrcore" -o "$TMP_DIR/pointer_retained" tests/retained_pointer_array.sdr
"$CHECKER_BIN" "$TMP_DIR/pointer_retained.sdrcore"
test "$(SIDRA_THREADS=1 "$TMP_DIR/pointer_retained" 4000000 2000000 | cut -d ' ' -f 1)" = 12888897
echo "PASS [retained_sparse_pointer_array]"

# Region descriptors are part of the actual Core dump, including cloned
# continuations, lifted closure bodies and the separate global initializer.
"$SIDRA_BIN" --dump-core "$TMP_DIR/region.sdrcore" -o "$TMP_DIR/region" tests/scope_region.sdr
test "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/region")" = SCOPE_REGION_OK
"$CHECKER_BIN" "$TMP_DIR/region.sdrcore"
(cd formal && lake env lean tests/scope_region.lean)

for fixture in dual combine independent; do
    case "$fixture" in
        dual) expected=DUAL_OK; scopes=1; entries=3 ;;
        combine) expected=252; scopes=1; entries=3 ;;
        independent) expected=INDEPENDENT_OK; scopes=2; entries=4 ;;
    esac
    "$SIDRA_BIN" --dump-core "$TMP_DIR/region-$fixture.sdrcore" \
        -o "$TMP_DIR/region-$fixture" "tests/scope_region_$fixture.sdr"
    test "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/region-$fixture")" = "$expected"
    "$CHECKER_BIN" "$TMP_DIR/region-$fixture.sdrcore"
    test "$(grep -c '^    (scope ' "$TMP_DIR/region-$fixture.sdrcore")" = "$scopes"
    test "$(grep -c '^    (callee ' "$TMP_DIR/region-$fixture.sdrcore")" = "$entries"
done
echo "PASS [nested_region_families]"

"$SIDRA_BIN" --dump-core "$TMP_DIR/region-global.sdrcore" \
    -o "$TMP_DIR/region-global" tests/scope_region_global.sdr
test "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/region-global")" = 31
"$CHECKER_BIN" "$TMP_DIR/region-global.sdrcore"
grep -qE '^    \(callee "\$gs\$region\$[0-9]+\$local" "Chain" noscan ' "$TMP_DIR/region-global.sdrcore"
grep -qE '^    \(fun "\$gs\$region\$[0-9]+\$local" .*\("__glob\$seed" \(adt "Chain"\)\)' "$TMP_DIR/region-global.sdrcore"
echo "PASS [out_region_ordinary_global_parameter]"

"$SIDRA_BIN" --dump-core "$TMP_DIR/region-scanned.sdrcore" \
    -o "$TMP_DIR/region-scanned" tests/scanned_region.sdr
test "$(SIDRA_GC_HEAP_WORDS=4096 SIDRA_THREADS=4 "$TMP_DIR/region-scanned")" = SCANNED_REGION_OK
"$CHECKER_BIN" "$TMP_DIR/region-scanned.sdrcore"

python3 - "$TMP_DIR" <<'PYTHON'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
core = (root / "region.sdrcore").read_text()
scanned = (root / "region-scanned.sdrcore").read_text()
scope = '    (scope "guarded" "guardedValues" "Chain" noscan (node 0 0 0) (node 1 2 0))'
assert scope in core
assert re.search(r'\(scope "guarded" "__sdr_region\$[0-9]+\$guardedValues" "Chain" noscan ', core)
assert re.search(r'\(scope "make.inner.closure[^"]+" "[^"]*capturedValues" "Chain" noscan ', core)
assert ('(let "__glob$globalChain" (apply-dir "build"' in core or '(let "__glob$globalChain" (make-data "Chain"' in core) and '(let "__glob$globalChain" (apply-dir "$gs$region$' not in core
# Pure Perceus RC restricts ScopeRegion exclusively to `noscan` recursive ADTs (no GC `scanned` regions).
assert ' scanned (' not in core and ' scanned (' not in scanned

forged = {
    "duplicate": core.replace(scope, scope + "\n" + scope, 1),
    "absent_anchor": core.replace(scope + "\n", "", 1),
    "wrong_mode": core.replace(scope, scope.replace(" noscan ", " scanned "), 1),
    "wrong_mask": core.replace(scope, scope.replace("(node 1 2 0)", "(node 1 2 1)"), 1),
    "wrong_words": core.replace(scope, scope.replace("(node 1 2 0)", "(node 1 3 0)"), 1),
    "forged_binding": core.replace(scope, scope.replace('"guardedValues"', '"prefix"'), 1),
}
forged["missing_callee"], n = re.subn(
    r'^    \(callee "\$gs\$region\$[^"]+\$total" "Chain".*\)\n', "", core, count=1, flags=re.M
)
assert n == 1
forged["escaping_call"], n = re.subn(
    r'\(apply-dir "\$gs\$region\$[^"]+\$total" \(var "guardedValues"\)\)',
    '(apply-dir "total" (var "guardedValues"))', core, count=1
)
assert n == 1
for case, program in forged.items():
    assert program != core
    (root / f"region_{case}.sdrcore").write_text(program)

ty, value, pat = "String", 'text + "!"', "leaf"
for _ in range(34):
    ty, value, pat = f"(Bool, {ty})", f"(false, {value})", f"(_, {pat})"
(root / "region_deep.sdr").write_text(f'''
extern "rc_trim" def collect(): Void
data Chain {{ End, Link({ty}, Chain) }}
def build(text: String, count: Int): Chain =
    if (count == 0) End else Link({value}, build(text, count - 1))
def local(text: String): String = {{
    let chain = build(text, 2);
    collect();
    match chain {{
        End -> "",
        Link({pat}, _) -> leaf,
    }}
}}
def main(): Void = printLn(local("deep"))
''')
PYTHON
for case in duplicate absent_anchor wrong_mode wrong_mask wrong_words forged_binding missing_callee escaping_call; do
    if "$CHECKER_BIN" "$TMP_DIR/region_$case.sdrcore" > "$TMP_DIR/region_$case.log" 2>&1; then
        echo "FAIL [region_$case]: forged region certificate accepted" >&2
        exit 1
    fi
    grep -Eq 'invalid region ownership|duplicate region certificate|invalid region layout|missing Out-Region' \
        "$TMP_DIR/region_$case.log"
    echo "PASS [tampered_region_${case}_rejected]"
done
"$SIDRA_BIN" --dump-core "$TMP_DIR/region_deep.sdrcore" -o "$TMP_DIR/region_deep" "$TMP_DIR/region_deep.sdr"
if grep -q ' scanned (' "$TMP_DIR/region_deep.sdrcore"; then
    echo "FAIL [deeply_nested_region_layout]: unexpected GC scanned region emitted under Perceus RC" >&2
    exit 1
fi
test "$("$TMP_DIR/region_deep")" = 'deep!'
"$CHECKER_BIN" "$TMP_DIR/region_deep.sdrcore"
echo "PASS [deeply_nested_region_layout]"

"$SIDRA_BIN" verify --src-root . --fn regionWordCount \
    --dump-core "$TMP_DIR/region_contracts.sdrcore" src/scope_region.sdr
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/region_contracts.sdrcore"

sed 's@^\([[:space:]]*\)= (bytes + 7) / 8$@\1= bytes / 8@' src/scope_region.sdr > "$TMP_DIR/region_bad_align.sdr"
if cmp -s src/scope_region.sdr "$TMP_DIR/region_bad_align.sdr"; then
    echo "FAIL [region_contract_align_sed]: mutation did not modify src/scope_region.sdr" >&2
    exit 1
fi
if "$SIDRA_BIN" verify --src-root . --fn regionWordCount --dump-core "$TMP_DIR/region_bad_align.sdrcore" \
    "$TMP_DIR/region_bad_align.sdr" > "$TMP_DIR/region_bad_align.log" 2>&1; then
    echo "FAIL [region_contract_align]: Sidra accepted a broken region kernel" >&2
    exit 1
fi
grep -q 'ensures' "$TMP_DIR/region_bad_align.log"
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/region_bad_align.sdrcore" > "$TMP_DIR/region_bad_align.lean.log" 2>&1; then
    echo "FAIL [region_contract_align]: Lean VCG accepted a broken region kernel" >&2
    exit 1
fi
grep -q "Z3: 'sat'" "$TMP_DIR/region_bad_align.lean.log"
echo "PASS [region_descriptor_and_layout_contracts]"

# 8. Conformance: INT_MIN / -1 wraps cleanly (no LLVM UB) and div-by-zero traps cleanly
cat > "$TMP_DIR/div_ov.sdr" << 'EOF'
use std.str.intToStr
def safeDiv(a: Int, b: Int): Int = a / b
def safeRem(a: Int, b: Int): Int = a % b
def main() = {
    let minVal = -9223372036854775807 - 1;
    printLn(intToStr(safeDiv(minVal, -1)) + "|" + intToStr(safeRem(minVal, -1)))
}
EOF
"$SIDRA_BIN" -o "$TMP_DIR/div_ov" "$TMP_DIR/div_ov.sdr"
OUT="$("$TMP_DIR/div_ov")"
if [ "$OUT" != "-9223372036854775808|0" ]; then
    echo "FAIL [int_min_div_neg1]: expected '-9223372036854775808|0', got '$OUT'" >&2
    exit 1
fi
echo "PASS [int_min_div_neg1]: $OUT"

cat > "$TMP_DIR/div_zero.sdr" << 'EOF'
def boom(a: Int, b: Int): Int = a / b
def main() = { let _ = boom(10, 0); () }
EOF
"$SIDRA_BIN" -o "$TMP_DIR/div_zero" "$TMP_DIR/div_zero.sdr"
if "$TMP_DIR/div_zero" 2>"$TMP_DIR/div_zero.err"; then
    echo "FAIL [div_by_zero_trap]: expected trap, got exit 0" >&2
    exit 1
fi
echo "PASS [div_by_zero_trap]: $(cat "$TMP_DIR/div_zero.err")"

# 8b. Operational Semantics Differential Testing (`sidra-check --eval` vs Native LLVM Binary):
#     Evaluates pure Core IR via Lean's proven `runSteps` small-step reducer and asserts
#     bit-for-bit agreement with the compiled native binary!
cat > "$TMP_DIR/diff_sem.sdr" << 'EOF'
use std.option.{Option, Some, None}

data Pack {
    MkPack(Int, Int, String),
}

data SeqTree {
    SLeaf(Int),
    SBranch(SeqTree, SeqTree),
}

def foldSeqTree(t: SeqTree): Int = match t {
    SLeaf(v) -> v,
    SBranch(l, r) -> foldSeqTree(l) * 3 + foldSeqTree(r),
}

def classifyGuard(p: Pack): Int = match p {
    MkPack(a, b, tag) if (a > b && tag == "hi") -> a - b,
    MkPack(a, b, _) -> a + b,
}

def computeConformance(): String = {
    let min64 = -9223372036854775807 - 1;
    let max64 = 9223372036854775807;
    let wrapAdd = max64 + 1;
    let wrapDiv = min64 / (-1);
    let wrapRem = min64 % (-1);
    let sh1 = (-16) >> 2;
    let sh2 = (-16) >>> 60;
    let shMask = 1 << 67;
    let bitMix = ((0x5A ^ 0x0F) & (~0x03)) | 0x100;
    let sc1 = if (false && (1 / 0 == 0)) 99 else 11;
    let sc2 = if (true || (1 / 0 == 0)) 22 else 88;
    let cCmp = if ('A' < 'Z' && 'z' > 'a' && 'x' == 'x') 7 else 0;
    let sCmp = if ("ab" + "cd" == "abcd" && "abc" < "abd" && "z" > "a") 9 else 0;
    let acc = cellNew(0);
    let k = cellNew(1);
    for () {
        if (cellGet(k) <= 6) {
            let cur = cellGet(k);
            let f = (x: Int) -> x * cur + 1;
            cellSet(acc, cellGet(acc) + f(2));
            cellSet(k, cur + 1);
            continue()
        }
    };
    let treeVal = foldSeqTree(SBranch(SLeaf(4), SBranch(SLeaf(5), SLeaf(2))));
    let g1 = classifyGuard(MkPack(10, 3, "hi"));
    let g2 = classifyGuard(MkPack(10, 3, "lo"));
    let ok =
        wrapAdd == min64
        && wrapDiv == min64
        && wrapRem == 0
        && sh1 == -4
        && sh2 == 15
        && shMask == 8
        && bitMix == 340
        && sc1 + sc2 == 33
        && cCmp == 7
        && sCmp == 9
        && cellGet(acc) == 48
        && treeVal == 29
        && g1 == 7
        && g2 == 13;
    if (ok) "CONFORMANCE_OK:29:48:340" else "CONFORMANCE_MISMATCH"
}

def main(): Void = printLn(computeConformance())
EOF
"$SIDRA_BIN" --dump-core "$TMP_DIR/diff_sem.sdrcore" -o "$TMP_DIR/diff_sem" "$TMP_DIR/diff_sem.sdr"
"$CHECKER_BIN" "$TMP_DIR/diff_sem.sdrcore"
NATIVE_DIFF_OUT="$("$TMP_DIR/diff_sem")"
LEAN_DIFF_OUT="$("$CHECKER_BIN" --eval computeConformance "$TMP_DIR/diff_sem.sdrcore")"
if [ "$NATIVE_DIFF_OUT" != "$LEAN_DIFF_OUT" ] || [ "$NATIVE_DIFF_OUT" != "CONFORMANCE_OK:29:48:340" ]; then
    echo "FAIL [differential_semantics]: native='$NATIVE_DIFF_OUT' vs lean='$LEAN_DIFF_OUT'" >&2
    exit 1
fi
echo "PASS [differential_semantics]: native binary == Lean small-step --eval ($LEAN_DIFF_OUT)"

# 9. Full-spectrum Core translation validation: Int64, Float, Float32, Char, MutArray,
#    ForeignPtr/local Ptr FFI, pattern guards, global Cell, while+`?`, and shadowed param Cell
cat > "$TMP_DIR/full_ext.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use sys.ffi.{withStack, setByte, byteAt}

def gCounter: Cell Int = cell 10

def bumpGlobalAndShadow(x: Cell Int, n: Int): Int = {
    gCounter <- @gCounter + n;
    let x = cell (n * 2);
    let i = cell 0;
    for () {
        if (@i < 3) {
            let loopCell = cell (@i + 1);
            x <- @x + @loopCell;
            i <- @i + 1;
            continue()
        }
    };
    @x
}

def scanLoopTry(xs: List Int): Result Int String = {
    let acc = cell 0;
    let cur = cell xs;
    for () {
        match @cur {
            Cons(v, rest) if (v >= 0) -> {
                acc <- @acc + v;
                cur <- rest;
                continue()
            },
            Cons(_, _) -> {
                let _ = Err("neg")?;
                ()
            },
            Nil -> (),
        }
    };
    Ok(@acc)
}

def main(): Void = {
    let i64v = (7 << 4) + 3;
    let fv = 3.5 * 2.0 - 1.0;
    let f32v = floatToF32(fv) + floatToF32(1.5);
    let ch = 'G';
    let arr = arrayNew(4, i64v);
    arraySet(arr, 1, floatToInt(fv) + f32ToInt(f32v));
    let stackByte = withStack(16, (p) -> {
        setByte(p, 0, charToInt(ch));
        byteAt(p, 0)
    });
    let pBox = cell 1;
    let s1 = bumpGlobalAndShadow(pBox, stackByte - 70);
    let s2 = match scanLoopTry([1, 2, 3]) {
        Ok(v) -> v,
        Err(_) -> 0,
    };
    let _ = arrayGet(arr, 1) + s1 + s2 + @gCounter;
    ()
}
EOF
"$SIDRA_BIN" --dump-core "$TMP_DIR/full_ext.sdrcore" -o "$TMP_DIR/full_ext" "$TMP_DIR/full_ext.sdr"
"$TMP_DIR/full_ext"
"$CHECKER_BIN" "$TMP_DIR/full_ext.sdrcore"

# 10. Full Language-Surface E2E Suite Translation Validation:
#     Extract every positive standalone `.sdr` test program from `tests/run_tests.sh`
#     (covering HKT, FunDeps, MTL, generic derive, Float32, Ptr/ForeignPtr,
#     ImmArray/parTabulate, extern data structs, cFnPtr, radix/_ literals, sys.fs, sys.proc,
#     std.toml.patch, codec.json, Task/MVar/Chan/Actor, etc.) and verify each with Lean 4!
mkdir -p "$TMP_DIR/e2e_suite"
python3 - tests/run_tests.sh "$TMP_DIR/e2e_suite" << 'PY'
import os, re, sys

src = open(sys.argv[1], encoding="utf-8").read()
out_dir = sys.argv[2]
pat = re.compile(r'cat > "\$TMP_DIR/([A-Za-z0-9_]+\.sdr)" << \'EOF\'\n(.*?)\nEOF\n((?:[^\n]*\n){1,4})', re.S)

extracted = []
for m in pat.finditer(src):
    name, body, tail = m.group(1), m.group(2), m.group(3)
    tail_lines = [ln.strip() for ln in tail.splitlines() if ln.strip()]
    is_pos = False
    is_nomain = False
    for ln in tail_lines:
        if ln.startswith('if "$SIDRA_BIN"') or ln.startswith('assert_compile_fails'):
            break
        if ln.startswith('"$SIDRA_BIN"'):
            if not ln.startswith('"$SIDRA_BIN" check ') and "--pkg" not in tail and "--src-root" not in tail and " -L " not in tail:
                is_pos = True
                if "--no-main" in tail:
                    is_nomain = True
            break
    if is_pos:
        out_path = os.path.join(out_dir, name)
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(body + "\n")
        extracted.append((name, is_nomain))

if len(extracted) < 20:
    print(f"FAIL: expected >= 20 positive E2E .sdr programs, found {len(extracted)}", file=sys.stderr)
    sys.exit(1)

with open(os.path.join(out_dir, "manifest.txt"), "w", encoding="utf-8") as mf:
    for name, is_nomain in extracted:
        mf.write(f"{name} {'1' if is_nomain else '0'}\n")
PY

E2E_COUNT="$(python3 - "$SIDRA_BIN" "$CHECKER_BIN" "$TMP_DIR/e2e_suite" << 'PY'
import concurrent.futures, os, subprocess, sys

sidra_bin, checker_bin, suite_dir = sys.argv[1], sys.argv[2], sys.argv[3]
jobs = []
with open(os.path.join(suite_dir, "manifest.txt"), encoding="utf-8") as mf:
    for line in mf:
        parts = line.strip().split()
        if len(parts) == 2:
            jobs.append((parts[0], parts[1] == "1"))

def check_one(item):
    sdr_name, is_nomain = item
    sdr_path = os.path.join(suite_dir, sdr_name)
    sdrcore_path = os.path.join(suite_dir, f"{sdr_name}.sdrcore")
    ll_path = os.path.join(suite_dir, f"{sdr_name}.ll")
    cmd = [sidra_bin] + (["--no-main"] if is_nomain else []) + ["--dump-core", sdrcore_path, "-e", "-o", ll_path, sdr_path]
    r1 = subprocess.run(cmd, capture_output=True, text=True)
    if r1.returncode != 0:
        raise RuntimeError(f"{sdr_name} compile failed:\n{r1.stdout}\n{r1.stderr}")
    r2 = subprocess.run([checker_bin, sdrcore_path], capture_output=True, text=True)
    if r2.returncode != 0:
        raise RuntimeError(f"{sdr_name} sidra-check failed:\n{r2.stdout}\n{r2.stderr}")
    return sdr_name

workers = min(max(os.cpu_count() or 2, 2), 8)
with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
    results = list(pool.map(check_one, jobs))
print(len(results))
PY
)"
echo "PASS [e2e_suite_translation_validation]: all $E2E_COUNT positive E2E language-surface programs verified by Lean 4 sidra-check"

# Step 11 (`SELF_HOSTED_PID`) continues running in parallel with Steps 12-18 and is awaited at the end of the script.

# 12. Lean 4 VCG Soundness Self-Check + Live Compiler-to-Lean Cross-Verification
"$CHECKER_BIN" --verify-vcg

cat > "$TMP_DIR/vcg_pos.sdr" << 'EOF'
def safeDiv(a: Int, b: Int): Int
    requires b != 0
    = a / b

def maskedShift(x: Int, k: Int): Int =
    x << k

def main(): Void = {
    let _ = safeDiv(10, 2);
    let _ = maskedShift(1, 35);
    ()
}
EOF
"$SIDRA_BIN" verify --dump-core "$TMP_DIR/vcg_pos.sdrcore" "$TMP_DIR/vcg_pos.sdr" >/dev/null
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_pos.sdrcore"

cat > "$TMP_DIR/vcg_neg_float.sdr" << 'EOF'
def cmpFloat(x: Float, y: Float): Bool = x == y
def main(): Void = ()
EOF
"$SIDRA_BIN" verify --dump-core "$TMP_DIR/vcg_neg_float.sdrcore" "$TMP_DIR/vcg_neg_float.sdr" >/dev/null 2>&1 || true
test -s "$TMP_DIR/vcg_neg_float.sdrcore"
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_neg_float.sdrcore" 2>/dev/null; then
    echo "FAIL [vcg_cross_neg_float]: Lean VCG accepted unmodeled Float equality!" >&2
    exit 1
fi

cat > "$TMP_DIR/vcg_neg_loop.sdr" << 'EOF'
def unannotatedLoop(n: Int): Int = {
    let i = cellNew(0);
    for () {
        if (cellGet(i) < n) {
            cellSet(i, cellGet(i) + 1);
            continue()
        }
    };
    cellGet(i)
}
def main(): Void = ()
EOF
"$SIDRA_BIN" verify --dump-core "$TMP_DIR/vcg_neg_loop.sdrcore" "$TMP_DIR/vcg_neg_loop.sdr" >/dev/null 2>&1 || true
test -s "$TMP_DIR/vcg_neg_loop.sdrcore"
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_neg_loop.sdrcore" 2>/dev/null; then
    echo "FAIL [vcg_cross_neg_loop]: Lean VCG accepted unannotated loop!" >&2
    exit 1
fi

# R2 + R5: Modeled but contract-violating programs (even uncalled by `main`) MUST be rejected by BOTH `sidra verify` AND `sidra-check --verify-vcg`!
cat > "$TMP_DIR/vcg_bad_ens.sdr" << 'EOF'
def badEns(x: Int): Int
    ensures r -> r != 7
= x
def main(): Void = ()
EOF
if "$SIDRA_BIN" verify --dump-core "$TMP_DIR/vcg_bad_ens.sdrcore" "$TMP_DIR/vcg_bad_ens.sdr" >/dev/null 2>&1; then
    echo "FAIL [vcg_cross_bad_ens_compiler]: sidra verify accepted violated ensures!" >&2
    exit 1
fi
test -s "$TMP_DIR/vcg_bad_ens.sdrcore"
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_bad_ens.sdrcore" 2>/dev/null; then
    echo "FAIL [vcg_cross_bad_ens_lean]: Lean sidra-check --verify-vcg accepted violated ensures!" >&2
    exit 1
fi

cat > "$TMP_DIR/vcg_div_zero.sdr" << 'EOF'
def divZero(): Int = 1 / 0
def main(): Void = ()
EOF
if "$SIDRA_BIN" verify --dump-core "$TMP_DIR/vcg_div_zero.sdrcore" "$TMP_DIR/vcg_div_zero.sdr" >/dev/null 2>&1; then
    echo "FAIL [vcg_cross_div_zero_compiler]: sidra verify accepted 1 / 0!" >&2
    exit 1
fi
test -s "$TMP_DIR/vcg_div_zero.sdrcore"
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_div_zero.sdrcore" 2>/dev/null; then
    echo "FAIL [vcg_cross_div_zero_lean]: Lean sidra-check --verify-vcg accepted 1 / 0!" >&2
    exit 1
fi

cat > "$TMP_DIR/vcg_zero_bad_inv.sdr" << 'EOF'
def zeroBadInv(): Void = {
    for ()
        invariant false
    { () }
}
def main(): Void = ()
EOF
if "$SIDRA_BIN" verify --dump-core "$TMP_DIR/vcg_zero_bad_inv.sdrcore" "$TMP_DIR/vcg_zero_bad_inv.sdr" >/dev/null 2>&1; then
    echo "FAIL [vcg_cross_zero_inv_compiler]: sidra verify accepted entry invariant false!" >&2
    exit 1
fi
test -s "$TMP_DIR/vcg_zero_bad_inv.sdrcore"
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_zero_bad_inv.sdrcore" 2>/dev/null; then
    echo "FAIL [vcg_cross_zero_inv_lean]: Lean sidra-check --verify-vcg accepted entry invariant false!" >&2
    exit 1
fi

# T1: Local Cell<Int> across loop (havocCells preserves cellTys -> typed sym, no .getD .int)
cat > "$TMP_DIR/vcg_local_cell.sdr" << 'EOF'
def localCellLoop(): Int
    ensures r -> r == r
= {
    let c = cellNew(0);
    for ()
        invariant true
    { () };
    cellGet(c)
}
def main(): Void = ()
EOF
"$SIDRA_BIN" verify --dump-core "$TMP_DIR/vcg_local_cell.sdrcore" "$TMP_DIR/vcg_local_cell.sdr" >/dev/null
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_local_cell.sdrcore"

# T2: Int64 shift by 32-bit Int count (<< 64) and Int <-> Int64 casts
cat > "$TMP_DIR/vcg_i64_casts.sdr" << 'EOF'
def shift64(x: Int64): Int64
    ensures r -> r == x
= x << 64

def roundtripI64(x: Int): Int64
    ensures r -> i64ToInt(r) == x
= intToI64(x)

def main(): Void = ()
EOF
"$SIDRA_BIN" verify --dump-core "$TMP_DIR/vcg_i64_casts.sdrcore" "$TMP_DIR/vcg_i64_casts.sdr" >/dev/null
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_i64_casts.sdrcore"

# T3: Mutual recursion SCC decreases (positive + non-decreasing negative + missing-decreases negative)
cat > "$TMP_DIR/vcg_mutrec_pos.sdr" << 'EOF'
def isEven(n: Int): Bool
    requires n >= 0
    decreases n
= if (n == 0) { true } else { isOdd(n - 1) }

def isOdd(n: Int): Bool
    requires n >= 0
    decreases n
= if (n == 0) { false } else { isEven(n - 1) }

def main(): Void = ()
EOF
"$SIDRA_BIN" verify --dump-core "$TMP_DIR/vcg_mutrec_pos.sdrcore" "$TMP_DIR/vcg_mutrec_pos.sdr" >/dev/null
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_mutrec_pos.sdrcore"

cat > "$TMP_DIR/vcg_mutrec_nondec.sdr" << 'EOF'
def badEven(n: Int): Bool
    requires n >= 0
    decreases n
= if (n == 0) { true } else { badOdd(n) }

def badOdd(n: Int): Bool
    requires n >= 0
    decreases n
= if (n == 0) { false } else { badEven(n - 1) }

def main(): Void = ()
EOF
if "$SIDRA_BIN" verify --dump-core "$TMP_DIR/vcg_mutrec_nondec.sdrcore" "$TMP_DIR/vcg_mutrec_nondec.sdr" >/dev/null 2>&1; then
    echo "FAIL [vcg_cross_mutrec_nondec_compiler]: sidra verify accepted non-decreasing mutual recursion!" >&2
    exit 1
fi
test -s "$TMP_DIR/vcg_mutrec_nondec.sdrcore"
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_mutrec_nondec.sdrcore" 2>/dev/null; then
    echo "FAIL [vcg_cross_mutrec_nondec_lean]: Lean sidra-check --verify-vcg accepted non-decreasing mutual recursion!" >&2
    exit 1
fi

cat > "$TMP_DIR/vcg_mutrec_missing.sdr" << 'EOF'
def missEven(n: Int): Bool
    requires n >= 0
    decreases n
= if (n == 0) { true } else { missOdd(n - 1) }

def missOdd(n: Int): Bool
    requires n >= 0
= if (n == 0) { false } else { missEven(n - 1) }

def main(): Void = ()
EOF
if "$SIDRA_BIN" verify --dump-core "$TMP_DIR/vcg_mutrec_missing.sdrcore" "$TMP_DIR/vcg_mutrec_missing.sdr" >/dev/null 2>&1; then
    echo "FAIL [vcg_cross_mutrec_missing_compiler]: sidra verify accepted mutual recursion missing decreases!" >&2
    exit 1
fi
test -s "$TMP_DIR/vcg_mutrec_missing.sdrcore"
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_mutrec_missing.sdrcore" 2>/dev/null; then
    echo "FAIL [vcg_cross_mutrec_missing_lean]: Lean sidra-check --verify-vcg accepted mutual recursion missing decreases!" >&2
    exit 1
fi

# Z6b: Shadowed user `assume` MUST NOT act as built-in path assumption in sidra verify OR Lean sidra-check --verify-vcg
cat > "$TMP_DIR/vcg_shadow_assume.sdr" << 'EOF'
def assume(b: Bool): Void = ()
def observe(x: Int): Int
    ensures r -> r == 1
= { assume(x == 1); x }
def main(): Void = { let _ = observe(7); () }
EOF
if "$SIDRA_BIN" verify --dump-core "$TMP_DIR/vcg_shadow_assume.sdrcore" "$TMP_DIR/vcg_shadow_assume.sdr" >/dev/null 2>&1; then
    echo "FAIL [vcg_shadow_assume_compiler]: sidra verify accepted bogus ensures via shadowed def assume!" >&2
    exit 1
fi
test -s "$TMP_DIR/vcg_shadow_assume.sdrcore"
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_shadow_assume.sdrcore" 2>/dev/null; then
    echo "FAIL [vcg_shadow_assume_lean]: Lean sidra-check --verify-vcg accepted bogus ensures via shadowed def assume!" >&2
    exit 1
fi

# PR #187 R1 P0 regression: `break` violating `invariant` must fail BOTH `sidra verify` AND `sidra-check --verify-vcg`
cat > "$TMP_DIR/vcg_break_inv_unsound.sdr" << 'EOF'
use std.iter.{Iterable, Cursor}
use std.str.intToStr
instance Iterable Bool Bool Void { def iterInit(b) = b }
instance Cursor Bool Void {
    def iterHasNext(b) = b
    def iterElem(_) = ()
    def iterAdvance(_) = ()
}
verified def observe(): Int
    ensures r -> r == 0
= {
    let x = cell 0;
    for _ in true invariant (@x == 0) {
        x <- 1;
        break
    };
    @x
}
def main(): Void = printLn(intToStr(observe()))
EOF
if "$SIDRA_BIN" verify --no-project --dump-core "$TMP_DIR/vcg_break_inv_unsound.sdrcore" "$TMP_DIR/vcg_break_inv_unsound.sdr" >/dev/null 2>&1; then
    echo "FAIL [vcg_break_inv_unsound_compiler]: sidra verify proved broken break-invariant loop!" >&2
    exit 1
fi
test -s "$TMP_DIR/vcg_break_inv_unsound.sdrcore"
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_break_inv_unsound.sdrcore" 2>/dev/null; then
    echo "FAIL [vcg_break_inv_unsound_lean]: Lean sidra-check --verify-vcg accepted broken break-invariant loop!" >&2
    exit 1
fi

# Valid `break` preserving `invariant` must be proved by BOTH `sidra verify` AND `sidra-check --verify-vcg`
cat > "$TMP_DIR/vcg_break_inv_valid.sdr" << 'EOF'
use std.iter.{Iterable, Cursor}
instance Iterable Bool Bool Void { def iterInit(b) = b }
instance Cursor Bool Void {
    def iterHasNext(b) = b
    def iterElem(_) = ()
    def iterAdvance(_) = ()
}
verified def observeOk(): Int
    ensures r -> r >= 0
= {
    let x = cell 0;
    for _ in true invariant (@x >= 0 && @x <= 10) decreases (10 - @x) {
        if (@x >= 10) break;
        x <- @x + 1;
        if (@x == 1) break
    };
    @x
}
def main(): Void = ()
EOF
"$SIDRA_BIN" verify --no-project --dump-core "$TMP_DIR/vcg_break_inv_valid.sdrcore" "$TMP_DIR/vcg_break_inv_valid.sdr" >/dev/null
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_break_inv_valid.sdrcore" >/dev/null

# PR #187 R2 regression: loop early exit with 0 iterations must NOT fail `decreases >= 0`
cat > "$TMP_DIR/vcg_break_cond_dec.sdr" << 'EOF'
verified def loop(b: Bool): Void = {
    let i = cell (-1);
    for () invariant (@i == -1) decreases (@i) {
        if (!b && @i >= 0) { i <- @i - 1; continue() }
    }
}
def main(): Void = loop(false)
EOF
"$SIDRA_BIN" verify --no-project --dump-core "$TMP_DIR/vcg_break_cond_dec.sdrcore" "$TMP_DIR/vcg_break_cond_dec.sdr" >/dev/null
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_break_cond_dec.sdrcore" >/dev/null

# PR #187 R3 regressions:
# 1. recself.sdr pure compute: recursive closure self-ref inside loop with `break` (`5`) in Lean --eval
cat > "$TMP_DIR/vcg_r3_recself.sdr" << 'EOF'
use std.str.intToStr
def apply(f: Int -> Int, n: Int): Int = f(n)
def compute(): Int = {
    let ans = cell 0;
    let f = (i: Int) -> 90;
    for x in [3] {
        let f = (i: Int) -> if (i == 0) x else apply(f, i - 1) + 1;
        ans <- apply(f, 2);
        break
    };
    @ans
}
def main(): Void = printLn(intToStr(compute()))
EOF
"$SIDRA_BIN" --no-project --dev --dump-core "$TMP_DIR/vcg_r3_recself.sdrcore" --runtime "$SIDRA_RUNTIME" "$TMP_DIR/vcg_r3_recself.sdr" -o "$TMP_DIR/vcg_r3_recself_bin"
"$CHECKER_BIN" "$TMP_DIR/vcg_r3_recself.sdrcore" >/dev/null
R3_RECSELF_LEAN="$("$CHECKER_BIN" --eval compute "$TMP_DIR/vcg_r3_recself.sdrcore")"
R3_RECSELF_NAT="$("$TMP_DIR/vcg_r3_recself_bin")"
if [ "$R3_RECSELF_LEAN" != "5" ] || [ "$R3_RECSELF_NAT" != "5" ]; then
    echo "FAIL [vcg_r3_recself]: lean='$R3_RECSELF_LEAN' native='$R3_RECSELF_NAT' (expected 5)" >&2
    exit 1
fi

# 2. dumpvalue.sdr & capslots.sdr: positional `fd.fnFvs -> cls.clsFvs` substitution (`30`) in Lean --eval
cat > "$TMP_DIR/vcg_r3_dumpvalue.sdr" << 'EOF'
use std.str.intToStr
def apply(f: Int -> Int, n: Int): Int = f(n)
def compute(): Int = {
    let tens = 8;
    let units = 9;
    let answer = cell (tens + units);
    for n in [1] {
        let tens = 2;
        let units = 7;
        let f = (v: Int) -> tens * 10 + units + v;
        if (n == 0) break;
        answer <- apply(f, 3)
    };
    @answer
}
def main(): Void = printLn(intToStr(compute()))
EOF
"$SIDRA_BIN" --no-project --dev --dump-core "$TMP_DIR/vcg_r3_dumpvalue.sdrcore" --runtime "$SIDRA_RUNTIME" "$TMP_DIR/vcg_r3_dumpvalue.sdr" -o "$TMP_DIR/vcg_r3_dumpvalue_bin"
"$CHECKER_BIN" "$TMP_DIR/vcg_r3_dumpvalue.sdrcore" >/dev/null
R3_DUMPVAL_LEAN="$("$CHECKER_BIN" --eval compute "$TMP_DIR/vcg_r3_dumpvalue.sdrcore")"
R3_DUMPVAL_NAT="$("$TMP_DIR/vcg_r3_dumpvalue_bin")"
if [ "$R3_DUMPVAL_LEAN" != "30" ] || [ "$R3_DUMPVAL_NAT" != "30" ]; then
    echo "FAIL [vcg_r3_dumpvalue]: lean='$R3_DUMPVAL_LEAN' native='$R3_DUMPVAL_NAT' (expected 30)" >&2
    exit 1
fi

cat > "$TMP_DIR/vcg_r3_capslots.sdr" << 'EOF'
use std.str.intToStr
def apply(f: Int -> Int, n: Int): Int = f(n)
def compute(): Int = {
    let out = cell 0;
    for n in [1] {
        let tens = 2;
        let units = 7;
        let f = (v: Int) -> tens * 10 + units + v;
        if (n == 0) break;
        out <- apply(f, 3)
    };
    @out
}
def main(): Void = printLn(intToStr(compute()))
EOF
"$SIDRA_BIN" --no-project --dev --dump-core "$TMP_DIR/vcg_r3_capslots.sdrcore" --runtime "$SIDRA_RUNTIME" "$TMP_DIR/vcg_r3_capslots.sdr" -o "$TMP_DIR/vcg_r3_capslots_bin"
"$CHECKER_BIN" "$TMP_DIR/vcg_r3_capslots.sdrcore" >/dev/null
R3_CAP_LEAN="$("$CHECKER_BIN" --eval compute "$TMP_DIR/vcg_r3_capslots.sdrcore")"
if [ "$R3_CAP_LEAN" != "30" ]; then
    echo "FAIL [vcg_r3_capslots]: lean='$R3_CAP_LEAN' (expected 30)" >&2
    exit 1
fi

# 3. gate.sdr, gatezero.sdr, contexit.sdr, invhead.sdr, invheadcont.sdr cross-check (`verify` <-> `sidra-check --verify-vcg`)
# Under header-sampled `joinrec` decreases (CoreSidra.VCG `sampleLoopHeaderDec`), `gate.sdr`
# strictly decreases at the loop header (4 -> 3 -> 2 -> 1) and must be verified by BOTH sides.
cat > "$TMP_DIR/vcg_r3_gate.sdr" << 'EOF'
verified def run(): Void = {
    let i = cell 4;
    for ()
        invariant (@i >= 0 && @i <= 4)
        decreases (@i)
    {
        if (@i < 0) continue()
        else if (@i > 1) { i <- @i - 2; i <- @i + 1; continue() }
    }
}
def main(): Void = run()
EOF
"$SIDRA_BIN" verify --no-project --dump-core "$TMP_DIR/vcg_r3_gate.sdrcore" "$TMP_DIR/vcg_r3_gate.sdr" >/dev/null
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_r3_gate.sdrcore" >/dev/null

cat > "$TMP_DIR/vcg_r3_gatezero.sdr" << 'EOF'
verified def run(b: Bool): Void
    requires !b
= {
    let i = cell (-1);
    for () invariant (@i == -1) decreases (@i) {
        if (b) continue() else if (@i >= 0) { i <- @i - 1; continue() }
    }
}
def main(): Void = run(false)
EOF
"$SIDRA_BIN" verify --no-project --dump-core "$TMP_DIR/vcg_r3_gatezero.sdrcore" "$TMP_DIR/vcg_r3_gatezero.sdr" >/dev/null
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_r3_gatezero.sdrcore" >/dev/null

cat > "$TMP_DIR/vcg_r3_contexit.sdr" << 'EOF'
verified def run(): Int = {
    let i = cell 0;
    for () invariant (@i >= 0 && @i <= 2) decreases (2 - @i) {
        if (@i < 2) { i <- @i + 1; continue() }
    };
    @i
}
def main(): Void = ()
EOF
"$SIDRA_BIN" verify --no-project --dump-core "$TMP_DIR/vcg_r3_contexit.sdrcore" "$TMP_DIR/vcg_r3_contexit.sdr" >/dev/null
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_r3_contexit.sdrcore" >/dev/null

for tag in invhead invheadcont; do
    if [ "$tag" = "invhead" ]; then
        body_expr="{ x <- 1; continue() }"
    else
        body_expr="{ if (b) continue() else { x <- 1; continue() } }"
    fi
    cat > "$TMP_DIR/vcg_r3_${tag}.sdr" << EOF
verified def run(b: Bool): Int
    requires !b
= {
    let x = cell 0;
    for () invariant (@x == 0) $body_expr;
    @x
}
def main(): Void = ()
EOF
    if "$SIDRA_BIN" verify --no-project --dump-core "$TMP_DIR/vcg_r3_${tag}.sdrcore" "$TMP_DIR/vcg_r3_${tag}.sdr" >"$TMP_DIR/vcg_r3_${tag}.vfy" 2>&1; then
        echo "FAIL [vcg_r3_${tag}_compiler]: sidra verify accepted $tag" >&2
        exit 1
    fi
    if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_r3_${tag}.sdrcore" >"$TMP_DIR/vcg_r3_${tag}.lean" 2>&1; then
        echo "FAIL [vcg_r3_${tag}_lean]: Lean sidra-check accepted $tag" >&2
        exit 1
    fi
    grep -q 'VCG REFUTED/UNKNOWN' "$TMP_DIR/vcg_r3_${tag}.lean"
done

# PR #187 R4 regressions:
# 1. measureproof / measurecontrol: synthetic `.sdr_dec_*` must not collide with user `__sdr_dec_2`
for pair in "measureproof:__sdr_dec_2" "measurecontrol:ordinary"; do
    tag="${pair%%:*}"
    vname="${pair##*:}"
    cat > "$TMP_DIR/vcg_r4_${tag}.sdr" << EOF
verified def score(): Int
    ensures r -> r == 1
= {
    let $vname = 90;
    let out = cell 1;
    let i = cell 1;
    for ()
        invariant (@out == 1 && @i >= 0 && @i <= 1)
        decreases (@i)
    {
        if (@i > 0) {
            out <- $vname;
            i <- @i - 1;
            continue()
        }
    };
    @out
}
def main(): Void = ()
EOF
    if "$SIDRA_BIN" verify --no-project --dump-core "$TMP_DIR/vcg_r4_${tag}.sdrcore" "$TMP_DIR/vcg_r4_${tag}.sdr" >"$TMP_DIR/vcg_r4_${tag}.vfy" 2>&1; then
        echo "FAIL [vcg_r4_${tag}_compiler]: sidra verify accepted $tag" >&2
        exit 1
    fi
    if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_r4_${tag}.sdrcore" >"$TMP_DIR/vcg_r4_${tag}.lean" 2>&1; then
        echo "FAIL [vcg_r4_${tag}_lean]: Lean sidra-check accepted $tag" >&2
        exit 1
    fi
    grep -q 'VCG REFUTED/UNKNOWN' "$TMP_DIR/vcg_r4_${tag}.lean"
done

# 2. nestedself / nestedcontrol (`5`) and layered (`36`) under both `-O2` and `--dev`
cat > "$TMP_DIR/vcg_r4_nestedself.sdr" << 'EOF'
use std.str.intToStr
def apply(f: Int -> Int, n: Int): Int = f(n)
def compute(): Int = {
    let answer = cell 0;
    for x in [3] {
        let f = (i: Int) -> 90;
        let f = (i: Int) -> if (i == 0) x else apply(f, i - 1) + 1;
        answer <- apply(f, 2);
        break
    };
    @answer
}
def main(): Void = printLn(intToStr(compute()))
EOF
cat > "$TMP_DIR/vcg_r4_nestedcontrol.sdr" << 'EOF'
use std.str.intToStr
def apply(f: Int -> Int, n: Int): Int = f(n)
def compute(): Int = {
    let answer = cell 0;
    for x in [3] {
        let f = (i: Int) -> 90;
        let f = (i: Int) -> if (i == 0) x else apply(f, i - 1) + 1;
        answer <- apply(f, 2)
    };
    @answer
}
def main(): Void = printLn(intToStr(compute()))
EOF
cat > "$TMP_DIR/vcg_r4_layered.sdr" << 'EOF'
use std.str.intToStr
def apply(f: Int -> Int, n: Int): Int = f(n)
def compute(): Int = {
    let acc = cell 0;
    for x in [3] {
        let tens = x * 10;
        let g = (p: Int) -> {
            let f = (k: Int) -> if (k == 0) tens + p else apply(f, k - 1) + 1;
            apply(f, 2)
        };
        if (x == 0) continue;
        acc <- apply(g, 4)
    };
    @acc
}
def main(): Void = printLn(intToStr(compute()))
EOF
for pair in "nestedself:5" "nestedcontrol:5" "layered:36"; do
    tag="${pair%%:*}"
    exp="${pair##*:}"
    for modeflag in "--dev" "-O2"; do
        mname="${modeflag#--}"
        mname="${mname#-}"
        "$SIDRA_BIN" --no-project "$modeflag" --dump-core "$TMP_DIR/vcg_r4_${tag}_${mname}.sdrcore" --runtime "$SIDRA_RUNTIME" "$TMP_DIR/vcg_r4_${tag}.sdr" -o "$TMP_DIR/vcg_r4_${tag}_${mname}_bin"
        "$CHECKER_BIN" "$TMP_DIR/vcg_r4_${tag}_${mname}.sdrcore" >/dev/null
        lean_v="$("$CHECKER_BIN" --eval compute "$TMP_DIR/vcg_r4_${tag}_${mname}.sdrcore")"
        nat_v="$("$TMP_DIR/vcg_r4_${tag}_${mname}_bin")"
        if [ "$lean_v" != "$exp" ] || [ "$nat_v" != "$exp" ]; then
            echo "FAIL [vcg_r4_${tag}_${mname}]: lean='$lean_v' nat='$nat_v' (expected $exp)" >&2
            exit 1
        fi
    done
done

# 3. normalfalse / falsecontrol: natural `cond == false` must verify in both Sidra and Lean VCG
for tag in normalfalse falsecontrol; do
    if [ "$tag" = "normalfalse" ]; then
        body_expr="{ if (!b) { x <- 1 } }"
    else
        body_expr="{ x <- 1 }"
    fi
    cat > "$TMP_DIR/vcg_r4_${tag}.sdr" << EOF
verified def run(b: Bool): Int
    requires !b
    ensures r -> r == 1
= {
    let x = cell 0;
    for () invariant (@x == 0) $body_expr;
    @x
}
def main(): Void = ()
EOF
    "$SIDRA_BIN" verify --no-project --dump-core "$TMP_DIR/vcg_r4_${tag}.sdrcore" "$TMP_DIR/vcg_r4_${tag}.sdr" >/dev/null
    "$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_r4_${tag}.sdrcore" >/dev/null
done

# 4. polycontract / polycontrol: polymorphic local fn `for` contract outer capture passes Lean `sidra-check`
for tag in polycontract polycontrol; do
    if [ "$tag" = "polycontract" ]; then
        pat_var="flag"
    else
        pat_var="n"
    fi
    cat > "$TMP_DIR/vcg_r4_${tag}.sdr" << EOF
use std.str.intToStr
def run(flag: Bool): String = {
    let id = y -> {
        for $pat_var in [1] invariant (flag) { () };
        y
    };
    intToStr(id(7)) + id("ok")
}
def main(): Void = printLn(run(true))
EOF
    "$SIDRA_BIN" --no-project --dev --contracts=check --dump-core "$TMP_DIR/vcg_r4_${tag}.sdrcore" --runtime "$SIDRA_RUNTIME" "$TMP_DIR/vcg_r4_${tag}.sdr" -o "$TMP_DIR/vcg_r4_${tag}_bin"
    "$CHECKER_BIN" "$TMP_DIR/vcg_r4_${tag}.sdrcore" >/dev/null
    if [ "$("$TMP_DIR/vcg_r4_${tag}_bin")" != "7ok" ]; then
        echo "FAIL [vcg_r4_${tag}]: unexpected output" >&2
        exit 1
    fi
done

# PR #187 R5 regressions:
# 1. matchcapture / matchrenamed: guarded `?` pattern variable must NOT leak into fallback arms (Lean --eval == 10)
cat > "$TMP_DIR/vcg_r5_matchcapture.sdr" << 'EOF'
use std.str.intToStr
def compute(): Int = {
    let guard = Some(false);
    let x = 10;
    let out = cell 0;
    for item in [Some(20)] {
        match item {
            Some(x) if (match guard { Some(v) -> v, None -> false }) -> out <- 1,
            _ -> out <- x,
        }
    };
    @out
}
def computeTry(): Option Int = {
    let guard = Some(false);
    let x = 10;
    let out = cell 0;
    for item in [Some(20)] {
        match item {
            Some(x) if (guard?) -> out <- 1,
            _ -> out <- x,
        }
    };
    Some(@out)
}
def checkTry(): Int = match computeTry() { Some(k) -> k, None -> -1 }
def main(): Void = printLn(intToStr(compute()) + "|" + intToStr(checkTry()))
EOF
"$SIDRA_BIN" --no-project --dev --dump-core "$TMP_DIR/vcg_r5_matchcapture.sdrcore" --runtime "$SIDRA_RUNTIME" "$TMP_DIR/vcg_r5_matchcapture.sdr" -o "$TMP_DIR/vcg_r5_matchcapture_bin"
"$CHECKER_BIN" "$TMP_DIR/vcg_r5_matchcapture.sdrcore" >/dev/null
R5_MC_LEAN="$("$CHECKER_BIN" --eval checkTry "$TMP_DIR/vcg_r5_matchcapture.sdrcore")"
R5_MC_NAT="$("$TMP_DIR/vcg_r5_matchcapture_bin")"
if [ "$R5_MC_LEAN" != "10" ] || [ "$R5_MC_NAT" != "10|10" ]; then
    echo "FAIL [vcg_r5_matchcapture]: lean='$R5_MC_LEAN' nat='$R5_MC_NAT'" >&2
    exit 1
fi

# 2. 6-arm `?` guard with break & continue + headmatrix + trycontrol under Lean `sidra-check`
cat > "$TMP_DIR/vcg_r5_sixguards.sdr" << 'EOF'
use std.str.intToStr
def runStep(guard: Option Bool): Option Int = {
    let acc = cell 0;
    for i in [6, 1, 9] {
        match i {
            0 if (guard?) -> (),
            1 if (guard?) -> acc <- @acc + 100,
            2 if (guard?) -> (),
            3 if (guard?) -> (),
            4 if (guard?) -> (),
            5 if (guard?) -> break,
            9 -> break,
            _ -> { acc <- @acc + i; continue },
        }
    };
    Some(@acc)
}
def compute(): Int = match runStep(Some(false)) { Some(v) -> v, None -> -1 }
def main(): Void = printLn(intToStr(compute()))
EOF
"$SIDRA_BIN" --no-project --dev --dump-core "$TMP_DIR/vcg_r5_sixguards.sdrcore" --runtime "$SIDRA_RUNTIME" "$TMP_DIR/vcg_r5_sixguards.sdr" -o "$TMP_DIR/vcg_r5_sixguards_bin"
"$CHECKER_BIN" "$TMP_DIR/vcg_r5_sixguards.sdrcore" >/dev/null
R5_6G_LEAN="$("$CHECKER_BIN" --eval compute "$TMP_DIR/vcg_r5_sixguards.sdrcore")"
if [ "$R5_6G_LEAN" != "7" ]; then
    echo "FAIL [vcg_r5_sixguards]: lean='$R5_6G_LEAN' (expected 7)" >&2
    exit 1
fi

# 3. Lean VCG cross-check on loop + invariant + decreases with explicit frame
cat > "$TMP_DIR/vcg_r5_frame_vcg.sdr" << 'EOF'
verified def readSaved(b: Bool): Int
    requires !b
    ensures r -> r == 42
= {
    let saved = cell 42;
    for () invariant (@saved == 42) decreases (0) { if (b) continue() };
    @saved
}
def main(): Void = ()
EOF
"$SIDRA_BIN" verify --no-project --dump-core "$TMP_DIR/vcg_r5_frame_vcg.sdrcore" "$TMP_DIR/vcg_r5_frame_vcg.sdr" >/dev/null
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_r5_frame_vcg.sdrcore" >/dev/null

# PR #187 R6 regressions: non-loop statement match (`isVoidMatch=false`) + loop value block multi-guard + break/continue under Lean `sidra-check`
cat > "$TMP_DIR/vcg_r6_all.sdr" << 'EOF'
use std.str.intToStr
def stmtOpt(x: Option Int, g: Option Bool): Option Int = {
    let a = cell 0;
    match x {
        Some(n) if (g?) -> a <- n,
        _ -> a <- 4,
    };
    Some(@a + 1)
}
def nestedVal(xs: List (Option Int), g: Option Bool): Option Int = {
    let acc = cell 0;
    for x in xs {
        let v = match x {
            Some(n) if (g?) -> match n { 1 if (g?) -> 100, _ -> n },
            Some(n) -> n,
            None -> 2,
        };
        acc <- @acc + v
    };
    Some(@acc)
}
def valLoopCtrl(guard: Option Bool): Option Int = {
    let acc = cell 0;
    for item in [1, 2, 3, 4] {
        let v = {
            match item {
                0 if (guard?) -> (),
                1 if (guard?) -> (),
                2 if (guard?) -> (),
                3 if (guard?) -> (),
                _ -> (),
            };
            if (item == 2) continue;
            if (item == 4) break;
            item * 10
        };
        acc <- @acc + v
    };
    Some(@acc)
}
def compute(): Int = {
    let s1 = match stmtOpt(Some(8), Some(true)) { Some(v) -> v, None -> -100 };
    let s2 = match nestedVal([Some(1), None], Some(true)) { Some(v) -> v, None -> -200 };
    let s3 = match nestedVal([Some(1), None], None) { Some(v) -> 0, None -> 1 };
    let s4 = match valLoopCtrl(Some(false)) { Some(v) -> v, None -> -300 };
    s1 + s2 + s3 + s4
}
def main(): Void = printLn(intToStr(compute()))
EOF
"$SIDRA_BIN" --no-project --dev --dump-core "$TMP_DIR/vcg_r6_all.sdrcore" --runtime "$SIDRA_RUNTIME" "$TMP_DIR/vcg_r6_all.sdr" -o "$TMP_DIR/vcg_r6_all_bin"
"$CHECKER_BIN" "$TMP_DIR/vcg_r6_all.sdrcore" >/dev/null
R6_ALL_LEAN="$("$CHECKER_BIN" --eval compute "$TMP_DIR/vcg_r6_all.sdrcore")"
R6_ALL_NAT="$("$TMP_DIR/vcg_r6_all_bin")"
if [ "$R6_ALL_LEAN" != "152" ] || [ "$R6_ALL_NAT" != "152" ]; then
    echo "FAIL [vcg_r6_all]: lean='$R6_ALL_LEAN' nat='$R6_ALL_NAT' (expected 152)" >&2
    exit 1
fi

# Z6b/Z8 direct `.sdrcore` regressions (must fail in VCG, NEVER in Parser!):
# 1. Versioned `(vcg-format 2)` with bare `(fun "assume" ...)` -> deflected to `$bare$assume`, refuted by Z3
cat > "$TMP_DIR/vcg_bare_shadow_assume.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (externs)
  (funs
    (fun "assume" (("b" bool)) void (lit-unit))
    (fun "observe" (("x" int)) int
      (let "__sdr_res"
        (block
          (apply-dir "assume" (bin eqInt (var "x") (lit-int 1)))
          (var "x"))
        (block
          (let "r" (var "__sdr_res")
            (apply-dir "__sdr_ensures" (bin eqInt (var "r") (lit-int 1))))
          (var "__sdr_res"))))
    (fun "main" () void (lit-unit))))
EOF
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_bare_shadow_assume.sdrcore" 2>"$TMP_DIR/vcg_err.txt"; then
    echo "FAIL [vcg_bare_shadow_assume_lean]: Lean sidra-check --verify-vcg accepted bare shadowed (fun \"assume\" ...)!" >&2
    exit 1
fi
if ! grep -q "^VCG " "$TMP_DIR/vcg_err.txt"; then
    echo "FAIL [vcg_bare_shadow_assume_err]: expected VCG diagnostic (not PARSE ERROR), got:" >&2
    cat "$TMP_DIR/vcg_err.txt" >&2
    exit 1
fi

# 2. Versioned `(vcg-format 2)` with bare `(extern "assume" (("p0" bool)) void)` -> VCG ERROR (fail-closed)
cat > "$TMP_DIR/vcg_bare_extern_assume_v2.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (externs (extern "assume" (("p0" bool)) void))
  (funs
    (fun "observe" (("x" int)) int
      (let "__sdr_res"
        (block
          (apply-dir "assume" (bin eqInt (var "x") (lit-int 1)))
          (var "x"))
        (block
          (let "r" (var "__sdr_res")
            (apply-dir "__sdr_ensures" (bin eqInt (var "r") (lit-int 1))))
          (var "__sdr_res"))))
    (fun "main" () void (lit-unit))))
EOF
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_bare_extern_assume_v2.sdrcore" 2>"$TMP_DIR/vcg_err.txt"; then
    echo "FAIL [vcg_bare_extern_assume_v2_lean]: Lean sidra-check --verify-vcg accepted bare (extern \"assume\" ...)!" >&2
    exit 1
fi
if ! grep -q "^VCG ERROR" "$TMP_DIR/vcg_err.txt"; then
    echo "FAIL [vcg_bare_extern_assume_v2_err]: expected '^VCG ERROR' (not PARSE ERROR), got:" >&2
    cat "$TMP_DIR/vcg_err.txt" >&2
    exit 1
fi

# 3. Unversioned legacy `.sdrcore` with `(extern "__sdr_builtin_assume" ...)` (base2-ordinary-extern) -> VCG ERROR
cat > "$TMP_DIR/vcg_legacy_builtin_extern.sdrcore" << 'EOF'
(program
  (adts)
  (externs (extern "__sdr_builtin_assume" (("p0" bool)) void))
  (funs
    (fun "observe" (("x" int)) int
      (let "__sdr_res"
        (block
          (apply-dir "__sdr_builtin_assume" (bin eqInt (var "x") (lit-int 1)))
          (var "x"))
        (block
          (let "r" (var "__sdr_res")
            (apply-dir "__sdr_ensures" (bin eqInt (var "r") (lit-int 1))))
          (var "__sdr_res"))))
    (fun "main" () void (lit-unit))))
EOF
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_legacy_builtin_extern.sdrcore" 2>"$TMP_DIR/vcg_err.txt"; then
    echo "FAIL [vcg_legacy_builtin_extern_lean]: Lean sidra-check --verify-vcg accepted unversioned legacy __sdr_builtin_assume!" >&2
    exit 1
fi
if ! grep -q "^VCG ERROR" "$TMP_DIR/vcg_err.txt"; then
    echo "FAIL [vcg_legacy_builtin_extern_err]: expected '^VCG ERROR' (not PARSE ERROR), got:" >&2
    cat "$TMP_DIR/vcg_err.txt" >&2
    exit 1
fi

# 4. Unversioned legacy `.sdrcore` with `(extern "assume" ...)` -> VCG ERROR
cat > "$TMP_DIR/vcg_legacy_bare_extern.sdrcore" << 'EOF'
(program
  (adts)
  (externs (extern "assume" (("p0" bool)) void))
  (funs
    (fun "observe" (("x" int)) int
      (let "__sdr_res"
        (block
          (apply-dir "assume" (bin eqInt (var "x") (lit-int 1)))
          (var "x"))
        (block
          (let "r" (var "__sdr_res")
            (apply-dir "__sdr_ensures" (bin eqInt (var "r") (lit-int 1))))
          (var "__sdr_res"))))
    (fun "main" () void (lit-unit))))
EOF
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/vcg_legacy_bare_extern.sdrcore" 2>"$TMP_DIR/vcg_err.txt"; then
    echo "FAIL [vcg_legacy_bare_extern_lean]: Lean sidra-check --verify-vcg accepted unversioned legacy extern assume!" >&2
    exit 1
fi
if ! grep -q "^VCG ERROR" "$TMP_DIR/vcg_err.txt"; then
    echo "FAIL [vcg_legacy_bare_extern_err]: expected '^VCG ERROR' (not PARSE ERROR), got:" >&2
    cat "$TMP_DIR/vcg_err.txt" >&2
    exit 1
fi

# D1: Production compiler verified kernels in-place inside host modules (`diag.sdr`, `codegen.sdr`, `codegen/wasmgc.sdr`, `core.sdr`)
#     AND mixed-module `verified def` root-sliced `.sdrcore`, 100% cross-verified by Z3 and Lean 4 VCG!
"$SIDRA_BIN" verify --src-root . \
    --fn clampOffset --fn clampSpanEnd --fn hexDigitUpperByte --fn hexNibbleVal \
    --dump-core "$TMP_DIR/vk_diag.sdrcore" src/diag.sdr
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/vk_diag.sdrcore"

"$SIDRA_BIN" verify --src-root . \
    --fn alignUp8 --fn alignUp16 --fn bitmapWordIdx --fn bitmapBitMask \
    --dump-core "$TMP_DIR/vk_codegen.sdrcore" src/codegen/ir.sdr
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/vk_codegen.sdrcore"

"$SIDRA_BIN" verify --src-root . \
    --fn uleb32Next --fn uleb32Byte --fn uleb32Len \
    --fn sleb32Done --fn sleb32Next --fn sleb32Byte --fn sleb32Len \
    --fn sleb64Done --fn sleb64Next --fn sleb64Byte --fn sleb64Len \
    --dump-core "$TMP_DIR/vk_wasmgc.sdrcore" src/codegen/wasmgc.sdr
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/vk_wasmgc.sdrcore"

"$SIDRA_BIN" verify --src-root . \
    --fn coFreshNextId --fn coFreshBatchEnd --fn coFlatTotalArity \
    --fn coSpecSlotStepArity --fn coAnfInFloatPrefix --fn coPatSeqStatus --fn coInlineBudgetAllows \
    --dump-core "$TMP_DIR/vk_core.sdrcore" src/core.sdr
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/vk_core.sdrcore"

# Hash and Map numeric kernels are cross-checked independently of the string scan.
"$SIDRA_BIN" verify std.hash
"$SIDRA_BIN" verify std.map
"$SIDRA_BIN" verify --fn nonNegativeHash --dump-core "$TMP_DIR/hash_kernel.sdrcore" std.hash
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/hash_kernel.sdrcore"
"$SIDRA_BIN" verify --fn hashTag --fn isOccupied --fn homeSlot --fn nextSlot --fn loadLimit --fn capacityFor \
    --fn packCounts --fn liveCount --fn usedCount --fn canCompact \
    --dump-core "$TMP_DIR/map_kernels.sdrcore" std.map
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/map_kernels.sdrcore"
echo "PASS [map_hash_numeric_kernel_contracts]"

cat > "$TMP_DIR/mixed_verified_def.sdr" << 'EOF'
use std.str.intToStr

pub verified def clampUnit(x: Int): Int
    ensures r -> 0 <= r && r <= 100
= if (x < 0) 0 else if (x > 100) 100 else x

pub def unverifiedLogger(x: Int): String = "val=" + intToStr(clampUnit(x))

def main(): Void = printLn(unverifiedLogger(42))
EOF
"$SIDRA_BIN" verify --dump-core "$TMP_DIR/mixed_verified_def.sdrcore" "$TMP_DIR/mixed_verified_def.sdr"
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/mixed_verified_def.sdrcore"

# Null-pointer niche scoped MutArray (Option Ptr) layout certificate check
cat > "$TMP_DIR/opt_ptr_array_niche.sdr" << 'EOF'
use std.option.{Option, Some, None}

def main(): Void = {
    let arr: MutArray (Option Ptr) = arrayNew(4, None);
    let p = ptrAllocBytes(8);
    arraySet(arr, 1, Some(p));
    let _ = match arrayGet(arr, 1) {
        Some(_) -> 1,
        None -> 0,
    };
    ()
}
EOF
"$SIDRA_BIN" --dump-core "$TMP_DIR/opt_ptr_array_niche.sdrcore" -o "$TMP_DIR/opt_ptr_array_niche" "$TMP_DIR/opt_ptr_array_niche.sdr"
"$TMP_DIR/opt_ptr_array_niche"
"$CHECKER_BIN" "$TMP_DIR/opt_ptr_array_niche.sdrcore"

# Distinguish Option (CFnPtr ...) (16B tagged noscan) from Option Ptr (8B null-niche)
cat > "$TMP_DIR/opt_cfnptr_array.sdr" << 'EOF'
use std.option.{Option, Some, None}

def idInt(x: Int): Int = x

def main(): Void = {
    let arr: MutArray (Option (CFnPtr (Int -> Int))) = arrayNew(4, None);
    arraySet(arr, 1, Some(cFnPtrTyped(idInt)));
    let _ = match arrayGet(arr, 1) {
        Some(_) -> 1,
        None -> 0,
    };
    ()
}
EOF
"$SIDRA_BIN" --dump-core "$TMP_DIR/opt_cfnptr_array.sdrcore" -o "$TMP_DIR/opt_cfnptr_array" "$TMP_DIR/opt_cfnptr_array.sdr"
"$TMP_DIR/opt_cfnptr_array"
"$CHECKER_BIN" "$TMP_DIR/opt_cfnptr_array.sdrcore"
echo "PASS [opt_ptr_array_niche_lean]: Lean sidra-check verified MutArray (Option Ptr) null-niche & MutArray (Option (CFnPtr ...)) 16B noscan layout"

# User ADT named `Arena` passes Lean CoreSidra checker with traced pointer-array layout,
# while retired primitive Core type atom `arena` is rejected by Lean parser/checker.
cat > "$TMP_DIR/user_arena_adt.sdr" << 'EOF'
data Arena {
    Label(String),
    Empty,
}

def main(): Void = {
    let arr: MutArray Arena = arrayNew(2, Label("ok"));
    let _ = match arrayGet(arr, 0) {
        Label(_) -> 1,
        Empty -> 0,
    };
    ()
}
EOF
"$SIDRA_BIN" --dump-core "$TMP_DIR/user_arena_adt.sdrcore" -o "$TMP_DIR/user_arena_adt" "$TMP_DIR/user_arena_adt.sdr"
"$TMP_DIR/user_arena_adt"
"$CHECKER_BIN" "$TMP_DIR/user_arena_adt.sdrcore"

cat > "$TMP_DIR/retired_arena_baseline_int.sdrcore" << 'EOF'
(program
  (adts)
  (externs)
  (funs
    (fun "f" (("x" int)) int (var "x"))))
EOF
"$CHECKER_BIN" "$TMP_DIR/retired_arena_baseline_int.sdrcore"

cat > "$TMP_DIR/retired_arena_atom.sdrcore" << 'EOF'
(program
  (adts)
  (externs)
  (funs
    (fun "f" (("x" arena)) arena (var "x"))))
EOF
set +e
ARENA_ATOM_ERR="$("$CHECKER_BIN" "$TMP_DIR/retired_arena_atom.sdrcore" 2>&1)"
ARENA_ATOM_RC=$?
set -e
if [ "$ARENA_ATOM_RC" -eq 0 ] || ! printf '%s' "$ARENA_ATOM_ERR" | grep -q "invalid type"; then
    echo "FAIL [retired_arena_atom]: Lean sidra-check should reject retired 'arena' Core type atom with 'invalid type', got rc=$ARENA_ATOM_RC: $ARENA_ATOM_ERR" >&2
    exit 1
fi
echo "PASS [user_arena_and_retired_arena_atom]: Lean sidra-check accepts user ADT Arena + valid int baseline and rejects retired primitive arena atom"

# Generalized non-null GC pointer null-niche + pure nullary enum unboxing Lean LP64 ABI cross-check
cat > "$TMP_DIR/opt_gc_niche_and_enum.sdr" << 'EOF'
use std.option.{Option, Some, None}

data Color6 {
    C0,
    C1,
    C2,
    C3,
    C4,
    C5,
}

data Holder {
    HLeaf,
    HBox(Option String, Color6, Int, Option (List Int), Option (Option String)),
}

data Frame {
    Payload(Option Int, String, Int, Int, Int, Int, Int, Int, Int, Int),
    NoFrame,
}

def readHolder(h: Holder): Int = match h {
    HLeaf -> 0,
    HBox(os, c, n, ol, oo) -> {
        let a = match os { Some(_) -> 1, None -> 0 };
        let b = match c { C5 -> 10, _ -> 0 };
        let d = match ol { Some(Cons(x, _)) -> x, _ -> 0 };
        let e = match oo { Some(None) -> 100, _ -> 0 };
        a + b + n + d + e
    },
}

def echoFrame(x: Frame): String = match x {
    Payload(_, s, _, _, _, _, _, _, _, _) -> s,
    NoFrame -> "empty",
}

def makeFrame(n: Int, s: String): Frame =
    Payload(Some(n), s, 1, 2, 3, 4, 5, 6, 7, 8)

def main(): Void = {
    let aStr: MutArray (Option String) = arrayNew(4, None);
    arraySet(aStr, 1, Some("hi"));
    let aNested: MutArray (Option (Option String)) = arrayNew(4, None);
    arraySet(aNested, 1, Some(None));
    let aColor: MutArray Color6 = arrayNew(4, C2);
    arraySet(aColor, 2, C5);
    let aHolder: MutArray Holder = arrayNew(2, HLeaf);
    arraySet(aHolder, 1, HBox(arrayGet(aStr, 1), arrayGet(aColor, 2), 99, Some(Cons(7, Nil)), arrayGet(aNested, 1)));
    let total = readHolder(arrayGet(aHolder, 1));
    let fRes = echoFrame(if (total == 0) NoFrame else makeFrame(8, "ok"));
    if (total != 217 || fRes != "ok") panic("holder/frame mismatch")
}
EOF
"$SIDRA_BIN" --dump-core "$TMP_DIR/opt_gc_niche_and_enum.sdrcore" -o "$TMP_DIR/opt_gc_niche_and_enum" "$TMP_DIR/opt_gc_niche_and_enum.sdr"
"$TMP_DIR/opt_gc_niche_and_enum"
"$CHECKER_BIN" "$TMP_DIR/opt_gc_niche_and_enum.sdrcore"

# Live Lean 4 cross-check for scope-promoted local bytes buffers with fillBytes/zeroBytes ($gs$scope$__ptrFillBytes)
cat > "$TMP_DIR/opt_scope_bytes_fill.sdr" << 'EOF'
use sys.ffi.{allocBytes, fillBytes, zeroBytes, byteAt}

pub def sampleFillZero(v: Int): Int = {
    let p = allocBytes(16);
    fillBytes(p, 0, v, 8);
    zeroBytes(p, 8, 8);
    byteAt(p, 0) + byteAt(p, 7) + byteAt(p, 8)
}

def main(): Void =
    if (sampleFillZero(42) != 84) panic("scope bytes fill mismatch")
EOF
"$SIDRA_BIN" -O2 --no-cache --dump-core "$TMP_DIR/opt_scope_bytes_fill.sdrcore" -o "$TMP_DIR/opt_scope_bytes_fill" "$TMP_DIR/opt_scope_bytes_fill.sdr"
"$TMP_DIR/opt_scope_bytes_fill"
"$CHECKER_BIN" "$TMP_DIR/opt_scope_bytes_fill.sdrcore"
python3 - "$TMP_DIR/opt_scope_bytes_fill.sdrcore" "$TMP_DIR" <<'PYTHON'
from pathlib import Path
import re, sys

core = Path(sys.argv[1]).read_text()
out = Path(sys.argv[2])
assert "(scope-let bytes " in core, f"expected scope-let bytes promotion:\n{core}"
assert '"$gs$scope$__ptrFillBytes"' in core, f"expected reserved $gs$scope$__ptrFillBytes call:\n{core}"

# Negative 1: wrong argument position (borrowing scoped ptr in arg 1 instead of arg 0, extern kept type-consistent)
bad_pos = core.replace(
    '(extern "$gs$scope$__ptrFillBytes" (("p0" ptr) ("p1" int) ("p2" int) ("p3" int)) void)',
    '(extern "$gs$scope$__ptrFillBytes" (("p0" int) ("p1" ptr) ("p2" int) ("p3" int)) void)',
)
bad_pos, n1 = re.subn(
    r'\(apply-dir "\$gs\$scope\$__ptrFillBytes" \(var "p"\) (\([^)]+\)) (\([^)]+\)) (\([^)]+\))\)',
    r'(apply-dir "$gs$scope$__ptrFillBytes" \1 (var "p") \2 \3)',
    bad_pos,
)
assert n1 >= 1 and bad_pos != core, f"failed to forge wrong-pos fill:\n{core}"
(out / "opt_scope_bytes_fill_bad1.sdrcore").write_text(bad_pos)

# Negative 2: wrong arity (3 args instead of 4 args, extern kept type-consistent)
bad_arity = core.replace(
    '(extern "$gs$scope$__ptrFillBytes" (("p0" ptr) ("p1" int) ("p2" int) ("p3" int)) void)',
    '(extern "$gs$scope$__ptrFillBytes" (("p0" ptr) ("p1" int) ("p2" int)) void)',
)
bad_arity, n2 = re.subn(
    r'\(apply-dir "\$gs\$scope\$__ptrFillBytes" \(var "p"\) (\([^)]+\)) (\([^)]+\)) (\([^)]+\))\)',
    r'(apply-dir "$gs$scope$__ptrFillBytes" (var "p") \1 \2)',
    bad_arity,
)
assert n2 >= 1 and bad_arity != core, f"failed to forge wrong-arity fill:\n{core}"
(out / "opt_scope_bytes_fill_bad2.sdrcore").write_text(bad_arity)

# Negative 3: unreserved identity ("__ptrFillBytes" instead of "$gs$scope$__ptrFillBytes") must be rejected
bad_id = core.replace('"$gs$scope$__ptrFillBytes"', '"__ptrFillBytes"')
assert bad_id != core
(out / "opt_scope_bytes_fill_bad3.sdrcore").write_text(bad_id)

# Negative 4: escaping scoped bytes buffer out of scope-let must be rejected
bad_esc, n4 = re.subn(
    r'\(apply-dir "\$gs\$scope\$ptrByteAt" \(var "p"\) \([^)]+\)\)',
    '(apply-dir "panic" (var "p"))',
    core,
    count=1,
)
assert n4 == 1, f"failed to forge escaping bytes fill:\n{core}"
(out / "opt_scope_bytes_fill_bad4.sdrcore").write_text(bad_esc)
PYTHON
for i in 1 2 3 4; do
    bad="$TMP_DIR/opt_scope_bytes_fill_bad${i}.sdrcore"
    if "$CHECKER_BIN" "$bad" > "$TMP_DIR/opt_scope_bytes_fill_bad${i}.log" 2>&1; then
        echo "FAIL [opt_scope_bytes_fill_neg_${i}]: Lean sidra-check accepted forged fill in $bad" >&2
        exit 1
    fi
    if ! grep -q "invalid scope allocation" "$TMP_DIR/opt_scope_bytes_fill_bad${i}.log"; then
        echo "FAIL [opt_scope_bytes_fill_neg_${i}]: expected scope allocation rejection, got:" >&2
        cat "$TMP_DIR/opt_scope_bytes_fill_bad${i}.log" >&2
        exit 1
    fi
done
echo "PASS [opt_scope_bytes_fill_lean]: Lean sidra-check verified scope-let bytes + \$gs\$scope\$__ptrFillBytes and rejected wrong-pos/wrong-arity/unreserved-id/escape forgeries"

# Live Lean 4 cross-check for container-owned bytes buffers (Cell Ptr) with fillBytes/zeroBytes ($gs$scope$__ptrFillBytes)
cat > "$TMP_DIR/opt_container_bytes_fill.sdr" << 'EOF'
use sys.ffi.{allocBytes, fillBytes, zeroBytes, byteAt}

data ByteBox { ByteBox(Cell Ptr, Cell Int) }

def fillAndGrow(b: ByteBox, v: Int, need: Int): Void = match b {
    ByteBox(buf, cap) -> {
        if (need > @cap) {
            let grown = allocBytes(need);
            buf <- grown;
            cap <- need
        } else ();
        fillBytes(@buf, 0, v, 4);
        zeroBytes(@buf, 4, 4)
    },
}

def checkContainerBytesFill(): Bool = {
    let buf = cell allocBytes(8);
    let cap = cell 8;
    let b = ByteBox(buf, cap);
    fillAndGrow(b, 42, 16);
    byteAt(@buf, 0) == 42 && byteAt(@buf, 3) == 42 && byteAt(@buf, 4) == 0 && @cap == 16
}

def main(): Void =
    if (!checkContainerBytesFill()) panic("container bytes fill mismatch")
EOF
"$SIDRA_BIN" -O2 --no-cache --dump-core "$TMP_DIR/opt_container_bytes_fill.sdrcore" -o "$TMP_DIR/opt_container_bytes_fill" "$TMP_DIR/opt_container_bytes_fill.sdr"
"$TMP_DIR/opt_container_bytes_fill"
"$CHECKER_BIN" "$TMP_DIR/opt_container_bytes_fill.sdrcore"
python3 - "$TMP_DIR/opt_container_bytes_fill.sdrcore" "$TMP_DIR" <<'PYTHON'
from pathlib import Path
import re, sys

core = Path(sys.argv[1]).read_text()
out = Path(sys.argv[2])
ext4 = '(extern "$gs$scope$__ptrFillBytes" (("p0" ptr) ("p1" int) ("p2" int) ("p3" int)) void)'
assert ext4 in core, f"expected 4-arg __ptrFillBytes extern:\n{core}"
assert '(owned "buf")' in core, f"expected owned bytes container field:\n{core}"
assert '(params 0 0)' in core and '(buffers "buf")' in core, f"expected container borrower plan:\n{core}"

call_pat = r'\(apply-dir "\$gs\$scope\$__ptrFillBytes" (\([^)]+\)) (\([^)]+\)) (\([^)]+\)) (\([^)]+\))\)'

# Negative 1: 3-arg fill with matching 3-arg extern must be rejected by container ownership check (not typecheck)
bad3 = core.replace(ext4, '(extern "$gs$scope$__ptrFillBytes" (("p0" ptr) ("p1" int) ("p2" int)) void)')
bad3, n1 = re.subn(call_pat, r'(apply-dir "$gs$scope$__ptrFillBytes" \1 \2 \3)', bad3)
assert n1 >= 1 and bad3 != core, f"failed to forge 3-arg container fill:\n{core}"
(out / "opt_container_bytes_fill_bad1.sdrcore").write_text(bad3)

# Negative 2: 5-arg fill with matching 5-arg extern must be rejected by container ownership check
bad5 = core.replace(ext4, '(extern "$gs$scope$__ptrFillBytes" (("p0" ptr) ("p1" int) ("p2" int) ("p3" int) ("p4" int)) void)')
bad5, n2 = re.subn(call_pat, r'(apply-dir "$gs$scope$__ptrFillBytes" \1 \2 \3 \4 (lit-int 0))', bad5)
assert n2 >= 1 and bad5 != core, f"failed to forge 5-arg container fill:\n{core}"
(out / "opt_container_bytes_fill_bad2.sdrcore").write_text(bad5)

# Negative 3: wrong target position (arg 1 instead of arg 0) with matching extern must be rejected by container ownership check
bad_pos = core.replace(ext4, '(extern "$gs$scope$__ptrFillBytes" (("p0" int) ("p1" ptr) ("p2" int) ("p3" int)) void)')
bad_pos, n3 = re.subn(call_pat, r'(apply-dir "$gs$scope$__ptrFillBytes" \2 \1 \3 \4)', bad_pos)
assert n3 >= 1 and bad_pos != core, f"failed to forge wrong-pos container fill:\n{core}"
(out / "opt_container_bytes_fill_bad3.sdrcore").write_text(bad_pos)

# Negative 4: unreserved identity ("__ptrFillBytes") in both extern and call must be rejected by container ownership check
bad_id = core.replace('"$gs$scope$__ptrFillBytes"', '"__ptrFillBytes"')
assert bad_id != core
(out / "opt_container_bytes_fill_bad4.sdrcore").write_text(bad_id)
PYTHON
for i in 1 2 3 4; do
    bad="$TMP_DIR/opt_container_bytes_fill_bad${i}.sdrcore"
    if "$CHECKER_BIN" "$bad" > "$TMP_DIR/opt_container_bytes_fill_bad${i}.log" 2>&1; then
        echo "FAIL [opt_container_bytes_fill_neg_${i}]: Lean sidra-check accepted forged container fill in $bad" >&2
        exit 1
    fi
    if ! grep -q "invalid container ownership" "$TMP_DIR/opt_container_bytes_fill_bad${i}.log"; then
        echo "FAIL [opt_container_bytes_fill_neg_${i}]: expected container ownership rejection (not type error), got:" >&2
        cat "$TMP_DIR/opt_container_bytes_fill_bad${i}.log" >&2
        exit 1
    fi
done
echo "PASS [opt_container_bytes_fill_lean]: Lean sidra-check verified container-owned bytes + \$gs\$scope\$__ptrFillBytes and rejected 3-arg/5-arg/wrong-pos/unreserved-id forgeries at ownership check"
python3 - "$TMP_DIR/opt_gc_niche_and_enum.sdrcore" "$TMP_DIR/opt_gc_niche_bad.sdrcore" <<'PYTHON'
from pathlib import Path
import re
import sys

core = Path(sys.argv[1]).read_text()
assert "(array-layout " in core
assert core.count("pointer-array 8 (slots 0)") >= 2, (
    f"expected 8B null-niche stride for both MutArray (Option String) and nested MutArray (Option (Option String)), got:\n{core}"
)
assert "noscan-array 1 (slots)" in core, "expected 1B noscan-array for MutArray Color6"
assert '(adt-masks "Color6"' in core and "(vmask 5 unboxed)" in core, "expected Color6 unboxed"
assert "pointer-array 40 (slots 0 24 32)" in core, f"expected unboxed 40B Holder array layout (slots 0 24 32), got:\n{core}"
assert '(adt-masks "Holder"' in core and "(vmask 0 unboxed)" in core and "(vmask 1 unboxed)" in core, (
    f"expected Holder unboxed via UaFieldNiche, got:\n{core}"
)
m_frame = re.search(r'\(adt-masks "Frame"\s+\(vmask 0 \(tagless-mask 4\)\)\s+\(vmask 1 null\)\)', core)
assert m_frame is not None, f"expected nullable boxed Frame with tagless-mask 4 (word 2 after 16B Option Int), got:\n{core}"
# Negative check: forging 16B stride on null-niched Option String / Option (Option String) must be rejected by Lean sidra-check
forged = core.replace("pointer-array 8 (slots 0)", "pointer-array 16 (slots 8)", 1)
assert forged != core
Path(sys.argv[2]).write_text(forged)
PYTHON
if "$CHECKER_BIN" "$TMP_DIR/opt_gc_niche_bad.sdrcore" > "$TMP_DIR/opt_gc_niche_bad.log" 2>&1; then
    echo "FAIL [opt_gc_niche_and_enum_neg]: Lean sidra-check accepted forged 16B layout for Option String" >&2
    exit 1
fi
echo "PASS [opt_gc_niche_and_enum_lean]: Lean sidra-check verified 8B GC-pointer null-niche (single & nested Option), 1B Color6 enum, unboxed 40B Holder (slots 0 24 32), and Frame (tagless-mask 4) (plus fail-closed negative check)"

# Live Lean 4 cross-check for pointer-broken recursive small struct unboxing (<= 16B) & inline-cycle rejection
cat > "$TMP_DIR/opt_ptr_broken_rec_unbox.sdr" << 'EOF'
use std.option.{Option, Some, None}

data Rose { Rose(Int, List Rose) }
data Tree { TLeaf(Int), TBranch(Wrap, Wrap) }
data Wrap { Wrap(Tree) }
data WrapOpt { WrapOpt(Option WrapOpt) }
data BigRec { BigRec(Int, Int, List BigRec) }

def sumRose(r: Rose): Int = match r {
    Rose(v, Nil) -> v,
    Rose(v, Cons(h, _)) -> v + sumRose(h),
}
def sumTree(t: Tree): Int = match t {
    TLeaf(n) -> n,
    TBranch(Wrap(l), Wrap(r)) -> sumTree(l) + sumTree(r),
}
def depthWrapOpt(w: WrapOpt): Int = match w {
    WrapOpt(None) -> 1,
    WrapOpt(Some(inner)) -> 1 + depthWrapOpt(inner),
}
def sumBigRec(b: BigRec): Int = match b {
    BigRec(x, y, Nil) -> x + y,
    BigRec(x, y, Cons(nxt, _)) -> x + y + sumBigRec(nxt),
}
def main(): Void = {
    let r = Rose(3, Cons(Rose(4, Nil), Nil));
    let t = TBranch(Wrap(TLeaf(5)), Wrap(TLeaf(6)));
    let w = WrapOpt(Some(WrapOpt(None)));
    let b = BigRec(1, 2, Cons(BigRec(3, 4, Nil), Nil));
    let s = sumRose(r) + sumTree(t) + depthWrapOpt(w) + sumBigRec(b);
    if (s != 30) panic("ptr-broken recursive unbox mismatch")
}
EOF
"$SIDRA_BIN" --dump-core "$TMP_DIR/opt_ptr_broken_rec_unbox.sdrcore" -o "$TMP_DIR/opt_ptr_broken_rec_unbox" "$TMP_DIR/opt_ptr_broken_rec_unbox.sdr"
"$TMP_DIR/opt_ptr_broken_rec_unbox"
"$CHECKER_BIN" "$TMP_DIR/opt_ptr_broken_rec_unbox.sdrcore"
python3 - "$TMP_DIR/opt_ptr_broken_rec_unbox.sdrcore" "$TMP_DIR/opt_ptr_broken_rec_bad.sdrcore" <<'PYTHON'
from pathlib import Path
import re
import sys

core = Path(sys.argv[1]).read_text()
assert re.search(r'\(adt-masks "List_Rose"\s+\(vmask 0 null\)\s+\(vmask 1 \(tagless-mask 6\)\)\)', core), f"expected List_Rose null/tagless-mask 6:\n{core}"
assert re.search(r'\(adt-masks "Rose"\s+\(vmask 0 unboxed\)\)', core), f"expected Rose unboxed:\n{core}"
assert re.search(r'\(adt-masks "Wrap"\s+\(vmask 0 unboxed\)\)', core), f"expected Wrap unboxed:\n{core}"
assert re.search(r'\(adt-masks "Tree"\s+\(vmask 0 \(mask 0\)\)\s+\(vmask 1 \(mask 6\)\)\)', core), f"expected Tree mask 0/6:\n{core}"
assert re.search(r'\(adt-masks "WrapOpt"\s+\(vmask 0 \(tagless-mask 1\)\)\)', core), f"expected WrapOpt boxed tagless-mask 1:\n{core}"
assert re.search(r'\(adt-masks "BigRec"\s+\(vmask 0 \(tagless-mask 4\)\)\)', core), f"expected BigRec boxed tagless-mask 4:\n{core}"
# Negative check: forging WrapOpt as unboxed must be rejected by Lean abiHasInlineUnboxCycle
forged = re.sub(r'\(adt-masks "WrapOpt"\s+\(vmask 0 \(tagless-mask 1\)\)\)', '(adt-masks "WrapOpt" (vmask 0 unboxed))', core, count=1)
assert forged != core
Path(sys.argv[2]).write_text(forged)
PYTHON
if "$CHECKER_BIN" "$TMP_DIR/opt_ptr_broken_rec_bad.sdrcore" > "$TMP_DIR/opt_ptr_broken_rec_bad.log" 2>&1; then
    echo "FAIL [opt_ptr_broken_rec_neg]: Lean sidra-check accepted cyclic unboxed WrapOpt" >&2
    exit 1
fi
grep -q 'cyclic inline value layout' "$TMP_DIR/opt_ptr_broken_rec_bad.log"
echo "PASS [opt_ptr_broken_rec_unbox_lean]: Lean sidra-check verified unboxed Rose/Wrap, nullable List_Rose (tagless-mask 6), boxed Tree (mask 6), boxed WrapOpt (tagless-mask 1), boxed BigRec (tagless-mask 4), and rejected forged cyclic unboxed WrapOpt"

# Live Lean 4 cross-check for nullable boxed 2-variant ADTs (List/Tree/wide bitmaps + fail-closed negatives)
cat > "$TMP_DIR/opt_nullable_boxed.sdr" << 'EOF'
use std.str.intToStr
data Tree { Leaf, Node(Int, Tree, Tree) }
data Wide42 {
    W42Empty,
    W42Full(
        String,
        (Int, Int, Int, Int, Int, Int, Int, Int),
        (Int, Int, Int, Int, Int, Int, Int, Int),
        (Int, Int, Int, Int, Int, Int, Int, Int),
        (Int, Int, Int, Int, Int, Int, Int, Int),
        (Int, Int, Int, Int, Int, Int, Int, Int),
        String
    ),
}
data Wide65 {
    W65Empty,
    W65Full(
        String,
        (Int, Int, Int, Int, Int, Int, Int, Int),
        (Int, Int, Int, Int, Int, Int, Int, Int),
        (Int, Int, Int, Int, Int, Int, Int, Int),
        (Int, Int, Int, Int, Int, Int, Int, Int),
        (Int, Int, Int, Int, Int, Int, Int, Int),
        (Int, Int, Int, Int, Int, Int, Int, Int),
        (Int, Int, Int, Int, Int, Int, Int, Int),
        (Int, Int, Int, Int, Int, Int),
        String,
        String
    ),
}
data WideMixedI32 {
    WMEmpty,
    WMFull(
        String,
        (Int, Int, Int, Int, Int, Int, Int, Int),
        (Int, Int, Int, Int, Int, Int, Int, Int),
        (Int, Int, Int, Int, Int, Int, Int, Int),
        (Int, Int, Int, Int, Int, Int, Int, Int),
        (Int, Int, Int, Int, Int, Int, Int),
        Int32,
        Int32,
        String
    ),
}
def sumList(xs: List String): Int = match xs {
    Nil -> 0,
    Cons(s, t) -> strLen(s) + sumList(t),
}
def sumTree(t: Tree): Int = match t {
    Leaf -> 0,
    Node(v, l, r) -> v + sumTree(l) + sumTree(r),
}
def sumWide42(w: Wide42): Int = match w {
    W42Empty -> 0,
    W42Full(a, _, _, _, _, _, b) -> strLen(a) + strLen(b),
}
def sumWide65(w: Wide65): Int = match w {
    W65Empty -> 0,
    W65Full(a, _, _, _, _, _, _, _, _, b, c) -> strLen(a) + strLen(b) + strLen(c),
}
def sumWideMixed(w: WideMixedI32): Int = match w {
    WMEmpty -> 0,
    WMFull(a, _, _, _, _, _, _, _, b) -> strLen(a) + strLen(b),
}
def main(): Void = {
    let z8 = (0, 0, 0, 0, 0, 0, 0, 0);
    let z7 = (0, 0, 0, 0, 0, 0, 0);
    let z6 = (0, 0, 0, 0, 0, 0);
    let xs = Cons("ab", Cons("cde", Nil));
    let t = Node(10, Node(2, Leaf, Leaf), Node(3, Leaf, Leaf));
    let c42: Cell Wide42 = cell W42Empty;
    c42 <- W42Full("head", z8, z8, z8, z8, z8, "tail!");
    let c65: Cell Wide65 = cell W65Empty;
    c65 <- W65Full("x", z8, z8, z8, z8, z8, z8, z8, z6, "yy", "zzz");
    let cMix: Cell WideMixedI32 = cell WMEmpty;
    cMix <- WMFull("a" + intToStr(123), z8, z8, z8, z8, z7, 0i32, 0i32, "b" + intToStr(4567));
    if (sumList(xs) + sumTree(t) + sumWide42(@c42) + sumWide65(@c65) + sumWideMixed(@cMix) != 44) panic("nullable boxed mismatch")
}
EOF
"$SIDRA_BIN" --dump-core "$TMP_DIR/opt_nullable_boxed.sdrcore" -o "$TMP_DIR/opt_nullable_boxed" "$TMP_DIR/opt_nullable_boxed.sdr"
SIDRA_GC_STRESS=1 "$TMP_DIR/opt_nullable_boxed"
"$CHECKER_BIN" "$TMP_DIR/opt_nullable_boxed.sdrcore"
python3 - "$TMP_DIR/opt_nullable_boxed.sdrcore" "$TMP_DIR" <<'PYTHON'
from pathlib import Path
import re, sys

core = Path(sys.argv[1]).read_text()
out = Path(sys.argv[2])
assert re.search(r'\(adt-masks "List_String"\s+\(vmask 0 null\)\s+\(vmask 1 \(tagless-mask 3\)\)\)', core), f"expected List_String null/tagless-mask 3:\n{core}"
assert re.search(r'\(adt-masks "Tree"\s+\(vmask 0 null\)\s+\(vmask 1 \(tagless-mask 6\)\)\)', core), f"expected Tree null/tagless-mask 6:\n{core}"
assert re.search(r'\(adt-masks "Wide42"\s+\(vmask 0 null\)\s+\(vmask 1 \(tagless-wide-mask 2199023255553\)\)\)', core), f"expected Wide42 tagless-wide-mask 2199023255553:\n{core}"
assert re.search(r'\(adt-masks "Wide65"\s+\(vmask 0 null\)\s+\(vmask 1 \(tagless-wide-mask -9223372036854775807 1\)\)\)', core), f"expected Wide65 tagless-wide-mask -9223372036854775807 1:\n{core}"
assert re.search(r'\(adt-masks "WideMixedI32"\s+\(vmask 0 null\)\s+\(vmask 1 \(tagless-wide-mask 2199023255553\)\)\)', core), f"expected WideMixedI32 tagless-wide-mask 2199023255553 (two Int32 pack into 1 word):\n{core}"

# Negative 1: dropping word-0 String pointer bit (tagless-mask 3 -> 2) must be rejected
bad1 = core.replace("(tagless-mask 3)", "(tagless-mask 2)", 1)
assert bad1 != core
(out / "opt_nullable_bad1.sdrcore").write_text(bad1)

# Negative 2: forging old tagged `(vmask 0 static)` on nullable List_String must be rejected
bad2 = core.replace("(vmask 0 null)", "(vmask 0 static)", 1)
assert bad2 != core
(out / "opt_nullable_bad2.sdrcore").write_text(bad2)

# Negative 3: forging `cstruct` on 2-variant ADT to bypass nullable-boxed check must be rejected
bad3, n3 = re.subn(
    r'\(adt-masks "List_String"\s+\(vmask 0 null\)\s+\(vmask 1 \(tagless-mask 3\)\)\)',
    '(adt-masks cstruct "List_String" (vmask 0 static) (vmask 1 (mask 6)))',
    core,
    count=1,
)
assert n3 == 1
(out / "opt_nullable_bad3.sdrcore").write_text(bad3)

# Negative 4: dropping bit 41 from Wide42 wide bitmap must be rejected
bad4 = core.replace("(tagless-wide-mask 2199023255553)", "(tagless-wide-mask 1)", 1)
assert bad4 != core
(out / "opt_nullable_bad4.sdrcore").write_text(bad4)

# Negative 5: replacing Wide42 wide bitmap with tagless-conservative must be rejected
bad5 = core.replace("(tagless-wide-mask 2199023255553)", "tagless-conservative", 1)
assert bad5 != core
(out / "opt_nullable_bad5.sdrcore").write_text(bad5)

# Negative 6: dropping bit 64 (word 1 bit 0) from Wide65 must be rejected
bad6 = core.replace("(tagless-wide-mask -9223372036854775807 1)", "(tagless-wide-mask -9223372036854775807 0)", 1)
assert bad6 != core
(out / "opt_nullable_bad6.sdrcore").write_text(bad6)
PYTHON
for i in 1 2 3 4 5 6; do
    bad="$TMP_DIR/opt_nullable_bad${i}.sdrcore"
    if "$CHECKER_BIN" "$bad" > "$TMP_DIR/opt_nullable_bad${i}.log" 2>&1; then
        echo "FAIL [opt_nullable_boxed_neg_${i}]: Lean sidra-check accepted forged mask in $bad" >&2
        exit 1
    fi
done
grep -q 'invalid cstruct flag' "$TMP_DIR/opt_nullable_bad3.log"
echo "PASS [opt_nullable_boxed_lean]: Lean sidra-check verified nullable boxed List_String, Tree, Wide42 (bit 0+41), Wide65 (bit 0+63+64), and rejected all 6 forged masks (incl. cstruct bypass & dropped wide bits)"
(cd formal && lake env lean tests/freestanding_layout.lean)
echo "PASS [freestanding_layout_lean]: Lean 4 verified UInt16/CArray/struct 1 GiB bounds, non-regular ADT termination, vmAlignReleaseRange 64-bit soundness, and uBudgetMulPct 2^128 exactness"

# First-class Join Points (join / joinrec / jump): positive type+escape+eval & fail-closed negative tests
cat > "$TMP_DIR/jp_positive.sdrcore" << 'EOF'
(program
  (adts)
  (externs
    (extern "$gs$contract_fail" (("p0" str)) void)
  )
  (funs
    (fun "jp_basic" () int
      (join "$done" ("x") (bin add (var "x") (lit-int 2))
        (if (lit-bool true) (jump "$done" (lit-int 40)) (lit-int 0))))
    (fun "jp_fallthrough" () int
      (join "$unused" () (lit-int 99) (lit-int 7)))
    (fun "jp_loop_sum" () int
      (joinrec "$loop" ("i" "acc")
        (if (bin gtInt (var "i") (lit-int 10))
          (var "acc")
          (jump "$loop" (bin add (var "i") (lit-int 1)) (bin add (var "acc") (var "i"))))
        (jump "$loop" (lit-int 1) (lit-int 0))))
    (fun "jp_nested_break" () int
      (join "$brk" ("res") (var "res")
        (joinrec "$loop" ("i" "acc")
          (if (bin eqInt (var "i") (lit-int 6))
            (jump "$brk" (var "acc"))
            (jump "$loop" (bin add (var "i") (lit-int 1)) (bin add (var "acc") (var "i"))))
          (jump "$loop" (lit-int 1) (lit-int 0)))))
    (fun "jp_shadow_same_label" () int
      (join "$j" ("x") (var "x")
        (join "$j" () (jump "$j" (lit-int 42)) (jump "$j"))))
    (fun "jp_spin" (("n" int)) int
      (joinrec ".tr_loop_300001" ("__tr_lp_n_300002")
        (block
          (if (bin geInt (var "__tr_lp_n_300002") (lit-int 0))
            (lit-unit)
            (apply-dir "$gs$contract_fail" (lit-str "requires violated")))
          (jump ".tr_loop_300001" (bin add (var "__tr_lp_n_300002") (lit-int 1))))
        (jump ".tr_loop_300001" (var "n"))))
    (fun "jp_lam_diverging" () int
      (let "f" (lam local (("n" int)) int
        (joinrec "$inf" ("k")
          (jump "$inf" (bin add (var "k") (lit-int 1)))
          (jump "$inf" (var "n"))))
        (lit-int 1)))
    (fun "jp_let_closed_diverging" () int
      (let "unused" (joinrec "$again" () (jump "$again") (jump "$again"))
        (lit-int 42)))
    (fun "jp_let_ensures_diverging" (("n" int)) int
      (let "__sdr_res"
        (joinrec ".tr_loop_300001" ("__tr_lp_n_300002")
          (block
            (if (bin geInt (var "__tr_lp_n_300002") (lit-int 0))
              (lit-unit)
              (apply-dir "$gs$contract_fail" (lit-str "requires violated")))
            (jump ".tr_loop_300001" (bin add (var "__tr_lp_n_300002") (lit-int 1))))
          (jump ".tr_loop_300001" (var "n")))
        (block
          (if (bin geInt (var "__sdr_res") (lit-int 0))
            (lit-unit)
            (apply-dir "$gs$contract_fail" (lit-str "ensures violated")))
          (var "__sdr_res"))))
    (fun "jp_let_direct_ret_diverging" () int
      (let "__sdr_res" (joinrec "$again" () (jump "$again") (jump "$again"))
        (block
          (if (lit-bool true)
            (lit-unit)
            (apply-dir "$gs$contract_fail" (lit-str "ensures violated")))
          (var "__sdr_res"))))
    (fun "jp_weak_fn" (("f" (fn local () int))) void (lit-unit))
    (fun "jp_strong_fn" (("f" (fn shared () int))) void (lit-unit))
    (fun "jp_let_weak_then_strong" () void
      (let "x" (joinrec "$again" () (jump "$again") (jump "$again"))
        (block (apply-dir "jp_weak_fn" (var "x")) (apply-dir "jp_strong_fn" (var "x")))))
    (fun "jp_let_strong_then_weak" () void
      (let "x" (joinrec "$again" () (jump "$again") (jump "$again"))
        (block (apply-dir "jp_strong_fn" (var "x")) (apply-dir "jp_weak_fn" (var "x")))))
    (fun "jp_check_local_tuple" (("h" (tuple int (fn local (int) int)))) bool (lit-bool true))
    (fun "jp_let_spin_tuple_ensures" (("n" int)) (tuple int (fn shared (int) int))
      (let "__sdr_res"
        (joinrec ".tr_loop_500001" ("__tr_lp_n_500002")
          (block
            (if (bin geInt (var "__tr_lp_n_500002") (lit-int 0))
              (lit-unit)
              (apply-dir "$gs$contract_fail" (lit-str "requires violated")))
            (jump ".tr_loop_500001" (bin add (var "__tr_lp_n_500002") (lit-int 1))))
          (jump ".tr_loop_500001" (var "n")))
        (block
          (if (apply-dir "jp_check_local_tuple" (var "__sdr_res"))
            (lit-unit)
            (apply-dir "$gs$contract_fail" (lit-str "ensures violated")))
          (var "__sdr_res"))))
    (fun "jp_ho_use1" (("h" (fn local ((fn shared () int)) (fn shared () int)))) void (lit-unit))
    (fun "jp_ho_use2" (("h" (fn shared ((fn local () int)) (fn local () int)))) void (lit-unit))
    (fun "jp_let_contra_cov_meet" () void
      (let "h" (joinrec "$again" () (jump "$again") (jump "$again"))
        (block (apply-dir "jp_ho_use1" (var "h")) (apply-dir "jp_ho_use2" (var "h")))))
    (fun "jp_stack_cell" () int
      (let "c" (cell-new (lit-int 0))
        (block
          (joinrec "$step" ("k")
            (if (bin eqInt (var "k") (lit-int 0))
              (lit-unit)
              (block
                (cell-set (var "c") (bin add (cell-get (var "c")) (lit-int 2)))
                (jump "$step" (bin sub (var "k") (lit-int 1)))))
            (jump "$step" (lit-int 5)))
          (cell-get (var "c")))))
    (fun "main" () void (lit-unit))
  )
  (stack-allocs
    (fn-stack "jp_stack_cell" "c")
  )
  (gc-masks)
)
EOF
"$CHECKER_BIN" "$TMP_DIR/jp_positive.sdrcore"
[ "$("$CHECKER_BIN" --eval jp_basic "$TMP_DIR/jp_positive.sdrcore")" = "42" ] || { echo "FAIL [jp_basic_eval]" >&2; exit 1; }
[ "$("$CHECKER_BIN" --eval jp_fallthrough "$TMP_DIR/jp_positive.sdrcore")" = "7" ] || { echo "FAIL [jp_fallthrough_eval]" >&2; exit 1; }
[ "$("$CHECKER_BIN" --eval jp_loop_sum "$TMP_DIR/jp_positive.sdrcore")" = "55" ] || { echo "FAIL [jp_loop_sum_eval]" >&2; exit 1; }
[ "$("$CHECKER_BIN" --eval jp_nested_break "$TMP_DIR/jp_positive.sdrcore")" = "15" ] || { echo "FAIL [jp_nested_break_eval]" >&2; exit 1; }
[ "$("$CHECKER_BIN" --eval jp_shadow_same_label "$TMP_DIR/jp_positive.sdrcore")" = "42" ] || { echo "FAIL [jp_shadow_same_label_eval]" >&2; exit 1; }
[ "$("$CHECKER_BIN" --eval jp_lam_diverging "$TMP_DIR/jp_positive.sdrcore")" = "1" ] || { echo "FAIL [jp_lam_diverging_eval]" >&2; exit 1; }
[ "$("$CHECKER_BIN" --eval jp_stack_cell "$TMP_DIR/jp_positive.sdrcore")" = "10" ] || { echo "FAIL [jp_stack_cell_eval]" >&2; exit 1; }

# Negative 1: non-tail jump inside binary operator
cat > "$TMP_DIR/jp_neg_nontail_bin.sdrcore" << 'EOF'
(program (adts) (funs
  (fun "main" () int (join "$j" ("x") (var "x") (bin add (jump "$j" (lit-int 1)) (lit-int 2))))
) (stack-allocs) (gc-masks))
EOF
# Negative 2: non-tail jump in let RHS
cat > "$TMP_DIR/jp_neg_nontail_let.sdrcore" << 'EOF'
(program (adts) (funs
  (fun "main" () int (join "$j" ("x") (var "x") (let "y" (jump "$j" (lit-int 1)) (var "y"))))
) (stack-allocs) (gc-masks))
EOF
# Negative 3: non-recursive join jumping to itself
cat > "$TMP_DIR/jp_neg_nonrec_self.sdrcore" << 'EOF'
(program (adts) (funs
  (fun "main" () int (join "$j" ("x") (jump "$j" (var "x")) (jump "$j" (lit-int 1))))
) (stack-allocs) (gc-masks))
EOF
# Negative 4: out-of-scope jump label
cat > "$TMP_DIR/jp_neg_out_of_scope.sdrcore" << 'EOF'
(program (adts) (funs
  (fun "main" () int (jump "$missing" (lit-int 1)))
) (stack-allocs) (gc-masks))
EOF
# Negative 5: jump inside closure capturing enclosing join label
cat > "$TMP_DIR/jp_neg_lam_capture.sdrcore" << 'EOF'
(program (adts) (funs
  (fun "main" () int
    (join "$j" ("x") (var "x")
      (let "f" (lam local () int (jump "$j" (lit-int 1)))
        (apply (var "f")))))
) (stack-allocs) (gc-masks))
EOF
# Negative 6: jump arity mismatch
cat > "$TMP_DIR/jp_neg_arity.sdrcore" << 'EOF'
(program (adts) (funs
  (fun "main" () int (join "$j" ("x" "y") (bin add (var "x") (var "y")) (jump "$j" (lit-int 1))))
) (stack-allocs) (gc-masks))
EOF
# Negative 7: jump argument type mismatch
cat > "$TMP_DIR/jp_neg_arg_type.sdrcore" << 'EOF'
(program (adts) (funs
  (fun "main" () int
    (join "$j" ("x") (bin add (var "x") (lit-int 1))
      (if (lit-bool true) (jump "$j" (lit-int 1)) (jump "$j" (lit-bool false)))))
) (stack-allocs) (gc-masks))
EOF
# Negative 8: escaping stack-allocated cell passed across jump and returned from join
cat > "$TMP_DIR/jp_neg_escape_stack.sdrcore" << 'EOF'
(program (adts) (funs
  (fun "main" () (cell int)
    (let "c" (cell-new (lit-int 0))
      (join "$j" ("p") (var "p") (jump "$j" (var "c")))))
) (stack-allocs (fn-stack "main" "c")) (gc-masks))
EOF
# Negative 9: empty join label must be rejected (matches src/core/join_lint.sdr)
cat > "$TMP_DIR/jp_neg_empty_label.sdrcore" << 'EOF'
(program (adts) (funs
  (fun "main" () int (join "" () (lit-int 42) (jump "")))
) (stack-allocs) (gc-masks))
EOF
# Negative 10: duplicate join parameter names must be rejected (matches src/core/join_lint.sdr)
cat > "$TMP_DIR/jp_neg_dup_params.sdrcore" << 'EOF'
(program (adts) (funs
  (fun "main" () int (join "$j" ("x" "x") (var "x") (jump "$j" (lit-int 7) (lit-int 99))))
) (stack-allocs) (gc-masks))
EOF
for neg in nontail_bin nontail_let nonrec_self out_of_scope lam_capture arity arg_type escape_stack empty_label dup_params; do
    if "$CHECKER_BIN" "$TMP_DIR/jp_neg_${neg}.sdrcore" > "$TMP_DIR/jp_neg_${neg}.log" 2>&1; then
        echo "FAIL [jp_neg_${neg}]: Lean sidra-check accepted invalid join-point IR" >&2
        exit 1
    fi
done
# Negative 11: 25-deep nested closed diverging lets with an unbound variable at the leaf
# must fail fast in a single deterministic pass (regression against 2^N backtracking blowup)
{
    printf '%s\n' '(program (adts) (funs'
    printf '%s\n' '  (fun "w" (("f" (fn local () int))) void (lit-unit))'
    printf '%s\n' '  (fun "s" (("f" (fn shared () int))) void (lit-unit))'
    printf '  (fun "main" () int '
    i=1
    while [ "$i" -le 25 ]; do
        printf '(let "x%d" (joinrec "$l%d" () (jump "$l%d") (jump "$l%d")) (block (apply-dir "w" (var "x%d")) (apply-dir "s" (var "x%d")) ' \
            "$i" "$i" "$i" "$i" "$i" "$i"
        i=$((i + 1))
    done
    printf '(var "undefined")'
    i=1
    while [ "$i" -le 25 ]; do
        printf '))'
        i=$((i + 1))
    done
    printf ')\n) (stack-allocs) (gc-masks))\n'
} > "$TMP_DIR/jp_neg_deep_nested_let.sdrcore"
if "$CHECKER_BIN" "$TMP_DIR/jp_neg_deep_nested_let.sdrcore" > "$TMP_DIR/jp_neg_deep_nested_let.log" 2>&1; then
    echo "FAIL [jp_neg_deep_nested_let]: Lean sidra-check accepted unbound variable in 25-deep nested diverging let" >&2
    exit 1
fi
grep -q "unbound variable 'undefined'" "$TMP_DIR/jp_neg_deep_nested_let.log"
# VCG join/joinrec/jump verification suite (aligned with Wave J2 lowered loop/control-flow IR)
# 1. Positive: forward `join` with parameter & multi-path SSA phi merge
cat > "$TMP_DIR/jp_vcg_phi.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "joinPhi" (("b" bool)) int
      (block
        (let "__sdr_res"
          (join "$j" ("x") (bin add (var "x") (lit-int 1))
            (if (var "b") (jump "$j" (lit-int 10)) (jump "$j" (lit-int 20))))
          (block (apply-dir "__sdr_ensures" (bin geInt (var "__sdr_res") (lit-int 11)))))))
  )
  (stack-allocs)
  (gc-masks)
)
EOF
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/jp_vcg_phi.sdrcore" >/dev/null

# 2. Positive: `joinrec` local `Cell<Int>` (`vcg_local_cell` Wave J2 shape)
cat > "$TMP_DIR/jp_vcg_local_cell.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "localCellJoin" () int
      (block
        (let "__sdr_res"
          (let "c" (cell-new (lit-int 0))
            (block
              (joinrec "$loop" ()
                (if (lit-bool false) (block (lit-unit) (jump "$loop")) (lit-unit))
                (jump "$loop"))
              (cell-get (var "c"))))
          (block (apply-dir "__sdr_ensures" (bin eqInt (var "__sdr_res") (var "__sdr_res")))))))
  )
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "localCellJoin"
      (join-contract "$loop" (invariants (lit-bool true)))))
)
EOF
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/jp_vcg_local_cell.sdrcore" >/dev/null

# 3. Positive: 3-layer `$after`/`$brk`/`$loop` `joinrec` with valid `break` + `decreases` (`vcg_break_inv_valid` shape)
cat > "$TMP_DIR/jp_vcg_break_valid.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "observeOk" () int
      (block
        (let "__sdr_res"
          (let "x" (cell-new (lit-int 0))
            (block
              (join "$after" () (lit-unit)
                (join "$brk" () (jump "$after")
                  (joinrec "$loop" ()
                    (if (bin ltInt (cell-get (var "x")) (lit-int 10))
                      (block
                        (cell-set (var "x") (bin add (cell-get (var "x")) (lit-int 1)))
                        (if (bin eqInt (cell-get (var "x")) (lit-int 1))
                          (jump "$brk")
                          (jump "$loop")))
                      (jump "$after"))
                    (jump "$loop"))))
              (cell-get (var "x"))))
          (block (apply-dir "__sdr_ensures" (bin geInt (var "__sdr_res") (lit-int 0)))))))
  )
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "observeOk"
      (join-contract "$loop"
        (invariants (bin geInt (cell-get (var "x")) (lit-int 0)))
        (decreases (bin sub (lit-int 10) (cell-get (var "x")))))))
)
EOF
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/jp_vcg_break_valid.sdrcore" >/dev/null

# 4. Negative (refuted): 3-layer `joinrec` where `break` violates `invariant` (`vcg_break_inv_unsound` shape)
cat > "$TMP_DIR/jp_vcg_break_unsound.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "observeBad" () int
      (block
        (let "__sdr_res"
          (let "x" (cell-new (lit-int 0))
            (block
              (join "$after" () (lit-unit)
                (join "$brk" () (jump "$after")
                  (joinrec "$loop" ()
                    (if (bin eqInt (cell-get (var "x")) (lit-int 0))
                      (block
                        (cell-set (var "x") (lit-int 1))
                        (jump "$brk"))
                      (jump "$after"))
                    (jump "$loop"))))
              (cell-get (var "x"))))
          (block (apply-dir "__sdr_ensures" (lit-bool true))))))
  )
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "observeBad"
      (join-contract "$loop"
        (invariants (bin eqInt (cell-get (var "x")) (lit-int 0))))))
)
EOF
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/jp_vcg_break_unsound.sdrcore" > "$TMP_DIR/jp_vcg_break_unsound.log" 2>&1; then
    echo "FAIL [jp_vcg_break_unsound]: Lean sidra-check --verify-vcg accepted broken break-invariant joinrec" >&2
    exit 1
fi
grep -qE "VCG REFUTED \(Lean kernel\)|VCG REFUTED/UNKNOWN \(Z3: 'sat'" "$TMP_DIR/jp_vcg_break_unsound.log"

# 5. Positive: `joinrec` cond-`break` with 0-trip `decreases` (`vcg_break_cond_dec` shape)
cat > "$TMP_DIR/jp_vcg_break_cond_dec.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "condBrkDec" (("b" bool)) void
      (let "i" (cell-new (lit-int -1))
        (join "$after" () (lit-unit)
          (join "$brk" () (jump "$after")
            (joinrec "$loop" ()
              (join "$cd" ("cv")
                (if (var "cv")
                  (block
                    (cell-set (var "i") (bin sub (cell-get (var "i")) (lit-int 1)))
                    (jump "$loop"))
                  (jump "$after"))
                (if (var "b")
                  (jump "$brk")
                  (jump "$cd" (bin geInt (cell-get (var "i")) (lit-int 0)))))
              (jump "$loop"))))))
  )
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "condBrkDec"
      (join-contract "$loop"
        (invariants (bin eqInt (cell-get (var "i")) (lit-int -1)))
        (decreases (cell-get (var "i"))))))
)
EOF
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/jp_vcg_break_cond_dec.sdrcore" >/dev/null

# 6. Positive: `joinrec` cond-`continue` + post-cond mutation where loop-header `@i` strictly decreases `4 -> 3 -> 2 -> 1`
cat > "$TMP_DIR/jp_vcg_r3_gate.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "gate" () void
      (let "i" (cell-new (lit-int 4))
        (joinrec "$loop" ()
          (join "$cd" ("cv")
            (if (var "cv")
              (block
                (cell-set (var "i") (bin add (cell-get (var "i")) (lit-int 1)))
                (jump "$loop"))
              (lit-unit))
            (if (bin ltInt (cell-get (var "i")) (lit-int 0))
              (jump "$loop")
              (if (bin gtInt (cell-get (var "i")) (lit-int 1))
                (block
                  (cell-set (var "i") (bin sub (cell-get (var "i")) (lit-int 2)))
                  (jump "$cd" (lit-bool true)))
                (jump "$cd" (lit-bool false)))))
          (jump "$loop"))))
  )
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "gate"
      (join-contract "$loop"
        (invariants (bin and (bin geInt (cell-get (var "i")) (lit-int 0))
                             (bin leInt (cell-get (var "i")) (lit-int 4))))
        (decreases (cell-get (var "i"))))))
)
EOF
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/jp_vcg_r3_gate.sdrcore" >/dev/null

# 7. Positive: `joinrec` cond-`continue` with `requires !b` / 0-trip (`vcg_r3_gatezero` shape)
cat > "$TMP_DIR/jp_vcg_r3_gatezero.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "gatezero" (("b" bool)) void
      (block
        (apply-dir "__sdr_requires" (un not (var "b")))
        (let "i" (cell-new (lit-int -1))
          (joinrec "$loop" ()
            (join "$cd" ("cv")
              (if (var "cv")
                (block
                  (cell-set (var "i") (bin sub (cell-get (var "i")) (lit-int 1)))
                  (jump "$loop"))
                (lit-unit))
              (if (var "b")
                (jump "$loop")
                (jump "$cd" (bin geInt (cell-get (var "i")) (lit-int 0)))))
            (jump "$loop")))))
  )
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "gatezero"
      (join-contract "$loop"
        (invariants (bin eqInt (cell-get (var "i")) (lit-int -1)))
        (decreases (cell-get (var "i"))))))
)
EOF
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/jp_vcg_r3_gatezero.sdrcore" >/dev/null

# 8. Positive: `joinrec` cond-`continue` loop-back + false exit with decreasing measure `2 - @i`
cat > "$TMP_DIR/jp_vcg_r3_contexit.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "contexit" () int
      (let "i" (cell-new (lit-int 0))
        (block
          (joinrec "$loop" ()
            (join "$cd" ("cv")
              (if (var "cv")
                (block (lit-unit) (jump "$loop"))
                (lit-unit))
              (if (bin ltInt (cell-get (var "i")) (lit-int 2))
                (block
                  (cell-set (var "i") (bin add (cell-get (var "i")) (lit-int 1)))
                  (jump "$loop"))
                (jump "$cd" (lit-bool false))))
            (jump "$loop"))
          (cell-get (var "i")))))
  )
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "contexit"
      (join-contract "$loop"
        (invariants (bin and (bin geInt (cell-get (var "i")) (lit-int 0))
                             (bin leInt (cell-get (var "i")) (lit-int 2))))
        (decreases (bin sub (lit-int 2) (cell-get (var "i")))))))
)
EOF
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/jp_vcg_r3_contexit.sdrcore" >/dev/null

# 9. Positive: 3-layer `joinrec` normal `cond == false` preserving post-cond mutation (`vcg_r4_normalfalse` shape)
cat > "$TMP_DIR/jp_vcg_r4_normalfalse.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "normalfalse" (("b" bool)) int
      (block
        (apply-dir "__sdr_requires" (un not (var "b")))
        (let "__sdr_res"
          (let "x" (cell-new (lit-int 0))
            (block
              (join "$after" () (lit-unit)
                (join "$brk" () (jump "$after")
                  (joinrec "$loop" ()
                    (join "$cd" ("cv")
                      (if (var "cv") (block (lit-unit) (jump "$loop")) (jump "$after"))
                      (if (var "b")
                        (jump "$brk")
                        (block
                          (cell-set (var "x") (lit-int 1))
                          (jump "$cd" (lit-bool false)))))
                    (jump "$loop"))))
              (cell-get (var "x"))))
          (block (apply-dir "__sdr_ensures" (bin eqInt (var "__sdr_res") (lit-int 1)))))))
  )
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "normalfalse"
      (join-contract "$loop"
        (invariants (bin eqInt (cell-get (var "x")) (lit-int 0))))))
)
EOF
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/jp_vcg_r4_normalfalse.sdrcore" >/dev/null

# 10. Positive: `joinrec` local frame cell preservation across cond `continue`/`break` (`vcg_r5_frame_vcg` shape)
cat > "$TMP_DIR/jp_vcg_r5_frame.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "readSaved" (("b" bool)) int
      (block
        (apply-dir "__sdr_requires" (un not (var "b")))
        (let "__sdr_res"
          (let "saved" (cell-new (lit-int 42))
            (block
              (join "$after" () (lit-unit)
                (join "$brk" () (jump "$after")
                  (joinrec "$loop" ()
                    (join "$cd" ("cv")
                      (if (var "cv") (block (lit-unit) (jump "$loop")) (jump "$after"))
                      (if (var "b")
                        (jump "$loop")
                        (if (var "b")
                          (jump "$brk")
                          (jump "$cd" (lit-bool false)))))
                    (jump "$loop"))))
              (cell-get (var "saved"))))
          (block (apply-dir "__sdr_ensures" (bin eqInt (var "__sdr_res") (lit-int 42)))))))
  )
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "readSaved"
      (join-contract "$loop"
        (invariants (bin eqInt (cell-get (var "saved")) (lit-int 42)))
        (decreases (lit-int 0)))))
)
EOF
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/jp_vcg_r5_frame.sdrcore" >/dev/null

# 11. Positive: parameterized `joinrec` with scalar loop parameter (`param-tys int`), invariant, and decreases
cat > "$TMP_DIR/jp_vcg_param_loop.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "countDown" (("n" int)) int
      (block
        (apply-dir "__sdr_requires" (bin geInt (var "n") (lit-int 0)))
        (let "__sdr_res"
          (joinrec "$loop" ("i")
            (if (bin gtInt (var "i") (lit-int 0))
              (jump "$loop" (bin sub (var "i") (lit-int 1)))
              (var "i"))
            (jump "$loop" (var "n")))
          (block (apply-dir "__sdr_ensures" (bin eqInt (var "__sdr_res") (lit-int 0)))))))
  )
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "countDown"
      (join-contract "$loop"
        (invariants (bin geInt (var "i") (lit-int 0)))
        (decreases (var "i"))
        (param-tys int))))
)
EOF
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/jp_vcg_param_loop.sdrcore" >/dev/null

# 12. Positive (P1-5): outer `if` wrapping nested `join` phi preserves phi symbol types & constraints
cat > "$TMP_DIR/jp_vcg_if_nested_join_phi.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "ifNestedJoinPhi" (("a" bool) ("b" bool)) int
      (block
        (let "__sdr_res"
          (if (var "a")
            (join "$j" ("x") (bin add (var "x") (lit-int 1))
              (if (var "b") (jump "$j" (lit-int 10)) (jump "$j" (lit-int 20))))
            (lit-int 30))
          (block (apply-dir "__sdr_ensures" (bin geInt (var "__sdr_res") (lit-int 11)))))))
  )
  (stack-allocs)
  (gc-masks)
)
EOF
"$CHECKER_BIN" --verify-vcg "$TMP_DIR/jp_vcg_if_nested_join_phi.sdrcore" >/dev/null

# 13. Negative (refuted, P1-1): `else`-branch back-edge with constant `decreases 0` MUST be refuted
cat > "$TMP_DIR/jp_vcg_else_backedge_nondec.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "elseSpin" () void
      (joinrec "$loop" ()
        (if (lit-bool false) (lit-unit) (jump "$loop"))
        (jump "$loop")))
  )
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "elseSpin"
      (join-contract "$loop"
        (invariants (lit-bool true))
        (decreases (lit-int 0)))))
)
EOF
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/jp_vcg_else_backedge_nondec.sdrcore" > "$TMP_DIR/jp_vcg_else_backedge_nondec.log" 2>&1; then
    echo "FAIL [jp_vcg_else_backedge_nondec]: Lean sidra-check accepted non-decreasing else back-edge" >&2
    exit 1
fi
grep -qE "VCG REFUTED \(Lean kernel\)|VCG REFUTED/UNKNOWN \(Z3: 'sat'" "$TMP_DIR/jp_vcg_else_backedge_nondec.log"

# 14. Negative (refuted, P1-1): condition trampoline direct `continue` with constant `decreases 0` MUST be refuted
cat > "$TMP_DIR/jp_vcg_r3_contexit_nondec.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "contexitNonDec" () int
      (let "i" (cell-new (lit-int 0))
        (block
          (joinrec "$loop" ()
            (join "$cd" ("cv")
              (if (var "cv") (block (lit-unit) (jump "$loop")) (lit-unit))
              (if (bin ltInt (cell-get (var "i")) (lit-int 2))
                (block
                  (cell-set (var "i") (bin add (cell-get (var "i")) (lit-int 1)))
                  (jump "$loop"))
                (jump "$cd" (lit-bool false))))
            (jump "$loop"))
          (cell-get (var "i")))))
  )
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "contexitNonDec"
      (join-contract "$loop"
        (invariants (bin and (bin geInt (cell-get (var "i")) (lit-int 0))
                             (bin leInt (cell-get (var "i")) (lit-int 2))))
        (decreases (lit-int 0)))))
)
EOF
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/jp_vcg_r3_contexit_nondec.sdrcore" > "$TMP_DIR/jp_vcg_r3_contexit_nondec.log" 2>&1; then
    echo "FAIL [jp_vcg_r3_contexit_nondec]: Lean sidra-check accepted constant decreases on cond-continue back-edge" >&2
    exit 1
fi
grep -qE "VCG REFUTED \(Lean kernel\)|VCG REFUTED/UNKNOWN \(Z3: 'sat'" "$TMP_DIR/jp_vcg_r3_contexit_nondec.log"

# 15. Negative (refuted, P1-2): cond mutates `i: 0 -> 1` and body restores `1 -> 0` (header stays 0!) MUST be refuted
cat > "$TMP_DIR/jp_vcg_cond_restore_nondec.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "condRestoreSpin" () void
      (let "i" (cell-new (lit-int 0))
        (joinrec "$loop" ()
          (join "$cd" ("cv")
            (if (var "cv")
              (block
                (cell-set (var "i") (lit-int 0))
                (jump "$loop"))
              (lit-unit))
            (block
              (cell-set (var "i") (lit-int 1))
              (jump "$cd" (lit-bool true))))
          (jump "$loop"))))
  )
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "condRestoreSpin"
      (join-contract "$loop"
        (invariants (bin eqInt (cell-get (var "i")) (lit-int 0)))
        (decreases (cell-get (var "i"))))))
)
EOF
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/jp_vcg_cond_restore_nondec.sdrcore" > "$TMP_DIR/jp_vcg_cond_restore_nondec.log" 2>&1; then
    echo "FAIL [jp_vcg_cond_restore_nondec]: Lean sidra-check accepted cond-mutated/body-restored infinite loop" >&2
    exit 1
fi
grep -qE "VCG REFUTED \(Lean kernel\)|VCG REFUTED/UNKNOWN \(Z3: 'sat'" "$TMP_DIR/jp_vcg_cond_restore_nondec.log"

# 16. Negative (refuted, P1-2): condition `join` param shadowing loop param `i` MUST NOT hijack header `decreases`
cat > "$TMP_DIR/jp_vcg_cond_shadow_nondec.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "shadowDecSpin" () int
      (joinrec "$loop" ("i")
        (join "$cd" ("i")
          (jump "$loop" (lit-int 0))
          (jump "$cd" (lit-int 10)))
        (jump "$loop" (lit-int 0))))
  )
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "shadowDecSpin"
      (join-contract "$loop"
        (invariants (bin geInt (var "i") (lit-int 0)))
        (decreases (var "i"))
        (param-tys int))))
)
EOF
if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/jp_vcg_cond_shadow_nondec.sdrcore" > "$TMP_DIR/jp_vcg_cond_shadow_nondec.log" 2>&1; then
    echo "FAIL [jp_vcg_cond_shadow_nondec]: Lean sidra-check allowed shadowed cond-join param to hijack loop decreases" >&2
    exit 1
fi
grep -qE "VCG REFUTED \(Lean kernel\)|VCG REFUTED/UNKNOWN \(Z3: 'sat'" "$TMP_DIR/jp_vcg_cond_shadow_nondec.log"

# 17. Negative (fail-closed, P1-3 + P1-4 + base): unannotated `joinrec`, empty `(invariants)`, escaping `jump`,
#     `jump` arity mismatch, conflicting explicit `(break "$after")`, duplicate `joinrec` label in same fn,
#     mismatched `param-tys`, and conflicting forward `join` arg types
cat > "$TMP_DIR/jp_vcg_unann_joinrec.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "unann" () void (joinrec "$loop" () (jump "$loop") (jump "$loop")))
  )
  (stack-allocs)
  (gc-masks)
)
EOF
cat > "$TMP_DIR/jp_vcg_empty_inv.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "emptyInv" () void (joinrec "$loop" () (jump "$loop") (jump "$loop")))
  )
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "emptyInv"
      (join-contract "$loop" (invariants))))
)
EOF
cat > "$TMP_DIR/jp_vcg_escape_jump.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "esc" () int (jump "$out" (lit-int 1)))
  )
  (stack-allocs)
  (gc-masks)
)
EOF
cat > "$TMP_DIR/jp_vcg_arity_mismatch.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "badArity" () int (join "$j" ("x") (var "x") (jump "$j" (lit-int 1) (lit-int 2))))
  )
  (stack-allocs)
  (gc-masks)
)
EOF
cat > "$TMP_DIR/jp_vcg_conflict_break_label.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "observeBadOverride" () int
      (block
        (let "__sdr_res"
          (let "x" (cell-new (lit-int 0))
            (block
              (join "$after" () (lit-unit)
                (join "$brk" () (jump "$after")
                  (joinrec "$loop" ()
                    (if (bin eqInt (cell-get (var "x")) (lit-int 0))
                      (block (cell-set (var "x") (lit-int 1)) (jump "$brk"))
                      (jump "$after"))
                    (jump "$loop"))))
              (cell-get (var "x"))))
          (block (apply-dir "__sdr_ensures" (lit-bool true))))))
  )
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "observeBadOverride"
      (join-contract "$loop"
        (invariants (bin eqInt (cell-get (var "x")) (lit-int 0)))
        (break "$after"))))
)
EOF
cat > "$TMP_DIR/jp_vcg_dup_loop_label.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "twoLoopsSameLabel" () int
      (let "x" (cell-new (lit-int 0))
        (block
          (join "$after1" () (lit-unit)
            (join "$brk1" () (jump "$after1")
              (joinrec "$loop" ()
                (if (lit-bool false) (jump "$brk1") (jump "$after1"))
                (jump "$loop"))))
          (join "$after2" () (lit-unit)
            (join "$brk2" () (jump "$after2")
              (joinrec "$loop" ()
                (if (bin eqInt (cell-get (var "x")) (lit-int 0))
                  (block (cell-set (var "x") (lit-int 1)) (jump "$brk2"))
                  (jump "$after2"))
                (jump "$loop"))))
          (cell-get (var "x")))))
  )
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "twoLoopsSameLabel"
      (join-contract "$loop"
        (invariants (bin eqInt (cell-get (var "x")) (lit-int 0))))))
)
EOF
cat > "$TMP_DIR/jp_vcg_param_ty_mismatch.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "badParamTy" (("x" int)) int
      (joinrec "$loop" ("b")
        (lit-int 0)
        (jump "$loop" (var "x"))))
  )
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "badParamTy"
      (join-contract "$loop"
        (invariants (lit-bool true))
        (param-tys bool))))
)
EOF
cat > "$TMP_DIR/jp_vcg_fwd_join_ty_conflict.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs
    (fun "badFwdJoin" (("b" bool)) int
      (join "$j" ("x") (lit-int 1)
        (if (var "b") (jump "$j" (lit-int 10)) (jump "$j" (lit-bool true)))))
  )
  (stack-allocs)
  (gc-masks)
)
EOF
for fc_case in unann_joinrec empty_inv escape_jump arity_mismatch conflict_break_label dup_loop_label param_ty_mismatch fwd_join_ty_conflict; do
    if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/jp_vcg_${fc_case}.sdrcore" > "$TMP_DIR/jp_vcg_${fc_case}.log" 2>&1; then
        echo "FAIL [jp_vcg_${fc_case}]: Lean sidra-check --verify-vcg accepted invalid/unannotated join-point IR" >&2
        exit 1
    fi
    grep -q 'VCG FAIL-CLOSED' "$TMP_DIR/jp_vcg_${fc_case}.log"
done

# 18. Negative (parse error, P2-2): duplicate `(decreases ...)`, `(break ...)`, or `(param-tys ...)` clauses
cat > "$TMP_DIR/jp_vcg_dup_dec.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs (fun "f" () void (joinrec "$loop" () (lit-unit) (jump "$loop"))))
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "f"
      (join-contract "$loop" (invariants (lit-bool true)) (decreases (lit-int 1)) (decreases (lit-int 0)))))
)
EOF
cat > "$TMP_DIR/jp_vcg_dup_brk.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs (fun "f" () void (joinrec "$loop" () (lit-unit) (jump "$loop"))))
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "f"
      (join-contract "$loop" (invariants (lit-bool true)) (break "$b1") (break "$b2"))))
)
EOF
cat > "$TMP_DIR/jp_vcg_dup_param_tys.sdrcore" << 'EOF'
(program
  (vcg-format 2)
  (adts)
  (funs (fun "f" () void (joinrec "$loop" ("i") (lit-unit) (jump "$loop" (lit-int 0)))))
  (stack-allocs)
  (gc-masks)
  (join-contracts
    (fn-joins "f"
      (join-contract "$loop" (invariants (lit-bool true)) (param-tys int) (param-tys bool))))
)
EOF
for dup_case in dup_dec dup_brk dup_param_tys; do
    if "$CHECKER_BIN" --verify-vcg "$TMP_DIR/jp_vcg_${dup_case}.sdrcore" > "$TMP_DIR/jp_vcg_${dup_case}.log" 2>&1; then
        echo "FAIL [jp_vcg_${dup_case}]: Lean sidra-check accepted duplicate join-contract clause" >&2
        exit 1
    fi
    grep -q 'duplicate (' "$TMP_DIR/jp_vcg_${dup_case}.log"
done
echo "PASS [join_points_lean]: Lean sidra-check verified join/joinrec/jump (type/escape/eval + 16 VCG positive/refutation cases covering SSA phi, outer-if nested joinPhi, local cell, break/continue, header-sampled decreases, framing, param-loop + 8 VCG fail-closed + 3 duplicate-clause parse regressions) and rejected all 11 invalid join-point IR programs"
echo "PASS [vcg_live_cross_verification]: sidra verify --dump-core <-> Lean sidra-check --verify-vcg cross-checked (positive + fail-closed + violated ensures/divZero/entryInv + T1 local cell + T2 Int64 shift/casts + T3 mutual-rec decreases + Z6b shadowed assume + in-place compiler kernels + mixed verified def)"

# 11 (awaited at end for maximum overlap with Steps 1-10 & 12-18):
# Full Self-Hosting Compiler Translation Validation
if [ -n "$SELF_HOSTED_PID" ]; then
    sh_rc=0
    wait "$SELF_HOSTED_PID" || sh_rc=$?
    SELF_HOSTED_PID=""
    if [ "$sh_rc" -ne 0 ]; then
        cat "$SELF_HOSTED_LOG" >&2
        exit "$sh_rc"
    fi
    cat "$SELF_HOSTED_LOG"
    echo "PASS [self_hosted_compiler_verified]: entire src/sidra.sdr compiler verified by Lean 4 sidra-check"
else
    echo "SKIP [self_hosted_compiler_verified]: skipped via SIDRA_LEAN_SKIP_SELF_HOSTED=1 (non-core/codegen PR)"
fi

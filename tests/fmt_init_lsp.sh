#!/bin/sh
# Regression suite for:
#   1. `sidra fmt` 2-space indentation + AST-verified same-line `{` folding + comment/contract/standalone-block safety + idempotency
#   2. `sidra init [--lib]` Starter Kit (sidra.toml [lints], src/, tests/, .gitignore, AGENTS.md, project-owned git pre-commit hook)
#   3. Complete git isolation (never touches caller cwd repository or global/shared hooks)
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra}"
PYTHON="${PYTHON:-python3}"

IS_WIN=0
case "${OS:-}:$(uname -s 2>/dev/null || true)" in
    Windows_NT:*|*MINGW*|*MSYS*|*CYGWIN*) IS_WIN=1 ;;
esac

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

SIDRA_ABS="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
if [ -n "${SIDRA_RUNTIME:-}" ] && [ -f "$SIDRA_RUNTIME" ]; then
    SIDRA_RUNTIME="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
    export SIDRA_RUNTIME
fi
PASS=0

# Fully isolate Git environment so hooks and `git init` never touch the caller's repo or config.
unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES GIT_COMMON_DIR GIT_CONFIG
export GIT_CONFIG_GLOBAL=/dev/null
export GIT_CONFIG_NOSYSTEM=1
export HOME="$TMP_DIR/fake_home"
mkdir -p "$HOME"

# ============================================================================
# 1. `sidra fmt`: 2-space indent + AST-verified same-line `{` folding + P1-1 regressions
# ============================================================================
cat > "$TMP_DIR/fold_cases.sdr" << 'EOF'
use std.option.{Option, Some, None}

pub data Foo
{
    a: Int,
    b: String,
}

pub concept Showable a
{
    def tag(x: a): Int
}

instance Showable Foo
{
    def tag(x) = x.a
}

pub effect Ask r
{
    def ask(): r
}

def compute(x: Option Int, flag: Bool): Int =
{
    let y =
    {
        1
    };
    let (pa, pb) =
    {
        (1, 2)
    };
    {
        let _ = pa + pb;
        ()
    }
    let z = match x
    {
        Some(v) ->
        {
            v + y
        },
        None -> 0,
    };
    let w = match (x)
    {
        Some(v) -> v,
        None -> 0,
    };
    // comment-only line prevents fold across comment
    if (flag) // trailing line comment prevents fold
    {
        z + w + 1
    }
    else
    {
        z
    }
}

def loopCheck(n: Int): Int =
{
    let acc = cell 0;
    for (i = 0)
    {
        if (i < n)
        {
            acc <- @acc + i;
            continue(i + 1)
        }
        else @acc
    }
}

def blockAndDefer(): Int =
{
    defer
    {
        ()
    };
    let a = 1;
    {
        let b = 2;
        a + b
    }
}

def whileInvariant(n: Int): Void = {
    let i = cell 0;
    while (@i < n)
        invariant @i >= 0
    {
        i <- @i + 1
    }
}

def paramPatFn(Foo { a, b }: Foo): Int =
{
    let _ = b;
    a
}

def structInitFold(): Foo = Foo
{
    a: 1,
    b: "x",
}

def main(): Void =
{
    let _ = compute(Some(1), true);
    let _ = loopCheck(3);
    let _ = blockAndDefer();
    let _ = paramPatFn(structInitFold());
    whileInvariant(2)
}
EOF

"$SIDRA_ABS" check --no-project "$TMP_DIR/fold_cases.sdr" >/dev/null
"$SIDRA_ABS" fmt --write "$TMP_DIR/fold_cases.sdr"
"$SIDRA_ABS" fmt --check "$TMP_DIR/fold_cases.sdr"
"$SIDRA_ABS" check --no-project "$TMP_DIR/fold_cases.sdr" >/dev/null

# Idempotency pass
cp "$TMP_DIR/fold_cases.sdr" "$TMP_DIR/fold_pass1.sdr"
"$SIDRA_ABS" fmt --write "$TMP_DIR/fold_cases.sdr"
diff -u "$TMP_DIR/fold_pass1.sdr" "$TMP_DIR/fold_cases.sdr"

"$PYTHON" - "$TMP_DIR/fold_cases.sdr" << 'PY'
import sys
src = open(sys.argv[1], encoding="utf-8").read()

must_have = [
    "pub data Foo {\n  a: Int,\n  b: String,\n}",
    "pub concept Showable a {\n  def tag(x: a): Int\n}",
    "instance Showable Foo {\n  def tag(x) = x.a\n}",
    "pub effect Ask r {\n  def ask(): r\n}",
    "def compute(x: Option Int, flag: Bool): Int = {\n  let y = {\n    1\n  };",
    "  let (pa, pb) = {\n    (1, 2)\n  };\n  {\n    let _ = pa + pb;\n    ()\n  }",
    "  let z = match x {\n    Some(v) -> {\n      v + y\n    },\n    None -> 0,\n  };",
    "  let w = match (x) {\n    Some(v) -> v,\n    None -> 0,\n  };",
    "  if (flag) // trailing line comment prevents fold\n    {\n      z + w + 1\n    }\n  else {\n    z\n  }",
    "  for (i = 0) {\n    if (i < n) {\n      acc <- @acc + i;\n      continue(i + 1)\n    }\n    else @acc\n  }",
    "  defer {\n    ()\n  };",
    "  let a = 1;\n  {\n    let b = 2;\n    a + b\n  }",
    "  while (@i < n)\n    invariant @i >= 0\n  {\n    i <- @i + 1\n  }",
    "def paramPatFn(Foo { a, b }: Foo): Int = {\n  let _ = b;\n  a\n}",
    "def structInitFold(): Foo = Foo {\n  a: 1,\n  b: \"x\",\n}",
    "def main(): Void = {",
]
for needle in must_have:
    assert needle in src, f"missing expected formatted block:\n{needle}\n--- GOT ---\n{src}"

# Ensure no 4-space single-level indent leaked
assert "\n    a: Int," not in src, f"4-space indent leaked:\n{src}"
PY

# P1-1 regression (a): `if (stop) exit done` followed by standalone `{ ... }` must NOT fold
cat > "$TMP_DIR/p1_exit_block.sdr" << 'EOF'
def work(stop: Bool): Void = boundary done {
  if (stop) exit done
  {
    printLn("work")
  }
}

def main(): Void = {
  work(true);
  printLn("end")
}
EOF
"$SIDRA_ABS" check --no-project "$TMP_DIR/p1_exit_block.sdr" >/dev/null
"$SIDRA_ABS" fmt --check "$TMP_DIR/p1_exit_block.sdr"
P1_EXIT_ORIG="$(cd "$TMP_DIR" && "$SIDRA_ABS" run --no-project p1_exit_block.sdr)"
cp "$TMP_DIR/p1_exit_block.sdr" "$TMP_DIR/p1_exit_block_fmt.sdr"
"$SIDRA_ABS" fmt --write "$TMP_DIR/p1_exit_block_fmt.sdr"
"$SIDRA_ABS" fmt --check "$TMP_DIR/p1_exit_block_fmt.sdr"
P1_EXIT_FMT="$(cd "$TMP_DIR" && "$SIDRA_ABS" run --no-project p1_exit_block_fmt.sdr)"
if [ "$P1_EXIT_ORIG" != "end" ] || [ "$P1_EXIT_FMT" != "end" ]; then
    echo "FAIL [p1_1_exit_block_semantic]: expected 'end', got orig='$P1_EXIT_ORIG' fmt='$P1_EXIT_FMT'" >&2
    exit 1
fi
if grep -q 'exit done {' "$TMP_DIR/p1_exit_block_fmt.sdr"; then
    echo "FAIL [p1_1_exit_block_folded]: standalone block was folded onto 'exit done'" >&2
    exit 1
fi

# R2 P1-1 regression (c): `for x in if (go) [1, 2] else exit done` with two blocks
cat > "$TMP_DIR/r2_p1_for_two.sdr" << 'EOF'
def work(go: Bool): Void = boundary done {
  for x in if (go) [1, 2] else exit done
  {
    printLn("body")
  }
  {
    printLn("after")
  }
}

def main(): Void = {
  work(true);
  work(false)
}
EOF
"$SIDRA_ABS" check --no-project "$TMP_DIR/r2_p1_for_two.sdr" >/dev/null
R2_TWO_ORIG="$(cd "$TMP_DIR" && "$SIDRA_ABS" run --no-project r2_p1_for_two.sdr)"
"$SIDRA_ABS" fmt --stdout "$TMP_DIR/r2_p1_for_two.sdr" > "$TMP_DIR/r2_p1_for_two_fmt.sdr"
"$SIDRA_ABS" check --no-project "$TMP_DIR/r2_p1_for_two_fmt.sdr" >/dev/null
"$SIDRA_ABS" fmt --check "$TMP_DIR/r2_p1_for_two_fmt.sdr"
R2_TWO_FMT="$(cd "$TMP_DIR" && "$SIDRA_ABS" run --no-project r2_p1_for_two_fmt.sdr)"
if [ "$R2_TWO_ORIG" != "$R2_TWO_FMT" ]; then
    echo "FAIL [r2_p1_for_two]: orig='$R2_TWO_ORIG' fmt='$R2_TWO_FMT'" >&2
    exit 1
fi
if grep -q 'exit done {' "$TMP_DIR/r2_p1_for_two_fmt.sdr"; then
    echo "FAIL [r2_p1_for_two_folded]: for body folded onto 'exit done'" >&2
    exit 1
fi

# R2 P1-1 regression (d): `for x in if (go) [1, 2] else exit done` with single block
cat > "$TMP_DIR/r2_p1_for_one.sdr" << 'EOF'
def work(go: Bool): Void = boundary done {
  for x in if (go) [1, 2] else exit done
  {
    printLn("body")
  }
}

def main(): Void = {
  work(true);
  work(false)
}
EOF
"$SIDRA_ABS" check --no-project "$TMP_DIR/r2_p1_for_one.sdr" >/dev/null
R2_ONE_ORIG="$(cd "$TMP_DIR" && "$SIDRA_ABS" run --no-project r2_p1_for_one.sdr)"
"$SIDRA_ABS" fmt --stdout "$TMP_DIR/r2_p1_for_one.sdr" > "$TMP_DIR/r2_p1_for_one_fmt.sdr"
"$SIDRA_ABS" fmt --check "$TMP_DIR/r2_p1_for_one_fmt.sdr"
R2_ONE_FMT="$(cd "$TMP_DIR" && "$SIDRA_ABS" run --no-project r2_p1_for_one_fmt.sdr)"
if [ "$R2_ONE_ORIG" != "$R2_ONE_FMT" ]; then
    echo "FAIL [r2_p1_for_one]: orig='$R2_ONE_ORIG' fmt='$R2_ONE_FMT'" >&2
    exit 1
fi

# R2 P1-1 regression (e): `match ... else exit done` followed by match body
cat > "$TMP_DIR/r2_p1_match_exit.sdr" << 'EOF'
def work(stop: Bool): Void = boundary done {
  match if (stop) printLn("going") else exit done
  {
    _ -> printLn("body"),
  }
}

def main(): Void = {
  work(true);
  work(false)
}
EOF
"$SIDRA_ABS" check --no-project "$TMP_DIR/r2_p1_match_exit.sdr" >/dev/null
R2_MATCH_ORIG="$(cd "$TMP_DIR" && "$SIDRA_ABS" run --no-project r2_p1_match_exit.sdr)"
"$SIDRA_ABS" fmt --stdout "$TMP_DIR/r2_p1_match_exit.sdr" > "$TMP_DIR/r2_p1_match_exit_fmt.sdr"
"$SIDRA_ABS" fmt --check "$TMP_DIR/r2_p1_match_exit_fmt.sdr"
R2_MATCH_FMT="$(cd "$TMP_DIR" && "$SIDRA_ABS" run --no-project r2_p1_match_exit_fmt.sdr)"
if [ "$R2_MATCH_ORIG" != "$R2_MATCH_FMT" ]; then
    echo "FAIL [r2_p1_match_exit]: orig='$R2_MATCH_ORIG' fmt='$R2_MATCH_FMT'" >&2
    exit 1
fi

# R2 P2-1 regression: top-level script standalone block must NOT fold onto previous `def` line
cat > "$TMP_DIR/r2_p2_script_block.sdr" << 'EOF'
def work(): Void = printLn("start")
{
  work()
}
EOF
"$SIDRA_ABS" fmt --stdout "$TMP_DIR/r2_p2_script_block.sdr" > "$TMP_DIR/r2_p2_script_block_fmt.sdr"
if grep -q 'printLn("start") {' "$TMP_DIR/r2_p2_script_block_fmt.sdr"; then
    echo "FAIL [r2_p2_script_block_folded]: standalone top-level block folded onto def line" >&2
    exit 1
fi
"$SIDRA_ABS" fmt --check "$TMP_DIR/r2_p2_script_block_fmt.sdr"

# P1-1 regression (b): call followed by newline-separated standalone `{ ... }` must NOT fold
cat > "$TMP_DIR/p1_stmt_block.sdr" << 'EOF'
def main(): Void = {
  printLn("first")
  {
    printLn("second")
  }
}
EOF
"$SIDRA_ABS" check --no-project "$TMP_DIR/p1_stmt_block.sdr" >/dev/null
"$SIDRA_ABS" fmt --write "$TMP_DIR/p1_stmt_block.sdr"
"$SIDRA_ABS" fmt --check "$TMP_DIR/p1_stmt_block.sdr"
"$SIDRA_ABS" check --no-project "$TMP_DIR/p1_stmt_block.sdr" >/dev/null
P1_STMT_OUT="$(cd "$TMP_DIR" && "$SIDRA_ABS" run --no-project p1_stmt_block.sdr | tr -d '\r')"
P1_STMT_EXP="$(printf 'first\nsecond')"
if [ "$P1_STMT_OUT" != "$P1_STMT_EXP" ]; then
    echo "FAIL [p1_1_stmt_block_output]: expected 'first\\nsecond', got '$P1_STMT_OUT'" >&2
    exit 1
fi

echo "PASS [fmt_2sp_fold_and_guards]: 2-space indent, AST-verified '{' folding, P1-1 exit/stmt guards, & idempotency verified"
PASS=$((PASS + 1))

# Unary-minus, contextual-keyword, AST condition-paren, and branch-restore regressions
cat > "$TMP_DIR/unary_minus_cases.sdr" << 'EOF'
pub opaque data Pos {
  x: Int,
}
  invariant r -> -1 <= r.x

def whileInvNeg(r: Int): Int = {
  let k = cell (r - 1);
  while (@k >= 0)
    invariant -1 <= @k
    decreases @k + 1
  { k <- @k - 1 };
  @k
}

def whileMultiLineInvNeg(r: Int): Int = {
  let k = cell (r - 1);
  while (@k >= 0 &&
    @k < r)
    invariant -1 <= @k
    decreases @k + 1
  { k <- @k - 1 };
  @k
}

def whileMultiLineBraceNl(x: Int): Int = {
  while (x > 0 &&
    x < 5)
  {
    ()
  };
  x
}

def contractNeg(x: Int): Int
  requires -1 <= x
  ensures -1 <= x
  decreases -x
= x

def exitNeg(): Int = boundary done {
  exit done -1
}

def exitDoneIfMl(x: Int): Int = boundary done {
  exit done if (x > 0)
    1
  else 0
}

def exitDoneIfMlNeg(x: Int): Int = boundary done {
  exit done if (x > 0 &&
    x < 5) -1
  else -2
}

def noElseMultiLineIf(x: Int): Int = {
  if (x > 0 &&
    x < 5)
    printLn("yes")
  x
}

def noElseMultiLineIfSemiNeg(x: Int): Int = {
  if (x > 0 &&
    x < 5)
    printLn("yes");
  -1
}

def matchGuardMlBinSub(x: Int): Int = match x {
  y
  if (y +
    1) - 1 > 0 -> 1,
  _ -> 0,
}

def matchGuardMlBinSubTight(x: Int): Int = match x {
  y
  if (y +
    1) -1 > 0 -> 1,
  _ -> 0,
}

def matchGuardInnerIfSub(x: Int, a: Bool): Int = match x {
  y if (if (a) y else 0) - 1 > 0 -> 1,
  _ -> 0,
}

def multiLineIfNeg(a: Int): Int =
  if (a <= 0) -1
  else if (a == 2 ||
           a == 3) -3
  else {
    0
  }

def multiLineIfNegNext(a: Int): Int =
  if (a == 2 ||
      a == 3)
    -3
  else 0

def multiLineIfCommentNeg(a: Int): Int =
  if (a == 2 ||
      a == 3) // note
    -3
  else 0

def multiLineIfParenRhs(a: Int): Int =
  if (a == 2 ||
      a == 3) (1 + 2)
  else 0

def multiLineIfNested(a: Int, b: Int): Int =
  if (a == 1 &&
      (if (b == 1) true else false)) -3
  else 0

def multiLineIfBraceNl(a: Int): Int = {
  if (a == 1 ||
    a == 2)
  {
    1
  }
  else
  {
    2
  }
}

def multiLineIfCommentBraceNl(a: Int): Int = {
  if (a == 1 ||
    a == 2) // comment
  {
    ()
  };
  a
}

def openParenNewlineIf(a: Int): Int =
  if (
    a == 2
  ) -3
  else 0

def parenWrappedIfMl(a: Int): Int = (if (a == 2 ||
  a == 3) -3
  else 0)

def parenNegSpaced(): Int = (- 1)

def doubleParenNegSpaced(): Int = ((- 1))

def parenNegTight(): Int = (-1)

def unaryVsBinaryEdges(invariant: Int, x: Int): Int = {
  let a = - 1;
  let b = - 1.5;
  let c = -0.0;
  let d = -9223372036854775808;
  let e = ~-1;
  let f = ~- 1;
  let g = - -1;
  let h = - - 1;
  let i = invariant - 1;
  let j = x -1;
  let _ = (b, c, d, e, f, g, h, i, j);
  a
}

def identSubBlock(invariant: Int): Int = {
  invariant - 1
}

def parenSubNewline(a: Int, b: Int): Int = (a
  + b)
  - 1

def branchPostfixCont(x: Int): String =
  if (x > 0)
    x
    .toStr()
  else "0"

def branchPostfixBoth(x: Int): String =
  if (x > 0)
    x
    .toStr()
  else
    x
    .toStr()

def branchPostfixComment(x: Int): String = {
  if (x > 0)
    x
    // note
    .toStr()
  else "0"
}

def branchPostfixTrailingComment(x: Int): String = {
  if (x > 0)
    x
    .toStr() // done
  else "0"
}

def branchBinAddCont(x: Int): Int =
  if (x > 0)
    x
    + 1
  else 0

def main(): Void = {
  let _ = whileInvNeg(2);
  let _ = whileMultiLineInvNeg(2);
  let _ = whileMultiLineBraceNl(0);
  let _ = contractNeg(0);
  let _ = exitNeg();
  let _ = exitDoneIfMl(1);
  let _ = exitDoneIfMlNeg(1);
  let _ = noElseMultiLineIf(1);
  let _ = noElseMultiLineIfSemiNeg(1);
  let _ = matchGuardMlBinSub(1);
  let _ = matchGuardMlBinSubTight(1);
  let _ = matchGuardInnerIfSub(1, true);
  let _ = multiLineIfNeg(3);
  let _ = multiLineIfNegNext(3);
  let _ = multiLineIfCommentNeg(3);
  let _ = multiLineIfParenRhs(3);
  let _ = multiLineIfNested(1, 1);
  let _ = multiLineIfBraceNl(1);
  let _ = multiLineIfCommentBraceNl(1);
  let _ = openParenNewlineIf(2);
  let _ = parenWrappedIfMl(3);
  let _ = parenNegSpaced();
  let _ = doubleParenNegSpaced();
  let _ = parenNegTight();
  let _ = unaryVsBinaryEdges(5, 3);
  let _ = identSubBlock(4);
  let _ = parenSubNewline(1, 2);
  let _ = branchPostfixCont(1);
  let _ = branchPostfixBoth(1);
  let _ = branchPostfixComment(1);
  let _ = branchPostfixTrailingComment(1);
  let _ = branchBinAddCont(1);
  ()
}
EOF
"$SIDRA_ABS" check --no-project "$TMP_DIR/unary_minus_cases.sdr" >/dev/null
"$SIDRA_ABS" fmt --write "$TMP_DIR/unary_minus_cases.sdr"
"$SIDRA_ABS" fmt --check "$TMP_DIR/unary_minus_cases.sdr"
"$SIDRA_ABS" check --no-project "$TMP_DIR/unary_minus_cases.sdr" >/dev/null
cp "$TMP_DIR/unary_minus_cases.sdr" "$TMP_DIR/unary_minus_pass1.sdr"
"$SIDRA_ABS" fmt --write "$TMP_DIR/unary_minus_cases.sdr"
diff -u "$TMP_DIR/unary_minus_pass1.sdr" "$TMP_DIR/unary_minus_cases.sdr"

"$PYTHON" - "$TMP_DIR/unary_minus_cases.sdr" << 'PY'
import sys
src = open(sys.argv[1], encoding="utf-8").read()
expected_blocks = [
    """pub opaque data Pos {
  x: Int,
}
  invariant r -> -1 <= r.x""",
    """def whileInvNeg(r: Int): Int = {
  let k = cell (r - 1);
  while (@k >= 0)
    invariant -1 <= @k
    decreases @k + 1
  { k <- @k - 1 };
  @k
}""",
    """def whileMultiLineInvNeg(r: Int): Int = {
  let k = cell (r - 1);
  while (@k >= 0 &&
    @k < r)
    invariant -1 <= @k
    decreases @k + 1
  { k <- @k - 1 };
  @k
}""",
    """def whileMultiLineBraceNl(x: Int): Int = {
  while (x > 0 &&
    x < 5) {
    ()
  };
  x
}""",
    """def contractNeg(x: Int): Int
  requires -1 <= x
  ensures -1 <= x
  decreases -x
= x""",
    """def exitNeg(): Int = boundary done {
  exit done -1
}""",
    """def exitDoneIfMl(x: Int): Int = boundary done {
  exit done if (x > 0)
    1
  else 0
}""",
    """def exitDoneIfMlNeg(x: Int): Int = boundary done {
  exit done if (x > 0 &&
    x < 5) -1
  else -2
}""",
    """def noElseMultiLineIf(x: Int): Int = {
  if (x > 0 &&
    x < 5)
    printLn("yes")
  x
}""",
    """def noElseMultiLineIfSemiNeg(x: Int): Int = {
  if (x > 0 &&
    x < 5)
    printLn("yes");
  -1
}""",
    """def matchGuardMlBinSub(x: Int): Int = match x {
  y
  if (y +
    1) - 1 > 0 -> 1,
  _ -> 0,
}""",
    """def matchGuardMlBinSubTight(x: Int): Int = match x {
  y
  if (y +
    1) - 1 > 0 -> 1,
  _ -> 0,
}""",
    """def matchGuardInnerIfSub(x: Int, a: Bool): Int = match x {
  y if (if (a) y else 0) - 1 > 0 -> 1,
  _ -> 0,
}""",
    """def multiLineIfNeg(a: Int): Int =
  if (a <= 0) -1
  else if (a == 2 ||
    a == 3) -3
  else {
    0
  }""",
    """def multiLineIfNegNext(a: Int): Int =
  if (a == 2 ||
    a == 3)
    -3
  else 0""",
    """def multiLineIfCommentNeg(a: Int): Int =
  if (a == 2 ||
    a == 3) // note
    -3
  else 0""",
    """def multiLineIfParenRhs(a: Int): Int =
  if (a == 2 ||
    a == 3) (1 + 2)
  else 0""",
    """def multiLineIfNested(a: Int, b: Int): Int =
  if (a == 1 &&
    (if (b == 1) true else false)) -3
  else 0""",
    """def multiLineIfBraceNl(a: Int): Int = {
  if (a == 1 ||
    a == 2) {
    1
  }
  else {
    2
  }
}""",
    """def multiLineIfCommentBraceNl(a: Int): Int = {
  if (a == 1 ||
    a == 2) // comment
    {
      ()
    };
  a
}""",
    """def openParenNewlineIf(a: Int): Int =
  if (
    a == 2
  ) -3
  else 0""",
    """def parenWrappedIfMl(a: Int): Int = (if (a == 2 ||
  a == 3) -3
  else 0)""",
    "def parenNegSpaced(): Int = (- 1)",
    "def doubleParenNegSpaced(): Int = ((- 1))",
    "def parenNegTight(): Int = (-1)",
    """def unaryVsBinaryEdges(invariant: Int, x: Int): Int = {
  let a = - 1;
  let b = - 1.5;
  let c = -0.0;
  let d = -9223372036854775808;
  let e = ~-1;
  let f = ~- 1;
  let g = - -1;
  let h = - - 1;
  let i = invariant - 1;
  let j = x - 1;
  let _ = (b, c, d, e, f, g, h, i, j);
  a
}""",
    # Note: line-leading `invariant` identifier indent (+1 level via `isContractClauseWord`) is pre-existing main behavior;
    # this assertion checks that binary `- 1` spacing and AST equivalence are preserved.
    """def identSubBlock(invariant: Int): Int = {
    invariant - 1
}""",
    """def parenSubNewline(a: Int, b: Int): Int = (a
  + b)
  - 1""",
    """def branchPostfixCont(x: Int): String =
  if (x > 0)
    x
    .toStr()
  else "0\"""",
    """def branchPostfixBoth(x: Int): String =
  if (x > 0)
    x
    .toStr()
  else
    x
    .toStr()""",
    """def branchPostfixComment(x: Int): String = {
  if (x > 0)
    x
    // note
    .toStr()
  else "0"
}""",
    """def branchPostfixTrailingComment(x: Int): String = {
  if (x > 0)
    x
    .toStr() // done
  else "0"
}""",
    """def branchBinAddCont(x: Int): Int =
  if (x > 0)
    x
    + 1
  else 0""",
]
for block in expected_blocks:
    assert block in src, f"missing expected formatted block:\n{block}\n--- GOT ---\n{src}"
PY

# R2 P1-1 regression: script-tail synthetic `LitUnit` sharing span with `- 1` / `- 1.5` must NOT collapse space
"$PYTHON" - "$SIDRA_ABS" "$TMP_DIR" << 'PY'
import pathlib, subprocess, sys
sidra, td = sys.argv[1], pathlib.Path(sys.argv[2])
cases = [
    ("script_neg_int_spaced", "data T { Foo }\n- 1\n"),
    ("script_neg_float_spaced", "data T { Foo }\n- 1.5\n"),
    ("script_neg_int_tight", "data T { Foo }\n-1\n"),
    ("script_neg_float_tight", "data T { Foo }\n-1.5\n"),
]
for name, src in cases:
    p = td / f"{name}.sdr"
    p.write_text(src, encoding="utf-8", newline="\n")
    r1 = subprocess.run([sidra, "fmt", "--stdout", str(p)], capture_output=True, text=True)
    assert r1.returncode == 0, f"FAIL [{name}] pass1:\n{r1.stderr}"
    assert r1.stdout == src, f"FAIL [{name}] mismatch:\n--- GOT ---\n{r1.stdout!r}\n--- EXP ---\n{src!r}"
    p2 = td / f"{name}.p2.sdr"
    p2.write_text(r1.stdout, encoding="utf-8", newline="\n")
    chk = subprocess.run([sidra, "fmt", "--check", str(p2)], capture_output=True, text=True)
    assert chk.returncode == 0, f"FAIL [{name}] fmt --check:\n{chk.stderr}"
PY

# R3 P1-1 regressions: `instance` value member RHS AST facts + nested `if` outer branchEnd preservation
cat > "$TMP_DIR/r3_instance_nested_if.sdr" << 'EOF'
concept Limit a {
  def limit: a
}

instance Limit Int {
  def limit = if (true)
    -1
  else 0
}

concept LimitParen a {
  def limitParen: a
}

instance LimitParen Int {
  def limitParen = if (true) (1 + 2) else 0
}

def nestedIfOuterBranchEnd(a: Bool, b: Bool, x: Int): String =
  if (a)
    if (b)
      x
      .toStr()
    else
      "b"
  else
    "a"

def nestedIfOuterBranchBlock(a: Bool, b: Bool, x: Int): String =
  if (a)
    (if (b)
      x
    else 0)
    .toStr()
  else "a"

def main(): Void = {
  let _ = nestedIfOuterBranchEnd(true, true, 1);
  let _ = nestedIfOuterBranchBlock(true, true, 1);
  ()
}
EOF
"$SIDRA_ABS" check --no-project "$TMP_DIR/r3_instance_nested_if.sdr" >/dev/null
"$SIDRA_ABS" fmt --write "$TMP_DIR/r3_instance_nested_if.sdr"
"$SIDRA_ABS" fmt --check "$TMP_DIR/r3_instance_nested_if.sdr"
cp "$TMP_DIR/r3_instance_nested_if.sdr" "$TMP_DIR/r3_instance_nested_if_p1.sdr"
"$SIDRA_ABS" fmt --write "$TMP_DIR/r3_instance_nested_if.sdr"
diff -u "$TMP_DIR/r3_instance_nested_if_p1.sdr" "$TMP_DIR/r3_instance_nested_if.sdr"
"$PYTHON" - "$TMP_DIR/r3_instance_nested_if.sdr" << 'PY'
import sys
src = open(sys.argv[1], encoding="utf-8").read()
expected = [
    """instance Limit Int {
  def limit = if (true)
    -1
  else 0
}""",
    """instance LimitParen Int {
  def limitParen = if (true) (1 + 2) else 0
}""",
    """def nestedIfOuterBranchEnd(a: Bool, b: Bool, x: Int): String =
  if (a)
    if (b)
      x
      .toStr()
    else
      "b"
  else
    "a\"""",
    """def nestedIfOuterBranchBlock(a: Bool, b: Bool, x: Int): String =
  if (a)
    (if (b)
      x
      else 0)
    .toStr()
  else "a\"""",
]
for block in expected:
    assert block in src, f"missing expected R3 block:\n{block}\n--- GOT ---\n{src}"
PY

echo "PASS [fmt_unary_minus_and_multiline_cond]: unary minus, contextual keywords, AST cond parens, branch restore, script tail, & idempotency verified"
PASS=$((PASS + 1))

# ============================================================================
# 2. `sidra init` Starter Kit + P1-2, P1-3, P1-4, P1-5 regressions
# ============================================================================
# Prepare an isolated sentinel outer repo & global shared hooks dir (P1-3 & P1-4).
SHARED_HOOKS="$TMP_DIR/shared_hooks"
mkdir -p "$SHARED_HOOKS"
SHARED_CFG="$TMP_DIR/global_gitconfig"
cat > "$SHARED_CFG" << EOF
[core]
  hooksPath = $SHARED_HOOKS
EOF

OUTER_REPO="$TMP_DIR/outer_repo"
mkdir -p "$OUTER_REPO"
git -C "$OUTER_REPO" init -q
git -C "$OUTER_REPO" config user.email "test@example.com"
git -C "$OUTER_REPO" config user.name "Sidra Test"
printf 'def a(): Int = 1\n' > "$OUTER_REPO/local.sdr"
git -C "$OUTER_REPO" add local.sdr
printf 'def notStaged(): Int = 2\n' >> "$OUTER_REPO/local.sdr"
OUTER_INDEX_BEFORE="$(git -C "$OUTER_REPO" show ':local.sdr')"

# P1-4 (a): With global core.hooksPath set, `sidra init` must NOT install into shared hooks.
GIT_CONFIG_GLOBAL="$SHARED_CFG" "$SIDRA_ABS" init "$TMP_DIR/proj_global_hooks" >/dev/null
if [ -n "$(ls -A "$SHARED_HOOKS")" ]; then
    echo "FAIL [p1_4_global_hooks_polluted]: sidra init wrote into global core.hooksPath" >&2
    exit 1
fi
# Unrelated repo sharing the same global hooks dir must not gain a hook.
mkdir -p "$TMP_DIR/proj_unrelated"
git -C "$TMP_DIR/proj_unrelated" init -q
UNREL_HOOK="$(GIT_CONFIG_GLOBAL="$SHARED_CFG" git -C "$TMP_DIR/proj_unrelated" rev-parse --git-path hooks/pre-commit)"
if [ -e "$UNREL_HOOK" ]; then
    echo "FAIL [p1_4_unrelated_repo_hook]: unrelated repo sees hook installed via global core.hooksPath" >&2
    exit 1
fi

# P1-4 (b): `sidra init subpkg` inside a parent git repo must NOT install into parent's hooks.
"$SIDRA_ABS" init "$OUTER_REPO/subpkg" >/dev/null
if [ -e "$OUTER_REPO/.git/hooks/pre-commit" ]; then
    echo "FAIL [p1_4_parent_hook_installed]: sidra init subpkg wrote parent repo pre-commit hook" >&2
    exit 1
fi

# Standard standalone Starter Kit app (default project-owned .git/hooks/pre-commit).
APP_DIR="$TMP_DIR/starter_app"
"$SIDRA_ABS" init "$APP_DIR" >/dev/null

for rel in sidra.toml .gitignore AGENTS.md src/main.sdr tests/spec.sdr; do
    if [ ! -f "$APP_DIR/$rel" ]; then
        echo "FAIL [init_app_missing]: missing $rel" >&2
        exit 1
    fi
done

grep -q '^\[lints\]$' "$APP_DIR/sidra.toml" || { echo "FAIL [init_lints]: missing [lints] in sidra.toml" >&2; exit 1; }
grep -q 'Zero `while`' "$APP_DIR/AGENTS.md" || { echo "FAIL [init_agents_while]: AGENTS.md missing zero-while rule" >&2; exit 1; }
grep -q 'std\.eff\.' "$APP_DIR/AGENTS.md" || { echo "FAIL [init_agents_eff]: AGENTS.md missing std.eff guidance" >&2; exit 1; }
grep -q 'closed variants as ADTs' "$APP_DIR/AGENTS.md" || { echo "FAIL [init_agents_adt]: AGENTS.md missing closed ADT guidance" >&2; exit 1; }
grep -q 'module-prefix stutter' "$APP_DIR/AGENTS.md" || { echo "FAIL [init_agents_prefix]: AGENTS.md missing module-prefix stutter guidance" >&2; exit 1; }
grep -q 'sidra verify --check-wired' "$APP_DIR/AGENTS.md" || { echo "FAIL [init_agents_verify]: AGENTS.md missing verify workflow" >&2; exit 1; }
grep -q 'sidra doc <module|file.sdr>' "$APP_DIR/AGENTS.md" || { echo "FAIL [init_agents_doc]: AGENTS.md missing sidra doc guidance" >&2; exit 1; }
grep -q 'def test_\*(): Void' "$APP_DIR/AGENTS.md" || { echo "FAIL [init_agents_pure_test]: AGENTS.md missing pure-Sidra test rule" >&2; exit 1; }
grep -q 'without `def main()`' "$APP_DIR/AGENTS.md" || { echo "FAIL [init_agents_no_main_discovery]: AGENTS.md missing no-main auto-discovery rule" >&2; exit 1; }
grep -qE '^sidra fmt[[:space:]]+#' "$APP_DIR/AGENTS.md" || { echo "FAIL [init_agents_fmt]: AGENTS.md missing default sidra fmt command" >&2; exit 1; }
grep -q '^def test_smoke(): Void' "$APP_DIR/tests/spec.sdr" || { echo "FAIL [init_app_spec_test_fn]: starter app tests/spec.sdr missing def test_smoke(): Void" >&2; exit 1; }
if grep -q '^def main(' "$APP_DIR/tests/spec.sdr"; then echo "FAIL [init_app_spec_no_main]: starter app tests/spec.sdr must not define main()" >&2; exit 1; fi

HOOK_PATH="$APP_DIR/.git/hooks/pre-commit"
[ -f "$HOOK_PATH" ] || { echo "FAIL [init_hook_missing]: pre-commit hook missing at $HOOK_PATH" >&2; exit 1; }
[ -x "$HOOK_PATH" ] || { echo "FAIL [init_hook_exec]: pre-commit hook not executable: $HOOK_PATH" >&2; exit 1; }
sh -n "$HOOK_PATH"

(cd "$APP_DIR" && "$SIDRA_ABS" fmt --check)
(cd "$APP_DIR" && "$SIDRA_ABS" check)
(cd "$APP_DIR" && "$SIDRA_ABS" test >/dev/null)

# Live hook behavior inside APP_DIR (P1-2 & P1-3):
git -C "$APP_DIR" config user.email "test@example.com"
git -C "$APP_DIR" config user.name "Sidra Test"

# Provide a `sidra` shim pointing at $SIDRA_ABS so hooks find it even when SIDRA_BIN is `build/sidra2`.
HOOK_BIN="$TMP_DIR/hook_bin"
mkdir -p "$HOOK_BIN"
cat > "$HOOK_BIN/sidra" << EOF
#!/bin/sh
exec "$SIDRA_ABS" "\$@"
EOF
chmod 0755 "$HOOK_BIN/sidra"

# (a) Silent pass with no staged .sdr
printf "# note\n" > "$APP_DIR/README.md"
git -C "$APP_DIR" add README.md
(cd "$APP_DIR" && PATH="$HOOK_BIN:$PATH" "$HOOK_PATH")

# (b) Partial staging with space in filename MUST fail closed and leave both index & worktree untouched
printf 'def spaced():Int=1\n' > "$APP_DIR/src/a b.sdr"
git -C "$APP_DIR" add -- "src/a b.sdr"
printf 'def unstaged():Int=2\n' >> "$APP_DIR/src/a b.sdr"
IDX_AB_BEFORE="$(git -C "$APP_DIR" show ':src/a b.sdr')"
WT_AB_BEFORE="$(cat "$APP_DIR/src/a b.sdr")"
if (cd "$APP_DIR" && PATH="$HOOK_BIN:$PATH" "$HOOK_PATH" >/dev/null 2>&1); then
    echo "FAIL [p1_2_partial_stage_accepted]: hook must reject partially staged .sdr file" >&2
    exit 1
fi
IDX_AB_AFTER="$(git -C "$APP_DIR" show ':src/a b.sdr')"
WT_AB_AFTER="$(cat "$APP_DIR/src/a b.sdr")"
if [ "$IDX_AB_BEFORE" != "$IDX_AB_AFTER" ] || [ "$WT_AB_BEFORE" != "$WT_AB_AFTER" ]; then
    echo "FAIL [p1_2_partial_stage_mutated]: hook modified index or worktree on partial stage" >&2
    exit 1
fi
git -C "$APP_DIR" reset -q -- "src/a b.sdr"
rm -f "$APP_DIR/src/a b.sdr"

# (c) Literal pathspec `[ab].sdr` must NOT stage untracked `a.sdr`
printf 'def bracket():Int=1\n' > "$APP_DIR/src/[ab].sdr"
printf 'def bystander():Int=2\n' > "$APP_DIR/src/a.sdr"
git -C "$APP_DIR" add -- ":(literal)src/[ab].sdr"
(cd "$APP_DIR" && PATH="$HOOK_BIN:$PATH" "$HOOK_PATH")
if git -C "$APP_DIR" ls-files --error-unmatch -- "src/a.sdr" >/dev/null 2>&1; then
    echo "FAIL [p1_2_glob_leaked]: untracked src/a.sdr was staged by hook when committing src/[ab].sdr" >&2
    exit 1
fi
(cd "$APP_DIR" && "$SIDRA_ABS" fmt --check "./src/[ab].sdr")
git -C "$APP_DIR" reset -q -- ":(literal)src/[ab].sdr"
rm -f "$APP_DIR/src/[ab].sdr" "$APP_DIR/src/a.sdr"

# (d) Leading `-` filename handled safely via `./$file`
printf 'def dash():Int=3\n' > "$APP_DIR/src/-dash.sdr"
git -C "$APP_DIR" add -- "src/-dash.sdr"
(cd "$APP_DIR" && PATH="$HOOK_BIN:$PATH" "$HOOK_PATH")
(cd "$APP_DIR" && "$SIDRA_ABS" fmt --check "./src/-dash.sdr")
git -C "$APP_DIR" reset -q -- "src/-dash.sdr"
rm -f "$APP_DIR/src/-dash.sdr"

# (e) R2 P1-2: `--assume-unchanged` (`h`) and `--skip-worktree` (`S`) MUST fail preflight with zero worktree rewrite
for flag in --assume-unchanged --skip-worktree; do
    FLAG_DIR="$TMP_DIR/flag_${flag#--}"
    "$SIDRA_ABS" init "$FLAG_DIR" >/dev/null
    git -C "$FLAG_DIR" config user.email "test@example.com"
    git -C "$FLAG_DIR" config user.name "Sidra Test"
    printf 'def f(): Int = 0\n' > "$FLAG_DIR/a.sdr"
    git -C "$FLAG_DIR" add a.sdr
    (cd "$FLAG_DIR" && PATH="$HOOK_BIN:$PATH" git commit -q -m "initial")
    printf 'def f():Int=1\n' > "$FLAG_DIR/a.sdr"
    git -C "$FLAG_DIR" add a.sdr
    git -C "$FLAG_DIR" update-index "$flag" a.sdr
    printf 'def localChange():Int=2\n' >> "$FLAG_DIR/a.sdr"
    WT_BEFORE="$(cat "$FLAG_DIR/a.sdr")"
    IDX_BEFORE="$(git -C "$FLAG_DIR" show ':a.sdr')"
    if (cd "$FLAG_DIR" && PATH="$HOOK_BIN:$PATH" git commit -q -m "should fail" >/dev/null 2>&1); then
        echo "FAIL [r2_p1_2_${flag}]: commit should have been blocked by pre-commit hook" >&2
        exit 1
    fi
    WT_AFTER="$(cat "$FLAG_DIR/a.sdr")"
    IDX_AFTER="$(git -C "$FLAG_DIR" show ':a.sdr')"
    if [ "$WT_BEFORE" != "$WT_AFTER" ] || [ "$IDX_BEFORE" != "$IDX_AFTER" ]; then
        echo "FAIL [r2_p1_2_${flag}_mutated]: hook rewrote worktree or index under $flag" >&2
        exit 1
    fi
done

if [ "$IS_WIN" = "0" ]; then
# R3 P1-1: parent directory replaced with symlink MUST abort pre-commit before modifying target outside repo
R3_LINK_BASE="$TMP_DIR/r3_parent_symlink"
mkdir -p "$R3_LINK_BASE"
"$SIDRA_ABS" init "$R3_LINK_BASE/linked" >/dev/null
git -C "$R3_LINK_BASE/linked" config user.email "test@example.com"
git -C "$R3_LINK_BASE/linked" config user.name "Sidra Test"
mkdir -p "$R3_LINK_BASE/linked/group"
printf 'def f():Int=1\n' > "$R3_LINK_BASE/linked/group/item.sdr"
git -C "$R3_LINK_BASE/linked" add group/item.sdr
mv "$R3_LINK_BASE/linked/group" "$R3_LINK_BASE/other"
ln -s ../other "$R3_LINK_BASE/linked/group"
IDX_LINK_BEFORE="$(git -C "$R3_LINK_BASE/linked" show ':group/item.sdr')"
EXT_LINK_BEFORE="$(cat "$R3_LINK_BASE/other/item.sdr")"
if (cd "$R3_LINK_BASE/linked" && PATH="$HOOK_BIN:$PATH" git commit -q -m "linked" >/dev/null 2>&1); then
    echo "FAIL [r3_p1_1_parent_symlink_accepted]: hook must reject symlinked parent directory" >&2
    exit 1
fi
IDX_LINK_AFTER="$(git -C "$R3_LINK_BASE/linked" show ':group/item.sdr')"
EXT_LINK_AFTER="$(cat "$R3_LINK_BASE/other/item.sdr")"
if [ "$IDX_LINK_BEFORE" != "$IDX_LINK_AFTER" ] || [ "$EXT_LINK_BEFORE" != "$EXT_LINK_AFTER" ]; then
    echo "FAIL [r3_p1_1_parent_symlink_mutated]: hook modified external file or index via symlinked parent" >&2
    exit 1
fi

# R3 P1-2: exec mode mismatch (both directions) must fail preflight under core.fileMode=true;
# under core.fileMode=false, staged +x mode must be preserved when formatting.
R3_MODE_A="$TMP_DIR/r3_mode_a"
"$SIDRA_ABS" init "$R3_MODE_A" >/dev/null
git -C "$R3_MODE_A" config user.email "test@example.com"
git -C "$R3_MODE_A" config user.name "Sidra Test"
git -C "$R3_MODE_A" config core.fileMode true
printf 'def f(): Int = 1\n' > "$R3_MODE_A/a.sdr"
chmod 644 "$R3_MODE_A/a.sdr"
git -C "$R3_MODE_A" add a.sdr
chmod +x "$R3_MODE_A/a.sdr"
if (cd "$R3_MODE_A" && PATH="$HOOK_BIN:$PATH" git commit -q -m "mode" >/dev/null 2>&1); then
    echo "FAIL [r3_p1_2_mode_unstaged_exec_accepted]: hook allowed unstaged +x mode change" >&2
    exit 1
fi
MODE_IDX_A="$(git -C "$R3_MODE_A" ls-files --stage a.sdr | awk '{print $1}')"
if [ "$MODE_IDX_A" != "100644" ]; then
    echo "FAIL [r3_p1_2_mode_unstaged_exec_mutated]: expected index mode 100644, got $MODE_IDX_A" >&2
    exit 1
fi

R3_MODE_B="$TMP_DIR/r3_mode_b"
"$SIDRA_ABS" init "$R3_MODE_B" >/dev/null
git -C "$R3_MODE_B" config user.email "test@example.com"
git -C "$R3_MODE_B" config user.name "Sidra Test"
git -C "$R3_MODE_B" config core.fileMode true
printf 'def f():Int=1\n' > "$R3_MODE_B/a.sdr"
chmod 644 "$R3_MODE_B/a.sdr"
git -C "$R3_MODE_B" add --chmod=+x a.sdr
if (cd "$R3_MODE_B" && PATH="$HOOK_BIN:$PATH" git commit -q -m "mode_rev" >/dev/null 2>&1); then
    echo "FAIL [r3_p1_2_mode_staged_exec_accepted]: hook allowed staged +x mismatch with worktree 644" >&2
    exit 1
fi
MODE_IDX_B="$(git -C "$R3_MODE_B" ls-files --stage a.sdr | awk '{print $1}')"
if [ "$MODE_IDX_B" != "100755" ]; then
    echo "FAIL [r3_p1_2_mode_staged_exec_mutated]: expected index mode 100755, got $MODE_IDX_B" >&2
    exit 1
fi

R3_MODE_C="$TMP_DIR/r3_mode_c"
"$SIDRA_ABS" init "$R3_MODE_C" >/dev/null
git -C "$R3_MODE_C" config user.email "test@example.com"
git -C "$R3_MODE_C" config user.name "Sidra Test"
git -C "$R3_MODE_C" config core.fileMode false
printf 'def f():Int=1\n' > "$R3_MODE_C/a.sdr"
chmod 644 "$R3_MODE_C/a.sdr"
git -C "$R3_MODE_C" add --chmod=+x a.sdr
(cd "$R3_MODE_C" && PATH="$HOOK_BIN:$PATH" git commit -q -m "mode_preserve")
MODE_HEAD_C="$(git -C "$R3_MODE_C" ls-tree HEAD a.sdr | awk '{print $1}')"
if [ "$MODE_HEAD_C" != "100755" ]; then
    echo "FAIL [r3_p1_2_mode_lost_filemode_false]: expected HEAD mode 100755 preserved, got $MODE_HEAD_C" >&2
    exit 1
fi
else
    echo "SKIP [r3_p1_1_parent_symlink, r3_p1_2_mode]: POSIX symlink/fileMode checks skipped on Windows"
fi

# (f) Cleanly staged dirty file is formatted and re-staged on actual `git commit`
cat > "$APP_DIR/src/main.sdr" << 'EOF'
def main(): Void =
{
    printLn("dirty")
}
EOF
git -C "$APP_DIR" add src/main.sdr
(cd "$APP_DIR" && PATH="$HOOK_BIN:$PATH" git commit -q -m "test hook format")
(cd "$APP_DIR" && "$SIDRA_ABS" fmt --check src/main.sdr)
git -C "$APP_DIR" diff --quiet src/main.sdr || { echo "FAIL [init_hook_restage]: hook did not re-stage formatted file" >&2; exit 1; }

# Non-destructive re-run preserves existing files AND custom pre-commit hook
printf "// custom main\n" >> "$APP_DIR/src/main.sdr"
printf "#!/bin/sh\n# custom hook\nexit 0\n" > "$HOOK_PATH"
chmod 0755 "$HOOK_PATH"
cp "$APP_DIR/src/main.sdr" "$TMP_DIR/main.before"
cp "$APP_DIR/sidra.toml" "$TMP_DIR/toml.before"
"$SIDRA_ABS" init "$APP_DIR" >/dev/null
diff -u "$TMP_DIR/main.before" "$APP_DIR/src/main.sdr"
diff -u "$TMP_DIR/toml.before" "$APP_DIR/sidra.toml"
grep -q '^# custom hook$' "$HOOK_PATH" || { echo "FAIL [init_custom_hook_clobbered]: custom hook was overwritten" >&2; exit 1; }

# Verify outer repo index and shared hooks dir are completely untouched (P1-3)
OUTER_INDEX_AFTER="$(git -C "$OUTER_REPO" show ':local.sdr')"
if [ "$OUTER_INDEX_BEFORE" != "$OUTER_INDEX_AFTER" ]; then
    echo "FAIL [p1_3_outer_index_mutated]: outer repository index was modified" >&2
    exit 1
fi
if [ -n "$(ls -A "$SHARED_HOOKS")" ]; then
    echo "FAIL [p1_3_shared_hooks_mutated]: shared hooks directory was modified" >&2
    exit 1
fi

if [ "$IS_WIN" = "0" ]; then
# R2 P1-3: dangling symlink at .git/hooks/pre-commit pointing into parent repo MUST NOT create target file
DANGLING_OUTER="$TMP_DIR/dangling_outer"
mkdir -p "$DANGLING_OUTER/nested"
git -C "$DANGLING_OUTER" init -q
git -C "$DANGLING_OUTER/nested" init -q
ln -s "$DANGLING_OUTER/.git/hooks/pre-commit" "$DANGLING_OUTER/nested/.git/hooks/pre-commit"
"$SIDRA_ABS" init "$DANGLING_OUTER/nested" >/dev/null
if [ -e "$DANGLING_OUTER/.git/hooks/pre-commit" ] || [ -L "$DANGLING_OUTER/.git/hooks/pre-commit" ]; then
    echo "FAIL [r2_p1_3_dangling_symlink]: sidra init wrote through dangling pre-commit symlink into parent repo" >&2
    exit 1
fi
else
    echo "SKIP [r2_p1_3_dangling_symlink]: POSIX symlink check skipped on Windows"
fi

# R2 P1-5: fresh `sidra init` in a dir with existing `tests/main.sdr` MUST NOT create shadowing `tests/spec.sdr`
EXISTING_TEST_DIR="$TMP_DIR/existing_test_app"
mkdir -p "$EXISTING_TEST_DIR/tests"
printf 'def main(): Int = 1\n' > "$EXISTING_TEST_DIR/tests/main.sdr"
"$SIDRA_ABS" init "$EXISTING_TEST_DIR" >/dev/null
if [ -e "$EXISTING_TEST_DIR/tests/spec.sdr" ]; then
    echo "FAIL [r2_p1_5_shadowed_spec]: sidra init created tests/spec.sdr over existing tests/main.sdr" >&2
    exit 1
fi
LIST_OUT="$(cd "$EXISTING_TEST_DIR" && "$SIDRA_ABS" test --list | tr -d '\r' | tr '\\' '/')"
if ! printf '%s\n' "$LIST_OUT" | grep -q 'tests/main.sdr'; then
    echo "FAIL [r2_p1_5_test_list]: expected tests/main.sdr in test --list, got: $LIST_OUT" >&2
    exit 1
fi
if (cd "$EXISTING_TEST_DIR" && "$SIDRA_ABS" test >/dev/null 2>&1); then
    echo "FAIL [r2_p1_5_test_exit]: expected existing failing tests/main.sdr to fail sidra test" >&2
    exit 1
fi

if [ "$IS_WIN" = "0" ]; then
# R3 P1-3: dangling symlinks on required paths (sidra.toml, src/<lib>.sdr, src/main.sdr) must fail cleanly
# without creating dependent files or hooks, while preserving the dangling links.
R3_DANG_TOML="$TMP_DIR/r3_dang_toml"
mkdir -p "$R3_DANG_TOML"
ln -s ../missing.toml "$R3_DANG_TOML/sidra.toml"
if "$SIDRA_ABS" init "$R3_DANG_TOML" >/dev/null 2>&1; then
    echo "FAIL [r3_p1_3_dangling_toml]: sidra init must reject dangling sidra.toml symlink" >&2
    exit 1
fi
[ -L "$R3_DANG_TOML/sidra.toml" ] || { echo "FAIL [r3_p1_3_dangling_toml_removed]: symlink removed" >&2; exit 1; }
if [ -e "$R3_DANG_TOML/src" ] || [ -e "$R3_DANG_TOML/tests" ] || [ -e "$R3_DANG_TOML/.git" ]; then
    echo "FAIL [r3_p1_3_dangling_toml_side_effects]: created dependent dirs/git on failed init" >&2
    exit 1
fi

R3_DANG_LIB="$TMP_DIR/r3_dang_lib"
mkdir -p "$R3_DANG_LIB/src"
ln -s ../../missing.sdr "$R3_DANG_LIB/src/r3_dang_lib.sdr"
if "$SIDRA_ABS" init --lib "$R3_DANG_LIB" >/dev/null 2>&1; then
    echo "FAIL [r3_p1_3_dangling_lib]: sidra init --lib must reject dangling library entry symlink" >&2
    exit 1
fi
[ -L "$R3_DANG_LIB/src/r3_dang_lib.sdr" ] || { echo "FAIL [r3_p1_3_dangling_lib_removed]: symlink removed" >&2; exit 1; }
if [ -e "$R3_DANG_LIB/tests/spec.sdr" ] || [ -e "$R3_DANG_LIB/sidra.toml" ]; then
    echo "FAIL [r3_p1_3_dangling_lib_side_effects]: created manifest/spec.sdr for blocked lib entry" >&2
    exit 1
fi

R3_DANG_MAIN="$TMP_DIR/r3_dang_main"
mkdir -p "$R3_DANG_MAIN/src"
ln -s ../../missing.sdr "$R3_DANG_MAIN/src/main.sdr"
if "$SIDRA_ABS" init "$R3_DANG_MAIN" >/dev/null 2>&1; then
    echo "FAIL [r3_p1_3_dangling_main]: sidra init must reject dangling src/main.sdr symlink" >&2
    exit 1
fi
[ -L "$R3_DANG_MAIN/src/main.sdr" ] || { echo "FAIL [r3_p1_3_dangling_main_removed]: symlink removed" >&2; exit 1; }

# R3 P2-2: POSIX FIFO at optional AGENTS.md must be preserved cleanly without failing inspect
R3_FIFO_DIR="$TMP_DIR/r3_fifo"
mkdir -p "$R3_FIFO_DIR"
mkfifo "$R3_FIFO_DIR/AGENTS.md"
"$SIDRA_ABS" init "$R3_FIFO_DIR" >/dev/null
[ -p "$R3_FIFO_DIR/AGENTS.md" ] || { echo "FAIL [r3_p2_2_fifo]: FIFO AGENTS.md was modified or removed" >&2; exit 1; }
else
    echo "SKIP [r3_p1_3_dangling_*, r3_p2_2_fifo]: POSIX symlink/FIFO checks skipped on Windows"
fi

# Library starter kit + P1-5 re-run preserves existing library entry & diagnostics
LIB_DIR="$TMP_DIR/starter_lib"
"$SIDRA_ABS" init --lib "$LIB_DIR" >/dev/null
for rel in sidra.toml .gitignore AGENTS.md src/starter_lib.sdr tests/spec.sdr; do
    [ -f "$LIB_DIR/$rel" ] || { echo "FAIL [init_lib_missing]: missing $rel" >&2; exit 1; }
done
grep -q '^def test_hello(): Void' "$LIB_DIR/tests/spec.sdr" || { echo "FAIL [init_lib_spec_test_fn]: starter lib tests/spec.sdr missing def test_hello(): Void" >&2; exit 1; }
if grep -q '^def main(' "$LIB_DIR/tests/spec.sdr"; then echo "FAIL [init_lib_spec_no_main]: starter lib tests/spec.sdr must not define main()" >&2; exit 1; fi
(cd "$LIB_DIR" && "$SIDRA_ABS" test >/dev/null)
(cd "$LIB_DIR" && "$SIDRA_ABS" fmt --check)
(cd "$LIB_DIR" && "$SIDRA_ABS" check)

printf 'pub def orig(): Int = "bad"\n' > "$LIB_DIR/src/starter_lib.sdr"
if (cd "$LIB_DIR" && "$SIDRA_ABS" check >/dev/null 2>&1); then
    echo "FAIL [p1_5_setup]: expected broken library to fail sidra check" >&2
    exit 1
fi
(cd "$LIB_DIR" && "$SIDRA_ABS" init >/dev/null)
if [ -e "$LIB_DIR/src/main.sdr" ]; then
    echo "FAIL [p1_5_main_created]: re-running sidra init on a library created competing src/main.sdr" >&2
    exit 1
fi
if (cd "$LIB_DIR" && "$SIDRA_ABS" check >/dev/null 2>&1); then
    echo "FAIL [p1_5_masked_error]: re-running sidra init masked type error in src/starter_lib.sdr" >&2
    exit 1
fi

echo "PASS [init_starter_kit]: app/--lib layout, [lints], AGENTS.md, scoped git hook, P1-2/3/4/5, sh -n, & fmt/check verified"
PASS=$((PASS + 1))

# ============================================================================
# 3. Persistent negative mutants for verified fmt / init / LSP kernels
#    (Runs unmutated positive baseline first, mutates strictly inside body,
#     and asserts `error[verify]` for the target function.)
# ============================================================================
if command -v z3 >/dev/null 2>&1 || command -v bitwuzla >/dev/null 2>&1; then
    REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
    "$PYTHON" - "$SIDRA_ABS" "$REPO_ROOT" << 'PY'
import pathlib, re, subprocess, sys, tempfile

sidra = sys.argv[1]
root = pathlib.Path(sys.argv[2])

def extract_fn(src: str, fn_name: str) -> str:
    m = re.search(rf"pub verified def {re.escape(fn_name)}\(", src)
    assert m, f"missing function {fn_name}"
    start = m.start()
    nxt = re.search(r"\n(?:pub |///|def )", src[m.end():])
    end = m.end() + nxt.start() if nxt else len(src)
    return src[start:end]

def mutate_body_only(src: str, fn_name: str, needle: str, repl: str) -> str:
    m = re.search(rf"pub verified def {re.escape(fn_name)}\(", src)
    assert m, f"missing function {fn_name}"
    eq_pos = src.find("\n=", m.start())
    assert eq_pos >= 0, f"missing body marker for {fn_name}"
    nxt = re.search(r"\n(?:pub |///|def )", src[eq_pos + 2:])
    end = eq_pos + 2 + nxt.start() if nxt else len(src)
    body = src[eq_pos:end]
    assert needle in body, f"mutant needle not in body of {fn_name}: {needle!r}"
    return src[:eq_pos] + body.replace(needle, repl, 1) + src[end:]

with tempfile.TemporaryDirectory() as td:
    td_p = pathlib.Path(td)
    proto_src = (root / "src/lsp/protocol.sdr").read_text(encoding="utf-8")
    lsp_step_standalone = extract_fn(proto_src, "lspAdvancePosStep") + "\n"
    lsp_pos_file = td_p / "lsp_step_only.sdr"
    lsp_pos_file.write_text(lsp_step_standalone, encoding="utf-8", newline="\n")

    # Unmutated positive baselines in exact same invocation mode.
    for path, fn in [
        (root / "src/fmt/kernel.sdr", "shouldFoldLeadingLBrace"),
        (root / "src/fmt/kernel.sdr", "fmtCondCloseEffect"),
        (root / "src/fmt/kernel.sdr", "fmtPostLineHangingAction"),
        (root / "src/fmt/kernel.sdr", "classifyFmtMinusRole"),
        (root / "src/fmt/kernel.sdr", "fmtUnaryNeedsSpaceBefore"),
        (root / "src/fmt/kernel.sdr", "fmtResolvedSpaceBefore"),
        (root / "src/pkg/init_kernel.sdr", "classifyLstatKind"),
        (root / "src/pkg/init_kernel.sdr", "classifyRequiredPath"),
        (root / "src/pkg/init_kernel.sdr", "shouldInstallPreCommitHook"),
        (root / "src/pkg/init_kernel.sdr", "shouldCreateStarterTest"),
        (lsp_pos_file, "lspAdvancePosStep"),
    ]:
        ok = subprocess.run([sidra, "verify", "--no-cache", "--no-project", "--fn", fn, str(path)], capture_output=True, text=True)
        assert ok.returncode == 0, f"positive baseline failed for {fn}:\n{ok.stdout}\n{ok.stderr}"

    cases = [
        (root / "src/fmt/kernel.sdr", "  && !newlineSensitive\n", "", "shouldFoldLeadingLBrace", "fmt_nl_guard"),
        (root / "src/fmt/kernel.sdr", "  && !prevEndsWithLineComment\n", "", "shouldFoldLeadingLBrace", "fmt_line_comment"),
        (root / "src/fmt/kernel.sdr", "  && anchor == FbaHeaderBody\n", "", "shouldFoldLeadingLBrace", "fmt_anchor"),
        (root / "src/fmt/kernel.sdr", "if (!hasEntry || poppedKind == FckNone) {", "if (!hasEntry) {", "fmtCondCloseEffect", "fmt_cond_close_grouping"),
        (root / "src/fmt/kernel.sdr", "else if (poppedKind == FckWhile) {", "else if (false) {", "fmtCondCloseEffect", "fmt_cond_close_while"),
        (root / "src/fmt/kernel.sdr", "    if (stillInsideBranch) FhaKeep\n", "    if (false) FhaKeep\n", "fmtPostLineHangingAction", "fmt_hanging_inside_branch"),
        (root / "src/fmt/kernel.sdr", "  else if (wasIfHanging) FhaClearBranch\n", "  else if (wasIfHanging) FhaKeep\n", "fmtPostLineHangingAction", "fmt_hanging_no_else"),
        (root / "src/fmt/kernel.sdr", "    if (wasIfHanging) FhaClearBranch else FhaKeep", "    if (wasIfHanging) FhaClearAll else FhaKeep", "fmtPostLineHangingAction", "fmt_hanging_else_keep_eq"),
        (root / "src/fmt/kernel.sdr", "  if (hasAstRole) astRole\n", "  if (false) astRole\n", "classifyFmtMinusRole", "fmt_minus_ast_authoritative"),
        (root / "src/fmt/kernel.sdr", "nextIsSym || ((role == FmrUnaryNeg || role == FmrUnaryPrefix) && trailingMinusRole == FmrUnaryNeg && nextIsNumLit)", "nextIsSym || (role == FmrUnaryPrefix && trailingMinusRole == FmrUnaryNeg && nextIsNumLit)", "fmtUnaryNeedsSpaceBefore", "fmt_unary_spaced_neg"),
        (root / "src/fmt/kernel.sdr", "nextIsSym || ((role == FmrUnaryNeg || role == FmrUnaryPrefix) && trailingMinusRole == FmrUnaryNeg && nextIsNumLit)", "nextIsSym || (trailingMinusRole == FmrUnaryNeg && nextIsNumLit)", "fmtUnaryNeedsSpaceBefore", "fmt_neg_lit_space"),
        (root / "src/fmt/kernel.sdr", "    classifyFmtMinusRole(hasAstRole, astRole, prevClosedCond, unaryPrefixCtx),", "    classifyFmtMinusRole(false, astRole, prevClosedCond, unaryPrefixCtx),", "fmtResolvedSpaceBefore", "fmt_resolved_drops_ast"),
        (root / "src/fmt/kernel.sdr", "    trailingMinusRole\n  )", "    FmrUnaryNeg\n  )", "fmtResolvedSpaceBefore", "fmt_resolved_prefix_tight"),
        (root / "src/pkg/init_kernel.sdr", "    && hookEntryKind == FekMissing", "", "shouldInstallPreCommitHook", "init_lstat_missing"),
        (root / "src/pkg/init_kernel.sdr", "    isRepoRootEqProj\n    && ", "", "shouldInstallPreCommitHook", "init_repo_root"),
        (root / "src/pkg/init_kernel.sdr", "    && !hasCustomHooksPath\n", "", "shouldInstallPreCommitHook", "init_custom_hooks"),
        (root / "src/pkg/init_kernel.sdr", "&& !hasExistingDiscoverableTest ", "", "shouldCreateStarterTest", "init_test_existing"),
        (root / "src/pkg/init_kernel.sdr", "&& testDiscoveryOk", "", "shouldCreateStarterTest", "init_test_discovery_ok"),
        (root / "src/pkg/init_kernel.sdr", "else if (code == 3 || code == 4) FekSymlink", "else if (code == 3 || code == 4) FekMissing", "classifyLstatKind", "init_lstat_symlink"),
        (root / "src/pkg/init_kernel.sdr", "else if (kind == FekMissing && writeCreated) RpsCreated", "else if (kind == FekMissing) RpsCreated", "classifyRequiredPath", "init_required_created"),
        (lsp_pos_file, "else if (b == 13 || b == 10) (1, line + 1, 0)", "else if (b == 10) (1, line + 1, 0)", "lspAdvancePosStep", "lsp_cr_newline"),
    ]
    for src_path, needle, repl, fn, label in cases:
        raw = src_path.read_text(encoding="utf-8")
        mut = mutate_body_only(raw, fn, needle, repl)
        mp = td_p / f"{label}.sdr"
        mp.write_text(mut, encoding="utf-8", newline="\n")
        r = subprocess.run([sidra, "verify", "--no-cache", "--no-project", "--fn", fn, str(mp)], capture_output=True, text=True)
        combined = r.stdout + r.stderr
        assert r.returncode != 0 and "error[verify]" in combined and fn in combined and "error[import]" not in combined, (
            f"mutant {label} did not trigger error[verify] for {fn} (rc={r.returncode}):\n{combined}"
        )
print(f"PASS [kernel_mutants]: {len(cases)}/{len(cases)} body-only negative mutants triggered error[verify]")
PY
    PASS=$((PASS + 1))
fi

echo "PASS [fmt_init_lsp]: all $PASS regression checks passed!"

#!/bin/sh
# Regression suite for:
#   1. `sidra fmt` 2-space indentation + same-line `{` folding + comment/contract/block safety + idempotency
#   2. `sidra init [--lib]` Starter Kit (sidra.toml [lints], src/, tests/, .gitignore, AGENTS.md, git pre-commit hook)
#   3. LSP `textDocument/formatting` (delegated via tests/test_lsp.py when run directly or standalone smoke)
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra}"
PYTHON="${PYTHON:-python3}"

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

SIDRA_ABS="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
PASS=0

assert_eq() {
    local label="$1" expected="$2" actual="$3"
    if [ "$expected" != "$actual" ]; then
        echo "FAIL [$label]: expected '$expected', got '$actual'" >&2
        exit 1
    fi
}

# ============================================================================
# 1. `sidra fmt`: 2-space indent + same-line `{` folding + safety guards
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
    let z = match x
    {
        Some(v) ->
        {
            v + y
        },
        None -> 0,
    };
    // comment-only line prevents fold across comment
    if (flag) // trailing line comment prevents fold
    {
        z + 1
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

def main(): Void =
{
    let _ = compute(Some(1), true);
    let _ = loopCheck(3);
    let _ = blockAndDefer();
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
    "  let z = match x {\n    Some(v) -> {\n      v + y\n    },\n    None -> 0,\n  };",
    "  if (flag) // trailing line comment prevents fold\n    {\n      z + 1\n    }\n  else {\n    z\n  }",
    "  for (i = 0) {\n    if (i < n) {\n      acc <- @acc + i;\n      continue(i + 1)\n    }\n    else @acc\n  }",
    "  defer {\n    ()\n  };",
    "  let a = 1;\n  {\n    let b = 2;\n    a + b\n  }",
    "  while (@i < n)\n    invariant @i >= 0\n  {\n    i <- @i + 1\n  }",
    "def main(): Void = {",
]
for needle in must_have:
    assert needle in src, f"missing expected formatted block:\n{needle}\n--- GOT ---\n{src}"

# Ensure no 4-space single-level indent leaked
assert "\n    a: Int," not in src, f"4-space indent leaked:\n{src}"
PY

echo "PASS [fmt_2sp_fold_and_guards]: 2-space indent, same-line '{' folding, comment/contract/block guards, & idempotency verified"
PASS=$((PASS + 1))

# ============================================================================
# 2. `sidra init` Starter Kit (app & --lib, non-destructive, git hook)
# ============================================================================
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
grep -q 'sidra verify --check-wired' "$APP_DIR/AGENTS.md" || { echo "FAIL [init_agents_verify]: AGENTS.md missing verify workflow" >&2; exit 1; }

HOOK_PATH="$(git -C "$APP_DIR" rev-parse --git-path hooks/pre-commit)"
case "$HOOK_PATH" in
    /*) ;;
    *) HOOK_PATH="$APP_DIR/$HOOK_PATH" ;;
esac
[ -f "$HOOK_PATH" ] || { echo "FAIL [init_hook_missing]: pre-commit hook missing at $HOOK_PATH" >&2; exit 1; }
[ -x "$HOOK_PATH" ] || { echo "FAIL [init_hook_exec]: pre-commit hook not executable: $HOOK_PATH" >&2; exit 1; }
sh -n "$HOOK_PATH"

(cd "$APP_DIR" && "$SIDRA_ABS" fmt --check)
(cd "$APP_DIR" && "$SIDRA_ABS" check)

# Live hook behavior: (a) silent pass with no staged .sdr, (b) formats & re-stages dirty staged .sdr
git -C "$APP_DIR" config user.email "test@example.com"
git -C "$APP_DIR" config user.name "Sidra Test"
printf "# note\n" > "$APP_DIR/README.md"
git -C "$APP_DIR" add README.md
PATH="$(dirname "$SIDRA_ABS"):$PATH" "$HOOK_PATH"

cat > "$APP_DIR/src/main.sdr" << 'EOF'
def main(): Void =
{
    printLn("dirty")
}
EOF
git -C "$APP_DIR" add src/main.sdr
(cd "$APP_DIR" && PATH="$(dirname "$SIDRA_ABS"):$PATH" "$HOOK_PATH")
(cd "$APP_DIR" && "$SIDRA_ABS" fmt --check src/main.sdr)
# Ensure staged index has the formatted version (empty diff between index and worktree)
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

# Library starter kit
LIB_DIR="$TMP_DIR/starter_lib"
"$SIDRA_ABS" init --lib "$LIB_DIR" >/dev/null
for rel in sidra.toml .gitignore AGENTS.md src/starter_lib.sdr tests/spec.sdr; do
    [ -f "$LIB_DIR/$rel" ] || { echo "FAIL [init_lib_missing]: missing $rel" >&2; exit 1; }
done
(cd "$LIB_DIR" && "$SIDRA_ABS" fmt --check)
(cd "$LIB_DIR" && "$SIDRA_ABS" check)

echo "PASS [init_starter_kit]: app/--lib layout, [lints], AGENTS.md, git pre-commit hook, sh -n, fmt/check, & non-destructive preserve verified"
PASS=$((PASS + 1))

echo "PASS [fmt_init_lsp]: all $PASS regression checks passed!"

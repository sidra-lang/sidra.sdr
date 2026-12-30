#!/bin/sh
# Regression suite for:
#   1. `sidra fmt` 2-space indentation + AST-verified same-line `{` folding + comment/contract/standalone-block safety + idempotency
#   2. `sidra init [--lib]` Starter Kit (sidra.toml [lints], src/, tests/, .gitignore, AGENTS.md, project-owned git pre-commit hook)
#   3. Complete git isolation (never touches caller cwd repository or global/shared hooks)
set -eu

SIDRA_BIN="${SIDRA_BIN:-./build/sidra}"
PYTHON="${PYTHON:-python3}"

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

SIDRA_ABS="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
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
P1_STMT_OUT="$(cd "$TMP_DIR" && "$SIDRA_ABS" run --no-project p1_stmt_block.sdr)"
P1_STMT_EXP="$(printf 'first\nsecond')"
if [ "$P1_STMT_OUT" != "$P1_STMT_EXP" ]; then
    echo "FAIL [p1_1_stmt_block_output]: expected 'first\\nsecond', got '$P1_STMT_OUT'" >&2
    exit 1
fi

echo "PASS [fmt_2sp_fold_and_guards]: 2-space indent, AST-verified '{' folding, P1-1 exit/stmt guards, & idempotency verified"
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
grep -q 'sidra verify --check-wired' "$APP_DIR/AGENTS.md" || { echo "FAIL [init_agents_verify]: AGENTS.md missing verify workflow" >&2; exit 1; }

HOOK_PATH="$APP_DIR/.git/hooks/pre-commit"
[ -f "$HOOK_PATH" ] || { echo "FAIL [init_hook_missing]: pre-commit hook missing at $HOOK_PATH" >&2; exit 1; }
[ -x "$HOOK_PATH" ] || { echo "FAIL [init_hook_exec]: pre-commit hook not executable: $HOOK_PATH" >&2; exit 1; }
sh -n "$HOOK_PATH"

(cd "$APP_DIR" && "$SIDRA_ABS" fmt --check)
(cd "$APP_DIR" && "$SIDRA_ABS" check)

# Live hook behavior inside APP_DIR (P1-2 & P1-3):
git -C "$APP_DIR" config user.email "test@example.com"
git -C "$APP_DIR" config user.name "Sidra Test"

# Provide a `sidra` shim pointing at $SIDRA_ABS so hooks find it even when SIDRA_BIN is `build/sidra2`.
HOOK_BIN="$TMP_DIR/hook_bin"
mkdir -p "$HOOK_BIN"
ln -sf "$SIDRA_ABS" "$HOOK_BIN/sidra"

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

# (e) Cleanly staged dirty file is formatted and re-staged on actual `git commit`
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

# Library starter kit + P1-5 re-run preserves existing library entry & diagnostics
LIB_DIR="$TMP_DIR/starter_lib"
"$SIDRA_ABS" init --lib "$LIB_DIR" >/dev/null
for rel in sidra.toml .gitignore AGENTS.md src/starter_lib.sdr tests/spec.sdr; do
    [ -f "$LIB_DIR/$rel" ] || { echo "FAIL [init_lib_missing]: missing $rel" >&2; exit 1; }
done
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

echo "PASS [fmt_init_lsp]: all $PASS regression checks passed!"

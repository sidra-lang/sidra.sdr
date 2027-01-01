---
name: sidra
description: Write, check, verify, test, format, and build Sidra (.sdr) projects using the self-hosting Sidra compiler toolchain (sidra guide, doc, check, verify, test, compiletest, fmt, lsp, init, build, run, eval, repl). Use when working in a Sidra repository or writing .sdr code.
---

# Sidra Language & Toolchain Workflow

Sidra (`.sdr`) is a statically typed, Hindley-Milner functional-systems language with open Concepts/Instances, ADTs, exhaustive pattern matching, Perceus RC (`local` regions, zero STW pauses), `Send`-checked concurrency, direct-style algebraic effects (L1/L2/L3), `f"..."` string interpolation, and a decentralized Git/MVS package manager (`sidra.toml` + `sidra.lock`).

## 1. Sidra Taste (Bad vs Good — Read Before Writing Code)

Write idiomatic ML-flavored systems Sidra instead of porting C/Go/Java boilerplate:

1. **Zero-overhead `std.eff.{Emit, Fresh, Ask}` over hand-threaded mutable `Ctx`**:
   ```sidra
   // ❌ Bad: threading a mutable god context through every helper
   def lower(ctx: Ctx, e: Expr): Int = {
     let id = @ctx.nextId; ctx.nextId <- id + 1;
     vecPush(ctx.out, Add(id, ctx.bias)); id
   }

   // ✅ Good: L1 algebraic effects (compiled with zero handler allocation)
   use std.eff.{Emit, Fresh, Ask, collectVec, withFresh, runAsk}
   def lower(e: Expr): Int / {Emit Inst, Fresh, Ask Int} = {
     let id = Fresh.fresh();
     Emit.emit(Add(id, Ask.ask()));
     id
   }
   let insts = collectVec(() -> withFresh(0, () -> runAsk(bias, () -> { let _ = lower(e); () })));
   ```
2. **Closed ADT + exhaustive `match` over magic `Int` tags or `_` catch-alls**:
   ```sidra
   // ❌ Bad: magic integer opcodes + silent catch-all
   def evalOp(op: Int, x: Int): Int = if (op == 1) x + 1 else if (op == 2) -x else 0

   // ✅ Good: closed sum type + compiler-checked exhaustiveness
   data Op { Inc, Neg }
   def evalOp(op: Op, x: Int): Int = match op { Inc -> x + 1, Neg -> -x }
   ```
3. **Clean module-scoped nouns over redundant prefix stutter (and never `Mk*`)**:
   ```sidra
   // ❌ Bad: repeating the module name inside `roast/ir.sdr`
   pub data RoastInst { MkRoastAdd(Int, Int), MkRoastRet(Int) }

   // ✅ Good: module path already namespaces `ir.Inst`
   pub data Inst { Add(Int, Int), Ret(Int) }
   ```
4. **`for` state loops / combinators over `while` + `Cell` counters**:
   ```sidra
   // ❌ Bad: imperative `while` + `Cell` index/accumulator
   let i = cell 0; let sum = cell 0;
   while (@i < n) { sum <- @sum + @i; i <- @i + 1 }; @sum

   // ✅ Good: pure state loop or `for x in ...` / pipeline combinators
   for (i = 0, sum = 0) { if (i < n) continue(i + 1, sum + i) else sum }
   ```

## 2. Core Entrypoints (Run These First)

Because Sidra is not in most LLM pretraining corpora, always inspect the live toolchain docs before writing code:

1. **Language quick reference**: `sidra guide` (embedded in the compiler binary and guaranteed to match the installed version).
2. **API lookup (zero guessing)**:
   - `sidra doc` — list all `std.*` / `sys.*` modules plus current project modules and dependencies
   - `sidra doc <module|file.sdr>` — print public types, concepts, instances, and function signatures with `///` doc comments (add `--all` for private items, `--json` for structured output, `--html` for a static site)
3. **Fast typecheck & lint** (no LLVM/clang link):
   - `sidra check [file.sdr] [--json] [--lint] [--deny-lint]` — checks lexing, parsing, imports, types, pattern exhaustiveness, `Send`, and contract purity; emits compact 1D diagnostics and lints (`warning[deprecated]`, `warning[style]`, `warning[unused-result]`, `warning[effect-accidental-l3]`). Pass `--lint` for advisory `hint[taste]` diagnostics (with structured `"lints"` in `--json`, exit code unchanged) flagging `mutable-ctx-bag`, `magic-int-dispatch`, `module-prefix-stutter`, and `while-loop`, or `--deny-lint` to fail CI on taste regressions. Resolve all warnings on new or modified code.
4. **Formatting, IDE & scaffolding**:
   - `sidra fmt [--check|--write|--stdout] [paths...]` — canonical 2-space indentation with same-line opening braces (`code {`).
   - `sidra lsp` — built-in JSON-RPC 2.0 Language Server over stdio (diagnostics, hover with effect-tier cards, go-to-def, references, rename, inlay hints, code actions, formatting, completion).
   - `sidra init [--lib] [dir]` — scaffolds a Starter Kit (`sidra.toml`, `src/`, `tests/spec.sdr`, `.gitignore`, `AGENTS.md`, and a staged-only `.git/hooks/pre-commit` formatter hook).

## 3. Proof-Driven Development (PDD) with `sidra verify`

Sidra ships a built-in SMT contract & safety verifier (`sidra verify`, backed by Z3 / Bitwuzla / CVC5) with cross-process content-addressed proof caching (`sidra-verify-v2`).

**Standard PDD workflow:**
1. **Spec-First**: Before writing effectful host glue or IR emitters, extract decidable rules into pure `verified def` kernels with independent `requires` / `ensures` / `invariant` / `decreases` / `modifies` specifications (never mirror the implementation body in `ensures`).
2. **Single source of truth (zero orphan kernels)**: Wire every proven `verified def` directly into production hot paths and enforce reachability with `sidra verify --check-wired .`. Do not duplicate the same decision logic in outer `if/else` glue.
3. **No detached paper protocol models**: `--protocol` files must directly `use` and inductively prove the actual `verified def` transition kernels invoked in production. Do not write standalone toy `*_protocol.sdr` models disconnected from production code.
4. **Focus on invariant-bearing pure cores**: Do not force vacuous contracts onto thin IO/FFI/formatting wrappers.

**High-value target categories:** layout/alignment/index offsets, arithmetic/bitwise/overflow bounds, type/ABI/effect decision matrices, state machines/resource pairing/cache invalidation, and recursive ADT traversals or fast-vs-spec equivalence.

**Common `sidra verify` flags:**
- `sidra verify --check-wired .` — verify all `verified def` kernels in scope and reject unwired/orphan kernels (0-CFA static reachability from production roots).
- `sidra verify --batch <files...|manifest.jsonl|-> [--json]` — single-process batch verifier reusing decoded stdlib `.sdri`, parsed-module cache, `CoreProgram` cache, and persistent solver sessions.
- `sidra verify --protocol --induction [--steps N] [--no-vacuity]` — unbounded K-induction over state machines (`protocolInit`, `protocolInvariant`, `protocolStep_<op>`) with action reachability vacuity checks.
- `sidra verify --bound-adt D` — bounded-depth (`1..8`) symbolic search over recursive ADTs (reports `proved_bounded`, never conflated with unbounded `proved`).
- `sidra verify --equiv fastFn=specFn` — relational equivalence proof over shared symbolic inputs and isolated heap clones.
- `sidra verify --float-model ieee|real` — exact IEEE-754 floating-point (default) or exact mathematical `Real` arithmetic for geometry/clipping/easing proofs.
- Useful modifiers: `--fn <name>`, `--all`, `--no-cache`, `--json`, `--freestanding`, `--solver z3|cvc5|bitwuzla|<path>`, `--timeout <ms>`.

## 4. Pure-Sidra Testing Conventions

Use Sidra's built-in test runners instead of wrapping ordinary tests in ad-hoc `.sh` scripts:

- **`sidra test`** — unit, semantic, and stdlib regression tests written in `.sdr`:
  - Auto-discovers `tests/spec.sdr` (taking precedence over sibling `tests/*.sdr` files unless listed in `tests = [...]` in `sidra.toml`), `tests/main.sdr`, else `tests/*.sdr`, and supports direct `.sdr` file paths.
  - Inside a test file **without `def main()`**, zero-argument `def test_*(): Void` functions are discovered and executed automatically (if a file defines `def main()`, `sidra test` runs only `main()` and skips `test_*` auto-discovery).
  - Pre-warms shared `.sdrbuild`/CGU caches and runs isolated test processes in parallel (`-j N`, `--filter <pat[,pat...]>`, `--timeout <sec>`, `--list`, `--no-run`, `--watch`).
  - `sidra test --doc [--timeout <ms>]` runs fenced `///` doctests (`no_run`, `compile_fail`, `ignore`, `should_panic`, `// expect:`).
- **`sidra compiletest`** — declarative compiler test runner for `tests/cases/**/*.sdr` (supports `check`, `check-fail`, `run`, `build-fail`, `ir`, `verify-*`, with in-process multi-threaded `.sdri` reuse for `check`/`check-fail`).
- **`sidra verify --batch`** — batch contract and negative-mutation regression verification with persistent solver sessions.
- Reserve `.sh` scripts strictly for multi-process orchestration, sanitizer/signal/env matrices, or cross-toolchain glue that `sidra test` / `sidra compiletest` / `verify --batch` cannot express.

## 5. Build, Run & Multi-Target Compilation

- `sidra run [file.sdr | -] [args...]` — build and run a project or standalone script (supports shebang `#!/usr/bin/env -S sidra run`, top-level statements, `--watch`, `--dev`/`--release`, `--no-project`).
- `sidra eval [--native] '<code>' | '-' [args...]` — fast inline/stdin evaluation via the Core IR interpreter (auto-prints final non-`Void` expression; `--native` forces LLVM).
- `sidra repl` — interactive stateful Core IR REPL (`:type`, `:info`, `:doc`, `:load`, `:reload`, `:env`, `:reset`, `:help`, `:quit`).
- `sidra build [file.sdr] [options]`:
  - **Native binaries (`--target native`)**: `--backend=llvm` (default, `-O0`..`-O3`/`-Os`/`-Oz`, `-g`, ThinLTO, `--cpu=native|v3|v2|portable`) or `--backend=native` (pure-Sidra native codegen: macOS arm64 Mach-O, Linux arm64/x86_64 ELF64, Windows x86_64 PE/COFF; rejected with non-`native` targets).
  - **Apple static archives (LLVM)**: `--target ios`, `--target ios-sim` (emit `.a` static archives by default).
  - **Apple app bundles (LLVM)**: `--target macos-app`, `--target ios-app`, `--target ios-sim-app`.
  - **Direct Core emitters (non-LLVM)**: `--target wasm-gc` (native Wasm GC + `.mjs` + `.d.ts`) and `--target js` (zero-dependency ES Module `.mjs` + `.d.ts`).
  - **Inspection**: `-e`/`--emit-llvm`, `--emit-bc`, `-c`, `--report-effects[=text|json]`, `--strip`, `--no-cache`.

## 6. Idiomatic Sidra Cheat Sheet

- **Bindings & functions**: `def add(a: Int, b: Int): Int = a + b` (`if (cond) a else b` always parenthesizes `cond`; `{ a; b }` returns `b`, while a trailing `;` yields `Void`).
- **Local mutable state**: `let c = cell 0; c <- @c + 1` (prefix `@` reads, `<-` writes; prefer immutable state loops when possible).
- **State loops & traversal**:
  - Local accumulators: `for (i = 0, acc = seed) { if (i < n) continue(i + 1, acc + i) else acc }` (tail `continue(...)` passes every next state value; ordinary branches return the loop result).
  - Collection traversal: `for x in xs { ... }` or `for (k, v) in pairs { ... }` (via `Iterable` / `Cursor`). Avoid `while` in new code.
- **Direct-style algebraic effects (`std.eff`)**:
  - Standard L1 zero-overhead effects: `std.eff.{Emit, Fresh, Ask, State, Clock}` with 1-line handlers `collectVec`, `collectVecWith`, `collectList`, `forEachEmit`, `withFresh`, `runFresh`, `runAsk`, `localAsk`, `runState`, `evalState`, `execState` (plus L2 `Fail`/`Missing` and L3 `Yield`).
  - Custom effects: `effect Log { def log(msg: String): Void }`, call directly via `Log.log("ready")` (rows follow `/`: `def f(): Int / Log`), handle inline with `match expr { v -> v, effect Log.log(msg) -> { printLn(msg); resume(()) } }` (L1 tail-resumptive handlers compile with zero handler allocation; explicit `, k` binds `Resume a r e` for `resumeWith(k, v)`).
- **Dot-syntax UFCS**: `xs.map(f).filter(p).len()`, `"hi".printLn()`, `42.toStr()` (resolves functions and concept methods in lexical scope; always include `()`).
- **String interpolation**: `f"count={n}"` requires `std.fmt.Display` (natural text; `String` unquoted). Use explicit `toStr(x)` for `ToStr`, and reserve `std.show.show(x)` for debug output.
- **Pattern matching & ADTs**: Use `->` (not `=>`), exhaustively cover every variant, use trailing deriving (`data User { name: String } : Eq`), and do not add `Mk` prefixes to ADT constructors.
- **Explicit imports**: Always declare `use mod.sub` or `use mod.sub.sym` (no `open`, no `mod.sdr` boilerplate).
- **Nullable pointers**: `Ptr` is strictly non-null; represent nullable C pointers as `Option Ptr` (`None` = `NULL`).
- **Scope cleanup & early return**: Use `?` on `Result`/`Option`, lexical `boundary done { ... exit done val ... }`, and block-scoped `defer expr` (runs LIFO on normal exit, `?`, `break`, and `continue`).
- **Formatting**: 2-space indent, same-line `{`, `pub opaque data` for invariant-bearing or mutable-field types.

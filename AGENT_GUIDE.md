# Sidra Language — Agent Quick Reference (`sidra guide`)

Sidra (`.sdr`) is a statically typed, Hindley-Milner functional-imperative language with open Concepts/Instances, algebraic data types, exhaustive pattern matching, GC + `$Scoped` regions, `Send`-checked concurrency, and a decentralized Git/MVS package manager (`sidra.toml`), compiling to LLVM 20 IR (`native` on Linux, macOS, and Windows `x86_64-pc-windows-msvc`, `ios`, `ios-sim`, `macos-app`, `ios-app`, `ios-sim-app`), native WebAssembly GC (`wasm-gc`, zero linear-memory GC runtime + companion `.mjs`/`.d.ts`), and zero-dependency ES Module JavaScript + TypeScript `.d.ts` (`js`).

## 1. Agent Workflow (Use These First!)

1. **Read this guide**: `sidra guide`
2. **Inspect APIs before calling them (zero hallucination)**:
   - `sidra doc` — list all built-in `std.*` / `sys.*` modules + current project modules/deps
   - `sidra doc std.str` — print public types, concepts, instances, and function signatures of `std.str`
   - `sidra doc path/to/file.sdr [--all]` — inspect any local file or dependency module
   - `sidra doc --html [--out <dir>] [--json] [--stdlib|--no-stdlib] [module|file.sdr]` — generate a static HTML + CSS + JS documentation site (default `build/doc`, with live search index, sidebar navigation, cross-module type links, and line-numbered source viewer); `sidra doc --json [module|file.sdr]` prints structured JSON metadata to stdout
3. **Fast typecheck, lint & static verification loop (no LLVM/clang link)**:
   - `sidra check` — check & lint current `sidra.toml` project (when run in a library package without a single entry file, automatically discovers and checks all `src/**/*.sdr` modules). Also acts as the built-in linter emitting `warning[deprecated]`, `warning[style]` (e.g. `Mk*` ADT constructors), and `warning[unused-result]` — always inspect and resolve lint/deprecation warnings on new or modified code.
   - `sidra check [file.sdr] [--json]` — check & lint a project or single file, collecting multiple independent top-level syntax and per-function type errors in one pass (with `--json` emitting `{"ok": true, "file": "...", "errors": [], "warnings": [...]}` on success, and `{"ok": false, "file": "...", "error": "<first>", "errors": ["<err1>", ...], "warnings": [...]}` on failure)
   - `sidra verify [file.sdr|std.<mod>|sys.<mod>] [--all] [--fn <name> ...] [--json] [--solver z3] [--timeout 5000] [--no-implicit]` — SMT-based static contract & safety verifier (proves `requires`/`ensures`/`invariant`/`decreases`/`assert`, division-by-zero freedom, and array/string bounds with concrete counterexamples; if any function in scope is marked `[pub] verified def`, verifies only `verified def` functions by default unless `--all` or repeatable `--fn <name>` is passed; when run in a library package without a single entry file, automatically discovers and verifies all `src/**/*.sdr` modules)
4. **Run, script, test, build**:
   - `sidra run [--watch | -w] [--dev | --release] [--no-cache] [--no-project] [file.sdr | -] [args...]` — build & run project, or run a standalone/stdin (`-`) `.sdr` script (defaults to `-O0` for scripts; auto-attaches enclosing `sidra.toml` project & deps unless `--no-project`; bounded content-hashed cache in `$XDG_CACHE_HOME/sidra/scripts/` (default `~/.cache/sidra/scripts/`) with automatic LRU eviction via `SIDRA_SCRIPT_CACHE_MAX` and byte cap; tracks local imports automatically; `--` before args is optional; `--watch` clears the screen and re-runs incrementally when `.sdr` or `sidra.toml` changes)
   - `sidra eval [--native] [--dev | --release] [--no-cache] [--no-project] '<code>' | '-' [args...]` — evaluate an inline or stdin (`-`) Sidra snippet via the built-in Core IR interpreter (millisecond startup, auto-prints non-`Void` final expression values in interpreter mode, auto-attaches enclosing `sidra.toml` project & deps, and statically falls back to native LLVM without auto-print when reachable code calls unsupported C FFI externs/intrinsics; pass `--native` to force LLVM compilation)
   - `sidra repl [--no-project] [--pkg ...] [--dep ...]` (or bare `sidra` with no arguments) — start the interactive stateful Sidra REPL powered by the Core IR interpreter (persists `use`, `def`/`data`/`type`/`concept`/`instance`, and live `let` values including `Cell`/`MutArray` across prompts; OCaml-style type-directed value printing without requiring `Show`; implicit `it`, multiline input, and `:type`/`:info`/`:doc`/`:load`/`:reload`/`:env`/`:reset`/`:help`/`:quit`)
   - **Script mode**: standalone entry files support Unix shebang (`#!/usr/bin/env -S sidra run`), top-level statements (`let` / expressions) without needing an explicit `def main()`, and top-level `?` error propagation (synthesizes a `Result`/`Option`-returning `main` that reports `Err`/`None` to stderr and exits non-zero; explicit `def main(): Int | Result _ _ | Option _` also sets the process exit code)
   - `sidra cache [status | gc [--dry-run|--max-age <dur>|--keep-gens <n>|--max-gb <n>|--max-mb <n>|--keep-legacy|--all] | clean [--scripts|--cgu|--native|--proj|--packages|--all]]` — inspect, garbage-collect, or clean Sidra's disposable cache. Cache root resolution follows standard XDG conventions: `SIDRA_CACHE_DIR` (explicit build-cache override) > `$XDG_CACHE_HOME/sidra` (when absolute) > `$SIDRA_HOME/cache` (when `SIDRA_HOME` is explicitly set) > `$HOME/.cache/sidra` (default XDG fallback); downloaded Git packages remain in `$SIDRA_HOME/cache/p/`. Build caches use a **three-tier sharded governance layout** (`build/gen/g_<16hex>/{cgu,proj/{deps,sdrbuild,sdri,sdrmeta}}/<xx>/` + shared `build/native/<xx>/` with 2-hex prefix sharding): (1) **Compiler generation isolation** automatically reclaims superseded/deleted compiler generations while protecting the active compiler and installed `$SIDRA_HOME/bin/*` builds (`SIDRA_CACHE_KEEP_GENS=3`, `SIDRA_CACHE_GEN_GRACE_SECS=600`); (2) **Idle TTL decay** (`SIDRA_CACHE_TTL_DAYS=14`, `--max-age <N>d|<N>h|<N>m|<N>s`) paired with throttled lazy `mtime` touch (`SIDRA_CACHE_TOUCH_INTERVAL_SECS=3600`, zero write syscalls on hot builds) expires abandoned branches and orphaned `watch-live/`/temp artifacts without evicting active multi-project caches; (3) **High-watermark / disk-free safety backstop** (`SIDRA_CACHE_MAX_MB=2048` / 2 GiB hard cap evicting oldest-mtime entries down to 1.5 GiB soft watermark, `SIDRA_CACHE_MAX_GB` also supported, `SIDRA_CACHE_MIN_FREE_GB=10`, auto-GC throttled by `SIDRA_CACHE_GC_INTERVAL_SECS=300`, disable via `SIDRA_CACHE_NO_AUTO_GC=1`). Deprecated `$HOME/.sidra/cache` is never written to once XDG cache is active; `sidra cache status` reports leftover legacy entries and `sidra cache gc` safely reclaims allowlisted legacy flat and deprecated home-cache files without touching unrelated user files or downloaded packages in `$SIDRA_HOME/cache/p/`; `clean` with no flags clears build/script/watch-live caches while preserving `$SIDRA_HOME/cache/p/`.
   - `sidra test [--watch | -w] [--doc] [--filter <pat> | --filter=<pat>] [--timeout <ms>] [--contracts=check|erase] [--dev | --release | --opt 0|1|2|3|s|z | -O<lvl>] [--single-cgu] [--no-cache] [--] [targets...]` — run discovered test targets (`tests = [...]` in `sidra.toml`, or auto-discovered `tests/spec.sdr`, `tests/main.sdr`, else `tests/*.sdr`) or extract, compile, and run local trusted `///` fenced doctests with `--doc` (without `--doc`, each target resolves in strict priority order — anchored CWD/absolute path only when starting with `.`/`..`/root, otherwise CWD-relative -> project-relative -> `tests/`-relative -> bare basename/stem, matching files or directories without unioning across bases and erroring if any target is not found; `--filter <pat>` / `--filter=<pat>` matches normalized project-relative paths by substring — last `--filter` wins for both `sidra test` and `--doc` — and errors if zero targets match; `--` ends options so targets starting with `-` are accepted; unmatched test targets are neither compiled nor executed; defaults to `--contracts=check` so `assert`, `requires`, `ensures`, `invariant`, and `decreases` are live in all tests and doctests unless `--contracts=erase` is passed; doctests support `sidra`/default blocks, `no_run`, `compile_fail` checked strictly via the compiler frontend, `ignore`, `should_panic`, `// expect:` / `// => ` stdout assertions, 30s default per-test timeout overridable with `--timeout <ms>`, and `diag` source-line failure reporting; defaults to `--opt 0` / `--dev` and `--watch` watches `.sdr` & `sidra.toml` for incremental re-runs)
   - `sidra bench [file.sdr|filter] [--iters N] [--warmup N] [--rounds N] [--filter <pat>] [--json]` — run microbenchmarks in project mode (`benches/*.sdr`, `benches = [...]` in `sidra.toml`, or `bench_*` functions) or standalone script mode (outputs mean/median/min/max/ops/sec, with `--json` for CI/Agent regression tracking)
   - `sidra fmt [--check] [--write] [--stdout] [paths...]` — format `.sdr` files in-place (defaults to project/cwd; `--check` exits non-zero if any file needs formatting; `--stdout` prints formatted output)
   - `sidra build [file.sdr] [--target native|wasm-gc|js|ios|ios-sim|macos-app|ios-app|ios-sim-app] [-e|--emit-llvm] [--emit-bc] [-c] [-g|--debug] [-O0..-O3|-Os|-Oz|--opt[=]<lvl>|--dev|--release] [--strip] [--gc-verify] [--no-dts] [--single-cgu] [--no-cache] [--no-project] [-o out]` — compile the current `sidra.toml` project or a single `.sdr` file directly (shares target-independent frontend `.sdrbuild` package/module caches across `native`, `ios`, `ios-sim`, `wasm-gc`, `js`, `-c`, `-e`, `--emit-bc`, and `sidra check` while strictly isolating target-sensitive CGU `.o`/archive caches by target, arch, OS, pointer size, freestanding mode, SDK/toolchain, opt level, debug, and contract mode; splits multi-module native/iOS/archive builds into per-module LLVM CGUs compiled in parallel across `SIDRA_JOBS` workers — use `--emit-bc` or `-c -o <file.bc>` to emit a single-module LLVM bitcode file; incremental `dev_cgu_cache` supports `sidra test` and `-g`, and `wasm-gc`/`js` targets use incremental `build_cache` + project dependency tracking; non-debug optimized native/iOS builds automatically enable section-level linker dead-stripping (`-dead_strip` / `--gc-sections` / `/OPT:REF`) while preserving explicit `extern` / `--export` / boot symbols via `@llvm.used`, and link concurrency (`conc.o`) and GC write-barrier verification (`gc_verify.o`) runtime members on demand — pass `--strip` (or `strip = true` in `[target.*]`) to strip non-global/local symbol tables (`strip -x` on macOS/iOS preserving dynamic ABI exports, `-Wl,-s` on Linux; Windows release binaries already omit PDBs) and `--gc-verify` to include `gc_verify.o` in release builds for `SIDRA_GC_VERIFY_WB=1` (if unlinked, a one-time stderr note is emitted on the first actual GC verification check); `wasm-gc` automatically deduplicates structurally identical functions to fixed point and prunes unused host imports/glue helpers, and `js` applies whole-program reachability DCE + runtime prelude tree-shaking; override concurrency via `SIDRA_JOBS` and x86-64 CPU baseline via `SIDRA_TARGET_CPU=v3|v2|portable|native`, defaulting to `v3` = `+sse4.2,+popcnt,+avx2,+fma`)
   - **Source-level debugging (`lldb` / `gdb` / VS Code CodeLLDB)**: compile with `-g` / `--debug` (defaults to `-O0`, disables tail-call optimization, emits DWARF v4 line info + `@llvm.dbg.declare` local variables, and runs `dsymutil` on macOS). Load `~/.sidra/lib/sidra_lldb.py` in LLDB for formatted `String`, `Vec`, `Array`, `List`, `Option`, and boxed ADT inspection (see `docs/DEBUGGING.md`).
   - `sidra init [--lib] [dir]` / `sidra add <pkg|git-url>` / `sidra remove <alias>` / `sidra fetch` / `sidra update`
5. **Editor / IDE integration (LSP)**:
   - `sidra lsp` — start the built-in JSON-RPC 2.0 Language Server over stdio (diagnostics, hover with inferred types & `///` docs, go-to-definition, find references, scope-aware rename with `prepareRename`, inlay hints for inferred `let` types & call parameter names, quick-fix code actions, document symbols, completion)

---

## 2. Top LLM Pitfalls (Anti-Patterns to Avoid)

| ❌ Habit from Rust / OCaml / Haskell / Swift | ✅ Correct Sidra Syntax |
| --- | --- |
| `let mut x = 0; x = x + 1` | `let x = cell 0; x <- @x + 1` (`cell` is a prefix keyword; `cellNew`/`cellGet`/`cellSet` are deprecated) |
| `let x = 1 in x + 1` | `{ let x = 1; x + 1 }` (`let ... in` is removed; `in` is a contextual keyword only after `for <pat>` and remains a normal identifier elsewhere) |
| `fn add(a: Int, b: Int) -> Int { a + b }` | `def add(a: Int, b: Int): Int = a + b` |
| `if x > 0 1 else 0` (bare expression branch without parens) | `if x > 0 { 1 } else { 0 }` (unparenthesized `if` requires a `{ ... }` block) or `if (x > 0) 1 else 0` (parentheses allow single-expression branches) |
| `if (cond) { 42 }` (value without `else`) | `if (cond) { doThing() }` omits `else` only for `Void` bodies (desugars to `else ()`); non-`Void` branches require `else` |
| `while i < n doStep()` (bare body without parens) | `while @i < n { doStep() }` or `while (@i < n) { doStep() }` (parens optional when body is `{ ... }`) |
| `match opt { Some(v) => v, None => 0 }` | `match opt { Some(v) -> v, None -> 0 }` (`->` not `=>`) |
| `\|x, y\| x + y` or `\x -> x` | `(x, y) -> x + y` |
| `x.len()` / `v.push(1)` (method call) | `strLen(x)` / `vecPush(v, 1)` (`.field` is for record fields only) |
| `s[0]` (string indexing) | `strByteAt(s, 0)` (returns ASCII/byte `Int`), `strSlice(s, a, b)` |
| `x :: xs` / `[]` | `Cons(x, xs)` / `Nil` (list literals `[1, 2, 3]` work; empty is `Nil` or `[]`) |
| `{ a; b; }` expecting `b`'s value | `{ a; b }` returns `b`; a trailing `;` (`{ a; b; }`) treats `b` as a `Void` statement and evaluates the block to `()` (`Void`) |
| Creating `mod.sdr` or `mod foo;` boilerplate | Path-as-module: just write `use foo.bar.{baz}` and place `foo/bar.sdr` |
| `return Err(e)` | Early return only via `?` on `Result` (with automatic `From` conversion when error types differ) or `Option`; otherwise `if`/`match` expressions |
| `User { ..base }` (no overridden field) | `User { ..base, name: "A" }` or `User { name: "A", ..base }` (`..base` may appear anywhere, with at least one overridden field; shorthand `User { name, age }` is supported) |
| `for x in xs` modifying outer variable directly (`for (x) in ...` or assuming `in` is reserved) | `for x in xs { ... }` or `for (k, v) in pairs { ... }` over `List`, `Vec`, `MutArray`, `ImmArray`, or `Bytes` (`break`/`continue` work in `for` and `while`, not across lambdas; `in` is contextual) |
| `defer close(h)` outside `{ ... }`, or `break`/`continue`/`?` escaping `defer` | `defer expr` / `defer { ... }` is a block-scoped statement (cleanup must have type `Void`); runs LIFO on normal exit, `?`, `break`, and `continue`; handle errors inside `defer` with `match` or `let _ = ...` |
| `Array a` | `MutArray a` (`arrayNew`, `arrayGet`, `arraySet`, `arrayLen`, `arrayFreeze`) or `ImmArray a` |
| `open foo.bar` | `use foo.bar.*` (`open` was removed) |
| `ptrNull()` / `ptrIsNull(p)` / `ptrOffset(null, addr)` | `Ptr` is strictly non-null (`ptrNull`/`ptrIsNull` do not exist); use `Option Ptr` (zero-cost C `void*` null niche: `None` = `NULL`) or `sys.ffi.ptrFromInt(addr)` (`Int -> Option Ptr`) |
| `auto trait Send {}` / `impl !Send for T {}` / `Fn() + Send` | `pub auto concept (NoScoped a) => Send a {}`, `instance !Send T`, and closure arrow capability constraint `() ->[Send] a` (`->[Send, NoScoped]` for multiple, `->[c]` for a capability variable; `auto` is contextual before `concept`) |
| `perform op(x)` / `handle expr with { ... }` / `a ->[Clock] b` | Call operations directly via `Effect.op(x)` (`Clock.nowMs()`); handle with `match expr { pat -> ..., effect Effect.op(x)[, k] -> ... }` (deep handler; `effect` is contextual, zero new keywords); write effect rows after `/` (`() -> Int / Clock`, `() ->[Send] Int / {Clock, Fail e}`, `() -> a / {Clock \| e}`); explicit continuation binder has 3-param type `Resume a r e` (`resume(k, v)`) |

---

## 3. Sidra Taste (Idiomatic Design & Abstraction)

> *Light as ML on the surface; exact to the metal underneath. Abstractions exist to eliminate uncertainty, not to stack layers.*

1. **Choose the right abstraction tool — ADT vs Higher-Order Function vs Concept**:
   - **Closed variation → ADT + exhaustive `match`**: Model finite states, errors, AST/IR nodes, and protocol variants as Sum Types so Maranget exhaustiveness catches missing cases at compile time. Never use stringly-typed tags, integer error codes, or "god structs" full of `Option` fields.
   - **Local / composable variation → plain functions & combinators**: Pass functions or build first-class combinators (e.g. `Decoder a`, `mapChildren` / `foldChildren`, parsers). Do **not** invent a `concept` for one-off or locally varying behavior.
   - **Open, law-bearing protocols → `concept`**: Define a `concept` only when the capability is open across types, needs global coherence, and obeys clear algebraic laws (`Eq`, `Ord`, `Hash`, `Show`, `Encode`, `Functor`).
   - *Rule of thumb*: if a plain function works, don't promote it to a `concept`; if the set of cases is closed, don't replace an ADT with a `concept`.
2. **Zero-leak boundaries (`pub opaque data` & zero-cost newtypes)**:
   - Use `pub opaque data` whenever a type carries an invariant (validated paths, sorted views, `ForeignPtr` resources), keeping constructors and fields module-private and exposing only invariant-preserving operations.
   - Wrap domain primitives in single-constructor `data` newtypes (`data UserId(Int)`, `data File(ForeignPtr)`). Small single-constructor structs unbox transparently and cross `extern` ABI at zero cost — don't pass bare `Int`, `String`, or `Ptr` and rely on parameter names.
   - Keep runtime/FFI mechanics inside types: `Option Ptr` instead of `NULL` conventions, `ForeignPtr` → `ScopedPtr` auto-borrow with `NoScoped` returns, and `Send` / `Actor s` for concurrency.
3. **Combinator-driven structure, flat control flow**:
   - Factor out structure-generic traversal/rewrite primitives (`mapList`, `filterList`, `foldList`, `mapTermChildren`, data-driven tables) so each pass only states the 2–3 cases it cares about — avoid copy-pasted recursive `match`es and mutable "god contexts".
   - Keep control flow linear top-to-bottom with `?`, irrefutable parameter destructuring (`def norm(Point { x, y }: Point)`), and expression-oriented `match`.
4. **Pure interface, pragmatic local mutation**:
   - Default to pure value semantics across module/function boundaries so callers never guess about hidden mutation.
   - Inside hot local implementations, freely use `cell`/`@`/`<-`, `MutArray`, `StringBuf`, and `while` (stack-promoted by escape analysis when non-escaping), then freeze (`arrayFreeze`, `bufToString`) at the boundary.
   - Avoid gratuitous Monad transformer stacks (`StateT`/`ExceptT`/`ReaderT`) for ordinary code: local `Cell` + `?` is clearer and has predictable performance.
5. **Invariants in types first, contracts second, comments last**:
   - Encode invariants in types (`data`, `pub opaque data`, `Send`, `ScopedPtr`), then in executable/verifiable contracts (`verified def` with `requires`/`ensures`/`invariant`/`decreases`), and reserve comments for *why*. If a contract is awkward to state, the abstraction boundary is usually wrong.
6. **Surface restraint**:
   - No `Mk*` constructor prefixes (use same-name shorthand `data Point { x: Float, y: Float }`), no ceremony or `@attribute` clutter, use Generic deriving (`data User : Eq, Ord`), and simplify by removing structural duplication rather than cramming lines.

| ❌ Foreign Habit | ✅ Sidra Taste |
| --- | --- |
| **C / Go style**: mutable god structs full of `Cell` fields, string/int enums, `let rev = cell Nil; eachList(...); listRev(@rev)`, bare `Ptr`/`Int` handles | Small orthogonal ADTs + pure combinators (`mapList`/`foldList`) + `pub opaque data` / newtypes |
| **Haskell style**: `Mk*` prefixes, `concept` for one-off strategies, deep Monad transformer stacks, non-tail recursion on large inputs | Same-name `data`, plain higher-order functions, local `cell`/`while` + `?` |
| **OOP ceremony**: `XxxManager` / `XxxService` / `XxxEngine` wrapper shells for hypothetical extension | Plain data types + flat module functions, guarded by `pub opaque data` where invariants matter |

---

## 4. Core Syntax & Semantics

### Primitives & Built-ins
- Types: `Int` (64-bit signed int `-9223372036854775808..9223372036854775807`; literals support decimal `1_000_000`, hex `0xFF_00`, octal `0o600`, and binary `0b1010_0101`; `Int64` is a built-in transparent alias `type Int64 = Int` and the `i64` suffix produces `Int`), `Int32` (fixed 32-bit signed int for C ABI / compact numeric work; explicit suffix `42i32`, `0xFFi32`, `-2147483648i32`, or un-suffixed integer literals when the expected type is `Int32`), `Float` (f64, supports `_` separators like `1_000.5`), `Float32` (f32; explicit suffix `1.5f32`, `-2.5f32`, or un-suffixed float literals when the expected type is `Float32`, e.g. `let f: Float32 = 1.5`), `Bool`, `Char`, `String`, `Void` (`()`), `Ptr`, `ForeignPtr`, `ScopedPtr`, `GCHandle a` (typed GC-pinned handle with runtime `slot|generation` UAF/double-free checks), `CFnPtr a` (typed C function pointer preserving signature), `Simd n e` (128-bit & 256-bit hardware SIMD vectors via `std.simd`), `Cell a`, `MutArray a`, `ImmArray a`, `List a` (`Nil`, `Cons(h, t)`), `Option a` (`Some(v)`, `None` — available in prelude without `use std.option`), `Result a e` (`Ok(v)`, `Err(e)` — available in prelude without `use std.result`).
- Built-in primitives (no import needed): `printLn`, `arrayNew`, `arrayNewZeroed`, `arrayLen`, `arrayGet`, `arraySet`, `arrayFreeze`, `immArrayLen`, `immArrayGet`, `parTabulate`, `strLen` (O(1) length-prefixed `{ i64 len, [len+1 x i8] }` native `String`, NUL-safe across Native/JS/WasmGC with zero-copy C FFI `gep +8`), `strByteAt` (O(1) upper- and lower-bounds-checked), `strSlice`, `strConcat`, numeric/char conversions (`charToInt`, `intToChar`, `intToI32`, `i32ToInt`, `i32ToFloat`, `floatToI32`, `intToFloat`, `floatToInt`, `floatToF32`, `f32ToFloat`, `intToF32`, `f32ToInt`, `floatToBits64`, `bits64ToFloat`, `f32ToBits32`, `bits32ToF32`), `assert`, `assume`, `old`, and `panic` (mutable cells use the `cell x` / `@c` / `c <- v` syntax; `cellNew`/`cellGet`/`cellSet` are deprecated; use `std.bytes` instead of removed `strFromBytes`).
  - Legacy bare prelude aliases (`ptr*`, `scopedPtr*`, `foreignPtr*`, `withForeignPtr`, `withAlloca`, `cFnPtr*`, `gc*`, `math*`, `bit*`, `cellNew`/`cellGet`/`cellSet`, `putNumber`/`putFloat`/`putF32`/`putChar`, `sysArgc`/`sysArgv`, `intToI64`/`i64ToInt`/`*64`) are deprecated and emit `warning[deprecated]` — use `sys.ffi`, `sys.gc`, `std.math`, `std.bits` (or operators `& | ^ ~ << >> >>>`), `cell`/`@`/`<-`, `sys.io`, and `sys.env` instead.
  - Internal compiler intrinsics (`__conc*`, `__simd*`, `__math*`, `__arrayClearSlot`, `__scopedPtrFromPtr`, `__scopedPtrCopyFromStr`, `__ptrFillBytes`, `__scopedPtrFillBytes`, `__blackBox`, `__ptrSize`, `__gcUnboxHandlePtr`, `__floatToStr`, `__parseFloatRaw`, `__randSeed`, `__hostOs`, `__withField`, `__withCtor`, `__labelName`) are restricted to `<builtin>/` stdlib modules and rejected in user code.
- **Contracts & Static Verification**:
  - In-place verified functions: `[pub] verified def f(...) = ...` marks pure/algorithmic functions inside mixed modules so `sidra verify` proves them selectively without failing on sibling IO/FFI code (pass `--all` to verify every function in scope).
  - Function contracts (contextual clauses between signature and `=`): `requires <Bool>`, `ensures <Bool>` / `ensures res -> <Bool>`, `decreases <Int>`.
  - Loop contracts (between `while (cond)` and body): `invariant <Bool>`, `decreases <Int>`.
  - Specification expressions: logical implication `a ==> b` (right-associative, short-circuit) and equivalence `a <==> b` (below `||` and `&&`); pre-state snapshots `old(expr)` inside `ensures` (including `old(@c)` and `old(arrayGet(arr, i))` across modular calls and `--contracts=check`); and contextual first-order quantifiers `forall (i: Int) -> ...` / `exists (i: Int) -> ...` (using `->`, not `.`; `forall` is a contextual keyword, not reserved) inside `requires`/`ensures`/`invariant`/`assert`/`assume` (with runtime execution for `Bool`, `Char`, and bounded `Int` ranges under `--contracts=check`).
  - Contracts are purity-checked (only pure expressions and read-only lookups such as `cellGet`/`arrayLen`/`arrayGet`/`immArrayLen`/`immArrayGet`/`strLen`/`strByteAt`), erased at zero cost in `build`/`run`/`bench` (`--contracts=erase`), enabled by default in `sidra test` and `sidra test --doc` (`--contracts=check`), and statically proved via `sidra verify` (covering `Option`/`Result`/tuples/non-recursive ADTs, 1-step pure helper unfolding + UF congruence, `String`/bitwise/char intrinsics, and Concept-constrained generics). Note: `assert(cond)` is erased under `--contracts=erase`, so never place required side effects inside `assert(...)`; the `?` operator is rejected inside `assert(...)`, `assume(...)`, and contract clauses.
  - Contract specifications cannot invoke callback primitives such as `parTabulate`, `sys.ffi.withStack` or `sys.ffi.withForeign`, even through a helper. Compute the value outside the contract and use read-only lookups in the specification.
  - **Verification-Driven Optimization (`--verified-opt`)**: available in `sidra build`, `sidra run`, `sidra eval`, and direct compilation (`sidra --verified-opt file.sdr`). Runs SMT verification (`vcCheckImplicit = true`) before LLVM IR emission and marks a function *Verified-Safe* only when all VCs are `proved` under closed-world call-graph & purity checks (no `assume`/side-effecting `assert`, downward `CalleeSound` convergence, and safe callers for functions with `requires` or non-aliasing mutable params). Proven-safe array bounds/length and div/rem-by-zero guards are elided (preserving `INT_MIN / -1` overflow guards), pure-scalar `requires`/`assert` emit `@llvm.assume`, and `__sdr_res` wrappers are unwrapped to preserve `tail call` TCO (machine-checked in `formal/CoreSidra/VCG.lean`'s `verified_opt_sound`).
- Operators: `+`, `-`, `*`, `/` (works on `Int`, `Float`, `Float32`, and `String` concatenation via `+`), `%`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `&&`, `||`, `==>`, `<==>`, `!`, `&`, `|`, `^`, `<<`, `>>`, `>>>`, `~`. Custom symbolic operators can be defined with `def (<op>)(a, b) = ...`.

### Functions, Bindings & Control Flow
```sidra
pub def factorial(n: Int): Int =
    if (n <= 1) 1 else n * factorial(n - 1)

def sumTo(n: Int): Int = {
    let acc = cell 0;   // desugars to cellNew(0)
    let i = cell 1;
    while (@i <= n) {   // @c desugars to cellGet(c)
        acc <- @acc + @i; // c <- e desugars to cellSet(c, e)
        i <- @i + 1
    };
    @acc
}
```
- `Cell` syntax: `cell` is a prefix keyword (`cell e`, `cell(e)`, `cell (e)` all construct a `Cell` with unary argument precedence), `@c` reads, and `c <- e` writes; all three desugar to unshadowable internal builtins and preserve exact `Cell a` types, `Send` checks, escape-analysis stack allocation, and `old(@c)` contracts. Legacy `cellNew`/`cellGet`/`cellSet` are deprecated.
- `for` loops & `break` / `continue`: `for <pat> in <expr> { ... }` iterates in the current function frame over `List a`, `Vec a`, `MutArray a`, `ImmArray a`, and `Bytes` (byte `Int` elements) using irrefutable patterns (`x`, `_`, `(k, v)`, `Point { x, y }`). The expression evaluates to `Void`, and `in` is a contextual keyword (only recognized after `for <pat>`, remaining a valid identifier elsewhere). `break` and `continue` target the innermost `for` or `while` loop (in `for`, `continue` always advances the iterator/index), support `?` inside loop bodies, and are rejected outside loops, across lambda boundaries, and inside `assert`/`assume`/contract clauses.
- `defer` (lexical scope-exit cleanup): `defer expr` or `defer { ... }` inside any `{ ... }` block (or top-level script) registers a `Void` cleanup action for the remainder of that lexical block. Only `defer` statements reached by control flow run, in strict **LIFO** order, after the block's result expression is evaluated and before leaving the block via normal completion, `?` early return, `break`, or `continue` (inside `while`/`for` bodies, `defer` runs at the end of each iteration and never accumulates across iterations). Control flow (`break`, `continue`, `?`) cannot escape a `defer` body, and `defer` is disallowed inside contract clauses / `assert` / `assume` (loops or lambdas declared *inside* `defer` may still use their own local `break`/`continue`/`?`).
- `let` bindings live exclusively inside `{ ... }` blocks (`{ let x = v; body }`); `let ... in` is removed (`in` is only contextual after `for <pat>`). Tuple `data` deriving goes after `(...)` (`data Pipe(Int) : Eq`), while brace `data` deriving goes before `{` (`data User : Eq { ... }`).
- Destructuring `let`: `let (a, b) = pair;` and `let Point { x, y } = p;`.
- Irrefutable parameter patterns in `def`, `instance`/`concept` methods, `extern` exports, and lambdas: `def getUser(Path(uid): Path Int, Json(body): Json CreateUserReq): ...`, `def norm(Point { x, y }: Point): Float = ...`, `def swap((a, b): (Int, String)): (String, Int) = (b, a)` (supports `_` wildcards and nested single-constructor patterns; refutable patterns such as multi-constructor ADTs or non-unit literals are rejected at compile time).
- Lambdas: `(x, y) -> x + y`, `(x: Int) -> x + 1`, `((a, b)) -> a + b`, or unparenthesized single-arg `x -> x + 1`. Parameter types and `.field` projections are bidirectionally inferred from expected function types and sibling arguments (e.g. `listMap(users, u -> u.name)` needs no parameter annotation), and `Int32`/`Float32` literals propagate bidirectionally across `if`/`match` branches, list literals, polymorphic calls, and nested arithmetic expressions.
- `?` operator: unwraps `Ok(v)` (or early-returns `Err(e)`) inside a function returning `Result _ E2`, and unwraps `Some(v)` (or early-returns `None`) inside a function returning `Option _` (preserving strict left-to-right evaluation order, including inside `for`/`while` loops and `match` guards; rejected inside `assert(...)`, `assume(...)`, and contract clauses). When `e : Result T E1` has `E1 != E2`, `?` automatically converts via the prelude-visible `From E1 E2` concept (`Err(from(err))`, with `instance From a a` included by default and zero-overhead identity unification when error types match or remain unconstrained).
- Control flow & pattern guards: `if` / `while` accept either parenthesized conditions (`if (cond) expr`, `while (cond) body`) or unparenthesized conditions with `{ ... }` blocks (`if cond { ... } else { ... }`, `while cond { ... }`); pattern guards accept both `Some(x) if (x > 0) -> x` and `Some(x) if x > 0 -> x`. Trailing `;` at the end of a block (`{ foo(); }`) turns the final item into a `Void` statement and evaluates the block to `()`.

### Algebraic Data Types, Records & Generic Deriving
```sidra
// Sum type (variants can be unit, tuple, or named record)
pub data Expr {
    ELit(Int),
    EAdd { lhs: Expr, rhs: Expr },
    EEmpty,
}

// Single-constructor record & tuple shorthands
pub data Point { x: Float, y: Float }
pub data Wrapper a (a)

// Zero-keyword Generic deriving via `: Concept1, Concept2` (`Eq`/`Ord` auto-load `std.generic`)
pub data User : Eq, Ord {
    name: String,
    age: Int,
}
// Or bodyless instance for a Generic-derived concept:
instance Eq User

// Structural Generic deriving (types & helpers live in `std.generic`, auto-loaded for `data T : C` / bodyless `instance C T`)
// uses compile-time phantom labels (`KnownLabel l`) with `Unit`, `Prod a b`, `Sum a b`, `Field l a`, `Ctor l a`, `Datatype l a`, `CStruct l a`, and `Proxy a`:
//   withField : forall l a r. (KnownLabel l) => ((String, a -> Field l a) -> r) -> r
//   fieldName : forall l a.   (KnownLabel l) => Field l a -> String
//   withCtor  : forall l a r. (KnownLabel l) => ((String, a -> Ctor l a) -> r) -> r
//   ctorName  : forall l a.   (KnownLabel l) => Ctor l a -> String
//   labelName : forall l.     (KnownLabel l) => Proxy l -> String
//   proxyOf   : forall a.     a -> Proxy a
// Value-level Generic-derived concepts (including `Eq`, `Ord`, and custom encode/decode concepts taking `a` or returning
// `a`, `Option a`, or `Result a e`) share the unified Rep (records -> `Prod`/`Field`, single-field unnamed newtypes -> bare inner type,
// multi-variant sums -> `Sum`/`Ctor`). Value-free type-directed concepts taking `Proxy a` wrap regular non-transparent ADTs in
// `Datatype l rep` and all `extern data` C structs in `CStruct l rep` (both exposing the unqualified type name via `labelName`,
// allowing FFI concepts to statically distinguish C-ABI structs from regular Sidra ADTs) while keeping non-`extern` single-field
// unnamed newtypes transparent; all labels fold to string literals at monomorphization with zero runtime overhead. The seven Generic
// representation combinators (`Unit`, `Prod`, `Sum`, `Field`, `Ctor`, `Datatype`, `CStruct`) are structural induction base cases and
// must be implemented explicitly (`instance (C a) => C (Field l a) { ... }`) rather than bodyless-derived (unless every concept
// method has a default implementation), and cyclic transparent newtype deriving chains are rejected.
// Import `std.generic.{Unit, Prod, Sum, InL, InR, Field, Ctor, Datatype, CStruct, Proxy, withField, fieldName, withCtor, ctorName, labelName, proxyOf, proxyField, proxyFieldLabel, proxyCtor, proxyCtorLabel, proxyDatatype, proxyDatatypeLabel, proxyCStruct, proxyCStructLabel, proxyProdL, proxyProdR, proxySumL, proxySumR}` when defining custom Generic instances.

// Type alias
pub type StrPair = (String, String)
```
- Field access, record shorthand & record update: `p.x` (resolved statically by type, with deferred constraint solving for unannotated lambdas). Record literals and updates support field punning (`Point { x, y }`, `Point { x, ..p }`) and functional update with `..base` in any position and at least one overridden field (`Point { ..p, x: 2.0 }` or `Point { x: 2.0, ..p }`; `base` is evaluated strictly once, then overrides left to right; excludes cross-module `pub opaque data`).
- Pattern matching is checked for exhaustiveness (Maranget algorithm).
- **Transparent Value Unboxing, Pointer Niches & Pure Enum Unboxing**: Non-recursive single-constructor structs (`<= 64B`), `Option a` (`<= 48B`), small non-recursive sum types such as `Result a e` (`2..4` variants, `<= 32B`), and pure nullary enums (`2..256` payload-free variants -> unboxed `{ i32 }`, 4B `noscan` array stride) unbox transparently into SSA registers and flat array/struct slots with zero `gc_alloc` overhead while preserving exact generational GC pointer masks. Two-variant nullary+single-pointer ADTs (`Option T` and custom equivalents) over `String`, `AtomicInt`, `ForeignPtr`, closures, `Cell`/`MutArray`/`ImmArray`/`MVar`/`Chan`/`Task`/`Actor`, or boxed ADTs use a single-word pointer niche with misaligned sentinel `0x1` (keeping `Some(null)` from zeroed slots distinct from `None`, and nested `Option (Option T)` tagged `{ i32, ptr }`). `Ptr` is strictly non-null (`ptrNull`/`ptrIsNull` are removed); `Option Ptr` uses the `NULL` (`0x0`) pointer niche (`ptr` in LLVM IR and C ABI `void*`, where `None` is `NULL` and `Some(p)` is a non-null `Ptr`), so `extern def` C FFI signatures pass and return `Option Ptr` directly. Stable C ABI guarantees apply only to C FFI types (primitives, `Ptr`, `Option Ptr`, `ScopedPtr`, `ForeignPtr`, `String`, `GCHandle`, `CFnPtr`, `extern data`, and 1-field transparent newtypes over them); non-`extern data` Sidra ADTs and `MutArray` use compiler-chosen internal layouts. Use `sys.ffi.ptrFromInt(addr: Int): Option Ptr` for integer-to-pointer conversion and `foreignPtrBorrowed(p: Ptr): ForeignPtr` for unowned foreign views (without a finalizer); under `--contracts=check`, null `Ptr` values forged by untrusted C `extern`s trap at runtime on non-zero pointer offsets, dereferences, copies, `ptrToInt`, and null-niche construction.

### Concepts & Instances (Typeclasses)
```sidra
pub concept Greet a {
    def greet(x: a): String,
    def greetLoud(x: a): String = greet(x) + "!"   // default method (inherited or overridden)
}

instance Greet String {
    def greet(s: String): String = "hello, " + s
    // greetLoud is synthesized automatically unless overridden
}

// Constrained polymorphic function & superclass concept (canonical prefix `=>`; annotate param & return types)
pub concept (Eq a) => Ord a { def compare(a: a, b: a): Int }
pub def (Eq a) => same(x: a, y: a): Bool = x == y
pub def (Eq k, Hash k) => lookupOr(m: Map k v, key: k, fallback: v): v = ...
// Multi-param concepts support functional dependencies (`| a b -> c`)
// Canonical `Eq` method is `def (==)(a, b)` (legacy `def eq` and bare `eq(a, b)` are deprecated and warn)
```
- **Single canonical syntax**: prefix `=>` everywhere (`def (C) => ...`, `concept (C) => ...`, `instance (C) => ...`), `def name(x: T): R` for concept methods, bare `instance` (no `pub` — instances are always globally coherent), and `def (==)` for `Eq`. Legacy `pub instance`, postfix `: C =>` / `: forall`, separate forward type declarations, `concept Sub : Super`, field-style concept methods (`foo: a -> b`), and `def eq` in `instance Eq` are deprecated and emit `warning[deprecated]`. Hidden arithmetic/bitwise method aliases (`add`, `sub`, `mul`, `bitAnd`, etc.) are removed; use operator method names (`def (+)`, `def (&)`, etc.) directly.
- Arithmetic operators `+`, `-`, `*`, `/` are backed by 3-parameter functional-dependency open Concepts (`Add a b c | a b -> c`, `Sub a b c | a b -> c`, `Mul a b c | a b -> c`, `Div a b c | a b -> c`), supporting both homogeneous (`instance Add Vec2 Vec2 Vec2`) and heterogeneous (`instance Add Plot PlotPart Plot`, `instance Mul Mat2 Vec2 Vec2`) overloads; other operator Concepts (`Rem a`, `Neg a`, `Eq a`, `Ord a`, `BitAnd a`, etc.) are single-parameter. Note: IEEE `==` on `Float`/`Float32` returns `false` for `NaN == NaN`, whereas `Ord` 3-way `compare` defines a consistent antisymmetric total order (`-inf < finite < +inf < NaN`, with `compare(NaN, NaN) == 0`) so container `Ord` instances (`Option`, `Result`, `List`, `Vec`) remain strictly transitive and antisymmetric.
- **Default Methods**: Concepts may provide default method bodies (`def method(x: a): Ret = ...`); instances inherit defaults automatically for omitted methods or override them explicitly.
- **Auto Concepts & Closure Capability Constraints (`auto concept`, `instance !P T`, `->[P]`)**:
  - Declare zero-method, single-parameter (kind `*`), compile-time-erased structural marker concepts with contextual `auto`: `pub auto concept Pod a {}`, or with `auto concept` superclasses: `pub auto concept (NoScoped a) => Send a {}`.
  - **Structural coinduction & precedence**: Explicit instances (positive or negative) take precedence across ADTs, tuples, function types, and `Void`, and verify superclasses under concrete substitution. When a type still contains type variables that can unify with a specialized instance of `P` or its superclasses, `P T` stays residual until instantiated; otherwise ADTs (including recursive ADTs, cycle-guarded), tuples, and parameterized containers automatically satisfy `P` whenever every field/element satisfies `P`. Structural entailment from `given` `auto concept` assumptions evaluates exact substituted/alias-expanded types via breadth-first coinductive expansion and reports an explicit diagnostic naming the exceeded expansion, single-term, or cumulative work budget whenever a type expansion (recursive or non-recursive) exceeds the solver budget before discharging remaining capability obligations (never silently truncating).
  - **Negative & positive overrides (safety-critical builtin restriction)**: Opt a type out via `instance !P T`. Ordinary user `auto concept`s also allow explicit positive overrides (`instance P T` / `instance (P a) => P (Box a)`), subject to coherence, superclass verification, and orphan rules (checked after full type-alias parameter substitution). Safety-critical built-in `auto concept`s (`Send`, `NoScoped`) **disallow** explicit positive instances in user code (they are derived strictly from field structure; only `instance !Send T` / `instance !NoScoped T` opt-outs are allowed outside stdlib), and built-in prelude concepts cannot be redefined in the root module.
  - **SemVer encapsulation on `pub opaque data`**: Non-prelude `auto concept`s defined in another module/package do **not** penetrate the private fields of a `pub opaque data` type unless an explicit `instance P T` is declared (preventing private-field edits from silently breaking external callers); same-module `auto concept`s and prelude `Send`/`NoScoped` inspect fields directly.
  - **Closure capability constraints & directional flow**: Function types carry an erased capture capability variable `c` of distinct kind `Cap` (`a ->[c] b`, disjoint from value kind `*` so a capability variable cannot be used as a value type), with shorthand `a ->[Send] b` or `a ->[P1, P2] b` (plain `a -> b` stays zero-noise and fully compatible). Every captured local or top-level mutable global of type `T` adds `Cap(c, T)` (`P c => P T` for any `auto concept P`), so `Send`, `NoScoped`, and user-defined `auto concept`s (e.g. `Pod`, `NoTx`) all check closures uniformly. Value type skeletons keep standard HM equality unification, while capability slots (`a ->[c] b` and closure-bearing ADTs) use directional capability flow `Cap(expected, actual)` governed by automatically inferred ADT parameter variance (covariant for immutable producers like `Option`/`List`/`Result`/`ImmArray`/`Task`/`GCHandle`, contravariant for function parameters and consumer ADTs, and strictly invariant for mutable containers `Cell`/`MutArray`/`MVar`/`Chan`/`Actor`/`Vec`/`Map`, mixed-polarity ADTs, unknown HKT heads, and unused phantom parameters). Thus strong closures flow directly into weak positions (`if (cond) sendFn else localFn`, `[sendFn, localFn]`, `Some(sendFn)`, `slot <- sendFn`) without polluting `sendFn` or needing `x -> sendFn(x)` wrappers, while weak closures are rejected from strong positions and mutable containers remain strictly invariant.
  - `Send` and `NoScoped` are prelude `auto concept`s (`pub auto concept NoScoped a {}` with `instance !NoScoped ScopedPtr`; `pub auto concept (NoScoped a) => Send a {}` with `instance !Send (Cell a)`, `instance !Send (MutArray a)`, `instance !Send Ptr`, `instance !Send ForeignPtr`, and `instance (NoScoped s) => Send (Actor s)`). Opaque non-thread-safe and scoped stdlib types also declare explicit negative instances (`instance !Send (Vec a)`, `instance !Send (Map k v)`, `instance !Send Interner`, `instance !Send Bytes`, `instance !Send Sha256`, `instance !Send PollEvents`, `instance !NoScoped Mmap`, `instance !NoScoped MmapOwner`) so `sidra doc` and diagnostics surface the public type boundary directly without leaking private fields.
- **Coherence & Orphan Rule**: Duplicate or overlapping instances for the same concept (including overlaps with built-in instances and positive/negative conflicts) are rejected at compile time. An `instance Concept Type` (or `instance !Concept Type`) must be defined in the package that defines either `Concept` or `Type`.

### Modules & Imports
- **Path-as-module**: `use pkg.sub.mod.{sym1, sym2 as s2}` loads `pkg/sub/mod.sdr` on demand (no `mod.sdr` required).
- **Submodule layout**: When splitting a large module `foo.sdr`, place its submodules under a matching nested subdirectory (`foo/bar.sdr`, imported as `use foo.bar`) rather than flat underscore-prefixed sibling files (`foo_bar.sdr`).
- `use foo.bar` imports `bar` qualified; `use foo.bar.*` imports all public symbols. Conflicting symbols imported by multiple wildcard imports (`use a.*; use b.*`) are diagnosed as an ambiguous import error unless disambiguated by an explicit `use` or local definition; explicit imports always take precedence over wildcards.
- Visibility: top-level items are private by default; prefix with `pub` to export (`pub def`, `pub data`, `pub opaque data`, `pub type`, `pub concept`, `pub use`). Each `pub use` re-exports only the names it selects. For example, `use a.onlyA` followed by `pub use b.*` keeps `onlyA` local to the importing module. `instance` declarations are always globally coherent without `pub`.
- **Opaque types** (`pub opaque data Foo a { ... }`): `opaque` is a contextual modifier between `pub` and `data` (zero new reserved keywords). Exports the type name `Foo` publicly while keeping its constructors and struct fields private to the defining module (outside modules cannot construct, pattern-match constructors, or access `.field`, while inherited concept default methods defined in `Foo`'s module retain lexical access; `sidra doc` prints `pub opaque data Foo a` and `--target js` `.d.ts` emits a branded opaque type `{ readonly __opaque: "..." }` without leaking private constructors/fields).

### Algebraic Effects (Frontend, Type System, Layers 1, 2 & 3)
- **Declaration** (`[pub] effect Name tparams { def op(args): Ret, ... }`): `effect` is a contextual keyword (valid as a local variable/pattern identifier elsewhere). Operations are invoked via scoped paths (`Clock.nowMs()`, `m.Clock.nowMs()`, or first-class `listMap(xs, Log.log)`), never polluting the bare value namespace. Operations declared with the built-in uninhabited return type `: Never` (e.g., `effect Fail e { def fail(err: e): Never }`) receive HM polymorphic call-site return `forall r. ... -> r / Eff` (same as `panic`) and forbid `resume` / `, k` in handler arms.
- **Effect Rows (`/ Eff`)**: Independent from capability brackets `[Send]` on arrows (`a ->[Send] b / {Clock, Fail e}`). Row syntax supports `/ {}` (explicit pure), `/ Clock` (single effect), `/ {Clock, Fail e}` (unordered closed set), and `/ {Clock | e}` (open row with tail variable `e : KEff`). Curried arrows bind `/` to the innermost arrow (`a -> b -> c / e` parses as `a -> (b -> c / e)`; write `a -> (b -> c / e2) / e1` for an outer effect).
- **Effect Inference & HOF Polymorphism**: Omitting `/ ...` on a `def` without function-typed parameters denotes pure `/ {}`. Omitting `/ ...` on a higher-order function's arrow parameters allocates flexible effect variables so pure callbacks stored in structs solve silently to `{}` while invoked callbacks propagate their effects polymorphically without boilerplate annotations. `verified def`, contract clauses (`requires`/`ensures`/`invariant`), `fiberSpawn`, and C ABI boundaries (`extern`, `extern ptr`, `extern init`, and `sys.ffi.fnPtrTyped`) enforce pure `/ {}` (at `sys.ffi.fnPtrTyped(fn)`, flexible `KEff` parameters on effect-polymorphic trampolines such as `GCHandle (() -> Void)` callbacks are instantiated to `/ {}` and monomorphized to a zero-evidence C ABI symbol, while concrete non-empty effects are rejected with `error[effect]`).
- **Deep Handlers (`match ... { pat -> ..., effect Op(args)[, k] -> ... }`)**: Value arms are optional (defaulting to identity pass-through `v -> v`). Inside an `effect` arm without `, k`, an implicit `resume(v)` handles the continuation in the outer effect row (if an implicit Layer 3 arm exits without calling `resume`, the compiler automatically runs `tryDiscontinue` to unwind `defer`s); with explicit `, k`, `k` has the 3-parameter type `Resume a r e` (`!Send`, storable in `Vec`/`Map`/`Cell`, with prelude primitives `resume(k: Resume a r e, v: a): r / e`, `discontinue(k: Resume a r e): Void / e`, and `tryDiscontinue(k: Resume a r e): Bool / e`).
- **Three-Layer Compilation**:
  - **Layer 1 (Tail-Resumptive Evidence Passing)**: Handlers whose effect arms omit `, k` and end every non-diverging path in a strict tail `resume(val)` (e.g., `Clock`, `State`, `Log`, `Reader`) compile via zero-overhead Evidence Passing (stack-allocated closures, devirtualized/inlined static handlers, zero `$EffRes` wrapper) across all four targets (**LLVM native**, **WasmGC**, **JS**, and **`sidra eval`**).
  - **Layer 2 (Abortive / `Never` + `defer`)**: Abortive handlers (`Fail`/`Never`, non-resuming arms, multi-op resume+abort effects, and conditional branches that tail-`resume(v)` on one side and abort on the other) compile via unboxed `$EffRes` bubbling + local `abortSlot` + dynamic `promptDepth` across all four targets (**LLVM native `-O2`/`--dev`**, **WasmGC**, **JS**, and **`sidra eval`**). Aborting unwinds the dynamic call stack (including `while`/`for` loops and intermediate calls), executing every active `defer` in strict LIFO order before invoking the matching handler's abort arm in the outer effect context.
  - **Layer 3 (One-Shot `Resume a r e` + `discontinue` across All 4 Backends)**: Handlers using explicit `, k`, non-tail or conditional `resume`, `resume` in guards, or `defer` spanning `resume` compile with 100% identical semantics across all four targets:
    - **LLVM native**: compiles onto pooled guard-paged stack segments (`sdr_fiber_switch_raw` + 256-slot stack pool, zero background threads spawned) with deep-handler semantics, strict one-shot enforcement (second `resume` or `discontinue` panics; `tryDiscontinue` returns `Bool` idempotently), deterministic LIFO `defer` unwinding via `discontinue(k)`, automatic GC heap promotion (`$ev$heap$`) for any L1/L2 handler whose scrutinee may transitively reach Layer 3, and weak-root GC-driven stack scanning plus Phase 2 stack-pool reclamation for unconsumed `Resume` handles.
    - **WasmGC / JS / `sidra eval` / REPL**: compiles via **Selective CPS** (`core.effects.cps`, uniform monomorphic `$EffCpsStep` trampoline with `$CpsMore` for O(1)-stack CPS `while` loops and native WasmGC `return_call`/`return_call_ref`), leaving pure and Layer 1/2-only functions byte-identical and matching native one-shot, nested multi-prompt forwarding, exited-prompt, suspend-during-unwind, and LIFO `defer` semantics. Multi-shot continuations are not supported; `break`/`continue` cannot cross an effect handler boundary; `--freestanding` and `verify` reject Layer 3 effects.

### Concurrency & FFI
- `Send` concept is checked statically by the compiler for closures/values crossing thread or Fiber boundaries (`std.conc` `spawn`/`fiberSpawn`/`actorSpawn`/`MVar`/`Chan`).
- **M:N Stackful Fibers, Structured Concurrency & Cancellation (`std.conc`)**: `fiberSpawn`, `fiberAwait`, `fiberIsReady`, `fiberWaitAll`, `fiberToTask`, `fiberYield`, `isInFiber`, and `fiberStats` (`FiberStats { workers, active, parked, runnable, steals }`, an approximate lock-free snapshot where `runnable` includes currently executing Fibers and `steals` counts total stolen Fibers) schedule lightweight guard-paged stackful fibers (`SIDRA_FIBER_THREADS`, `SIDRA_FIBER_STACK_KB`) across multicore work-stealing OS workers with full STW/evacuating GC root scanning (including `HostSavedBlock` callback snapshots, with automatic OS-thread pinning while blocking native FFI callbacks are active on stack; do not suspend a Fiber from inside a `extern noalloc` callback). Inside Fibers, `sys.time.sleepMs`, `MVar`/`Chan`/`Task` (`await`, `waitAny`), synchronous `sys.net` TCP & UDP operations (`tcpAccept`, `tcpConnect`/`tcpConnectTimeout`, `tcpRead*`, `tcpPeek*`, `tcpWrite*`, `udpBind`/`udpConnect`/`udpRecv*`/`udpSend*`, `resolveHost`), and synchronous `sys.proc` pipe & child operations (`pipeRead*`, `pipeWrite*`, `childWait*`, `run`/`runCapture`/`runTimeout`) automatically suspend the Fiber (via refcounted timer min-heap, Netpoller `PollDesc` with per-direction monotonic readiness sequences, or bounded non-blocking async DNS offload) without blocking OS worker threads and with zero `async` function coloring, while honoring explicit `*SetNonBlocking` mode and read/write idle timeouts. Inside Fibers, `tcpConnectTimeout` and `udpSendToBytes` share their timeout budget across async DNS + I/O (whereas outside Fibers on OS threads, synchronous `getaddrinfo` cannot be interrupted mid-call); `udpSendToBytes` and `udpConnect` select resolved candidates matching the socket's bound address family (IPv4 or IPv6). Structured concurrency & cancellation use `CancelSource`/`CancelToken` (`cancelSourceNew`, `cancelSourceWithTimeout`, `cancelChild`, `cancelToken`, `cancel`, `cancelClose`, `isCancelled`, `waitCancelled`), ambient `withCancel` / `currentCancelToken` / `isCurrentCancelled` (cancelling `sleepMs`, TCP/UDP/Pipe Netpoller waits, and async DNS immediately inside Fibers; outside Fibers `withCancel` is a pass-through so OS-thread callers should use explicit `*Cancel` primitives), explicit `WaitResult a` (`Completed(a)` / `Cancelled`) primitives (`sleepMsCancel`, `mvarTakeCancel`/`mvarPutCancel`/`mvarReadCancel`, `chanSendCancel`/`chanRecvCancel`, `awaitCancel`/`fiberAwaitCancel`, where `awaitCancel` preserves an already-won `Cancelled` verdict and dispatches queued inner tasks onto a helper thread under a saturated OS pool so cancellation stays responsive), and structured `FiberScope` (`fiberScope`, `fiberScopeWithCancel`, `fiberScopeWithTimeout`, `scopeSpawn`, `scopeToken`, `scopeCancel`) guaranteeing all direct and transitive child fibers finish and publish `fiberIsReady(child) == true` before scope exit (`fiberScope` and `fiberScopeWithTimeout` both inherit any enclosing Fiber's ambient `CancelToken`). Call `cancelClose` on manually created `cancelChild`/`cancelSourceWithTimeout` sources to release pending timers and parent links promptly (unreachable parent/child subtrees without active timers or waiters are also GC-collectable). Note: on Windows AFD/IOCP, each socket or pipe can be associated with at most one `Poller` for the lifetime of the open handle (do not also register a Fiber-driven socket/pipe into a manual `sys.poll.Poller`; removing and re-registering a Windows `Pipe` on the *same* `Poller` succeeds, while migrating it to a different `Poller` or registering a unidirectional pipe with only the opposite direction returns `IoInvalidArg`); Fiber workers are detached process-lifetime threads (explicitly `fiberAwait`/`fiberWaitAll` or use `fiberScope` before `main` returns); and an unhandled `panic` inside a Fiber aborts the process.
- All C ABI boundaries share the single `extern` keyword (zero `@` attributes):
  - **C import**: `extern [noalloc] ["c_sym"] def fn(x: Int): Ptr` (multiple typed declarations may alias the same symbol such as `"objc_msgSend"`); `ForeignPtr` (and single-constructor transparent newtypes over it, such as `Id a`) auto-borrows as `ScopedPtr` (and transparent newtypes over it, unifying phantom type parameters when both sides carry them) at both `extern` and regular Sidra function call sites with compiler keep-alive (`NoScoped` is enforced on the call's return type so borrowed pointers cannot escape); single-constructor 1-field `data` newtypes (e.g. `data ViewHandle(Ptr)`, `data OSStatus(Int)`) pass transparently across `extern` / `extern ptr` / `extern data` boundaries with zero overhead.
  - **Indirect C function pointer call**: `extern ptr [noalloc] def call_fp(fp: Ptr, ...): Ret` (or typed `fp: CFnPtr ((...) -> Ret)`, which statically checks signature match) invokes parameter 0 with exact C ABI signature.
  - **Pure C ABI export**: `pub extern ["c_sym"] def fn(x: Int): Int = ...` (symmetric with import, distinguished by `= body`; omits trailing `%fvs` closure param and wraps in `gc_host_enter`/`gc_host_leave`).
  - **C ABI value struct**: `pub extern data CGPoint { x: Float, y: Float }` enforces C ABI struct layout & calling convention (ARM64 HFA / SysV AMD64 / Win64 x64 / `sret` / `byval`).
  - **Static constructor**: `extern init[(priority)] def setup(): Void = ...` emits `@llvm.global_ctors` (e.g. registering Objective-C subclasses before `main`/`NSExtensionMain`).
  - **C function pointer / callback**: `sys.ffi.fnPtrTyped(fn)` returns signature-preserving `CFnPtr fnTy` and `sys.ffi.fnPtrRaw` downgrades to `Ptr` (compile-time direct-call intrinsic for pure `/ {}` monomorphic top-level/extern functions; effect-polymorphic trampolines without value-type polymorphism are instantiated to `/ {}` and specialized to zero-evidence C ABI symbols, while value-type-polymorphic or non-empty-effect functions are rejected; cannot be used as a first-class value; bare `cFnPtrTyped`/`cFnPtrRaw` are deprecated). Objective-C `@encode` and method signature encoding live in the external `objc` package (`github.com/sidra-lang/objc.sdr`) using userland `std.generic.Proxy` deriving (zero Objective-C intrinsics in the compiler).
  - **Typed GC handles**: `sys.gc` (`pin`, `deref`, `tryDeref`, `unpin`, `isValid`, `raw`, `trim`, `setThresholds`, `heapLiveBytes`, `externalLiveBytes`; legacy bare `gc*` prelude aliases and `sys.ffi.gcTryDeref` are deprecated) backs GC-rooted handles with `slot|generation` tracking so use-after-free and double-free trap deterministically (supported on `native`, `js`; rejected at compile time on `wasm-gc`).
  - **Unused `Result` & Apple bundle guards**: unused `Result` values in statement position fail with a targeted hint and unused named `Result` `let`-bindings emit `warning[unused-result]`; Apple bundle builds (`macos-app` / `ios-app` / `ios-sim-app`) statically reject wildcard `keychain-access-groups` entries (preventing `-34018`) and Mach-O `LC_BUILD_VERSION minos` exceeding configured `min_os` (preventing `-10825`).

### Backend Capability Matrix (`native` / `js` / `wasm-gc`)
| Capability | `native` | `js` | `wasm-gc` |
|---|---|---|---|
| `sys.io` stdin (`readLine`, `readStdin`, `readStdinAll`) | Full (`fd 0` via `sdr_pipe_read`) | Node.js `fs.readSync` (`node:fs` via `process.getBuiltinModule` on Node >= 22.3 or global `require` in CJS, matching native); throws clear error in browsers/environments without `node:fs` | Rejected at compile time (unsupported stdlib extern `sdr_sys_stdin_read` / `sdr_pipe_read`) |
| User `extern "<sym>"` host imports | C ABI / linked `c_sources` / `link_flags` | Unsupported (except handled runtime symbols) | Mapped to Wasm `"env"` host imports: parameters accept scalars, `String`, and `MutArray`/`ImmArray` of scalars/`String` (marshalled into JS as copy-snapshot typed arrays / JS arrays — JS mutations do not write back to Wasm); returns accept `Void`, scalars, and `String` (returning arrays, `Ptr`, ADTs, or closures is rejected at compile time). Companion `.mjs` resolves own properties on `extraImports.env` with `globalThis` fallback (`hasOwnProperty`-guarded, using computed property keys so `"__proto__"` stays wrapped); unsupported stdlib externs, `sdr_*`/`gc_*` symbols (except exact-signature runtime whitelist `sdr_sys_fd_write`, `sdr_fmt_f64`, `sdr_sys_time_now_ms`, `sdr_sys_time_mono_ms`, `sdr_sys_time_mono_ns`, `sdr_sys_rand_seed`), `extern ptr`, and conflicting duplicate `extLink` signatures (including `MutArray` vs `ImmArray`) are rejected at compile time |
| `foreignPtrNew` / `foreignPtrBorrowed` finalizers | Full GC C finalizers (`foreignPtrNew`); borrowed non-owning wrapper (`foreignPtrBorrowed`) | `foreignPtrBorrowed` succeeds; `foreignPtrNew` evaluates all args and throws a runtime error for non-null C finalizers | `foreignPtrBorrowed` succeeds; `foreignPtrNew` evaluates all args (preserving side effects) and panics/traps at runtime for non-null C finalizers |
| Concurrency (`std.conc`, `parTabulate`) | Full multicore tasks, M:N stackful fibers (`Fiber`), actors, `MVar`, `Chan`, lock-free `AtomicInt`, `parTabulate`, `numCpu() >= 1` | Single-threaded `AtomicInt` (64-bit cell semantics), `numCpu() == 1`, sequential `parTabulate`; blocking/multicore `__conc*` (`spawn`, `fiberSpawn`, `MVar`, `Chan`, `Actor`, `sleepMs`) evaluate args left-to-right and throw a runtime error | Single-threaded `AtomicInt` (i64 GC cell semantics), `numCpu() == 1`, sequential `parTabulate`; all other `__conc*` rejected at compile time |

---

## 5. Standard Library Quick Index

Run `sidra doc <module>` to get exact public signatures before using any module.

### `std.*`
- `std.option` — `Option a` (`Some`, `None`), helpers, and `Eq`/`Ord` instances
- `std.result` — `Result a e` (`Ok`, `Err`), helpers, and `Eq`/`Ord` instances
- `std.list` — singly-linked `List a` (`listLen`, `listRev`, `listAppend`, ...) and `Eq`/`Ord` instances
- `std.control` — higher-order combinators & polymorphic length (`Functor` with data-first `fmap(fa, g)`, `Foldable`, `Lookup`, `Len` (`len`, `isEmpty`), `Applicative`, `Monad`, `foldl`, `tryFoldl`, `forEach`, `any`, `all`, `findMap`, `contains`, `tryForEach`, `tryMap`, `lookup`, `(|>)`, `(<$>)`, `(<*>)`, `(>>=)`, `(>>)` with instances for `String`/`Bytes`/`List`/`Option`/`Vec`/`MutArray`/`ImmArray`/`Map`)
- `std.bits` — bitwise & bit-scanning utilities (`hasFlag`, `setFlag`, `clearFlag`, `toggleFlag`, `popCount`, `trailingZeros`, `leadingZeros`, `prefixXor`)
- `std.simd` — portable hardware SIMD vectors & masks (`Simd n e`, `I8x16..F64x4`, `Mask n e`, vector-vector `+ - * /` (use explicit `splat(...)` for scalars), lane-wise `==~ !=~ <~ <=~ >~ >=~`, `+| -|`, `select`, `bitmask`, `any`/`all`/`firstTrue`/`countTrue`, `reduceAdd`/`reduceAddWide`/`simdDot`/`simdFma`, `swizzleZero`/`swizzle32`, `widenLo`/`widenHi`/`narrow`/`narrowSat`/`splitHalves`/`concatHalves`/`castSimd`/`bitcastSimd`, O(1) bounds-checked direct `String` scanning (`simdLoadStr`, `simdLoadStrTail`, `strFindByte`, `strFindByteSet16`), and exact 256-byte `SimdByteSet` LUT classifier)
- `std.path` — portable host-OS-aware path manipulation (`isWinHost`, `isAbsPath`, `pathJoin`, `pathDirname`, `pathBasename`, `pathStem`, `pathWithExt`, `isSepByte`, `hasDrivePrefix`, `trimTrailingSlashStyle`; zero `extern` declarations)
- `std.char` — deprecated compatibility shim; ASCII/byte classification predicates now live in `std.str`
- `std.bytes` — unified growable bounds-checked GC-managed mutable byte buffer & string builder (`Bytes`, `Eq`/`Len` instances, `bytesNew`, `bytesWithCap`, `bytesZeroed`, `bytesLen`, `bytesClear`, `bytesGet`, `bytesSet`, `bytesPushByte`, `bytesPushChar`, `bytesPushStr`, `bytesPushLine`, `bytesPushInt`, `bytesPushBytes`, `bytesPushSlice`, `bytesPushPtr`, `bytesCopy`, `bytesSlice`, `bytesFromString`, `bytesToString`, `bytesSliceToString`, `bytesWithPtr`)
- `std.buf` — deprecated compatibility alias for `std.bytes` (`type StringBuf = Bytes`; prefer `std.bytes` in new code)
- `std.str` — string, ASCII/byte classification (`isDigitByte`, `isUpperByte`, `isLowerByte`, `isAlphaByte`, `isAlphaNumByte`, `isIdentStartByte`, `isIdentContByte`, `isSpaceByte`, `isDigit`, `isAlpha`, `isSpace`), and numeric utilities (`intToStr`, `i32ToStr`, round-trip `floatToStr`, overflow-checked `parseInt` / `parseInt32`, `parseFloat`, `strJoin`, `strSplitChar`, `strStartsWith`, `strEndsWith`, `strIndexOfByte`, ...)
- `std.show` — `Show a` concept (`show: a -> String`) with instances for `Int`, `Int32`, `Float`, `Float32`, `Bool`, `Char`, `String`, `Void`, `Option a`, `Result a e`, `List a`, `Vec a`, and `(a, b)`
- `std.len` — deprecated compatibility shim; `Len` (`len`, `isEmpty`) now lives in `std.control`
- `std.vec` — opaque growable `Vec a` (`vecNew`, `vecPush`, `vecLen`, `vecGetOr`, ...) and `Eq`/`Ord` instances
- `std.hash` — `Hash a : Eq a` and `hash(x)`, with instances for `String`, `Int`, `Int32`, `Char`, `Bool` and pairs of hashable keys. Equal keys must have equal hashes. The standard hashes are deterministic and non-cryptographic.
- `std.map` — opaque mutable hash tables `Map k v` and `Interner`. `mapNew` and `mapClear` leave the table unallocated until the next insert. `mapWithCapacity(n)` reserves room for `n` entries, subject to the target runtime’s address space. Use `mapGet`, `mapContains`, `mapInsert`, `mapRemove`, `mapClear`, `mapLen` and `mapIsEmpty`. `mapEntries`, `mapKeys` and `mapValues` return `Vec` snapshots in unspecified order. (Import `Hash`/`hash` from `std.hash`.)
- `std.conc` — unified concurrency module consolidating `Task` futures & data-parallel combinators (`spawn`, `await`, `isReady`, `numCpu`, `par`, `waitAll`, `parMap`, `waitAny`, `parFor`, `parRange`), M:N stackful fibers (`Fiber`, `fiberSpawn`, `fiberAwait`, `fiberIsReady`, `fiberWaitAll`, `fiberToTask`, `fiberYield`, `isInFiber`, `FiberStats`, `fiberStats`), structured cancellation & scopes (`WaitResult` (`Completed`, `Cancelled`), `CancelSource`, `CancelToken`, `cancelSourceNew`, `cancelSourceWithTimeout`, `cancelChild`, `cancelToken`, `cancel`, `cancelClose`, `isCancelled`, `waitCancelled`, `withCancel`, `currentCancelToken`, `isCurrentCancelled`, `sleepMsCancel`, `mvarTakeCancel`, `mvarPutCancel`, `mvarReadCancel`, `chanSendCancel`, `chanRecvCancel`, `awaitCancel`, `fiberAwaitCancel`, `FiberScope`, `fiberScope`, `fiberScopeWithCancel`, `fiberScopeWithTimeout`, `scopeSpawn`, `scopeToken`, `scopeCancel`), shared-memory sync (`AtomicInt`, `MVar`, `Chan`), and thread-pinned sequential actors (`actorSpawn`, `actorCall`, `actorAsk`, `actorSend`, `actorStop`)
- `std.sync` — deprecated compatibility shim; use `std.conc`
- `std.task` — deprecated compatibility shim; use `std.conc` (and `sys.time.sleepMs`)
- `std.actor` — deprecated compatibility shim; use `std.conc`
- `std.rand` — portable pure-functional PRNG (SplitMix64) & entropy seeding (`Rng`, `fromSeed`, `fromEntropy`, `nextI64`, `nextInt`, `nextRange`, `nextBool`, `nextFloat`; zero `extern` declarations)
- `std.math` — floating-point math (`sin`, `cos`, `acos`, `atan2`, `exp`, `log`, `sqrt`, `tanh`, `pow`, `abs`, `floor`, `ceil`, `fma` and `*F32` variants)
- `std.generic` — unified structural Generic deriving (`Unit`, `Prod a b`, `Sum a b` (`InL`/`InR`), `Field l a`, `Ctor l a`, `Datatype l a`, `CStruct l a`, `Proxy a`, `withField`/`fieldName`/`withCtor`/`ctorName`/`labelName` with compile-time `KnownLabel l`, `proxyOf`/`proxyField*`/`proxyCtor*`/`proxyDatatype*`/`proxyCStruct*`/`proxyProd*`/`proxySum*`, plus `Eq`/`Ord` Generic instances)
- `std.codec` — format-agnostic `Value` (`VNull`, `VBool`, `VInt`, `VFloat`, `VStr`, `VArr`, `VObj`), `DecodeErr`, `Encode`, and opaque first-class `Decoder` combinators (JSON and TOML are external packages `github.com/sidra-lang/json.sdr` and `github.com/sidra-lang/toml.sdr` built on `parsec`)
- `std.sha256` — SHA-256 hashing
- `std.bench` — microbenchmarking (polymorphic `blackBox`, `blackBoxBarrier`, `BenchConfig`, `BenchStats`, `measure`, `bench`, `benchWith`, `benchGroup`, `formatStatsText`, `formatStatsJson`, `formatStatsJsonInFile`)

### `sys.*`
- `sys.io` — stdout/stderr/stdin (`print`, `writeChar`, `eprint`, `eprintLn`, `readLine`, `readStdin`, `readStdinAll`) plus portable non-blocking I/O ADTs (`IoError` (`IoBrokenPipe`, `IoConnReset`, `IoConnRefused`, `IoTimedOut`, `IoClosed`, `IoInvalidArg`, `IoCancelled`, `IoOs`), `TryIo a` (`Ready`, `WouldBlock`, `IoErr`), `ioErrorToString`, `ioErrorFromRaw`, `tryIoIsWouldBlock`, `tryIoToResult`)
- `sys.fs` — files, directories, atomic writes, permissions/mtime/size, binary `Bytes` I/O, and opaque `$Scoped` zero-copy `Mmap` (`readFile`/`readFileBytes` returning `Err` on open/read I/O error, `writeFile`, `writeFileBytes`, `writeFileAtomic`, `writeFileAtomicMode`, `renameFile`, `chmod`, `fileMtimeMs`, `fileSize`, `fileExists`, `isDir`, `mkdirAll`, `readDir`, `removeFile`/`removeDir`/`removeDirAll` returning `Result Void String`, `withMmap`, `mmapLen`, `mmapByteAt`, `mmapReadBytes`, `mmapSliceToString`)
- `sys.env` — CLI args and env vars (`argCount`, `argAt`, `getEnv`)
- `sys.proc` — structured subprocesses, Fiber-aware Netpoller pipes (`Pollable` `Pipe`, `pipeTryReadBytes`, `pipeTryWriteBytes`, `pipeReadBytes`, `pipeWriteBytes`, `pipeRead`, `pipeReadAll`, `pipeWrite`, `pipeClose`), timeouts, signals, and decoded-exit-code shell execution (`Command`, `command`, `spawn`, `run`, `runCapture`, `runTimeout`, `Child`, `childPid`, `childStdin`, `childStdout`, `childStderr`, `childWait`, `childWaitTimeout`, `childTryWait`, `childSignal`, `exit`, `shell`)
- `sys.time` — monotonic/wall clock and fiber-aware sleep (`nowMs`, `monotonicMs`, `monotonicNanos`, `sleepMs`)
- `sys.poll` — cross-platform readiness event multiplexer (`epoll`/`eventfd` on Linux, `kqueue`/`EVFILT_USER` on macOS/iOS/BSD, IOCP + `IOCTL_AFD_POLL` & overlapped pipe IOCP on Windows via on-demand `sdr_os_poll`; single active `Poller` per managed `sys.net` socket, and permanent single-`Poller` IOCP binding per open `sys.proc` pipe on Windows — re-registering on the same `Poller` after `pollerRemove` succeeds, while migrating to another `Poller` or registering mismatched-only direction returns `IoInvalidArg`): `Poller`, `Send`-safe coalescing `Waker`, `PollSource` (`pollSourceFromNetHandle`, `pollSourceFromRawSocket`, `pollSourceFromRawFd`, `pollSourceFromPipeHandle`), `PollToken` (`Eq`/`Hash`/`Ord`, `pollTokenValue`), `TriggerMode` (`Edge`, `Oneshot`, `Level`), `Interest` (`interestRead`, `interestWrite`, `interestReadWrite`, `interestWithMode`), `PollTimeout` (`BlockForever`, `NonBlocking`, `AfterMs`), `PollEvent`, pre-allocated `PollEvents` (`pollEventsMaxCap`, `pollEventsNew`, `pollEventsCap`, `pollEventAt`, `pollEventsForEach`), `Pollable` concept, and `pollerNew`, `pollerClose`, `withPoller`, `pollerWaker`, `wake`, `pollerRegister`, `pollerModify`, `pollerRemove`, `pollWait`
- `sys.net` — blocking-safe, fiber-aware (uncolored async via Netpoller & bounded async DNS offload), and non-blocking TCP & UDP sockets (`TcpListener`, `TcpStream`, `UdpSocket` with `Pollable` instances, `UdpAddr`, `TcpShutdown` (`ShutdownRead`, `ShutdownWrite`, `ShutdownBoth`), `tcpListen`, `tcpLocalPort`, `tcpAccept`, `tcpConnect`, `tcpConnectTimeout`, `resolveHost`, `tcpReadBytes`, `tcpPeekBytes`, `tcpReadExactBytes`, `tcpWriteBytes`, `tcpRead`, `tcpWrite`, `tcpSetReadTimeout`, `tcpSetWriteTimeout`, `tcpSetNoDelay`, `tcpShutdown`, `tcpClose`, `tcpCloseListener`, `tcpSetNonBlocking`, `tcpListenerSetNonBlocking`, `tcpTryAccept`, `tcpTryReadBytes`, `tcpTryReadBytesAt`, `tcpTryWriteBytes`, `tcpTryWriteBytesAt`, `tcpConnectNonBlocking`, `tcpTakeError`, `udpBind`, `udpLocalPort`, `udpConnect`, `udpClose`, `udpSetReadTimeout`, `udpSetWriteTimeout`, `udpSetNonBlocking`, `udpSetBroadcast`, `udpTryRecvFromBytes`, `udpTryRecvBytes`, `udpTrySendToBytes`, `udpTrySendBytes`, `udpRecvFromBytes`, `udpRecvBytes`, `udpSendToBytes`, `udpSendBytes`, `udpRecvFrom`, `udpSendTo`; deprecated raw-`Ptr` variants: `tcpReadPtr`, `tcpPeekPtr`, `tcpReadExactPtr`, `tcpWritePtr`)
- `sys.ffi` — dynamic library loading and unified raw/foreign/scoped pointer interop (`dlOpen`, `dlOpenSelf`, `dlSym`, `dlSymDefault`, `dlClose`, `ptrFromInt`, `ptrToStrOpt`, `toInt`, `ptrSize`, `allocBytes`, `toString`, `sliceToString`, `foreignAlloc`, `foreignNew`, `foreignBorrowed`, `fnPtrTyped`, `fnPtrRaw`, `withForeign`, `withStack`, plus `RawPtr p` concept unified across `Ptr` and `ScopedPtr` (borrow `ForeignPtr` via `withForeign`): `offset`, `byteAt`, `setByte`, `readI8`, `readU16Le`, `readI32Le`, `readU32Le`, `readI64Le`, `readF32Le` (`Float32`), `readF64Le`, `writeU16Le`, `writeI32Le`, `writeU32Le`, `writeI64Le`, `writeF32Le` (`Float32`), `writeF64Le`, `copyBytes`, `fillBytes`, `zeroBytes`, `copyFromStr`)
- `sys.gc` — typed GC-rooted handles (`GCHandle a`) and heap telemetry/tuning (`pin`, `deref`, `tryDeref`, `unpin`, `isValid`, `raw`, `trim`, `setThresholds`, `heapLiveBytes`, `externalLiveBytes`)

---

## 6. Package Manifest (`sidra.toml`)

```toml
name = "my_app"
version = "0.1.0"
# entry = "src/main.sdr"   # optional; defaults to src/main.sdr or src/<name>.sdr
# src_dir = "src"
# benches = ["benches/bench_core.sdr"]  # optional; defaults to benches/*.sdr or bench_* in src/

[deps]
crema = { git = "github.com/sidra-lang/crema", version = "0.1.0" }
local_lib = { path = "../local_lib" }
# `sidra add` may emit `url_encoding = "pct"` on percent-encoded `file://` Git deps to disambiguate them from legacy unencoded v1 `file://` entries.

[target.native]
c_sources  = ["native/shim.c"]
c_flags    = ["-O2"]
link_flags = ["-lm"]
exports    = ["app_init"]
owns_main  = false
strip      = false      # true strips symbol tables on non-debug native builds (same as --strip)

# Conditional native compilation rules (os, tool, pkg_config, compiler, defines)
[[target.native.when]]
tool      = "nvcc"
compiler  = "nvcc"
c_sources = ["native/kernel.cu"]
defines   = ["USE_CUDA=1"]

[target.wasm-gc]
exports      = ["add", "parseDoc"]
web_assets   = ["host/web/index.html"]
dts          = true       # emit companion .d.ts alongside .wasm + .mjs glue (default: true)
owns_main    = false      # true skips auto-invoking main() in companion .mjs glue

[target.js]
exports      = ["add", "parseDoc"]
web_assets   = ["host/web/index.html"]
dts          = true       # emit companion .d.ts TypeScript declarations (default: true)
owns_main    = false      # true skips auto-invoking main() on module import

# Native Apple `.app` / `.appex` bundle targets (`macos-app`, `ios-app`, `ios-sim-app`)
[target.macos]
bundle_id    = "com.example.myapp"
bundle_name  = "MyApp"
min_os       = "14.0"
frameworks   = ["Cocoa", "QuartzCore"]
lsui_element = false
strip        = false
codesign     = "-"

[target.ios]
bundle_id       = "com.example.myapp"
bundle_name     = "MyApp"
min_os          = "16.0"
frameworks      = ["UIKit", "Foundation", "QuartzCore"]
is_extension    = false          # true => builds `.appex` with `-fapplication-extension -e _NSExtensionMain`
extension_point = "com.apple.keyboard-service"
principal_class = "MyViewCtrl"   # used when `is_extension = true`
strip           = false
codesign        = "-"

# Conditional iOS rules distinguish device (`iphoneos`) vs Simulator (`iphonesimulator`),
# and path flags (`-I`, `-L`, `-F`, static `.a`) expand `$SIDRA_HOME` / `$HOME` / `~/`.
[[target.ios.when]]
sdk        = "iphoneos"
c_flags    = ["-I$SIDRA_HOME/deps/openssl-ios/iphoneos/include"]
link_flags = ["-L$SIDRA_HOME/deps/openssl-ios/iphoneos/lib", "-lssl", "-lcrypto"]

[[target.ios.when]]
sdk        = "iphonesimulator"
c_flags    = ["-I$SIDRA_HOME/deps/openssl-ios/iphonesimulator/include"]
link_flags = ["-L$SIDRA_HOME/deps/openssl-ios/iphonesimulator/lib", "-lssl", "-lcrypto"]
```
- `sidra add` and `sidra remove` resolve and fetch the proposed dependency graph before replacing `sidra.toml`. A resolution or fetch error leaves both `sidra.toml` and `sidra.lock` unchanged. Local dependencies that point back to the root use the proposed graph. A package cycle is allowed when the imported modules are acyclic. For example, a dependency importing `app.number` from the root package `app` reads `src/app.sdr`, independent of the program or test entry file. Imports of the same root submodule share its type definitions and global state, including imports through a dependency.
- In package `app`, a short import such as `use model.number` searches `src/model.sdr` before `src/app/model.sdr`. For tests, `tests/model.sdr` takes precedence over both. Use `app.model.number` to explicitly select the library module.
- Package edits and lock updates follow existing file symlinks and reject dangling links before writing. Removing the last Git dependency clears stale entries in an existing lockfile. A local-only graph needs no new lockfile.
- Local overrides without touching `sidra.toml` or `sidra.lock`: put `[overrides]` or machine-local `[target.macos]` / `[target.ios]` / `[target.native]` settings (e.g. local `codesign` identity) in an untracked `sidra.local.toml`.
- **Windows (`x86_64-pc-windows-msvc`)**: Native Windows builds use LLVM/Clang + LLD + MSVC UCRT (`make runtime bootstrap && make test` under Git Bash / MSYS2 with `clang`, `llvm-ar`, and GNU `make`), emit `.exe` binaries automatically, link `-lws2_32 -lbcrypt`, and support full UTF-8 paths/argv/env, Win64 C ABI, Winsock2 TCP, Job Object process groups, and `.zip` release bundles (`make dist`).

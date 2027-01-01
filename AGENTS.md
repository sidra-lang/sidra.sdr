# AGENTS.md — Compiler & Language Maintenance Rules (`sidra.sdr`)

This repository is the self-hosting Sidra compiler, standard library, and package manager.
Because Sidra is a custom language not present in LLM pretraining corpora, **keeping machine-readable documentation and compiler diagnostics in sync with the language is a mandatory invariant**, not an afterthought.

## Branch, Worktree & Pull Request Workflow (No Direct Push to `main`)

`main` is protected on GitHub and gated by 4 Linux core CI checks (`Bootstrap & Test (linux-x86_64)`, `Bootstrap & Test (linux-arm64)`, `Sanitizers (ASan+UBSan & TSan)`, and `Lean 4 Formal Proofs & Translation Validation`). On `pull_request` (including `labeled`), `scripts/ci_classify.py` tiers lanes fail-closed by changed paths (with strict required-check gates when skipped, hermetic Stage-2/CGU/Z3/package caching via `.github/actions/{setup-toolchain,build-sidra}` with `stage2.ll` artifact reuse, 3-way Linux x64 full sharding + `SIDRA_TEST_SUBSET=platform` on PR arm64/Windows/macOS via `SIDRA_TEST_SHARD`, B4/B5 SMT mutant/`_run_d2` tiering, B6 Lean self-hosted TV tiering, 3-shard Linux Ecosystem reusing `sidra-stage2-linux-x86_64` with zero duplicate compiler build, and `Ecosystem (macos-arm64)` when labeled `run-macos` on ecosystem paths or `run-all`). `push` to `main` runs full Linux x64/arm64, Lean 4 (full), Sanitizers, SMT (full), Windows (full), and Linux Ecosystem (reusing `sidra-stage2-linux-x86_64`); daily `schedule` (02:30 / 03:00 UTC) and `workflow_dispatch` run full 4-platform coverage including `darwin-arm64` and `Ecosystem (macos-arm64)`; PR opt-in labels (`run-all`, `run-formal`, `run-sanitizers`, `run-verify`, `run-windows`, `run-macos`, `run-ecosystem`) trigger the corresponding lanes immediately on label attach. For fast local compiler iteration, use `make dev` (1-stage `-O1` build to `build/sidra`); keep full 3-stage fixed-point verification (`make runtime bootstrap`) before PR/install.

1. **Never edit or commit on `main` in the shared `~/code/sidra.sdr` checkout**:
   - Keep `~/code/sidra.sdr` strictly on clean `main` (used only to `git pull --ff-only` and roll `~/.sidra` via `make install-fast` right after syntax/IR PRs land, or `make runtime bootstrap && make install` for full 3-stage releases). Both `install` and `install-fast` use atomic `cp ... .new && mv -f` replacement so concurrent worktrees invoking `~/.sidra/bin/sidra` never trigger macOS arm64 code-signature invalidation.
   - Always create an isolated `git worktree` in your session workspace on a feature/fix branch (`git -C ~/code/sidra.sdr worktree add -b <type>/<topic> <workspace>/sidra-wt origin/main`).
2. **Open a Pull Request & wait for all required CI checks before merging**:
   - Push your branch (`git push -u origin <branch>`), open a PR with `gh pr create`, and enable auto-merge (`gh pr merge --squash --auto --delete-branch`) or merge only after all required checks succeed.
   - Never bypass branch protection or push directly to `main`.

## Fast Local Iteration Loop vs. Heavy Verification

Separate day-to-day compiler iteration from heavy release/review gates so multi-agent parallel worktrees stay fast without sacrificing soundness:

1. **Fast Local Iteration Loop** (inner edit-build-verify cycle in a worktree):
   - **Build**: `make dev` (1-stage `-O1` incremental build to `build/sidra` using `HOST_SIDRA` + global CGU/frontend CAS). Right after a syntax/IR PR merges to `main`, run `git -C ~/code/sidra.sdr pull --ff-only && make -C ~/code/sidra.sdr install-fast` so all sibling worktrees immediately reuse the updated `HOST_SIDRA` instead of falling back to `stage0`.
   - **Check**: `./build/sidra check` (reuses cross-worktree `.sdri` CAS rings).
   - **Verify (fast CAS-backed loop)**: `./build/sidra verify --fn <kernel> ...` for single-kernel iteration, or `./build/sidra verify --check-wired .` for whole-project verification + 0-CFA wiring checks. Because each function resets its SMT symbol counter at emission time and hashes the raw pruned SMT-LIB2 bytes directly (`sidra-verify-v2`), unchanged functions across *any* `sidra` binary hash, worktree, unrelated edit, or `--timeout` reuse cached `unsat` proofs from the global verify CAS (`$XDG_CACHE_HOME/sidra/verify` or `$SIDRA_CACHE_DIR/verify`) with zero Z3 `check-sat` solves on hit (probing `--version` once per unique solver path per `SolverSession`; obligations that previously fell back from `unknown` `QF_BV` to `QF_NIA` still re-attempt `QF_BV` before hitting the cached `QF_NIA` proof).
   - **Targeted probes**: prefer `sidra test [--filter ...]`, `sidra compiletest [--filter ...]`, and `sidra verify --batch` / `python3 tests/test_verify.py` over ad-hoc shell wrappers (see **Testing Policy** below).
2. **Heavy Verification & Independent Review** (pre-PR / CI / release gates):
   - **Cold & mutant checks**: Run targeted `sidra verify --no-cache` and negative mutant tests on every added/modified `verified def` kernel and `--protocol --induction` suite to verify real Z3 refutation without cache reuse.
   - **Docs & bundles**: `make stdlib-bundle && make check-docs`.
   - **Full 3-stage fixed-point bootstrap & suite**: `make runtime bootstrap && make test` (and full CI matrix on PR before merge).

## Testing Policy (Pure Sidra First — No Ad-Hoc `.sh` Scripts)

All new tests and regressions MUST use the built-in pure-Sidra test infrastructure by default:

1. **Unit, semantic, runtime, and stdlib regressions** → write `.sdr` tests and run `sidra test [--filter ...]` (reuses pre-warmed shared `.sdrbuild`/CGU `.o` caches, runs isolated child processes in parallel, and auto-discovers `def test_*(): Void` functions).
2. **Compiler diagnostics, IR, compile-fail, and end-to-end cases** → add declarative `tests/cases/**/*.sdr` fixtures and run `sidra compiletest [--filter ...]` (in-process multi-threaded execution for `check`/`check-fail`, automatic fallback for `run`/`build-fail`/`ir`/`verify-*`).
3. **Contract verification and cold Z3 negative mutants** → use `sidra verify --batch` and register kernels/mutants in `tests/test_verify.py`.
4. **No ad-hoc `tests/*.sh` wrappers (hard rule)**: New PRs **must not** add `tests/*.sh` scripts for ordinary semantic, IR, diagnostic, or negative-mutant regressions. A `.sh` test script is permitted **only** when the test genuinely requires multi-process orchestration, environment-variable matrices, OS signals, sanitizers, or cross-toolchain glue that `sidra test`, `sidra compiletest`, and `tests/test_verify.py` cannot express — and the script must document that reason in a header comment.

## PR Review Anti-Patching Discipline & Pre-Review Invariant Checklist

1. **Scope Fence**:
   - Lock a one-sentence **In-Scope** / **Out-of-Scope** contract for every PR.
   - During review, separate PR-introduced regressions or core defects (**P1 blocking**) from pre-existing `main` baseline issues or extension boundaries (**follow-up, non-blocking**).
2. **No Duplicate Logic & Patch Ceiling (Round 2 Circuit Breaker)**:
   - Never hand-roll a parallel second implementation in another layer when fixing review findings (e.g., duplicating Core layout/size computation or writing a parallel pre-elimination recursor in the frontend/inference layer); always reuse the single source of truth.
   - If a single review fix requires adding **>150 lines of new mechanism**, introducing a lossy abstraction layer, or modifying modules outside the PR's declared scope, **stop and report the architectural fork** instead of forcing a commit.
   - If a PR is still not approved after **Round 2** review, pause to re-evaluate the abstraction or split the PR; never enter a mechanical Round 3+ patching loop.
3. **Pre-Round-1 Compiler Invariant Checklist**:
   - Before requesting Round 1 review on any PR touching the type system, concepts, evaluation/monomorphization, layout, incremental cache, or `verify`, add paired regression tests covering:
     1. **Declaration / field / instance order independence** (swapping two fields or two instance declarations yields identical results).
     2. **DAG sharing & non-regular recursion complexity** (deep diamond DAGs remain linear; non-regular recursion enforces a unified budget guard *before* expansion).
     3. **Explicit negative instances & user-defined shadowing** (e.g., `!Pod Void`, user-defined types/functions shadowing existing names).
     4. **Concurrency & incremental cache consistency** (`SIDRA_JOBS=1` vs. `SIDRA_JOBS=4` and cross-module `.sdri` cache hits match).
     5. **Cross-mode semantic consistency** (`check`, `-e`, and `verify` agree with Core semantics as the single source of truth).
4. **Proof-Driven Development (PDD) & Verify-First Mandatory Policy**:
   - **PDD standard workflow**: Before writing or modifying any effectful pass, IR emitter, or host glue, **first** write the pure contract kernel (`verified def` / `--protocol --induction` / `--bound-adt D` / `--equiv fast=spec`) and prove it with `sidra verify` (including vacuity and negative mutant checks); **then** implement the thin host layer around the proven kernel as the single source of truth.
   - **No detached paper protocols (`verify/*_protocol.sdr`)**: **Never** write standalone toy/paper `verify/*_protocol.sdr` models disconnected from production transition functions. `--protocol` files MUST directly `use` and inductively prove the actual `verified def` transition kernels invoked on production hot paths; concurrent interleavings, lock ordering, and C/LLVM atomic memory orders that `sidra verify` cannot directly drive must be secured by simple single-lock designs plus ASan/TSan stress suites rather than synthetic paper models.
   - **Safety-critical explicit match discipline**: On safety-critical closed ADT / `Type` / `Pattern` traversals, explicitly enumerate every constructor variant rather than using a top-level `_` or bare-variable catch-all so newly added variants cannot be silently swallowed (pattern exhaustiveness checking is enabled by default on every `match`).
   - **Review-to-Verify closed loop**: Whenever Code Review catches a decidable correctness or soundness bug, add a `verified def` / `--protocol` / `--bound-adt` proof covering it (or strengthen `sidra verify` itself if it exposed a verifier capability gap) — never patch host glue alone.
   - **5 Mandatory Verify-First Trigger Categories** (even when the outer function performs side effects, mutations, or LLVM IR emission, extract the pure decision / arithmetic kernel into a standalone `verified def` wired into production and pass `sidra verify --check-wired .` — automatically discovered and verified with zero orphan kernels; pass `--freestanding` for freestanding runtime code):
     1. **Layout / alignment / index offset**: `alignUp`, `Simd`/tagged-union sizes, header/payload offsets, slice/bitmap indices.
     2. **Arithmetic / bitwise / overflow bounds**: signed/unsigned wraparound, `i64Min`/`-1` edges, division/remainder guards, loop finite-step bounds, ID/capacity allocators.
     3. **ABI / type-classification decision matrices**: C ABI Import/Export/Callback legality, atomic op/ordering eligibility, scalar/newtype unwrapping classifications, explicit variant decision tables.
     4. **State machines / cache invalidation / multi-phase ordering**: container facts invalidation, fresh-alloc write-barrier elimination, multi-phase eval-before-unbox ordering — model as pure transition kernels and prove unboundedly with `sidra verify --protocol --induction` (include vacuity checks and negative mutation tests).
     5. **Recursive ADT traversals & fast-path vs. spec equivalence**: recursive `Type`/`Pattern`/AST traversals (`sidra verify --bound-adt D`) and incremental/fused/optimized kernels vs. canonical reference implementations (`sidra verify --equiv fast=spec`).
   - Thin IO / FFI / glue wrappers with no decision logic do not need artificial contracts.

## Mandatory Sync Rules When Changing Language Features

Whenever you modify any language-facing surface:
- **Syntax / Lexer / Parser** (`src/lexer.sdr`, `src/parser.sdr`, `src/ast.sdr`)
- **Type System / Concepts / Deriving / Ownership / Concurrency** (`src/infer.sdr`, `src/infer/*.sdr`, `src/core.sdr`, `src/core/*.sdr`, `src/loader.sdr`)
- **CLI / Package Manifest** (`src/sidra.sdr`, `src/pkg.sdr`)
- **Standard Library** (`stdlib/std/*.sdr`, `stdlib/sys/*.sdr`)

You **MUST** in the same commit / PR:
1. **Update `AGENT_GUIDE.md`**:
   - Reflect new/changed syntax, semantics, CLI subcommands, `sidra.toml` fields, or stdlib modules.
   - Add any new common pitfall to the **Top LLM Pitfalls** table if agents are likely to miswrite it.
2. **Keep `///` doc comments accurate** on public APIs in `stdlib/` (consumed directly by `sidra doc <module>`).
3. **Regenerate embedded bundles**:
   ```sh
   make stdlib-bundle
   ```
   This refreshes both `src/stdlib_bundle.sdr` (for `std.*`/`sys.*` + `sidra doc`) and `src/guide_bundle.sdr` (for `sidra guide`).
4. **Verify before finishing**:
   ```sh
   make check-docs
   make runtime bootstrap
   make test
   ```
   Also run `sidra check` (the built-in typechecker & linter) on modified/new `.sdr` code and resolve any `warning[deprecated]`, `warning[style]` (e.g. `Mk*` constructor prefix), or `warning[unused-result]` diagnostics before finishing.

## Enforcement

- `scripts/check_agent_docs.py` runs in `make check-docs`, `make test`, and GitHub Actions CI:
  - Verifies `src/stdlib_bundle.sdr` and `src/guide_bundle.sdr` are fresh and match `stdlib/` and `AGENT_GUIDE.md`.
  - Verifies every `stdlib/{std,sys}/*.sdr` module is registered in `scripts/gen_stdlib.py` and indexed in `AGENT_GUIDE.md`.
  - Verifies every CLI subcommand in `src/sidra.sdr` (`isSubcommandWord`) is documented in `printUsage()` and `AGENT_GUIDE.md`.
  - On Pull Requests (`--diff`), requires `AGENT_GUIDE.md` to be updated whenever language-surface files change, unless the commit/PR message explicitly contains `[docs-exempt]` for pure internal refactors or bugfixes with no user-visible change.
- `scripts/check_fmt.py` runs `sidra fmt --check` in `make fmt-check` and GitHub Actions CI (`test-linux-x86_64-shard` shard 1, gated by required check `Bootstrap & Test (linux-x86_64)`):
  - Covers `src/` (excluding auto-generated `src/{stdlib_bundle,guide_bundle,stdlib_sdri_bundle}.sdr`), `stdlib/`, `runtime/`, `verify/`, `tools/`, `scripts/`, `tests/suites/`, and top-level `tests/*.sdr`.
  - Excludes `tests/cases/` (negative/diagnostic fixtures and line-pinned assertions) and `tests/fixtures/`. Run `make fmt` (or `python3 scripts/check_fmt.py --write`) to auto-format.

## Sidra Taste (Idiom Iron Laws)

- **Prefer zero-overhead L1 `std.eff` over hand-threaded mutable `Ctx`**: Use `std.eff.{Emit, Fresh, Ask, State}` (`collectVec`/`collectList`, `withFresh`/`runFresh`, `runAsk`/`localAsk`, `runState`) instead of threading mutable god-context structs through helpers.
- **Closed ADTs + exhaustive `match`**: Model finite tags/states/opcodes as closed ADTs and match every constructor explicitly — no magic `Int`/string tags and no catch-all `_` swallowing new variants.
- **Clean module-scoped nouns & `for` loops**: Let module paths namespace types (avoid redundant module-prefix stutter like `ir.RoastInst` and never use `Mk*` constructor prefixes), and use `for (i = 0, acc = seed) { ... continue(...) }` / `for x in items { ... }` instead of `while` + `Cell` counters.

## State loops

Use `for (i = 0, acc = seed) { ... }` with a tail `continue(nextI, nextAcc)` for local induction variables and accumulators. Ordinary branches return the loop result. Reserve `for ()` for loops driven by external state, and `for pat in items` for traversal (`while` has been removed). Stage-0 bootstrap seeds are locked to immutable prebuilt GitHub Release archives in `bootstrap/stage0.json` (fetched and SHA-256 verified automatically to `build/stage0/` by `scripts/fetch_stage0.py`; override with `STAGE0=/path/to/sidra`). Refresh `bootstrap/stage0.json` via `make update-bootstrap BOOTSTRAP_TAG=vX.Y.Z` after cutting a release and verify a clean bootstrap from the new lockfile (`rm -rf build/stage0 && make runtime bootstrap`).

## Module Organization & Splitting Convention

- When splitting a large module, place its extracted submodules under a matching nested subdirectory (`foo.sdr` + `foo/bar.sdr`, imported as `foo.bar`, matching `src/infer.sdr` + `src/infer/*.sdr`, `src/codegen/wasmgc.sdr` + `src/codegen/wasmgc/*.sdr`, and `src/core/effects.sdr` + `src/core/effects/*.sdr`).
- Do **not** flatten submodules into underscore-prefixed sibling files (`foo_bar.sdr`) in the same directory.

## Compiler Diagnostics Convention

- Never introduce raw `at byte N` error messages in `lexer.sdr`, `parser.sdr`, or `infer.sdr`.
- Always route span-bearing errors through `diag.formatDiagAt` / `diag.formatSpanDiag` / `diag.formatSpanDiagHint` so errors emit compact 1D `file:line:col: error[kind]: ...` + `near:` + `line N:` + optional `hint:` (no 2D ASCII-art caret padding).

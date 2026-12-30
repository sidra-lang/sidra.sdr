<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/hero-light.svg">
    <img alt="Sidra — Clarity, all the way down." src="docs/assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://sidra-lang.github.io/">Website &amp; Playground</a> ·
  <a href="docs/SPEC.md">Language Spec</a> ·
  <a href="docs/GETTING_STARTED.md">Getting Started</a> ·
  <a href="docs/PACKAGES_AND_TARGETS.md">Packages &amp; Targets</a> ·
  <a href="AGENT_GUIDE.md">Agent Guide</a> ·
  <a href="formal/SPEC.md">Lean 4 Proofs</a> ·
  <a href="https://github.com/sidra-lang/benchmarks">Benchmarks</a>
</p>

---

**Sidra** (`.sdr`) is a self-hosting (~257k-LOC pure Sidra), statically typed functional-systems language with Hindley-Milner inference, direct-style ergonomics, tiered algebraic effects, SMT contract verification (`sidra verify`), Perceus reference counting with borrow inference and FBIP in-place reuse (zero STW pauses), scoped zero-copy `local` memory, compile-time race freedom with M:N stackful fibers, and a **Lean 4**–verified core—compiling via **LLVM 20** to `native`, `ios`, `ios-sim`, `macos-app`, `ios-app`, and `ios-sim-app`, as well as native WebAssembly GC (`--target wasm-gc`) and zero-dependency ES Module JavaScript + TypeScript `.d.ts` (`--target js`), with a built-in Git/MVS package manager.

<sub>Named after the Bourbon Sidra coffee varietal—prized not for dark-roast weight, but for transparency and a clean finish, with nothing muddy between origin and cup.</sub>

---

## Why Sidra?

Light as ML on the surface; exact to the metal underneath:

- **Direct-Style Ergonomics**: Linear control flow without monad boilerplate—`for (i = 0, acc = 0) { ... continue(...) }` state loops, `for x in xs` (`Iterable`/`Cursor`), `f"..."` string interpolation, lexical `boundary`/`exit`, LIFO `defer`, `?` error propagation, `??` coalescing, `let..else`, record updates (`{ ..base, field: val }`), explicit `use` imports, bare `instance` declarations, and operator overloading (`def (==)`).
- **Tiered Algebraic Effects**: Declare `effect` interfaces and handle them with `match ... { effect Op(...) -> ... }`. Compiles in three layers: L1 tail-resumptive Evidence Passing, L2 zero-heap abortive unwinding with `defer`, and L3 one-shot Fibers (native) / Selective CPS (`wasm-gc`, `js`, `eval`).
- **Hindley-Milner + Open Concepts**: Full type inference, algebraic data types, Maranget exhaustive pattern matching, `pub opaque data` boundaries, multi-parameter Concepts with functional dependencies, and zero-keyword structural `Generic` deriving (`data Shape { ... } : Eq, Ord`).
- **Compile-Time Race Freedom & M:N Fibers**: Coinductive `Send` checking and closure capture-mode constraints (`->[Send]`) govern M:N stackful fibers, structured `FiberScope` cancellation, `Task`s, `Actor`s, `MVar`/`Chan`, and portable `Simd n e` vectors (`std.conc`, with O(1)-stack list/conc primitives), plus deterministic virtual-clock simulation (`std.conc.sim`).
- **Perceus RC & Zero-Copy Scoped Regions**: Pure Perceus reference counting with interprocedural borrow inference, FBIP in-place reuse, a 4 MiB TLS slab allocator, bounded O(1)-stack deferred drops, incremental mutable-container cycle collection, and **zero STW pauses**—paired with static stack/scope allocation (`local Ptr`, `local stackBytes`, `local cell`, `local[m] T`, 2-phase escape analysis, `ScopeRegion`) and `ForeignPtr` for deterministic zero-copy FFI/scratch lifetimes.
- **Zero-Server Package Manager**: Dependencies are addressed by Git URL (or `$SIDRA_INDEX`), resolved deterministically with **Minimal Version Selection (MVS)**, and pinned by SHA-256 in `sidra.lock`.
- **Agent-Native Tooling**: Built-in `sidra guide`, `sidra doc` (text/JSON/HTML), `sidra check --json`, `sidra fmt`, `sidra repl`, `sidra lsp`, and compact 1D diagnostics (`file:line:col: error[kind]: ...`).
- **Machine-Checked Core & In-Place Z3 Proofs**: All 22 `CoreSidra` modules in **Lean 4** (`v4.36.0`, `formal/`) prove type safety, data-race freedom, exhaustiveness, stack-escape safety, `Send × local` scoped regions, pointer-mask/memory invariants, VCG soundness & `--verified-opt` elision (`VCG.lean`), higher-order optimization & positional loop specialization (`OptSoundness.lean`), model-level Core IR rewrite soundness & red-line counterexamples under explicit preconditions (`PassSoundness.lean`), and freestanding layout / 64-bit unsigned VM & budget arithmetic (`FreestandingLayout.lean`) with **zero `sorry`s**, alongside over 1,000 in-place `verified def` kernels proved by Z3/Bitwuzla (**500+ functions / 1,070+ Z3 obligations** in `src/`, 144 in `runtime/src/`, and 350 across `stdlib/`).

---

## Quick Taste

```sidra
use std.eff.{Fail, runFail}
use std.str.{floatToStr, intToStr}

pub data Shape {
    Circle(Float),
    Rect { w: Float, h: Float },
} : Eq

pub verified def clamp(x: Int, lo: Int, hi: Int): Int
    requires lo <= hi
    ensures r -> r >= lo && r <= hi
= if (x < lo) lo else if (x > hi) hi else x

def area(s: Shape): Float / Fail String = match s {
    Circle(r) if (r < 0.0) -> Fail.fail("negative radius"),
    Circle(r) -> 3.141592653589793 * r * r,
    Rect { w, h } -> w * h,
}

def main(): Void = {
    let shapes = [Circle(2.0), Rect { w: 3.0, h: 4.0 }];
    for s in shapes {
        match runFail(() -> area(s)) {
            Ok(v) -> printLn("area = " + floatToStr(v)),
            Err(e) -> printLn("error = " + e),
        }
    };
    printLn("clamped = " + intToStr(clamp(42, 0, 10)))
}
```

Or run standalone scripts directly without a `sidra.toml`:

```sh
sidra eval 'printLn("Hello, Sidra!")'
sidra run hello.sdr
```

---

## Documentation

The official website, guides, API reference, and live playground are published at [**sidra-lang.github.io**](https://sidra-lang.github.io/).

| Document | Description |
| --- | --- |
| [**Language Specification**](docs/SPEC.md) | Complete normative reference for syntax, types, algebraic effects, Concepts, `local` scoped regions, `Send` concurrency, FFI, and `sidra.toml` |
| [**Getting Started**](docs/GETTING_STARTED.md) | Installation, script mode, projects, and a hands-on tour of Sidra |
| [**Packages & Targets**](docs/PACKAGES_AND_TARGETS.md) | Decentralized Git/MVS packages, `sidra.local.toml`, `[[target.native.when]]`, `wasm-gc`, `js`, `ios`/`ios-sim`, and Apple `.app`/`.appex` bundles |
| [**Debugging Guide**](docs/DEBUGGING.md) | DWARF debug builds (`-g`), LLDB formatters (`sidra_lldb.py`), GDB, and VS Code CodeLLDB setup |
| [**Agent Quick Reference**](AGENT_GUIDE.md) | Compact syntax, pitfalls, and `std.*`/`sys.*` index (also built into `sidra guide`) |
| [**Formal Semantics (`formal/`)**](formal/SPEC.md) | Machine-checked Lean 4 proofs of Core Sidra & `--dump-core` validation |
| [**Benchmark Suites (`benchmarks`)**](https://github.com/sidra-lang/benchmarks) | Reproducible cross-language benchmarks (`grace-toml-yaml/`, `blood-effects/`) vs Grace, Blood, ripgrep & jq |

---

## Compiler Architecture

`sidra.sdr` implements the complete compiler pipeline and package manager in pure Sidra (`src/`), linked with a 15-module pure Sidra `--freestanding` Perceus RC runtime (`runtime/src/`), a minimal C Core PAL (`runtime/sdr_pal.c`), and on-demand OS static archive units (`runtime/sdr_os_{fs,net,poll,proc}.c`):

| Module | Responsibility |
| --- | --- |
| `src/ast.sdr` | Core AST, Hindley-Milner `Type`/`Scheme`, patterns, module items, effect rows, and 15-level operator precedence |
| `src/lexer.sdr` | Linear-time tokenizer with `hadNewline` tracking, shebang skipping, block comments, `f"..."` interpolation, escapes, and symbolic ops |
| `src/parser.sdr` | `parsec`-based parser, state `for (...)` & `for..in`, `boundary`/`exit`, `defer`, `effect`, `Cell` sugar (`cell`/`@`/`<-`), destructuring `let..else`, `??`, script mode, and `?` desugaring |
| `src/diag.sdr` | Compact 1D span diagnostics (`file:line:col: error[kind]: ...` + `near:` + `hint:`) |
| `src/loader.sdr` | Path-as-module explicit `use` loader, sibling umbrella modules, hermetic package scoping, and Orphan Rule checking |
| `src/infer.sdr` (`src/infer/`) | HM type inference, unification, open Concepts/Instances & default methods, `Generic` deriving, effect rows, `Send × local` mode checking, and Maranget exhaustiveness |
| `src/verify.sdr` (`src/verify/`, `src/smt.sdr`) | Z3/Bitwuzla-backed SMT static contract & safety verifier (`requires`/`ensures`/`invariant`/`decreases`/`modifies`/`assert`, `--protocol --induction`, `--equiv`, `--bound-adt`, `--float-model`, `--check-wired`, `--verified-opt`) |
| `src/builtins.sdr` | Shared compiler builtin & intrinsic registry |
| `src/core.sdr` (`src/core/`) | K-conversion, `core/boundary.sdr`, `core/effects.sdr` (L1/L2/L3-Fiber/L3-CPS lowering & `--report-effects`), lambda lifting, monomorphization, static Concept dispatch, HOF specialization, 2-phase escape analysis, FBIP reuse (`core/reuse.sdr`), and Perceus RC + borrow inference (`core/rc.sdr`) |
| `src/scope_region.sdr`, `src/unique_container.sdr` | Implicit scoped-region analysis and unique container ownership / packed-cell optimization passes |
| `src/codegen.sdr` (`src/codegen/{ir,intrinsics}.sdr`) | LP64 ABI layout calculator, Perceus RC descriptor tables, and LLVM 20 opaque-pointer IR (`.ll`) emitter |
| `src/codegen/wasmgc.sdr` (`src/codegen/wasmgc/`) | Core IR to native WebAssembly GC (`.wasm`) + companion `.mjs` / `.d.ts` emitter |
| `src/codegen/js.sdr` | Core IR to zero-dependency ES Module JavaScript (`.mjs`) and TypeScript `.d.ts` emitter |
| `src/pkg.sdr` | Zero-server Git/MVS package manager (`sidra.toml`, `sidra.local.toml`, `sidra.lock`), XDG build cache, and multi-target builder |
| `src/interp.sdr`, `src/repl.sdr` | Core IR interpreter powering fast `sidra eval` and interactive stateful `sidra repl` |
| `src/doc.sdr` (`src/doc/site.sdr`) | Built-in `sidra doc` signature & `///` doc-comment extractor, JSON metadata, and static HTML site generator |
| `src/fmt.sdr` | Built-in `sidra fmt` source formatter |
| `src/doctest.sdr` | Built-in `sidra test --doc` fenced doctest runner |
| `src/bench.sdr` | Built-in `sidra bench` microbenchmark discovery, harness synthesis, and text/`--json` runner |
| `src/lsp.sdr` (`src/lsp/`) | Built-in `sidra lsp` JSON-RPC 2.0 Language Server over stdio (diagnostics, hover with effect tiers, definition, references, rename, inlay hints, code actions, document symbols, completion) |
| `src/sidra.sdr` | Unified CLI driver (`init`, `add`, `remove`, `fetch`, `update`, `build`, `check`, `verify`, `run`, `eval`, `repl`, `test`, `bench`, `doc`, `fmt`, `cache`, `guide`, `lsp`, `version`) |
| `runtime/src/` (`15` modules) + `runtime/sdr_pal.c`, `runtime/sdr_os_{fs,net,poll,proc}.c` | Pure Sidra `--freestanding` Perceus RC (4 MiB TLS slab allocator, O(1)-stack deferred drop queue, incremental cycle collector, zero STW pauses), M:N fibers/actor, and `sys_fs` runtime (`libsidra_runtime.a`) layered over the minimal C Core PAL and on-demand OS archive units |

---

## Bootstrapping, Installation & Verification

Run the 3-stage bootstrap and verify the 4-way fixed point (`stage2.ll == stage3.ll`, `runtime.ll == runtime_stage2.ll`, `conc.ll == conc_stage2.ll`, and `sys_fs.ll == sys_fs_stage2.ll`). When `STAGE0` is omitted, `Makefile` compiles `bootstrap/stage0.ll.xz`, `bootstrap/stage0_runtime.ll.xz`, `bootstrap/stage0_conc.ll.xz`, and `bootstrap/stage0_sys_fs.ll.xz` into `build/sidra0` automatically:

```sh
make runtime bootstrap
```

Install the toolchain (`sidra`, `libsidra_runtime.a`) to `~/.sidra`:

```sh
make install
```

Run checks, tests, and Lean 4 formal verification:

```sh
make check-docs       # Verify AGENT_GUIDE.md, stdlib_bundle.sdr, guide_bundle.sdr, and CLI docs
make test             # End-to-end language & package manager test suite
make test-sanitizers  # ASan + UBSan & TSan runtime + generated LLVM IR stress suite
make verify-core      # Lean 4 zero-sorry proofs + full self-hosted compiler translation validation
```

Package a relocatable release archive (`dist/sidra-<version>-<os>-<arch>.tar.gz`, or `.zip` on Windows):

```sh
make dist VERSION=v0.9.0
```

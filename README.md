<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/hero-light.svg">
    <img alt="Sidra v0.12.0 — Clarity, all the way down." src="docs/assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://sidra-lang.github.io/">Website &amp; Playground</a> ·
  <a href="https://github.com/sidra-lang/sidra.sdr/releases/tag/v0.12.0">Release v0.12.0</a> ·
  <a href="docs/GETTING_STARTED.md">Getting Started</a> ·
  <a href="docs/SPEC.md">Language Spec</a> ·
  <a href="docs/PACKAGES_AND_TARGETS.md">Packages &amp; Targets</a> ·
  <a href="AGENT_GUIDE.md">Agent Guide</a> ·
  <a href="formal/SPEC.md">Lean 4 Proofs</a>
</p>

---

**Sidra** (`.sdr`) brings ML-level expressiveness and **compile-time Z3 contract proofs** (`sidra verify`) to systems and application code — without garbage-collection pauses, manual lifetime annotations, or `async`/`await` function coloring. Powered by **Perceus reference counting** (zero STW pauses), a **22-module zero-`sorry` Lean 4 core**, and dual **LLVM 20** + **self-hosted Roast native** backends (`--backend=native`), Sidra compiles one codebase to native macOS, Linux, and Windows binaries, macOS & iOS `.app` bundles, WebAssembly GC, and zero-dependency ES Module JavaScript.

<sub>Named after the Bourbon Sidra coffee varietal — prized for transparency and a clean finish, with nothing muddy between origin and cup.</sub>

---

## Install & Try

**Option A — Prebuilt Binary (Recommended)**: Download a **`v0.12.0`** archive (`darwin-arm64`, `darwin-x86_64`, `linux-x86_64`, `linux-arm64`, `windows-x86_64`) from [Releases](https://github.com/sidra-lang/sidra.sdr/releases/latest), extract `bin/` and `lib/` into `~/.sidra`, and add `~/.sidra/bin` to `PATH`.

**Option B — Build from Source** (requires `clang`, `llvm`, and `python3`; auto-fetches the SHA-256-verified Stage-0 binary locked in `bootstrap/stage0.json`, or pass `STAGE0=/path/to/sidra` with sibling `../lib/libsidra_runtime.a` or `STAGE0_RUNTIME=...` for offline builds):

```sh
git clone https://github.com/sidra-lang/sidra.sdr.git && cd sidra.sdr
make runtime bootstrap && make install
```

Verify your install and scaffold a project:

```sh
sidra --version
sidra eval 'printLn("Hello, Sidra!")'
sidra init hello && cd hello && sidra check && sidra verify && sidra run
```

---

## A Quick Taste

```sidra
effect Log { def log(msg: String): Void }

verified def clamp(x: Int, lo: Int, hi: Int): Int
  requires lo <= hi
  ensures r -> r >= lo && r <= hi
= if (x < lo) lo else if (x > hi) hi else x

def total(xs: List Int): Int / Log = {
  let ys = xs.map(d -> clamp(d, 14, 20));
  Log.log(f"{ys.len()} shots");
  ys.foldl(0, (a, b) -> a + b)
}

def main(): Void = {
  let g = match total([12, 16, 24]) {
    v -> v,
    effect Log.log(msg) -> { printLn(msg); resume(()) },
  };
  printLn(f"total {g}g")
}
```

```sh
$ sidra verify brew.sdr
VERIFIED: brew.sdr (1 functions, 1 obligations proved)
$ sidra build --backend=native -o brew brew.sdr && ./brew
3 shots
total 50g
```

---

## Why Sidra?

- **Pure Native Backend & LLVM 20**: `--backend=native` emits Mach-O (macOS/iOS/iOS-Simulator arm64 + `macos-app`/`ios-app`/`ios-sim-app` bundles), ELF64 (Linux arm64/x86_64), and PE/COFF (Windows x86_64) object code directly without LLVM IR or `clang -c`, featuring ARM64 NEON & x86_64 SSE2/SSSE3/SSE4.1 128-bit SIMD and full self-hosting. `--backend=llvm` remains default with `-O2`, ThinLTO, and `--cpu[=]<native|v3|v2|portable>`.
- **Perceus RC, Zero STW Pauses**: Pure-Sidra 4 MiB TLS slab allocator (`RcPage`), borrow inference, FBIP in-place reuse, static no-evacuation `RcRegionV2` 16 KiB bump slabs with O(1) reset, bounded remote slab sweep, and two-phase multi-threaded cycle collection.
- **Direct-Style Algebraic Effects**: Declare `effect` interfaces and handle them inline with `match ... { effect Op(...) -> ... }` or `reify { ... }` — no `async`/`await` coloring. L1 tail-resumptive handlers compile to direct calls with zero handler allocation; L2 aborts unwind with LIFO `defer`; L3 lowers to M:N Fibers and Selective CPS.
- **Clean ML + Systems Ergonomics**: Hindley-Milner inference, ADTs with exhaustive matching, open Concepts & zero-keyword deriving (`: Eq, Ord`), dot-syntax UFCS (`xs.map(f).filter(p).len()`, `42.toStr()`), `for (i = 0, acc = 0)` state loops, `f"..."` interpolation, orthogonal `ToStr` / Debug `Show`, and polymorphic `ByteScan` SIMD (`String`, `Bytes`, `ImmBytes`, `Mmap`).
- **Compile-Time Safety & Proofs**: Coinductive `Send` checks across `Task`/`Actor`/`FiberScope`, erased `local` zero-copy regions (`ForeignPtr`, `withStack`), `sidra verify --check-wired .` (**1,065 verified compiler functions, 0 orphans**; **1,829 `verified def` declarations** across compiler, stdlib, runtime, and `verify/`), and **22 zero-sorry Lean 4** `CoreSidra` modules (`formal/`).
- **Batteries-Included, Agent-Native Tooling**: Built-in `sidra fmt` (canonical 2-space K&R `{`), `sidra lsp`, `sidra doc` (text/JSON/HTML), `sidra check --json`, `sidra test --doc`, `sidra bench`, `sidra guide`, and decentralized Git/MVS package management (`sidra.toml` + `sidra.lock`).

---

## Targets

| Target | Flag / Backend | Output |
| --- | --- | --- |
| Native (default) | `--backend=llvm` | Linux, macOS, Windows `x86_64-pc-windows-msvc` binaries & libraries |
| Native (pure Sidra) | `--backend=native` | Direct Mach-O (macOS/iOS arm64), ELF64 (Linux arm64/x86_64), and PE/COFF (Windows x86_64) object emission (skips LLVM IR & `clang -c`) |
| Apple Bundles | `--target ios\|ios-sim\|macos-app\|ios-app\|ios-sim-app` | Static archives & signed `.app` / `.appex` bundles (no `.xcodeproj` required; uses Apple SDK command-line tools) |
| WebAssembly GC | `--target wasm-gc` | Native `.wasm` + companion `.mjs` glue + `.d.ts` |
| JavaScript | `--target js` | Zero-dependency ES Module `.mjs` + TypeScript `.d.ts` |

---

## Documentation & Links

Browse everything online — including the live client-side Playground, API reference (43 built-in modules), and continuous CI performance tracker — at [**sidra-lang.github.io**](https://sidra-lang.github.io/).

| Document | Description |
| --- | --- |
| [**Getting Started**](docs/GETTING_STARTED.md) | Installation, scripts, projects, and a hands-on tour |
| [**Language Specification**](docs/SPEC.md) | Normative reference for syntax, types, effects, Perceus RC, `Send`, and FFI |
| [**Packages & Targets**](docs/PACKAGES_AND_TARGETS.md) | Git/MVS packages, `sidra.local.toml`, `--backend=native`, `wasm-gc`, `js`, and Apple bundles |
| [**Debugging Guide**](docs/DEBUGGING.md) | DWARF debug builds (`-g`), LLDB formatters (`sidra_lldb.py`), GDB, and VS Code |
| [**Compiler Cache & Verify Internals**](docs/ARCHITECTURE.md) | XDG CAS governance, Single-Flight deduplication, proof cache, and global jobserver |
| [**Agent Quick Reference**](AGENT_GUIDE.md) | Compact syntax, pitfalls, and `std.*`/`sys.*` index (built into `sidra guide`) |
| [**Agent Skill (`skills/sidra`)**](skills/sidra/SKILL.md) | Distributable Agent Skills workflow (PDD, pure-Sidra tests, multi-target builds; packaged at `share/skills/sidra/SKILL.md` in release archives) |
| [**Formal Semantics (`formal/`)**](formal/SPEC.md) | Machine-checked Lean 4 proofs & Core translation validation |

---

## Development & Verification

```sh
make dev              # Fast 1-stage compiler build (build/sidra)
make runtime bootstrap # Full 3-stage 5-way fixed-point bootstrap
make check-docs       # Verify AGENT_GUIDE.md, bundles, and CLI docs
make test             # End-to-end language & package manager test suite
make test-sanitizers  # ASan + UBSan & TSan runtime + IR stress suite
make verify-core      # Lean 4 proofs + self-hosted translation validation
make dist VERSION=v0.12.0  # Build relocatable release archive
```

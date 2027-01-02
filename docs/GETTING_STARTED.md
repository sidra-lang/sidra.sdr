# Getting Started with Sidra

This guide walks you through installing Sidra **`v0.12.0`**, running scripts, creating projects, formatting and verifying code, and exploring the standard library.

---

## 1. Installation

### Prebuilt Release Archive (Recommended)

Download the matching `v0.12.0` archive and `SHA256SUMS.txt` from [GitHub Releases](https://github.com/sidra-lang/sidra.sdr/releases/latest) (`darwin-arm64`, `darwin-x86_64`, `linux-x86_64`, `linux-arm64`, `windows-x86_64`), verify the SHA-256 checksum, extract `bin/` and `lib/` into `~/.sidra`, and add `~/.sidra/bin` to your `PATH`.

### Build from Source

Requires `clang`, `llvm`, and `python3` (automatically downloads and SHA-256 verifies the locked prebuilt Stage-0 compiler from `bootstrap/stage0.json` into `build/stage0/`; for offline builds, pass `STAGE0=/path/to/sidra` together with a sibling `../lib/libsidra_runtime.a` or explicit `STAGE0_RUNTIME=/path/to/libsidra_runtime.a`):

```sh
git clone https://github.com/sidra-lang/sidra.sdr.git && cd sidra.sdr
make runtime bootstrap
make install
```

Verify your installation:

```sh
sidra --version   # sidra 0.12.0
sidra --help
sidra guide
```

---

## 2. Quickstart: Scripts & Inline Evaluation

Sidra supports standalone script mode — no `sidra.toml` or `def main()` required:

```sh
# Evaluate an inline snippet
sidra eval 'printLn(f"Hello from Sidra! 2 + 3 = {2 + 3}")'
```

Or save a file `hello.sdr`:

```sidra
#!/usr/bin/env -S sidra run

let name = "Sidra";
let n = 7;
printLn(f"Hello, {name}! Answer = {n * 6}")
```

Run it directly:

```sh
sidra run hello.sdr
```

Scripts are compiled once and cached by content hash under `$XDG_CACHE_HOME/sidra/scripts/` (default `~/.cache/sidra/scripts/`).

---

## 3. Creating a Project

```sh
sidra init my_app
cd my_app
sidra check      # Fast frontend type/exhaustiveness/Send/effect check
sidra fmt        # Canonical 2-space K&R formatting
sidra verify     # Static Z3 contract proofs (for `verified def`)
sidra run        # Build & run (LLVM 20 default)
sidra test       # Run tests/*.sdr
```

For a library package:

```sh
sidra init --lib my_lib
```

You can also use the self-hosted pure-Sidra **Roast** native backend (`--backend=native`), which skips LLVM IR emission and `clang -c` for Sidra object generation across Mach-O (`arm64` macOS/iOS/Simulator + `.app` bundles), ELF64 (`arm64`/`x86_64` Linux), and PE/COFF (`x86_64` Windows); archiving, native host `c_sources` compilation, and linking still invoke external platform tools:

```sh
sidra build --backend=native -o build/my_app
```

---

## 4. Language Tour

### Functions, Control Flow & State Loops

Bindings with `let` are immutable. For loops with local induction variables and accumulators, use `for (i = 1, acc = 0)` with a tail `continue(...)`:

```sidra
def sumTo(n: Int): Int = for (i: Int = 1, acc = 0) {
  if (i <= n) continue(i + 1, acc + i) else acc
}

def main(): Void = {
  let s = sumTo(10);
  if (s == 55) {
    printLn(f"ok: {s}")
  } else {
    printLn("unexpected")
  }
}
```

> **Note**: Write `continue(...)` as the last expression of a branch. Use `for () { ... continue() }` for a loop driven by external state, and `for x in xs { ... }` to iterate a collection. Parentheses around `if (...)` conditions are required. `else` may be omitted only when the `then` branch has type `Void`. The final item in a `{ ... }` block has no trailing `;`.

### Dot-Syntax UFCS

Any parenthesized `recv.f(a1, ..., an)` call resolves to a record field closure if visible, or otherwise desugars directly to `f(recv, a1, ..., an)`:

```sidra
let xs = [1, 2, 3, 4];
let doubled = xs.map(x -> x * 2).filter(x -> x > 4).len();
let label = 42.toStr();
```

Bare `recv.f` stays strictly record field projection.

### Algebraic Data Types, Records & Exhaustive Matching

```sidra
pub data Shape {
  Circle(Float),
  Rect { w: Float, h: Float },
}

def area(s: Shape): Float = match s {
  Circle(r) -> 3.141592653589793 * r * r,
  Rect { w, h } -> w * h,
}
```

Missing a variant in `match` is a compile-time error.

### Concepts, Deriving, `ToStr` & `Show`

```sidra
pub data User : Eq, Ord {
  name: String,
  age: Int,
}
```

- Prelude `ToStr` (`toStr(x)` / `f"{x}"`) covers natural text formatting for the 7 scalar types (`String`, `Int`, `Int32`, `Float`, `Float32`, `Bool`, `Char`).
- `std.show.Show` (`show(x)` / `f"{x:?}"`) provides unambiguous quoted/escaped Debug formatting across scalars, `Option`, `Result`, `List`, `Vec`, and tuples.

### Contracts & Built-In Z3 Verification

```sidra
verified def clamp(x: Int, lo: Int, hi: Int): Int
  requires lo <= hi
  ensures r -> r >= lo && r <= hi
= if (x < lo) lo else if (x > hi) hi else x
```

Run `sidra verify` to prove contracts statically with Z3 (and `--check-wired .` to ensure zero orphan verified kernels). Contracts are checked in `sidra test` and erased to zero cost in release builds.

### Direct-Style Algebraic Effects

Declare side-effect interfaces with `effect` and handle them inline with `match ... { effect Op(...) -> ... }` — no `async`/`await` coloring or monad stacks required:

```sidra
effect Log { def log(msg: String): Void }

def total(xs: List Int): Int / Log = {
  let ys = xs.map(x -> x * 2);
  Log.log(f"{ys.len()} items");
  ys.foldl(0, (a, b) -> a + b)
}

def main(): Void = {
  let n = match total([1, 2, 3]) {
    v -> v,
    effect Log.log(msg) -> { printLn(msg); resume(()) },
  };
  printLn(f"total = {n}")
}
```

Tail-resumptive (`L1`) handlers compile to direct calls with zero handler allocation. Abort handlers (`L2`) unwind cleanly with LIFO `defer`, and one-shot continuations (`L3`) lower to M:N Fibers and Selective CPS.

### Error Handling with `Result`, `Option`, and `?`

`Option` (`Some`, `None`) and `Result` (`Ok`, `Err`) are available in the prelude:

```sidra
use std.str.parseInt

def parsePair(a: String, b: String): Result Int String = {
  let x = parseInt(a)?;
  let y = parseInt(b)?;
  Ok(x + y)
}
```

### Safe Concurrency (`Task`, `Actor`, `parTabulate`)

- **Data parallelism**: `parTabulate(n, i -> i * i)` computes an `ImmArray Int` in parallel; the compiler statically verifies that the closure captures no `Cell`/`MutArray` and the result type is `Send`.
- **Actors**: `Actor s` encapsulates `!Send` mutable state `s` behind a sequential mailbox, while `Actor s` itself is `Send`.

### Zero-Copy Scoped FFI (`ForeignPtr` & `local Ptr`)

```sidra
use sys.ffi.{foreignAlloc, withForeign, setByte, byteAt}

def readHeader(): Int = {
  let fp = foreignAlloc(64);
  withForeign(fp, p -> {
    setByte(p, 0, 42);
    byteAt(p, 0)
  })
}
```

The compiler prevents `p: local Ptr` or a `->[local]` closure capturing it from escaping `withForeign`.

---

## 5. Exploring the Standard Library

Query the compiler directly for exact signatures across all 40 built-in modules (`std.*` and `sys.*`):

```sh
sidra doc              # List all std.*, sys.*, and project modules
sidra doc std.vec      # Inspect public types and functions in std.vec
sidra doc std.simd     # Inspect ByteScan & SIMD helpers
sidra doc sys.mem      # Inspect memory & page-size probes
```

---

## 6. Next Steps

- Read the full [Language Specification](SPEC.md)
- Configure dependencies, `--backend=native`, C/ObjC interop, WasmGC, JS & Apple targets in [Packages & Targets](PACKAGES_AND_TARGETS.md)
- Debug Sidra programs with LLDB, GDB & VS Code CodeLLDB in [Debugging Guide](DEBUGGING.md)
- Browse the compact [Agent Quick Reference](../AGENT_GUIDE.md) (`sidra guide`)
- Explore the Lean 4 safety proofs in [`formal/SPEC.md`](../formal/SPEC.md)

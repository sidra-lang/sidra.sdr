# Getting Started with Sidra

This guide walks you through installing the Sidra toolchain, running scripts, creating packages, and using Sidra's type system, concurrency, and cross-compilation features.

---

## 1. Installation

Build and install the self-hosted compiler (`sidra`) and native runtime (`libsidra_runtime.a`) into `~/.sidra`:

```sh
make runtime bootstrap
make install
```

Ensure `~/.sidra/bin` (or `~/.local/bin`) is on your `PATH`, then verify:

```sh
sidra --help
sidra guide
```

---

## 2. Quickstart: Scripts & Inline Evaluation

Sidra supports standalone script mode—no `sidra.toml` or `def main()` required:

```sh
# Evaluate an inline snippet
sidra eval 'printLn("Hello from Sidra! 2 + 3 = " + toStr(2 + 3))'
```

Or save a file `hello.sdr`:

```sidra
#!/usr/bin/env -S sidra run

let name = "Sidra";
let n = 7;
printLn("Hello, " + name + "! Answer = " + toStr(n * 6))
```

Run it directly:

```sh
sidra run hello.sdr
```

Scripts are compiled once and cached by content hash under `~/.sidra/cache/scripts/`.

---

## 3. Creating a Project

```sh
sidra init my_app
cd my_app
sidra check      # Fast frontend type/exhaustiveness/Send check
sidra run        # Build & run
sidra test       # Run tests/*.sdr
```

For a library package:

```sh
sidra init --lib my_lib
```

---

## 4. Language Tour

### Functions, Control Flow & Mutable Cells

Bindings with `let` are immutable. In a state loop, each iteration sees a fresh set of immutable bindings. Here `acc + i` uses the current `i`, and the final `acc` becomes the result.

```sidra
def sumTo(n: Int): Int = for (i: Int = 1, acc = 0) {
    if (i <= n) continue(i + 1, acc + i) else acc
}

def main(): Void = {
    let s = sumTo(10);
    if (s == 55) {
        printLn("ok: " + toStr(s))
    } else {
        printLn("unexpected")
    }
}
```

> **Note**: Write `continue(...)` as the last expression of a branch. Use `for () { ... continue() }` for a loop with no state parameters, and `for x in xs { ... }` to iterate a collection. Parentheses around `if (...)` conditions are required. `else` may be omitted only when the `then` branch has type `Void` (desugaring to `else ()`); value-producing `if` expressions require `else`. The final item in a `{ ... }` block has no trailing `;`.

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

### Concepts & Zero-Keyword Deriving

```sidra
pub data User : Eq, Ord {
    name: String,
    age: Int,
}
```

Use `sidra doc std.fmt`, `sidra doc std.show`, `sidra doc std.generic`, or `sidra doc std.codec` to inspect standard concepts (use prelude `toStr(x)` or `f"{x}"` for natural text, and `std.show.show(x)` / `f"{x:?}"` for unambiguous Debug output).

### Error Handling with `Result`, `Option`, and `?`

`Option` (`Some`, `None`) and `Result` (`Ok`, `Err`) are available in the prelude without an explicit `use`:

```sidra
use std.str.parseInt

def parsePair(a: String, b: String): Result Int String = {
    let x = parseInt(a)?;
    let y = parseInt(b)?;
    Ok(x + y)
}
```

`?` works in both `Result`-returning and `Option`-returning functions (as well as top-level script mode).

### Safe Concurrency (`Task`, `Actor`, `parTabulate`)

- **Data parallelism**: `parTabulate(n, i -> i * i)` computes an `ImmArray Int` in parallel; the compiler statically verifies that the closure captures no `Cell`/`MutArray` (`$Shared`) and the result type is `Send`.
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

Never guess APIs—query the compiler directly:

```sh
sidra doc              # List all std.*, sys.*, and project modules
sidra doc std.str      # Inspect public types and functions in std.str
sidra doc std.codec    # Inspect Value / Encode / Decoder codec APIs
```

---

## 6. Next Steps

- Read the full [Language Specification](SPEC.md)
- Configure dependencies, C/ObjC interop, WasmGC, JS & Apple targets in [Packages & Targets](PACKAGES_AND_TARGETS.md)
- Debug Sidra programs with LLDB, GDB & VS Code CodeLLDB in [Debugging Guide](DEBUGGING.md)
- Browse the compact [Agent Quick Reference](../AGENT_GUIDE.md) (`sidra guide`)
- Explore the Lean 4 safety proofs in [`formal/SPEC.md`](../formal/SPEC.md)

# The Sidra Language Specification

**Version:** `0.12` (matches `sidra.sdr` `v0.12.x`)
**Status:** Living normative reference for the Sidra programming language, type system, memory & concurrency model, package manager, and compiler targets.
**Formal Core:** See [`formal/SPEC.md`](../formal/SPEC.md) for the machine-checked Lean 4 formalization of Core Sidra.

---

## Table of Contents

1. [Overview & Design Philosophy](#1-overview--design-philosophy)
2. [Lexical Structure](#2-lexical-structure)
3. [Expressions, Statements & Operator Precedence](#3-expressions-statements--operator-precedence)
4. [Script Mode & Program Entry](#4-script-mode--program-entry)
5. [Type System & Hindley-Milner Inference](#5-type-system--hindley-milner-inference)
6. [Concepts, Instances & Generic Deriving](#6-concepts-instances--generic-deriving)
7. [Pattern Matching & Exhaustiveness](#7-pattern-matching--exhaustiveness)
8. [Modules, Visibility & Resolution](#8-modules-visibility--resolution)
9. [Memory Model, Escape Analysis & Scoped Regions](#9-memory-model-escape-analysis--scoped-regions)
10. [Concurrency & `Send` Safety](#10-concurrency--send-safety)
11. [C FFI & Compilation Targets](#11-c-ffi--compilation-targets)
12. [Package Management (`sidra.toml` & MVS)](#12-package-management-sidratoml--mvs)
13. [Compiler Diagnostics & Agent Tooling](#13-compiler-diagnostics--agent-tooling)

---

## 1. Overview & Design Philosophy

**Sidra** (`.sdr`) is a statically typed, functional-imperative programming language compiled ahead-of-time via **LLVM 20 opaque-pointer IR** (default `--backend=llvm`) or the **pure Sidra Roast native backend** (`--backend=native`: macOS/iOS arm64 Mach-O, Linux arm64/x86_64 ELF64, Windows x86_64 PE/COFF) to native binaries/libraries (`native` on Linux, macOS, and Windows `x86_64-pc-windows-msvc`, `ios`, `ios-sim`, `macos-app`, `ios-app`, `ios-sim-app`), native WebAssembly GC (`wasm-gc`), and ES Module JavaScript (`js`).

Sidra is built around five core invariants:

1. **ML Expressiveness with Practical Mutability**: Full Hindley-Milner type inference, algebraic data types (ADTs), exhaustive pattern matching, open Concepts/Instances, and dot-syntax UFCS (`recv.f(...)`), paired with explicit `Cell a` / `MutArray a` mutability, collection `for x in xs` loops, and immutable `for (i = 0, acc = 0)` state loops (`while` loop syntax was removed in `v0.12.0`; the token remains lexically reserved solely to emit a dedicated migration diagnostic).
2. **Compile-Time Data-Race Freedom & User Auto Concepts**: User-extensible zero-method `auto concept`s with structural coinduction, negative instances (`instance !P T`), and closure capture mode variables `c` with `Cap(c, T)` (`a ->[P] b`) generalize `Send` into ordinary prelude declarations (`Send => global`), preventing unsynchronized shared mutable state across threads while allowing `Actor s` to encapsulate `!Send` global state safely.
3. **Zero-Copy Scoped Regions & Deterministic Stack Allocation**: `ForeignPtr` and erased `local` modes (`local Ptr`, `local stackBytes`, `local cell`, `local[m] T`, `->[local]`) provide deterministic, zero-copy FFI/stack-scratch access whose lexical region lifetimes are enforced statically via the 2-axis mode lattice (`Send × local`) and `Cap(c, T)` closure capture constraints.
4. **Perceus Reference Counting + Escape Analysis**: A 2-phase interprocedural escape analyzer promotes non-escaping `Cell`s to stack slots; escaping heap objects use a pure-Sidra Perceus RC runtime (4 MiB TLS slab allocator, borrow inference, FBIP in-place reuse, static no-evacuation `RcRegionV2` 16 KiB bump slabs, and two-phase multi-threaded cycle collection) with zero stop-the-world pauses.
5. **Zero-Server Decentralized Packages**: Dependencies are addressed directly by Git URL (or `$SIDRA_INDEX` short names), resolved deterministically with Minimal Version Selection (MVS), and pinned by SHA-256 in `sidra.lock`.

---

## 2. Lexical Structure

### 2.1 Encoding & Shebang
- Source files are UTF-8 encoded with extension `.sdr`.
- If line 1 begins with `#!`, the lexer skips the remainder of line 1 while preserving line numbers (enabling `#!/usr/bin/env -S sidra run`).

### 2.2 Whitespace & Comments
- Spaces (`0x20`), tabs (`0x09`), carriage returns (`0x0D`), and newlines (`0x0A`) separate tokens. The lexer records `hadNewline` on each token for top-level script statement separation.
- Line comments: `// ...` until newline.
- Block comments: `/* ... */` (unterminated block comments are a lex error; `//` and `/*` terminate symbolic operator scanning).

### 2.3 Keywords
Reserved keywords:
```text
def      extern   if       else     while*   for      break
continue defer    let      cell     type     data     match
concept  instance pub      use      as       true     false
```
`*` `while` remains lexically reserved (`TkWhile`) solely so the parser emits a dedicated migration diagnostic; `while` loop syntax was removed in `v0.12.0`.
`Void` is an ordinary built-in uppercase type identifier (on par with `Int`, `Bool`, and `Never`), not a reserved keyword. Contextual keywords (recognized in specific syntactic positions and valid as ordinary identifiers elsewhere, e.g., `auto` before `concept`, `in` in `for x in xs`, `opaque` in `pub opaque data`, `effect` on declarations and handler arms, `verified`, `requires`, `ensures`, `invariant`, `decreases`, `forall`, and `exists` in §3.6, and `noalloc`, `ptr`, and `init` in §11.1).

### 2.4 Literals & Escapes
- **Integers**: Decimal (`[0-9][0-9_]*`), hexadecimal (`0[xX][0-9a-fA-F_]+`), octal (`0[oO][0-7_]+`), and binary (`0[bB][01_]+`), defaulting to `Int` (64-bit signed integer `-9223372036854775808`..`9223372036854775807`; non-negative radix literals accept full 64-bit bit patterns `0x0000_0000_0000_0000`–`0xFFFF_FFFF_FFFF_FFFF`).
  - Append `i32` for explicit 32-bit signed `Int32` literals (e.g. `42i32`, `-1i32`, `0xFFFFi32`). (`Int64` is a transparent alias `type Int64 = Int`; there is no `i64` literal suffix.)
  - When the expected type is `Int32`, in-range un-suffixed integer literals are bidirectionally typed as `Int32`. Un-suffixed out-of-range decimal literals (outside signed 64-bit range) are rejected statically. (`UInt16` values are freestanding-only and constructed via `__rtIntToU16`, not literal suffixes.)
- **Floats**: Decimal with fractional part and optional exponent (`[0-9][0-9_]*\.[0-9][0-9_]*([eE][+-]?[0-9][0-9_]*)?`), defaulting to `Float` (`f64`).
  - Append `f32` for explicit 32-bit `Float32` literals (e.g. `1.5f32`, `-2.5f32`, `0f32`).
  - When the expected type is `Float32`, un-suffixed float literals are typed as `Float32`.
- **Booleans**: `true`, `false` (`Bool`).
- **Unit**: `()` (`Void`).
- **Characters**: Single ASCII byte `'a'` or escaped `'\n'` (`Char`).
- **Strings**: Double-quoted `"..."` (`String`, UTF-8 byte sequence).
- **Escape sequences** (in char and string literals): `\n`, `\r`, `\t`, `\0`, `\\`, `\"`, `\'`.

### 2.5 Symbolic Operators
Operator characters: `! # $ % & * + - / : < = > ? @ \ ^ | ~`.
- Standalone `?` (not followed by `?`, `>`, `=`, `:`) is lexed as `TkQuestion` (`Result`/`Option` early-return operator).
- Reserved non-definable tokens: `=`, `:`, `->`, `=>`, `<-`, `==>`, `<==>`, `&&`, `||`, `!`, `?`, `@` (single `@` is reserved for unary `Cell` dereference; multi-char `@`-leading operators such as `@@` remain definable).
- Standard library prelude defaults (lowest precedence — never override explicit `use` or local/root definitions):
  - `std.option`: `Option`, `Some`, `None`
  - `std.result`: `Result`, `Ok`, `Err` (also compatibility re-export of `std.convert.{From, from}`)
  - `std.convert`: `From`, `from` (used automatically by `?` when error types differ)
  - `std.fmt`: `ToStr` (`toStr`, natural text conversion for scalar types) and `Display` (`fmt`, single-buffer formatting powering `f"..."`)
  - `std.iter`: `Iterable`, `Cursor`, `Range`, `range`, `iterInit`, `iterHasNext`, `iterElem`, `iterAdvance`
  - `std.control`: `Len` (`len`, `isEmpty`), `Mappable` (`map`), `Filterable` (`filter`), `Foldable` (`foldl`), and forward pipe `(|>)`
- All other operator sequences can be defined as custom functions using parenthesized names: `def (|>)(x, f) = f(x)`.

---

## 3. Expressions, Statements & Operator Precedence

### 3.1 Blocks & Statements
A block `{ s1; s2; expr }` evaluates statements separated by `;` and yields the value of its final expression.
- Semicolons separate statements; a trailing semicolon (`{ a; b; }` or `{ let x = 1; }`) turns the final item into a statement (which must have type `Void` if it is an expression) and yields `()` (`Void`). Trailing `let` and `defer` statements without a following expression (`{ let x = 1 }`, `{ defer f() }`) uniformly yield `()` (`Void`). Omit the trailing `;` (`{ a; b }`) to return the value of the final expression.
- `let` bindings inside blocks:
  - Simple: `let x = expr` or `let x: Type = expr`
  - Destructuring: `let (a, b) = pair`, `let Point { x, y } = p`
- `defer` statements inside blocks (and top-level scripts):
  - Syntax: `defer expr` or `defer { ... }` (where the cleanup expression has type `Void`).
  - Scope & order: lexically scoped to the enclosing `{ ... }` block (not the whole function). Only `defer` statements actually reached by execution run, in strict **LIFO** (last-in, first-out) order.
  - Evaluation & exits: when exiting a block normally, the block's result expression is evaluated first, then registered `defer` cleanups run in LIFO order, and finally the saved result value is returned. Registered `defer` cleanups also run deterministically in LIFO order on `?` (`Result`/`Option`) early return and on `break`/`continue` exiting the block; inside `for` loop bodies, `defer` executes at the end of each iteration and never accumulates across iterations.
  - Restrictions: `break`, `continue`, and `?` may not escape a `defer` body (though loops or lambdas declared *within* the `defer` body may use their own local `break`/`continue`/`?`), and `defer` is forbidden inside contract specifications (`requires`, `ensures`, `invariant`, `decreases`) and `assert`/`assume`.

### 3.2 Control Flow
- **Conditional**: `if (cond) thenExpr` or `if (cond) thenExpr else elseExpr`
  - Parentheses around `cond` are **required**; `thenExpr` and `elseExpr` may be any expression (a bare expression, a `{ ... }` block, or a chained `else if (cond) ...`).
  - When `else` is omitted, `if (cond) thenExpr` desugars to `if (cond) thenExpr else ()` (so the `then` branch must have type `Void`). Standard dangling-else resolution attaches `else` to the nearest enclosing `if`.
- **State loop** (expression grammar)
  ```ebnf
  stateFor   = "for" "(" [binding {"," binding} [","]] ")" loopSpecs block ;
  binding    = identifier [":" type] "=" expr ;
  transition = "continue" "(" [expr {"," expr} [","]] ")" ;
  ```
  - The header introduces distinct immutable names. Each initializer is evaluated once in source order in the enclosing scope. An annotation constrains both the initial value and all subsequent values of that parameter. A tuple pattern followed by `in` still denotes traversal.
  - Only a tail expression of this loop may transfer control. Tail position passes through the last expression of a block, both result branches of `if`, and result arms of `match`. It does not pass through conditions, guards, arguments, initializers, lambdas, nested loops or cleanup expressions. A trailing semicolon supplies a final `()`.
  - Arguments are evaluated left to right before simultaneous rebinding. `continue(b, a)` swaps the two current values. A transition has no normal result. The loop result type unifies all ordinary exits. `for () { ... }` uses `continue()`. Bare `break` and bare `continue` are invalid in this form.
  - `loopSpecs` admits `invariant` predicates and one optional integer `decreases` measure in the scope of the state parameters. Invariants are established on entry and preserved on each transfer. The header measure must be nonnegative on a taken back edge and strictly greater than the measure evaluated on the next state. Normal exits need no further decrease.
  - Core uses a recursive join with one parameter per binding, an entry jump carrying initial values, and one back edge per transfer. The loop itself introduces no closure, tuple, or mutable storage. Expressions in the body and arguments can still allocate.
- **Removed Loop Syntax (`while`)**: `while` loop syntax was removed in `v0.12.0`. The keyword remains lexically reserved (`TkWhile`) strictly so writing `while` produces a dedicated migration diagnostic pointing to `for (i = 0, acc = seed) { ... continue(...) }`, `for () { ... continue() }`, or `for x in xs { ... }`.
- **For Loop**: `for <pat> in <iter> { ... }` (or with loop contracts `for <pat> in <iter> invariant ... decreases ... { ... }`)
  - Driven by the `std.iter.Iterable` / `Cursor` protocol (`iterInit`, `iterHasNext`, `iterElem`, `iterAdvance`), with built-in instances for `List a`, `Vec a` (length snapshotted at entry, unified with `Foldable Vec`), `MutArray a`, `ImmArray a`, `Bytes` (unsigned byte `Int`), `String` (`Char`), `Range` (`range(start, end)`, `Int`), `Option a`, and `Map k v` (`(k, v)` via `mapEntries` snapshot at `iterInit`), plus custom user `instance Cursor` + `instance Iterable` implementations. Built-in sequential cursors perform zero per-iteration allocation (`Map` allocates its entry snapshot once in `iterInit`).
  - Top-level bare record literals (`Upper { ... }`) are disallowed directly in `<iter>` so `{` unambiguously starts the loop body; parenthesize record literals inside a `for` header (e.g. `for x in (Rows { xs }).xs { ... }`). Evaluates to `Void`. Each iteration calls `iterElem(cur)` and then `iterAdvance(cur)` before executing the loop body, so `continue` naturally advances the cursor and `iterAdvance(cur)` has already run for the current element before a `break` exits the loop.
- **Loop Control (`break` / `continue`)**: `break` exits and `continue` advances the innermost enclosing traversal `for` loop (running lexical `defer` cleanups inside exited blocks in LIFO order; forbidden outside loops, across lambda or effect-handler boundaries, and inside `defer` bodies or contracts).
- **Pattern Match**:
  ```sidra
  match scrutinee {
      Some(x) if x > 0 -> x,
      Some(x) if (x < 0) -> -x,
      Some(_) -> 0,
      None -> 0,
  }
  ```
  - Arms use `->` (not `=>`) and are comma-separated (trailing comma allowed); pattern guard parentheses are optional.

### 3.3 Functions, Lambdas & Sections
- Named function:
  ```sidra
  pub def add(a: Int, b: Int): Int = a + b
  ```
- Lambda: `(x, y) -> x + y` or `x -> x + 1`.
- Operator sections / values: `(+)`, `(<|)` treat an infix operator as a first-class 2-argument function.
- Error / absence propagation (`?`): `expr?` unwraps `Ok(v)` or early-returns `Err(e)` from an enclosing function returning `Result _ E`, and unwraps `Some(v)` or early-returns `None` from an enclosing function returning `Option _` (preserving strict left-to-right argument and source-written record-field evaluation order, including inside `for` loops and value `match` guards; direct Rule 1 `?` is rejected inside `defer` bodies, `assert(...)`, `assume(...)`, contract clauses, `effect` handler operation guards, and across `match ... effect` handlers or closure-capturing Tier B `boundary` blocks, while nested lambdas propagate according to their own return type; to propagate failures across effect handlers, use Direct-Style `/ Fail E` or `/ Missing` with `reify { ... }`).
- `Cell` syntax: `cell` is a prefix keyword (`cell e`, `cell(e)`, `cell (e)` all construct a `Cell` with unary argument precedence), `@c` reads, and `c <- e` writes; all three desugar to unshadowable internal builtins and preserve exact `Cell a` types, `Send` checks, escape-analysis stack promotion, and `old(@c)` contracts (legacy `cellNew`/`cellGet`/`cellSet` are deprecated).

### 3.4 Data Construction & Field Projection
- Tuple: `(a, b, c)`
- List literal: `[1, 2, 3]`, empty `[]` or `Nil`
- Record construction & update: `Point { x: 1.0, y: 2.0 }`, field shorthand `Point { x, y }`, and functional update `Point { ..p, x: 2.0 }` or `Point { x: 2.0, ..p }` (`..base` may appear in any position with at least one overridden field).
- Static field projection & Dot-syntax UFCS:
  - Bare `p.x` is strictly static record field projection (with deferred constraint solving for unannotated lambdas).
  - Resolution order for parenthesized dot calls `recv.f(a1, ..., an)` is strictly:
    1. **Module-qualified symbols & effect operations** (`mod.fn(...)`, `Eff.op(...)`).
    2. **Visible record field closures** (`r.cb(a)`): if `recv` has a known visible single-variant record type containing field `f`, record field lookup always wins and is never overridden by functions in scope (private fields of cross-module `pub opaque data` are not visible and do not shadow public UFCS functions; definite non-callable bindings such as a local `size: Int` never participate in UFCS or block deferred field inference).
    3. **Parenthesized UFCS** (`recv.f(a1, ..., an)`): resolves a callable function or concept method `f` in lexical scope (local/imported/prelude/current-module) and desugars directly to `f(recv, a1, ..., an)` (e.g., `xs.map(x -> x + 1).filter(x -> x > 0).len()`, `42.toStr()`, `1.5.floor()`, `(if (c) (x -> x.size) else (x -> x.size)).apply()`).
  - Integer literals followed by `.ident` (e.g., `500.ms()`, `42.toStr()`) lex as `TkInt` + `TkDot` + `TkIdent` while `.digit` (`5.0`, `1.5`, `1.5e-3`) remains a float literal and `..` remains `TkDotDot`. Unary `-` has lower precedence than postfix `.`, so `-500.ms()` parses as `-(500.ms())` consistent with `-x.ms()` (write `(-500).ms()` to negate the argument).
  - If `recv` has an unresolved flexible type variable in `recv.f(...)` and `f` matches both a visible struct field and an in-scope callable function, the compiler reports an ambiguity error requiring a receiver type annotation or explicit `f(recv, ...)` call.

### 3.5 Operator Precedence & Associativity
Infix operators have 15 precedence levels (1 = lowest, 15 = highest). `==>` and operators ending in `:` are **right-associative**; all others are **left-associative**.

| Level | Operators / Leading Character |
| :---: | --- |
| 1 | Multi-char `\|`-leading pipelines (except `\|\|`) |
| 2 | `<==>` (logical equivalence) |
| 3 | `==>` (short-circuit logical implication, right-associative) |
| 4 | `\|\|` (short-circuit logical OR) |
| 5 | `&&` (short-circuit logical AND) |
| 6 | `=`, `!`-leading equality (`==`, `!=`, `===`, ...) |
| 7 | `<`, `>`-leading comparisons & combinators (except shifts, `==>`, `<==>`) |
| 8 | `:`-leading (e.g., `::`, right-associative) |
| 9 | `\|` (bitwise OR) |
| 10 | `^`-leading (bitwise XOR) |
| 11 | `&`-leading (bitwise AND, except `&&`) |
| 12 | Shifts: `<<`, `>>`, `>>>` |
| 13 | `+`, `-`-leading additive |
| 14 | `*`, `/`, `%`-leading multiplicative |
| 15 | multi-char `@`, `#`, `$`, multi-char `?`, multi-char `~`, `\` |

Unary prefix operators: `!` (logical NOT), `-` (negation), `~` (bitwise NOT), `@` (`Cell` dereference sugar for `cellGet`).

### 3.6 Contracts, Specifications & In-Place Static Verification
- **Function modifier**: `[pub] verified def` marks a function for selective static verification by `sidra verify` within mixed pure/impure modules (`sidra verify --all` verifies all functions in scope).
- **Contract clauses**:
  - Functions: `requires <Bool>`, `ensures <Bool>` / `ensures r -> <Bool>`, `decreases <Int>`.
  - `for` loops: `invariant <Bool>`, `decreases <Int>` (at most one `decreases` per loop).
- **Pre-state & Quantifiers**:
  - `old(expr)` in `ensures` evaluates `expr` in the function's entry heap state (post-`requires`, pre-body), supporting both scalar cells (`old(cellGet(c))`) and element-wise array reads (`old(arrayGet(arr, i))`).
  - `forall (x: T, ...) -> body` and contextual `exists (x: T, ...) -> body` are allowed inside `requires`, `ensures`, `invariant`, `assert`, and `assume`.
- **Execution Modes**:
  - `build` / `run` / `bench`: `--contracts=erase` by default (zero runtime cost).
  - `sidra test` / `sidra test --doc`: `--contracts=check` by default (executes `requires`, `ensures`, `invariant`, `decreases`, `assert`, `old(...)` snapshots, and `Bool`/`Char`/bounded-`Int` quantifiers).
  - `sidra verify`: translates monomorphized Core IR (including seeded Concept-constrained generics, composite ADTs/tuples, 1-step pure helper unfoldings, UF congruence, and BitVec/Array/String/Bitwise intrinsics) to batched SMT-LIB2 obligations.

---

## 4. Script Mode & Program Entry

Sidra supports two execution forms:
1. **Standard Module / Application**: Contains top-level `def main(): Void` (or `def main(): Int` / `Result _ _` / `Option _`; on process-based targets — Native and JS/Node — `Int` sets the process exit code and `Err`/`None` prints an error to stderr and exits with status `1`, while host-instantiated WasmGC modules expose `main`/`__sidra_init` directly to the host).
2. **Script Mode**: Standalone `.sdr` files (including `#!/usr/bin/env -S sidra run`), `sidra run -`, or `sidra eval '<code>'|'-'` may contain top-level `let` bindings, statements, and top-level `?` error propagation without `def main()`.
   - `sidra run file.sdr [args...]` and `sidra eval` default to `-O0`, automatically attach any enclosing `sidra.toml` project and dependencies (unless `--no-project` is passed), and cache executables under `$XDG_CACHE_HOME/sidra/scripts/` (default `~/.cache/sidra/scripts/`) with bounded LRU eviction (`SIDRA_SCRIPT_CACHE_MAX`, default 256).

---

## 5. Type System & Hindley-Milner Inference

### 5.1 Primitive & Built-in Types
- **Scalars**: `Int` (64-bit signed integer; `type Int64 = Int`), `Int32` (32-bit signed C ABI integer), `Float` (IEEE 754 `f64`), `Float32` (`f32`), `Bool`, `Char`, `String`, `Void` (`()`), plus `--freestanding`-only `UInt16` (16-bit unsigned integer).
- **Prelude ADTs & Containers**: `Option a` (`Some(v)`, `None`), `Result a e` (`Ok(v)`, `Err(e)`), `List a` (`Nil`, `Cons(a, List a)`), `Cell a`, `MutArray a`, `ImmArray a`.
- **Hardware Vectors**: `Simd n e` (128-bit & 256-bit portable SIMD vectors via `std.simd`).
- **FFI & Regions**: `Ptr` (strictly non-null; nullable C `void*` uses zero-cost `Option Ptr`; borrowed/stack views use `local Ptr` / `local[m] Ptr`), `ForeignPtr`, `GCHandle a`, `CFnPtr a`.
- **Concurrency**: `AtomicInt`, `MVar a`, `Chan a`, `Task a`, `Actor s`.
- **Generic Representation**: `Unit`, `Field l a`, `Ctor l a`, `Datatype l a`, `CStruct l a`, `Proxy a`, `Prod a b`, `Sum a b` (`InL`/`InR`).

### 5.2 Function Types, Capture Capabilities (`->[P]`, `Cap(c, T)`) & Directional Flow
Every function type carries a compile-time-erased capture capability variable `c` (`a ->[c] b`):
- Plain `a -> b` allocates a fresh unconstrained capability variable `c` (zero surface noise).
- `a ->[P] b` and `a ->[P1, P2] b` require the closure's capture capability `c` to satisfy each listed `auto concept` (`P c`).
- Every value of type `T` captured by a closure (including local bindings and depth-0 top-level global values accessed directly or transitively through callees/concept instances) contributes an internal `$builtin.Cap(c, T)` obligation: for any `auto concept P`, `P c => P T`.
- **Directional capability flow & ADT parameter variance**: Value type skeletons always unify via Hindley-Milner equality, while capability slots (`TyArr` capture capability and closure-bearing ADT capability parameters) flow directionally via `$builtin.Cap(expected, actual)` according to computed ADT parameter variance:
  - Function arrows are **covariant** in their capability and return type, and **contravariant** in their parameter types.
  - Tuples, `ImmArray`, `Task`, `GCHandle`, and immutable ADTs whose parameters occur only covariantly (`Option`, `List`, `Result`, etc.) are **covariant**; ADTs whose parameters occur only in contravariant positions are **contravariant**.
  - Mutable containers (`Cell`, `MutArray`, `MVar`, `Chan`, `Actor`, and ADTs containing them such as `Vec`/`Map`), mixed-polarity ADTs, under-applied/unknown HKT constructors, and unused phantom parameters are strictly **invariant** (exact capability equality).
  - Consequently, stronger closures (e.g. `Send`) flow directly into weaker positions (`if`/`match` branches, list literals, `Option`, higher-order arguments, `slot <- sendFn`) without backward pollution or manual `x -> f(x)` wrappers, while weaker closures are soundly rejected from stronger positions and mutable-container aliasing stays invariant.
- All capability variables, `auto concept` constraints, and `$builtin.Cap` obligations are completely erased after typechecking (zero monomorphization or runtime overhead).

### 5.3 Algebraic Data Types & Type Aliases
```sidra
// Sum type with unit, tuple, and record variants
pub data Expr {
    ELit(Int),
    EAdd { lhs: Expr, rhs: Expr },
    EEmpty,
}

// Single-constructor record shorthand
pub data Point { x: Float, y: Float }

// Single-constructor tuple shorthand
pub data Wrapper a (a)

// Type alias
pub type StrPair = (String, String)
```
Parametric ADTs are kind-checked (`*`, `* -> *`, etc.) during inference.

---

## 6. Concepts, Instances & Generic Deriving

### 6.1 Concept Declarations
```sidra
pub concept Eq a {
    def (==)(x: a, y: a): Bool
}

// Superclasses & functional dependencies (prefix `(Eq a) =>` only)
pub concept (Eq a) => Ord a {
    def compare(x: a, y: a): Int
}

pub concept Collect c e | c -> e {
    def empty(): c,
    def insert(col: c, elem: e): c,
}

// Concept default methods (automatically inherited by instances unless overridden)
pub concept Greet a {
    def greet(x: a): String,
    def greetLoud(x: a): String = greet(x) + "!"
}
```

### 6.2 Built-in Operator Concepts
Binary/unary operators desugar to open Concepts, allowing user types to overload them:
- Arithmetic: 3-parameter functional-dependency `Add a b c | a b -> c` (`+`), `Sub a b c | a b -> c` (`-`), `Mul a b c | a b -> c` (`*`), `Div a b c | a b -> c` (`/`), plus single-parameter `Rem a` (`%`), `Neg a` (`neg`)
- Bitwise: `BitAnd` (`&`), `BitOr` (`|`), `BitXor` (`^`), `BitNot` (`~`), `Shl` (`<<`), `Shr` (`>>`), `Ushr` (`>>>`)
- Comparison: `Eq` (`==`), `Ord` (`compare`)
- Auto Concepts (Prelude): `Send a` (implies `global`: `Send => global`)

### 6.2.1 User-Defined `auto concept`s
```sidra
pub auto concept Pod a {}
pub auto concept Send a {}

instance !Pod String
instance !Send (Cell a)
instance Send (Actor s) // Actor state `s` must be global (non-`local`)
```
- `auto` is contextual immediately before `concept`. An `auto concept` must have exactly one type parameter (kind `*` or `Mode`), zero methods, zero functional dependencies, and any superclasses must also be `auto concept`s applied to the same parameter. Built-in prelude concepts (`Send`, operator concepts, `Eq`, `Ord`) cannot be redefined in the root module.
- **Structural coinduction & precedence**: Explicit positive/negative instances are checked first for all concrete types (ADTs, tuples, function types, and `Void`), including superclass obligations under concrete substitution. When no explicit instance matches, types with generic parameters that can unify with a specialized instance of the concept (or its superclasses) retain the obligation until instantiated; otherwise, ADTs (including recursive and mutually recursive ADTs via cycle detection), tuples, and function arrows (`TyArr` via capture mode `c`) satisfy `P` coinductively from their fields/elements/captures.
- **Given structural entailment & explicit expansion limit**: When a function's `given` constraints include an `auto concept` assumption `P T` mentioning a mode variable `c` with wanted `Cap(c, U)` obligations, the solver evaluates exact substituted and alias-expanded types via level-by-level breadth-first coinductive expansion (respecting explicit positive instance precedence at every instantiated type, resolving all direct capability obligations at each level before expanding ADTs, ordering ADT expansions canonically per level for field/variant-order independence, and skipping fields/ADTs that cannot transitively reach any remaining target variable). Regular recursive and mutually recursive types terminate via exact cycle memoization; if structural entailment exceeds the expansion count, single-term node, or cumulative work budget (whether from a non-regular higher-order/branching recursive type or an oversized type expansion) before all relevant mode variables are discharged, the compiler emits an explicit budget-limit diagnostic naming the specific limit exceeded rather than silently truncating.
- **Negative instances, safety-critical builtins & orphan rule**: `instance !P T` opts `T` out of `P` (and any sub-concept whose superclass chain includes `P`). Ordinary user `auto concept`s allow both positive (`instance P T`) and negative (`instance !P T`) overrides; the safety-critical built-in `auto concept` (`Send`) disallows explicit positive instances outside the bundled stdlib so user code cannot forge thread-safety proofs (only `instance !Send T` opt-outs are permitted). Conflicting positive/negative instances and orphan instances (checked after full type-alias parameter substitution) are rejected at compile time.
- **Mode kind discipline**: Closure mode variables (`a ->[c] b`) and mode-polymorphic value annotations (`local[m] T`) occupy a dedicated `Mode` kind disjoint from value kind `*`; a variable appearing in `->[c]` or `local[m]` cannot also be used as a value type.
- **SemVer boundary on `pub opaque data`**: Non-prelude `auto concept`s declared outside an opaque type's defining module do not inspect private fields unless an explicit `instance P T` is declared. Same-module `auto concept`s and prelude `Send` penetrate `pub opaque data`.

### 6.3 Generic Deriving (Zero-Keyword)
Structural `Generic` representations (`Unit`, `Field`, `Ctor`, `Datatype`, `CStruct`, `Prod`, `Sum`, `Proxy`) are synthesized automatically by the compiler. Types can derive Concepts inline with a trailing `: Concept1, mod.Concept2` clause (after `{ ... }` or `(...)`) or via bodyless instances; inline deriving generates `C p` only for `*`-kinded type parameters `p` referenced in the type's fields (skipping unused phantom parameters and non-`*` `KCap`/`KEff`/higher-kinded parameters; write an explicit `instance (C (f a)) => C (T f a)` for higher-kinded premises):
```sidra
pub data User {
    name: String,
    age: Int,
} : Eq, Ord

pub data Pipe(Int) : Eq
```
Or derive on an existing type without inline suffixes:
```sidra
pub data Member {
    id: Int,
    active: Bool,
}

instance Eq Member
```

### 6.4 Coherence & Orphan Rule
- **Coherence (No Overlapping Instances)**: Two instances for the same Concept whose head type arguments unify (including duplicate instances or overlaps with built-in instances) are rejected with a compile-time type error.
- **Orphan Rule**: In library packages, an `instance C T1 ... Tn` is valid **only if** the current package owns the Concept `C` or at least one of the head type constructors `T1 ... Tn`. Violations are rejected at load/check time.

---

## 7. Pattern Matching & Exhaustiveness

Supported patterns:
- Variable (`x`), Wildcard (`_`)
- Literal (`0`, `"hi"`, `'a'`, `true`, `()`)
- Tuple (`(a, b)`)
- Constructor (`Cons(h, t)`, `Some(v)`)
- Record (`Point { x, y }`, `EAdd { lhs, rhs }`)

The compiler runs **Maranget's pattern-matrix specialization algorithm** (`src/infer.sdr`) to reject non-exhaustive `match` expressions statically. Verified Core Sidra guarantees total elimination of `Trap.matchFailure` (see `formal/CoreSidra/Exhaustive.lean`).

---

## 8. Modules, Visibility & Resolution

- **Path-as-Module**: Every `.sdr` file maps directly to its dotted path relative to the source root (`foo/bar.sdr` → `foo.bar`, `foo/mod.sdr` → `foo.mod`). `use pkg.sub.item.{sym1, sym2 as s2}` resolves `pkg/sub/item.sdr` on demand.
- **Explicit `use` Only**: All cross-module references (in expressions, types, concepts, capabilities, and effect arms) require an explicit `use` declaration in the current file (except prelude symbols such as `Option`/`Result`/`From`/`Iterable`/`Mappable`/`Reflect`/`Reify`). Unimported module paths (e.g., calling `std.list.listRev(xs)` or `helper.run()` without `use`) are rejected with `error[import]` and a `hint: add 'use ...'` diagnostic rather than implicitly loading modules from expressions.
- **Umbrella Modules**: `foo.sdr` may coexist with `foo/*.sdr`.
- **Imports**:
  - `use foo.bar` — qualified module import (`bar.sym` and `foo.bar.sym`)
  - `use foo.bar as b` — aliased module import (`b.sym` and `foo.bar.sym`)
  - `use foo.bar.{a, b as c}` / `use foo.bar.a` — selective item import (also allows full-path `foo.bar.sym`)
  - `use foo.bar.*` — glob import (also allows full-path `foo.bar.sym`)
- **Visibility**: Top-level declarations are private by default; prefix with `pub` (`pub def`, `pub data`, `pub opaque data`, `pub type`, `pub concept`, `pub effect`, `pub use`) to export. `instance` declarations are globally coherent and do not take `pub`.
- **Opaque Types**: `pub opaque data Foo a { ... }` (contextual `opaque` modifier between `pub` and `data`) exports `Foo` as a public type while hiding its constructors and struct fields from other modules. Inside the defining module, construction, pattern matching, and `.field` access work normally; outside, they are rejected at compile time and omitted from public `sidra doc` output.
- **Hermetic Package Scoping**: Dependencies are resolved per-package by alias; transitive dependencies do not leak into a consumer's namespace.

---

## 9. Memory Model, Escape Analysis & Scoped Regions

### 9.1 Escape Analysis
Before codegen, `src/core.sdr` runs a **2-phase interprocedural escape analysis**. Non-escaping `Cell` allocations (including loop-local cells) are promoted to stack slots and freed on frame return, eliminating heap allocation and write barriers.

### 9.2 Perceus Reference Counting & Slab Allocator
Escaping heap objects are managed by the pure Sidra `--freestanding` Perceus RC runtime (`runtime/src/rc_*.sdr`):
- **4 MiB TLS Slab Allocator**: Naturally aligned 4 MiB segments with 64 B `RcPage` descriptors and 254 × 16 KiB data pages covering 31 segregated size classes (16 B to 4096 B), with lock-free thread-local freelist/bump fast paths and bounded same-class/cross-class remote slab sweep.
- **Large Objects & Reuse Cache**: Objects `> 4096 B` use a dedicated large-object header with OS-zeroed `sdr_os_aligned_calloc64` and a bounded 2-slot oversize reuse cache `(1 MiB, 16 MiB]` (`16 MiB` cap).
- **Static `RcRegionV2` & FBIP Reuse**: Uniquely owned ADTs reuse memory in place via FBIP; scoped arenas use a static no-evacuation `RcRegionV2` (64 B stack frame, 16 KiB bump slab, per-thread 8-slab lock-free cache, O(1) cursor reset, re-entrancy-safe deferred drops).
- **Zero-STW Cycle Collection**: Two-phase multi-threaded cycle collection separates per-component graph breaking from user `ForeignPtr` finalizer drops with epoch-guarded pacing.
- **Runtime Controls**: `sys.gc.{trim, setThresholds, heapLiveBytes, externalLiveBytes}`, `sys.rc`, and `sys.mem` (physical/resident memory and page-size probes).

### 9.3 Scoped Regions (`ForeignPtr`, `local` Modes & Deterministic Stack Allocation)
- `Ptr` is strictly non-null (`ptrNull`/`ptrIsNull` do not exist); nullable C pointers use `Option Ptr` with a zero-cost null-pointer niche (`None` = C `NULL`, `Some(p)` = non-null `Ptr`), and integer-to-pointer conversion uses `sys.ffi.ptrFromInt(addr: Int): Option Ptr`.
- `ForeignPtr` wraps an unmanaged C allocation (`sys.ffi.foreignAlloc`, `sys.ffi.foreignNew`) tracked by GC finalizers and external-memory pressure, or an unowned foreign view without a finalizer (`sys.ffi.foreignBorrowed`).
- `sys.ffi.withForeign(fp, p -> ...)` borrows a `local Ptr` while keeping `fp` alive across the callback (including normal return, effect abort, and continuation suspension/resumption). All `sys.ffi.*` read/write/copy helpers accept `local Ptr` directly (and global `Ptr` via mode subtyping `global <: local`); `sys.ffi.offset` has mode-polymorphic type `(local[m] Ptr, Int) -> local[m] Ptr` so global pointers stay global and local pointers preserve their lexical depth even when passed as first-class values (`readF32Le` / `writeF32Le` use `Float32`).
- `local stackBytes(bytes)` and `sys.ffi.withStack(bytes, p -> ...)` allocate deterministic stack-scoped scratch memory (`local Ptr`); `local cell x`, `local Adt { ... }`, and `local x -> ...` allocate non-escaping values within the current lexical region.
- Lexical region depth tracking (`global <: local:1 <: local:2 <: ...`) statically forbids `local` values, containers holding `local` values, or `->[local]` closures from escaping their lexical scope, crossing a `Send` boundary (`Send => global`), or being stored in heap containers (`Cell`, `MutArray`, `GCHandle`, or `Actor` state).

---

## 10. Concurrency & `Send` Safety

### 10.1 Coinductive `Send` Rules
`Send` is a prelude `auto concept` coupled to the 2-axis erased mode lattice (`Send => global`):
- Scalars (`Int`, `Int32`, `Float`, `Float32`, `Bool`, `Char`, `String`, `Void`, or `--freestanding`-only `UInt16`), `AtomicInt`, `CFnPtr a`, `Simd n e`, and `Actor s` (when `s` is global / non-`local`) satisfy `Send`.
- `MVar a`, `Chan a`, `Task a`, `ImmArray a`, tuples, and ADTs satisfy `Send` structurally/coinductively whenever their element/field types satisfy `Send`.
- A closure `a ->[c] b` satisfies `Send` iff `Send c` holds, which via `Cap(c, T)` requires every captured local binding and accessed top-level global value `T` to satisfy `Send` (and therefore be global).

`Ptr`, `Cell a`, `MutArray a`, `ForeignPtr`, and any `local` value have negative `Send` semantics and are **never `Send`**.

### 10.2 Concurrency Primitives
`std.conc` provides the unified concurrency primitives (`std.task`, `std.sync`, and `std.actor` compatibility shims have been removed):
- **Structured tasks & data parallelism**: `Task a` (`spawn`, `await`, `waitAny`) and `parTabulate(n, i -> f(i)): ImmArray a` (requires `(Send a)` and `Int ->[Send] a`).
- **Synchronization primitives**: `AtomicInt`, `MVar a`, and `Chan a`.
- **Actors**: `Actor s` encapsulates arbitrary `!Send` (global, non-`local`) state `s` on a dedicated sequential mailbox thread. Initializers `() ->[Send] s` and message handlers `s ->[Send] r` require `Send` captures, guaranteeing data-race freedom.
- **Pluggable Concurrency Effect (`effect Conc`)**: `std.conc.sim` provides `effect Conc` (`yield`, `sleepMs`, `nowMs`, `isCancelled`, `cancel`, `spawn` with `->[Send]`) with a Layer 1 production handler (`runConc`, directly over `fiberScope` and M:N Fibers without extra stack-segment switching) and a deterministic single-threaded virtual-clock simulator (`runConcSim(seed, body)`, Layer 3 `Resume` + `discontinue`, portable across Native, WasmGC, JS, and `sidra eval`). Both handlers share the same structured concurrency cancellation scope rules: each `Conc.spawn` creates a child cancellation scope linked to its parent (parent cancellation propagates downward to descendants and wakes their timers, while child cancellation affects only that child and its descendants).

### 10.3 Algebraic Effects & Handlers
- **Declarations & Operations**: `[pub] effect Name tparams { def op(args): Ret, ... }` introduces a scoped algebraic effect (`effect` is contextual, zero new hard keywords). Operations are invoked as `Effect.op(args)` (supporting first-class references and `: Never` abortive operations with HM polymorphic call-site return).
- **Effect Rows**: Function arrows and `def` signatures accept an orthogonal `/ EffRow` clause (`/ {}`, `/ Clock`, `/ {Clock, Fail e}`, `/ {Clock | e}`) solved by directional effect flow (`EffIn` / `EffSub` / `EffSubMinus`) with unique effect heads per row and HOF effect polymorphism.
- **Deep Handlers (`match ... { pat -> ..., effect Op(args)[, [multi] k] -> ... }`)**: Compiled in three semantic layers (with on-demand multi-shot Selective CPS) across all four targets (`native`, `wasm-gc`, `js`, `sidra eval`):
  1. **Layer 1 (Tail-Resumptive)**: Evidence Passing with stack allocation and devirtualization.
  2. **Layer 2 (Abortive / `Never`)**: Unboxed `$EffRes` bubbling + local `abortSlot` with strict LIFO `defer` cleanup.
  3. **Layer 3 (One-Shot Fiber & Multi-Shot Selective CPS `Resume a r e` + `resumeWith`/`discontinue`/`tryDiscontinue`)**: One-shot Layer 3 compiles onto pooled guard-paged stack segments (`sdr_fiber_switch_raw`) with GC-driven scanning on `native`, and Selective CPS (`$EffCpsStep` trampoline with `$CpsMore` and native WasmGC `return_call`/`return_call_ref`) on `wasm-gc`, `js`, and `sidra eval`. Multi-shot handlers (automatic on multi-use/loop/captured implicit `resume`, or explicit contextual `, multi k` for first-class continuations) and inner Layer 3 handlers nested inside them compile via Selective CPS on all four targets (including `native`, leaving pure / L1 / L2 / one-shot Fiber paths untouched), running `defer` cleanups in strict LIFO order once per resumed branch and once via `tryDiscontinue` on 0-shot pruning. On Selective CPS paths, every statically type-visible `Resume` tail path (direct handler arm, effect-guarded `match`, `let f = resumeWith` alias, generic helper, ADT unpacking, explicit `Resume` parameter passing) guarantees O(1) trampoline stack depth; capturing `Resume` as a free variable inside an ordinary pure closure whose static type erases `Resume` (e.g. `() -> resumeWith(k, ())`) bridges synchronously and is constrained by host stack depth under deep recursive suspension (the `native` Fiber backend is not subject to this bound). Standard effects live in `std.eff` (`State`, `Ask`, `Fail`, `Emit`, `Yield`, `Clock`, `Choice`).

---

## 11. C FFI & Compilation Targets

### 11.1 Unified `extern` C ABI Surface
```sidra
// C import (no body) & typed indirect function pointer call
extern "strlen" def c_strlen(s: Ptr): Int
extern ptr def call_imp(fn: Ptr, obj: Ptr, sel: Ptr): Ptr

// C ABI value struct
pub extern data CGPoint { x: Float, y: Float }

// Pure C ABI export (symmetric with import, distinguished by `= body`)
pub extern "my_c_add" def myAdd(a: Int, b: Int): Int = a + b

// Static constructor (`@llvm.global_ctors`)
extern init def registerRuntimeClasses(): Void = ()
```
- Multiple `extern` imports may alias the same C symbol (such as `"objc_msgSend"`) with distinct non-variadic signatures.
- `extern ptr [noalloc] def ...` invokes parameter 0 (`Ptr`) as a typed C function pointer.
- `extern ["sym"] def ... = body` emits a pure C ABI symbol without a trailing closure-environment parameter, automatically wrapped in `gc_host_enter`/`gc_host_leave`.
- `cFnPtrTyped(fn)` obtains a signature-preserving `CFnPtr` for an `extern` function or a top-level monomorphic Sidra function (`cFnPtrRaw` downgrades to `Ptr`).
- `extern data` enforces C ABI value-struct layout & calling conventions (ARM64 HFA / SysV AMD64 / `sret` / `byval`) across FFI boundaries.
- `extern init[(priority)] def ...` registers a `() -> Void` static constructor in `@llvm.global_ctors`.
- `Ptr` is strictly non-null; `Option Ptr` uses a zero-cost `NULL` (`0x0`) pointer niche (`ptr` in LLVM IR / C ABI `void*`, where `None` is `NULL`) so `extern def` C FFI signatures pass and return `Option Ptr` directly.
- Stable C ABI (`extern` / `pub extern` / `--export`) applies only to C FFI types: primitives, `Ptr`, `Option Ptr`, `local Ptr`, `ForeignPtr`, `String`, `GCHandle`, `CFnPtr`, `extern data` value structs, and single-constructor 1-field transparent newtypes over them. Non-`extern data` Sidra ADTs (including sentinel-niched `Option` over GC pointers and unboxed pure nullary enums) and `MutArray`/`ImmArray` use compiler-chosen internal layouts.
- Single-constructor 1-field `data` newtypes (e.g. `data ViewHandle(Ptr)`, `data OSStatus(Int)`) pass transparently across `extern` / `extern ptr` / `extern data` boundaries with zero overhead.
- `ForeignPtr` parameters in `extern` and regular calls can auto-borrow as `local Ptr` with compiler-inserted keep-alives (lexical `local` mode prevents escape).
- `sys.gc.{pin, deref, tryDeref, unpin, isValid, raw}` (and bare prelude aliases `gcPin`, `gcDeref`, `gcUnpin`, `gcHandleIsValid`, `gcHandleRaw`) pin GC-managed values across C callbacks via typed `GCHandle a` with generational UAF checks.

### 11.2 Targets
- `native` (default, `--backend=llvm`): Host executable (Linux, macOS, Windows `x86_64-pc-windows-msvc`), object file (`-c`), or static/shared library (`--no-main`, `--export <fn>`, `--boot-sym <sym>`), with `-O0..-O3`, ThinLTO, and `--cpu[=]<native|v3|v2|portable>`.
- `native` (`--backend=native`, Phases 1–2): Pure Sidra ARM64 Mach-O backend on macOS arm64 bypassing LLVM IR emission and `clang -c` (supports `__DATA,__mod_init_func`, AAPCS64 C struct/HFA by-value FFI, `--no-main`/`--boot-sym`/`--export`/`.a`, `std.conc`/Fiber/Actor/L3 effects, NEON `std.simd`, and isolated multi-CGU caching).
- `wasm-gc`: Native WebAssembly GC (`.wasm`, zero linear-memory GC runtime) with companion `.mjs` host glue and `.d.ts` TypeScript declarations (`[target.wasm-gc]`).
- `js`: Zero-dependency ES Module JavaScript (`.mjs`) and TypeScript `.d.ts` declarations (`[target.js]`).
- `ios` / `ios-sim`: ARM64 iOS device (`arm64-apple-ios16.0`) and simulator (`arm64-apple-ios16.0-simulator`) static archives (`libsidra_runtime_ios.a` / `libsidra_runtime_ios_sim.a`) for embedding into Xcode/Swift hosts.
- `macos-app` / `ios-app` / `ios-sim-app`: Native Apple `.app` and `.appex` bundles configured via `[target.macos]` / `[target.ios]` in `sidra.toml` (with `Info.plist`, frameworks, resources, nested `PlugIns/*.appex`, and `codesign`).

---

## 12. Package Management (`sidra.toml` & MVS)

### 12.1 Manifest (`sidra.toml`)
```toml
name = "my_app"
version = "0.1.0"
# entry = "src/main.sdr"
# src_dir = "src"
# tests = ["tests/extra.sdr"]
# benches = ["benches/core.sdr"]

[deps]
crema = { git = "github.com/sidra-lang/crema", version = "0.1.0" }
local_lib = { path = "../local_lib" }

[target.native]
c_sources   = ["native/shim.c"]
c_flags     = ["-O2"]
link_flags  = ["-lm"]
exports     = ["app_init"]
owns_main   = false
boot_symbol = "my_app_boot"

[[target.native.when]]
os         = "linux"          # optional: host OS match
tool       = "nvcc"           # optional: `command -v` check (or SIDRA_DISABLE_TOOL)
pkg_config = "sdl2"           # optional: injects --cflags / --libs
compiler   = "nvcc"           # optional: custom compiler for this unit's c_sources
c_sources  = ["native/kernel.cu"]
c_flags    = ["-O3"]
link_flags = ["-lcudart"]
defines    = ["USE_CUDA=1"]

[target.wasm-gc]
exports    = ["app_init", "app_step"]
web_assets = ["host/web/index.html"]
```

### 12.2 Resolution, Caching & Overrides
- **MVS**: Selects the minimum version satisfying all dependency constraints across the graph.
- **Global Cache**: Disposable global caches (`scripts/`, `benches/`, `watch-live/`, and default `build/`, `verify/`, `jobserver/`) live under `<global-cache-root>` (`$XDG_CACHE_HOME/sidra` when absolute, else `$SIDRA_HOME/cache` when set, else `~/.cache/sidra`). `SIDRA_CACHE_DIR` overrides only the `build/` cache root and moves `verify/` (and `sf_locks/`) under it — it does not move `scripts/` or `jobserver/` (controlled independently by `SIDRA_JOBSERVER_DIR`). Bare Git repositories live in `$SIDRA_HOME/git/db/`, and extracted content-addressed package snapshots live in `$SIDRA_HOME/cache/p/<name>-<ver>-<sha256_12>/` (default `~/.sidra/cache/p/`).
- **Lockfile**: `sidra.lock` records exact `[[pkg]]` entries (`name`, `url`, `subdir`, `version`, `rev`, `sha256`).
- **Index**: Optional `$SIDRA_INDEX` static Git index maps short package names to Git URLs.
- **Local Overrides**: Untracked `sidra.local.toml` supports `[overrides]` (`"github.com/org/repo" = { path = "../repo" }`) as well as machine-local `[target.macos]`, `[target.ios]`, `[target.native]`, and `[target.wasm-gc]` overrides (e.g. local `codesign` certificates or SDK flags) without modifying `sidra.toml` or `sidra.lock`.

---

## 13. Compiler Diagnostics & Agent Tooling

- `sidra check [file.sdr] [--json]`: Runs lex, parse, load, HM inference, exhaustiveness, `Send`, contract purity, and lint checks without invoking LLVM/clang. Diagnostics use compact 1D `file:line:col: error[kind]: ...` + `near:` + `line N:` + secondary `note:` provenance/derivation chains + `hint:` (including Levenshtein "did you mean" spelling suggestions).
- `sidra verify [file.sdr|dir] [--all] [--fn <name> ...] [--check-wired] [--protocol [--steps N] [--induction]] [--equiv fast=spec] [--bound-adt D] [--float-model ieee|real] [--json] [--solver z3] [--timeout 5000] [--no-implicit]`: Runs Z3-backed SMT static verification on `verified def` functions (or all functions with `--all`) for `requires`/`ensures`/`invariant`/`decreases`/`modifies`/`assert`, division-by-zero, bounds safety, and 0-CFA kernel wiring.
- `sidra version` / `--version` / `-V`: Prints the installed Sidra version (`sidra 0.12.0`).
- `sidra test [--watch] [--doc] [--filter <pat>] [--timeout <ms>] [--contracts=check|erase]`: Runs `tests/*.sdr` or fenced `///` doctests (`--doc`) with `--contracts=check` enabled by default.
- `sidra bench [file.sdr|filter] [--iters N] [--warmup N] [--rounds N] [--filter <pat>] [--json]`: Runs microbenchmarks in project mode (`benches/*.sdr`, `benches = [...]`, or `bench_*` functions) or standalone script mode using `std.bench` (`blackBox` polymorphic optimization barrier, warmup + multi-round stats).
- `sidra doc [module|file] [--all] [--html [--out <dir>]] [--json]`: Prints public signatures and `///` doc comments for `std.*`, `sys.*`, and project/dependency modules, emits JSON metadata (`--json`), or generates a static searchable HTML documentation site (`--html`).
- `sidra fmt [--check] [--write] [--stdout] [paths...]`: Formats `.sdr` source files in canonical 2-space indentation and same-line `{` braces (verified structurally against the AST; also powers LSP document formatting).
- `sidra cache [status | gc [--dry-run|--max-age <dur>|--keep-gens <n>|--max-gb <n>|--max-mb <n>|--keep-legacy|--all] | clean [--scripts|--cgu|--native|--proj|--verify|--packages|--all]]`: Inspects, garbage-collects, or cleans disposable caches under `<global-cache-root>` / `SIDRA_CACHE_DIR` (and reports/reclaims legacy disposable `~/.sidra/cache/` entries). `gc --all` prunes disposable caches with TTL=0 and never deletes packages in `$SIDRA_HOME/cache/p/`; `clean --verify` clears verification proofs; `clean --all` includes `--packages` only under the default build cache root (when a custom `SIDRA_CACHE_DIR` is set, both `gc --all` and `clean --all` skip global packages).
- `sidra guide`: Prints the built-in [`AGENT_GUIDE.md`](../AGENT_GUIDE.md).
- `sidra lsp`: Starts the built-in JSON-RPC 2.0 Language Server over stdio (live diagnostics, hover with inferred types and `///` docs, go-to-definition, find references, scope-aware rename, inlay hints, quick-fix code actions, document symbols, and completion).
- `sidra build --dump-core <file.sdrcore>`: Emits Core Sidra S-expressions for translation validation against the Lean 4 checker (`make verify-core`).

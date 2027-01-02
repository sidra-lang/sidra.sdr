# Packages, Targets & FFI Interop

This document covers Sidra **`v0.12.0`**'s decentralized Git/MVS package manager (`sidra.toml`), local overrides (`sidra.local.toml`), native compilation (`--backend=llvm` default and pure Sidra Roast `--backend=native` targeting macOS/iOS arm64 Mach-O, Linux arm64/x86_64 ELF64, and Windows x86_64 PE/COFF, plus `--cpu`), conditional native builds (Linux, macOS, and Windows `x86_64-pc-windows-msvc`), and cross-compilation to `wasm-gc`, `js` (ES Module + `.d.ts`), `ios`, `ios-sim`, and native Apple `.app`/`.appex` bundles (`macos-app`, `ios-app`, `ios-sim-app`).

---

## 1. Package Manifest (`sidra.toml`)

A minimal `sidra.toml`:

```toml
name = "my_app"
version = "0.1.0"
# entry = "src/main.sdr"   # Optional; defaults to src/main.sdr or src/<name>.sdr
# src_dir = "src"          # Optional; defaults to "src"
```

### Dependencies (`[deps]`)

Packages are identified by Git URLs, `owner/repo` shorthands, short names (via `$SIDRA_INDEX`), or local filesystem paths:

```toml
[deps]
crema    = { git = "github.com/sidra-lang/crema", version = "0.1.0" }
subpkg    = { git = "github.com/org/monorepo", subdir = "packages/sub", rev = "main" }
local_lib = { path = "../local_lib" }
```

CLI commands:
```sh
sidra add github.com/sidra-lang/crema --version 0.1.0
sidra add ../local_lib --as my_local
sidra remove my_local
sidra fetch     # Materialize dependencies into $SIDRA_HOME/cache/p/
sidra update    # Re-resolve remote tags/revs and update sidra.lock
```

### Minimal Version Selection (MVS) & `sidra.lock`

- Sidra uses **MVS** over treeless bare clones (`git clone --filter=blob:none`).
- Resolved packages are stored content-addressed in `$SIDRA_HOME/cache/p/<name>-<ver>-<sha256_12>/` (default `~/.sidra/cache/p/`; disposable build, script, and verification caches use XDG `~/.cache/sidra/`).
- `sidra.lock` pins every `[[pkg]]` with `name`, `url`, `subdir`, `version`, `rev`, and `sha256`. Commit `sidra.lock` for reproducible builds.

### Local Overrides (`sidra.local.toml`)

During multi-repo development, create an untracked `sidra.local.toml` (automatically ignored by `sidra init`'s `.gitignore`):

```toml
[overrides]
"github.com/sidra-lang/crema" = { path = "../crema" }

# Optional machine-local target & code-signing overrides (keeps sidra.toml CI-portable):
[target.macos]
codesign = "Apple Development"
```

---

## 2. Native Target, Backends & C/ObjC/CUDA Interop (`[target.native]`)

Native builds default to `--backend=llvm` (LLVM 20 with `-O2`, ThinLTO, and `--cpu[=]<native|v3|v2|portable>`). For fast cold builds, `--backend=native` selects the self-hosted pure-Sidra **Roast** native backend, which skips LLVM IR emission and `clang -c` for Sidra compilation/object emission and directly emits Mach-O (`arm64` macOS/iOS/Simulator + `.app`/`.appex` bundles), ELF64 (`arm64`/`x86_64` Linux), and PE/COFF (`x86_64` Windows) object files (archiving, native `c_sources` compilation, and linking still invoke external platform tools such as `libtool`/`lld-link`/archiver and host `cc`):

```sh
sidra build --backend=native -o build/app src/main.sdr
sidra build --backend=llvm --cpu=v3 --release
```

```toml
[target.native]
c_sources   = ["host/native/macos_host.m"]
c_flags     = ["-fobjc-arc", "-O2"]
link_flags  = ["-framework", "Cocoa", "-framework", "QuartzCore"]
exports     = ["app_init", "app_step"]
owns_main   = true
boot_symbol = "my_app_boot"
```

- **`owns_main = true`**: Omits Sidra's C `main()` wrapper so the native host (e.g., Cocoa/UIKit) owns the entry point and calls `boot_symbol` + exported Sidra functions.
- **`exports`**: Preserves the listed Sidra symbols with C ABI visibility.

### Conditional Native Rules (`[[target.native.when]]`)

Use `[[target.native.when]]` for OS-, tool-, or `pkg-config`-conditional compilation:

```toml
[[target.native.when]]
os         = "linux"
pkg_config = "sdl2"
defines    = ["HAVE_SDL2=1"]

[[target.native.when]]
tool       = "nvcc"
compiler   = "nvcc"
c_sources  = ["native/kernel.cu"]
c_flags    = ["-O3"]
link_flags = ["-lcudart"]
defines    = ["USE_CUDA=1"]
```

Predicates:
- `os`: Matches host OS string.
- `tool`: Checks `command -v <tool>` (can be disabled in CI/testing via `SIDRA_DISABLE_TOOL=<tool>`).
- `pkg_config`: Checks `pkg-config --exists <name>` and automatically appends `--cflags` / `--libs`.

---

## 3. WebAssembly GC (`[target.wasm-gc]`)

Compile directly to native WebAssembly GC (`.wasm`, zero linear-memory GC runtime) with companion `.mjs` host glue and `.d.ts` TypeScript declarations:

```toml
[target.wasm-gc]
exports    = ["add", "parseDoc"]   # defaults to root module `pub def`s when omitted
web_assets = ["host/web/index.html"]
dts        = true                  # emit companion `.d.ts` alongside `.wasm` + `.mjs` glue (default: true)
owns_main  = false                 # true skips auto-invoking `main()` in companion `.mjs` glue
```

Build directly or as a project:
```sh
sidra --target wasm-gc -o app.wasm app.sdr    # emits app.wasm + app.mjs + app.d.ts
sidra build --target wasm-gc                  # emits build/<name>.wasm + .mjs + .d.ts
```

---

## 4. JavaScript / TypeScript (`[target.js]`) & Zero-Server Playground

```toml
[target.js]
exports    = ["add", "parseDoc"]   # defaults to root module `pub def`s when omitted
web_assets = ["host/web/index.html"]
dts        = true                  # emit companion `.d.ts` TypeScript declarations (default: true)
owns_main  = false                 # true skips auto-invoking `main()` on module import
```

Build directly or as a project:
```sh
sidra --target js -o app.mjs app.sdr      # emits app.mjs + app.d.ts
sidra build --target js                   # emits build/<name>.mjs + build/<name>.d.ts
```

---

## 5. iOS, macOS `.app` & `.appex` Bundles (`ios`, `ios-sim`, `macos-app`, `ios-app`, `ios-sim-app`)

Build static runtime archives once in `sidra.sdr`:
```sh
make runtime-ios runtime-ios-sim
make install
```

### Static Libraries (for Xcode / Swift embedding)
```sh
sidra build --target ios --no-main --export app_init --export app_step -o build/libapp_ios.a
sidra build --target ios-sim --no-main --export app_init --export app_step -o build/libapp_iossim.a
```

### Native Apple App & App Extension Bundles (Pure Sidra, No Xcode Project Needed)
Configure `[target.macos]` and/or `[target.ios]` in `sidra.toml`:

```toml
[target.macos]
bundle_id    = "com.example.myapp"
bundle_name  = "MyApp"
min_os       = "14.0"
frameworks   = ["Cocoa", "QuartzCore", "ScreenCaptureKit"]
lsui_element = true
icon         = "Resources/AppIcon.icns"
resources    = ["Resources/Dicts"]
entitlements = "Resources/app.entitlements"
codesign     = "-"

[target.ios]
bundle_id            = "com.example.myapp"
bundle_name          = "MyApp"
min_os               = "16.0"
frameworks           = ["UIKit", "Foundation", "QuartzCore"]
is_extension         = false         # set true for `.appex` (`-fapplication-extension -e _NSExtensionMain`)
extension_point      = "com.apple.keyboard-service"
principal_class      = "MyController"
provisioning_profile = "iOS/embedded.mobileprovision"
embed_extensions     = ["../my_keyboard/build/MyKeyboard.appex"]
codesign             = "-"
```

Build and run directly from the CLI:
```sh
sidra build --target macos-app
sidra run --target macos-app
sidra build --target ios-sim-app
sidra run --target ios-sim-app
sidra build --target ios-app
```

---

## 6. Module Layout & Package Scoping

- **Path-as-module**: `use my_lib.math.vec2.{Vec2, dot}` loads `src/math/vec2.sdr` (or from `my_lib`'s `src_dir`).
- **Hermeticity**: A package only sees dependencies declared in its own `sidra.toml` `[deps]`.
- **Orphan Rule**: Library packages may only define `instance Concept Type` if the package owns `Concept` or `Type`.

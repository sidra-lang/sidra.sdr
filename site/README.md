# Sidra Official Website & Documentation Generator (`site/`)

Pure Sidra static website and unified documentation generator built directly on official `sidra-lang` packages (zero Node/Python build dependencies):

- **`sidra-lang/html.sdr`**: Type-safe HTML5 combinators, `Document` builder, and O(N) XSS-safe renderer (used by both `site/` and `site/web/`).
- **`sidra-lang/markdown.sdr`**: CommonMark + GFM Markdown parser & AST; `src/md_render.sdr` is a thin AST-to-`html.Node` adapter adding GitHub-compatible heading anchors, TOC extraction, cross-doc relative link rewriting, and syntax highlighting.
- **`sidra-lang/json.sdr`**: RFC 8259 JSON parser & serializer for `sidra doc --json` and `search-index.json` (used by both `site/` and `site/web/`).
- **`sidra-lang/cli.sdr`**: Declarative CLI option/flag parsing and `--help` output.
- **Thin site glue**:
  - `src/highlight.sdr`: Lexical syntax highlighter for Sidra (with cross-module type links), Shell, and TOML.
  - `src/api.sdr`: Extracts `std.*` / `sys.*` metadata via `sidra doc --json` and renders `/api/index.html` + per-module pages.
  - `src/home.sdr` & `src/theme.sdr`: Bourbon Sidra minimalist flat homepage, layout chrome, and stylesheet.
  - `src/main.sdr`: Generator entry point + built-in `--verify-links` relative path & `#anchor` verifier.
  - `web/src/main.sdr` + `web/boot.mjs`: Pure Sidra `--target js` zero-dependency ES Module (`assets/sidra-web.mjs`) for instant search (`/` or `Cmd+K`), theme cycling, TOC scroll-spy, and copy labels.

## Local Build & Preview

```sh
cd site
sidra fetch && (cd web && sidra fetch)
sidra check && (cd web && sidra check)
sidra run --release -- --repo-root .. --out _site --verify-links
```

Preview `_site/` with any static file server (all links are relative, so it works identically at `/`, `/sidra.sdr/`, or a custom domain).

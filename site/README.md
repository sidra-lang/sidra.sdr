# Sidra Official Website & Documentation Generator (`site/`)

Pure Sidra static website and unified documentation generator (zero Node/Python build dependencies):

- **HTML DSL (`src/html.sdr`)**: Type-safe composable HTML builder with automatic text/attribute escaping.
- **Markdown Renderer (`src/markdown.sdr`)**: Renders `docs/GETTING_STARTED.md`, `docs/SPEC.md`, `docs/PACKAGES_AND_TARGETS.md`, `docs/DEBUGGING.md`, `AGENT_GUIDE.md`, and `formal/SPEC.md` with GitHub-compatible heading anchors, right-hand TOC, pipe tables, copy buttons, relative cross-doc link rewriting, and Sidra/Shell/TOML syntax highlighting (`src/highlight.sdr`).
- **API Reference (`src/api.sdr`)**: Extracts `std.*` and `sys.*` metadata live via `sidra doc --json` (parsed by `src/json_mini.sdr`) and renders `/api/index.html` plus per-module pages with cross-module type links.
- **Frontend Interactivity (`web/src/main.sdr`)**: Compiled via `sidra build --target js` into a zero-dependency ES Module (`assets/sidra-web.mjs`) powering instant search (`/` or `Cmd+K`), light/dark/system theme cycling, TOC scroll-spy, and copy labels, wired to the DOM by `web/boot.mjs`.
- **Built-in Link Verifier (`--verify-links`)**: Checks every internal relative `href`/`src` and `#anchor` fragment across all generated HTML pages.

## Local Build & Preview

```sh
cd site
sidra check && (cd web && sidra check)
sidra run --release -- --repo-root .. --out _site --verify-links
```

Preview `_site/` with any static file server (all links are relative, so it works identically at `/`, `/sidra.sdr/`, or a custom domain).

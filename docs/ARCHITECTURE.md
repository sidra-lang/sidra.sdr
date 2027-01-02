# Sidra Compiler Cache & Verification Internals

This document captures internal storage layout and concurrency details extracted from [`AGENT_GUIDE.md`](../AGENT_GUIDE.md) so the quick reference stays focused on writing and checking Sidra code.

## Cache Root Resolution & Package Storage

- Global disposable cache root (`scripts/`, `benches/`, `watch-live/`, plus default `build/`, `verify/`, `sf_locks/`, and `jobserver/`):
  1. `$XDG_CACHE_HOME/sidra` (when `XDG_CACHE_HOME` is an absolute path)
  2. `$SIDRA_HOME/cache` (when `SIDRA_HOME` is explicitly set)
  3. `$HOME/.cache/sidra` (default XDG fallback; `$USERPROFILE/.cache/sidra` on Windows)
- `SIDRA_CACHE_DIR` overrides **only** the `build/` cache root and moves `verify/` and `sf_locks/` under `$SIDRA_CACHE_DIR/{verify,sf_locks}` — it does **not** move `scripts/`, `benches/`, `watch-live/`, or `jobserver/`.
- `SIDRA_JOBSERVER_DIR` overrides the `jobserver/` directory independently (defaults to `<global-cache-root>/jobserver`).
- Bare Git repositories live in `$SIDRA_HOME/git/db/`; extracted content-addressed package snapshots live in `$SIDRA_HOME/cache/p/<name>-<ver>-<sha256_12>/` (default `~/.sidra/cache/p/`).
- Disposable caches are never written to deprecated `$HOME/.sidra/cache` once XDG cache is active (default package snapshots still live in `$SIDRA_HOME/cache/p/`, i.e. `~/.sidra/cache/p/`); `sidra cache status` reports leftover legacy entries and `sidra cache gc` safely reclaims allowlisted legacy flat and deprecated home-cache files without touching unrelated user files or `$SIDRA_HOME/cache/p/`.

## Single-Flight Deduplication & Cross-Worktree Frontend CAS

- Cold CGU `.o`, native `.o`, frontend `check`, and `verify` proof misses use cross-process Single-Flight deduplication (`sf_locks/sf_<3hex>.lock`, OS-kernel auto-released on crash) so concurrent worktrees compile, check, or prove each cold key once and reuse the atomically published artifact.
- Cross-worktree frontend caching stores immutable content-addressed `.sdri` / `chk` / `devcgu` snapshots indexed by per-worktree tips (`chktip_*.tip`, `devtip_*.tip`) plus bounded shared multi-tip rings (`chkring_*.ring`, `devring_*.ring`, serialized by leaf `ring_locks/ring_<2hex>.lock` locks and preserving slot-0 base anchors across sibling worktree edits).
- Stage-gated closure-scoped per-module frontend metadata/IR CAS (`cmod_*.sdrmeta` at `CoreChecked`, `bmod_*.sdrbuild` at `TypedOnly`) enforces stage subsumption so build-only artifacts never satisfy `sidra check`, keyed by compiler fingerprint, lint/flag configuration, transitive dependency interface digests, `ConceptQueryDep` fingerprints, and source hashes.

## Three-Tier Sharded Build Cache Governance

Layout: `build/gen/g_<16hex>/{cgu,proj/{deps,sdrbuild,sdri,sdrmeta}}/<xx>/` + shared `build/native/<xx>/` + `verify/<xx>/` (2-hex prefix sharding).

1. **Compiler generation isolation**: Content-hashes the compiler executable (backed by `stat_v1.idx`) so byte-identical compiler copies share one generation, while automatically reclaiming superseded/deleted compiler generations and protecting the active compiler and installed `$SIDRA_HOME/bin/*` builds (`SIDRA_CACHE_KEEP_GENS=3`, `SIDRA_CACHE_GEN_GRACE_SECS=600`).
2. **Idle TTL decay**: `SIDRA_CACHE_TTL_DAYS=14` (`--max-age <N>d|<N>h|<N>m|<N>s`) paired with throttled lazy `mtime` touch (`SIDRA_CACHE_TOUCH_INTERVAL_SECS=3600`, zero write syscalls on hot builds) expires abandoned branches and orphaned `watch-live/` or temp artifacts without evicting active multi-project caches.
3. **High-watermark / disk-free safety backstop**: `SIDRA_CACHE_MAX_MB=2048` (2 GiB hard cap evicting oldest-mtime entries down to 1.5 GiB soft watermark; `SIDRA_CACHE_MAX_GB` also supported), `SIDRA_CACHE_MIN_FREE_GB=10`, auto-GC throttled by `SIDRA_CACHE_GC_INTERVAL_SECS=300` (disable via `SIDRA_CACHE_NO_AUTO_GC=1`).

## Verification Proof CAS (`sidra-verify-v2`)

- Only successful unbounded `unsat` proofs are reused across `verify` invocations (including `verify --freestanding`), with cross-process Single-Flight deduplication via `sf_locks/` (sibling of `verify/`).
- Each verified function / `--equiv` pair resets its SMT fresh-symbol counter at emission time so unchanged obligations emit byte-identical raw SMT-LIB2 regardless of preceding functions, `--fn` filters, or unrelated edits.
- SHA-256 keys (`sidra-verify-v2`) content-address the raw pruned SMT-LIB2 bytes (zero text re-parsing), SMT logic, solver protocol + `--version` string, and solver check tactic — independent of compiler binary hash (`sidra_bin_hash`), worktree path, solver binary path/inode, and `--timeout`. `unknown`/`timeout`/`sat`/`error` are never published.
- Proof files live in `<verify-root-parent>/verify` (`$SIDRA_CACHE_DIR/verify` when `SIDRA_CACHE_DIR` is set, otherwise `<global-cache-root>/verify`) and participate in `sidra cache status`, `sidra cache gc` (Tier 2 TTL + Tier 3 LRU watermark), and `sidra cache clean --verify`. Pass `--no-cache` or set `SIDRA_NO_CAS=1` to skip both lookup and publication.

## Machine-Global Jobserver

- `sidra build` (`clang`/native/Apple compile, archiver, and linker) and `sidra verify` (Z3/Bitwuzla/CVC5) coordinate heavy leaf subprocesses across concurrent `sidra` processes via an OS-native `flock`/`LockFileEx` slot pool in `$SIDRA_JOBSERVER_DIR` (default `<global-cache-root>/jobserver`; independent of `SIDRA_CACHE_DIR`; slots opened with `O_CLOEXEC`, auto-released on termination).
- `sidra test` clamps local worker fanout to `SIDRA_MAX_GLOBAL_JOBS` without holding a physical slot while running user code, preserving strict lock ordering (`cache.lock` -> `Single-Flight` -> `Jobserver`).
- Total slots default to host CPU count (`numCpu()`); override with `SIDRA_MAX_GLOBAL_JOBS=<N>` (`0` disables).

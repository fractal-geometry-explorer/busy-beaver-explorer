# Shared Lean build cache (`/mnt/project-files/lean-cache`)

Once the "lean-build-cache" merge-train patch is on main, `tools/lean/check.sh` and `tools/lean/check_native.sh`
reuse compiled `.olean` and native `.o` files instead of rebuilding them. Nothing to configure: the scripts use
`/mnt/project-files/lean-cache` when it exists.

- Key = SHA-256 of (lean --version, module name, source file, keys of its imports). Any change to a file or
  anything it imports changes the key, so a stale hit is not possible; a hit gives exactly the file lean would write.
- Stored: every module of the shared library (TM.*), and machine modules that took at least 3 s to compile
  (`LEAN_CACHE_MIN_SECONDS`). Quicker modules are rebuilt (cheaper than the space).
- Also reused locally: `out/<module>.olean.key` records the key, so a second check of an unchanged folder takes
  about 0.2 s.
- Size: capped at 300 MB (`LEAN_CACHE_MAX_MB`) by `tools/lean/cache_prune.sh`, run now and then by check.sh;
  least recently used entries go first. Deleting anything in the cache is always safe.
- `LEAN_CACHE=off tools/lean/check.sh ...` compiles and checks everything again (use it for a final
  independent check, or if you suspect the cache).
- Measured 6 Dec 2026 (4-core thread machine): library + tests 11-14 s cold, 0.4 s from the cache, 0.2 s
  unchanged; Lean toolchain install (scripts/setup-lean.sh) 25 s, not cached (3.2 GB unpacked).

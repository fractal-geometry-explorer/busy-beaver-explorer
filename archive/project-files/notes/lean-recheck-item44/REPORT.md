# Item 44: every Lean folder rebuilt from scratch (14 December 2026)

**Result: all 611 `*/lean/check.sh` folders pass at busy-beaver-explorer `a2ae6b0e` (main after merge train 81).**
No proof has rotted. No `sorry` anywhere in the sources or the build output.

## How it was run
- Fresh container, Lean 4.34.0 installed by `scripts/setup-lean.sh`, fresh checkout with `git clean -fdx`.
- Shared build cache (`/mnt/project-files/lean-cache`) **not used**: `LEAN_CACHE` pointed at a new, empty local
  directory, so the TM library was compiled once and every machine module was compiled and checked by Lean again.
- 4 folders at a time, 40-minute cap per folder. Longrun jobs `lean-recheck-item44-main` (and `-extra2` for the extra scripts).
- Per-folder results: `main_results.tsv` (time, script, exit code, seconds, sorry warnings, warnings, errors).
- Total: 12.9 core-hours.

## Findings
1. **All 611 pass** (exit 0, 0 errors, 0 sorry).
2. **Memory:** `1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA` was killed by the out-of-memory killer when it ran beside
   3 other folders on a 15 GB machine. Alone it passes in 110 s, but Lean's peak is **13.7 GB**. Running it in
   parallel with anything else on a thread machine will fail. Worth a note in its check.sh, or splitting the heavy file.
3. **Close to the 40-minute cap** (could start timing out on a slower machine):
   `1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---` 37 min, `1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC---` 36 min,
   `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` 26 min, `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---` 21 min,
   `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD` 21 min (4 folders in parallel, so each had about one core).
4. **Warnings only:** 2,640 warnings in 77 folders, all cosmetic (unused simp arguments, deprecated `if_pos`/`if_neg`/
   `if_true`/`if_false`, unused variables). 1,230 of them are in `1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA`.
   None are errors yet, but the deprecations will become errors when the toolchain moves past 4.34.
5. **Declared axioms:** 8 files declare a DeepMind import axiom (`deepmind_halts`, `deepmind_not_halts`,
   `deepmind_halts_iff`) on purpose; every other `#print axioms` output is `propext`, `Classical.choice`,
   `Quot.sound`, plus `Lean.ofReduceBool`-style native_decide axioms in the folders that use native_decide (BB6b to BB6e,
   H141594, H141950).
6. **Lean files no lean/check.sh builds:** 547 files (416 with theorems). Most are built by 112 other scripts
   (`check_big.sh`, `check_far.sh`, `check_return62.sh`, `check_end.sh`, ...), which assume their folder's `check.sh`
   ran first. Those are being rerun separately (section below). 15 files sit in folders with no check script at all
   (`bb6-holdout/lock/*.lean`, `crosscheck/deep/lean`, three `py/` folders).

## Extra scripts (check_big.sh and friends)
Run by longrun job `lean-recheck-item44-extra2`, 3 at a time, each after its folder's `check.sh`, 40-minute cap.
Results: `extra_results.tsv` (10.3 core-hours).

- **90 machine scripts.** 87 passed in the run. `check_return62.sh` was killed by my own cleanup in the run and
  **passes** on a rerun (13 min). `check_far.sh` of `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---` hit the 40-minute
  cap (its comment says about 40 minutes); rerun alone with a 90-minute cap it **passes** in 38 min (`rerun2.tsv`).
- So **89 of the 90 machine scripts pass**, and the 90th is the generator bug below.
- **One real break:** `bb6-1RB1RA_1RC1LB/lean/check_cycles.sh K` with no passes (PASSES=0, e.g. `check_cycles.sh 16`)
  fails: `cycle_gen.py` writes `obtain ⟨j, h⟩ := ⟨_, (lvl16).1⟩` in `blank_runs_cycles`, an anonymous constructor with
  no expected type, so `blank_runs_cycles` gets `sorryAx`. Committed `CycleRun.lean` (K=35 with passes) uses the other
  branch (`orbit_end`) and is fine. Fix (one line in cycle_gen.py: `(lvl{k}).1`) tested on the generated file:
  `blank_runs_cycles` then depends on `propext, Classical.choice, Quot.sound` only. Queued as merge-train patch
  `lean-recheck-item44`.
- **Not machine checks** (helpers under `tools/` and `scripts/`, listed because they call lean): the DeepMind builds need
  Mathlib from cache.mathlib.org, which this network blocks; `check_native.sh`, `rsim_sweep.sh`, `orbits.sh`,
  `wordrun/build.sh` need arguments or a prior build. Not failures of any proof.
- **Not run:** `holdouts/check_all.sh` (repeats the main pass), and the multi-hour scripts: `check_orbit.sh`
  (3 to 9 CPU-h), `check_bound.sh` (15.5 h), the two `check_halt.sh` (3 h each), the sibling `check_big.sh` of
  `1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---` (2.7 h), `check_kernel.sh` (3 CPU-h), the vampire `run.sh` (256 GB).

## Gaps that remain
- 15 Lean files have no check script at all: `bb6-holdout/lock/*.lean` (8, except `lean_maps/`), `crosscheck/deep/lean`,
  and files under three `py/` folders.
- The multi-hour scripts above were not rerun.

## Multi-hour scripts (15 December, longrun job lean-recheck-item44-long2)
All six runnable ones pass (`long_results.tsv`). Both `check_halt.sh` and `check_orbit.sh native` had rotted (stale
hard-coded TM module list for the native library: `undefined symbol: initialize_TM_Sync`); fixed and queued as
merge-train patch `lean-long-recheck-item44`. Not rerun: `check_bound.sh` (one 15.5 h process), vampire `run.sh` (256 GB).

# Item 44: every Lean folder rebuilt from scratch (14 December 2026)

**Result: all 611 `*/lean/check.sh` folders pass at busy-beaver-explorer `a2ae6b0e` (main after merge train 81).**
No proof has rotted. No `sorry` anywhere in the sources or the build output.

## How it was run
- Fresh container, Lean 4.34.0 installed by `scripts/setup-lean.sh`, fresh checkout with `git clean -fdx`.
- Shared build cache **not used**: `LEAN_CACHE` pointed at a new, empty local
  directory, so the TM library was compiled once and every machine module was compiled and checked by Lean again.
- 4 folders at a time on a 4-core, 15 GB machine, 40-minute cap per folder.
- Per-folder results: `main_results.tsv` in the project notes (notes/lean-recheck-item44/) (time, script, exit code, seconds, sorry warnings, warnings, errors).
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
3 at a time, each after its folder's `check.sh`, 40-minute cap.
Results: `extra_results.tsv` (10.3 core-hours).

- **90 machine scripts.** 87 passed in the run. `check_return62.sh` was killed by my own cleanup in the run and
  **passes** on a rerun (13 min). `check_far.sh` of `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---` hit the 40-minute
  cap (its comment says about 40 minutes); rerun alone with a 90-minute cap it **passes** in 38 min (`rerun2.tsv`).
- So **89 of the 90 machine scripts pass**, and the 90th is the generator bug below.
- **One real break:** `bb6-1RB1RA_1RC1LB/lean/check_cycles.sh K` with no passes (PASSES=0, e.g. `check_cycles.sh 16`)
  fails: `cycle_gen.py` writes `obtain ⟨j, h⟩ := ⟨_, (lvl16).1⟩` in `blank_runs_cycles`, an anonymous constructor with
  no expected type, so `blank_runs_cycles` gets `sorryAx`. Committed `CycleRun.lean` (K=35 with passes) uses the other
  branch (`orbit_end`) and is fine. Fix (one line in cycle_gen.py: `(lvl{k}).1`) tested on the generated file:
  `blank_runs_cycles` then depends on `propext, Classical.choice, Quot.sound` only. Fixed in the same commit as this note.
- **Not machine checks** (helpers under `tools/` and `scripts/`, listed because they call lean): the DeepMind builds need
  Mathlib from cache.mathlib.org, which the checking container could not reach; `check_native.sh`, `rsim_sweep.sh`, `orbits.sh`,
  `wordrun/build.sh` need arguments or a prior build. Not failures of any proof.
- **Not run:** `holdouts/check_all.sh` (repeats the main pass).

## The multi-hour scripts (15 December 2026, main at `a1105763`)
Same setup, run in chunks of under 2 hours. Six of the seven pass:

| script | result | time |
|---|---|---|
| sibling `check_big.sh` of `1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---` | passes; `never_halts_kernel`: propext, Classical.choice, Quot.sound | 21 min |
| `check_halt.sh` of `1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1RE---` | **was broken**, passes with the fix below (HALT CHECKED) | 72 min |
| `check_halt.sh` of `1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1RE---` | **was broken**, passes with the fix below (HALT CHECKED) | 73 min |
| `bb6-1RB1RA_1RC1LB/lean/check_orbit.sh kernel` | passes; `blank_runs_1_4e16`: propext, Classical.choice, Quot.sound | 30 min (4 cores) |
| `bb6-1RB1RA_1RC1LB/lean/check_orbit.sh native` | **was broken**, passes with the fix below | about 100 min (4 cores, over two chunks) |
| `check_kernel.sh` of `1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_---1LA` | passes; `nonhalt_kernel`: propext, Quot.sound | 67 min (4 cores) |

**The rot:** these three scripts compile the shared TM library to C for `native_decide` from a hard-coded list of
modules (`Basic Fin CTL ListFrame`, or `TM/Basic TM/Fin TM`). Since the library gained `TM.Sync` and later modules,
`TM.lean` imports them, so the shared object lacked their initializers and Lean stopped at
`undefined symbol: initialize_TM_Sync`: every segment failed. Fix: the same module list that `tools/lean/check_native.sh`
uses. `check_orbit.sh` also gets `RESUME=1` (skip chunks already checked), like `check_cycles.sh`.

Not rerun: `check_bound.sh` of `1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA` (one Lean process of about 15.5 hours, longer
than the run chunks allow; it uses `tools/lean/check_native.sh`, which has the current module list) and the vampire
`run.sh` (256 GB of memory).

## Gaps that remain
- 15 Lean files have no check script at all: `bb6-holdout/lock/*.lean` (8, except `lean_maps/`), `crosscheck/deep/lean`,
  and files under three `py/` folders.
- Any other script with its own hard-coded list of TM modules will break the same way when the library grows.
  `tools/lean/sweep/rsim_sweep.sh` and `crosscheck/deep/lean/build.sh` have such lists (they stop at `TM.RSim` and do
  not compile `TM.lean`, so they are fine for now).

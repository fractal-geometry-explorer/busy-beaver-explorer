# Long runs of the proved halts-iff maps (TECHNIQUES.md follow-up 5, started 10 December 2026)

Follow-up 5 of [`../../../holdouts/TECHNIQUES.md`](../../../holdouts/TECHNIQUES.md) asks for every proved `halts_iff`
map that had not been run fast to be put on the GMP engine (list maps in F10's frame layout). This page records
which maps were run, how far each got, and why the other maps were left as they were.

## Which maps

About 60 open holdouts have a Lean theorem `halts_iff` whose right-hand side is the orbit of an explicit map
(`orbit`, `iterF next`, `runM`, `CP.orb`, …). They fall into five groups:

1. **13 modules in `../maps/` whose last deep run was the Python engine (November sweep) or that were never run
   long.** All 13 now run on `gmpmap` as longrun jobs `<machine>-gmpmap` (4 core-hours each). The 10 that the
   November sweep had run resume from its checkpoints in `/mnt/project-files/map-sweep/ckpt/`; three start fresh:
   `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` (before: 2·10^7 rounds of `redmaps.c mapc`) and the two phase maps of
   7 December (`1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`, `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`).
2. **The list map that was shallower than the machine's accelerated run:** the halving cascade of
   `1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---` (`lean/Cascade.lean`, `F`). Before: 6·10^10 map steps
   (`c/cascade.c`). Its new runner `c/cascade_lr.c` is the Lean `F` transcribed case for case (`cascM` inside the
   list, `tailM` past its end, the merge), works in place on a list of 5 to 13 int64 blocks, and follows the
   longrun checkpoint contract; `check` verifies the invariant "sum of the blocks = 3t + 2" on every checkpoint. It
   agrees with `py/cascade.py` list for list on the first 200,000 map steps, and with `c/cascade.c`'s final list
   and statistics at 10^9 map steps. Job `…-cascade-map-1e13`, about 6.5·10^7 map steps per second.
3. **Maps with a faster dedicated runner or hunt already** (not rerun here): the four block-halving maps and the
   F10 doubling maps (their own hunts), BMO problem 8 (`hunt_fast.c`), the three Antihydra-type walks
   (`../residue.py`), the redmaps/doubling_phases/psq maps, the frame maps of `1RB0RC_1LC1RE_…` and
   `1RB1RF_0LC0RF_…` (their own halt hunts), DeepMind step maps (compiled natively,
   `holdouts/dm_stepmaps_deep.json`), and maps whose machines have deeper accelerated runs: the separator counter
   (10^153,000 steps), the region-memo and rule-cycle runs (10^2890 to 10^91,568), the G07 cycle map (3·10^26), the
   clock-and-word machines (doubling runs to 10^57 to 10^248; a tick needs 2^k applications of the word map, which a
   number engine cannot shorten), the nested-counter `oacc` runs (10^640 to 10^1900).
4. **Maps that give no speed-up over the machine**: the two-stack block-frame maps of `Blocks.lean`
   (`1RB---_0RC0LD_…`, `1RB---_1RC0LD_…`, `1RB0LC_1RC0RF_…`, `1RB1RA_1LC0RC_---0LD_…`, `1RB1RD_1LC0LE_…`,
   `1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB`), the token map of `1RB1RD_1LC---_1RF0LD_…`, the step-level models
   (`Sim.lean` `stepH`, `BitModel`, `Sweeps`). Their blocks stay a few cells long, so a map step is a few machine
   steps; `rleaccel` / `macro.c` runs (10^12 to 10^23 machine steps) are already deeper than any run of the map.
5. **Conditional maps** (`halts_iff` with a `≠ .stuck` hypothesis): left to the threads that remove those hypotheses.

The raw list with each machine's theorem, prior depth and jobs is in
`/mnt/project-files/gmp-halts-iff-runs/triage-raw-20261210.txt`.

## Results

No map has reached its halting case. Each job's newest checkpoint is in `/mnt/project-files/jobs/<job>/gen/` and
resumes with `longrun.py retry <job>` then `run`. `n` counts steps of the Lean map, or about 10^x Lean steps for
modules with `accel`; bits are the size of the largest number; "closest" as in `../RESULTS.md` (values of 15 to 30
are what chance predicts).

**Ten maps resumed from the November engine.py checkpoints**, one gmpmap chunk each (about 10,000 s of total run
time per map, both engines), then stopped (10 December, 11:15 UTC):

| machine | November (engine.py, or the C port named) | now (no halt) | closest |
|---|---|---|---|
| 1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD (Space Needle) | 6,487,360 steps, 3,055,687 bits | 13,701,440 steps, 6,456,119 bits | 24 |
| 1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB | 4,083,456 steps, 1,639,329 bits | 11,633,856 steps, 4,671,313 bits | 27 |
| 1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE | 6,967,680 steps, 1,397,902 bits | 21,892,992 steps, 4,394,880 bits | 24 |
| 1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC | 7,913,600 steps, 1,588,844 bits | 23,042,560 steps, 4,626,811 bits | 27 |
| 1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB | 3,499,008 steps, 734,450 bits | 6,471,040 steps, 1,358,197 bits | 22 |
| 1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE | 1,756,864 steps, 1,171,429 bits | 7,339,264 steps, 4,893,775 bits | 24 |
| 1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA | 2,721,024 steps, 1,058,342 bits | 10,733,952 steps, 4,176,888 bits | 30 |
| 1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD | 17,958 bits (`c/xyz.c`: 11,902) | ~10^16293 Lean steps, 54,126 bits | 17 |
| 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD | 10,000 R rounds (`py/samplemap.py`) | ~10^16969 Lean steps, 56,370 bits | 20 |
| 1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB | 15,414 bits (`c/emap.c`: 47,748) | ~10^13557 Lean steps, 45,037 bits: still behind `c/emap.c` | 16 |

**Three maps never run long before** (two gmpmap chunks each, 13,156 s, then stopped):

| machine | before | now (no halt) |
|---|---|---|
| 1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA | 2·10^7 rounds (`redmaps.c mapc`) | 27,744,384 steps, 8,501,287 bits (closest 26) |
| 1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA | direct run to 9.4·10^9 machine steps | 24,179,776 steps, 6,623,548 bits |
| 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA | fitted model (not proved), 300,000 rounds | 136,580,288 steps, 6,000,649 bits |

**The cascade list map** (`c/cascade_lr.c`, job `…-cascade-map-1e13`): before, 6·10^10 map steps; now
2.45·10^12 map steps without `none` (five chunks, about 7·10^7 map steps per second on one core; the
smallest odd part of a carry past the end is still 3, after 2.8·10^10 carries past the end). The job is paused;
`longrun.py retry` and `run` continue it toward 10^13 (about seven more chunks).

The gain over engine.py on the big-number maps is 2 to 4 times in depth per wall-clock hour, as `bench.py`
predicted. These are cost-per-step limited (each step touches millions of bits), so a further 10× in depth would
take roughly 100× the time; the runs are stopped here rather than given more of the shared budget.

## Background queue (14 December 2026)

The maps above are now all in one low-priority longrun job, `orbit-board-huntq`, with the other orbit-tier maps of
`holdouts/ONE_LEMMA_AWAY.md` that have a module: 19 maps in all. The job resumes each map from the checkpoints listed
here. It rotates 900 s slices across them, two at a time under `nice 19`. See [`huntq/README.md`](huntq/README.md)
for what is queued, what is left out and why, and how to read its depth table.

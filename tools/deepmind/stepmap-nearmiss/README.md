# Near misses of DeepMind's segmented step maps (leads-50-20261207 items 32 and 33)

DeepMind's segmented reductions (cryptids PRs 70-74, now merged upstream) prove, for each machine, that it halts iff
the orbit of `s₀` under a computable `stepMacro` reaches `none`. The thread "Learn from DeepMind's segmented
reductions" compiled 69 of these maps for open holdouts natively (`jobs/dm-segmented-stepmaps-deep`, about 10^10
macro steps each in 15 minutes, no halt). This folder adds a **near-miss measure** and runs it to 10^9 macro steps.

## Method

`nmgen.py` reads a runner `mNNN.lean` and, for every arm `| PATS => none` of a definition, writes a relaxed copy:
each numeric literal n becomes a variable v with cost |v − n|, each guard `x + c` becomes v with cost c − v
(truncated), each `[]` becomes a list l with cost `l.length`. The distance of a state is the minimum over the halting
arms, also through definitions whose arms call such a function directly (first-match order kept). It is 0 exactly on a
halting arm's pattern. The runner `main N` iterates `stepMacro` N times and prints a histogram of the distance per
binary octave of the step index, the first step at each distance, and the 64 most frequent value tuples at distance
≤ 2. The step map itself is DeepMind's text, unchanged.

Coverage: 44 of the 69 maps get a measure (43 cover all their halting arms; `1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD`
covers 1 of 3). The other 25 halt inside `cond`/nested `match` bodies or through a catch-all arm, which this
relaxation does not reach.

| file | what it is |
|---|---|
| `nmgen.py`, `buildall.py` | generate and compile `nNNN.lean` from each `mNNN.lean` (Lean 4.35.0-rc4, no Mathlib) |
| `run.py`, `build.sh` | the longrun job `dm-stepmaps-nearmiss` (3 maps at a time, 10^9 macro steps or 25 minutes each) |
| `armmap.py`, `report.py`, `mkrows.py` | the halting arms per map, `summary.json`, and the halting-odds rows (`tools/halting-odds/odds_nearmiss.py`) |
| `summary.json` | per machine: class, counts by distance, first step at each distance, last octave, the nearest value tuples |
| `machines_nm.txt` | job id to machine |

## Results (7 December 2026)

No map halts in 10^9 macro steps (all 44 reached it). Three behaviours:

- **blocked (31 machines)**: the state is one unit from a halting arm tens of thousands to 10^8 times, in every
  octave up to the end, and never on it. The missing value is always the same: for the marker-counter (F05) machines
  `.mD, 1 :: 0 :: _` is approached as `2 :: 0` (and a handful of times `0 :: 0`), never `1 :: 0`; for
  `1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---` and three others (1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---, 1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---, 1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---) the pair `(1, ≥1)` is approached as `(1, 0)` 10^8 times.
  A local invariant (a parity or a bound on the list heads) blocks the halting pattern in everything run so far; a halt,
  if any, needs a rare event that breaks it (for the marker counters, two merges close together, as their pages say).
  These are concrete lemma candidates, and a halt hunt measured by near misses does not pay.
  For the marker counters the blocking is not a residue invariant: on the `1LB---` map, real configurations with two
  counters moved by multiples of m (m = 2, 3, 4, 5, 6, 8, 9 and 12, all residues kept) reach the halting arm; it is the F05
  drift window (`residue/README.md`, 14 December 2026).
- **receding (12)**: approaches die out; most never come closer than distance 3, and that only a few times before
  macro step 2^21 to 2^27.
- **sparse (1)**: `1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA` comes within distance 1 only 36 times, spread over the run.

Halting odds: `tools/halting-odds/odds_nearmiss.py` adds a `halting_odds` field to the 44 `status.json` files
(targets `blocked` and `receding`; `p_ever` is not given as a number, because near misses do not measure the rare
events a blocked halt would need). Heuristics, not results.

| class | machine | at distance 1 | closest approach |
|---|---|---:|---|
| blocked | `1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA` | 49,499 | `.mD, _, 1 :: 0 :: _` in stepMacro: needs (1, 0), seen (2, 0) ×49,498 |
| blocked | `1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---` | 40,005 | `.mCL, _, (_ + 2) :: _` in stepMacro: needs (≥2), seen (1) ×40,005 |
| blocked | `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---` | 46,944 | `.mD, 1 :: 0 :: _, _` in stepMacro: needs (1, 0), seen (2, 0) ×46,942 |
| blocked | `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---` | 36,603 | `.mD, 1 :: 0 :: _, _` in stepMacro: needs (1, 0), seen (2, 0) ×36,603 |
| blocked | `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---` | 46,713 | `.mD, 1 :: 0 :: _, _` in stepMacro: needs (1, 0), seen (2, 0) ×46,708 |
| blocked | `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---` | 35,064 | `.mD, 1 :: 0 :: _, _` in stepMacro: needs (1, 0), seen (2, 0) ×35,064 |
| blocked | `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---` | 42,096 | `.mD, 1 :: 0 :: _, _` in stepMacro: needs (1, 0), seen (2, 0) ×42,096 |
| blocked | `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---` | 40,050 | `.mD, 1 :: 0 :: _, _` in stepMacro: needs (1, 0), seen (2, 0) ×40,049 |
| blocked | `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---` | 43,363 | `.mD, 1 :: 0 :: _, _` in stepMacro: needs (1, 0), seen (2, 0) ×43,362 |
| blocked | `1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RB---` | 40,014 | `.mCL, (_ + 2) :: _, _` in stepMacro: needs (≥2), seen (1) ×40,014 |
| blocked | `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---` | 36,613 | `.mD, _, 1 :: 0 :: _` in stepMacro: needs (1, 0), seen (2, 0) ×36,613 |
| blocked | `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC---` | 46,954 | `.mD, _, 1 :: 0 :: _` in stepMacro: needs (1, 0), seen (2, 0) ×46,952 |
| blocked | `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---` | 46,723 | `.mD, _, 1 :: 0 :: _` in stepMacro: needs (1, 0), seen (2, 0) ×46,718 |
| blocked | `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---` | 42,106 | `.mD, _, 1 :: 0 :: _` in stepMacro: needs (1, 0), seen (2, 0) ×42,106 |
| blocked | `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---` | 35,074 | `.mD, _, 1 :: 0 :: _` in stepMacro: needs (1, 0), seen (2, 0) ×35,074 |
| blocked | `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---` | 43,373 | `.mD, _, 1 :: 0 :: _` in stepMacro: needs (1, 0), seen (2, 0) ×43,372 |
| blocked | `1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF` | 40,060 | `.mD, _, 1 :: 0 :: _` in stepMacro: needs (1, 0), seen (2, 0) ×40,059 |
| blocked | `1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---` | 108,269,717 | `_, (1, _ + 1) :: _` in stepER: needs (≥1, 1), seen (0, 1) ×108,269,717 |
| blocked | `1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC` | 40,557 | `.mD, 1 :: (_ + 1) :: _, _` in stepMacro: needs (≥1, 1), seen (0, 1) ×20,369 |
| blocked | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---` | 43,778 | `.mD, _, 1 :: 0 :: _` in stepMacro: needs (1, 0), seen (2, 0) ×43,777 |
| blocked | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LC---` | 39,298 | `.mD, _, 1 :: 0 :: _` in stepMacro: needs (1, 0), seen (2, 0) ×39,298 |
| blocked | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---` | 40,919 | `.mD, _, 1 :: 0 :: _` in stepMacro: needs (1, 0), seen (2, 0) ×40,917 |
| blocked | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC---` | 45,517 | `.mD, _, 1 :: 0 :: _` in stepMacro: needs (1, 0), seen (2, 0) ×45,513 |
| blocked | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---` | 42,208 | `.mD, _, 1 :: 0 :: _` in stepMacro: needs (1, 0), seen (2, 0) ×42,207 |
| blocked | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---` | 43,776 | `.mD, _, 1 :: 0 :: _` in stepMacro: needs (1, 0), seen (2, 0) ×43,774 |
| blocked | `1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---` | 108,357,599 | `_, (1, _ + 1) :: _` in stepER: needs (≥1, 1), seen (0, 1) ×108,357,599 |
| blocked | `1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---` | 108,527,882 | `_, (1, _ + 1) :: _` in stepER: needs (≥1, 1), seen (0, 1) ×108,527,882 |
| blocked | `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` | 56,830 | `.mC, _, 1 :: (_ + 1) :: _` in stepMacro: needs (≥1, 1), seen (0, 1) ×28,645 |
| blocked | `1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---` | 43,728 | `.mCL, (_ + 2) :: _, _` in stepMacro: needs (≥2), seen (1) ×43,728 |
| blocked | `1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---` | 108,097,038 | `_, (1, _ + 1) :: _` in stepER: needs (≥1, 1), seen (0, 1) ×108,097,038 |
| blocked | `1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC` | 476,617 | `.mDR, (_ + 1) :: _, (_ + 1) :: _` in stepMacro: needs (≥1, ≥1), seen (0, 1) ×474,300 |
| receding | `1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD` | 14 | `.mFR10, _, (0, _ + 3) :: _` in stepMacro: needs (≥3, 0), seen (2, 0) ×14 |
| receding | `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LC---` | 0 | closest distance 3 (×3), last near 2^21 steps |
| receding | `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---` | 0 | closest distance 3 (×5), last near 2^27 steps |
| receding | `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD---` | 0 | closest distance 3 (×5), last near 2^29 steps |
| receding | `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RA---` | 0 | closest distance 3 (×3), last near 2^25 steps |
| receding | `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RA---` | 0 | closest distance 3 (×5), last near 2^27 steps |
| receding | `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---` | 0 | closest distance 3 (×5), last near 2^29 steps |
| receding | `1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---` | 39 | `.mCL, 0 :: 0 :: _, _` in stepMacro: needs (0, 0), seen (0, 1) ×23 |
| receding | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---` | 0 | closest distance 3 (×3), last near 2^25 steps |
| receding | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RD---` | 0 | closest distance 3 (×5), last near 2^24 steps |
| receding | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RE---` | 0 | closest distance 3 (×2), last near 2^27 steps |
| receding | `1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---` | 64 | `.mCL, 0 :: 0 :: _, _` in stepMacro: needs (0, 0), seen (1, 0) ×35 |
| sparse | `1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA` | 36 | `.mCL, 0 :: 0 :: _, _` in stepMacro: needs (0, 0), seen (0, 1) ×22 |

## Maps without a measure (25)

`1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF`, `1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---`, `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA`, `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE`, `1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA`, `1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC`, `1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---`, `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, `1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---`, `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF`, `1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---`, `1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---`, `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB`, `1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA`, `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA`, `1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF`, `1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA`, `1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---`, `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB`, `1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB`, `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---`, `1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---`, `1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB`, `1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF`, `1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC`

## Reproduce

```sh
python3 buildall.py            # in a copy of jobs/dm-segmented-stepmaps-deep/src with these files
./n033.exe 1000000000          # one map: END/HALT line with the histogram, SAMP line with the nearest tuples
python3 report.py results.json && python3 mkrows.py
```

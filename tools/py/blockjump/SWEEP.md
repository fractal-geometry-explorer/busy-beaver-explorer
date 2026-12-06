# blockjump on all 495 open holdouts (6 December 2026)

Each machine ran from blank tape for 120 s of wall time (`sweep.py --wall 120 --hard 200`, four `longrun` jobs
`blockjump-sweep2-open-s0..s3`, one core each). `sweep.tsv` has one line per machine; the full results with tapes
(7 MB) are in the project files, `blockjump-generic/sweep2/results.json`.

**Outcome.**

- No halts. 494 machines ran their 120 s; one was killed at the 200 s hard limit mid-jump.
- 35 machines pass 10^9 steps, 29 pass 10^12, 20 pass 10^20, 7 reach about 10^235. The other 460 stay below 10^9:
  for them blockjump finds no jump worth having in 2 minutes (bouncers, translated cyclers, Collatz-like
  block rewriters, and counters whose returns depend on a carry; see "Limits").
- All 35 are in the two families "slow on both sides" (G11: 16 of 35 machines, G12: 18 of 39) plus one in G13
  (1 of 41). No machine of G01 to G10 gets a jump of note. So blockjump is the accelerator for counters that grow
  slowly on both sides, and only for them.
- For 34 of the 35, the reach is beyond the best entry for that machine in `holdouts/accel_runs.json` (an empty
  cell below means the machine has no entry there). Other tools may have gone further on some of them;
  1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---, for example, reached 3·10^119 with this same accelerator in a longer run.

**Checked.** Every tape the sweep recorded up to 2·10^10 steps (9,209 tapes from 465 machines) is identical, cell
for cell, with head and state, to plain C simulation (`validate.py`, `tapeat.c`). A first pass of the sweep found
four false halts. A jump could start while the head was outside the hub, because the run before the jump had not come
back to the hub cell. The original machine never does this. `try_jump` now refuses such a start, and the four
machines run cleanly (one of them, 1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---, now reaches 2.8·10^47). The first
pass was thrown away.

**Closed-jump certificates** (lead 26's `jumpcert.py` on every recorded tape): none. It tried every one of the 469 machines with recorded tapes (the last six tapes of each, continued up to 2·10^5 steps) and wrote no certificate, so no machine is shown nonhalting this way.

**Limits.** A block's return state is assumed to depend only on the state the head entered it with, and the jump
stops before the first visit where that fails. A counter that signals a carry by the state it returns in (for example
returning in A without a carry and in D with one) breaks this at every carry, so its jumps stay short (on
1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---, about 3,000 steps). Letting returns depend on block contents would need a
different, hierarchical scheme, not a patch to this one.

| machine | family | log10 steps reached | jumps | log10 largest jump | log10 in accel_runs.json |
|---|---|---|---|---|---|
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` | G12 | 235.3 | 258 | 232.9 |  |
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` | G12 | 235.3 | 243 | 232.9 |  |
| `1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---` | G12 | 235.2 | 288 | 232.9 |  |
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---` | G12 | 235.1 | 320 | 232.8 |  |
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---` | G12 | 235.1 | 275 | 232.8 |  |
| `1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---` | G12 | 235.0 | 269 | 232.8 | 9.9 |
| `1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---` | G12 | 234.9 | 187 | 232.8 | 10.0 |
| `1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---` | G11 | 97.0 | 115 | 96.8 | 10.0 |
| `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` | G11 | 49.9 | 133 | 49.8 | 9.8 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---` | G11 | 48.7 | 77 | 48.5 | 9.6 |
| `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---` | G12 | 47.5 | 103 | 47.4 |  |
| `1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---` | G11 | 41.1 | 52 | 41.1 | 10.2 |
| `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` | G11 | 39.6 | 71 | 39.6 |  |
| `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---` | G12 | 35.5 | 107 | 35.5 | 9.8 |
| `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` | G12 | 30.6 | 58 | 30.6 |  |
| `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` | G12 | 27.9 | 83 | 27.9 |  |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---` | G11 | 23.4 | 39 | 23.2 | 9.7 |
| `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE` | G12 | 22.9 | 68 | 22.7 | 10.5 |
| `1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA` | G11 | 20.5 | 30 | 20.4 |  |
| `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE` | G12 | 20.4 | 42 | 20.3 | 10.5 |
| `1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---` | G11 | 19.5 | 92 | 18.9 |  |
| `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` | G11 | 18.6 | 558 | 18.6 |  |
| `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` | G11 | 17.4 | 50 | 17.4 |  |
| `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA` | G11 | 17.4 | 49 | 17.4 |  |
| `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA` | G11 | 16.6 | 17 | 16.5 |  |
| `1RB0LE_0LC0RB_1RD1LD_1RA1LF_0LB1LE_---1LB` | G11 | 13.8 | 8 | 13.8 | 9.7 |
| `1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---` | G11 | 12.8 | 21 | 12.6 |  |
| `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB` | G12 | 12.3 | 14 | 12.3 | 10.5 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---` | G11 | 12.2 | 16 | 11.9 | 9.6 |
| `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---` | G11 | 11.5 | 14 | 11.3 |  |
| `1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---` | G12 | 11.3 | 41 | 10.8 | 10.2 |
| `1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF` | G12 | 10.2 | 6 | 10.2 |  |
| `1RB1LB_1RC1LE_1RD0LF_0LA0RD_---1LD_0LD1LF` | G12 | 10.2 | 6 | 10.2 |  |
| `1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---` | G13 | 10.2 | 13 | 9.9 | 10.1 |
| `1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---` | G12 | 9.2 | 15 | 8.9 | 10.1 |

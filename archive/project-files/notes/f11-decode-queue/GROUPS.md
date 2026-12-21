# The F11 decode queue, grouped by sea type (brainstorm-50 item 39)

Thread "Work the F11 decode queue", 14 December 2026. Machines: the 30 F11 machines on route `decode` in
`holdouts/FAMILIES.md` at main `5ba7fa46`.

## How the seas were found

`tools/seasig.py` runs each machine 10^9 steps (`tools/turns.c`) and takes the tape at the last two turns of the head
(the last time it extended the tape on the right, `R`, and on the left, `L`). At a turn the head has just finished a
full sweep, so the whole tape is in one *form* of the background. Each cell is labelled with the shortest period
p <= 24 of a periodic stretch covering it (stretch length >= max(4p, 16)); the label is the primitive word, rotated to
its least rotation. A cell in no such stretch is *irregular*. The **sea signature** of a machine is the pair
(dominant word at the R turn, dominant word at the L turn): when a sweep rewrites the background, the two differ
(two forms of one background). `tools/feat.py` adds the growth exponent of the tape length between 10^8 and 10^9.
Raw output: `sigs.txt` (turns) and `feats.txt` (three snapshots, union).

All 30 have tape length close to sqrt(steps) (exponent 0.46 to 0.51) except `1RB0RA_1RC1RF_…` (0.85 between 10^8 and
10^9, a counter at the left end) and `1RB0RD_0LC1LD_…` (0.70) and `1RB0RE_1RC0RE_…` (0.99, nearly linear).

## The groups

Coverage is the share of cells at the turn (R / L). "Irr." is the irregular share.

### A. `01` sea, a dilute defect gas (5 machines)

The tape is `1010…` with isolated walls (`00`, `11`, `000`, …), as in the G10 defect gases. The G10 toolkit
`tools/defectgas/` applies unchanged (its travel rhythm, particle table and run census work on these tables).

| machine | R / L | irr. | note |
|---|---|---|---|
| `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` | 01 / 01 (99%) | 0% | halts iff `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE` (shield, Lean + busycoq) |
| `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA` | 01 / 01 (99%) | 0% | |
| `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB` | 01 / 01 (100%) | 0% | one transition from G10's `…_0RD1LB` |
| `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` | 01 + 0111 | 3% | mirror pair, thread "Tie the 1010-sea mirror pair" |
| `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` | 01 + 0111 | 3% | (same) |

### B. `01` sea in one form, a 6-cell word in the other (3 machines)

One sweep direction leaves `01`, the other turns it into `001101` / `001011`; about a third of the tape is irregular.

| machine | R / L | irr. |
|---|---|---|
| `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---` (T90) | 01 / 001011 | 15% / 37% |
| `1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---` (T90) | 001101 / 01 | 38% / 18% |
| `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` | 01 / 001101 | 3% / 35% |

### C. Density-3/4 seas built on `0111` (8 machines)

| machine | R / L | irr. | note |
|---|---|---|---|
| `1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---` (T27) | 0111 / 00111101 | 0% | domains of `0111` split by short defect clusters |
| `1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---` (T27) | 0111 / 00111101 | 0% | same table, other start |
| `1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF` (T27) | 00101111 / 0111 | 0% | same table, mirror |
| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | 0111 / 0011 | 0% | control word at the left end; gear-screen radix-3 lead |
| `1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD` | 0111011111 / 0101110111 (84%) + 0111 | 0% | period 10 |
| `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` | 011111 (99%) | 0% | 29,712 turns in 10^9 steps (short sweeps) |
| `1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---` | 0111 / 0001 | 24% / 22% | complement forms |
| `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` | 0111 (77%) | 17% | |

### D. Period-5 sea (1 machine)

| machine | R / L | irr. |
|---|---|---|
| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | 00111 / 01011 (82%) | 18% / 15% |

### E. Period-9 sea `001111111` / `011011111` with a large irregular zone (4 machines)

| machine | R / L | irr. |
|---|---|---|
| `1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC` (T54) | 011011111 / 001111111 | 41% / 40% |
| `1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA` (T54) | 001111111 / 011011111 | 48% / 50% |
| `1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD` (T54) | 011011111 / 001111111 | 58% / 53% |
| `1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC` (T115) | mostly irregular; same words when periodic | 72% / 78% |

### F. No sea: an irregular zone over `1` and `01` (no `00`), with long `1^n` blocks (9 machines)

The bulk is a mixture of `1` and `01` (isolated zeros) with no detectable period; the only long periodic stretches
are blocks of `1`. These look like the chaotic-CA zones of F07/F08 rather than particle seas.

| machine | R / L | irr. | growth |
|---|---|---|---|
| `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` | 1 (15%) | 82% | t^0.70 |
| `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB` | 1 (54%) | 44% | `1^n` block on the left, zone on the right |
| `1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB` | 1, 0111 / 01, 1 | 40% | 7,344 turns |
| `1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC` | 1, 01, 0111 | 46% | 18,159 turns |
| `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` | 01 (36%) | 45-58% | |
| `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---` | 01, 1 / 01010111, 0 | 52-63% | |
| `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | 0111111 + 01 | 15-70% | the right end rarely grows |
| `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` | 011 on one side | 33-87% | t^0.99, nearly linear |
| `1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---` | a mosaic of many period-8/16 words | 30% | |

## Which to decode first

One per group, starting with the groups that have the most machines per table and the clearest sea:
A (`1RB---_1LC0RF_…`, `1RB0RA_1LC0RD_…_0RA1LB`, `1RB---_0RC0RF_…`: the defect-gas toolkit runs as is),
C (the T27 table: one table, three machines) and E (the T54 table: one table, three machines). Decodes are in
`DECODES.md` in this folder.

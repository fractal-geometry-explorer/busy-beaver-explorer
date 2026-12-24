# Audit of the least-touched machines (24 December 2026)

Work item 20 of the brainstorm "20 things to investigate on the machines that have had little attention": three
cheap passes over the undecided machines that have had the fewest commits. Nothing here decides a machine. The
passes check that old claims still hold, raise the shallowest runs, and look for machines that could be studied
together.

**Result in short.**

- **Family law (pass a).** The four least-touched members named in the work item follow the law of their family
  in runs made again from scratch. One page was behind: `1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---` listed three
  rebuilds; there are eight in the first 1.5·10^11 steps, and they stop spacing out by a factor of ten.
- **Depth floor (pass b).** Of the 70 least-touched machines without a family, none stops at 10^9 steps any more
  (the shallowest had 3·10^9), but 22 had no run past 10^12. The accelerators do not help on these (they are
  the chaotic ones), so a new exact simulator on 8-cell blocks ran them, and three more shallow machines, to
  10^12 steps. See the table for the outcome of each run.
- **Regrouping (pass c).** Half of the 212 machines without a family (105) have a background word longer than
  two cells. 57 of them share their words with members of a ranked family and 11 form four groups of their own.
  The words alone are weak evidence: of the candidates tested against a family's law, most fail. The tables are a
  list of things to try, not a regrouping.

## How "least-touched" was measured

`rank.py` counts, for each undecided machine of `families.json`, the commits on main that touch
`holdouts/<machine>/`, and ranks by (commits, README size). Six machines have no commit there because their work
lives in a top-level folder (`bb6-...`); they are left out. "Without a family" means a family id that starts with
F, the rest groups that `regroup.py` kept from 13 November: 212 machines on main at `401c669a`. The 70 at the
top of that ranking have 3 to 7 commits each. The counts differ a little from those of the brainstorm note
(squashed merges count once here), so the 70 are not exactly the same 70; the four family members of pass (a)
are the ones the note names.

## Pass (a): do the least-touched family members follow their family's law?

Each check is a new run that does not use the machine's own scripts for the part being checked.

| machine | family | what was checked | outcome |
|---|---|---|---|
| `1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB` | R08 (reservoir counters) | The sweep map ignores the block: `resetsim` with the block cut to 10 words against the true run for 9,000 left-end visits; and the list of sweeps that cross the whole reservoir (`rvis`, 300,000 visits after 8,400). | Holds. The only mismatch is the known event at visit 8,347 (the region grows to 16,724 cells). The 16 crossings are exactly those on the page. |
| `1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA` | R04 (base-4 counters with timers) | Block lists at the left end to 2·10^10 steps, parsed from plain tapes (`tmrun ... records`) with a regular expression for `10 (110)^x0 1010 ... (110)^xr 10 11`. | Holds, and exactly: between the visits at steps 1,369,502,934, 1,488,296,051 and 1,657,141,918 block i loses 4^i words for i = 0..4 (1, 4, 16, 64, 256) and the last block gains or loses 1,024. When block 0 is empty, block 1 loses 5. The lists agree with the README. |
| `1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---` | R02 (clock and word) | Rounds (head in A on the first blank cell on the right) to 1.5·10^11 steps, 147 rounds. | Holds: round lengths double (T' = 2T + c, c = 9 in 47 of 145 cases) while a walker crosses the list, and a rebuild ends each walk. **The page was behind**: it listed rebuilds at 2.0·10^5, 1.06·10^7 and 1.78·10^8 steps. There are five more, ending at steps 1,541,384,851, 5,551,652,915, 12,753,280,557, 22,532,496,161 and 43,577,858,969. A rebuild does not reset the round length (the first round after the eighth takes 8.5·10^7 steps), so the walks since the second rebuild are only 9 to 13 rounds long and rebuilds come every few 10^9 to 10^10 steps instead of ten times further each time. The status and README of the machine are updated. |
| `1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---` | R13 (shifted-run quartet) | Tapes at every new leftmost cell in the first 4·10^8 steps of this machine and of `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---`, plain simulation, compared after removing the alternating run at the left end. | Holds: all 39,511 tapes of this machine occur among those of the other one, in the same order, with a first run that is 8 to 12 cells longer (2 or 4 on three early tapes). |

What this means for the R02 member: the walks no longer get ten times longer, so rebuilds are frequent, and
a rebuild is the only place where this family can halt. An exact simulator on block lists (one step per
round, as its README proposes) would pass thousands of rebuilds quickly. That is the cheapest next step found
by this audit.

## Pass (b): depth floor and empty cells of the negative-results matrix

**Depth.** `least_touched.json` has, for each of the 70, the deepest run on record. 22 had none past 10^12
steps. On those the accelerators reach less than a plain simulator does: `rleaccel` in auto mode with a
two-block window, 200 seconds each, reached between 3·10^9 and 8·10^9 steps on the first four that finished, less than
was already on record, and was stopped. So the runs were made directly.

`tools/c/bytesim.c` keeps the tape in 8-cell blocks and replaces the machine's run inside one block by a table
lookup (state, block content, side of entry give the new content, the side of exit, the new state and the number
of steps). It is exact, counts steps as bbchallenge does, and runs 1.5·10^9 steps a second on these machines,
about eight times the plain simulator. Check: on five machines it agrees with `tools/c/tmrun.c` on the number of
1s at 3·10^8 steps.

None of the 25 runs halts. Ten of the machines have visited only 208 to 888 cells after 10^12 steps
(for example `1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA`, 208 cells, and `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB`,
288 cells): they are counters that run in exponential time, so for them a step count says little, and
only a simulator of their own counter reaches further. Twelve have 0.7 to 4 million cells, and three have 3·10^8 to
2·10^9.

The runs are in `depth-1e12.tsv` and in the table at the end, and they are a new technique of the matrix
(`direct-1e12` in `negative_results/build.py`). They are bounded runs and say nothing about later steps.

**Empty cells.** Every one of the 70 has an entry for the broad sweeps (standard deciders, closed languages,
structural screens, blockjump, `rleaccel` in its modes). The cells that are empty are these, and only the
last can be filled by a sweep:

| technique | empty among the 70 | why |
|---|---|---|
| hand abstractions, halting preimages (two columns) | 70 | need a reduced map or a hand-made model; these machines have none |
| checked recursive simulation | 70 | was run only where `rleaccel_rec` finds nested rules |
| cellular-automaton fits | 69 | run on 22 machines whose bulk looked like a CA |
| Collatz-type rules, order splits | 68, 67 | accelerator modes tried on the machines where the plain mode stalled on such a rule |
| zone number law | 63 | run on 14 machines |
| deepest recorded no-halt claim | 30 | filled from `accel_runs.json`; the direct runs here fill a column of their own |

## Pass (c): groups by background words

The work item asked to group the machines without a family by the background words of their proved shift rules.
Only 154 of the 212 have shift rules in a form that can be read off `lean/Rules.lean`, so the words are measured
on the tape instead, for all 464 undecided machines: `bgwords.py` runs 10^8 steps, cuts the tape into stretches
w^k (w of at most 12 cells, at least 4 periods), and keeps the words that cover at least a tenth of the tape,
up to rotation and mirror image, without the words `0`, `1` and `01`.

The measure finds the families it should: all 45 members of R01 have the single word `0001`; the six machines
whose only word is `0010011` are all in R03; six of the seven members of R11 have `0001` `0111`.

It is weak evidence for new members, though. Spot tests of the candidates:

| candidate | proposed by | test | outcome |
|---|---|---|---|
| `1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC` | words `010111`, as four members of R08 | `resetsim` at the right end (state C, word `011101`, block cut to 10 words), 9,000 visits; then 3·10^6 visits of the cut run | The sweep map ignores the block, with one event at visit 139 where the region grows from 122 to 332 cells; the cut run then goes 3·10^6 visits with no halt, no cycle and no further event. This is the R08 mechanism. The machine's own page describes it as a binary counter with rare events and proves the first one in Lean, so the proposal is only to list it with R08. |
| `1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC`, `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` | words `010111` `011111`, as two members of R08 | `resetsim` at the left end | Fail: the region behind the block grows at every visit; these are two-sided bouncers. |
| `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | words `0111111`, group of its own | `resetsim` at the right end (state B, word `10`) | The sweep map ignores the tail of 10s (9,000 visits, no mismatch), as its page says, but the region grows by two cells every three visits, so there is no reservoir. Not R08. |
| `1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC`, `1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA` | words `001` `011`, as three members of R04 | block lengths at the last end visits before 3·10^7 steps | No base-4 timers: the first is a list of blocks of 3, 5, 9, 15, ... words that all stay put while a far block grows by one; the second a bouncer whose first block grows by one per visit. |

Groups that look worth a closer look, from the tables below and the machines' own descriptions:

- `0001` `0111` with six members of R11 (nested ternary counters): `1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---`
  ("frozen blocks with a last block growing") and `1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC` ("segment cascade
  with a walking marker and a counter"). Test: do segments drain by 3^j per event?
- `001111111` (three machines from two table sets): `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE`,
  `1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC` and `1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC`. Their pages
  describe multi-level bouncers on words of 6k+3 or 9 cells, and nested carries.
- `001011` (three machines of F11 from two table sets).
- `011111` with two members of R02: `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC` ("Fibonacci counter feeding a
  word") reads like a clock and a word.

## Files

| file | what |
|---|---|
| `rank.py`, `least_touched.json` | the ranking, deepest runs and empty cells |
| `depth-1e12.tsv` | the direct runs (`tools/c/bytesim.c`) |
| `bgwords.py`, `bgwords.json` | background words of all 464 undecided machines and the groups |
| `report.py` | writes the tables below |

To repeat: `python3 holdouts/least-touched-audit/rank.py` (needs a clone with full history),
`gcc -O2 -o bytesim tools/c/bytesim.c && ./bytesim MACHINE 1000000000000` (about 12 minutes a machine),
`python3 holdouts/least-touched-audit/bgwords.py` (5 minutes), `python3 holdouts/least-touched-audit/report.py`.

<!-- tables: begin (written by report.py) -->

### The 70 least-touched machines without a family

Deepest run before: the largest step count found in `accel_runs.json`, the negative-results matrix and the machine's own no-halt claims (log10). After: with the direct runs of this audit.

| machine | group | commits | README bytes | route | deepest run before | after |
|---|---|---|---|---|---|---|
| `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC` | F08 | 3 | 6,136 | proof | 10^10.2 | **10^12.0** |
| `1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB` | F10 | 3 | 7,610 | proof | 10^6130.1 | 10^6130.1 |
| `1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB` | F01 | 3 | 8,724 | model | 10^13179.0 | 10^13179.0 |
| `1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF` | F02 | 5 | 3,498 | decode | 10^10.4 | **10^12.0** |
| `1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA` | F03 | 5 | 5,847 | decode | 10^10.6 | **10^12.0** |
| `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` | F02 | 5 | 5,859 | decode | 10^160.3 | 10^160.3 |
| `1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA` | F02 | 5 | 6,281 | proof | 10^219.0 | 10^219.0 |
| `1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB` | F01 | 5 | 7,089 | model | 10^1000003.0 | 10^1000003.0 |
| `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA` | F02 | 5 | 7,608 | proof | 10^29.8 | 10^29.8 |
| `1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE` | F08 | 5 | 7,739 | decode | 10^10.3 | **10^12.0** |
| `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB` | F02 | 5 | 7,756 | decode | 10^12.3 | 10^12.3 |
| `1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB` | F02 | 5 | 8,867 | decode | 10^12.2 | 10^12.2 |
| `1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---` | F06 | 5 | 13,802 | proof | 10^16.4 | 10^16.4 |
| `1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---` | F03 | 5 | 20,905 | proof | 10^11.7 | **10^12.0** |
| `1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---` | F03 | 5 | 22,177 | proof | 10^11.7 | **10^12.0** |
| `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD` | F06 | 6 | 4,051 | decode | 10^19.3 | 10^19.3 |
| `1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---` | F06 | 6 | 4,155 | decode | 10^15.9 | 10^15.9 |
| `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` | F08 | 6 | 4,753 | decode | 10^13.7 | 10^13.7 |
| `1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---` | F11 | 6 | 4,917 | decode | 10^13.0 | 10^13.0 |
| `1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---` | F03 | 6 | 5,253 | decode | 10^258.6 | 10^258.6 |
| `1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE` | F10 | 6 | 5,812 | decode | 10^281.0 | 10^281.0 |
| `1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC` | F08 | 6 | 5,825 | decode | 10^9.8 | **10^12.0** |
| `1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA` | F03 | 6 | 6,234 | decode | 10^10.0 | **10^12.0** |
| `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` | F11 | 6 | 6,630 | proof | 10^12.7 | 10^12.7 |
| `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA` | F10 | 6 | 6,725 | decode | 10^277.0 | 10^277.0 |
| `1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC` | F08 | 6 | 7,061 | model | 10^16.0 | 10^16.0 |
| `1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---` | F10 | 6 | 7,388 | model | 10^24.0 | 10^24.0 |
| `1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB` | F07 | 6 | 8,216 | decode | 10^702.7 | 10^702.7 |
| `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` | F08 | 6 | 8,382 | neither | 10^15.0 | 10^15.0 |
| `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` | F08 | 6 | 8,629 | proof | 10^14.9 | 10^14.9 |
| `1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD` | F02 | 6 | 8,745 | proof | 10^4809.0 | 10^4809.0 |
| `1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF` | F08 | 6 | 9,408 | model | 10^2781.0 | 10^2781.0 |
| `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` | F08 | 6 | 10,428 | neither | 10^14.4 | 10^14.4 |
| `1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF` | F08 | 6 | 10,480 | neither | 10^12.0 | **10^12.0** |
| `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD` | F06 | 6 | 10,572 | model | 10^1000.0 | 10^1000.0 |
| `1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC` | F01 | 6 | 10,924 | model | 10^10.7 | **10^12.0** |
| `1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD` | F03 | 6 | 10,998 | decode | 10^11.7 | **10^12.0** |
| `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` | F11 | 7 | 3,186 | decode | 10^9.7 | **10^12.0** |
| `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` | F11 | 7 | 3,316 | decode | 10^10.6 | **10^12.0** |
| `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` | F11 | 7 | 3,784 | decode | 10^10.5 | **10^12.0** |
| `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` | F11 | 7 | 4,113 | decode | 10^9.5 | **10^12.0** |
| `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | F11 | 7 | 4,302 | decode | 10^10.6 | **10^12.0** |
| `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA` | F10 | 7 | 4,415 | decode | 10^15.0 | 10^15.0 |
| `1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC` | F09 | 7 | 4,425 | decode | 10^10.4 | **10^12.0** |
| `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB` | F10 | 7 | 4,478 | decode | 10^17.6 | 10^17.6 |
| `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA` | F10 | 7 | 4,531 | decode | 10^17.0 | 10^17.0 |
| `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---` | F11 | 7 | 4,534 | decode | 10^10.0 | **10^12.0** |
| `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC` | F10 | 7 | 4,868 | decode | 10^13.0 | 10^13.0 |
| `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` | F11 | 7 | 4,910 | decode | 10^11.2 | **10^12.0** |
| `1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB` | F10 | 7 | 5,018 | decode | 10^21.5 | 10^21.5 |
| `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` | F08 | 7 | 5,118 | decode | 10^13.2 | 10^13.2 |
| `1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---` | F06 | 7 | 5,433 | decode | 10^177.7 | 10^177.7 |
| `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF` | F08 | 7 | 5,821 | decode | 10^13.4 | 10^13.4 |
| `1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD` | F09 | 7 | 6,029 | decode | 10^9.7 | **10^12.0** |
| `1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC` | F11 | 7 | 6,079 | decode | 10^13.0 | 10^13.0 |
| `1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---` | F07 | 7 | 6,152 | decode | 10^13.8 | 10^13.8 |
| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | F11 | 7 | 6,203 | decode | 10^11.8 | **10^12.0** |
| `1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB` | F07 | 7 | 6,392 | decode | 10^15.9 | 10^15.9 |
| `1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA` | F08 | 7 | 6,399 | decode | 10^16.5 | 10^16.5 |
| `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` | F10 | 7 | 6,442 | model | 10^22.0 | 10^22.0 |
| `1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC` | F07 | 7 | 6,493 | decode | 10^831.0 | 10^831.0 |
| `1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD` | F10 | 7 | 6,567 | decode | 10^611.4 | 10^611.4 |
| `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB` | F02 | 7 | 6,897 | model | 10^10.3 | **10^12.0** |
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF` | F09 | 7 | 7,041 | decode | 10^18.0 | 10^18.0 |
| `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---` | F07 | 7 | 7,093 | proof | 10^15.0 | 10^15.0 |
| `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---` | F07 | 7 | 7,097 | proof | 10^15.0 | 10^15.0 |
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` | F09 | 7 | 7,434 | decode | 10^18.5 | 10^18.5 |
| `1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC` | F07 | 7 | 8,489 | decode | 10^15.8 | 10^15.8 |
| `1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB` | F10 | 7 | 8,852 | proof | 10^59.8 | 10^59.8 |
| `1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---` | F11 | 7 | 9,149 | decode | 10^10.8 | **10^12.0** |

### Direct runs to 10^12 steps

| machine | steps run | result | 1s on the tape | cells visited (rounded up to 8) | seconds |
|---|---|---|---|---|---|
| `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB` | 1,000,000,000,014 | no halt | 120 | 288 | 807 |
| `1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD` | 1,000,000,000,000 | no halt | 203,984,696 | 406,300,360 | 908 |
| `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` | 1,000,000,000,002 | no halt | 200,527,837 | 318,060,464 | 939 |
| `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` | 1,000,000,000,007 | no halt | 823,440 | 1,518,280 | 622 |
| `1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA` | 1,000,000,000,024 | no halt | 109 | 208 | 635 |
| `1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC` | 1,000,000,000,018 | no halt | 558,425 | 977,864 | 742 |
| `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---` | 1,000,000,000,008 | no halt | 1,025,417 | 1,470,520 | 521 |
| `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC` | 1,000,000,000,029 | no halt | 1,810,163,427 | 1,810,163,496 | 521 |
| `1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE` | 1,000,000,000,016 | no halt | 753,777 | 927,976 | 578 |
| `1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---` | 1,000,000,000,012 | no halt | 445 | 616 | 426 |
| `1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF` | 1,000,000,000,000 | no halt | 202 | 416 | 568 |
| `1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC` | 1,000,000,000,001 | no halt | 892,426 | 1,570,912 | 517 |
| `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` | 1,000,000,000,000 | no halt | 893,750 | 1,859,144 | 477 |
| `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` | 1,000,000,000,003 | no halt | 745,328 | 980,888 | 423 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---` | 1,000,000,000,013 | no halt | 112 | 280 | 636 |
| `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | 1,000,000,000,011 | no halt | 826,119 | 1,117,856 | 443 |
| `1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA` | 1,000,000,000,000 | no halt | 263 | 472 | 438 |
| `1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC` | 1,000,000,000,011 | no halt | 951,138 | 1,599,168 | 444 |
| `1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---` | 1,000,000,000,005 | no halt | 995,967 | 1,604,928 | 431 |
| `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` | 1,000,000,000,006 | no halt | 3,363,457 | 4,228,288 | 458 |
| `1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD` | 1,000,000,000,022 | no halt | 107 | 208 | 271 |
| `1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---` | 1,000,000,000,017 | no halt | 111 | 280 | 430 |
| `1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---` | 1,000,000,000,016 | no halt | 101 | 248 | 588 |
| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | 1,000,000,000,003 | no halt | 416,871 | 692,408 | 444 |
| `1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF` | 1,000,000,000,003 | no halt | 366 | 888 | 670 |

### Background words shared with ranked families

| words | machines without a family | ranked families with the same words |
|---|---|---|
| `0001` | `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA`<br>`1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF`<br>`1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---`<br>`1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD`<br>`1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`<br>`1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---`<br>`1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE` | R01 (45), R10 (2), R12 (6), R14 (3) |
| `011` | `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA`<br>`1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---`<br>`1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE`<br>`1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA`<br>`1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB`<br>`1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA`<br>`1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC`<br>`1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---`<br>`1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA`<br>`1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA`<br>`1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB`<br>`1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD` | R04 (3), R05 (1), R07 (1), R15 (7) |
| `001` | `1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---`<br>`1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD`<br>`1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA` | R04 (3), R06 (4), R09 (2), R12 (2), R15 (6) |
| `0111` | `1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC`<br>`1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC`<br>`1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA`<br>`1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD`<br>`1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE`<br>`1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---`<br>`1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB`<br>`1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC` | R05 (2), R11 (1), R15 (2) |
| `001` `011` | `1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC`<br>`1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---`<br>`1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB`<br>`1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---`<br>`1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA` | R04 (3), R15 (3) |
| `0001` `0111` | `1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---`<br>`1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC` | R11 (6) |
| `01011` | `1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE`<br>`1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA`<br>`1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC`<br>`1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC`<br>`1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | R15 (1) |
| `010111` | `1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC` | R04 (1), R08 (4) |
| `010111` `011111` | `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF`<br>`1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---`<br>`1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC` | R04 (1), R08 (2) |
| `01011111` | `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC`<br>`1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---`<br>`1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA`<br>`1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC` | R02 (1) |
| `011111` | `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA`<br>`1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC` | R02 (2), R15 (1) |
| `0011` | `1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---`<br>`1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` | R15 (1) |
| `0011` `0111` | `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD`<br>`1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` | R15 (1) |
| `001` `00111` | `1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB` | R06 (1) |

### Background words shared only by machines without a family

| words | machines | table sets |
|---|---|---|
| `001011` | `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF`<br>`1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`<br>`1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---` | T184, T90, T90 |
| `001111111` | `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE`<br>`1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC`<br>`1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC` | T42, T42, T54 |
| `0111111` | `1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA`<br>`1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB`<br>`1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC` | T109, T260, T109 |
| `00100101` `01011111` | `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---`<br>`1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA` | T86, T59 |

<!-- tables: end -->

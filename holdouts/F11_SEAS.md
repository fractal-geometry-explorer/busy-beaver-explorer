# The F11 decode queue by sea type, and the first decodes

14 December 2026. Machines: the 30 F11 machines on route `decode` in `holdouts/FAMILIES.md` (main `5ba7fa46`).
Part 1 groups them by the periodic background ("sea") of their tape; part 2 decodes one machine or table from
three of the groups. Everything is read off runs, so it is observation, not proof, unless it says Lean.

## Part 1. Grouping by sea

### How the seas were found

`tools/seas/seasig.py` runs each machine 10^9 steps (`tools/seas/turns.c`) and takes the tape at the last two turns of the head
(the last time it extended the tape on the right, `R`, and on the left, `L`). At a turn the head has just finished a
full sweep, so the whole tape is in one *form* of the background. Each cell is labelled with the shortest period
p <= 24 of a periodic stretch covering it (stretch length >= max(4p, 16)); the label is the primitive word, rotated to
its least rotation. A cell in no such stretch is *irregular*. The **sea signature** of a machine is the pair
(dominant word at the R turn, dominant word at the L turn): when a sweep rewrites the background, the two differ
(two forms of one background). The growth exponents below compare the tape length at 10^8 and 10^9 steps.

All 30 have tape length close to sqrt(steps) (exponent 0.46 to 0.51) except `1RB0RA_1RC1RF_…` (0.85 between 10^8 and
10^9, a counter at the left end) and `1RB0RD_0LC1LD_…` (0.70) and `1RB0RE_1RC0RE_…` (0.99, nearly linear).

### The groups

Coverage is the share of cells at the turn (R / L). "Irr." is the irregular share.

#### A. `01` sea, a dilute defect gas (5 machines)

The tape is `1010…` with isolated walls (`00`, `11`, `000`, …), as in the G10 defect gases. The G10 toolkit
`tools/defectgas/` applies unchanged (its travel rhythm, particle table and run census work on these tables).

| machine | R / L | irr. | note |
|---|---|---|---|
| `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` | 01 / 01 (99%) | 0% | halts iff `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE` (shield, Lean + busycoq) |
| `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA` | 01 / 01 (99%) | 0% | |
| `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB` | 01 / 01 (100%) | 0% | one transition from G10's `…_0RD1LB` |
| `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` | 01 + 0111 | 3% | mirror pair, thread "Tie the 1010-sea mirror pair" |
| `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` | 01 + 0111 | 3% | (same) |

#### B. `01` sea in one form, a 6-cell word in the other (3 machines)

One sweep direction leaves `01`, the other turns it into `001101` / `001011`; about a third of the tape is irregular.

| machine | R / L | irr. |
|---|---|---|
| `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---` (T90) | 01 / 001011 | 15% / 37% |
| `1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---` (T90) | 001101 / 01 | 38% / 18% |
| `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` | 01 / 001101 | 3% / 35% |

#### C. Density-3/4 seas built on `0111` (8 machines)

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

#### D. Period-5 sea (1 machine)

| machine | R / L | irr. |
|---|---|---|
| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | 00111 / 01011 (82%) | 18% / 15% |

#### E. Period-9 sea `001111111` / `011011111` with a large irregular zone (4 machines)

| machine | R / L | irr. |
|---|---|---|
| `1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC` (T54) | 011011111 / 001111111 | 41% / 40% |
| `1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA` (T54) | 001111111 / 011011111 | 48% / 50% |
| `1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD` (T54) | 011011111 / 001111111 | 58% / 53% |
| `1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC` (T115) | mostly irregular; same words when periodic | 72% / 78% |

#### F. No sea: an irregular zone over `1` and `01` (no `00`), with long `1^n` blocks (9 machines)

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

#### Which to decode first

One per group, starting with the groups that have the most machines per table and the clearest sea:
A (`1RB---_1LC0RF_…`, `1RB0RA_1LC0RD_…_0RA1LB`, `1RB---_0RC0RF_…`: the defect-gas toolkit runs as is),
C (the T27 table: one table, three machines) and E (the T54 table: one table, three machines). Part 2 has the
decodes.

## Part 2. First decodes

One machine or table from each of groups A, C and E.

### Group A: the `01`-sea defect gases (three machines)

Tool: `tools/defectgas/` from the G10 work, unchanged (`ptable.py`, `allhalt.py`, `census.py` with `clhit`). Censuses run to
10^9 steps (`python3 tools/defectgas/census.py MACHINE 1000000000`, about 3 minutes each).

**`1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE`.** The rightward head travels through the `10` background with the
4-step rhythm A0 B1 F0 C1. Every wall it reaches is `11…` or `00…`. A wall starting with `11` (`11`, `1100`,
`110100`, `1101000`, `110100100`, `1100100`) halts if the head arrives in phase F (F0 1RC, C1 0RA, then A reads 1),
and reflects harmlessly in phase A. In 10^9 steps the run meets these walls from the left **173,968 times, always in
phase A, never in F**. So the halting question is a single phase question: is the rightward head ever one phase off
at an `11` wall? A position-mod-4 lock is **not** the reason: over 10^8 steps A0 and F0 occur equally at both even
residues mod 4 (a tally of (cell mod 4, state, read)), so the phase is set locally, by the reflection that starts each rightward run.
Next step: tabulate, for each reflection that starts a rightward run, the distance to the next `11` wall mod 4.

**`1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA`.** The only halting walls (`allhalt.py`, length ≤ 6) are met from the
left: in phase F by `111…`, `1100 00`, `1100 11`, `1110…`, and in phase B by `0011…`, `00111`, `0000 11`.
The run's rightward walls in 10^9 steps are only `00`, `0000`, `000`, `00000`, `0000000`, `0000100`, `00100`
(phase B) and `11`, `0000`, `00`, `1100`, `11010000` (phase F). None of these halts in its phase, and the run never
makes a `111` or a `0011` wall. Closest call: `R F 1100` (95 times) passes, while `110000` or `110011` in phase F
would halt. The gas is very dilute: 3 kinds of collision make 99% of all meetings.

**`1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB`** (one transition from G10's `…_0RD1LB`). The only halting walls up to
length 6 are leftward ones in phase C: `1100`, `11100`, `001100`, `111100`. The run's leftward walls in phase C are
`1110100` (97,011), `00` (37,762), `000100100` (3,605) and `00100` (3,522), and none of them halts. This is a much
richer gas than the other two: 493 kinds of collision in 10^9 steps.

**What group A needs.** A closed list of the walls each machine can make, the defect-gas program of the G10 thread
("Write the defect-gas merging-pair table"). The census says the list is short for the second machine. That one is
the best candidate for a closed-set proof.

### Group C: the T27 table (`1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---` and its two relatives)

Tools: `tools/seas/rounds.c` (one line per return of the head to the left end: step, steps in the round, left end,
furthest cell reached, right end), `tools/seas/snapat.c` + `tools/seas/comp.py` (the tape at given steps, written as runs of
periodic words).

**The head does not sweep the whole tape.** In 10^9 steps it returns to the left end 10,308 times but reaches the right
end only 370 times. A *round* is a trip from the left end to a turning wall and back.

**The tape is a list of domains.** At a left turn the background is the 8-cell word `11010011` and its rotations
(`11110100`, `10100111`, `01001111`, `11101001`). Long domains of it are separated by short walls (10 to 30 cells),
and among them sit **absorbers**: blocks `1^k` with k in the hundreds or thousands. Example (step 300,085,859, left end
at cell -16,329, right end at 850):

    110100 (11010011)^864 1111…111 (11110100)^103 …walls… (11110100)^784 111111010010100 1^2520 0101001 (11110100)^50 … (11110100)^18 …

**The round law, in a steady phase.** One round later (step 300,191,346): the left domain has **one more word**
(864 → 865), the domain left of the absorber has **one word fewer** (784 → 783), the absorber is **3 cells longer**
(2520 → 2523), and the tape is 3 cells longer on the left. The rest is unchanged. Every round costs the same number of
steps (105,487 here). The head bounces between the left end and the absorber, so the absorber eats its left
neighbour at one word per round. The left domain grows by exactly one word per round across the whole phase
(864 at 3.0009e8, 1,338 at 3.5009e8, 1,650 at 3.8300e8: 474 and 312 rounds).

**Phases.** A steady phase lasts as long as the eaten domain does. Here it started at 2.117e8 and ran 1,622 rounds,
until the `(11110100)^m` domain ran out at 3.83e8. Then the turning wall moves to a new place and a new phase starts.
In 10^9 steps there are 30 phases of at least 20 equal rounds; the longest is 1,923 rounds of 119,971 steps. The
other two starts of the table behave the same way (counting rounds at the growing end, which is the right end for
the mirror start): 10,150 and 9,956 rounds in 10^9 steps, with the longest equal phases 1,514 and 1,864 rounds. Between
phases the head goes to the right end, and only then does the right end grow (by a few cells). At the transitions the
walls near the turning point are rewritten. New absorbers and short `(10)^k` stretches appear, for example
`1^12 0100 1^304 01001` and `1^14 (01)^151 00` at 4.12e8 to 4.18e8.

**What this means.** The domain lengths are registers. A phase moves one register into two others (left domain +1,
absorber +3 cells, eaten domain −1 per round). So the machine is a register machine whose instructions are the wall
rewrites at phase transitions. A halt (`1 A>1`, entered only as D with `1 1 [0]`) cannot happen inside a domain
(README), so it can only happen at a transition. **Next step:** log every transition (the walls within about 40
cells of the turning point, before and after, with the register values) and look for a finite list of transition
kinds. If the list is finite, the run becomes a map on register vectors, and the machine moves to route `map`.

**The round law proved, and what a transition does (25 December 2026,** folder of `1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---`**).**
The steady phase is a theorem for every length (`lean/Trip.lean`): a round changes the list only where it turns, and the
absorber `6.1 1.1 k.1` comes back as itself exactly while a block stands in front of it. One round is a finite transducer
(125 crossing sequences, 181 edges), so the rounds inside a transition are exact as well. The list of walls does not
close: windows of up to three neighbouring groups reach a halt. A transition depends on the walls and on 1-runs mod 8,
not on the block sizes (`lean/Jump.lean`: three transitions proved for every size). `c/trips.cpp` runs the three starts for 10^61 to 10^70 rounds, no halt.

### Group E: the T54 table (`1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC` and relatives)

The bulk is already decoded and proved (README, 5 December 2026: the nested-carry sweep map `W`, `lean/Sweep.lean`
in three folders). What was open is the **left end**. New this round (`py/basecalls.py` and `py/basesim.py` in the folder of
`1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC`, the T115 member, which shares the map):

**The left end is always one block `1^(3e)` with e odd.** In 10^7 steps the recursion reaches the left end 7,596
times. Every time, the leftmost block is `1^(3e)` for e in {1, 3, 5, 7, 9, 11}. At most one list element lies between
it and the failing call. So a **base call** is a triple (e, m, j): leftmost block e, at most one element m, tail j.

**Base calls with m = 0 are the bulk rule.** (e, [0], j) returns `1^(3e+6) (1^2 0)^j` aligned (3 cells), i.e. the bulk rule
`W(Q + [x, 0], j) = Q + [x+2] + [0]^j` with the leftmost block as x (e → e+2). All e and j checked to 11 and 9.

**(1, [], j) is a clean base rule.** It returns e' = 1 and the list `[0]^(j+2)`, aligned. The tape grows by 3 cells on
the left. That is 2,117 + 115 + 102 + 46 of the events in the first 10^7 steps.

**The other base calls shift the alignment, by an amount that depends only on (e, m), never on j.** A round trip
normally ends 3 cells right of where it started. In the base calls it ends 3 + δ cells right, and δ is:

| m \ e | 1 | 3 | 5 | 7 | 9 | 11 |
|---|---|---|---|---|---|---|
| none | 0 | 1 | 2 | 2 | 2 | 2 |
| 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 2 | 0 | 1 | 1 | 0 | 1 |
| 2 | 1 | 1 | 1 | 1 | 1 | 1 |
| 3 | 1 | 2 | 1 | 1 | 1 | 1 |
| 4 | 0 | 1 | 2 | 1 | 1 | 1 |
| 5 | 2 | 1 | 1 | 1 | 1 | 1 |
| 6 | 2 | 1 | 1 | 1 | 1 | 1 |

(synthetic round trips from `1^(3e) 0 [1^(3m+2) 0] 1^(3j+1) 000…`, j = 0..9: the same δ for every j). In the real run's
first 10^7 steps: 4,784 base calls with δ = 0, 2,548 with δ = 1, 264 with δ = 2.

**Why that is the whole remaining problem.** When δ ≠ 0, the pending frame on the right has its gap `0^(3m+2)`
shortened by δ. Its refills then start from tails of length ≢ 1 (mod 3), and blocks of length ≢ 2 (mod 3) appear
in the list (a snapshot at 10^9 steps has 1,784 blocks ≡ 1 mod 3 among 9,838). The bulk map does not cover those, and
the run must re-align them before they reach the bulk again. **Next step:** extend `W` to a tail of any length and
blocks of any residue. A synthetic test shows such round trips also end 3, 4 or 5 cells further
right, so the extension is a map on (list, alignment). Then the whole run is one exact map, and the left-end rules
can be proved in Lean like `lean/Sweep.lean`.

## Part 3. Sorting by defect count

23 December 2026. Machines: the 29 F11 machines on route `decode` in `holdouts/FAMILIES.md` (main `050be451`), plus
the four G10 defect gases that `tools/defectgas/` was written for, as a yardstick. Part 1 asked which word the
background repeats. This part asks how many pieces the background is cut into, and whether that number stays small.
Everything is read off runs to 10^10 steps. "Bounded" below means "did not grow in the run", not a proof.

### How defects were counted

`tools/seas/turnsat.c` saves the tape at 61 step counts spaced evenly on a log scale from 10^6 to 10^10, and at the
first right turn and left turn after each (71 to 183 snapshots per machine). `tools/seas/defects.py` gives each cell to
the periodic stretch of shortest period that covers it (same rule as part 1). A *domain* is a maximal run of cells in
one stretch. The *sea words* are the words that cover at least 5% of the tape in one of the last snapshots. A *defect*
is the gap between two consecutive sea domains: it can be empty (a phase slip), a few cells, or a wide irregular zone.
Defects closer together than 16 cells count as one. The *exponent* is the slope of log(defects) against log(steps)
from 10^8 to 10^10; the tape length has exponent 0.5 for all but three machines. `tools/seas/defect_table.py` assigns
the class; all numbers are in `holdouts/f11_defects.json`.

### Class 1. A sea over the whole tape and a defect count that stays small (9 machines)

The sea covers at least 97% of the tape and no snapshot has more than 31 defects, on a tape of 100,000 to 200,000
cells. The sparsest of the four G10 gases, `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB`, falls in this class too.

| machine | sea words | sea share | defects at 10^6, 10^7, 10^8, 10^9, 10^10 | range from 10^8 | exponent |
|---|---|---|---|---|---|
| `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` | 01 | 100% | 8, 9, 10, 9, 8 | 8 to 11 | -0.01 |
| `1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF` | 00101111 0111 1 | 100% | 3, 4, 6, 6, 5 | 2 to 7 | 0.00 |
| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | 0011 0111 | 100% | 3, 3, 4, 3, 3 | 2 to 4 | -0.00 |
| `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` | 010111 011111 | 99% | 2, 1, 2, 4, 3 | 1 to 4 | 0.01 |
| `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB` | 01 | 100% | 7, 10, 18, 14, 18 | 12 to 21 | 0.01 |
| `1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---` | 00111101 0111 1 | 100% | 2, 5, 6, 6, 7 | 3 to 8 | 0.06 |
| `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB` (G10) | 01 | 100% | 12, 16, 20, 24, 30 | 18 to 31 | 0.06 |
| `1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD` | 0101110111 0111 0111011111 | 100% | 11, 12, 19, 21, 29 | 17 to 29 | 0.07 |
| `1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---` | 00111101 0111 1 | 100% | 4, 5, 6, 7, 8 | 2 to 8 | 0.09 |
| `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` | 01 | 100% | 6, 11, 12, 11, 14 | 9 to 16 | 0.12 |

What the defects are (kinds = distinct triples of left sea word, gap content, right sea word over all snapshots; in
brackets how many were first seen after 10^9 steps):

- `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD`: 2 to 4 defects, 49 kinds (1 new). The tape is one `0111` domain and one
  `0011` domain with a short control word at the left end, e.g. `… (0111)^30695 (0011)^17003` at 10^10 steps. The best
  candidate for an exact model with two or three counters.
- `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF`: 1 to 4 defects, 28 kinds (9 new). Two or three `010111` domains and a short
  `011111` domain at the right end.
- The T27 table (`1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---`, `1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---`,
  `1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF`): 2 to 9 defects, but 165 to 205 kinds, of which 25 to 33 are new in the
  last decade. So the register reading of part 2 holds with at most about nine registers at a time, and the walls
  between them do not come from a short list. That matches the 926 local changes found in part 2.
- `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE`: 8 to 11 defects, 47 kinds (3 new). Almost the whole tape is two `01` domains;
  the other defects sit in the last few hundred cells at one end.
- `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB`: 12 to 21 defects, 104 kinds (15 new), spread over the whole tape with
  `01` domains of thousands of words between them.
- `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB`: 9 to 16 defects, 53 kinds (10 new); one of them is a stretch of `0111`
  domains near the left end.
- `1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD`: 17 to 29 defects and still rising slowly (exponent 0.07), 247 kinds
  (64 new). The largest count in the class; it may belong in class 2.

### Class 2. A sea over the whole tape and a slowly growing defect count (1 machine)

| machine | sea words | sea share | defects at 10^6, 10^7, 10^8, 10^9, 10^10 | range from 10^8 | exponent |
|---|---|---|---|---|---|
| `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` (G10) | 01 | 98% | 22, 42, 58, 80, 129 | 54 to 134 | 0.16 |
| `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` (G10) | 01 | 98% | 16, 28, 49, 66, 88 | 44 to 92 | 0.16 |
| `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` (G10) | 01 | 99% | 24, 45, 52, 80, 120 | 52 to 124 | 0.18 |
| `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA` | 01 | 100% | 20, 45, 82, 113, 218 | 69 to 220 | 0.26 |

Three of the four G10 gases are here, with exponents 0.16 to 0.18. `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA` grows
faster (0.26) but its defects are the simplest of all: of the gaps seen, most are empty phase slips or a single `00`
(110 kinds, 12 new in the last decade, against 422 to 549 kinds for the three G10 gases).

### Class 3. A sea with a few wide irregular zones (3 machines)

The sea covers 65% to 90% of the tape; the defect count is small or grows slowly, but single defects are thousands
of cells wide, so a defect is a zone with its own dynamics and not a particle.

| machine | sea words | sea share | defects at 10^6, 10^7, 10^8, 10^9, 10^10 | range from 10^8 | exponent |
|---|---|---|---|---|---|
| `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` | 0111 | 77% | 6, 6, 14, 17, 29 | 11 to 31 | 0.10 |
| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | 00111 01011 | 80% | 1, 2, 3, 8, 9 | 2 to 15 | 0.16 |
| `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | 01 011011111111110111111 0111111 | 78% | 6, 23, 47, 90, 164 | 47 to 169 | 0.26 |

### Class 4. The defect count grows with the tape (16 machines)

The exponent is close to the exponent of the tape length, so the density of defects stays constant: no dilute gas.

| machine | sea words | sea share | defects at 10^6, 10^7, 10^8, 10^9, 10^10 | range from 10^8 | exponent |
|---|---|---|---|---|---|
| `1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD` | 001111111 1 | 33% | 7, 53, 135, 247, 898 | 125 to 977 | 0.38 |
| `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` | 001 01 | 39% | 2, 24, 1, 12, 60 | 0 to 916 | 0.45 |
| `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB` | 1 | 54% | 0, 2, 8, 17, 63 | 3 to 77 | 0.46 |
| `1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---` | 0001 0111 | 75% | 5, 11, 37, 139, 414 | 37 to 527 | 0.48 |
| `1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC` | 001111111 011 011011111 1 | 35% | 18, 37, 133, 365, 1,441 | 82 to 1,991 | 0.49 |
| `1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC` | 01 01010111 0111 01111111 1 | 54% | 20, 53, 176, 550, 1,735 | 176 to 1,793 | 0.50 |
| `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---` | 0 01 01010111 1 | 41% | 25, 105, 211, 710, 1,989 | 154 to 3,010 | 0.50 |
| `1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA` | 001111111 011 1 | 43% | 17, 53, 148, 282, 1,759 | 82 to 1,872 | 0.51 |
| `1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB` | 01 0111 1 | 57% | 21, 73, 229, 772, 2,375 | 229 to 2,375 | 0.51 |
| `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` | 001101 01 | 78% | 55, 142, 398, 1,255, 5,095 | 361 to 6,356 | 0.52 |
| `1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---` | 001101 01 | 58% | 9, 27, 103, 288, 768 | 42 to 773 | 0.53 |
| `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---` | 001011 01 | 61% | 10, 21, 81, 165, 535 | 35 to 893 | 0.54 |
| `1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC` | 001111111 011 011011111 1 | 56% | 19, 57, 116, 269, 1,142 | 85 to 1,142 | 0.55 |
| `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` | 1 | 22% | 1, 1, 9, 55, 188 | 9 to 188 | 0.62 |
| `1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---` | 01 01010111 0101011101110111 0111 0111011111111111 | 33% | 6, 12, 36, 100, 553 | 9 to 575 | 0.63 |
| `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` | 011 | 41% | 13, 121, 676, 5,880, 58,636 | 676 to 58,636 | 0.98 |

Three of these are not uniform mixtures. `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB` is one block of 1s (54% of the tape)
beside one irregular zone, and its 63 "defects" are short runs of 1s inside the zone.
`1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` has a sea over 78% of the tape, and 3,019 of its 5,095 defects at 10^10 steps
are empty phase slips: a dense but simple gas. `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` has a tape that grows
linearly.

### What follows

- The defect-gas models in the repo fit the four `01`-sea machines of classes 1 and 2
  (`1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE`, `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB`,
  `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB`, `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA`). By this measure they are at
  least as tame as the G10 gases: fewer defects, or fewer kinds of defect.
- Two machines have so few defects that a counter model is the natural next step, not a gas:
  `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` and `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF`.
- The T27 table and `1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD` have few defects but many kinds; the toolkit's fixed
  `10` background does not apply to their longer sea words.
- The 19 machines of classes 3 and 4 are not candidates for a bounded-defect model.

# Four screens of open machines: spliced tapes, counting laws, flipped cells and late halts (27 and 28 December 2026)

The first two were run on the 450 machines that were open on 27 December, the third (part 3) on the 448 open later that day. Results of the first two per machine: [`shape_screens.tsv`](shape_screens.tsv).

## 1. Spliced tapes: could the look of the tape alone prove it?

**The test** (`tools/c/splice.c`, trusted computation). Take the machine's own tape at a random step between 10^4 and 10^6. On one side of the
head find two places where the same W cells stand, and leave out the stretch from one to the other, or write it twice. Every W cells in
a row on the new tape also stand somewhere on the old one. Run the new tape and see whether it halts.

If spliced tapes halt, a set of tapes described only by which W cells may stand next to each other cannot prove that the machine never
halts: such a set, if it holds the whole run, holds the spliced tape as well, because the W cells next to the head are not changed either. If spliced tapes do not halt, nothing is proved, but a proof by the look of the tape remains possible.

| splices | windows kept | runs per machine | steps | machines with a halt |
|---|---|---|---|---|
| 1 | 12 cells | 40 | 2·10^6 | 102 of 450 |
| 3 | 4 cells | 40 | 2·10^6 | 175 of 450 |
| 12 | 2 cells | 250 | 3·10^5 | 195 of the 266 without a halt in the first two rows |

**The last row leaves 71 machines** that never halted, although 12 splices with 2-cell windows leave little of the real tape's order. They are the
rows of the table with a 0 in `halts_2x12`. A missing halt in 250 runs only says that halts are rarer than about 1 in 80.

**Machines whose spliced tapes halt most often** (1 splice, 12-cell windows, halts in 40 runs):

| machine | halts |
|---|---|
| `1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA` | 24 |
| `1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB` | 22 |
| `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` | 19 |
| `1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA` | 15 |
| `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` | 12 |
| `1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF` | 10 |
| `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` | 9 |
| `1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC` | 8 |
| `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD` | 7 |
| `1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA` | 7 |
| `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` | 6 |
| `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` | 6 |
| `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---` | 6 |
| `1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---` | 5 |
| `1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---` | 5 |
| `1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD` | 5 |
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---` | 5 |
| `1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE` | 4 |
| `1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB` | 4 |
| `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA` | 4 |
| `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` | 4 |
| `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` | 4 |
| `1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB` | 4 |
| `1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---` | 4 |
| `1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---` | 4 |

**Recorded odds.** Of the 44 machines whose halting odds are recorded as small or zero "for structural reasons", a longer run (60 splices with
12-cell windows, 10^7 steps) found halts for 7:

| machine | halts in 60 |
|---|---|
| `1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF` | 6 |
| `1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---` | 6 |
| `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` | 4 |
| `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD` | 2 |
| `1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---` | 1 |
| `1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---` | 1 |
| `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` | 1 |

For these the phrase "structural" needs a reason that sees more than 12 cells at a time. Spliced tapes are not the real tape, so this is no estimate
of the odds themselves.

    gcc -O2 -o splice tools/c/splice.c -lm
    ./splice MACHINE 40 2e6 12 1e4 1e6 1 1        # row 1;  row 2: 40 2e6 4 1e4 1e6 1 3;  row 3: 250 3e5 2 3e3 3e5 7 12
    ./splice MACHINE 60 1e7 12                    # the last table

## 2. Counting laws: a quantity that no step breaks

**The question.** Give each 1 on the tape a weight that depends on its position mod r. When is the total, mod p, fixed by the state and the head's
position mod r, for the whole run? Every transition must keep it, which gives linear equations. `tools/py/bbtools/ones_law.py` solves them for p = 2, 3, 5, 7
and r = 1 to 6. A solution is a proof for the whole run; the program also tests each one against 20,000 steps.

**57 of the 450 machines have such a law:**

| law | machines |
|---|---|
| the state fixes whether the number of 1s is even or odd | 9 |
| the state and the side of the checkerboard the head is on fix it | 22 |
| the state fixes the number of 1s mod 3 | 6 |
| weights 1 and 2 on alternate cells, mod 3 | 2 |
| two parities of 1s over positions mod 3 (weights 1, 1, 0 and 0, 1, 1), mod 2 | 18 |

For example, the number of 1s on the tape of `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` is even in the states A, C and E and odd in B, D and F, at every step.

**It decides none of them.** A closed-set search (n-gram windows of up to 20 cells a side) in which each half tape also carries its value in the group behind such a law
reached an abstract halt at 20 cells for 54 of the 57, whichever version of the law was used. The other three
ran over the limit of 1.2·10^7 configurations at 16 or 20 cells. (The search program is not kept in the repository; no proof came out of it.)
The laws are cheap checks for simulators
and for claimed rules: a rule that breaks the machine's law is wrong.

    cd tools/py && python3 -m bbtools.ones_law MACHINE

## 3. One flipped cell: which machines go on halting? (27 December 2026)

**The test** (`tools/c/flip.c`, trusted computation). Run the machine to step 10^6, flip one random cell of the visited tape, run on to step 10^8.
200 flips for each of the 448 machines that are open and the 154 that are decided. What counts is *when* a run halts. A halt right after the flip only shows the damage.
A *late* halt, after step 10^7, shows that an ordinary-looking tape of this machine can still halt long after the odd cell is gone. Results per machine:
[`flip_screen.tsv`](flip_screen.tsv). `tools/c/flipcheck.c` repeated 143 of the halts of four machines cell by cell: all 143 at the same step.

| machines | number | some run halts | some run halts late | at least 4 of 200 halt late |
|---|---|---|---|---|
| proved to halt | 54 | 52 | 28 (52%) | 8 |
| proved never to halt | 100 | 83 | 13 (13%) | 5 |
| open | 448 | 365 | 66 (15%) | 22 |

**What it says.** Late halts are four times as common among the machines that halt as among those that never do. The open machines look like the second
group, not the first. If the decided machines were typical, only a few percent of the open ones would halt. They are not typical (halts that come early were found first),
so this is a hint and not an estimate. The screen decides no single machine: 13 machines that never halt show late halts, and 26 that halt show none.

**Late halts by the recorded route of the machine** ([HALTING_ODDS.md](HALTING_ODDS.md)); the two were made independently:

| route | machines | with a late halt |
|---|---|---|
| a halt hunt pays (`hunt`) | 15 | 9 |
| probably halts, out of reach (`neither`) | 55 | 18 |
| a proof is the only route (`proof`) | 272 | 35 |
| work out the model (`model`) | 39 | 3 |
| no model yet (`decode`) | 67 | 1 |

**Most late halts among the open machines** (halts of 200 after step 10^7):

| machine | late halts |
|---|---|
| `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` | 56 |
| `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` | 43 |
| `1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---` | 43 |
| `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` | 34 |
| `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE` | 32 |
| `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD` | 26 |
| `1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC` | 24 |
| `1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE` | 23 |
| `1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE` | 23 |
| `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` | 21 |

All ten already have a model or a hunt of their own. **No neglected machine stands out**, so the screen gives no new target for a hunt.
Of the 46 open machines whose deepest run is 10^9 to 10^13 steps, 43 never halted late in 200 flips. A longer plain run of those is unlikely to pay.
A machine whose halting shape is made only by its own rare events can still be missed, and so can one whose hazard sets in after step 10^8.

    gcc -O3 -march=native -o flip tools/c/flip.c && ./flip MACHINE 1e6 1e8 200          # about 5 seconds
    gcc -O2 -o flipcheck tools/c/flipcheck.c && ./flip MACHINE 1e6 1e8 60 LIST | grep HALT | ./flipcheck MACHINE

## 4. Damaged tapes from many times: which machines go on halting late? (28 December 2026)

**The question.** For 89 open machines the recorded halting odds were blank ("no model yet", "unknown" or "not quantified"). Part 3 took
200 flips from one tape each, too few for a rate. **The test** (`tools/c/late.c`, trusted computation): stop the machine at 100 random steps between
10^5 and 10^6, damage each of the 100 tapes in 20 ways (one to three random cells flipped), and run from step t to step 100 t. That is 2,000 runs per
machine. What counts is again the late halts, after step 3.16 t. The 27 machines with the most of them near the end were run again from 30 steps between 10^7 and 10^8, 300 runs
to 31.6 t each. Results per machine: [`late_halts.tsv`](late_halts.tsv) (counts of halts by step, in units of t).

| result | machines |
|---|---|
| no late halt in 2,000 runs | 46 of 89 |
| some late halt | 43 of 89 |
| of the 27 run again: no late halt | 15 |
| of the 27 run again: still halting after step 10 t | 8 |

No late halt in 2,000 runs means a rate below about 0.1% per tenfold of steps at these times (95% bound), for damaged tapes.

**The rate falls.** Over the same 27 machines the halts between 3.16 t and 10 t drop from 1.2% of the runs to 0.5% when t is a hundred times later, and those
between 10 t and 31.6 t from 0.44% to 0.33%. Part of that can be selection, since the 27 were picked for
their late halts in the first test (at least 7 between 10 t and 31.6 t, or at least 2 after that).

**The eight that go on halting:**

| machine | late halts of 2,000 (3 to 10 t, 10 to 32 t, 32 to 100 t) | of 300, later (3 to 10 t, 10 to 32 t) | the real run has no halt in |
|---|---|---|---|
| `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB` | 67, 30, 22 | 5, 7 | 1.2·10^70 (Lean) |
| `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC` | 44, 10, 8 | 2, 6 | 10^144,000 (Lean) |
| `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---` | 16, 28, 52 | 2, 3 | 1.1·10^20 (trusted) |
| `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` | 59, 19, 17 | 8, 3 | 10^44,300 (Lean) |
| `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA` | 55, 10, 2 | 4, 3 | tape of 10^13,165 cells (trusted) |
| `1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---` | 43, 7, 0 | 5, 2 | 10^6,020 (Lean) |
| `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---` | 34, 4, 10 | 5, 2 | 10^30,000 (Lean) |
| `1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---` | 39, 7, 1 | 2, 1 | 10^6,020 (Lean) |

Seven of them have already been followed over dozens to many thousands of tenfolds of steps. With a rate of about 1% per half-decade a run of thousands of
tenfolds would have halted, so for those the real tape is safer than a damaged one, and the rate says nothing about the machine. (For the first machine, with
70 tenfolds, it is only a hint.) The one left is `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---`: its late halts grow in the first test (16, 28, 52) and its real run
has been followed only to about 10^20 steps. **It is the one target for a halt hunt in this list.**

**`1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---`** is typical of the 46. A damaged tape often halts at once (186 of 2,000 runs, and 43 of 300 later), but once that is
over it never does: no halt after step 3.16 t in any run. The damage is either deadly within a few sweeps or it becomes an ordinary part of the irregular text.

Not shown: anything about an undamaged tape. A machine whose halt needs its own rare events can look safe here.

    gcc -O3 -march=native -o late tools/c/late.c
    ./late MACHINE 1e5 100 100 20     # 2,000 runs, about a minute
    ./late MACHINE 1e7 31.7 30 10     # 300 later runs, 1 to 4 minutes

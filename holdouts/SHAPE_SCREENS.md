# Two screens of all open machines: spliced tapes and counting laws (27 December 2026)

Both were run on the 450 machines that were open on 27 December. Results per machine: [`shape_screens.tsv`](shape_screens.tsv).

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

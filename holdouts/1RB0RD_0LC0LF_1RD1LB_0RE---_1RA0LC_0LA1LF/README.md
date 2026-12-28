# 1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF

bbchallenge id 106698. One of the six-state holdouts whose halting from blank tape is open; analyzed by hand (group G02). **Decoded (9 Dec 2026): the same base-4 odometer of walls as 1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF, whose table it shares up to renaming the states**; the defects are the odometer's digits. The pages are built from [`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RD |
| B | 0LC | 0LF |
| C | 1RD | 1LB |
| D | 0RE | --- |
| E | 1RA | 0LC |
| F | 0LA | 1LF |

## What it does

The head sweeps between the ends over a background of `100` blocks carrying a few short defects. Writing `a^k` for
`(100)^k`, at the steps where E reaches a new cell on the right:

    step 1,237,212:   10 a52 0 a22 10101010 a283 0 a358 1010 a102 0
    step 1,312,414:   10 a52 0 a21 11101010 a278 1 a344 1010 a162 0
    step 59,431,697:  10 a15 101010101010 a108 10101010 a1199 1110 a1 0 a954 1110 a747 1010 a3157 0

Each right sweep shifts the background by one cell (A: `100` to `001`, D: `001` to `010`); the defects alternate
between forms such as `1010` and `1110`, drift left at different speeds, and new ones are born at the right end.
Width 18,579 at step 59,431,697, about quadratic time.

## The decode (9 December 2026): a base-4 odometer of walls

**This machine is 1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF started in another state.** Renaming our states A, B, C,
D, E, F to D, E, A, B, C, F turns our table into that one, halting transition included (`holdouts/related.json`), so
our run from blank tape is that table's run from blank tape started in its state D.  That machine is decoded as a
base-4 odometer whose digits are the walls between blocks of the word `100`
([its README](../1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF/README.md#the-odometer-decoded-24-nov-2026)), and so is
this run: the "defects" of the first look are the walls.  The two runs never share a configuration (checked on 10^7
steps), but they obey the same rules; what differs is the start-up and so the block lengths.

**Representation.**  At an *R-instant* (the head back at the right end, in state A on the next-to-last cell) the tape is

    L a^n1 w1 a^n2 w2 ... wk a^n(k+1) 1 A>1 0          (a = 100)

where `L` is the left end (`00` or `10`, a binary digit) and every wall `w` is one of four shapes, the digits of a
base-4 counter whose least significant digit is the last wall.  One *trip* (R-instant to R-instant) adds 1: the head
runs left over every wall showing 3, which becomes 0 (a carry), moves the first other wall on by one digit, and
comes back.

| wall | digit | becomes | block on its left | block on its right | steps (+ 8 per word crossed) |
|---|---|---|---|---|---|
| `1010` | 0 | `0` | +1 | +1 | 19 |
| `0` | 1 | `1110` | -2 | +2 | 31 |
| `1110` | 2 | `1` | 0 | +2 | 19 |
| `1` | 3 | `1010`, carry goes on | -2 | +1 | 4 |

A wall of r merged walls, `(1010)^r` (left when a block between walls runs out), is one digit with the four shapes
`(1010)^r`, `(1010)^(r-1) 1000`, `1110 (1010)^(r-1)`, `1110 (1010)^(r-2) 1000` and the same totals: over a full cycle
a wall takes 3 words from the block on its left and gives 6 to the block on its right.  When the carry passes the
last wall and the left end is `00`, the head makes a **visit of the left end**: it sweeps left over the whole tape
(5 steps per word), then right in a zigzag (14 steps per word, two words per cycle), every wall is back to digit 0,
the left end is `10`, and the head arrives at the right end in E or in B depending on
the parities of the blocks; after an arrival in E the right end grows a new wall `1010` with a block of 5 words
(`spawn`).

**Macro map** (derived for the sister machine from the digit rules, and seen in this run).  Between two visits there are 2·4^k trips (k walls), and if no block runs out the period changes the
blocks by **-4, -12, -48, ..., -12·4^(k-2), +12·4^(k-1)** (and a new last digit every second visit).  So the first
block counts down by 4 per visit, the second by 12, and so on, while the last blocks grow; the visits get rarer by a
factor of about 4 per new wall (the "exp" side of the growth shape; the right end grows like the square root of
time).  When a block between walls empties, its two walls merge into one wall `(1010)^r`; when the *first* block
empties, it folds with its wall into the left end, which shrinks back to `10` over a few visits (transient left ends
`110`, `101010`, `1101010`, ...), and the next block becomes the first.

**From blank tape.**  The first R-instant in state A with the right end `110` is step 427, tape `00 a^3 1010 a^5 110`.
The early tape of the first look, at the R-instant after the visit at step 186,051,726, reads
`10 a^7 (1010)^3 a^84 (1010)^2 a^1104 (1010)^2 a^576 (1010)^2 a^5376 1010 a^3070 10101110`: walls are (1010)^r, the
first block counts down 16, 12, 8, 4 at four visits and runs out at step ~7.8·10^8.

**The exact macro** (`py/odometer/`).  `run.py` drives the sister machine's macro (`l1.py`: one exact trip with long
blocks cut down; `macro.py`: many trips of the odometer in closed form, step count included), translating the state
names; `c/rtrips.c` is a direct simulator of *our* table.  `validate.py 2e10`: all 113,864 trips of `l1.trip` agree
with the direct run (state, tape, step count) and the macro agrees at all 35 visits of the left end.  `far.py`: from
blank tape to step **6.72·10^706** (707 digits) through 4,881 visits of the left end, 584 walls at the end, no halt
(`data/odometer/summary.json`, a thinned sample in `data/odometer/visits_sample.json`).  The first block ran out at
visits 2, 6, 7, 24, 41, 244 and 254 (step ~10^41); since visit 274 the first block, 122,844 words, counts down by
exactly 4 per visit, so the next run-out of the first block comes at visit ~30,985, out of reach of this run.  The
walls met at the visits are `(1010)^r` with r in {1, 2, 3, 4, 6, 8, 10, 12, 14, 16, 20}, apart from one wall holding a
short block (12 words) about to run out at visit 16; the left end is `10` at all but 52 visits, the others being the
foldings after the run-outs.  The run-out at visit 44/45 is of a second kind, see below.

### How it could halt

The halting transition is D1.  D is entered only by A1 = 0RD and C0 = 1RD, so the machine halts exactly when A reads
`1 1` or C reads `0 1` (`halts_A_11`, `halts_C_01`); these are the sister's `D>1 1` and `A>0 1`.  None of the odometer
moves, visits, spawns, merges or foldings seen in the run writes either: two adjacent 1s appear only briefly next to the
moving head.  But ordinary lists of blocks and walls do reach a halt (next section), so the odometer's rules do not
exclude one; it depends on the block lengths and the order in which blocks run out.

### Run-outs of the second kind (27 December 2026): the odometer can halt

**The list model** (`py/odometer/listmodel.py`).  The tape at every R-instant follows from a few numbers.  Let
G = 0, -2, -3, -4 and H = 0, +1, -1, -1 for the digits 0, 1, 2, 3 of a single wall (G = 0, -2, -3, -5 and H = 0, 0, -1, -1
for merged walls).  A block between a wall with digit d and a wall with digit e has R + G(d) + H(e) words, and R changes
only when the wall on its left completes a turn: by -6.  When R reaches 0 both walls show 0 and they merge.  With the
rules for the left end (in the file) this gives the real run's tape at all 1,087 R-instants from step 59,567 to
3,000,000, and random lists agree too.  Two kinds of first block:

- *Odd* first block at the left end `10`, every R a multiple of 6 (this run, from the start-up to visit 44).
- When the first block then has length 1 mod 4, it runs out one phase early.  The visit that follows does nothing at the
  right end (no new wall, no extra word), so the block made in that period gets R = 1 or 5 mod 6: an **odd block**.
  The first block is even from then on.  (Parity: "first block odd" plus the number of odd blocks keeps its parity.)

**This run did it at visit 44/45**: the first block becomes 804 words, and the block born at visit 46/47 has R = 1 mod 6.
At visit 254 it has become the second block (over 10^6 words), and all others are regular.  So "folded each time the
same way" was wrong for visit 45.

**Lists of this kind halt** (`c/kinds.cpp`, random lists with inner blocks up to 25 words and up to 4 walls, 10^6 steps each):

| kind | lists | halt |
|---|---|---|
| first block odd, no odd block | 6,345 | 0 |
| first block even, one odd block, R = 5 mod 6 | 2,381 | 17, all from lists that start with an empty first block after `10` |
| first block even, one odd block, R = 1 mod 6 | 2,432 | 58 |

A halt comes when the odd block runs out between two walls, and depends on R modulo 96, the phase and the two walls.  A
list of the first kind can get there by itself: `a^7 1010 a^54 110` (the shape of the real tape at step 3,020,
`a^21 1010 a^5 110`) halts after 9,592,168 steps (**Lean**, `listStart_halts` in `lean/HaltingList.lean`,
`native_decide`).  Of 400 random lists of the first kind, 30 halted within 300 visits of the left end
(`py/odometer/hazard.py`): 22 of them by visit 31, 5 between visits 34 and 45, 3 between
76 and 83 (all 8 that were checked cell by cell do halt).

**What comes next here** is worked out in the next section.

### Lifetimes: the run to visit 258,332 and beyond (27 December 2026)

Visits are counted from step 59,567 here: 7 fewer than in the text above.  Everything in this section rests on the list
model, which is measured, not proved.

**One visit at a time** (`py/odometer/visits.py`).  The list model can jump from one move of the first wall to the next.  It
gives the exact macro's tape at all 992 visits compared (up to the macro's visit 1,000), in seconds where the macro needed
minutes to hours.

**Small numbers behind the huge blocks** (`c/lifetimes.cpp`).  Number the inner blocks 0, 1, 2, ... from the left and write
R = 6·4^(i-1)·y + o for block i, with o = 0 for a regular block.  In this run y is always a whole number, and the rules
become:

- y falls by 1 per move of the first wall (8 moves per ordinary visit, 2 per folding);
- at y = 0 the block goes away, its two walls merge, and y of **every block to its right is multiplied by 4**;
- every second visit a new block starts at the right end, with y = the moves since the last birth (times 4 for every run-out since).

So a block is affected only by blocks to its left.  The program does 250,000 visits in 0.1 s.  At visit 24,717 (2,954 walls) all
walls, blocks and phases equal those of the visit model.

**The run:**

| visit | what happens |
|---|---|
| 30,980 | the odd block of visit 39 becomes the first block, 909,268 words (the forecast of the section above); no harm |
| 258,299 | that block runs out: a run-out of the second kind, as forecast |
| 258,301 | a new odd block (R = 1 mod 6) is born; its lifetime is only 64 moves |
| **258,332** | it **runs out between two walls** (2 and 6 merged walls), for the first time in this run |

The list then has 34,658 walls and its last blocks have more than 4^34,656 words, so this is beyond 10^20,865 steps.

**It does not halt there, on shortened lists** (`py/odometer/irregular.py`).  The full tape is far too long for the macro.  The script
keeps the last 12, 20 or 60 inner blocks with the same lifetimes and remainders, behind the real first block, and runs the exact macro.
All three agree: no halt; the walls 2 and 6 become one wall of 4 and the irregularity passes to a neighbour; at visit 258,378 it runs
out again; from visit 258,379 the list model holds again, with **two** irregular blocks, R = 1 and R = 2 mod 6.  That the full tape
does the same is very plausible (the lengths only enter through their lifetimes and remainders) but not proved.

In smaller lists the same run-out obeys a simple rule: walls of p and q cancel to a wall of |p - q|, the irregularity goes to the
left block if p < q and to the right one if p > q, and if p = q both neighbours join.

**The next time** (`py/odometer/frontlist.py`).  Only blocks to the left matter, so the 34,660 blocks up to the irregular ones are a closed
system with finitely many run-outs, and exact integers follow it to the end: 19,313 run-outs between walls and 15,346 of the first
block later, **near visit 2^69,304**, the block with R = 1 becomes the first block, with length 0 mod 4 at the left end `110`.  That is
the situation of visit 30,980 again, so the run-out after it is again of the second kind and makes a new short-lived odd block.  The
same script started at visit 1,000 gives visit 30,980 and 909,268 words correctly.

So the dangerous moments come in cycles: an odd block reaches the front, runs out, and a new odd block runs out soon after near the right end.
Each cycle can halt, and each is far longer than the one before.  Whether one of them does depends on the last few dozen
blocks at that moment.  They might be computable without running, because the lifetimes near the right end look self-similar in the visit
number.

### Which run-outs halt, and how often (27 December 2026)

**Small lists** (`py/odometer/halting_case.py`, exact macro).  An irregular block (R = o mod 6, o = 1 to 5) runs out at the first or second
place behind the first block, between walls of 1 to 4 and 1 to 6 merged walls, in both phases, with first blocks of 600 to 603 words:
1,440 lists, each followed for 70 visits.

- A halt **in the visit of the run-out** occurs in one case only: o = 1, first place, a **single wall** on its left, at least two merged
  walls on its right, one of the two phases, and an even first block.  All ten such lists halt.
- Four more lists halt 17 visits later (o = 4, first place, four merged walls on the left), so a run-out can also halt as a
  late consequence.

**Pieces of the real list** (`py/odometer/cycle_odds.py`).  A cycle is started by hand: a run-out of the second kind in front of the last 300 to
900 blocks of the list at a random visit between 40,000 and 120,000.  Every irregular block that this makes is followed until it halts the machine
or comes to the front, through the exact macro at its run-outs.  With 30 seconds per piece, 163 of 251 pieces came to an
end: **2 halted** (seed 1059 at the fifth run-out, seed 1250 at the first), 161 did not.  In both the last run-out is of a block with o = 1 at the
first place.

So a cycle halts with a chance of about 1%, on this small sample.  In 110 of the 161 pieces some irregular block came to the front with length
0 mod 4, which starts the next cycle, so the chain of cycles can also end.  That gives very roughly 4% for a halt ever, if later cycles
behave like these pieces, and if no other cycles start.  Neither is known.

### The run-out near visit 2^69,308 (27 December 2026): no halt found

The newest blocks near a far-away visit can be sampled without the run (the method and its checks are in the
[README of the third machine with this table](../1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/README.md), *Past the break*).

- After the block with R = 1 mod 6 has come to the front near visit 2^69,304, it is used up near visit 2^69,308, by a run-out of the second kind.
  When 13 words of it are left (`py/odometer/moment.py`), all 19 old blocks right of it have the same y/8 mod 4^30 (15,002,572 mod 4^12).
- 225 sample lists with that distance mod 4^5 went through the moment in the exact macro: **none halts there**.  Each leaves one new block with
  R = 1 mod 6, as at visit 258,299.
- Followed further for 15 seconds each, 149 lists came to the end of all irregular blocks without a halt; 76 were not finished.  The older block with
  R = 2 is far away and was left out.

This is a sample, not a proof: it says that a halt in this cycle is unlikely.

## Status

Open.  The only halt is D reading a 1.

- **Lean, kernel** (`bash lean/check.sh`, ALL CHECKED): A on `1 1` and C on `0 1` halt (`halts_A_11`, `halts_C_01`,
  `lean/Rules.lean`), five shift rules over the background; **the odometer rules for every block length**
  (`lean/Odometer.lean`, 24 theorems, generated by `py/odometer_lean.py` from the sister machine's generator with
  our state names): the three digit changes of a last wall (`last_d0`..`last_d2`) and of a double wall
  (`last_e0`..`last_e2`), a carry from a last wall `1` or `11101000` into each digit (`carry_*`), the four phases of
  a wall of r+2 merged walls (`multi_0`..`multi_3_carry`), the left end `10 -> 00` (`left_10`) and the new wall after
  an arrival in E (`spawn`); **chained moves** (`lean/Macro.lean`, generated by `py/macro_lean.py`): four trips of a
  full cycle of the last digit with the carry into its neighbour (`cycle_d0`, `cycle_d1`, `cycle_d2`: the -3/+6
  totals), and the visit of the left end for no wall and for one wall, each block even or odd (`visit0_even`,
  `visit0_odd`, `visit1_ee`, `visit1_oe`, `visit1_eo`, `visit1_oo`), with exact step counts.  `lean/Blank.lean`:
  halting configurations, 10^4 steps (kernel), 10^7 (`native_decide`).
- **Lean, compiled code**: no halt in the first 10^4000 steps (27 December 2026): `blank_runs_long1`, `lean/RunLongB.lean` in the folder of
  `1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---`, whose proved run on lists of blocks and digits holds for this start too
  (`lean/Run.lean`, `lean/check_long.sh`, 6 minutes).
- **Computed**: the exact macro to 6.72·10^706 steps, validated against the direct simulator to 2·10^10 steps; no halt in
  10^10 steps (`tools/c/tmrun.c`), 2.72·10^19 (`msim.c`), 8.26·10^139 (`regaccel.py`).
- **Not proved**: the visit of the left end for any number of walls (an induction over the wall list with the
  zigzag's phase; the Lean visits are for at most one wall), the induction over carry chains, and above all which
  shapes the run-outs can take.

## Notes for later

- The general visit in Lean: per-block lemmas of the zigzag (phase in, parity of the block, wall shape -> phase out)
  and an induction over the list.  With the induction over carry chains this makes the period map on the block list
  a theorem, as for the sister machine.
- A closed set of run-out shapes cannot be the proof: ordinary lists halt (`lean/HaltingList.lean`).  A proof would have to
  follow the block lengths modulo powers of 2.  In the real run all old walls have even r and the lengths of old blocks are
  divisible by high powers of 2; whether that keeps the odd block harmless is not known.
- Find the right end of the list near visit 2^69,304 from the visit number alone (its lifetimes look like a base-4 pattern), and run
  `irregular.py` on it: that decides the next dangerous moment.
- Prove the lifetime rules in Lean, and that a shortened list behaves like the full one at an irregular run-out.

## Deep exact run

No halt in the first 2.72x10^19 steps: the macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` with blocks of 6 cells ran
from blank tape to step 27,236,709,152,426,296,878. It is exact, and at this block size it agrees with the
direct simulator after 2,000,001,031 steps (`python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/deep.py run 240`, then `verify`).

## Pages

- [`pages/holdouts/1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF/explainer.html`](../../pages/holdouts/1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF/explainer.html)
- [`pages/holdouts/1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF/proof-status.html`](../../pages/holdouts/1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---`](../1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/README.md): rename A→B, B→C, C→D, D→F, E→A, F→E; it is this table started in state E
- [`1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF`](../1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF/README.md): rename A→D, B→E, C→A, D→B, E→C, F→F; it is this table started in state C

<!-- end of related machines -->

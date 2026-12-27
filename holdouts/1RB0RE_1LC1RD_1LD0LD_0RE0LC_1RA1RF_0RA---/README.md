# 1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---

bbchallenge id 100684. A marker 0 drifts through a long alternating sea one cell per sweep while a base-3 counter at the right end counts the sweeps; when the marker reaches the far end a reset sweep starts the next round, one cell wider.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RE |
| B | 1LC | 1RD |
| C | 1LD | 0LD |
| D | 0RE | 0LC |
| E | 1RA | 1RF |
| F | 0RA | --- |

## What it does

Stop the run when the head reaches a new cell on the right. With `a = 10`, `c = 1110`:

    83,145,834  0 a^2 0 a^918 c a^16 c a^8 c a^4 c a E>0
    83,433,665  0 a^83 0 a^837 c a^16 c a^8 c a^4 c a 1^3 D>0
    84,139,705  0 a^326 0 a^594 c a^16 c a^8 c a^4 c a c 1^3 D>0
    84,874,121  D>0 a^940 0^3 a^8 0 a 0 a^4 ...                    (reset sweep)
    84,880,069  0 a^2 0 a^937 c a^10 0 a^3 c a c^2 1^3 D>0

The left part is an alternating sea `0 a^x 0 a^y` (x + y fixed within a round) with one marker 0 after x copies of
`10`. The head shuttles between the marker and the right end; each round trip moves the marker one cell and
updates a counter in the right tail; the tape grows on the right only
when the counter gains a digit. Between right growths the marker moves by powers of 3 (81 x77, 243 x76, 27 x36, 9, 729
in the first 10^8 steps): the tail counts sweeps in base 3. When the marker reaches the end of the sea a long sweep
resets it and the sea grows by one cell, so the width grows like t^(1/3).

The near-duplicate `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---` behaves the same way.

## Halting

F1 halts; F is entered only from E1 (`1RF`), so a halt needs E on a 1 with a 1 to its right. In the first 10^8 steps F
was entered 75,569 times, always on a 0, 75,111 times at least 7 cells from both ends (`c/sstat.c`). Open.

## Status

Open. Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by the kernel, in 10,000,000 by `native_decide`; `../1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/lean/ListBlank.lean`, `ListLong.lean`: no halt in 10^9 steps by the kernel, in 10^21 by `native_decide`. C: no halt in 10^9 steps (`tools/c/triage.c`) and in 10^15 steps (`c/mrun.c`, exact macro simulation). The structure described here is observed, not proved.

## First look

Growth class **power/power** (left: power, exponent 0.309; right: power,
exponent 0.343). After 1,000,000,000 steps: 4,543 cells visited (258 left of the
start, 3,472 right), 2,266 ones.

- left, step 971,573,686: `D>0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `
- left, step 991,556,168: `D>0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `
- right, step 980,145,629: `0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- right, step 997,475,423: `0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `




## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 2.88x10^9 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 4 checkpoints, the last at 1.00x10^9 steps. No trip-level jump was used in this run, only the shift rules over repeated words (exact by induction, but the program is not verified).

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA--- 400
```

## Two passes and the counter digits (24 December 2026)

This machine is the table of `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---` started in state B (rename A→B, B→C, C→D, D→E, E→A, F→F to get that table),
so the two share every rule: the left pass on pairs, the carry with nine words (the halt is a carry that starts on
`11`), and the base-3 digits `00 01`, `00 11`, `00 10` on the pair grid. See the section of the same date in
[`../1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/README.md`](../1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/README.md); `python3 holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/py/passes.py digits --start B` reads this
machine's run (94% of its 153,532 marker turns in 3·10^8 steps are digit lists).

The two runs are different: no reset tape in common in 4·10^10 steps each.

This run comes closer to a halt than its twin, in one measured sense. Of its 209 reset tapes `0 A> (10)^n ...` in the
first 3·10^8 steps, three would halt if n were smaller and odd: n in 19..53 at step 42,652,842 (the run has n = 750),
n in 51..85 at step 233,112,059 (n = 1,391) and n in 13..23 at step 278,470,436 (n = 1,488). None of the twin's 206
reset tapes has such a window up to n = 600. So the halt is excluded by how long the rounds are, not by the shape of
the tape, and a proof needs the round map and a bound on the narrow-digit clusters it creates
(`passes.py windows --start B`).

## Counter rules, the siblings' merge, and the one inequality (24 December 2026, second pass)

Details and commands are in the README of `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---` (same table, this machine is
`--start B` of its `py/passes.py`).

- No halt in 10^16 steps (`passes.py --start B long`).
- The runs of `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---` and of the mirror image of
  `1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB` become one run near 1.3·10^13 steps. This machine's run shares no
  reset tape with them up to 10^15 steps (24,841 tapes), so it is still a separate question.
- The counter rules hold here too: all 143,610 ticks and all 652 run-outs of a low digit in the first 3·10^8 steps
  (`passes.py --start B counter`).
- Only a leftmost sea that is too short for its tail halts. All 4 halting cases at the moments where a digit of
  value 1 runs out belong to this machine, and all need a sea under 85 pairs where the run has about 750 and 1,390.
  At reset tapes the largest halting length is at most 0.62·3^j pairs and such tapes appear only once the sea is
  longer than 3.1·3^j; the closest case seen anywhere is this machine's tape at step 22,501,734,428,515: it halts
  for a sea of up to 12,158 pairs and has 68,465 (ratio 0.178).
- A proof needs that margin for every round, and the round map behind it. Neither is proved.

## The tick rule in Lean (24 December 2026, third pass)

The counter tick of this table is now a kernel-checked theorem for any number of digits passed and any sea widths
(`tick_zero`, `tick_one` in [`../1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/lean/TickRule.lean`](../1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/lean/TickRule.lean), stated in that machine's
state names). On tapes of this family that do halt, the halting word `11` shows in the tail 2 to 164 marker turns
before the halt, when the tail is cut into the words a carry will use, and it stays there until the halt; in this
machine's run it was never seen (3.8·10^11 steps). See the seventh pass in [that README](../1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/README.md). This machine stays open.

## Skipped cells and zero lists (27 December 2026)

Same table, so the results in the section of this date of [`../1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/README.md`](../1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/README.md) hold here too: a halt
needs two skipped cells with nothing but digits `0a` between them in every case tried, and none of 182,000 random tapes whose digits are all 0
halts. This run is on such a tape at step 192 (sea 6, tail `0a 0a 0c`). Its digits of value 1 in place j sit behind a sea
of at least 2·3^j pairs in 900,000 resets, with one exception (`0b` in place 9 at n = 29,904, ratio 1.52). This machine stays open.

## One inequality that almost carries itself (27 December 2026)

Same table, so the second section of this date in [`../1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/README.md`](../1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/README.md) holds here too. On a clean reset tape let V be the
number the base-3 counter shows and S the main sea plus the gaps between digits, weighted by place value. None of 9.7 million random
tapes with V at most S (in every place) halts, and 263 of the 113 million clean tapes after them leave that set, at most three resets
after the start. If "V at most S never halts" is true for all lengths, this machine never halts. It is not proved.

## Pages

- [`pages/holdouts/1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---/explainer.html`](../../pages/holdouts/1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---/explainer.html)
- [`pages/holdouts/1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---/proof-status.html`](../../pages/holdouts/1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---/proof-status.html)




## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---/lean/check.sh
gcc -O2 -o mrun holdouts/1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---/c/mrun.c && ./mrun 1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA--- 2 1000000000000000
gcc -O2 -I tools/c -o sstat holdouts/1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---/c/sstat.c && ./sstat 1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA--- 100000000
```

## Later

- Decode the tail exactly: which words are the base-3 digits, and the rule for a carry.
- From that, the marker's start position after each reset, and whether E can ever meet `1 1` (the F1 halt).
- The twin `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---` probably has the same proof.
- BECv1 and IndBEC (5 December 2026): BECv1 fails at its binary carry rules (`HL2`, `HL4`, `HE0`) for this table, and no
  binary counter of that shape exists here. The time limit was its start goal simulating forever. The counter is ternary
  and matches the four digit rules of IndBEC's `side_3ary_Pos_inc_rule`, but it wraps from `T d2^k` to `T d0^(k+1)`, so the
  rule's top-end clauses fail. See [`tools/busycoq_templates/bec/`](../../tools/busycoq_templates/bec/README.md).

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---`](../1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/README.md): rename A→B, B→C, C→D, D→E, E→A, F→F; it is this table started in state E
- [`1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB`](../1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/README.md): rename A→E, B→F, C→A, D→B, E→C, F→D and exchange left and right; it is this table started in state C, in a mirror

<!-- end of related machines -->

# 1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---

bbchallenge id 139315. One of the six-state holdouts whose halting from blank tape is open (group G07, family: **two-representation block list (1^n blocks <-> (10)^k blocks) with an inner bouncer**).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RE |
| B | 1LC | 0LD |
| C | 1RA | 0LD |
| D | 1LA | 1LB |
| E | 0RC | 1RF |
| F | 1RC | --- |

## What it does

The tape is a list of blocks that the machine keeps in two spellings and flips between:

- **solid**, seen when the head reaches the right end: `1^n1 0 1^n2 0 1^n3 0 ...` (blocks of 1s, each followed by
  one 0), e.g. at step 7,302,364: `1^3061 0 1^125 0 1^1013 0 1^1173 0 1^337 0 1^645 0 1^865 0 1^385 0 1^73 0`;
- **sparse**, seen when the head reaches the left end soon after: `0 (10)^k1 1 (10)^k2 1 ...`, at step 7,310,065:
  `0 (10)^1531 1 (10)^63 1 (10)^507 1 (10)^587 1 (10)^169 1 (10)^323 1 (10)^433 1 (10)^193 1 (10)^37 1 10 1`.

The leftward pass rewrites each block `1^n 0` as `(10)^k 1` with k = floor(n/2) + 1 (so 1^3061 becomes (10)^1531;
checked at all 12 such pairs of records in the first 3·10^7 steps, for every block but the one next to the right
end, which is still being written). Between two flips the head bounces many
times at the left end; each bounce is one sweep of the counter list below, and it changes the list by one carry. The left end
grows like the square root of the steps; the right end grows very slowly (from cell 25 at 10^5 steps to cell 36 at 3·10^6).

## The rule (25 December 2026)

This machine runs the counter-list map of [`1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---`](../1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---/README.md), whose
table it has (in a mirror, other state names, another start). A sweep starts with the head in D on the leftmost cell, reading 0. The tape
to its right is then a list of counters `(10)^c` with single separator cells, the counter nearest the head being the last one. Per
sweep that counter gains 3 and the carry takes 1 from one counter further on: the parities of the counters are a binary counter. When the
carry meets an empty counter or the far end, the list is rebuilt. The full table is in the README of that machine.

**Proved in Lean** (kernel, `lean/Rebuild.lean`, `Trigger.lean` and `FourRuns.lean` in that folder):

* `solid_halts_iff`: this machine halts from blank tape **exactly when** the map, started from the list with the single counter 1
  (reached at step 3), reaches its halt: an odd counter, a separator 1, an empty counter, a separator 1.
* `solid_no_halt`: it never halts if no visited list has an empty counter whose far neighbour is exactly 1 with a separator 1 behind it.

**Checked** (`py/via_twin.py`): all 1,193 sweeps of the first 3·10^6 steps follow the rule. The accelerated rule ran **10^1240 sweeps
without a halt** (16 minutes). Over the first 10^368 sweeps there were 3,199 rebuilds at an empty counter; the neighbour was never below 103, and
the separator behind it was 0 every time, where a halt needs 1.

## Status

Open, but now a question about one explicit map. A halt looks very unlikely: it needs a counter of exactly 1 in the right place, and
the counters met there grow. Lean here: the halting configurations and 10^7 steps (`lean/Blank.lean`), two shift rules
(`lean/Shifts.lean`).

## One family with three other holdouts (27 December 2026)

After 5 visits of the map proved for this table the run reaches the list `1 1 12 0 2`; the three other holdouts with the
same table reach the same list with another first counter (1, 7, 31 or 33). So the four questions are one question about
one number F (Lean, `solid_family` in `Family.lean` of
[1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---](../1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---/README.md#one-family-for-the-four-holdouts-27-december-2026)).
For every even F from 6 on, and for F = 5, the list halts within 234 visits (Lean); for the other odd F up to 99 no halt was
found in 2<sup>24</sup> visits. A halt comes from two small counters side by side right after a rebuild. The
chance of one still to come is estimated there at about 10<sup>-4</sup>.

**No halt in the first 10^2500 steps** (Lean, `native_decide`; `solid_long` in `holdouts/1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---/lean/LongSolid.lean`, about 16 minutes). It is a
run of the common map in which all visits between two rebuilds are one operation; the closed form behind it is proved in `Jump.lean` there
and described in that machine's README.

## Next steps

Show that at every rebuild at an empty counter the neighbour has a separator 0 behind it (then `solid_no_halt` applies). A separator
1 there is cleared as soon as the carry passes that neighbour, which happens at least once in every few sweeps that touch the
emptying counter. So the bad case needs that counter to be tiny already when a rebuild sets the separators to 1. That is still a
coincidence of sizes, so it may be as hard as the question for the other three machines.

## First look

Growth class **fixed/sqrt** (left: sqrt, exponent 0.477; right: fixed,
exponent 0.064). After 1,000,000,000 steps: 81,707 cells visited (60,742 left of the
start, 52 right), 42,934 ones.

- left, step 970,757,095: `D>0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- left, step 986,533,309: `D>0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `

## Deep exact run

No halt in the first 1.10x10^19 steps: the macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` with blocks of 8 cells ran
from blank tape to step 11,079,638,882,484,453,439. It is exact, and at this block size it agrees with the
direct simulator after 2,000,009,926 steps (`python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/deep.py run 240`, then `verify`).

## Pages

- [`pages/holdouts/1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---/explainer.html`](../../pages/holdouts/1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---/explainer.html)
- [`pages/holdouts/1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---/proof-status.html`](../../pages/holdouts/1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---/lean/check.sh
holdouts/1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---/lean/check.sh        # the map, solid_halts_iff, solid_no_halt
python3 holdouts/1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---/py/via_twin.py check 3e6
python3 holdouts/1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---/py/via_twin.py far 1240 1200
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---`](../1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---/README.md): rename A→B, B→C, C→D, D→A, E→E, F→F and exchange left and right; it is this table started in state D, in a mirror
- [`1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---`](../1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---/README.md): rename A→B, B→C, C→A, D→D, E→E, F→F; it is this table started in state C
- [`1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---`](../1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---/README.md): rename A→C, B→A, C→B, D→E, E→D, F→F and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->

# 1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB

bbchallenge id 87181. One of the six-state holdouts (group G02). Its macro rule is known since 25 December 2026: the rule table of its mirror twin, see "The rule table" below. **No halt in the first 10^30 steps from blank tape**, proved in Lean (27 December 2026): `twin_runs_long` in `../1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/lean/LongTwin.lean`, by the program described in that folder's README, section "No halt in 10^30 steps, in Lean".

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RF |
| B | 1LC | 0RD |
| C | 1LA | 0LD |
| D | 1LE | 0RA |
| E | 0LB | --- |
| F | 0LB | 1RB |

## What it does (observed)

Almost all of the tape is left of the start and is made of the word x = `10111110`. At step 2,266,312,097 the
left part reads (from the far left) `1^2 0 1^3 0 x 1^13 0 x^218 1^5 0 x^206 (10)^2 x^205 (10)^2 x^209 ...`:
112 segments x^k, lengths falling from ~218 to 1 toward the start, separated mostly by `1010` or `(10)^4` and a
few longer markers (`1 0 1^9 0`, `1 0 1^13 0`). Right of the start is a small slowly growing structure (35 cells
after 7.8·10^8 steps; the triage fit calls it logarithmic).

One sweep (Lean, `lean/Rules.lean`):

* `left_end`:  `0^inf A> 0 1 x^(n+1) R  ->  0^inf 1 0 0 1 y^n 0 0 0 F> 1 1 0 R`  (26n + 7 steps), y = `10011001`;
* `right_pass`: `L 0 0 0 F> 1 1 0 x^n R  ->  L y^n 0 0 0 F> 1 1 0 R`  (26n steps);
* `left_pass`:  `L y^n B> 0 R  ->  L B> 0 (01111101)^n R`  (20n steps).

At the left end, `A> 0 1 x^k` (after `[A1] 1^2 0 1^3 0 x^(k-1)`) recurs one sweep later with k + 1: the leading
segment gains one word per sweep (about 148,000 steps a sweep at width 50,000).

## Halting

Only E1 halts. `bbtools.ctl` with K = 3, 4, 5 allows a halt (E reading 1 before `110`, `1101`, `11010`).
n-gram CPS (widths 3..7) fails. C simulator: no halt in 10^9 steps. `bbtools.cycles` (K = 2) makes little
progress (the separators break the regular regimes it accelerates). Open.

## Notes for later

* Done, see "The rule table": how the separators change when a sweep passes.
* Done on 27 December 2026: the rules are proved for every list, in `holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/lean/Table.lean` (the same table in a mirror;
  the added rule is `ret_flip_inner` there). Still open: that markers never pile up.

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 1.10x10^10 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 1.00x10^10 steps. No trip-level jump was used in this run, only the shift rules over repeated words (exact by induction, but the program is not verified).

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB 400
```

## Monotone-list screen (5 December 2026)

The order-based idea of lead 44 does not apply as stated: the separators move like carried digits, so the segment lengths go up and down. A learned closed language with run counters
(`tools/monolist/ectl.cpp`, five settings) reaches a halt in its abstraction. Details:
[`../recent-proofs/followup/monotone-list.md`](../recent-proofs/followup/monotone-list.md).

## The rule table (25 December 2026)

This machine is the table of [`1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC`](../1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/README.md) in a mirror, started in that table's
state E. The rule table found for that machine (its section "The rule table written by hand") also describes this run. So the
separators that "look like digits being carried", which the sections above leave open, are its defects.

**The tape.** Read it in the mirror, when the head (state A here) steps onto a fresh cell at the growing end. It is a list of
blocks of 1s with single 0s between them, and ends `0 1 1`. Write a block of 4a+1 ones as the number `a`, a block of 4S+2 ones as
the marker `<S>`, any other block of n ones as `[n]`. The background is `0 1 0 1 ...` (the word x = `10111110`). One bounce looks for the
place nearest the growing end that breaks the background, changes a few numbers there, and appends `0 1`. The rules (merge, shift, push, marker step, end
step, turn, flip, left bounce) are in the twin's README. The run starts at step 7 with the list `0 0`.

**One rule was missing.** A block of 4k ones *inside* the wall, on a value place, when everything right of it is regular:

    0 [4k] 0 V   ->   <0>, then 2k zeros, then V flipped

It is used at bounces 14,604 and 85,875 of this run. `py/table_test.py` compares the table with the machine on 4,000 random walls with such a block,
40 bounces each: no difference, no halt (in one bounce of ten no rule applied and the machine itself was run).

**Checked, not proved.**

- `c/runs.cpp`, mode 1, compares the list with the machine on the whole tape at every one of the first 30,000 bounces (about
  3.3·10^9 steps): equal wherever the table has a rule. Ten bounces have none, all among the first 267 (short walls near the start); they are run on the machine.
- On its own the table ran **2,147,483,648 bounces without a halt**, and every bounce after 267 had a rule. That is about 1.7·10^19 steps, estimated from the
  bounce count n (steps are 3.3 n² to 3.74 n² in the first 1.6·10^10 steps, slowly rising). The earlier exact run reached 7.58·10^15 steps.

**Two markers from early on (observed).** The twin has one marker until bounce 1.4 billion. This run has exactly two irregular blocks at every
visit of the marker from bounce 1,991 to 892 million (50,101 visits), always at least 123 places apart, and the first one is near the left end of the
list: at its flips (bounces 1,991, 665,026, 4,214,083, 27,636,974, 194,942,101) it stands at place 5, 7, 9, 9, 11, the second at 131, 2,549, 6,347,
16,431, 43,751. So there are three levels: a short front, a middle part, and the long part at the growing end. The levels are not independent: when the
plain stretch of the middle part runs out, the front is changed too (bounces 1,731 to 1,991 and 12,803 to 14,604).

**Crowded random lists do not halt either (tested).** `py/marker_test.py`: 24,000 random lists with 1 to 4 markers close together,
3,000 bounces each, gave no halt. The number of irregular blocks can grow, but rarely and by little: lists with one marker reached 2 in 1,793 of
6,000 cases, 3 in 719 and 4 in 46; lists with four reached 5 in 7 of 6,000. So "the number of markers never grows" is false for general lists, and a
proof needs a bound or a spacing law instead.

**What is left.** The walls known to halt have several markers close together (see the twin's README). A proof has to show that markers never pile up, for this
start and for the twin's. Since 28 December 2026 the distance is known from tests on the twin's table: a halt needs four irregular
blocks among six neighbours, and cut walls with a marker near the left end never had four closer than 11 blocks from first to last (`c/four.cpp` in the twin's folder,
section "A halt needs four irregular blocks among six neighbours"). This run is the better place to study two markers, since it has them from bounce 1,991.

```sh
cd holdouts/1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB
g++ -O2 -o /tmp/runs c/runs.cpp
/tmp/runs 30000 - "" 1              # every bounce compared with the machine, 25 s
/tmp/runs 2147483648                # the table alone, about 7 minutes
python3 py/table_test.py /tmp/runs  # the added rule on random walls, 6 s
python3 py/marker_test.py /tmp/runs # do markers pile up? 2 minutes
```

## Pages

- [`pages/holdouts/1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB/explainer.html`](../../pages/holdouts/1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB/explainer.html)
- [`pages/holdouts/1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB/proof-status.html`](../../pages/holdouts/1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC`](../1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/README.md): rename A→E, B→C, C→D, D→A, E→B, F→F and exchange left and right; it is this table started in state D, in a mirror

<!-- end of related machines -->

## Counters-a pass (4 December 2026)

DeepMind's `HasStackReduction` file for this machine (cryptids PR 58, `StackReduction/M_1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LBHHH_0LB1RB.lean`) proves that the run stays in a family of configurations written as two stacks of block lengths, with modes BR0, E00, B10, the mirror image of the modes of 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC (same table started in state E, mirrored); it proves closure only (each configuration of the family reaches another one or the halt), and its rules move one block at a time, so as a simulator it is the machine itself at block level. The exact run below uses the block macro simulator `c/msim_ca.c` of `holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` (a copy of `holdouts/1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/c/msim.c` with a settable run capacity and a quiet output), validated against `tools/c/tmrun.c` by `py/check_msim_ca.py check 1e10` (same state, head and tape after about 10^10 steps).

- **No halt in 7,580,183,381,755,240 steps** (7.58·10^15; trusted): `python3 holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/py/check_msim_ca.py deep 1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB 1e22 33554432`, stopped by a 24-minute limit (about 11,000 runs).
- **How close the run comes to the halt (heuristic).** DeepMind's file transports `Inv419`, the mirror image of the
  sibling's `Inv189`. Mirrored, the door is B reading 0 with `1 0 1` to its left (`1 0 1 <B 0` halts through C, D, E).
  In the first 2·10^9 steps (`c/near.c ... B 3 L`) B reads 0 with left context (nearest first) `100` 43,480,605 times,
  `110` 52 times, `000` 23,542, `010` 23,738, and `101` and `111` never: the same picture as for the sibling started in
  state A.

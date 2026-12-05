# 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC

bbchallenge id 36703, a six-state holdout of group G05 (growth class fixed/sqrt). **Open, and not yet analysed into
a macro machine.** Proved so far: no halt in the first 10^7 steps (Lean, `native_decide`); the C simulator finds no
halt in 10^9 steps.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LE |
| B | 0RC | --- |
| C | 1RD | 0LA |
| D | 1RE | 0RA |
| E | 1LC | 0LF |
| F | 0RC | 1LC |

The machine halts only on B reading 1, that is after `A>0 1`.

## What it does (observed)

The left end of the visited tape stops moving early. The right end grows like the square root of the step count.
`py/view.py` prints the tape each time the head, in state C, reads a 0 on the leftmost visited cell. It cuts the
tape right of the head into 4-cell words, using the offset that gives the most `0011` words.

- **Before about step 396,000** the tape is mostly 1s with scattered 0s. This is a different regime that has not
  been looked at in detail.
- **From step 396,499 on** the tape reads, left to right:
  - a few cells;
  - a run of `0110` and `0010` words next to the left end, which behave like a counter (their pattern changes
    between visits);
  - a background of `0011` words (`.`) with sparse `0001` defects (`o`), alone or doubled (`oo`), at gaps that
    grow roughly linearly along the tape.

  For example, at step 7,742,585:

      [0110]x18 [0010] [0110]x4 [0101] ......................oo......................o........oo....

- Between visits to the left end, the head bounces. It goes out to the right end, which moves right by a couple of
  cells per bounce, and back to turning points at the defects. The defects drift left from bounce to bounce.
  Visits to the left end are rare: steps 396,499, 396,541, 465,987, ..., 7,166,889, 7,742,585, 22,969,011,
  86,874,709. The last gaps between visits grow by a factor of about 4.

## Status and evidence

- **Lean** (`lean/Blank.lean`, generated):
  - the halting configurations (kernel);
  - no halt in the first 10,000 steps (kernel) and 10^7 steps (`native_decide`).
- **Computed (trusted)**: `tools/c/triage.c` finds no halt in 10^9 steps.
- **Heuristic**: the structure above, seen with `py/view.py` up to 1.5·10^8 steps.

The symbolic shift rules of `bbtools.symtm` do not cross the `0011` background in one move. The head zigzags
inside the words, so the crossing needs a hand-made rule over two or more words.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/lean/check.sh
python3 holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/py/view.py 1.5e8 2.3e7     # about a minute
```

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 1.77x10^10 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 1.00x10^10 steps. No trip-level jump was used in this run, only the shift rules over repeated words (exact by induction, but the program is not verified).

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC 400
```

## Monotone-list screen (5 December 2026)

The order-based idea of lead 44 does not apply as stated: the separators move like carried digits, so the segment lengths go up and down. A learned closed language with run counters
(`tools/monolist/ectl.cpp`, five settings) reaches a halt in its abstraction. Details:
[`../recent-proofs/followup/monotone-list.md`](../recent-proofs/followup/monotone-list.md).

## Pages

- [`pages/holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/explainer.html`](../../pages/holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/explainer.html)
- [`pages/holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/proof-status.html`](../../pages/holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/proof-status.html)

## For later

This needs several days, starting from scratch.

1. Find the exact bounce:
   - the head's run over the `0011` background in each direction (it zigzags, so try words of 8 or 12 cells);
   - what happens at an `o` and at an `oo`;
   - how the right end grows.
2. Describe the configuration at a turn of the head as a list of defect gaps, and find the map from one turn to
   the next. Check it against `py/view.py`.
3. Find what the `0110`/`0010` counter counts, and how a visit to the left end changes it.
4. Understand the early regime before step 396,000, or show that it can be skipped: prove one exact configuration
   at step 396,499 by a bounded run, and start the macro machine there.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB`](../1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB/README.md): rename A→D, B→E, C→B, D→C, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror

<!-- end of related machines -->

## Counters-a pass (4 December 2026)

DeepMind's `HasStackReduction` file for this machine (cryptids PR 58, `StackReduction/M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_1LC0LF_0RC1LC.lean`) proves that the run stays in a family of configurations written as two stacks of block lengths, with modes CL0, B00, C10: left blocks of 1s separated by one 0, right blocks of 1s separated by 1-3 zeros (`b % 3`), peel rule `cl0_peel_step` (a left block loses 4 ones and pushes `1 000` on the right); it proves closure only (each configuration of the family reaches another one or the halt), and its rules move one block at a time, so as a simulator it is the machine itself at block level. The exact run below uses the block macro simulator `c/msim_ca.c` of `holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` (a copy of `holdouts/1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/c/msim.c` with a settable run capacity and a quiet output), validated against `tools/c/tmrun.c` by `py/check_msim_ca.py check 1e10` (same state, head and tape after about 10^10 steps).

- **No halt in 6,922,728,149,771,687 steps** (6.92·10^15; trusted): `python3 holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/py/check_msim_ca.py deep 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC 1e22 33554432`, stopped by a 24-minute limit (about 11,000 runs).
- Left-end visits (C reading the leftmost cell) up to 2·10^9 steps: ..., 7,742,585; 22,969,011; 86,874,709; 1,594,567,115.
  Written in the words `P = 0011`, `Q = 0001`, the tape right of the left end is runs `P^a Q^b` whose lengths grow along the
  tape. No rule for the visit-to-visit map yet.
- **The only door to the halt, and how close the run comes (DeepMind's `Inv189` section + a count).** DeepMind's file
  proves (kernel, in cryptids) that the invariant `Inv189` (left stack nonempty in modes CL0 and B00; in C10 left stack
  nonempty or right stack starting `(0, 1)`) holds from blank tape and is kept by every step except one family: mode
  C10 with right stack `(0, b), p, ...`, `b % 3 = 0` (`mode_C10_zero_s0_cons_halts`), which halts. On the tape that is
  C reading 0 with `1 0 1` to its right (`C>0 1 0 1` halts in 4 steps through D, A, B). It also exhibits halting
  configurations inside `Inv189`, so `Inv189` alone is not a proof. Counting in the first 2·10^9 steps (`c/near.c` in
  `holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF`, heuristic): C reads 0 with right context `100` 43,480,048 times, `110` 33 times, `000`
  23,370 times, `010` 23,503 times, and `101` (the halt) and `111` never. Safety rests on the cell after `C>0 1 0`
  always being 0; a closed tape language proving that is the missing N2/N3 piece.

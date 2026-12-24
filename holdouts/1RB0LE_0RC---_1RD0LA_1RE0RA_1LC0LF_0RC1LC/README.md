# 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC

bbchallenge id 36703, a six-state holdout of group G05 (growth class fixed/sqrt). **Open.** From step 396,499 on
the run is a rewriting system on words over two 4-cell letters, with a second copy of the same texture at the left
wall (section "The word model"). The rule for one double bounce of the head is exact and tested; seven instances
are proved in Lean for all run lengths. What the wall does once it stops being a plain repeat is not yet described,
and a halt, if there is one, has to happen there. Bounded runs: no halt in the first 10^7 steps (Lean,
`native_decide`), 10^9 steps (C simulator) and 6.92·10^15 steps (block macro simulator).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LE |
| B | 0RC | --- |
| C | 1RD | 0LA |
| D | 1RE | 0RA |
| E | 1LC | 0LF |
| F | 0RC | 1LC |

The machine halts only on B reading 1, that is after `A>0 1`.

## The word model (24 December 2026)

The left end of the visited tape moves only at the rare visits described below, 2 cells at a time (steps
7,742,585, 22,969,011, 86,874,709, 1,594,567,115), and the tape always starts `1 0 1` there. Cut the tape into
4-cell words starting 3 cells right of that end, and write `x = 1111`, `y = 1010`, `z = 0101`, `m = 1011`. Each time the head, in state E, steps
onto the blank cell after a tape that ends in `x m` (an *E0 moment*), the tape reads

    1 0 1   V   u   m

where `u` is a word over {x, y} that ends in `x`, and `V` (the wall) is a word that ends in `z`. Between two E0
moments the head makes a double bounce: left to a turning point, right to the end (2 new cells), and the same
again. On the way the background `x y` is rewritten `x y` → `1100 1100` → `1011 1110` → `0011 0011` → `x y`; the
words `0011` and `0001` of the older description are the third of these textures.

**Rule D (one double bounce).** Take the rightmost maximal run `y^j` with j ≥ 2 in `u`. That is where the head
turns.

- j ≥ 3: `y^j` → `y^(j-3)`.
- j = 2: `y x^i y y x` → `x y^i` (i ≥ 1; the `y` in front and the `x` behind belong to the pattern).

Then `y x y x` is appended to `u`. `V` does not change. The rule needs nothing else of `u`: any groups `x^i y`
to the right of the turning point are swept over and come back unchanged, and nothing left of the pattern is
read. So inside `u` there are no collisions to list; the "separators that move like carried digits" of the
earlier passes are this one rule. Read on run lengths, with background `(x y)^n`, a defect `x y y` turns into
`x x y y`, `x x y y y`, `x x x y` in three double bounces (the runs beside it lose 2 and 3 copies), and a defect
`x y y y` turns into `x x y` in one (the run on its right loses 1).

**Rule T (the turn at the wall).** When `u` has no `y y` left, the head goes on to the wall and comes back with a
different right sweep, which turns every group `x^i y` into `x y^i`. With `V = V0 z` and `c` the first letter of
`u`: `c` moves into the wall (`V` becomes `V0 x z` for `c = x`, `V0 z z` for `c = y`), the rest of `u` is flipped
as said, its last `x y x` becomes `x x y x y x y x`, and rule D is applied once (`turn` in `py/wordmodel.py`).
This is the ordinary case, a wall that ends in `x z` or `x z z` after a plain `(x z)^k`. It covers 20 turns in the
first 10^7 steps, among them every turn before step 2.4·10^6.

**The wall is a second level, and it is not a counter.** The wall collects the first letters of `u`, one per
turn, with `y` renamed `z`. At first it is `(x z)^k`, which is what the `0110`/`0010` "counter" of the older
description shows in another phase. From step 2.4·10^6 on the wall has its own defects (`x x z`, `x x x z`,
`x z z`, `x z z z`, ...) that move from turn to turn in the way the defects of `u` move from double bounce to
double bounce, and on alternate turns its texture is in another phase (`0111 x^i 1101` in place of `z x^i z`).
The head reaches the left end of the tape only when a pass of that second level is complete: steps 7,742,585,
22,969,011, 86,874,709, 1,594,567,115. Each such visit moves the left end 2 cells. Left of it the tape is blank and no third level has been seen.

**Where a halt could happen.** Rule D never halts and applies whenever its pattern lies inside `u`. So the machine can halt only in an event at the wall: a turn, or a double bounce whose pattern
reaches into `V`. `py/wordmodel.py run 1e7` lists the first such events that rule T does not cover (9 up to
10^7 steps). The rules of the second level are the open part.

## Block sizes, and the rule of the wall (24 December 2026, later)

A better way to write the same tape. At an E0 moment it is blocks of 1s separated by single 0s, alternately a
lone 1 and a block of 4a+1 ones (a ≥ 0). Write the tape as the list of the values a. One block has 4S+2 ones:
the marker `<S>`, where the wall ends and the word begins. So the tape is `L <S> R`. In letters, `x^a y^j x^b`
is `a, 0^(j-1), b`: the background is `1 1 1 ...`, the defects are `0`, `0 0`, `2`, `3`.

Rule D on values, at a run of zeros `0^z`: for z ≥ 3 three zeros are removed; for z = 2, `a, 0, 0, b` → `a+b`;
for z = 1, `p, i, 0, i'` → `p+1, 0^(i-1), i'-1`. A double bounce applies it at the rightmost zeros of `R` and
appends `1, 1`. A turn (a double bounce when `R` has no zero) does this to the wall `L`:

- **Flip**, when `L` has no zero except perhaps its last value: every a ≥ 2 becomes `1, 0^(a-1)`; a last value 0
  becomes 1, otherwise a 0 is appended; the marker becomes `<1>` if it was `<0>`, else `<0>`. This is the visit
  to the left end of the tape.
- **Wall step**, when `L` has a zero before its last value: rule D at the rightmost such zeros, then the last
  value gains 2 and `2, 0` is appended; the marker becomes `<1>`.

So the wall runs the same rule D as the word, one step per turn, with `2, 2` appended in place of `1, 1`; its
background is `2 2 2 ...` where the word's is `1 1 1 ...`. `py/blockseq.py wall` compares both wall rules with the
machine on random walls (305 flips and 279 wall steps; the wall step for `<0>` with any `R`, for `<1>` and `<2>`
when `R` starts with at least six 1s), and in the run from blank tape four consecutive turns between steps
2.5·10^7 and 3.8·10^7, read by hand, follow the wall step.

Still open, and the only places left for a halt: what a turn does to `R` (it loses a few values at its left
end, and the count depends on the marker); a marker above 0 next to a defect of `R`; zeros of `R` that touch the
marker; and a rule-D pattern that touches the left end of the tape.

## Status and evidence

- **Lean** (`lean/Blank.lean`, generated):
  - the halting configurations (kernel);
  - no halt in the first 10,000 steps (kernel) and 10^7 steps (`native_decide`).
- **Computed (trusted)**: `tools/c/triage.c` finds no halt in 10^9 steps.
- **Lean** (`lean/Rules.lean`, generated by `py/gen_rules.py`): seven instances of rule D, each one double bounce
  for all run lengths and any tape left of the pattern: `bounce_yyy` (`x y^(j+3)`, 92b+274 steps), `bounce_yy`
  (`y x^(i+1) y y x`, 92b+8i+282 steps), and the same with a group `x x y`, `x x x y`, or both, in the part the
  head sweeps. The rule for a word with any number of groups is not proved in Lean (it needs an induction over
  the list of groups).
- **Tested (trusted computation)**: `py/wordmodel.py random` compares rule D with the machine's own double bounce,
  cell by cell, on 2,910 random words; `py/wordmodel.py run` checks every double bounce of the run from blank tape
  (493 follow rule D and 20 rule T up to 10^7 steps, 9 are events at the wall). A longer check with a C simulator,
  to 3·10^8 steps: 2,324 double bounces follow rule D, 20 rule T, 78 are events at the wall.

The older remark that the symbolic shift rules do not cross the `0011` background is out of date: with the tape
cut as above, `bbtools.symtm` crosses all four textures, 8 cells at a time.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/lean/check.sh
python3 holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/py/view.py 1.5e8 2.3e7     # about a minute
python3 holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/py/wordmodel.py random 3000   # rule D against the machine
python3 holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/py/wordmodel.py run 1e7       # the run, classified
python3 holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/py/gen_rules.py               # rewrites lean/Rules.lean
python3 holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/py/blockseq.py wall 600 3     # the wall rules against the machine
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

1. Finish the turn in block sizes (`py/blockseq.py`): what it does to `R`, the cases with a marker above 0 and
   a short plain front, and zeros of `R` that touch the marker. `py/blockseq.py show L S R` runs the machine on
   any such case. The wall rules for `L` are done.
2. The left end of the tape: a rule-D pattern of the wall that reaches it.
3. Rule D in Lean for any word: a lemma for each of the four sweeps over one group `x^i y`, and an induction over
   the list of groups.
4. With 1 and 2, decide whether an event at the wall can put `1 0 1` after `C>0`, the only way to halt.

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

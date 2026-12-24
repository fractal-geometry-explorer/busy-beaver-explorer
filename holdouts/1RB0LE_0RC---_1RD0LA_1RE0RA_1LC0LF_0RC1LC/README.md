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

## A language for the left side, and a partial closure (24 December 2026, night)

Three observations, and one tool (`c/leftlang.cpp`) that checks them. None of this is a proof yet.

1. **At a right-end moment the tape has no two 0s in a row.** A right-end moment is state E stepping onto a new
   blank cell at the right end. This held at all 13,952 such moments of the first 3·10^9 steps, and it is much
   more robust than the block-size form: a tape made of any blocks of 1s with single 0s between them, ending
   `0 1 1` with E on the blank after it, never halted in any test (all 17,711 such tapes of up to 20 cells, and
   about 140,000 random longer ones), and its later right-end moments have the same shape (9,000 checked).
   Of 1.5 million fully random tapes 129 halt, and they share `0 0` before a `0 1 1 0` pattern.
2. **Left of the head the tape always has a simple block form.** At every one of the steps 10^6 to 3·10^9 of the
   real run (`leftlang run 3000000000`, 46 s, no exception): blocks of 1s separated by single 0s; the first block
   a lone 1 (`11` or `111` while the head is next to it); every completed block of length 1 mod 4, except one of
   length 2 mod 4 (the marker); and at most one irregular block (0 or 3 mod 4, or a second 2 mod 4), which is the
   last completed block with at most 3 cells after it. The two-0 patterns of the sweeps (`1100`, `0011`, `1000`)
   only ever stand to the right of the head.
3. **With that language on the left and the right side kept exact, no halting configuration is reachable**
   (`leftlang close 20463386`: 230 automaton states, 6,533 transitions, 0 halting). The closure replaces the left
   side by its automaton state, keeps the right side as an exact pushdown stack, and lets a left move pop any
   cell the automaton allows (post* saturation). It is not closed: 5 pushes leave the language, of three kinds,
   and all three need the left end of the tape to be closer than it is in the real run:
   - the first block grows to `1111` and is closed;
   - the first block is `11`, followed by `0 1 0`;
   - a block `1111` after a lone first block, followed by `0 1 0`.

These three are real behaviour of short tapes, not artefacts: `leftlang small 3000 300000 1` runs 3,000 small
block-size tapes (wall of up to 6 values) and finds exactly these three ways out, 2,222 times, and no halt. On
short tapes the left end has other modes (first block `1111` or `11` for long stretches, two markers at once),
which the real run has not visited since step 10^6. The closure cannot tell that the left end is far away,
because how far the head travels into the wall depends on the wall having a zero somewhere, which the automaton
does not know when it pops. Whether the real run can come back to those modes is the open question: the plain
front `1^k` of the wall was 4, 5, 7 and 6 values long after the four left-end visits seen so far, and nothing
yet shows that it stays long.

What was needed to get rid of the halting configurations, each found from the shortest abstract path to a halt
(a path is spurious where a pop returns a different automaton state than the push before it):
the kind of the irregular block; block lengths exact up to 4 (a lone 1 is not a block of 5); the lengths of the
last two completed blocks; the first block being a lone 1. Plain n-gram closures do not work here, with or
without position mod 4, run length mod 4 or an exact end zone (about 300 settings, two-sided and one-sided).

**A second language for the short-tape modes did not close either (24 December 2026, late).** On short tapes the
left side has 0 to 4 markers, a first block of 1, 2, 4, 5 or 6 cells, and blocks of 3 mod 4 that stay for a
while, so the only language common to all modes is observation 1 (no two 0s in a row). With that language, and
the lengths of the last 1 to 5 completed blocks remembered, the closure never leaves the language, but halting
configurations are reachable at every depth tried (52, 1,104, 7,600, 28 and 288 of them for 1 to 5 blocks; with
a count of blocks from the left end as well, 25,512). Every shortest path to one is spurious in the same way:
the head writes a few blocks, turns, and on the way back the automaton has forgotten the blocks that lay just
beyond its window, so it pops a tape that was never there. The content that was there before the current sweep
may be anything without two 0s, safely; the content written during the sweep must be remembered exactly, and no
bounded window does that. The mirror image (left side exact, right side as an n-gram language) fails for the
same reason on the right: the sweep texture `1100 1100 ...` has unbounded length (55 to 1,118 halting
configurations for 10- to 20-grams). A count of the head's crossings per cell does not help, since one sweep
cycle crosses a cell up to 52 times and the number grows with the irregular blocks.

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
g++ -O2 -o leftlang holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/c/leftlang.cpp
./leftlang run 3000000000        # the left-side language on the real run, 46 s
./leftlang close 20463386        # closure with exact right side: 0 halting, 5 escapes
./leftlang small 3000 300000 1   # the same three escapes on small tapes, no halt
./leftlang nozz 20 200000        # all short tapes with no two 0s in a row: none halts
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
5. The closure route (`c/leftlang.cpp`): either widen the left language to the left-end modes of short tapes
   (first block `1111` or `11`, two markers) without bringing halting configurations back, or prove that the
   wall keeps a plain front so that those modes are never entered. A closed set would then be a certificate
   that Lean can check.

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

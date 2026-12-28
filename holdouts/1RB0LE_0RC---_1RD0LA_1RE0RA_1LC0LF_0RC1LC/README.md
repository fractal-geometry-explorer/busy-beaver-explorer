# 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC

bbchallenge id 36703, a six-state holdout of group G05 (growth class fixed/sqrt). **Open.** From step 396,499 on
the run is a rewriting system on words over two 4-cell letters, with a second copy of the same texture at the left
wall (section "The word model"). The rule for one double bounce of the head is exact and tested; seven instances
are proved in Lean for all run lengths, and so is the rule table for one bounce. A halt, if there is one, has to happen at a
wall that the table does not cover. Bounded run: **no halt in the first 10^30 steps** (Lean, `native_decide`).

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
   `0 1 1` with E on the blank after it, did not halt in these tests (all 17,711 such tapes of up to 20 cells, and
   about 140,000 random longer ones; rare walls that do halt were found later, see "Walls that halt" below), and
   its later right-end moments have the same shape (9,000 checked).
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

## All blocks as 4a+1, and a simulator that learns its rules (24 December 2026, late)

**The block-size form above covers only part of the run.** Of the 13,952 right-end moments recorded up to
3·10^9 steps (those where the tape length is 3 mod 4), 8,533 are not of the form `L <S> R`: two long blocks stand
next to each other with no lone 1 between them (`... 1 5 5 1 5 ...`), in `R` for a few bounces after every
turn and in the wall for up to a hundred bounces. A uniform description takes every block as 4a+1 and writes
the tape as the list of the a: the background is `0 1 0 1 ...`, a value at least 2 in the place of a 1 is inert
until the next turn, and the active defects are the places where the alternation breaks (`0 0 0`, `0 0`, `1 1`).
In these terms one bounce rewrites a small window at the rightmost active defect and appends `0 1 0 1`; the four
commonest windows are rule D (`a 0 b 0 0 0 c` → `a+1, 0^(2b-2), 0, c-1`, and `a 0 0 0 0 0 c` → `a+c`), about
200 further window shapes occur with other neighbours (inert values, the marker), and about 1 bounce in 120 is
not local (a turn, or two defects far apart changing together).

**`py/bsim.py`** turns this into a simulator without a hand-written rule table. It keeps the tape as block
lengths. At a bounce it takes the window at the rightmost block that breaks the pattern and runs the machine
itself (`c/bounce.c`) on that window with five different regular tails; if the head stays inside the window and
the five results agree, the window becomes a rule, with its step count as a linear function of the tail.
Anything else is run on the machine, on as much of the tape as the head needs. A rule is therefore exact on the
cells it reads; the unproved part is that it does not depend on the tail beyond the five tails tried.

- `bsim.py check 3e9` compares every bounce with the machine run on the whole tape: 28,384 bounces to step
  3,000,199,684, tapes and step counts all equal (42 s). 26,591 bounces went by a learned rule (607 windows).
- A 25-minute run, started at the right-end moment of step 26, reached step 76,386,083,299,427 (7.6·10^13)
  in 4,469,993 bounces without a halt; every
  20,000th rule application was compared with the machine on the whole tape (222 comparisons, all equal). The
  tape is then 2,237,334 blocks. This is fewer steps than the block macro run below (6.92·10^15), but it reads
  the tape at every right-end moment: **at all 4.47 million of them the tape has no two 0s in a row and ends
  `0 1 1`** (the simulator stops otherwise).
- **The left end of the tape was reached 53 times**, the last five at steps 2.30·10^7, 8.68·10^7, 1.59·10^9,
  4.06·10^10 and 2.28·10^12; the tape grew to the left by 2 cells in 45 of the visits (by 1 cell six
  times, by 4 cells twice). The plain
  front `1 5 1 5 ...` at the left end does not stay long: it was 10 pairs at step 5·10^6, 4 at 1.6·10^7, 7 at
  10^9, and 3 pairs just before the visits at 4.06·10^10 and 2.28·10^12 (4 after them). Nothing protects it, so
  a proof cannot assume that the left end is far away.

**What happens when the front is gone.** Six real tapes (from the record, 2·10^7 to 2·10^9 steps) with their
front cut down to 0, 1, 2 and 3 pairs, 3·10^8 steps each: no halt, every later right-end moment keeps the
4a+1 form beyond its first four blocks, and the first three blocks of the tape take only about 35 shapes, the
run from blank tape included (`1 5 1`, `1 1 1`, `1 4 1`, `4 1 1`, `4 5 1`, `5 1 1`, `9 1 1`, a first block of 8
or more cells that is 0 mod 4, and those with the third block still being written). So the left end has a small behaviour of its
own on real tapes, far tamer than on the random small tapes of the section above.

**A closure with that left end is still not closed.** Left automaton: the first three blocks remembered exactly
and required to be one of the 35 shapes, the main block language after them, right side exact. It reaches 510
halting configurations, and more when blocks are counted further from the left end (2,568 with 8, 9,072 with
12). The shortest path to one swaps the left end for a longer tape in the middle of a visit of the left end:
the automaton forgets how far the left end is as soon as the head has moved a few blocks away, and the three
shapes and what follows them are not independent.

**On arbitrary tapes the bounce is not local at all.** On a tape of arbitrary blocks (no two 0s) one bounce can
sweep the whole tape several times and rewrites it towards the 4a+1 form (for 20,000 random tapes of up to 11
blocks the head returned up to 80 cells into cells it had already rewritten). In the real run this return is at
most 19 cells, twice more (87 and 639 cells). So "no two 0s in a row" holds at right-end
moments, but the proof has to go through the 4a+1 form, not through arbitrary tapes.

**Which set is closed, and why a finite-memory closure does not reach it (24 December 2026, last).**
*Corrected later the same day: S below is not free of halts. It contains rare walls that halt ("Walls that
halt" below), so no closure of S itself can succeed, and the class to prove has to limit the markers.* Random
tapes of 4a+1 blocks with defects anywhere, any left end and one marker (3,000 tapes, 3·10^6 steps each), and
the same with 0 to 14 irregular blocks (6,000 tapes, 2·10^6 steps each): no halt, and no two 0s in a row at any
of 7 million right-end moments. But the 4a+1 form is not kept: from no irregular block at all, up to 5 blocks
of length 2, 0 or 3 mod 4 appear, and a tape that starts with k of them reaches about k+1. So the only set that
was closed in every test is S: the tapes with no two 0s in a row that end `0 1 1`, with E on the blank after
them. A closure for S itself was built (it starts from every tape of S at once; cells not touched in the current
bounce may be anything in S, cells written in it follow a learned language with the lengths of the last blocks;
right side exact; a branch stops when it is back in S). It does not close: 104 halting configurations with one
remembered block, 2,208 with two, 1,300 with block lengths exact up to 20, and more, not fewer, when each
written cell also carries the state that wrote it (3,312) or a depth counter (8,832).

The reason is visible in a single bounce on a tape of S with several irregular blocks: every irregular block
acts as the right end of a smaller tape. When the part right of it has no defect left, the head turns that
part over and then makes a bounce of the smaller tape, which may in turn do the same one level further left,
down to the left end of the tape. A tape of ten blocks can be swept to its left end three times in one bounce.
The cells written on the way back are read again by the next sweep, to any depth, and what they must contain
depends on what is still on the right. A left side with finite memory forgets them, pops something else, and
the abstraction halts. In the real run there are two levels (the word, the wall) and the left end as a third,
which is why the block language of the section above worked everywhere except at the left end. A proof
therefore needs an induction over these levels (a bounce of `L <S>` as a tape of its own, with the marker in
the role of the final `11`), not a finite-state closure. That is the next thing to try; the rules for the
second level are the wall step above, and the third level is the left end, where `py/bsim.py` shows the cases.

**The interface between levels (24 December 2026, last).** Two tests of the induction over levels.

1. *A bounce of the whole tape is not a bounce of the smaller tape.* For tapes `P m U` (`P` a wall with defects,
   `m` a marker of 2, 6 or 10 cells, `U` without defects) the turn rewrites `P` at a defect, and so does one bounce
   of the tape `P` alone, but in 11 of 18 cases at a different defect: the wall skips its last value, and it
   appends other blocks. So "it holds for the smaller tape" cannot be used as it stands.
2. *The head enters the part left of a marker in very few ways.* Cut the tape at the 0 right of the marker (or of
   any irregular block, also a second, deeper marker; 2,700 random tapes). Every long stay of the head left of
   the cut begins in state C or E, with one of seven textures on the first eight cells right of the cut
   (`10011001` and `00111001` in most cases), and ends with the head leaving in state A, C, D or E and
   those cells unchanged. What the stay does to the left part was the same whenever the left part, the state
   and the first six cells agreed (414 cases, no exception). A bounce makes at most two such stays.

So the statement to prove is a call lemma: *for every left part in the class, entered in state C or E, the head
comes back out in one of four states, the left part is again in the class, and no halt.* The whole bounce is
the case where the "texture" is the blank tape. Proving it needs the class of left parts and, inside the proof,
the same lemma for the next marker to the left; at the left end of the tape it is a direct case analysis. Not
done.

**The call lemma holds in every test, and is not proved.** At 53 real turns (tapes from the record) the stays
left of the marker are: entry F leaving in C or A, entry A leaving in B, entry E leaving in A or C, entry C
leaving in E or D; the stays that go deeper than 40 cells all enter in C or E. Directly: 4,000 random walls
(plain front of 0 to 4 pairs, then background, defects `1 1`, `5 5`, `1 1 1 1` and inert blocks, then a marker of
2, 6 or 10 cells), with the head put on the last cell of the marker in state C: the head always came back
across the cut, in state E (2,147), C (878), D (866) or A (109), never a halt, never two 0s in a row; in state E
it comes straight back in state B. But the walls are not kept in their form: afterwards one or two blocks
inside are irregular, and the last block is 1, 2 or 3 mod 4. A machine check of the lemma for the block
language of the sections above (every wall of the language, entered in C or E, followed until the head leaves)
reaches 655 halting configurations and leaves the language 10,202 times, for the same reason as the closures
before: the class that is really closed is not that block language, and inside the larger class the left side
needs exact memory. What is missing is the list of forms a wall can take between two calls, with the rule for
each; `py/bsim.py` gives the cases, and the proof would be an induction on the wall with those rules.

One more closure idea was tried and failed: two closures at once, one exact on the right side and one exact on
the left side, since a real halting configuration would have to be in both. With one or two remembered blocks
on the left and 10 or 14 cells on the right, every pair of halting states is still in both (55 and 1,288).

## The rule table is proved in Lean (27 December 2026)

`lean/Table.lean` proves the rows of the rule table of `py/rules.py` for walls of any length and values of any size, with an
arbitrary tape left of the place where the head turns round. Kernel only, axioms `propext` and `Quot.sound`. Three findings
made it short:

* **There are only two sweeps.** One bounce goes left once, turns round, and comes back. When the head has read a value c+1 it
  stands on the last cell of the wall T left of it, and the tape right of it is `001001 (1000)^c 1001 R` (`inF`). What it does next does not
  depend on R at all.
* **On the way back there are three forms**: `outD` (ordinary bounce), `outB` (after a flip) and `outM` (just behind a
  marker `<0>`). They do not depend on R either.
* So `Ret T c o` ("after reading c+1 right of T, the head comes back as o, for every R") is a small calculus.
  Turning points: `ret_merge`, `ret_shift`, `ret_marker`, `ret_flip`, `ret_flip_block`, `ret_flip_block4`, `ret_flip_inner`
  (the added rule of the twin machine). Steps to the right of them: `ret_value`, `ret_push`, `ret_at_marker` with `markD_…` or
  `markB_…`, `ret_bare`, `ret_flip_value`, `ret_flip_bare`, `ret_first_bare`. Right end: `bounce`, `flip_bounce`, `end_step_row`,
  `bounce_turn`. `merge_row`, `shift_row`, `marker_row`, `flip_row` and `left_bounce_row` are rows for whole walls.

This also explains the left bounce: a marker with a value v before it is read as v+1 (`in_marker`), so the left part makes an
ordinary bounce of its own, and on the way out it gains one more. Several markers are the same step repeated, so nothing new is needed for them.

The pieces of the sweeps are 45 generated theorems (`py/table_rules.py` writes `lean/Pieces.lean`).
`py/check_table.py` reads the theorems as a program and compares it with the machine: of the first 28,384 bounces of the real run (3·10^9 steps) all but 12 go by a proved rule and equal the machine; the 12 are among the first 267.
On 200,000 random walls with up to three irregular blocks a proved rule applies to 135,724 and gives the machine's result every time.

**Not covered.** A wall that begins with a value (`[5] 0 ..`, where the left end has no single 1); a flip that comes to a
marker `<S>` with S at least 1 and no separator before it, except behind the wall `0 1`; a push that is followed by a flip;
blocks of 4k+3; and what a bounce does to a block `[4k]` in most places. A bounce by a proved rule never halts, so a halt can only happen at a wall that none of them covers.
The proof does not say that the real run always stays on covered walls. That is the open part.

## No halt in 10^30 steps, in Lean (27 December 2026, later)

`lean/LongBound.lean` proves that this machine does not halt in its first 10^30 steps from blank tape, and `lean/LongTwin.lean` the
same for the mirror twin 1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB (this table with left and right exchanged, started from
state E). Before, the longest proved run was 10^12 steps for both, and the longest exact run 7·10^15.
The program is proved correct by the kernel; its evaluation is `native_decide` with compiled code (`lean/check_long.sh`, about
20 minutes and 2 GB for each machine).

* **The program** (`lean/TableRun.lean`) runs the proved rule table on a wall kept in runs of equal values, with a lower bound
  for the number of steps. Where the table has no proved rule it stops. It never did after the start (step 291,058 here, step
  246,875 for the twin), so every wall up to 10^30 steps is covered by the proved rows of the table.
* **A pass over the long regular stretch is one move.** Most of the wall is runs of the value 1, with a value 2 or 3 behind each run by
  turns. One group of 8 bounces passes two runs, and a whole pass makes every run three shorter and exchanges the 2s and 3s
  (`group`, `groups`, `pass_reach` in `lean/TableRunProof.lean` and `lean/Pass.lean`, for any number of runs of any length from 5 on). The
  runs stand in a queue that notes "three shorter" once for all of them (`lean/RunQueue.lean`). So one pass costs the same however long
  the wall is, and the number of steps grows like the fourth power of the number of passes.
* **The start** is evaluated step by step on lists of cells (`lean/Long.lean`).

This moves the question no further than the bound: for a proof one would have to show that the walls stay covered for ever.

## The rule table written by hand (24 December 2026, afternoon)

`py/bsim.py` learns its windows from the machine. **`py/rules.py`** is the same bounce with every rule
written out. The wall at a right-end moment is the list of its blocks of 1s, and each block is one token:
block 4a+1 is the value `a` (a lone 1 is the value 0), block 4S+2 is the marker `<S>`, and any other block of
length n is `[n]`. Count places from the
right end: the last token is on a value place, the one before it on a separator place, and so on. A wall is
**regular** when every value place holds a value of at least 1 and every separator place holds 0. The
rightmost token that breaks this is the active one (starred below), and the bounce is decided there.

| rule | wall | becomes | appended |
|---|---|---|---|
| merge | `a 0* 0 c` | `a+c` | `0 1` |
| shift | `a 0 b* c` | `a+1`, then 2b-1 zeros, then `c-1` | `0 1` |
| push | `x b* c` with x at least 1 | `x 0 1`, then 2b-1 zeros, then `c-1`; the head goes on to the next break on the left | (by that break) |
| marker step | `x <S>* c` | `<x>`, then 2S zeros, then `c-1` | `0 1` |
| end step | `W 0 0*` at the right end | `W 1` | nothing |
| turn | `W c 0 <0>*` at the right end | the bounce of `W c+1`, then `0 0` | (inside) |
| flip | `0 H <S>* 0 V`, with H and V regular | every value `v` with its separator becomes `1 0` and v-1 pairs `0 0`; the wall ends in `<0>` | nothing |
| left bounce | `H c 0 <S>* 0 V`, V regular, H with a break | see below | see below |

In merge and shift the left value `a` may be the marker (`<S> 0 0 c` gives `<S+c>`). In a flip the marker
itself becomes `0 0 <0> 0` and S-1 pairs `0 0`; a value 0 just before it cancels the pair `0 0`; and the
marker `<0>` takes the first value of V instead (its `1` becomes `<1>`).

**Left bounce.** When the marker is the active token and the left part has a break of its own, the left part
makes one bounce of its own. First the value before the marker grows by 2 and the marker moves on:

| at the marker | becomes | right part |
|---|---|---|
| `c 0 <S> 0 V`, S at least 2 | `c+2 0 0 0 <0> 0`, then S-2 pairs `0 0` | flipped, wall ends in `<0>` |
| `c 0 <1> 0 v V'` | `c+2 0 0 0 <1> 0`, then v-1 pairs `0 0` | V' flipped, wall ends in `<0>` |
| `c 0 <0> 0 1 0 v V'` | `c+2 0 0 0 <v>` | V' unchanged, `0 1` appended |
| `c 0 <0> 0 v V'`, v at least 2 | `c+2 0 0 <0>`, then `v-2` | V' unchanged, `0 1` appended |

Then merge, shift, push or marker step is applied at the rightmost break of `H c+2`, without its appended
pair. When there is no separator before the marker (`H x <S>*` with x at least 1), the left part bounces
twice: one local rule at the break of `H x`, then `0 0` is put before the marker and the left bounce above
follows with c = 0. When `H x` has no break it is flipped instead of the first of these two bounces.

**The left end.** The blank left of the tape acts as a block of length 0, and a block `[4k]` as a value that
grows by 4 cells per unit. So merge and shift need no new case: `0* 0 c` at the left end gives `[4c]`, and
`0 b* c` gives `[4]`, 2b-1 zeros, `c-1`. A wall `[4k] 0 V` with V regular is flipped with 2k+1 zeros in
front, and `[4] v V'` gives `0 0 0 <1> 0`, v-1 pairs `0 0`, and V' flipped. This last one is where the marker
of the real run comes from (bounce 317).

So the left part is a wall of the same kind, one level up: it makes one bounce per cycle of the right part,
its plain value is 2 where the right part has 1 (a value 0 before the marker grows to 2, which is its
appended pair), and the flip of the table is what happens when it has no break and the head reaches the left
end of the tape. On 4,000 random walls of this shape (S from 0 to 4, c from 0 to 3, one break of each
kind in the left part) the rule equals the machine every time.

**On the real run the table is complete.** `rules.py check 3e9` runs it next to the machine: of the first
28,384 bounces (to step 3,000,199,684) only 9 have no rule, the last of them bounce 13 (short walls of up to 16
blocks with `[3]` or `<0>` at the end), and every other bounce equals the machine. `c/table.cpp` is the same
table as a stand-alone simulator, which needs only the distance to the next break for each bounce. With every
bounce compared it gives the same result (17 s). On its own it ran to bounce 33,000,000 (about 4·10^15 steps, estimated
from the bounce count; the known run without a halt is longer), and no other wall without a rule came up. The
tape at bounces 2^16, 2^17, 2^18, 2^19 and 2^20 (4.19·10^12 steps) is the same as in `bsim.py`. After every
flip from bounce 400 to 4,469,993 the wall has exactly one irregular block besides the final `<0>`. 

**Walls that halt.** The table is not total on all walls, and it cannot be: some walls with no two 0s in a row
do halt. The first ones found are, as block lengths with the final 11 as the last 2,

    1 11 1 1 10 2 1 2 1 6 2                      halts after 635 steps
    1 10 6 10 1 6 2 1 2 1 10 1 2 6 11 2          halts after 905 steps

(checked with a separate plain simulator). In `c/haltwalls.c` 5 million random walls with irregular blocks of
2, 6 or 10 cells give 236 halts within one bounce: none among 2.6 million walls with at most 3 irregular
blocks, 3 with four, 51 with five. Another 5 million with irregular blocks of any length give one halt, with
five. The halting walls printed all contain `2 1 2 1` after a block of 6 or 10 and before another one, that is
`<S> <0> 0 <0> 0 .. <S'>` with S and S' at least 1: several markers next to each other. Following random walls
for 300,000 steps each (82,000 walls) gave one halt, from five irregular blocks, and none from the 61,000 that
start with at most two. The real run has one marker from bounce 317 to bounce 1,417,690,346 (see below). So a proof does not need the table
to be total. It needs an invariant that keeps the markers from piling up, and one marker (or few) is the
candidate.

**One marker stays one marker while the plain front lasts (tested, not proved).** Random walls with one
marker, values 0 to 3 around it, and a front of plain pairs `0 1` at the left, followed for up to 150 bounces on
the machine:

| plain pairs in front | walls | a second irregular block appears |
|---|---|---|
| 0 | 15,809 | 12,348 |
| 4 | 5,278 | 504 |
| 12 | 4,395 | 0 |

(The final `<0>` after a flip is not counted.) In the examples printed the second block appears at the left end. No bounce of
these 2.2 million halted, and wherever the table has a rule it was right. These walls do reach forms the table
lacks, mostly a marker or `[3]` as the last block. So the open part is the left end: the front of the real run
has been down to 1 pair, and a proof has to show that it is never used up, or that what follows is harmless (see the
next paragraphs).

**What uses up and refills the plain stretch.** The stretch is the number of values 1 at the left end (pairs
`0 1`). It changes only when the part left of the marker has no break any more: that part is then flipped, and
settles again by its own bounces. This happens rarely, and the bounce number grows by a factor of 2 to 8 from one flip to the next.
At these flips (`table 4600000 0 flips`):

| bounce | 1,421 | 2,470 | 4,835 | 20,680 | 103,649 | 774,070 | 4,524,033 | 30,526,758 |
|---|---|---|---|---|---|---|---|---|
| stretch | 8 | 4 | 6 | 5 | 3 | 3 | 2 | 1 |

The change from one flip to the next is a small rule (`py/front.py table`). The flip itself adds 1. Let v be the
first value of at least 2, k = v-1, and w1, w2, .. the values that stand right of that gap when everything
further right has settled:

| k mod 3 | change after the +1 |
|---|---|
| 0 | plus the number of 1s at the start of w1, w2, .. |
| 1 | minus 2 if w1 is at least 2; minus 3 if w1 = w2 = 1; minus w2+2 if w1 = 1 and w2 is at least 2 |
| 2 | minus 1 |

(The rows were read off for k up to 6 and the values listed in the script, with a long stretch.) So a gap with k divisible by 3
refills the stretch, and every other gap costs more than the flip gives back, except that k = 2 mod 3 breaks even.

`front.py predict` treats the left part as a wall of its own that appends a 2 at each bounce. This model gives the
next stretch right in 6 of 7 cases (it says 6 instead of 5 for the flip at 20,680). The last of them was a real
prediction: from the flip at 4,524,033 it gave a stretch of 1 and the values 1 3 1 2 1 1 1 1 1 1 1 2 1 4 1 1, and the
run then reached exactly these at bounce 30,526,758. From there it predicts a stretch of 0 at the next flip (values
2 1 1 1 3 1 .., near bounce 2·10^8 if the bounce number grows as before), and that the stretch is used up while the
left part settles after that flip.

**The stretch was expected to run out** (it did, see below). Over 600 places in the last three recorded walls the model gives an
average change per flip of -0.2 to -0.4, with a spread of 2.2 to 2.3 (`front.py drift`). A quantity that small, with no upward
drift, should be expected to reach 0 at some flip. This is a heuristic, not a proof. So "the stretch never runs out" is
probably the wrong thing to prove, and the proof has to cover what comes after.

**What comes after.** When the stretch is used up, the shift at the left end puts a block `[4]` there. Among 897
walls made like the real ones with a stretch of 1 to 3, followed for 1,200 bounces, 85 reached this. In 51 of them the
wall was back to one irregular block at the end, and in 34 it still had two. None had three, and none halted. All known
halting walls have at least four irregular blocks close together. 

In two walls followed step by step, the next flip of the left part decided what became of `[4]`. In one it had
grown to `[12]` by a merge, was flipped as an ordinary block, and one marker was left. In the other it was still
`[4]` with a value next to it, and became `0 0 0 <1>`: a new marker at the left end, with a wall of its own on its
left (a third level). In every wall of a 50-second sample the two irregular blocks stayed at least 28 blocks apart, about the whole
length of the left part when the second one appeared. So the statement to aim for is about spacing: a new marker is born at the left end, far from
the others, and four of them never come close together.

**The stretch did run out (24 December 2026, night).** `c/runs.cpp` is the same table with every plain stretch
`0 1 0 1 ..` stored as one item; it runs 4.47 million bounces in 0.3 s. It gives the same wall as `table.cpp` at
bounces 2^17 to 2^22, and ran to bounce 1,500,000,000 in under two minutes. That is about 8·10^18 steps, estimated
from the bounce count. After bounce 13 no wall without a rule came up, so there is no halt up to there if the table
is right on these walls.

| bounce | what happens |
|---|---|
| 211,017,137 | flip of the left part: stretch 0, as predicted; the values are 2 1 1 1 3 1 .. as predicted |
| 1,417,690,346 | the stretch is used up: `[4]` stands at the left end |
| 1,417,743,599 | next flip: `[4]` becomes `0 0 0 <1>`, a second marker. The first marker is then at place 117,965 |

Up to 1,500,000,000 there are these two markers.

**Several markers: the same rules, one level down.** When the left part of a flip has a marker of its own (or
`[4k]` at its left end) and no other break, it is flipped by the same rule first, and the head comes back to the outer marker:
the result is the flipped left part without its final `<0>`, then `0 0` (or `1 0` for a cancelled value 0), then the
flipped right part. In a left bounce the left part may itself make a left bounce. `rules.py` and `runs.cpp` have
this for any number of markers. `levels.py check` compares every bounce of random walls with 1 to 4 markers with
the machine: 4,200 walls, 6.3 million bounces, all equal except 1% where the table has no rule. (A first
version of `runs.cpp` was wrong on 8 of 400 walls, in three shapes near a marker; the table now
refuses them, and the real run up to 1.5·10^9 never meets them.)

**How the wall between two markers grows and shrinks.** Seen from the outer marker, everything on its left is one
wall, the inner marker included, and it behaves like the left part of a wall with one marker:

- *Between flips of both levels* the outer marker moves by a few places per cycle of the right part, both ways. In
  one wall it wandered between places 79 and 95 for 73 left bounces.
- *At a flip of both levels* every value v between the markers becomes 2v places. So the wall between them grows by
  about its mean value: walls that have settled consist mostly of 2s, and the outer marker's place grew by a factor
  of about 2 (mean 1.85 over 2,080 flips past place 60, at most 2.5).
- *The inner marker* hardly moves: `<S>` with S at least 1 stays, `<0>` goes 2 places out. So it takes places 3, 5, 7, 9 in
  turn. A left bounce of the inner level can bring it back to the left end, where it is absorbed or born again.

So the distance is roughly doubled at each such flip, while the births stay at the left end. There is one exception. When
all values between the markers are 1, a flip gives the same wall back and the two markers travel together, 6 to
30 places apart. Among test walls, 37 of 57 that start with only 1s between the markers had a pair at most 20 places
apart past place 12. Of 11,262 walls that start with other values, 4 did: all four are short (3 to 5 values, most
of them 1) and then went through one flip of both levels after another at a constant distance, which only a wall of 1s
does. So a short wall can settle into 1s, and a proof has to deal with that; for a long wall it looks very unlikely. All 28 walls of 1s that were followed for 300,000 bounces came apart or
lost a marker. In the real run the wall between the markers was 117,962 places long at the birth
and far from all 1s.

**No pile-up seen.** In 7,246 small walls that start with two markers (20,000 bounces each) there were never more
than three irregular blocks at once after bounce 200, and none halted. The known halting walls have at least four.
This is evidence, not a proof, and a wider search did find four at once (next paragraph).

**The number of irregular blocks is the wrong thing to bound (24 December 2026, later that night).** "A fourth
irregular block never comes near three others" is false. Small walls that start with one marker reached four
at once: for example `0 <2> 0 2 0 2 0 3 0 1 0 3 0 1` has, after 256 bounces, `[4]`, `<0>`, `<0>` and `<1>` at places 1, 3,
13 and 35 from the left. It did not halt in 3,000 bounces, and neither did any other wall of that search.

**What a halt needs is three irregular blocks packed together (older measure, see the correction below).** Let the *span* of a wall be the smallest distance, in
blocks, from an irregular block to the second next one. `c/tight.cpp` runs one bounce of the machine:

| span | random walls | halt | walls of 9 blocks, lengths 1 to 6 | halt |
|---|---|---|---|---|
| 2 | 4,231,808 | 163 | not run | |
| 3 | 2,502,684 | 116 | 1,449,984 | 18 |
| 4 | 1,527,389 | 0 | 397,312 | 0 |
| 5 or more | 3,878,496 | 0 | 368,640 | 0 |
| fewer than three irregular blocks | 7,749,972 | 0 | 83,456 | 0 |

(The last two columns are every wall of that size with span at least 3.) Nearly all halting walls contain one
pattern, an irregular block of at least 6 followed by `2 1 2 1`, in tokens `<S> <0> 0 <0> 0` with S at least 1 (or another irregular
block in place of `<S>`): all but 2 of 9,331 random halting walls contain `2 1 2 1`, 9,263 of them the whole pattern. A bounce can create the pattern,
but in these tests only from walls with span at most 5.

(Corrected on 28 December 2026: walls like the real one do not keep the span at 4 or more. The better measure is the
window, below.) So a wall with span at least 4 did not halt in its next bounce in any test, and **the invariant to aim for is "the span
stays at least 4"**. It holds by itself while the irregular blocks stand only on value places, that is on every second
block, because three of them then span at least 4. The cases to control are those where one stands on a separator place, as in `[4] <0>`.

**It is not a consequence of having one marker, or at least the margin is thin.** Walls made like the real one kept a span of at
least 21 (838 walls with one marker) or 10 (934 with two). But a hill climb over start walls with one marker, which tries to make the span
as small as possible later on (`tight squeeze`, 36,000 walls, 30 million bounces), reached 4 several times, always at the
left end, for example `[4] 0 <1> 0 <0> 0`. It never reached 3 and no wall halted. All these walls are short. In the
real run the third irregular block is about 118,000 blocks away when the second one is born, so a proof for the real run
can use that length, while a proof for all walls with one marker has to explain why 4 is the floor.

**A halt needs four irregular blocks among six neighbours, and the span rule above is not kept (28 December 2026).** Let the
*window* of a wall be the smallest distance, in blocks, from an irregular block to the third next one. `c/four.cpp` runs one bounce
of the machine on 120 million random walls of 7 to 24 blocks (`random 1` to `random 4`, 3·10^7 each):

| window | 3 | 4 | 5 | 6 or more | fewer than four irregular blocks |
|---|---|---|---|---|---|
| walls | 43,811,819 | 15,091,314 | 8,388,931 | 19,466,025 | 33,241,911 |
| halts | 3,989 | 1,501 | 910 | 0 | 0 |

The same holds for every wall of 7 and of 8 blocks of length 1, 2, 3, 4, 5, 6 or 10 (6.6 million walls, 39 halts). Of the 6,400
random halts, 6,191 contain one exact core, `<S> <0> 0 <0> 0` with S = 1 or 2 and then *at once* another irregular block. Lean proves for one such
crowd that it is enough: blocks of 9, 1, 1, 10, 2, 1, 2, 1, 6, 2 cells at the right end halt within one bounce with **any** tape on their left (`crowd_halts` in `lean/Crowd.lean`,
kernel, written by `py/crowd_rules.py`). So four irregular blocks can halt a wall whose rest is perfectly regular.

**How close does a wall like the real one come?** At bounce 4.4·10^11 the wall is `0 1 0 1 0 <0>`, a middle part of 2 million blocks, `<1>`, and a long
plain part. The left part (everything before the last marker) runs almost by itself: one bounce of its own per cycle of the right part, with
small disturbances where the two meet. In a model without those disturbances the middle part grows about threefold from one change
before the first marker to the next, so the real run shows only a few of these changes. `four run` keeps cutting the two long parts to 30 to 60 blocks and so sees very many:

| cut to (middle, right, left) | bounces | changes before the first marker | halts | smallest window | smallest span |
|---|---|---|---|---|---|
| 40, 40, 30 | 10^8 | 485,910 | 0 | 12 | 2 |
| 30, 30, 20 | 10^8 | 423,181 | 0 | 11 | 3 |
| 30, 40, 60 | 10^8 | 1,175,630 | 0 | 12 | 3 |
| 60, 30, 30 | 10^8 | 243,216 | 0 | 14 | 3 |

- **The span does drop to 3 and even 2** (26,692 bounces), so "the span stays at least 4" is not an invariant of such walls. The closest cases printed all
  have a `[4]` at place 1, the left end.
- **The window never got below 11**, and a halt needs 5. A variant whose middle part was copied from the recorded wall reached 10 in 5.2·10^8 more
  bounces. A hill climb over walls with one marker that tries to make the window small (`four squeeze`, 65,741 walls, 5.4·10^7 bounces) reached 14.
- 4,000 cut walls, about 600 changes each, gave no halt. If the cut walls stand for the real one, a halt within its next 600 or so changes has a
  chance below one in a thousand.

So **the invariant to aim for is now "the window stays at least 6"**, with a wide margin. All of this is tested, not proved, except `crowd_halts`.

**One cycle.** The run repeats one cycle (`rules.py show 345 376` prints one):

1. the wall is regular up to the marker, and the next bounce is a **flip** or a **left bounce**: the right
   part is flipped, and every value `v` of at least 2 leaves v-1 pairs `0 0` behind;
2. a **turn** and an **end step** at the right end;
3. only merges and shifts, each at the rightmost break, until the wall is regular again.

In the cycles read by hand (bounces 345 to 479) the values are 1 with single 2s and 3s that alternate. One
cycle turns every 2 into a 3 and every 3 into a 2, shortens every run of 1s between them by 3, and puts a
new 2 near the right end. When a run of 1s gets shorter than 3 the two values next to it collide, and that
is where larger values come from.

**What the rules are made of.** Two bounces were traced cell by cell (a merge and a flip). A bounce is two
sweeps: on the way in the head rewrites the wall in a fixed local way, with three small reversals per 8
cells, and on the way out it rewrites it back, with four. Merge and shift are a slip between the two sweeps
at the break. In the flip the outgoing sweep turned around at the marker and went in a second time, which
is what the left bounce rule describes.

## Status and evidence

- **Lean** (`lean/Blank.lean`, generated):
  - the halting configurations (kernel);
  - no halt in the first 10,000 steps (kernel) and 10^7 steps (`native_decide`).
- **Lean** (`lean/LongBound.lean`): no halt in the first 10^30 steps (`native_decide`, `lean/check_long.sh`).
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
g++ -O2 -o table holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/c/table.cpp
./table 4600000 0 flips > f.txt  # the left part at each of its flips, 40 s
python3 holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/py/front.py predict f.txt   # the plain stretch; also: table, drift f.txt
g++ -O2 -o runs holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/c/runs.cpp
./runs 1.5e9                     # the compressed table, under 2 minutes: the stretch runs out at bounce 1,417,690,346
python3 holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/py/levels.py ./runs check 1000   # random walls with several markers against the machine
python3 holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/py/levels.py ./runs wall 1200    # the wall between two markers
g++ -O2 -o tight holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/c/tight.cpp
./tight random 5 40               # which walls halt, by how close three irregular blocks stand
./tight all 6 9 0 2               # the same for every wall of 9 blocks (first half; 1 2 for the second), 40 s
./tight squeeze 5 50              # tries to bring three irregular blocks together, from walls with one marker
./table 28384 1                  # rule table as a simulator, every bounce compared with the machine, 20 s
gcc -O2 -o haltwalls holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/c/haltwalls.c
./haltwalls 5000000 1 2 16       # random walls that halt, by number of irregular blocks
python3 holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/py/bsim.py check 3e9   # block simulator, every bounce against the machine, 42 s
python3 holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/py/bsim.py run 1500    # 25 minutes: 7.6e13 steps
python3 holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/py/rules.py check 3e9  # hand-written rule table against the machine, 2 minutes
# what a halt needs, and how close cut walls come to it (random: 5 minutes, run: 8 minutes, squeeze: 280 s each)
(cd holdouts/1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/c && g++ -O3 -o /tmp/four four.cpp)
/tmp/four all 8; /tmp/four random 1 3e7; /tmp/four squeeze 1 280; /tmp/four run 1 1000 1e5 40 40 30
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
6. A proof in the 4a+1 form. `py/rules.py` and `c/table.cpp` have a rule for every bounce of the real run after
   the 13th. Next: (a) each rule in Lean, one induction each; (b) an invariant under which a rule always applies.
   The plain stretch at the left end ran out at bounce 1,417,690,346 and a second marker followed, so (b) has to
   allow several. The candidate is "four irregular blocks never stand within 6 consecutive blocks" (window at
   least 6, 28 December 2026), which excluded a halt in the next bounce in every test. The left end is the place to work on: markers
   are born and absorbed there. Two lemmas are needed: window at least 6 means no halt in one bounce, and the window
   of the real run stays at least 6.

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

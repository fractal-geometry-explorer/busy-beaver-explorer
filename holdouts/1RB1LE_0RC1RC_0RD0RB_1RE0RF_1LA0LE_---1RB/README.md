# 1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 2090. A BB(6) holdout whose halting from blank tape is open (group G07).
Family: **nested countdowns with erase sweeps (bouncer with growing epochs)**. Decision: **open**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LE |
| B | 0RC | 1RC |
| C | 0RD | 0RB |
| D | 1RE | 0RF |
| E | 1LA | 0LE |
| F | --- | 1RB |


## Decided upstream (17 December 2026): never halts

[busycoq pull request 158](https://github.com/ccz181078/busycoq/pull/158) (ddwalias; merged on 18 December 2026 and consolidated by the maintainer into BB6 8263e43 as `verify/FT7Pair.v`, theorem `TM22.nonhalt`; rebuilt here: Coq 8.20.1, 50 s, closed under the global context, coqchk OK) proves `nonhalt : ~ halts tm c0` in `verify/M_1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_HHH1RB.v` (2,517 lines; 2,641 lines at commit 5a8f4b5, which also proves `1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC`; recompiled: 29 s, closed, coqchk OK 115 s).
Compiled here on 17 December 2026 (Coq 8.20.1, BB6 1db1e73, 34 s, closed under the global context; coqchk OK, 133 s). It runs the machine symbolically on run-length-encoded tapes with five kernel-checked macro rules, models the tape as a block machine with a stack, and closes the argument with a semantic stack invariant and a potential function (found by Bellman-Ford) that rules out the halting branch; the file stores no certificate data.

## What it does

Look at the tape each time the head is in E on the blank cell right of the tape (`E> 0^inf`, a *visit*; the
wall cycle C, D, E writes `0 1` per round, 13,577 rounds in 3·10^8 steps).

**Countdown (proved).** The end of the tape reads `L 0 1^(2j) 0 0 1 1 0 (10)^a 0 0 (10)^b 1 E>`, and

    L 0 1^(2j)   0 0 1 1 0 (10)^(a+1) 0 0   (10)^b     1 E>
    L 0 1^(2j)   0 0 1 1 0 (10)^(a+1) 1 1 0 (10)^(b+1) 1 E>     next visit
    L 0 1^(2j+2) 0 0 1 1 0 (10)^a     0 0   (10)^(b+3) 1 E>     the visit after

so every two visits j + 1, a − 1, b + 3 (3 cells a visit), and the head never goes left of `1^(2j)`.

**Epochs.** When a runs out the countdown stops and a long sweep (up to 2.6·10^6 steps) rewrites the left part;
a new countdown then starts with a about three times larger:

| epoch starts at visit | 10 | 44 | 107 | 260 | 713 | 2070 |
|---|---|---|---|---|---|---|
| a at the start | 3 | 30 | 75 | 225 | 677 | 1783 |

Each epoch lasts about 2a visits. From visit 5639 (5.7·10^7 steps) several countdowns are stacked at the right end
(`... 1 1 0 0 1 (10)^43 0 0 (10)^1135 0 1 (10)^5351 1 E>`), so the epochs nest; at visit 7170 the end reads
`0 0 1 (10)^4586 0 0 (10)^2295 1 E>`.

**The end of a countdown (proved).** When a reaches 0 three more visits follow,

    L 0 1^(2j) 0 0 1 1 0 0 0 (10)^b     1 E>
    L 0 1^(2j) 0 0 1 1 0 1   (10)^(b+2) 1 E>
    L 0 1^(2j+2) 0 0 1 0 0   (10)^(b+3) 1 E>
    L 0 1^(2j+2) 0 0 1 1     (10)^(b+5) 1 E>

and then the **erase sweep**: E goes left through the whole right part, turning the run `(10)^B` into a solid run
of 1s and the run `1^(2J)` into 0s, and stands in A on the cell to the left:

    L 0 0 1^(2J) 0 0 1 1 (10)^B 1 E>      ->      L A> 0 1 0 0^(2J) 1 1 0 0 1^(2B+1)          2J + 2B + 15 steps

So a countdown ends by wiping its own counter: where the run of 1s stood there is a **gap of 2J zeros**, and the
`(10)` run is one solid block. What comes next depends on the tape to the left. With a countdown one level up
standing there (`0 1 1 0 0 1 (10)^c ...`), that one loses a copy of `10` and the head enters the gap in D
(`outer_step`). The head then fills the gap in many short sweeps that do not reach the right end (5,000 steps for
the 64-cell gap at the end of the epoch a = 30): it leaves new `(10)` runs with markers between them (8, 9 and 13
copies there) and turns the solid block back into `0 0 0 1 (10)^75`, the next countdown. This filling of the gap
(the *refill*) is decoded in the section "The refill" below: it is the same countdown, run by the units to the left
with the gap and then the solid block as fuel.

**Copies.** Write `[j,a]` for a countdown unit `0 1^(2j) 0 0 1 1 0 (10)^a` (`py/units.py`). At the start of the
epochs the tape reads, after a fixed head H of about 80 cells,

    visit 260    H  M [4,6]  M [1,42]  0001 (10)^225 1
    visit 713    H  M [4,6]  M [4,36]  m [4,2]  0001 (10)^5 [1,3] [8,8] 00 (10)^18 111001 (10)^140 00010001 (10)^677 1
    visit 2070   H  M [4,6]  M [4,36]  m [4,2]  m [4,2]  M [4,14]  m [4,2]  0001 (10)^5 [1,3] [8,8] 00 (10)^18 1^155 001
                    (10)^60 00 (10)^228 01 [1,337] [1,235] 0001 (10)^1783 1

with `M = [2,0] 00011010 [1,7] [1,1] [1,8]` and `m = [2,0] 00011010 [1,7] [1,1]`. So the left part of the tape is
a row of copies of one motif, each closed by a unit `[4,k]` with its own k (6, 36, 2, 2, 14, 2); at visit 260 the
second copy's last unit is still `[1,42]`. This is the "recursive copy structure" of the community note. How a
copy is made, and what sets k, is part of the filling of the gap (see "The refill": the motif is what the fixed
sub-run in the gap leaves behind).

**Where it can halt.** Only F reading 0. F is entered only from D reading 1 (`0RF`), D only from C reading 0
(`0RD`), C only from B: the machine halts exactly when **C reads a 0 and the two cells to its right are 1 0**
(for example B stepping onto the 1 of `1 0 1 0`: in a `(10)` run the head must always arrive in the other phase).
The closed tape language of windows of 6 closes but allows F0 in 970 abstract configurations (20 at the right
edge); windows of 8 do not close in the search limit. So the halt is not confined.

## The refill (decoded, December 2026)

**One round, three kinds of fuel.** The countdown is a single round that reads only the marker `0 0 1`, the middle
run, the right run and a few cells of *fuel* beyond:

    L 0 0 1 (10)^(a+1) 0 0 (10)^b  fuel   ->   L 1 1 0 0 1 (10)^a 0 0 (10)^(b+r)  fuel'        4a + 8b + 34 steps

| fuel | head at the fuel | r | used per round | Lean |
|---|---|---|---|---|
| the blank right end | `1 E> 0^inf` | 3 | 6 new cells | `blank_round`, `blank_jump` |
| a gap of 0s | `A> 1 1 0 0 0 0 0 0 ...` | 3 | six 0s | `gap_round`, `gap_jump` |
| a solid run of 1s | `E> 1 0 1 1 1 ...` | 1 | two 1s | `ones_round`, `ones_jump` |

In every case the fuel cells become the new `10`s of the right run, cell for cell. `lean/Refill.lean` proves k
rounds at once by induction on k, for every a, b and every tape L, R (the jumps; `gcost`, `ocost` give the steps,
`k(4a + 8b + 30) + 14k^2 - 10k` and `k(4a + 8b + 30) + 6k^2 - 2k`).

**What the refill is.** After the erase sweep the unit to the left (the *parent*) takes its step (`outer_step`) and
the head enters the gap. From then on there is nothing new: the tape right of the parent is a stack of countdown
units; only the last one (the *leaf*) uses fuel, first the gap (6 zeros a round), then, when the gap runs out, the
solid block (2 ones a round). A leaf whose middle run is used up dies the way the top one did (three exit visits and
an erase into a gap of zeros and a block of ones), and its parent takes a half step. A fresh unit `0 0 0 1 (10)^(a+1)`
standing at a block `1 0 1^(2m+3)` turns the block into a new unit `0 0 0 1 (10)^(m+1)` at once. So every unit counts
the deaths of its child, and fuel flows: zeros and ones become `10`s, dead units become zeros and ones again.

**The sub-run in the gap is the same every time.** The refills after visits 106, 259 and 712 are the same, cell for
cell at every right turn of the head, inside the first 60 cells of the gap, until the head reaches cell 60 (the end of
the shortest gap); those after visits 712 and 5638 agree in the first 450 cells until the head reaches cell 448
(`python3 py/epochmap.py replay`). The gap's length only decides where this one fixed run is cut off.

**The epoch map.** A top countdown starts at the blank end as `0 0 0 1 (10)^A 1 E>` with an empty right run and ends
after A rounds with right run 3A and a run of 2A + 2 ones; the erase makes that a gap of 2A + 2 zeros and a block of
6A + 1 ones. The next top countdown starts with

    A' = 3A + 2 - d

where d counts the rounds that the leaf of the gap's sub-run takes from the block when the gap ends during its
countdown (`py/msim.py epochs`, exact):

| visit | 4 | 11 | 20 | 45 | 108 | 261 | 714 | 2071 | 5640 | 16345 | 43174 | 123659 | 365112 | 1089469 | 3262538 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| A | 2 | 3 | 11 | 30 | 75 | 225 | 677 | 1783 | 5351 | 13413 | 40241 | 120725 | 362177 | 1086533 | 3259601 |
| d of the step to it | | 5 | 0 | 5 | 17 | 2 | 0 | 250 | 0 | 2642 | 0 | 0 | 0 | 0 | 0 |

(the last one at step 2.04·10^13). For the usual parent `0 1 1 0 0 1 (10)^c 0` (with c large) d is a function of A
alone, and it is regular (`python3 py/epochmap.py windows 2000`):

| A | d |
|---|---|
| 10, 13, ..., 25 | 6, 5, ..., 1 |
| 30, 33, ..., 78 | 17, 16, ..., 1 |
| 83, 86, ..., 221 | 47, ..., 1 |
| 226, 229, ..., 646 | 141, ..., 1 |
| 651, 654, ..., 1917 | 423, ..., 1 |
| 1922, 1925, ... | 1269, ... |
| every other A | 0 |

The window lengths 17, 47, 141, 423, 1269 are the countdowns of the fixed sub-run (three times longer each), and A
falls in a window when the gap ends inside one of them on a round boundary (one residue of A mod 3 per window); then
the leaf finishes its countdown in the block and d is the number of rounds it had left. At the values just after a
window, A = 6, 26, 79, 222, 647, 1918, the gap ends on the death of a sub-run leaf: the parent's structure is rebuilt,
a short top countdown (A = 2) comes first and the next one is longer than 3A + 2 (from A = 26: 2, then 105, then
317 = 3·105 + 2; from A = 79: 2, then 354). The run from blank meets the usual parent at A = 30, 75, 225, 1783, 13413
and the table above agrees with these windows; the deficits 250 (after 677) and 2642 (after 5351) come with other
parents (`1 1 1 0 0 1 (10)^140 0 0 0 1 0`, `0 0 (10)^1134 1`), each with its own fixed sub-run.

**The fuel changes, as proved rules.** Between two countdown jumps the run makes a short stretch: the end of a
gap, the start of a block, a death and the parent's step, a spawn. Cut the run at three *checkpoints*: the head in E
on blank tape right of the tape, in A on `1 1 0 0` (a gap ahead), in E on `1 0 1` (a block ahead). At every
checkpoint where no jump applies, `py/glue.py` generalises the stretch to the next checkpoint: it grows the window
of tape until the symbolic run touches nothing beyond it and makes every run length in it a variable with the least
lower bound the run needs. **180 rules** cover all 14,566 stretches of the run up to step 1.37·10^16 (the list
stopped growing: 175 rules by 10^9 steps, 179 by 10^11, 180 by 10^13, none new after). Each is proved in
`lean/Glue.lean` (generated, 180 theorems, for all values of their counts and every tape beyond the window); the
list with how often each rule was used is `py/glue_rules.txt`. Most are small: the most used, 333 times, is
`L 0 0 E> 1 0 1 R  ->  L 1 A> 1 1 0 0 R`. So up to 1.37·10^16 steps the run is a sequence of the three jumps and these
180 rules, and none of them halts.

**What is left for the halting question.** A proof that this goes on for ever: a set of configurations at the
checkpoints that contains the run's, is mapped into itself by the jumps and the 180 rules, and in which every
configuration is the start of a jump or a rule (then the machine never halts; a configuration with no rule would
be the only way to a halt). The tape at a checkpoint is a word of runs of `10`, `11`, `00` and short separators
(e.g. `0 (11)^4 0 0 1 (10)^n`, `0 1 1 1 1 0 0 1`, `0 0 0 1`), so the natural candidate is a language of such words
(k-grams of runs, run lengths capped), checked like a closed tape language with the rules as its steps.

**The closure search (December 2026): where a halt could come from.** `py/closure.py` is that search. An abstract
configuration is a window of 12 items around the head (literal cells and runs of `10`, `11`, `00`), with every run
length below 9 kept exact and every larger one kept only as "at least 9, this residue mod 3"; beyond the window the
tape is described by the 4-grams of items seen there. From each abstract configuration the machine is run
symbolically (`bbtools.symtm`, the larger lengths as variables) to the next checkpoint, splitting a length when the
run needs to know it. Seeded with the run's own windows to 10^9 steps, it explored 2.8 million abstract
configurations without closing (the set still grows), and every halt it found has the same shape: a countdown
arrives at a block that has shrunk to exactly `1 0 1`, with no proper gap after it, so that `E> 1 0 1 0` leads to
`F` on a 0 (five local patterns, e.g. `... 0 1 (10)^b E> 1 0 1 0 0 1 (11)^n ...`). The abstraction reaches it by
letting a leaf's countdown and the block it uses run down together and forgetting which is longer: a leaf can then
finish with the leftover block exactly `1 1`. In the real run that never happens: up to 10^13 steps every leaf that
finishes inside a block leaves more than 40 ones there, except two early ones (9 and 31 ones).

`py/closure2.py` keeps that missing relation: the large lengths of the 3 items on each side of the head carry their
order, with each gap either exact (below 9) or large. With it no halt is reachable in 2.4 million abstract
configurations (seeded the same way), but the set still does not close: it grows through new combinations of
literal separators and small exact lengths beyond the core, and tracking the order of more counts (5 a side) makes it
grow faster. So a finite closed set of this kind, if one exists, needs a coarser view of the tape far from the head.
A halt needs a countdown to meet a block cut down to `1 0 1`, and the plain abstraction gets there only by
losing the comparison between a leaf's counter and its block. Proving that comparison always holds (the leftover is
large) is the open step.

**The order bit (December 2026).** `py/closure_bit.py` adds to `py/closure.py` the one fact the halts above
violate, as an assumption: when a leaf on a block reaches counter 0 (`0 0 1 {0 0 | 1} (10)^b E> 1 0 1^n`), the
block still holds n >= 5 ones. Every checkpoint of the real run to 10^14 steps satisfies it (5,060 windows; the dying
leaves leave 5, 6, 8, 9, 16, 17 or a large number of ones). The script drops abstract configurations that break it
and raises the lower bound of a large block where a leaf dies. With it, seeded with the run's windows to 10^9 steps,
no halt is reachable in 1 million abstract configurations (the bit removed 225 and tightened 436). But the set does
not close, and the bit barely changes its growth: 1,152,198 configurations seen after 1 million processed against
1,152,205 without it, and still growing at 2.25 million (queue 312,447, 2,045 left and 686 right 4-grams). So the
spurious halts are not what keeps the plain abstraction open; the growth comes from the far tape (new 4-grams of
separators and small exact lengths), as with `closure2.py`. The bit is cheap to carry and is the right halting
invariant, but a certificate also needs a coarser view of the tape away from the head, and a proof of the bit itself
(a counting argument: the leaves' counters come from the gap, which holds about a third of what the block holds).

Making the view coarser does not help. Windows of 6, 8, 10 or 12 items, 3- or 4-grams, exact lengths capped at 4, 6
or 9, and seeding only from the run after 10^8 steps all give the same picture. The number of distinct neighbourhoods
of the head (three items on each side, large lengths as one symbol) grows in a straight line, past 4,000 after
400,000 abstract configurations. The real run has only 834 up to 10^10 steps (direct steps, no jumps). The surplus
comes from small exact lengths recombining into unit shapes the machine never builds.

**The active top of the stack.** The run touches only the top of its tape. In every epoch the head goes at most
30 to 110 tokens (runs and literal pieces) left of where the tape ended at the epoch's start, while the tape grows
by a factor of about 1.35 a epoch (19,902 tokens at A = 792083285, step 1.2·10^18). So what an epoch does
depends on a few countdown frames `0 (11)^j 0 0 1 (10)^a 0 0 (10)^b` at the top of the stack and the separators
between them. These are the frames it touches, with (j, a, b) and the separator after each:

| epoch A | frames touched, deepest first |
|---|---|
| 120725 | (2121, 3560, 6360) `010`, (758, 33480, 2271) `01011001` |
| 362177 | (7856, 9165, 23562) `1`, (6765, 95943, 20289) `111001` |
| 1086533 | (24782, 257347, 74343) `01011001` |
| 3259601 | (7864, 9161, 23589) `010`, (42641, 60147, 127920) `010`, (104834, 741547, 314496) `111001` |
| 29336417 | (1065450, 6434620, 3196344) `111001` |
| 264027761 | (11862, 270523, 35580) `1`, (812156, 308648, 2436465) `010`, (2782792, 5543116, 8348370) `1`, (11843340, 50668452, 35530014) `111001` |

(a written one less than the run of `10`s, as in `[j,a]`). Frames are copied whole and left behind: the frame
(7856, 9165, 23562) used in the epoch A = 362177 is still on the tape, unchanged, below the top at A = 264027761.
Sometimes an epoch reaches down into the old copies of the motif (at A = 40241 and 9778805 it goes down to the frame
(8, 8, 18)). So an exact epoch map is a map on short stacks of frames. The open part is the refill as a function
of the frames: which new frames it writes, from the gap and block sizes.

**How close the run comes to a halt.** A halt needs a countdown to meet a block cut down to `1 0 1`, and the
ones jump is where blocks are used. `py/margins.py` logs every gap jump and ones jump of the exact run of
`py/msim.py`. Up to 1.04·10^19 steps (34 s):

* 608 leaves finish their countdown inside a block. The fewest ones left is 9 (a block of 15, at step 327); the
  smallest share of the block left is 0.417 (477 of 1143, at step 9,063,087). After step 10^12 there are 546 such
  leaves, and every one leaves at least 47 ones and at least 0.717 of its block.
* A block runs out before its leaf is done only once, at step 7,328,461 (the epoch with deficit 250), with 7 ones
  left and 108 rounds still owed; the leaf then goes on into the tape beyond.
* A gap runs out before its leaf is done, and what follows depends only on the zeros left when the gap jump stops
  (it always keeps at least 6). With **6 left** (a round boundary) the leaf finishes the gap and goes on into the
  block, 2 ones a round: it *eats* the block (605 of 606 times; at the top level this is the deficit d). With
  **8 or 10 left** (384 and 202 times) the leaf does one or two more rounds and the block is never eaten: it is
  *spawned* as a new unit on top of the leaf, `L 0 (11)^j 0 0 1 (10)^(a+1) 0 0 (10)^b 0 0 1 1 0 0 1 (11)^n` becomes
  `... (10)^(b+3) 0 1 0 0 0 1 (10)^n` (e.g. at step 9,882,277, j = 76, a = 60, b = 225, n = 339). The leftover is
  never odd. So only a leaf that meets its block on a round boundary can come near the halting shape.

So the comparison the closure search loses (a leaf's counter against its block) holds with a wide margin in the
real run: the leaf uses well under 60% of the block, and after the early epochs under 30%. Since A = 40241 every
epoch has deficit 0, that is A' = 3A + 2 exactly (to A = 792083285, step 1.2·10^18, `python3 py/msim.py epochs
1e19`).

**Why the deficit has been 0 since A = 40241.** `py/topgap.py` follows the top gap (2A + 2 zeros) of every
refill, jump by jump, to A = 792083285 (step 1.2·10^18, 30 s). From A = 120725 on, the top gap is used by exactly
two leaves:

* first the leaf that the previous refill left owing rounds (e.g. 17,493,084 rounds owed after A = 29336417, then a
  leaf with a = 17,493,078 at the start of the gap of A = 88009253). It starts after o zeros that are not whole
  rounds (o = 4 or 6), needs 6a zeros (0.39 to 0.83 of the gap) and finishes inside the gap;
* then, after its death and a spawn (10 more zeros), a fresh leaf with a between 0.67A and 0.85A. It runs out of
  gap and still owes rounds; those rounds are the first leaf of the next refill.

Every round takes 6 zeros and 2A + 2 is a multiple of 6 (A = 2 mod 3, since A' = 3A + 2), so the zeros left when
the last gap jump stops are `6 + ((-o - 10) mod 6)`: 8 for o = 6 and 10 for o = 4. In the run o is always the
previous refill's zeros left minus 4, so the zeros left follow `z' = 6 + (-z mod 6)`: 8, 10, 8, 10, ... (10 at
A = 362177). The value 6, a round boundary, is never reached, so the block is spawned and not eaten and A' = 3A + 2.
(At A = 40241 the top gap held 8 leaves and did end on a round boundary; the deficit was still 0.)

So from A = 120725 on, the deficit stays 0 as long as the top gap keeps this two-leaf shape. That is a question of
sizes, not remainders: the first leaf must fit in the gap and the fresh leaf must not. A long run (longrun job
`1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB-topgap-far`, 27 epochs, A' = 1732286146481 at about step 6·10^24) shows:

| A | first leaf a | fresh leaf a | fresh a / A | zeros left |
|---|---|---|---|---|
| 792083285 | 140510993 | 480439533 | 0.607 | 8 |
| 2376249857 | 356922764 | 1264265780 | 0.532 | 10 |
| 7128749573 | 829105256 | 3202621303 | 0.449 | 8 |
| 21386248721 | 1655476701 | 7640610496 | 0.357 | 10 |
| 64158746165 | 2167337621 | 22433907802 | 0.34966 | 8 |
| 192476238497 | 3214996701 | 67301723404 | 0.34966 | 10 |
| 577428715493 | 6357973937 | 201905170206 | 0.34966 | 8 |

The fresh leaf's share fell from 0.85 to 0.357 and then settled: from A = 64158746165 on it is
`a' = 3a - 2` or `3a - 6` (two steps so far) while `A' = 3A + 2`, so a/A stays at 0.34966 and its 6a zeros are
1.049 times the whole gap. If that recursion holds, the fresh leaf can never fit. The first
leaf is always the previous refill's owed leaf (less o); its share falls (0.034A and 0.017A at the last two). So in the run the two-leaf shape, and with it A' = 3A + 2, holds to about step 6·10^24. What is left to
prove is that the fresh leaf keeps `a' = 3a - 2` (its share then stays above 1/3) and `o = z - 4`.

**The sub-run in a gap, and where it is cut.** When a leaf dies, the erase leaves a gap, and a fresh unit starts a
sub-run in it. In every gap of g >= 3000 zeros that starts one (44 gaps up to step 1.1·10^18,
`python3 py/subrun.py 1e18`), the leaves that use the gap itself are always the same: 1, 5, 16, 46, then
a' = 3a + 2 (a + 1 = 47·3^(k-4)). Each makes all its rounds (6 zeros a round), and 10 zeros go to each death and
spawn between two leaves. Leaf K, the first that cannot finish, is cut, and the zeros left are
`6 + ((g - 4(K - 1)) mod 6)`: 6 means it eats the block after the gap, 8 or 10 that the block is spawned. So the
sub-run cut at any length is known exactly, with K about log_3(g). (Each leaf's own death starts a smaller sub-run
in its own gap, to the left, which does not touch this one.)

This is also where the fresh leaf of the top gap comes from. After the first leaf of the top gap dies, its death gap
holds such a sub-run (after A = 792083285 its large leaves are 2775302, 8325908, 24977726, 74933180). How that
sub-run is cut, and whether it then eats or spawns, decides the fresh leaf (480439533 there). So the epoch map is
recursive in this cut rule: a *refill calculator* that applies the rule level by level, given A and the top frames,
should reproduce A' and the sizes of the next top gap without simulating. Built and checked against the run, it is
the level accelerator, and the induction behind it is the proof that A' = 3A + 2 goes on.

**A first refill calculator.** `py/refillcalc.py` predicts one epoch of the top gap from five numbers: o (4 or
6), the first leaf a1 and its right run b1 (the rounds the last fresh leaf still owes), and the last fresh leaf's
size f_prev. The first leaf makes all its rounds; its death gap has 2 f_prev - 4 zeros and holds the sub-run of the
cut rule; if that cut falls on a round boundary the cut leaf eats the block (d1 = its rounds owed), else d1 = 0; the
block is then spawned as the fresh leaf `f = 3 a1 + b1 + 2 - d1`, which cannot finish in what is left of the top
gap. That gives `A' = 3A + 2`, `o' = z - 4`, `a1' = f - kf - o'` and `b1' = 3 kf + z`, with kf the fresh leaf's
rounds and z its zeros left. On the run it predicts every number exactly in 9 of the 13 epochs from A = 362177 to
A = 192476238497, including all 7 from A = 792083285 on (to step 6·10^24, with the long run's data). In the other 4
(A = 362177, 3259601, 9778805, 264027761) a frame below a1 still has rounds to make after a1's death (its parent's
half step), uses the death gap first, and f comes out different; A', kf, z and o' are still right. A full
calculator has to carry those frames as well.

**The level model: an exact accelerator from A = 1783 on.** `py/levelmodel.py` fills gaps level by level. Each
level holds at most one pending leaf (o, a, b, s): it starts o zeros into the next gap of its level and owes a
rounds. Filling g zeros at a level: a pending leaf starts o zeros in; with none, a fresh unit starts 6 zeros in with a
leaf of size 1, and the pending leaves of all deeper levels are dropped (they belong to the old unit and the run
never visits them again: they are the frozen frames below the live chain). A leaf that has room makes its rounds and
dies; its death gap of 2s + 2 zeros is filled one level deeper, and the next leaf, 10 zeros on, has size
3f + b + 2 - d. A leaf without room is cut and stays as the pending leaf (z - 4, f - k - (z - 4), b + 3k + z, s),
with z = 6, 8 or 10 zeros left. With z = 6 it eats its parent's block (2B + 3 ones, B the parent's last right run),
finishes there and dies at once, and its rounds owed are the parent's d. The top gap of epoch A is 2A + 2 zeros;
if its fill ends with an eat (B = 3A), A' = 3A + 2 - d, else A' = 3A + 2.

Started at A = 1783 with every level empty, the model gives every gap jump of the run, in order, up to the start of
epoch 264,027,761 (step 1.34·10^17): 3,988 jumps, each the same (A, b, zeros ahead), and the same 11 epochs
(`python3 py/levelcheck.py`, 20 s, against `py/msim.py`). The block sizes 2B + 3 agree with the ones jumps
`py/msim.py` logs. With fresh fills memoized (a fresh fill depends only on g) it runs 200 epochs in about 15 minutes
(`python3 py/levelmodel.py 200`):

* No leaf of size 0 or less and no block runs out in 200 epochs (A ≈ 1.7·10^97).
* **A' = 3A + 2 does not hold forever.** The top leaf eats again at epoch 40 (A = 18,120,324,940,865,515,881,845,
  d = 11,579,185,788,830,850,374,559, d/A = 0.64), then at epochs 42, 97, 98, 99, 103, 104, 105, 107, 111, 150, 179
  and 194 (d/A up to 0.98). These epochs are far beyond any simulation, so this rests on the model, which is exact on
  every jump up to 1.34·10^17 steps.
* The largest share of a block an eat uses grows from 0.28 (epoch 10, what the run showed) to 0.37 (epoch 30) and
  0.80 at epoch 42 (8.94·10^22 rounds owed, a block of 1.12·10^23, level 2); it stays 0.80 to epoch 200. A block
  that runs out (share above 1) is where a halt could start; the model stops with an error if that happens.

**An exact accelerated simulator.** `py/msim.py` keeps runs of `10`, `11` and `00` (crossed by shift rules) and
jumps countdowns with the three Lean jumps. It agrees with the C simulator at every visit of the right end it stops at
up to 3·10^7 steps (25 visits, after 67 jumps; `TMRUN=./tmrun python3 py/msim.py check 3e7`) and has the same number
of 1s, 229,144, at step 25,902,095,093 (`python3 py/msim.py ones 1e10`, then `tmrun MACHINE 25902095093`). It runs to
2·10^15 steps in about 7 seconds and to 10^20 in about 3 minutes. A jump reads only the 60 tokens on each side of the
head, and a long repeat of `01` is kept as a run instead of being written out cell by cell. Before that change the
program ran out of memory near 10^16 steps.

## Status

* **Lean (kernel)**: `lean/Rules.lean`, generated by `py/rules.py`, for all counts and every tape L: `visit_p`,
  `visit_q` (the countdown), `exit1`, `exit2`, `exit3` (its last three visits), `erase` (the erase sweep),
  `outer_step` (the step of the countdown one level up, to the entry into the gap).
* **Lean**: `lean/Blank.lean`: the halting configurations; no halt in 10^4 steps (kernel), 10^7 (`native_decide`).
* **Trusted**: `py/blocksim.py` (runs of `10` crossed by shift rules) agrees with the C simulator at every visit up
  to 3·10^7 steps (`py/bscheck.py`); the epoch table comes from it. No halt in 10^9 steps (direct C simulation).
* **Lean (kernel)**: `lean/Refill.lean`: the round on the three kinds of fuel (`blank_round`, `gap_round`,
  `ones_round`, generated in `Rules.lean`) and k rounds at once (`blank_jump`, `gap_jump`, `ones_jump`), for all
  counts and every tape L, R.
* **Trusted**: `py/msim.py` (shift rules and the three jumps) agrees with the C simulator (see "The refill"); the
  epoch map A' = 3A + 2 - d and the table of d for the usual parent come from it (`py/epochmap.py`).
* **Lean (kernel)**: `lean/Glue.lean`, generated by `py/glue.py`: the 180 rules for the stretches between jumps
  (fuel changes, deaths, spawns), for all counts and every tape beyond their window.
* **Trusted**: every stretch of the run up to 1.37·10^16 steps is an instance of one of the 180 rules (`py/glue.py
  collect`, on the exact run of `py/msim.py`).
* **Open**: a set of checkpoint configurations closed under the jumps and the 180 rules (and so whether
  `C> 0 1 0` is ever reached).
* **Trusted**: no halt in 10^12 steps (`c/mrun.c` of the 1RB1LE_0LC1RE_---1LD_0RD1LA_0RF1RF_1RA0LB folder, a direct
  simulator on blocks of 16 cells; the tape then spans about 2.4 million cells).

## Next steps

* The copies: explain how a copy of the motif `M` is made and what sets the k of its closing unit `[4,k]`
  (6, 36, 2, 2, 14, 2 so far); `py/units.py` prints the tape in units at any visit.
* Closure: `py/closure.py` and `py/closure2.py` (see "The closure search") narrow a halt down to a countdown
  meeting a block cut down to `1 0 1`, and `py/closure_bit.py` shows that assuming the order bit removes those halts
  but does not make the set close; the open step is that a leaf finishing inside a block always leaves a large
  remainder (in the run it keeps at least 0.417 of the block, `py/margins.py`) (an invariant comparing the leaf's counter with the block), and a coarser view of the tape far from the
  head so that the abstract set closes. Coarser windows alone do not close it (see "The closure search").
* The level model (see "The level model"): prove its rules from the 180 glue rules and the jumps (each rule is a
  statement about one gap or one block), then follow it: what happens when a block runs out, and whether the largest
  share of a block eaten stays below 1.
* The epoch map on stacks of frames (see "The active top of the stack"): the refill as a function of the top few
  frames, which new frames it writes from the gap and block sizes. With it, a level accelerator in the style of
  [`1RB1LE_0LC1RE_---1LD_0RD1LA_0RF1RF_1RA0LB`](../1RB1LE_0LC1RE_---1LD_0RD1LA_0RF1RF_1RA0LB/README.md) could follow
  the run far beyond simulation.
* The same table of d for the other parents (`epochmap.py next_A` takes the parent as an argument), and which
  parents occur: with that the epoch map is complete.
* Then look for a closed set of unit stacks (or a CTL with more context, windows of 7-8 seeded with the rules) that
  excludes `C> 0 1 0`.

## Deep exact run (dedicated pass)

No halt in the first 1.09x10^19 steps: the macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c`
with blocks of 6 cells ran from blank tape to step 10,875,900,254,680,900,458 in 240 seconds (`python3 py/deep.py run 240`).
It is exact, and at this block size it agrees with the direct simulator (state, head and whole tape) after
2,000,009,605 steps (`python3 py/deep.py verify`). The earlier bound was 10^12.

This pass was meant to carry over the level/accelerator method that decided
[`1RB1LE_0LC1RE_---1LD_0RD1LA_0RF1RF_1RA0LB`](../1RB1LE_0LC1RE_---1LD_0RD1LA_0RF1RF_1RA0LB/README.md). It was spent
on the twins [`1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA`](../1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA/README.md)
instead, and nothing new was decoded here: the filling of the gap (see "Next steps") is still the missing piece.
What carries over from the twins is the tooling: an engine that runs a recursion with symbolic counts and an
opaque rest of the tape and reads rules off the run (`py/geng.py` there) would find the "inner loop" of the gap
filling once the visits of the gap's right edge are written as a map on words.

## Pages

- [`pages/holdouts/1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB/explainer.html`](../../pages/holdouts/1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB/explainer.html)
- [`pages/holdouts/1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB/proof-status.html`](../../pages/holdouts/1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB/lean/check.sh
cd holdouts/1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB/py
python3 rules.py > ../lean/Rules.lean                          # regenerate the Lean rules
python3 rules.py show                                          # the rules as configurations
python3 units.py 260 713 2070                                  # the tape at these visits in units [j,a]
python3 deep.py verify && python3 deep.py run 240              # exact macro run: check, then 240 seconds
python3 msim.py epochs 3e13                                     # the epochs, with the jumps of lean/Refill.lean
TMRUN=./tmrun python3 msim.py check 3e7                         # msim against the C simulator
python3 epochmap.py replay && python3 epochmap.py windows 2000  # the refill replays one run; the deficit d
python3 glue.py collect 1e16 > glue_rules.txt && python3 glue.py lean glue_rules.txt > ../lean/Glue.lean
gcc -O2 -o tmrun ../../../tools/c/tmrun.c && TMRUN=./tmrun python3 bscheck.py 1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB 10 E R 30000000
cd ../../../tools/py && python3 -m bbtools.ctl 1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB 6
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC`](../1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC/README.md): rename A→B, B→C, C→D, D→E, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror

<!-- end of related machines -->

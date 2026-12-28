# 1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD

bbchallenge id 180268. One of the six-state holdouts whose halting from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LF |
| B | 1RC | 0RA |
| C | 0RD | 1RA |
| D | 1RE | 1LA |
| E | 0LA | --- |
| F | 1RF | 0LD |

## What it does

Family: **binary counter with paying blocks** (a binary-weighted counter list).

Write `a` for `10` and `a^y` for `y` copies.  Every time the head reaches a new cell at the left end, the tape reads

    A> 0 a^x b1 a^y1 b2 a^y2 ... bk a^yk  tail

with single-cell **bits** `b_j` in {0, 1} between the blocks (a block of 0 or 1 copies makes the bits look like the
short words `00`, `01`, `0100`, `1101`, ... in a printout; they are still bits and blocks).  One visit of the left end
is one **binary decrement**, with b1 the lowest bit:

* find the lowest bit `b_j = 1`; set it to 0 and the bits below it to 1;
* the block right after that bit loses one copy (`y_j -> y_j - 1`);
* the first block gains two copies (`x -> x + 2`).

Proved in Lean for every x, y, z (`dec_1`, `dec_2`, `dec_3` in `lean/Rules.lean`: lowest set bit first, second,
third), and for every bit list (`dec_step` in `lean/Dec.lean`).  So block j pays one copy every 2^j visits: from one right-end event to the next (a full count from all ones
down to zero), the block j places from the right loses 2^j copies, the pattern the first pass saw.  When all bits are 0
the borrow runs into the tail, the head goes to the right end (the rare right-end events, where the tape reads
`a^x0 1^4 0 a^x1 1^4 0 ... a^xk 1^2 0 D> 0`), most bits are set back to 1 and the old first block becomes a block of
the list behind a fresh first block (`x = 2`).  When the borrow meets an empty block (`y_j = 0`), the list is
rewritten: blocks are split and merged and the first block restarts (examples in the table below, from `c/events.c`).
The rewriting rule is in the next section.

| left-end visit before | after the rewrite |
|---|---|
| `A>0 a^13 0 a^42 0 [] 0 a^37 1 a^3 1100` (step 14,297; `y2 = 0`) | `A>0 a^3 1 a^13 0 a^40 1 a^2 0 a^37 0 a^2 1100` |
| `A>0 a^29 0 a^6 0 a^30 0 a^130 00` (all bits 0) | `A>0 a^3 1 a^29 0 a^5 1 a^30 1 a^130 1100` |

The log side is the right end (it moves only at the rare full borrows), the sqrt side the left end (the first block
grows by 2 copies a visit and every visit sweeps to the lowest set bit and back).

## The rewriting rule (25 December 2026; observed, exact on every test)

The table is that of `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`, whose walls model (9 December) covers this machine too. Read the
tape one step apart from the form above, at the moment the head stands in F on a new leftmost cell:

    F> 0 1 (10)^a0 s1 (10)^a1 s2 (10)^a2 ... sn (10)^an 0^inf

The one-cell walls s_i are the digits of a binary counter, lowest on the left (s = 0 is the digit 1, s = 1 the digit 0). A
visit adds one, a0 grows by 2, and the gap behind the digit that goes from 0 to 1 loses one copy. When gaps are used up:

| what the head meets | result |
|---|---|
| walls 0 and 1 with no gap | both vanish, the gaps around them add up |
| walls 0 and 0 with no gap, on the normal way back | `a [0] 0 [0] b` becomes `a-1 [1] 2 [0] b`; the way back changes mode |
| the same pair in the other mode | `a [0] 0 [0] b` becomes `a+b`; the mode changes back |
| no wall 1 at all (overflow) | a new digit at the right end; the way back starts in the other mode |
| the left end reached in the other mode | a new lowest digit: `a0` becomes `0 [0] a0+1` |

These hold when the gaps around the used-up one are at least 2. This run also meets shorter ones (three visits, all early, for
instance `12 [0] 10 [0] 0 [0] 0 [1] 1` at step 1,175), which the script `py/walls.py` simulates directly (long gaps shortened
and put back). `walls.py` agrees with the machine on 60,000 random words (word, step count and halts) and at every visit of the runs of
all three machines with this table up to 3·10^8 steps (17,902 visits here).

**How far, and the odds.** Jumping over plain counting, the run was followed for 10^300 visits (5.95·10^599 steps)
without a halt; the Lean bound below goes further (10^1000 steps). In normal circumstances a halt needs two walls 0 to touch at a moment when the gap in
front of them is exactly 1. In 10^300 visits walls 0 touched some thousands of times. The smallest gap in front was 11 (visit 17), and after 10^10
visits it was 31,177. The sum of 1/gap over the touches after 10^10 visits is 3.2·10^-5, nearly all of it from that one. So the chance of a halt
still to come is of the order of 10^-5 or less (heuristic). For the relative
`1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC`, started in state D, the same sum is 2.6·10^-4 and the smallest gap in front was 3.

    python3 holdouts/1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD/py/walls.py random 1       # random words, about 25 s
    python3 holdouts/1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD/py/walls.py run            # the three runs, visit by visit
    python3 holdouts/1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD/py/walls.py far 150 60     # 10^150 visits, about 15 s

## How it could halt

The machine stops only on E reading 1.  Going back four steps (`halt_needs_four_zeros`, `lean/Halting.lean`): E is
entered only from D on a 0, D next to a 1 only from C on a 0, C only from B on a 0, B only from A on a 0, so a halt
needs **the head in state A on `0 0 0 0 1`**: four blank cells inside the written tape.  In the counter, zeros come
alone or in pairs; a run of zeros grows by one only when B reads `1 1 0^r` (the 1 next to the zeros is cleared and
restored around it), so a halt needs a run of three zeros `11 000` met that way.  In 10^9 steps from blank tape such
a run of three is made 37 times (always `a^k 11 000 a^m`) and never grows to four (`c/zeroruns.c`, computed).

A run of four zeros is what two empty blocks next to each other give: with `y_j = y_(j+1) = 0` and the bits around them
0 the tape reads `a^x 0 0 0 a^y`.  That is how every halt found below happens.

**Perturbation test** (`c/pert.c`, computed).  Take the real configuration at the right-end event of step 173,780,460
and replace its block lengths by random ones: with lengths in [1, 60], 4 of 100 trials halt within 2·10^7 steps; with
lengths in [5, 300] of the same parity as the real ones (they are all odd), 3 of 300 halt within 5·10^7 steps.  The
real lengths never do.  So not halting depends on the actual values of the blocks (when two neighbouring blocks run
out together), not only on the shape of the tape or on residues: no closed tape language that forgets the lengths can
prove it.  This is why the window CTL fails, and also why a token-window CTL with run compression (tried, see For
later) fills up with halting configurations.

## What a halt needs: the word `00001` (27 December 2026)

**Proved** (Lean, kernel only, `halt_needs_word` in `lean/NeedsWord.lean`; axioms `propext`, `Classical.choice`, `Quot.sound`).
Look at the tape whenever the head is at the left end: state D on a 1, blank tape beyond. If the run from blank tape halts,
then at its last such visit the word `00001` stands on the tape, read from the head to the right. From any
tape without the word, whether the run makes it or not, the machine comes back to the left end before it can halt.
The certificate has 4,391 local situations.

**Computed** (`tools/foursweep/word_run.cpp`). In the first 10^10 steps the word is on the tape at none of the 126,443 visits.
Written into the tape at such a visit, at a random place, the word leads to a halt before the next visit in 142 of 991 trials.
So the word is dangerous, and a proof that this machine never halts can aim at one statement: the run never builds it.

## Status

Open.  Lean, all by the kernel:

* `lean/Blank.lean` (generated): the halting configurations (`step_none_iff`); no halt in 10,000 steps by the
  kernel, in 10,000,000 by `native_decide`.
* `lean/Rules.lean` (generated by `py/rules.py`): eight shift rules over `(10)^n`, `(01)^n` and `(011)^n`, and the
  binary decrement at the left end `dec_1`, `dec_2`, `dec_3` (lowest set bit first, second, third), for all lengths.
* `lean/Halting.lean`: `halt_needs_four_zeros`, four steps before any halt the head is in A on `0 0 0 0 1`.
* `lean/Dec.lean`, `lean/Drain.lean`, `lean/Bound.lean`: the decrement for every bit list, runs of decrements at
  once, and bounded runs from blank tape (see Bounded runs in Lean below).

Computed: C run to 5·10^9 steps (no halt); the right-end events in the first pass's table; the zero-run statistics and
the perturbation test above.

| step | blocks `x1 ... xk` at a right-end event |
|---|---|
| 1,956,615,521 | 16381, 1500, 1780, 12284, 236, 1034, 6646, 1460, 14526, 1008, 130, 116, 148 |
| 3,615,800,087 | 16381, 2076, 484, 12450, 12898, 12072, 6262, 1268, 14430, 960, 106, 104, 142 |
| 4,521,240,425 | 12541, 4636, 12868, 12528, 12386, 11816, 6134, 1204, 14398, 944, 98, 100, 140 |

## The wall-counter word map (27 December 2026)

This table is the table of `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` with the states renamed (A B C D E F of that table are B C D E A F here), started in that table's state E. The word
map of that machine's `lean/Visit.lean` (every visit as a rule on wall words) therefore applies here; its
`lean/Kin.lean` (kernel) proves `never_halts_180268_of_wIter`: **this machine never halts if the map can be applied for ever from the word
reached at step 71.** The first 300 visits are checked by `decide`, and its `py/word_twin.py` follows the map 200,000
visits from here, always defined.

## For later

Where this stopped: the left-end macro state (x; bits; blocks) and its decrement are exact and in Lean for every
bit list, and so are runs of regular decrements (`lean/Dec.lean`, `lean/Drain.lean`).  Next:

1. Done: the general decrement by induction over the zero bits (`dec_step`), with an outbound unit
   `L B> 0 (10)^(y+1) R -> L 1 1 1 (01)^y B> R`, a turn at the first bit 1, and a return unit
   `L 1 1 1 (01)^y D> 1 R -> L D> 1 0 1 1 (01)^y R`.
2. Done, by simulation: the rewrite when the borrow meets an empty block and the full borrow into the tail
   (`py/walls.py`). Next: prove those rules in Lean for any number of walls (the relative has the matching theorems for its own form).
3. Done: the map was iterated, with odds for the coincidence that a halt needs (see the rewriting rule).
4. A closed-language proof cannot forget the block lengths (perturbation test); any proof has to carry the arithmetic.

## Files

- `py/rules.py`: generates `lean/Rules.lean`.
- `py/walls.py`, `c/visit.cpp`: the walls model with the rewriting rule, its checks and the far run.
- `c/events.c`: the tape at each new cell at either end, with runs of a word compressed.
- `c/pert.c`: the perturbation test.
- `c/zeroruns.c`: how often runs of zeros grow, and to what length.

## Deep exact run

No halt in the first 7.44x10^18 steps: the macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` with blocks of 6 cells ran
from blank tape to step 7,445,689,167,405,862,579. It is exact, and at this block size it agrees with the
direct simulator after 2,000,010,627 steps (`python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/deep.py run 240`, then `verify`).

<!-- Lean runs -->

## Bounded runs in Lean

- `lean/Dec.lean`: the decrement for every bit list (`dec_step`): with the lowest set bit `b_j` and the blocks `y_1 .. y_j` not empty, one visit takes `6 (x + y_1 + ... + y_(j-1)) + 10` steps and gives the decremented list with `y_j - 1` and `x + 2`.  Seven short passes by `rfl`, the crossings of `lean/Rules.lean`, and an induction over the zero bits out (`out_run`) and back (`ret_run`).
- `lean/Drain.lean`: `n` decrements in a row as one recursion over the bit list (`drainL`; the lowest bit is set at about half of them, and the others are the decrements of the rest), the test that all are regular (`regN`), and `drain_reach`: at least `n (6x + 6n + 4)` steps.
- `lean/Bound.lean`: the run-length simulator of `tools/lean/TM/RLE.lean` with the drain as its one jump (`jumpD`: at the left end, read the counter off the runs with `parseE` and make the longest regular run of decrements, `maxReg`, checked by `regN`).  The visits where a block is empty or the counter is zero are simulated.

- `lean/Bound.lean`: no halt in 10^30 steps (`bound_1e30`, `native_decide`, a few seconds; part of `check.sh`).
- `lean/BoundBig.lean`: no halt in 10^300 steps (`bound_big`; `lean/check_big.sh`, about 110 s).
- `lean/BoundFar.lean`: no halt in 10^1000 steps (`bound_far`; `lean/check_far.sh`, about 30 minutes).

`check_big.sh` (and `check_far.sh`) load compiled code into Lean for the evaluation (`tools/lean/check_native.sh`).

<!-- end Lean runs -->

## Halting is an explicit map coming to a stop (27 December 2026)

`halts_iff_180268` (`lean/Total.lean` of `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`, kernel only): **this machine halts from blank tape if and only if the map
`vstep` on wall words, iterated from `(0, [0]4 [1]1)` (step 71), stops at some visit.** The map covers every word that occurs, in both directions; it stops
only where the head meets exactly four 0s and then a 1. Its table is in that machine's README.

## No halt in 10^20000 steps, in Lean (28 December 2026)

The word map of `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` now has a fast program, proved right for every start word: all plain counting visits between two events are one
move (its `lean/Count.lean`, `far_ok`). For this machine, with the states renamed:

- `no_halt_kernel_180268` (`lean/Far.lean` there, kernel only): no halt in the first 10^20 steps, 1,307 moves.
- `no_halt_long_180268` (`lean/FarLongE.lean` there, `native_decide`, about seven minutes with `check_far_long.sh FarLongE.lean`): **no halt in the first 10^20000 steps**,
  1,779,907 moves of a run that keeps the walls in a tree and lets the carries wait (`lean/WallTree.lean` there; before: 10^2000 steps). This goes past `bound_far` of `lean/BoundFar.lean` (10^1000 steps, about 30 minutes) by another program.

## Pages

- [`pages/holdouts/1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD/explainer.html`](../../pages/holdouts/1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD/explainer.html)
- [`pages/holdouts/1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD/proof-status.html`](../../pages/holdouts/1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD/lean/check.sh
holdouts/1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD/lean/check_big.sh     # 10^300 steps, about 110 s
holdouts/1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD/lean/check_far.sh     # 10^1000 steps, about 30 minutes
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`](../1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC/README.md): rename A→E, B→A, C→B, D→C, E→D, F→F; it is this table started in state B
- [`1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC`](../1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/README.md): rename A→C, B→E, C→F, D→A, E→B, F→D; it is this table started in state D

<!-- end of related machines -->

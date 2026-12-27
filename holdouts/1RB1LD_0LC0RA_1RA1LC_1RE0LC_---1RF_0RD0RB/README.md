# 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a Lean proof that uses native_decide. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 726. **It never halts, proved in Lean** (`never_halts`, `lean/TailNever.lean`, with `native_decide`; 26 December 2026). It can halt only
after the regular tail `(10)^n` of its tape has run out, and the tail never loses more than 62 copies. See
[the proof](#the-lean-proof-26-december-2026). The same day two complete searches by C++ programs had shown it first.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LD |
| B | 0LC | 0RA |
| C | 1RA | 1LC |
| D | 1RE | 0LC |
| E | --- | 1RF |
| F | 0RD | 0RB |

## The Lean proof (26 December 2026)

Theorem `H726.never_halts : ¬ HaltsFromBlank` in `lean/TailNever.lean`.

**The argument.** Every half tape is a row of runs of ones with single 0s between them. On the right the row ends with the regular tail, `n` runs of length 1.

1. As long as the tail is not used up, no run has 22 or more ones when the machine is in state C (`runs_below_22`, `RunLimitProof.lean`, known before, from
   step 300,000 on). The proof shows that the machine goes on for ever, so it does not need `halts_needs_short_end`.
2. One pass of the head, from an empty run to the right and back, is the function `rd` on run lengths. With `p` ones already written and not closed, the
   next run is read like this: `0` ends the pass; `1` closes `p` and starts again with 1; `3` adds 4 to `p`; `2` adds 4 to `p` and takes one cell
   from the run after it; `r + 4` closes `p + 2` and leaves `r + 1`. `rd_leads` (`TailPass.lean`) proves this for every row, with the turn at the
   right end, and that nothing on the way looks like a used-up tail as long as 23 copies are left.
3. A **claim** `(M, r1 ... rm, loss)` says: read from the tail to the left, the runs are `r1 ... rm`, then one with its length in the set `M`, then
   *anything*, and the tail has lost at most `loss` copies. All that is used about the unknown part is that its runs are shorter than 22. When a pass
   comes out of the unknown part it has 1 to 21 ones pending, or 4 to 21 and one cell taken from the next run (`unknown_leads`). Each case is
   followed until the head leaves the known part again (`settle_ok`, `TailSettle.lean`).
4. The search (`TailSearch.lean`) starts with the claim that says nothing. Every new claim that no claim in its table covers is followed too. Long
   claims are cut, which makes them weaker. If the search ends, the claims it has followed are a set that no pass leaves (`search_closed`, `TailClosed.lean`), each with a
   loss of at most 62.
5. At step 300,389 the tail has at least 90 copies (`TailStart.lean`). So it never runs out.

The search ends after **93,629,375 claims**. It needs neither the 14,521 pieces nor the hash of the C++ programs: claims are compared exactly, the hash only
says where to look. `c/run_claims.cpp` is the same search in C++ (four minutes on 4 cores; at most 49 copies lost, claims of up to 44 runs).

| file | what it proves | checked by |
|---|---|---|
| `TailRules.lean`, `TailPass.lean` | the moves and the whole pass on rows of runs | kernel; one corner of 75 steps by `native_decide` |
| `TailSettle.lean`, `TailClosed.lean` | the search is right | kernel |
| `TailStart.lean` | the tail at step 300,389 | `native_decide`, a second |
| `TailNever.lean` | the search ends; the machine never halts | `native_decide`, 37 minutes on 4 cores, 4 GB |

```sh
holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/lean/check.sh         # everything but the last file
holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/lean/check_never.sh   # the last file, with compiled code loaded
g++ -O3 -march=native -std=c++17 -pthread -o /tmp/run_claims holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/c/run_claims.cpp
/tmp/run_claims 22 40 5 4 600 27                                          # the search in C++
```

`#print axioms never_halts`: `propext`, `Classical.choice`, `Quot.sound` and four `native_decide` evaluations (the run limit, the corner, the start, the search).

## The first searches: the tail loses at most 45 copies (26 December 2026)

This was a computed result, before the Lean proof above, which does not use it. The sections below describe the way to it; where they call the machine open, that was before.

**The argument.**

1. A halt needs the tail `(10)^n` to be used up: `halts_needs_short_end` in `lean/WallProof.lean` (for every step from 300,000 on).
2. Between two passes the tape is a row of runs of ones with single 0s between them, then the tail. One pass follows a short rule on runs (top of
   `c/runs_fall.cpp`). `runs_fall rule` compares it with the machine on 46,552 tapes that cover every run length that can occur (up to 23), and
   `runs_fall model 3e7` on the machine's own whole tape at 6,320 turns. There is no difference. So a pass ends without a halt as long as
   the tail has a copy left.
3. Every four neighbouring runs of the tape at step 1,001,193, read with blank tape on the left, are in a list of 14,521 pieces
   (`tagged_pieces close 4 0`). `runs_fall list` checks that a pass over a tape made of these pieces writes only pieces of the list. So every later tape is made of them.
4. `runs_fall close` follows **every** tape made of these pieces, however long and with whatever left part. It ends after 1,383,838,809 cases:
   whatever the tape, the tail never falls more than 45 copies below any earlier value.
5. At step 1,001,193 the tail has 202 copies. So it never runs out, and the machine never halts.

**How the search can be finite.** A case is a word next to the tail, the set of all contexts (the last three runs and the part of the run that is being read)
that can stand to its left, and the number of copies lost so far. A new case is dropped if a known one covers it: the known word is an end of the new word,
its contexts include all that are possible there, and it has lost at least as many copies. A tail that is back at its starting value is covered by the first case.
Words longer than 70 cells (and 4 more for every copy lost) are cut on the left, which only adds tapes.

**Two programs.**

| program | works on | cases followed | the tail loses at most |
|---|---|---|---|
| `c/tail_fall_full.cpp` | cells and machine steps, 5,325 pieces | 1,213,491,128 | 47 copies |
| `c/runs_fall.cpp` | runs and passes, 14,521 pieces | 1,383,838,809 | 45 copies |

The second one was written from scratch and is the one the result rests on. The first also tests tapes against the list in the middle of a pass, and we have not ruled out
that it drops a real tape that way in a rare case. For runs shorter than 12, 15, 18 and 20 the two give 5, 8, 34, 34 and 4, 7, 30, 32 copies;
the first counts a copy that is only half written as lost, and both numbers are upper bounds.

**What could still be wrong.** The search compares words by a 64-bit hash, so a wrong match is possible in principle but very unlikely (less than 1 in 10^6 for the whole run). An error in
the program itself is the larger risk. `runs_fall test` compares its steps with passes on random tapes and finds none missing (593 steps).
The Lean proof above removes both doubts.

```sh
g++ -O3 -march=native -std=c++17 -o /tmp/tagged_pieces holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/c/tagged_pieces.cpp
g++ -O3 -march=native -std=c++17 -pthread -o /tmp/runs_fall holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/c/runs_fall.cpp
/tmp/tagged_pieces close 4 0 /tmp/pieces                  # the 14,521 pieces
/tmp/runs_fall list /tmp/pieces                           # no pass writes anything else
/tmp/runs_fall rule                                       # the rule for a pass against the machine
/tmp/runs_fall model 3e7
/tmp/runs_fall close /tmp/pieces 20 70 24 4               # runs shorter than 20: half a minute, but it needs 10 GB
LR_CKPT=/tmp/ck /tmp/runs_fall close /tmp/pieces 32 70 26 4   # everything: 2.5 hours on 4 cores, 12 GB; /tmp/ck must exist, it holds the checkpoint
```

## What it does

**An irregular region beside a tail of 10s.** In the first 10^9 steps the left end of the tape is last extended at
step 43,506. Whenever the head turns at the right end, the tape reads `[irregular region] (10)^n`. A tick is a round
trip across the tail: the head zigzags left in states C and A, two cells every four steps (`zig`), turns near the
tail's left end (sometimes after rewriting the region), and runs back right in state B (`run_right`). Each tick adds
one cell.

The irregular region is a sequence of runs of ones separated by single 0s. At step 10^8, of its 1,191 runs, 679 have
length 6, 246 length 2, 193 length 10, and the rest are rare defects. Unlike a counter it grows linearly in the number
of ticks:

| step | region (cells) | tail (copies of 10) |
|---|---|---|
| 98,902 | 280 | 49 |
| 2,840,976 | 1,528 | 374 |
| 24,502,522 | 4,060 | 1,006 |
| 99,931,972 | 7,904 | 1,931 |

How far back a tick rewrites the region is heavy-tailed. Over 11,392 ticks, about half touch only the last 20 cells,
563 reach 20-39 cells, 109 reach 80-99, and 30 still reach 720-739.

## The region is layered, not irregular (24 December 2026, measured)

Item 15 of the 24 December brainstorm asked to treat the region as a register read once per tick. The region turns
out to have three levels. Nothing in this section is proved; `py/macro.py` checks the first point against the
machine, the rest is read off a run of 3·10^10 steps (195,775 ticks).

**1. The machine is "fill the nearest 00, then transduce".** Between two visits of B to a 0 the machine does exactly
two things (`py/macro.py`, compared with the raw machine at every turn):

- *fill*: C walks left to the nearest `00`, writes `11` there, and B starts on the next cell;
- *pass*: B reads left to right as a transducer until it stands on a 0:
  `111 → 110`, `10 → 01`, `1101 → 1111`, `11001 → 11011` (then F: `1 → 0`, `01 → 11`, `001 → 011`).

A halt is B on `11000` or F on `000`. The `00` pairs are therefore the only places where work starts, and they behave
like a stack: the rightmost one is used first.

**2. Level one: a sea of 6s.** Past the first 2,000 cells the region is made of long stretches of runs of length 6
(`1111110` repeated) and stretches of `2 10 6` repeated, with small clusters of 2s and 10s between them. One pass
over a stretch of 6s leaves it as it is, and each cluster flips between two or three shapes (`2 10 2` and `10 2 10`
for example), which is why a snapshot looks irregular. At the tail the last few runs go through a fixed cycle: either
**22 ticks** that add two runs of 6 and four copies of `10` to the tail, or **27 ticks** that add one `2 10 6` and
three copies of `10`. Of the 195,775 ticks, 136,843 lie in 22-cycles and 47,979 in 27-cycles.

**3. Level two: a slow `00` crossing the region.** While a cycle repeats, one `00` (seen as `2 . 3` or `2 . 7` in
run lengths) travels from the left part to the tail: 15 to 110 runs per cycle through 6s and clusters, and 6 triples
per 22-cycle through `2 10 6`. The passes start at it, so everything to its left stands still. When it reaches the tail the
cycle breaks for 65 to 148 ticks, a new stretch begins, and a new `00` starts from the left. From tick 5,000 on the
run is 81 such stretches (`py/regimes_3e10.txt`; the last is cut off by the end of the run), with a clear pattern:

- a 22-stretch is followed by another 22-stretch of nearly the same number of cycles (break of 65 to 71 ticks), or
  by a 27-stretch of about 1.2 times as many cycles, which is 1.5 times as many ticks (break of exactly 148 ticks);
- a 27-stretch is always followed by a 22-stretch of nearly the same number of cycles (break of 71 to 126 ticks);
- the number of cycles per stretch grows slowly, from 9 at tick 5,000 to 323 at tick 181,584, because the region
  the `00` has to cross gets longer. Neighbouring stretches that leave no cluster between them merge into one.

**4. Level three: the left 2,000 cells.** At 3·10^9 steps the region holds 36 `00` pairs; 34 of them sit in the
first 2,000 cells and the same 20 leftmost ones were there at 10^8, 3·10^8, 10^9 and 3·10^9 steps. How far left the
machine still reaches grows roughly like the logarithm of the step count (counted from the start cell, nothing left of cell 729 is rewritten after
step 10^6, nothing left of 1,195 after 7·10^7, nothing left of 1,410 after 6·10^8, up to 3·10^9). This part acts as the store from which each new `00` is launched.

**What this says about halting.** The tail holds at least 0.29 cells per tick after tick 1,000 and gains 8 cells per
22-cycle and 6 per 27-cycle, so a halt would need a break between stretches that eats the whole tail, or a `000`
inside the region; neither has been ruled out. The next section gives the two laws that say which stretch comes
next and how long it is.

```sh
python3 holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/py/macro.py 3000000       # model = machine
gcc -O2 -o /tmp/ticks holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/c/ticks.c
/tmp/ticks 30000000000 > /tmp/ticks.txt                                               # 80 s
python3 holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/py/regimes.py /tmp/ticks.txt
gcc -O2 -o /tmp/snap holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/c/snap.c
/tmp/snap 9000000000 62532 65039 67612 | python3 holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/py/strata.py 420
```

## The two stretch laws, and no halt in 1.2359·10^14 steps (24 December 2026, measured)

`c/rsim.cpp` runs the fill-and-transduce model on runs instead of cells: the tape is two stacks of blocks
(pattern, count), and a pass that meets a long block whose pattern returns the head to the same state jumps the
whole block. It counts raw machine steps exactly. Checked against the plain machine: the whole tape at ticks 5, 20,
100, 331, 1,000, 5,000, 20,000 and 40,000, and the step count at tick 195,771 (29,998,814,083, the same as
`c/ticks.c`). **It reaches 12,000,000 ticks, which is 123,594,446,670,983 machine steps, in about ten minutes, with
no halt.** (The earlier bound was 4.14·10^10 steps.)

From tick 20,000 to tick 12,000,000 the run is 183 stretches (`py/stretches_12M.txt`, read by `py/stretches.py`).

**Law 1: what follows is set by how the crossing `00` meets the tail, and there are eleven ways.** The last six runs
before the tail at the moment the cycle breaks decide the rest, with no exception in 182 breaks:

| stretch | last runs at the break | break (ticks) | next stretch | seen |
|---|---|---|---|---|
| 22 | `2 2 2 4 3 .` | 134 | 27 | 28 |
| 22 | `6 6 6 6 8 9` | 80 | 22 | 28 |
| 22 | `6 10 2 8 3 .` | 95 | 22 | 26 |
| 22 | `6 6 10 4 3 .` | 95 | 22 | 26 |
| 22 | `6 6 6 6 6 12` | 92 | 22 | 23 |
| 22 | `6 2 2 2 2 .` | 22 | 22 | 23 |
| 27 | `6 2 10 4 7 8` | 101 | 22 | 9 |
| 27 | `2 6 2 6 6 .` | 115 | 22 | 8 |
| 27 | `2 10 6 10 2 8` | 126 | 22 | 4 |
| 27 | `6 2 6 . 7 12` | 156 | 22 | 4 |
| 27 | `10 2 8 3 6 12` | 167 | 22 | 3 |

(Break lengths here are as `c/rsim.cpp` detects them, 14 ticks shorter than in `py/regimes.py`.) The six ways a
22-stretch can end are close to equally frequent, so a 27-stretch follows about one time in six (28 of 154). Which
way occurs depends on the tick of the cycle at which the `00` arrives, that is on the crossing time mod 22, and the
sequence of ways looks random; one run of 40 22-stretches in a row occurs between ticks 4.1 and 10.0 million.

**Law 2: the crossing time is the number of `2 10 6` triples divided by 6.** The `00` crosses a stretch of 6s in a
single pass, takes one cycle per 6 triples of `2 10 6` (in either cycle), and loses a little time at each cluster.
With t the number of triples in the region when a stretch starts and q its number of cycles:

- 22-stretch: q = t/6 + r;
- 27-stretch: q = (6/5)(t/6 + r), because the tail lays down one new triple per cycle while the `00` catches up at 6
  per cycle; it adds q triples, so t grows by the factor 1.2 at every 27-stretch and stays put otherwise;
- the remainder r grows slowly with the number of clusters: 18 at tick 20,829, 65 at 199,200, 121 at 982,487, 203
  at 3,659,066, 303 at 11,680,967, while t/6 grows from 22 to 11,391.

So the run from tick 20,000 on is, to the precision of r, a walk: draw one of six endings; five keep t, one
multiplies it by 1.2.

**What is still missing for a decision.** (a) A proof that the eleven endings are all there are: the ending depends
on the arrival tick, the shape of the `00` and the shape of the left store it restarts from, and only the first has
been varied by the run. (b) The clusters: 4,500 blocks at tick 11.7 million, each crossed and changed once per
stretch; their shapes repeat but no closed list is proved. (c) The left 2,000 cells, which change at ever longer
intervals. None of the eleven endings comes near a halt: the tail holds over 32% of all cells at every stretch start after tick 20,000.

```sh
g++ -O2 -o /tmp/rsim holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/c/rsim.cpp
/tmp/rsim 12000000 /tmp/dump.txt > /tmp/stretches.txt        # prints the step count at the end
python3 holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/py/stretches.py /tmp/stretches.txt /tmp/dump.txt
/tmp/rsim 40001 /tmp/d.txt 5 20 100 331 1000 5000 20000 40000   # run lists to compare with c/snap.c
```

## Toward a proof: what holds, what fails (24 December 2026)

**No `000` forms inside the tape (argument on the run-level model, not yet in Lean).** Write the tape as runs of 1s
separated by single 0s, a run of length 0 standing for `00`. A pass creates an empty run only by `10 → 01` with no
pending 1s, and then leaves one pending 1 right after it, so the next run is not empty; the runs emitted by the
other rules are never empty; a fill or a return removes an empty run and never puts two next to each other. So two empty runs are never adjacent, and
`11000` or `000` under the head can only be the blank at the right end. A halt therefore needs the head to reach
the right end either in F on a last run of length 1, or in B on a last run of length 2 mod 3; both need the tail of
`10`s to be down to at most one copy. The 12-million-tick run has no empty runs side by side in any of its 435 dumps.
**So the machine never halts if the tail never shrinks to one copy**, and everything else is about the tail.

**The tail cannot be protected locally (`py/game.py`, negative result).** Take the last K runs before the tail as
known and let an adversary choose the head state of every pass that arrives from further left. Then the tail can be
shrunk for ever: for K = 2, 3, 4 the search finds cycles that lose one or two copies per round (for example
`8 | tail` → `2 4 | tail` → `8 | tail`, one copy lost each time). The growth of the tail is not a property of the
boundary alone; it needs what the passes bring from the region.

**Law 1 is exact: the ending is the number of triples to cross, mod 6 or mod 5 (`py/exper.py`).** Restart the
simulator from the tape at tick 117,000 (a 22-stretch) with m triples of `2 10 6` deleted ahead of the crossing `00`,
m = 0..65: the six endings come in the fixed order `6 6 6 6 6 12`, `6 10 2 8 3 .`, `2 2 2 4 3 .`, `6 6 6 6 8 9`,
`6 6 10 4 3 .`, `6 2 2 2 2 .` with period 6, each 11 times, and nothing else. From tick 123,000 (a 27-stretch),
m = 0..35: the five endings with period 5 (the `00` gains 5 triples per cycle on the tail). So the eleven endings
are all the endings these arrivals can produce, and "one time in six" is the residue of a count.

**The region is a two-state medium: a sea of 6s with alternating 2s and 10s (`py/sweep.py`).** A pass crosses 6s
in one of two modes and leaves them unchanged: F (4 pending 1s, next run whole) and O (4 pending, first 1 of the
next run already used). A 2 met in mode F becomes a 10 and switches the pass to O; a 10 met in mode O becomes a 2
and switches it to F. So along the region 2s and 10s alternate, every pass flips all of them, and successive passes
must enter in alternating modes. The stretches of `2 10 6` are this pattern at its densest. In the dumps at ticks
59,567, 702,843 and 11,938,365 the region right of the store holds 492, 1,506 and 3,510 such defects with no break
of the alternation. The wrong meeting makes the crossing `00`: a 10 met in mode F becomes `2 2 . 3`, a 2 met in mode
O becomes `4 3`. The crossing `00` is therefore a domain wall: left of it the medium has been flipped once more than
right of it. This also explains the clusters: 3,207 different ones have occurred between the long stretches and new
ones keep coming, but they are only different spacings of the same alternating 2s and 10s.

**Both boundary cycles are closed rules (`py/cycles.py`).** Call a pass that starts left of the last stretch of
the region a far pass. In a sea of 6s with far passes arriving alternately in modes F and O, the boundary returns
to the same word after 22 ticks and 12 far passes with 4 more copies in the tail. Over `2 10 6` triples with the
word `10 12 5` it returns after 27 ticks and 12 far passes with 3 more copies. The check records that no pass looks
at the far ends of the window outside the invariant states, so one run covers every longer region and tail. This is
a check on the run-level model, not Lean. There is a third closed cycle in the model (4 ticks, 2 far passes, 2
copies) that the machine was not seen to hold for long.

**What the wall is, and why there are eleven endings (`py/walls.py`).** A far pass starts at the wall. In pure 6s
the wall's `2 2 . 3` dissolves into a matched pair `2 10` and the pass runs on in mode F. At the next 2 or 10 it
arrives in the wrong mode and the wall forms again there. So the wall moves one 2 or 10 per far pass, which is the
6 triples per cycle of law 2, and it lives exactly as long as there is a 2 or 10 ahead of it. After the last one
the pass reaches the boundary out of turn, and that single out-of-turn pass is the break. A model with nothing
else in it (triples, a wall of the shape `2 . 3`, then the boundary in its cycle; later far passes enter in the
mode that fits the leftmost 2 or 10) gives exactly six outcomes for a 22-cycle boundary, by the number of triples
mod 6, one of them leading to the 27-cycle, and exactly five for a 27-cycle boundary, by the number mod 5, all
leading to the 22-cycle. That is law 1. The break lengths differ from the table above because `c/rsim.cpp`
needs extra cycles to recognise a stretch. In all eleven cases the tail is longer after the break than before
(by 1 to 19 copies), and in the real run the tail grew across each of the 217 breaks (by 5 to 27 copies
between detected stretches). With 30 to 80 alternating 2s and 10s at random spacings in place of the triples,
150 trials gave no halt; the 72 trials with a stretch long enough to detect ended in the same six ways.

**The right side, under one assumption.** If every far pass starts at a wall, and the 2s and 10s
between the walls alternate, then the boundary only ever runs its cycles and the eleven breaks, the tail gains in
each of them, and the machine does not halt. The assumption is about the left store: it must release walls one at
a time into a medium in the right phase. That is what the run shows for 12 million ticks, and it is not proved.

**With the sea known and only the mode hostile, the tail search does not close (`py/seagame.py`, inconclusive).**
If the left side is 6s and an adversary picks F or O for every arriving pass, no tail-shrinking cycle shows up in
300,000 explored windows (worst total loss 17 copies), but the adversary can write ever longer words in front of the
tail, so the search does not finish. The real passes alternate modes except once per stretch.

**The left store grows by accretion.** The part of the tape that is the same at every later stretch start grows
from 1,025 cells (tick 4,461) to 2,054 (tick 116,953), 2,630 (tick 1.13 million) and 3,456 cells (tick 11.9
million), a few runs per stretch, with setbacks (608 runs unchanged at tick 10.2 million, 558 one stretch later).
Each new `00` starts from its right edge.

**One count for the whole tape: works on the run, fails on spliced tapes (`py/weights.py`, negative result).** A
shorter road would be a count "tail copies minus the weighted region", with a weight >= 0 for every window of J
runs, that no pass ever lowers. It would bound the tail without knowing the store. Each pass gives one linear
inequality, so a set of passes is a linear program. Runs were tagged with the head state of the pass that wrote
them, because untagged windows of up to 5 runs already fail on the real run.

| windows | passes | answer |
|---|---|---|
| 3 runs, tagged | real run to tick 6,000 | impossible |
| 4 runs, tagged | real run to tick 20,000 (10,656 inequalities, 2,349 windows) | possible |
| 4 runs, tagged | real run to 5,000 + 300 spliced tapes | impossible |
| 5 runs, tagged | real run to 5,000 + 400 spliced tapes | impossible |
| 3 runs, tagged with two passes | real run to 5,000 + 330 spliced tapes | impossible |
| 4 runs, tagged with two passes | 660 spliced tapes | impossible |

A spliced tape is a random walk through the 4-run windows of the real run. A proof has to cover every tape its set
of windows allows, so a count of this kind with these windows cannot decide the machine. Five runs with two-pass
tags did not finish, and a set of tapes narrower than "all windows occur in the run" is not excluded. The same
program on single head moves in place of whole passes, with 4 runs known on each side, is also solvable on the real
run (68,550 contexts to tick 24,000; 70,545 to tick 48,000), but the closed set of contexts passes 6 million
already for 2 runs a side.

**What matters is the tail at the start, not the store (measured).** 300 spliced regions of 200 runs per row, each
run for 10,000 ticks with the run-level simulator (`py/splice.py`):

| tail copies at the start | halted | tail gain of the others (least / median / most) |
|---|---|---|
| 1 | 89 | 1,501 / 1,660 / 1,800 |
| 2 | 45 | 1,521 / 1,664 / 1,777 |
| 3 | 14 | 1,513 / 1,671 / 1,791 |
| 5 | 2 | 1,519 / 1,673 / 1,760 |
| 200 | 0 | 1,522 / 1,668 / 1,773 |

So halting is a real possibility for this machine's rules, but only early (all 150 halts came
within 93 ticks). In more than 3,000 further spliced tapes with 200 copies the tail fell by at most 8 copies over
60 ticks and none halted. The real tail holds 93 copies at tick 600. This is strong evidence that the machine
does not halt, and no proof.

### How far can the tail fall? (24 December 2026, no bound proved)

The random tapes above lost at most 8 copies. Built on purpose, a store can take far more.

- **Every sequence of incoming passes comes from a store.** Writing `2 .` in front of the tape makes the next far
  pass enter in mode F, writing `2 . 5` makes it enter in mode O. So "any store" and "any sequence of passes" are
  the same opponent for these two modes.
- **A store of 178 runs takes 27 copies (`py/drain.py`, checked on the raw machine).** With a tail of 28 copies or
  more it recovers, with 27 the raw machine halts. So a bound for every store has to be at least 27, and a
  statement like "10 copies are safe" is false.
- **It seems to level off (`c/drain.cpp`, search, not a proof).** The best fall found is 12 copies after 20 far
  passes, 23 after 40, 27 after 50 and 28 after 70, and none deeper up to 130. Keeping 200 tapes per step gives 25,
  200,000 give 27, 1.5 million give 28. Repeating stores with a period of up to 14 runs show no steady drain: 8 and 64 repeats
  lose the same. All repeating sequences of F and O up to length 13 gain in the long run; the smallest gain found is
  13 copies per 300 far passes, for a sequence of length 11.
- **A window cannot prove it (`c/window_game.cpp`).** Keep the last K runs before the tail exactly and let passes
  from further left enter in any state. For every K from 2 to 11 (63 to 10,791,073 states) there is a cycle of
  passes that loses copies. The worst average is 0.375 copies a pass for K = 4 to 8 and 0.335 for K = 9. The window
  forgets the debris that the drain itself writes to its left, and that debris is what takes control away from the
  opponent.

### A bound that holds while the runs stay short (25 December 2026)

`c/adaptive_memory.cpp` plays the same game as `window_game.cpp`, but remembers more runs only in the cases that lie on a losing
cycle. Everything further left is hostile. If no losing cycle is left, the bound holds for every store.

| runs of ones allowed | cases | runs remembered | the tail falls by at most |
|---|---|---|---|
| shorter than 12 | 1,013 | up to 7 | **4 copies** |
| shorter than 15 | 57,303 | up to 19 | **7 copies** |
| any length | not closed | | |

- **What it says.** As long as no run of 12 (or 15) ones comes up, no sequence of passes takes more than 4 (or 7) copies from the tail.
  This is an exhaustive computation, not a Lean proof.
- **Check by direct play.** `c/drain.cpp` with a run limit, on exact tapes, finds falls of 3 and 5 copies. If it also
  drops the 6s at the left end, which gives the passes the freedom they have in the proof, it finds 4 and 7: for that opponent the
  bounds cannot be improved.
- **It does not cover the machine.** Its own tape does have longer runs. In 10^10 steps the longest run among the 25 before the tail was
  20, and it was 15 or more at 8% of the ticks.
- **Runs of 15 to 17 change the picture.** With runs shorter than 18, direct play already takes 22 copies, and with runs shorter than 21 it
  takes 27. So a large fall needs long runs.
- **Long runs are limited.** Every pass chops a run it crosses into 2s, and only chains of short runs merge into a long one. None reaches 22, see
  the next section. Windows of 3, 4 or 5 runs that are closed under all passes do not show this: runs of 35 and more slip in.
- **Only patterns that occur (evidence, not a proof).** `c/run_patterns.cpp` lists the windows of 5 runs seen in random play. If only these are allowed, the
  bounds become 3 and 5, the values that direct play with F and O reaches. Without a useful limit on the runs the search does not close: 3.0 million cases
  for runs shorter than 18, 12.5 million for shorter than 21, and 8.9 million for shorter than 24 (out of memory), with losing paths left in each.
- **A stretch of 6s must be one symbol.** Passes cross it unchanged, so a search that counts the 6s never ends. The option SEA does this.

So following whole passes works where windows of fixed length failed, but only for short runs. What is missing is an account of what each
run of 15 to 21 ones can cost.

### The runs stay below 22 (25 December 2026)

**From tick 3,000 on, no run of 22 or more ones is ever written, as long as the tail lasts.** An exhaustive computation shows this for whole passes.
A form of it for single head moves is a Lean theorem, see "No run of 22 ones, in Lean" below.

`run_limit_22.txt` lists 347 patterns of 2 to 4 neighbouring runs. If a tape has none of them and no run of 22 or more, then no pass
can write one of them or such a run, in whatever way the pass enters. The tape at tick 3,000 has none, with the blank cells on its left counted as empty runs.

- **Checks.** `c/run_limit_check.cpp` follows every pass over every tape that avoids the list (53,811 search states). It was written apart from
  the search, and it rejects the list if a needed pattern is taken out. `py/run_rule.py` compares the pass rule with the raw machine: they agree at 9,163 of
  9,167 ticks. The four others are ticks 3, 4, 8 and 9, when there is no tail yet.
- **The limit is sharp for this method.** A pass can write a run of 21, for example from `2 2 4 3 2 4 1`, and random passes do. The longest run seen in
  the machine's own tape is 20.
- **How the list was found.** `c/run_limit.cpp` goes backwards from a run of 22. Whatever leads to a listed pattern must be excluded too, by its shortest
  piece that never occurs in random play. A guess that turns out to be reachable is taken back for good. With pieces of at most 4 runs it
  ends after 30 rounds, in one second.
- **Correction.** An earlier version of this section said that no finite list can work. That was wrong. That search did not end because it
  used patterns of any length.
- **What it does not give.** It does not bound the tail. With runs of up to 17 the tail can already lose 22 copies, so this alone does not settle the machine.
- **The tail search with this list gives no bound.** `c/adaptive_memory.cpp` with only the 91,745 windows of 4 runs that the list allows did not close:
  falls of 28, 32 and 40 copies were still open after 2.2, 0.8 and 2.5 million cases (memory of up to 36, 23 and 28 runs), falls of 34 copies after more than
  1.4 million (25 runs), when memory ran out at 13 GB. Splitting the losing cycles only gave 0.26 million cases with one still left. This does not
  say that there is no bound.
- **A bound may still exist (evidence).** In direct play (`c/drain.cpp`, 70 passes, runs shorter than 22) the largest fall found is 24, 26, 27 and 28 copies
  with 2,000, 20,000, 100,000 and 200,000 tapes kept. It grows slowly, and more passes (150) do not add to it.

### The tail falls by at most 34 copies while all runs are shorter than 20 (26 December 2026)

`c/tail_fall.cpp` plays the same game cell by cell. It works for tapes made of **allowed pieces** only: four neighbouring runs of
ones that a pass can write, starting from the machine's own tape at step 10^6. There are 14,521 of them, with runs of up to 21, and no
pass ever writes another one. So they describe every later tape of the machine, as long as the tail lasts.

The part of the tape far to the left is known only by its last three runs and the run being read. That is more than "anything can come
from there": after one pass, only some passes can follow. The search keeps, for every case, the set of all left parts that are still possible.

| runs of ones allowed | cases | the tail falls by at most |
|---|---|---|
| shorter than 12 | 159 | 5 copies |
| shorter than 15 | 3,617 | 8 copies |
| shorter than 18 | 2.7 million | **34 copies** |
| shorter than 20 | 6.2 million | **34 copies** |
| up to 21 (what the machine needs) | more than 344 million, not closed | 41 copies seen so far |

This is an exhaustive computation, not a Lean proof. The first two rows agree with the table above (4 and 7): here a copy that is only half written counts too.

- **What is missing.** With runs of up to 21 the search was stopped after 30 minutes and 344 million cases, with 1.7 million new
  ones in each round. A set of that size is out of reach for Lean in this form.
- **The loss still looks limited (evidence).** Following only the 3,000 deepest cases of every round, the falls go down to 39 copies
  and then die out after 380 rounds. With 60,000 cases a round the deepest fall is 41.
- **Checked against the machine.** `tail_fall test 22 50` runs the machine on random allowed tapes: in 1.1 million steps and 833
  entries of the table every result was on the list.
- **A trap.** An earlier version closed for every limit, also for 21, and was wrong. It looked at the tape in the middle of a move, when `00`
  stands for two steps in a place where it is refilled at once, found that this tape is not allowed, and dropped the case. The random test shows the
  mistake at once: 118 of 638 results were missing.

So the bound, if it exists, needs an argument about how a long region scrambles the modes of the passes that cross
it. For the machine itself a weaker statement is enough: that its own store never makes such a sequence.

Neither was needed in the end: the complete search in the first section covers all of it. Not done: the cases of `py/cycles.py` and `py/walls.py` as proved rules.

### Which pieces are to blame: the ones with long runs that the machine hardly ever writes (26 December 2026)

With all 14,521 allowed pieces the search above does not end. The machine itself uses very few of them. `c/tagged_pieces.cpp` follows
its tape pass by pass from step 10^6 on: after 400,000 passes it has shown 1,011 different pieces, after 1.1 million passes 1,051.

**With fewer pieces the search ends.** (`tail_fall close 22` with the variable `PIECES`; "others" are the 4,410 pieces, not seen in 400,000 passes,
that the sharper description below still allows.)

| allowed pieces | cases | the tail falls by at most |
|---|---|---|
| the 1,011 pieces seen in 400,000 passes | 2,648 | 9 copies |
| and 1,000 others, at random (4 samples) | 9,176 to 13,529 | 13 copies |
| and 3,000 others, at random (4 samples) | 232,591 to 544,411 | 19 copies |
| and all others with runs shorter than 16 | 381,190 | 17 copies |
| and all others with runs shorter than 17 | 4.8 million | 20 copies |
| and all others with runs shorter than 18 | not closed in 45 s | |

So the machine never halts if, from step 10^6 on, it writes only pieces of such a list. **This is a condition, not a proof.**
The list in the fourth row is already known to be too short: between 400,000 and 1.1 million passes the machine writes four pieces that are not on it, all
with a run of 18 (`10 4 7 18`, `4 7 18 6`, `7 18 6 2`, `18 6 2 2`). With these four added (`enough_pieces.txt`, 3,066 pieces) the
search still ends, with 17 copies. It also ends with 100 to 1,200 of the 2,355 missing long pieces added at random (7 samples, at most 22 copies).
So there is room for more late pieces, and what has to be shown is that most pieces with a run of 16 or more never appear.

**A sharper description: runs that remember the passes that wrote them.** Give every run the states of the last H passes that wrote it, and
allow all windows of N such runs that a pass can write. This list closes too:

| N | H | windows | pieces of four runs without the labels | of them with a run of 20 or 21 |
|---|---|---|---|---|
| 4 | 0 | 14,521 | 14,521 | 1,480 |
| 4 | 1 | 59,206 | 11,843 | 903 |
| 4 | 2 | 234,729 | 7,378 | 502 |
| 5 | 2 | 986,302 | 6,242 | 445 |
| 4 | 3 | 1.4 million | 6,379 | 428 |
| 6 | 2 | 3.1 million | 5,540 | 324 |
| 5 | 3 | 4.5 million | 5,653 | 384 |
| 7 | 2 | 12.0 million | 5,378 | 316 |

The machine's later tapes satisfy all of them, so only the 5,325 pieces common to the last five lists can ever occur. None of the pieces seen on
the machine is missing. But the gain gets smaller with every step, and with these pieces the search for the largest loss grows
as fast as before (12.7 million cases after 80 rounds in both). So windows of this kind alone will not be enough. The missing
pieces must be excluded by something that looks further than seven runs, such as the order in which the 2s and 10s arrive.

**The tape is far from random.** At every turn up to step 1.5·10^9, the changed part shows 1,224 different windows of 4 runs, 12,217 of 8 and
24,395 of 10. Each of these numbers grows by less than 2% while the time grows 2.5 times. Windows of 14 runs still grow by 10%.

## Rules proved in Lean (`lean/Rules.lean`, generated by `lean/rules.py`)

- `zig`: `L (10)^n 1 0 C> 1 R` reaches `L C> (10)^n 1 0 1 R` in 4n + 4 steps.
- `run_right`: `L B> (10)^n R` reaches `L (01)^n B> R` in 2n steps.

## A halt needs the regular stretch to run out, in Lean (25 December 2026)

`lean/WallProof.lean` (`native_decide`): `halts_needs_short_end`, if the machine halts from blank tape, then at some time after step
300,000 the head has at most 12 written cells to its right and the situation is not one of 41 listed turns. In each of these turns
7 cells of the regular stretch (period 2) lie at most 4 cells to the left of the head (`turns_regular`, kernel). So the statement that a halt needs the tail of `10`s to be used up, argued by hand on the run-level model until now, is a theorem.
Nothing here says that the stretch cannot run out; that is the complete search in the first section.

The certificate is two automata of 30 and 38 states, one reading each half of the tape from its far end; their closed set has 1,465
situations, 49 of them exits. In the run all 41 turns occur, and no other situation that close to the end occurs from step
9,643 to step 3·10^9 (`tools/c/short_end.cpp`, a direct count). Both Lean files are written by
`python3 tools/py/dfapair_exit.py 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB R 2 5 5 5 4 3e5 1e6 holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/lean`.

## No run of 22 ones, in Lean (25 December 2026)

`lean/RunLimitProof.lean` (`native_decide`), for every step from 300,000 on: either the regular stretch at the right end has run out before
(the same short end as in the section above), or

- `runs_below_22`: if the machine is in state C, there are no 22 ones in a row anywhere on the tape;
- `runs_below_41`: in any state, there are no 41 ones in a row.

**Why two numbers.** In state C the machine goes back to the left, and every run is a finished one. In between, a pass eats a run on
its right while it writes one on its left. When the two touch at the head they count as one row: 37 ones in the real run at step
1,535,163.

**The certificate.** Two automata of 2,422 and 1,805 states follow the 347 patterns of `run_limit_22.txt`, forwards on the left half of the tape and
backwards on the right half, together with the regular stretch. Their closed set has 2,387,598 situations. 1,218 of them are exits, and
each exit is a short end. The general theorem is `tools/lean/TM/DfaPairRuns.lean`. `python3 py/run_limit_lean.py` writes both Lean files; checking them
takes about 80 seconds.

## Status

**Never halts, by computation** (first section). In Lean: the halting configurations, no halt in 10^7 steps (`lean/Blank.lean`), the two sweeps, that a halt needs the
tail to run out (`lean/WallProof.lean`), and that no run of 22 ones is written while it lasts (`lean/RunLimitProof.lean`). Not in Lean: that the tail lasts.

## For later

- A formal proof of the search in the first section, or a shorter reason why the tail lasts.
- Prove the two boundary cycles, the 6-triples-per-cycle crossing and the eleven endings as rules on run lengths
  (the pass is a transducer with a pending count and a one-cell offset; `c/rsim.cpp` already finds its block jumps).
- Vary the shape of the `00` and of the left store by hand to see whether a twelfth ending exists.
- List the cluster shapes and their change per crossing; look for the same layering in the left 2,000 cells.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/lean/check.sh
gcc -O2 -o /tmp/turns holdouts/1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---/c/turns.c
/tmp/turns 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB 1000000000 100000 0      # visits to the two ends
/tmp/turns 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB 100000000 100000000 100  # the turns of every tick
g++ -O3 -march=native -std=c++17 -pthread -o /tmp/tail_fall holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/c/tail_fall.cpp
/tmp/tail_fall close 18 60 24 4              # 10 s; close 20 100 25 4 takes a minute
/tmp/tail_fall close 22 100 27 4 860 0 3000   # only the deepest cases, 10 s
/tmp/tail_fall test 22 50
g++ -O3 -march=native -std=c++17 -o /tmp/tagged_pieces holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/c/tagged_pieces.cpp
/tmp/tagged_pieces close 4 2 /tmp/p42         # 4 s; N = 7, H = 2 takes some minutes and up to 11 GB
/tmp/tagged_pieces own 4e5 /tmp/own           # 40 s; 1.1e6 takes 5 minutes
/tmp/tagged_pieces check 3e9 /tmp/p42 /tmp/own # the plain machine shows no piece that is missing in these lists
PIECES=/tmp/own /tmp/tail_fall close 22 60 25 4
PIECES=holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/enough_pieces.txt /tmp/tail_fall close 22 60 26 4
```

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 24, history 2 up to width 24, history 3 up to width 24, LRU history up to width 22 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..9; n = 10 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: F with 0 under the head, 0 right, 0 two right.

## Pages

- [`pages/holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/explainer.html`](../../pages/holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/explainer.html)
- [`pages/holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/proof-status.html`](../../pages/holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/proof-status.html)

## Where it can halt (24 December 2026)

`lean/Untouched.lean` (kernel, written by `tools/haltside/lean_cert.py`): `halt_untouched`, if the run from blank tape halts, the
head is then on a cell it has never visited, with untouched tape all the way to the right. How often the head reaches that end is in
[HALT_SIDE.md](../HALT_SIDE.md).

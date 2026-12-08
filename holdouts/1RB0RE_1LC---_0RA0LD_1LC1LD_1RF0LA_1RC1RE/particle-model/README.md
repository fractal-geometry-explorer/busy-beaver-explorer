# Particle model of the table 1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE (three holdouts)

Three holdouts of the list of 608 run this one table, started in different states:

| holdout | start state of this table | rightward sweep state there |
|---|---|---|
| `1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE` | A | F |
| `1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC` | F (rename A→C, B→D, C→B, D→E, E→F, F→A) | A |
| `1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---` | D, mirrored (rename A→C, B→F, C→B, D→A, E→D, F→E) | E (moving left) |

Everything here simulates the table above; a run of the second or third holdout is the run of this table from
state F or D (the third one mirrored).

## 1. The three runs never meet (computed, 10^11 steps each)

`eqhash.c` runs each start for 10^11 steps and writes, at every sweep start (the rightward state on the second cell
of the leftmost block), a translation-invariant hash of the whole tape (polynomial hash mod 2^64, normalised to the
head). If two of the runs ever shared a configuration, up to a shift of the tape, they would share every sweep start
from then on. They share none: 10,851,510 + 12,481,248 + 11,760,209 sweep starts, no hash in common between any two
runs, and no hash repeated inside a run. So the pair (and the mirror) are three separate halting questions, as far as
an exact merger goes; what they share is the mechanism below. (Hash collisions could only produce false matches, so
"no common hash" is a sound conclusion for these runs.)

```sh
gcc -O2 -o eqhash eqhash.c
./eqhash 0 100000000000 h0.bin; ./eqhash 5 100000000000 h5.bin; ./eqhash 3 100000000000 h3.bin
```

## 2. The particle model

Write the tape at a sweep start as blocks `1^k 0` (k = 3 is the background word `1110`, kept as run counts). The
leftmost block is the *gadget*. A *cluster* is a maximal run of non-background blocks; clusters are separated by at
least one background block.

**One cycle** (sweep start to the next sweep start) is computed cluster by cluster, from the left:

- a cluster the head passes through is replaced by its local update, found once by running the real machine on
  `4 (1110)^2 [cluster] (1110)^2 2 (1110)^2` (a gadget on the left, a stand-in runner on the right) and reading
  off the new cluster and the change of the background gaps on its two sides;
- the first cluster the head does not pass through is the *turning window*: it is run on the real machine with the
  following clusters added until the head provably stays inside the window (it never comes within one cell of the
  end of the shorter of the real gap and the padding), or with the real right end of the tape;
- everything right of the turning window is untouched.

Each local update is memoised. In the runs below the whole dynamics uses about 900 distinct local rules.

**Speeds.** In block units per cycle: the first runner +1, every wall left of it −1/2 (it flips 1 ↔ 5 every cycle and
moves one block left every two cycles), everything right of the first runner 0 (frozen). In the first 10^10 steps of start A
the head passes through 31 kinds of cluster, and every one is a *period-2 translator*: two cycles give back the same
cluster one block further left. (`pmc.cpp` checks this for each cluster before it puts it in the moving frame and
processes any other cluster cycle by cycle.) So the walls left of the runner form a rigid row in a frame that moves
left at 1/2, which is what makes the fast version possible.

**Merge rules** (the eleven Lean rules of `../lean/Cycles.lean`, plus the contact cases the memo table holds):
a runner passes a 1-wall or a 5-wall in two cycles (fused block 0 or 4 in between) and leaves it flipped behind it;
it merges with a resting runner into a 1-wall; a wall that reaches the gadget is absorbed in three cycles (4 1 → 6
→ 2 → 3) and the gadget emits a new runner (3 → 4 2), which freezes the previous one where it stands. With no runner
left the head sweeps to the right end, where a periodic crystal of walls grows (`1551.` repeated, 5 blocks and 20
cells per period, at one parity; `51.15` regrouped at the other).

**Exactness checks.**

- `pmc_v1.cpp` (every cluster processed every cycle) gives the same block list as the raw machine at every one of the
  first 93,584 / 87,274 / 93,622 sweep starts after step 10^5 (10^8 steps) for the three starts, and the same tape
  hash and step count as `eqhash.c` at 109 sweep starts spread over the first 10^11 steps (start A).
- `pmc.cpp` (walls in the moving frame; a cycle touches only the gadget and the turning window, plus a check
  that adjacent translators merged into one cluster behave as the two parts) gives the same tape hash and step count
  as `pmc_v1.cpp` at every 97th cycle to 10^10 steps for all three starts (about 70,000 comparisons) and at 109
  samples to 10^11 (start A).
- Step counts are exact: each cycle's count is the sum of the local counts minus the padding, plus 10 per
  background block crossed (6 right, 4 left); this reproduces the machine's step count at every compared sweep start.

These are checks of a computed model, not a proof: the model is a fast way to run the machine, sound wherever it
agreed with the machine, and trusted beyond that.

Speed: 10^11 steps in 7 s and 10^12 in about a minute on one core (the plain C simulator needs about 12 minutes for
10^11).

## 3. Long runs

`pmc.cpp START TARGET [SUMMARIES_PER_DECADE]` follows the longrun checkpoint contract (`$LR_CKPT/state.txt` holds the
whole tape as a block list). Jobs `<machine>-particle-model` in the project's longrun folder run the three starts to
10^15 steps and write a summary line 8 times per decade: tape length, block counts, number of runners, largest gap,
the length of the right-end crystal, the number of runner emissions, and `n000inside`, the number of times the
rightward state read three 0s with a 1 still to its right (the step before every halt; see `../lean/Halt.lean`).

**Result: no halt to 10^16 steps in any of the three runs** (10^15 first; the 10^16 rows come from the continuation below), and `n000inside` stays 0 throughout (the rightward state
never reads three 0s with a 1 to their right). Each run took about 1.2 to 1.6 core-hours. Lines at each power of ten
(walls = blocks 1, 5, 7, 9; runners = even blocks right of the gadget, fused ones included, at that sweep start;
emissions = runners born at the gadget so far):

`1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE` (largest runner count in any summary line: 11)

| steps | cycles | tape cells | walls | runners | emissions | inside 000 |
|---|---|---|---|---|---|---|
| 10^8 | 93,584 | 5,214 | 383 | 3 | 4,036 | 0 |
| 10^9 | 448,190 | 22,365 | 2,940 | 2 | 15,808 | 0 |
| 10^10 | 2,356,458 | 55,720 | 4,849 | 5 | 45,017 | 0 |
| 10^11 | 10,850,706 | 179,408 | 29,057 | 1 | 119,835 | 0 |
| 10^12 | 64,285,891 | 673,542 | 96,462 | 7 | 477,200 | 0 |
| 10^13 | 324,331,951 | 1,675,490 | 201,662 | 7 | 1,266,853 | 0 |
| 10^14 | 1,582,811,664 | 4,610,611 | 530,222 | 4 | 3,541,257 | 0 |
| 10^15 | 8,378,601,925 | 13,659,852 | 1,269,375 | 11 | 11,104,454 | 0 |
| 10^16 | 42,169,057,295 | 59,085,985 | 10,201,063 | 0 | 38,640,326 | 0 |

`1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC` (largest runner count in any summary line: 12)

| steps | cycles | tape cells | walls | runners | emissions | inside 000 |
|---|---|---|---|---|---|---|
| 10^8 | 87,274 | 6,396 | 1,025 | 1 | 4,033 | 0 |
| 10^9 | 451,511 | 21,330 | 3,632 | 1 | 13,615 | 0 |
| 10^10 | 2,179,192 | 83,075 | 15,755 | 0 | 50,496 | 0 |
| 10^11 | 12,480,506 | 205,269 | 21,531 | 12 | 160,161 | 0 |
| 10^12 | 63,402,456 | 558,140 | 48,660 | 1 | 457,297 | 0 |
| 10^13 | 339,466,051 | 1,748,253 | 156,778 | 6 | 1,428,157 | 0 |
| 10^14 | 1,613,830,518 | 4,953,065 | 646,627 | 4 | 3,650,057 | 0 |
| 10^15 | 7,243,269,513 | 10,590,923 | 576,223 | 8 | 9,422,564 | 0 |
| 10^16 | 44,294,118,050 | 43,587,713 | 4,033,806 | 4 | 35,485,279 | 0 |

`1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---` (largest runner count in any summary line: 8)

| steps | cycles | tape cells | walls | runners | emissions | inside 000 |
|---|---|---|---|---|---|---|
| 10^8 | 93,622 | 6,121 | 623 | 2 | 4,457 | 0 |
| 10^9 | 473,091 | 18,936 | 1,973 | 1 | 14,426 | 0 |
| 10^10 | 2,256,226 | 45,575 | 4,754 | 4 | 35,298 | 0 |
| 10^11 | 11,759,421 | 143,717 | 17,056 | 2 | 108,341 | 0 |
| 10^12 | 65,619,388 | 602,613 | 67,861 | 2 | 463,918 | 0 |
| 10^13 | 299,464,637 | 1,591,543 | 224,867 | 0 | 1,137,240 | 0 |
| 10^14 | 1,678,364,870 | 5,055,125 | 665,381 | 6 | 3,715,706 | 0 |
| 10^15 | 8,355,818,545 | 13,755,254 | 1,194,520 | 5 | 11,348,650 | 0 |
| 10^16 | 46,984,501,554 | 58,786,569 | 7,996,658 | 2 | 42,748,821 | 0 |

What the numbers say about the particles: walls are about a third of all blocks (the rest is background), but
runners never pile up: at most a dozen exist at once, and a 0-block (a runner fused with a 1-wall) is seen at most
once per summary line. So the frozen stretch is almost all walls. The tape grows a little slower than the square
root of the step count (about steps^0.43 between 10^11 and 10^15). A halt needs two 0-blocks side by side where the
rightward state reads them, which needs a runner to arrive at a resting runner that is fused with a 1-wall and has
another 1-wall touching it; the counts show why that is rare, not that it is impossible, which is still the open
question.

**Near-miss counters** (8 December 2026). `pmc.cpp` also writes `nearmiss.txt` next to its checkpoint (read back on
resume): the number of emissions at which the just-frozen runner is fused with a wall, and, at every emission, the
deepest stage of the halting chain among the first 64 tokens of the tape (a frozen `2 0`, `1 0` or `0 0`), counted
when it first appears and logged with the tokens (first 2,000 events). The summary lines carry the counts as
`nm(fused,2_0,1_0,0_0)`. From blank tape to 10^11 steps: `2 0` first appears 5 / 18 / 8 times (start A / F / D), `1 0`
and `0 0` never. The longrun jobs `<machine>-particle-model-1e17` continued the three 10^15 runs to 10^16 steps
(the 10^17 target was lowered) with these counters. **From 10^15 to 10^16 steps, `2 0` first appears 11 / 11 / 13
times (start A / F / D), and `1 0` and `0 0` never**; `n000inside` stays 0. The largest runner count in any summary
line in that stretch is 11 / 12 / 9.

**Frozen rows kept whole** (8 December 2026). Past 10^15 steps almost the whole tape is the right-end crystal, a single
row of 1 to 10 million walls that all sit in the moving frame. At each emission the previous `pmc.cpp` turned that
whole row back into tokens, and a few hundred cycles later, when the new runner merged and promoted the row, rebuilt
it entry by entry. That was most of the run time. `pmc.cpp` now keeps a flushed row of 4,096 or more entries whole, as
one sentinel token in the pending list together with the parity of its current forms. When the head passes the row
again, it is adopted whole as the new moving row: the cost of the pass is the row's stored cost sum, and the few
entries in front of it are pushed onto its front. Wherever real tokens are needed (the gadget's window, or a runner
crossing the first frozen wall), entries are peeled off the front one at a time, or, as a last resort, the whole row
is expanded as before.

Check: starting from the production checkpoints at 2.06e15 / 2.63e15 / 3.95e15 steps, the new program reached each
job's own later checkpoint (2.10e15 / 2.79e15 / 4.09e15 steps, written by the previous program) with the same token
list, step count, cycle count, emission count and near-miss counters. It also matched the previous program on 10^12-
and 3·10^12-step stretches from those starts. It is about 8 to 10 times faster at this depth and 4 to 40 times faster
on the shorter tests. The jobs switched to it at 2.1e15 / 2.8e15 / 4.1e15 steps, and all three reached 10^16 by
16:35 UTC the same day.

```sh
g++ -O2 -o pmc pmc.cpp
LR_CKPT=ck ./pmc 0 1e12 8 && cat ck/summary.txt     # start A; use 5 for the twin and 3 for the mirror
```

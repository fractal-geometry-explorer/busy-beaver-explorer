# 1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA

bbchallenge id 139325. A BB(6) holdout, group G10 (one side of the tape grows like the square root of the step count, the other more slowly).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RA |
| B | 1LC | 1LB |
| C | 1RE | 0LD |
| D | 1RA | 0LB |
| E | --- | 0RF |
| F | 1RC | 0RA |

Family: **unary blocks split in halves, Collatz-like**. Decision: **open**, now reduced in Lean to an explicit map on
lists of block lengths.

## What it does

The tape is always a list of blocks of 1s. Left of the head the blocks are separated by one `0`, right of it by
`00`. The head works through the blocks from left to right, one **pass** at a time. With the head in state E on the
first cell of a block `1^b`:

- every round trip inside the block removes two of its 1s and gives one to the block on its left and one to the
  block on its right (`l_round`: 2b + 3 steps for a block of b);
- **b odd** (b = 2j + 1): after j round trips one 1 is left. It becomes a new finished block `11`, and the head goes
  on to the next block, which has grown by j;
- **b even** (b = 2j + 2): after j round trips the head turns back. On the way to the left end every finished
  block loses a 1 and its separator `0` becomes `00` (a block of a single 1 merges its two neighbours instead);
  at the left end the next pass starts;
- **b = 0** (E reads 0): the machine **halts**.

One pass, from the run (steps 2,313 to 3,633; `E>` is the head on the first cell of the block after it):

```
1 E> 1^11 00 1^30 00 1^8                    11 = 2*5+1: 5 to each side, a block 11, go on
1^6 0 11 E> 1^35 00 1^8                     35 = 2*17+1
1^6 0 1^19 0 11 E> 1^25                     25 = 2*12+1: the last block; 12 ones start a new last block
1^6 0 1^19 0 1^14 0 11 E> 1^12              12 = 2*5+2: even, turn back
1^6 0 1^19 0 1^14 0 1^7 B> 0 1^8
B> 0 1^4 00 1^18 00 1^13 00 1^6 00 1^9      back at the left end: the next pass
```

### The map

Two kinds of configuration, each a list of numbers (`fs`: the blocks left of the head, nearest first; `rest`: the
blocks further right):

    e fs b rest  =  ... 0 1^f2 0 1^f1  E> 1^b 00 1^c 00 ...
    s fs m rest  =  ... 0 1^f2 0 1^f1  B> 0 1^m 00 ...

and the map G (c = first entry of `rest`, 0 if there is none; `inc j` adds j to the first entry of a list,
`inc j [] = [j]`):

| from | to |
|---|---|
| `e fs 0 rest` | halt |
| `e fs (2j+1) (c :: rest)` | `e (2 :: inc j fs) (c + j) rest` |
| `e fs (2j+2) (c :: rest)` | `s (inc j fs) (c + j + 3) rest` |
| `s (f+2 :: fs) m rest` | `s fs f (m+1 :: rest)` |
| `s (1 :: g :: fs) m rest` | `s fs (g + m + 3) rest` |
| `s (0 :: fs) m rest`, `s [] m rest` | `e (inc 1 fs) (m + 1) rest` |

Blank tape reaches `s [] 3 []` (`B> 0 111`) after 8 steps.

## Halting

The blocks right of the head are never empty, so `e fs 0 rest` can only come from `e fs 1 []`: the machine halts
exactly when a pass gets through every block (all of them odd when the head arrives) to the right end of the tape
**and the last block is `1^(2^k − 1)`**. That block is halved, 2^k − 1 → 2^(k−1) − 1 → ... → 1 → 0, and E reads 0
(`last_block_halts`). Any other last block ends in an even number and the head turns back.

So halting is a question about the binary digits of one number at the moments a pass reaches the right end: a
Collatz-like question. Counting: a pass reaches the right end about once in 140 applications of G (7.1 million times
in the first 10^9), and the last block is then a large part of the tape (median: 0.6 of all the 1s). If these
numbers behaved like random ones, the chance of hitting 2^k − 1 would add up to an expected 0.02 to 0.03 halts each
time the tape doubles, for ever: about one expected halt over the run so far, so seeing none is unremarkable, and
a halt is neither excluded nor likely soon (a heuristic). The closest call: at application 219,298 the last block
was 49,151 = `1011111111111111` in binary.

## What is proved (Lean, kernel unless said otherwise)

- `lean/Rules.lean`, `lean/Leaves.lean` (written by `py/rules.py`, `py/leaves.py` with `bbtools.symtm.prove`): the
  block crossings and the eight leaf rules (one round trip, the two ends of a block, the steps of the way back), for
  all block lengths and any tape around them.
- `lean/Map.lean` (by hand):
  - `rounds`: j round trips, by induction;
  - `G_sem`: for every configuration x of the two kinds, if `G x = some y` the machine goes from x to y in at
    least one step, and if `G x = none` it halts from x;
  - **`halts_iff : HaltsFromBlank ↔ ∃ n, orbitFrom (.s [] 3 []) n = none`**: the machine halts from blank tape if and
    only if the orbit of `s [] 3 []` under G reaches a halting configuration. Nothing is assumed;
  - `G_none_iff`: the halting configurations of G are exactly `e fs 0 rest`;
  - `last_block_halts`: from `e fs (2^(k+1) − 1) []` the orbit halts after k + 2 applications.
- `lean/Few.lean`: few starts with one block halt (`few`, `runs`).
- `lean/Orbit.lean`: the orbit does not halt in its first 20,000 applications (kernel) and its first 10^7
  applications (`native_decide`); by the step counts of `c/gs.c` the latter is 5.3·10^17 steps of the machine.
- `lean/Cost.lean`, `lean/Long.lean` (27 December 2026): step counts on G. A round of a block of n + 3 ones takes at
  least 2n + 9 steps, so the j rounds of an E node at least `roundT b j = 2bj + 2j(j−1) + 9j` (`roundsC`, `G_cost`);
  `runC` applies G and adds these bounds, and `runs_of_reachesT` turns the total into a run from blank tape with no
  halt. **`no_halt_long`** (`native_decide`, `lean/check_long.sh`, compiled code, about 25 minutes): 9·10^9
  applications total at least 2·10^26 steps, so the machine does not halt in its first 2·10^26 steps (the proved
  bound was 10^7). The lower bound is within a millionth of the exact counts of `c/gs.c`.
- `lean/Blank.lean` (generated): the halting configurations; no halt in 10^4 steps (kernel), 10^7 (`native_decide`).

## Computed (trusted, not proved)

- `c/gs.c` runs the same map with exact step counts (128-bit): **no halt in the first 2·10^10 applications of G,
  which is 2,646,836,962,671,316,587,651,578,601 steps of the machine**; the tape then holds 8,670,747,376 ones in about 5 to 40 blocks. The step counts are
  checked against a direct simulation (`py/gmap.py check`).
- `py/gmap.py check 1500`: the first 1,500 configurations of the orbit agree with a direct run of the machine cell
  by cell, at the steps the map says (5.5·10^6 steps).

## Few starts with one block halt (27 December 2026)

Start the map at a single block of x ones, `s [] x []`. Blank tape is such a start, with x = 3.

**Lean (`few`, `lean/Few.lean`, kernel).** For every R: of **all** x ≥ 0, fewer than **8^(R + 1)** halt within R + 1 applications of G, with no
condition on the size of x. From every other x the machine makes at least R steps (`runs`). For example, of the x below 2^1,000,000 fewer
than one in 10^30,000 halts within 300,000 applications.

**Why few halt.** Take x < x' whose runs use the same rows of G. At every moment the two tapes have the same number of blocks on each side,
and every block of the first run is shorter than the same block of the second (`Ord`). There is one exception: while the head goes right, the block
just left behind it is new and equal in both runs, a lone 1 or a 2. The next row makes it longer by a number that differs.
The machine halts when the block under the head is empty, and it cannot be empty in both runs. So at most one start belongs to each
history. There are 7 kinds of rows (`kind`).
The counting is `count_all` in `tools/lean/TM/History.lean`.

**Counts** (`py/few.py late`). Of the 4,096 starts x < 2^12, 9, 51, 177 and 585 halt within 10, 100, 1,000 and 10,000 applications of G.
Of 20,000 random x of 1,000 bits none halts within 1,000. The script also checks that no two halting starts have the same history (x < 2^16,
up to 40 applications), and the order on 500 random pairs.

The number of ones on the tape grows by at most a few per application, so it takes about x applications to double it. The bound therefore
speaks about the early part of a run. It says nothing on the real start x = 3, whose tape has long outgrown it, and the machine stays open.

## Open

Whether the orbit ever reaches a pass that ends on a last block `1^(2^k − 1)`. No invariant is known that would
exclude it (the 2-adic valuations of "last block + 1" at the right end are distributed geometrically, like those of
random numbers), and the run so far has not found one.

## Reproduce

```sh
python3 holdouts/1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA/py/few.py late   # halting starts against the bound of lean/Few.lean
. /etc/profile.d/lean.sh && holdouts/1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA/lean/check.sh
cd holdouts/1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA
python3 py/rules.py | diff - lean/Rules.lean && python3 py/leaves.py | diff - lean/Leaves.lean   # generated files are current
python3 py/gmap.py check 1500          # the map against the machine
python3 py/gmap.py run 40              # the orbit, with step counts
gcc -O2 -o gs c/gs.c && ./gs 1e10      # 45 s; 1e12 takes about 80 minutes
```

## Pages

- [`pages/holdouts/1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA/explainer.html`](../../pages/holdouts/1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA/explainer.html)
- [`pages/holdouts/1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA/proof-status.html`](../../pages/holdouts/1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA/lean/check.sh
```

## Write-only test at the right end (27 November 2026)

The end-signature screen of 27 November listed this machine's right end as a candidate for a finite end controller
beside a write-only bulk, the structure of DeepMind's proof of 1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE. The direct
test (10^9 steps; a trip leaves a 24-cell window at the end and goes more than 1,000 cells further): **passes, with a return state fixed by the end word**.
Computed, not proved: the return state (A or B) of all 2,596 deep trips from the right end is fixed by the end word alone (41 end words in a 24-cell window). The right end is a finite machine that runs by itself, and it carries no information: what decides the halt is the block lengths of the map G, which no end word and no return state holds. Details and the other 11 candidates: [`recent-proofs/followup/write-only-test.md`](../recent-proofs/followup/write-only-test.md).

## Deep run: 2·10^12 applications of G (7 December 2026)

Trusted computation, not proved: [`tools/deep-hunts/unary-blocks/blk.c`](../../tools/deep-hunts/unary-blocks/) runs the
step code of `c/gs.c` unchanged (identical output at 10^7, 10^8 and 10^9 applications) with machine-word
block lengths and 128-bit step counts. **No halt in the first 2·10^12 applications of G, which is
2,150,152,517,537,987,324,626,050,808,474,196 (2.15·10^33) steps of the machine**; the tape then holds 855,727,073,473 ones.

Near misses: the run logged 10,233,601,452 right-end passes with their deficit (how far the number was from the halting
form; 0 is a halt). For the 10,233,599,658 events with numbers of 16 bits or more, a random-number model expects 0.78
halts, and the near misses match that model (d=2: 1 seen, 0.8 expected; d=3: 3 seen, 1.6 expected; d=4: 3 seen, 3.1 expected; d=5: 5 seen, 6.2 expected; d=6: 12 seen, 12.4 expected), so not seeing a halt is unremarkable and nothing in the data
points to a structure that excludes one. (Smaller numbers come only in the first stretch of the run, which is fixed,
not random.) The model now
gives about 0.025 expected halts per doubling of the tape. Closest call among numbers of 16 bits or more:
application 219,299, last block 49,151 = binary 1011111111111111. Reproduce: `gcc -O2 -o blk tools/deep-hunts/unary-blocks/blk.c && ./blk run ...` (see that folder's README).

## 100-times hunt, first stage: 1.31·10^13 applications of G (9 December 2026)

Trusted computation, not proved: the same program (`tools/deep-hunts/unary-blocks/blk.c`, unchanged), resumed from the
7 December checkpoint as longrun job `1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA-blockhalving-100x`, which keeps running toward 2·10^14.
**No halt in the first 13,140,720,000,000 applications of G, which is 566,304,094,327,729,049,846,271,822,852,437,861 (5.66·10^35) steps of the machine**;
the tape then holds 5,598,165,799,399 ones. The machine-step count now grows like the cube of the number of applications
(each halving costs about the square of the block length).

Near misses: 62,873,091,060 right-end passes logged. For those with numbers of 16 bits or more a random-number model
expects 0.84 halts in all, and the near misses still match it (d=2: 3 seen, 0.84 expected; d=3: 3 and 1.7; d=4: 3 and 3.3; d=5: 6 and 6.7; d=6: 12 and 13.4; d=7: 25 and 26.8). Closest call among numbers of 16
bits or more: new: application 4,395,849,846,891, last block 1,649,267,441,663 = 2^40 + 2^39 − 1 = binary 10 followed by 39 ones (deficit 2, the closest a non-halting block can come). Expected halts per doubling of the tape: about 0.025; odds for the rest of the hunt:
about 10% for the remaining factor of 15 to 2·10^14 applications. Numbers: `tools/deep-hunts/unary-blocks/summary-1e13.json`, `python3 tools/deep-hunts/unary-blocks/analyse.py` on it.

## 100-times hunt, second stage: 6.21·10^13 applications of G (12 December 2026)

Same program and longrun job as the first stage. **No halt in the first 62,136,400,000,000 applications of G,
which is 56,539,566,657,608,850,449,314,446,701,672,488,208 (5.65·10^37) steps of the machine**; the tape then holds 26,390,932,270,473 ones.
Over 282,181,059,602 right-end passes a random-number model expects 0.88 halts among numbers of 16 bits or more.
Near misses (seen and expected): d=2: 3 and 0.88; d=3: 3 and 1.8; d=4: 4 and 3.5; d=5: 7 and 7.1; d=6: 12 and 14.2;
d=7: 27 and 28.3. The three deficit-2 blocks (the closest a non-halting block can come) all date from the first stage;
none came in the last 4.9·10^13 applications, so the early excess is not growing. Closest call: still application
4,395,849,846,891, last block 2^40 + 2^39 − 1. Odds for the rest of the hunt: about 4% for the remaining factor of 3.2
to 2·10^14 applications. Numbers: `tools/deep-hunts/unary-blocks/summary-5e13.json`.

## 100-times hunt, third stage: 1.24·10^14 applications of G (15 December 2026)

Same program and longrun job. **No halt in the first 123,549,220,000,000 applications of G, which is
93,483,153,787,769,217,095,220,787,001,173,668,870 (9.35·10^37) steps of the machine**; the tape then holds
52,407,283,016,410 ones. Over 548,730,154,072 right-end passes a random-number model expects 0.90 halts among numbers of
16 bits or more. Near misses (seen and expected): d=2: 3 and 0.90; d=3: 3 and 1.8; d=4: 4 and 3.6; d=5: 7 and 7.2;
d=6: 13 and 14.5; d=7: 28 and 28.9. Still no deficit-2 block after the first 4.4·10^12 applications. Closest call: still
application 4,395,849,846,891, last block 2^40 + 2^39 − 1. The job continues toward 2·10^14 (about five more days);
about 2% for the remaining factor of 1.6. Numbers: `tools/deep-hunts/unary-blocks/summary-1e14.json`.

## 100-times hunt, final stage: 2·10^14 applications of G (20 December 2026)

The longrun job reached its target at 07:50 UTC on 20 December. **No halt in the first 200,000,000,000,000 applications
of G, which is 1,809,510,690,836,210,659,352,017,834,273,948,503,426 (1.81·10^39) steps of the machine**; the tape then
holds 84,755,881,385,514 ones. Over 874,787,401,311 right-end passes a random-number model expects 0.92 halts among
numbers of 16 bits or more. Near misses (seen and expected): d=2: 3 and 0.92; d=3: 3 and 1.8; d=4: 4 and 3.7;
d=5: 7 and 7.4; d=6: 13 and 14.7; d=7: 28 and 29.4. No deficit-2 block after the first 4.4·10^12 applications, and no
new near miss of any deficit up to 7 since the 1.24·10^14 checkpoint. Closest call: still application 4,395,849,846,891,
last block 2^40 + 2^39 − 1. The 100-times hunt is finished; a further factor of 10 would have about an 8% chance of a
halt. Numbers: `tools/deep-hunts/unary-blocks/summary-2e14.json`.

**Correction.** The 1.24·10^14 stage above gave 93,483,153,787,769,217,095,220,787,001,173,668,870 (9.35·10^37) steps:
the program keeps the step count in 128 bits plus an overflow counter (`steps_hi`), and that write-up dropped the one
overflow. The correct count then was 433,765,520,708,707,680,558,595,394,432,941,880,326 (4.34·10^38) steps. Step counts
grow as the cube of the number of applications (the tape grows linearly and each application sweeps it), which the
earlier stages fit: 2.15·10^33, 5.66·10^35, 5.65·10^37, 4.34·10^38, 1.81·10^39.

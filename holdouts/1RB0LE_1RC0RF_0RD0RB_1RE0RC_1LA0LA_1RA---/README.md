# 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---

bbchallenge id 70977, a six-state holdout of group G05 (growth class fixed/sqrt). **Open.** The fill sweeps are
proved in Lean (kernel). A jumping simulator, checked against direct simulation, runs 28 cycles (1.06·10^17 steps)
without a halt.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LE |
| B | 1RC | 0RF |
| C | 0RD | 0RB |
| D | 1RE | 0RC |
| E | 1LA | 0LA |
| F | 1RA | --- |

## What it does

**Cycles.** Sample the run at the E-records: state E on a new rightmost cell, reading 0. Cycle n starts at

    P 1^3 0^K 1 E>0

where P is a short prefix and K is the gap: K = 9, 15, 27, 51, 99, 197, 389, 773, 1539, 3069, ..., 798641935
(cycle 28), roughly 3·2^n.

**Fill sweeps** (`lean/Macro.lean`). Inside a cycle the E-records are `L 0^z 1 0 1 1 1 0 (10)^m 1 E>0`, and

    L 0^(z+4) 1 0 1 1 1 0 (10)^m 1 E>0  ->  L 0^z 1 0 1 1 1 0 (10)^(m+4) 1 E>0        4m + 40 steps   (fill)

L is never read. k sweeps take k(4m + 40) + 8k(k − 1) steps (`fills`). So a gap costs about K²/2 steps, and each
cycle is about 4 times longer than the last.

**Passes.** When fewer than 4 zeros are left:
- one pass runs to the left end of the tape and one runs back, about 12·K steps in all;
- they rewrite P and turn `(10)^m` into the next gap, K' = 2K − c. Here c is small (3, 3, 3, 1, 5, 5, 7, 9, 11, 13, ...)
  at first and grows with the prefix later (12127 at cycle 28).

Example, cycle 8 → 9:

    1^2 0^3 1^3 0^5 1^3 0 1^3 0^3 1^3 0 1^3 0 1^3 0 1^3 0^5 1^3 0^11 | 1^3 0^773
    1^2 0^3 1^3 0^3 1^3 0^5 1^3 0 1^3 0 1 0 1^5 0 1^3 0^5 1^3 0^5 1^3 0^15 | 1^3 0^1539

**The prefix.** It alternates between two head forms (`1^2 0^3 1^3 0^3 1^3 0^5 1^3 0 1^3 0 1 0 1^5 ...` and
`1^2 0^3 1^3 0^5 1^3 0 1^3 0^3 1^3 0 1^3 0 1^3 0 1^3 ...`), and its tail holds gaps that grow from cycle to cycle.
The last four zero-runs at each cycle:

| cycle | K | last zero-runs of P | P length |
|---|---|---|---|
| 13 | 24461 | 1, 5, 5, 89 | 147 |
| 16 | 195273 | 1, 5, 1, 295 | 377 |
| 20 | 3121037 | 11, 1, 43, 1523 | 1645 |
| 24 | 49920115 | 7, 55, 215, 7383 | 7727 |
| 28 | 798641935 | 5, 313, 711, 36103 | 37199 |

The largest grows by about 1.48 per cycle, the next ones by 1.36 to 1.5. New gaps appear and older ones merge
(e.g. `0^27 1^3 0^5 1^3 0^33` at cycle 12 becomes `0^89` at cycle 13). Overall it is a hierarchy of counters at
different rates, much like a nested bouncer.

**Where it could halt.** F is entered only by B reading 1, and F1 is the halting transition, so it halts exactly on
`B>1 1`. The fill sweeps never get there: `fill` proves the sweep completes. A halt would have to come during the
passes over the prefix.

## Status and evidence

**Lean, kernel only**:
- `fill_raw` (`lean/Gadgets.lean`, by `py/gen_gadgets.py` with `bbtools.symtm.prove`);
- `fill`, `fills`, `fcost`, `fcost_23` (`lean/Macro.lean`);
- `fsteps3224` and `reach3224`: blank tape reaches `fcfg 95 2 P5` in 3,224 steps;
- `reach_fill_end`: 23 sweeps later, `fcfg 3 94 P5`.

- `mod_four` (`lean/CycleMap.lean`): the mod 4 rule for one cycle, for every left word; `lift`, `map5`, `reach15`
  (see "The mod 4 rule in Lean" below);
- `gap_trip`, `gap_law`, `stay0`, `stay2` (`lean/Walls.lean`): the same rule for long gaps inside the word (see "Long gaps are walls");
- `way_back`, `after_trip`, `never_halts` (`lean/WayBack.lean`): only a trip into the first word can halt (see "The way back cannot halt");
- `far_back` (`lean/GapBound.lean`): a long gap is safe from a short stretch behind it (see "How far the head can come back");
- `blocks_needed` (`lean/BlockCount.lean`): a return through a long gap needs many blocks behind it, however long they are (same section);
- `run_fitted`, `long_block_safe` (`lean/Fitted.lean`): every block the head runs over before a halt is fitted to what comes after it (same section);
- `turn_join`, `sweep_join`, `sweeps_join` (`lean/Short.lean`) and `left_table` (`lean/LeftTable.lean`): see "A gap that is too short".

**Lean, native_decide**: `blank_runs_native`, no halt in 10^7 steps (`lean/Blank.lean`).

**Computed (trusted)**:
- `c/cyc17.c` simulates directly. At each fill record with at least 12 zeros left, it rewrites all sweeps but the last
  two in one go and adds k(4m + 40) + 8k(k − 1) steps.
- With `nojump` it is a plain simulator. Through cycle 12 (25,164,855 steps) the cycle starts agree exactly: step,
  K and the whole prefix.
- `./cyc17 1500000000 60`: 28 cycles with no halt, 106,309,693,328,363,073 steps. The last cycle has
  K = 798,641,935, and 9.99·10^9 steps were simulated directly. It then ran out of its tape array.

**Heuristic**: the growth rates above. **Open**: the prefix dynamics, and so the question.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---/lean/check.sh
python3 holdouts/1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---/py/gen_gadgets.py
gcc -O2 -o cyc17 holdouts/1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---/c/cyc17.c
./cyc17 2000000 12 nojump; ./cyc17 2000000 12     # same C lines
./cyc17 1500000000 60                            # 28 cycles, ~2 min, 1.5 GB
python3 holdouts/1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---/py/check_map.py far 60   # the laws of the cycle map and the 209 words, 3 minutes
python3 holdouts/1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---/py/check_walls.py   # the rule for gaps inside the word, 10 seconds
python3 holdouts/1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---/py/way_back.py   # the 374 cases of the way back, 2 seconds
python3 holdouts/1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---/py/gap_bound.py   # the 834 weighted cases behind the bound for returns, 1 second
python3 holdouts/1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---/py/block_count.py   # the 2,786 weighted cases that count blocks, 2 seconds
python3 holdouts/1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---/py/block_rows.py   # the exact rule for rows of blocks, 10 seconds
g++ -O2 -pthread -o leftparts holdouts/1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---/c/leftparts.cpp && ./leftparts test && ./leftparts 3000   # 693,470 left parts, no halt, 10 seconds
python3 holdouts/1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---/py/no_cut_works.py 65 67 5 3 5 1 5 3 3 1 7 1 7 7 3 5 3 1 5   # no table with cut 65, 15 seconds
holdouts/1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---/lean/check_table.sh          # the 83 words, 3 minutes
g++ -O2 -o exactcycles holdouts/1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---/c/exactcycles.cpp -lgmpxx -lgmp && ./exactcycles 125000 5000   # 10 minutes
```

## Layout

| path | what it is |
|---|---|
| `lean/Machine.lean`, `lean/Blank.lean` | the machine and bounded runs (generated) |
| `lean/Gadgets.lean` | the fill sweep as the symbolic run writes it (generated) |
| `lean/Macro.lean` | `fcfg`, `fill`, `fills`, the reach from blank tape |
| `lean/CycleMap.lean` | one cycle as a map: the mod 4 rule, and the run from blank tape to cycle 15 by it |
| `lean/Walls.lean` | long gaps inside the word: each part to the left goes through a cycle of its own |
| `lean/Short.lean` | a gap too short for its left neighbour: three blocks join into one |
| `lean/WayBack.lean` | the way back over any blocks: closed list of 374 cases without a halt |
| `py/way_back.py` | finds that list, compares it with the Lean file and tests it on random runs |
| `lean/GapBound.lean` | how far the head can come back into a gap: closed list of 834 cases with weights |
| `lean/BlockTable.lean`, `lean/BlockCount.lean` | the same with only the pairs `00` between the blocks counted: list of 2,786 cases, and the induction (in `check_table.sh`) |
| `lean/Fitted.lean` | every block passed before a halt is fitted to what comes after it (in `check_table.sh`) |
| `py/block_rows.py` | tests the exact rule for when a block stops the head |
| `py/block_count.py` | finds that list and compares it with the Lean file |
| `py/gap_bound.py` | finds that list, compares it with the Lean file and tests the bound on rows of blocks |
| `lean/LeftTable.lean`, `lean/check_table.sh` | the closed table of 83 words for the leftmost word (3 minutes) |
| `py/left_words.py` | finds the 83 words |
| `c/exactcycles.cpp` | the run cycle by cycle, exact, gaps as big numbers |
| `c/randomgaps.cpp` | the same with random remainders, and forced coincidences |
| `c/capclosure.cpp` | search for a closed table of whole tapes, long gaps and blocks known only by parity |
| `c/chains.cpp` | one cycle on random chains of islands behind a long gap; counts halts |
| `py/no_cut_works.py` | builds the tape that shows why such a table must contain a halt |
| `c/leftparts.cpp` | complete lists of the left parts of the tape up to the first gap of B zeros |
| `c/wayback.cpp` | the way back over random blocks behind two long gaps; counts halts |
| `py/check_walls.py` | compares that rule with cell-by-cell runs and with the machine's own run |
| `py/gen_gadgets.py` | writes `lean/Gadgets.lean` |
| `c/cyc17.c` | simulator with the fill jump; prints every cycle start |
| `c/cyclemap.c` | one cycle from a given P and K |
| `c/pairsused.cpp` | how many pairs one cycle uses up, on random words |
| `c/freegaps.c` | many cycles with random gap remainders; counts halts and different words |
| `py/check_map.py` | checks the laws of the cycle map |

## The cycle as a map on a short word (25 December 2026)

Write a cycle start as `P 0^K 1 E>0`, where P now includes the last `1^3`. The first two points are now proved (next two sections); the rest is computed or observed.

* **The long gap can be forgotten.** The next word P' depends only on P and K mod 4, and K' = 2K + c with c set by the same data. Checked for
  1,200 words P with both odd remainders and three gaps each: 2,400 of 2,400 (in one of them two cycles are counted, because the start
  between them has no `1^3` before the gap). K has to be long compared with P: the gaps tried are 2|P| + 160 and more. From blank tape, 16 cycles predicted
  this way with a short gap all agree with `c/cyc17.c`.
* **The same one level down.** Let P = `A 0^g 1^3` with g large (65 to 103 tried). The next word before that gap depends only on A, K mod 4 and g mod 8, and
  the gap becomes 3g/2 + c: 1,392 of 1,392 cases. So the inner gaps grow by 3/2 per cycle, and their remainders come from a 3/2 map, like the bits of a coin.
* **Few islands.** Read P after its first 5 cells in pairs of cells: only `11`, `10`, `00` occur at cycle starts. In about 210,000 cycle starts the stretches
  without `00` were of about 18 kinds (`1110`, `11101110`, `1011111011101110`, ...), and no new ones came.
* **A finite left end.** `c/freegaps.c` runs cycles and gives every gap of 33 or more zeros a new random odd length each time. In 5.9 million cycles
  there was **no halt**, and the word before the first large gap took only **209 values**, nearly all of them seen in the first few thousand cycles.
  Another 2.7 million cycles with new lengths for gaps of 17 or more had no halt either.
  In the machine's own run (accelerated, 2,042 cycles, 10^1233 steps) every cycle after the fifth has one of these words there.
* The words between later large gaps are not known to be finite in number: 806 different ones after 512,000 cycles, and still about a quarter more with each doubling.
* **Other starting tapes** do halt: about 1% of random tapes of 30 cells (within 10^5 steps), and up to 1% of tapes made by joining two real words P at a
  random cell. Joined at large gaps, none of about 23,000 halted.

**What this suggests.** The machine probably never halts, and the reason would be a finite table: large gaps act as walls, and what stands between
two walls moves through a table that does not depend on the lengths. This is a heuristic.

**Tried and failed.** A closure with the tape right of the head kept exactly (as a pushdown stack) and the tape left of it cut at the
last gap of G or more zeros, with counts of `10` capped, reaches a halt for G = 6 to 41. The abstract paths leave a long gap or a long run of `10` after
far fewer cells than were put there. With K short compared with P the laws above fail too, so the caps would have to be longer than
the words between the gaps (up to 160 cells); that was not tried, because the table would be far larger.

## The mod 4 rule in Lean (25 December 2026)

`lean/CycleMap.lean`, kernel only. Write `start K P` for `P 0^K 1 E>0`, with P any finite word.

* **`mod_four`.** For every word P and every remainder of K mod 4, one of three things holds:
  1. there are K0, K1 and P' such that `start (K0 + 4j) P` reaches `start (K1 + 8j) P'` for every j. So P' depends only on P and K mod 4,
     and K' = 2K + c;
  2. the machine halts from `start (K0 + 4j) P` for every j;
  3. however many steps N are allowed, every long enough gap is still inside the cycle after N steps.
* **Why it holds.** The fill sweeps leave fewer than four zeros of the gap, whatever K was, and a run of pairs `(10)^a 1` to the right. When the
  head comes to the pairs, there are three possibilities. In state D it turns them all into zeros, and the next cycle starts. In state C it runs over them
  and comes back, with one pair more. In the other states it uses up one pair. None of this depends on how many pairs there are,
  so the run with the pairs only counted (`srun`) is the same for all larger numbers.
* **How long is long?** Only the pairs used up matter. `lift` needs one symbolic run that ends, and then covers every longer gap of the same
  remainder. For the word of cycle 5, `map5` gives the rule for every K ≥ 4: K' = 2K + 9, 2K − 1, 2K + 1, 2K − 1 for K = 0, 1, 2, 3 mod 4, with four
  different new words. In a C++ copy of the symbolic run (`c/pairsused.cpp`), 20,000 random words of 300 cells never used up more than 20 pairs, and 95% of them used none.
* **`reach15`.** Applying the rule ten times follows the run from blank tape from cycle 5 to cycle 15 (K = 97,687, a word of 270 cells), more than
  1.59·10^9 steps, in the kernel. K and the length agree with `c/cyc17.c`, which counts 1,594,521,566 steps there.
* The rule counts every start `P 0^K 1 E>0`, also when P does not end in `1^3`. `c/cyclemap.c` skips such starts and
  then reports two cycles as one; that is the one exception in the tests above.

Case 2 is not empty: words that halt exist (0.4% of the random words of 100 or 300 cells). Case 3 seems to happen when P has too few 1s to stop the fill sweeps,
for example for the empty word (computed, not proved).

## Long gaps are walls (Lean, 25 December 2026)

`lean/Walls.lean`, kernel only. Let the word end in a long gap and an island: `P = A 0^g 1^3`, with A any finite word.

* **`gap_law`.** Take K = 1 or 3 mod 4 (K was odd at every start of the run that we looked at). The head fills the gap `0^g` as it fills the big one, four zeros
  per sweep. A sweep makes three new pairs there and uses up one pair of the block to its right. When s < 4 zeros are left,
  the head works on A **exactly as if A stood alone in front of a big gap with that remainder**. So the next start is

      A' 0^(2p) 1^3 0^(2m+3) 1 E>0,   g = s + 4k + c,   p + 1 = n1 + (b + 3k - n0),   m = 2 + 4i - t - k,   K = r + 4 + 4i,

  where A', n1 and t come from one finite run for A with n0 pairs, and (c, b) is (2, 2) for r = 1 and (10, 7) for r = 3. In short: A' is the word the mod 4
  rule gives for A and remainder s, g' is about 3g/2, and K' is about 2K - g/2. The gap has to leave enough pairs for A (n0 <= b + 3k), and
  the big gap enough for the sweeps (k + t <= 2 + 4i).
* **Any number of gaps.** `gap_trip` has the same form in its hypothesis and its conclusion, so it can be used again for
  `A 0^g1 1^3 0^g2 1^3 ...`: one finite run for the leftmost word A decides the shape, and the gaps follow from their lengths.
* **K even** (`stay0`, `stay2`): the head turns in the gap, and nothing left of the last three zeros is touched. `Z 0^3 1^3` becomes
  `Z 1^2 0^3 1^3` or `Z 1^2 0 1^3`, and the gap K' gets the remaining zeros.
* **Check.** `py/check_walls.py`: 300 of 300 random words with one to three gaps agree with cell-by-cell runs. In the machine's own run, all 15 cycles from 10 to 24
  have the form `A 0^g1 1^3 ... 0^gj 1^3` with gaps of 19 or more. A has 46 to 84 cells there, and running only A gives the next start, word and gap, every time.

In that part of the run the word is therefore a short word A and a list of numbers. For example, cycle 24 is A (64 cells) with gaps 55, 215, 7383 and K = 49,920,115.

## A gap that is too short (25 December 2026)

Each gap pays for the sweeps in the gap to its left, one pair per four zeros. If the left gap is more than about three times as long, the block runs out.

* **The rule** (`sweep_join`, `sweeps_join` in `lean/Short.lean`, kernel). The next sweep then joins three blocks into one: the front block with n pairs, the
  empty one, and the block after it with m pairs become a single block of n + 4 + m pairs. The sweeps go on, now paid by the block after that. So the short
  gap and one island disappear.
* **An exact and fast simulator.** With this rule a cycle costs only a few steps per gap, however long the gaps are. `c/exactcycles.cpp` starts at
  cycle 5 and keeps the gaps as big numbers. It agrees with `c/cyc17.c` in K and the whole word at all 23 starts from cycle 5 to 27.
  It ran **125,000 cycles, more than 10^75,000 steps, with no halt** (the old record for this machine was 10^5,835). K roughly doubles per cycle and
  a cycle takes at least K^2/8 steps. At the end the word had 1,507 gaps of 16 or more zeros, and 8,769 joins had happened.
* **The leftmost word has a closed table** (`left_table` in `lean/LeftTable.lean`, kernel). Let A be the word before the first long gap. There are 83 words such that a
  trip from any of them, with 1 or 3 zeros left, ends, and leaves one of the 83 again (then only zeros, or at least 13 zeros and a rest). The trip uses up at most 6
  pairs. So nothing goes wrong at the left end while the first gap stays odd and long enough. This replaces the 209 words found by random runs.
* **The rest of the tape is not covered.** It would halt if B met `1 1` in one of the islands further right. `c/randomgaps.cpp` follows the
  left part with random remainders: no halt in 10 million cycles from two starts, and only 32 islands between gaps of 16 or more, all found in the first 20,000 cycles. When it forces
  rare coincidences (a block left with 0 to 8 pairs, 154,000 times in 2 million cycles), new islands keep coming (260), but there is still no halt.
* **Tried, not finished.** A search for a finite table of everything right of the first long gap, with gaps of 5 or 7 and more zeros treated as unknown odd numbers, met no halt
  in up to 8 million cases, but it did not close. The words left of the head took only about 145 patterns. What grew was the part right of the head: after a block of
  exactly 0 pairs the pairs behind it are shifted by one cell, and the search has no block for that. (The next section shows that a cut this short cannot work.)

## Long gaps are not interchangeable (25 December 2026)

The plan was a finite table of tapes in which every gap of at least T zeros is only known by its parity. **For T up to 65 every such table that covers
the machine's own words contains a tape that halts**, so it cannot prove that the machine never halts. All of this is computed, not proved in Lean.

* **The example** (`py/no_cut_works.py`). Cycle 3,084 of the machine's own run starts with a word A of 54 cells and then
  18 islands `111` (and more) with odd gaps of at least 65 zeros. Keep A and these islands, and only change the gaps to
  7,912,364,543, 2,637,454,851, 879,151,619, ..., 555, 187 and 65 zeros, each about three times the next. One cycle later all gaps but the first are used up almost exactly. What is left is one gap of
  11,868,546,813 zeros and behind it a chain of islands with gaps of 1 to 7. A table that only knows "odd, at least 65" cannot tell this gap from one of
  67 zeros. With 67 zeros the machine halts in the next cycle, for both odd remainders of K. That halt was also run cell by cell.
* **Why the machine itself avoids this.** To leave many short gaps in a row, each gap must be about three times its right neighbour. So the first gap is huge
  compared with the whole chain, and it swallows the chain in the next cycle. A proof has to keep this relation between sizes; parities are not enough.
* **The search** (`c/capclosure.cpp`). It keeps the numbers of zeros between the ones left of the head and the lengths of the alternating stretches right of it, so shifted blocks
  are covered. In about 30 settings (3 to 7 numbers on the left, 2 to 5 on the right, cuts 7 to 17 and 6 to 12) none closed. Most met a halt; the larger ones ran out of time or memory
  after up to 24 million cases without one.
* **What seems safe** (`c/chains.cpp`, random words with a first gap of 61 to 459 zeros and up to 40 islands). Only islands `111` with odd gaps of 3 or more: no halt in 1.2 million words.
  With gaps of 1 allowed: 40 halts in 600,000. With islands `1110111` or `10111110111` as well: 37 to 543 halts in 600,000. All need a chain that the first gap cannot swallow.

## One visit per cycle: complete lists up to a gap of B zeros (25 December 2026)

This section uses the sizes of the gaps. Computed, not proved in Lean.

* **How the sizes move.** Up to small constants, a gap g with left neighbour h becomes (3g - h)/2, and the first gap becomes 3g/2. A gap that runs out is swallowed.
* **Where halts come from.** In a cycle the head first goes left over all gaps to the first word, then runs back to the right. When it meets a block of exactly 0 pairs on the way
  back, it turns left for a moment. As long as it does not come back to the first word, no halt was seen: none in more than 10 million random stretches of blocks (`c/wayback.cpp`),
  and in 300,000 random tapes of chains (`leftparts random`) all 161 halts came after a second visit to the first word (5,377 other tapes with a second visit did not halt).
  So the rule wanted is: **the head visits the first word only once per cycle.**
* **A gap of B or more zeros protects itself.** While all gaps to its left are shorter than B, it only grows, because (3g - h)/2 > g for h < g. So the part of the tape left of
  the first gap of at least B zeros depends only on itself and on the remainders of that gap, unless the head comes back over that gap from the right.
* **The lists are complete** (`c/leftparts.cpp`). Start with the machine's own word at cycle 13, keep all smaller gaps exactly, and try both odd remainders in every cycle:

  | B | left parts | halts | second visits | cycles with an empty block |
  |---|---|---|---|---|
  | 13 | 83 | 0 | 0 | 30 |
  | 100 | 979 | 0 | 0 | 212 |
  | 1,000 | 117,687 | 0 | 0 | 14,643 |
  | 3,000 | 693,470 | 0 | 0 | 93,349 |
  | 10,000 | 5,146,772 | 0 | 0 | 690,093 |
  | 30,000 | 35,853,324 | 0 | 0 | 4,475,415 |

  Every list ends, so it covers all remainders, not only those of the real run. All gaps of B or more were odd. In none of the 4,475,415 cases did the head cross even one gap on the way back. It went at most
  15 zeros deep. With the halting tape of `py/no_cut_works.py` the same program does see the second visit, four crossed gaps and the halt.
* **What is missing.** The rule for all B. A halt would now need the head to come back over a gap of 30,000 or more zeros. For that, several neighbouring blocks have to be used up almost exactly in the same cycle,
  each gap being about three times the next. Sizes alone do not forbid this, so a proof would have to use which numbers can occur.
  Heuristic: the number of left parts grows like B^1.7, while each such coincidence should have a chance of order 1/B. So three or more at once should become rarer and rarer, and
  probably never happen. This is a guess, not a proof.

## The way back cannot halt (Lean, 25 December 2026)

`lean/WayBack.lean`, kernel only. After its trip into the first word the head runs back to the right in state D, over blocks `(10)^b 00 (10)^b' 00 ...`.

* **The theorem** (`after_trip`). Let the head stand in state D in front of at least 2 pairs, with any word P to its left and any blocks after that, of any sizes and in any number.
  If the machine halts from there, then the head came back to P first (it stood at most four cells away from it). `way_back` says the same for any tape on the left and
  any sequence of pairs `10` and `00` on the right, also an endless one. It also covers all later cycles, as long as the head stays away from P.
* **So a halt can only happen during a trip into the first word.** With blank tape instead of P the machine never halts (`never_halts`).
* **Why it holds.** Read the tape in pairs of cells. The head leaves a pair after at most six steps, and only few patterns of pairs occur near it. Direction, state, two pairs to the left, three to the right
  and one bit (is there a `01` further right?) give a closed list of 374 cases, and none of them halts. Shorter windows do not close.
* **What is left** is the second visit. The first visit of a cycle is covered by `left_table` while the first gap is odd and long enough. A second visit within the same cycle finds the word
  in another phase, and then a halt is possible: the tape of `py/no_cut_works.py` is an example.

**How often do neighbouring blocks run out together?** The head turns left on its way back when it meets an exactly empty block, and in the tests it came back over a whole gap only when several neighbouring blocks had run out. `c/leftparts.cpp` now counts them, over
the complete lists of the section before (computed; empty when the way back starts):

| B | 1 empty block | 2, apart | 2 in a row | 3, all apart | 3, two of them in a row | 3 in a row, or 4 |
|---|---|---|---|---|---|---|
| 100 | 182 | 27 | 3 | 0 | 0 | 0 |
| 1,000 | 12,070 | 2,281 | 289 | 3 | 0 | 0 |
| 3,000 | 76,525 | 13,554 | 3,258 | 9 | 3 | 0 |
| 10,000 | 584,057 | 96,024 | 10,000 | 9 | 3 | 0 |
| 30,000 | 3,770,310 | 628,923 | 76,151 | 27 | 4 | 0 |

The number of parts grows sevenfold from each of the last bounds to the next. Three empty blocks in one cycle stay very rare (12 cases, then 31), and three in a row never occurred. See "What stops the head in the complete lists"
below for the block that stops the head there.

## How far the head can come back (26 December 2026)

A halt needs the head to come back to the first word, so it has to cross the first gap from the right. This section bounds such returns. Lengths are in pairs of cells.

* **The theorem** (`far_back` in `lean/GapBound.lean`, kernel only). Let the head stand in state D behind a gap of G + 2 pairs `00`, with any tape before the gap and any pairs `10` and `00`
  to the right. If the machine halts from there, the head first used up the whole gap, and before that it touched T pairs on its right with **2G <= 7T + 15**.
  So a gap of 10,000 zeros can only be crossed after the head has touched more than 1,400 pairs behind it. What happens in a shorter stretch cannot hurt.
* **Why it holds.** `py/gap_bound.py` gives each pair a label (gap, first two pairs behind it, the unbroken `10`s after them, the rest) and a weight, and each of 834 cases a height. In every step the
  sum of the weights and the height does not go down. A pair of the gap counts 2, touched pairs right of the head at most 0, untouched ones at least -7. With wider windows (4 pairs on each
  side, 4,183 cases) the same method gives about 3T instead of 3.5T. In all tests the true factor was at most 2.
* **How many blocks must run out?** (computed) The deepest returns found behind rows of k blocks, before a long block:

  | k | deepest return | blocks |
  |---|---|---|
  | 1 | 2 | 0 |
  | 2 | 8 | 0, 3 |
  | 3 | 26 | 7, 0, 3 |
  | 4 | 78 | 25, 7, 0, 3 |
  | 5 | 234 | 77, 25, 7, 0, 3 |
  | 6 | 702 | 233, 77, 25, 7, 0, 3 |

  So each further block allows about three times as much. All blocks up to size 12 were tried for k <= 5; the larger ones come from a search that builds longer rows from shorter ones. In that search a block
  at least as long as the return from behind it always stopped the head at once. If this pattern goes on, a gap of 10,000 zeros (5,000 pairs) needs at least eight blocks behind it,
  each fitted to the ones after it. In the complete lists up to that size at most two neighbouring blocks run out together, and the head went back at most 8 pairs.
* **Many blocks are needed** (`blocks_needed` in `lean/BlockCount.lean`, kernel only, 27 December 2026). Long blocks do not help. Let the head stand in state D behind a gap of G pairs `00`, with G + 2 >= 6 * 10^m.
  If the machine halts from there, then at some time the head stands at an untouched pair with at least m pairs `00` of the right side behind it. These are the pairs that separate the blocks.
  So a gap of 12,000 zeros needs three of them, and every factor of 10 needs one more. The proof has three parts:
  - A list of 2,786 weighted cases (`lean/BlockTable.lean`, `py/block_count.py`) in which only two things cost anything: a separating pair costs 14, and a pair `10` costs 9 if the head runs over it in state C or D.
  - In both states the head runs through the whole rest of the block. State D leaves a gap of that length. State C first turns the pairs into `01`, and soon after that the head runs over the same pairs in state D (`run_c`).
  - So a long run gives a new long gap that protects itself, by induction. If all runs are short, the costs are too small for the first gap.

  The true factor seems to be 3 instead of 10 (table above).
* **Every block must be fitted** (`run_fitted` in `lean/Fitted.lean`, kernel only, 27 December 2026). Whenever the head runs over j pairs `10` in state C or D and the machine halts later, the head gets at least t untouched pairs
  further, with **2j <= 7t + 26**. This holds for every run on the way, not only for the first gap. So a block that is long compared with everything the head still reaches behind it rules out a halt (`long_block_safe`).
* **The exact rule** (`py/block_rows.py`, computed). Call the return of a row of blocks the number of pairs the head comes back into a long gap in front of it. A new first block b stops the head if and only if b is at least the
  return of the row behind it; the return is then 1. No exception in 200,000 random rows. In all of them the return was at most twice the number of pairs behind the gap, which is the sharp form of 7/2 in `far_back`.
* **What is left.** All these theorems allow a return when the blocks behind the gap fit together. They have to be combined with the way the gaps change from cycle to cycle.

## What stops the head in the complete lists (27 December 2026)

Computed with `c/leftparts.cpp`, not proved in Lean. The sizes alone do not forbid a row in which every gap is three times the next: the lists up to 10,000 zeros contain the neighbouring gaps 4,849, 1,655 and 579.
So the program now looks at every stretch of blocks from which the head comes back, and at the next block to the left, which stops the head if it is at least as long as the return.
Two stretches are different if the stretch, a block to its left or a block to its right (up to the first one of 300 or more pairs) differs.

* **The next block stopped the head every time.** The return was 8 pairs in six stretches (blocks 16, 0, 3 and 34 or 35, all with small gaps) and 2 pairs in all others. No longer return occurred.
* The table counts the stretches with a return of 2 by the size of the next block, in pairs:

  | B | 2 to 5 | 6 to 17 | 18 to 53 | 54 to 161 | 162 to 485 | 486 to 1,457 | more | all |
  |---|---|---|---|---|---|---|---|---|
  | 1,000 | 213 | 1,753 | 27 | 58 | 114 | 113 | 0 | 2,278 |
  | 3,000 | 213 | 1,753 | 29 | 67 | 158 | 383 | 145 | 2,748 |
  | 10,000 | 213 | 1,753 | 29 | 73 | 164 | 411 | 905 | 3,548 |
  | 30,000 | 213 | 1,753 | 29 | 73 | 164 | 411 | 2,430 | 5,073 |

* **The columns fill up.** Tripling B from 10,000 to 30,000 added 1,525 stretches, and all of them have a next block of at least 1,458 pairs. So a larger B seems to add only stretches with a much longer guard, while the return
  stays at 2. This is evidence that the head never comes back over a long gap, not a proof. A part of the effect comes from the bound itself: for gaps z, h, g in a row with h = 3g the next block has about (3h - z)/4 pairs,
  and z stays below B in the list, so a short next block needs h below about B/3.
* **No rule of sizes keeps the next block long.** It fails to stop the head only if z is about 3h and h about 3g at the same time. The last lines of the program count the used-up pairs h, g and give the largest z/h (B = 30,000):

  | h | cases | z/h at least 2 | largest z/h | gaps z, h, g |
  |---|---|---|---|---|
  | below 300 | 77 | 0 | 1.111 | 319, 287, 95 |
  | 300 to 899 | 191 | 23 | 2.638 | 1005, 381, 127 |
  | 900 to 2,699 | 480 | 17 | 2.560 | 2373, 927, 309 |
  | 2,700 to 8,099 | 663 | 11 | 2.822 | 8509, 3015, 1005 |

  Larger h are not complete, because z would have to be above 30,000. In the closest case the next block still had 134 pairs, where 2 are enough. The ratio does not stay away from 3, so an inequality between the sizes will not prove it.
  What helps is that the chance of an exact hit falls. If the ratios near 3 were spread evenly, the rows of the table would give about 0.3, 0.2 and 0.02 cases with a failing block (heuristic). One failing block is also
  far from a halt: the head would then need a fitted block at every further level.
* **Correction.** The program used to measure some returns too short, because it left out zeros that already stood in front of a used-up block. The deepest return is 15 zeros, not 10. Whether a whole gap is crossed was counted in
  another way and is not affected.

## For later

- **Exclude three gaps in ratio 9 : 3 : 1.** The next block stops the head unless three neighbouring gaps are almost exactly in this ratio. Sizes alone allow it, so look for an arithmetic reason, or for a bound that adds up the chances
  over all cycles.
- **The sharp factor.** `run_fitted` has the factor 7/2 where the tests show 2, and `blocks_needed` has 10 where they show 3. Prove the sharp factors, and
  write the condition as inequalities between the block sizes. Then compare it with the block sizes that the gaps g' = (3g - h)/2 can produce.
- **Which numbers can occur?** The gaps follow g' = (3g - h)/2 plus a constant from a short list. Look for a reason modulo powers of 3 why three neighbouring gaps never run out together.

## Remainder classes (family survey)

- **Rounds between end events, by remainder class** (trusted). Sample the run whenever the head is in state A reading 0 with only 0s to its left. Read rightwards from the head, the tape is then `A U^m B`: one long periodic block between two short context words. For each class (A, U, B, m modulo 1 or 2 (the smallest modulus that works for the context)) the next sample is simulated for six values of m and extended as an affine map of m (with a cubic step count). Along the direct run from blank tape to 3·10^9 steps (24 events) the class map predicts the next event in all 15 rounds it applies to. This is an extrapolation checked by computation, not a proof. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA--- L A 0 check 3e9`
- **No halting class among 785 contexts** (heuristic). Breadth first from the starting context, with every remainder at every context (whether or not the numbers can really produce that sequence of remainders, and only for m large compared with the contexts): 785 contexts expanded, 785 found, to depth 23. None of them halts; the search is not complete (the set of contexts keeps growing), and it says nothing about a halt that needs a context as long as the block itself. 355 contexts longer than 300 cells were not expanded. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA--- L A 0 bfs 785`

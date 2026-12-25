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
```

## Layout

| path | what it is |
|---|---|
| `lean/Machine.lean`, `lean/Blank.lean` | the machine and bounded runs (generated) |
| `lean/Gadgets.lean` | the fill sweep as the symbolic run writes it (generated) |
| `lean/Macro.lean` | `fcfg`, `fill`, `fills`, the reach from blank tape |
| `py/gen_gadgets.py` | writes `lean/Gadgets.lean` |
| `c/cyc17.c` | simulator with the fill jump; prints every cycle start |
| `c/cyclemap.c` | one cycle from a given P and K |
| `c/freegaps.c` | many cycles with random gap remainders; counts halts and different words |
| `py/check_map.py` | checks the laws of the cycle map |

## The cycle as a map on a short word (25 December 2026)

Write a cycle start as `P 0^K 1 E>0`, where P now includes the last `1^3`. Everything here is computed or observed, not proved.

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

## For later

- **Prove the first law**: P' and c from P and K mod 4, for a given P and every long K. For one P this is a symbolic run (`fills` for the gap, then one pass).
- **Then the walls**: show that one cycle acts on each stretch between large gaps separately, passing a finite message to the next one. If the
  stretches between later gaps are finite in number as well, that is a proof that the machine never halts.

## Remainder classes (family survey)

- **Rounds between end events, by remainder class** (trusted). Sample the run whenever the head is in state A reading 0 with only 0s to its left. Read rightwards from the head, the tape is then `A U^m B`: one long periodic block between two short context words. For each class (A, U, B, m modulo 1 or 2 (the smallest modulus that works for the context)) the next sample is simulated for six values of m and extended as an affine map of m (with a cubic step count). Along the direct run from blank tape to 3·10^9 steps (24 events) the class map predicts the next event in all 15 rounds it applies to. This is an extrapolation checked by computation, not a proof. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA--- L A 0 check 3e9`
- **No halting class among 785 contexts** (heuristic). Breadth first from the starting context, with every remainder at every context (whether or not the numbers can really produce that sequence of remainders, and only for m large compared with the contexts): 785 contexts expanded, 785 found, to depth 23. None of them halts; the search is not complete (the set of contexts keeps growing), and it says nothing about a halt that needs a context as long as the block itself. 355 contexts longer than 300 cells were not expanded. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA--- L A 0 bfs 785`

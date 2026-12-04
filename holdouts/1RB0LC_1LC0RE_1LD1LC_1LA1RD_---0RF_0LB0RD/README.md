# 1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD

bbchallenge id 100296.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1LC | 0RE |
| C | 1LD | 1LC |
| D | 1LA | 1RD |
| E | --- | 0RF |
| F | 0LB | 0RD |

## Status

**Open, reduced (trusted) to an arithmetic iteration** (4 December 2026, section "The carry waves" below): it halts
exactly when a carry wave leaves the tape carrying 2^t - 2. This is the mirror image of the proved reduction of
[`1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF`](../1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF/README.md).

## What it does

At every moment the head, in state A, is at the left end of the tape (12,927 times in the first 10^9 steps), the tape
is a list of blocks of 1s separated by single 0s: `A>0 1^a1 0 1^a2 ... 0 1^ak`, or the same with the head on the first
1 (`gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD 1000000000 at A L 50000000`). For example, step 1,095: `A>0 1^3 0 1^6 0 1^11 0 1^21 0 1^5`.

The first two blocks run through a short cycle (with the head on a 0, the first block is 2, 4, 5, 3, 2, ...), and each cycle changes the blocks
further right; now and then a change carries through and rewrites the tail of the list (step 1,919:
`3 6 12 44 5`; step 4,022: `2 4 8 26 18 15`). It behaves like a counter whose digits are blocks of growing, irregular sizes.
At step 809,445,816 the list has 17 blocks, `5 9 10 20 60 ... 8967 763`.

## The carry waves (4 December 2026)

Found with the carry screen `tools/py/bbtools/levgram.py` (this machine has the deepest carries of the 493 open
holdouts; `holdouts/recent-proofs/followup/levgram.md`), then fitted on the run. `py/model.py` holds the map.

A *cycle start* is a left-end visit `A>0 1^2 0 1^x 0 1^d2 0 ... 0 1^dk`; write the digits D = [x, d2, ..., dk].

* Three visits move the low digit 2 -> 4 -> 5 while x -> x+1 -> x+3.
* Then a **carry wave** runs right from that digit with value a = x + 4, and after it a second wave from the new
  first digit, with a equal to that digit. Then the next cycle starts.
* A wave with value a, whose next digit is z (z = 0 past the last digit), zigzags inside the digit moving two cells
  per pass, one to each side, and then:
  * a **even**: it leaves a/2 + 1 and goes on to the next digit with value z + a/2 - 1;
  * a **odd**, a = 2j + 1: it leaves j + 4, the next digit becomes z + j + 1, and the wave stops; the head runs back.
* Past the last digit an even a <= 2 halts the machine. So a wave that leaves the tape with value a keeps halving
  (a -> a/2 - 1) while a is even, writing new digits, and **the machine halts exactly when a = 2^t - 2**.

This is [`1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF`](../1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF/README.md) seen in a
mirror with odd and even exchanged: there the wave runs left, goes on through odd values, stops at even ones, and the
machine halts when 2^t - 1 reaches the left end. There the reduction is proved in Lean (`halts_iff`); here it is
checked, not proved.

Evidence (trusted, Python):

| check | result |
|---|---|
| `python3 py/model.py check 1e9` | all 2,583 cycle starts of a direct run of 10^9 steps agree with the map |
| `python3 py/model.py halts 300` | from `A>0 1^3 0 1^y` (one wave of value y reaching the end) the machine halts before the head returns to the left end exactly when y + 2 is a power of two, for all y <= 300 |
| `python3 py/model.py run 1e7` | no halt in 10^7 cycles from the cycle start of step 544; 12 waves left the tape, the last with a 26-bit value; a + 2 never had more than 5 trailing zero bits |

Next steps: the step count of each cycle (to turn cycles into steps), a memoized deep run like the twin's
`py/fast.py`, and the Lean reduction, which can follow the twin's `lean/Wave.lean` with this machine's own rules.

## Results

- `tools/c/tmrun.c` as above: the block-list shape at every left-end visit in state A (trusted).
- Lean (`lean/Blank.lean`): no halt in 10^7 steps; C (`tools/c/triage.c`): none in 10^9.

## First look

Growth class **fixed/sqrt** (left: sqrt, exponent 0.484; right: fixed,
exponent 0.012). After 1,000,000,000 steps: 31,044 cells visited (26,214 left of the
start, 17 right), 31,010 ones.

- left, step 765,789,609: `C>0 1 0 1^5 0 1^7 0 1^18 0 1^34 0 1^71 0 1^82 0 1^114 0 1^304 0 1^1012 0 1^1186 0 1^2167 0 1^3201 0 1^4736 0 1^4316 0 1^8967 0 1^763`
- left, step 802,190,534: `C>0 0 1^4 0 1^8 0 1^28 0 1^30 0 1^33 0 1^106 0 1^167 0 1^615 0 1^910 0 1^1649 0 1^1908 0 1^2557 0 1^7290 0 1^4316 0 1^8967 0 1^763`

## Pages

- [`pages/holdouts/1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD/explainer.html`](../../pages/holdouts/1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD/explainer.html)
- [`pages/holdouts/1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD/proof-status.html`](../../pages/holdouts/1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD/lean/check.sh
```

## Accelerated run

Trusted computation: `tools/c/rleaccel.cpp` (compiled port of `tools/py/bbtools/rleaccel.py`, checked against it by
`tools/tests/test_rleaccel_cpp.py`), blocks of 1, runs from blank tape without a halt to 1.44·10^18 machine steps (exact; tape:
1,520,453,011 cells). It ran about 30 minutes, resumed from a checkpoint after interruptions, so its macro count
(18,200,000,000) differs from an uninterrupted run's. Command: `g++ -O2 -o rleaccel tools/c/rleaccel.cpp && timeout 1800 ./rleaccel 1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD 1 1000000000000000 run.ck 300`.

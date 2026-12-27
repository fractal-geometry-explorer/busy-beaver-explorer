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

**Open, reduced (kernel) to an arithmetic iteration** (4 December 2026, section "The carry waves" below; no
halt in 10^15 cycles of the map, halting odds about 4·10^-17, section "Deep run and halting odds"): Lean
proves (`lean/Wave.lean`, `halts_iff`) that it halts exactly when a digit iteration reaches `none`, i.e. when a
carry wave leaves the tape carrying 2^t - 2. This is the mirror image of the proved reduction of
[`1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF`](../1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF/README.md).

**No halt in the first 10^32 steps** (native, 27 December 2026, section "Steps and the memoized run in Lean"): the
memoized run of the wave map, written and proved in Lean, counts at least 1.386·10^32 steps in its first 1.02·10^15
cycles.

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
machine halts when 2^t - 1 reaches the left end. Both reductions are proved in Lean (`halts_iff`); see "The Lean
reduction" below.

Evidence (trusted, Python):

| check | result |
|---|---|
| `python3 py/model.py check 1e9` | all 2,583 cycle starts of a direct run of 10^9 steps agree with the map |
| `python3 py/model.py halts 300` | from `A>0 1^3 0 1^y` (one wave of value y reaching the end) the machine halts before the head returns to the left end exactly when y + 2 is a power of two, for all y <= 300 |
| `python3 py/model.py run 1e7` | no halt in 10^7 cycles from the cycle start of step 544; 12 waves left the tape, the last with a 26-bit value; a + 2 never had more than 5 trailing zero bits |

## The Lean reduction (4 December 2026)

`lean/Wave.lean` (by hand, on top of `lean/Rules.lean`, which `py/rules.py` generates with `bbtools.symtm`) proves

    theorem halts_iff : HaltsFromBlank ↔ ∃ k, iter k = none

where `iter 0 = some [4, 6, 8, 5]` (the cycle start at step 544, `start`) and `iter (k+1) = (iter k).bind next`.
Only the standard axioms. The pieces, each for all lengths and any surrounding tape:

| rule | from | to |
|---|---|---|
| `st` | `0^inf A> 0 1 1 0 1^x 0 1^z 0 R` | `0^inf 1 1 0 0 1 0 0 0 D> 1^(x+2) 0 1^z 0 R` (first wave) |
| `zig` | `L 0 1^p 0 0 0 D> 1^(n+2) 0 1^r 0 R` | `L 0 1^(p+1) 0 0 0 D> 1^n 0 1^(r+1) 0 R` |
| `zend0` | `L 0 1^p 0 0 0 D> 0 1^(r+2) 0 1^s 0 R` | `L 0 1^p 0 0 1 0 0 0 D> 1^r 0 1^s 0 R` (slot p closed) |
| `zend1` | `L 0 1^p 0 0 0 D> 1 0 1^r 0 R` | `L C> 0 1^(p+2) 0 1^(r+2) 0 R` (wave stops) |
| `zspec` | `L 0 1^p 0 0 0 D> 0 1 0^inf` | `L 0 1^p 0 C> 0 1 1 0 1 0^inf` (a last digit 1) |
| `retS`, `ret0` | `L 0 1^(q+1) 0 C> 0 1^m 0 R` | `L C> 0 1^q 0 1^(m+2) 0 R` (way back) |
| `e1` | `0^inf C> 0 1 0 1^d 0 R` | `0^inf 1 0 0 0 D> 0 1^d 0 R` (second wave) |
| `e0` | `0^inf C> 0 0 1^m 0 R` | `0^inf A> 0 1 1 0 1^m 0 R` (next cycle) |
| `halt` | `L 0 1^p 0 0 0 D> 0 0^inf` | E reads 0 |

`next` is the composition on digit lists (`wave`, `waveL`, `ret`); the invariant is that every digit but the last is
at least 2 and the last at least 1. `python3 py/model.py lean 2e5` checks that `next` (mirrored in Python) equals the
digit map `cycle` above on 200,000 cycles of the run and 200,000 random lists.

`lean/WaveTwin.lean` (`wave_conj`) proves that one wave here is exactly one wave of
`1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF` with the value shifted by one (a here, a + 1 there): the same digits, and
a halt exactly when the other halts. The cycles around the wave (two waves of values x + 4 and the new first digit
here, one of value x + 61 behind four fixed digits there) and the starting digits differ, so this does not make the
two halting problems equivalent.

Next steps: a memo with shared nodes, to push past the 14th exit (the step count of each cycle is now in Lean, section
"Steps and the memoized run in Lean").

## Deep run and halting odds (7 December 2026)

`py/fast.py` is the mirror's memoized run (`1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF/py/fast.py`) ported to the
two waves per cycle here: the unit is a wave (first wave of a cycle with carry 4, second with carry 0), and
`exit(k, L, ph)`, the effect of the lowest k digits until a wave passes digit k-1, is memoized like Hashlife (bounded
LRU memo, `MEMO` entries). It jumps from one wave that runs beyond the current digits to the next, and it halts
exactly when that wave's value a there has a + 2 a power of two. `python3 py/fast.py check 1.2e7` compares it with
`model.py`, wave by wave, at every such exit up to 1.2·10^7 cycles (8 exits, all equal).

`MEMO=4000000 python3 py/fast.py 200` (about 4 GB; the exits come ever further apart, the 14th after 2 minutes, none
more in the next 25):

| exit | cycles | bits of a | trailing 0s of a + 2 |
|---|---|---|---|
| 1-6 | 6.5 ... 7,198 | 6, 5, 10, 9, 15, 14 | 0, 0, 0, 3, 0, 4 |
| 7-9 | 5.6·10^6, 1.2·10^7, 1.8·10^8 | 26, 25, 27 | 0, 5, 1 |
| 10-12 | 1.4·10^10, 7.0·10^10, 8.0·10^11 | 36, 38, 40 | 0, 4, 3 |
| 13-14 | 1.06·10^14, **1.02·10^15** | 50, 52 | 2, 0 |

So no halt in the first 10^15 cycles (2·10^15 waves). A halt needs a = 2^t - 2 exactly; a b-bit value is that
with chance 2^-(b-1) if its low bits behave like coin flips (the trailing zeros of a + 2 above look geometric, as
the mirror's trailing 1s do). Summed over the 14 exits that gives 0.10 (no halt seen), and with the values gaining
about 3.5 bits per exit, **about 4·10^-17 from here on** (heuristic; the mirror's is below 10^-24 because its run
reached 29 exits). The question is Collatz-like as for the mirror: a proof would have to keep the values that leave
the tape away from 2^t - 2.

## Steps and the memoized run in Lean (27 December 2026)

Three files on top of `lean/Wave.lean` turn the cycle count into steps and jump over cycles the way `py/fast.py` does.
Everything except the final evaluation is checked by the kernel with the standard axioms.

* `lean/Steps.lean`: every piece of a cycle with a lower bound on its steps (`RGe c c' n`: `c` reaches `c'` in at least
  `n` steps). Only the zigzags are counted: `k` zigzags in a digit cost at least `2k(n + k)` steps (`zig` costs
  `2j + 11`), so a wave with `n` ones in a digit costs at least `zc n = 2⌊n/2⌋(⌊n/2⌋ + n mod 2)` there. `nextC` is
  `next` with the cost of the cycle (60 for its start plus the two waves), and `nextC_ge` proves it.
* `lean/Digits.lean`: the wave in digit form, as in `py/model.py` (`fw c D`: a wave arriving with carry `c` at the first
  digit; odd value `a`: the digit becomes `a/2 + 4` and the next gains `a/2 + 1`; even: the digit becomes `a/2 + 1` and
  the wave goes on with carry `a/2 - 1`). `nextC_eq`: a cycle is the wave with carry 4 followed by the wave with
  carry 0, with the same cost.
* `lean/Fast.lean`: the memoized run. `wv c L` is a wave on the lowest digits `L` only; it stops inside them (passing
  an amount on to the next digit) or passes them with a carry. A record (`PR`) says that `n` waves on `L` all stop
  inside `L` except the last, which passes; `PR_full` turns it into `n` waves of the whole list whatever the higher
  digits are. `exM` builds the record of `low ++ [d]` from records of `low` and keeps them in a hash map; `memo_ok`
  proves that the map only ever holds true records (it is cleared when it holds 4,000,000). `evM` jumps from one wave
  that passes all digits to the next, and `steps_ne_of_evM` turns a finished run into a step bound from blank tape.

`lean/BoundFast.lean` (`no_halt_far : steps (10^32) init ≠ none`) runs `evM` over the first 14 waves that pass all
digits with `native_decide`: 2,034,818,867,038,832 waves (1.02·10^15 cycles, the same exits as `py/fast.py`) and at least
138,625,723,615,921,862,694,583,727,978,298 steps. It takes about 6 minutes with compiled code loaded and about 7 GB
of memory:

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD/lean/check_big.sh
```

| exits | waves | steps (lower bound) |
|---|---|---|
| 8 | 23,406,667 | 1.32·10^16 |
| 10 | 28,235,347,469 | 1.89·10^22 |
| 12 | 1,607,378,266,344 | about 10^25 |
| 13 | 211,947,042,051,147 | 1.73·10^30 |
| 14 | 2,034,818,867,038,832 | 1.39·10^32 |

The bound only counts the zigzags, so the true step counts are somewhat larger. The 15th exit is beyond the reach of the
memo (`py/fast.py` found none in 25 more minutes).

## Results

- `tools/c/tmrun.c` as above: the block-list shape at every left-end visit in state A (trusted).
- Lean (`lean/Wave.lean`): `halts_iff`, halting is equivalent to the digit iteration reaching `none` (kernel).
- Lean (`lean/Blank.lean`): no halt in 10^7 steps; C (`tools/c/triage.c`): none in 10^9.
- Lean (`lean/BoundFast.lean`, `no_halt_far`): no halt in 10^32 steps (native; the step counts and the memoized run in
  `lean/Steps.lean`, `lean/Digits.lean`, `lean/Fast.lean` are kernel).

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

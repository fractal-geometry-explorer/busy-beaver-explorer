# 1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE

bbchallenge id 31371. One of the six-state holdouts. Analyzed by hand (group G02).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LA |
| B | 0LC | 0RC |
| C | 1LE | 1RD |
| D | 1RE | 1RC |
| E | 1LF | 0LA |
| F | --- | 1LE |

## What it does

Sample: the head in A at the left end of the tape on a blank cell. The tape is then always

    K(p, q) = 0^inf A> 0 1^p 0 1^q 0^inf

From blank tape: K(0,2) (step 7), K(2,1), K(4,1), K(7,1), K(2,7), K(10,1), K(16,1), K(25,1), K(11,16), K(4,24),
K(30,1), ..., K(241,1), K(119,124), K(58,186), K(273,1), ...

The map (all proved in Lean, with exact step counts):

    p = 2k+3 (odd):  K(p, q) -> K((p-3)/2, q + (p+5)/2)   in 2k^2 + 10k + 13 steps            (K_odd)
    p = 2k+2 (even): K(p, q) -> K(3p/2 + q, 1)            in q(4k+8) + 6k^2 + 22k + 15 steps   (K_even)
    p = 0:           K(0, q+1) -> K(2, q)                 in 7 steps                           (K_zero)
    p = 1:           halts                                                                     (K_one_halts)

Odd p: each pass (`inner_odd`) moves the 0 after the first block two cells left and adds a 1 on each side. Even p:
each pass (`inner_even`) shifts the first block one cell right, eating one 1 of the second block; once the second
block is gone, the block is taken apart at the blank end (`end_loop`): each round (`end_even` + two `inner_even`
passes) moves two of its ones past the end and adds three ones on its left, so 2m ones become 3m; `end_fin` walks
back to the left end.

## The recursion in rule form

As the bbchallenge wiki writes Antihydra's: exact tapes, then rules with exact step counts.

    K(p, q) := 0^inf A> 0 1^p 0 1^q 0^inf

    0^inf A> 0^inf    --7-->                              K(0, 2)            (blank_K)
    K(2k+3, q)        --2k^2 + 10k + 13-->                K(k, q + k + 4)    (K_odd)
    K(2k+2, q)        --q(4k + 8) + 6k^2 + 22k + 15-->    K(3k + 3 + q, 1)   (K_even)
    K(0, q+1)         --7-->                              K(2, q)            (K_zero)
    K(1, q)           --7-->                              HALT               (K_one_halts: 6 steps to F on a 0, + the halting step)

Every row, with its step count, is a Lean theorem in `lean/Macro.lean`; `lean/Reduction.lean` combines them
(`K_step`, `reach`, `halts_iff`). `py/exact.py` checks every row against direct simulation: 2,500 tapes (p <= 60,
q <= 40) and the 49 samples of the run from blank tape up to step 10^8. The wiki page's rules on (m, n) are these
with m = p, n = q + 1. Example: K(13, 0) -> K(5, 9) -> K(1, 14) -> halt in 113 + 25 + 7 = 145 steps, as direct
simulation gives.

## Halting

**Proved reduction** (`lean/Reduction.lean`). Let F be the map above (with F(1, q) = (1, q)), orbit n = F^n(0, 2)
and time n the step count (time 0 = 7). Then blank tape is at K(orbit n) at step time n (`reach`), and

* `halts_iff`: the machine halts from blank tape iff some orbit n has p = 1;
* `halts_iff_pow2`: iff some orbit n has q = 1 and p + 3 a power of two (u = p + 3 is halved by the odd rule, and
  every run of odd values starts at a sample K(p, 1));
* `halt_time_kernel` (`lean/LowerBound.lean`): if it halts, it runs more than 2^2073 steps (kernel evaluation of
  time 5000); `halt_time_native`: more than 2^80181 (time 200000, `native_decide`).

Checked: 200,000 iterations (`py/kmap.py 200000`, p of 40,089 bits) never hit a power of two. Heuristically (p near
X is 3 below a power of two with probability ~1/X, and p grows geometrically) it never halts. n-gram CPS (widths
3..7) fails.

## Lean

* `lean/Rules.lean` (from `py/rules.py`): `start`, `inner_odd`, `inner_even`, `end_odd0`, `end_odd`, `end_zero`,
  `end_even`, `end_even0`, `end_fin`.
* `lean/Macro.lean`: `K`, `odd_iter`, `K_odd`, `even_iter`, `end_loop`, `K_even`, `K_zero`, `K_one_halts`, `blank_K`.
* `lean/Reduction.lean`: `F`, `T`, `orbit`, `time`, `K_step`, `reach`, `halts_iff`, `halts_iff_pow2`,
  `time_lt_of_halts`.
* `lean/LowerBound.lean`: `go` (orbit and time in one pass), `halt_time_kernel`, `halt_time_native`.

## Notes for later

* The halting question is now exactly the number-theoretic one above; settling it would need a 2-adic / Collatz-type
  argument about the orbit of (0, 2).
* The kernel evaluation of the step count is fast up to 5,000 samples and much slower at 10,000.

## Doucette's form (`lean/Doucette.lean`)

At the samples K(p, 1) write D = p + 3 = 2^v (2a + 1). Proved for every D: the next such sample has
D' = D + a + v (`G_rule`, a >= 2), D' = D + v + 3 when D = 3·2^v (`G_three`; never taken in the first 20,000 terms),
and a power of two halts (`G_pow2`). `halts_iff_doucette`: the machine halts from blank tape iff the sequence
5, 7, 10, 13, 19, 28, 33, ... (`Dorb`) reaches a power of two. Same form as Space Needle's D + 3a + v
([`1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD`](../1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD/README.md)); the five
machines of this family are listed in [`tools/sweep/README.md`](../../tools/sweep/README.md).

## A long proved run (27 December 2026)

**Proved in Lean (`native_decide`): no halt in the first 2^1,000,000,000 - 4 steps**, more than 10^301,029,995
(`no_halt_far_long`, `lean/FarLong.lean`, `lean/check_far.sh`, 17 minutes). At least 2.4·10^9 terms of the sequence were passed.

A step `D` to `D + a + v` reads only the last v + 1 digits of D, and q^(v+1) b more in D are (q^(v+1) + α) b more in the next
term. So a run of terms on the last digits holds for every number with these digits, and long runs are put together by
halving (`tools/lean/TM/DigitRun.lean`, shared by the five machines of this family). A term D is a tape about D cells
wide, which takes at least D - 4 steps to write (`run_of_term`, `lean/Far.lean`). `no_halt_far` does the same for
2^2,000,000 - 4 steps in a few seconds, in `check.sh`.

The method is that of `tools/doucette/djump.py`, which had followed the sequence for 10^9 terms without a proof. The bound does not
bring a decision nearer: the chance of a halt was already negligible, and nothing found excludes a later power of two.

## Few starts halt (27 December 2026)

**Lean (`few_starts`, `lean/Few.lean`, kernel).** Let the sequence of this machine (Doucette's form) begin at any number. Fewer than
**(2(m + R) + 1)^(R + 1)** starts D < 2^m reach a power of two within R rounds, for all R and m. This count hardly grows with the number of
starts, which is 2^m. Of the starts below 2^(10^9), fewer than one in 10^200,000,000 halts within ten million rounds.

**Why.** Write D = 2^v·a. The next number, together with v and the question whether a = 3, gives D back,
because for a fixed v a larger a gives a larger next number. A number below 2^m has v < m. So every number has few numbers before it, and
few starts lead to the halting powers within R rounds. The general count is `few` in `tools/lean/TM/FewStarts.lean`, shared by the five machines
of the Doucette family.

**Counts.** Halting starts D in [2^k, 2^(k+1)) for k = 3, …, 13, each followed until it is 2^30 times larger (`../1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD/py/few.py`): 3, 4, 3, 2, 5, 4, 3, 4, 6, 8, 5.
So only a handful halts, even among the 8,192 numbers of the last range. This counts starts. It does not say anything about
the one start of the real run, so the machine stays open.

## Pages

- [`pages/holdouts/1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE/explainer.html`](../../pages/holdouts/1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE/explainer.html)
- [`pages/holdouts/1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE/proof-status.html`](../../pages/holdouts/1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE/lean/check.sh
python3 holdouts/1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE/py/exact.py     # the rule table and its step counts against direct simulation
```

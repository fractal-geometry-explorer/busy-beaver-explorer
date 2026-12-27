# Can PR 123's time windows prove this machine? (27 December 2026)

Short answer: **not as they stand.** About half of the new digits get timers that no window holds, and a halt
depends on the fine digits of those timers.

## The method

cryptids PR 123 proved `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA` with three tools (see
`holdouts/recent-proofs/cryptids-pr123-dec27.md`, queued as `cryptids-pr123-study.patch`):

1. induction on fuel, so that no lemma has to say that a counter reaches its overflow;
2. frames split by how many dangerous events fall inside;
3. for every word in a fixed class, an explicit window for the time of its next dangerous event, and the class is
   closed under the frame rules.

Here the dangerous events are run-outs of timers (`README.md`, "What the timers do"). The 34-rule model
(`lean/Model.lean`, `halts_imp_stuck`) gets stuck only when two run-outs overlap. So a window proof needs a class
of counters where every timer's run-out moment lies in a known window, and where neighbouring windows are far
apart.

## Where it works: digits born after a clean cycle

A digit born at an overflow gets the lead block `n0`. `n0` is one more than the number of sweeps since the previous
overflow, or since an internal overflow (the word `010`). After a clean cycle with k digits, `n0 = 4^k` exactly,
or `4^(k+1)` plus a few. Such a digit runs out within a few of its own periods of an overflow. Its fusion
is always the same six-sweep sequence `010100`, `01 3`, `0110101`, `01 01`, `01101`, `0` (it ends about half of the first 20 cycles). For these digits a window is easy to state. When two of them are neighbours, their
offsets are counted in periods that differ by a factor of 4 per level, which should keep them apart (in the lazy
part, neighbouring run-outs were never closer than 7.75 periods, `py/gaps.py`). This part of a window proof looks
feasible, though it is not written.

## Where it fails: digits born after a cut cycle

When an older digit dies in the middle of a cycle, the fusion makes the counter jump, so the cycle is cut short.
The next `n0`, and with it the new digit's timer, is wherever the cycle was cut. That place is fixed by the old digit's
run-out moment, its key `key_j / 4^(j+1)` in `py/accel3.py`, read at a finer scale. So the keys of new digits are
older keys shifted in base 4. This is why the low timers carry about 2K bits (`README.md`, lazy-timer run).

`python3 py/births.py 600` (about 2 minutes) counts the overflows from blank tape to 10^600 steps:

| n0 at the overflow (k digits) | overflows |
|---|---|
| exactly 4^k | 550 |
| 4^k or 4^(k+1), plus at most 64 | 253 |
| anything else | 963 |

The 963 irregular ones spread over the whole range: `n0/4^k` lies in [0,1) 279 times, in [1,2) 314 times, in
[2,3) 167 times, in [3,4) 94 times and above 4 109 times. So the class of reachable counters has to include
timers anywhere in a range of size about 4^k. And the same tape shape with other timers does halt
(`lean/Perturbed.lean`). A halt here needs an irregular run-out to land within a few periods of a neighbour's,
which is a long special run in the base-4 expansion of a number made by the run itself. No window rules that out.
It is the same kind of question as the power-of-two test of cryptids PR 121 for
`1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA`.

## What this leaves

* A full proof needs an exact statement about the keys along the actual run, not a window class. The useful next
  step is to write the run as an exact map on keys (birth from `n0`, death, the jump at a fusion), as PR 121 did
  for its stack, so that the open question becomes one arithmetic statement.
* The fuel induction (tool 1) still helps the Lean side. `halts_imp_stuck` already needs no "reaches the overflow"
  lemma, so there is nothing to replace now.
* The same goes for `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD`, whose halting question is the same one
  (`R04.halts_iff`, see that machine's README).

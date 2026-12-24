# 1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 97431. One of the six-state holdouts whose halting from blank tape is open. Family: **binary counter driving a moving window through a word**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LD |
| B | 1LC | 0RE |
| C | 1LA | 1RC |
| D | 0LC | 0LA |
| E | 0RF | 0RC |
| F | --- | 0RB |


## Decided upstream (3 December 2026): halts

[busycoq pull request 136](https://github.com/ccz181078/busycoq/pull/136) (Alex Havrilla; merged revised on 11 December 2026 into BB6 b64705a as `verify/PR136Radix.v`, theorem `TM136.halt`, rebuilt here: Coq 8.20.1, 322 s, closed under the global context) proves `halt : halts tm c0`.
Compiled here on 8 December 2026 (Coq 8.20.1, BB6 69c20cb, 131 s, closed under the global context). The proof keeps the tape as a left counter and a list of 2-bit blocks and proves exact arithmetic rules for the counter's bounces (case analysis on the counter modulo 32); a checked run of 400 checkpoints in this accelerated form then reaches the halting configuration.

## What it does

Each time the head reaches a new cell at the left end in state A followed by `1 0`, the tape reads
`A>0 1 0 (1^2 0)^m 1^j 0 W`, with j = 4 except near restructures (35 of the 48 such moments from step 373 on). m grows
by one per such overflow and the gap between overflows doubles (within 0.5% at 20 of the 24 overflows from step 100,161 on; 23,622,320,125 steps before the last one in the run, at 66,670,838,854,
m = 29). Each overflow rewrites only a window of about ten blocks of W, which drifts right during an epoch. When it
reaches the right end, W is rebuilt (a restructure): at about 55,000 steps, and between 2.5·10^10 and 3.1·10^10
steps. The machine halts only in state F reading a 0, and Lean proves that this can only happen at the right edge.

**The window is fixed by m.** Read W (after `1^4 0`) in pairs of cells (`1 0` = 0, `1 1` = 1). In the epoch from
step 55,349 to 1.48·10^9 (m = 1 to 23, W of 36 digits) the overflow at counter length m changes W only in digits
m − 1 to at most m + 12, and digit m − 1 always changes (`py/overflows.py check`). Re-running the event at step
100,161 with any m from 1 to 14 gives the same picture: the change starts exactly at digit m − 1 (`py/overflows.py
slots`), so what an overflow does to W depends on m and on W near digit m only. The same experiment on the sibling
machines `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB` (binary carries in fixed slots) and
`1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC` (Fibonacci) points to the same mechanism: the counter and a number in W
advanced by the same ticks, an overflow at length m adding about 2^m to W. Here the changes flip digits both ways, so
W is not plain binary in this reading; its numeration is open. The restructure seen between 2.5·10^10 and 3.1·10^10 steps comes at m of about 28, about when the far end of the
window (digit m + 12 or less) reaches the end of the 36-digit word.

**The shuttle, first look.** Between events the head turns, in state A on a 0, at a fixed base cell (cell 66
relative to the left end at the event of step 369,153,949). Left of it a binary counter in 3-cell digits (cells 63,
60, 57, ... changing at halving rates). Right of it 2-cell digits (cells 70, 72, 74, ...) change at rates that are not
a binary counter's (34,093, 17,046, 25,570, 12,785, 14,916, 7,457, ... changes in the same stretch): the right counter
has its own numeration, a third level of counting, which has not been decoded. The accelerated simulator of
`1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB` (`py/accel.py` there) needs both counters binary and does not apply as it is.

**Which side is active (7 December 2026).** For every boundary between two cells, `tools/py/chain2/passive.py`
records the state the head comes back in after leaving across it. Around step 10^8, beyond a boundary left of about
cell 64 (from the left end) the left part always answers the same state for the same entering state, and so does the
right part beyond about cell 96; only the drifting window between them (about 33 cells) answers by its contents. So
both counters are passive and all the information is in the window.

**Deep run (7 December 2026).** `tools/py/chain2/chain2.py` (exact; the side it memoises by region must be the left,
so it runs the mirror image `1LB1RD_1RC0LE_1RA1LC_0RC0RA_0LF0LC_---0LB`, with a core of 4 + 1 + 12 cells) agrees with
plain C simulation at all compared points (16 to 4·10^8 steps, 10 more to 3·10^8 after the later changes). The first
version stopped near 2.3·10^16 steps; with words that repeat one block stored as powers, the left tables keyed by the
core's right-edge answers and the replays reusing the tables (7 December, later the same day) it ran without a halt to
**2.9·10^38 steps** (about 20 minutes), and by the evening to **9.9·10^49 steps** and by the night to **1.8·10^61 steps** (tape 1010 cells at 4.7·10^60; the run continues as the longrun job `1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB-chain2-deep-v3`). It re-cut
the tape (the window had moved) at steps 154,423, 25,426,637,239 (the restructure seen in the C run), 1.77·10^11,
2.75·10^13, 7.31·10^13, 3.73·10^15, 9.38·10^16, 9.20·10^18, 1.15·10^20, 1.81·10^21, 1.51·10^23, 2.03·10^23,
7.17·10^23, 3.03·10^25, 3.78·10^27, 1.65·10^28, 1.80·10^30, 2.89·10^38, then about once per factor 10 to 100 up to 9.96·10^49 (1.59·10^39, 1.71·10^40, 1.68·10^43, 4.21·10^44,
7.33·10^45, 1.11·10^47, 1.63·10^48, 2.56·10^49, 9.96·10^49); the tape is 64, 110, 170, 183, 219, 226,
258, 278, 313, 330, 350, 383, 387, 397, 425, 457, 470, 502 and 642 cells long at the first of those moments and 833 at 9.96·10^49 (20 cells more per re-cut since 10^40), so it grows roughly
like the logarithm of the step count.

## What is established

**Proved in Lean, kernel only**: the halting configurations (`step_none_iff`, `lean/Blank.lean`); no halt in
10,000 steps (`blank_runs_kernel`); a halt can only happen with the head in state F on the blank region right of
everything written (`halt_at_edge`, `halts_iff_edge`, `lean/Edge.lean`, from the closed tape language with windows of
3 cells in `lean/EdgeCert.lean`, generated by `python3 -m bbtools.ctl 1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB 3 lean H97431`).

**Proved in Lean with `native_decide`**: no halt in 10^7 steps (`blank_runs_native`).

**Computed** (Python, `tools/py/chain2`, exact, checked against C to 4·10^8 steps): no halt in 1.8·10^61 steps.

**Computed** (trusted C): no halt in 10^11 steps (`tools/c/tmrun.c`; 178 cells, 162 left and 16 right of the start,
90 ones). All 48 overflow moments from step 373 on have the shape above.

**Computed** (Python, `py/overflows.py`): the window law above (first changed digit m − 1, at most 14 digits) at
all 23 overflows of the epoch from step 55,349, and in the re-runs with m = 1..14.

**Heuristic**: the doubling gaps (ratio 2.0000 from m = 16 on in that epoch); the shared mechanism with the siblings.

**Open**: the numeration of W (so that one overflow is a stated arithmetic rule), the restructure rule, and the
question.

## Status

Open. Lean proves (kernel) the halting configurations, no halt in 10,000 steps and that a halt can only happen at the
right edge; `native_decide` gives no halt in 10^7 steps. No macro law is proved.

## How far it was run

Exact accelerated run (`tools/py/chain2/chain2.py` on the mirror image): 1.8·10^61 steps, no halt.

Direct C simulation to 10^11 steps (m = 29 at step 66,670,838,854). No accelerated run: the change of W per overflow
is known only by simulating the overflow.

## Open questions

* Decode the window: the re-runs (`py/overflows.py slots`) give W before and after one overflow for every m; find
  the numeration in which this is one addition, as for the binary sibling.
* Prove the counter step `(1^2 0)^m -> (1^2 0)^(m+1)` in Lean as a macro rule with W as a black box, if the window
  rule can be stated.
* Watch the run past 10^11 for the next restructure (the next overflow is due near 1.1·10^11 steps).

## Layout

| path | what it is |
|---|---|
| `lean/Machine.lean`, `lean/Blank.lean` | the machine, the halting configurations and bounded runs (generated) |
| `lean/EdgeCert.lean`, `lean/Edge.lean` | the closed tape language (from `bbtools.ctl`, K = 3) and the right-edge theorem |
| `py/overflows.py` | the overflow events as (m, W), the window of each overflow, the re-runs with other m |
| `py/tmsim.py` | a plain simulator started from a given tape, run to the next event |

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB/lean/check.sh
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB 100000000000 records 100000
./tmrun 1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB 2000000000 at A L 1000 > ev.txt
python3 holdouts/1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB/py/overflows.py check ev.txt
python3 holdouts/1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB/py/overflows.py slots ev.txt 100161 1 15
```

## Pages

- [`pages/holdouts/1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB/explainer.html`](../../pages/holdouts/1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB/explainer.html)
- [`pages/holdouts/1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB/proof-status.html`](../../pages/holdouts/1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB/proof-status.html)

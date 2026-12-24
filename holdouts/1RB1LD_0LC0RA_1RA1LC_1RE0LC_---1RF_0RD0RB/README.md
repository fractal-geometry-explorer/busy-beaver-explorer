# 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB

bbchallenge id 726. One of the six-state holdouts whose halting from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LD |
| B | 0LC | 0RA |
| C | 1RA | 1LC |
| D | 1RE | 0LC |
| E | --- | 1RF |
| F | 0RD | 0RB |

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
inside the region; neither has been ruled out. What decides whether a 22-stretch is followed by 22 or 27 is not
known: the cycle count mod 22 does not settle it. That choice, and the exact cycle count of the next stretch, are
the two laws still missing; with them the machine becomes a short list of stretch sizes updated once per crossing.

```sh
python3 holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/py/macro.py 3000000       # model = machine
gcc -O2 -o /tmp/ticks holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/c/ticks.c
/tmp/ticks 30000000000 > /tmp/ticks.txt                                               # 80 s
python3 holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/py/regimes.py /tmp/ticks.txt
gcc -O2 -o /tmp/snap holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/c/snap.c
/tmp/snap 9000000000 62532 65039 67612 | python3 holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/py/strata.py 420
```

## Rules proved in Lean (`lean/Rules.lean`, generated by `lean/rules.py`)

- `zig`: `L (10)^n 1 0 C> 1 R` reaches `L C> (10)^n 1 0 1 R` in 4n + 4 steps.
- `run_right`: `L B> (10)^n R` reaches `L (01)^n B> R` in 2n steps.

## Status

**Open.** Proved: the halting configurations, no halt in 10^7 steps (`lean/Blank.lean`), and the two sweeps. The
machine halts only when D reads 0 with a 0 to its right (E reading 0). No rule for the irregular region is known.

## For later

- Write the pass as a transducer on run lengths (it is one: a pending count and a one-cell offset) and prove the
  two boundary cycles and the crossing speeds as rules, so that a simulator can jump whole stretches.
- With that simulator, log each crossing: the list of stretch sizes before and after, the break type, and whether
  22 or 27 follows. Fit the two missing laws and look for the same layering one level up in the left 2,000 cells.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/lean/check.sh
gcc -O2 -o /tmp/turns holdouts/1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---/c/turns.c
/tmp/turns 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB 1000000000 100000 0      # visits to the two ends
/tmp/turns 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB 100000000 100000000 100  # the turns of every tick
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

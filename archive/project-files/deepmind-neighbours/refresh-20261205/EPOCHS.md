# Epoch data: translated-counter neighbours (5 Dec 2026)

Decoder: /tmp/ep/pc.c and pcd.c (copies in epochs/). Detects RecT-shaped configs (head in C, blank right,
digit blocks Dm/D0/D1/D2/D3 outward, base D2, then 0 1^R wall) and prints when the digit count n changes.

| machine | n | step | wall R | debris left of wall |
|---|---|---|---|---|
| busycoq TM1 1RB0LA_1RC---_0LD1RD_1RA0RE_0RF1RC_1LF0LA | 8 | 2,973,354 | 31,575 | 0 |
| TM1 | 17 | 20,274,513 | 107,991 | 0 (matches busycoq's LevD 17 47 base) |
| holdout 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA | 2 | 724 | 8 | 14 |
| holdout | 8 | 694,553 | 7,355 | 10 |
| holdout | 23 | 20,657,323 | 82,433 | 1,334 |

Holdout tape at step 20,657,323, left of the wall: `1^3 0 1^2 0 1^5 0 1^1322 0 1^2 0`, then `1^82433`, then 23 digits
(head outward) 010m0m0m0001m0001m11202.

Conclusions:
- The counter rules are the same (35 of 36 Gen hypotheses hold, Coq-checked), but the epoch map differs:
  the holdout goes level 8 -> 23, TM1 goes 8 -> 17 -> 35 (m -> 2m+1).
- busycoq's invariant Pc/LevD needs 0inf directly left of the wall (the `seed` restart from blank after the
  SA sweep erases the wall). The holdout keeps a growing debris block there, so the restart is different and
  the Gen/Step recursion does not transfer as stated. A new invariant covering the left debris is needed.
- The next level is ~4^23 increments away, so plain simulation cannot reach it; needs counter-level acceleration.

## Jump simulator results (later on 5 Dec)

Tool: epochs/acc.py (RLE simulation + uniform-run crossing + counter jumps by busycoq's `count_maxQ`, which is
inside Section Gen and does not use `exhaust`, so it holds for both neighbours). epochs/val.py replays each jump by
plain simulation; the first 12 jumps on TM1 match exactly. Logs: epochs/tm1acc.txt, holdacc.txt, sibacc.txt.

Main-counter epochs (RecT with base TDig D2, counter at max D2^(n-1) D1 after the climb):
- busycoq TM1: n = 7, 16, 34, 70, 142 (n -> 2n+2; this is busycoq's m=17,35,71,143 with n=m-1). Left of the wall is always blank.
- holdout 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA: n = 7, 22, 52 (n -> 2n+8). Walls 40097, ~2^44.06, ~2^99.6.
  Left of the wall, outer to inner:
  - n=7:  1^3 0 1^2 0 1^5 0
  - n=22: 1^3 0 1^2 0 1^5 0 1^1322 0 1^2 0
  - n=52: 1^3 0 1^2 0 1^5 0 1^1322 0 1^2 0 1^8630 0 1^2 0 1^137382806 0 1^2 0
  The added blocks have busycoq's S2T shape 1^(k+2) 0 1 1 0 (the stage-2 trail), which TM1's sweep later
  clears; in the holdout part of the trail stays behind.
- sibling 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA: never reaches a TDig D2 base; all its counters have the
  TLone top. It grows (counters up to n=74 seen), but its epoch map needs separate work.

What a Coq proof would need: a new level invariant replacing LevD/Pc, with a list of S2T-shaped left blocks, and new
Step lemmas for n -> 2n+8 (busycoq's Step/Glue part is ~2,500 lines tuned to TM1). This is a new proof, not a
re-parametrisation.

## Toward a new proof: the left edge (5 Dec, later)

- Frozen prefix: in plain simulation of the holdout, no cell at or left of position 17 changes after step 4,060,036
  (checked to 3e9 steps, epochs/frozen2.c); the leftmost head position stays at -81 from step 4,054,171.
  The permanent prefix is P = `1^3 0 1^2 0 1^5` (outer to inner), written by step 724.
- Restarts (state A reading 0 with a long zero run to the right, epochs/restart2.py): busycoq's machine restarts on
  blank tape (`seed`). The holdout restarts right of P; the left sweep turns the stage-2 trail blocks
  `1^(k+2) 0 1 1 0` into right-side blocks `0^k 1^6` one at a time (busycoq's `sweep`) down to P.
- But the holdout's main counter is built while a trail block is still left of the wall
  (`P 0 1^1322 0 1^2 0` at 13 to 22 digits; three more blocks at 28 to 52 digits), so the event order inside an
  epoch differs from busycoq's, not just the restart.

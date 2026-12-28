# 1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA

bbchallenge id 28031. One of the six-state holdouts whose halting from blank tape is open (group G10). Family: **bouncer over 9-cell blocks with irregular defects (chaotic)**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RA |
| B | 1LC | 0LF |
| C | 1RA | 1LD |
| D | 1LB | 1LE |
| E | 1LC | 0LC |
| F | --- | 0RA |

## What it does

Near the left end the tape is a long stretch of the 9-cell word `e = 011111011`, which grows steadily, followed by a region of short pieces (`1^2 0`, `1^3 d` with `d = 111110110`, ...) that changes irregularly from sample to sample. Near the right end the pattern is `1^7 0^2` repeated. Both ends grow.

```
the tape at the left end (e = 011111011, d = 111110110):
step 100,085,416  C 1 e^735 1^3 0 1^2 0 1^2 0 1^2 0 1^2 0 ... 1^8 e 1^3 0 1^21 d 1^2 0 1^2 0 1^2 e ...
step 150,115,972  C 1 e^1132 0 1^2 0 1^8 0 1^8 e 1^9 e 0 1^2 0 1^2 0 1^2 e 1^6 e 1^9 e ...
step 200,296,075  C 1 e^1334 1^3 0 1^2 0 1^2 0 1^6 d^2 1^6 d 1^3 d 1^2 0 1^2 e 1^6 e ...
```

## The cycle at the right end (25 December 2026)

The end where a halt must happen repeats: every 436 visits the machine adds 1,065 cells there and restores the same 499 cells. It is
the cycle of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC, whose table this is in a mirror, with the states renamed. Lean proves there, for all three machines
(`1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/lean/Cycle.lean` and `CycleTwins.lean`: `cycle_C`, `escape_C`), that the end word
always runs through the whole cycle without a halt, and that some tapes with the same end word leave the cycle afterwards. So the cycle alone does
not decide this machine. In its own run the cycle starts at step 2,152,784 and has not broken in 10^11 steps
(365 returns, no halt). Details and programs: the README of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC, same section.

Coming back to the cycle after leaving it does not rule out a halt either. `form_can_halt_C` (`1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/lean/CycleHalt.lean`,
kernel) is a tape of the form the cycle starts from, with another gap and other frames, that halts after 231,116 steps. Of 93,863 sampled
ways out of the cycle none halted (the README of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC has the details).

## Halting

The only halting transition is F0. `bbtools.ctl` finds closed tape languages (windows of 2 to 6 cells) that cover the run but still allow halts, with only a local constraint near the head: at K = 6 the head cell and the cells to its right read `001101` or `001111`.

## Status

**Open.** Lean: only the generated `lean/Blank.lean` (halting configurations; no halt in 10^4 steps by the kernel, 10^7 by `native_decide`).
Deciders tried without success: `bbtools.ctl` with windows K = 2..6 (no closed language without halts), `ngramcps`
with widths 2..6, plain and with `-H 2`, `-H 3`, `-U`.

## Three cells at a time (26 December 2026)

The whole machine is now a short map, left end included: between moves it stands in one state, and the next three cells decide what it does. It halts from blank tape if
and only if that map some time finds the cells `010` (`halts_iff_C` in [`lean/Three.lean`](../1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/lean/Three.lean) of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC, kernel, stated for that table; this machine is it with the states renamed and mirrored).
The table of the rules is in the [README](../1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/README.md) of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC.

## The rare moves are one list, repeated (28 December 2026)

From move 64,641 of the short map on, every return to the end where a halt must happen makes the same rare moves: 413 times `110` and 294 times `011`, then one
more `011` (5·10^9 moves, trusted). The frames in the middle of the tape do not repeat. So the many harmless single 1s of this run are one pass made again and again, not many
independent chances. Program and details: the [README](../1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/README.md) of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC, same section, started in state C.

## For later

- Find a word set that makes the defect region regular (try `bbtools.explore tokens` with the 9-cell words and
  their rotations), then look for a rule at the left-end samples.

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 20, history 1 up to width 15, history 2 up to width 13, history 3 up to width 13, LRU history up to width 3 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 16, p = 3 up to width 16, p = 4 up to width 20, p = 6 up to width 16.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: D with 0 two left, 1 left, 0 under the head.

## Pages

- [`pages/holdouts/1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA/explainer.html`](../../pages/holdouts/1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA/explainer.html)
- [`pages/holdouts/1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA/proof-status.html`](../../pages/holdouts/1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC`](../1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/README.md): rename A→C, B→A, C→B, D→D, E→E, F→F and exchange left and right; it is this table started in state B, in a mirror
- [`1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD`](../1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD/README.md): rename A→D, B→B, C→C, D→A, E→E, F→F and exchange left and right; it is this table started in state D, in a mirror

<!-- end of related machines -->

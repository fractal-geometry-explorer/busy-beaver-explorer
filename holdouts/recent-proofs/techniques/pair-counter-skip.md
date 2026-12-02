# Skipping the periodic low digits of a bouncer-driven counter (from shok-ing/bb6, 1 December 2026)

[shok-ing/bb6](https://github.com/shok-ing/bb6/tree/main/1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---) settled
**1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---**: it halts after 522,975,366,622,261,878,650,607,520,574,962,508,840,246
steps, found by an exact GPU run whose checker is proved sound in Rocq (compiled here; see the machine's
[README](../../1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---/README.md)). This note says what the method is and where
else it could apply.

## The method

1. **Macro model.** Each bounce of the head is one update of a counter whose digits (pairs of 3-cell blocks, four
   states) form a chain of identical finite transducers: a signal comes in, the digit changes state and passes a
   signal on or stops it. Proved by finite cell windows for every (signal, digit, neighbours) case and an induction
   along the row.
2. **Periodic low digits.** Fed the wall's alternating `O0, E, O0, ...`, the effect of a signal word on one digit is
   an affine map on 3 bits whose fourth power is the identity. So the lowest k digits return every 4^k bounces and
   emit the same word each period. The word for k = 24 or 25 is computed once and stored; only the digits above it
   are simulated, so a period of 4^24 bounces costs one pass of 3^24 signals through the next ~50 digits.
3. **Exact step count without cells.** A potential that telescopes gives the steps of a bounce from the counter's
   change (26 per wall block and per digit reached, plus 4 per change in the number of `a` blocks, minus 3).
4. **Cells only where the model breaks.** Above a cut the tape is run cell by cell, which is where the counter meets
   the tail and the halt happens. The cut moves when the junction disturbs digits below it.
5. **Trust split.** The GPU is an oracle for "these low digits, fed these bounces, end in these states and emit
   these signals"; a checker extracted from Rocq does the rest and is proved to imply a halt of the literal machine
   at an exact step. Each record is re-runnable on its own.

The halt came 2.84·10^20 bounces in, far past anything a cell-level or region-memo accelerator reaches here (4.4·10^15
steps). The deciding event was not a property of the counter but of what happens when its top meets the tail:
nothing short of running to contact would have found it.

## The partner, solved the next day (2 December 2026 update)

**1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---** (the same table mirrored and started in state C) also halts, after
1,047,664,076,384,998,016,388,098,204,077,682,431,819,579 steps, in bounce 4.01·10^20
([shok-ing/bb6](https://github.com/shok-ing/bb6/tree/main/1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---); `Partner.v`
compiles here). Two lessons:

- **Re-use the shared part of a run.** Its start is the first machine's tape with `1010` inserted in the tail, so the
  counter (the expensive GPU part) is the same. Only the 1,785 periods (of 671,837) in which a signal reached the
  cut had to be redone, by the proved checker on the shared GPU output, then 4.7 GPU-hours on its own after the
  first machine's halting period. Any pair of holdouts whose runs differ by an inserted word in a part that only
  rare events touch can be done this way once one of them is solved, *even when the coupling eventually breaks*.
  The other inserted-word pairs in `holdouts/EQUIVALENCES.md` (F01, F11, F06) are candidates once a run of one
  member exists.
- **Short test tapes can mislead.** We guessed here that the two halt in the same bounce, because on
  shok-ing's short test tapes extra `0101`s in the tail did not move the halting bounce. In the real run the word
  drifts about 1.3 cells left per tail visit and reaches the tail's active end at visit 101 (bounce
  2.674·10^14); the tails part there and the partner halts 1.4 times later. A coupling test has to run as long as the
  drift takes, not only to the first contact.

## Where else it could apply

The method needs (a) a bouncer whose every sweep is one input to a chain of digit transducers, (b) low digits that
become periodic under the bounce input, and (c) a halting question that sits at the counter's top or at a far
contact. Open holdouts with that shape (from their own READMEs and status pages):

| machine | why it fits | what is missing |
|---|---|---|
| 1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE | A bouncer against a 46-digit counter wall with a decoded carry table of 73 entries; the carries reach the wall's end near 10^38 steps and what happens then is unknown. The same "run the counter to contact" question. | Check whether its low digits are periodic under the bounce input; if so, the skip-and-oracle scheme applies with its own digit table. |
| 1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA | A bouncer over 011 blocks whose separators count like odometer digits; the first three digits are exactly periodic (8, 16, 64 sweeps), higher ones irregular. | A digit transducer for the higher digits; then low-digit skipping as here. |
| 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---, 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA | Base-4 counters of walls, incremented once per sweep, carry rules proved in Lean for any carry chain. | Their digits also drift and merge (run lengths shrink per cycle), so a digit is not a fixed finite transducer; the period trick needs the merges folded into the digit state. |
| 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA… (five F-variants, G02) | Base-5 counter of walls cycling through five shapes, swept by a bouncer. | Same caveat (drifting, merging walls). |

Machines that are counters but are driven by a Collatz-like map (Hydra- or Antihydra-like) do not fit: their digits
are not periodic under the input.

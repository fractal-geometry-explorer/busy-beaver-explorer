# 1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF

bbchallenge id 147101, group G08 (two-sided sqrt growth). Whether it halts from blank tape is **open**. Pages:
[`explainer.html`](../../pages/holdouts/1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF/explainer.html), [`proof-status.html`](../../pages/holdouts/1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF/proof-status.html), both built from
[`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LF |
| B | 0LC | 1LB |
| C | 0RD | 1LA |
| D | 1RE | 0RA |
| E | --- | 1RD |
| F | 1RC | 1LF |

## What it does

A bouncer: the head sweeps over the whole tape, and both ends grow like the square root of the step count. The left
part is regular, the right end is not.

**Where it can halt.** Only in E reading a 0. E is entered only from `D>0` (write 1, move right), so the machine
halts exactly when `D>0 0` occurs. In the first 10^8 steps E is entered 8,152,495 times, always onto a 1
(`c/haltwatch.c`).

**The left part.** At the left end (`py/snapshots.py 3e6 L 40`) the tape alternates between

    F>0 0 (1011)^77 1 (101110)^n 1010 (111011)^23 ...
    F>0 0 (1011)^77 1010 (111011)^n (1)^5 (011101)^23 ...

(the same tape with the long block shifted by two cells), and n grows by one every two trips: 296 at step 2,896,194,
517 at 7,018,812, 2017 at 81,421,812. `(1011)^77` is built in an earlier phase (steps 75,000 to 150,000) from a first
block of about 48 `101110`s, and is not touched later.

**The right end.** Behind the middle counter (23 blocks at 3·10^6 steps, 17 at 8·10^7, 16 at 10^9, its 6-cell word a rotation of
`111011` or `101110`) the last few dozen cells change irregularly from trip to trip, e.g.

    ... (111011)^23 (1)^7 0 (1)^7 010 (111011)^3 10 (1)^7 (01)^3 10
    ... (011101)^23 (01)^3 1 (10)^3 (1)^5 (011101)^3 010 (1)^3 0 (1)^8 0
    ... (111011)^23 (1)^7 0 (1)^7 010 (111011)^3 (1)^5 (01)^3 110110

## What is proved (Lean)

Only the generated `lean/Blank.lean`: the halting configurations, no halt in 10^4 steps (kernel) and 10^7
(`native_decide`).

## Computed / observed

- No halt in 10^9 steps (`tools/c/triage.c`).
- The halting-condition counts above (`c/haltwatch.c`), the left-part shapes (`py/snapshots.py`).

## Open, and next steps

- The right end has no visible period. A proof of non-halting would need a description of it, for example a finite
  or regular set of words that the head's visits keep it in (a closed-language argument restricted to the right end,
  with the left part as a parameterised block).
- The middle counter shrinks slowly; what happens when it reaches 0 has not been seen (16 blocks from 7·10^8
  to 10^9 steps, n = 7166 at step 952,948,534; the losses get rarer).
- The left-part round trip could be proved by symtm as a rule only once the right end is treated as a context the
  head enters and leaves in a known way, which is exactly what is not known.

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 24, history 2 up to width 24, history 3 up to width 24, LRU history up to width 3 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..10; n = 11 not finished in 150 s.

## Stack reduction and a longer run (4 December 2026, stack-ladder worker)

DeepMind's `HasStackReduction` file for this machine encodes the tape as runs of 1s separated by single 0s, with
four modes BL, AL, DL, DR, one block per step. Its `HasOddSentinel` (the right stack ends with an odd digit) is
**not** a shield for the blank-tape run: the same file proves `counterexample_BL_0_sentinel_one_halts` (from
`BL [0] [1]` the reduced system halts in 3 macro steps); it only shows that sentinel configurations are not stuck.
No era rule is given there.

`rleaccel` (6b) for 20 minutes: 18,050,000,000 macro steps, 5,053,967,594,713 steps, no halt, no cycle rule learned
(linear progress only); tape 3,153,720 cells.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: C with 0 under the head, 0 right, 0 two right; E with 1 under the head, 0 right, 0 two right.


## Sweep rules (24 December 2026)

`TRANSDUCERS.md` (written by `tools/sweep-transducer/report.py`) cuts the run into sweeps and gives each direction
as a finite transducer over crossing sequences; `lean/Transducers.lean` (written by `leangen.py`, checked by
`lean/check.sh`) proves every transition, every path and the block rewrites of every cycle. These are the first
proved sweep rules of this machine. The whole tape is read in these words in `LAP_COUNTER.md`: a bit string incremented at the right end and complemented on every lap, with two regimes of the left part; exact run to 1.89e13 steps and a model run to about 1e41 steps, no halt, machine not decided.

## Lean proofs of the counter (24 December 2026, evening)

`lean/Lap.lean`, `lean/Regime.lean`, `lean/Mode.lean`, `lean/Regime2.lean` and `lean/Rules.lean` (from `py/gen_rules.py`), kernel only:
the lap on a window of arbitrary bits (complement, then increment), regime 1 on the whole tape for all sizes
(`regime1`), the second sweep mode after an odd left turn, and a halting criterion (`odd_halts`: the machine halts
when that mode reaches the right end without meeting two 0 bits in a row). `lean/Regime2.lean` adds regime 2 for
all sizes (`regime2`: four laps, six more copies of `0111` in the block, twelve cells less in the middle) and
`Rules.lean` one way from regime 1 into it (`enterR2a` to `enterR2c`). The end of regime 2 and a carry leaving
the window during it are not proved. See `LAP_COUNTER.md` sections 7 and 8.

## Where it can halt (24 December 2026)

`lean/Untouched.lean` (kernel, written by `tools/haltside/lean_cert.py`): `halt_untouched`, if the run from blank tape halts, the
head is then on a cell it has never visited, with untouched tape all the way to the right. How often the head reaches that end is in
[HALT_SIDE.md](../HALT_SIDE.md).

## No halt in the first 10⁴¹ steps (27 December 2026)

`lean/LongBound.lean`: `no_halt_far`, the run from blank tape does not halt in the first 10⁴¹ steps (`native_decide`, about 7 minutes; run `lean/check_long.sh`).
The program behind it is proved right in Lean: `lean/SymRuns.lean` runs any machine on runs with lengths a + b·i + c·j, for all i and j at once;
`lean/WindowLaps.lean` counts how many laps the carry stays in the window at the right end; `lean/LongRun.lean` puts them together and takes a whole
regime in one jump. Changes of regime are run through lap by lap, so the argument of section 4 of `LAP_COUNTER.md` about shortened runs is not needed.
This does not decide the machine.

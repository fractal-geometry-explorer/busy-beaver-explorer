# 1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC

bbchallenge id 1125. One of the six-state holdouts whose halting from blank tape is open (group G13). Family: **digit string in two encodings, swept from the left end**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RE |
| B | 1RC | 0RE |
| C | 1LD | 1RB |
| D | 1LA | 0LA |
| E | 1RF | 0LC |
| F | --- | 0RC |

## What it does

The tape is a string of short blocks of 1s separated by single 0s. When the head is at the left end, the blocks are 1, 1^2, 1^3 (step 93,167,380: A>0 1^2 0 1^2 0 1^2 0 1 0 1 0 1^2 0 &hellip;); when it has reached the right end, the blocks are longer, 1^3, 1^7, 1^10, 1^12, 1^16 (step 25,763,983, from the left: 1^2 0 1^12 0 1^12 0 1 0 1^3 0 1^12 0 1 0 1^7 0 &hellip;). As in the G13 family of 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA, the head seems to carry one list of numbers across the tape, rewriting it between two encodings.

The head returns to the left end in state A often (30,210 times in the first 108 steps) and the tape grows to the left: 3,000 cells at 3.6*106 steps, 30,000 at 9.3*107.

### Halting

The machine halts when it reads a 0 in state F (F0 is the halting transition). F is entered from E on a 0 (E0 = 1RF), so a halt needs E>0 0.

## Phase 2 results

`lean/Rules.lean` proves two shift rules for every n: B over `(01)^n` and C over `(10)^n`, each leaving `(11)^n`.
No exact pass map was found.

## Status

Open. Lean (`lean/Blank.lean`): the halting configurations, no halt in 10^4 steps (kernel) and 10^7 (`native_decide`). C: no halt in 10^9 steps. Lean (`lean/Rules.lean`, kernel): the shift rules `shiftB` (B over `(01)^n`) and `shiftC` (C over `(10)^n`), each leaving `(11)^n`, for every n and any surrounding tapes. The pass map is observed, not proved.

## Later

1. Find the exact correspondence between the two encodings (which short-digit word each long block becomes).
2. Sample at the A-left events, write the tape as a list of numbers and look for a pass map, as for the 1RB0LA_1RC--- family.
3. Check whether the map is a counter (growth exponent below 1 suggests passes of growing length).

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 22, history 2 up to width 20, history 3 up to width 18, LRU history up to width 4 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..10; n = 11 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: A with 1 under the head, 0 right, 0 two right; B with 1 under the head, 0 right, 0 two right.

## Pages

- [`pages/holdouts/1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC/explainer.html`](../../pages/holdouts/1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC/explainer.html)
- [`pages/holdouts/1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC/proof-status.html`](../../pages/holdouts/1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC/lean/check.sh
```

## Sweep rules (24 December 2026)

`TRANSDUCERS.md` (written by `tools/sweep-transducer/report.py`) cuts the run into sweeps and gives each direction
as a finite transducer over crossing sequences; `lean/Transducers.lean` (written by `leangen.py`, checked by
`lean/check.sh`) proves every transition, every path and the block rewrites of every cycle. These are the first
proved sweep rules of this machine. First look at the tape between left-end visits: a string of 1-runs of sizes 1, 2 and 3 with deep irregular rewrites (hundreds of symbols) between visits and a fixed right end. Most turns (202,000 in 3e7 steps) are inside the tape. Not decoded further.

## An active zone and a trail (24 December 2026, evening)

`py/trail.py` takes one snapshot per period at the right end. Measured on 6e6 steps (225 periods) and 1.2e7:

- the right end moves by exactly 14 cells per period;
- with the right ends aligned, a long right part of the tape is the same in every later snapshot (999 of 1,371
  cells at step 8e5, 3,345 of 4,041 at step 6.7e6): a **trail** that each period moves 14 cells to the right
  unchanged and gets about 14 new cells at its left end;
- the rest, a **zone** of 180 to 940 cells at the left end, is rewritten every period to a depth that varies
  like a carry (usually the last 40 to 150 cells, sometimes all of it).

In words of runs of 1s (a = `1 3`, b = `1 7`, c = `1 5`, X = `12`, W = `10`) the trail reads `...XaXaaaXaaaXbaaaXaXba...`.
A halt needs E to read `0 0`, that is A or B on `1 0 0`, or C on `1 1 0 0`; pairs of 0s inside the tape exist only within five
cells of the head in 2e6 steps. Not proved, and the zone's rule is not decoded: the sweep rules of
`lean/Transducers.lean` describe each pass over the trail, but no statement about the trail as a whole is proved.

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

Open. Lean (`lean/Blank.lean`): the halting configurations, no halt in 10^4 steps (kernel) and 10^7 (`native_decide`). C: no halt in 2.5*10^10 steps (`c/trips.c`). Lean (`lean/Untouched.lean`, kernel): a halt is only possible on untouched tape at the right end. Lean (`lean/Rules.lean`, kernel): the shift rules `shiftB` (B over `(01)^n`) and `shiftC` (C over `(10)^n`), each leaving `(11)^n`, for every n and any surrounding tapes. The pass map is observed, not proved.

## Later

1. Done on 24 December: the two encodings are two spellings of one list of numbers (see "The tape is one list of numbers").
   Next: a proof that trips back to the right stay short compared with the tape (see "The only place it can halt").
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

## The tape is one list of numbers (24 December 2026, night)

**Two spellings of one list.** Most of the time the head works inside a short stretch of about 25 cells, a *packet*, that
moves slowly left, or sweeps right. Right of it a number k is written `(110)^k 1010`. A pass to the right rewrites this as
runs of 1s (`1 3`, `1 7`, `12`, ...), and the next pass to the left turns it back. So the two encodings seen before are
one list. The trail reads 9, 5, 9, 5, 4, 6, 2, 3, 9, 4, 3, 9, 9, 9, 9, 4, 3, 8, 3, 9, ...

**Which lists pass unchanged** depends on the numbers mod 4. Call a list *settled* if it splits into groups: a single number
that is 1 mod 4 (5 or more), or a number that is 0 mod 4 (4 or more), then any amount of numbers that are 2 mod 4, then one that is 3 mod 4.

**Proved in Lean** (`lean/Trail.lean`, kernel, no axioms beyond `propext` and `Quot.sound`): for every settled list, of any
length and with numbers of any size, the head crosses it to the right from state C to state C, and the packet's pass back to the
left writes the same list again, 14 cells further right (`trail`). This is the first statement about the trail as a whole.

**Measured** (`py/settled.py`):

- 60 of 60 random settled lists put into the tape pass unchanged. Of 60 lists spoiled at one number only 2 pass, so
  "settled" is nearly, but not exactly, the right condition.
- In the first 5*10^6 steps, at all 158 turns to the right after a long pass left, the list right of the head is settled from
  the first number (118 times) or after at most 7 numbers; the last two numbers belong to the right end.

**The zone.** The unsettled numbers near the turn, 1s, 3s in the wrong place and numbers with other separators, turn the
packet round and get rewritten. Some periods have one turn there, others more than 100, and the order looks random. When
the packet gets out, it leaves settled numbers behind on the right. No rule was found for how many turns a period
needs, so the machine is not decided. A halt could only happen in the zone or at the ends of the tape, as long as the list right of
the zone is settled.

## The only place it can halt, and the way back there (24 December 2026, night)

**A halt needs untouched tape** (`lean/Untouched.lean`, written by `py/untouched.py`, kernel, axioms `propext` and
`Quot.sound`). Mark every cell that the head has not visited yet. `halt_from_blank`: if the run from blank tape halts, then at
the halt the cell under the head and all cells to its right have never been visited. So the head must come back to the right end of
the visited tape. The proof is a closed set of 932 local situations (state, head cell, 4 cells on each side) plus one
condition farther out: going away from the head, a visited 0 is always followed by a visited 1. Earlier n-gram deciders missed this because
they do not tell a visited 0 from a cell that was never visited.

**The end that halts** (`c/ends.cpp`, measured). Random lists of 3, 4 and 8 numbers from 1 to 12 were put in front of blank tape.
The only one of the 144 endings that ever halts is `2 1`, and lists ending in `2 1` halt in 58 to 73% of the cases.

**The head no longer goes there** (`c/trips.c`, 2.5*10^10 steps). The last new cell on the right was touched at step 26,891,824.
Since then the left end moves left by about 0.00032 cells per step. At step 2.5*10^10 the right end is 7,952,690 cells from the left end,
and the deepest trip back after step 5*10^7 is 9,298 cells.

Trips between two new left cells have an exponential tail. Beyond 3,000 cells the mean excess is 708 +- 9 cells, and 731 +- 19, 683 +- 18
and 709 +- 13 in the three parts of the run, so it does not grow with time.

**Estimate.** With that tail (a factor e every 700 cells), a trip over the whole tape after step 2.5*10^10 has probability
about e^(-7,950,000/700), or 10^-4,900. This assumes the tail goes on as measured far beyond the deepest trip seen.
It is not a proof.

This replaces the picture above for later times. The 158 turns of the section above are all from the first 5*10^6 steps, when the head still
reached the right end once per period.

## Is the right end safe for every tape in front of it? (27 December 2026)

A halt needs the head to come back to the right end. If the end that the run left behind at step 26,891,824 were safe for every tape in front of it,
the machine would never halt, and no bound on the depth of the trips would be needed. `py/right_end.py` and `c/escape.cpp` test this. They read the last 14
cells whenever the head is 60 cells from the end after a visit.

- **In the machine's own run the end is always one of 13 words.** This holds for all 382 readings from step 2,618 to step 27,000,000 (`py/right_end.py`).
- **The 13 words are not a closed list.** With the last 27 cells of the real end kept, a left tape of 606 cells leads to a 14th word, `11011010101101`. With 30 cells
  kept, a left tape of 455 cells does the same. Both tapes were continued about 43,000 times with random cells farther left, and no continuation halted.
- **With only 21 cells kept there is a halt**: behind a left tape of 44 cells the machine halts at step 2,374. So a proof has to use more than the last 21 cells.
- **With 40 cells kept, nothing was found**: 574,000 guided runs of `c/escape.cpp`, which continues the most promising tapes more often, never left the list and never halted.
  This is no proof. The same search needed 198,000 and 328,000 runs for the two tapes above, and three other searches with 27 cells (497,000, 78,000 and 76,000 runs) found nothing.

So the tempting statement "the end is always one of these 13 words, whatever is in front of it" is false for short ends and open for 40 cells. Checks that remember a
window of up to 24 cells on each side, and treat the end as one cell with exact visits, reach a halt or run out of time (the program was not kept). This agrees with the results of
`endgame.cpp` and `pieces.cpp` in [`END_SCREENS.md`](../END_SCREENS.md).

```sh
python3 -B py/right_end.py                                       # checks the three tapes and the 382 readings
g++ -O2 -o /tmp/escape c/escape.cpp && /tmp/escape 18 60 1       # cells kept, seconds, seed; this one finds a halt
```

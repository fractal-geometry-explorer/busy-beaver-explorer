# Group C notes (21 November 2026): R04 base-4 counters of walls

Machines: 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA, 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---,
1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD, 1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE and its twin
1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD.

**No halt found. Exact bounds unchanged** (the region-memo bounds in holdouts/regaccel.json stand: 6.98e153, 1.19e283,
3.19e314, 8.56e262, 1.18e246). New: a top-part forecast that follows the top-level timer events far past those bounds
(in overflow cycles, not steps), with no halt at any of them.

## What I tried, in order

1. regaccel growth (machine 1, 600 s, mirror K=6): digits of the step count 107/120/127/131/135/.../145 at 60/120/.../600 s,
   ~2 digits per minute at the end and slowing (new region entries all the time). Warning: regaccel's `run(seconds)` raises
   Budget inside a recursion, so calling `run` again on the same Sim continues from a corrupted tape (I got a bogus "halt"
   that way). Never resume a Sim after a deadline.
2. `cmacro.py` (in holdouts/1RB0LF_.../py/): the macro4 hierarchy with *condition keys* — keys hold only walls, runs < 8 and
   parities; each comparison a derivation makes on a symbolic run is recorded as a linear condition, checked at each use;
   cycle skips only when the composite round is a translation. Exact; tested against plain digits.py sweeps (machine 1:
   4,472 landing points / 2.0e6 sweeps and 272 / 3.0e5, 0 mismatches). Machine 1 from 3.55e38: 4.79e63 in 600 s (macro4 got
   2.97e52 in 300 s). Not competitive with regaccel at depth: in this counter the digit count grows only by about one per
   7 overflow cycles (births at overflows, merges at the bottom), each cycle multiplies the steps by only ~1.2, and every
   cycle needs fresh macro derivations near the bottom.
   One finding on the way: a "sink" digit (W3 -> W2 -> W1 -> W3 next to a [1]W0, eating carries for ~1e18 rounds) stalls
   macro4 at states like `[0]S [0]W1 [10718]W3 ...`; condition macros + composite translation skips pass it at once.
3. **Top-part forecast** (`forecast.py`): the top P digits only receive carries from below; the lower part only decides
   *when*. Keep the top P digits of an exact state, replace the rest by 3 zero digits with runs 1e60, run that reduced
   tape exactly (cmacro), snapshot at each overflow, and jump K cycles at once while the top part's cycle is a translation
   (D_i per run). Validity: a merge at index j changes only digits j-1, j, so the forecast holds until the real run at
   index P-1 is used up (lifetime run/|D|; merges above only lengthen it). Validation exact-vs-reduced top sequences:
   machine 1 1,984 events (P=16, 0 mismatches; P=9 fails once merges pull fake digits into the window, as expected),
   machine 3 261 events, machine 2 20, machine 4 9 — all 0 mismatches.

## Results per machine (forecast; "cycle" = overflow cycle counted from the state named)

- 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA: from the exact state at 4.79e63 (cmacro run), P=42, horizon 2.26e6 cycles:
  timer events at cycles 10,968 (run 11,231,167 at index 5), 1,742,014 (index 6), 1,805,240 (left-edge run 7,220,965), all
  W0 W0 merges; extended to 1.1e8 cycles (events at 60,257,693 and 99,372,823). No STOP. Per cycle the run at index i
  loses 4^i. Scale: ~0.087 decimal digits of steps per cycle here, so cycle 10,968 ~ 10^1000 steps.
  The first top-level timer events of the 3.55e38 state (runs 10,759, 3,662, 169,369, 119,655) happened before 4.79e63
  in the exact run (no halt); regaccel's 1e154 also covers them.
- 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---: from 2.88e90, P=19, horizon 1.09e6 cycles: left-edge run 218 used up at
  cycle 216, 5,888 at 812, then 11,735, 15,803, 26,726, 37,649, ... (117 non-translation cycles), no STOP.
- 1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD: from 1.58e90 (block before END 205), P=36, horizon 3.3e6 cycles: END
  absorbs at cycle 203 (new block before END 1,037), again at 1,241 (16,639), 17,882 (12,972), 30,854, ...; 345
  non-translation cycles, no STOP.
- 1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE (start A): from 5.71e90, P=40: timers move -3, -8, -32, -128 words per visit;
  the 1,191,614 timer (~9,300 cycles) and others used up and refilled; 28,389 cycles, no STOP. Slow (each refill cycle
  derives new macros; one cycle near 28,390 took > 10 min, the top part collapses W2 [0]W0 pairs one level at a time).
- 1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD (= 99198 from state B): from 3.10e89, P=40: 124,266 cycles, no STOP.

## Next deciding events

- machine 1: run at index 41 (horizon, 2.26e6 cycles; ~1.1e8 with the extension argument);
- machine 2: run at index 18 (~1.09e6 cycles); machine 3: run at index 35 (~3.3e6 cycles);
- machines 4/5: the next timer exhaustions beyond the cycles reached; the top timer (~1.13e6 words, -3 per visit) lasts
  ~3.5e5 cycles. A faster machine-4 forecast needs the right-end map written in closed form (README "For later").

## Files (all under holdouts/<machine>/)

- 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py/cmacro.py, py/forecast.py (the code); the other four machines:
  py/forecast.py (wrapper with the machine's config). README sections, one status.json claim each (trusted), and py/state_*.json (the start states, a few KB). Tests: `py/forecast.py test` OK on 1RB0LF_... (342 top events, 0 mismatches) and 1RB---_1RC1RF_... (253 events, 0 mismatches).
- Scratch (not kept): pickles of the forecast end states.

# Lead 38: residue closed sets for the two 1RB0RB_1LC1RA machines (5 December 2026)

Machines: 1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC (M1) and 1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA (M2).

## Outcome
- No residue closed set found for either; for M1 one cannot exist uniformly in the counter length.
- **M1: short counters halt.** From `Q (01)^m A> 1` (Q = Q.txt, the 84-cell prefix at step 235,323) the machine
  halts for m = 6 (10,242,162 steps), 7 (14,353,798), 8 (9,883,538), 9 (650,522,774, second arrival), 10
  (14,655,530), 32 (34,310,997,492) — all exact C (`arr.c`) — and 39 (~1.90e12, mrun). Lean `native_decide` proofs
  for 6, 7, 8, 10 in the repo (lean/SmallCounters.lean). m = 11..20: no arrival within 1e14 (`lr_m*.txt`).
  The README had said these arrivals were non-halting: mrun mode 2 stops at the left record, which is E about to
  read 0, one step before the halt.
- **M2: left-end parity law.** Leftmost length a: `c_lead` sets a = 4 (singleton second block); a pass stopping at
  a singleton second block maps a -> a-2 (a>=3), 2 -> 1 (second block becomes 1^3), 1 -> 2 (new left cell)
  (`lend.py`). m = 0 run: 4 -> 2 (4.91e8) -> 1 (1.509e9) -> 2 (4.79e10) -> 4 (c_lead, 8.91e10), no halt. So the mod-2
  lattice is crossed and gives no invariant.
- rwlcps sweep (`rwlcps_sweep.sh`, 288 settings per machine: LEN 1/2/3/6, T 2/3, M 3/6/1, K 2..6, OFF 0/1): all
  UNKNOWN (abstract halt) or LIMIT. Results in `rwlcps_*.txt`.

## Files
- `arr.c`: exact simulator from a given tape (prints left records, HALT). `arr2.c`: also prints the leftmost 40 cells
  whenever they change after the first left record.
- `sim.py`, `lend.py`: Python helpers; `lend.py` gives the M2 left-end law.

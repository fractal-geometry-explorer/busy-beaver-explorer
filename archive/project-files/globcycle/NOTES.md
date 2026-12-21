# Whole-tape translated cycles in the reduced (run-length block) model

Thread "Find cycles in reduced block models", started 4 Dec 2026.

- `globcycle.py` (to go in tools/py/bbtools): GlobSim = RecSim (rleaccel_rec) + at sample points (head facing the blank
  end; or every turn) keys the WHOLE tape by block symbols, keeps 16 occurrences per key, looks for occurrences
  i, i+p, i+2p with equal count-change vectors, then proves the cycle by RecSim.try_prove with the window = whole tape,
  stopping at the p-th return of the shape, and with each variable's minimum = its value at the cycle start (sound
  for a never-shrinking rule; lets inner rules with large minimums apply symbolically). No shrinking length => never halts.
- `verify_hit`: replays one concrete period with plain macro steps (no rules) and checks state, every run and step count.
- Validation: 1RB1RA_1RC1LB_1LD0RA_1LA0LE_---0LF_0RC0LB (busycoq CubicMachines TM41, nonhalting) is caught at K=1 in
  18 s: B facing left at the blank end of 1^x, x = 2 mod 4, x >= 153610, goes to 1^(x+24). Checked concretely for
  x = 30, 1002, 153610 (`ver.py`).
- PR 125's machine and the SOBCv10 machine: out of reach (run-length runs stay near 10^7.5 steps in 150 s).
- Sweep: longrun job `globcycle-sweep-494` (494 machines not decided in the repo, best K from accel_runs.json with edge
  sampling + K=1 with turn sampling, 45 s each).

## 4 Dec, 04:00 UTC: one false hit, fixed
The sweep reported 1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE (K=4b) as a global cycle with deltas [1, 0]. It is
false: the proved rule was a one-cycle Collatz rule of rleaccel_rec (split proof x1 = 4w ending affine in w:
x0 -> x0 + 3w + c, x1 -> w + c'), whose `deltas` field is not the change of the lengths. globcycle.py read deltas
and called it forever. Fixed: a rule with rule[9] (Collatz row) set is never "forever". verify_hit now checks the
rule's own prediction (start + deltas, exact step polynomial) by plain macro steps, not just one observed period
(the old check passed on the false hit). The symbolic replay itself was checked step by step against a plain run
(55 steps, all equal). Negative results of the running sweep are unaffected.

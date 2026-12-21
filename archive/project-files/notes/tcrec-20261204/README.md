# Late translated cyclers inside the accelerators (4 Dec 2026)

PR 790 (busy-beaver-explorer): Lin's record test on the run-length tape.
- `tools/c/rleaccel.cpp --tc` and `tools/py/bbtools/tcrec.py` (TCSim on rleaccel_rec). At every moment the head
  faces the blank end, compare with earlier such moments in the same macro state (last 400 + anchors at events
  1, 2, 4, 8, ...). The simulator tracks the deepest far-stack run touched since (plain step: top run; cycle jump:
  its W-run window). Equal far stack over that stretch => repeats forever, shifted.
- Tests: `tools/tests/test_tcrec.py` (random 4-state verdicts checked by direct runs 5 periods further; BB(4), BB(5)
  get none; C++ and Python agree).

## Validation (holdouts/benchmark, 127 decided machines)
- No wrong verdict (C++ 45 s auto; Python 10 settings x 5 s).
- 0 closed at that budget. Run alone at 6b for ~5 min, it closes the N1 machine
  1RB0LA_1LC0RD_0LD1LA_1LF0RE_1LB1RE_1RD--- (busycoq PR 63): cycle found at 1.25e15 steps, macro 76,995 -> 160,958,928.
- The other upstream late cyclers (PR 43, 61/62 incl. 1RB1RD_1LC0LE_1LD0LB_0RB0RA_1RD1LF_0LC--- from 2.67e28, 71, 125)
  start past what our accelerators reach (they reach 1e9 - 1e15 in minutes). Bottleneck: acceleration, not the test.
  RWLAccT uses 40-cell word blocks for the 2.67e28 one; our K <= 6.

## Sweep of the 497 open holdouts (longrun job tcrec-sweep-497, auto, 240 s each, 7.1 h)
- No translated cycle, no halt. 87 runs stopped at the C++ overflow limit (2^250 steps / 2^100 run length).
- Median depth 10^12, max 10^40.
- 129 machines ran deeper than any "No halt in the first ..." claim on their page (88 of them were at 10^9):
  recorded in holdouts/accel_runs.json and their pages (same PR). List: deeper-machines.txt. Three reruns at the
  recorded K and macro count gave the same step counts.

Results per machine: /mnt/project-files/jobs/tcrec-sweep-497/gen/<newest>/res/.

# Work item 37: particle model of the mirror pair (G01)

Machines: 1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB and its mirror 1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF.
Code (repo branch claude/project-thread-c1r83j): holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/py/particles.py,
c/returns.c, py/gliders_lean.py -> lean/Gliders.lean (15 theorems, kernel-checked).

- Model: configuration at returns of the head to the left end = list of nonstandard items; each visited glider updated
  by an exact local TM run (window: left end + <=3 words + glider + <=3 words + real right part up to the turn point).
  Odd return (sweep shifted by 3 cells, lo shift -1) => left end births g1 = 1^4 00 1^12 00 three visits later.
- Checks: one-step exact at all 55,393 (mirror 49,962) returns to 1e10; free run equals msim (K=10) at 5,335 (6,375)
  checkpoints to 1e16 (far_*.log).
- Glider: 7 shapes, passes at 20.2 and 12.2, +26 cells / 7 visits; speed of glider k = (26/7)(2/7)^(k-1) cells/return.
- long_*.jsonl: free runs of 35M returns (snapshots every 20k returns, births with source, right-end growth).
- merge_tally_heuristic.txt: proximity-tracked outcomes of near collisions over 3M returns (heuristic tracker).
- No local run halts (~200 distinct up to 1e10). Open: finiteness of reachable shapes.

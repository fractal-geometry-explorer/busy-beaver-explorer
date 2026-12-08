# Data for runners-and-walls.html

`../data/nearmiss.json` holds the 22 frozen `2 0` emissions ("near misses") of the three runs of the table
1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE (from A, from F, mirrored from D) in their first 10^11 steps.
For each: the tape at the emission three before it, cut a little right of the near miss, the window length in
sweeps, and what the next runner did (`merge`: sweep at which it merged with the frozen 2, `nextE`: sweep of the
next emission, `short`: blocks between it and the 2 when that emission came).

How it was made:

1. `frames.sh`: the particle model (`holdouts/1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE/particle-model/pmc.cpp`,
   compiled to `/tmp/pmc`) dumps the block list at every sweep start of each window, using the emission logs
   of `py/emissions.c` (`emissions_start{A,F,D}_1e11.txt.gz`, columns: cycle, step, 0, cell, value, value to
   its right, nearest 0-block) to find the windows.
2. `gen.py`: cuts each start tape and runs the bare machine on it (cell by cell), checking that every sweep start
   of the window gives the same cells as the uncut particle-model frame (up to 60 cells before the cut) and that
   the head never reaches the cut. Early events (before step 10^5) are taken from a raw run from blank tape.
3. `outcome.py`: replays each window and records `merge`, `nextE` and `short`.

The page re-runs each window in the browser and checks that the near miss falls at the recorded step.

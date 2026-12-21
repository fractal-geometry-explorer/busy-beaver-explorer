# Near-miss calibration on the real orbit (5 December 2026, item 23 of leads-50-20261205)

Machine 1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD, halt hunt halt-hunt-3 (at 4.01e13 passes when this was done).
Question from compute-triage-20261204: past 1e14 passes only if the near-miss count on the real orbit to date still
supports at least 0.2 expected hits per tenfold of passes.

## What was counted

Zigzag starts t(a, j, r) with a = 1 mod 3 and j even, by d = r - floor(a/3) - 2 (y) or - 3 (Y); d = 0 halts.
Uniform model: 1/4 * sum 1/N starts per value of d (N = a + j + r), y and Y together.

- `ncal.c` (crun.c's pass code, one pass at a time, no tables) counts every start exactly for |d| <= 16 and in
  bins of |d| up to 2^31, from a state file. `mkstate.sh` turns a crun log line into a state file.
- segA: the real orbit replayed pass by pass over passes 1e11 to 1e12 (90 segments of 1e10, from the crun log lines;
  sum 1/N = 1.142). segB: 1e9 passes from each of 52 saved states between 1e12 and 4.01e13 (a sample).
- `python3 agg.py segA segB` prints the tables. Earlier data: c/near_1e11.txt (passes 0 to 1e11, prun).
- |d| <= 3 over the whole orbit to 4.01e13 is complete from the crun logs (crun prints every such start).

## Results

1. The density near the boundary is the model times a constant **0.896**, the same at every scale and depth:
   |d| from 2^10 to 2^31, both signs, over 1e11-1e12 (millions of starts per bin, ratio 0.894 to 0.897) and in the
   1e12-4e13 sample (0.882 to 0.909). No trend with depth, no difference between d > 0 and d < 0.
2. Near the halting row the counts agree with that constant:
   - |d| <= 16, passes 0 to 1e12: 93 seen (84 before 1e11, 9 in 1e11-1e12) vs 95.1 expected with the 0.896 factor.
   - |d| <= 3, whole orbit to 4.01e13: 16 seen vs 23.1 expected (chance of 16 or fewer: 8%).
   - d = 0: none, vs 3.3 expected (chance 3.7%). That is the only evidence against the model, and it cannot be
     separated from bad luck without more hits.
3. Calibrated hazard: 0.896 * 1/4 * 0.4958 per unit of ln(passes) = **0.256 expected hits per tenfold** (old figure
   0.24). Above the 0.2 bar.

## What it means for the hunt

- 4.01e13 to 1e14: 0.10 expected hits.
- At the current rate (about 6.8e12 passes per core-day), lambda is 0.0076 per core-day at 1e14. It falls to the
  triage floor of 0.005 at about **1.5e14 passes** (about 7 more core-days after 1e14).
- Recommendation: continue past 1e14 to 1.5e14, then stop unless a new speedup lands. Do not go to 1e15.

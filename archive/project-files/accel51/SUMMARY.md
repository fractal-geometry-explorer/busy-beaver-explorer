# Acceleration of the 51 "plain simulation only" holdouts (10 Dec 2026)

List: notes/upstream-lessons/plain-sim-only-51.txt. Thread "Accelerate the 51 simulation-only machines".
Raw results: accel51/batch1_results.json (rleaccel_auto), jobs/accel51-bj-s*/gen/*/results.json (blockjump),
accel51/summary.json, accel51/g12hyb/ (hyb.py logs), jobs/1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA-bjdeep.

## What was run
- rleaccel_auto.py, 600 s, on 28 machines (bouncers, G05-G10, the Collatz-like one): 10^8.3 to 10^11.0 steps, all
  below the existing direct runs. The remaining 23 were not run (the 2-minute sweep of 3 Dec gave the same picture).
- blockjump, 900 s, on all 26 G11/G12/G13/Collatz machines (600 s for two).
- G12 word-and-counter family: the family's own validated hybrid simulator hyb.py, 3,000 transients or 28 minutes.
- tqs (kernel-checked Quick_Sim): 30 s probe on the base-3/2 counter: 4·10^6 steps. Not pursued.
- slicememo: fails on the base-3/2 counter (bad_alloc / no-wall-run).

## A. Deep now (18)
| machine | group | depth | how |
|---|---|---|---|
| 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC--- | G12 | 2^4547 | hyb.py, 1,173 transients (new) |
| 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB--- | G12 | 2^7386 | hyb.py, 560 transients (new) |
| 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC--- | G12 | 2^7386 | hyb.py, 560 transients (new) |
| 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA--- | G12 | 2^3041 | hyb.py, 1,391 transients (new; long run of one-unit collisions from transient 794) |
| 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC--- | G12 | 2^7059 | hyb.py, 485 transients (new) |
| 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE--- | G12 | 2^632 | hyb.py, 3,000 transients (new) |
| 1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA | G11 | 1.24·10^264 | blockjump, 100-minute longrun job (new); stalls there (no further jump found) |
| 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE | G11 | ~10^1099 (README, vx.py); 10^37.7 blockjump (new) | |
| 1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA | G11 | same program as its twin; 10^37.6 blockjump (new) | |
| 1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF | G11 | 2.39·10^248 (README, clock.py) | blockjump only 10^7.7 |
| 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF | G10 | tape 2^2764 cells (README, PR 93 engine) | |
| 1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB--- | G11 | 10^92 blockjump (new); Lean word run 2,000 rounds | |
| 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA | G11 | 10^29.8 blockjump (new) | |
| 1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB--- | G12 | 3.4·10^23 (README) | blockjump 10^7.4 |
| 1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC | G11 | 1.67·10^188 chain2x (mirror, thread "Try chain2x on F08..."); 10^22.4 blockjump (new) | |
| 1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD | G11 | 1.93·10^160 chain2x (same thread) | blockjump 10^8.4 |
| 1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA--- | G11 | 10^19.3 blockjump (new) | |
| 1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC--- | G11 | 10^18.8 blockjump (new) | |

## B. Counters where every generic tool stalls below 10^11 (10): need a decoded model first
G11: 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB (10^10.6), 1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD (base 3/2; the
#144 carry-algebra candidate), 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE,
1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB. G12: 1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---,
1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE, 1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---,
1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---. G13: 1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF. Collatz-like:
1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB. (chain2x, tried by its own thread, also stays at 10^9 to 10^11 on these.)

## C. The rule-102 bouncers (6): one shared model, a bitset engine possible
1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---, 1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---,
1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- (G09), 1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE,
1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE, 1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE--- (G08).
The bulk round trip is a running XOR on 4-cell letters (Lean, Sweep.lean/Bulk.lean), the right end is a small machine
fed one bit per round. An engine with the bulk as a bitset (O(L/64) per round trip) and the two ends simulated
directly would run ~400x faster than chunkrun; since the end must be simulated every round, depth grows like
(rounds)^2, so the realistic target is 10^16 to 10^17 (a few hours per machine), not astronomically deep.
Batching rounds with Lucas' theorem (P^(2^j) is a stride-2^j prefix XOR; the end's input bit is a sum of
[(t-s) & (N_t-1-m) == 0] terms) could reach ~10^18. Not built.

## D. Bouncers and other chaotic machines (17): decode first
G05: 1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---, 1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---,
1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---. G06: 1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---,
1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB. G07: 1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA (halts-iff model exists),
1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB, 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC. G08:
1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC, 1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD,
1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---, 1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---. G09:
1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD, 1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA (BitModel halts-iff),
1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---, 1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC,
1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB.

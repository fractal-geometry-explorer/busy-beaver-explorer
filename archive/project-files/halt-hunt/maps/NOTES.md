# Map-orbit halt hunt (16 November 2026): F12/F04 reduced maps

No halt found. Logs in logs/, final checkpoints in checkpoints/ (resume by passing the same file to the program).
Programs (repo working tree, uncommitted): tools/c/redmaps.c, tools/c/doubling_phases.c, tools/c/gmp_decl.h,
holdouts/<m>/c/{psq.c, emap.c, xyz.c, yorbit.c}, holdouts/1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/py/ctxorbit.py.

| machine | map (proved halts_iff) | earlier | now |
|---|---|---|---|
| 1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE | Phases.lean next | 1e8 phases (native) | 1e11 phases, ~4.1e30 steps |
| 1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE | Phases.lean next | 1e8 | 1e11 phases |
| 1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE | Phases.lean next | 1e8 | 1e11 phases |
| 1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE | Phases.lean next | 1e8 | 1e11 phases |
| 1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD | Phases.lean next | 1e8 | 1e11 phases (2e10 pass starts) |
| 1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA | Map.lean mapc | 1e6 | 2e7 rounds, 6.1e6 bits |
| 1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE | Round.lean next | 1e6 | 2e7 rounds |
| 1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD | Macro.lean next | 3e6 | 2e7 rounds |
| 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE | Map.lean f | 3e6 | 3e7 steps, 6.5e6 bits |
| 1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE | Phase1.lean ph (closed form, proved equal) | 1.25e6 | 8e6 steps |
| 1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB | Map.lean emap | 8,598 epochs | 40,000 epochs, N 47,748 bits |
| 1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD | Model.lean nxt | 2,000 rounds | 9,500 rounds |
| 1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD | (no map; exact RLE sim) | 1.88e18 steps | 1.748e20 steps; new visits Y(2619541899), Y(7858625690) |
| 1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA--- | ctxmulti class rounds (extrapolated) | 40 rounds | 54 rounds past the direct run, 64 long blocks, largest 90 bits; checkpoint checkpoints/ck40.pkl (py/ctxorbit.py resumes it) |

Out of reach (not run): 1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC (Antihydra-type counter k=331,763 drifting up);
1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA (phase 3 needs ~1e101 iterates); 1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---
and 1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA (probviously halting after ~1e12 / 2^40 passes but memory-bound: the
divide-and-conquer needs ~1 bit per pass, >100 GB).

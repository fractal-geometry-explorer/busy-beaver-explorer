# Holdouts (515 list) with a halt-time estimate, 30 Nov 2026

Source: status.json / README of each machine in busy-beaver-explorer/holdouts (heuristic claims), longrun status.

## Halt plausibly within reach
- 1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD: hit chance ~1/(4N) per pass (calibrated on 1e11 passes, hazard 0.22). Median halt ~1e14 passes, ~1e41 steps (~3 weeks of one core). crun stopped 24 Nov at 5.7e11 passes (~2e34 steps), state.txt resumes.

## Probably halts (probability 1 or large in a random model), but far out of reach
- 1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: 8.9e-13 per pass (fair bits proved), ~1.1e12 passes expected; 4.3e9 checked.
- 1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD, 1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE, 1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---: needs a ~42-parity run, ~2^40 phases (n with ~1e11 digits).
- 1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA: Markov chain on word states; P(halt by 2^40 half-phases)=0.62; ~1e12 half-phases.
- 1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA: 2^-41 per empty-prefix visit, ~1e12-1e13 samples.
- 1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD: 1e-18..1e-13 per excursion, 1e13-1e18 rounds.
- 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC: median ~2e18 visits, ~1e55 steps.
- 1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF: more likely than not, after ~2^70 events.
- 1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA: ~0.4% per right-end visit, likely around visit 2^150.
- 1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA: 1/4 per phase from phase 3; phase 3 ends after a step count with ~1e101 digits.
- 1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB: ~1/3 per round, step count with ~1e21 digits.
- 1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC: 1/3 per epoch, exponent with tens of millions of digits.
- 1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE: halts w.p. 2/5 (else translated cycler), astronomically late.
- 1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE: 1/2 at end of epoch 4, 1/4 at epoch 5, ...
- 1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA: 1/5 per cycle, tower of exponentials.
- 1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE: ~1/4 per budget end; next end beyond computation.
- 1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---: 3.7e-4 per cycle step, phases with hundreds of digits.
- 1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA: beyond the fifth budget, ~2^1478 rounds.
- 1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---: ~0.28 expected hits per decade of sizes.
- 1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA, 1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB, 1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB: 0.01-0.03 expected halts per tape doubling, forever.
- 1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---: expected halts grow like log(steps); no timescale.
- 1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD: ~3.06^(1/p) steps, p unknown.
- 1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA: ~6% chance it ever halts.

## Deterministic forecasts of the next halt-risk point
- 1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA--- / 1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---: every forecast collapse (1e35, 1e54, 1e192, 1e228) passed without halt; probes say next ones don't halt. Runs at 7.7e258 / 2.0e255.
- 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB: collapse near 1e165 (already passed by 4.29e179 run). Twin 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD: next top-digit collapse near 1e560.
- 1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA: 8th right-end event not before wall visit 10^(8.73e146); run in progress.
- Base-4 wall counters 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA, 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---, 1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE, 1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD, 1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD: top-timer run-outs forecast after 1e63-1e90 steps do not halt.
- 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC: next run-out ~10^(10^11) steps.

## Probviously non-halting (computed chance of ever halting)
1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB 1e-28700; 1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA 1e-96600; 1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE 1e-20000; 1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB 2^-80000; 1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE <1e-200000; 1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD 2^-900000; 1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD <1e-10000; 1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC--- <1e-2490; 1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC ~1e-10; 1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF ~4e-9; 1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD ~1e-4; 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD--- <1e-3.

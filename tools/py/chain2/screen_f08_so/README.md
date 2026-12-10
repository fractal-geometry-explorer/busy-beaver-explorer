# chain2x screen of the F08 family and the shift-overflow counters (10 December 2026)

Follow-up 6 of `holdouts/TECHNIQUES.md` section 7: run the split-tape engine `chain2x.cpp` on the F08 family
("counter beside a chaotic edge or wall") and on the shift-overflow counters, and record how far it gets.

## What was run

* Targets (`targets.txt`): the 118 open holdouts that are in F08 (13 November family, 39 machines) or whose community
  class is "Shift-overflow bouncer counter" (94 machines); 15 are both.
* Screen (`screen.py`, longrun jobs `chain2x-screen-F08-SO-s0..s3`): `chain2x` built with `-DNW=32`, each machine in both
  orientations (as written and `--mirror`), 90 seconds per run, from blank tape. Results per run in `results.json`
  (`t` = steps reached, `events` = top-level events, `how` = how the run ended).
* Cross-check (`xcheck.py`, results in `xcheck.txt`): for each of the 45 runs that passed 10^13 steps, `chain2x
  --events-out` to about 10^10 steps and 10 event tapes (first 5 and last 5) compared cell by cell, with head position
  and state, against `tools/c/tapeat.c`. 450 of 450 match.
* Deep runs (longrun jobs `<machine>-chain2x-deep`, `-DNW=64`, one 110-minute chunk each, then stopped) for the machines where the
  screen beat every earlier run.

## Result

**No halt.** No run met the halting transition.

**F08 does not fit.** None of the 39 F08 machines passed 10^10 steps in either orientation (best about 10^8.9). Their
runs have no top-level events or only a few, and the engine spends its time replaying failed responses: neither side
of the tape is a lazy counter with a passive other side, so the split does not hold. F08 needs decoding first (as its
routes in `FAMILIES.md` already say), not this engine.

**The shift-overflow counters fit.** 37 of the 94 passed 10^13 steps within 90 seconds, 29 of them past 10^50. Most
of those already had deeper special-purpose runs (the G12 word family `1RB?RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_?---` to
2^3266, the countdown simulations of `1RB1LA_1LC1RD_1LA0LC_1RE0RB_...` to 10^1907, the rebuild macro runs to 10^17730,
and so on). For the machines below, chain2x goes far past anything recorded before (a ninth, `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA`, reached 2.02·10^19 in the screen, but its deep run spent its chunk inside one event, and a blockjump run of 10 December reached 6.23·10^29):

| machine | orientation | longest run before | chain2x (110 min, exact) |
|---|---|---|---|
| `1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---` | mirror | 2·10^10 (plain C simulation) | 4.48·10^258 |
| `1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA` | as written | 1.65·10^12 (direct run to the third overflow) | 1.05·10^219 |
| `1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC` | mirror | 1.98·10^17 (`cjump_wide.py`) | 1.67·10^188 |
| `1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---` | mirror | 1.07·10^10 (list rebuilds checked against a direct run) | 3.31·10^165 |
| `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` | as written | 2·10^10 (plain C simulation) | 1.93·10^160 |
| `1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---` | as written | 1.01·10^12 (`cjump.py`) | 5.80·10^106 |
| `1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---` | mirror | 5.34·10^27 (`cjump.py`) | 7.12·10^97 |
| `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` | mirror | 2.515·10^57 (its own accelerated run) | 6.23·10^149 |

`1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` and `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` are the same
table started in different states (see their READMEs); chain2x shows the same structure in both (372 events by about
4·10^61 steps, and 40 cuts in each deep run).

Every deep-run figure is from an exact run: `chain2x` checks every response it assumes and replays failures by plain
simulation (see `../README.md`), and the early tapes of each run match plain C simulation (above). The checkpoints
(state, events, cuts) are in `/mnt/project-files/jobs/<machine>-chain2x-deep/`.

**Engine limits seen.** Two runs stopped with a big-number overflow under `NW=32` (2048 bits; `1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---`
as written and `1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD` mirrored) at only about 10^8 steps and with no event, which
points to an internal count growing without bound in a misfit run rather than a deep run; with `NW=160` the second ran
on without overflow but also without events. 115 of the 236 runs had no top-level event in 90 s: in those the side the
engine treats as the counter is not one.

## Reproduce

    g++ -O2 -std=c++17 -DNW=32 -o chain2x ../chain2x.cpp -lpthread
    gcc -O2 -I../../../c -o tapeat ../../../c/tapeat.c
    LR_CKPT=ck python3 screen.py 0 1 90          # all 118 machines, both orientations (about 6 hours on one core)
    python3 xcheck.py MACHINE MIRROR 1e10 10     # cross-check one run

# Particle diagrams

One generator for the spacetime pictures of the families whose holdouts are best read as particles on a periodic
background, drawn from their **cycle-level models** and checked against the machines. The pictures are on
[`pages/holdouts/particle-diagrams.html`](../../pages/holdouts/particle-diagrams.html) (data in
`pages/holdouts/particles/`).

| family | machines | one row is | model used |
|---|---|---|---|
| `glider`: G01 glider collider (the mirror pair) | 1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB, 1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF | a return of the head to the left end | that folder's `py/particles.py` |
| `ps1110`: the (1110)^n particle system (leads item 11) | 1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE, 1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC, 1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB--- | a sweep start | `particle-model/pmc.cpp` (new `PMC_FRAMES` dump, off by default) |
| `wc4`: base-4 wall counters (leads item 10) | 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA, 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC--- | a right-end sample (one increment) | each folder's `py/digits.py` (`SPEC.sweep`) |
| `wc5`: base-5 wall counters on `0001` (leads item 10) | the five wall-counter machines 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---, _0RA0RF_1LB---, _0RA0RF_0LB---, _0RA1RF_0RE---, _0LE1RF_0RA---, and the three with `vsim.py` (_0RA0RF_0LA---, _0RA0RF_0LC---, _0RA0RF_0RA---) | a visit of the head to the leftmost cell (one increment) | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---/py/vsim.py` |

`vsim.py` was written for its own three machines; it is exact for the five wall-counter machines too once the cost of
crossing one background word is measured on their own tape (`WC5.wcost`; vsim measures it on its family's left end
`00`, where it comes out 0 for these). For the D machines the rows are the visits that start with D reading a 1,
the sample point of their README (the other visits move the head one cell).

## Usage

```sh
python3 tools/particles/particles.py list                       # the machines with a model
python3 tools/particles/particles.py check MACHINE --from 1e6 --frames 1000
python3 tools/particles/particles.py build MACHINE --from 1e9 --frames 400 [--every K] [--clip CELLS] [--svg]
python3 tools/particles/particles.py build MACHINE --source machine ...   # the same picture from a direct run
python3 tools/particles/particles.py build 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA --state state_3.55e38.json
python3 tools/particles/particles.py gallery --check            # rebuild pages/holdouts/particles/ (about 30 s)
python3 tools/tests/test_particles.py
```

`check` runs the model and a direct run (`psnap.c`) from the same start and compares them row for row: the whole
tape (positions and items), and the step count where the model keeps one (all but the glider model). In the
gallery every machine was checked for 1,000 rows from step 10^6 with no difference. Rows from far starts (10^9,
10^10, the saved states at 3.55·10^38 and 2.88·10^90 steps) are the model alone.

## Format

`<id>.json`: `kinds` (name, description, light and dark colour), `labels` (the exact words of the particles),
`frames`, one per row: `t` the step count (a string; null where the model does not count steps), `n` the row's
cycle number from the start, `lo`/`hi` the tape, `h` the head where it is fixed, `s` the particles as
`[x, width, kind, label]` in cells, and `note` for special rows (odd returns of the glider model). `check` holds
the comparison. `index.json` lists the diagrams.

To add a family: a class with `machines`, `kinds`, `model_frames(from, n, every)`, `machine_frames(...)` and
`check(from, n)`, added to `FAMILIES`; the page needs no change.

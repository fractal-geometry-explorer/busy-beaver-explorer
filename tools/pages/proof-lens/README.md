# Proof lens

The "How the proof works" sections of the machines decided by busycoq pull requests 137, 157, 158 and 159, and the
in-browser panels they embed. Each panel runs the bare machine from the blank tape and stops at the configurations
the merged Rocq proof talks about:

| proof | machines | the panel lists |
|---|---|---|
| `SOBC157.v` (157) | `1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD` and its mirrored siblings `1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---`, `1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---` | moments `(10)^a 11 u` with the carries `n` of `num u n b` and the check `Fit b (a + n)`; a calculator for the `Block` budget |
| `FT7Pair.v` (158) | `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB`, `1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC` | moments `C> P0 encI(W)` with the item list and the first condition of `ClA` that fails; a calculator for `iCall` |
| `Return436.v` (159) | `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` | the returns to the blank left end and the right half-tape as a word in `x = 01`, `d = 0111` |
| `M_1RB0LC_..._HHH1RE.v` (137) | `1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE` | the pure walls `0 1 Z^(k+1)` in state E, with the odometer of `T` runs beside them |

- `core.js`: the simulator and the sliced runner; `lenses.js`: the detectors and calculators; `ui.js`: the panel.
- `build.py` writes the sections into each machine's `status.json` (idempotent); then rebuild the pages with
  `python3 holdouts/build_pages.py MACHINE ...`. It also adds a note on the merged form of busycoq 156 (`SOC93.v`).
- `node check.js` runs the detectors in Node and prints the moments the sections quote: `X 6 [1]` at step 882,
  `X 7 [1]` at step 1,123 on the D-start sibling, the 129,023-carry entry at step 5,515 on the C-start sibling, the
  word `[B 3407 10702]` at step 54,486,506, the seed of `Return436.v` at step 625 (about a minute).
  `1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC` reaches its proof's word `[B 4077 12696; B 14721 69982]` at step
  2,219,125,345 (checked once with the same detector; not in `check.js`, which would take minutes).

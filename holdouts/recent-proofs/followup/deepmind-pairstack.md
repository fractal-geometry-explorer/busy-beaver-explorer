# DeepMind's 66 interleaved pair-stack reductions: what they contain (4 Dec 2026)

Source: google-deepmind/cryptids, pull request 58 (head `fdfcc90` of `bb6/stack-reduction-3`),
`BusyBeaver/BB6/Accelerations/StackReduction/`. These are the 66 machines on our list that the catalogue files under
"Interleaved Pair-Stack" (`/mnt/project-files/notes/deepmind-compile/pr55-58/families-by-machine.json`).

**None of the 66 files has a transition rule on stacks.** Each one states `HasStackReduction`. It encodes the tape
as digit runs of one symbol, of length `stride*a + 1`, separated by runs of the other symbol of length
`sep + b % maxSep` (`PairStack.encLeftParam` or a local copy, with one to six modes, each a state and a head
position). It then proves that the set of such configurations is closed under the machine until a halt. With
stride 1 the set is "every tape without a given forbidden factor": no `1111` for the twelve-machine (3,3) family, no
`000` for the (2,2) machines, and so on. Side conditions add little:

- `Inv341`: non-bottom separators have length 2 to 4.
- `Inv457`: the left stack is non-empty in one mode.
- `NoThreeR` and similar.

The two `def next` in the folder are helper DFAs, not step maps. So the reductions decide nothing, and halting is
compatible with every invariant they prove.

The one exception with arithmetic content is the stride-3 pair `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA` and
`1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA`. In both, every run of 0s has length 1 mod 3.

Simulation: `tools/py/nestsim` (nested run-length runs with proved cycle rules, validated against direct runs) reaches
no halt on any of the 66, and gets no deeper than direct simulation. See its README.

## The 66 machines

"our page" is the first keyword found in the holdout README that names an exact high-level model. "deepest claim" is
the larger of the deepest "No halt in the first 10^x steps" claim on the status page and the `accel_runs.json`
record. "residue signal" marks the machines with a residue pattern in `/mnt/project-files/closedsets/README.md`.

| machine | DeepMind encoding | extra invariant | our page: high-level rule? | deepest claim (log10 steps) | nestsim, 90 s (log10 steps) | residue signal |
|---|---|---|---|---|---|---|
| `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` | 0-runs, separators 1..3, stride 1 | - | - | 11 | 6.5 |  |
| `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA` | 0-runs, separators 1..3, stride 1 | - | - | 11 | 6.5 |  |
| `1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC` | 1-runs, separators 1..2, stride 1 | - | - | 14.273 | 8.4 |  |
| `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA` | 1-runs, separators 1..2, stride 1 | - | - | 9 | 8.6 |  |
| `1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB` | 1-runs, separators 1..1, stride 1 | - | transducer | 11 | 7.3 |  |
| `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD` | 1-runs, separators 1..1, stride 1 | - | exact macro | 9 | 7.9 | yes |
| `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---` | 1-runs, separators 1..3, stride 1 | - | - | 18 | 7.5 |  |
| `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` | 1-runs, separators 1..1, stride 1 | - | - | 9 | 7.2 |  |
| `1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---` | 0-runs, separators 1..3, stride 1 | No1111 | transducer | 9 | 9.8 |  |
| `1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD` | 1-runs, separators 1..3, stride 1 | - | - | 11 | 7.1 |  |
| `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---` | 0-runs, separators 1..3, stride 1 | No1111 | - | 11 | 10.9 |  |
| `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---` | 0-runs, separators 1..3, stride 1 | No1111 | transducer | 10.37 | 10.7 |  |
| `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---` | 0-runs, separators 1..3, stride 1 | No1111 | - | 9 | 9.3 |  |
| `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` | 1-runs, separators 1..1, stride 1 | - | - | 17.847 | 8.9 |  |
| `1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---` | 1-runs, separators 1..1, stride 1 | - | exact item-level | 7 | 8.4 | yes |
| `1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---` | 0-runs, separators 1..3, stride 1 | No1111 | exact macro | 9 | 9.7 |  |
| `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA` | 1-runs, separators 1..1, stride 1 | Inv161 | round map | 38782.1 | 19.3 | yes |
| `1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---` | 0-runs, separators 1..3, stride 1 | No1111 | exact macro | 9 | 8.1 |  |
| `1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---` | 0-runs, separators 1..3, stride 1 | No1111 | - | 11.131 | 10.9 |  |
| `1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB` | 1-runs, separators 1..2, stride 1 | - | exact macro | 14.096 | 9.8 |  |
| `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` | 1-runs, separators 1..3, stride 1 | - | round map | 12116.1 | 9.3 |  |
| `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA` | 0-runs, separators 1..3, stride 3 | - | - | 9 | 9.5 |  |
| `1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB` | 0-runs, separators 1..1, stride 1 | - | exact macro | 15 | 7.1 |  |
| `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` | 0-runs, separators 1..2, stride 1 | - | transducer | 9 | 7.3 | yes |
| `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---` | 0-runs, separators 1..3, stride 1 | No1111 | - | 9 | 10.5 |  |
| `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---` | 0-runs, separators 1..3, stride 1 | No1111 | macro machine | 9 | 10.6 |  |
| `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---` | 0-runs, separators 1..3, stride 1 | No1111 | macro machine | 9 | 9.8 |  |
| `1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---` | 0-runs, separators 1..3, stride 1 | - | - | 9 | 5.8 |  |
| `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---` | 0-runs, separators 1..3, stride 1 | No1111 | - | 9 | 9.8 |  |
| `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---` | 0-runs, separators 1..3, stride 1 | No1111 | - | 9 | 10.8 |  |
| `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---` | 0-runs, separators 1..3, stride 1 | No1111 | - | 9 | 10.0 |  |
| `1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---` | 0-runs, separators 1..3, stride 1 | - | - | 9 | 5.8 |  |
| `1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE` | 1-runs, separators 1..2, stride 1 | - | - | 9 | 7.7 |  |
| `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE` | 1-runs, separators 1..4, stride 1 | - | - | -1 | 10.4 |  |
| `1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---` | 1-runs, separators 1..1, stride 1 | - | - | 9 | 8.4 | yes |
| `1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA` | 1-runs, separators 1..2, stride 1 | - | - | 9 | 11.0 |  |
| `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---` | 0-runs, separators 1..3, stride 1 | - | exact macro | 15 | 7.0 |  |
| `1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---` | 1-runs, separators 1..2, stride 1 | - | exact macro | 9 | 10.3 |  |
| `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC` | 0-runs, separators 1..2, stride 1 | NoThreeR | - | 9 | 11.3 | yes |
| `1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB` | 0-runs, separators 1..3, stride 1 | No1111 | - | 9 | 10.0 |  |
| `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC` | 1-runs, separators 1..2, stride 1 | Inv681 | - | 11 | 6.4 |  |
| `1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB` | 1-runs, separators 1..3, stride 1 | Inv457 | - | 6130.1 | 8.5 |  |
| `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | 1-runs, separators 1..2, stride 1 | Inv5 | - | 9 | 8.6 |  |
| `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF` | 1-runs, separators 1..4, stride 1 | Inv341 | - | 16.42 | 7.8 |  |
| `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---` | 1-runs, separators 1..1, stride 1 | - | - | 11 | 6.9 |  |
| `1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC` | 1-runs, separators 1..3, stride 1 | Inv507 | transducer | 9 | 7.1 |  |
| `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` | 1-runs, separators 1..2, stride 1 | - | round map | 46615.1 | 11.4 |  |
| `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD` | 0-runs, separators 1..2, stride 1 | NoThreeR | - | 1000 | 11.3 |  |
| `1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---` | 1-runs, separators 1..1, stride 1 | - | - | 9 | 7.7 |  |
| `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` | 1-runs, separators 1..2, stride 1 | Inv397 | - | 9 | 8.7 |  |
| `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB` | 1-runs, separators 1..1, stride 1 | Inv437 | - | 7 | 8.7 |  |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC` | 1-runs, separators 1..2, stride 1 | - | - | 9 | 8.1 | yes |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE` | 1-runs, separators 1..3, stride 1 | - | - | 9 | 8.2 |  |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD` | 1-runs, separators 1..2, stride 1 | - | - | 9 | 8.8 | yes |
| `1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---` | 1-runs, separators 1..1, stride 1 | - | - | 1757 | 8.4 | yes |
| `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC` | 0-runs, separators 1..3, stride 1 | - | transducer | 9 | 7.3 | yes |
| `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` | 1-runs, separators 1..1, stride 1 | - | exact macro | 17.593 | 10.2 |  |
| `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA` | 0-runs, separators 1..3, stride 3 | - | - | 9 | 8.6 |  |
| `1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---` | 1-runs, separators 1..1, stride 1 | - | - | 9 | 10.6 | yes |
| `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` | 1-runs, separators 1..1, stride 1 | - | - | 9 | 7.7 |  |
| `1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC` | 1-runs, separators 1..2, stride 1 | - | - | 9 | 7.7 |  |
| `1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---` | 1-runs, separators 1..1, stride 1 | - | - | 9 | 6.1 |  |
| `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---` | 0-runs, separators 1..3, stride 1 | - | exact macro | 15 | 7.1 |  |
| `1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---` | 0-runs, separators 1..3, stride 1 | No1111 | - | 7500 | 10.8 |  |
| `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE` | 0-runs, separators 2..4, stride 1 | - | - | 9 | 6.2 |  |
| `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE` | 0-runs, separators 1..4, stride 1 | - | - | 9 | 5.9 |  |

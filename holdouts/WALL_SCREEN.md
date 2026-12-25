# Machines that can halt only after a regular stretch has run out (25 December 2026)

Which open machines keep a long regular stretch next to one end of the tape, and for which of them can a halt only come after that stretch
has run out? The test is a closed set given by two small automata with exits (`tools/lean/TM/DfaPairExit.lean`,
`tools/py/dfapair_exit.py`). An exit is a situation close to that end without the regular stretch beside the head. None of the machines
is settled by this.

**Selection.** In a run of 3·10^7 steps of each of the 460 undecided machines, 181 keep a stretch of period at most 20 of at least 30
cells at one end at every new cell there. 118 cases reach new cells at that end at least 40 times after step 4,000; only these were tested.

**Result.** The set closes, and the run itself never comes to an exit after the start, for seven machines:

| machine | end | period | situations | exits | Lean |
|---|---|---|---|---|---|
| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | right | 5 | 13,046 | 107 | [WallProof](1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA/lean/WallProof.lean) |
| `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA` | right | 8 | 36,884 | 107 | [WallProof](1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA/lean/WallProof.lean) |
| `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | right | 2 | 1,465 | 49 | [WallProof](1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/lean/WallProof.lean) |
| `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` | right | 1 | 13,523 | 234 | [WallProof](1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF/lean/WallProof.lean) |
| `1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD` | left | 6 | 13,751 | 62 | [WallProof](1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD/lean/WallProof.lean) |
| `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` | right | 1 | 5,205 | 105 | not written: `Edge.lean` there already proves more |
| `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB` | left | 1 | 5,205 | 105 | not written: `Edge.lean` there already proves more |

**Where it fails.**

- In 43 cases the closed set reaches a halt that is not at an exit, for every setting tried (up to 12 cells beside the head). For these
  machines the abstraction does not exclude a halt inside the irregular part. That does not show that such a halt is possible.
- In 61 cases the end does not hold still: when the head leaves it, the last 40 cells or so are not a short word and a clean stretch, so it is not
  a wall in the sense of the test.
- In 3 cases the head also turns near the end without a regular stretch beside it.
- The remaining 4 cases close only because the starting position is itself an exit or the exits lie on the run; that says nothing.

**Can the stretch run out?** `tools/py/wall_weights.py` looks for weights on groups of k + 1 neighbouring cells that pay for every loss
of the stretch. The least loss per entry of the head that stays unpaid (0 or less would settle the machine):

| machine | k | without weights | best weights |
|---|---|---|---|
| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | 5 to 8 | 3 | 2.5 |
| `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA` | 5, 7, 9 | 8 to 10 | 8 |
| `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | 5, 7, 9, 11 | 1 | 0.67 |
| `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` | 5, 7 | 2 | 2 |
| `1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD` | 5, 7, 9 | 10 | 6 |

The best weights do not improve with k, so this kind of proof fails for all five. For `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` the wall
model does not apply as it stands: its answers depend on the parity of the length.

**Following whole passes (25 December 2026, one machine).** For `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` a search that remembers more of the irregular
part only where a loss can go on does give a bound: at most 4 copies of the tail are lost while every run of ones is shorter than 12, at most 7 while
every run is shorter than 15. The machine's own tape has runs of up to 20, where the search does not close, so the machine stays open. A second result: no run of 22 or more is ever written while the tail lasts. See
[its README](1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/README.md).

## Do the runs of ones have a limit? (25 December 2026)

For `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` no 22 ones ever stand in a row in state C while the tail lasts, and Lean checks it (`tools/lean/TM/DfaPairRuns.lean`). Does
something like it hold for the other four machines with a Lean certificate? **No limit was proved for any of them, so there is no new Lean theorem here.** For two
of them a limit that rests on short pieces of the tape cannot hold. The program is `tools/c/run_growth.cpp`; all numbers are computed, not proved.

| machine | longest inner run of ones in each decade, ending at step 10^6, 10^7, 10^8, 10^9, 10^10 | longest run reached by bad left parts | verdict |
|---|---|---|---|
| `1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD` | 2,171 at 10^7, 3,758 at 10^8 | not needed | no limit in sight: the runs grow with the tape |
| `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA` | 19, 29, 39, 53, 53 | `(1110)^m (10)^m`: 62, 120, 240 for halves of 60, 120, 240 cells | none from short pieces |
| `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` | 27, 24, 30, 35, 37 | 46 and 47 with 60 and 240 cells | open |
| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | 11, 13, 14, 14, 17 | 30 and 37 with 60 and 240 cells | open |

- **How the bad left parts are made.** A hill climb changes the cells beside the wall so that the longest run gets longer. It uses only windows of 10 cells that occur
  in the real tape, and starts with at most 8 ones in a row.
- **Why short pieces cannot give a limit for `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA`.** Long rows of `1110` and of `10`, side by side, turn into one run of ones about as long as each of them.
  A list of forbidden short pieces would have to forbid such rows. In 300 samples of its own run up to step 10^9 a row of `10` reached 49 cells and a row of `1110` 39 cells.
- **The two open cases.** For `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` none of the 961 pairs of repeated words of up to 6 cells without `00` gives growing runs. For
  `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` all 59 growing pairs (of 1,296, words of up to 5 cells) contain the word `100`, and rows of `100` longer than 8 cells were not seen in 300 samples of its first
  10^9 steps. That speaks for a limit. Against it: the record in the real run still creeps up in both. A backward search for a list of forbidden pieces for
  `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` did not end. This says little, because the same search did not find the known limit of `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` either.
- **Closed sets.** Automata that remember the last 5, 9 or 12 cells and count the ones do not give a limit for the two open cases: their closed sets contain runs of 60 or
  more. With 16 cells, or with the last 3 to 5 runs, the sets passed 4 to 6 million situations without closing.


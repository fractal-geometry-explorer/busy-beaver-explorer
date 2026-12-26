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


## Second screen: the stretch may be replaced while an older one protects the end (25 December 2026)

`tools/c/shield_screen.cpp` runs the closed set of `tools/py/shield_exit.py` on any machine. It is more general than the test above: the block at
the end may be short as long as a regular stretch lies within 40 to 160 cells behind it. The screen went over all 453 open machines at both
ends of the tape, with periods read off the run, up to 14 cells beside the head, and turns read off between steps 20,000 and 2·10^7. Machines whose run came to an exit were tried
again with turns up to step 2·10^8. It finds both machines for which the method was made, and all seven machines of the first screen.

**No machine is settled.** That would need a closed set without exits; the smallest number of exits is 51.

**For 46 machines the set closes** and the run comes to no exit up to at least 3·10^8 steps. For these, a halt needs a situation near that end that
the run has not shown (computed by the C++ screen; a theorem only where a Lean file is named).

| machine | end | period | turns | situations | exits | turns read off at steps | KF, KN, CAP, J | Lean |
|---|---|---|---|---|---|---|---|---|
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` | left | 8 | 4,635 | 105,218 | 16,946 | 300000 to 3000000 | 8, 4, 16, 90 | [ShieldProof](1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/lean/ShieldProof.lean) |
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF` | left | 8 | 5,105 | 103,458 | 10,211 | 20000 to 200000 | 8, 4, 16, 90 | [ShieldProof](1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF/lean/ShieldProof.lean) |
| `1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA` | right | 1 | 2,919 | 8,445 | 2,476 | 20000 to 200000 | 4, 4, 16, 40 | not written |
| `1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---` | left | 3 | 1,648 | 2,964 | 998 | 1000000 to 30000000 | 6, 6, 16, 40 | not written |
| `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | left | 2 | 3,248 | 8,895 | 2,236 | 20000 to 200000 | 4, 4, 16, 40 | not written |
| `1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD` | right | 1 | 1,707 | 25,213 | 17,324 | 3000000 to 20000000 | 4, 4, 16, 40 | not written |
| `1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB` | right | 2 | 4,428 | 19,207 | 11,569 | 20000 to 200000 | 4, 4, 16, 40 | not written |
| `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF` | left | 1 | 1,673 | 34,053 | 22,485 | 20000 to 200000 | 4, 4, 16, 40 | not written |
| `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` | right | 2 | 681 | 1,549 | 259 | 20000 to 200000 | 4, 4, 16, 40 | not written |
| `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` | right | 3 | 1,140 | 5,659 | 1,558 | 3000000 to 20000000 | 4, 4, 16, 40 | not written |
| `1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---` | right | 1 | 2,059 | 77,418 | 24,365 | 30000000 to 200000000 | 8, 8, 16, 40 | not written |
| `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` | left | 6 | 1,587 | 9,960 | 3,517 | 300000 to 3000000 | 6, 4, 16, 40 | not written |
| `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` | right | 1 | 11,631 | 78,457 | 54,665 | 20000 to 200000 | 4, 4, 16, 40 | not written |
| `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA` | left | 3 | 588 | 4,996 | 281 | 20000 to 200000 | 4, 4, 16, 40 | [ShieldProof](1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA/lean/ShieldProof.lean) |
| `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC` | left | 1 | 1,175 | 4,205 | 2,255 | 20000 to 200000 | 4, 4, 16, 40 | not written |
| `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` | left | 1 | 2,556 | 41,387 | 27,309 | 30000000 to 200000000 | 4, 4, 16, 40 | not written |
| `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` | right | 3 | 194 | 5,360 | 230 | 300000 to 3000000 | 4, 4, 16, 40 | [ShieldProof](1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD/lean/ShieldProof.lean) |
| `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` | right | 1 | 99 | 1,955 | 127 | 300000 to 3000000 | 4, 4, 16, 40 | [WallProof](1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF/lean/WallProof.lean) |
| `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA` | right | 2 | 333 | 845 | 80 | 20000 to 200000 | 4, 4, 16, 40 | not written |
| `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC` | right | 6 | 1,919 | 13,381 | 3,676 | 20000 to 200000 | 6, 4, 16, 40 | not written |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---` | right | 2 | 590 | 978 | 188 | 30000000 to 200000000 | 6, 6, 16, 40 | not written |
| `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` | right | 2 | 724 | 1,203 | 248 | 30000000 to 200000000 | 6, 6, 16, 40 | not written |
| `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` | right | 2 | 607 | 1,523 | 506 | 20000 to 200000 | 4, 4, 16, 40 | not written |
| `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA` | right | 8 | 50 | 3,150 | 118 | 20000 to 200000 | 8, 4, 16, 40 | [WallProof](1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA/lean/WallProof.lean) |
| `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA` | right | 6 | 60 | 2,655 | 92 | 3000000 to 20000000 | 6, 4, 16, 40 | [ShieldProof](1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA/lean/ShieldProof.lean) |
| `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB` | left | 1 | 1,175 | 4,205 | 2,255 | 20000 to 200000 | 4, 4, 16, 40 | not written |
| `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` | left | 1 | 1,175 | 4,255 | 2,303 | 300000 to 3000000 | 4, 4, 16, 40 | not written |
| `1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB` | left | 1 | 4,451 | 73,917 | 56,463 | 1000000 to 30000000 | 4, 4, 16, 90 | not written |
| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | right | 5 | 110 | 12,698 | 176 | 20000 to 200000 | 6, 6, 16, 40 | [WallProof](1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA/lean/WallProof.lean) |
| `1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD` | left | 6 | 60 | 2,655 | 92 | 20000 to 200000 | 6, 4, 16, 40 | [WallProof](1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD/lean/WallProof.lean) |
| `1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---` | right | 3 | 1,648 | 2,964 | 998 | 1000000 to 30000000 | 6, 6, 16, 40 | not written |
| `1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB` | left | 1 | 4,946 | 29,926 | 5,533 | 300000 to 3000000 | 8, 8, 16, 40 | not written |
| `1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB` | left | 1 | 4,993 | 131,792 | 8,508 | 300000 to 3000000 | 11, 11, 16, 40 | not written |
| `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | right | 2 | 74 | 1,457 | 51 | 20000 to 200000 | 4, 4, 16, 40 | [WallProof](1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/lean/WallProof.lean) |
| `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD` | right | 2 | 1,142 | 4,056 | 1,884 | 20000 to 200000 | 6, 6, 16, 40 | not written |
| `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD` | left | 1 | 4,665 | 11,867 | 5,288 | 300000 to 3000000 | 4, 4, 16, 40 | not written |
| `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` | left | 1 | 2,809 | 6,941 | 2,422 | 300000 to 3000000 | 4, 4, 16, 40 | not written |
| `1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC` | left | 2 | 7,889 | 27,567 | 17,478 | 3000000 to 20000000 | 4, 4, 16, 40 | not written |
| `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` | right | 1 | 50 | 1,674 | 99 | 300000 to 3000000 | 4, 4, 16, 40 | `Edge.lean` proves more |
| `1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF` | left | 1 | 1,680 | 37,494 | 19,068 | 20000 to 200000 | 6, 6, 16, 40 | not written |
| `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB` | left | 1 | 50 | 1,674 | 99 | 300000 to 3000000 | 4, 4, 16, 40 | `Edge.lean` proves more |
| `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` | left | 1 | 3,862 | 23,945 | 11,427 | 30000000 to 200000000 | 4, 4, 16, 40 | not written |
| `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF` | left | 1 | 1,622 | 29,364 | 19,236 | 20000 to 200000 | 4, 4, 16, 40 | not written |
| `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | right | 1 | 3,796 | 24,810 | 12,086 | 20000 to 200000 | 4, 4, 16, 40 | not written |
| `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` | right | 2 | 2,950 | 10,120 | 4,128 | 20000 to 200000 | 4, 4, 16, 40 | not written |
| `1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD` | left | 3 | 1,372 | 6,563 | 1,816 | 3000000 to 20000000 | 4, 4, 16, 40 | not written |

Three of them were new and worth a Lean proof: `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD`,
`1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA` and `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA`. A direct count to 1.5·10^10 steps
confirms that their runs come to no exit. For most of the other machines the folder already has something stronger, such as
an exact map whose orbit decides the halt, so no Lean file was written.

**Other outcomes**, best one per machine and end (906 cases):

| outcome | cases |
|---|---|
| the set reaches a halt that is not at an exit, for every setting | 311 |
| more than 3·10^6 situations, or a word at the end longer than 150 cells | 224 |
| no regular words near that end | 165 |
| the head turns near the end without a regular stretch within 160 cells | 116 |
| closed | 46 |
| closed, but the run itself comes to an exit, also with the later steps | 43 |
| fewer than 10 turns | 1 |

These say only that this method fails, not that a halt is possible there.

## How far the stretch ever falls back (25 December 2026)

The method that settled `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA` follows every loss of the regular stretch until none is left. It can only work if
the stretch, once built, never loses much. `tools/c/setback_screen.c` measures that for the 453 open machines at both ends: the setback
is the largest drop of the stretch below its longest length so far, over 2·10^8 steps. Three machines, whose
stretch is measured anew over its full length each time and so takes much longer, were run for 2·10^7 steps only:
`1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA`, `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` and
`1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD`. The second of them also has a growing stretch with a small setback (right end, period 1,
97,822 cells, setback 1); it is not in the table, because its README already shows that this wall collapses later.

**63 cases** have a stretch that keeps growing (periods up to 12) with a setback below 150 cells. "46, then 64" gives the setback after a sixteenth of the run and at its end. The last column is the outcome of the second
screen above at that end; the stretch protects the machine only where the set closes.

| machine | end | period | stretch at the end | setback | second screen |
|---|---|---|---|---|---|
| `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` | right | 3 | 2,182 | 46, then 64 | closes |
| `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` | right | 1 | 4,992 | 9 | closes |
| `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA` | right | 8 | 15,778 | 42, then 124 | closes |
| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | right | 5 | 8,321 | 2 | closes |
| `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | right | 2 | 5,366 | 9 | closes |
| `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` | right | 1 | 13,640 | 22, then 24 | closes |
| `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB` | left | 1 | 13,641 | 22, then 24 | closes |
| `1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC` | right | 1 | 3,956 | 10 | too large |
| `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA` | right | 2 | 6,134 | 5 | too large |
| `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` | right | 4 | 22,294 | 87 | too large |
| `1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---` | right | 4 | 15,574 | 0 | too large |
| `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` | right | 2 | 933 | 41, then 48 | too large |
| `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---` | right | 2 | 3,046 | 14 | too large |
| `1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---` | left | 9 | 18,918 | 9 | too large |
| `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` | left | 2 | 7,070 | 3 | too large |
| `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` | left | 2 | 7,469 | 3 | too large |
| `1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB` | right | 2 | 2,580 | 0 | too large |
| `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---` | right | 7 | 17,550 | 63 | too large |
| `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---` | left | 2 | 2,538 | 0 | too large |
| `1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---` | left | 2 | 2,998 | 5 | too large |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC` | left | 1 | 16,219 | 0 | too large |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE` | left | 1 | 16,235 | 0 | too large |
| `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC` | right | 1 | 1,143 | 8 | too large |
| `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` | right | 4 | 27,922 | 2 | too large |
| `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---` | left | 2 | 2,558 | 0 | too large |
| `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` | left | 2 | 19,106 | 0 | reaches a halt |
| `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` | right | 2 | 7,405 | 3 | reaches a halt |
| `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` | right | 4 | 10,451 | 0 | reaches a halt |
| `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` | right | 2 | 7,659 | 0 | reaches a halt |
| `1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC` | right | 6 | 17,243 | 34 | reaches a halt |
| `1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---` | right | 2 | 18,080 | 1 | reaches a halt |
| `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF` | left | 2 | 7,451 | 3 | reaches a halt |
| `1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---` | left | 2 | 18,079 | 1 | reaches a halt |
| `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE` | right | 2 | 19,122 | 0 | reaches a halt |
| `1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA` | left | 3 | 16,689 | 0 | reaches a halt |
| `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB` | left | 2 | 4,886 | 62 | reaches a halt |
| `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---` | left | 2 | 18,077 | 1 | reaches a halt |
| `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` | left | 2 | 6,043 | 4 | reaches a halt |
| `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA` | right | 6 | 14,066 | 0 | reaches a halt |
| `1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA` | right | 6 | 19,923 | 0 | reaches a halt |
| `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` | left | 7 | 7,841 | 4 | reaches a halt |
| `1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF` | left | 11 | 30,570 | 0 | reaches a halt |
| `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC` | left | 2 | 16,251 | 0 | reaches a halt |
| `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` | left | 2 | 7,253 | 3 | reaches a halt |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` | left | 8 | 11,171 | 104 | reaches a halt |
| `1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC` | right | 9 | 14,073 | 18 | reaches a halt |
| `1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---` | right | 6 | 16,008 | 0 | reaches a halt |
| `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` | left | 2 | 7,484 | 3 | reaches a halt |
| `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` | left | 2 | 7,261 | 3 | reaches a halt |
| `1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB` | left | 6 | 19,970 | 0 | reaches a halt |
| `1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB` | right | 6 | 19,918 | 0 | reaches a halt |
| `1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA` | left | 6 | 16,008 | 0 | reaches a halt |
| `1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA` | left | 9 | 11,925 | 28 | reaches a halt |
| `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` | right | 2 | 7,279 | 4 | reaches a halt |
| `1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB` | right | 6 | 16,622 | 0 | reaches a halt |
| `1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF` | left | 11 | 30,438 | 0 | reaches a halt |
| `1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB` | right | 8 | 17,791 | 0 | reaches a halt |
| `1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC` | right | 2 | 16,253 | 0 | reaches a halt |
| `1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC` | right | 8 | 10,169 | 26 | reaches a halt |
| `1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA` | right | 8 | 11,171 | 104 | reaches a halt |
| `1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF` | left | 6 | 15,341 | 6 | no stretch or word found |
| `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD` | right | 1 | 727 | 51 | no stretch or word found |
| `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---` | left | 7 | 8,226 | 0, then 50 | no stretch or word found |

**No new candidate.** Where the set closes, the machines are the ones already known from the first two screens. In `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD`
and `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA` the setback still grows with the run (91 cells for the first after 6·10^10 steps), so a bound is not in
sight. In all other cases the stretch is safe but a halt inside the tape is not excluded.

## How much a bad tape can destroy, against what the machine has (26 December 2026)

A stretch is safe if it is longer than anything the rest of the tape could ever destroy. The numbers for bad tapes come from hill climbs, so the true worst case can be larger. Nothing
here is proved, and none of the machines is settled.

| machine | cells lost to bad tapes of 20, 40, 80 cells | per cell | stretch / rest of the tape in the machine's own run | would a limit in step with the length be enough? |
|---|---|---|---|---|
| `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` | 23, 37, 57 | 0.7 to 1.2 | 24 (3·10^7 visits) | yes, by a wide margin |
| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | 29, 54, 104 | 1.25 | about 6 (3·10^9 steps) | yes |
| `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` | 8, 15, 23 | 0.3 to 0.4 | 0.27 (4.8·10^9 steps) | no |

So for the first two the missing statement is short: a tape of n cells beside the stretch never destroys more than a fixed multiple of n. Details are in the READMEs of the machines.

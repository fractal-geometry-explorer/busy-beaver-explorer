# Backward walk from the halting cases on the 45 Lean counter maps (24 December 2026): nothing closes

**Question.** `smtinv` found no invariant that excludes every halting case of these maps
([`smt-invariants-lean-maps.md`](smt-invariants-lean-maps.md)), but it finds smaller ones. Inside such an invariant,
do the states that lead to a halt die out after finitely many steps back? If they did, and the start were not among
them, the map would never halt, by an invariant outside the template shape (stronger than k-induction with the same
invariant). `tools/py/smtinv/backwalk.py` does this exactly: a layer is the set of states one rule before the
previous layer, computed by substitution, cut down to the invariant, minus all earlier layers.

**Answer: no, for all 43 exportable maps**, with 40 s for the invariant and 60 s, 40 layers or 80 regions for the walk;
and again no with residues mod 3, 4 and 8 added to the invariant (60 s each). Every walk stopped at a limit with states
left, so this is "not closed within the limits", not a proof that no finite backward set exists. No map is decided and no
machine's status changes. For 6 maps the invariant itself ran out of time in the first run and the walk used only the domain of the map.

**What the widths say.** On many maps the number of regions doubles or triples per layer (1, 2, 4, 8, ... or 1, 3, 9, 27,
81): a tree of preimages as for the Collatz map. On others it grows slowly, because most steps only unwind a loop of
the map (a counter going down by 2), and new branches appear only where a round starts. Single regions in the first
layers are such unwound loops too, for example `X 2 b 0`, `X 4 b 0`, `X 6 b 0`, ... for
1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA. The gateway that looked best, `PS a (6a + 9)` two passes before
the halt of 1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD, is already covered by the stronger `halts_iff_start` in that machine's
`lean/Odd.lean`, which follows the whole chain back to its start. So the walk is worth more when loops are taken in one step first.

Widths: number of regions in layers 0, 1, 2, ...; layer 0 is the halting cases left inside the invariant (stuck and
uncovered cases of the map count as halting here).

| machine | Lean map | invariant | widths | stopped by | widths with mod 3, 4, 8 |
|---|---|---|---|---|---|
| 1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD | `Map.lean` | no | 2, 18, 32, 154 | width limit | 2, 18, 32, 154 |
| 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD | `MapThm.lean` | yes | 1, 1, 2, 4, 11, 14, 25, 34 ... 61 (layer 8) | time limit | 1, 1, 2, 4, 10, 12, 22, 29 ... 55 (layer 8) |
| 1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB | `DMMap.lean` | yes | 3, 3, 3, 4, 5, 6, 6, 6 ... 30 (layer 40) | depth limit | 3, 3, 3, 4, 5, 5, 3, 4 ... 18 (layer 40) |
| 1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA | `Map.lean` | yes | 1, 1, 1, 1, 1, 1, 2, 2 ... 45 (layer 38) | time limit | 1, 1, 1, 1, 1, 1, 2, 2 ... 33 (layer 40) |
| 1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA | `DeepMindMap.lean` | yes | 1, 1, 1, 3, 3, 5, 5, 7 ... 51 (layer 40) | depth limit | 1, 1, 1, 3, 3, 5, 4, 6 ... 35 (layer 40) |
| 1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE | `Map.lean` | no | 41, 29, 27, 22, 16, 18, 23, 23 ... 35 (layer 10) | time limit | 41, 29, 27, 22, 16, 18, 23, 23 ... 29 (layer 9) |
| 1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA | `DeepMindMap.lean` | yes | 2, 2, 2, 2, 2, 2, 5, 5 ... 47 (layer 39) | time limit | 2, 2, 2, 2, 2, 2, 5, 5 ... 43 (layer 38) |
| 1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE | `Macro.lean` | yes | 1, 2, 4, 8, 16, 32, 64, 128 | width limit | 1, 2, 4, 8, 16, 32, 64, 128 |
| 1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB--- | `DeepMindMap.lean` | yes | 3, 3, 3, 4, 5, 6, 6, 6 ... 30 (layer 40) | depth limit | 3, 3, 3, 4, 5, 5, 3, 4 ... 18 (layer 40) |
| 1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB--- | `Reduce.lean` | yes | 2, 2, 2, 2, 2, 4, 6, 8 ... 118 (layer 13) | width limit | 2, 2, 2, 2, 2, 4, 6, 8 ... 118 (layer 13) |
| 1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC--- | `DMMap.lean` | yes | 1, 1, 1, 1, 1, 4, 5, 9 ... 47 (layer 33) | time limit | 1, 1, 1, 1, 1, 4, 5, 9 ... 44 (layer 32) |
| 1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA | `Map.lean` | yes | 1, 1, 1, 2, 4, 6, 9, 13 ... 35 (layer 11) | time limit | 1, 1, 1, 2, 4, 6, 9, 13 ... 35 (layer 11) |
| 1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB | `Map.lean` | yes | 1, 1, 1, 4, 4, 5, 7, 6 ... 15 (layer 16) | time limit | 1, 1, 1, 4, 4, 5, 7, 6 ... 16 (layer 15) |
| 1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC | `Map.lean` | yes | 1, 1, 1, 4, 6, 9, 8, 15 ... 27 (layer 11) | time limit | 1, 1, 1, 4, 6, 9, 8, 15 ... 27 (layer 11) |
| 1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD | `Phases.lean` | no | 9, 10, 12, 16, 22, 21, 27, 33 ... 84 (layer 17) | width limit | 9, 10, 12, 16, 22, 21, 27, 33 ... 84 (layer 17) |
| 1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA | `Map.lean` | yes | 1, 3, 9, 27, 81 | width limit | 1, 3, 9, 27, 81 |
| 1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB | `Macro.lean` | yes | 1, 2, 4, 8, 16, 32, 64, 128 | width limit | 1, 2, 4, 8, 16, 32, 64, 128 |
| 1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB | `Macro.lean` | - | - | not exportable | - |
| 1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE | `Reduction.lean` | yes | 1, 1, 2, 3, 4, 5, 6, 10 ... 26 (layer 13) | time limit | 1, 1, 2, 3, 4, 5, 6, 10 ... 24 (layer 12) |
| 1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA | `Reset.lean` | yes | 3, 10, 20, 40, 80, 160 | width limit | 3, 10, 20, 40, 80, 160 |
| 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC | `Phases.lean` | yes | 3, 3, 3, 2, 4, 3, 5, 4 ... 19 (layer 40) | depth limit | 3, 3, 3, 2, 4, 3, 5, 4 ... 18 (layer 40) |
| 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC | `Rules.lean` | yes | 1, 1, 1, 2, 5, 9, 17, 34 ... 133 (layer 9) | width limit | 1, 1, 1, 2, 5, 9, 17, 34 ... 133 (layer 9) |
| 1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD | `Model.lean` | no | 1, 2, 3, 3, 4, 5, 8, 9 ... 53 (layer 35) | time limit | 1, 1, 1, 2, 3, 4, 5, 6 ... 43 (layer 38) |
| 1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC | `Round.lean` | yes | 1, 2, 4, 9, 20, 48, 113 | width limit | 1, 2, 4, 9, 20, 48, 113 |
| 1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE | `DMMap.lean` | yes | 1, 1, 1, 1, 1, 2, 2, 1 ... 8 (layer 40) | depth limit | 1, 1, 1, 1, 1, 2, 2, 1 ... 8 (layer 40) |
| 1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD | `DMMap.lean` | yes | 2, 2, 2, 4, 2, 8, 11, 11 ... 93 (layer 19) | width limit | 2, 2, 2, 3, 2, 7, 9, 9 ... 85 (layer 23) |
| 1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC | `DMMap.lean` | yes | 1, 2, 2, 6, 6, 10, 9, 19 ... 141 (layer 13) | width limit | 1, 2, 2, 6, 6, 10, 9, 19 ... 141 (layer 13) |
| 1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE | `Phases.lean` | yes | 1, 1, 3, 3, 2, 3, 3, 3 ... 21 (layer 40) | depth limit | 1, 1, 3, 3, 2, 3, 3, 3 ... 21 (layer 40) |
| 1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA | `Map.lean` | yes | 2, 4, 8, 16, 32, 64, 128 | width limit | 2, 4, 8, 16, 32, 64, 128 |
| 1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE | `Doubling.lean` | yes | 1, 1, 1, 2, 3, 3, 4, 4 ... 62 (layer 26) | time limit | 1, 1, 1, 2, 2, 3, 4, 4 ... 47 (layer 21) |
| 1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC | `Doubling.lean` | yes | 1, 2, 4, 9, 17, 35, 66, 132 | width limit | 1, 2, 4, 9, 17, 35, 66, 132 |
| 1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA | `Macro.lean` | yes | 1, 1, 1, 2, 3, 4, 8, 13 ... 98 (layer 11) | width limit | 1, 1, 1, 2, 3, 4, 8, 13 ... 98 (layer 11) |
| 1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC | `DMMap.lean` | yes | 1, 1, 1, 2, 2, 3, 4, 4 ... 32 (layer 40) | depth limit | 1, 1, 1, 2, 2, 3, 4, 4 ... 32 (layer 40) |
| 1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE | `Round.lean` | yes | 4, 9, 19, 36, 68, 136 | width limit | 4, 10, 20, 38, 68, 136 |
| 1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD | `Macro.lean` | yes | 4, 8, 16, 32, 64, 128 | width limit | 4, 8, 16, 32, 64, 128 |
| 1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA | `Macro.lean` | yes | 1, 1, 1, 2, 3, 4, 8, 13 ... 98 (layer 11) | width limit | 1, 1, 1, 2, 3, 4, 8, 13 ... 98 (layer 11) |
| 1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE | `Phases.lean` | yes | 1, 1, 1, 2, 2, 3, 3, 3 ... 19 (layer 40) | depth limit | 1, 1, 1, 2, 2, 3, 3, 3 ... 19 (layer 40) |
| 1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE | `Phases.lean` | yes | 1, 1, 1, 2, 3, 3, 3, 5 ... 15 (layer 40) | depth limit | 1, 1, 1, 2, 3, 3, 3, 5 ... 12 (layer 40) |
| 1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE | `Phases.lean` | yes | 1, 1, 1, 2, 4, 2, 2, 4 ... 21 (layer 40) | depth limit | 1, 1, 1, 2, 4, 2, 2, 4 ... 21 (layer 40) |
| 1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC | `DMMap.lean` | - | - | not exportable | - |
| 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE | `Map.lean` | yes | 1, 2, 4, 9, 18, 33, 64, 129 | width limit | 1, 2, 4, 9, 18, 33, 64, 129 |
| 1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE | `Phases.lean` | no | 8, 3, 5, 5, 5, 5, 16, 12 ... 35 (layer 40) | depth limit | 8, 3, 5, 5, 5, 5, 16, 12 ... 35 (layer 40) |
| 1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB | `Map.lean` | yes | 1, 1, 3, 5, 9, 16, 22, 36 ... 82 (layer 9) | width limit | 1, 1, 3, 5, 8, 15, 19, 33 ... 76 (layer 9) |
| 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC | `EvState.lean` | no | 4, 8, 26, 94 | width limit | 4, 8, 26, 94 |
| 1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD | `Phases.lean` | yes | 1, 1, 1, 1, 2, 1, 1, 2 ... 6 (layer 40) | depth limit | 1, 1, 1, 1, 2, 1, 1, 2 ... 6 (layer 40) |

Check of the export: each program reproduces the first 300 states of the map's own run. Regions the solver could not
decide in 4 s are kept, which can only add states. The rules come from `budgetlp.batch` as in the earlier batch.
Reproduce: `tools/py/smtinv/examples/backwalk_maps.py`.

# budgetlp over every counter map proved in Lean (brainstorm-50-dec23 item 16, 23 December 2026)

**Result: no machine has a linear potential that excludes its halting rule.** 45 maps of 43 machines were
tried. 43 maps export to guarded affine rules and none has a potential of budgetlp's form, at any residue
modulus tried, alone or as a conjunction of several. 2 maps are not affine at a fixed modulus. No decision
changes.

## What was run

"A partly proved rule table" was read as: a counter map that Lean proves the machine follows (most are
halts-iff maps of the one-lemma board's orbit tier), whose state is a fixed tuple of counters with a finite
control. `tools/py/budgetlp/batch` reads the Lean definition itself, so nothing is transcribed by hand:

1. `leanmap.py` parses the map (`match`, `if`, Nat arithmetic) and `symexec.py` runs it on symbolic counters.
   Every test forks the run, and each path is one rule: a linear guard, known residues and an affine update
   (`x / 3` is `(x - r) / 3` once the path fixes `r`).
2. The rules are checked against the map on the first 400 states of its orbit, and the map as we read it is
   checked against Lean's own `#eval` at the first 120 states. All 43 exports pass both.
3. For each modulus N (1, 2, 3, 4, 6; the four largest maps stop at 2 or 3, and three more skip 6, by an instance
   cap) there is one budgetlp control per shape and residue class of its counters mod N. `synthesize` is
   asked for `B = a.x + c(control) >= 0` kept by every rule, true at a late point of the orbit (so a potential
   that only holds after a transient still counts) and false on every halting and every uncovered case.
4. Where that fails, each halting case is tried alone, then all of them as a conjunction, each new potential
   using the earlier ones as hypotheses.

## What "none" means, and its limits

- The search is budgetlp's: slopes shared by all residue classes of a shape, integer slopes up to 64 in
  absolute value, the source multiplier 1 on every rule (a plain LP, so infeasible is definite) and then 0 or 1
  per rule (a MILP with a time limit of 8 to 45 s per call here, so for the larger maps this second stage is
  "not found in time", not "does not exist").
- Residues go up to 6 at most. A proof that needs a 2-adic or 3-adic condition of unbounded depth is outside
  the form. That is the expected reason for most of these maps (Antihydra-like walks, exact coincidences,
  powers of two), and `explain` shows it: the conflict is almost always the halting region against one or two
  rules that move a counter down.
- Two machines of the list are known to halt (`1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA`,
  `1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC`). They are controls: a potential there would have been a bug,
  and none was found.
- Coverage: 40 of the 123 machines of the one-lemma board's orbit tier, and 3 more. The other 83 have maps
  on lists, stacks or words, or rules with 2^k for a counter k, which are not guarded affine rules over a
  fixed set of counters. Item 13 (VASS) has the same limit; item 14 (SMT, conjunctions with residues) is the
  natural next tool for the 43 maps here, and `symexec.extract` gives it the rules.

## Partial results worth keeping

Some halting or uncovered cases are excluded by a potential on their own (column "Result"). The largest:
`1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` (30 of its 41 cases at modulus 1, 38 at modulus 2; most are
the `stuck` cases of the map), `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE` (7 of 8) and
`1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` (7 of 8). For those three, one case is left and it is the real
halting question. The per-case lists are in `budgetlp-batch-dec23.json` (`bad_rules_excluded_alone`,
`conjunction_excludes`; rule numbers index `rule_text`).

## A fix to budgetlp found on the way

`verify` rejected any budget that is unsatisfiable at some location. With one control per residue class that
is a valid answer ("the run never visits this class"), and the toy map `par` of the batch self test needs it.
`synthesize` and `verify` now take `allow_empty=True` for that; the default is unchanged.

## Table

| Machine | Map | Rules (halting cases) | Export checked: our run / Lean | Result | Moduli tried |
| :--- | :--- | ---: | :--- | :--- | :--- |
| `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD` | `next` in `Map.lean` from `(.one, 0)` | 157 (2) | yes / yes | none (1 of 2 halting cases excluded one at a time) | 1, 2, 3, 4, 6 |
| `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD` | `mstep` in `MapThm.lean` from `(7, 1, false)` | 12 (2) | yes / yes | none (0 of 2 halting cases excluded one at a time) | 1, 2, 3, 4, 6 |
| `1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB` | `next` in `DMMap.lean` from `start` | 31 (3) | yes / yes | none (0 of 3 halting cases excluded one at a time) | 1, 2, 3, 4, 6 |
| `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` | `next` in `Map.lean` from `(1, 1, 4)` | 14 (5) | yes / yes | none (3 of 5 halting cases excluded one at a time) | 1, 2, 3, 4, 6 |
| `1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA` | `next` in `DeepMindMap.lean` from `start` | 16 (1) | yes / yes | none | 1, 2, 3, 4, 6 |
| `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | `next` in `Map.lean` from `(15, 7, 7, 1)` | 98 (41) | yes / yes | none (30 of 41 halting cases excluded one at a time) | 1, 2, 3, 4, 6 (skipped) |
| `1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA` | `next` in `DeepMindMap.lean` from `start` | 11 (4) | yes / yes | none (2 of 4 halting cases excluded one at a time) | 1, 2, 3, 4, 6 |
| `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` | `mstep` in `Macro.lean` from `M0` | 4 (1) | yes / yes | none | 1, 2, 3, 4, 6 |
| `1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---` | `next` in `DeepMindMap.lean` from `start` | 31 (3) | yes / yes | none (0 of 3 halting cases excluded one at a time) | 1, 2, 3, 4, 6 |
| `1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---` | `next` in `Reduce.lean` from `(0, 0)` | 5 (2) | yes / yes | none (0 of 2 halting cases excluded one at a time) | 1, 2, 3, 4, 6 |
| `1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---` | `next` in `DMMap.lean` from `start` | 12 (1) | yes / yes | none | 1, 2, 3, 4, 6 |
| `1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA` | `F` in `Map.lean` from `.s 7` | 23 (1) | yes / yes | none | 1, 2, 3, 4, 6 |
| `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` | `f` in `Map.lean` from `(3, 1)` | 8 (1) | yes / yes | none | 1, 2, 3, 4, 6 |
| `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC` | `f` in `Map.lean` from `(2, 2)` | 7 (1) | yes / yes | none | 1, 2, 3, 4, 6 |
| `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD` | `next` in `Phases.lean` from `.y 3 0 5` | 114 (9) | yes / yes | none (3 of 9 halting cases excluded one at a time) | 1, 2 |
| `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA` | `next` in `Map.lean` from `(14, 5)` | 9 (2) | yes / yes | none (1 of 2 halting cases excluded one at a time) | 1, 2, 3, 4, 6 |
| `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` | `next` in `Macro.lean` from `(0, 5)` | 5 (1) | yes / yes | none | 1, 2, 3, 4, 6 |
| `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB` | `f` from `4` | | | not-expressible: residue modulus 1024 too large | |
| `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` | `F` in `Reduction.lean` from `(0, 2)` | 6 (1) | yes / yes | none | 1, 2, 3, 4, 6 |
| `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` | `next` in `Reset.lean` from `(4, 4, false)` | 20 (3) | yes / yes | none (0 of 3 halting cases excluded one at a time) | 1, 2, 3, 4, 6 |
| `1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC` | `next` in `Phases.lean` from `.e 1 0` | 30 (3) | yes / yes | none (0 of 3 halting cases excluded one at a time) | 1, 2, 3, 4, 6 |
| `1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC` | `op` in `Rules.lean` from `(2, 9)` | 11 (1) | yes / yes | none | 1, 2, 3, 4, 6 |
| `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD` | `nxt` in `Model.lean` from `.X 2 0 2` | 23 (1) | yes / yes | none | 1, 2, 3, 4, 6 |
| `1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC` | `next` in `Round.lean` from `(8, 1)` | 5 (1) | yes / yes | none | 1, 2, 3, 4, 6 |
| `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE` | `next` in `DMMap.lean` from `start` | 11 (1) | yes / yes | none | 1, 2, 3, 4, 6 |
| `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD` | `next` in `DMMap.lean` from `start` | 37 (6) | yes / yes | none (4 of 6 halting cases excluded one at a time) | 1, 2, 3, 4, 6 (skipped) |
| `1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC` | `next` in `DMMap.lean` from `start` | 9 (1) | yes / yes | none | 1, 2, 3, 4, 6 |
| `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE` | `next` in `Phases.lean` from `.r 0 2` | 23 (2) | yes / yes | none (1 of 2 halting cases excluded one at a time) | 1, 2, 3, 4, 6 |
| `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` | `mapc` in `Map.lean` from `(74, 30)` | 9 (5) | yes / yes | none (2 of 5 halting cases excluded one at a time) | 1, 2, 3, 4, 6 |
| `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` | `op` in `Doubling.lean` from `s0` | 23 (1) | yes / yes | none | 1, 2, 3, 4, 6 |
| `1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC` | `op` in `Doubling.lean` from `(0, 2, 5)` | 7 (1) | yes / yes | none | 1, 2, 3, 4, 6 |
| `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | `nxt` in `Macro.lean` from `(2, 7)` | 3 (1) | yes / yes | none | 1, 2, 3, 4, 6 |
| `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC` | `next` in `DMMap.lean` from `start` | 34 (1) | yes / yes | none | 1, 2, 3, 4, 6 (skipped) |
| `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` | `next` in `Round.lean` from `(3, 1, false)` | 12 (4) | yes / yes | none (0 of 4 halting cases excluded one at a time) | 1, 2, 3, 4, 6 |
| `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | `next` in `Macro.lean` from `(.p, 3, 0)` | 8 (4) | yes / yes | none (0 of 4 halting cases excluded one at a time) | 1, 2, 3, 4, 6 |
| `1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA` | `next` in `Macro.lean` from `.z 1` | 5 (1) | yes / yes | none | 1, 2, 3, 4, 6 |
| `1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE` | `next` in `Phases.lean` from `.a 0 0` | 23 (2) | yes / yes | none (1 of 2 halting cases excluded one at a time) | 1, 2, 3, 4, 6 |
| `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` | `next` in `Phases.lean` from `.a 0 0` | 25 (2) | yes / yes | none (1 of 2 halting cases excluded one at a time) | 1, 2, 3, 4, 6 |
| `1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE` | `next` in `Phases.lean` from `.r 0 2` | 27 (2) | yes / yes | none (1 of 2 halting cases excluded one at a time) | 1, 2, 3, 4, 6 |
| `1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC` | `next` from `start` | | | not-expressible: residue modulus 1296 too large | |
| `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` | `f` in `Map.lean` from `(2, 1)` | 4 (1) | yes / yes | none | 1, 2, 3, 4, 6 |
| `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE` | `next` in `Phases.lean` from `.g 0 1` | 75 (8) | yes / yes | none (7 of 8 halting cases excluded one at a time) | 1, 2, 3 |
| `1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB` | `emap` in `Map.lean` from `(.D, 3, 0)` | 16 (2) | yes / yes | none (0 of 2 halting cases excluded one at a time) | 1, 2, 3, 4, 6 |
| `1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC` | `next` in `EvState.lean` from `s0` | 107 (4) | yes / yes | none (0 of 4 halting cases excluded one at a time) | 1, 2, 3 (skipped) |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | `next` in `Phases.lean` from `.ps 0 2` | 24 (8) | yes / yes | none (7 of 8 halting cases excluded one at a time) | 1, 2, 3 |



Not affine at a fixed modulus: `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB` (`f` depends on the power of two
dividing n + 2) and `1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC` (a base-6 digit drain of unbounded depth).

## Why there is no potential (the conflict `explain` reports at the first modulus)

- `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD` `next`: r44@X 1; r45@X 1; r89@Y 1; r90@Y 1; r94@Y 1
- `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD` `mstep`: violated: bad@t by 0.004902; violated: bad@f by 0.004902; r8@f 1.118; bad@f 1.01; r2@t 1
- `1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB` `next`: violated: r6@T1 by 0.01485; violated: r25@T10 by 0.004178; r25@T10 1.333; r21@T3 1.226; r9@T1 1.159
- `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` `next`: violated: bad@s by 0.03509; violated: r6@s by 0.01754; bad@s 4.184; r6@s 2.105; r0@s 1
- `1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA` `next`: violated: bad@E by 0.00905; bad@E 1.027; r1@E 0.2715; init@E 0.00905
- `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` `next`: violated: bad@s by 0.05076; violated: r48@s by 0.008333; violated: r49@s by 0.008333; violated: r95@s by 0.008333; violated: r15@s by 0.006061
- `1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA` `next`: violated: r4@P by 0.03782; violated: r6@P by 0.03782; r4@P 2.5; r6@P 2; bad@P 1.908
- `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` `mstep`: r3@s 1; bad@s 1; r2@s 1; init@s 1.177e-09
- `1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---` `next`: violated: r9@T1 by 0.004087; r9@T1 1.333; r3@S0p 1.101; r25@T10 1.034; r21@T3 1.019
- `1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---` `next`: bad@s 2; r2@s 1; r4@s 1; init@s 2.271e-09
- `1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---` `next`: violated: r5@C by 0.02222; violated: bad@C by 0.02222; violated: r3@C by 0.01111; r5@C 3; r3@C 2
- `1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA` `F`: violated: r1@p by 0.002221; violated: bad@p by 0.001615; r1@p 1.5; bad@p 1.004; r7@p 1
- `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` `f`: r3@s 1.2; bad@s 1; init@s 3.672e-08
- `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC` `f`: violated: bad@s by 2.213e-07; r3@s 1.2; bad@s 1; init@s 2.951e-07
- `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD` `next`: violated: bad@w by 0.04052; violated: bad@W by 0.02593; violated: r26@y by 0.01702; violated: r28@y by 0.01702; violated: r6@z by 0.01378
- `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA` `next`: bad@s 2; r1@s 1; r4@s 1; r7@s 1; r8@s 1
- `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` `next`: bad@s 1; r3@s 1; r4@s 1; r0@s 8.556e-08; init@s 1.088e-09
- `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` `F`: violated: bad@s by 8.187e-07; bad@s 1; r0@s 1; r3@s 0.5; init@s 8.187e-07
- `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` `next`: bad@f 2; r10@f 1; r0@t 1; r9@t 1; r19@f 1
- `1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC` `next`: violated: bad@b by 0.07895; violated: r4@b by 0.03289; violated: bad@d by 0.02632; bad@b 2.039; bad@d 2
- `1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC` `op`: violated: bad@s by 0.003425; r4@s 1.473; bad@s 1.014; r1@s 1; r6@s 1
- `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD` `nxt`: violated: bad@Z by 0.01724; violated: r1@X by 0.005747; r1@X 2.333; r13@Y 2.28; r0@X 2
- `1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC` `next`: r0@s 1; bad@s 1; r2@s 1; init@s 1.149e-09
- `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE` `next`: violated: r0@A by 0.01342; r0@A 1.5; r9@A 1.221; r4@A 1; r5@A 1
- `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD` `next`: violated: bad@Ef by 0.02294; violated: bad@F_even by 0.009174; violated: bad@Et by 0.006881; violated: r30@F_even by 0.004128; violated: r21@F_even by 0.002294
- `1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC` `next`: violated: bad@A by 0.008264; bad@A 2.008; r0@A 1.488; r3@A 1; r5@A 1
- `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE` `next`: violated: r11@q by 0.02278; violated: r2@e by 0.01688; violated: r6@r by 0.01688; r6@r 2.268; r11@q 2.2
- `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` `mapc`: bad@s 8; r3@s 2; r4@s 1; init@s 6.001e-09
- `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` `op`: violated: r2@evnone by 0.01887; r2@evnone 1.5; r10@odnone 1.5; r11@odnone 1.472; r0@evnone 1.396
- `1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC` `op`: violated: bad@s by 0.01695; bad@s 1.517; r6@s 1.229; r0@s 1.153; r1@s 1
- `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` `nxt`: r2@s 1; bad@s 1; init@s 1.01e-09
- `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC` `next`: violated: bad@D230 by 0.03922; r23@D230 2; r14@D158 1.588; r32@D296 1.51; r30@D294 1.333
- `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` `next`: bad@f 4; bad@t 4; r1@t 2; r10@f 2; r8@f 1.512
- `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` `next`: bad@q 2.584; r3@p 1.667; r2@p 1; r6@q 1; r7@q 1
- `1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA` `next`: r2@r 1; bad@z 1; r1@r 0.6667
- `1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE` `next`: violated: r2@e by 0.02083; r2@e 1.5; r9@q 1.5; r8@a 1; r19@q 1
- `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` `next`: violated: bad@e by 0.05797; bad@e 2.116; r11@q 1.246; r10@q 1.029; r20@q 1
- `1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE` `next`: violated: r2@e by 0.01993; violated: r6@r by 0.01993; violated: r12@q by 0.003322; r12@q 1.857; bad@e 1.633
- `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` `f`: violated: bad@s by 6.93e-07; bad@s 2; r0@s 1.627; r3@s 1; init@s 6.93e-07
- `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE` `next`: violated: r31@f by 0.04348; violated: r32@f by 0.04348; r10@e 2.5; r30@f 2; r48@h 2
- `1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB` `emap`: violated: bad@A by 0.00495; violated: bad@D by 0.00495; r3@A 1.455; bad@A 1.02; r0@A 1
- `1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC` `next`: r26@k1 1; r28@k1 1; r33@k1 1; r35@k1 1; r85@k7 1
- `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` `next`: violated: bad@q by 0.26; violated: r6@q by 0.03; violated: bad@ps by 0.02; violated: r4@ps by 0.006667; bad@q 8.45

Rule numbers refer to `rule_text` of the machine's entry in `budgetlp-batch-dec23.json`.

## Follow-up on the three closest machines (23 December, later)

Three machines had all halting cases but one (or three) excluded in the batch. They were pushed further in
three directions: higher residue moduli with the 0/1 multiplier stage given up to 30 minutes per search
instead of 8 to 45 seconds, a potential with **one piece per rule** (each rule of the map becomes a control
of its own with its own slopes, and a transition from piece i to piece j carries both guards), and one piece
per **pair of consecutive rules** (the same refinement applied twice, which is what a two-step induction
needs). Code: `tools/py/budgetlp/batch/piecewise.py`, queue for the longrun tool: `longsearch.py`.

**No potential was found for any of the three.** The same halting case survives every template:

- `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD`: the case `.ps _ 1` (phase `ps` with c = 1). Along the orbit
  the round `ps a c -> ps (2a+2) (c-2a-2)` (for c large enough) takes c down in steps that depend on a, and
  the machine halts exactly when the remainder is 1; c is odd on 37 of the first 809 `ps` states, so parity
  does not exclude it, and the residue of c modulo 4, 6, 8 or 12 does not either.
- `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE`: the case `h` with l >= 1, m = 0, r = 1 (rule 42 of the export).
- `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE`: three cases, all with b >= 12 and a in {0, 1}: the two
  uncovered states (a, b, 2, 0) with a = 0 and a = 1, and one case with a = 1, c = 1 (rules 51, 97, 94).

| machine | template | modulus | controls | rule instances | result | halting cases left | minutes |
|---|---|---|---|---|---|---|---|
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | one potential per shape | 4 | 80 | 285 | none | 1 of 8 | 2 |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | one potential per shape | 6 | 252 | 835 | none | 2 of 8 | 9 |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | one potential per shape | 8 | 576 | 1849 | none | 2 of 8 | 18 |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | one potential per shape | 12 | 1872 | 5845 | none | 4 of 8 | 72 |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | one piece per rule | 2 | 172 | 126 | none | 1 of 8 | 8 |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | one piece per rule | 3 | 558 | 510 | none | 1 of 8 | 31 |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | one piece per rule | 4 | 1296 | 710 | none | 1 of 8 | 59 |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | one piece per pair of rules | 1 | 52 | 94 | none | 1 of 8 | 16 |
| `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE` | one potential per shape | 3 | 207 | 519 | none | 1 of 8 | 47 |
| `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE` | one potential per shape | 4 | 464 | 979 | none | 1 of 8 | 61 |
| `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE` | one piece per rule | 1 | 75 | 120 | none | 1 of 8 | 36 |
| `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | one potential per shape | 2 | 16 | 220 | none | 3 of 41 | 8 |
| `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | one potential per shape | 3 | 81 | 489 | none | 3 of 41 | 13 |

How to read the table. "Halting cases left" counts the halting or uncovered rules that no potential excludes
even when the potentials already found for the other cases are assumed. A search that took less than 30
minutes ended on its own: within the template (slopes bounded by 64, multipliers 0 or 1 per rule) there is no
potential. The longer ones may have been cut by the 30-minute limit of the first attempt or the 225-second
limit of each later one, which is also why the largest moduli show more cases left than the small ones; those
rows are weaker evidence. Not finished when the run
was closed after about three and a half hours on 4 cores, so no statement is made about them: one piece per
rule at modulus 2 for `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE`, one piece per rule at modulus 1 for
`1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` (98 pieces, 41 of them halting; over 70 minutes without an
answer), modulus 6 and modulus 4 with one potential per shape for these two, and one piece per pair of rules
at modulus 2 for `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD`. Raw results: `budgetlp-closest3-dec23.json`.

Positive control: the self-test has a toy map (`zig`) whose halting case lies between two parts of the orbit,
so that no single linear potential exists at modulus 1; the search with one piece per rule finds one, and it
passes the exact check and the orbit check.

What this means: for these three machines the remaining halting case is not excluded by any inequality that
is linear in the counters on each rule, with residues up to the moduli in the table. Excluding it needs an
invariant of a different kind (for the first machine, a statement about the exact remainder of c after a
round, which behaves like a Collatz-type parity sequence).

## Reproduce

    cd tools/py
    python3 -m budgetlp.batch.selftest                      # 4 toy maps, about 5 s
    python3 -m budgetlp.batch.run --lean --mods 1,2,3,4,6 --time-limit 45 --resume --out OUT
    python3 -m budgetlp.batch.report OUT/results.json

Needs numpy, scipy and, for `--lean`, Lean 4.34 (`scripts/setup-lean.sh`). About 40 minutes on 4 cores; each
map writes its own result file, so `--resume` continues an interrupted run.

Follow-up searches: `python3 -m budgetlp.batch.piecewise MACHINE_PREFIX --depth 0|1|2 --mods N --time-limit 1800`
(minutes to more than an hour each; `budgetlp.batch.longsearch` queues them for the longrun tool).

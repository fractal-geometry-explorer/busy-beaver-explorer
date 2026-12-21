# Holdouts with a kernel-checked halts-iff theorem in Lean (22 Nov 2026)

Each machine below has a Lean theorem, checked by the kernel with no added axioms, saying the machine halts from blank tape exactly when an explicit map (or, for the vampire family, a smaller machine) does something. `upstream` names an individual busycoq BB6 file for the same machine, if there is one.

## The number-theory bucket (36 of the 40 in tools/number-theory/ranking.json)

| rank | tier | kind | machine | upstream |
|---|---|---|---|---|
| 1 | A | wall stack | 1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC |  |
| 2 | B | run stack | 1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA |  |
| 4 | C | threshold landing | 1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE | verify/1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE.v |
| 5 | C | threshold landing | 1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE |  |
| 6 | C | threshold landing | 1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE |  |
| 7 | C | all-ones lengths | 1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE |  |
| 8 | C | all-ones lengths | 1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE |  |
| 9 | C | all-ones lengths | 1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE |  |
| 10 | C | all-ones lengths | 1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE |  |
| 11 | C | all-ones lengths | 1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD |  |
| 12 | C | near power of 2 | 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD |  |
| 14 | C | threshold landing | 1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA |  |
| 15 | C | two-counter rounds | 1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD |  |
| 16 | C | doubling with resets | 1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC |  |
| 17 | C | base-6 digits | 1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC |  |
| 18 | D | subtract and triple | 1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA |  |
| 19 | D | subtract and double | 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE |  |
| 20 | D | subtract and triple | 1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD |  |
| 21 | D | subtract and triple | 1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE |  |
| 22 | D | subtract and double | 1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB |  |
| 23 | D | Doucette | 1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC | verify/1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC.v |
| 24 | D | Doucette | 1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB |  |
| 25 | D | Doucette | 1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE |  |
| 26 | D | Doucette | 1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB |  |
| 27 | D | Doucette | 1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD |  |
| 28 | E | Antihydra walk | 1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA | verify/AntiHydra2.v |
| 29 | E | Antihydra walk | 1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC | verify/1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC.v |
| 31 | E | Antihydra walk | 1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA | verify/AntiHydra.v |
| 33 | F | probably halts | 1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD |  |
| 34 | F | probably halts | 1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF |  |
| 35 | F | probably halts | 1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB |  |
| 36 | F | probably halts | 1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA |  |
| 37 | F | probably halts | 1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA |  |
| 38 | F | probably halts | 1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA |  |
| 39 | F | probably halts | 1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE |  |
| 40 | F | probably halts | 1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE |  |

## DeepMind's maps, re-proved in core Lean (PRs 337, 341, 343)

| machine | upstream |
|---|---|
| 1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE |  |
| 1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC |  |
| 1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC |  |
| 1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD |  |
| 1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB | verify/1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB.v |

## The vampire family (bb6-vampire-family, PR 311)

Lean proves each halts iff the core table VLA halts from state F; that run follows one explicit map on (context, n).

- 1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA 
- 1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC--- 
- 1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA 
- 1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA--- 
- 1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE 
- 1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD 
- 1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF 

## Not on the list

- In the ranking of 40 but with only one direction proved (an orbit condition implies no halt): 1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD. (1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA now has both directions: `halts_iff` in its `lean/HaltIff.lean`, 22 Nov 2026, on branch claude/project-thread-q0j487 until merged.)
- In the ranking but resting on a cited DeepMind axiom or not fully reduced: 1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---, 1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA.
- Pascal and rule-102 machines (1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF, 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF, 1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB): closed forms and a one-way halt lemma, no iff.
- 1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB: halts iff a chaotic word W eats the run, which is not an explicit map.
- 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF: only a one-way Coq reduction to PR 93's engine.
- Many other folders have halts_iff theorems that tie a machine to a twin, a family member or an edge condition rather than a map; those are not counted here.

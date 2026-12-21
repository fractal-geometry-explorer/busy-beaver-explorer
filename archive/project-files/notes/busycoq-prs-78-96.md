# New DeepMind busycoq PRs #78 to #96 (opened 17 Nov 2026 by Dahoas)

Read from the GitHub search API on 18 Nov 2026. None of these is in `holdouts/external.json` yet (its PR list stops at #77), none is merged, none compiled here. All 23 machines are in the 608 and were open in this repository.

| PR | claim | family | machine |
|---|---|---|---|
| #80 | never halts | F01 | 1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RD--- |
| #80 | never halts | F01 | 1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LA--- |
| #94 | halts | F02 | 1RB0RA_0RC0LE_1LC0LD_1RA1LF_---1LD_1LD1LB |
| #86 | never halts | F03 | 1RB0RE_1LC0RA_1RE1LD_0LB0LF_1RA1RA_0LD--- |
| #89 | halts | F06 | 1RB1RD_0LC0LB_0RE0LD_1LB0RB_1RF---_0RA0RC |
| #81 | halts | F07 | 1RB---_1RC0LE_1RD1RF_1LB0LB_0RD0LD_0RC0RA |
| #82 | halts | F07 | 1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC--- |
| #82 | halts | F07 | 1RB0LE_1RC1RA_1LD0RE_1LA1LD_1LD0RF_0RA--- |
| #84 | halts | F07 | 1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC1LF_0RA--- |
| #84 | halts | F07 | 1RB0LE_1RC1RB_1LD0RE_1LA1LC_1RB0LF_0LC--- |
| #93 | halts | F07 | 1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RD--- |
| #93 | halts | F07 | 1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RD--- |
| #88 | halts | F08 | 1RB0RD_1RC0LF_0LA0RB_1RE---_1LB1RA_0LE0LF |
| #91 | halts | F08 | 1RB1LD_1LC0RF_0RD0LB_1LB0LE_1LA---_0RA0RF |
| #83 | halts | F09 | 1RB1RE_0RC0RF_1LC1RD_1RA0LE_0RA0LD_0RA--- |
| #85 | never halts | F09 | 1RB0RA_0RC1LD_0LD0RE_1LB1LE_1RA0LF_0LC--- |
| #87 | never halts | F09 | 1RB0LF_1RC0RB_0RD1LE_0LE0RA_1LC1LA_0LD--- |
| #96 | never halts | F09 | 1RB1LF_0LC0RE_1LA1RD_0LB1LB_1RC1RD_0LD--- |
| #78 | never halts | F10 | 1RB0LD_1LC0RD_1LA0LC_1RE0LB_1RB1RF_0LD--- |
| #79 | never halts | F10 | 1RB0LC_1RC1RF_1LD0RA_1LE0LD_1RC0LA_0LA--- |
| #95 | never halts | F10 | 1RB0RE_1LC1LF_1RA0LD_1LB1LA_1RB1RC_---0LA |
| #90 | never halts | F11 | 1RB1LC_1LA0RD_1LA0LA_---1RE_1RB0RF_1RC0RA |
| #92 | never halts | none (already had outside work) | 1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RC---_0RA0LD |

By family: F01 2, F02 1, F03 1, F06 1, F07 7, F08 2, F09 4, F10 3, F11 1, none (already had outside work) 1

## Compiled here, 18 Nov 2026

All 23 files were compiled on busycoq's BB6 branch (33209bc, still the head on 18 Nov) with Coq 8.20.1 from nixpkgs, with `Print Assumptions` appended. All compile. The machine in `TM_from_str` matches the file name in every file, the final theorem is `halt : halts tm c0` or `nonhalt : ~ halts tm c0` on busycoq's own `Individual62` definitions, and no file has an Axiom, Admitted or a redefinition of `halts`, `c0` or `tm`. The correct split is **12 halt and 11 never halt** (earlier summaries said 11 and 12).

Simulating to the halt directly is not possible. PR #81 halts after about 10^98,832 steps and PR #94 after about 3.1x10^957. The F07 halts reach counters near 10^72 to 10^420. Our own RLE simulator (rsim) on 1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC--- needs about 100 s per decade of steps near 10^15. So the compile is the check.

Lean side: google-deepmind/cryptids has no Lean file for any of the 23 (main 3647718, all branches and PRs checked 18 Nov).

| PR | claim | family | machine | coqc s | axioms |
|---|---|---|---|---|---|
| #78 | nonhalting | F10 | 1RB0LD_1LC0RD_1LA0LC_1RE0LB_1RB1RF_0LD--- | 51 | none |
| #79 | nonhalting | F10 | 1RB0LC_1RC1RF_1LD0RA_1LE0LD_1RC0LA_0LA--- | 57 | none |
| #80 | nonhalting | F01 | 1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RD--- | 200 | none |
| #80 | nonhalting | F01 | 1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LA--- | 199 | none |
| #81 | halts | F07 | 1RB---_1RC0LE_1RD1RF_1LB0LB_0RD0LD_0RC0RA | 117 | PrimInt63/Uint63 only |
| #82 | halts | F07 | 1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC--- | 42 | none |
| #82 | halts | F07 | 1RB0LE_1RC1RA_1LD0RE_1LA1LD_1LD0RF_0RA--- | 39 | none |
| #83 | halts | F09 | 1RB1RE_0RC0RF_1LC1RD_1RA0LE_0RA0LD_0RA--- | 17 | none |
| #84 | halts | F07 | 1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC1LF_0RA--- | 87 | none |
| #84 | halts | F07 | 1RB0LE_1RC1RB_1LD0RE_1LA1LC_1RB0LF_0LC--- | 87 | none |
| #85 | nonhalting | F09 | 1RB0RA_0RC1LD_0LD0RE_1LB1LE_1RA0LF_0LC--- | 10 | none |
| #86 | nonhalting | F03 | 1RB0RE_1LC0RA_1RE1LD_0LB0LF_1RA1RA_0LD--- | 22 | none |
| #87 | nonhalting | F09 | 1RB0LF_1RC0RB_0RD1LE_0LE0RA_1LC1LA_0LD--- | 111 | none |
| #88 | halts | F08 | 1RB0RD_1RC0LF_0LA0RB_1RE---_1LB1RA_0LE0LF | 29 | none |
| #89 | halts | F06 | 1RB1RD_0LC0LB_0RE0LD_1LB0RB_1RF---_0RA0RC | 98 | none |
| #90 | nonhalting | F11 | 1RB1LC_1LA0RD_1LA0LA_---1RE_1RB0RF_1RC0RA | 29 | none |
| #91 | halts | F08 | 1RB1LD_1LC0RF_0RD0LB_1LB0LE_1LA---_0RA0RF | 11 | none |
| #92 | nonhalting | none | 1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RC---_0RA0LD | 269 | none |
| #93 | halts | F07 | 1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RD--- | 523 | none |
| #93 | halts | F07 | 1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RD--- | 522 | none |
| #94 | halts | F02 | 1RB0RA_0RC0LE_1LC0LD_1RA1LF_---1LD_1LD1LB | 146 | none |
| #95 | nonhalting | F10 | 1RB0RE_1LC1LF_1RA0LD_1LB1LA_1RB1RC_---0LA | 934 | none |
| #96 | nonhalting | F09 | 1RB1LF_0LC0RE_1LA1RD_0LB1LB_1RC1RD_0LD--- | 22 | none |

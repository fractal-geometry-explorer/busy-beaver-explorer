import Machine
import TM.RuleTableText

/-!
# 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE: no halt in the first 10^512 steps, by Lean's kernel alone

A table of 75 rules, each for a whole family of tapes, is checked by the kernel (`u2`), and then the kernel runs the table for
39,936 uses of rules from the blank tape (`TM/RuleTable.lean`).

Written by `tools/py/ruletable/ruletable.py --lean whole 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE 1000 40000 10`; do not edit by hand.
-/

set_option Elab.async false
set_option maxRecDepth 100000

namespace H107208.LongKernel

open TM TM.KRun TM.RT

deriving instance Lean.ToExpr for St

def st : Nat → St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F

/-- The table, as `readTab` reads it. -/
def text : String := "0 8 0 5 1 1 1 1 1 1 1 1 3 1 4 1 1 0 0 1 1 1 1 1 0 5 2 2 1 1 1 2 1 1 2 1 1 2 1 0 0 1 2 1 1 2 0 4 2 1 1 0 1 2 2 1 2 1 0 2 2 0 0 1 2
2 1 2 1 2 2 2 0 0 1 2 1 1 2 0 2 2 2 1 1 1 1 1 2 2 61 0 0 0 4 1 13 5455 0 0 4 2 1 1 1 7 74 0 0 2 1 13 5461 0 1 1 1 1 2 2 1 1 0 2 2
1 1 1 1 1 4 4 1 1 1 2 2 1 1 0 0 2 2 1 0 0 2 7 42 0 2 2 1 2 2 2 1 1 1 1 1 1 22 2795861 0 3 1 1 0 2 2 1 1 1 1 1 1 24 11179349 0 3 1
1 0 2 2 1 1 1 1 1 3 1 1 0 2 2 1 9 340 0 3 1 1 0 2 2 1 1 1 1 1 1 10 677 0 4 1 1 0 2 2 1 1 0 0 1 1 1 1 1 12 2645 0 3 1 1 0 2 2 1 1 1
1 1 1 14 9557 0 3 1 1 0 2 2 1 1 1 1 1 1 15 21845 0 3 1 1 0 2 2 1 6 63 0 3 1 2 2 1 3 1 1 0 2 2 1 5 31 0 4 3 1 1 1 5 10 0 2 2 1 0 1
2 8 85 0 2 2 1 1 1 1 1 0 2 13 2730 0 2 2 1 1 1 1 1 0 2 17 43690 0 2 2 1 1 1 1 1 0 3 2 2 1 1 0 0 2 2 1 1 1 1 1 1 2 4 5 0 2 2 1 3 1
1 0 2 2 1 1 1 1 1 2 8 85 0 2 2 1 3 1 1 0 2 2 1 1 1 1 1 2 12 1365 0 2 2 1 3 1 1 0 2 2 1 1 1 1 1 2 16 21845 0 2 2 1 3 1 1 0 2 2 1 1
1 1 1 3 1 1 0 2 2 1 13 5460 0 3 1 1 0 2 2 1 1 1 1 1 1 14 10917 0 4 1 1 0 2 2 1 1 0 0 1 1 1 1 1 16 43605 0 3 1 1 0 2 2 1 1 1 1 1 1
18 173397 0 3 1 1 0 2 2 1 1 1 1 1 1 20 677205 0 3 1 1 0 2 2 1 1 1 1 1 3 1 1 0 2 2 1 3 4 0 3 1 1 0 2 2 1 1 1 1 1 1 3 5 0 4 1 1 0 2
2 1 1 0 0 1 1 1 3 1 8 170 0 3 1 1 0 2 2 1 1 1 1 0 2 5 10 0 2 2 1 1 1 1 1 0 2 9 170 0 2 2 1 1 1 1 1 1 4 1 1 0 2 2 1 1 0 0 2 2 1 3 1
1 0 2 2 1 1 1 1 1 2 4 5 0 2 2 1 4 1 1 0 2 2 1 1 0 0 1 1 1 3 1 2 2 1 3 1 1 0 2 2 1 1 1 1 1 2 16 21845 0 2 2 1 2 1 1 0 2 2 1 4 3 1 1
1 1 0 0 2 2 1 1 1 1 1 1 2 4 5 0 2 2 1 1 1 1 1 3 1 4 10 0 4 1 1 0 2 2 1 1 0 0 1 1 1 1 1 6 37 0 2 1 1 0 2 2 1 4 1 8 159 0 1 1 1 1 4
1 8 175 0 1 1 1 1 4 1 12 2727 0 1 1 1 1 4 1 13 5419 0 1 1 1 1 4 1 14 10581 0 1 1 1 1 0 1 15 19114 0 1 1 1 1 0 1 16 43690 0 1 1 1 1
3 1 12 2730 0 3 1 1 0 2 2 1 1 1 1 1 2 8 85 0 2 2 1 2 1 1 0 2 2 1 1 2 12 1365 0 2 2 1 2 1 1 0 2 2 1 1 4 1 1 0 2 2 1 1 0 0 2 2 1 2 1
1 0 2 2 1 4 2 2 1 0 2 2 1 1 1 1 1 3 1 16 43690 0 3 1 1 0 2 2 1 1 1 1 1 2 4 5 0 2 2 1 2 1 1 0 2 2 1 4 2 6 31 0 2 2 1 1 1 1 1 4 2 9
175 0 2 2 1 1 1 1 1 4 2 12 1367 0 2 2 1 1 1 1 1 4 2 15 10923 0 2 2 1 1 1 1 1 4 4 1 1 0 2 2 1 1 0 0 2 2 1 1 1 1 1 75 0 1 1 0 1 0 1
120 0 0 4 2 0 2 1 0 118 1 1 1 0 2 1 1 16 1 304 0 0 5 2 1 0 127 1 0 177 2 1 1 1 3 1 3 1 2 1 1 2 55 7 0 0 18 2 1 0 1 3 0 1 0 15 2 0
1 2 0 1 3 1 2 0 2 3 0 1 0 12 1 0 17 3 1 1 1 8 1 4 2 1 14 2 1 1 2 354 28 0 0 60 2 1 0 3 3 1 2 1 0 1 3 0 1 0 11 2 0 1 3 1 2 0 2 3 0
1 0 19 2 0 1 3 1 2 0 2 3 0 1 0 27 2 0 1 3 1 2 0 2 3 0 1 0 35 2 0 1 3 1 2 0 2 3 0 1 0 43 2 0 1 3 1 2 0 2 3 0 1 0 51 2 0 1 3 1 2 0 2
3 0 1 0 28 1 0 33 4 1 1 2 14 0 7 0 5 3 1 15 1 14 1 9 1 2241 0 0 53 2 1 0 3 3 1 2 1 0 1 1 0 3 1 0 3 1 0 3 1 0 3 1 0 3 1 0 4 1 0 34
1 0 38 1 0 42 1 0 46 1 0 50 1 0 54 1 0 32 2 0 30 1 0 250 1 0 130 1 0 134 1 0 138 1 0 142 1 0 146 1 0 54 2 0 96 1 0 796 5 1 1 3 3 1
0 1 2 1 6 3 4 0 0 0 1 3 1 0 1 2 1 1 3 35 7 6 0 0 25 2 1 0 1 3 0 3 2 1 0 1 1 0 6 3 3 2 0 1 2 0 1 3 1 2 0 2 3 0 1 0 4 3 4 1 0 4 1 0
9 6 1 1 3 7 0 1 1 2 1 7 2 3 1 0 1 4 1 0 0 1 4 29 0 4 4 0 0 15 3 5 2 0 1 3 1 2 1 0 1 3 0 1 0 3 3 2 1 0 7 1 0 12 7 1 1 2 1 1 2 1 8 2
2 1 1 3 1 0 1 3 38 4 4 0 0 17 2 0 1 3 5 2 0 1 3 1 2 1 0 1 3 0 1 0 3 3 2 1 0 1 1 0 26 8 1 1 2 1 1 2 1 9 3 1 8 2 1 1 3 1 0 1 3 46 4
4 0 0 17 2 0 1 3 5 2 0 1 3 1 2 1 0 1 3 0 1 0 3 3 2 1 0 1 1 0 34 9 1 1 3 1 1 1 1 2 1 10 2 3 2 1 1 4 2 0 0 1 4 22 2 4 4 0 0 20 2 0 1
3 5 2 0 1 3 1 2 1 0 1 3 0 1 0 3 3 2 1 0 1 1 0 1 3 2 1 0 7 10 1 1 2 1 1 3 1 11 2 2 2 1 3 1 0 1 3 30 4 4 0 0 21 2 0 1 3 5 2 0 1 2 0
1 2 0 1 3 1 2 1 0 1 3 0 1 0 5 3 2 1 0 1 1 0 14 11 1 1 2 1 1 2 1 12 2 2 1 1 3 1 0 1 3 34 4 4 0 0 17 2 0 1 3 5 2 0 1 3 1 2 1 0 1 3 0
1 0 3 3 2 1 0 1 1 0 22 12 1 1 2 1 1 7 0 13 1 2 1 1 2 62 4 0 0 26 2 0 1 3 5 2 0 1 3 1 2 1 0 1 1 0 3 1 0 3 1 0 3 1 0 3 1 0 3 1 0 3 3
2 1 0 1 1 0 30 13 1 1 1 1 1 14 2 1 10 2 1 1 2 68 4 0 0 14 2 0 1 3 5 2 0 6 2 0 16 3 2 1 0 1 1 0 15 1 0 25 14 1 1 2 10 0 24 0 15 2 1
81 1 15 1 6796 0 0 86 2 0 1 3 6 2 1 0 7 2 0 15 1 0 26 1 0 30 1 0 34 1 0 38 1 0 138 1 0 27 2 0 67 1 0 98 1 0 102 1 0 106 1 0 110 1
0 114 1 0 118 1 0 122 1 0 51 2 0 75 1 0 130 1 0 134 1 0 138 1 0 142 1 0 146 1 0 150 1 0 154 1 0 75 2 0 83 1 0 162 1 0 165 1 0 170
1 0 174 1 0 182 1 0 460 2 0 270 1 0 370 1 0 374 1 0 378 1 0 382 1 0 386 1 0 390 1 0 454 15 1 1 2 1 1 1 1 16 2 3 0 0 1 2 1 1 2 16 3
0 0 8 2 1 0 1 3 0 1 0 5 1 0 10 16 1 1 2 1 1 3 1 17 2 2 0 1 3 1 0 1 3 31 0 4 0 0 15 2 0 1 2 0 1 3 1 2 1 0 1 3 0 1 0 4 1 0 8 1 0 15
17 1 1 2 1 1 2 1 18 2 2 0 1 3 1 0 1 3 38 0 4 0 0 13 2 0 1 3 1 2 1 0 1 3 0 1 0 3 1 0 13 1 0 19 18 1 1 2 1 1 2 1 19 3 1 10 2 0 1 3 1
0 1 3 46 0 4 0 0 13 2 0 1 3 1 2 1 0 1 3 0 1 0 3 1 0 17 1 0 23 19 1 1 3 1 1 1 1 2 1 20 3 3 0 0 1 2 1 1 4 1 0 0 1 4 15 2 0 4 0 0 14
2 0 1 3 1 2 1 0 1 3 0 1 0 3 3 2 1 0 1 1 0 6 20 1 1 3 1 1 1 1 2 1 21 3 2 0 1 3 1 0 1 4 1 0 0 1 4 26 0 4 4 0 0 19 2 0 1 3 5 2 0 1 3
1 2 1 0 1 3 0 1 0 3 3 2 1 0 1 1 0 4 1 0 10 21 1 1 3 1 1 1 1 2 1 22 3 2 0 1 3 1 0 1 4 1 0 0 1 4 34 0 4 4 0 0 19 2 0 1 3 5 2 0 1 3 1
2 1 0 1 3 0 1 0 3 3 2 1 0 1 1 0 8 1 0 14 22 1 1 3 1 1 1 1 2 1 23 3 2 0 1 3 1 0 1 4 1 0 0 1 4 42 0 4 4 0 0 19 2 0 1 3 5 2 0 1 3 1 2
1 0 1 3 0 1 0 3 3 2 1 0 1 1 0 12 1 0 18 23 1 1 3 7 0 1 1 2 1 24 3 1 9 3 1 0 1 4 1 0 0 1 4 50 0 4 4 0 0 19 2 0 1 3 5 2 0 1 3 1 2 1
0 1 3 0 1 0 3 3 2 1 0 1 1 0 16 1 0 22 24 1 1 3 1 1 1 1 2 1 25 2 3 2 1 1 4 2 0 0 1 4 22 2 4 4 0 0 20 2 0 1 3 5 2 0 1 3 1 2 1 0 1 3
0 1 0 3 3 2 1 0 1 1 0 1 3 2 1 0 7 25 1 1 2 1 1 3 1 26 2 2 2 1 3 1 0 1 3 30 4 4 0 0 21 2 0 1 3 5 2 0 1 2 0 1 2 0 1 3 1 2 1 0 1 3 0
1 0 5 3 2 1 0 1 1 0 14 26 1 1 2 1 1 2 1 27 2 2 1 1 3 1 0 1 3 34 4 4 0 0 17 2 0 1 3 5 2 0 1 3 1 2 1 0 1 3 0 1 0 3 3 2 1 0 1 1 0 22
27 1 1 2 1 1 2 1 28 2 2 1 1 3 1 0 1 3 42 4 4 0 0 17 2 0 1 3 5 2 0 1 3 1 2 1 0 1 3 0 1 0 3 3 2 1 0 1 1 0 30 28 1 1 2 1 1 2 1 29 3 1
9 2 1 1 3 1 0 1 3 50 4 4 0 0 17 2 0 1 3 5 2 0 1 3 1 2 1 0 1 3 0 1 0 3 3 2 1 0 1 1 0 38 29 1 1 3 1 1 1 1 2 1 30 2 3 2 1 1 4 2 0 0 1
4 22 2 4 4 0 0 20 2 0 1 3 5 2 0 1 3 1 2 1 0 1 3 0 1 0 3 3 2 1 0 1 1 0 1 3 2 1 0 7 30 1 1 2 1 1 3 1 31 2 2 2 1 3 1 0 1 3 32 4 4 0 0
23 2 0 1 3 5 2 0 1 2 0 1 2 0 1 3 1 2 1 0 1 3 0 1 0 5 3 2 1 0 1 1 0 3 1 0 13 31 1 1 2 3 1 2 1 32 2 2 6 1 3 1 0 1 3 23 2 4 0 0 15 2
0 1 3 6 2 1 0 3 3 1 2 1 0 1 3 0 1 0 5 1 0 6 32 1 1 2 1 1 2 1 33 2 2 0 1 3 1 0 1 3 22 0 4 0 0 13 2 0 1 3 1 2 1 0 1 3 0 1 0 3 1 0 5
1 0 11 33 1 1 2 1 1 2 1 17 2 2 0 1 3 1 0 1 3 30 0 4 0 0 13 2 0 1 3 1 2 1 0 1 3 0 1 0 3 1 0 9 1 0 15 23 1 1 3 1 1 1 1 2 1 34 4 1 9
2 0 1 3 1 0 1 4 1 0 0 1 4 50 0 4 4 0 0 19 2 0 1 3 5 2 0 1 3 1 2 1 0 1 3 0 1 0 3 3 2 1 0 1 1 0 16 1 0 22 34 1 1 4 1 1 1 1 1 1 2 1
35 3 3 0 0 1 4 2 1 0 1 5 2 0 0 0 1 5 22 2 0 4 4 0 0 22 2 0 1 3 5 2 0 1 3 1 2 1 0 1 3 0 1 0 3 3 2 1 0 1 1 0 1 3 2 1 0 1 1 0 6 35 1
1 3 1 1 1 1 3 1 21 3 2 0 1 3 2 0 1 4 1 0 0 1 4 30 0 4 4 0 0 23 2 0 1 3 5 2 0 1 2 0 1 2 0 1 3 1 2 1 0 1 3 0 1 0 5 3 2 1 0 1 1 0 4 1
0 10 23 1 1 3 0 0 1 1 2 1 36 3 1 10 3 1 0 1 4 1 0 0 1 4 52 0 4 4 0 0 20 2 0 1 3 5 2 0 1 3 1 2 1 0 1 3 0 1 0 3 3 2 1 0 1 1 0 16 1 1
0 24 36 1 1 3 0 1 8 1 7 1 19 3 1 12 3 2 1 1 4 1 0 0 1 4 283 0 2 24 0 0 65 2 0 1 3 6 2 1 0 3 3 1 2 1 0 1 3 0 1 0 5 1 0 6 2 0 1 3 1
2 0 2 3 0 1 0 9 1 0 10 2 0 1 3 1 2 0 2 3 0 1 0 13 1 0 14 2 0 1 3 1 2 0 2 3 0 1 0 17 1 0 18 2 0 1 3 1 2 0 2 3 0 1 0 21 1 0 22 2 0 1
3 1 2 0 2 3 0 1 0 25 1 0 26 22 1 1 3 1 1 1 1 1 0 37 2 2 0 1 3 1 0 1 3 38 0 4 0 0 14 2 0 1 3 5 2 0 1 2 0 1 3 2 1 0 1 1 0 12 1 0 18
37 1 1 2 1 1 0 1 38 3 1 17 2 1 1 3 1 0 2 3 42 0 4 0 0 12 2 0 1 3 5 2 0 2 3 7 1 0 1 1 0 16 1 0 22 38 1 1 3 0 1 1 1 1 1 39 2 3 0 0 1
4 1 1 0 1 4 9 3 0 4 0 0 10 3 1 2 1 0 1 3 0 3 0 1 0 1 1 0 6 39 1 1 2 1 1 3 1 33 2 2 0 1 3 1 0 1 3 23 0 4 0 0 15 2 0 1 2 0 1 3 1 2 1
0 1 3 0 1 0 4 1 0 4 1 0 11 21 1 1 3 5 1 1 1 6 1 21 3 2 0 1 3 11 0 1 4 1 0 0 1 4 270 0 20 20 3 0 5 10 0 0 5 1 5 21 0 22 0 34 0 35 0
36 0 34 1 1 4 1 1 0 0 1 1 2 1 40 2 4 2 1 0 1 5 2 0 0 0 1 5 24 2 0 4 4 0 0 23 2 0 1 3 5 2 0 1 3 1 2 1 0 1 3 0 1 0 3 3 2 1 0 1 1 0 1
3 2 1 0 1 1 1 0 8 40 1 1 2 2 1 3 1 32 2 2 4 1 3 1 0 1 3 23 2 4 0 0 18 2 0 1 3 6 2 0 1 2 0 1 2 0 3 3 1 2 1 0 1 3 0 1 0 5 1 0 6 34 1
1 4 1 1 2 0 1 1 1 0 41 1 4 3 1 0 1 4 18 2 0 4 0 0 17 2 0 1 3 5 2 0 1 2 0 1 3 2 1 0 1 1 0 1 3 2 1 0 1 1 0 6 41 1 1 1 0 1 42 1 2 1 2
2 18 4 0 0 10 2 0 1 3 5 2 0 2 3 7 1 0 1 1 0 14 42 1 1 1 1 1 43 1 2 1 1 2 29 4 0 0 7 3 1 2 1 0 1 3 0 1 0 27 43 1 1 1 1 1 44 1 2 1 1
2 37 4 0 0 9 3 1 2 1 0 1 3 0 1 0 16 1 0 19 44 1 1 1 1 1 45 1 2 1 1 2 21 4 0 0 7 3 1 2 1 0 1 3 0 1 0 19 45 1 1 1 1 1 46 1 2 1 1 2
25 4 0 0 7 3 1 2 1 0 1 3 0 1 0 23 46 1 1 1 1 1 47 1 2 1 1 2 29 4 0 0 7 3 1 2 1 0 1 3 0 1 0 27 47 1 1 1 2 1 48 1 2 1 1 2 38 4 0 0
11 2 0 1 3 1 2 1 0 1 3 0 1 0 3 1 0 32 48 1 1 1 2 1 4 2 1 10 2 1 1 2 48 4 0 0 13 2 0 1 3 1 2 1 0 1 3 0 1 0 3 1 0 16 1 0 26 4 1 1 2
1 1 2 1 32 2 2 0 1 3 1 0 1 3 16 0 4 0 0 12 2 1 0 3 3 1 2 1 0 1 3 0 1 0 4 1 0 7 21 1 1 3 0 0 1 1 2 1 49 2 3 1 0 1 4 1 0 0 1 4 36 0
4 4 0 0 20 2 0 1 3 5 2 0 1 3 1 2 1 0 1 3 0 1 0 3 3 2 1 0 1 1 0 8 1 1 0 16 49 1 1 2 3 1 2 1 32 2 2 8 1 3 1 0 1 3 23 2 4 0 0 15 2 0
1 3 6 2 1 0 3 3 1 2 1 0 1 3 0 1 0 5 1 0 6 35 1 1 3 0 0 1 1 3 1 31 2 3 2 0 1 4 1 0 0 1 4 32 0 4 4 0 0 24 2 0 1 3 5 2 0 1 2 0 1 2 0
1 3 1 2 1 0 1 3 0 1 0 5 3 2 1 0 1 1 0 4 1 1 0 12 35 1 1 3 1 1 1 1 2 0 50 2 2 0 1 3 2 0 1 3 26 0 4 0 0 18 2 0 1 3 5 2 0 1 2 0 1 2 0
1 2 0 3 3 2 1 0 1 1 0 4 1 0 10 50 1 1 2 1 1 0 1 38 3 1 9 2 1 1 3 1 0 2 3 26 0 4 0 0 12 2 0 1 3 5 2 0 2 3 7 1 0 1 1 0 8 1 0 14 21 1
1 3 1 1 1 1 1 0 51 2 2 0 1 3 1 0 1 3 30 0 4 0 0 14 2 0 1 3 5 2 0 1 2 0 1 3 2 1 0 1 1 0 8 1 0 14 51 1 1 2 1 1 0 1 38 3 1 13 2 1 1 3
1 0 2 3 34 0 4 0 0 12 2 0 1 3 5 2 0 2 3 7 1 0 1 1 0 12 1 0 18 23 1 1 3 1 1 1 1 1 0 52 3 1 9 2 0 1 3 1 0 1 3 46 0 4 0 0 14 2 0 1 3
5 2 0 1 2 0 1 3 2 1 0 1 1 0 16 1 0 22 52 1 1 3 0 1 1 1 0 1 53 2 3 1 0 1 4 3 2 0 2 4 12 2 0 4 0 0 15 2 0 1 3 5 2 0 2 3 7 1 0 1 1 0
1 3 7 1 0 1 1 0 6 53 1 1 2 1 1 1 1 32 2 2 0 1 3 1 0 1 3 13 0 4 0 0 9 3 1 2 1 0 1 3 0 1 0 4 1 0 7 22 1 1 3 0 0 1 1 2 1 54 2 3 1 0 1
4 1 0 0 1 4 44 0 4 4 0 0 20 2 0 1 3 5 2 0 1 3 1 2 1 0 1 3 0 1 0 3 3 2 1 0 1 1 0 12 1 1 0 20 54 1 1 2 3 1 2 1 32 2 2 10 1 3 1 0 1 3
23 2 4 0 0 15 2 0 1 3 6 2 1 0 3 3 1 2 1 0 1 3 0 1 0 5 1 0 6 34 1 1 4 1 1 1 1 1 1 1 0 55 2 3 0 0 1 4 3 1 0 1 4 18 2 0 4 0 0 17 2 0
1 3 5 2 0 1 2 0 1 3 2 1 0 1 1 0 1 3 2 1 0 1 1 0 6 55 1 1 2 1 1 0 1 56 2 2 1 1 3 1 0 2 3 18 0 4 0 0 12 2 0 1 3 5 2 0 2 3 7 1 0 1 1
0 4 1 0 10 56 1 1 2 1 1 1 1 57 2 2 0 1 3 1 0 1 3 29 0 4 0 0 9 3 1 2 1 0 1 3 0 1 0 16 1 0 11 57 1 1 2 1 1 1 1 58 2 2 0 1 3 1 0 1 3
33 0 4 0 0 9 3 1 2 1 0 1 3 0 1 0 17 1 0 14 58 1 1 2 1 1 1 1 59 2 2 0 1 3 1 0 1 3 37 0 4 0 0 9 3 1 2 1 0 1 3 0 1 0 18 1 0 17 59 1 1
2 1 1 1 1 60 3 1 8 2 0 1 3 1 0 1 3 41 0 4 0 0 9 3 1 2 1 0 1 3 0 1 0 19 1 0 20 60 1 1 3 1 1 1 1 1 1 20 3 3 0 0 1 2 1 1 4 1 0 0 1 4
14 2 0 4 0 0 12 3 1 2 1 0 1 3 0 1 0 3 3 2 1 0 1 1 0 6 76 1 1 1 2 1 3 2 4 55 1 5 1 6 1 7 1 8 1 9 1 10 1 11 1 12 1 13 1 14 1 15 1 16
1 17 1 18 1 19 1 20 4 43 21 56 61 3 22 39 66 4 23 34 37 63 1 24 1 25 1 26 1 27 1 28 1 29 1 30 1 31 1 32 1 33 1 17 4 35 44 46 68 3
36 58 59 4 43 21 56 61 1 38 1 19 1 40 1 41 1 42 1 33 4 43 21 56 61 1 45 1 32 1 47 1 48 1 49 1 50 1 51 1 52 1 53 1 54 2 4 55 1 32 1
57 1 32 1 31 1 60 1 41 1 62 1 41 1 64 1 65 1 32 1 67 1 32 1 69 1 70 1 71 1 72 1 73 1 74 1 20 1 0"

def tabC : Tab St := readTab st text

/-- The table for the kernel. -/
noncomputable def tab : Tab St := lit% tabC

theorem sw_ok : tab.sw.all (Sweep.ok trans) = true := by decide +kernel

/-! Every rule holds. -/
theorem u0 : tab.Upto trans 0 := Tab.upto_zero
theorem u1 : tab.Upto trans 50 := .next (lo := 0) (n := 50) u0 sw_ok (by decide +kernel) rfl
theorem u2 : tab.Upto trans 75 := .next (lo := 50) (n := 25) u1 sw_ok (by decide +kernel) rfl

/-! The run, 1024 uses of rules at a time. -/
noncomputable def s0 : RT.St := tab.start
theorem h0 : tab.Reached trans .A s0 := Tab.reached_start (by decide +kernel)
noncomputable def s1 : RT.St := lit% tabC.after 1024
theorem h1 : tab.Reached trans .A s1 := h0.stage u2 10 (by decide +kernel)
noncomputable def s2 : RT.St := lit% tabC.after 2048
theorem h2 : tab.Reached trans .A s2 := h1.stage u2 10 (by decide +kernel)
noncomputable def s3 : RT.St := lit% tabC.after 3072
theorem h3 : tab.Reached trans .A s3 := h2.stage u2 10 (by decide +kernel)
noncomputable def s4 : RT.St := lit% tabC.after 4096
theorem h4 : tab.Reached trans .A s4 := h3.stage u2 10 (by decide +kernel)
noncomputable def s5 : RT.St := lit% tabC.after 5120
theorem h5 : tab.Reached trans .A s5 := h4.stage u2 10 (by decide +kernel)
noncomputable def s6 : RT.St := lit% tabC.after 6144
theorem h6 : tab.Reached trans .A s6 := h5.stage u2 10 (by decide +kernel)
noncomputable def s7 : RT.St := lit% tabC.after 7168
theorem h7 : tab.Reached trans .A s7 := h6.stage u2 10 (by decide +kernel)
noncomputable def s8 : RT.St := lit% tabC.after 8192
theorem h8 : tab.Reached trans .A s8 := h7.stage u2 10 (by decide +kernel)
noncomputable def s9 : RT.St := lit% tabC.after 9216
theorem h9 : tab.Reached trans .A s9 := h8.stage u2 10 (by decide +kernel)
noncomputable def s10 : RT.St := lit% tabC.after 10240
theorem h10 : tab.Reached trans .A s10 := h9.stage u2 10 (by decide +kernel)
noncomputable def s11 : RT.St := lit% tabC.after 11264
theorem h11 : tab.Reached trans .A s11 := h10.stage u2 10 (by decide +kernel)
noncomputable def s12 : RT.St := lit% tabC.after 12288
theorem h12 : tab.Reached trans .A s12 := h11.stage u2 10 (by decide +kernel)
noncomputable def s13 : RT.St := lit% tabC.after 13312
theorem h13 : tab.Reached trans .A s13 := h12.stage u2 10 (by decide +kernel)
noncomputable def s14 : RT.St := lit% tabC.after 14336
theorem h14 : tab.Reached trans .A s14 := h13.stage u2 10 (by decide +kernel)
noncomputable def s15 : RT.St := lit% tabC.after 15360
theorem h15 : tab.Reached trans .A s15 := h14.stage u2 10 (by decide +kernel)
noncomputable def s16 : RT.St := lit% tabC.after 16384
theorem h16 : tab.Reached trans .A s16 := h15.stage u2 10 (by decide +kernel)
noncomputable def s17 : RT.St := lit% tabC.after 17408
theorem h17 : tab.Reached trans .A s17 := h16.stage u2 10 (by decide +kernel)
noncomputable def s18 : RT.St := lit% tabC.after 18432
theorem h18 : tab.Reached trans .A s18 := h17.stage u2 10 (by decide +kernel)
noncomputable def s19 : RT.St := lit% tabC.after 19456
theorem h19 : tab.Reached trans .A s19 := h18.stage u2 10 (by decide +kernel)
noncomputable def s20 : RT.St := lit% tabC.after 20480
theorem h20 : tab.Reached trans .A s20 := h19.stage u2 10 (by decide +kernel)
noncomputable def s21 : RT.St := lit% tabC.after 21504
theorem h21 : tab.Reached trans .A s21 := h20.stage u2 10 (by decide +kernel)
noncomputable def s22 : RT.St := lit% tabC.after 22528
theorem h22 : tab.Reached trans .A s22 := h21.stage u2 10 (by decide +kernel)
noncomputable def s23 : RT.St := lit% tabC.after 23552
theorem h23 : tab.Reached trans .A s23 := h22.stage u2 10 (by decide +kernel)
noncomputable def s24 : RT.St := lit% tabC.after 24576
theorem h24 : tab.Reached trans .A s24 := h23.stage u2 10 (by decide +kernel)
noncomputable def s25 : RT.St := lit% tabC.after 25600
theorem h25 : tab.Reached trans .A s25 := h24.stage u2 10 (by decide +kernel)
noncomputable def s26 : RT.St := lit% tabC.after 26624
theorem h26 : tab.Reached trans .A s26 := h25.stage u2 10 (by decide +kernel)
noncomputable def s27 : RT.St := lit% tabC.after 27648
theorem h27 : tab.Reached trans .A s27 := h26.stage u2 10 (by decide +kernel)
noncomputable def s28 : RT.St := lit% tabC.after 28672
theorem h28 : tab.Reached trans .A s28 := h27.stage u2 10 (by decide +kernel)
noncomputable def s29 : RT.St := lit% tabC.after 29696
theorem h29 : tab.Reached trans .A s29 := h28.stage u2 10 (by decide +kernel)
noncomputable def s30 : RT.St := lit% tabC.after 30720
theorem h30 : tab.Reached trans .A s30 := h29.stage u2 10 (by decide +kernel)
noncomputable def s31 : RT.St := lit% tabC.after 31744
theorem h31 : tab.Reached trans .A s31 := h30.stage u2 10 (by decide +kernel)
noncomputable def s32 : RT.St := lit% tabC.after 32768
theorem h32 : tab.Reached trans .A s32 := h31.stage u2 10 (by decide +kernel)
noncomputable def s33 : RT.St := lit% tabC.after 33792
theorem h33 : tab.Reached trans .A s33 := h32.stage u2 10 (by decide +kernel)
noncomputable def s34 : RT.St := lit% tabC.after 34816
theorem h34 : tab.Reached trans .A s34 := h33.stage u2 10 (by decide +kernel)
noncomputable def s35 : RT.St := lit% tabC.after 35840
theorem h35 : tab.Reached trans .A s35 := h34.stage u2 10 (by decide +kernel)
noncomputable def s36 : RT.St := lit% tabC.after 36864
theorem h36 : tab.Reached trans .A s36 := h35.stage u2 10 (by decide +kernel)
noncomputable def s37 : RT.St := lit% tabC.after 37888
theorem h37 : tab.Reached trans .A s37 := h36.stage u2 10 (by decide +kernel)
noncomputable def s38 : RT.St := lit% tabC.after 38912
theorem h38 : tab.Reached trans .A s38 := h37.stage u2 10 (by decide +kernel)
noncomputable def s39 : RT.St := lit% tabC.after 39936
theorem h39 : tab.Reached trans .A s39 := h38.stage u2 10 (by decide +kernel)

/-- **The machine does not halt in its first 10^512 steps** (kernel). -/
theorem long_run : ∃ c, steps (10 ^ 512) init = some c := h39.runs _ (by decide +kernel)

end H107208.LongKernel

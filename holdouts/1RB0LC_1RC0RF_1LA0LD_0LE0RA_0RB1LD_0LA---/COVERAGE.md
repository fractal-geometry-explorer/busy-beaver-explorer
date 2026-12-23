# Coverage pass: `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`

Written by `tools/ruledraft/coverreport.py` from the run of `tools/ruledraft/cover.py` on 23 December 2026 (item 17 of the 23 December brainstorm). The rules are the theorems of [`lean/VisitRules.lean`](lean/VisitRules.lean); which rule applies to which visit of the run is computed, not proved.

**The batch's window** (the last 20,000 visits of 10^9 steps): its 4 rules covered 18,971 of 19,998 pairs of consecutive visits to the same end; 1,027 were left. Now 19,920 are covered by one rule each, 29 by a chain of rules, and 49 are not covered.

**The whole run** (every visit from blank tape to 10^9 steps): 93,747 pairs. 93,121 are instances of one `visit_` rule. 238 more are chains: the leg to the other end, 85,400 visits there that are each an instance of a rule, and the leg back. **388 are not covered** (listed below).

**Left out for size.** The search found 194 more rules, nearly all used for a single visit and together 24.4 MB of proof. They are not in the Lean file (which is held under 3.0 MB to keep the repository and Lean's memory use small) and were not compiled, so the 356 visits and 28 chains that depend on them are counted above as not covered.

**Rules:** 49 (4 batch, 3 window, 4 open, 22 iterated, 16 leg). Lean compiles the file.

- *batch*: found by the batch decode pass (at least three visits, exponents change by constants).
- *window*: the same kind of rule for a visit seen once or twice.
- *open*: the end is what the symbolic run reaches, so new exponents are sums and multiples of old ones (a phase change).
- *iterated*: an open rule whose run goes through an inner loop: one round is proved for all block sizes, `k` rounds by induction on `k`, and the rule uses as many rounds as the shrinking block allows.
- *observed tape*: no variable at all: the run from this one tape, checked by Lean's kernel. It covers its visit and generalises nothing.
- *leg*: from a visit to one end to the next visit to the other end; used in chains.

## The rules

| rule | kind | visits in the batch window | visits in the whole run | from | to |
|---|---|---|---|---|---|
| `visit_L_1` | batch | 11,586 | 61,632 | `0^inf E> 0 (01)^v1+2 0 0 (01)^v3+2 1 (01)^v5+2 0^inf` | `0^inf E> 0 (01)^v1+1 0 0 (01)^v3+3 1 (01)^v5+2 0^inf` |
| `visit_L_2` | batch | 5,799 | 23,396 | `0^inf E> 0 (01)^v1+2 0 0 (01)^v3+2 1 (01)^v5+2 1 (01)^v7+2 0^inf` | `0^inf E> 0 (01)^v1+1 0 0 (01)^v3+3 1 (01)^v5+2 1 (01)^v7+2 0^inf` |
| `visit_L_3` | batch | 1,550 | 3,892 | `0^inf E> 0 (01)^v1+2 0 0 (01)^v3+2 1 (01)^v5+2 1 (01)^v7+2 0 0 0 1 0^inf` | `0^inf E> 0 (01)^v1+1 0 0 (01)^v3+3 1 (01)^v5+2 1 (01)^v7+2 0 0 0 1 0^inf` |
| `visit_L_4` | batch | 36 | 272 | `0^inf E> 0 0 1 0 0 (01)^v1+2 1 R` | `0^inf E> 0 0 0 (01)^v1+3 1 R` |
| `visit_L_5` | window | 385 | 1,651 | `0^inf E> 0 (01)^v1+2 0 0 (01)^v3+2 1 (01)^v5+2 1 (01)^v7+2 1 (01)^v9+2 0^inf` | `0^inf E> 0 (01)^v1+1 0 0 (01)^v3+3 1 (01)^v5+2 1 (01)^v7+2 1 (01)^v9+2 0^inf` |
| `visit_L_6` | window | 366 | 366 | `0^inf E> 0 (01)^v1+2 0 0 (01)^v3+2 1 (01)^v5+2 1 (01)^v7+2 1 (01)^v9+2 1 (01)^v11+2 0^inf` | `0^inf E> 0 (01)^v1+1 0 0 (01)^v3+3 1 (01)^v5+2 1 (01)^v7+2 1 (01)^v9+2 1 (01)^v11+2 0^inf` |
| `visit_L_7` | open | 35 | 272 | `0^inf D> (01)^v0+2 0 0 0 1 1 R` | `0^inf E> 0 0 (10)^v0+1 0 0 1 0 1 1 R` |
| `visit_R_8` | iterated | 18 | 160 | `L (01)^v3+2 1 (01)^6*v1+13 1 C> 1 0^inf` | `L 0 (10)^3*v1+v3+5 1 0 1 0 1 0 0 1 0 1 (01)^3*v1+6 1 C> 1 0^inf` |
| `visit_R_9` | iterated | 1 | 10 | `L (01)^v3+2 1 (01)^6*v1+15 1 C> 1 0^inf` | `L 0 (10)^3*v1+v3+6 1 0 1 0 1 0 0 1 0 1 (01)^3*v1+7 1 C> 1 0^inf` |
| `visit_R_10` | iterated | 2 | 13 | `L (01)^v3+2 1 (01)^6*v1+17 1 C> 1 0^inf` | `L 0 (10)^3*v1+v3+7 1 0 1 0 1 0 0 1 0 1 (01)^3*v1+8 1 C> 1 0^inf` |
| `visit_L_11` | iterated | 12 | 79 | `0^inf D> 1 1 (01)^6*v1+16 0 0 0 1 1 R` | `0^inf D> 0 1 0 (10)^3*v1+5 1 0 1 0 1 0 0 0 1 1 0 1 (01)^3*v1+7 1 R` |
| `visit_L_12` | iterated | 3 | 10 | `0^inf D> 1 1 (01)^12*v1+24 0 0 0 1 1 R` | `0^inf D> 0 1 0 (10)^6*v1+9 1 0 1 0 1 0 0 0 1 1 0 1 (01)^6*v1+11 1 R` |
| `visit_L_14` | iterated | 14 | 118 | `0^inf E> 0 0 0 (01)^v1+2 1 (01)^6*v3+17 0^inf` | `0^inf D> 1 1 0 (10)^v1+3*v3+8 1 0 1 0 1 0 0 0 1 1 0 1 (01)^3*v3+7 0^inf` |
| `visit_L_16` | open | 12 | 97 | `0^inf C> 0 (01)^v1+2 0^inf` | `0^inf D> 1 1 0 (10)^v1+1 0 0 1 0^inf` |
| `visit_L_17` | iterated | 11 | 120 | `0^inf D> 1 1 (01)^6*v1+16 0 0 0 1 0^inf` | `0^inf D> 0 1 0 (10)^3*v1+5 1 0 1 0 1 0 0 0 1 1 0 1 (01)^3*v1+7 0^inf` |
| `visit_R_18` | iterated | 11 | 88 | `0^inf (01)^v3+2 0 (01)^3*v1+8 1 C> 1 0^inf` | `0^inf 1 1 (01)^v3+1 0 1 0 1 0 1 0 1 (01)^3*v1+6 1 C> 1 0^inf` |
| `visit_R_19` | iterated | 6 | 30 | `0^inf 1 1 (01)^2*v3+4 1 (01)^12*v1+490 1 C> 1 0^inf` | `0^inf 0 (10)^3*v1+v3+122 1 0 1 0 1 0 0 1 0 1 (01)^3*v1+v3+124 0 1 1 (01)^6*v1+244 1 C> 1 0^inf` |
| `visit_L_21` | iterated | 8 | 57 | `0^inf E> 0 0 0 (01)^v1+2 1 (01)^v3+2 1 (01)^6*v5+14 0^inf` | `0^inf D> 1 1 0 (10)^v1+2 0 0 1 (01)^v3+3*v5+8 0 1 0 1 0 1 0 1 (01)^3*v5+6 0^inf` |
| `visit_R_22` | iterated | 4 | 25 | `L 0 (01)^v3+2 0 (01)^3*v1+8 1 C> 1 0^inf` | `L 1 1 (01)^v3+1 0 1 0 1 0 1 0 1 (01)^3*v1+6 1 C> 1 0^inf` |
| `visit_R_24` | iterated | 2 | 8 | `L 0 (01)^v3+2 0 (01)^6*v1+12 1 C> 1 0^inf` | `L 1 1 (01)^v3+1 0 1 0 1 0 1 0 1 (01)^6*v1+10 1 C> 1 0^inf` |
| `visit_L_26` | iterated | 6 | 44 | `0^inf D> 1 1 (01)^6*v1+16 0 0 R` | `0^inf D> 0 1 0 (10)^3*v1+5 1 0 1 0 1 0 0 0 1 1 0 1 (01)^3*v1+6 R` |
| `visit_R_27` | iterated | 7 | 67 | `0^inf 1 1 (01)^6*v1+13 1 C> 1 0^inf` | `0^inf 0 (10)^3*v1+4 1 0 1 0 1 0 0 1 0 1 (01)^3*v1+6 1 C> 1 0^inf` |
| `visit_L_28` | iterated | 7 | 67 | `0^inf D> 1 1 (01)^6*v1+13 0 0 0 1 0^inf` | `0^inf C> 0 0 1 (01)^3*v1+6 0 1 0 1 0 1 0 1 (01)^3*v1+6 0^inf` |
| `visit_R_30` | iterated | 6 | 79 | `0^inf 1 1 (01)^v3+2 0 (01)^3*v1+8 1 C> 1 0^inf` | `0^inf 1 1 0 1 (01)^v3+2 0 1 0 1 0 1 0 1 (01)^3*v1+6 1 C> 1 0^inf` |
| `visit_L_31` | open | 6 | 92 | `0^inf C> 1 (01)^v1+2 0^inf` | `0^inf D> 1 1 0 (10)^v1+2 0 0 1 0^inf` |
| `visit_L_32` | iterated | 6 | 58 | `0^inf D> 1 1 (01)^6*v1+13 0 0 0 1 1 (01)^6*v3+17 0^inf` | `0^inf C> 0 0 1 (01)^3*v1+6 0 1 0 1 0 1 0 1 (01)^3*v1+3*v3+15 1 (01)^3*v3+8 0^inf` |
| `visit_R_33` | iterated | 6 | 58 | `0^inf (01)^v5+2 0 (01)^v3+2 1 (01)^6*v1+16 1 C> 1 0^inf` | `0^inf 1 1 (01)^v5+1 0 1 0 1 0 1 0 1 (01)^3*v1+v3+8 0 1 1 (01)^3*v1+7 1 C> 1 0^inf` |
| `visit_L_34` | open | 5 | 38 | `0^inf C> 0 (01)^v1+2 0 (01)^v3+2 R` | `0^inf D> 1 1 0 (10)^v1+1 0 0 1 1 (01)^v3+1 R` |
| `visit_L_35` | iterated | 4 | 25 | `0^inf C> 0 (01)^v1+2 1 (01)^6*v3+17 0^inf` | `0^inf D> 1 1 0 (10)^v1+3*v3+7 1 0 1 0 1 0 0 0 1 1 0 1 (01)^3*v3+7 0^inf` |
| `visit_L_39` | iterated | 3 | 44 | `0^inf E> 0 0 0 (01)^v1+2 1 (01)^6*v3+14 0^inf` | `0^inf C> 1 0 1 (01)^v1+3*v3+9 0 1 0 1 0 1 0 1 (01)^3*v3+6 0^inf` |
| `visit_L_42` | iterated | 3 | 34 | `0^inf C> 0 (01)^v1+2 1 (01)^6*v3+14 0^inf` | `0^inf C> 1 0 1 (01)^v1+3*v3+8 0 1 0 1 0 1 0 1 (01)^3*v3+6 0^inf` |
| `leg_R_60` | leg | 9 | 62 | `0^inf 1 1 (01)^v3+2 1 (01)^6*v1+16 1 C> 1 0^inf` | `0^inf D> 1 1 0 (10)^3*v1+v3+7 1 0 1 0 1 0 0 0 1 1 0 1 (01)^3*v1+7 0^inf` |
| `leg_L_61` | leg | 10 | 71 | `0^inf E> 0 0 0 (01)^v1+2 1 (01)^v3+2 1 (01)^v5+2 0^inf` | `0^inf 1 1 (01)^v1+2 0 1 1 (01)^v3+1 0 1 1 (01)^v5+1 1 C> 1 0^inf` |
| `leg_R_62` | leg | 5 | 40 | `0^inf 1 1 (01)^v5+2 1 (01)^v3+2 0 (01)^3*v1+8 1 C> 1 0^inf` | `0^inf D> 1 1 0 (10)^v5+1 0 0 1 (01)^v3+2 0 1 0 1 0 1 0 1 (01)^3*v1+6 0^inf` |
| `leg_L_63` | leg | 18 | 169 | `0^inf E> 0 0 0 (01)^v1+2 1 (01)^v3+2 0^inf` | `0^inf 1 1 (01)^v1+2 0 1 1 (01)^v3+1 1 C> 1 0^inf` |
| `leg_R_64` | leg | 11 | 121 | `0^inf 1 1 (01)^v1+2 1 C> 1 0^inf` | `0^inf D> 1 1 0 (10)^v1+2 0 0 1 0^inf` |
| `leg_R_65` | leg | 4 | 20 | `0^inf (01)^v3+2 1 1 (01)^v1+2 1 C> 1 0^inf` | `0^inf C> 0 0 (10)^v3+2 0 (10)^v1+2 0 0 1 0^inf` |
| `leg_L_66` | leg | 1 | 7 | `0^inf E> 0 0 0 (01)^v1+2 1 (01)^v3+2 1 (01)^v5+2 1 (01)^v7+2 0^inf` | `0^inf 1 1 (01)^v1+2 0 1 1 (01)^v3+1 0 1 1 (01)^v5+1 0 1 1 (01)^v7+1 1 C> 1 0^inf` |
| `leg_L_69` | leg | 1 | 1 | `0^inf E> 0 0 0 (01)^v1+2 1 (01)^12*v3+366 1 (01)^12*v5+35 0 0 0 1 0^inf` | `0^inf 1 (10)^v1+6*v3+3*v5+192 1 0 1 0 1 0 0 1 0 1 (01)^6*v3+3*v5+191 0 1 1 (01)^6*v5+17 1 C> 1 0^inf` |
| `leg_L_70` | leg | 2 | 6 | `0^inf E> 0 0 0 (01)^v1+2 1 (01)^v3+2 1 (01)^6*v5+16 0 0 0 1 0^inf` | `0^inf 1 (10)^v1+3 1 (10)^v3+3*v5+7 1 0 1 0 1 0 0 1 0 1 (01)^3*v5+8 1 C> 1 0^inf` |
| `leg_R_71` | leg | 1 | 3 | `0^inf 1 1 (01)^v5+2 1 (01)^v3+2 0 (01)^6*v1+16 1 C> 1 0^inf` | `0^inf D> 1 1 0 (10)^v5+1 0 0 1 (01)^v3+2 0 1 0 1 0 1 0 1 (01)^6*v1+14 0^inf` |
| `visit_L_76` | window | 0 | 190 | `0^inf E> 0 (01)^v1+2 0 0 (01)^v3+2 1 (01)^v5+2 1 (01)^v7+2 0 0 0 1 1 (01)^v9+2 0 0 0 1 0^inf` | `0^inf E> 0 (01)^v1+1 0 0 (01)^v3+3 1 (01)^v5+2 1 (01)^v7+2 0 0 0 1 1 (01)^v9+2 0 0 0 1 0^inf` |
| `visit_R_99` | iterated | 0 | 29 | `0^inf 1 1 (01)^2*v3+4 1 (01)^12*v1+22 1 C> 1 0^inf` | `0^inf 0 (10)^3*v1+v3+5 1 0 1 0 1 0 0 1 0 1 (01)^3*v1+v3+7 0 1 1 (01)^6*v1+10 1 C> 1 0^inf` |
| `leg_R_230` | leg | 0 | 1 | `0^inf 1 1 (01)^v5+2 1 (01)^v3+2 0 0 1 0 1 0 1 0 1 0 1 1 C> 1 0^inf` | `0^inf D> 1 1 0 (10)^v5+1 0 0 1 0 (10)^v3+2 1 0 1 0 1 0 1 0 1 0 1 0 1 0^inf` |
| `leg_R_232` | leg | 0 | 1 | `0^inf 1 1 (01)^90 1 (01)^12 1 C> 1 0^inf` | `0^inf D> 1 1 0 1 (01)^89 0 1 0 1 0 1 0 1 0 1 0 1 0 0 0 1 1 0 1 0 1 0 1 0 1 0 1 0 1 0^inf` |
| `leg_R_237` | leg | 0 | 1 | `0^inf 1 1 (01)^v5+2 1 (01)^6*v3+17 1 (01)^10 1 C> 1 0^inf` | `0^inf D> 1 1 0 (10)^3*v3+v5+10 1 0 1 0 1 0 0 0 1 1 0 1 (01)^3*v3+10 1 (01)^5 0^inf` |
| `leg_L_238` | leg | 0 | 1 | `0^inf E> 0 0 0 (01)^v1+2 1 (01)^12*v3+119 1 (01)^12*v5+25 0 0 0 1 0^inf` | `0^inf 1 (10)^v1+6*v3+3*v5+66 1 0 1 0 1 0 0 1 0 1 (01)^6*v3+3*v5+65 0 1 1 (01)^6*v5+12 1 C> 1 0^inf` |
| `leg_R_242` | leg | 0 | 1 | `0^inf 1 1 (01)^v5+2 1 (01)^2*v3+4 1 (01)^12*v1+124 1 C> 1 0^inf` | `0^inf D> 1 1 0 (10)^3*v1+v3+v5+32 1 0 1 0 1 0 0 0 1 1 0 1 (01)^3*v1+v3+32 1 (01)^6*v1+62 0^inf` |
| `leg_R_243` | leg | 0 | 1 | `0^inf 1 1 (01)^v7+2 1 (01)^6*v5+17 1 (01)^v3+2 0 (01)^3*v1+8 1 C> 1 0^inf` | `0^inf D> 1 1 0 (10)^3*v5+v7+8 1 0 1 0 0 0 1 1 0 1 (01)^3*v1+v3+3*v5+19 0^inf` |

## Visits not covered

- 356 visits and 28 chains whose rule was left out for size (above).
- Right end, steps 103,680,910 to 104,105,564, `11 (01)^203 1 (01)^200 1 (01)^205 1 (01)^218 11` to `11 (01)^381 0 (01)^181 1 (01)^157 1 (01)^108 11`: inner loop: 424,654 steps with no visit to either end in between; a block is worked off by a number of round trips that grows with it, which needs an iterated rule.
- Left end, steps 103,677,587 to 104,207,024, `000 (01)^202 1 (01)^200 1 (01)^205 1 (01)^219` to `1 (01)^382 0 (01)^285 00011 (01)^162 0001`: chain of 5 visits to the other end, one of which is itself uncovered.
- Left end, steps 728,355,905 to 729,923,698, `000 (01)^388 1 (01)^386 1 (01)^397 1 (01)^423` to `11 (01)^734 00011 (01)^345 1 (01)^304 1 (01)^211`: chain of 1 visit to the other end whose leg back is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 728,362,300 to 731,156,652, `11 (01)^389 1 (01)^386 1 (01)^397 1 (01)^422 11` to `11 (01)^370 1 (01)^367 1 (01)^345 1 (01)^304 1 (01)^210 11`: chain of 370 visits to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).

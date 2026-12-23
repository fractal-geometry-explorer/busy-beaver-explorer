# Coverage pass: `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`

Written by `tools/ruledraft/coverreport.py` from the run of `tools/ruledraft/cover.py` on 23 December 2026 (item 17 of the 23 December brainstorm). The rules are the theorems of [`lean/VisitRules.lean`](lean/VisitRules.lean); which rule applies to which visit of the run is computed, not proved.

**The batch's window** (the last 20,000 visits of 10^9 steps): its 4 rules covered 18,971 of 19,998 pairs of consecutive visits to the same end; 1,027 were left. Now 19,783 are covered by one rule each, 0 by a chain of rules, and 215 are not covered.

**The whole run** (every visit from blank tape to 10^9 steps): 93,747 pairs. 91,931 are instances of one `visit_` rule. 3 more are chains: the leg to the other end, 24 visits there that are each an instance of a rule, and the leg back. **1,813 are not covered** (listed below).

**Left out for size.** The search found 8 more rules, nearly all used for a single visit and together 0.3 MB of proof. They are not in the Lean file (which is held under 1.0 MB to keep the repository and Lean's memory use small) and were not compiled, so the 2 visits and 1 chains that depend on them are counted above as not covered.

**Rules:** 31 (4 batch, 3 window, 22 open, 2 leg). Lean compiles the file.

- *batch*: found by the batch decode pass (at least three visits, exponents change by constants).
- *window*: the same kind of rule for a visit seen once or twice.
- *open*: the end is what the symbolic run reaches, so new exponents are sums and multiples of old ones (a phase change).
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
| `visit_L_8` | open | 12 | 97 | `0^inf C> 0 (01)^v1+2 0^inf` | `0^inf D> 1 1 0 (10)^v1+1 0 0 1 0^inf` |
| `visit_L_9` | open | 6 | 92 | `0^inf C> 1 (01)^v1+2 0^inf` | `0^inf D> 1 1 0 (10)^v1+2 0 0 1 0^inf` |
| `visit_L_10` | open | 5 | 38 | `0^inf C> 0 (01)^v1+2 0 (01)^v3+2 R` | `0^inf D> 1 1 0 (10)^v1+1 0 0 1 1 (01)^v3+1 R` |
| `visit_L_11` | open | 3 | 8 | `0^inf C> 1 (01)^v1+2 0 (01)^v3+2 R` | `0^inf D> 1 1 0 (10)^v1+2 0 0 1 1 (01)^v3+1 R` |
| `leg_L_12` | leg | 15 | 123 | `0^inf E> 0 0 0 (01)^v1+2 1 (01)^v3+2 0^inf` | `0^inf 1 1 (01)^v1+2 0 1 1 (01)^v3+1 1 C> 1 0^inf` |
| `leg_R_17` | leg | 7 | 71 | `0^inf 1 1 (01)^v1+2 1 C> 1 0^inf` | `0^inf D> 1 1 0 (10)^v1+2 0 0 1 0^inf` |
| `visit_L_20` | window | 0 | 190 | `0^inf E> 0 (01)^v1+2 0 0 (01)^v3+2 1 (01)^v5+2 1 (01)^v7+2 0 0 0 1 1 (01)^v9+2 0 0 0 1 0^inf` | `0^inf E> 0 (01)^v1+1 0 0 (01)^v3+3 1 (01)^v5+2 1 (01)^v7+2 0 0 0 1 1 (01)^v9+2 0 0 0 1 0^inf` |
| `visit_R_21` | open | 0 | 3 | `L (01)^v3+2 1 (01)^7 1 C> 1 0^inf` | `L (01)^v3+1 0 1 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 1 1 C> 1 0^inf` |
| `visit_R_23` | open | 0 | 2 | `L (01)^v3+2 1 0 1 0 1 0 1 0 1 0 1 1 C> 1 0^inf` | `L (01)^v3+1 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 1 C> 1 0^inf` |
| `visit_R_24` | open | 0 | 1 | `L (01)^32 1 (01)^19 1 C> 1 0^inf` | `L (01)^31 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 1 C> 1 0^inf` |
| `visit_R_25` | open | 0 | 2 | `L (01)^v3+2 1 (01)^13 1 C> 1 0^inf` | `L (01)^v3+1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 1 C> 1 0^inf` |
| `visit_R_26` | open | 0 | 1 | `L (01)^50 1 (01)^31 1 C> 1 0^inf` | `L (01)^49 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 …  1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 1 C> 1 0^inf` |
| `visit_R_27` | open | 0 | 3 | `L (01)^v3+2 1 (01)^19 1 C> 1 0^inf` | `L (01)^v3+1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 1 C> 1 0^inf` |
| `visit_R_28` | open | 0 | 1 | `L (01)^v3+2 1 (01)^27 1 C> 1 0^inf` | `L (01)^v3+1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 1 C> 1 0^inf` |
| `visit_R_29` | open | 0 | 2 | `L (01)^v3+2 1 (01)^25 1 C> 1 0^inf` | `L (01)^v3+1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 1 C> 1 0^inf` |
| `visit_R_30` | open | 0 | 2 | `L (01)^v3+2 1 (01)^31 1 C> 1 0^inf` | `L (01)^v3+1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 …  1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 1 C> 1 0^inf` |
| `visit_R_31` | open | 0 | 1 | `L (01)^v3+2 1 (01)^11 1 C> 1 0^inf` | `L (01)^v3+1 0 1 0 1 0 1 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 1 C> 1 0^inf` |
| `visit_L_32` | open | 0 | 1 | `0^inf D> 1 1 0 1 0 1 0 1 0 1 0 0 0 1 0^inf` | `0^inf D> 0 1 0 1 0 1 0 0 0 1 1 0 1 0 1 0^inf` |
| `visit_L_33` | open | 0 | 1 | `0^inf D> 1 1 (01)^10 0 0 0 1 0^inf` | `0^inf D> 0 1 0 1 0 1 0 1 0 1 0 1 0 0 0 1 1 0 1 0 1 0 1 0 1 0 1 0^inf` |
| `visit_L_34` | open | 0 | 1 | `0^inf E> 0 0 0 (01)^7 1 0 1 0 1 0 1 0 1 0 1 0^inf` | `0^inf D> 1 1 0 1 (01)^7 0 1 0 1 0 0 0 1 1 0 1 0 1 0^inf` |
| `visit_L_35` | open | 0 | 1 | `0^inf D> 1 1 (01)^22 0 0 0 1 0^inf` | `0^inf D> 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 0 0 1 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^inf` |
| `visit_L_36` | open | 0 | 1 | `0^inf E> 0 0 0 (01)^v1+2 1 (01)^11 0^inf` | `0^inf D> 1 1 0 1 (01)^v1+2 0 1 0 1 0 1 0 1 0 1 0 0 0 1 1 0 1 0 1 0 1 0 1 0 1 0^inf` |
| `visit_L_38` | open | 0 | 1 | `0^inf E> 0 0 0 (01)^19 1 (01)^17 0^inf` | `0^inf D> 1 1 0 1 (01)^19 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 0 0 1 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^inf` |
| `visit_L_39` | open | 0 | 1 | `0^inf E> 0 0 0 (01)^25 1 (01)^23 0^inf` | `0^inf D> 1 1 0 1 (01)^25 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 0 0 1 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^inf` |

## Visits not covered

- 2 visits and 1 chains whose rule was left out for size (above).
- By kind: 1,278 chain, 322 not tried (time budget), 210 inner loop. The first 40 are listed; `cover.py --json` gives all of them.
- Right end, steps 1 to 20, `10` to `110111`: chain of 1 visit to the other end whose leg out and back is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 4 to 31, `101` to `11010001`: chain of 1 visit to the other end whose leg out and back is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 20 to 62, `110111` to `010 (01)^2 11`: chain of 1 visit to the other end whose leg out and back is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 31 to 106, `11010001` to `0 (01)^5`: chain of 1 visit to the other end whose leg out and back is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 62 to 128, `010 (01)^2 11` to `11 (01)^4 11`: chain of 1 visit to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 330 to 372, `11 (01)^5 10111` to `11 (01)^5 0 (01)^2 11`: not tried (time budget).
- Left end, steps 293 to 426, `000 (01)^4 1 (01)^2` to `1 (01)^10`: chain of 2 visits to the other end, one of which is itself uncovered.
- Right end, steps 372 to 478, `11 (01)^5 0 (01)^2 11` to `11 (01)^10 11`: chain of 1 visit to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 1,154 to 1,457, `11 (01)^10 00011 (01)^2` to `(01)^6 00011 (01)^5 1 (01)^2`: not tried (time budget).
- Right end, steps 1,022 to 1,680, `11 (01)^8 1 (01)^4 11` to `11 (01)^8 1 (01)^5 10111`: chain of 8 visits to the other end, one of which is itself uncovered.
- Right end, steps 1,680 to 1,722, `11 (01)^8 1 (01)^5 10111` to `11 (01)^8 1 (01)^5 0 (01)^2 11`: not tried (time budget).
- Left end, steps 1,608 to 1,793, `000 (01)^7 1 (01)^5 1 (01)^2` to `11 (01)^7 00 (01)^10`: chain of 2 visits to the other end, one of which is itself uncovered.
- Right end, steps 1,722 to 2,016, `11 (01)^8 1 (01)^5 0 (01)^2 11` to `(01)^4 0 (01)^14 11`: chain of 1 visit to the other end whose leg out and back is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 1,793 to 2,750, `11 (01)^7 00 (01)^10` to `0 (01)^20`: chain of 1 visit to the other end whose leg out and back is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 2,016 to 2,832, `(01)^4 0 (01)^14 11` to `11 (01)^19 11`: chain of 1 visit to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 2,832 to 3,702, `11 (01)^19 11` to `(01)^10 0 (01)^11 11`: chain of 1 visit to the other end whose leg back is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 2,879 to 4,196, `11 (01)^19 0001` to `0 (01)^23`: chain of 1 visit to the other end whose leg out and back is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 3,702 to 4,290, `(01)^10 0 (01)^11 11` to `11 (01)^22 11`: chain of 1 visit to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 6,004 to 7,210, `11 (01)^14 1 (01)^10 11` to `(01)^10 0 (01)^12 1 (01)^4 11`: chain of 1 visit to the other end whose leg out and back is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 6,364 to 8,059, `11 (01)^19 00011 (01)^5` to `0 (01)^26 1 (01)^2`: chain of 1 visit to the other end whose leg out and back is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 7,210 to 8,176, `(01)^10 0 (01)^12 1 (01)^4 11` to `11 (01)^26 10111`: chain of 1 visit to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 8,176 to 8,218, `11 (01)^26 10111` to `11 (01)^26 0 (01)^2 11`: not tried (time budget).
- Left end, steps 8,059 to 8,314, `0 (01)^26 1 (01)^2` to `1 (01)^31`: chain of 2 visits to the other end, one of which is itself uncovered.
- Right end, steps 8,218 to 8,450, `11 (01)^26 0 (01)^2 11` to `11 (01)^31 11`: chain of 1 visit to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 8,450 to 10,412, `11 (01)^31 11` to `(01)^16 0 (01)^17 11`: chain of 1 visit to the other end whose leg back is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 8,521 to 11,476, `11 (01)^31 0001` to `0 (01)^35`: chain of 1 visit to the other end whose leg out and back is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 10,412 to 11,618, `(01)^16 0 (01)^17 11` to `11 (01)^34 11`: chain of 1 visit to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 15,846 to 17,409, `11 (01)^28 00011 (01)^8` to `(01)^15 00011 (01)^14 1 (01)^8`: not tried (time budget).
- Right end, steps 15,150 to 18,358, `11 (01)^20 1 (01)^16 11` to `11 (01)^17 1 (01)^14 1 (01)^7 11`: chain of 17 visits to the other end, one of which is itself uncovered.
- Left end, steps 18,190 to 18,771, `000 (01)^16 1 (01)^14 1 (01)^8` to `11 (01)^16 00 (01)^25`: chain of 2 visits to the other end whose leg out and back is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 18,771 to 19,386, `11 (01)^16 00 (01)^25` to `(01)^9 00011 (01)^32`: not tried (time budget).
- Right end, steps 18,568 to 19,874, `11 (01)^17 1 (01)^17 0 (01)^5 11` to `11 (01)^11 1 (01)^31 11`: chain of 11 visits to the other end, one of which is itself uncovered.
- Left end, steps 19,693 to 22,922, `000 (01)^10 1 (01)^32` to `1 (01)^46`: chain of 2 visits to the other end whose leg back is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 21,836 to 23,118, `11 (01)^26 0 (01)^17 11` to `11 (01)^46 11`: chain of 1 visit to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 23,219 to 27,014, `11 (01)^46 0001` to `(01)^24 00011 (01)^23`: inner loop: 3,795 steps with no visit to either end in between; a block is worked off by a number of round trips that grows with it, which needs an iterated rule.
- Right end, steps 23,118 to 29,116, `11 (01)^46 11` to `11 (01)^26 1 (01)^22 11`: chain of 26 visits to the other end, one of which is itself uncovered.
- Right end, steps 29,116 to 32,890, `11 (01)^26 1 (01)^22 11` to `(01)^19 0 (01)^21 1 (01)^10 11`: chain of 1 visit to the other end whose leg out and back is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 30,256 to 35,515, `11 (01)^37 00011 (01)^11` to `0 (01)^47 1 (01)^5`: chain of 1 visit to the other end whose leg out and back is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 32,890 to 35,728, `(01)^19 0 (01)^21 1 (01)^10 11` to `11 (01)^47 1 (01)^4 11`: chain of 1 visit to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 35,515 to 35,938, `0 (01)^47 1 (01)^5` to `11 (01)^49 00011 (01)^2`: chain of 1 visit to the other end whose leg back is not proved (an inner loop, or a proof over the size cap).

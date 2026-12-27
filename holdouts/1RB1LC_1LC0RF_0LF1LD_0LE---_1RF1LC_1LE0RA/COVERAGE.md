# Coverage pass: `1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA`

Written by `tools/ruledraft/coverreport.py` from the run of `tools/ruledraft/cover.py` on 23 December 2026 (item 17 of the 23 December brainstorm). The rules are the theorems of [`lean/VisitRules.lean`](lean/VisitRules.lean); which rule applies to which visit of the run is computed, not proved.

**The batch's window** (the last 20,000 visits of 10^9 steps): its 4 rules covered 19,995 of 19,998 pairs of consecutive visits to the same end; 3 were left. Now 19,998 are covered by one rule each.

**The whole run** (every visit from blank tape to 10^9 steps): 41,232 pairs. 41,215 are instances of one `visit_` rule. 17 more are chains: the leg to the other end, 27,907 visits there that are each an instance of a rule, and the leg back. **None is left uncovered**.

**Rules:** 38 (4 batch, 7 window, 15 open, 12 leg). Lean compiles the file.

- *batch*: found by the batch decode pass (at least three visits, exponents change by constants).
- *window*: the same kind of rule for a visit seen once or twice.
- *open*: the end is what the symbolic run reaches, so new exponents are sums and multiples of old ones (a phase change).
- *iterated*: an open rule whose run goes through an inner loop: one round is proved for all block sizes, `k` rounds by induction on `k`, and the rule uses as many rounds as the shrinking block allows.
- *observed tape*: no variable at all: the run from this one tape, checked by Lean's kernel. It covers its visit and generalises nothing.
- *leg*: from a visit to one end to the next visit to the other end; used in chains.

## The rules

| rule | kind | visits in the batch window | visits in the whole run | from | to |
|---|---|---|---|---|---|
| `visit_L_1` | batch | 6,633 | 13,625 | `0^inf C> (011)^v0+2 (1)^v1+2 0^inf` | `0^inf F> 1 (011)^v0+3 (1)^v1 0^inf` |
| `visit_L_2` | batch | 3,364 | 6,947 | `0^inf C> (011)^v0+2 (1)^v1+2 0 R` | `0^inf F> 1 (011)^v0+3 (1)^v1 0 R` |
| `visit_L_3` | batch | 6,634 | 13,630 | `0^inf F> 1 (011)^v1+2 (1)^v2+2 0^inf` | `0^inf C> (011)^v1+3 (1)^v2 0^inf` |
| `visit_L_4` | batch | 3,364 | 6,950 | `0^inf F> 1 (011)^v1+2 (1)^v2+2 0 R` | `0^inf C> (011)^v1+3 (1)^v2 0 R` |
| `visit_L_5` | open | 1 | 5 | `0^inf C> (011)^v0+2 0^inf` | `0^inf E> 1 0 1 1 1 1 (111)^v0+1 1 0^inf` |
| `visit_L_6` | window | 1 | 5 | `0^inf E> 1 0 (1)^3*v1+8 0^inf` | `0^inf E> 1 1 0 1 1 0 1 1 0 1 1 (1)^3*v1+2 0^inf` |
| `visit_L_7` | open | 1 | 5 | `0^inf E> 1 1 0 1 1 0 1 1 0 1 1 (1)^v2+2 0^inf` | `0^inf F> 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 (1)^v2+1 0^inf` |
| `visit_L_8` | window | 0 | 8 | `0^inf D> 0 (1)^v1+2 0^inf` | `0^inf F> 1 0 1 1 0 1 1 (1)^v1 0^inf` |
| `visit_L_9` | window | 0 | 3 | `0^inf D> 0 (1)^v1+2 0 R` | `0^inf F> 1 0 1 1 0 1 1 (1)^v1 0 R` |
| `visit_L_10` | open | 0 | 8 | `0^inf F> 1 (011)^v1+2 0^inf` | `0^inf D> 0 1 (111)^v1+2 1 0^inf` |
| `visit_L_11` | window | 0 | 3 | `0^inf E> 1 0 (1)^3*v1+8 0 R` | `0^inf E> 1 1 0 1 1 0 1 1 0 1 1 (1)^3*v1+2 0 R` |
| `visit_L_12` | open | 0 | 3 | `0^inf E> 1 1 0 1 1 0 1 1 0 1 1 (1)^v2+2 R` | `0^inf F> 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 (1)^v2+1 R` |
| `visit_L_13` | open | 0 | 3 | `0^inf F> 1 (011)^v1+2 1 0^inf` | `0^inf C> 0 (110)^v1+2 1 0^inf` |
| `visit_L_14` | open | 0 | 3 | `0^inf C> (011)^v0+2 0 1 0^inf` | `0^inf E> 1 0 1 1 1 1 (111)^v0+1 1 0 1 1 0^inf` |
| `visit_L_15` | open | 0 | 2 | `0^inf C> (011)^v0+2 1 0^inf` | `0^inf F> 1 0 1 1 0 (110)^v0+1 1 0^inf` |
| `visit_L_16` | open | 0 | 2 | `0^inf F> 1 (011)^v1+2 0 1 0^inf` | `0^inf D> 0 1 1 (111)^v1+2 0 1 1 0^inf` |
| `visit_R_17` | window | 0 | 1 | `0^inf 1 B> 0 0^inf` | `0^inf 0 1 0 0 1 0 F> 1 0^inf` |
| `visit_L_18` | open | 0 | 1 | `0^inf C> (1)^v0+2 0^inf` | `0^inf F> 1 0 1 1 0 1 (1)^v0+1 0^inf` |
| `visit_R_19` | window | 0 | 1 | `0^inf 0 1 0 0 1 0 F> 1 0^inf` | `0^inf 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 F> 1 0^inf` |
| `visit_R_20` | open | 0 | 3 | `0^inf (010)^v1+2 0 A> 1 0^inf` | `0^inf 1 (010)^v1+2 0 1 B> 1 0^inf` |
| `visit_L_21` | open | 0 | 1 | `0^inf F> 1 (011)^v1+2 1 0 R` | `0^inf C> 0 (110)^v1+2 1 0 R` |
| `visit_L_22` | open | 0 | 1 | `0^inf C> (011)^v0+2 0 1 0 1 1 0^inf` | `0^inf F> 1 0 1 1 0 1 (101)^v0+1 0 1 1 1 1 1 0^inf` |
| `visit_R_23` | open | 0 | 1 | `0^inf 1 (010)^v1+2 1 0 F> 1 0^inf` | `0^inf 0 (100)^v1+1 0 1 0 0 1 0 0 A> 1 0^inf` |
| `visit_L_24` | open | 0 | 1 | `0^inf F> 1 (011)^v1+2 0 1 0 1 1 1 1 1 0^inf` | `0^inf D> 0 1 1 (111)^v1+1 0 1 1 1 1 1 1 1 1 0 1 1 0^inf` |
| `visit_R_25` | window | 0 | 1 | `0^inf (010)^v1+2 0 0 1 0 0 1 0 0 A> 1 0^inf` | `0^inf (010)^v1+1 0 1 1 0 1 0 0 1 0 0 1 B> 1 0^inf` |
| `visit_R_26` | open | 0 | 2 | `0^inf 1 (010)^v1+2 0 A> 1 0^inf` | `0^inf (010)^v1+2 0 1 B> 1 0^inf` |
| `leg_R_27` | leg | 0 | 1 | `0^inf 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 F> 1 0^inf` | `0^inf E> 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `leg_L_28` | leg | 0 | 3 | `0^inf F> 1 (011)^v1+2 R` | `0^inf (010)^v1+2 0 A> R` |
| `leg_R_29` | leg | 0 | 1 | `0^inf 1 (010)^9 0 1 B> 1 0^inf` | `0^inf E> 1 0 1 1 (111)^9 0 1 1 0^inf` |
| `leg_L_30` | leg | 0 | 1 | `0^inf C> (011)^v0+2 0 1 0 (1)^v2+2 0^inf` | `0^inf 1 0 1 (001)^v0+1 0 0 1 0 1 0 F> (1)^v2+1 0^inf` |
| `leg_R_31` | leg | 0 | 1 | `0^inf (010)^v4+2 0 1 1 0 1 0 0 1 0 0 1 B> 1 0^inf` | `0^inf D> 0 1 1 (111)^v4+2 0 1 1 1 1 1 1 1 1 0 1 1 0^inf` |
| `leg_L_32` | leg | 0 | 7 | `0^inf F> 1 (011)^v1+2 0^inf` | `0^inf (010)^v1+2 F> 1 0^inf` |
| `leg_R_33` | leg | 0 | 7 | `0^inf (010)^v1+2 F> 1 0^inf` | `0^inf D> 0 1 (111)^v1+2 1 0^inf` |
| `leg_L_34` | leg | 0 | 4 | `0^inf C> (011)^v0+2 0^inf` | `0^inf 1 0 1 (001)^v0+1 0 F> 1 0^inf` |
| `leg_R_35` | leg | 0 | 3 | `0^inf 1 (010)^v1+2 F> 1 0^inf` | `0^inf E> 1 0 1 (111)^v1+2 1 0^inf` |
| `leg_L_36` | leg | 0 | 2 | `0^inf C> (011)^v0+2 R` | `0^inf 1 0 1 (001)^v0+1 0 0 A> R` |
| `leg_R_37` | leg | 0 | 2 | `0^inf (010)^v2+2 0 1 B> 1 0^inf` | `0^inf D> 0 1 1 (111)^v2+2 0 1 1 0^inf` |
| `leg_R_38` | leg | 0 | 3 | `0^inf 1 (010)^v2+2 0 1 B> 1 0^inf` | `0^inf E> 1 0 1 1 (111)^v2+2 0 1 1 0^inf` |

# Coverage pass: `1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---`

Written by `tools/ruledraft/coverreport.py` from the run of `tools/ruledraft/cover.py` on 23 December 2026 (item 17 of the 23 December brainstorm). The rules are the theorems of [`lean/VisitRules.lean`](lean/VisitRules.lean); which rule applies to which visit of the run is computed, not proved.

**The batch's window** (the last 20,000 visits of 10^9 steps): its 2 rules covered 19,995 of 19,998 pairs of consecutive visits to the same end; 3 were left. Now 19,998 are covered by one rule each.

**The whole run** (every visit from blank tape to 10^9 steps): 44,504 pairs. 44,486 are instances of one `visit_` rule. 18 more are chains: the leg to the other end, 35,722 visits there that are each an instance of a rule, and the leg back. **None is left uncovered**.

**Rules:** 62 (2 batch, 9 window, 34 open, 17 leg). Lean compiles the file.

- *batch*: found by the batch decode pass (at least three visits, exponents change by constants).
- *window*: the same kind of rule for a visit seen once or twice.
- *open*: the end is what the symbolic run reaches, so new exponents are sums and multiples of old ones (a phase change).
- *iterated*: an open rule whose run goes through an inner loop: one round is proved for all block sizes, `k` rounds by induction on `k`, and the rule uses as many rounds as the shrinking block allows.
- *observed tape*: no variable at all: the run from this one tape, checked by Lean's kernel. It covers its visit and generalises nothing.
- *leg*: from a visit to one end to the next visit to the other end; used in chains.

## The rules

| rule | kind | visits in the batch window | visits in the whole run | from | to |
|---|---|---|---|---|---|
| `visit_L_1` | batch | 9,998 | 19,745 | `0^inf B> 1 (011)^v1+2 (1)^v2+2 0^inf` | `0^inf C> (011)^v1+3 (1)^v2 0^inf` |
| `visit_L_2` | batch | 9,997 | 19,739 | `0^inf C> (011)^v0+2 (1)^v1+2 0^inf` | `0^inf B> 1 (011)^v0+3 (1)^v1 0^inf` |
| `visit_L_3` | open | 1 | 5 | `0^inf C> (011)^v0+2 0^inf` | `0^inf A> 1 0 1 1 1 1 (111)^v0+1 1 0^inf` |
| `visit_L_4` | window | 1 | 5 | `0^inf A> 1 0 (1)^3*v1+8 0^inf` | `0^inf A> 1 1 0 1 1 0 1 1 0 1 1 (1)^3*v1+2 0^inf` |
| `visit_L_5` | open | 1 | 5 | `0^inf A> 1 1 0 1 1 0 1 1 0 1 1 (1)^v2+2 0^inf` | `0^inf B> 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 (1)^v2+1 0^inf` |
| `visit_L_6` | window | 0 | 2,463 | `0^inf B> 1 (011)^v1+2 (1)^v2+2 0 R` | `0^inf C> (011)^v1+3 (1)^v2 0 R` |
| `visit_L_7` | window | 0 | 2,459 | `0^inf C> (011)^v0+2 (1)^v1+2 0 R` | `0^inf B> 1 (011)^v0+3 (1)^v1 0 R` |
| `visit_L_8` | window | 0 | 6 | `0^inf F> 0 (1)^v1+2 0 R` | `0^inf B> 1 0 1 1 0 1 1 (1)^v1 0 R` |
| `visit_L_9` | window | 0 | 5 | `0^inf F> 0 (1)^v1+2 0^inf` | `0^inf B> 1 0 1 1 0 1 1 (1)^v1 0^inf` |
| `visit_L_10` | open | 0 | 1 | `0^inf A> 1 1 0 1 1 0 1 1 0 1 1 1 1 1 1 1 R` | `0^inf B> 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 1 1 1 R` |
| `visit_L_11` | open | 0 | 1 | `0^inf A> 1 1 0 1 1 0 1 1 0 1 1 (1)^11 R` | `0^inf B> 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 (1)^10 R` |
| `visit_L_12` | open | 0 | 1 | `0^inf A> 1 1 (011)^v1+2 (1)^8 0^inf` | `0^inf B> 1 0 1 1 0 (110)^v1+2 1 (1)^7 0^inf` |
| `visit_L_13` | open | 0 | 1 | `0^inf A> 1 1 0 1 1 0 1 1 0 1 1 (1)^v2+2 R` | `0^inf B> 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 (1)^v2+1 R` |
| `visit_L_14` | window | 0 | 3 | `0^inf A> 1 0 (1)^3*v1+8 0 R` | `0^inf A> 1 1 0 1 1 0 1 1 0 1 1 (1)^3*v1+2 0 R` |
| `visit_L_15` | open | 0 | 5 | `0^inf B> 1 (011)^v1+2 0^inf` | `0^inf F> 0 1 (111)^v1+2 1 0^inf` |
| `visit_L_16` | open | 0 | 3 | `0^inf B> 1 (011)^v1+2 1 0 R` | `0^inf C> 0 (110)^v1+2 1 0 R` |
| `visit_L_17` | open | 0 | 1 | `0^inf B> 1 (011)^8 0 1 0 (1)^17 0^inf` | `0^inf F> 0 1 1 (111)^5 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 0^inf` |
| `visit_L_18` | open | 0 | 3 | `0^inf C> (011)^v0+2 1 0^inf` | `0^inf B> 1 0 1 1 0 (110)^v0+1 1 0^inf` |
| `visit_L_19` | open | 0 | 3 | `0^inf B> 1 (011)^v1+2 0 1 0^inf` | `0^inf F> 0 1 1 (111)^v1+2 0 1 1 0^inf` |
| `visit_L_20` | open | 0 | 1 | `0^inf B> 1 (011)^v1+2 0 1 0 1 1 1 1 1 0^inf` | `0^inf F> 0 1 1 (111)^v1+1 0 1 1 1 1 1 1 1 1 0 1 1 0^inf` |
| `visit_L_21` | open | 0 | 1 | `0^inf B> 1 (011011011)^v1+2 0 1 1 0 1 1 0 1 0 (1)^17 0^inf` | `0^inf F> 0 1 1 1 (111111111)^v1+1 1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 0^inf` |
| `visit_L_22` | open | 0 | 2 | `0^inf C> (011)^v0+2 1 0 R` | `0^inf B> 1 0 1 1 0 (110)^v0+1 1 0 R` |
| `visit_L_23` | open | 0 | 1 | `0^inf C> (011)^9 0 1 0 (1)^8 0 1 1 0^inf` | `0^inf B> 1 0 1 1 0 1 (101)^7 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_24` | open | 0 | 1 | `0^inf C> (011)^v0+2 0 1 0 (1)^8 0 1 1 0^inf` | `0^inf B> 1 0 1 1 0 1 (101)^v0 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_R_25` | window | 0 | 1 | `0^inf 1 B> 0 0^inf` | `0^inf 1 0 1 0 B> 1 0^inf` |
| `visit_L_26` | open | 0 | 1 | `0^inf A> 1 1 0^inf` | `0^inf A> 1 0 1 1 1 1 1 0^inf` |
| `visit_R_27` | window | 0 | 1 | `0^inf 1 0 1 0 B> 1 0^inf` | `0^inf 1 0 0 1 0 0 1 0 0 D> 1 0^inf` |
| `visit_L_28` | open | 0 | 1 | `0^inf A> 1 0 1 1 (111)^v1+1 0^inf` | `0^inf A> 1 1 0 1 1 0 1 1 0 1 (111)^v1 0^inf` |
| `visit_R_29` | window | 0 | 1 | `0^inf 1 0 0 1 0 0 1 0 0 D> 1 0^inf` | `0^inf 1 0 1 0 0 1 0 0 1 0 0 1 E> 1 0^inf` |
| `visit_L_30` | open | 0 | 1 | `0^inf A> 1 1 0 1 1 0 1 1 0 1 0^inf` | `0^inf A> 1 0 1 1 1 1 1 1 1 1 1 1 1 0 1 1 0^inf` |
| `visit_R_31` | open | 0 | 1 | `0^inf 1 0 1 0 0 1 0 0 1 0 0 1 E> 1 0^inf` | `0^inf 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 1 0 B> 1 0^inf` |
| `visit_L_32` | open | 0 | 1 | `0^inf B> 1 (011)^6 0 1 0 1 1 0^inf` | `0^inf C> 0 1 (101)^6 0 1 1 1 1 1 0^inf` |
| `visit_R_33` | open | 0 | 1 | `0^inf (010)^v1+2 1 0 B> 1 0^inf` | `0^inf 1 0 (100)^v1+1 0 1 0 0 1 0 0 D> 1 0^inf` |
| `visit_L_34` | open | 0 | 1 | `0^inf C> (011)^6 0 1 0 1 1 1 1 1 0^inf` | `0^inf A> 1 0 1 1 (111)^5 0 1 1 1 1 1 1 1 1 0 1 1 0^inf` |
| `visit_R_35` | open | 0 | 2 | `L (010)^v1+2 0 0 1 0 0 1 0 0 D> 1 0^inf` | `L (010)^v1+1 0 1 1 0 1 0 0 1 0 0 1 E> 1 0^inf` |
| `visit_R_36` | open | 0 | 2 | `0^inf 1 (010010010)^v1+2 1 0 0 1 0 0 1 0 0 1 0 0 1 0 B> 1 0^inf` | `0^inf 0 1 (001001001)^v1 0 0 1 0 0 1 0 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 D> 1 0^inf` |
| `visit_R_37` | open | 0 | 2 | `0^inf (010)^v1+2 (001)^v0+1 0 0 D> 1 0^inf` | `0^inf (010)^v1+1 0 1 1 (010)^v0+1 0 1 E> 1 0^inf` |
| `visit_L_38` | open | 0 | 1 | `0^inf B> 1 (011)^9 0 1 0 (1)^26 0 1 1 0^inf` | `0^inf C> 0 1 (101)^5 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_39` | open | 0 | 1 | `0^inf C> 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 0 (111)^v2+14 1 1 0^inf` | `0^inf A> 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 (111)^v2+2 1 1 0^inf` |
| `visit_R_40` | open | 0 | 3 | `0^inf 1 (010)^v1+2 0 D> 1 0^inf` | `0^inf (010)^v1+2 0 1 E> 1 0^inf` |
| `visit_L_41` | open | 0 | 1 | `0^inf C> (011)^v0+2 0 1 0 1 1 0^inf` | `0^inf B> 1 0 1 1 0 1 (101)^v0+1 0 1 1 1 1 1 0^inf` |
| `visit_R_42` | open | 0 | 1 | `0^inf 1 (010)^v1+2 1 0 B> 1 0^inf` | `0^inf 0 (100)^v1+1 0 1 0 0 1 0 0 D> 1 0^inf` |
| `visit_L_43` | open | 0 | 1 | `0^inf B> 1 (011)^v1+2 1 0^inf` | `0^inf C> 0 (110)^v1+2 1 0^inf` |
| `visit_R_44` | open | 0 | 1 | `0^inf (010)^v1+2 0 D> 1 0^inf` | `0^inf 1 (010)^v1+2 0 1 E> 1 0^inf` |
| `visit_L_45` | open | 0 | 1 | `0^inf C> (011)^v0+2 0 1 0^inf` | `0^inf A> 1 0 1 1 1 1 (111)^v0+1 1 0 1 1 0^inf` |
| `leg_R_46` | leg | 0 | 1 | `0^inf 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 1 0 1 0 0 1 0 0 1 E> 1 0^inf` | `0^inf A> 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 1 1 0 1 1 0^inf` |
| `leg_L_47` | leg | 0 | 1 | `0^inf C> (011)^9 0 1 0 (1)^8 0 1 1 0^inf` | `0^inf 1 0 1 (001)^8 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 B> 1 0^inf` |
| `leg_R_48` | leg | 0 | 1 | `0^inf 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 1 (010)^8 0 1 E> 1 0^inf` | `0^inf F> 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 (111)^8 0 1 1 0^inf` |
| `leg_L_49` | leg | 0 | 1 | `0^inf B> 1 (011)^9 0 1 0 (1)^26 0 1 1 0^inf` | `0^inf (010)^5 0 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 B> 1 0^inf` |
| `leg_R_50` | leg | 0 | 1 | `0^inf (010)^v2+2 (100)^v1+2 1 0 B> 1 0^inf` | `0^inf C> 0 1 (101)^v2+1 0 1 1 1 (111)^v1+2 1 1 0^inf` |
| `leg_L_51` | leg | 0 | 5 | `0^inf C> (011)^v0+2 0^inf` | `0^inf 1 0 1 (001)^v0+1 0 B> 1 0^inf` |
| `leg_R_52` | leg | 0 | 4 | `0^inf 1 (010)^v1+2 B> 1 0^inf` | `0^inf A> 1 0 1 (111)^v1+2 1 0^inf` |
| `leg_L_53` | leg | 0 | 3 | `0^inf C> (011)^v0+2 R` | `0^inf 1 0 1 (001)^v0+1 0 0 D> R` |
| `leg_R_54` | leg | 0 | 3 | `0^inf (010)^v2+2 0 1 E> 1 0^inf` | `0^inf F> 0 1 1 (111)^v2+2 0 1 1 0^inf` |
| `leg_L_55` | leg | 0 | 5 | `0^inf B> 1 (011)^v1+2 0^inf` | `0^inf (010)^v1+2 B> 1 0^inf` |
| `leg_R_56` | leg | 0 | 5 | `0^inf (010)^v1+2 B> 1 0^inf` | `0^inf F> 0 1 (111)^v1+2 1 0^inf` |
| `leg_L_57` | leg | 0 | 1 | `0^inf C> (011)^v0+2 0 1 0 (1)^v2+2 0^inf` | `0^inf 1 0 1 (001)^v0+1 0 0 1 0 1 0 B> (1)^v2+1 0^inf` |
| `leg_R_58` | leg | 0 | 1 | `0^inf (010)^v4+2 0 1 1 0 1 0 0 1 0 0 1 E> 1 0^inf` | `0^inf F> 0 1 1 (111)^v4+2 0 1 1 1 1 1 1 1 1 0 1 1 0^inf` |
| `leg_L_59` | leg | 0 | 2 | `0^inf C> (011)^v0+2 0 1 0 (1)^8 0 1 1 0^inf` | `0^inf 1 0 1 (001)^v0+1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 B> 1 0^inf` |
| `leg_R_60` | leg | 0 | 1 | `0^inf (010)^v5+2 0 1 1 (010)^8 0 1 E> 1 0^inf` | `0^inf F> 0 1 1 (111)^v5+2 0 1 1 (111)^8 0 1 1 0^inf` |
| `leg_L_61` | leg | 0 | 1 | `0^inf B> 1 (011)^v1+2 R` | `0^inf (010)^v1+2 0 D> R` |
| `leg_R_62` | leg | 0 | 1 | `0^inf 1 (010)^v2+2 0 1 E> 1 0^inf` | `0^inf A> 1 0 1 1 (111)^v2+2 0 1 1 0^inf` |

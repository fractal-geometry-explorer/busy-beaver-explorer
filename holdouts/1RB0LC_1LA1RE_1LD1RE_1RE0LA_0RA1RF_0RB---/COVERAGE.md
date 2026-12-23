# Coverage pass: `1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---`

Written by `tools/ruledraft/coverreport.py` from the run of `tools/ruledraft/cover.py` on 23 December 2026 (item 17 of the 23 December brainstorm). The rules are the theorems of [`lean/VisitRules.lean`](lean/VisitRules.lean); which rule applies to which visit of the run is computed, not proved.

**The batch's window** (the last 20,000 visits of 10^9 steps): its 4 rules covered 19,993 of 19,998 pairs of consecutive visits to the same end; 5 were left. Now 19,998 are covered by one rule each.

**The whole run** (every visit from blank tape to 10^9 steps): 42,237 pairs. 42,220 are instances of one `visit_` rule. 17 more are chains: the leg to the other end, 29,742 visits there that are each an instance of a rule, and the leg back. **None is left uncovered**.

**Rules:** 48 (4 batch, 18 window, 17 open, 9 leg). Lean compiles the file.

- *batch*: found by the batch decode pass (at least three visits, exponents change by constants).
- *window*: the same kind of rule for a visit seen once or twice.
- *open*: the end is what the symbolic run reaches, so new exponents are sums and multiples of old ones (a phase change).
- *iterated*: an open rule whose run goes through an inner loop: one round is proved for all block sizes, `k` rounds by induction on `k`, and the rule uses as many rounds as the shrinking block allows.
- *observed tape*: no variable at all: the run from this one tape, checked by Lean's kernel. It covers its visit and generalises nothing.
- *leg*: from a visit to one end to the next visit to the other end; used in chains.

## The rules

| rule | kind | visits in the batch window | visits in the whole run | from | to |
|---|---|---|---|---|---|
| `visit_R_1` | batch | 6,218 | 6,440 | `0^inf (11)^v3 1 1 1 1 1 0 (110110)^v1 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 A> 1 0^inf` | `0^inf (11)^v3 1 1 1 0 (110110)^v1 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 E> 0 0^inf` |
| `visit_R_2` | batch | 3,778 | 12,977 | `0^inf (11)^v3 1 1 1 1 0 (110110)^v1 1 1 0 1 1 0 1 1 0 1 1 0 A> 1 0^inf` | `0^inf (11)^v3 1 1 0 (110110)^v1 1 1 0 1 1 0 1 1 0 1 1 0 1 1 E> 0 0^inf` |
| `visit_R_3` | batch | 6,219 | 6,443 | `0^inf (11)^v2 1 1 1 1 1 0 (110110)^v0 1 1 0 1 1 0 1 1 0 1 1 E> 0 0^inf` | `0^inf (11)^v2 1 1 1 0 (110110)^v0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 A> 1 0^inf` |
| `visit_R_4` | batch | 3,778 | 12,973 | `0^inf (11)^v2 1 1 1 1 0 (110110)^v0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 E> 0 0^inf` | `0^inf (11)^v2 1 1 0 (110110)^v0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 A> 1 0^inf` |
| `visit_R_5` | window | 1 | 3 | `0^inf (11)^v2 1 1 1 1 1 0 (110110)^v0 1 1 0 1 1 E> 0 0^inf` | `0^inf (11)^v2 1 1 1 0 (110110)^v0 1 1 0 1 1 0 1 1 0 A> 1 0^inf` |
| `visit_R_6` | window | 1 | 3 | `0^inf (11)^v3 1 1 1 1 1 0 (110110)^v1 1 1 0 1 1 0 1 1 0 A> 1 0^inf` | `0^inf (11)^v3 1 1 1 0 (110110)^v1 1 1 0 1 1 0 1 1 0 1 1 E> 0 0^inf` |
| `visit_R_7` | open | 1 | 4 | `0^inf (110)^v1+2 A> 1 0^inf` | `0^inf 1 (111)^v1+2 1 F> 0 0^inf` |
| `visit_R_8` | window | 1 | 4 | `0^inf (1)^v1+2 F> 0 0^inf` | `0^inf (1)^v1+2 0 1 1 0 A> 1 0^inf` |
| `visit_R_9` | open | 1 | 4 | `0^inf (111)^v3+2 1 1 0 1 1 0 A> 1 0^inf` | `0^inf (111)^v3+1 1 1 1 0 1 1 0 1 1 E> 0 0^inf` |
| `visit_R_10` | window | 0 | 4 | `0^inf (11)^v2 1 1 1 1 0 (110110)^v0 1 1 0 1 1 E> 0 0^inf` | `0^inf (11)^v2 1 1 0 (110110)^v0 1 1 0 1 1 0 1 1 0 A> 1 0^inf` |
| `visit_R_11` | window | 0 | 519 | `0^inf (11)^v2 1 1 1 1 1 0 (110110)^v0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 E> 0 0^inf` | `0^inf (11)^v2 1 1 1 0 (110110)^v0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 A> 1 0^inf` |
| `visit_R_12` | window | 0 | 791 | `L 0 (11)^v2 1 1 1 1 0 (110110)^v0 1 1 0 1 1 E> 0 0^inf` | `L 0 (11)^v2 1 1 0 (110110)^v0 1 1 0 1 1 0 1 1 0 A> 1 0^inf` |
| `visit_R_13` | window | 0 | 338 | `L 0 (11)^v2 1 1 1 1 0 (110110)^v0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 E> 0 0^inf` | `L 0 (11)^v2 1 1 0 (110110)^v0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 A> 1 0^inf` |
| `visit_R_14` | window | 0 | 4 | `0^inf (11)^v3 1 1 1 1 0 (110110)^v1 1 1 0 1 1 0 1 1 0 A> 1 0^inf` | `0^inf (11)^v3 1 1 0 (110110)^v1 1 1 0 1 1 0 1 1 0 1 1 E> 0 0^inf` |
| `visit_R_15` | window | 0 | 522 | `0^inf (11)^v3 1 1 1 1 1 0 (110110)^v1 1 1 0 1 1 0 1 1 0 1 1 0 A> 1 0^inf` | `0^inf (11)^v3 1 1 1 0 (110110)^v1 1 1 0 1 1 0 1 1 0 1 1 0 1 1 E> 0 0^inf` |
| `visit_R_16` | window | 0 | 790 | `L 0 (11)^v3 1 1 1 1 0 (110110)^v1 1 1 0 1 1 0 1 1 0 A> 1 0^inf` | `L 0 (11)^v3 1 1 0 (110110)^v1 1 1 0 1 1 0 1 1 0 1 1 E> 0 0^inf` |
| `visit_R_17` | window | 0 | 340 | `L 0 (11)^v3 1 1 1 1 0 (110110)^v1 1 1 0 1 1 0 1 1 0 1 1 0 A> 1 0^inf` | `L 0 (11)^v3 1 1 0 (110110)^v1 1 1 0 1 1 0 1 1 0 1 1 0 1 1 E> 0 0^inf` |
| `visit_R_18` | window | 0 | 3 | `L 0 (1)^3*v1+8 0 B> 1 0^inf` | `L 0 (1)^3*v1+4 0 1 1 0 1 1 0 1 B> 1 0^inf` |
| `visit_R_19` | window | 0 | 3 | `0^inf (1)^2*v1+5 0 B> 1 0^inf` | `0^inf (1)^2*v1+1 0 1 1 0 1 1 0 1 B> 1 0^inf` |
| `visit_R_20` | window | 0 | 6 | `0^inf (1)^3*v1+8 0 B> 1 0^inf` | `0^inf (1)^3*v1+4 0 1 1 0 1 1 0 1 B> 1 0^inf` |
| `visit_R_21` | open | 0 | 9 | `0^inf (111)^v3+2 1 0 1 1 0 1 1 0 1 B> 1 0^inf` | `0^inf (111)^v3+1 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 A> 1 0^inf` |
| `visit_R_22` | open | 0 | 2 | `L (111)^v3+2 1 0 1 1 0 1 1 0 1 B> 1 0^inf` | `L (111)^v3+1 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 A> 1 0^inf` |
| `visit_R_23` | open | 0 | 9 | `0^inf (110)^v0+1 1 1 E> 0 0^inf` | `0^inf 1 1 (111)^v0+1 1 1 1 0 B> 1 0^inf` |
| `visit_R_24` | window | 0 | 3 | `L (1)^v1+2 F> 0 0^inf` | `L (1)^v1+2 0 1 1 0 A> 1 0^inf` |
| `visit_R_25` | open | 0 | 3 | `L (111)^v3+2 1 1 0 1 1 0 A> 1 0^inf` | `L (111)^v3+1 1 1 1 0 1 1 0 1 1 E> 0 0^inf` |
| `visit_R_26` | open | 0 | 3 | `0^inf (111)^v2+1 0 (110)^v0+1 1 1 E> 0 0^inf` | `0^inf (111)^v2 1 0 1 1 0 (110)^v0+1 1 1 0 A> 1 0^inf` |
| `visit_R_27` | open | 0 | 3 | `0^inf 1 0 (110)^v1+2 A> 1 0^inf` | `0^inf 1 1 0 1 (111)^v1+2 1 F> 0 0^inf` |
| `visit_R_28` | open | 0 | 2 | `0^inf (111)^v3+1 0 (110)^v1+2 A> 1 0^inf` | `0^inf (111)^v3 1 0 1 (101)^v1+2 1 E> 0 0^inf` |
| `visit_R_29` | open | 0 | 2 | `0^inf 1 0 (110)^v0+1 1 1 E> 0 0^inf` | `0^inf 1 1 0 1 1 (111)^v0+1 1 1 1 0 B> 1 0^inf` |
| `visit_R_30` | window | 0 | 1 | `0^inf 1 B> 0 0^inf` | `0^inf 1 1 1 1 1 0 1 0 A> 1 0^inf` |
| `visit_L_31` | open | 0 | 1 | `0^inf A> 1 1 0^inf` | `0^inf A> 1 0 1 0 1 0 1 0^inf` |
| `visit_L_32` | window | 0 | 1 | `0^inf A> 1 0 1 0 1 0 1 0^inf` | `0^inf C> 1 0 0 1 0 0 1 0 0 0^inf` |
| `visit_R_33` | open | 0 | 1 | `0^inf (111)^v1+1 1 1 0 1 0 A> 1 0^inf` | `0^inf (111)^v1 1 0 1 1 0 1 1 0 A> 0 0^inf` |
| `visit_L_34` | window | 0 | 1 | `0^inf C> 1 0 0 1 0 0 1 0 0 0^inf` | `0^inf D> 1 1 0 0 1 0 0 1 0 1 0^inf` |
| `visit_R_35` | open | 0 | 1 | `0^inf 1 0 (110)^v1+2 A> 0 0^inf` | `0^inf 1 1 0 1 (111)^v1+2 1 0 B> 1 0^inf` |
| `visit_L_36` | open | 0 | 1 | `0^inf D> 1 1 0 0 1 0 0 1 0 1 0^inf` | `0^inf A> 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0^inf` |
| `visit_R_37` | open | 0 | 1 | `L 1 1 1 1 0 1 1 0 1 1 0 1 B> 1 0^inf` | `L 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 A> 1 0^inf` |
| `visit_L_38` | open | 0 | 3 | `0^inf C> (100)^v0+2 1 0 1 0^inf` | `0^inf D> 1 1 0 0 (100)^v0+1 1 0 0^inf` |
| `visit_L_39` | open | 0 | 2 | `0^inf C> (100)^v0+2 1 0 0^inf` | `0^inf D> 1 1 0 0 (100)^v0+1 1 0 1 0^inf` |
| `leg_L_40` | leg | 0 | 1 | `0^inf A> 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 F> 0 0^inf` |
| `leg_R_41` | leg | 0 | 9 | `0^inf (110)^v0+1 1 1 E> 0 0^inf` | `0^inf A> 1 0 1 (001)^v0+1 0 1 0^inf` |
| `leg_L_42` | leg | 0 | 9 | `0^inf A> 1 (010)^v1+2 R` | `0^inf 1 (111)^v1+2 1 0 B> R` |
| `leg_R_43` | leg | 0 | 3 | `0^inf (111)^v2+1 0 (110)^v0+1 1 1 E> 0 0^inf` | `0^inf (111)^v2 C> 1 0 0 1 0 0 1 (001)^v0+1 0 1 0^inf` |
| `leg_L_44` | leg | 0 | 3 | `0^inf D> 1 1 (001)^v1+2 R` | `0^inf 1 1 0 1 (111)^v1+2 1 F> R` |
| `leg_R_45` | leg | 0 | 3 | `0^inf (110)^v1+2 A> 1 0^inf` | `0^inf A> 1 (010)^v1+2 0^inf` |
| `leg_L_46` | leg | 0 | 2 | `0^inf A> 1 (010)^v1+2 0^inf` | `0^inf 1 (111)^v1+2 1 F> 0 0^inf` |
| `leg_R_47` | leg | 0 | 2 | `0^inf (111)^v3+1 0 (110)^v1+2 A> 1 0^inf` | `0^inf (111)^v3 C> 1 0 0 1 0 (010)^v1+2 0^inf` |
| `leg_L_48` | leg | 0 | 2 | `0^inf D> 1 1 (001)^v1+2 0 1 0^inf` | `0^inf 1 1 0 1 (111)^v1+2 1 0 B> 1 0^inf` |

# Coverage pass: `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---`

Written by `tools/ruledraft/coverreport.py` from the run of `tools/ruledraft/cover.py` on 23 December 2026 (item 17 of the 23 December brainstorm). The rules are the theorems of [`lean/VisitRules.lean`](lean/VisitRules.lean); which rule applies to which visit of the run is computed, not proved.

**The batch's window** (the last 20,000 visits of 5 * 10^9 steps): its 3 rules covered 18,104 of 19,998 pairs of consecutive visits to the same end; 1,894 were left. Now 19,998 are covered by one rule each.

**The whole run** (every visit from blank tape to 5 * 10^9 steps): 25,588 pairs. 25,576 are instances of one `visit_` rule. 12 more are chains: the leg to the other end, 7,666 visits there that are each an instance of a rule, and the leg back. **None is left uncovered**.

**Rules:** 32 (3 batch, 9 window, 12 open, 1 observed tape, 7 leg). Lean compiles the file.

- *batch*: found by the batch decode pass (at least three visits, exponents change by constants).
- *window*: the same kind of rule for a visit seen once or twice.
- *open*: the end is what the symbolic run reaches, so new exponents are sums and multiples of old ones (a phase change).
- *iterated*: an open rule whose run goes through an inner loop: one round is proved for all block sizes, `k` rounds by induction on `k`, and the rule uses as many rounds as the shrinking block allows.
- *observed tape*: no variable at all: the run from this one tape, checked by Lean's kernel. It covers its visit and generalises nothing.
- *leg*: from a visit to one end to the next visit to the other end; used in chains.

## The rules

| rule | kind | visits in the batch window | visits in the whole run | from | to |
|---|---|---|---|---|---|
| `visit_L_1` | batch | 9,600 | 9,600 | `0^inf A> (10)^v0+2 1 (10)^v2+2 0 (101)^v4+2 0 (10)^v6+2 1 (10)^v8+2 0 (101)^v10+2 0^inf` | `0^inf A> (10)^v0+5 1 (10)^v2 0 (101)^v4+3 0 (10)^v6+2 1 (10)^v8+2 0 (101)^v10+2 0^inf` |
| `visit_L_2` | batch | 6,398 | 7,253 | `0^inf A> (10)^v0+2 1 (10)^v2+2 0 (101)^v4+2 0 (10)^v6+2 1 (10)^v8+2 0 1 0 1 0^inf` | `0^inf A> (10)^v0+5 1 (10)^v2 0 (101)^v4+3 0 (10)^v6+2 1 (10)^v8+2 0 1 0 1 0^inf` |
| `visit_L_3` | batch | 2,106 | 6,762 | `0^inf A> (10)^v0+2 1 (10)^v2+2 0 (101)^v4+2 0 (10)^v6+2 1 0^inf` | `0^inf A> (10)^v0+5 1 (10)^v2 0 (101)^v4+3 0 (10)^v6+2 1 0^inf` |
| `visit_L_4` | window | 1,883 | 1,883 | `0^inf A> (10)^v0+2 1 (10)^v2+2 0 (101)^v4+2 0 (10)^v6+2 1 1 (101)^v8+2 0^inf` | `0^inf A> (10)^v0+5 1 (10)^v2 0 (101)^v4+3 0 (10)^v6+2 1 1 (101)^v8+2 0^inf` |
| `visit_L_5` | open | 2 | 11 | `0^inf A> (10)^v0+2 1 1 0 0 R` | `0^inf E> 1 1 0 1 1 0 (10)^v0+1 1 1 1 0 1 R` |
| `visit_L_6` | window | 3 | 3 | `0^inf A> (10)^v0+2 1 (10)^v2+2 1 1 (10)^v4+2 1 (10)^v6+2 0 (101)^v8+2 0^inf` | `0^inf A> (10)^v0+5 1 (10)^v2+1 1 1 (10)^v4+3 1 (10)^v6 0 (101)^v8+3 0^inf` |
| `visit_L_7` | open | 1 | 4 | `0^inf E> 1 (101101)^v1+1 0 (10)^v3+2 1 1 (101101)^v5+2 1 0 1 0 (10)^v7+2 1 0^inf` | `0^inf A> 1 0 1 0 1 0 1 0 1 (010101)^v1 1 0 (10)^v3+2 0 1 0 1 (010101)^v5+2 1 0 (10)^v7+2 0 1 0 1 0^inf` |
| `visit_L_8` | window | 1 | 10 | `0^inf A> (10)^v0+2 1 (10)^v2+2 0 (10)^v4+2 1 R` | `0^inf A> (10)^v0+5 1 (10)^v2 0 1 0 1 1 0 1 0 (10)^v4 1 R` |
| `visit_L_9` | open | 1 | 1 | `0^inf A> (10)^v0+2 1 (101101)^v2+2 1 0 1 0 (10)^v4+2 1 (10)^v6+2 0 1 0 1 0^inf` | `0^inf E> 1 1 0 1 1 0 (10)^v0+1 0 1 0 1 (010101)^v2+2 0 1 (01)^v4+2 0 1 (10)^v6 0 1 0 1 1 0 1 0^inf` |
| `visit_L_10` | open | 1 | 1 | `0^inf E> 1 (101101)^v1+1 0 (10)^v3+2 0 R` | `0^inf A> 1 0 1 0 1 0 1 0 1 (010101)^v1 1 0 (10)^v3+1 0 1 0 1 R` |
| `visit_L_11` | open | 1 | 1 | `0^inf E> 1 (101101)^v1+1 0 (10)^v3+2 1 1 (101101)^v5+2 1 0 1 0 (10)^v7+2 1 (10)^v9+2 0 R` | `0^inf A> 1 0 1 0 1 0 1 0 1 (010101)^v1 1 0 (10)^v3+2 1 1 1 0 1 0 1 (010101)^v5+2 (01)^v7+2 0 1 (10)^v9 0 1 0 1 R` |
| `visit_L_12` | open | 1 | 1 | `0^inf A> (10)^v0+2 1 (10)^v2+2 1 1 (10)^v4+2 1 1 0 0 R` | `0^inf A> 1 0 1 0 1 0 1 (01)^v0+1 0 1 (10)^v2+1 0 1 0 1 (10)^v4+1 1 1 1 0 1 R` |
| `visit_L_13` | window | 0 | 24 | `0^inf A> (10)^v0+2 1 (10)^v2+2 0 (101)^v4+2 0^inf` | `0^inf A> (10)^v0+5 1 (10)^v2 0 (101)^v4+3 0^inf` |
| `visit_L_14` | open | 0 | 6 | `0^inf E> 1 (101101)^v1+1 0 (10)^v3+2 1 1 (101101)^v5+2 1 0 1 0^inf` | `0^inf A> 1 0 1 0 1 0 1 0 1 (010101)^v1 1 0 (10)^v3+2 0 1 0 1 0 1 (010101)^v5+2 0 1 0^inf` |
| `visit_L_15` | open | 0 | 3 | `0^inf A> (10)^v0+2 1 (101101)^v2+2 0 (10)^v4+2 1 (10)^v6+2 0 1 0 1 0^inf` | `0^inf A> 1 0 1 0 1 0 1 (01)^v0+1 0 1 (010101)^v2+2 (01)^v4+2 0 1 (10)^v6 0 1 0 1 1 0 1 0^inf` |
| `visit_L_16` | open | 0 | 2 | `0^inf A> (10)^v0+2 1 (101101)^v2+2 1 0 1 0 (10)^v4+2 1 0^inf` | `0^inf A> 1 0 1 0 1 0 1 (01)^v0+1 0 1 (010101)^v2+2 1 0 (10)^v4+2 0 1 0 1 0^inf` |
| `visit_L_17` | window | 0 | 2 | `0^inf A> (10)^v0+2 1 (10)^v2+2 0 1 0 1 0^inf` | `0^inf A> (10)^v0+5 1 (10)^v2 0 1 0 1 1 0 1 0^inf` |
| `visit_R_18` | window | 0 | 1 | `0^inf 1 B> 0 0^inf` | `0^inf 1 0 0 1 0 1 0 1 0 B> 1 0^inf` |
| `visit_L_19` | window | 0 | 1 | `0^inf C> 1 1 0^inf` | `0^inf A> 1 0 1 0 1 0^inf` |
| `visit_L_20` | open | 0 | 2 | `0^inf A> (10)^v0+2 1 0^inf` | `0^inf E> 1 1 0 1 1 0 (10)^v0+1 0 1 0 1 0^inf` |
| `visit_R_21` | observed tape | 0 | 1 | `0^inf 1 0 0 1 0 1 0 1 0 B> 1 0^inf` | `0^inf 1 0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 0 1 0 B> 1 0^inf` |
| `visit_L_22` | open | 0 | 1 | `0^inf E> 1 (101101)^v1+1 0 0 1 0 1 0^inf` | `0^inf A> 1 0 1 0 1 0 1 0 1 0 1 0 1 (010101)^v1 1 0 1 0^inf` |
| `visit_L_23` | window | 0 | 1 | `0^inf A> (10)^v0+2 1 1 0 1 0^inf` | `0^inf A> (10)^v0+7 1 0^inf` |
| `visit_R_24` | window | 0 | 1 | `0^inf 1 0 0 (10)^v1+2 0 1 0 B> 1 0^inf` | `0^inf 1 0 0 (10)^v1+7 B> 1 0^inf` |
| `visit_L_25` | open | 0 | 1 | `0^inf E> 1 (101101)^v1+1 0 (10)^v3+2 0 1 0 1 0^inf` | `0^inf A> 1 0 1 0 1 0 1 0 1 (010101)^v1 1 0 (10)^v3+1 0 1 0 1 1 0 1 0^inf` |
| `leg_R_26` | leg | 0 | 1 | `0^inf 1 0 0 (10)^v1+2 B> 1 0^inf` | `0^inf E> 1 1 0 1 (10)^v1+1 0 1 0 1 0^inf` |
| `leg_L_27` | leg | 0 | 6 | `0^inf E> 1 (101)^v1+2 0 (10)^v3+2 1 1 (101)^v5+2 0^inf` | `0^inf 1 0 0 1 (010)^v1+1 0 1 (01)^v3+2 0 1 0 0 (010)^v5+2 B> 1 0^inf` |
| `leg_R_28` | leg | 0 | 6 | `0^inf 1 0 0 (10)^v3+2 0 (10)^v1+2 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 B> 1 0^inf` | `0^inf A> 1 0 1 0 1 (01)^v3+2 (10)^v1+1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^inf` |
| `leg_L_29` | leg | 0 | 4 | `0^inf E> 1 (101)^v1+2 0 (10)^v3+2 1 1 (101)^v5+2 0 (10)^v7+2 R` | `0^inf 1 0 0 1 (010)^v1+1 0 1 (01)^v3+2 0 1 0 0 (010)^v5+1 0 1 0 1 (01)^v7+2 0 B> R` |
| `leg_R_30` | leg | 0 | 3 | `0^inf 1 0 0 (10)^v6+2 0 (10)^v4+2 (001001)^v3+2 0 0 (10)^v1+2 B> 1 0^inf` | `0^inf A> 1 0 1 0 1 (01)^v6+2 (10)^v4+1 0 1 0 1 (010101)^v3+2 (10)^v1+1 0 1 0 1 0^inf` |
| `leg_L_31` | leg | 0 | 2 | `0^inf A> (10)^v0+2 1 (101)^v2+2 0 (10)^v4+2 R` | `0^inf 1 0 0 1 (01)^v0+1 (010)^v2+2 0 1 (01)^v4+2 0 1 0 B> R` |
| `leg_R_32` | leg | 0 | 2 | `0^inf 1 0 0 (10)^v4+2 (010010)^v3+2 0 (10)^v1+2 B> 1 0^inf` | `0^inf A> 1 0 1 0 1 (01)^v4+2 (010101)^v3+2 (10)^v1+1 0 1 0 1 0^inf` |

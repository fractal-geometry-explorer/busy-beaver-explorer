# Coverage pass: `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---`

Written by `tools/ruledraft/coverreport.py` from the run of `tools/ruledraft/cover.py` on 23 December 2026 (item 17 of the 23 December brainstorm). The rules are the theorems of [`lean/VisitRules.lean`](lean/VisitRules.lean); which rule applies to which visit of the run is computed, not proved.

**The batch's window** (the last 10,250 visits of 10^9 steps): its 5 rules covered 10,200 of 10,248 pairs of consecutive visits to the same end; 48 were left. Now 10,236 are covered by one rule each, 12 by a chain of rules, and 0 are not covered.

**The whole run** (every visit from blank tape to 10^9 steps): 10,248 pairs. 10,236 are instances of one `visit_` rule. 12 more are chains: the leg to the other end, 7,666 visits there that are each an instance of a rule, and the leg back. **None is left uncovered**.

**Rules:** 26 (5 batch, 5 window, 9 open, 7 leg). Lean compiles the file.

- *batch*: found by the batch decode pass (at least three visits, exponents change by constants).
- *window*: the same kind of rule for a visit seen once or twice.
- *open*: the end is what the symbolic run reaches, so new exponents are sums and multiples of old ones (a phase change).
- *iterated*: an open rule whose run goes through an inner loop: one round is proved for all block sizes, `k` rounds by induction on `k`, and the rule uses as many rounds as the shrinking block allows.
- *observed tape*: no variable at all: the run from this one tape, checked by Lean's kernel. It covers its visit and generalises nothing.
- *leg*: from a visit to one end to the next visit to the other end; used in chains.

## The rules

| rule | kind | visits in the batch window | visits in the whole run | from | to |
|---|---|---|---|---|---|
| `visit_L_1` | batch | 6,762 | 6,762 | `0^inf A> (10)^v0+2 1 (10)^v2+2 0 (101)^v4+2 0 (10)^v6+2 1 0^inf` | `0^inf A> (10)^v0+5 1 (10)^v2 0 (101)^v4+3 0 (10)^v6+2 1 0^inf` |
| `visit_L_2` | batch | 3,404 | 3,404 | `0^inf A> (10)^v0+2 1 (10)^v2+2 0 (101)^v4+2 0 (10)^v6+2 1 (10)^v8+2 0 1 0 1 0^inf` | `0^inf A> (10)^v0+5 1 (10)^v2 0 (101)^v4+3 0 (10)^v6+2 1 (10)^v8+2 0 1 0 1 0^inf` |
| `visit_L_3` | batch | 24 | 24 | `0^inf A> (10)^v0+2 1 (10)^v2+2 0 (101)^v4+2 0^inf` | `0^inf A> (10)^v0+5 1 (10)^v2 0 (101)^v4+3 0^inf` |
| `visit_L_4` | batch | 6 | 6 | `0^inf A> (10)^v0+2 1 (10)^v2+2 0 (10)^v4+2 1 0^inf` | `0^inf A> (10)^v0+5 1 (10)^v2 0 1 0 1 1 0 1 0 (10)^v4 1 0^inf` |
| `visit_L_5` | batch | 4 | 4 | `0^inf A> (10)^v0+2 1 (10)^v2+2 0 (10)^v4+2 1 R` | `0^inf A> (10)^v0+5 1 (10)^v2 0 1 0 1 1 0 1 0 (10)^v4 1 R` |
| `visit_L_6` | open | 10 | 10 | `0^inf A> (10)^v0+2 1 1 0 0 R` | `0^inf E> 1 1 0 1 1 0 (10)^v0+1 1 1 1 0 1 R` |
| `visit_L_7` | open | 6 | 6 | `0^inf E> 1 (101101)^v1+1 0 (10)^v3+2 1 1 (101101)^v5+2 1 0 1 0^inf` | `0^inf A> 1 0 1 0 1 0 1 0 1 (010101)^v1 1 0 (10)^v3+2 0 1 0 1 0 1 (010101)^v5+2 0 1 0^inf` |
| `visit_L_8` | open | 4 | 4 | `0^inf E> 1 (101101)^v1+1 0 (10)^v3+2 1 1 (101101)^v5+2 1 0 1 0 (10)^v7+2 1 0^inf` | `0^inf A> 1 0 1 0 1 0 1 0 1 (010101)^v1 1 0 (10)^v3+2 0 1 0 1 (010101)^v5+2 1 0 (10)^v7+2 0 1 0 1 0^inf` |
| `visit_L_9` | open | 3 | 3 | `0^inf A> (10)^v0+2 1 (101101)^v2+2 0 (10)^v4+2 1 (10)^v6+2 0 1 0 1 0^inf` | `0^inf A> 1 0 1 0 1 0 1 (01)^v0+1 0 1 (010101)^v2+2 (01)^v4+2 0 1 (10)^v6 0 1 0 1 1 0 1 0^inf` |
| `visit_L_10` | open | 2 | 2 | `0^inf A> (10)^v0+2 1 (101101)^v2+2 1 0 1 0 (10)^v4+2 1 0^inf` | `0^inf A> 1 0 1 0 1 0 1 (01)^v0+1 0 1 (010101)^v2+2 1 0 (10)^v4+2 0 1 0 1 0^inf` |
| `visit_L_11` | window | 2 | 2 | `0^inf A> (10)^v0+2 1 (10)^v2+2 0 1 0 1 0^inf` | `0^inf A> (10)^v0+5 1 (10)^v2 0 1 0 1 1 0 1 0^inf` |
| `visit_R_12` | window | 1 | 1 | `0^inf 1 B> 0 0^inf` | `0^inf 1 0 0 1 0 1 0 1 0 B> 1 0^inf` |
| `visit_L_13` | window | 1 | 1 | `0^inf C> 1 1 0^inf` | `0^inf A> 1 0 1 0 1 0^inf` |
| `visit_L_14` | open | 2 | 2 | `0^inf A> (10)^v0+2 1 0^inf` | `0^inf E> 1 1 0 1 1 0 (10)^v0+1 0 1 0 1 0^inf` |
| `visit_R_15` | open | 1 | 1 | `0^inf 1 0 0 1 0 1 0 1 0 B> 1 0^inf` | `0^inf 1 0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 0 1 0 B> 1 0^inf` |
| `visit_L_16` | open | 1 | 1 | `0^inf E> 1 (101101)^v1+1 0 0 1 0 1 0^inf` | `0^inf A> 1 0 1 0 1 0 1 0 1 0 1 0 1 (010101)^v1 1 0 1 0^inf` |
| `visit_L_17` | window | 1 | 1 | `0^inf A> (10)^v0+2 1 1 0 1 0^inf` | `0^inf A> (10)^v0+7 1 0^inf` |
| `visit_R_18` | window | 1 | 1 | `0^inf 1 0 0 (10)^v1+2 0 1 0 B> 1 0^inf` | `0^inf 1 0 0 (10)^v1+7 B> 1 0^inf` |
| `visit_L_19` | open | 1 | 1 | `0^inf E> 1 (101101)^v1+1 0 (10)^v3+2 0 1 0 1 0^inf` | `0^inf A> 1 0 1 0 1 0 1 0 1 (010101)^v1 1 0 (10)^v3+1 0 1 0 1 1 0 1 0^inf` |
| `leg_R_20` | leg | 1 | 1 | `0^inf 1 0 0 (10)^v1+2 B> 1 0^inf` | `0^inf E> 1 1 0 1 (10)^v1+1 0 1 0 1 0^inf` |
| `leg_L_21` | leg | 6 | 6 | `0^inf E> 1 (101)^v1+2 0 (10)^v3+2 1 1 (101)^v5+2 0^inf` | `0^inf 1 0 0 1 (010)^v1+1 0 1 (01)^v3+2 0 1 0 0 (010)^v5+2 B> 1 0^inf` |
| `leg_R_22` | leg | 6 | 6 | `0^inf 1 0 0 (10)^v3+2 0 (10)^v1+2 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 B> 1 0^inf` | `0^inf A> 1 0 1 0 1 (01)^v3+2 (10)^v1+1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^inf` |
| `leg_L_23` | leg | 4 | 4 | `0^inf E> 1 (101)^v1+2 0 (10)^v3+2 1 1 (101)^v5+2 0 (10)^v7+2 R` | `0^inf 1 0 0 1 (010)^v1+1 0 1 (01)^v3+2 0 1 0 0 (010)^v5+1 0 1 0 1 (01)^v7+2 0 B> R` |
| `leg_R_24` | leg | 3 | 3 | `0^inf 1 0 0 (10)^v6+2 0 (10)^v4+2 (001001)^v3+2 0 0 (10)^v1+2 B> 1 0^inf` | `0^inf A> 1 0 1 0 1 (01)^v6+2 (10)^v4+1 0 1 0 1 (010101)^v3+2 (10)^v1+1 0 1 0 1 0^inf` |
| `leg_L_25` | leg | 2 | 2 | `0^inf A> (10)^v0+2 1 (101)^v2+2 0 (10)^v4+2 R` | `0^inf 1 0 0 1 (01)^v0+1 (010)^v2+2 0 1 (01)^v4+2 0 1 0 B> R` |
| `leg_R_26` | leg | 2 | 2 | `0^inf 1 0 0 (10)^v4+2 (010010)^v3+2 0 (10)^v1+2 B> 1 0^inf` | `0^inf A> 1 0 1 0 1 (01)^v4+2 (010101)^v3+2 (10)^v1+1 0 1 0 1 0^inf` |

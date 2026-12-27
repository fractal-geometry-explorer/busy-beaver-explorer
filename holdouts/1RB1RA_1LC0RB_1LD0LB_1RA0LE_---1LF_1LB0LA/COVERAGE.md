# Coverage pass: `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA`

Written by `tools/ruledraft/coverreport.py` from the run of `tools/ruledraft/cover.py` on 23 December 2026 (item 17 of the 23 December brainstorm). The rules are the theorems of [`lean/VisitRules.lean`](lean/VisitRules.lean); which rule applies to which visit of the run is computed, not proved.

**The batch's window** (the last 19,996 visits of 10^9 steps): its 3 rules covered 19,297 of 19,994 pairs of consecutive visits to the same end; 697 were left. Now 19,994 are covered by one rule each.

**The whole run** (every visit from blank tape to 10^9 steps): 19,994 pairs. 19,994 are instances of one `visit_` rule. 0 more are chains: the leg to the other end, 0 visits there that are each an instance of a rule, and the leg back. **None is left uncovered**.

**Rules:** 34 (3 batch, 4 window, 25 open, 2 leg). Lean compiles the file.

- *batch*: found by the batch decode pass (at least three visits, exponents change by constants).
- *window*: the same kind of rule for a visit seen once or twice.
- *open*: the end is what the symbolic run reaches, so new exponents are sums and multiples of old ones (a phase change).
- *iterated*: an open rule whose run goes through an inner loop: one round is proved for all block sizes, `k` rounds by induction on `k`, and the rule uses as many rounds as the shrinking block allows.
- *observed tape*: no variable at all: the run from this one tape, checked by Lean's kernel. It covers its visit and generalises nothing.
- *leg*: from a visit to one end to the next visit to the other end; used in chains.

## The rules

| rule | kind | visits in the batch window | visits in the whole run | from | to |
|---|---|---|---|---|---|
| `visit_R_1` | batch | 9,454 | 9,454 | `0^inf (11)^v10 1 1 1 1 (00)^v9 0 0 0 0 (11)^v8 1 1 1 1 (00)^v7 0 0 0 0 (11) …  (00)^v3 0 0 0 0 (11)^v2 1 1 1 1 (00)^v1 0 0 0 0 0 (11)^v0 1 1 1 A> 1 0^inf` | `0^inf (11)^v10 1 1 1 1 (00)^v9 0 0 0 0 (11)^v8 1 1 1 1 (00)^v7 0 0 0 0 (11) … )^v3 0 0 0 0 (11)^v2 1 1 1 1 (00)^v1 0 (11)^v0 1 1 1 1 1 1 1 1 1 A> 1 0^inf` |
| `visit_R_2` | batch | 6,070 | 6,070 | `0^inf (11)^v8 1 1 1 1 (00)^v7 0 0 0 0 (11)^v6 1 1 1 1 (00)^v5 0 0 0 0 (11)^ …  (00)^v3 0 0 0 0 (11)^v2 1 1 1 1 (00)^v1 0 0 0 0 0 (11)^v0 1 1 1 A> 1 0^inf` | `0^inf (11)^v8 1 1 1 1 (00)^v7 0 0 0 0 (11)^v6 1 1 1 1 (00)^v5 0 0 0 0 (11)^ … )^v3 0 0 0 0 (11)^v2 1 1 1 1 (00)^v1 0 (11)^v0 1 1 1 1 1 1 1 1 1 A> 1 0^inf` |
| `visit_R_3` | batch | 3,773 | 3,773 | `0^inf (11)^v12 1 1 1 1 (00)^v11 0 0 0 0 (11)^v10 1 1 1 1 (00)^v9 0 0 0 0 (1 …  (00)^v3 0 0 0 0 (11)^v2 1 1 1 1 (00)^v1 0 0 0 0 0 (11)^v0 1 1 1 A> 1 0^inf` | `0^inf (11)^v12 1 1 1 1 (00)^v11 0 0 0 0 (11)^v10 1 1 1 1 (00)^v9 0 0 0 0 (1 … )^v3 0 0 0 0 (11)^v2 1 1 1 1 (00)^v1 0 (11)^v0 1 1 1 1 1 1 1 1 1 A> 1 0^inf` |
| `visit_R_4` | window | 17 | 17 | `0^inf (11)^v2 1 1 1 1 (00)^v1 0 0 0 0 0 (11)^v0 1 1 1 A> 1 0^inf` | `0^inf (11)^v2 1 1 1 1 (00)^v1 0 (11)^v0 1 1 1 1 1 1 1 1 1 A> 1 0^inf` |
| `visit_R_5` | window | 164 | 164 | `0^inf (11)^v4 1 1 1 1 (00)^v3 0 0 0 0 (11)^v2 1 1 1 1 (00)^v1 0 0 0 0 0 (11)^v0 1 1 1 A> 1 0^inf` | `0^inf (11)^v4 1 1 1 1 (00)^v3 0 0 0 0 (11)^v2 1 1 1 1 (00)^v1 0 (11)^v0 1 1 1 1 1 1 1 1 1 A> 1 0^inf` |
| `visit_R_6` | window | 406 | 406 | `0^inf (11)^v6 1 1 1 1 (00)^v5 0 0 0 0 (11)^v4 1 1 1 1 (00)^v3 0 0 0 0 (11)^v2 1 1 1 1 (00)^v1 0 0 0 0 0 (11)^v0 1 1 1 A> 1 0^inf` | `0^inf (11)^v6 1 1 1 1 (00)^v5 0 0 0 0 (11)^v4 1 1 1 1 (00)^v3 0 0 0 0 (11)^v2 1 1 1 1 (00)^v1 0 (11)^v0 1 1 1 1 1 1 1 1 1 A> 1 0^inf` |
| `visit_R_7` | open | 1 | 1 | `L (000)^v1+2 0 B> 1 0^inf` | `L (000)^v1 0 0 1 1 1 1 1 1 0 0 B> 1 0^inf` |
| `visit_R_8` | open | 20 | 20 | `L (1)^6 0 0 B> 1 0^inf` | `L (1)^5 0 1 1 1 1 1 A> 1 0^inf` |
| `visit_R_9` | open | 20 | 20 | `L (000)^v1+1 0 (11)^v0+1 1 A> 1 0^inf` | `L (000)^v1 1 1 1 1 1 1 (11)^v0 1 1 1 A> 1 0^inf` |
| `visit_R_10` | open | 19 | 19 | `L (000)^v1+2 B> 1 0^inf` | `L (000)^v1 0 1 1 1 1 1 1 0 0 B> 1 0^inf` |
| `visit_R_11` | open | 19 | 19 | `L (000)^v3+2 0 (11)^v2+2 1 0 (11)^v0+1 1 A> 1 0^inf` | `L (000)^v3+1 1 1 1 1 1 1 (00)^v2+1 0 0 1 1 (11)^v0 1 1 1 A> 1 0^inf` |
| `visit_R_12` | open | 4 | 4 | `L (000)^v3+2 0 0 (11)^v2+2 0 (11)^v0+1 1 A> 1 0^inf` | `L (000)^v3+1 0 1 1 1 1 1 1 (11)^v2 1 1 1 1 1 1 (00)^v0 0 0 B> 1 0^inf` |
| `visit_R_13` | open | 1 | 1 | `L (000)^v3+2 (11)^v2+2 0 (11)^v0+1 1 A> 1 0^inf` | `L (000)^v3 0 0 1 1 1 1 1 1 (11)^v2 1 1 1 1 1 1 (00)^v0 0 0 B> 1 0^inf` |
| `visit_R_14` | open | 4 | 4 | `0^inf (11)^v2+2 0 (11)^v0+1 1 A> 1 0^inf` | `0^inf 1 1 1 1 1 1 (11)^v2 1 1 1 1 1 1 (00)^v0 0 0 B> 1 0^inf` |
| `visit_R_15` | open | 3 | 3 | `L (000)^v3+2 0 (11)^v2+2 0 0 0 (11)^v0+1 1 A> 1 0^inf` | `L (000)^v3+1 1 1 1 1 1 1 (00)^v2+1 1 1 1 1 1 1 (00)^v0 0 0 B> 1 0^inf` |
| `visit_R_16` | open | 1 | 1 | `L (0)^8 (11)^v2+2 0 0 0 (11)^v0+1 1 A> 1 0^inf` | `L (0)^4 1 1 1 1 1 1 (00)^v2+1 1 1 1 1 1 1 (00)^v0 0 0 B> 1 0^inf` |
| `visit_L_17` | open | 1 | 1 | `0^inf F> 1 1 0 (1)^6 0 (1)^11 0^inf` | `0^inf F> 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_R_18` | open | 2 | 2 | `L (000)^v3+2 (1)^6 0 0 0 (11)^v0+1 1 A> 1 0^inf` | `L (000)^v3 0 0 1 1 1 1 1 1 0 0 0 0 1 1 1 1 1 1 (00)^v0 0 0 B> 1 0^inf` |
| `visit_R_19` | open | 2 | 2 | `L (000)^v3+1 0 (11)^v2+2 0 (11)^v0+1 1 A> 1 0^inf` | `L (000)^v3 1 1 1 1 1 1 (11)^v2 1 1 1 1 1 1 (00)^v0 0 0 B> 1 0^inf` |
| `visit_R_20` | window | 1 | 1 | `0^inf 1 B> 0 0^inf` | `0^inf 1 1 1 1 B> 1 0^inf` |
| `visit_L_21` | open | 1 | 1 | `0^inf C> 1 1 0^inf` | `0^inf A> 1 0 1 0 1 1 0^inf` |
| `visit_R_22` | open | 1 | 1 | `0^inf (11)^v0+2 B> 1 0^inf` | `0^inf 1 1 1 1 1 1 (00)^v0+1 0 B> 1 0^inf` |
| `visit_L_23` | open | 1 | 1 | `0^inf A> 1 0 1 0 1 1 0^inf` | `0^inf A> 1 0 1 0 1 1 1 1 1 0 1 1 1 0^inf` |
| `visit_R_24` | open | 1 | 1 | `0^inf (1)^6 0 0 0 B> 1 0^inf` | `0^inf 1 1 1 1 1 1 0 0 0 0 0 1 1 1 1 1 A> 1 0^inf` |
| `visit_L_25` | open | 1 | 1 | `0^inf A> 1 0 1 0 1 1 1 1 1 0 1 1 1 0^inf` | `0^inf F> 1 1 0 1 1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_R_26` | open | 1 | 1 | `L (000)^v3+1 0 0 (11)^v2+2 1 0 (11)^v0+1 1 A> 1 0^inf` | `L (000)^v3 0 1 1 1 1 1 1 (00)^v2+1 0 0 1 1 (11)^v0 1 1 1 A> 1 0^inf` |
| `visit_R_27` | open | 1 | 1 | `0^inf (11)^v2+2 0 0 0 (11)^v0+1 1 A> 1 0^inf` | `0^inf 1 1 1 1 1 1 (00)^v2+1 1 1 1 1 1 1 (00)^v0 0 0 B> 1 0^inf` |
| `visit_R_28` | open | 1 | 1 | `L 0 0 0 0 (1)^6 0 0 0 (11)^v0+1 1 A> 1 0^inf` | `L 1 1 1 1 1 1 0 0 0 0 1 1 1 1 1 1 (00)^v0 0 0 B> 1 0^inf` |
| `visit_R_29` | open | 1 | 1 | `L 0 0 0 0 (11)^v2+2 0 0 0 (11)^v0+1 1 A> 1 0^inf` | `L 1 1 1 1 1 1 (00)^v2+1 1 1 1 1 1 1 (00)^v0 0 0 B> 1 0^inf` |
| `leg_R_30` | leg | 2 | 0 | `0^inf (11)^v2+2 0 (11)^v0+1 1 A> 1 0^inf` | `0^inf F> 1 1 0 (11)^v2 1 1 1 1 0 (11)^v0 1 1 1 0^inf` |
| `visit_L_31` | open | 1 | 1 | `0^inf F> 1 1 0 (1)^14 0 (1)^19 0^inf` | `0^inf F> 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_32` | open | 1 | 1 | `0^inf F> 1 1 0 (1)^22 0 (1)^31 0^inf` | `0^inf F> 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1  … 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `leg_R_33` | leg | 1 | 0 | `0^inf (1)^38 0 0 0 (1)^73 A> 1 0^inf` | `0^inf A> 1 0 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1  … 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_34` | open | 1 | 1 | `0^inf F> 1 1 0 (1)^30 0 (1)^49 0^inf` | `0^inf A> 1 0 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1  … 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |

# Coverage pass: `1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---`

Written by `tools/ruledraft/coverreport.py` from the run of `tools/ruledraft/cover.py` on 23 December 2026 (item 17 of the 23 December brainstorm). The rules are the theorems of [`lean/VisitRules.lean`](lean/VisitRules.lean); which rule applies to which visit of the run is computed, not proved.

**The batch's window** (the last 20,000 visits of 10^9 steps): its 6 rules covered 19,982 of 19,998 pairs of consecutive visits to the same end; 16 were left. Now 19,996 are covered by one rule each, 0 by a chain of rules, and 2 are not covered.

**The whole run** (every visit from blank tape to 10^9 steps): 48,534 pairs. 48,492 are instances of one `visit_` rule. 13 more are chains: the leg to the other end, 3,268 visits there that are each an instance of a rule, and the leg back. **29 are not covered** (listed below).

**Left out for size.** The search found 19 more rules, nearly all used for a single visit and together 0.7 MB of proof. They are not in the Lean file (which is held under 1.0 MB to keep the repository and Lean's memory use small) and were not compiled, so the 9 visits and 4 chains that depend on them are counted above as not covered.

**Rules:** 110 (6 batch, 58 window, 24 open, 4 observed tape, 18 leg). Lean compiles the file.

- *batch*: found by the batch decode pass (at least three visits, exponents change by constants).
- *window*: the same kind of rule for a visit seen once or twice.
- *open*: the end is what the symbolic run reaches, so new exponents are sums and multiples of old ones (a phase change).
- *observed tape*: no variable at all: the run from this one tape, checked by Lean's kernel. It covers its visit and generalises nothing.
- *leg*: from a visit to one end to the next visit to the other end; used in chains.

## The rules

| rule | kind | visits in the batch window | visits in the whole run | from | to |
|---|---|---|---|---|---|
| `visit_R_1` | batch | 3,330 | 7,423 | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 B> 1 0^inf` | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 A> 0 0^inf` |
| `visit_R_2` | batch | 3,331 | 7,426 | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 B> 1 0^inf` | `L 0 1 1 1 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 A> 0 0^inf` |
| `visit_R_3` | batch | 3,331 | 7,424 | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 B> 1 0^inf` | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 A> 0 0^inf` |
| `visit_R_4` | batch | 3,330 | 7,423 | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 A> 0 0^inf` | `L 0 1 1 1 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_5` | batch | 3,329 | 7,419 | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 A> 0 0^inf` | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_6` | batch | 3,331 | 7,424 | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 A> 0 0^inf` | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_7` | window | 1 | 4 | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 B> 1 0^inf` | `L 0 1 1 1 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 A> 0 0^inf` |
| `visit_R_8` | window | 1 | 4 | `L 0 (111)^v2 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 B> 1 0^inf` | `L 0 1 1 1 (111)^v2 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 A> 0 0^inf` |
| `visit_R_9` | window | 1 | 5 | `L 0 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 B> 1 0^inf` | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 A> 0 0^inf` |
| `visit_R_10` | window | 1 | 5 | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 B> 1 0^inf` | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 A> 0 0^inf` |
| `visit_R_11` | window | 1 | 4 | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 A> 0 0^inf` | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 B> 1 0^inf` |
| `visit_R_12` | window | 1 | 4 | `L 0 1 1 1 (111)^v3 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 A> 0 0^inf` | `L 0 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_13` | window | 1 | 5 | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 A> 0 0^inf` | `L 0 1 1 1 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 B> 1 0^inf` |
| `visit_R_14` | open | 2 | 14 | `L 0 1 1 (111)^v1 A> 0 0^inf` | `L 1 1 1 1 0 B> (010)^v1 1 0^inf` |
| `visit_L_15` | open | 1 | 2 | `0^inf D> (100)^v0+2 (010)^v1+2 R` | `0^inf B> 0 0 1 0 (010)^v0+1 1 1 0 (010)^v1+1 R` |
| `visit_L_16` | open | 1 | 3 | `0^inf D> 1 0 1 1 (001)^v2+2 0 1 1 R` | `0^inf D> 1 0 0 1 0 0 1 0 0 1 0 1 1 0 (010)^v2 1 R` |
| `visit_L_17` | open | 1 | 6 | `0^inf D> 1 0 0 1 0 0 1 0 0 1 0 (1)^v1+2 R` | `0^inf B> 0 0 1 0 0 1 0 0 1 0 0 1 0 (1)^v1+1 R` |
| `visit_L_18` | open | 1 | 3 | `0^inf B> 0 0 1 0 0 1 0 0 1 0 0 1 (010010010)^v1+2 0 1 0 0 1 0 R` | `0^inf E> 1 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 (010010010)^v1 0 1 0 0 1 0 R` |
| `visit_R_19` | window | 1 | 1 | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 0 B> 1 0^inf` | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_20` | window | 0 | 326 | `0^inf (111)^v2 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 1 B> 1 0^inf` | `0^inf 1 1 1 (111)^v2 1 1 1 1 1 0 (111)^v0 1 1 1 1 1 A> 0 0^inf` |
| `visit_R_21` | window | 0 | 309 | `0^inf 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 1 B> 1 0^inf` | `0^inf 1 0 1 1 1 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 1 1 1 A> 0 0^inf` |
| `visit_R_22` | window | 0 | 321 | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 B> 1 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 A> 0 0^inf` |
| `visit_R_23` | window | 0 | 324 | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 B> 1 0^inf` | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 A> 0 0^inf` |
| `visit_R_24` | window | 0 | 2 | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 B> 1 0^inf` | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 A> 0 0^inf` |
| `visit_R_25` | window | 0 | 309 | `0^inf 1 0 1 1 1 (111)^v2 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 B> 1 0^inf` | `0^inf 1 0 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 A> 0 0^inf` |
| `visit_R_26` | window | 0 | 308 | `0^inf 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 B> 1 0^inf` | `0^inf 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 A> 0 0^inf` |
| `visit_R_27` | window | 0 | 2 | `0^inf 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 B> 1 0^inf` | `0^inf 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 A> 0 0^inf` |
| `visit_R_28` | window | 0 | 1 | `0^inf (111)^v2 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 B> 1 0^inf` | `0^inf 1 1 1 (111)^v2 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 A> 0 0^inf` |
| `visit_R_29` | window | 0 | 2 | `0^inf 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 B> 1 0^inf` | `0^inf 1 0 1 1 1 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 A> 0 0^inf` |
| `visit_R_30` | window | 0 | 5 | `L 0 1 1 1 (111)^v2 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 B> 1 0^inf` | `L 0 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 A> 0 0^inf` |
| `visit_R_31` | window | 0 | 3 | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 1 B> 1 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 1 1 1 A> 0 0^inf` |
| `visit_R_32` | window | 0 | 1 | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 B> 1 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 A> 0 0^inf` |
| `visit_R_33` | window | 0 | 1 | `0^inf 1 0 (111)^v2 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 B> 1 0^inf` | `0^inf 1 0 1 1 1 (111)^v2 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 A> 0 0^inf` |
| `visit_R_34` | window | 0 | 1 | `0^inf 1 0 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 B> 1 0^inf` | `0^inf 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 A> 0 0^inf` |
| `visit_R_35` | window | 0 | 2 | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 B> 1 0^inf` | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 A> 0 0^inf` |
| `visit_R_36` | window | 0 | 61 | `0^inf (111111)^v3 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 1 1 A> 0 0^inf` | `0^inf (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 B> 1 0^inf` |
| `visit_R_37` | window | 0 | 221 | `0^inf 1 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 1 1 A> 0 0^inf` | `0^inf 1 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 B> 1 0^inf` |
| `visit_R_38` | window | 0 | 318 | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 A> 0 0^inf` | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_39` | window | 0 | 263 | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 A> 0 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 B> 1 0^inf` |
| `visit_R_40` | window | 0 | 1 | `0^inf 1 1 1 (111)^v3 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 A> 0 0^inf` | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_41` | window | 0 | 318 | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 A> 0 0^inf` | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_42` | window | 0 | 3 | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 A> 0 0^inf` | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 B> 1 0^inf` |
| `visit_R_43` | window | 0 | 309 | `0^inf 1 0 (111)^v3 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 A> 0 0^inf` | `0^inf 1 0 1 1 1 (111)^v3 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_44` | window | 0 | 306 | `0^inf 1 0 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 A> 0 0^inf` | `0^inf 1 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_45` | window | 0 | 87 | `0^inf 1 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 A> 0 0^inf` | `0^inf 1 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_46` | window | 0 | 2 | `0^inf 1 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 A> 0 0^inf` | `0^inf 1 0 1 1 1 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 B> 1 0^inf` |
| `visit_R_47` | window | 0 | 1 | `0^inf 1 1 1 (111)^v3 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 A> 0 0^inf` | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_48` | window | 0 | 1 | `0^inf (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 1 1 A> 0 0^inf` | `0^inf (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 B> 1 0^inf` |
| `visit_R_49` | window | 0 | 3 | `0^inf 1 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 A> 0 0^inf` | `0^inf 1 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 B> 1 0^inf` |
| `visit_R_50` | window | 0 | 3 | `L 0 (111)^v3 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 A> 0 0^inf` | `L 0 1 1 1 (111)^v3 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_51` | window | 0 | 5 | `L 0 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 A> 0 0^inf` | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_52` | window | 0 | 1 | `0^inf 1 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 1 1 A> 0 0^inf` | `0^inf 1 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 B> 1 0^inf` |
| `visit_R_53` | window | 0 | 3 | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 A> 0 0^inf` | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_54` | window | 0 | 1 | `0^inf (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 1 1 A> 0 0^inf` | `0^inf (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 B> 1 0^inf` |
| `visit_R_55` | window | 0 | 2 | `0^inf (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 1 1 A> 0 0^inf` | `0^inf (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 B> 1 0^inf` |
| `visit_R_56` | window | 0 | 1 | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 A> 0 0^inf` | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 B> 1 0^inf` |
| `visit_R_57` | window | 0 | 1 | `0^inf 1 0 1 1 1 (111)^v3 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 A> 0 0^inf` | `0^inf 1 0 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_58` | window | 0 | 2 | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 A> 0 0^inf` | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 B> 1 0^inf` |
| `visit_R_59` | window | 0 | 1 | `L 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 1 1 A> 0 0^inf` | `L 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 B> 1 0^inf` |
| `visit_R_60` | window | 0 | 1 | `0^inf 1 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 1 1 A> 0 0^inf` | `0^inf 1 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 B> 1 0^inf` |
| `visit_R_61` | window | 0 | 3 | `L 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 1 1 A> 0 0^inf` | `L 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 B> 1 0^inf` |
| `visit_R_62` | window | 0 | 1 | `L 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 1 1 A> 0 0^inf` | `L 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 B> 1 0^inf` |
| `visit_R_63` | open | 0 | 13 | `L 0 (111)^v0+1 B> 1 0^inf` | `L 1 1 1 1 F> 0 (010)^v0 0^inf` |
| `visit_R_64` | window | 0 | 2 | `0^inf 1 0 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 1 1 C> 1 0^inf` | `0^inf 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_65` | window | 0 | 3 | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 C> 1 0^inf` | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_66` | window | 0 | 3 | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 C> 1 0^inf` | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_71` | open | 0 | 1 | `0^inf 1 0 (111)^v1+2 1 1 0 B> 1 0^inf` | `0^inf 1 1 1 1 1 0 (111)^v1+1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_72` | open | 0 | 2 | `0^inf 1 0 (111)^v1+2 1 0 B> 1 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 1 0 (111)^v1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_73` | open | 0 | 3 | `0^inf 1 1 (111)^v1+2 F> 0 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 1 1 1 0 (111)^v1 1 C> 1 0^inf` |
| `visit_R_74` | open | 0 | 2 | `0^inf (111)^v1+2 1 F> 0 0^inf` | `0^inf 1 0 1 1 1 1 1 1 1 1 1 1 0 (111)^v1 1 C> 1 0^inf` |
| `visit_R_75` | open | 0 | 2 | `0^inf 1 0 1 1 (111)^v1+2 F> 0 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111)^v1 1 C> 1 0^inf` |
| `visit_R_76` | open | 0 | 2 | `0^inf (111)^v1+2 1 1 0 B> 1 0^inf` | `0^inf 1 1 1 1 0 (111)^v1+1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_77` | open | 0 | 2 | `0^inf (111)^v1+2 0 B> 1 0^inf` | `0^inf 0 1 (111)^v1+2 1 1 1 1 B> 1 0^inf` |
| `visit_R_78` | observed tape | 0 | 1 | `0^inf 0 (1)^65 B> 1 0^inf` | `0^inf 1 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 A> 0 0^inf` |
| `visit_R_79` | observed tape | 0 | 1 | `0^inf (1)^10 0 (1)^164 B> 1 0^inf` | `0^inf 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 …  1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 A> 0 0^inf` |
| `visit_R_81` | window | 0 | 1 | `0^inf 1 B> 0 0^inf` | `0^inf 1 0 1 1 F> 0 0^inf` |
| `visit_L_82` | window | 0 | 1 | `0^inf D> 1 0 1 0^inf` | `0^inf B> 1 0 1 0 0 1 0 1 1 0 0^inf` |
| `visit_R_83` | observed tape | 0 | 1 | `0^inf 1 0 1 1 F> 0 0^inf` | `0^inf 1 1 1 1 1 1 0 1 1 B> 1 0^inf` |
| `visit_R_84` | open | 0 | 1 | `0^inf (111)^v2+2 0 (111)^v0 1 1 B> 1 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 0 C> (010)^v2 0 (010)^v0 0^inf` |
| `visit_L_85` | observed tape | 0 | 1 | `0^inf B> 1 0 1 0 0 1 0 1 1 0 0^inf` | `0^inf B> 1 0 1 0 0 1 0 0 1 0 0 1 0 1 0^inf` |
| `visit_R_86` | open | 0 | 1 | `0^inf (111)^v1+2 0 C> 0 0^inf` | `0^inf 1 1 1 1 0 (111)^v1+1 1 1 1 B> 1 0^inf` |
| `visit_L_87` | window | 0 | 1 | `0^inf B> 1 0 1 0 0 1 0 0 1 0 0 1 0 1 0^inf` | `0^inf E> 1 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 1 1 0 1 0^inf` |
| `visit_L_88` | open | 0 | 2 | `0^inf D> (100)^v0+2 1 0 1 0^inf` | `0^inf B> 0 0 1 0 0 (100)^v0+1 1 0 0^inf` |
| `visit_L_89` | open | 0 | 2 | `0^inf D> 1 0 1 1 (001)^v2+2 0 1 0^inf` | `0^inf D> 1 0 0 1 0 0 1 0 0 1 0 1 1 0 (010)^v2 0^inf` |
| `visit_L_90` | open | 0 | 1 | `0^inf B> 0 0 1 0 0 1 0 0 1 0 0 1 (010010010)^v1+2 0 1 0 0^inf` | `0^inf E> 1 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 (010010010)^v1 0 1 0 0^inf` |
| `visit_R_91` | open | 0 | 1 | `0^inf (111)^v1+2 1 0 B> 1 0^inf` | `0^inf 1 0 1 1 0 (111)^v1+2 1 1 1 B> 1 0^inf` |
| `visit_R_92` | window | 0 | 1 | `L 0 (111)^v1 1 1 1 1 1 1 0 B> 1 0^inf` | `L 0 (111)^v1 1 1 1 1 1 1 1 1 1 1 1 B> 1 0^inf` |
| `visit_R_93` | open | 0 | 1 | `0^inf 1 0 (1)^39 0 (111)^v0+4 1 1 B> 1 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 A> 0 0^inf` |
| `visit_R_94` | open | 0 | 1 | `0^inf (1)^54 0 (111)^v1+16 1 A> 0 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 …  1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 0 (111)^v1+10 B> 1 0^inf` |
| `visit_L_97` | open | 0 | 1 | `0^inf D> 1 0 1 1 (001)^v2+2 0 1 0 1 0^inf` | `0^inf D> 1 0 0 1 0 0 1 0 0 1 0 1 1 0 (010)^v2 0 1 0^inf` |
| `visit_L_98` | open | 0 | 2 | `0^inf B> 0 0 1 0 0 1 0 0 1 0 0 1 (010010010)^v1+2 0 1 0 R` | `0^inf E> 1 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 (010010010)^v1 0 1 0 R` |
| `visit_L_101` | open | 0 | 1 | `0^inf D> (100)^v0+2 1 0 (1)^v2+2 R` | `0^inf B> 0 0 1 0 0 (100)^v0+1 1 0 (1)^v2+1 R` |
| `leg_L_102` | leg | 0 | 1 | `0^inf E> 1 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 1 1 0 1 0^inf` | `0^inf 1 0 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 C> 1 0^inf` |
| `leg_R_103` | leg | 0 | 2 | `0^inf (111)^v1+2 1 1 0 B> 1 0^inf` | `0^inf B> 1 0 1 (001)^v1+2 0 0 1 0 1 0^inf` |
| `leg_L_104` | leg | 0 | 2 | `0^inf B> 1 (010)^v1+2 R` | `0^inf 1 1 1 1 0 (111)^v1+1 B> R` |
| `leg_R_105` | leg | 0 | 2 | `0^inf (111)^v1+2 0 B> 1 0^inf` | `0^inf D> 1 0 0 (100)^v1+2 1 0 1 0^inf` |
| `leg_L_106` | leg | 0 | 2 | `0^inf B> (001)^v0+2 R` | `0^inf 1 0 1 1 0 (111)^v0 1 1 A> R` |
| `leg_R_107` | leg | 0 | 1 | `0^inf (111)^v1+2 1 F> 0 0^inf` | `0^inf E> 1 1 0 (010)^v1+2 1 1 0 1 0^inf` |
| `leg_L_108` | leg | 0 | 1 | `0^inf E> 1 1 (001001001)^v1+2 0 0 1 0 1 1 0 1 0^inf` | `0^inf 1 0 1 1 1 1 1 1 1 1 1 1 0 (111111111)^v1+1 1 1 1 1 1 1 1 C> 1 0^inf` |
| `leg_R_109` | leg | 0 | 2 | `0^inf 1 0 (111)^v1+2 1 0 B> 1 0^inf` | `0^inf D> 1 0 1 1 0 (010)^v1+2 0 1 0 1 0^inf` |
| `leg_R_111` | leg | 0 | 3 | `0^inf (111)^v1+2 1 1 F> 0 0^inf` | `0^inf B> 1 0 1 (001)^v1+2 0 1 1 0 1 0^inf` |
| `leg_L_112` | leg | 0 | 2 | `0^inf B> 1 (010010010)^v1+2 0 1 0 1 1 0 1 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111111)^v1+1 1 1 1 1 C> 1 0^inf` |
| `leg_L_113` | leg | 0 | 1 | `0^inf B> 1 (010010010)^v1+2 1 1 0 1 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111111)^v1+1 1 C> 1 0^inf` |
| `leg_R_114` | leg | 0 | 1 | `0^inf (111)^v1+2 1 0 B> 1 0^inf` | `0^inf E> 1 1 0 (010)^v1+2 0 1 0 1 0^inf` |
| `leg_L_115` | leg | 0 | 1 | `0^inf E> 1 1 (001)^v1+2 0 1 0^inf` | `0^inf 1 0 1 1 0 (111)^v1+1 1 1 1 B> 1 0^inf` |
| `leg_R_116` | leg | 0 | 1 | `0^inf (111)^v2+2 1 0 (111)^v0+1 1 1 B> 1 0^inf` | `0^inf D> 1 0 (010)^v2+2 1 1 0 (010)^v0+1 0^inf` |
| `leg_L_117` | leg | 0 | 1 | `0^inf E> 1 1 (001)^9 0 (001001001)^v3+2 0 0 1 0 0 1 R` | `0^inf 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 0 1 1 (111111111)^v3 1 1 1 1 1 1 1 1 1 A> R` |
| `leg_R_118` | leg | 0 | 1 | `0^inf (111)^v3+2 0 (111)^v1+2 1 A> 0 0^inf` | `0^inf B> 1 (010)^v3+2 1 1 0 (010)^v1+2 1 0^inf` |
| `leg_R_120` | leg | 0 | 1 | `0^inf 0 (111)^v0+1 1 1 B> 1 0^inf` | `0^inf B> 0 0 1 0 (010)^v0+1 0^inf` |
| `leg_R_121` | leg | 0 | 1 | `0^inf 1 0 (111)^v1+2 F> 0 0^inf` | `0^inf D> 1 0 1 1 0 (010)^v1+2 1 0 1 0^inf` |

## Visits not covered

- 9 visits and 4 chains whose rule was left out for size (above).
- Left end, steps 37,609,856 to 66,352,843, `(001)^25 (010)^3113 1` to `1 (010)^46 (1)^2 (001)^4122 0101`: chain of 3,092 visits to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 66,352,843 to 66,384,288, `1 (010)^46 (1)^2 (001)^4122 0101` to `(1)^2 (001)^61 0 (1)^2 (001)^4108`: inner loop: 31,445 steps with no visit to either end in between; a block is worked off by a number of round trips that grows with it, which needs an iterated rule.
- Left end, steps 66,384,288 to 66,396,938, `(1)^2 (001)^61 0 (1)^2 (001)^4108` to `10 (1)^2 (001)^83 0 (1)^2 (001)^4086`: inner loop: 12,650 steps with no visit to either end in between; a block is worked off by a number of round trips that grows with it, which needs an iterated rule.
- Right end, steps 66,315,582 to 66,456,307, `(1)^138 0 (1)^12366 0` to `10 (1)^432 0 (1)^12085`: chain of 6 visits to the other end, one of which is itself uncovered.
- Right end, steps 66,456,307 to 66,543,802, `10 (1)^432 0 (1)^12085` to `(1)^578 0 (1)^2 0 (1)^11941`: inner loop: 87,495 steps with no visit to either end in between; a block is worked off by a number of round trips that grows with it, which needs an iterated rule.
- Left end, steps 66,397,794 to 114,117,338, `(1)^2 (001)^9 0 (001)^76 (010)^4086 01` to `(1)^2 (001)^192 0 (1)^2 (001)^5308 01`: chain of 3,982 visits to the other end, one of which is itself uncovered.
- Right end, steps 114,100,822 to 114,245,916, `(1)^578 0 (1)^15922 01` to `10 (1)^771 0 (1)^15735`: chain of 1 visit to the other end whose leg back is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 114,117,338 to 114,463,066, `(1)^2 (001)^192 0 (1)^2 (001)^5308 01` to `(100)^345 (010)^5158`: chain of 1 visit to the other end whose leg out and back is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 114,245,916 to 114,839,300, `10 (1)^771 0 (1)^15735` to `10 (1)^1379 0 (1)^2 0 (1)^15125 0`: chain of 2 visits to the other end whose leg out and back is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 114,465,139 to 191,171,542, `(001)^345 0 (1)^2 (001)^5157 0` to `10 (1)^2 (001)^459 0 (1)^2 (001)^6723 0 (1)^2 01`: chain of 5,043 visits to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 191,149,970 to 191,880,965, `10 (1)^1379 0 (1)^20170 0` to `10 (1)^39 0 (1)^1795 0 (1)^10 0 (1)^19715`: chain of 4 visits to the other end whose leg back is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 191,174,654 to 321,602,224, `(1)^2 (001)^9 0 (001)^452 (010)^6724 (1)^2 01` to `1 (010)^18 (1)^2 (001)^594 0 (001)^8766 0101`: chain of 6,573 visits to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 321,513,666 to 322,724,531, `10 (1)^39 0 (1)^1795 0 (1)^26298 0` to `(1)^73 0 (1)^2355 0 (1)^6 0 (1)^25706`: chain of 1 visit to the other end whose leg back is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 321,602,224 to 544,977,937, `1 (010)^18 (1)^2 (001)^594 0 (001)^8766 0101` to `(100)^1073 (010)^11166 1`: chain of 8,570 visits to the other end whose leg out and back is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 544,984,378 to 548,457,343, `(001)^1073 0 (1)^2 (001)^11165 01` to `10 (1)^2 (001)^1431 0 (1)^2 (001)^10806 01`: inner loop: 3,472,965 steps with no visit to either end in between; a block is worked off by a number of round trips that grows with it, which needs an iterated rule.
- Right end, steps 543,084,938 to 554,563,422, `(1)^73 0 (1)^2355 0 (1)^34282 01` to `10 (1)^39 0 (1)^5683 0 (1)^2 0 (1)^30997`: chain of 6 visits to the other end, one of which is itself uncovered.

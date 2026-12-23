# Coverage pass: `1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---`

Written by `tools/ruledraft/coverreport.py` from the run of `tools/ruledraft/cover.py` on 23 December 2026 (item 17 of the 23 December brainstorm). The rules are the theorems of [`lean/VisitRules.lean`](lean/VisitRules.lean); which rule applies to which visit of the run is computed, not proved.

**The batch's window** (the last 20,000 visits of 10^9 steps): its 6 rules covered 19,981 of 19,998 pairs of consecutive visits to the same end; 17 were left. Now 19,994 are covered by one rule each, 0 by a chain of rules, and 4 are not covered.

**The whole run** (every visit from blank tape to 10^9 steps): 48,528 pairs. 48,469 are instances of one `visit_` rule. 5 more are chains: the leg to the other end, 2,518 visits there that are each an instance of a rule, and the leg back. **54 are not covered** (listed below).

**Left out for size.** The search found 45 more rules, nearly all used for a single visit and together 1.1 MB of proof. They are not in the Lean file (which is held under 1.0 MB to keep the repository and Lean's memory use small) and were not compiled, so the 27 visits and 10 chains that depend on them are counted above as not covered.

**Rules:** 100 (6 batch, 53 window, 21 open, 11 observed tape, 9 leg). Lean compiles the file.

- *batch*: found by the batch decode pass (at least three visits, exponents change by constants).
- *window*: the same kind of rule for a visit seen once or twice.
- *open*: the end is what the symbolic run reaches, so new exponents are sums and multiples of old ones (a phase change).
- *observed tape*: no variable at all: the run from this one tape, checked by Lean's kernel. It covers its visit and generalises nothing.
- *leg*: from a visit to one end to the next visit to the other end; used in chains.

## The rules

| rule | kind | visits in the batch window | visits in the whole run | from | to |
|---|---|---|---|---|---|
| `visit_R_1` | batch | 3,330 | 7,423 | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 E> 0 0^inf` | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_2` | batch | 3,330 | 7,423 | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 E> 0 0^inf` | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_3` | batch | 3,330 | 7,427 | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 E> 0 0^inf` | `L 0 1 1 1 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_4` | batch | 3,330 | 7,427 | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_5` | batch | 3,330 | 7,423 | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_6` | batch | 3,331 | 7,430 | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` | `L 0 1 1 1 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_7` | window | 1 | 4 | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 E> 0 0^inf` | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_8` | window | 1 | 5 | `L 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 1 1 E> 0 0^inf` | `L 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 D> 1 0^inf` |
| `visit_R_9` | window | 1 | 2 | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 E> 0 0^inf` | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_10` | window | 1 | 2 | `L 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 1 1 E> 0 0^inf` | `L 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 D> 1 0^inf` |
| `visit_R_11` | window | 1 | 4 | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_12` | window | 1 | 2 | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` | `L 0 1 1 1 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_13` | open | 2 | 13 | `L 0 (111)^v0+1 D> 1 0^inf` | `L 1 1 1 1 F> 0 (010)^v0 0^inf` |
| `visit_R_15` | window | 1 | 1 | `0^inf 1 0 1 1 1 1 1 1 (111)^v4 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 C> 1 0^inf` | `0^inf 1 0 1 1 1 1 1 1 (111)^v4 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_L_16` | open | 1 | 2 | `0^inf A> (100)^v0+2 (010)^v1+2 R` | `0^inf D> 0 0 1 0 (010)^v0+1 1 1 0 (010)^v1+1 R` |
| `visit_L_17` | open | 1 | 5 | `0^inf A> 1 0 1 1 (001)^v2+2 0 1 1 R` | `0^inf A> 1 0 0 1 0 0 1 0 0 1 0 1 1 0 (010)^v2 1 R` |
| `visit_L_18` | open | 1 | 9 | `0^inf A> 1 0 0 1 0 0 1 0 0 1 0 (1)^v1+2 R` | `0^inf D> 0 0 1 0 0 1 0 0 1 0 0 1 0 (1)^v1+1 R` |
| `visit_L_19` | open | 1 | 3 | `0^inf D> 0 0 1 0 0 1 0 0 1 0 0 1 (010010010)^v1+2 0 1 0 0 1 0 R` | `0^inf B> 1 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 (010010010)^v1 0 1 0 0 1 0 R` |
| `visit_R_21` | window | 0 | 305 | `0^inf 1 0 1 1 1 (111)^v2 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` | `0^inf 1 0 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_22` | window | 0 | 306 | `0^inf 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` | `0^inf 1 0 1 1 1 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_23` | window | 0 | 304 | `0^inf 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` | `0^inf 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_24` | window | 0 | 2 | `0^inf 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 D> 1 0^inf` | `0^inf 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 E> 0 0^inf` |
| `visit_R_25` | window | 0 | 319 | `0^inf (111)^v2 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` | `0^inf 1 1 1 (111)^v2 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_26` | window | 0 | 319 | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_27` | window | 0 | 317 | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_28` | window | 0 | 2 | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_29` | window | 0 | 2 | `0^inf 1 0 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` | `0^inf 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_31` | window | 0 | 5 | `L 0 1 1 1 (111)^v2 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` | `L 0 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_32` | window | 0 | 2 | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 D> 1 0^inf` | `L 0 1 1 1 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 E> 0 0^inf` |
| `visit_R_33` | window | 0 | 2 | `0^inf 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` | `0^inf 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_34` | window | 0 | 6 | `L 0 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_35` | window | 0 | 3 | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 D> 1 0^inf` | `0^inf 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 E> 0 0^inf` |
| `visit_R_36` | window | 0 | 3 | `0^inf (111)^v2 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` | `0^inf 1 1 1 (111)^v2 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_40` | window | 0 | 1 | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 D> 1 0^inf` | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 E> 0 0^inf` |
| `visit_R_42` | window | 0 | 3 | `L 0 (111)^v2 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` | `L 0 1 1 1 (111)^v2 1 1 1 0 1 1 1 (111)^v0 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_43` | window | 0 | 3 | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 (111)^v0 1 1 1 D> 1 0^inf` | `L 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0 (111)^v0 1 1 E> 0 0^inf` |
| `visit_R_45` | window | 0 | 305 | `0^inf 1 0 (111)^v3 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 E> 0 0^inf` | `0^inf 1 0 1 1 1 (111)^v3 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_46` | window | 0 | 304 | `0^inf 1 0 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 E> 0 0^inf` | `0^inf 1 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_47` | window | 0 | 303 | `0^inf 1 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 E> 0 0^inf` | `0^inf 1 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_48` | window | 0 | 2 | `0^inf 1 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 E> 0 0^inf` | `0^inf 1 0 1 1 1 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 D> 1 0^inf` |
| `visit_R_49` | window | 0 | 318 | `0^inf 1 1 1 (111)^v3 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 E> 0 0^inf` | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_50` | window | 0 | 314 | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 E> 0 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_51` | window | 0 | 316 | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 E> 0 0^inf` | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_52` | window | 0 | 2 | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 E> 0 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_53` | window | 0 | 2 | `0^inf (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 1 1 E> 0 0^inf` | `0^inf (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 D> 1 0^inf` |
| `visit_R_55` | window | 0 | 4 | `L 0 (111)^v3 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 E> 0 0^inf` | `L 0 1 1 1 (111)^v3 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_56` | window | 0 | 5 | `L 0 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 E> 0 0^inf` | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_57` | window | 0 | 2 | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 E> 0 0^inf` | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 D> 1 0^inf` |
| `visit_R_58` | window | 0 | 2 | `0^inf 1 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 E> 0 0^inf` | `0^inf 1 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_59` | window | 0 | 2 | `0^inf 1 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 1 1 E> 0 0^inf` | `0^inf 1 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 D> 1 0^inf` |
| `visit_R_60` | window | 0 | 3 | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 E> 0 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 D> 1 0^inf` |
| `visit_R_61` | window | 0 | 3 | `0^inf 1 1 1 (111)^v3 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 E> 0 0^inf` | `0^inf 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_63` | window | 0 | 2 | `0^inf (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 1 1 E> 0 0^inf` | `0^inf (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 D> 1 0^inf` |
| `visit_R_64` | window | 0 | 1 | `0^inf (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 1 1 E> 0 0^inf` | `0^inf (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v1 1 1 1 D> 1 0^inf` |
| `visit_R_68` | window | 0 | 3 | `L 0 1 1 1 (111)^v3 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 1 1 E> 0 0^inf` | `L 0 1 1 1 (111)^v3 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_69` | window | 0 | 3 | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 1 1 E> 0 0^inf` | `L 0 1 1 1 1 1 1 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v1 1 1 1 D> 1 0^inf` |
| `visit_R_70` | open | 0 | 14 | `L 0 1 1 (111)^v1 E> 0 0^inf` | `L 1 1 1 1 0 D> (010)^v1 1 0^inf` |
| `visit_R_71` | window | 0 | 3 | `0^inf 1 0 1 1 1 (111)^v2 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 C> 1 0^inf` | `0^inf 1 0 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_72` | window | 0 | 2 | `0^inf 1 0 1 1 1 1 1 1 (111)^v4 1 1 1 1 1 1 0 1 1 1 (111)^v2 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 C> 1 0^inf` | `0^inf 1 0 1 1 1 1 1 1 (111)^v4 1 1 1 1 1 1 0 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_78` | window | 0 | 2 | `0^inf 1 0 (111)^v1 1 1 1 1 1 1 0 D> 1 0^inf` | `0^inf 1 0 (111)^v1 1 1 1 1 1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_79` | window | 0 | 4 | `L 0 (111)^v1 1 1 1 1 1 1 0 D> 1 0^inf` | `L 0 (111)^v1 1 1 1 1 1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_80` | open | 0 | 2 | `0^inf 1 0 (111)^v1+2 1 1 0 D> 1 0^inf` | `0^inf 1 1 1 1 1 0 (111)^v1+1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_81` | open | 0 | 2 | `0^inf (111)^v1+2 F> 0 0^inf` | `0^inf 1 0 1 1 1 1 1 1 0 (111)^v1+1 1 C> 1 0^inf` |
| `visit_R_82` | open | 0 | 1 | `0^inf 1 0 (111)^v1+2 1 0 D> 1 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 1 0 (111)^v1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_83` | open | 0 | 3 | `0^inf (111)^v1+2 1 1 0 D> 1 0^inf` | `0^inf 1 1 1 1 0 (111)^v1+1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_84` | open | 0 | 1 | `0^inf (111)^v1+2 1 F> 0 0^inf` | `0^inf 1 0 1 1 1 1 1 1 1 1 1 1 0 (111)^v1 1 C> 1 0^inf` |
| `visit_R_85` | open | 0 | 2 | `0^inf 1 0 (111)^v0+3 1 1 D> 1 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 1 0 (111)^v0+1 1 E> 0 0^inf` |
| `visit_R_88` | observed tape | 0 | 1 | `0^inf 1 B> 0 0^inf` | `0^inf 0 1 1 1 1 1 D> 1 0^inf` |
| `visit_L_89` | window | 0 | 1 | `0^inf A> 1 0 0 1 0 1 0^inf` | `0^inf D> 0 0 1 0 0 1 0 0^inf` |
| `visit_R_90` | observed tape | 0 | 1 | `0^inf 0 (1)^5 D> 1 0^inf` | `0^inf 1 0 1 1 0 1 1 E> 0 0^inf` |
| `visit_L_91` | window | 0 | 1 | `0^inf D> 0 0 1 0 0 1 0 0^inf` | `0^inf A> 1 0 1 1 0 0 1 0 0 1 0 0 1 0 0^inf` |
| `visit_L_92` | observed tape | 0 | 1 | `0^inf A> 1 0 1 1 0 0 1 0 0 1 0 0 1 0 0^inf` | `0^inf A> 1 0 0 1 0 0 1 0 0 1 0 1 1 0 0 1 0 1 0^inf` |
| `visit_R_93` | observed tape | 0 | 1 | `0^inf (1)^10 0 1 1 1 1 E> 0 0^inf` | `0^inf 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 E> 1 0^inf` |
| `visit_L_94` | window | 0 | 1 | `0^inf D> 0 0 1 0 0 1 0 0 1 0 0 1 0 1 0 0 1 0 1 0^inf` | `0^inf A> 1 0 1 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 1 0 1 0^inf` |
| `visit_R_95` | observed tape | 0 | 1 | `0^inf 1 0 (1)^17 E> 1 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_L_96` | observed tape | 0 | 1 | `0^inf A> 1 0 1 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 1 0 1 0^inf` | `0^inf A> 1 0 0 1 0 0 1 0 0 1 0 1 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0^inf` |
| `visit_L_97` | window | 0 | 1 | `0^inf D> 0 0 1 0 0 1 0 0 1 0 0 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0^inf` | `0^inf B> 1 1 (001)^9 0 0^inf` |
| `visit_R_98` | observed tape | 0 | 1 | `0^inf (1)^29 D> 1 0^inf` | `0^inf 1 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 E> 0 0^inf` |
| `visit_L_99` | open | 0 | 4 | `0^inf A> (100)^v0+2 1 0 (1)^v2+2 R` | `0^inf D> 0 0 1 0 0 (100)^v0+1 1 0 (1)^v2+1 R` |
| `visit_L_100` | open | 0 | 1 | `0^inf A> 1 0 1 1 (001)^v2+2 0 1 0^inf` | `0^inf A> 1 0 0 1 0 0 1 0 0 1 0 1 1 0 (010)^v2 0^inf` |
| `visit_R_101` | observed tape | 0 | 1 | `0^inf (1)^10 0 (1)^80 D> 1 0^inf` | `0^inf 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 …  1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 E> 0 0^inf` |
| `visit_L_102` | open | 0 | 1 | `0^inf D> 0 0 1 0 0 1 0 0 1 0 0 1 (010010010)^v1+2 0^inf` | `0^inf B> 1 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 (010010010)^v1 0^inf` |
| `visit_R_103` | observed tape | 0 | 1 | `0^inf 1 0 (1)^39 0 (1)^70 0 D> 1 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 …  1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 D> 1 0^inf` |
| `visit_R_104` | observed tape | 0 | 1 | `0^inf (1)^54 0 (1)^62 D> 1 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 …  1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 E> 0 0^inf` |
| `visit_R_105` | observed tape | 0 | 1 | `0^inf (1)^73 0 (1)^58 F> 0 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 …  1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 0 D> 1 0^inf` |
| `visit_L_108` | open | 0 | 1 | `0^inf D> 0 0 1 0 0 1 0 0 1 0 0 1 (010010010)^v1+2 R` | `0^inf B> 1 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 (010010010)^v1 R` |
| `visit_R_109` | open | 0 | 1 | `0^inf 1 1 (111)^v1+2 F> 0 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 1 1 1 0 (111)^v1 1 C> 1 0^inf` |
| `visit_L_110` | open | 0 | 2 | `0^inf D> 0 0 1 0 0 1 0 0 1 0 0 1 (010010010)^v1+2 0 1 0 R` | `0^inf B> 1 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 (010010010)^v1 0 1 0 R` |
| `visit_L_113` | open | 0 | 1 | `0^inf A> 1 0 1 1 (001)^v2+2 0 0^inf` | `0^inf A> 1 0 0 1 0 0 1 0 0 1 0 1 1 0 (010)^v2 1 0^inf` |
| `visit_R_114` | open | 0 | 1 | `0^inf (1)^10 0 (111)^v1+16 1 E> 0 0^inf` | `0^inf 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 0 (111)^v1+7 D> 1 0^inf` |
| `visit_R_116` | open | 0 | 1 | `0^inf (1)^54 0 (111)^v1+16 1 E> 0 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 …  1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 0 (111)^v1+10 D> 1 0^inf` |
| `leg_L_118` | leg | 0 | 1 | `0^inf B> 1 1 (001)^9 R` | `0^inf 1 0 1 1 0 (111)^8 1 1 E> R` |
| `leg_R_119` | leg | 0 | 2 | `0^inf (111)^v1+2 F> 0 0^inf` | `0^inf A> 1 0 (010)^v1+2 1 1 0 1 0^inf` |
| `leg_L_122` | leg | 0 | 1 | `0^inf B> 1 1 (001)^9 0 (001001001)^v3+2 R` | `0^inf 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 0 1 1 (111111111)^v3 1 1 1 E> R` |
| `leg_R_123` | leg | 0 | 2 | `0^inf (111)^v2+2 0 (111)^v0+1 1 1 D> 1 0^inf` | `0^inf D> 1 (010)^v2+2 1 1 0 (010)^v0+1 0^inf` |
| `leg_L_124` | leg | 0 | 1 | `0^inf D> 1 (010)^18 1 1 (001)^20 R` | `0^inf 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 … 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 0 (111)^13 1 1 E> R` |
| `leg_R_125` | leg | 0 | 2 | `0^inf (111)^v3+2 1 0 (111)^v1+2 1 F> 0 0^inf` | `0^inf A> 1 0 (010)^v3+2 1 1 0 (010)^v1+2 1 1 0 1 0^inf` |
| `leg_R_129` | leg | 0 | 3 | `0^inf (111)^v1+2 1 1 0 D> 1 0^inf` | `0^inf D> 1 0 1 (001)^v1+2 0 0 1 0 1 0^inf` |
| `leg_L_130` | leg | 0 | 3 | `0^inf D> 1 (010)^v1+2 R` | `0^inf 1 1 1 1 0 (111)^v1+1 D> R` |
| `leg_L_142` | leg | 0 | 1 | `0^inf D> 1 (010)^18 1 1 0 0 1 0 0 1 (001001001)^v3+2 0 1 0^inf` | `0^inf 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 … 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 0 1 1 (111111111)^v3 1 1 1 1 D> 1 0^inf` |

## Visits not covered

- 27 visits and 10 chains whose rule was left out for size (above).
- Left end, steps 8,556 to 14,481, `(001)^25 (010)^20 (1)^2 01` to `(1)^2 (001)^41 0 (1)^2 0010010010010010`: chain of 2 visits to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 14,481 to 20,203, `(1)^2 (001)^41 0 (1)^2 0010010010010010` to `10 (1)^2 (001)^55 0 (1)^2 01`: chain of 25 visits to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 37,617,858 to 66,360,837, `(001)^25 (010)^3112 (1)^2 01` to `1 (010)^46 (1)^2 (001)^4123 0`: chain of 3,091 visits to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 66,360,837 to 66,392,290, `1 (010)^46 (1)^2 (001)^4123 0` to `(1)^2 (001)^61 0 (1)^2 (001)^4108 01`: chain of 1 visit to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 66,392,290 to 66,404,940, `(1)^2 (001)^61 0 (1)^2 (001)^4108 01` to `10 (1)^2 (001)^83 0 (1)^2 (001)^4086 01`: inner loop: 12,650 steps with no visit to either end in between; a block is worked off by a number of round trips that grows with it, which needs an iterated rule.
- Right end, steps 66,379,773 to 66,464,311, `(1)^185 0 (1)^12325 0` to `10 (1)^432 0 (1)^12087`: chain of 5 visits to the other end, one of which is itself uncovered.
- Right end, steps 66,464,311 to 66,551,801, `10 (1)^432 0 (1)^12087` to `(1)^578 0 (1)^2 0 (1)^11939 0`: inner loop: 87,490 steps with no visit to either end in between; a block is worked off by a number of round trips that grows with it, which needs an iterated rule.
- Left end, steps 66,405,796 to 114,125,340, `(1)^2 (001)^9 0 (001)^76 (010)^4087 1` to `(1)^2 (001)^192 0 (1)^2 (001)^5307 0 (1)^2 01`: chain of 3,982 visits to the other end, one of which is itself uncovered.
- Left end, steps 114,125,340 to 114,471,062, `(1)^2 (001)^192 0 (1)^2 (001)^5307 0 (1)^2 01` to `(100)^345 (010)^5157 101`: inner loop: 345,722 steps with no visit to either end in between; a block is worked off by a number of round trips that grows with it, which needs an iterated rule.
- Right end, steps 114,108,821 to 114,877,546, `(1)^578 0 (1)^15922 0` to `10 (1)^1379 0 (1)^6 0 (1)^15122`: chain of 3 visits to the other end, one of which is itself uncovered.
- Left end, steps 114,473,135 to 191,179,530, `(001)^345 0 (1)^2 (001)^5156 0101` to `10 (1)^2 (001)^459 0 (1)^2 (001)^6724 01`: chain of 5,042 visits to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 191,157,961 to 191,810,075, `10 (1)^1379 0 (1)^20170 01` to `10 (1)^39 0 (1)^1795 0 (1)^2 0 (1)^19723`: chain of 4 visits to the other end whose leg back is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 191,182,642 to 321,610,230, `(1)^2 (001)^9 0 (001)^452 (010)^6725 1` to `1 (010)^18 (1)^2 (001)^594 0 (001)^8767 0`: chain of 6,576 visits to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 321,574,285 to 322,681,119, `10 (1)^39 0 (1)^1795 0 (1)^26304` to `(1)^73 0 (1)^2355 0 (1)^2 0 (1)^25709 0`: chain of 1 visit to the other end whose leg back is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 321,610,230 to 544,985,951, `1 (010)^18 (1)^2 (001)^594 0 (001)^8767 0` to `(100)^1073 (010)^11165 (1)^2 01`: chain of 8,571 visits to the other end whose leg out and back is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 544,992,392 to 548,465,357, `(001)^1073 0 (1)^2 (001)^11164 0 (1)^2 01` to `10 (1)^2 (001)^1431 0 (1)^2 (001)^10805 0 (1)^2 01`: inner loop: 3,472,965 steps with no visit to either end in between; a block is worked off by a number of round trips that grows with it, which needs an iterated rule.
- Right end, steps 543,092,949 to 554,695,410, `(1)^73 0 (1)^2355 0 (1)^34282 0` to `10 (1)^39 0 (1)^5683 0 (1)^10 0 (1)^30989`: chain of 6 visits to the other end, one of which is itself uncovered.

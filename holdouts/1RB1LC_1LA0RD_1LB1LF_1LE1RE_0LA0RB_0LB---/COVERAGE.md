# Coverage pass: `1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---`

Written by `tools/ruledraft/coverreport.py` from the run of `tools/ruledraft/cover.py` on 23 December 2026 (item 17 of the 23 December brainstorm). The rules are the theorems of [`lean/VisitRules.lean`](lean/VisitRules.lean); which rule applies to which visit of the run is computed, not proved.

**The batch's window** (the last 20,000 visits of 10^9 steps): its 6 rules covered 19,989 of 19,998 pairs of consecutive visits to the same end; 9 were left. Now 19,996 are covered by one rule each, 0 by a chain of rules, and 2 are not covered.

**The whole run** (every visit from blank tape to 10^9 steps): 45,806 pairs. 45,771 are instances of one `visit_` rule. 12 more are chains: the leg to the other end, 15,313 visits there that are each an instance of a rule, and the leg back. **23 are not covered** (listed below).

**Left out for size.** The search found 13 more rules, nearly all used for a single visit and together 0.4 MB of proof. They are not in the Lean file (which is held under 1.0 MB to keep the repository and Lean's memory use small) and were not compiled, so the 7 visits and 2 chains that depend on them are counted above as not covered.

**Rules:** 96 (6 batch, 42 window, 22 open, 7 observed tape, 19 leg). Lean compiles the file.

- *batch*: found by the batch decode pass (at least three visits, exponents change by constants).
- *window*: the same kind of rule for a visit seen once or twice.
- *open*: the end is what the symbolic run reaches, so new exponents are sums and multiples of old ones (a phase change).
- *observed tape*: no variable at all: the run from this one tape, checked by Lean's kernel. It covers its visit and generalises nothing.
- *leg*: from a visit to one end to the next visit to the other end; used in chains.

## The rules

| rule | kind | visits in the batch window | visits in the whole run | from | to |
|---|---|---|---|---|---|
| `visit_L_1` | batch | 3,331 | 5,107 | `0^inf B> (111)^v0 1 1 1 1 1 1 1 0 (111)^v2 1 1 1 1 1 1 1 1 0 R` | `0^inf C> 0 (111)^v0 1 1 0 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 1 0 R` |
| `visit_L_2` | batch | 3,331 | 5,110 | `0^inf B> (111)^v0 1 1 1 1 1 1 1 0 (111)^v2 1 1 1 1 1 1 0 R` | `0^inf C> 0 (111)^v0 1 1 0 (111)^v2 1 1 1 1 1 1 1 1 1 1 0 R` |
| `visit_L_3` | batch | 3,333 | 5,110 | `0^inf B> (111)^v0 1 1 1 1 1 1 1 0 (111)^v2 1 1 1 1 1 1 1 0 R` | `0^inf C> 0 (111)^v0 1 1 0 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0 R` |
| `visit_L_4` | batch | 3,331 | 5,106 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 0 R` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 0 R` |
| `visit_L_5` | batch | 3,331 | 5,107 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 0 R` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0 R` |
| `visit_L_6` | batch | 3,332 | 5,105 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 0 R` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 R` |
| `visit_L_7` | window | 1 | 4 | `0^inf B> (111)^v0 1 1 1 1 1 1 1 0 (111)^v2 1 1 0 R` | `0^inf C> 0 (111)^v0 1 1 0 (111)^v2 1 1 1 1 1 1 0 R` |
| `visit_L_8` | window | 1 | 2 | `0^inf C> 0 (111)^v1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 0 R` | `0^inf B> (111)^v1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 0 R` |
| `visit_L_9` | open | 1 | 14 | `0^inf B> (111)^v0+1 1 0 R` | `0^inf (010)^v0 F> 0 1 1 1 1 R` |
| `visit_L_11` | window | 1 | 2 | `0^inf A> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v2 1 1 1 0 1 1 1 1 1 1 (111)^v4 1 1 1 1 1 1 1 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 0 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v4 1 1 1 1 1 1 1 0^inf` |
| `visit_L_12` | observed tape | 1 | 14 | `0^inf C> 0 1 1 0 R` | `0^inf B> 1 0 1 1 1 1 R` |
| `visit_L_13` | open | 1 | 2 | `0^inf B> 1 0 (111)^v1+40 1 0 (1)^73 0^inf` | `0^inf B> 1 1 1 1 1 1 1 (111)^v1+18 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1  … 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_R_14` | open | 1 | 3 | `L (1)^v2+2 (010)^v1+2 0 D> 1 0^inf` | `L (1)^v2+1 0 (100)^v1+2 1 0 B> 0 0^inf` |
| `visit_L_16` | window | 0 | 1,964 | `0^inf B> (111)^v0 1 1 1 1 1 1 1 0 (111)^v2 1 1 0 1 0^inf` | `0^inf C> 0 (111)^v0 1 1 0 (111)^v2 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_17` | window | 0 | 537 | `0^inf B> (111)^v0 1 1 1 1 1 1 1 0 (111)^v2 1 1 1 1 1 1 0^inf` | `0^inf C> 0 (111)^v0 1 1 0 (111)^v2 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_18` | window | 0 | 541 | `0^inf B> (111)^v0 1 1 1 1 1 1 1 0 (111)^v2 1 1 1 1 1 1 1 1 0^inf` | `0^inf C> 0 (111)^v0 1 1 0 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_19` | window | 0 | 1,962 | `0^inf B> (111)^v0 1 1 1 1 1 1 1 0 (111)^v2 1 1 1 1 1 1 1 0 1 0^inf` | `0^inf C> 0 (111)^v0 1 1 0 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_20` | window | 0 | 1,961 | `0^inf B> (111)^v0 1 1 1 1 1 1 1 0 (111)^v2 1 1 1 1 1 1 0 1 0^inf` | `0^inf C> 0 (111)^v0 1 1 0 (111)^v2 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_21` | window | 0 | 540 | `0^inf B> (111)^v0 1 1 1 1 1 1 1 0 (111)^v2 1 1 1 1 1 1 1 0^inf` | `0^inf C> 0 (111)^v0 1 1 0 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_22` | window | 0 | 1 | `0^inf B> (111)^v0 1 1 1 1 1 1 1 0 (111)^v2 1 1 1 1 1 0^inf` | `0^inf C> 0 (111)^v0 1 1 0 (111)^v2 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_23` | window | 0 | 537 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_24` | window | 0 | 1,960 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_25` | window | 0 | 1,958 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_26` | window | 0 | 1,959 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_27` | window | 0 | 2 | `0^inf C> 0 (111)^v1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_28` | window | 0 | 540 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_29` | window | 0 | 536 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_30` | window | 0 | 3 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 0 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_31` | window | 0 | 3 | `0^inf C> 0 (111)^v1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_32` | window | 0 | 2 | `0^inf C> 0 (111)^v1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 0 R` | `0^inf B> (111)^v1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0 R` |
| `visit_L_33` | window | 0 | 2 | `0^inf C> 0 (111)^v1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_34` | window | 0 | 2 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 0 R` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 0 R` |
| `visit_L_35` | window | 0 | 1 | `0^inf C> 0 (111)^v1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_36` | window | 0 | 2 | `0^inf C> 0 (111)^v1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 0 R` | `0^inf B> (111)^v1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 R` |
| `visit_L_37` | window | 0 | 4 | `0^inf A> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_38` | window | 0 | 3 | `0^inf A> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v2 1 1 1 0 1 1 1 1 1 1 (111)^v4 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 0 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v4 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_39` | window | 0 | 1 | `0^inf A> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 1 0 (111)^v2 1 1 0 1 1 1 1 1 1 (111)^v4 1 1 1 1 1 1 1 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 0 1 1 1 (111)^v2 1 1 1 0 1 1 1 1 1 1 (111)^v4 1 1 1 1 1 1 1 0^inf` |
| `visit_L_40` | window | 0 | 2 | `0^inf A> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_42` | window | 0 | 1 | `0^inf A> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_43` | open | 0 | 3 | `0^inf F> 0 (111)^v1+16 1 0 1 0^inf` | `0^inf A> 1 1 1 1 1 (111)^v1+3 0 1 1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_45` | open | 0 | 3 | `0^inf B> 1 0 (111)^v1+1 1 0^inf` | `0^inf B> 1 1 1 1 1 1 1 (111)^v1 0 1 1 0 1 0^inf` |
| `visit_L_46` | open | 0 | 2 | `0^inf B> 1 0 (111)^v1+2 1 0 1 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v1 0 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_47` | open | 0 | 3 | `0^inf B> 1 0 (111)^v1+2 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v1+2 0 0^inf` |
| `visit_L_48` | open | 0 | 3 | `0^inf B> (111)^v0+2 0 0^inf` | `0^inf C> 0 1 1 (111)^v0 0 1 1 0 1 0^inf` |
| `visit_L_50` | open | 0 | 1 | `0^inf B> 1 0 (111)^v1+2 1 1 0 1 0^inf` | `0^inf B> 1 1 1 1 1 1 1 (111)^v1+1 0 1 1 1 1 1 0^inf` |
| `visit_L_51` | open | 0 | 2 | `0^inf F> 0 (111)^v1+5 1 1 0 1 0^inf` | `0^inf A> 1 1 1 1 1 (111)^v1+2 0 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_52` | window | 0 | 1 | `0^inf B> 1 0 (111)^v1 1 1 1 1 1 1 0 R` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 1 1 1 1 1 0 R` |
| `visit_L_53` | open | 0 | 2 | `0^inf F> 0 (111)^v1+5 1 0^inf` | `0^inf A> 1 1 1 1 1 (111)^v1+2 0 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_56` | window | 0 | 1 | `0^inf B> 1 0 (111)^v1 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_R_57` | window | 0 | 1 | `0^inf 1 B> 0 0^inf` | `0^inf 1 0 1 0 B> 1 0^inf` |
| `visit_L_58` | observed tape | 0 | 1 | `0^inf A> 1 1 0^inf` | `0^inf B> 1 0 1 1 1 1 0^inf` |
| `visit_R_59` | window | 0 | 1 | `0^inf 1 0 1 0 B> 1 0^inf` | `0^inf 1 0 1 0 0 1 0 0 1 E> 1 0^inf` |
| `visit_R_60` | observed tape | 0 | 1 | `0^inf 1 0 1 0 0 1 0 0 1 E> 1 0^inf` | `0^inf 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 1 0 D> 1 0^inf` |
| `visit_R_61` | observed tape | 0 | 1 | `0^inf 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 1 0 D> 1 0^inf` | `0^inf 0 1 0 0 1 0 0 1 1 0 1 0 0 1 0 0 1 0 0 D> 1 0^inf` |
| `visit_L_62` | observed tape | 0 | 1 | `0^inf B> (1)^9 0 (1)^10 0^inf` | `0^inf B> 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 0^inf` |
| `visit_R_63` | open | 0 | 8 | `L (1)^v1+2 0 1 0 0 1 0 0 1 0 0 D> 1 0^inf` | `L (1)^v1+1 0 1 0 0 1 0 0 1 0 0 1 0 B> 0 0^inf` |
| `visit_L_64` | window | 0 | 1 | `0^inf B> 0 (111)^v1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_R_65` | open | 0 | 3 | `0^inf 1 (010)^v1+2 0 D> 1 0^inf` | `0^inf 0 (100)^v1+2 1 0 B> 0 0^inf` |
| `visit_R_66` | open | 0 | 4 | `L 1 1 (010)^v3+2 0 1 1 0 D> 1 0^inf` | `L 1 0 (100)^v3 1 1 0 1 0 0 1 0 0 1 0 0 D> 1 0^inf` |
| `visit_R_67` | window | 0 | 1 | `0^inf 1 0 1 (010)^3*v1+8 1 0 0 1 0 0 1 0 0 1 0 B> 0 0^inf` | `0^inf 1 0 1 (010)^3*v1+2 (001)^9 0 0 1 E> 1 0^inf` |
| `visit_L_68` | observed tape | 0 | 1 | `0^inf B> 1 0 (1)^58 0 (1)^73 0^inf` | `0^inf A> 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1  … 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_69` | observed tape | 0 | 1 | `0^inf A> 1 1 0 R` | `0^inf B> 1 0 1 1 1 1 R` |
| `visit_R_70` | window | 0 | 1 | `0^inf 1 0 1 (010)^3*v1+7 1 0 0 1 0 0 1 0 0 1 0 B> 0 0^inf` | `0^inf 1 0 1 (010)^3*v1+1 (001)^9 0 0 1 E> 1 0^inf` |
| `visit_R_71` | window | 0 | 1 | `L 1 (010)^3*v1+7 1 0 0 1 0 0 1 0 0 1 0 B> 0 0^inf` | `L 1 (010)^3*v1+1 (001)^9 0 0 1 E> 1 0^inf` |
| `visit_R_72` | open | 0 | 1 | `0^inf 1 (010)^v3+2 0 1 1 0 D> 1 0^inf` | `0^inf 0 (100)^v3 1 1 0 1 0 0 1 0 0 1 0 0 D> 1 0^inf` |
| `visit_L_73` | open | 0 | 1 | `0^inf B> (111)^v0+16 0 (1)^10 0^inf` | `0^inf C> 0 1 1 (111)^v0+5 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_R_74` | window | 0 | 1 | `0^inf (010)^3*v1+7 1 0 0 1 0 0 1 0 0 1 0 B> 0 0^inf` | `0^inf (010)^3*v1+1 (001)^9 0 0 1 E> 1 0^inf` |
| `visit_L_75` | window | 0 | 1 | `0^inf B> 1 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_R_76` | open | 0 | 1 | `0^inf 1 0 1 (010)^v3+2 0 1 1 0 D> 1 0^inf` | `0^inf 1 0 0 (100)^v3 1 1 0 1 0 0 1 0 0 1 0 0 D> 1 0^inf` |
| `visit_R_77` | window | 0 | 1 | `0^inf (100)^3*v1+8 1 0 1 0 0 1 0 0 1 0 0 1 0 B> 0 0^inf` | `0^inf (100)^3*v1+3 (010)^9 0 1 E> 1 0^inf` |
| `visit_L_78` | open | 0 | 1 | `0^inf B> 1 0 (111)^v1+5 1 0 (1)^39 0 1 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v1+1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_79` | open | 0 | 1 | `0^inf B> (111)^v0+16 0 (1)^54 0^inf` | `0^inf C> 0 1 1 (111)^v0+8 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 … 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_R_80` | window | 0 | 1 | `0^inf 1 0 1 (010)^3*v1+6 1 0 0 1 0 0 1 0 0 1 0 B> 0 0^inf` | `0^inf 1 0 1 (010)^3*v1 (001)^9 0 0 1 E> 1 0^inf` |
| `visit_L_81` | open | 0 | 1 | `0^inf B> (111)^v0+5 0 1 0^inf` | `0^inf C> 0 1 (111)^v0+2 0 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_R_82` | open | 0 | 1 | `0^inf (010)^v3+2 0 1 1 0 D> 1 0^inf` | `0^inf 1 0 (100)^v3 1 1 0 1 0 0 1 0 0 1 0 0 D> 1 0^inf` |
| `visit_L_83` | open | 0 | 1 | `0^inf C> 0 (111)^v1+16 1 0 (1)^10 0^inf` | `0^inf B> 1 1 1 1 (111)^v1+6 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_R_84` | window | 0 | 1 | `0^inf 1 (010)^3*v1+6 1 0 0 1 0 0 1 0 0 1 0 B> 0 0^inf` | `0^inf 1 (010)^3*v1 (001)^9 0 0 1 E> 1 0^inf` |
| `leg_R_85` | leg | 0 | 1 | `0^inf 0 1 0 0 1 0 0 1 0 1 0 0 1 0 0 1 0 0 1 0 B> 0 0^inf` | `0^inf B> 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 0^inf` |
| `leg_L_86` | leg | 0 | 2 | `0^inf B> 1 0 (111)^v1+2 1 0^inf` | `0^inf 1 0 1 0 (010)^v1+2 0 1 E> 1 0^inf` |
| `leg_R_87` | leg | 0 | 1 | `0^inf 1 (010)^9 0 1 E> 1 0^inf` | `0^inf B> 1 1 1 1 (111)^8 0 1 1 0 1 0^inf` |
| `leg_L_88` | leg | 0 | 3 | `0^inf B> 1 0 (111)^v1+2 0^inf` | `0^inf 1 0 1 0 (010)^v1+2 0 D> 1 0^inf` |
| `leg_R_89` | leg | 0 | 3 | `0^inf (010)^v1+2 B> 0 0^inf` | `0^inf C> 0 1 1 (111)^v1 0 1 1 0 1 0^inf` |
| `leg_L_90` | leg | 0 | 3 | `0^inf F> 0 (111)^v1+2 1 0 1 0^inf` | `0^inf 1 0 1 1 (010)^v1+2 0 1 1 0 D> 1 0^inf` |
| `leg_R_91` | leg | 0 | 1 | `0^inf 1 0 1 (010010010)^v3+2 0 1 0 0 1 0 (001)^9 0 0 1 E> 1 0^inf` | `0^inf A> 1 1 1 1 1 1 1 (111111111)^v3 1 1 1 1 0 1 1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `leg_L_92` | leg | 0 | 1 | `0^inf F> 0 (1)^70 0 (1)^39 0 1 0^inf` | `0^inf 1 0 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 …  1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 B> 1 0^inf` |
| `leg_R_93` | leg | 0 | 2 | `0^inf 1 (010)^v2+2 0 1 E> 1 0^inf` | `0^inf B> 1 1 1 1 (111)^v2+1 0 1 1 0 1 0^inf` |
| `leg_R_94` | leg | 0 | 1 | `0^inf 1 0 1 (010010010)^v3+2 0 1 0 (001)^9 0 0 1 E> 1 0^inf` | `0^inf A> 1 1 1 1 1 1 1 1 (111111111)^v3 0 1 1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `leg_L_95` | leg | 0 | 1 | `0^inf F> 0 (111)^v1+5 0 (1)^39 0 1 0^inf` | `0^inf 1 0 0 (100)^v1+1 1 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 B> 1 0^inf` |
| `leg_R_98` | leg | 0 | 1 | `0^inf 1 0 1 1 (010010010)^v2+2 0 1 0 0 1 0 0 1 E> 1 0^inf` | `0^inf A> 1 1 1 1 1 1 1 (111111111)^v2+1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `leg_L_99` | leg | 0 | 1 | `0^inf F> 0 (111)^v1+2 1 0^inf` | `0^inf 1 0 1 1 (010)^v1+2 0 1 E> 1 0^inf` |
| `leg_R_100` | leg | 0 | 1 | `0^inf 1 0 1 1 (010010010)^v2+2 0 1 0 0 1 E> 1 0^inf` | `0^inf A> 1 1 1 1 1 1 1 1 (111111111)^v2+1 0 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `leg_L_101` | leg | 0 | 1 | `0^inf B> 1 0 (111)^v1+2 1 0 1 0^inf` | `0^inf 1 0 1 0 (010)^v1+2 0 1 1 0 D> 1 0^inf` |
| `leg_R_102` | leg | 0 | 1 | `0^inf (010010010)^v3+2 0 1 0 (001)^9 0 0 1 E> 1 0^inf` | `0^inf C> 0 1 1 1 (111111111)^v3 1 1 1 1 1 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `leg_L_103` | leg | 0 | 1 | `0^inf F> 0 (111)^v1+2 0 1 0^inf` | `0^inf 1 0 1 0 (100)^v1+2 1 1 0 D> 1 0^inf` |
| `leg_R_108` | leg | 0 | 1 | `0^inf 1 (010010010)^v3+2 (001)^9 0 0 1 E> 1 0^inf` | `0^inf B> 1 1 1 1 1 (111111111)^v3 1 1 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `leg_L_109` | leg | 0 | 2 | `0^inf F> 0 (111)^v1+5 1 0 (1)^39 0 1 0^inf` | `0^inf 1 0 1 0 (100)^v1+1 1 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 B> 1 0^inf` |

## Visits not covered

- 7 visits and 2 chains whose rule was left out for size (above).
- Right end, steps 6,142 to 8,119, `101 (010)^19 0 (1)^2 (010)^18 1` to `1 (010)^20 0 (1)^2 (010)^24 01`: chain of 14 visits to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 8,270 to 14,225, `1 (010)^21 (100)^25` to `1 (010)^48 01`: chain of 2 visits to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 102,423 to 162,094, `(100)^143 (1)^2 (010)^18 1` to `1 (010)^184 0 (1)^2 (010)^24 01`: chain of 138 visits to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 162,245 to 251,824, `1 (010)^185 (100)^25` to `101 (010)^218 0 (1)^2 (010)^46 1`: chain of 164 visits to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 251,824 to 259,845, `101 (010)^218 0 (1)^2 (010)^46 1` to `(100)^204 (1)^2 (010)^61 0 (1)^2`: inner loop: 8,021 steps with no visit to either end in between; a block is worked off by a number of round trips that grows with it, which needs an iterated rule.
- Right end, steps 259,845 to 272,495, `(100)^204 (1)^2 (010)^61 0 (1)^2` to `(100)^182 (1)^2 (010)^83 0 (1)^2 01`: inner loop: 12,650 steps with no visit to either end in between; a block is worked off by a number of round trips that grows with it, which needs an iterated rule.
- Left end, steps 249,699 to 320,152, `0 (1)^654 0 (1)^138` to `(1)^373 0 (1)^432 01`: chain of 6 visits to the other end, one of which is itself uncovered.
- Left end, steps 320,152 to 384,223, `(1)^373 0 (1)^432 01` to `(1)^229 0 (1)^2 0 (1)^578`: inner loop: 64,071 steps with no visit to either end in between; a block is worked off by a number of round trips that grows with it, which needs an iterated rule.
- Right end, steps 273,351 to 403,759, `(100)^182 1 (010)^76 (001)^9 00 (1)^2` to `(010)^103 0 (1)^2 (010)^192 0 (1)^2`: chain of 79 visits to the other end, one of which is itself uncovered.
- Left end, steps 402,867 to 516,721, `(1)^312 0 (1)^578` to `0 (1)^118 0 (1)^771 01`: chain of 1 visit to the other end whose leg back is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 516,721 to 659,725, `0 (1)^118 0 (1)^771 01` to `(1)^413 0 (1)^481`: inner loop: 143,004 steps with no visit to either end in between; a block is worked off by a number of round trips that grows with it, which needs an iterated rule.
- Right end, steps 403,759 to 719,149, `(010)^103 0 (1)^2 (010)^192 0 (1)^2` to `10 (1)^2 (010)^344 0 (1)^2`: chain of 140 visits to the other end, one of which is itself uncovered.
- Right end, steps 14,799,351 to 45,800,164, `(010)^1932 0 (1)^2 (010)^18 1` to `1 (010)^3452 01`: chain of 4,495 visits to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).
- Right end, steps 458,250,194 to 813,940,523, `101 (010)^10891 0 (1)^2 (010)^18 1` to `1 (010)^14516 0 (1)^2 (010)^24 01`: chain of 10,886 visits to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).

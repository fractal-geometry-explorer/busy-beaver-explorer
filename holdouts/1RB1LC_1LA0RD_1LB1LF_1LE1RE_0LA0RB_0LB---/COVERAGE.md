# Coverage pass: `1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---`

Written by `tools/ruledraft/coverreport.py` from the run of `tools/ruledraft/cover.py` on 23 December 2026 (item 17 of the 23 December brainstorm). The rules are the theorems of [`lean/VisitRules.lean`](lean/VisitRules.lean); which rule applies to which visit of the run is computed, not proved.

**The batch's window** (the last 20,000 visits of 10^9 steps): its 6 rules covered 19,989 of 19,998 pairs of consecutive visits to the same end; 9 were left. Now 19,997 are covered by one rule each, 1 by a chain of rules, and 0 are not covered.

**The whole run** (every visit from blank tape to 10^9 steps): 45,806 pairs. 45,780 are instances of one `visit_` rule. 21 more are chains: the leg to the other end, 43,180 visits there that are each an instance of a rule, and the leg back. **5 are not covered** (listed below).

**Rules:** 117 (6 batch, 45 window, 25 open, 2 iterated, 7 observed tape, 32 leg). Lean compiles the file.

- *batch*: found by the batch decode pass (at least three visits, exponents change by constants).
- *window*: the same kind of rule for a visit seen once or twice.
- *open*: the end is what the symbolic run reaches, so new exponents are sums and multiples of old ones (a phase change).
- *iterated*: an open rule whose run goes through an inner loop: one round is proved for all block sizes, `k` rounds by induction on `k`, and the rule uses as many rounds as the shrinking block allows.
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
| `visit_L_10` | open | 1 | 2 | `0^inf F> 0 (111)^v1+16 1 0 (1)^39 0 1 0^inf` | `0^inf A> 1 1 1 1 1 (111)^v1+4 0 1 1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 … 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_11` | window | 1 | 2 | `0^inf A> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v2 1 1 1 0 1 1 1 1 1 1 (111)^v4 1 1 1 1 1 1 1 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 0 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v4 1 1 1 1 1 1 1 0^inf` |
| `visit_L_12` | observed tape | 1 | 14 | `0^inf C> 0 1 1 0 R` | `0^inf B> 1 0 1 1 1 1 R` |
| `visit_L_13` | open | 1 | 2 | `0^inf B> 1 0 (111)^v1+40 1 0 (1)^73 0^inf` | `0^inf B> 1 1 1 1 1 1 1 (111)^v1+18 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1  … 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_R_14` | open | 1 | 3 | `L (1)^v2+2 (010)^v1+2 0 D> 1 0^inf` | `L (1)^v2+1 0 (100)^v1+2 1 0 B> 0 0^inf` |
| `leg_R_15` | leg | 1 | 2 | `0^inf 1 0 1 (010)^6*v4+6*v1+13 0 1 1 (010)^12*v1+18 B> 1 0^inf` | `0^inf A> 1 1 1 1 1 (111)^2*v1+6*v4+5 0 1 1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 (1)^48*v1+51 0^inf` |
| `leg_L_16` | leg | 1 | 3 | `0^inf B> 1 0 (111)^v1+2 1 0 (111)^v3+2 1 0^inf` | `0^inf 1 0 1 0 (010)^v1+2 0 1 1 (010)^v3+2 0 D> 1 0^inf` |
| `visit_L_17` | window | 0 | 1,964 | `0^inf B> (111)^v0 1 1 1 1 1 1 1 0 (111)^v2 1 1 0 1 0^inf` | `0^inf C> 0 (111)^v0 1 1 0 (111)^v2 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_18` | window | 0 | 537 | `0^inf B> (111)^v0 1 1 1 1 1 1 1 0 (111)^v2 1 1 1 1 1 1 0^inf` | `0^inf C> 0 (111)^v0 1 1 0 (111)^v2 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_19` | window | 0 | 541 | `0^inf B> (111)^v0 1 1 1 1 1 1 1 0 (111)^v2 1 1 1 1 1 1 1 1 0^inf` | `0^inf C> 0 (111)^v0 1 1 0 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_20` | window | 0 | 1,962 | `0^inf B> (111)^v0 1 1 1 1 1 1 1 0 (111)^v2 1 1 1 1 1 1 1 0 1 0^inf` | `0^inf C> 0 (111)^v0 1 1 0 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_21` | window | 0 | 1,961 | `0^inf B> (111)^v0 1 1 1 1 1 1 1 0 (111)^v2 1 1 1 1 1 1 0 1 0^inf` | `0^inf C> 0 (111)^v0 1 1 0 (111)^v2 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_22` | window | 0 | 540 | `0^inf B> (111)^v0 1 1 1 1 1 1 1 0 (111)^v2 1 1 1 1 1 1 1 0^inf` | `0^inf C> 0 (111)^v0 1 1 0 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_23` | window | 0 | 1 | `0^inf B> (111)^v0 1 1 1 1 1 1 1 0 (111)^v2 1 1 1 1 1 0^inf` | `0^inf C> 0 (111)^v0 1 1 0 (111)^v2 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_24` | window | 0 | 537 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_25` | window | 0 | 1,960 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_26` | window | 0 | 1,958 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_27` | window | 0 | 1,959 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_28` | window | 0 | 2 | `0^inf C> 0 (111)^v1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_29` | window | 0 | 540 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_30` | window | 0 | 536 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_31` | window | 0 | 3 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 0 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_32` | window | 0 | 3 | `0^inf C> 0 (111)^v1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_33` | window | 0 | 2 | `0^inf C> 0 (111)^v1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 0 R` | `0^inf B> (111)^v1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0 R` |
| `visit_L_34` | window | 0 | 2 | `0^inf C> 0 (111)^v1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_35` | window | 0 | 2 | `0^inf C> 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 0 R` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 0 R` |
| `visit_L_36` | window | 0 | 1 | `0^inf C> 0 (111)^v1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_37` | window | 0 | 2 | `0^inf C> 0 (111)^v1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 0 R` | `0^inf B> (111)^v1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 R` |
| `visit_L_38` | window | 0 | 4 | `0^inf A> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_39` | window | 0 | 3 | `0^inf A> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v2 1 1 1 0 1 1 1 1 1 1 (111)^v4 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 0 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v4 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_40` | window | 0 | 1 | `0^inf A> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 1 0 (111)^v2 1 1 0 1 1 1 1 1 1 (111)^v4 1 1 1 1 1 1 1 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 0 1 1 1 (111)^v2 1 1 1 0 1 1 1 1 1 1 (111)^v4 1 1 1 1 1 1 1 0^inf` |
| `visit_L_41` | window | 0 | 2 | `0^inf A> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 1 0 1 1 1 (111)^v2 1 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_42` | window | 0 | 1 | `0^inf A> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 1 0 (111)^v2 1 1 0 1 1 1 1 1 1 (111)^v4 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 0 1 1 1 (111)^v2 1 1 1 0 1 1 1 1 1 1 (111)^v4 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_43` | window | 0 | 1 | `0^inf A> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v0 1 1 1 1 1 1 1 0 1 1 1 1 1 1 (111)^v2 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_44` | open | 0 | 3 | `0^inf F> 0 (111)^v1+16 1 0 1 0^inf` | `0^inf A> 1 1 1 1 1 (111)^v1+3 0 1 1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_45` | open | 0 | 1 | `0^inf F> 0 (111)^v1+16 0 1 0^inf` | `0^inf A> 1 1 1 1 1 (111)^v1+4 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_46` | open | 0 | 3 | `0^inf B> 1 0 (111)^v1+1 1 0^inf` | `0^inf B> 1 1 1 1 1 1 1 (111)^v1 0 1 1 0 1 0^inf` |
| `visit_L_47` | open | 0 | 2 | `0^inf B> 1 0 (111)^v1+2 1 0 1 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v1 0 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_48` | open | 0 | 3 | `0^inf B> 1 0 (111)^v1+2 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v1+2 0 0^inf` |
| `visit_L_49` | open | 0 | 3 | `0^inf B> (111)^v0+2 0 0^inf` | `0^inf C> 0 1 1 (111)^v0 0 1 1 0 1 0^inf` |
| `visit_L_50` | open | 0 | 1 | `0^inf F> 0 (111)^v1+16 0 (1)^39 0 1 0^inf` | `0^inf A> 1 1 1 1 1 (111)^v1+5 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 … 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_51` | open | 0 | 1 | `0^inf B> 1 0 (111)^v1+2 1 1 0 1 0^inf` | `0^inf B> 1 1 1 1 1 1 1 (111)^v1+1 0 1 1 1 1 1 0^inf` |
| `visit_L_52` | open | 0 | 2 | `0^inf F> 0 (111)^v1+5 1 1 0 1 0^inf` | `0^inf A> 1 1 1 1 1 (111)^v1+2 0 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_53` | window | 0 | 1 | `0^inf B> 1 0 (111)^v1 1 1 1 1 1 1 0 R` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 1 1 1 1 1 0 R` |
| `visit_L_54` | open | 0 | 2 | `0^inf F> 0 (111)^v1+5 1 0^inf` | `0^inf A> 1 1 1 1 1 (111)^v1+2 0 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_55` | window | 0 | 1 | `0^inf F> 0 (111111)^v1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` | `0^inf A> (111111)^v1 1 1 1 1 1 1 1 1 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_56` | window | 0 | 1 | `0^inf F> 0 (111111)^v1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` | `0^inf A> (111111)^v1 1 1 1 1 1 1 1 1 0 (111111)^v3 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_L_57` | window | 0 | 1 | `0^inf B> 1 0 (111)^v1 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_R_58` | window | 0 | 1 | `0^inf 1 B> 0 0^inf` | `0^inf 1 0 1 0 B> 1 0^inf` |
| `visit_L_59` | observed tape | 0 | 1 | `0^inf A> 1 1 0^inf` | `0^inf B> 1 0 1 1 1 1 0^inf` |
| `visit_R_60` | window | 0 | 1 | `0^inf 1 0 1 0 B> 1 0^inf` | `0^inf 1 0 1 0 0 1 0 0 1 E> 1 0^inf` |
| `visit_R_61` | observed tape | 0 | 1 | `0^inf 1 0 1 0 0 1 0 0 1 E> 1 0^inf` | `0^inf 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 1 0 D> 1 0^inf` |
| `visit_R_62` | observed tape | 0 | 1 | `0^inf 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 1 0 D> 1 0^inf` | `0^inf 0 1 0 0 1 0 0 1 1 0 1 0 0 1 0 0 1 0 0 D> 1 0^inf` |
| `visit_L_63` | observed tape | 0 | 1 | `0^inf B> (1)^9 0 (1)^10 0^inf` | `0^inf B> 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 0^inf` |
| `visit_R_64` | open | 0 | 8 | `L (1)^v1+2 0 1 0 0 1 0 0 1 0 0 D> 1 0^inf` | `L (1)^v1+1 0 1 0 0 1 0 0 1 0 0 1 0 B> 0 0^inf` |
| `visit_L_65` | window | 0 | 1 | `0^inf B> 0 (111)^v1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_R_66` | open | 0 | 3 | `0^inf 1 (010)^v1+2 0 D> 1 0^inf` | `0^inf 0 (100)^v1+2 1 0 B> 0 0^inf` |
| `visit_R_67` | open | 0 | 4 | `L 1 1 (010)^v3+2 0 1 1 0 D> 1 0^inf` | `L 1 0 (100)^v3 1 1 0 1 0 0 1 0 0 1 0 0 D> 1 0^inf` |
| `visit_R_68` | window | 0 | 1 | `0^inf 1 0 1 (010)^3*v1+8 1 0 0 1 0 0 1 0 0 1 0 B> 0 0^inf` | `0^inf 1 0 1 (010)^3*v1+2 (001)^9 0 0 1 E> 1 0^inf` |
| `visit_L_69` | observed tape | 0 | 1 | `0^inf B> 1 0 (1)^58 0 (1)^73 0^inf` | `0^inf A> 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1  … 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_70` | observed tape | 0 | 1 | `0^inf A> 1 1 0 R` | `0^inf B> 1 0 1 1 1 1 R` |
| `visit_R_71` | window | 0 | 1 | `0^inf 1 0 1 (010)^3*v1+7 1 0 0 1 0 0 1 0 0 1 0 B> 0 0^inf` | `0^inf 1 0 1 (010)^3*v1+1 (001)^9 0 0 1 E> 1 0^inf` |
| `visit_R_72` | iterated | 0 | 1 | `0^inf 1 0 1 (010)^12*v4+12*v1+26 0 1 1 (010)^12*v1+46 B> 1 0^inf` | `0^inf 1 0 0 (100)^8*v1+12*v4+11 1 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 (010)^16*v1+52 0 1 E> 1 0^inf` |
| `visit_R_73` | iterated | 0 | 1 | `0^inf (100)^12*v4+24 1 1 (010)^61 0 1 E> 1 0^inf` | `0^inf (100)^12*v4+2 1 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 (100)^73 1 1 0 D> 1 0^inf` |
| `visit_R_74` | window | 0 | 1 | `L 1 (010)^3*v1+7 1 0 0 1 0 0 1 0 0 1 0 B> 0 0^inf` | `L 1 (010)^3*v1+1 (001)^9 0 0 1 E> 1 0^inf` |
| `visit_R_75` | open | 0 | 1 | `0^inf 1 (010)^v3+2 0 1 1 0 D> 1 0^inf` | `0^inf 0 (100)^v3 1 1 0 1 0 0 1 0 0 1 0 0 D> 1 0^inf` |
| `visit_L_76` | open | 0 | 1 | `0^inf B> (111)^v0+16 0 (1)^10 0^inf` | `0^inf C> 0 1 1 (111)^v0+5 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_R_77` | window | 0 | 1 | `0^inf (010)^3*v1+7 1 0 0 1 0 0 1 0 0 1 0 B> 0 0^inf` | `0^inf (010)^3*v1+1 (001)^9 0 0 1 E> 1 0^inf` |
| `visit_L_78` | window | 0 | 1 | `0^inf B> 1 0 (111)^v1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 0 1 0^inf` | `0^inf B> (111)^v1 1 1 1 1 1 1 1 1 1 1 0 (111)^v3 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_R_79` | open | 0 | 1 | `0^inf 1 0 1 (010)^v3+2 0 1 1 0 D> 1 0^inf` | `0^inf 1 0 0 (100)^v3 1 1 0 1 0 0 1 0 0 1 0 0 D> 1 0^inf` |
| `visit_R_80` | window | 0 | 1 | `0^inf (100)^3*v1+8 1 0 1 0 0 1 0 0 1 0 0 1 0 B> 0 0^inf` | `0^inf (100)^3*v1+3 (010)^9 0 1 E> 1 0^inf` |
| `visit_L_81` | open | 0 | 1 | `0^inf B> 1 0 (111)^v1+5 1 0 (1)^39 0 1 0^inf` | `0^inf B> 1 1 1 1 1 1 (111)^v1+1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_L_82` | open | 0 | 1 | `0^inf B> (111)^v0+16 0 (1)^54 0^inf` | `0^inf C> 0 1 1 (111)^v0+8 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 … 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_R_83` | window | 0 | 1 | `0^inf 1 0 1 (010)^3*v1+6 1 0 0 1 0 0 1 0 0 1 0 B> 0 0^inf` | `0^inf 1 0 1 (010)^3*v1 (001)^9 0 0 1 E> 1 0^inf` |
| `visit_L_84` | open | 0 | 1 | `0^inf B> (111)^v0+5 0 1 0^inf` | `0^inf C> 0 1 (111)^v0+2 0 1 1 1 1 1 1 1 1 1 1 0^inf` |
| `visit_R_85` | open | 0 | 1 | `0^inf (010)^v3+2 0 1 1 0 D> 1 0^inf` | `0^inf 1 0 (100)^v3 1 1 0 1 0 0 1 0 0 1 0 0 D> 1 0^inf` |
| `visit_L_86` | open | 0 | 1 | `0^inf C> 0 (111)^v1+16 1 0 (1)^10 0^inf` | `0^inf B> 1 1 1 1 (111)^v1+6 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `visit_R_87` | window | 0 | 1 | `0^inf 1 (010)^3*v1+6 1 0 0 1 0 0 1 0 0 1 0 B> 0 0^inf` | `0^inf 1 (010)^3*v1 (001)^9 0 0 1 E> 1 0^inf` |
| `leg_R_88` | leg | 0 | 1 | `0^inf 0 1 0 0 1 0 0 1 0 1 0 0 1 0 0 1 0 0 1 0 B> 0 0^inf` | `0^inf B> 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 0^inf` |
| `leg_L_89` | leg | 0 | 2 | `0^inf B> 1 0 (111)^v1+2 1 0^inf` | `0^inf 1 0 1 0 (010)^v1+2 0 1 E> 1 0^inf` |
| `leg_R_90` | leg | 0 | 1 | `0^inf 1 (010)^9 0 1 E> 1 0^inf` | `0^inf B> 1 1 1 1 (111)^8 0 1 1 0 1 0^inf` |
| `leg_L_91` | leg | 0 | 3 | `0^inf B> 1 0 (111)^v1+2 0^inf` | `0^inf 1 0 1 0 (010)^v1+2 0 D> 1 0^inf` |
| `leg_R_92` | leg | 0 | 3 | `0^inf (010)^v1+2 B> 0 0^inf` | `0^inf C> 0 1 1 (111)^v1 0 1 1 0 1 0^inf` |
| `leg_L_93` | leg | 0 | 3 | `0^inf F> 0 (111)^v1+2 1 0 1 0^inf` | `0^inf 1 0 1 1 (010)^v1+2 0 1 1 0 D> 1 0^inf` |
| `leg_R_94` | leg | 0 | 1 | `0^inf 1 0 1 (010010010)^v3+2 0 1 0 0 1 0 (001)^9 0 0 1 E> 1 0^inf` | `0^inf A> 1 1 1 1 1 1 1 (111111111)^v3 1 1 1 1 0 1 1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `leg_L_95` | leg | 0 | 1 | `0^inf F> 0 (1)^70 0 (1)^39 0 1 0^inf` | `0^inf 1 0 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 …  1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 B> 1 0^inf` |
| `leg_R_96` | leg | 0 | 1 | `0^inf 1 (010)^21 (100)^24 1 0 B> 0 0^inf` | `0^inf A> 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 (1)^111 0^inf` |
| `leg_R_97` | leg | 0 | 2 | `0^inf 1 (010)^v2+2 0 1 E> 1 0^inf` | `0^inf B> 1 1 1 1 (111)^v2+1 0 1 1 0 1 0^inf` |
| `leg_R_98` | leg | 0 | 1 | `0^inf 1 0 1 (010010010)^v3+2 0 1 0 (001)^9 0 0 1 E> 1 0^inf` | `0^inf A> 1 1 1 1 1 1 1 1 (111111111)^v3 0 1 1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `leg_L_99` | leg | 0 | 1 | `0^inf F> 0 (111)^v1+5 0 (1)^39 0 1 0^inf` | `0^inf 1 0 0 (100)^v1+1 1 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 B> 1 0^inf` |
| `leg_R_100` | leg | 0 | 1 | `0^inf (100)^3*v3+6*v1+8 1 1 (010)^12*v1+18 B> 1 0^inf` | `0^inf A> 1 1 (111)^2*v1+3*v3+1 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 (1)^48*v1+51 0^inf` |
| `leg_R_101` | leg | 0 | 1 | `0^inf 1 (010)^12*v1+29 (100)^24 1 0 B> 0 0^inf` | `0^inf B> 1 1 1 1 (111)^12*v1+6 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 (1)^111 0^inf` |
| `leg_L_102` | leg | 0 | 1 | `0^inf F> 0 (111)^v1+2 0 (111)^v3+2 0^inf` | `0^inf 1 0 1 0 (100)^v1+2 1 1 (010)^v3+2 B> 1 0^inf` |
| `leg_R_103` | leg | 0 | 1 | `0^inf (100)^12*v5+98 1 (010)^76 (001)^9 0 0 1 E> 1 0^inf` | `0^inf A> 1 (111)^12*v5+40 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 (1)^411 0 1 0^inf` |
| `leg_L_104` | leg | 0 | 1 | `0^inf B> (111)^v0+2 0 (111)^v2+2 1 1 0^inf` | `0^inf (010)^v0+1 0 1 1 (010)^v2+2 0 1 E> 1 0^inf` |
| `leg_R_105` | leg | 0 | 1 | `0^inf 1 0 1 1 (010010010)^v2+2 0 1 0 0 1 0 0 1 E> 1 0^inf` | `0^inf A> 1 1 1 1 1 1 1 (111111111)^v2+1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `leg_L_106` | leg | 0 | 1 | `0^inf F> 0 (111)^v1+2 1 0^inf` | `0^inf 1 0 1 1 (010)^v1+2 0 1 E> 1 0^inf` |
| `leg_R_107` | leg | 0 | 1 | `0^inf 1 0 1 1 (010010010)^v2+2 0 1 0 0 1 E> 1 0^inf` | `0^inf A> 1 1 1 1 1 1 1 1 (111111111)^v2+1 0 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `leg_L_108` | leg | 0 | 1 | `0^inf B> 1 0 (111)^v1+2 1 0 1 0^inf` | `0^inf 1 0 1 0 (010)^v1+2 0 1 1 0 D> 1 0^inf` |
| `leg_R_109` | leg | 0 | 1 | `0^inf (010010010)^v3+2 0 1 0 (001)^9 0 0 1 E> 1 0^inf` | `0^inf C> 0 1 1 1 (111111111)^v3 1 1 1 1 1 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `leg_L_110` | leg | 0 | 1 | `0^inf F> 0 (111)^v1+2 0 1 0^inf` | `0^inf 1 0 1 0 (100)^v1+2 1 1 0 D> 1 0^inf` |
| `leg_R_111` | leg | 0 | 1 | `0^inf (100100100)^v3+2 (010)^9 0 1 E> 1 0^inf` | `0^inf A> 1 1 1 1 (111111111)^v3 1 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `leg_L_112` | leg | 0 | 1 | `0^inf B> (111)^v0+2 0 (111)^v2+2 0^inf` | `0^inf (010)^v0+1 0 1 1 (010)^v2+2 B> 1 0^inf` |
| `leg_R_113` | leg | 0 | 1 | `0^inf (010)^6*v4+6*v1+12 0 1 1 (010)^12*v1+18 B> 1 0^inf` | `0^inf C> 0 1 1 (111)^2*v1+6*v4+5 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 (1)^48*v1+51 0^inf` |
| `leg_R_114` | leg | 0 | 1 | `0^inf 1 0 1 (010010010)^v3+2 (001)^9 0 0 1 E> 1 0^inf` | `0^inf A> 1 1 1 1 1 (111111111)^v3 0 1 1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `leg_L_115` | leg | 0 | 1 | `0^inf B> (111)^v0+2 0 1 0^inf` | `0^inf (010)^v0+1 0 1 1 0 D> 1 0^inf` |
| `leg_R_116` | leg | 0 | 1 | `0^inf 1 (010010010)^v3+2 (001)^9 0 0 1 E> 1 0^inf` | `0^inf B> 1 1 1 1 1 (111111111)^v3 1 1 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 0^inf` |
| `leg_L_117` | leg | 0 | 2 | `0^inf F> 0 (111)^v1+5 1 0 (1)^39 0 1 0^inf` | `0^inf 1 0 1 0 (100)^v1+1 1 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 B> 1 0^inf` |

## Visits not covered

- Left end, steps 320,152 to 384,223, `(1)^373 0 (1)^432 01` to `(1)^229 0 (1)^2 0 (1)^578`: inner loop: 64,071 steps with no visit to either end in between; a block is worked off by a number of round trips that grows with it, which needs an iterated rule.
- Right end, steps 273,351 to 403,759, `(100)^182 1 (010)^76 (001)^9 00 (1)^2` to `(010)^103 0 (1)^2 (010)^192 0 (1)^2`: chain of 79 visits to the other end, one of which is itself uncovered.
- Left end, steps 402,867 to 516,721, `(1)^312 0 (1)^578` to `0 (1)^118 0 (1)^771 01`: chain of 1 visit to the other end whose leg back is not proved (an inner loop, or a proof over the size cap).
- Left end, steps 516,721 to 659,725, `0 (1)^118 0 (1)^771 01` to `(1)^413 0 (1)^481`: iterated, blocks under 12 fixed: coupling of block 3 does no … 00 fixed: coupling of block 3 does not fit the observed tape.
- Right end, steps 403,759 to 719,149, `(010)^103 0 (1)^2 (010)^192 0 (1)^2` to `10 (1)^2 (010)^344 0 (1)^2`: chain of 140 visits to the other end, one of which is itself uncovered.

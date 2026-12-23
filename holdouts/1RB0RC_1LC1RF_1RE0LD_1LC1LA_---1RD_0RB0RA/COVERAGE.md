# Coverage pass: `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA`

Written by `tools/ruledraft/coverreport.py` from the run of `tools/ruledraft/cover.py` on 23 December 2026 (item 17 of the 23 December brainstorm). The rules are the theorems of [`lean/VisitRules.lean`](lean/VisitRules.lean); which rule applies to which visit of the run is computed, not proved.

**The batch's window** (the last 20,000 visits of 10^9 steps): its 4 rules covered 19,545 of 19,998 pairs of consecutive visits to the same end; 453 were left. Now 19,956 are covered by one rule each, 1 by a chain of rules, and 41 are not covered.

**The whole run** (every visit from blank tape to 10^9 steps): 43,076 pairs. 42,768 are instances of one `visit_` rule. 16 more are chains: the leg to the other end, 34,420 visits there that are each an instance of a rule, and the leg back. **292 are not covered** (listed below).

**Left out for size.** The search found 269 more rules, nearly all used for a single visit and together 13.6 MB of proof. They are not in the Lean file (which is held under 1.0 MB to keep the repository and Lean's memory use small) and were not compiled, so the 264 visits and 21 chains that depend on them are counted above as not covered.

**Rules:** 80 (4 batch, 25 window, 28 open, 23 leg). Lean compiles the file.

- *batch*: found by the batch decode pass (at least three visits, exponents change by constants).
- *window*: the same kind of rule for a visit seen once or twice.
- *open*: the end is what the symbolic run reaches, so new exponents are sums and multiples of old ones (a phase change).
- *iterated*: an open rule whose run goes through an inner loop: one round is proved for all block sizes, `k` rounds by induction on `k`, and the rule uses as many rounds as the shrinking block allows.
- *observed tape*: no variable at all: the run from this one tape, checked by Lean's kernel. It covers its visit and generalises nothing.
- *leg*: from a visit to one end to the next visit to the other end; used in chains.

## The rules

| rule | kind | visits in the batch window | visits in the whole run | from | to |
|---|---|---|---|---|---|
| `visit_L_1` | batch | 9,563 | 9,563 | `0^inf D> (10)^v0+2 1 1 0 (010)^v2+2 (10)^v3+2 (010)^v4+2 (10)^v5+2 0 (10)^v7+2 1 0^inf` | `0^inf D> (10)^v0+4 1 1 0 (010)^v2+1 (10)^v3+2 (010)^v4+2 (10)^v5+2 0 (10)^v7+2 1 0^inf` |
| `visit_L_2` | batch | 5,431 | 7,169 | `0^inf D> (10)^v0+2 1 1 0 (010)^v2+2 (10)^v3+2 (010)^v4+2 (10)^v5+2 (010)^v6+2 1 0^inf` | `0^inf D> (10)^v0+4 1 1 0 (010)^v2+1 (10)^v3+2 (010)^v4+2 (10)^v5+2 (010)^v6+2 1 0^inf` |
| `visit_L_3` | batch | 4,335 | 4,335 | `0^inf D> (10)^v0+2 1 1 0 (010)^v2+2 (10)^v3+2 (010)^v4+2 (10)^v5+2 (010)^v6+2 1 1 0 (010)^v8+2 (10)^v9+2 1 0^inf` | `0^inf D> (10)^v0+4 1 1 0 (010)^v2+1 (10)^v3+2 (010)^v4+2 (10)^v5+2 (010)^v6+2 1 1 0 (010)^v8+2 (10)^v9+2 1 0^inf` |
| `visit_L_4` | batch | 216 | 257 | `0^inf C> 1 1 0 0 (10)^v1+2 R` | `0^inf D> 1 0 1 0 1 0 1 (10)^v1+2 R` |
| `visit_L_5` | open | 102 | 102 | `0^inf D> 1 0 1 0 1 0 1 1 0 1 0 1 0 0 1 0 0 1 0 R` | `0^inf C> 1 1 0 0 1 0 1 0 1 0 1 0 1 0 0 1 0 1 1 0 R` |
| `visit_L_6` | open | 101 | 101 | `0^inf D> (101010)^v0+1 1 0 1 0 (010010)^v1+1 1 1 0 1 1 0 (010)^v3+2 R` | `0^inf C> 1 1 0 0 1 0 1 (010101)^v0 0 1 (001001)^v1+1 0 1 0 1 0 1 0 1 0 1 0 1 1 0 (010)^v3 R` |
| `visit_L_10` | open | 96 | 96 | `0^inf D> 1 0 1 0 1 0 1 1 0 1 0 1 0 1 0 1 0 0 1 0 1 (10)^6 1 1 0 0 1 0 (010010)^v6+2 (10)^v7+2 1 1 0 (010)^v9+2 R` | `0^inf D> 1 0 1 0 1 0 1 0 1 0 0 1 0 0 1 0 1 1 0 1 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 (001001)^v6+2 0 1 0 1 0 (10)^v7+2 1 0 1 1 0 (010)^v9+1 R` |
| `visit_L_11` | open | 48 | 170 | `0^inf D> 1 0 1 0 (010)^v1+2 R` | `0^inf A> 1 1 0 1 0 0 1 0 1 1 0 (010)^v1 R` |
| `visit_L_12` | open | 21 | 42 | `0^inf A> 1 1 0 1 0 0 1 0 1 1 0 (010010)^v3+2 (10)^v4+2 1 1 0 (010)^v6+2 R` | `0^inf D> 1 0 1 0 0 1 0 0 1 0 1 1 0 0 1 (001001)^v3+1 0 1 0 1 0 (10)^v4+2 1 0 1 1 0 (010)^v6+1 R` |
| `visit_L_13` | open | 21 | 42 | `0^inf A> 1 1 0 1 0 0 1 0 1 1 0 1 1 0 0 1 0 (010010)^v3+2 (10)^v4+2 1 1 0 (010)^v6+2 R` | `0^inf D> 1 0 1 0 0 1 0 0 1 0 0 1 0 0 1 (001001)^v3+2 0 1 0 1 0 (10)^v4+2 1 0 1 1 0 (010)^v6+1 R` |
| `visit_L_15` | open | 7 | 30 | `0^inf D> (1010)^v0+1 1 0 (010010)^v1+1 (10)^v2+2 1 1 0 (010)^v4+2 R` | `0^inf D> 1 0 1 0 (1010)^v0 0 1 0 0 1 (001001)^v1 0 1 0 1 0 (10)^v2+2 1 0 1 1 0 (010)^v4+1 R` |
| `visit_L_19` | open | 1 | 2 | `0^inf D> (101010)^v0+2 1 0 1 0 (010010)^v1+2 (10)^v2+2 1 1 0 (010)^v4+2 R` | `0^inf D> 1 0 1 0 1 0 1 (010101)^v0+1 (001001)^v1+2 0 1 0 1 0 (10)^v2+2 1 0 1 1 0 (010)^v4+1 R` |
| `visit_L_24` | window | 2 | 20 | `0^inf D> (10)^v0+2 1 1 0 0 (10)^v2+2 R` | `0^inf D> (10)^v0+4 1 (10)^v2+2 R` |
| `visit_L_25` | open | 2 | 5 | `0^inf D> (10)^v0+2 0 (101010)^v2+2 (010)^v3+2 R` | `0^inf C> 1 1 0 (01)^v0 0 1 0 0 1 0 0 (100100)^v2+1 1 0 1 1 0 (010)^v3+1 R` |
| `visit_L_26` | window | 2 | 8 | `0^inf C> 1 1 0 (010)^v1+2 (10)^v2+2 R` | `0^inf D> 1 0 1 0 1 0 1 1 0 (010)^v1+1 (10)^v2+2 R` |
| `visit_R_27` | window | 2 | 7 | `L (10)^v1+2 1 1 1 1 1 1 1 1 1 0 1 1 1 D> 1 0^inf` | `L (10)^v1+2 1 1 1 1 1 1 1 1 1 1 1 0 1 F> 0 0^inf` |
| `visit_L_32` | open | 1 | 2 | `0^inf D> 1 0 1 0 1 0 1 1 0 1 0 1 0 1 0 1 0 (010010)^v3+2 1 1 0 (010)^v5+2 R` | `0^inf C> 1 1 0 0 1 0 1 0 1 0 1 (001001)^v3+2 0 1 0 1 0 1 0 1 0 1 0 1 0 1 1 0 (010)^v5 R` |
| `visit_L_33` | open | 1 | 2 | `0^inf D> 1 0 1 0 1 0 1 1 0 1 0 1 0 1 0 (010010)^v3+2 (10)^6 1 1 0 (010)^v6+2 R` | `0^inf D> 1 0 1 0 1 0 1 0 1 0 0 1 0 0 1 0 1 1 (001001)^v3+1 0 1 0 1 0 (10)^6 1 0 1 1 0 (010)^v6+1 R` |
| `visit_L_35` | open | 1 | 2 | `0^inf A> 1 1 0 1 0 0 1 0 1 1 0 (010010)^v3+2 (10)^v4+2 1 1 0 0 R` | `0^inf D> 1 0 1 0 0 1 0 0 1 0 1 1 0 0 1 (001001)^v3+1 0 1 0 1 0 (10)^v4+2 1 0 1 R` |
| `visit_L_47` | open | 1 | 2 | `0^inf D> 1 0 1 0 1 0 1 1 0 1 0 1 0 (010)^v3+2 R` | `0^inf C> 1 1 0 0 1 0 1 0 1 0 1 0 1 0 0 1 0 1 1 0 (010)^v3 R` |
| `visit_L_48` | open | 1 | 2 | `0^inf D> 1 0 1 0 1 0 1 1 0 1 0 1 0 1 0 1 0 0 1 0 1 1 0 (010010)^v4+2 1 1 0 (010)^v6+2 R` | `0^inf C> 1 1 0 0 1 0 1 0 1 0 1 0 0 1 0 0 1 0 1 0 1 0 1 0 1 1 (001001)^v4+1 0 1 0 1 0 1 0 1 1 0 (010)^v6+1 R` |
| `visit_L_49` | open | 1 | 2 | `0^inf D> 1 0 1 0 1 0 1 1 0 1 0 1 0 1 0 0 1 0 0 1 0 1 0 1 0 1 0 1 1 0 (010)^v6+2 R` | `0^inf D> 1 0 1 0 1 0 1 0 1 0 0 1 0 0 1 0 1 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 1 0 (010)^v6+1 R` |
| `leg_R_62` | leg | 1 | 1 | `0^inf (111)^v8+2 1 (10)^v7+2 1 1 (10)^v5+2 (111)^v4+2 (10)^v3+2 1 (10)^v1+2 B> 1 0^inf` | `0^inf C> 1 1 0 (010)^v8+2 (01)^v7+2 0 1 (01)^v5+2 (001)^v4+2 (01)^v3+2 0 (01)^v1+2 0 1 0^inf` |
| `leg_L_63` | leg | 1 | 1 | `0^inf D> (10)^v0+2 1 (101010)^v2+2 1 0 1 0 (010010)^v3+2 (10)^v4+2 0 (10)^v6+2 R` | `0^inf 1 1 (01)^v0+1 0 1 0 1 1 (010101)^v2+1 0 1 (111111)^v3+2 0 1 0 1 (01)^v4+1 1 1 (11)^v6+1 0 1 1 1 D> R` |
| `visit_L_72` | window | 0 | 2,264 | `0^inf D> (10)^v0+2 1 1 0 (010)^v2+2 1 0 (010)^v4+2 1 1 0 (010)^v6+2 (10)^v7+2 1 0^inf` | `0^inf D> (10)^v0+4 1 1 0 (010)^v2+1 1 0 (010)^v4+2 1 1 0 (010)^v6+2 (10)^v7+2 1 0^inf` |
| `visit_L_73` | window | 0 | 3,042 | `0^inf D> (10)^v0+2 1 1 0 (010)^v2+2 1 0 (010)^v4+2 (10)^v5+2 1 0^inf` | `0^inf D> (10)^v0+4 1 1 0 (010)^v2+1 1 0 (010)^v4+2 (10)^v5+2 1 0^inf` |
| `visit_L_74` | window | 0 | 6,290 | `0^inf D> (10)^v0+2 1 1 0 (010)^v2+2 (10)^v3+2 (010)^v4+2 (10)^v5+2 1 0^inf` | `0^inf D> (10)^v0+4 1 1 0 (010)^v2+1 (10)^v3+2 (010)^v4+2 (10)^v5+2 1 0^inf` |
| `visit_L_75` | window | 0 | 1,225 | `0^inf D> (10)^v0+2 1 1 0 (010)^v2+2 1 0 (010)^v4+2 1 0 (010)^v6+2 (10)^v7+2 (010)^v8+2 (10)^v9+2 1 0^inf` | `0^inf D> (10)^v0+4 1 1 0 (010)^v2+1 1 0 (010)^v4+2 1 0 (010)^v6+2 (10)^v7+2 (010)^v8+2 (10)^v9+2 1 0^inf` |
| `visit_L_76` | window | 0 | 3,045 | `0^inf D> (10)^v0+2 1 1 0 (010)^v2+2 1 0 (010)^v4+2 (10)^v5+2 (010)^v6+2 (10)^v7+2 1 0^inf` | `0^inf D> (10)^v0+4 1 1 0 (010)^v2+1 1 0 (010)^v4+2 (10)^v5+2 (010)^v6+2 (10)^v7+2 1 0^inf` |
| `visit_L_77` | window | 0 | 355 | `0^inf D> (10)^v0+2 1 1 0 (010)^v2+2 1 0 (010)^v4+2 (10)^v5+2 (010)^v6+2 1 1 0 0 (10)^v8+2 1 0^inf` | `0^inf D> (10)^v0+4 1 1 0 (010)^v2+1 1 0 (010)^v4+2 (10)^v5+2 (010)^v6+2 1 1 0 0 (10)^v8+2 1 0^inf` |
| `visit_L_78` | window | 0 | 479 | `0^inf D> (10)^v0+2 1 1 0 (010)^v2+2 1 0 (010)^v4+2 1 1 0 (010)^v6+2 (10)^v7+2 1 (10)^v9+2 1 0^inf` | `0^inf D> (10)^v0+4 1 1 0 (010)^v2+1 1 0 (010)^v4+2 1 1 0 (010)^v6+2 (10)^v7+2 1 (10)^v9+2 1 0^inf` |
| `visit_L_79` | window | 0 | 4,023 | `0^inf D> (10)^v0+2 1 1 0 (010)^v2+2 1 0 (010)^v4+2 (10)^v5+2 (010)^v6+2 1 0^inf` | `0^inf D> (10)^v0+4 1 1 0 (010)^v2+1 1 0 (010)^v4+2 (10)^v5+2 (010)^v6+2 1 0^inf` |
| `visit_L_95` | window | 0 | 1 | `0^inf C> 1 1 0 (010)^v1+2 1 1 0 0 R` | `0^inf D> 1 0 1 0 1 0 1 1 0 (010)^v1+1 1 1 0 0 R` |
| `visit_L_96` | window | 0 | 13 | `0^inf C> 1 1 0 (010)^v1+2 1 0 R` | `0^inf D> 1 0 1 0 1 0 1 1 0 (010)^v1+1 1 0 R` |
| `visit_L_103` | open | 0 | 2 | `0^inf D> (1010)^v0+1 1 0 (010010)^v1+1 1 1 0 (010)^v3+2 R` | `0^inf D> 1 0 1 0 (1010)^v0 0 1 0 0 1 (001001)^v1 0 1 0 1 0 1 0 1 1 0 (010)^v3+1 R` |
| `visit_L_105` | open | 0 | 3 | `0^inf D> (10)^v0+2 1 1 0 1 0 (010)^6 R` | `0^inf C> 1 1 0 0 1 (01)^v0+1 0 1 0 1 0 0 (010)^5 R` |
| `visit_L_106` | open | 0 | 11 | `0^inf D> (10)^v0+2 1 (10)^v2+2 0 (010)^v4+2 R` | `0^inf D> 1 0 1 0 (10)^v0+1 1 0 1 0 (01)^v2 0 1 1 0 (010)^v4+1 R` |
| `visit_L_107` | open | 0 | 11 | `0^inf D> (10)^v0+2 1 1 0 1 0 (010)^v3+2 R` | `0^inf C> 1 1 0 0 1 (01)^v0+1 0 1 0 1 0 0 (010)^v3+1 R` |
| `visit_L_108` | open | 0 | 2 | `0^inf D> (10)^v0+2 1 1 0 (010)^v2+2 R` | `0^inf D> 1 0 1 0 (10)^v0+1 1 0 1 1 0 (010)^v2+1 R` |
| `visit_R_109` | window | 0 | 6 | `L (10)^v1+2 1 1 1 1 1 0 1 1 1 D> 1 0^inf` | `L (10)^v1+2 1 1 1 1 1 1 1 0 1 F> 0 0^inf` |
| `visit_L_111` | open | 0 | 7 | `0^inf D> (10)^v0+2 0 1 0 1 0 (101010)^v2 (010)^v3+2 R` | `0^inf D> 1 0 1 0 (10)^v0 0 1 0 0 (100100)^v2 1 0 1 1 0 (010)^v3+1 R` |
| `visit_L_147` | open | 0 | 3 | `0^inf D> (10)^v0+2 1 (10)^v2+2 0 0 R` | `0^inf D> 1 0 1 0 (10)^v0+1 1 0 1 0 0 1 (01)^v2 R` |
| `visit_L_171` | open | 0 | 4 | `0^inf D> (1010)^v0+1 1 0 (010010)^v1+2 (10)^v2+2 (010010)^v3+1 1 0^inf` | `0^inf C> 1 1 0 (0101)^v0 0 1 0 0 1 0 0 1 (001001)^v1+1 0 1 (01)^v2 0 1 0 0 1 0 0 1 (001001)^v3 0 1 0 1 0 1 0^inf` |
| `visit_L_176` | open | 0 | 2 | `0^inf D> (101010)^v0+2 0 (101010)^v2+2 1 0 (010)^v3+2 R` | `0^inf D> 1 0 1 0 1 0 1 0 (101010)^v0 1 0 0 1 0 0 1 0 1 1 0 (010010)^v2+1 0 1 0 1 1 0 (010)^v3+1 R` |
| `visit_L_182` | open | 0 | 2 | `0^inf D> (101010)^v0+2 (010010)^v1+2 0 1 0 1 0 (010)^v3+2 R` | `0^inf D> 1 0 1 0 1 0 1 0 (101010)^v0 1 0 0 1 0 0 1 (001001)^v1+1 0 1 0 0 1 0 0 1 0 1 1 0 (010)^v3+1 R` |
| `visit_R_188` | window | 0 | 1 | `0^inf 1 B> 0 0^inf` | `0^inf 1 1 0 1 F> 1 0^inf` |
| `visit_L_189` | window | 0 | 1 | `0^inf C> 1 1 0^inf` | `0^inf D> 1 0 1 0 1 0 1 0^inf` |
| `visit_R_190` | window | 0 | 1 | `0^inf 1 1 0 1 F> 1 0^inf` | `0^inf 1 1 0 1 0 1 0 B> 1 0^inf` |
| `visit_L_191` | window | 0 | 1 | `0^inf D> (10)^v0+2 1 0^inf` | `0^inf C> 1 1 0 0 (10)^v0+2 1 0^inf` |
| `visit_R_192` | window | 0 | 1 | `0^inf 1 (10)^v1+2 B> 1 0^inf` | `0^inf 1 1 0 1 0 1 0 1 0 1 (10)^v1+1 B> 1 0^inf` |
| `visit_L_193` | window | 0 | 1 | `0^inf D> (10)^v0+2 1 (10)^v2+2 1 0^inf` | `0^inf D> (10)^v0+5 0 (10)^v2+1 1 0^inf` |
| `visit_R_194` | open | 0 | 1 | `0^inf 1 (10)^v3+2 1 (10)^v1+2 B> 1 0^inf` | `0^inf 1 1 0 (10)^v3+1 1 1 1 (11)^v1+1 0 1 1 1 D> 1 0^inf` |
| `visit_L_211` | window | 0 | 1 | `0^inf D> (10)^v0+2 1 1 0 0 1 0 1 1 0 0 (10)^v2+2 R` | `0^inf D> (10)^v0+4 1 1 0 1 1 0 0 (10)^v2+2 R` |
| `visit_R_218` | window | 0 | 2 | `L 0 (1)^v1+2 0 1 1 1 D> 1 0^inf` | `L 0 (1)^v1+3 1 0 1 F> 0 0^inf` |
| `visit_L_219` | open | 0 | 1 | `0^inf A> 1 1 0 1 0 0 1 0 1 1 0 (010010)^v3+2 1 1 0 (010)^9 R` | `0^inf D> 1 0 1 0 0 1 0 0 1 0 1 1 0 0 1 (001001)^v3+1 0 1 0 1 0 1 0 1 1 0 (010)^8 R` |
| `visit_R_224` | window | 0 | 1 | `L (1)^v2+2 (10)^v1+2 1 1 1 D> 1 0^inf` | `L (1)^v2+2 (10)^v1+1 1 1 1 0 1 F> 0 0^inf` |
| `visit_R_225` | open | 0 | 1 | `L (10)^v2+2 1 1 (10)^v0+1 1 F> 0 0^inf` | `L (10)^v2+1 1 1 1 (11)^v0+1 0 1 1 1 D> 1 0^inf` |
| `visit_R_237` | window | 0 | 3 | `L (10)^v2+2 (1)^v1+2 0 1 1 1 D> 1 0^inf` | `L (10)^v2+2 (1)^v1+3 1 0 1 F> 0 0^inf` |
| `visit_R_291` | window | 0 | 1 | `L (10)^v1+2 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 D> 1 0^inf` | `L (10)^v1+2 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 F> 0 0^inf` |
| `leg_R_299` | leg | 0 | 1 | `0^inf 1 (10)^v7+2 1 1 (101010)^v5+2 1 0 1 1 1 1 1 1 1 1 1 1 1 1 (10)^v3+2 1 1 1 1 1 1 1 1 1 1 1 1 (10)^v1+2 B> 1 0^inf` | `0^inf C> 1 1 0 (01)^v7+1 0 1 0 0 1 0 (010010)^v5+2 0 1 0 1 1 0 0 1 0 0 1 0 (01)^v3+2 0 1 0 0 1 0 0 1 0 0 1 0 (01)^v1+2 0 1 0^inf` |
| `leg_L_300` | leg | 0 | 1 | `0^inf D> (101010)^v0+1 1 0 1 0 (010010)^v1+1 1 (10)^v3+2 1 1 0 0 (10)^v5+2 1 1 0 (010010)^v7+1 (10)^v8+2 (010010)^v9+2 (10)^v10+2 R` | `0^inf 1 1 0 1 (010101)^v0 0 1 (111111)^v1+1 0 1 0 1 1 1 1 1 1 1 (11)^v3+1 1 … 111)^v7 0 1 0 1 (01)^v8 1 1 1 1 1 1 (111111)^v9+1 0 1 0 1 (01)^v10+2 0 B> R` |
| `leg_R_305` | leg | 0 | 2 | `0^inf (111)^v4+2 1 1 0 (111)^v2+2 (10)^v1+2 B> 1 0^inf` | `0^inf C> 1 1 0 (010)^v4+2 0 1 (010)^v2+2 (01)^v1+2 0 1 0^inf` |
| `leg_L_306` | leg | 0 | 2 | `0^inf D> (10)^v0+2 0 (10)^v2+2 1 1 0 (010010)^v4+2 (10)^v5+2 R` | `0^inf 1 1 (01)^v0 1 1 (11)^v2+1 1 1 (111111)^v4+2 0 1 0 1 (01)^v5+2 0 B> R` |
| `leg_R_309` | leg | 0 | 2 | `0^inf (111)^v4+2 1 (10)^v3+2 1 1 1 1 1 1 (10)^v1+2 B> 1 0^inf` | `0^inf C> 1 1 0 (010)^v4+2 (01)^v3+2 0 1 0 0 1 0 (01)^v1+2 0 1 0^inf` |
| `leg_L_310` | leg | 0 | 2 | `0^inf D> (10)^v0+2 1 (101010)^v2+2 1 0 1 0 (010010)^v3+1 (10)^v4+2 R` | `0^inf 1 1 (01)^v0+1 0 1 0 1 1 (010101)^v2+1 0 1 (111111)^v3+1 0 1 0 1 (01)^v4+2 0 B> R` |
| `leg_R_313` | leg | 0 | 2 | `0^inf (111)^v8+2 1 1 0 (111)^v6+2 1 0 (111)^v4+2 (10)^v3+2 1 1 1 1 1 1 1 1 1 1 1 1 (10)^v1+2 B> 1 0^inf` | `0^inf C> 1 1 0 (010)^v8+2 0 1 0 (100)^v6+2 1 (010)^v4+2 (01)^v3+2 0 1 0 0 1 0 0 1 0 0 1 0 (01)^v1+2 0 1 0^inf` |
| `leg_L_314` | leg | 0 | 2 | `0^inf D> (10)^v0+2 0 (10)^v2+2 1 1 0 (010010)^v4+2 1 0 (010010)^v6+2 (10)^v7+2 (010010)^v8+2 (10)^v9+2 R` | `0^inf 1 1 (01)^v0 1 1 (11)^v2+1 1 1 (111111)^v4+2 0 1 (111111)^v6+2 0 1 0 1 (01)^v7 1 1 1 1 1 1 (111111)^v8+1 0 1 0 1 (01)^v9+2 0 B> R` |
| `leg_R_317` | leg | 0 | 2 | `0^inf (111)^v6+2 1 1 0 (111)^v4+2 (10)^v3+2 1 1 1 1 1 1 1 1 1 1 1 1 (10)^v1+2 B> 1 0^inf` | `0^inf C> 1 1 0 (010)^v6+2 0 1 (010)^v4+2 (01)^v3+2 0 1 0 0 1 0 0 1 0 0 1 0 (01)^v1+2 0 1 0^inf` |
| `leg_L_318` | leg | 0 | 3 | `0^inf D> (10)^v0+2 0 (10)^v2+2 1 1 0 (010010)^v4+2 (10)^v5+2 (010010)^v6+2 (10)^v7+2 R` | `0^inf 1 1 (01)^v0 1 1 (11)^v2+1 1 1 (111111)^v4+2 0 1 0 1 (01)^v5 1 1 1 1 1 1 (111111)^v6+1 0 1 0 1 (01)^v7+2 0 B> R` |
| `leg_R_321` | leg | 0 | 1 | `0^inf (111)^v4+2 1 (10)^v3+2 1 1 1 1 1 1 1 1 1 1 1 1 (10)^v1+2 B> 1 0^inf` | `0^inf C> 1 1 0 (010)^v4+2 (01)^v3+2 0 1 0 0 1 0 0 1 0 0 1 0 (01)^v1+2 0 1 0^inf` |
| `leg_L_322` | leg | 0 | 1 | `0^inf D> (10)^v0+2 1 (101010)^v2+2 (010010)^v3+2 (10)^v4+2 R` | `0^inf 1 1 (01)^v0+1 0 1 0 1 1 (010101)^v2 0 1 0 1 1 1 1 1 1 1 (111111)^v3+1 0 1 0 1 (01)^v4+2 0 B> R` |
| `leg_R_325` | leg | 0 | 1 | `0^inf (111)^v8+2 1 1 0 (111)^v6+2 1 0 (111)^v4+2 (10)^v3+2 1 1 1 1 1 1 (10)^v1+2 B> 1 0^inf` | `0^inf C> 1 1 0 (010)^v8+2 0 1 0 (100)^v6+2 1 (010)^v4+2 (01)^v3+2 0 1 0 0 1 0 (01)^v1+2 0 1 0^inf` |
| `leg_L_326` | leg | 0 | 3 | `0^inf D> (10)^v0+2 0 (10)^v2+2 1 1 0 (010010)^v4+2 1 0 (010010)^v6+2 (10)^v7+2 (010010)^v8+1 (10)^v9+2 R` | `0^inf 1 1 (01)^v0 1 1 (11)^v2+1 1 1 (111111)^v4+2 0 1 (111111)^v6+2 0 1 0 1 (01)^v7 1 1 1 1 1 1 (111111)^v8 0 1 0 1 (01)^v9+2 0 B> R` |
| `leg_R_329` | leg | 0 | 1 | `0^inf (111)^v4+2 1 (10)^v3+2 (111)^v2+2 (10)^v1+2 B> 1 0^inf` | `0^inf C> 1 1 0 (010)^v4+2 (01)^v3+2 (010)^v2+2 (01)^v1+2 0 1 0^inf` |
| `leg_R_335` | leg | 0 | 1 | `0^inf (111)^v6+2 1 1 0 (111)^v4+2 (10)^v3+2 (111)^v2+2 (10)^v1+2 B> 1 0^inf` | `0^inf C> 1 1 0 (010)^v6+2 0 1 (010)^v4+2 (01)^v3+2 (010)^v2+2 (01)^v1+2 0 1 0^inf` |
| `leg_R_339` | leg | 0 | 1 | `0^inf (111)^v5+2 1 1 0 (111)^v3+2 (10)^v2+2 1 1 1 1 1 1 (10)^v0+1 1 F> 0 0^inf` | `0^inf C> 1 1 0 (010)^v5+2 0 1 (010)^v3+2 (01)^v2+2 0 1 0 0 1 0 (01)^v0+1 0 1 0^inf` |
| `leg_L_340` | leg | 0 | 1 | `0^inf D> (10)^v0+2 0 (10)^v2+2 1 (10)^v4+2 (010)^v5+2 R` | `0^inf 1 1 (01)^v0 1 1 (11)^v2+1 1 1 0 1 (01)^v4 1 1 1 1 1 1 0 1 0 1 0 B> (010)^v5 R` |
| `leg_L_343` | leg | 0 | 2 | `0^inf D> (10)^v0+2 1 (101010)^v2+2 (010010)^v3+1 (10)^v4+2 R` | `0^inf 1 1 (01)^v0+1 0 1 0 1 1 (010101)^v2 0 1 0 1 1 1 1 1 1 1 (111111)^v3 0 1 0 1 (01)^v4+2 0 B> R` |
| `leg_R_348` | leg | 0 | 1 | `0^inf (111)^v5+2 1 (10)^v4+2 1 1 1 1 1 1 1 1 1 1 1 1 (10)^v2+2 1 1 1 1 1 1 (10)^v0+1 1 F> 0 0^inf` | `0^inf C> 1 1 0 (010)^v5+2 (01)^v4+2 0 1 0 0 1 0 0 1 0 0 1 0 (01)^v2+2 0 1 0 0 1 0 (01)^v0+1 0 1 0^inf` |
| `leg_L_349` | leg | 0 | 1 | `0^inf D> (10)^v0+2 1 (101010)^v2+2 (010010)^v3+2 (10)^v4+2 (010)^v5+2 R` | `0^inf 1 1 (01)^v0+1 0 1 0 1 1 (010101)^v2 0 1 0 1 1 1 1 1 1 1 (111111)^v3+1 0 1 0 1 (01)^v4 1 1 1 1 1 1 0 1 0 1 0 B> (010)^v5 R` |

## Visits not covered

- 264 visits and 21 chains whose rule was left out for size (above).
- Left end, steps 1,654,927 to 1,674,207, `1 (10)^2 0101 (10)^10 110 (010)^472 (10)^32 (010)^24 (10)^3 1 (10)^11 1` to `110 (010)^481 10 (010)^22 110 (010)^23 (10)^3 1 (10)^11 1`: inner loop: 19,280 steps with no visit to either end in between; a block is worked off by a number of round trips that grows with it, which needs an iterated rule.
- Right end, steps 1,096,343 to 3,239,376, `110 (1)^1067 0 (1)^6 (10)^31 1 (10)^35 111111 (10)^11 1` to `110 (1)^1996 (10)^73 1 (10)^4 1 (10)^10 1`: chain of 900 visits to the other end, one of which is itself uncovered.
- Left end, steps 5,190,376 to 5,227,296, `1 (10)^2 0101 (10)^10 110 (010)^878 110 (010)^49 (10)^26 (010)^4 (10)^4 1` to `(10)^2 (010)^886 10 (010)^50 10 (010)^18 110 (010)^3 (10)^4 1`: inner loop: 36,920 steps with no visit to either end in between; a block is worked off by a number of round trips that grows with it, which needs an iterated rule.
- Right end, steps 5,155,843 to 5,371,678, `1 (10)^4 1 (10)^1323 (1)^150 (10)^26 111111111111 (10)^5 1` to `(1)^2660 0 (1)^151 0 (1)^54 (10)^13 1 (10)^4 1`: chain of 14 visits to the other end, one of which is itself uncovered.
- Left end, steps 26,976,967 to 27,064,809, `1 (10)^2 0101 (10)^10 110 (010)^2238 (10)^14 (010)^10 (10)^4 1` to `110 (010)^2247 10 (010)^10 110 (010)^9 (10)^4 1`: inner loop: 87,842 steps with no visit to either end in between; a block is worked off by a number of round trips that grows with it, which needs an iterated rule.
- Right end, steps 26,965,110 to 47,552,341, `1 (10)^4 (1)^6728 (10)^14 (1)^30 (10)^5 1` to `(1)^9026 0 (1)^34 (10)^7 1`: chain of 2,261 visits to the other end, one of which is itself uncovered.
- Left end, steps 47,449,754 to 47,567,506, `1 (10)^2 0101 (10)^10 110 (010)^3000 (10)^3 110 (010)^8 (10)^4 1` to `(10)^2 (010)^3008 10 (010)^12 (10)^6 1`: chain of 1 visit to the other end whose leg out is not proved (an inner loop, or a proof over the size cap).

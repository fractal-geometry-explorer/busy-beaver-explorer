# Discord PDF "BB6_32641.pdf" vs. our results (13 Nov 2026)

The PDF (2 pages, dated November 2026, created 12 Nov 22:17 UTC, no author) is an informal proof that
**1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC---** does not halt. It covers this one machine only. That is the G05
machine we proved non-halting in Lean (hand-back G05-18, 12 Nov 22:58 UTC) and in Coq/busycoq (G05-19, `H32641.v`).
The machine was in none of busycoq's open PRs #43–#68 when fetched on 12 Nov.

## The PDF's argument
Tape = list of gaps (2, 3 or 4) between consecutive 1s, with a cursor (`V` = head on a 1, `@` = head just right of a
1, state D). 26 local rewriting rules; after 1,000,031,470 rule applications the word is `L 3V3 R` with `L = ⟨223`;
with `P = 2443`, `P' = 42223` six relations give `L@4 P^n R → L@4 P^(n+1) R` for all n.

## What I checked (scripts in `pdf-32641-crosscheck/`)
| claim | result |
|---|---|
| step 35 is `⟨2@4⟩` | holds |
| the 26 rules | all 26 hold, by direct simulation of the machine on the cells each rule mentions. Three (`3@4→@43`, `3V24→@423`, `42@→@42`) also read the cell left of the pattern's first 1, which is 0 because gaps are ≥ 2 |
| the 6 relations | all hold, with R = the stretch below (82,459 and 82,163 rule applications for the two long ones) |
| "1000031470 rule applications give L3V3R" | **differs**: I get `L 3V3 …` at 1,000,032,694 applications (1,224 later, independent of rule priority); at 1,000,031,470 the cursor is mid-sweep. Probably a counting convention. It doesn't affect the argument |
| "R" | at that point the right side is `P^548 R0`: the run is already 548 periods into the cycle |
| `L@4R → L@4P^nR for all n` | the run first enters the cycle with 6 copies of P, at step 16,730,681,250, not with 0; the conclusion is unaffected |

## Agreement with our proof
- Same period block: P = gaps 2,4,4,3 = our 13-cell block `1010001000100`.
- Same fixed stretch: R0 is 222,181 cells (65,846 gaps); our X is 222,182 cells (boundary convention).
- Same step counts: crossing P takes 37 and 55 steps (our 37n+38 and 55n+57); the two long excursions take 1,517,504
  and 1,511,580 steps (ours 1,517,479 and 1,511,551, sampled at a different point); a full period grows by 184 steps
  each time (ours 184n + 3,029,224, e.g. 3,130,056 at n = 548 in both).
- Same entry point: their cycle starts 31 steps after our C 7 (step 16,730,681,219).

## Differences in kind
- The PDF is a sketch: the long words R, R' and the 10^9 rule applications are asserted, not given or machine-checked.
  Ours is checked end to end in Lean and Coq.
- The PDF's gap-word encoding describes the whole run from step 35, including the pre-periodic phase; ours only has
  heuristic notes on that phase (the reach is done by a verified block simulator).
- No new machine, no status conflict.

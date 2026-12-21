# Remainder (residue) shields: mechanical search over all 608 holdouts

Thread "Search remainder rules that block halting", 4 December 2026. Idea 3 (N3) of
notes/stack-reduction-recipe/STACK_REDUCTION_TO_DECISION.md.

## Tool: modrle (C++, this folder)
Abstract interpretation of the machine on run-length tapes. An abstract configuration is the state, the head
symbol, and for each side (outward from the head) up to K runs, each with an exact length < T or "length >= T and
length = r mod M", followed by a tail summary. The tail summary is:
- modrle:  a set of allowed run classes (S*), plus optional tape weights mod W (sum of 1s, number of 1-runs);
- modrle2: as modrle, plus a separate set of classes for the last run before blank (bottom-of-stack sentinel);
- modrle3: a neighbour-pair language (first-run set, allowed adjacent pairs, last-run set) plus the weights.
Every abstract step over-approximates the machine, so the set reached from the blank tape is closed; if no
reached configuration can take a halting transition, the machine never halts. This covers the residue-shield
shapes DeepMind's reductions use (b % 4 separator shields, odd bottom sentinel, mod-4 weights, mod-3 counts with
stride <= 8), on blocks of the raw tape, for every holdout at once.

Soundness check: no setting of any grid closes any of 25 known halters (the 23 halters of the 39 decided
stack-reduced machines, plus the BB(5) champion). Also no setting closes any of the 16 known hard non-halters.

## Results
| sweep | grid | machines closed |
|---|---|---|
| 1 (modrle)  | T 1-4, K 1-6, M in {1,2,3,4,6,8,12}, W in {0,2,3,4,6,12} dividing M, 4e5 states | 0 / 608 |
| 2 (modrle2, bottom sentinel) | same grid | 0 / 608 |
| 3 (modrle3, pair tails) | T in {2,3,4,6}, K 1-4, M in {1,2,3,4,6,8,12,16,24}, W up to 12, 1.5e5 states, 6 s per setting | 0 / 608 (longrun jobs remainder-shields-v2-608-s0..s3) |

Per-machine lines: sweep1.txt, sweep2.txt, sweep3.txt (limits=n: settings that hit the state or time cap instead of a halting shape; 213 machines reached a halting shape in every setting) (NONE = every setting reached a halting abstract configuration or a limit).

## Conclusion
No residue shield of these shapes exists for any of the 608 holdouts within the grids above. Nothing to prove in
Lean, and no page changes. A machine can only be closed by an invariant that relates distant blocks
(more than neighbour pairs and global sums), which is the N2/N4 territory of the recipe, not N3.
The earlier jobs remainder-shields-bigram-608-s0..s3 were stopped and replaced by the v2 jobs (same grid, shorter caps).

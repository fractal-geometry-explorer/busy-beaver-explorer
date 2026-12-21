# 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE: the round (thread "Apply the maintainer's new proofs elsewhere", 14 Dec)

Letters (A-calls: enter in A at the letter's first cell, return in C one cell left; laws proved in
busy-beaver-explorer holdouts/recent-proofs/tools/gear-screen/BinDblGears.v):
D = 1110 doubler (passes 2), o = 01110 transparent, 0 = 000 / 1 = 010 binary digit, end 01.

## Round = return to the left end
K(w) := 0inf C> 0 w (head in C on the 0 left of w). From blank: K(1110111000001) at step 53, then
K(w) -> K(w') every time the left end has grown 3 cells (tools/round.py rnd_full reproduces the run).
- 234 of 249 K-words to 2e10 steps parse as D/o/0/1 letters + end "01"; 9 end in 001/011/0111/1111,
  6 have a non-letter remnant (01111..., 00111...) in the right part (kw_2e10.txt, tools/kw.c).
- Symbolically: K(1 X) -> K(1110 V(X)) with exactly ONE call entering X = w[1:] in state A. But X starts
  with "110", not a letter boundary, and no prefix of X decomposes as letter + A-call on the rest
  (tools/two.py): inside that call there are other call types.

## Three call types (tools/entries.c, 1e8 steps; entry = head steps right into a cell, exit = first step back)
- A-entries: 7.43M, always exit C (the letter calls).
- D-entries: 14.2M, exit C (7.43M) or E (6.77M).  B-entries: 27.0M, exit C (20.9M) or B (6.1M).
- C-entries: 17,855 (about 124 per round): a sweep that enters every letter boundary once per round
  (positions 5, 9, 14, 18, ... = letter starts), rewriting letters; e.g. C on 1110 -> 0110.
- At a fixed letter boundary, each round shows (tools/xcalls.py): a few A-calls, then one C-sweep
  (>C <C), then many D/B crossings (>D <E | >D <C, >B <C), more the deeper the boundary
  (offset 8: 3 pairs, offset 22: 16 pairs). The bulk of the counting happens in this D/B phase, on the
  letters as modified by the sweep (second letter 1110 -> 0110 when the sweep returns; tools/postsweep.py).

## Consequence for a Long49-style proof
The A-letter gears are only the round's first phase. A proof needs the D/B calls as a second call system
(two exits for D: a test-like call, as in Eqv_Long45's call/scan/test/ret), the sweep as a port, and
then a price. Multi-day; next step: run the gear screen with hubs D->C, D->E, B->C, B->B on the
post-sweep letters (0110 etc.) to find the second letter system.

## Update (later 14 Dec): the round is decoded — the D/B "call types" above were a red herring
The D/B entries are cell boundaries inside letters, not separate call systems. The real structure:
K-word = 1110 Z, and one round is Z -> P(Z) with P(Z) = one A-call on 110 Z (a port). With V = A-call,
28 local laws (roundmodel/laws.txt) replay all 247 rounds to 2e10 steps exactly (roundmodel/model.py);
the model reaches round 2,500 with no halt. Only P halts, on 0110 (damaged doubler). k-gram saturation
(roundmodel/sat.py, k<=6) still allows a port to meet the end transient 001/011. Patch: merge-train
incoming/bindbl-round-1214.patch. Next: Coq proofs of the 28 laws (each a bounded run: `small`), and
an invariant that tracks the right end's phase.

## 14 Dec, later: laws in Coq, right end
- BinDblRound.v (copy here; in the repo at holdouts/<m>/busycoq/): 28 laws as segRLs/sideRLs with hubs cV=(A,[])->(C,[]), cP=(C,[0;1;1])->(C,[]); lemma round: sideRLs tm [cP] Z Z' -> K Z ->+ K Z'. <1 s, closed. Patch bindbl-coqlaws-1214 (after bindbl-round-1214).
- Right end: pure-digit block B (LSB left) then 01. P reaches B's low end most rounds, eats <=7 digits; |B| 160 at round 1705 (bwalk.txt: r, len, |B| before, |B| after, P's min remaining tokens). No P at end after round 87; end word always 01 after 102.
- Obstacle: |B| ~ log2(calls into B) ~ (#D - #digits) along middle. Needs a global flux lower bound; local/k-gram invariants can't give it.

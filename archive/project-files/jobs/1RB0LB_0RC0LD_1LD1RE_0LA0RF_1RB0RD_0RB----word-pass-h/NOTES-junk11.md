# Junk-11 study notes (thread "Settle the PR 59 visit-law trio")

2026-12-15 00:55Z. Lead from the lemma-odds thread (holdouts/LEMMA_ODDS.md on main, section
"No round's cascade halts at the word's right end"; tools/lemmaodds/cascade_seeds.py + visseed.c):
300 clean random words (10 + 30 tokens of 000/100/1010), 2,000 rounds each.
- 1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---: 0 halts, 46 visits to 1011, all harmless (1011 -> 0001).
- 1RB1LD_..._0LD--- and 1RB0LB_..._0LA---: 130 and 127 halts, all in rounds 2-24.
Consequence: for the 0RB machine an invariant of clean words may suffice (rated S there);
the other two need a fact about the real right end left by the run's history (rated H).

2026-12-15 01:20Z. Exhaustive check of the lead (visseed.c from main, script /tmp/lo/cleanenum.py, copied below):
every clean word 10 + (000|100|1010)^L.
- 0RB machine, L <= 9 (29,523 words), 2,000 top visits (1,000 rounds): all survive; 151 visits to 1011, all harmless.
- L <= 6 (1,092 words), 200 top visits: 0RB machine 0 halts; 1LD machine and 0LA machine 127 halts each
  (e.g. 10100000000100 halts state F reading 1 at top visit 4 / 8).
So the clean-word invariant does hold exhaustively for short words on the 0RB machine and fails at once for the other two.
Next for a proof: show the clean set (plus the possible right-end shapes) is closed under one round of the 0RB visit law.

2026-12-15 01:45Z. Proof route for the 0RB machine: port the 1LD machine's lean/Cascade.lean (668 lines) and
lean/Shift.lean (493 lines) to H28035. Differences found in the 0RB lean/Visit.lean: 1011 -> 0001 with no nested
visit (1LD: 1011 -> 1000), only 1111 halts (1LD: every 111), 11101 has its own rule, 11100 is outside the law.
So the 1LD `dirty` case "r0 left ahead -> block reads 011 -> halts on the second visit" becomes, for 0RB,
"011 -> 111 on the first visit, then the second visit reads 111x": x = 1 halts, x = 0 needs the next cell.
The clean-word enumeration says these never combine into a halt; the port has to show which right-end shapes
can follow a dirty stop (the 11 junk) so that 1111 is never formed.

2026-12-15 02:00Z. 0RB visit law (lean/Visit.lean on main): 0->1; 100->000 (+1 nested); 110->000 (+1); 1010->1010 (+2);
1011->0001 (no nested); 1111 halts; 11101->10101 (no nested); 11100 is outside the law.
The Blk relation of the 1LD lean/Cascade.lean carries over unchanged (same 000/100/110/010/1010/0010 blocks).
What changes is the right end: after 1011->0001 the remaining visits of that block go 0001 -> 1001 -> (100 block,
visits into "1 t") so they reach the cells after the old 1011; a halt needs 1111 there. So the port needs the shape
of the tail right of the stop (what earlier rounds left), not only the token row: a finite set of tail shapes closed
under any number of visits. Not started in Lean.

2026-12-15 02:20Z. Cross-check with a word-level simulator that follows lean/Word.lean `visc` exactly (src/sim0rb.py;
round = put 1 0 in front and make one visit; from [1] it grows 6.2 cells a round, as the real run).
Clean rows X = 1 0 tokens (tokens 000/100/1010, L <= 6, 1,092 rows), 300 rounds (src/enum2.py):
925 survive with no 1011, 102 survive with 1011 visits, 0 halt, 65 reach 11100 (outside the proved law; `visc` says stuck),
e.g. tokens 100000000100. visseed (raw TM with batching) reports no 1011 visits on the same short rows, so its seed
convention differs from `visc`'s; not reconciled. Upshot: a clean-row invariant for the 0RB machine would also need
the 11100 case (a rule for it, or a proof that real runs never meet it; the real run has not in 18.5M rounds).

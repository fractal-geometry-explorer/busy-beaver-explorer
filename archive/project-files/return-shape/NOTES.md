# Return-shape learner (thread "Learn return-shape grammars for holdouts"), working notes, 27 Nov 2026

Working copy of the tools; the repo copy will live in `holdouts/recent-proofs/tools/return-shape/`.

- `sampler.c`: end-turn token lists of a run (token d = 1^d 0), optionally mirrored so the regular end is on the left.
- `rs2.py`: contract solver over a GIVEN token grammar (NFA, reverse subset classes). With the PR 42 grammar of
  1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF it closes with J=2 (left context = back to the 2nd zero), L=1 (one explicit token
  kept on a return): `python3 rs2.py 1 2`.
- `sba.py`: the learner that works. No grammar given; nonterminals are named by (call state, left context, caller's
  nonterminal truncated to depth j, exit state, L head tokens); least fixpoint from one real end-turn tape.
  `python3 sba_try.py <machine> <samples> <type S,gap,firsttoken> <seed index> L J j [m]`.
  1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF closes at L=1 J=2 j=2 in under a second.
- Rejected: window (k-local) grammars (`rsl.py`, `learn.py --win`), reverse-trie k-tails automata, behaviour rows.
  All admit halting tapes or do not converge on the validated machine.

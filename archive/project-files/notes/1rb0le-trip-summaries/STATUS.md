# 1RB0LE_0LC0RB_1RD1LD_1RA1LF_0LB1LE_---1LB: trip-summary search (28 Nov 2026, thread "Prove 1RB0LE trip lemma")

bbsum.py (not committed yet; copy it to holdouts/R02-clock-word/py/): least-fixpoint interprocedural search.
SUM[R] = abstract (exit state, whole right side from the region start) for trips into right sides R (runs mod 3,
cap C, at most NR runs, unknown beyond). Usage: python3 bbsum.py C N NB NR.

Results so far (Python):
- NR=4: halts, all traced to the right side being cut too short (the trip into 1^n 0 Z leaves 1 0 1^(n-2) 0 Z).
- NR=6, NR=8 (with pruning of covered summary entries): no halt found, but single explorations pass 3e6 and even
  1.5e7 states (2 h) on keys like 0 1^(7+3k) 0 1^3 0 1: nested clocks, where every box multiplies by thousands of
  summary entries.
Next: C++ port, or summarise whole ticks (P iterated on right sides alone, then the Lean tick theorem for the left).

## 28 Nov, later: whole-tick tokens (bbtick.py) and the start of the case proof

- bbtick.py (word after a return kept as a token for "some word of P*(R)"): still passes 1e6 states on one trip
  (about 9,000 left sides x 12,000 right sides). Finite searches look like a dead end; committed in PR 657.
- Real-run check (first 2e6 steps, every trip tracked, overlapping regions handled): non-return exits are only
  E111111 (31,507), B011011 (7), B111011 (5), B111001 (4). (A naive LIFO tracker reports E111010 etc.: that is a
  bookkeeping bug when a new region starts up to 5 cells left of an open one, not a real exit.)
- Shortest deciding prefixes of trips (trip_tree to length 14): return 184 (11, 10101, 010111, 101101, ...),
  B111011 47 (100, 0101100, 1011000, ...), B011011 44 (00, 011000, 011101, ...), E111111 108 (011010, 01100101, ...),
  B111001 102 (010100, 0100000, ...), E111110 4 (01000110, ...).
- A Lean case proof needs every one of these families as a rule with parameters, conditional on the inner trips,
  plus the phase end of each nested clock. Residue.lean covers words starting 0 1^j 0 (j >= 4). This is a long
  program, not a few days.

## 28 Nov, thread "Prove 1RB0LE never halts" (after Residue.lean, PR 581)

- The trip's descent is a stack: from any left side, `X A> 0 1^(j+1) 0 Z` becomes `X 1 0^j 1 1 A> Z` (j + 5 steps,
  X never read; enter_gen in Residue.lean is the case X = 1 1 0 0 0 L). So the frame left of A is `1 0^r 1 1`
  with r = j (0, 1, 2, or >= 3 = a real trip frame). The descent stops at the first `0 0` or `1`.
- Short blocks after the base frame (pstep on p + random Z): `0 0` always B011011; `0 1 1 0` (j=2) always exits
  (B011011 if Z starts 00, else E111111); `0 1 1 1 0` (j=3) B011011 unless Z starts `00`; `1 0` returns unless Z
  starts with 0 (then B111011).
- First inner trip exits inside a nested clock (outer word 0 1^j 0 Z, j 4..13, 6,000 random Z; scratch nexit.py):
  keyed by (j, inner exit state + 10 cells), 190 keys, 16 still ambiguous, 12 of them E-exits. An E-exit leaves
  `E> 1^n` in front: a tick start with a block of residue n mod 3, so the case split recurses into ticks of every
  residue (resid.py: residues 0 and 2 run E-walks, sweeps and new nested clocks). No finite key found.

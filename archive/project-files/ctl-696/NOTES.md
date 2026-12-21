# CTL attempt: 1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB (thread "Prove ... by CTL", started 2026-11-16)

## What the machine does (verified by simulation)
- Words: x = 111, y = 110. Bulk of the tape (at left-end visits) is a string over {x,y} (1-runs of length 2 mod 3, single 0s).
- An epoch: A at the left end turns right; right sweep in token mode (state B at a run start):
  `1^m 0 -> 0^(m-1) 1 1` (m >= 2), `1 0 1 -> 0 0 0`, `1 0 0 -> HALT` (B1 0RD, D0 0RF, F0 halt), B on 0 turns left (B0 1LC).
  Left sweep (E,A,B,C): E 0->1 stays E; E 1->0 goes A; A 1 -> B; A 0 turns right; B 0->1 goes C; B 1 turns right; C 0 -> E; C 1 -> A.
- On clean words one epoch is exactly the XOR cellular automaton out[i] = w[i] xor w[i+1] (x=0, y=1), checked on
  3000 random strings (`tools/ca.py`). So the bulk is a linear CA, every word string is possible.
- Defects = alignment walls (runs of length 0 mod 3, double zeros, sometimes 1 mod 3 runs and single 1s near the right end).
  A single wall persists: z2 -> 1^(3k) -> 1^(3k-3) ... -> 1^3 -> z2 ..., drifting left slowly (`wall.py`).
  The right sweep stops at the first z2 wall (B reads 0), so walls act like counter digits.
- Walls are emitted by the right end: a 5-phase cycle at the tail, hi grows by 2 per cycle.
- Halting needs B in token mode at `1 0 0`: a length-1 run (or a parse shifted by `1 0 1` tokens over y words) running into a z2.

## Searches that FAILED (all reach a halting abstract configuration)
- Abstract regular model checking (`armc.py`, `armc2.py`): forward from blank, DFA over the whole tape, merging by k-step
  Moore equivalence (forward, reversed, both), k = 1..6: spurious halt every time, DFA blows up.
- Backward ARMC from F-reading-0 (`rw.py`/`back.py`), k = 1..5: reaches the start.
- Run-length window CPS (`rlcps*.cpp`): K nearest runs per side, lengths exact below T and mod 3 above (the F11 run did
  not try M = 3): K up to 16 with T = 3 halts; exact runs near the far ends (J) and larger T explode (> 5-8M configs).
  Cause: the bulk is a full shift (XOR CA), so K-run windows grow like 2^K, while the right end needs exact lengths.
- Earlier (F11): n-gram CPS to width 20, mod-p tags, 2-DFA SAT up to 8 states.

## Ideas not yet tried
- Automata that keep the far ends exact (trie of the tail zone) and track the bulk with a small run/phase tracker,
  closure by the TM.CTL fixpoint (`tools/lean/TM/CTL.lean` accepts general NFAs both sides).
- Classify wall types at epoch starts and write the language by hand: domains of (x|y)* separated by walls.

## Status 2026-11-16
- Merged PR #243 (busy-beaver-explorer): XOR rule (py/xor_epoch.py, exhaustive to 16 words), walls, failed CTL searches (c/rlwin.cpp).
- No Lean toolchain in this container (github/elan downloads blocked), so the XOR theorem is not in Lean yet.
- Next idea: CTL with the right-end zone exact (trie) and bulk = any word string with walls; or prove XOR in Lean.

## Mutation tests (16 Nov 2026, later)
- Tapes at new-lo events parse greedily as {111,110} with inserted defects "0" and "10", final 1. Danger pattern 0 10 (110)* 0 never occurs.
- Random words left of first defect: 150/150 clear (60 more left visits). Random words between defects (keep defects + last 12 tokens, P-free): 99/100. Defect types/positions randomized too: 92-94/100.
- Minimized halting runs all change a short gap `10 W 0`; deep sweeps rewrite W by XOR (10 xyxyx 0 -> 10 yyyyy 0), then P appears and the next sweep halts. trace-3874.txt shows it.
- Conclusion: safety depends on XOR orbits of gaps after 10 defects (unbounded length), so fixed-window CTL can't close. Next: how the right end creates 10 defects and their initial gap words.
- Scripts: tools/mutlib.py, mut2/3/6/7/8.py, gaps.py, gaps2.py, trace.py (need lo1.txt from dumplo.c).

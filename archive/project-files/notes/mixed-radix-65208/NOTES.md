# 1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD: token-level invariant search (11 Dec 2026)

Bit-stack system of DeepMind's cryptids note (13 rules) in sim.py; checked against the TM (cmp.py, 3e5 steps, exact).

Findings (Python, up to 3e8 raw steps):
- Rule use over 3e8 steps: all but ~220 of 6.7e7 applications are the 8 rules behind the seven word gates.
  `<0111` with 1 on the right and `<111` never fire. In leftward mode the bit right of the head is always 0 (3e7 steps, heads.py).
- The stacks are NOT clean words: tokenizing (junk.py) leaves stray bits in both stacks. R: partial tokens at the head,
  `011` before the blank, and interior strays such as `ca[1]Ma`, `Mb[0]aM`, `cb[1][1][0]M`. L: thousands of stray bits,
  e.g. `10[0]1`, `]1[0][1][1][1][0][0][1]` at the far end.
- `010` does occur inside R (factors 00010, 00101, 01011, 10101 seen; fac.py), so "R avoids 010" is not an invariant.
- Closest approaches to halting (near.py): rightward mode with R = `1 0000 1 011011...` (37 times in 3e7 steps).
  After `>1 >00 <00 >0110 >1` the head sits before `0110...`; if a stray 1 were followed by `010` instead of `011`
  the machine would halt three macro steps later. Safety depends on (a) the stray 1 being followed by a gate and
  (b) the left stack top being `00` at that moment: a coupling between the two stacks.
- So a non-halting proof needs a correlated two-stack invariant (CTL-type), not a product of one-stack languages.
  Generic regular searches (ARMC K<=4 D<=20, tokfar, blkfar-style, CTL windows <= 8) already failed on this machine.

## Invariant searches on the 13-rule system (14 Dec 2026)

Both work directly on DeepMind's two-stack bit system (padded regular languages, exact DFA operations in Python).
- prod.py: one language per (direction, stack), independent of each other. Exact iteration reaches an abstract halt
  (R = 010...) in 13 rounds. Expected: halting is avoided only through left/right coupling.
- win.py K M: key = (direction, exact top K bits of L, exact top K bits of R), with separate languages for the rest
  of each stack, widened by Moore depth M. K,M in {4,5,6}x{2,4,6}, (8,8), (8,12), (10,10), (12,12): every run reaches a
  spurious abstract halt (largest: K=10 M=10, 24,321 keys, after about 10 minutes). Larger K and M only delay it.
Reading: no closed regular invariant of these shapes exists at the sizes tried, consistent with ARMC/CEGAR/tokfar.
Scaling this up on longrun is not expected to help; a proof needs an arithmetic invariant on the mixed-radix values.

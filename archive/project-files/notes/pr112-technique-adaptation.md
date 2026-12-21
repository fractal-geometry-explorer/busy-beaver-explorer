# Adapting the busycoq PR #112 technique to the chaotic bouncers: result

Outcome: **no new non-halting proofs.** Nothing was committed. Scratch code is in /home/user/bw (lost when the container goes).

## What was tried
1. Reproduced the #112 invariant (Q10 pair-token DFA, SafeB/SafeC). It is **not** a per-step closed tape language:
   about 60% of the turnaround tapes fall outside the Q10 languages, because the proof carries the M/d buffer symbolically.
   So it does not transfer as "find a DFA for the left tape" (CTL-style).
2. Left side abstracted, right side kept exact as a pushdown (call summaries). Invariant learners tried:
   n-gram (up to 16), SAT inward DFA (up to ~9 states, CaDiCaL), k-tails, block tokens, CEGAR splitting, call signatures.
   None closed on any G08-type holdout. (An early 21/22 "success" was a blank-push bug.)
3. Crossing-count scan: 8 holdouts have bounded crossings per sweep between left records (max visits 5 to 12):
   1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---, 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF,
   1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF, 1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA,
   1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB, 1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC,
   1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC, 1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE.
4. Round-by-round checker with bounded crossing sequences (C up to 14) and a k-tails record language (k = 2..6), refined by CEGAR.
   Result: k=2 always finds a spurious halt/overflow; k>=3 does not converge in 300 refinements (counterexample words keep growing).
   An earlier "ok" for 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA--- came from a cut-flag soundness bug, fixed since.

## Conclusion / what might work instead
The record-time tapes of these machines don't appear to be in any small regular language, so regular-invariant methods
(CTL, SAT, k-tails) look like a dead end here. A #112-style proof needs a hand-found symbolic buffer (counter-like state),
i.e. per-machine human-style analysis, not a sweep.

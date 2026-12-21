# 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA: epoch structure (5 Dec 2026, thread "Study the Translated Counter sibling")

Scripts exec /home/user/w/acc.py (= holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/busycoq/jumpsim.py); fix the path to rerun.
The repo version is holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/py/packets.py (patch translated-counter-sibling-epochs).

- ev400.txt: every change of digit count in 4e8 macro steps, full L0 and R.
- laws4e8.out: 32/32 restarts with seed 0^6 1^6 0^6 1^9 0 1^7; 579/579 pure-descent walls 2^(2n+1)-3n-6; 548/548 trail blocks 2^(2n+3).
- cz2.out: 2e9 macro steps; C>1 148,028,491 times: next 1 at once 148,028,206, blank 13, after 4/5/19 zeros 32 each
  (restart seed), after >= 10,409 zeros 176. No C>1 0 1 (Lean: halts iff C>1 0 1).
- Epoch peaks (ruler sequence): 7 15 7 31 7 16 7 67 7 16 7 33 7 16 7 136 7 16 7 34 7 16 7 67 7 16 7 34 7 16 7.
- Open for a proof: lemmas for restart, absorb (both gap parities), descent, sweep; an invariant for the packet stack whose
  irregular head gaps (2^14-5902, 2^14-5971, 2^15+736, 2^15-164, 2^15-2864, 2^33-272, 2^33+1276, 2^33-4916, ...) come from
  the peak walls and need exact counter arithmetic.

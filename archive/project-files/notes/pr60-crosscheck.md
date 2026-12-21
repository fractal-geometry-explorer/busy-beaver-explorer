# Cross-check of busycoq PR60 (1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA halts) against our Lean map

PR60 (Yeyito, verify/Halt_1RB0LF_1RC1RA) proves `halts tm c0` in Rocq: a map `aStep` on A(a,b), proved against the raw
machine, whose orbit from (6,1) reaches (a,a+3) with a = 1083197534374707740536733690 = 28·2^85 − 6. The orbit is checked by
313 native_compute jobs (275 core-hours claimed). Not compiled by us.

Our side: holdouts/<machine>/lean/Map.lean, kernel theorem `halts_iff_H` (halts iff the orbit of `s 7` under F reaches `p a 0`).

Findings (12 Nov 2026, Python transcriptions of both maps, scripts next to this file):
- The two maps are the same dynamics: their state (a,b) is our node `p ((a−6)/2) b`. Their first 2,000,000 steps all appear,
  in order, among our first 2,181,564 nodes. No disagreement.
- The halting endpoint agrees: from (22, 56·2^85 − 286) their map halts in 85 steps at a = a_halt, and our F from the
  corresponding node `p 8 (56·2^85 − 286)` reaches `p _ 0` (our halting node) in 86 nodes.
- Not checked by us: the middle of the orbit (b from ~4·10^6 to 2.2·10^27, about 10^25 returns), which rests on PR60's
  accelerated checker. PR60's last cut point is 3.3·10^13 below the halting b.
- Our earlier "no halt in 10^8 returns" (X up to 1.5·10^10) is consistent: the halt is far beyond that.
Conclusion: nothing contradicts PR60; if it compiles, our `halts_iff_H` plus its orbit gives the same answer (halts).

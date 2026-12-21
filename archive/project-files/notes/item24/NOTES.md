# Item 24 (brainstorm-50-dec14): G13 clock neighbour 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB — 14 Dec 2026

Outcome: not proved. Patch queued: merge-train/incoming/g13-sweep-far.patch (README section "Sweeps, digits and a FAR
attempt", far/ tools, c/rwords.c, recent.d/2026-12-14-g13-sweep-far.json).

- T45 clock lemma (item 26) does not port: different mechanism (B-calls/doubler letters there, sweep counter here).
- Decode: counter | a^x | marker 0 | a^y; each sweep crosses the sea twice, x-1, counter+1 (ternary odometer, digits
  a^k{1000,1100,0100} with own widths); x=0 -> reset to all-0 digits of new widths, next x ~ old y.
- Right of head always H (A S)* A, A=(10)^+, S in {0,1,11}, 11 heads. Holds under sea-length perturbation; no halts.
- FAR (left exact, right DFA): every grammar DFA fails (13..1226 states, run caps, separator counts, exact-16 prefix,
  mirrored left grammar). reswap.cpp: replacing the right part by DFA class-mates at random times halts 18/1000 runs
  (210-state DFA) -> FAR needs marker/counter coupling. Next idea if resumed: prove the sweep and digit laws as busycoq
  shift rules and a round map on (digit list, x, y), then study the reset map on digit widths.
Scratch: sim.py, bounce.py, marker.py, aligned.py, rounds.c, reset.c, shapes.c, parse.py, show.c, far/*.

Phase 2 (14 Dec, 11:45 UTC): busycoq/G13Rules.v (sweep, pop, transfer; all closed) queued as merge-train/incoming/g13-rule-lemmas.patch.
Coq work tree: /home/user/busycoq/verify/G13Test.v (lost with the container; the patch has the clean copy).
Round end at x=0: low digit (k>=1,0) -> pop (exact); (0,0) -> pops two; low 1 -> transfer (exact), then false-top excursion;
low 2 -> no lemma yet. Excursion table: reset/excursions_2e9.txt in the holdout folder. Open: excursion width rule.
Phase 2b (11:51Z): low2b, sweep_g, pop_g added; round-end census 801/1391 proved; open: off-grid carry rules.
Phase 2c: two-phase reduction (A pass + 9 carry rules, halts iff carry meets 11) proved; patch refreshed.
Phase 2d: carry-halting words (379 minimal, all start 11), parity census; recommend nonregular invariant.

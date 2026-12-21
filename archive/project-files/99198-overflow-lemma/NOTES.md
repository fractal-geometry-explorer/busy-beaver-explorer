# 99198 overflow lemma (brainstorm-50-dec14 item 3), 14 December 2026

Thread "Prove the timer twins' overflow-cycle lemma". Patch: merge-train/incoming/99198-residues-1214.patch.

- Open Lean statement (Cycle.lean + SixLaw.lean): list map never meets an overflow with an even run >= 8.
- Not provable as a list property: timer j drops by exactly D(j)=2*4^j per cycle, so T_j mod D(j) is fixed between
  refills; residue D-1 => last-pass run-out => -1 timer (run 6). Adjacent timers at D-1 in one cycle give runs
  8/12/16 (py/residues.py staircase); the machine halts from the run-16 overflow (tm_next, 2.7M runs).
- Census (pert.py here = residues.py census 2000): 2000 perturbed vectors, up to 14 cycles: 43 run-6 overflows, 0 run>=8.
- Real run, 40 cycles: closest gaps to D-1: place1 4, place2 2, place3 13, place4 9, >=351 deeper. Start B = start A
  shifted 2 cycles with last timer +62 words.
- Lemma odds S -> V. Remaining mechanical work: Lean overflow law for runs 8..14 (sweep turns right into the swept
  tape at two adjacent single-1 blocks; needs next-group shapes), would leave "no halting run (>= 16)".

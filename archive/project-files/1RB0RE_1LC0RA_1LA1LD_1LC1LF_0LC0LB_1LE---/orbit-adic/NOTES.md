# Phase-map orbit from PS(9, []): what is open (thread "Decide the phase-map orbit for the C-return machines", 9 Dec 2026)

Result: undecidable by computation, proved. Full write-up: README section "What exactly is open" in the patch
merge-train/incoming/adic-orbit-1RB0RE_1LC0RA.patch.

- lean/Adic.lean (kernel, ~6 s): phiG_shift, orbG_shift (first n phases depend only on M mod 3^n), steer,
  halts_A (A0 = 1975700577069254261393123959451562008800234946348086 halts after 108 phases), exists_halt,
  dense / dense9 (every finite stretch of the orbit is shared by a halting orbit).
- Random-residue model = exact for Haar-random 3-adic starts. Hazard (orbitstats.py odds B): 1.043e-38 (B=28),
  1.172e-38 (32), 1.192e-38 (36), 1.193e-38 (40, 3,542,002 tails): converged. Expected halt ~8.4e37 phases.
- Orbit stats 3e8 phases x 4 orbits (stats_*.json here, orbitstats_3e8.json in the repo): residues, tail
  frequencies, excursion lengths all match the model. Orbit 9 ends at tail [1,1,11], 424,511,254 bits (same as
  deep.py, independent implementation).
- Nothing further to compute for a proof. A non-halting proof would need a statement about all base-3 digits.
Files here: tm.py (block phiG), dstats.py (orbit stats), chain.py (model), decay.py, findA.py, path.py, orbitstats.py.

- 14 Dec 2026 (thread "Hunt the 1RB0RE_1LC0RA phase orbit"): all four orbits extended to 3e9 phases with deep2.py (keeps M mod 3^(phases left)); no halt, no failed local run. Patch merge-train/incoming/phig-orbit-3e9.patch; results jobs/*-phiG-3e9/RESULT.json.

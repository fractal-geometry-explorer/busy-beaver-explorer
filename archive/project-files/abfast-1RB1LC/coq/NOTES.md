# busycoq proof of 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC halting (in progress, 24 Nov 2026)
- Check.v (= Check-jobs.v): Uint63 checker, blocks of 12/24/36 visits via a 12-digit table. The 400 jobs
  (seg over 2e11 visits from cq_ckpt.txt checkpoints; J399 = seg_halt from 7.98e13) use exactly this file.
- Coq 8.20.1 with native compiler: nix build of coq_8_20 with configureFlags -native-compiler yes.
- R2.v: tape rules from the raw machine (frames, pieces, op_step, halts_of_orbit) on busycoq Individual62.
- Visits.v (op, opIter), Block.v (block_ok port), Tab.v (chunk_inv, table check), Ex1.v (ex1 = op),
  Arith.v (mod 2^63), Blk.v (block soundness, in progress).
- Job times: ~25-40 min each on 4 cores; ~180 core-hours total.

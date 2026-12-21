# Notes: 1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD (worktree /home/user/wt/m09)

## Finding 1 (computed, 9 Dec)
- Each round trip through a run of 0101111 shifts its content right by 2 cells: left pass (C D C D C A F, all
  left moves, 7 steps/7 cells) rewrites 1111010 -> 1111001 (word 0011111); right pass (B/C crossing) rewrites back.
- At each right record in state B, the tape is runs of 0101111 (absolute phase phi) separated by WALLS.
  wall type = (offset of left-run end rel. phase, literal, Delta=phi_R-phi_L mod 7).
- EVERY wall is the same 10-state digit. Head arrives from the right on the left pass:
    55 -T-> 25 -R-> 500 -R-> 02 -T-> 42 -R-> 04 -T-> 44 -R-> 26 -R-> 01 -R-> 23 -R-> 55
  T = head passes on to the next wall left, R = head reflects (goes back right, makes a new record).
  3 carries per 10 visits: wall k visited at rate (3/10)^(k-1) per pass.
- wall position change per event (cells): 55T -1, 25R -4, 500R +2, 02T -1, 42R -4, 04T -1, 44R -2, 26R -2, 01R -5, 23R -4
  (-22 per cycle). Right end +2 per pass. So last run grows, all others shrink -> runs vanish (walls merge),
  new wall born at the right end after a full-tape pass (all walls transmit, head reaches left end).
- scripts: holdouts/M/c/walls.c, wtypes.c, sweeps.c, rec.c; py/sim.py, py/trace.py

## Finding 2 (computed): exact wall model, verified
Canonical record tape: Lam w^{n_K} W_{s_K} ... W_{s_1} w^{n_0} 010111 B> 0^inf, w=0101111.
Walls (digit s, literal): s0 01011 T, s1 01111, s2 0101101, s3 11 T, s4 01, s5 1111 T, s6 0101, s7 011111, s8 1, s9 011.
Event at wall s: advances to s+1 mod 10; T states {0,3,5} pass the head on, others reflect.
Tables (py/model.py): NEED=[0,1,0,1,0,1,0,0,1,1]; DLEFT(R)=[_,-1,1,_,0,_,0,0,-1,-1]; DOUT=[0,1,0,1,0,1,0,1,1,1]
 X literals (converted wall while head is left of it): s0 01110, s3 011111110, s5 01111111110.
 Steps: right end 10, LM 7/block, RM 13/block, R events {1:32,2:18,4:18,6:18,7:30,8:30,9:26}, T 7a+{0:5,3:9,5:11},
 X crossing {0:22,3:30,5:34}.
Left end Lam is a 3-state digit: 111101111 -R-> 1101 -R-> 111111 -(full pass in "C-mode", walls unchanged)->
 1111 -> 11 -> "" -> 111101111 (walls advance) and a NEW WALL is born at the right end (fixed ~26-pass transient,
 settles at s1 with 12 blocks to its right).  So a carry out of the top digit (every 3rd) creates a new lowest digit.
Runs: every run except the last shrinks (walls drift left ~2.2 cells/visit); when a run vanishes walls merge into
compound literals (e.g. 01111010111101111) which resolve over later visits.
py/model.py fast_pass (tables) + generic_pass (bbtools.symtm exact symbolic pass) agree with direct simulation
at 252 checkpoints to step 199,879,429 (py/verify.py /tmp dump from c/dump.c 200000000 0 50, every=50).
py/longrun.py: 20000 passes -> step 3.84e8 in 13 s (python).

## Finding 3 (kernel, 9 Dec): Lean
lean/Walls.lean (py/rules.py, symtm): right_end, lm_cross, rm_cross, wall_s0..s9, xcross_s0/3/5, lam_1101, lam_111101111.
lean/Pass.lean (hand): record lam n0 ws; mpass/pass; pass_spec (pass = some -> steps S record = some record');
  passN_spec; record_eq (list form).
lean/Reach.lean (py/reach.py 178 104): reach_start (77400 steps blank->record 2 12 [(1,30),(4,9),(1,13)]),
  reach_passes (104 passes, 106204 steps), reach_total (183604 steps). check.sh ALL CHECKED.
scripts copied to scripts/ here.

## Final (9 Dec): delivered
- Patch: /mnt/project-files/merge-train/incoming/decode-first-1RB0LF_0RC0LC.patch (commit 802acab6), README line appended.
- Lean also: halt_pattern (D> 0 (11)^k 0 halts), d_pairs. Halting <=> D reads 0 with 0 on its right.
- hybrid (C fast passes + symtm) exact but births' C-mode passes go cell by cell (symtm finds no 1-copy crossing of
  (1110011) in C-mode) -> ~3.6e8 steps in 2 min; no acceleration past the 1.5e19 deep run.
- Compound-wall novelty (first appearance, steps): bursts at 3e5, 4.6e5, 8.5e5, 2.1e6, 2.3e7, 3.5e7, 1.9e8, 3.46e8.
- Odds: route proof, probably-not, log10 p_ever -2 (heuristic, low confidence).
- Open: merge catalogue as rules; C-mode birth sweeps as rules; closed set of compound words.

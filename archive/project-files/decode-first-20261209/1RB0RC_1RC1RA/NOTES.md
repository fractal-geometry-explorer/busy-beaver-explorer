# 1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF  first-decode notes (9 Dec 2026)
worktree /home/user/wt/m07 ; scripts in holdouts/<M>/c and py (rec.c pos.c snap.c rounds.c turns.c; py/sim.py local.py tok.py tokr.py shiftsearch.py)
NOTE: /tmp is shared with other agents: compile binaries into /tmp/m07bin/.

## Findings so far
- Round = one bounce. Left end translates LEFT by exactly 16 cells per round (lo=-164-16(r-1) ...). Left end word constant
  (dense form) "111111011110011111101111111101111111111111101" + 1^m 0 junction, m cycles with period 11 rounds.
- Middle: 11-cell blocks fixed in space. Dense 1^10 0 (left of head) / sparse 1010^8 = "aa0^7" (right of head).
  F leftward over dense: 19 steps/block, carries u in {1,10,100}. Right sweep (A/B/C) over sparse: 53 steps/block.
- b = 110 runs are transparent: F leftward 11 steps per b, A rightward (110)^k -> (011)^k 7 steps per b.
- Right region (right of middle) = few b-run counters separated by short separators (mostly a0aa000a, a=10,b=110):
  e.g. round 4400: ...a(10)a0aa000a(141)a0aa000a(140)a0a(246)a000aba0aa000a(222)a000ab1. Counters reach hundreds.
  hi (right edge) grows very slowly (129 at 1e9 steps); right-region left edge moves left ~0.6 cell/round.
- Halt mechanics: C0 after A1 after C1  (C1 A1 C0 in right sweep). Turn = B1/D1, A1, C0 then E1 F.

## 04:55 decode (computed)
- Middle blocks are NOT fixed: whole left end + middle translate left 16 cells/round; middle +7 blocks per 5 rounds.
- c/macro.cpp: run-length simulator (stacks of (word,count); shift rules found+checked on the fly by window sim; u up to 11)
  + cycle jumps (JUMP=10: signature equal at r-30,r-20,r-10,r with constant count deltas and constant 2nd diff of steps;
  jump while decreasing counts stay >= MARGIN=64). Verified: LREC/RREC step times = direct sim (5.19M steps); full-tape
  hashes = direct sim at 770 checkpoints up to 3e8 steps; jump run = non-jump run exactly at round 225361 (2,576,019,457,943 steps).
- Right region = list of unary counters (b=110 runs) separated by S=001010000, 00, 0000, 0010100 ...
  Drain epoch: per 10 rounds (n,X,Y,Z) -> (n+14, X-6, Y+4, Z+4) (X next to middle); when X runs out: new X ~ Y, etc;
  level-2 counter W (after "00") loses 2 per epoch (247 at r=4048 ... 7 at r=4.7e7), when it hits 0 a level-3 restructure
  (r~8.4e7); then a new slow counter ~4,050,072 decreasing by ~1-2 per epoch ... hierarchical counters.
- Separator/junction types: new ones stop appearing after round ~2700 in 225k rounds.
- Runs: JUMP=10 ./macro: 4e9 rounds = 8.13e20 steps no halt (<30 s); 5.47e13 rounds = 1.5e29 steps no halt (45 s).
- symtm (tools/py/bbtools/symtm.py, MAX_CARRY=11, rotate=True) proves single rounds with symbolic n,x,y,z, e.g.
  J0 round: 72n+36x+1697 steps (b-runs written (101101)^x pairs: right sweep over b needs pairs -> parity matters).

## 05:00 Lean + long run
- lean/Macro.lean (py/gen_macro.py, symtm MAX_CARRY=11, max_seg=200, maxHeartbeats 2e7 for drain10): left_F_dense,
  right_C_sparse, left_F_b, right_A_bb, drain10 (720n+288x+144y+21782 steps). lean/Drain.lean: cfgD, drain10_cfg,
  drain_iter (k-fold). check.sh ALL CHECKED (~1 min for Macro).
- Direct sim (c/tapeat.c): step 1,018,027,141 is exactly cfgD 6259 65 77 2 R (round 4440). One drain10 step predicts
  1,022,585,211 = macro sim round 4450. 
- ev2 run (JUMP=10): 258,644,570,606,619,664 rounds, 910373108489007266355143718592621383 steps (9.10e35), no halt.
  new separator types after round 2681 only at 6.0e7, 9.4e7, 1.19e8, 1.35e8, 1.64e8 (level-2 restructure), none after
  through 2.59e17.  Slow counter W: 4050072 at r=1.35e8, 4048735 at r=1.28e17 -> 0.00672 decades/unit -> W=0 at ~10^27200 rounds.
- odds plan: route proof, outlook probably-not, target blocked, log10 -1.3 (5 new types per level x q~1/125).

## 05:52 delivered
- commit 8595246b in /home/user/wt/m07; patch /mnt/project-files/merge-train/incoming/decode-first-1RB0RC_1RC1RA.patch;
  README line appended. test_holdouts OK, check.sh ALL CHECKED. c/ and py/ copied here.

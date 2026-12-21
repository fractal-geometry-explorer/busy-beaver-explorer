# 1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA decode notes (agent m08, 9 Dec 2026)
worktree /home/user/wt/m08, folder holdouts/1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA
## Tools written
- c/lvis.c: direct run, prints tape tokens at each visit A on leftmost cell (token k = word 1^k 0, k^m copies). 1e9 steps in 5 s, 15289 visits.
- c/snap.c: snapshots with head marker; py/tok.py, tokh.py, turns.py (left extremes of sweeps), trans.py (non-drain transitions of visit list).
- The related machine's accelerator (holdouts/1RB1RD_.../py/far.py, ws.py, cyc.py) runs THIS machine unchanged: no halt to 2^1874 steps in 60 s.
## Findings so far
Canonical visit: tape = `1 0 0 w 11110 x X` (tokens "0 1 0 6 4 5 X"), X = level list.
- drain: X = w^a 00 1^b 0 R -> w^(a-1) 00 1^(b+15) 0 R (3 visits)
- drain end: 00 b R -> (form "0 1 0 6 5 4 (b+6) R")
- rebuild of run b with next level words: 4 101 6^8 00 60 R -> 6^16 00 115 R ; inside: run -> x^16 then each round x^2 -> one w added to next block, d+=5
- build: 6^k 4^2 6^c 00 d R -> 6^(k+2) 4^2 6^(c-3) 00 (d+15) R
## Edge (kernel, done)
lean/EdgeCert.lean (bbtools.ctl M 4 lean H39050 Blank) + lean/Edge.lean: halts_iff_left_edge (copied from 1RB1RA_1LC1RE_... Edge.lean, certBL=[17]). check.sh ALL CHECKED (~95 s).
So a halt = B reads 0 with only 0s on its left (0^inf B> 0). In 1e9 steps (c/b0.c): 10215 B0 events at distance 1 from the left end with left cell 1 (pattern 1 then blank) = near misses, every drain cycle.
## symtm macro rules (proved by symbolic run, to put into Lean)
drain: '0^inf A> 0 1 0 0 1111110 11110 111110 (1111110)^a+3 0 0 1^b 0 R' -> same with ^a+2, 1^b+15 : 144a+742 steps
build: '... 111110 (1111110)^k+1 11110 (1111110)^c+3 0 0 1^d 0 R' -> (k+3), c, d+15 : 144c+144k+1042 steps
## accelerated run with phases: py/visits.py (ws/cyc copied from related machine), py/phases.py lists non-linear transitions
## THE DECODE (phase map), from py/fit.py on py/phases.py output (accelerated run, 30 s, 5550 transitions)
Level list X (after the fixed left prefix 0 1 0 0 w 11110 x): blocks w^a, separators 00, runs 1^b 0, small junk.
- drain round: w^a 00 1^b -> w^(a-1) 00 1^(b+15)   [Lean drain_c / drain_iter]
- drain end: 00 1^b R -> (tag 5) 4 1^(b+6) R
- REBUILD of run B = b+6 = 12q + r against next level:
  merge (next = w^c 00 1^d): -> J_r w^(c+q+al_r) 00 1^(d+5q+be_r)
     r=1: J='00 5 6 5' al=-3 be=10 ; r=2: J='6 4' (build start) al=-4 be=45 ; r=4: J='6 4^2' al=-2 be=10
     r=5: J='' al=0 be=15 ; r=7: J='00 10 00 5' al=-5 be=35 ; r=9: J='6 4 5' al=-2 be=15 ; r=10: J='00 5' al=-2 be=25
     r=11: J='6 00 10' al=-2 be=15 ; (r=0,3,6,8: rarer, not fitted yet)
  barrier (next = '6 10' w^c 00 1^d): -> J_r w^(q+al_r+2) 00 1^(5q+be_r-5) w^(c-2) 00 1^(d+20)  (new level)
- build: w^K 4 w^C 00 d -> w^(K+2) 4 w^(C-3) 00 (d+15) [Lean build_c/iter], also with 4^2.
- the junk J_r is then processed as small runs by the same rules (e.g. '00 5' -> '4 11' -> '6 00 10' -> '00 20' -> '4 26' -> '6 4' build)
- growth per phase ~ 5/3 (a words -> 15a ones -> 15a/12 words + 5*15a/12 ones)
## DONE (9 Dec): commit 28c3c147 in /home/user/wt/m08; patch /mnt/project-files/merge-train/incoming/decode-first-1RB0RE_1LC0LE.patch
Full rebuild table: r: J, al, be = 0:'6 4 00 5',-3,10 1:'00 5 6 5',-3,10 2:'6 4',-4,45 3:'00 8 5',-2,10 4:'6 4 4',-2,10 5:'',0,15
6:'6 4',-1,10 7:'00 10 00 5',-5,35 8:'4 8 5 5',-3,20 9:'6 4 5',-2,15 10:'00 5',-2,25 11:'6 00 10',-2,15 ; barrier: al+2, be-5, next (c-2,d+20)
far.py 240 s: 2^6063 steps no halt. Odds: proof / probably-not / blocked / log10 -2 / low.

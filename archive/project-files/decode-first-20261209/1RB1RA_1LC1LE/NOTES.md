# 1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB--- first decode (agent m05, 9 Dec 2026)

## Findings so far (computed, python sims in /tmp/m/py, copied here as scripts later)
* Tape = L (left counter) | W0 cell | W (right counter). W0 cell fixed in an epoch (-154 in current epoch since 1,354,998).
* W read in 4-cell digits from W0+1: 1111 = 1, 1010 = 0, plus obstacles '<' = 1011, '>' = 1110.
  W is a BINARY COUNTER, LSB at the left. Each "tick" (head enters W0 in state A, W0 = 1) increments it by one:
  A passes 1111s, turns the first 1010 into 1111 (A0 1RB, B1 1LE, E1 0RE x2, E0 1LF, F0 1LB, B0 1LC, C1 1LD),
  then D/C sweep left turning 1111 -> 1010 (D1 0LC, C1 1LD). Exit in state C at W0-1. Cost 11+8d steps (d ones passed).
* '<>' (= blocks 1 0 1^5 0) is transparent to the carry both ways. '<1^s>' is transparent and the carry skips the next
  s digits (they stay unchanged) -- tested isolated.
* L = '11' + (j-1) digits 0000/0001 (MSB left) + '000111' + W0, at every tick start (head at W0 in state A).
  It counts the ticks; at 2^(j-1) it overflows: head reaches lo, tape 'C>0 1 0 1^(4j+1) 0 W' (the known overflow
  moment), L grows by one digit (4 cells left). So period j has 2^(j-1) ticks, W gains 2^(j-1) per period.
* Epoch ends when W's carry runs past its active digits into the end ('<' + blank): the tail is rewritten with a
  one-cell shift; later a tick returns in state D (not C) and the left side is rebuilt (restructure).
* Halting: only F reading 1. F is entered by E0 1LF; halts iff tape reads '1 0 B>1' (B1 1LE, E0 1LF, F1).
  In particular the D/C return sweep meeting an aligned 0-digit 1010 in D phase halts.

## 9 Dec, ~05:00Z
* Tick cost (computed, exact on 10^5+ ticks): 42 + 18*cL + 8*d + 34*(#'<>' crossed) [+ 34+68(2^s-1) per '<1^s>' crossed].
  cL = trailing ones of L (L carry), d = trailing 1111 digits of W. L overflow tick costs 42+18*j.
* L carry mechanism: digits 0001/0000 (MSB left), the fixed digit F=0001 left of '11 W0'; unit (C on p3 of a 0001
  digit, X=0111 right): <0,0,0,1 | 1,0,1,1,1> -> crosses one digit leftwards, 14 steps, leaving 1111 (cross_l form).
* '<1^s>' obstacle: carry crossing costs 34+68(2^s-1): it is an embedded s-digit counter that is cycled fully;
  the s digits after it are left unchanged (skipped).
* scripts/accel.py: exact accelerated simulator (direct sim + jumps over regular ticks with counter arithmetic).
  VERIFIED: 86 checkpoints (full tape, head, state) identical to direct C simulation (scripts/snaps.c) up to
  step 150,892,524,470 -- through the restructure at 1.5089e11.
* Restructures (W0 moves): 1,525 / 4,520 / 166,083 / 1,354,998 (W0=-154, epoch j<=32) / 1.50892e11 (W0=-283,
  j<=47) / 1.94013e15 (W0=-450, j<=73) / 3.36183e23 (W0=-743, j>=42 when stopped). accel run reached 3.36e23
  with no halt (beyond 1.5e11 NOT yet verified; later epochs have nested inner counters -> slow).

## 9 Dec, ~06:30Z
* LEAN DONE (kernel, ALL CHECKED): lean/Macro.lean (w_inc, l_inc_succ, tick, tick_overflow) and lean/Period.lean
  (tick2: one tick = L+1, W+1 on bit lists; ticks; period: overflow to overflow, W gains 2^n if room).
* CORRECTION: the far run reported above (1.94e15, 3.36e23) used a WRONG cost for '<1^s>' regions; discard it.
  '<1^s>' + next s digits is an inner counter: a carry crosses it unchanged but its cost depends on where '<>'
  sits inside (memoised by direct isolated simulation now). Also fixed: '<>' before the first W digit (cost per tick).
* scripts/accel.py (= repo py/accel.py) v6: matches all 108 direct-simulation checkpoints at common times up to
  1.509e11; second check (27 points to 1.577e11, after the restructure) running.

## 9 Dec, ~07:30Z
* accel v6 verified: 113 distinct checkpoints identical to direct simulation up to 157,688,608,909 (incl. restructure
  at 150,892,497,180).
* Far run (v6, computed only): restructures at ~1.94395e15 (W0 -> -450) and ~3.36186e23 (W0 -> -743); epochs reached
  j = 47 and 73; stopped at 3.365e23 (epoch W0=-743, j=63), slow there (inner counters simulated cell by cell).
  farrun_lo_events.txt has the lo-change events.
* NEAR MISS: halting needs '1 0 B>1'. c/near.c: in 2e9 steps, B on a 1 117,647,057 times, NEVER with a 0 on its left.
  Run to 1.6e11 in progress. => invariant 'B on a 1 has a 1 on its left' looks true; CTL around it = route to proof.
* Odds: route proof, outlook probably-not, target word.
* Drafts: scripts/readme_mid.md, scripts/upd_status.py (status.json updater).

## 9 Dec, resumed by a second agent (after restart)
* check.sh ALL CHECKED with Macro.lean, Period.lean; segments.py "all segments found".
* README written from scripts/readme_mid.md; status via scripts/upd_status.py (copy fixed: j=63, outlook "unlikely"
  (board_page vocabulary; "probably-not" unknown there), p_ever "about 0 (structural)").
* near.c 1.6e11 rerun in progress (2e9: 117,647,057 B-on-1, 0 with 0 on left).
* near.c 1.6e11 done: B on a 1 9,411,764,705 times, 0 with a 0 on its left. DELIVERED: commit 1 on a6944221,
  patch /mnt/project-files/merge-train/incoming/decode-first-1RB1RA_1LC1LE.patch, README line appended.
  Odds: route proof, outlook probably-not, target word, log10_p_ever null (structural).

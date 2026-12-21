# F05 start twins, 9 December 2026 (thread "Prove the F05 start-twin condition")

## Loop acceleration (accel.py)
1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD--- (F0 = 0LD) was stuck just past 10^22: one unclean visit runs a bounce loop
of ~10^10 iterations next to a long (0010)^n run, which the run-length simulator did one iteration at a time.
accel.py detects such loops (same signature: state, words, lengths clamped at 256, parities; no nested visit or
F-event in between; three equal difference vectors => the affine iteration map has that vector as a fixed point)
and jumps over them exactly (steps quadratic in the jump, head kept away from the visit's left exit).
Checks: identical left-end events and F-events vs the plain simulator for 0LD--- to 1e22 (jumps fire) and for
0RA---, 1RA---, 0LD---/start-C to 1e60; resid0LD.py reproduces the old 0RA--- residue table exactly.
Speed: 1e22 in 0.9 s (was 62 s), 1e100 in 32 s.

## Results
- 0LD--- pair (1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD--- / 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---): lists agree
  (C = A with +16 in block 1) at every left-end event checked (cmp2.py to 1e100: 278 events; longrun jobs
  *-startwin-1e1000 log a hash of each list, compare.py). First block 10 -> 6 at event 238 (b2 = 8).
- Residue table for that table (resid0LD.py): b1=4 parts at r in {6,8,12,14,18}; b1=6 at r in {8,14}; b1>=8 none.
- 0RA--- start-A run extended from 1e1000 (job *-firstblock-1e2000).

## Why RoundGood is not proved
RoundGood at every event = the first-block walk (moves only at block-2 run-outs: +2, -2, -4, or reset to b3-22/-52/-82
by r = b2 mod 18) never steps below 4 before a reset.  Run-outs need a positive drift b3 - 5 b2 made at a merge, and
r and the drifts come from the deep blocks: the same Collatz-like data that decides halting.  No invariant excludes
the bad residues (both 1LC--- and the 1RA--- near miss show they occur), so a proof would need control of the
whole orbit, i.e. at least as much as a non-halting proof of the start-A machine.  Status: survivors stay conditional.

## Final state (9 Dec, 03:00Z)
- 0LD--- pair: agree at all 1,490 left-end events to 10^545 (jobs *-startwin-1e1000 stalled at 10^544 when the
  thread's machine slept; resumable with longrun run).  0RA--- start A: 10^1077, first block 6, no block-2 run-out
  (job *-firstblock-1e2000, resumable).
- Patch: merge-train/incoming/f05-start-twin-accel.patch (accel.py, start_twins_accel.py, EQUIVALENCES.md section,
  equivalences.json: 1LC--- pair -> parted).  No busycoq work: RoundGood not proved.

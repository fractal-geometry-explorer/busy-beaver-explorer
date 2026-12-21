# State-C run: structure found while looking for a nonhalting proof (6 Dec 2026)

Data: replay of the 458,047 driver commands (`replay.py`, about 25 s), snapshots whenever the head is at a tape end
or a side call (`.b`) runs. Coordinates are DeepMind's (machine qi, mirrored table), so "right" here is the holdout's left.

1. Block form. With the head at the left edge, the tape is a row of blocks `101111111^n_k` (n_k up to about 10^110)
   separated by short separators from a small vocabulary (`111111`, `111111111111`, `101111101111`, `101111`, ...;
   99 distinct short separators over the whole run, about 12 common). 177 blocks at the end of the run.
2. Countdown law (exact, checked over about 1,800 sweeps). Number the blocks k = 1, 2, ... from the right end.
   Every sweep, block k loses exactly 4^(k-1) copies, for every block except the leftmost, which roughly doubles
   (from two sweeps only). So each block carries a timer T_k = n_k / 4^(k-1) and all timers tick down by 1 per sweep.
   At the end of the run the timers are T_1 = 1735, T_2 = 52,895, T_3 = 649,262, ...; the smallest are T_1 = 1735,
   T_26 about 1760, T_109 about 2375, T_13 about 2494.
3. Exhaustion of block 1 (synthetic test, `synth.py 1728 12000`: the end-of-run tape with D = 1728 sweeps subtracted
   by the law above, then 12,000 driver commands). No halt, no glider, driver never stuck. Block 2 takes over as
   block 1; its timer becomes 4 times larger (its weight drops from 4 to 1) and keeps ticking. Sweeps then cost about
   700 commands each instead of about 240, so the driver cannot follow this regime far.
4. Not yet understood: what an exhaustion does to the separators and to the leftover n_k mod 4^(k-1), and how new
   blocks are born at the left end. A halt (B meeting `1 1` in a rightward pass, holdout orientation) can only come
   from one of these events.

What a proof would need: (a) one sweep as a parametric lemma (all blocks k lose 4^(k-1)); (b) the exhaustion rule;
(c) the birth rule; (d) a closed family of separator patterns preserved by (b) and (c) that never contains `1 1`
in front of B. (a) looks feasible. (b) decides everything: if the outcome depends only on bounded data, a closed-family
proof is possible; if it depends on all base-4 digits of the leftover, the system is Collatz-like and a proof is unlikely.
Next experiment: an event-driven simulator that jumps from one exhaustion to the next with exact arithmetic and
records the event catalog.

## Update, 6 Dec 2026 evening: event explorer

- Driver speed: `FARK=6` (skip the lookahead BFS when the head is more than 6 runs from both ends) gives about 5x more
  commands per minute (6,002 vs 1,200 in 150 s from the end-of-run checkpoint). Commands are still checked by the engine.
- Left end: blocks are born there with small timers (tens to hundreds of sweeps) and merge every few sweeps, so it
  cannot be jumped over. Long-lived blocks further right behave as passive timers.
- Real exhaustion near command 24,850 (block k=3 ran out): it also removed its right neighbour (n = 5,433) and the block
  beyond lost about 3 x 5,433. Exhaustions are arithmetic carries, not just deletions.
- `explore.py` (jump right-end blocks by the law, then run the exact driver through the event, re-check the law):
  event 1 (block 1 runs out, 1,735 sweeps after the end of the run) passes with no halt, no glider, driver never stuck
  (`ex1.log`, post-event tape `ex1.log.ev0.pkl`). After it the right end is in a different regime: the tape alternates
  between two forms at the left-edge snapshots, and the 4^(k-1) law in its simple form no longer fits (`ex2.log`).
  So the jump simulator stops after event 1 until the new regime's law is derived.

## Update 2026-12-07 ~11:45 UTC: explorer reaches a glider at event 26

- The event explorer (explore2.py, exploratory: it jumps by the measured per-sweep losses, which is not yet proven) passed events 0 to 25 with no halt. In every event the per-sweep losses measured afterwards were exactly 4^(k-1) for the k-th block from the right.
- 2923 commands into event 26 (a run-out of the rightmost block, timer ~7.48e24 sweeps), DeepMind's glider check (qJ, `glider()` in engine.py) fired.
- Raw-machine sanity check from that config (300,000 steps of the plain transition table): no halt, the head moves steadily into blank tape (+8 cells per 1000 steps) and never moves back more than 3 cells. The trail right next to the head is the fixed pattern 0 11 0 11111 0 111111.
- Files: events_explorer.txt (full event log), glider_state_event26.pkl (explorer state; 'c' is the config at the glider).
- What is missing for a proof: the jumps. Each jump subtracts D*w_k from the right 40 blocks; this needs a lemma (one 12-unit period removes w_k copies from each block, for all large enough counts) and its iteration, inside DeepMind's command framework or in Lean.
- Bugs fixed today: counter step cap 2^400 (was binding past 10^127), float jumps past 2^53 (now exact Fractions), events.txt written after COMMIT kept checkpoints from publishing.

## 2026-12-08: explorer v3 predicts a HALT (evidence, not proof)

- v3 (phase bug fixed: jumps in whole measured periods, signature includes small far-end counts) ran from the true orbit.
  Events 0-17 passed; at event 17 the outermost far-end block ran out and the far end rebuilt itself (no halt).
- Event 18 (outermost block, 29,934,939, runs out again; jump 29,934,864 time units, period 12) ends in HALT
  63,243 driver commands after the jump. Files: analysis/v3/{pre18.pkl, halt.pkl, events_v3.txt, t18.py}.
- Checks (driver settings BFSN=120 FARK=6 as in the job):
  - Re-running from the saved mid-event state: HALT at command 63,243 (exact reproduction).
  - Re-doing the jump from the pre-jump state: HALT at 63,243.
  - Jump one period (12 units) shorter: HALT at 72,101 (one period later, same end).
  - Left-end region replaced by the one from event 16 (far 150 runs kept): HALT at 61,217.
  - Jump five periods shorter: HALT at 107,839 (about 8,919 commands per period, same end).
- Caveat: the explorer freezes the left-end region (blocks beyond the 40 nearest the far end) during each jump,
  while the true orbit churns it. The swap test says the halt does not depend on that region, but this is not proof.
  The halt time is far beyond direct simulation, so a proof needs the closed-form (mixed-radix) description.

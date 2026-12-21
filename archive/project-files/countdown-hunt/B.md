# Group B notes (21 November 2026)

Machines: R11 family (1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB, 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD,
1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD, 1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---,
1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---, 1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---) and R04
1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF.

(work log, newest last)

## 1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---

Model: lean/Model.lean halts_iff_model (counter model, rounds). State before today: no halt to round 561,525,639
(py/cycle.py); one charged pair (residue 1), 208th from the right; README said the deciding event is ~2.7e12 rounds out.

New: the groups from the charged block X to the right end evolve on their own (a group with q groups to its right
is passed 3^q - 1 times per round whatever is left of it). py/rightpart.py runs that part alone, with two
never-dying sentinels in place of the front and nothing fed into X (merges only add to X), events by the exact
model, whole runs of rounds in closed form between events. Test: 58,000 round starts vs skip.py, 0 mismatches
(rounds 2000..60000, through the A phase of round 49,668).

Run from the round-561,525,639 state (seconds):
- right-end events at rounds 906,304,366/367 (D, two groups merge), 14,812,159,822 (D D), 16,952,683,090 (D),
- **an A phase in round 16,952,683,091** (last group runs out with two empty groups at the end; the counter wraps
  ~4.6e12 times without new front blocks). This is the next deciding event, about 30 times the current round count,
  not the 2.7e12-round race.
- Up to that round the front cannot reach X (X's left neighbour has lifetime 8e10 rounds) so the right part,
  X included, is exactly what rightpart.py computes; the charged block outlives its right neighbour there.
- Zero-feed continuation past it: X outlives every right neighbour (lifetime ratio 1.59..2.16) through 20 more A phases and all right-end
  merges until the list is down to 5 groups (round ~9.2e108), where the charge disappears. So the charge made in
  round 49,668 never causes a halt by itself, as long as some front group survives every A phase to its left
  (heuristic: the front's lifetimes are boosted x9 by every death to their right).
- What decides halting: new charges are made at A phases (first-group runouts merge into the front block and can
  break n0 + d1 = 1 mod 3). The A phase of round 16,952,683,091 needs the exact front at that round; cycle.py would
  need ~40 hours to get there (1.7e5 rounds/s at 25k groups, slowing).
- Forecast (heuristic): today's front (round 613,061,665, 25,614 groups) + the right part just before the A phase,
  A round by the exact model (26 min): 33 front groups run out, n0 + d1 = 2 mod 3 afterwards, so a new charged
  pair is born at the front; its left block (newborn front block) has lifetime ~6.6e22 vs neighbour 5.4e21.
  skip.py 100,000 rounds on from there: no halt, two charges. Same story as round 49,668.
- Files: holdouts/1RB1RF.../py/rightpart.py (test / run / probe), README section 21 Nov, status.json two claims
  (trusted: the next deciding event; heuristic: the forecast). Bound unchanged (round 561,525,639).
- Next step for whoever continues: a closed form (or hierarchical macro) for the young front's cycle, to reach
  round 16,952,683,091 exactly; then run that A round with rightpart.py's exact_round on the full list.

## 1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC--- (b2) and 1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA--- (b1)

Note: regaccel.json says 36 digits, but the README/status of both already have trusted runs to 6.1e135 (py/lean.py,
closed-form jumps over periods of the low system). Exact cycle law (from the 20 Nov notes): per cycle the oldest
segment loses 2 blocks, digit j loses 3^j, steps x9. Next deciding events: b2's oldest segment (118 blocks at
6.1e135, 2 per cycle) runs out after ~59 cycles, near 1e192; b1's second segment near 1e228. Both already probed
ahead of time (py/probe.py): no halt.

Today: continued b2 with py/lean.py from data/b2_lean_last.txt. Learning a long period of the low system
(4,257,468 sweeps, Brent) costs ~45-60 min each time it is not cached, and the in-memory cache was lost between
runs. Added LCACHE_FILE (+ PYTHONHASHSEED, the cache index uses hash()) to lean.py so learned periods persist
across runs (127 MB pickle). Result so far: one more cycle, 6.12e135 -> 5.51e136 (far end [0]b2_3 [116]T: the
oldest segment 118 -> 116, on the law).
Final for b2: one more cycle after that, to step 4.96e137 (138 digits, exact; far end [0]b2_3 [114]T). Stopped
while learning the next new period. Next deciding event unchanged: oldest segment out after 57 more cycles, ~1e192
(already probed: no halt). Files: b1 folder py/lean.py (LCACHE_FILE), data/b2_lean_last.txt (new end state),
data/b2_lean3.log; b2 README section + status claim; b1 README short note. b1 not run (next event ~1e228).
State copies: /mnt/project-files/countdown-hunt/B_state/.

## The other machines (not worked on today, bounds unchanged)

- 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB (c1): regaccel 4.30e179 steps. The README's forecast for its next collapse
  (the 370-block segment, ~62 cycles, near 1e38) is far below that bound, so it passed without a halt.
- 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD (c2): regaccel 3.89e196. No law for the far-end generator or the collapses
  yet, so no deciding event is known.
- 1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD: regaccel 1.70e195 (halts_iff_hybrid in Lean). No deciding event known.
- 1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF (R04): regaccel 2.67e128. Per visit of the left end, nonempty block i
  loses 4 (i=1) or 3*4^(i-1); the right-end growth has no law yet, so no deciding event is known.

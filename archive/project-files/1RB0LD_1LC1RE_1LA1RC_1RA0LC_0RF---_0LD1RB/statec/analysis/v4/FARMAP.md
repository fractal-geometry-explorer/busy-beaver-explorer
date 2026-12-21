# Far-end per-cycle map and explorer v4 (thread "Write the far-end map for 1RB0LD_1LC1RE", 2026-12-09)

## Per-cycle map at event 18 (from v3's pre18.pkl, jump D = 29,934,864 applied)
Digits in DeepMind's form q0(p) ++ W^n (W = 101111111), listed near -> far, k = 1 is the last digit.
- One cycle = 6 units = 4,467 driver commands, from one full side-call batch (front k = 2.048e244, 400-term series) to the next.
- Far digits at cycle start: ... (D15, x4) (D15, x3) (D15, x2) (D11, x1) (D6, 3) then tail word 1.
- Per cycle, for every k = 2..404: n_k -> n_k - 1.5 * 4^(k-1) exactly (k=2 is v3's block 1, losing 6 = 1 per unit).
  The last digit (D6,3) passes through (D7,2) (D8,1) (D9,1) (D11,0) (D15,1) (D17,2) and returns.
- Front block and the left part of the tape are identical every cycle.
- Digit k=405 (D13) is a reservoir: R -> 3R + 57 * 4^403 per cycle (exact over 8 cycles, cyc.py / tr3).
- Checked exactly over 8 consecutive cycles (n = 66 .. 35,802 commands after the jump).

## Problem with the v3 halt prediction
v3 jumped only the 40 far blocks and froze the rest. At pre18, near digits have timers (in units) of
0.75, 75, 75, 99, 123, 177, 201, 292, 721, ... (timers.py), far below the 29.9M-unit jump, and the reservoir grows x3/cycle.
So the near end goes through many events v3 never simulated. Also: from the true-orbit start (start.pkl, 1.38M commands)
the near end is NOT yet periodic (run count grows 686 -> 702 over 30k commands, no repeating signature).

## Explorer v4 (explore4.py)
Jumps every count on the tape: snapshots after each .b, counts >= 50 masked, per-count law x -> a x + b fitted
over 3 periods and checked on a 4th (a = 1 or integer a >= 2), jump limited by every decreasing count.
Jobs: ...-statec-v4-true (from start.pkl) and ...-statec-v4-pre18 (from v3's pre18 state, not the true orbit).

## Results of the v4 runs (2026-12-09 01:50-03:35 UTC; both jobs stopped, checkpoints kept)
- v4-pre18: jump 1 (6 cycles) worked with the x3 reservoir law. Then a near digit ran out (as its timer predicted).
  After that event, no per-cycle law in 80k commands: diag.py over 3 same-signature snapshots 4,440 commands apart
  shows near counts whose per-cycle change flips sign and shrinks (ratios -2/15, -1/3), i.e. digits trading mass
  non-affinely. The reservoir reached ~5e251.
- v4-true (from the true orbit, 1.38M commands): 140k commands, run count drifting, no repeating signature at all.
- Conclusion: the far end has an exact, provable per-cycle map (above), but the near end is not periodic between
  near events and near events happen every ~10-50 cycles. A jump of the true orbit to the predicted halt
  (~4e7 units) needs a description of the near end that I do not have. The v3 halt prediction rests on the
  unproved assumption that the near end keeps feeding the far end through ~4e7 units of this churn;
  treat it as unconfirmed.
- What could still work: (1) a closed-language (CTL-style) invariant for the near end alone, with counts abstracted,
  showing it never halts and always passes calls on; then the far map alone gives the halt. (2) Characterising the
  post-event near churn (diag.py is the starting point) to see if it is a bounded transient that ends in a new
  x3-reservoir regime, in which case v4 with a 2-level law could jump it.

## Update 2026-12-09 06:45 UTC: option 2 is feasible
- The "no law" after the first near event was a transient. After each near event the near end is again:
  front D6 (~0), D14/D13, one reservoir digit tripling per cycle (now ~1e458 copies), then countdown digits.
  v4 jumps again: 6, 7, 90, 146, 170, 68 cycles (job ...-statec-v4-pre18, relaunched in 2-hour chunks).
- Timers (cycles, from mon2.py at ~490 cycles): only ~39 digits run out before 5e6 cycles (4 before 1e3,
  12 before 1e4, 26 before 1e5, 36 before 1e6), so ~40 near events remain before the predicted far-end halt,
  if events keep not creating new short timers (none seen so far). At ~25-40 min per event: 1-2 days.
- explore4.py now also stores the config after each jump in st['snaps'] (for an event-rule analysis later).

## Update 2026-12-09 ~09:00 UTC: v4 from pre18 reaches the far event and halts
- Jumps: 6, 7, 90, 146, 170, 68 cycles, then a near event (~cycle 490) merged 13 near digits (404 -> 391 counts)
  and left no short timers; jump 7 = 4,988,577 cycles straight to the far-end event (outermost far block 123 left).
  The tripling digit then had ~2.4 million decimal digits.
- driver.py's scan searches are O(bits) on such counts (doubling/binary search); driver_v4fast.py guesses lengths
  from run counts, but one more case still gallops, so the job (stopped) cannot finish the event itself.
- finale.py: same post-jump state with the huge count replaced by (n mod 12^60) + 12^60*10^400 and
  (n mod 12^80) + 12^80*10^700: both HALT after 94,813 macro commands (fin_a.out, fin_b.out).
- Caveats: start is v3's pre18 state (near end desynchronised from the far end), not the true orbit; near laws measured;
  reservoir replaced by a residue-equivalent count. Next for a proof: run v4 from the true orbit with the faster driver
  (it was still churning at 1.38M + 140k commands), then the Lean chain (per-cycle lemmas + exact event runs).

## Update 2026-12-09 ~20:20 UTC: v4 from the true orbit does not settle (stopped at ~1.5M commands)
- From start.pkl (true orbit, 1.38M commands from blank) v4 drove ~1.5M more exact commands with jumps=0:
  no signature ever recurred with a consistent law. The near end keeps growing: 686 -> 872 runs, near counts
  ~1e219 (at 360k) -> ~1e261 (at 1.4M), already past v3's pre18 shape (812 runs, ~1e243).
- So the true orbit's near end is in a growth phase that the pre18 state (near end desynchronised by v3's
  far-only jumps) never shows; the pre18 halt does not transfer to the true orbit.
- Checkpoint kept in jobs/...-statec-v4-true (retry to resume). Options: let it run much longer (days at ~40 cmd/s,
  no guarantee), or characterise the growth phase (digit births at the head end) as its own law.

# B-overflow transients of 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC (leads-50-20261207 item 17), 7 Dec 2026

Patch queued: merge-train/incoming/b-overflow-transients.patch (README section "The transients tabulated").

Results
- E-mode leaves block value v(w) = 8*floor((2^(w+1)-7)/81), w = 13..1200; (G' start, t end) periodic in w, period 54.
- Clean-up leaves a travelling "2 1" at 57 of w = 13..400, first w = 36. At w = 36 it crosses 40,722,649,898 zero
  words, arrives 2,950 E-sends before the B-overflow and builds an end counter (words 1100/1101/0100/0101) + row
  (1001)^k. No steady visit after that: H of nonhalting_of_transients is false (model; flip checked on real machine).
- Whole-tape RLE model (rlmodel.py): no halt to w = 2,359 (run continued past 2,400). End counter 5 words from
  w = 36, 4 from 74, 3 from 317. Row grows 2 words every 3^(k-1) E-sends with k counter words (endc2.py).
- endc3.py: with 0 counter words the row turns into a 1000/1011 counter (synthetic).

Next
- Decode the end counter exactly (digit map of 1100/1101/0100/0101, what an arriving 2 1 adds, when the top word
  becomes a row word) and predict the widths where it shrinks to 2, 1, 0 words; then what happens at 0.
- Port rlmodel.py to C to go much further if the shrink to 2 words is far off.
- Lean: the E-mode 243-bounce window cycle and L's 3*2^w law give the closed form.

## 7 Dec, check-in follow-up
- endcounter.py: arrival of "2 1" shrinks a 5-word counter at 7/81 phases, 4-word at 1/27, 3-word at 0/9 (always
  lands in phase 1). Arrival absorbed within ~40 E-sends; row defect repaired locally.
- Clean-up random test: 4,800 digit strings (1..60 digits) x all 36 t: always clean or exactly one travelling 2 1.
- Proof plan: Lean closed form (E-mode 243 cycle + L law), clean-up as carry automaton for all digit strings and
  36 schedules, travel margin, 9 arrival cases, end-counter cycle + row rules. Patch: end-counter-stable.

## Lean pieces (7 December 2026, later)
Queued in merge-train/incoming/end-counter-stable.patch (5 commits on branch claude/project-thread-dgnr5f):
- Block.lean: asend (+1), ezeros/zback, esend (1->h, h->0, 2->0 & +4 above).
- Cleanup.lean: one_step (T3 map), cleanup (to zeros or P = 2 1 behind zeros), travel.
- Endc.lean (py/endc_lean.py): Rt m = (1001)^m 1 blank; trip; cyc0..8, phase_step, counter_cycle (+2 row words per 9 sends); arr0..8, arrival (needs m >= 5; ends at phase 3 or 7, 2 zero words gained).
- Window.lean (py/window_lean.py): 185 G' + 167 t + 17 I region passes, any tape left/right; returns from block hand q in {B,D}.
Still to do: compose passes into bounces (with sends as ASend/ESend hypotheses), the closed form (E-mode 243-cycle with
L's counter via Dense.lean: 3*2^w bounces per mode), the travel margin, and the final glue to a non-halting theorem.

## Plan for the final non-halting theorem (7 Dec 2026, 09:45 UTC)
Done in Lean: Block, Cleanup, Endc (k=3 counter), Window (region passes), Lmode (epoch_L: L's law for any right-side
invariant P k R; RB, Reaches, Sends with append/split). Thread "Compose window passes" writes Bounce.lean:
win<i>, bounce_at i (Sends bounceSends[i] c c' -> RB bounceMode[i] (app win_i c) (app win_succ c')), orbits with
pre-period + cycle (A: 81, E: 243), homogeneous send lists, send order facts.
Epoch proof via epoch_L with P k R := exists b, R = app (win k) b /\ Rem k b, where Rem k b := exists f good,
Sends (remaining sends after bounce k) b f (backward chain: no determinism needed; split with Sends.split).
Block chains needed: A-sends: Sends (replicate x A) (num v) (num (v+x)); A-mode E-sends: counted clean-up (exact
count function cnt u, plus bound <= 2n+8), travel (K' sends), arrival (<= 29), then counter steps (any number).
End regimes (from results/rlmodel): w <= 35 plain end (zeros then blank; a visit appends a zero word; Z doubles);
w = 36 the 2 1 arrives with 2,950 sends to spare and builds a 5-word counter; Z stays 40,722,649,898 (+2 per arrival);
k = 5 from 36, 4 from 74, 3 from 317. Need generated k=5/k=4 phase cycles and arrivals, plus plain-end arrival.
Margins: exact (decide) for w <= 36ish, symbolic for larger w (E-sends ~ 16/81 * 3 * 2^w >> Z).
Base: blank tape to the first E->A flip (w = 13) in this form: still to connect with the existing native run.

## 7 Dec: bounded theorem done
EpochB.lean + EpochG.lean: no_halt_bound (flip of every width 318..31,814,570,200 reached). Patch b-overflow-bound-lean.patch queued.
Bound is Z0/2 limited (formal cleanup keeps n digits); sharpening cleanupN to drop leading zero digits would give ~6.4e10.

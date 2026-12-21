# NOTES: 1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB (decode-first 2026-12-09, worktree /home/user/wt/m03)

## Findings so far
- At visits (B extends right end) the whole region R is pairs (x,1) left->right: a=01, b=11 (bit x). Checked at every
  visit of the true run 9306..9370 (every cell). Reservoir = (b a a a)^* left->right? (bits 1000 read from block side).
- Block word 10111010 read leftwards = left->right 01011101 = pairs a a b a.
- Leftward pass = transducer with 3 modes (state on arrival at a pair's right cell '1'):
    C: a -> (11), E ;  b -> TURN (D1 -> 0RA)
    E: b -> (00), E ;  a -> (10), F      (E1 0LE erases 1s)
    F: a -> (10), C ;  b -> TURN (B1 -> 1RA)
  The block (a b a a read leftwards) is crossed in C-mode -> C-mode, one word per cycle.
- HALT: only chain E0 -> F1 -> B0 -> C0, i.e. E reads 0 at p with cells p-1,p-2,p-3 = 1,0,0.
  In pair terms: F-mode reaches the LEFTMOST pair and it is a (01) (equivalently E-mode at pair 2 = a with pair 1 = a).
  Interior of R has no '00', so only the far end can halt. Measured: E reads 0 with left (1,0,0) never on true run.
- Small-block models from blank: 26 events in 1e6 visits, no halt; far end after events always starts "0 11 ..." (pair1 = b)
  except transiently (visit 95: pair1=a).
- Random-region model (small.c NP=16 N0=2, 300 runs): halt hazard by event index 19%,9%,2.3%,1%,~1% (4-11), 0/550 for 12+.
  All halts are inside the event's far-end rebuild ("0 0 C>0 1 0 1 0 0 0 ...").

## Later findings (04:00)
- Exact sweep model py/sweep.py (pair level) agrees with true run (vsim) at 600 consecutive sweeps from 9310.
- Visit form V(X,n) = X 1 (01011101)^n B> 0^inf. Lean (lean/Macro.lean, ALL CHECKED, kernel only):
  * sweep: (h: ∀T, steps s <X, 1 1 T, C> = some <X', T, A>) -> ∀n, steps (8n+1+s+12n+1) (visit X n) = some (visit X' n)
  * halt_pattern, halts_iff_pattern: halts iff reaches E on 0 with left cells 1,0,0.
  * Rules.lean (py/rules.py via symtm): c_a c_b e_b e_a f_a f_b block_left block_right reservoir_left.
- c/sweepcheck.c: every sweep is of the form of `sweep` except the event sweeps (return arrives in D): after visits
  1, 5, 24, 91, 94, 9305. Exact to 9400 and cut-block to 4e6 visits; pairs (x,1) hold at every visit (2000 pairs checked).
- Depth records (cells from block side) in epoch 3: 172@2467, 220@40083, 260@186131, 300@877299, 316@1509283
  (15.6 cells per doubling) -> front reaches far end (~18400 cells) after ~2^1180 visits.
- Random-region model (small.c NP=16 N0=2, 1316 runs): hazard per lo-event: ev0 18%, ev1 7%, ev2 1.3%, then
  ~0.3-1%; events>=12: 7 halts / 2698 trials (0.26%). Halts are in the far-end rebuild after E erased to blank:
  "0 0 1 [E>0]" with D coming from an erased zone.  Machine-made events (true run + blank small-block): 0 halts / ~70.

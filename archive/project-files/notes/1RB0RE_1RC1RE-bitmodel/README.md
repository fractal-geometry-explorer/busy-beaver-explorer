# 1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA: bit model, state of work (26 Nov 2026)

In the repo: holdouts/1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA (README section "The bit model", py/bitmodel.py,
c/model.c, c/allwords.c). PR 610 of busy-beaver-explorer. Technique-C screen and closure checker: PR 608
(holdouts/recent-proofs/followup/lap-carry-transducers.md).

## Model (computed, not proved)
Tape at a left-end turn (D on leftmost cell): w0 1 w1 1 ... wm 1, w0 = 0. One round trip: w -> g(w) ++ tail.
g: 4-state automaton from X over w1.. : X:0->P/1,1->X/0  P:0->X/1,1->Y/0  Y:0->X/0,1->Q/1  Q:0->Y/0,1->Y/1.
Pass ends P: tail 10. Ends Y: tail 110. Ends X or Q: machine halts in that lap.
Exact from lap 3 (step 15, w=001). 20,000 random words agree.

## Mechanics cell by cell (for the Lean proof, not yet started)
- Rightward pass rewrites the pairs in place: (w_j,1) -> (o_j,1), o = g(w). Movers E,F,A,B step right one cell each.
  When B reads 0 it writes 1 and C makes a leftward excursion: C runs left over 1s; at a 0 it writes 1 and D looks one
  further left; D on 1 writes 0 and C goes on (the 0 moved one cell left); D on 0 leaves it and turns right as B.
  So an excursion runs left to the previous "00" and its length is unbounded. The return trip rewrites again.
- Then right_end (rule in lean/Rules.lean), then the leftward C sweep moves every 0 one cell left, then left_end.
- So the Lean proof needs an invariant for the half-processed left part with a repeat count. tools/py/bbtools/symtm.py
  can prove rules with symbolic repeats; the induction over the word is manual.
- Alternative: a generic Lean checker for crossing-sequence certificates (Hennie's argument) would prove this model
  from a finite tile set and serve technique C for every machine. Larger, reusable.

## Growth bound: findings
- On the block (0011)* every state and phase re-enters the cycle X P X X within 10 bits.
- Halting words with long block tails exist (9 of 2,048 twelve-bit words with 20 block bits), and zones can outrun
  the word for a while (273 bits in 96 laps). So no invariant of the form "zone then enough block".
- Real run: zone at 0.42 of the word through 500,000+ laps (c/model.c). Prefix of n bits has period 2^k in the lap
  number (g is invertible on each length). Zone looks pseudo-random; no closed form found.
- Open: a bound for the orbit of 001. Ideas not tried: dual automaton (columns as 2-state transducers on the time
  stream of states), activity growth of g in the sense of automaton groups.

## Update 26 November 2026, 11:00 UTC: the model is proved in Lean

`holdouts/1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA/lean/BitModel.lean` (pull request 613): `lap` (one round trip is one
step of `next`, for every word), `start` (word `0 0 1` at step 15), `halts_iff_model` (the machine halts from blank
tape iff the orbit of `[false, true]` under `next` stops; the word is stored without its leading 0). Kernel only.
So the machine is now exactly the question "does the orbit of 001 under the 4-state automaton map ever end in X or Q".
Still open: any bound on that orbit.

## Update 26 November 2026, 11:10 UTC: where the growth bound stands

- PR 613 (Lean halts-iff) merged. PR 616 has the notes below.
- Model run 1,000,000 laps from 001: no halt.
- Even-run stretches are inert: entered in X at a run start they are complemented, and the pass leaves in X. Entered in
  another state, X is back within 4 runs (0-run: X,P,Y,Q -> X,P,P,X; 1-run: -> X,Q,Y,Q).
- Tried and failed: a monotone front (last odd run and last copy state both jump back and forth), a particle count
  (odd runs grow 0.26 a lap), linearity over GF(2) (not affine), short prefix periods (period is exponential in length).
- Worst case, the active part can gain 4 runs a lap against 1 run a lap of word growth, and short adversarial words do
  halt. So a proof has to use the orbit of 001 itself. No idea left that is cheap to try.

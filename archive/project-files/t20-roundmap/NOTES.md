# T20 round map totality (leads-50-20261207 item 10), thread "Prove the T20 round map is total"

Machine: 1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---. Patch queued: merge-train/incoming/t20-qweight-law.patch.

Found 7 Dec:
- Exact law W_Q(next u) = 1 - G(u) (G = deficit increments at gains, incl. tail gains: K-like 2^-E, Q-like 2^-(E+1)).
- delta_end <= (W_Q+W_K+P)/2 ; so W_K+P<1 => next round (round words have W_Q<=1).
- a (leading Vs) never decreases (100k random words, exhaustive images <= 14 tokens).
- Images of Dyck-prefix words <=14 tokens: 249 of 136,100 die, all a<=4, W_K+P>=1.75.
- Round words (images) of random words: 0 of 997 die in 30 rounds.

Why it does not close yet:
- The bottom of each round word is the leading-ones block of the last call count (weight ~1). If no gain comes
  before it in the next round and the D-units carry through it (all K-like), it costs ~1/2 and W_K of the next
  word jumps to ~1/2. Needs c' >= 1 gains before that block, summably often -- same pseudo-random issue as
  README's "c_desc grows". Also words ending in V give a padding peak of weight 1/2 (X jumps 0.0005 -> 1.0005)
  though they survive: the per-token bound is loose at the very bottom.

Ideas not yet tried:
- Treat the descent exactly as the binary number n (bits of n_desc) and the inner part by Psi; prove the bottom
  block is handled exactly (carry vs no carry) instead of the w/2 bound.
- An exact law for W_K(next u) (K emissions + tail zero bits ~ delta_end); attempt failed on tail padding detail.
- Lean: the deficit bound + Q-weight law as a Lean lemma (step 2 of README Next steps).

## 7 Dec, check-in session (patch t20-qweight-law landed in PR 855)

Scripts copied here (run from the machine's py/ folder): bot.py fol.py dd.py exd.py rnd5.py hill.py xd.py.

- The dangerous bottom case (no gain before the trailing Q block, D-units carry through it) does occur on random
  round words: 63 of ~18,000 rounds (bot.py). X = W_K + P then jumps to ~1, but nothing died: the next round
  repairs it (fol.py: delta_end 0.5 -> 0.006 -> 0.0002; the word gets W_Q = 1/2 through one big gain at the bottom).
- Exhaustive images of Dyck-prefix words <= 14 tokens: every image with a >= 5 has delta_end <= 1/2 (exd.py).
  But hill-climbing (hill.py) finds a >= 5 images with delta_end up to 0.984 and some that die, e.g.
  VVVVVQVKKKKKVVQVKVKVKVQK -> VVVVVVKQVQQQQVVKQVKVKVVVVKQ (sawtooth body just above the head). So no a-only rule.
- On random orbits, delta_end of the next round given X = W_K + P of this round (xd.py): X <= 2^-15 gives
  delta_end <= 1e-4 next round; X up to 2^-12 can still give exactly 1/2. Large deltas are quantized
  (1/2, 1/16, 1/128 = 2^-(1+3c)): they come from the last tokens only (n_end = 1 with c gains).
- Next step: an exact finite analysis of the bottom block (leading-ones Q run + carry + modes + tail), splitting
  delta_end = delta_pre(start of bottom block) + bottom part, and a two-round potential: bottom part <= 1/2 and,
  when it is 1/2, the next round's delta_pre stays small. Then the open point would be delta_pre control only.

## 8 Dec check-in: parked
DeepMind's cryptids main 272ee41 (7 Dec, #82-#85) adds IsOdometerCryptid for this machine and its three same-table
siblings (built here, notes/deepmind-compile/main-272ee41/audit2.out; upstream-watch records it). That is their
formal "Collatz-like" classification, consistent with the pseudo-random open point above. Thread resolved; the
bottom-block / two-round potential idea above is the next lead if anyone picks this up again.

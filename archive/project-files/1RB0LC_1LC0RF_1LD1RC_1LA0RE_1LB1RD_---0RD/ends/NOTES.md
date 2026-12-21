# 1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD: the two ends (exploration, 5 December 2026)

Context: the bulk round trip is a running XOR, proved in Lean (lean/Sweep.lean, lean/Bulk.lean; merge-train patch
lead28-ca-fits). Goal of this step: decode both ends as small machines fed by the bulk, for a halts-iff.

## Findings

1. **The leftward pass has two modes.** Mode 1 groups the rightward outputs as (C-block, D-block) pairs: rule `pair_D`
   (in Lean). Mode 2 groups them as (D-block, next C-block):
   `X 0 1 (0101)^b 0 1 1 1 (1111)^a 1 1 0 D> 1 1 0 R  ->  X 0 D> 1 1 0 1 1 0 1 (1101)^b 1 1 1 (1111)^a 1 R`
   (32a+8b+40 steps, found by symtm via sx2.py; not yet in Lean). Its output is the same letter word on a grid two
   cells over. modes.py: in a pass the mode is almost always constant; it was seen to switch once near the left end.
2. **Which mode a pass is in is decided at the right end** (the block pairing seen from the right). So one bit per
   round trip flows from the right end to the left end, though the bulk itself only carries information rightwards
   (running XOR from the left).
3. **Perturbation** (pert5.py): merging two blocks 603 cells from the left end (a legal letter change, all blocks
   stay 3 mod 4) changes the left end within 3 round trips; the differences in the bulk spread rightwards in a
   Pascal pattern (340, 170, 85 differing cells), as the XOR rule says, and the left end diverges through the mode.
4. **The left end is not a small machine of its own cells plus the mode bit** (leftsys.c, 3,158 trips to 3e8 steps):
   the state and first w cells at a left visit, with the next pass's mode, do not determine the first w/2 cells at the
   next visit: 1,467 conflicts at w = 20, 351 at w = 60, 11 even at w = 120. Either the mode detection is too coarse
   (mid-pass switches, several left visits per trip: the leftward pass turns at lo+0..45 and the left end sometimes
   makes a short extra bounce) or the left layer reads deep (it absorbs the leading run of c letters, unbounded).

## Next

- Prove the mode-2 rule and a second left_sweep in Lean (same letters, grid +2).
- Define the left visit canonically (the moment the rightward pass starts block_C on the first full block) and redo
  the determinism test with the exact mode bit (pairing parity at the right end) and the leading c-run length as a
  counter. If that is deterministic, the left end is a counter machine fed one bit per trip; a halts-iff then needs
  the right end's bit sequence too, which depends on the total parity of the letter word (an XOR of Pascal rows).

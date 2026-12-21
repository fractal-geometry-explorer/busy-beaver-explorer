# F05 twins: can the window condition (NoBad) be proved? (9 December 2026)

Question: `Twin.lean` `halt_together` ties the 10 F05 twin pairs (tables differ only in D1 and F0, frame A) under
NoBad: every D-reads-1 entry with a 0 to its left is inside the pair's window (`0 0 D>1` for 7 pairs, `1 0 0 0 D>1 1`
for the 3 pairs where one twin has F0 = 0LE). Can NoBad be proved, ideally uniformly from the base-5 block-list map?

**Answer: no, not with anything available. NoBad is a near-cancellation question of the same Collatz type as the
family's halting question, with a narrower window for the W2 pairs. The tie stays conditional.**

## What was checked (scripts in this folder)

1. **No wider window works for all tapes** (`tree.py`): exploring every tape context around `0 D>1` (lazy branching,
   up to 16 known cells, 400 steps) finds contexts where one twin halts within 30 to 35 steps while the other is
   still running. So a purely local tie (bigger window, any tape) is impossible.
2. **Block-shaped tapes** (`ctx.py`, `div.py`, `div2.py`, `recon.py`): on 200 random block lists per pair, 96 to 100%
   of F-entries resync locally (or both halt), but 1 to 8 per pair do not, even with 300 known cells and 60,000 steps.
   In such a run (pair 0, list [25, 1, 10, 0], bad entry at step 1,342) the two runs never meet again in 300,000 steps
   (no common configuration after step 1,339). Over 3,000 random lists (2·10^6 steps each) no list made exactly one
   twin halt (41 made both halt), so nothing suggests the twins *differ*; the point is that no argument ties them.
3. **Which drifts make a bad entry** (`bad_danger.py`, the method of `f05_danger.py`): a real left-end list
   (event 60) with neighbouring blocks (a, b) at position 1, every even a < 40, b < 400, run exactly 12 more
   left-end events:

| pair (X twin) | window | halting classes (a mod 18, d = b - 5a) | bad classes |
|---|---|---|---|
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---` | W2 | 22 classes, d in [-24, 2] | {(14, 0), (14, 2)} |
| `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---` | W2 | the usual six, d in [-10, 0] | {(14, 0), (14, 2)} |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---` | W2 | 22 classes | {(14, 0), (14, 2)} |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---` | W5 | the usual six | 23 classes, d in [-32, 4] (and one at -158) |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---` | W5 | the usual six | 22 classes, d in [-32, 4] |

   (2 of 4,000 runs per W5 pair hit an unexpected visit exit in `fast.py` and were skipped.)
   The real runs' F-entries (event 0 to the end of a 10^45-step run) are all inside the window.

So a bad entry, like a halt, needs a block to run out while its drift d is within a few tens of 0. The F05 notes
(fifth and sixth passes) already show that drifts take every residue and that merges add two drifts of comparable
size and opposite sign, so no congruence or size ordering keeps d out of such a window. For the W2 pairs the bad
window is just d in {0, 2} at a = 14 mod 18 (a smaller target than the halting window), for the W5 pairs it is wider
than the halting window. Either way, proving NoBad needs the same missing control of drifts as a non-halting proof.

## Consequences

- No Lean proof of NoBad and no busycoq file: busycoq only takes unconditional proofs, and the conditional tie
  (`halt_together`) is already in Lean.
- The 20 machines stay 20 open questions; the tie is evidence (the runs to 10^200 meet no bad entry), not a reduction.

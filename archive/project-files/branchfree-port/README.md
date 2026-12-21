# Branch-free loop port to the other round-map hunters (TECHNIQUES.md section 7, follow-up 4), 10 Dec 2026

Result: **no hunter was swapped.** The cmov trick of `c/hunt_fast.c` (BMO problem 8) does not carry over.

## What the four targets actually are
- Six-cell counter S events (`1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC-S-hunt`, `jhunt.cpp`): a hierarchical string memo
  over a jump map plus direct simulation. There is no two-way scalar round map to make branch-free.
- R03 cursor hunts (five `*-cursor-hunt` jobs): Python token-tape engines, all stopped or done. Not a scalar round map either.
- The four block-halving maps = `hvrun.c` (1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC) and the three maps in `blk.c`
  (m0, m1, m2). The "unary-block maps" are the same three `blk.c` maps. These are stack (block-list) maps with 5 to 10
  cases per step, unlike the 2-case affine map of BMO problem 8.

## Branch predictability (pred.py: best guess from the last K cases, 2e6 steps)
| map | cases | miss rate, K=0 / 4 / 16 |
|---|---|---|
| blk m0, m1 | 4 live (k=3, k=2, k>=4 with b=0, k>=4 with b>0) | 0.66 / 0.26 / 0.18 |
| blk m2 | 5 | 0.62 / 0.31 / 0.22 |
| hvrun | 8 live | 0.62 / 0.31 / 0.22 |
So about one step in five is mispredicted even with a long history: the branch is unpredictable, as in BMO 8.

## Branch-free GA step for m0/m1 (`bf_v.inc`, built into `blk_bf.c`)
All five cases computed every step and selected with masks; lists carry a 0 sentinel at index -1 so "top or 0" and
"add to top or push" need no branch. Checkpoint format unchanged.
- Identical: `blk_bf plain M N` gives the same progress lines and the same final state (list hash, step count, V-steps,
  near-miss histogram, events, closest call) as the original step (`BLK_OLD=1`) for m0 and m1 at N = 1e7, 1e8, 1e9.
- Speed (2e8 applications, best of 3, one core): m0 old 1.39 s, branch-free 3.58 s; m1 old 1.49 s, branch-free 3.44 s.
  **2.4 to 2.6 times slower.**
- Why: in BMO 8 both branches are 3 instructions, so computing both is nearly free. Here each step computes five
  bodies with 128-bit step-count updates (two 64x64 multiplies for the quadratic case), and the next step's load of the
  list top waits on the stores of this one. Saving ~0.2 mispredicts per step (~4 cycles) costs ~20 more cycles.
- -O3 -march=native and profile-guided builds of the original: no gain (within noise).
hvrun has the same shape (8 cases, list stores on the critical path), so it was not ported.

## What could still help these hunters (not done)
Macro-steps over repeating case patterns (e.g. the k=2 / b=0 alternation of GA), or keeping the top few blocks in
registers so the critical path avoids memory. Both are real rewrites, not a loop port.

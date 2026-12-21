# Draft PR for ccz181078/busycoq (not opened)

Branch: https://github.com/fractal-geometry-explorer/busycoq/tree/claude/project-thread-3u4y3s
(one commit on BB6 33209bc, adding verify/M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.v, 970 lines;
the commit is authored as "Claude", amend the author before opening if you prefer)

Title: Prove 1RB1LE_0LC1RE_---1LD_0RD1LA_0RF1RF_1RA0LB halts

```text
This adds a halting proof for the BB(6) holdout
1RB1LE_0LC1RE_---1LD_0RD1LA_0RF1RF_1RA0LB (bbchallenge id 23376), in one
self-contained file, verify/M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.v.

Behaviour. At the visits of the right end the tape is a short front, a
ladder of "levels" (a rung of j+1 blocks 0111111111 and one of eight
separators) and a tail. With the kind of the next hit (H or V) a level has
16 positions; a hit moves it to the next one, and at 6 of the 16 positions
the hit is passed on to the tape left of the level. So the levels are
transparent and the ladder is an odometer. After a reset at step
27,167,343 the tail eats the old blocks, two per 12 hits, leaving three new
levels; with 887 levels the blocks are used up, B reaches the blank left
end and C reads a 0. The halt is at step ~1.2736e758 (exact value known
from an independent Lean proof and two programs).

Proof.
- hit0..hit15, halt*, front*: one hit on a level, for every block count
  and every rest of the tape, by `es`-style symbolic execution, with the
  calls on the rest as hypotheses (Call q q' T T').
- stack_run: any number of hits on any ladder (block counts and hit
  numbers in N; whole turns of 16 hits by arithmetic).
- loop / loop_ok: a shortcut run that keeps the levels as numbers and
  simulates only the tail cells, sound by construction. It starts on the
  blank tape and makes up to 64 tail hits per pass over the levels.
- halt : halts tm c0 is `loop 10000 true s0 = true`, one evaluation
  (native_cast_no_check; about 30 s with the VM).

Checked with Coq 8.18.0 on a clean BB6 checkout: about 2 minutes, Print
Assumptions halt: Closed under the global context. With too little fuel
(loop 300) the check fails.
```

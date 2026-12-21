# Does every local run of 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE--- end? (findings, 9 Dec 2026)

Goal: drop `hf : ∀ n, orbG (9, []) n ≠ .fail` from `halts_iff` (lean/MapG.lean) by proving that the local run
(window `(01)^4 B> 1 1 T`) ends for every tail T, exiting left in state C or halting.

## Checked
- Every tail of up to 10 blocks of 0..3 ends (C program `scratch/ex3b.c`), at most 331 steps.
- Exits never extend the last 1 of the tail by more than 2 cells; halts reach at most end+4.
- Steps grow linearly with the tail: 1s+[6], 2s, (1 2)^n, (2 1)^n+[3] all take about 6..14 steps per cell
  (n = 1000 blocks: 6,027 .. 14,071 steps; `scratch/growth2.py`). Hill-climbing (`growth.py`) finds nothing worse.
  So FUEL = 10^6 fails only for tails of more than ~70,000 cells; any proof must use a fuel that grows with T
  (e.g. 10^6 + 20·cells).

## Structure (decoded empirically)
1. Rightward sweep over blocks of 1 and 2 ones (shifts the tail one cell left), stops at a block 0, >= 3, or the end.
2. A leftward token transducer: one token (`0 1` or `0 1 1`) consumed per event at the front; right region
   1^l followed by blocks; rules C@1 -> C l+2, C@2 -> E l+3, D@1 -> E l+2, D@2 -> HALT, E@1 -> C push block l-1,
   E@2 (l>=7) -> D, sub-phase rounds (E,5,[1^a, b>=3]) -> (D,3,[1^(a+4), b-3]); when b < 3 the main machine's
   dEndG happens inside the tail, and m = 2 there is a nested local run on a tail at least 9 cells shorter.
3. Crossing counts per front interval are unbounded, so a Hennie crossing argument does not apply directly.

## Why it is not done
A proof needs an induction on the tail length with the nested runs as recursive calls, and a set of parametric
macro rules for every token event (each provable with symtm/dmproof), closed into a finite case tree. The
symbolic explorer (`scratch/eng/engine.py`) does not close: over 3000 abstract configurations without folding the
sweep loops and the (a, b) sub-phase shapes. Estimated as a multi-day formalisation.

## 9 Dec 2026, later: sweep-run explorer (scratch/eng2/sr.py)

- A *sweep run* SR(p) starts when the head is in A on `0 1 0` or `0 1 1 0` with a 1 on its left (the second step of a
  2-token sweep is itself such a start, at p+1); it ends when the head first moves left of p. The local run is the wall
  plus SR(8) (the first step `B> 1 1 T` leads to it), B-exits restart a sweep at p-2.
- `sr.py`: symbolic exploration of one SR with children replaced by per-start summaries (`solve()`, fixpoint over
  child start keys). Abstractions: L (left of p, touch = exit), P (nonempty arbitrary swept tokens, keep KEEPTOK
  nearest literal), R (block-aligned arbitrary input), Z (arbitrary), runs of ones widened at WIDEN=6, right side cut
  after TRUNC cells / TRUNCB blocks.
- Closes: TRUNC=6: 6 start keys, ~900 nodes; KEEPTOK=2 TRUNCB=4: 136 keys, 25k nodes. Every cycle in an SR graph
  passes a P-token edge, and the token count (P-cells minus folded cells) strictly decreases around every cycle
  (Karp max mean cycle -1), so each level terminates given its children; children start further right.
- Open: (1) spurious exits in states A/D/E at the root (over-approximation of child outputs, e.g. B-exit outputs at
  the wall are really `0 1111 0 ...` with exactly four ones; the explorer allows five or more, which lets the
  restarted 2-token sweep exit in A). (2) a reach bound (needed so nested sweep starts cannot run off to the right):
  plan is a zero-width marker M at the original end, carried through child keys.
- Concrete facts: SR on blank input `0 1 0^inf` calls no child; `0 1 1 0^inf` calls only that one. Root arrivals at
  the wall follow only the patterns C D C D..., D F E B C D C D C, B A D F E B C D C (all tails of <= 8 blocks of 0..4).

## Later still: full-wall root and where it stands

- `sr.py` now has typed token contexts (Q1 = (1 0)^n, Q2 = (1 1 0)^n, P = mixed), right side cut after TRUNCB blocks,
  and `explore_rootfull`: the root with the whole wall symbolic, `0^inf 1 1 (01)^n (01)^4 B> 1 1 R`, run until a phase
  start (F on a 0 with blank tape on the left) or a halt. This avoids needing the exit state: phiG could be defined
  as the first phase start reached. `MERGELEFT=1 KEEPRUNS=3 TRUNCB=4 python3 solve3.py 30000`: fixpoint with 32 child
  keys, 8,373 nodes, root 496 nodes, leaves only phase start / halt (10 minutes).
- Termination check (`sccall.py`): child graphs are fine (token cycles, sweeps over R or Z). The root graph has cycles
  made only of child calls (e.g. `0^inf 1 (10)^x 1 A> 0 1 1 0 1 0 1 0 1 Z` -childA-> `0^inf 1 A> (01)^x 0 1 0 1 0 1 Z`
  -> back), which come from spurious A exits of 2-token sweeps. They are spurious because nested-sweep outputs have
  exact lengths (a B exit at the wall writes `0 1^k 0 ...` with k = 4 or k >= 6, k = x + 6 for tails [2, 0, x]),
  and the summaries widen those lengths. Next step would be relational summaries: keep the child key's variables in
  its outputs (output count = input count + c) and widen only on detected loop growth.
- Still not started: a reach bound (zero-width end marker through child keys) and any Lean.

## Untouched tails (9 Dec 2026, evening)

- `sr.py` child keys now end in an *untouched* marker (Ru = block-aligned rest, Zu = arbitrary rest) standing for
  exactly the caller's tape beyond the key. A child exit that never touched it hands the caller back its real rest;
  one that touched an R hands back R (a suffix of a block-aligned word is block-aligned), one that ran into blank
  hands back 0^inf. Cutting a long right side now gives R instead of Z when the cut-off part is block-aligned.
- Effect: the full-wall root no longer has Z cycles; the window root (`solve4w.py`, the actual local run
  `L (01)^4 B> 1 1 R`) closes with 82 keys / 27k nodes, every SCC in every graph consumes a token or an R block,
  and the leaves are exitC 156, halt, childhalt, and **exitA 4** (spurious).
- The 4 exitA paths all come from imprecise run lengths: e.g. child key `L A> 0 1 0 1 0 1 0 1 Ru` gets a B exit
  `0 (1)^(x+5) 0^inf` because WIDEN=6 turns a 6-run into "6 or more". Concretely sr(2, [1,1,1,1,...]) never exits in A.
  Trying WIDEN=12.

## Precision experiments (9 Dec 2026, night)

- WIDEN=12 blows up (1,098 keys, over the node limit).
- `SHAPEW=1` (`shapew.py`): runs of ones keep exact lengths (cap 40) until a configuration shape has more than
  SHAPEK variants, then the differing runs become `fresh + min`. Window root: 52 keys, 8,682 nodes, exitA 7.
- `SPLITK=4` (with `KEYW=0`): at each nested call, the first two variables of the child's key part are split into
  0..3 and >= 4 so that summaries are per small value. Window root: 2,335 keys, 12,484 nodes, exitA still 17.
  Full-wall root: 2,971 keys, but shape widening now creates hundreds of split-only cycles (s0/s1), because a
  widened node no longer remembers which run the split decremented.
- Concrete facts behind the remaining bad exits: the first B exit at cell 7 happens only for tails starting [2, ...]
  or [1, 2, ...]; after it, when the head reaches cell 6 in A, the blocks are [2-token, 1, k, ...] with
  k in {1, 3, 4, 5, ...} (never 2), and a 2-token sweep exits in A only on [2, ...] or [1, 2, 2, ...]. So the A
  exits need the summary of SR(8) to remember that its B exit only happens when the next input block is 2 and what it
  then writes: a path condition on the input that per-key summaries over a generic R drop.
- Conclusion so far: each precision fix exposes the next correlation that the abstraction drops. A route that may
  converge better: summaries as relations between input blocks and output blocks (tracked per block, with the
  path conditions), or a hand-made macro description of SR on block words (the event model in this file) proved
  once and used as the child summary.

## More precision experiments (9 Dec 2026, early morning UTC)

- `RSPLIT=2`: also split the first two blocks of a trailing R at each call: 5,514 keys, exitA still 17.
- `SHAPESMALL=4`: runs of 1..3 ones are never widened (so value sets like {1} or >= 3 stay apart): 1,637 keys,
  exitA 19. The bad path moved: SR(6) on [2-token, 1, 1, 1, 17, ...] now gets an A exit from its child at p+1
  (1-token sweep over [1, 1, 1, ...], which concretely only exits in C or D), because the swept tokens are folded
  into Q1 with no count, and the branch "Q1 has exactly one token" is then explored.
- `QLIT=4`: token runs of up to 4 stay literal: exitA 17 (same mechanism at 5 tokens).
- `QREP=1` (token runs as `(10)^(q + min(n, 5))` with a lower bound, exact splits instead of Q1 contexts):
  single sweeps fine, but the fixpoint stalls at ~1,300 keys / 10k nodes in iteration 8 (some key explodes);
  stopped after 20 minutes.
- Event view (`scratch/ev/reach_blocks.py`): an event F(q, t, l, Y) reads past its 1^l run only for
  (A,1,1), (B,1,{1,2,4,5}), (B,2,{1,2}), (E,2,{2,3,5,6}); every other (q, t, l) is a bounded local rule. Those
  few are exactly the nested sweeps.
- Assessment: each fix moves the spurious exit to the next correlation (block value, token count, ...). The
  abstraction-refinement route is not converging quickly.

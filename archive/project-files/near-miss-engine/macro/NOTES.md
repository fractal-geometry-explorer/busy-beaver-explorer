# Macro model of 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF (20 November 2026)

`macro.py` simulates W = 1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0LB0LF (PR 93's table without its halt, which is this
machine up to the D0 detour) on PR 93's 21 Coq-proved rules, with raw steps as fallback. `val.py N` checks every macro
configuration against a raw simulation (40,000 macro steps matched).

Notation pitfall: in busycoq `l <* xs` is `xs *> l`, so a word pushed on the left is listed outward from the head,
and `l <{{q}} r` has the head on `hd l`.

## Two new rules at the left end (found by simulation, checked for a = 0..6, b = 0..4, never a D0 with a 1 on its left)
- wall0: CfgL 0inf (D_a *> 1(11)^b 0 *> r)  ->  CfgL (0inf <* [1;0] <* [1]^(2a+2) <* [1;0]^(b+2)) (1 >> r)
- wall1: CfgL (0inf <* [1]) (D_a *> r)    ->  CfgL (0inf <* [1;0]^(a+3)) ([1;0] *> r)
With them the run from blank leaves the rules only in its first 12 steps (3,000,000 macro steps checked). So a halt
can only happen if the 23-rule system gets stuck somewhere else.

## Shapes
Right side: words D_n = 1(11)^n00, T = 10, E_n = (11)^(n+1)00. Left side outward: blocks 1 and 10, plus 00 markers.
The front of the tape is irregular (D values like 24 6 21 19 5 ...), the tail is a staircase of runs D_{3j}^k D_{3j-1}.
- Random 0/1 tapes: the machine halts in most runs (`rnd.c`).
- Left random over {1, 01}, right random over D/T/E tokens: no halt in 1,800 runs of 3M steps (`rnd2.c`).
- But the macro rules do get stuck on random token orders (TTT D, etc.; each resolved by raw steps without halting,
  e.g. TTT D_a D_b is again a clean parametric rule), so the run keeps a non-local structure the rules rely on.

## Closed-language attempts on this basis
`wctl.c` (C port of wctl2.py, 60M+ abstract configurations), left automaton = local factors from random starts
(`facr.c`, F = 14, 2,400 states), right automaton = the token language (1+0|1+00)*: DEADL at k = 6, 8 (left gets a
1101 followed by a long 1-run, which the over-approximated right side allows next to the head); LIMIT at k = 10, 12.
Same failure mode as the earlier attempts: an over-approximated side feeds patterns the other side never sees.

## 21 November: structure at the sibling's halting points
At fast steps 4,448 and 472,185 (the first two lap events) the left end is identical:
`[0]^2 [1] [1101] [1] [0] [1] PL1 [10]^2 [11]^k` (k = 103, then 5). The right side is a staircase of about 520 levels
`D(n)^c D(n-1) J` with n dropping by 3 per level, counts growing about 5x per level along two interleaved chains, and a
short junk word J per level drawn from a small vocabulary (most common: empty, D0 D3, D0, D6, D0^2 D2, D0 D2 D0 D3,
D2 D0, D0 D8, D0 D3 D5, ...; occasionally a D(n-4) or a far smaller level). `lev.py` parses `pk3` output.
- Random staircases with junk from that vocabulary: no stuck configuration in 200 runs of 50,000 macro steps with up
  to 8 levels (`stair.py`); with random counts and n-2 links, 3 of 100 got stuck after 10,000+ steps, again on TTT.
- TTT is a clean parametric raw rule too: CfgR l ((10)^(2k+3) D_a 1(11)^b 0 r) ->
  CfgL (l <* [0;1] <* [0;1;1;1;0;1;1] <* [0;1;1;1]^k <* [1;1]^a <* [1;0]^(b+2)) (1 >> r) (checked k = 0..2, a = 0..3,
  b = 0..2, no D0 with a 1 on its left). It writes a 00 into the left side; the real run never uses it.
- `sat.c`: window CTL whose left tail is a local factor language grown on demand (CEGAR-style), right tail the token
  language. k = 6, 8: an abstract halt (spurious, from the coarse right side); k >= 10: more than 1.5e8 abstract configs.

## 21 November: token-level abstract checker (`absint.py`, driver `run6.py`)
Each side is a window of K unit-runs (units outward: x = 10, y = 1, z = 0; counts exact up to B, else big-even /
big-odd) plus a tail summarized by a local language of G-run patterns (learned from 2M macro steps of the real run,
grown on demand). A step concretizes the window (a few representatives per big count), applies the macro rules
(macro.py, PR 93's 21 + wall0/wall1), pops tail runs when a rule reads past the window, and re-abstracts, keeping the
window/tail junction canonical.
- G <= 6 runs: spurious stuck shapes (T D1 E0, TTT) because a 6-run pattern covers only about two tokens.
- G = 10, K = 14, B = 8: no stuck shape in 2.4M expanded abstract configurations (8.9M seen, 2,730 patterns added),
  but the frontier kept growing until memory ran out. B = 4, K = 10, G = 8: same picture at 2.75M expansions;
  K = 4: no stuck at 1.55M expansions, more patterns added (5,672), still growing.
So far no abstract counterexample, but no fixpoint either. Next: a C++ version with coarser counts and
subsumption between windows, or summarizing the staircase levels as single tokens.

## 22 November: why the abstract state space does not close
Projection counts after 400k abstract configurations (B = 8, K = 14, G = 10): distinct L sides 112,814 (window 4,597 x
tail 3,316 combinations), distinct R sides 902, (mode, L window, R window) 9,437. The left side carries the
transposed copy of the right side's recent blocks (the S words pushed during a right sweep), so its abstract state
encodes several tokens of history, and the product with the right side keeps growing. Coarsening the left side
(K = 4, G = 6 on the left, 14 / 10 on the right) made it worse: 4.7M seen at 1.35M expansions. Still no stuck shape
in any run.

## 22 Nov, later: C++ decoupled-sides checker (files in ../cart/)

- `cart.cpp`: straight C++ port of absint.py (23 macro rules, window+gram-tail side abstraction). Its successor sets are
  identical to the Python checker on 20,000 BFS states (xpy.py builds the comparison).
- Decoupling: configurations are grouped in buckets keyed by (mode, first JL runs of L, first JR runs of R); inside a
  bucket every L side is combined with every R side (Cartesian over-approximation; sound).
  Fully decoupled (no head key) and early-start runs give false stuck shapes from mixing the short tapes of the first
  few hundred steps, so the run starts from the abstraction of the real configuration after 250,000 macro steps
  (cfg250k.txt) and the early part is covered by direct simulation.
- `cart_g3.cpp`: grouped driver. A rule that reads only one side (all of mode R, most of L and J) is run on that side
  alone plus the bucket's fixed head of the other side; its effect on the other side is (rep index, pop count, pushed
  word), applied once per passive side. Rules that read past the other side's head fall back to pairwise succ().
  Checked against the pairwise driver (sampled 300k+ successors, none missing, with the gram set frozen). About 50x
  faster than the pairwise C++ driver. FILL=1 makes windows canonical (always filled to K from the tail).
- Results (no stuck shape in any of these, none closed):
  - B=8, K=14/14, G=10/10, J=2,2: 70M pairs, L sides 1.4M, R 60k, still growing.
  - BL=4: L growth slows but R grows; grouped driver J=2,3 reached 54.6M L / 5.6M R sides and ran out of memory
    (11 GB); the learned gram set grew from 4,065 to 12,019 during the run (saturation).
  - Smaller windows / grams give false stuck shapes: G=4 on the left lets the left end be consumed into garbage
    (J mode with L = 10 0 1 10 1, blank); G=4 on the right gives an R-mode stuck shape (D2 followed by 110 0).
- Why it doesn't close: even the real run keeps producing new left-side 10-grams. Learning from the real macro run
  (C++ learner, LEARN=cfg, stride 37/101): L 10-grams 3,740 after 20M macro steps, growing by about 400 per doubling
  of the step count, while R needs only 58 4-grams. So a bounded-context regular invariant at this run-level
  tokenization has to contain a left-side language that the real run hasn't finished exploring.
- Possible next step (not tried): tokenize the left side at word level (S_n, PL_n, (10)^a(11)^b blocks) instead of
  unit runs, so that its grams describe the copied right-side tokens directly.

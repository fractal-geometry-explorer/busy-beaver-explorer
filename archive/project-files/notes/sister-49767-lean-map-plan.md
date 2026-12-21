# Lean proof of the rebuild map of 1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB (work plan, thread "busycoq templates")

Goal: prove py/map.py (the closed rebuild map) in Lean, then work on the invariant delta < N >> j.

Reduction (checked, not proved): halting needs a rebuild with delta = (N >> j) + 1; if delta < N >> j at every
rebuild, the next counter 2^n' + (N >> j) - delta has zeros just below its top, so it is never the all-ones
counter that halts. delta < N >> j holds whenever the walk reads < ~22% of the counter; observed max ~9%
(3,000 map rebuilds; README has 320,500).

Mechanism of the walk share (heuristic): a walk of j digits leaves ~3.5j zeros below the new top digit; a later
subtraction of delta turns a gap into a block of ones; when the block reaches the bottom the counter has grown
~3.5x too, so the share j/|N| stays roughly constant. Open part: bounding the overshoot past a block (isolated ones
in the upper place of a pair stop the walk; parity of positions flips each rebuild because j is odd).

Tape shapes (from /home/user/work/sis/trs4.py traces, header 0110101 start):
- stop case (lowest pair 01): after the first pass, `rest 0000 00 D> 0110111 (01)^(n+1) 1`, rest = N >> 3.
- O,00 then stop: passes through the same shape with rest = N >> 3 and V = (01)^3 11 11 01 11 (01)^... i.e. the
  term is written into V just above its low pairs; then 2 more digits are read.
So the walk seems to be a sequence of local passes on a configuration `rest W 00 D> H V 1` with V an arbitrary pair
word; with k = 0 (no 11 pairs skipped) every step is a bounded local pass (symtm can prove it with V symbolic);
k > 0 adds tick phases of 2^(2k) - 1 ticks (Phase.lean), as FamilyRule.lean does for O^k-stop.
Next: list the configuration shapes at every header visit for each of the 7 step kinds with k = 0, prove them
with tools/py/bbtools/symtm.py, then add k.

## Progress (24 Nov, 06:50 UTC)
- First walk step proved symbolically: `L 00001 00000 1000 00 D> 0110111 11 01 R` -> `L 1000 00 D> 0110111 11 01 01 11 11 01 11 R`
  in 138 steps for every tape L, R (tools/py/bbtools/symtm.py `prove`, rotate=True). This is the O,00 step with
  k = 0 (shape A = `rest 1000 00 D> 0110111 11 V`; the walk's state after reading the low digit of a pair).
- /home/user/work/lean49767/explore.py: symbolic run visit by visit (visit = state D on a header with 00 left).
- /home/user/work/lean49767/bfs.py: BFS over generalized nodes (L, R contexts, branching on touched digits/pairs);
  does not converge as is (sub-counter ticks and V prefixes make too many nodes). Better: hand-pick the shapes
  (A = '1000' suffix, S = '0000' suffix (stop branch), Q shapes) and prove shape-to-shape lemmas per pair value.

## Shapes found (24 Nov, 07:00 UTC), /home/user/work/lean49767/shapes.py
Canonical shape: `L <suffix> 00 D> <header> V R`, suffix in {1000 (A), 0000 (S)}, headers H5 = 0110101, H7 = 0110111.
`python3 shapes.py 1000,0000 SUFFIX HEADER VPREFIX DEPTH` branches on the digits read from L and pairs read from V.
From A/H7 (V = (11)^i 01 R, i = 0..4 all seen): digits (upper, lower) = (0,0) -> S/H7; (1,0) -> A/H7;
  lower 1: reads 4+ digits -> A/H5 or S/H5 (more 1s = more digits = the 11-skips, k).
From A/H5: (0,0) -> S/H7; (1,0) -> A/H7; others -> A/H5 or S/H5 after 4 or 6 digits.
From S/H7 (V prefix as written by the A step): reads 2 digits and ~6 pairs of V, ends at a tick configuration
  (suffix ''), e.g. (0,1) -> H5 in 292 steps, (1,1) -> H7 in 236 steps: the stop of the walk.
Each such transition with L, R symbolic is a symtm `prove` (tested on A (1,0) -> A: 138 steps).
Next: make the V prefix symbolic ((11)^i 01) in the lemmas, decide the S step's continuation (final clean
configuration vs. a sub-phase), and connect A/S/H5/H7 to the walk modes O/Q of map.py.

## Affine steps (24 Nov, 07:20 UTC), /home/user/work/lean49767/affine.py
Every transition between shapes acts on the down-counter as V -> 32^m V - c (m = digits read / 2, rounded),
independently of the trailing zeros i of V (checked i = 0..3; symtm proves the i-symbolic form, e.g.
`L 00001 00000 1000 00 D> 0110111 (11)^i+1 01 R` -> `L 1000 00 D> 0110111 11 01 01 11 11 (01)^i+1 11 R`, 8i + 138 steps).
Table from A (suffix 1000), digits written top..bottom (last = lowest):
  A/H7: 00 -> S/H7, V -> 32V - 25;  10 -> A/H7, 32V - 26;
        0101 -> S/H5 1024V - 852; 1101 -> A/H5 1024V - 853; 0011 -> S/H5 1024V - 977; 1011 -> A/H5 1024V - 978;
        6-digit cases with 32768V - c (c = 27617/27618, 27364/27365, 39428/39429, 55809/55810)
  A/H5: same pattern with c = 9/10, 340/341, 465/466, 11233/11234, 10980/10981, 23044/23045, 39425/39426
  (the top digit picks S (0) or A (1), and c differs by 1).
S/H7 (input V prefix 01 01 01 11 11 (01)^i 11 R as an A->S step writes it): 2 digits read, ends in a clean tick
configuration: 01 -> H5 (292 steps), 11 -> H7 (236 steps); a 3-digit case (110) needs checking.
Plan: (1) build the transducer from these tables (cached symbolic lemmas) and compare with the exact rebuild on
random N; (2) closed forms of c for every k (number of 11 pairs) and proofs for every k with Phase.lean-style
tick phases; (3) Lean: one theorem per transition family + induction over the walk.

## A finite shape graph (24 Nov, 07:40 UTC), files in /mnt/project-files/sister-49767/
With every suffix of 1..4 cells canonical, the visits reachable from 1000/H7 form 12 shapes:
0, 1 (H5); 000, 001 (H7); 0000, 0001, 1000, 1001 (both headers). Edges (graph12.txt, t10.py):
ticks X -> X+1 (34 or 42 steps); 1001 -> 0000/H7, 1000/H7 (2 digits), or 0/H5 with a carry through the
counter's 1s (+L rewrites them: 54 + 10 per digit); 001/H7 and 1/H5 -> 0000/H5, 1000/H5 (3 digits) or 000/H7.
0001 (both) is the stop branch (not yet explored). Every edge is a local pass with L, R symbolic and a carry
length j and V-borrow length i as parameters, so each is one symtm lemma; long tick phases are cycles of the graph.
Next: (a) explore 0001 and the start pass; (b) run the graph on concrete N against the exact rebuild;
(c) generate the Lean lemmas, then handle the cycles by induction (Phase.lean style).

## Shapes checked on concrete rebuilds; δ bound proved (24 Nov)
- val.py / val2.py (copies in /mnt/project-files/sister-49767/): a plain step simulator records every header visit
  of 260 random rebuilds (n 3..14, N < 2^16). Every visit's left suffix is one of 0, 1, 000, 001, 0000, 0001, 1000,
  1001 (0 and 1 also occur with H7) or '' (a clean tick configuration, i.e. a nested tick phase). So the walk is
  local passes between these shapes plus nested tick phases; transition kinds in val2_s7.txt. A full Lean proof of
  the map needs the nested phases (ticks that end when an inner V runs out) and is still far.
- PR 528: lean/DeltaBound.lean proves for the map as written that δ < 2^((7j-1)/2), so a halt needs a walk over
  more than (2L-1)/9 of the counter (no_halt_if_short). Largest share in the run 17% (rebuild 250), chains ~9%.

## The rebuild as a transducer over clean visits (24 Nov, after PR 528)
Clean visit = state D on a header, 00 on the left, the unread digits of N as standard words above a suffix, and V
clean pairs then the sentinel 1 (canon.py). Between consecutive clean visits (cleantab.py; table cleantab2.txt,
700 random 30-digit N): the state is (suffix, header) with suffix in '', 0, 1, 000, 001, 0000, 0001, 1000, 1001, 10,
11; a transition reads a block of low digits of the rest and maps the debt D = 2^nV - V to 2^dn D + e. Ticks:
0->1, 000->001, 0000->0001, 1000->1001, 10->11 (e = 1). Reading states: '' (start), 1/H5, 001/H7, 0001/*, 1001/*,
11/H7, with families like 0 0 1^m, 0 1 0 1^m (the 1-runs are the skipped 11 pairs, k). About 9 reading states x
6-10 families, each needing FamilyRule-scale proof (passes + tick phases with marker words 10000/11000 and
shifted alignments; passes can sweep the whole counter, shifting every word by one cell). A few transitions have
odd e (negative, e.g. (001,H7) 0000000), probably two steps merged; not yet understood.
Lean plan: generator for family lemmas (symtm passes + Phase.lean phases), then a composition by induction on the
digits, then equivalence of the transducer with map.walk (pure arithmetic).

## First step family proved (PR 529)
lean/StepRule.lean step1: state 1001/H7, digits 0 0 1^(2t+3), t >= 1 -> 000/H7, V -> 1^(5t+7) 0 1 (16 v0 + 4 - 2^(2t+3)).
Recipe (genfam2.py + fit.py in /mnt/project-files/sister-49767/): run the step concretely for s = 2..5 with V0 of
chosen trailing zeros, record each pass's visited window, fit to P (W)^(a s + b) Q, prove with symtm (counts as t+1).
Glue: reach_congr with simp [tcfg, encU_replicate, encV..., app] plus rep_3_2m / rep_two_mul / rep_rotate where
block boundaries differ; phases with phase_exact and bitsOf lists (val_bitsOf); arithmetic with P = 2^(2r+1) as
an atom (omega cannot relate different powers, so rewrite lengths to the exact power first).
Next: make the fitter prefer word-aligned blocks (00001/00000, 01/11) so the glue is only simp; generate the glue
(parse each pass end into tcfg u/v/L lists) for all families in census.txt; then the composition over the walk.

## State 0001 and ticks proved (PR 587, 25 Nov)
- 0001 families (digits top..low, z = trailing zeros): z even: `y 1 0^z` -> ''/H(y); z odd, one 1: `y 0 1 0^z` -> y000/H7;
  z odd, `0 1^(s+2) 0^z` -> 0/H5 with the rest's bottom 1^(s+1) 0 rewritten to 0^s 1 (second run length s, gen_fam `xs`).
- New tools: StepKit `dec_pass` (pass lowering V above known low bits, any borrow), `tick_step`, `le_length_of_le_val`;
  gen_fam borrow passes, `xs` (rest bottom with run s), famdata `cut=True` (stop at the first clean visit with a
  nonempty suffix, X0 untouched) and `xpre`.
- Next: first step of a rebuild ('' state, V = 0 = (11)^n). famdata.run(d, '', H, 0, n, cut=True): one pass of
  8n + c steps, e.g. H5 '0' -> 1000/H7 (V gets n+1 digits), H5 '001' -> 0000 with rest '01', H7 '00' -> 0/H5 rest '01'.
  Needs a generator mode with V = rf n false (n symbolic in the pass), then the composition by induction.

## First step of a rebuild proved (3 Dec, commit 6842d956, waiting for push slot)
py/gen_start.py -> lean/Steps_start.lean: from V = 0 = (11)^(n+1) 1 0, one pass: H7: N -> N+1 (1^s 0 X -> 0^s 1 X),
suffix 0, V = 1^(n+1), H5; H5: low 0 -> N >> 1, suffix 1000, V = 0 1^(n+1), H7; low 1 -> (N >> 1)+1, suffix 0000,
V = 1^(n+2), H7.  All 100 step theorems check (lean/check.sh, 5 min).

## Plan for the composition (next)
- Define in Lean the walk over reading states as a function on (state, digit list) mirroring fams.py: each family
  is a pattern on the low digits; output (next state, digits consumed or rewritten, V transform as affine in val v
  with a known prefix). Prove `walk_reach` by strong induction on the digit list length, chaining the step
  theorems, tick_step and Steps_start, ending at an '' state (U = the rest) or a top-of-counter case.
- Side conditions: every step needs val v >= 2^(2r+b). After the start V >= 2^(n+1) - 1 with n >= len N; the steps
  scale V by A in {1, 2} and subtract c Q (Q = 2^(2r)). Invariant to try: val v >= 2^(n + 1 - 2 * (digits read)) * K.
- Then the final phase (Phase.lean) to the next V = 0 moment, and an arithmetic proof that the result equals
  py/map.py's (b, n + c, 2^(n+c) + (N >> j) - delta).

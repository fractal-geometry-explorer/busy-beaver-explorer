# Tower counts carried by remainders (idea 4 / "H2"): where it applies among the holdouts

Written 4 December 2026 by the thread "Track tower counts by remainders only".
Tool: `tools/py/bbtools/towerres.py` (PR from branch `claude/project-thread-ein301`), test `tools/tests/test_towerres.py`.

## What the technique needs

The three halting proofs that used it (busycoq PRs 64, 66, 75) share three features:

1. The run is a sequence of **levels**, and the count that drives level k+1 is exponential in the count of level k
   (a counter word of value T counts to 4^(2+2T)): after two or three levels the numbers cannot be written down.
2. The level map is built from +, x, b^x and **a bounded number of exact divisions per level** (T/3 once per level).
   A residue modulo 2^A 3^B then survives: b^T mod p^e needs T mod lambda(p^e), and for p in {2, 3} lambda(p^e) is
   again 2^i 3^j, so every level costs a constant number of 2-adic and 3-adic digits.
3. The halting branch is chosen by a **remainder** at some level (T mod 3 picks the next class; one class halts).

`towerres.TNum` is that arithmetic: exact while small, then a residue mod 2^A 3^B with a guaranteed lower bound on
its size (levels of exponentials), `powof`, `floordiv` (consumes precision), `mod` (raises `NeedPrecision` when the
residue is not known), and `levels(step, x0, n)` restarts with more precision when a level runs out. Checked against
exact integers on random expressions and on two-level towers, and on a PR 66-style demo whose level 3 is checked by
modular exponentiation from the exact level 2.

A machine fails (2) when a long phase divides at **every step** (x -> floor(3x/2) + 7 iterated 10^101 times): the
needed precision is then as long as the phase, which is Collatz-like. It fails (3) when the halt needs an **exact
equality** between two large numbers built independently (a = 3R - 5, r = x - z0/2 - 1 = 1): residues can only show
the equality is not excluded.

## Verdicts for the tower-type holdouts looked at

| machine | levels and growth | what a halt needs | H2? |
|---|---|---|---|
| `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD` (halt hunt) | pass map x -> 4x/3 (growth), 4x - 3 (drain); N = a + r grows linearly in passes; not a tower | exact landing a = 3R - 5 or 3R - 8 | no. `crun` already takes growth runs by tables mod 3^k (k <= 7); growth runs last 4 passes on average, so deeper tables gain little. The hunt itself is another thread's (halt-hunt-3 job) |
| `1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD` (halving tower) | pass halves the last block; 2-adic | a stop block of 1 | already done in this form: return map on residue classes to 2^74 (`bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE`) |
| `1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE` (4v+3 carry) | blocks v -> 4v + 3, fuel grows ~10 bits per jump | remnant r = x - z0/2 - 1 equal to 1 at a jump | no: over the 286 jumps to 10^1500 steps every residue of r mod m occurs for m = 3, 5, 7, 9, 11, 13, 27 (r = 1 mod m included); no residue shield, and the halt is an equality |
| `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` (130861) | nested exponential countdown, phase 3 after 10^203 steps | y mod 4 where y is the ((c-1)/2)-th iterate of x -> floor(3x/2)+7, c ~ 10^101 | no: a division at every one of 10^101 steps (fails 2) |
| `1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC` (279) | epoch map K' = 3K/4 (+X); next run-out after ~1.3e11 epochs | remainders at the run-out | no: division by 4 every epoch (fails 2) |
| `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC` (74982) and twin `1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC` (132695) | event system; the next end event is ~2^(1.1e5) sweeps (twin) or ~2^(2.7e9) (74982) away | the carry state of the first sweep through 1^n t (t = 0 marks 1): c halts | no: see below |
| `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` (99198) and twin | base-4 counter with 75 timers, Tk -2 4^(k-1) per cycle | an E-chain on a run of length 2 mod 3; none of the three top-timer residues halted in the contexts tried | partial: T1's residue at its run-out is T1 + (number of T2 run-outs) mod 3, computable, but no residue is known to halt |
| `1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA` (116372) | K' = 2K + 2 (+8 at events): forward multiplicative, K exact | a run of zeros of length 1 mod 4 in the counter word | no tower: K is exact and small (phase 800: 2^802); the cost is the odometer word (H1 territory) |
| `1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---` (112769) | decoded 4 Dec (README of the machine): two phase families, N(p, y) with y -> 4y/3 and E(k, y) with y -> 8y/3 (+ constants), branch by y mod 3 (or y - k mod 3); levels small (hundreds of words), y the only big number | a level reset that reaches the halting transition; 238 reset contexts x 27 residues of y: none halts | **no**: not a tower; one division by 3 per phase (fails 2), and y is exact and cheap (13,566 digits after 60,000 phases, > 10^27,000 steps, no halt). `py/check_frontmap.py h2`: 200 phases needed y mod 3^256 |

### The counter-and-event pair (74982, 132695)

The next event is decided by the first carry that runs through the counter 1^n t (n = 410,922 for the twin,
8,072,508,832 for 74982; t = 0, the marks of the last carry, 1). Digit by digit the carries form a stream of states
a, b, c, and a digit is a two-state transducer on it (`c/tailexit.c` in the folder of 74982). Measured:

- **Only a prefix matters, and it is short for the twin.** The tail of the twin (62 digits) absorbs between 7·10^4 and
  9·10^5 carries of the stream before one passes (C, for n = 0..43); the tail of 74982 (111 digits) absorbs far more:
  for n = 0..40 only n = 1 and n = 6 exit within the computed stream (after 1.0·10^9 and 5.9·10^8 carries), the others
  need more carries than the stream held (3·10^9 for n = 0, down to 4.6·10^5 for n = 40).
- **The outcome is not a function of n mod anything small.** With the twin's real tail, n = 0..43 give conversion 36
  times, extension 5 times (n = 12, 25, 27, 30, 37) and halt 3 times (n = 6, 13, 19); for no modulus m = 2..12 is
  the outcome a function of n mod m. (These agree with `py/events.py`'s `Exits().fate` for n = 0..13.)
- So the event is the first symbol of the image, under 62 tail digits, of the first ~10^6 symbols of the stream after
  410,922 digits 1. That stream is periodic with a period word that grows like 2^(0.1 n) (README of 132695), and its
  prefix of fixed length shows no periodicity in n (first 60 symbols printed for n <= 90). The needed prefix at
  depth d is about 1.2^(n-d) times longer than at the end, and crosses the period length near d = 0.7 n: so no
  computation along these lines reaches n = 410,922.
- The tower is real (2^(1.1e5) sweeps, then a conversion would give a counter of that many digits), but the branch
  is not chosen by a remainder: feature (3) fails, and the residue technique has nothing to carry.

## Where it could still help

When another thread finds a level map of the PR 66 shape (count to b^(c + dT), divide once, branch on a remainder),
`towerres.levels` runs it as far as the precision allows. The 58 non-pair-stack families (thread "Simulate other
stack-reduced families") are the likely place; the criterion above says which of their maps qualify.

## Follow-up (4 December): the automaton group of 74982 / 132695 in GAP

GAP 4.12.1 with AutomGrp 1.3.2 (FR is not packaged for this system), group a = (1, b)σ, b = (a, c)σ, c = (c, a)
(letters 1, 2 = digits 0, 1):

- `IsNoncontracting(G)` = true: AutomGrp **proves the group is not contracting**. So the polynomial-time tools for
  contracting groups (bounded sections, nucleus, fast word problem) do not apply, and the sections of a^K have
  no bounded description; this matches the exponential growth measured for the carry words.
- `IsFractal(G)` = true; transitive on level 10; not abelian; the order of a on level n is
  8, 16, 32, 32, 64, 128, 128, 256, 512, 512, 1024 for n = 4..14 (about 2^(2n/3)), so a is not an odometer.
- Short relations: (c b^-1)^2 = 1 is the shortest (c b^-1 is an involution), then relators of length 8 to 12.
- The dual automaton (digits as states acting on carry streams): the map of a digit 1 on words of k carries is
  eventually periodic in the number of digits with period 3, but only after about 2k digits (preperiod 5, 9, 11, 14,
  16, 18, 18 for k = 2..8). The carries that matter come about 2^(0.64 n) sweeps in, far beyond that, so this gives
  nothing for n = 410,922.

Verdict: no known shortcut for this group; the next event of 132695 stays out of reach.

## Item 26 (4 December): the stack-reduced odometers and stride-k digit stacks

Thread "Apply the level-tower engine to odometer families". The stack-reduction recipe sends the 8 multi-layer
odometers and the 4 stride-k digit stacks to H2. Checked against the three features above:

| machines | levels and growth | what a halt needs | H2? |
|---|---|---|---|
| the eight single-mode (4,4) multi-layer stacks: `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---`, `..._0LC0RA_0LE---`, `..._0LC0RE_0LA---`, `..._0LC0RE_0LC---`, `..._0LC0RE_1LA---`, `..._0LC0RE_1LE---`, `1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---`, `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---` | chain of binary counters (chain law, kernel-proved); an era is about 3.5 times longer than the one before, the chain gains about 2 digits per era (1,024 digits after 510 eras, 3.7·10^581 events after 1,000) | a change of era that puts the head on the halting cell; kind of change set by the wave transducer, not by a small residue | no: feature 1 fails. Counts are single-exponential and fit exactly in a few thousand digits; the open part is the exact era-change map (H1), which the stack-family thread is closing |
| `1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC`, `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` (stride-k digit stacks) | tape width grows like √steps; no counts beyond a few thousand | a pass ending on a leftmost block of length 3n+3; `E> 0 0` | no: feature 1 fails (no levels) |
| `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB` and `1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC` (stride-k pair, same table) | real level tower: timers T_k lose 2·4^(k−1) words per arrival, F → 9F + c per 15 arrivals, new timers about 9^(lifetime of the last) | **a timer born as the last timer with exactly 4 words** (new) | no: feature 3 fails. The halt is an exact equality, not a remainder |

**The halting context of the stride-k pair (trusted, `holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/py/haltscreen.py`).**
Real arrival tapes with timer counts overwritten, run on exactly with regaccel (about 1,300 tapes): a run-out of the
last timer T_1 halts exactly when T_2 = 4·T_1 + 4 words (in block counts T_2 = 4·T_1 + 1), i.e. when the next timer
is born as the last timer with exactly 4 words. Grid a = 1..16, b = 1..40 at arrival 44: halts exactly on that
diagonal (9 tapes); the same one level up (T_2, T_3) when T_2 has become the last timer; never for pairs higher in
the list that run out together; never for T_1 alone over every remainder mod 2 and every phase of the 15-arrival
front cycle; same diagonal in the mirror sibling. One more halting tape came from random values, T_1, T_2, T_3 = 3, 4,
19 blocks, all three running out in the first arrival: when several timers run out at once the diagonal is not the
only case, but every halting tape has the next timer nearly used up when T_1 runs out. T_2 − 4·T_1 is constant while both count down, so the condition is
fixed when T_1 is born. No residue shield: the timer in second place is ≡ 0 mod 4 at many arrivals (and newborn
timers ≡ 0 mod 4 occur), so mod 4 does not exclude the value 4; only size does.

**Along the deep runs (heuristic, `py/births.py`)** every birth of a last timer was logged: newborn sizes 16, 59, 870,
32,481, ..., 2^31, 2^119, 2^215, 2^394, 2^881, 2^1307, ... for 1RB1LD...---1RB and 25, 929, 31,253, 5,642,099, ...,
2^35, 2^44, 2^52, 2^127, 2^155, 2^2943, ... for the sibling. None is near 4, so none of these run-outs could halt.
In the real run a newborn last timer is the remainder of an older, larger one; a halt needs that remainder to be
exactly 4, a coincidence between tower-sized numbers. That is the "exact equality" failure of feature 3: towerres
can carry the run (pskip already does, with its own residue arithmetic), but residues cannot decide it. A proof of
non-halting would need the exact level map and an argument that the remainder is never 4.

So item 26 gives no H2 decision. towerres.levels has no machine to run among these 12.

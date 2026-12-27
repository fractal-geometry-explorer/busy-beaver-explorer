# 1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD

bbchallenge id 10442, a BB(6) holdout (group G06). **Family: nested counter, a block of ones turned into copies of
`01` and back, with a tripling inner counter and a recursive E-phase, both now written as block rules proved in Lean.**

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RF |
| B | 1LC | 0RA |
| C | 1LD | 1LB |
| D | 0LE | --- |
| E | 1LA | 0LA |
| F | 1RE | 1LD |

## What it does

Write `C(n)` for `0^inf C> 1^n 0^inf`: the whole tape one block of n ones, head in C at its left end. The run is a
sequence of cycles from one `C(n)` to the next, in three parts:

1. **Ones to copies of `01`** (Lean): `C(2x+2)` reaches `0^inf D> (01)^(2x+3) 1 0^inf`. Each round of the sweep runs
   right over the copies and back, turns two ones into a copy of `01` and adds one more copy at the left end.
2. **Inner counter** (Lean): `D> (01)^(n+1) 1` becomes `1 (01)^N 0 0 F>` (N = n+1, `y_run`) and a head block
   starts at the right end: `X(p, q, r)` = `0^inf 1 (01)^p 1 B> 1 (01)^q (11)^r 0^inf`, from X(N, 1, 0)
   (`x_start`).
   * round (`x_round`): X(p+2, q, r+1) -> X(p, q+3, r), in 6q+18 steps (any tape on both sides);
   * restart (`x_restart`): X(p+1, q, 0) -> X(p, 1, q+1);
   * end (`x_end0`, `x_end1`, `x_end00`): with p = 0 or 1 the head runs to the left end,
     `0^inf A> 0 x (01)^m (11)^s 0^inf`, (x, m, s) = g(N, 1, 0) (`g`, `xrun`, `fphase` in `lean/Counter.lean`).
   So r goes 2, 8, 26, 80, ... (r+1 triples) while the copies on the left are eaten.
3. **At the left end** (checked on the run, `py/counter.py`): with k = 2s ones, x = 0 and m even restart the
   counter with N = m+k+3; x = 0 and m odd start an **E-phase** from `1 (01)^(m+2) 0^(k+2) 01 E>`; x = 1 ends the
   cycle: `1 (01)^(m+k) 0 A>`, which becomes C(2(m+k)+4) (`fin`, `to_c`). After an E-phase the head is back at the
   left end with `(0 1)? (01)^m 1^k`: k even ends the cycle, k odd restarts the counter with N = m+k−1.
4. **E-phase** (decoded, next section): the head block runs through the zeros, two zeros per round; when its ones
   run out it plants a block of copies of `01` in the zeros, on which a counter of the same kind runs, and so on.
5. **Copies of `01` to ones** (Lean): `A> 1 1 (01)^m` reaches `C(2m+6)` in 4m+14 steps.

| step | `A> 1 1 (01)^m` | `C> 1^n` |
|---|---|---|
| 2 | · | n = 2 |
| 954 | m = 18 | n = 42 |
| 19,334 | m = 77 | n = 160 |
| 121,932 | m = 203 | n = 412 |
| 1,376,079 | m = 598 | n = 1,202 |
| 8,226,481 | m = 1,697 | n = 3,400 |
| 408,093,185 | m = 9,937 | n = 19,880 |
| 8,170,750,070 | m = 47,898 | n = 95,802 |
| 52,281,652,034 | m = 136,479 | n = 272,964 |
| 668,949,027,860 | | n = 823,870 |
| 4,101,521,502,068 | | n = 2,418,210 |
| 78,346,041,267,237 | | n = 8,391,884 |
| 388,994,814,492,615 | | n = 22,740,810 |
| 5,740,247,882,823,302 | | n = 71,144,918 |
| 29,571,892,643,847,268 | | n = 200,285,102 |
| 853,653,563,148,158,989 | | n = 731,652,296 |
| 3,037,266,198,551,419,559 | | n = 1,893,913,786 |
| 15,721,029,164,023,465,188 | | n = 4,144,091,930 |
| 134,656,271,756,328,725,790 | | n = 14,604,445,158 |
| 13,094,555,297,570,678,177,786 | | n = 126,721,270,260 |
| 793,821,562,253,072,515,769,335 | | n = 562,699,603,370 |
| 2,015,659,887,091,176,795,212,603 | | n = 1,409,988,212,842 |
| 24,355,316,485,247,977,771,193,108 | | n = 4,515,634,080,606 |
| 113,106,293,056,318,385,873,608,086 | | n = 12,141,231,565,624 |
| 4,037,443,395,293,338,085,101,501,575 | | n = 43,896,051,928,764 |
| 11,767,793,101,011,328,685,228,088,603 | | n = 112,526,429,293,680 |
| 80,264,230,916,412,050,679,221,231,685 | | n = 239,282,091,134,192 |
| 487,973,602,299,625,123,555,215,591,649 | | n = 856,955,487,418,174 |
| 6,488,012,347,999,334,399,961,930,897,617 | | n = 2,420,379,582,073,820 |
| 42,652,928,268,680,710,425,292,723,262,555 | | n = 7,979,440,148,629,380 |

(the rows to n = 71,144,918 from direct simulation and the accelerated simulator `c/wrsim.cpp`; the rows from
n = 200,285,102 on from the block rules, `py/handsim.py`, which reproduces all the earlier rows exactly, steps
included; no halt to step 4.3·10³¹)

## The whole run as block rules (E-phase decoded)

Look at the tape only at **round starts** `0^inf W 1 B> 1 (01)^q 1^r 0^inf`: a head block `1 (01)^q 1^r` at the
right end, and on its left a word W of blocks `(01)^c` (written P c), `0^c` (Z c) and single `1`s. From one round
start to the next, one of the rules below applies; each changes only the end of W and (q, r), and each is a theorem
for every value of its variables and every tape further left (`lean/Rules.lean`, `lean/EPhase.lean`, 30 rules).
The whole run from blank tape, cycles, inner counters and E-phases alike, is a run of these rules:

| rule (Lean) | W ends with | (q, r) | becomes | steps |
|---|---|---|---|---|
| `x_round` | P(a+2) | (q, r+2) | P(a), (q+3, r) | 6q+18 |
| `x_restart` | P(a+1) | (q, 0) | P(a), (1, 2q+2) | 4q+12 |
| `z_round`, `z_round2`, `b_round` | Z(a+2), or W empty | (q, r+2) | Z(a), (q+2, r) | 6q+10 |
| `z_restart`, `b_restart` | Z(a+5), or W empty | (q, 0) | Z(a), (1, 2q+5) | 4q+11 |
| `end_restart` | W = `1` | (q, 0) | W empty, (1, 2q+2) | 4q+12 |
| `plant` | anything | (q, 1) | W `1` P(q), (1, 0) | 2q+9 |
| `spawn_zp_even`, `_odd` | Z(a+8) P1 | (q, r ≥ 3) | q even: Z(a) P(q+4) Z1, (1, r−1); q odd: Z(a) P(q+5) Z(r−1), (1, 0) | 13q+51; 13q+3r+52 |
| `spawn_p_odd`, `_even` | P(a+1) `1` | (q, r ≥ 3) | q odd: P(a) `1` P(q) Z1, (1, r−1); q even: P(a) `1` P(q+1) Z(r−1), (1, 0) | 13q+24; 13q+3r+25 |
| `spawn_end_even`, `_odd` | W = `1` | (q, r ≥ 3; r = 2 for q even) | q even: `1` P(q+3) Z1, (1, r−1); q odd: `1` P(q+4) Z(r−1), (1, 0) | 13q+51; 13q+3r+52 |
| `merge_zpz` | Z(a+1) P(b) Z1 | (q, r+2) | Z(a), (q+b+2, r) | 6q+4b+10 |
| `merge_ppz` | P(a+2) `1` P(b) Z1 | (q, r+2) | P(a), (q+b+4, r) | 6q+4b+22 |
| `merge_zp1` | Z(a+1) P(b) `1` P1 | (q, r+2) | Z(a), (q+b+3, r) | 6q+4b+18 |
| `merge_pp1` | P(a+2) `1` P(b) `1` P1 | (q, r+2) | P(a), (q+b+5, r) | 6q+4b+30 |
| `merge_end_pz`, `merge_end_pp1`, `merge_end_p1` | W = `1` P(b) Z1, `1` P(b) `1` P1, `1` P1 | (q, r+2) | W empty, (q+b+3 / q+b+4 / q+3, r) | |

(The spawn rules are stated in Lean separately for even and odd r; W is kept in normal form, e.g. `0 1` after
zeros is read as P1.) So the E-phase is a **recursive counter on a word of blocks**: the head block eats the word from
the right, two zeros or two copies of `01` per round; when its ones run out it turns its copies into ones and starts
over; with one 1 left it **plants** its copies as a block `1 (01)^q`; when it reaches a lone `01` after zeros, a
planted block's separator `1`, or the left end, it **spawns**: depending on the parity of q it either uses one 1 or
turns all its remaining ones into a new stretch of zeros (an E-phase inside the E-phase); later it reaches the planted
blocks again and **merges** them into its copies. The blank-tape configurations C(n) are the round starts with W
empty and q = 1 (`b_restart` passes through C(2q+4)).

**What is left for a decision.** No rule can halt (each is a run of the machine to the next round start). A halt can
only come from a round start that no rule covers, for example a spawn with r = 2 away from the left end, or a lone
`01` after fewer than 8 zeros. `py/handsim.py` raises `Stuck` on such a configuration; it has never been reached.
Deciding the machine now means showing that the block system never reaches an uncovered configuration (or finding
where it does), a question about the counts in the words rather than about the machine.



## Status

Open, and reduced to a question about words of blocks. Every part of the run is now a sequence of proved rules: the
outer parts of a cycle, the inner counter and the E-phases alike (previous section). None of the rules can halt; a
halt could only come from a round start that no rule covers, and the run never reaches one as far as it has been
followed (29 cycles, 4.3·10³¹ steps).

* Lean (kernel), `lean/Blocks.lean`: **the halting question as a question about the block rules.** A word of
  blocks (`Blk`: `O` = 1, `P n` = (01)^n, `Z n` = 0^n, nearest block first) and (q, r) encode the round start
  `0^inf W 1 B> 1 (01)^q 1^r 0^inf` (`enc`); `Move` lists the rules of the table above as rewrite rules on (W, q, r),
  and `Move.reaches` proves each of them a positive run of the machine from the theorems of `Rules.lean` and
  `EPhase.lean`. A block step (`BStep`) is a rule followed by any rewriting that keeps the tape (normal form). The
  run reaches `start` = (`1 (01)^3`, 1, 0) at step 39 (`start_steps`), and
  `not_halts_of_blocks`: if there is an infinite sequence of block steps from `start`, the machine never halts;
  `halts_of_blocks`: if a finite one reaches a fatal word `W 0 0 | (q, 0)` with W ending in 1 (`Fatal`), it halts
  (`fatal`: 4q+8 steps to D reading 1). `py/handsim.py` is that sequence, computed. Exactly (`halts_iff_blocks`):
  the machine halts if and only if the block rules from `start` reach a word that no rule covers (`Uncovered`; the
  fatal words are such words, `Fatal.uncovered`) and the machine halts from that word. So a halt can only happen at
  an uncovered word. A rule set covering every word would turn this into a statement about the block system alone;
  a search of small words (abstract counts, exact below 12) found hundreds of uncovered classes and no closure, so
  that is left for later.
* Lean (kernel), the same for the two holdouts with this table started in C and E: `lean/Mirror.lean` in the folders
  of 1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB and 1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE (`not_halts_of_blocks`, `halts_of_blocks`, `halts_iff_blocks`, from `startC` at step 126 and
  `startE` at step 76), written by `py/port_siblings.py` with this folder's Lean files copied into `lean/P10442/`.
* Lean (kernel), `lean/Sweep.lean`: `ones_to_pairs` (`C(2x+2)` reaches `Y (2x+3) 0`), by induction (`sweep`,
  `sweep_e`) on the rounds `d_round`, `d_round_e`, with `c_start`, `d_first`; `pairs_to_ones` from `fill`. The rounds
  are in `lean/Rules.lean`, generated by `lean/rules.py` with `tools/py/bbtools/symtm.py`.
* Lean (kernel), `lean/Counter.lean`: `fphase` (C(2x+2) reaches `Lev (g (2x+3) 1 0)`), by recursion on p
  (`xrun`) on the rules `x_round`, `x_restart`, `x_end*`; `to_c`. Also `z_round`, `b_round` in `lean/Rules.lean`.
* Lean (kernel), `lean/EPhase.lean`, generated by `lean/erules.py`: the 25 other block rules of the table above
  (`z_round2`, `z_restart`, `b_restart`, `end_restart`, `plant`, 13 `spawn_*`, 7 `merge_*`) and the halt `fatal`, each for every value of
  its variables and every tape on the left (and, where stated, on the right). The spawn rules turn up to all the head
  block's ones into zeros; they are proved with the crossing lemmas, no induction is needed.
* Trusted (`py/handsim.py`, the block rules alone, Python big integers): from the first round start
  `1 (01)^3 1 B> 1 01` (step 39) the run passes through C(n) for the 29 values of the table, n up to 7.98·10¹⁵,
  and reaches step 4.3·10³¹ without an uncovered round start (13.4 million rule applications).
  Its steps and C(n) agree with `c/wrsim.cpp` on all 14 earlier cycles.
* Trusted (`py/lrhand.py`, the block rules alone under the longrun tool, 5 December 2026, results in `runs/`):
  from this machine's start 37 cycles (the last C(n) with n = 5.4·10²⁰, at step 2.3·10⁴¹), 1.6·10⁹ rule applications,
  step 10⁴², and no uncovered word; from the starts of the two same-table holdouts (states C and E) 35 and 41 cycles,
  about 10⁴¹ steps, no uncovered word. When the ones run out on a block of zeros, that block was never smaller than 33
  after the first cycles (5 once in cycle 1 of this start, 9 once in cycle 2 of start E; 2 would halt), and a
  zero-making spawn never had fewer than 124 ones after the first cycles (3 would halt). The small values (33, 61, 97,
  105, 123 and r = 124) come from a few local configurations, such as `P(252) Z(191) P(55)` with q = 1, that recur
  identically in every cycle: the near misses are a fixed finite repertoire, not chance.
* Trusted (`py/roundcheck.py` with `c/rtrace.c`, direct simulation): every round start of the direct run to step
  2.89·10¹⁰ (142,560 of them, with their words, q, r and step numbers) is a round start of `py/handsim.py`.
* Trusted (`py/rulefind.py`): how the rules were found: a simulator that infers the rule for each kind of round start
  from small copies of it (each count exact below 10, otherwise only its parity) as polynomials in the counts. It
  agreed with the direct run at every round to 2.89·10¹⁰ steps; the rules it used were then written out by hand and
  proved.
* Trusted (`c/cycles.c`, direct simulation): the cycles above, no halt to step 52,281,652,034.
* Trusted (`c/wrsim.cpp`, accelerated: runs of a word crossed at once, shift rules `u^n w -> w v^n` found and
  applied automatically; exact: its edge events agree cell for cell with `c/plainev.c` for all 56 events to 3·10⁹
  steps, `py/wrcheck.py`): 14 cycles, n up to 71,144,918, no halt to step 2.8·10¹⁶. `py/counter.py` checks g and
  the transitions at the left end on all its events.
* Lean (`lean/Blank.lean`): no halt in 10⁷ steps.

## Near misses: distances to powers of 3

A halt needs the head block to enter a block of zeros Z with an even number r of ones and Z = r + 2 (it then runs out
of ones on `W 0 0`). In the far runs the gap Z − r is never below 5, and after the first cycles never below 19
(`py/lrhand.py`, `runs/`). Where the numbers come from (`py/nearmiss.py`):

* **Exit formula.** A block `(01)^m` planted in front of a fresh head block (q = 1, r = 0) is used up by the tripling
  counter in stages with r = 2·3^k − 2 ones. With k the least k ≥ 1 such that m + k + 3 ≤ 3^(k+1), and
  m_k = m − 3^k + k + 1 even, the head block leaves it with q = 1 + 3m_k/2 and **r = 3^(k+1) − (m + k + 3)**: the
  distance from m + k + 3 up to the next power of 3. (Checked against the rules for every m < 5000; for m_k odd one
  copy is left and r is one more.) Zero blocks are made from such r (a zero-making spawn leaves r − 1 zeros), so the
  fatal coincidence is a relation between distances to powers of 3 of related block sizes, which is why it looks
  Collatz-like.
* **Why the small values repeat.** The near misses 33, 61, 97, 105, 123 and the spawn with r = 124 come from small
  planted blocks (e.g. m = 8, 42, 66, 79 after the spawn with q = 541, r = 124) whose sizes are fixed by the small
  germ that planted them, so the same chain of rules runs every time that germ recurs (2,880 times in the first 22
  cycles). The run is a hierarchy: each new cycle adds new kinds of entries into zeros, and the new ones have larger
  gaps (smallest new Z − r per cycle of first appearance: 5, 21, 19, 61, 487, 3,544, 12,940, 7·10⁶, 10⁵, 7.5·10⁸,
  3.8·10⁸, 6.2·10⁸ for cycles 1 to 21; and from cycle 10 on the new gaps exceed r itself).
* **What an invariant would need.** Not a bound on small numbers (the repertoire is finite and checked) but a statement
  about the large ones: that whenever a block made from a large exit value meets a head block whose r is another
  large exit value, the two powers-of-3 distances differ by more than 2. The numbers above suggest the gap grows with
  the level, but nothing proves it; a proof would have to follow the ternary structure of the block sizes.

* **Not a closed set (6 December 2026, `py/nearmiss.py --screen`).** Treated as block-rule states, the entries into
  zeros do not close up: new distinct entries (Z, r) appear in every second cycle (1, 2, 15, 8, 18, 12, 56, 31, 61,
  79, 31, 107, 80 new ones in cycles 1 to 23; 810 distinct ones in 30 cycles), each new batch with a larger smallest
  gap. No simple invariant separates them from the halt either: over those entries Z − r takes every residue mod 2, 3,
  4, 5, 7, 8, 9, 16, 27, 32, 64 and 81 (the same from starts C and E, up to small-sample gaps), so no congruence rules
  out Z − r = 2, and Z against the planted block (01)^m eaten just before ranges from 0.19·m to 7·10¹⁰·m, so no linear
  inequality does. A closed set of states that excludes the halt would have to carry the ternary arithmetic of the
  exit formula exactly; the finite repertoire explains the small near misses but cannot be the certificate.
* **The other route is quieter.** Every zero-making spawn away from the left end had r even (all three starts, 22
  cycles), so r = 3 (which would leave Z2 and halt) never came up there; only start E had zero-making spawns with r
  odd, at the left end, with r = 19,487 and 2,545,443. This is an observation, not a lemma: a head block with r odd
  reaches a spawn site only if the blocks it crosses are small enough, so a proof again needs sizes, not parity.

## One trajectory behind every near miss (7 December 2026)

Leads list item 19 asked whether the near misses, which are not a finite list, form a recursive grammar: are each
cycle's new kinds the previous cycle's kinds under one substitution? They are generated by something simpler and
exact, one fixed run, but that run is not a substitution.

* **Every block of zeros lives a prefix of one run, T** (`py/tgram.py`). A block of zeros is only ever made by a
  zero-making spawn (`spawn_zp_odd`, `spawn_p_even`, `spawn_end_odd`), which leaves `... Z(s) | (1, 0)`: a fresh head
  block right of the zeros. Until the zeros run out, the rules read only the block's count (against the thresholds 1,
  2, 5, 8 of the rules that use it) and the blocks to its right. So the block's life is the life of **T**, a fresh
  head block on an unbounded block of zeros, cut at the first rule of T that needs more than s zeros; from that rule
  on, the real run takes over with what lies to the left. T is one fixed run. Inside it, T plants blocks, spawns
  smaller blocks of zeros, and each of those again lives a prefix of T: T is defined by its own beginning, which is
  the recursive grammar the lead asked about.
* **The halting sizes are explicit.** A cut is harmless except in two kinds of narrow window: where T, after using c
  zeros, restarts (`z_restart` needs 5 zeros: a block of s = c+1, ..., c+4 zeros ends on a word no rule covers) or
  spawns (`spawn_zp` needs 8: s = c+1, ..., c+7). In both, **s = c+2 halts the machine** (for a restart that is the
  fatal word `W Z2 | (q, 0)`); the other sizes in a window reach an uncovered word that does not halt in direct runs.
  So a block of zeros halts the machine exactly when its size is one of **2, 28, 74, 114, 288, 622, 715, 772, 1044,
  1209, 3391, ...** (c+2 over T's restarts and spawns; below 10^40 there are 71 restarts and 332 spawns, the restart
  points growing about 3^1.2 = 3.8 times from one to the next). Checked: direct runs of the machine from
  `1 (01)^5 0^s 1 B> 1 01` for every s up to 4,000 halt for exactly these 11 sizes (`c/gapdirect.c`), and on the
  block rules, for every s < 3000 and two different left neighbours, the blocks that end on an uncovered word are
  exactly those in the windows. This is the block-rule form of the November observation on
  1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB ("which gaps are fatal": G = 3, 29, 75, 115, ..., 3392 in its encoding,
  G = s + 1, and "a fresh run inside a gap repeats the run"), now exact, for all sizes, and shared by the three
  machines.
* **Why new kinds appear every second cycle.** About every second cycle makes one large block of zeros at the left
  end (`spawn_end_odd`, size close to n); the others use a single one there (`spawn_end_even`). The large block's
  life shows T up to about n, a few times further than the last such cycle. The new near misses of a cycle are just T's next stretch. The small repeated ones (33, 61, ...) are
  T's own early sub-blocks: inside T the zero blocks born up to 10^16 have only 29 distinct sizes (123, 319, 347, 391,
  16329, ...), the nearest to a window being 123, 4 above the spawn window 113-119.
* **The exact jump.** `py/tgram.py` logs T's bottom events (each rule that changes T's bottom block) and replaces the
  life of every new block of zeros by a lookup in that log: the first event that would use more than s zeros, with
  s - c zeros left. T itself is computed with the same jump for its own sub-blocks. The jumped run equals
  `py/handsim.py` exactly (every C(n) and its step number) on the 14 cycles from this start and 22 from each of
  starts C and E that were compared. It needs about 1,900 rule applications for cycle 20 where `py/handsim.py`
  needs 422,000.
* **Far runs** (`py/farrun.py`, 25 minutes per start, results in `runs/tgram-far-{A,C,E}.json`): from this machine's start 3,641 cycles, the last C(n) with n about 10^2102, step about 10^4205; from starts C and E 3,661 and 3,710 cycles, steps about 10^4213 and 10^4196; T itself followed to c = 10^2102.
  No word that no rule covers, and no block of zeros, in the outer run or inside T, whose size lies in a window.
* **Not a substitution** (`py/tstats.py`). T's word of bottom events (40,147 events up to c = 10^684) has factor
  complexity p(n)/n^2 = 2.7, 4.0, 9.4 for n = 8, 16, 32, still rising, while a word generated by a substitution has
  p(n) at most C n^2; the ratios between successive restart positions take 149 different values (2 decimals) among
  the last 200, where a self-similar T would repeat a finite set. The reason is the exit formula: a planted block
  `(01)^m` is used up with r = 3^(k+1) - (m+k+3) ones left, a distance to a power of 3, so T's next restart is a
  ternary function of the last one. The grammar is exact but driven by that map, so it does not close to a finite
  list; what is left is an orbit question: does any block of zeros the run makes ever have a size in a window?
* **Odds** (`py/tstats.py`, heuristic, not a result). If each distinct block size s were a random number near s,
  it would land in a window with probability (window values in [s/3, 3s]) / (8s/3). Summed over the 9,554 distinct
  sizes of the first 1,186 cycles: 0.59 from sizes of at most 10 digits (all checked: none lands), 1.7*10^-9 from
  all larger ones (all checked as well, to 10^1100). Each further cycle adds a few sizes about three times larger,
  with probability about 10^-d each for sizes of d digits, so the chance of a halt beyond the far runs is far below
  10^-1000. A decision has to be a proof; the route is to control where T's restart positions c fall against the
  sizes T and the outer cycle make, which are both values of the same ternary map.

## Whole blocks of zeros in Lean: 10^20000 steps for three machines (27 December 2026)

**Lean, with compiled code: none of the three machines with this table halts in its first 10^20000 steps from blank tape.** They are this machine, `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB` (this table
in a mirror, started in state C) and `1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE` (started in state E). Until now Lean had 10^7 steps, and the unproved program `py/farrun.py` about 10^4200.
All three stay open.

Two jumps make this possible. Both are theorems for every size:

* **A block of zeros at once** (`jumpTo_next`). This is the run T of the section above. `lean/ZeroRun.lean` runs T once with a *bottom* `H c` in place of the endless zeros, where c counts the zeros used
  so far, and keeps its states in a log. A state of the log is right for every block of more than c zeros and for every word on its left (`Life`). So a new block of zeros goes straight to
  the last state of the log that it can reach. T uses its own log for the blocks born inside it.
* **A block of 01 at once** (`x_chain`). A head block (1, 2u − 2) on a long block of copies of 01 uses up its ones, restarts three times as big, and so on: after k restarts it is
  (1, 2·3^k·u − 2), and u(3^k − 1) − k copies are gone. The older programs made these restarts one by one, and nearly all of their time went there.

With both jumps the work grows only in proportion to the number of digits: about 31 leaps for each doubling of the step count, over the whole range that was run, and T needs about 9 states in its log
for each doubling. The word on the left of the head block stays very short (0 to 7 blocks at the moments printed).

- `lean/ZeroRun.lean` (kernel): `move_next` (the 30 block rules as one function on words, bottom included, with a lower bound for the steps of the rounds), the two jumps, and `Outer.steps_of`, which turns a
  computed run into a number of steps without a halt. Every state is stored together with the proof that it is reached.
- `lean/LongBound.lean` (compiled code, `check_long.sh`): `long_run_A`, `long_run_mirrorC` and `long_run_mirrorE`, about 2.1 million leaps each. The two mirrored machines are stated with their own tables.

The limit is now memory (4 GB at 10^20000 steps, because T's log holds 600,000 states with numbers of up to 10,000 digits) and not time (one minute per machine). A halt still needs a block of zeros of
exactly a halting size, so the odds of the section above do not change, and a longer run would not decide the machine.

```sh
holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/lean/check_long.sh   # about 3 minutes, 5 GB of memory
```

## Few sizes of a block of zeros halt (27 December 2026)

Every block of zeros starts with a fresh head block on it and lives the beginning of the run T (two sections above). So one can ask, for **every size s**, how that life ends. `lean/Sizes.lean`
(kernel) answers this with a list of the *places* c, the zeros T has used when a rule needs 5 or 8 of them at once (a restart or a spawn):

* **At every place c the size c + 2 halts**, whatever the word on the left is, if it ends in a 1 (`Cover.some_halt`). For the spawns this uses a new rule, `fatal_spawn`:
  the head meets the 1 behind the two zeros after 6q + 14 steps.
* **All sizes that are not among the 8 after a place are safe** (`Cover.few`): the machine uses up all but one or two of the zeros without a halt, and its head block still has ones
  (`Safe`). This holds for every word on the left. What happens after that depends on the word.

| sizes up to | halting for sure | not proved safe (the halting ones included) | Lean |
|---|---|---|---|
| 4,000 | the 11 sizes 2, 28, 74, 114, 288, 622, 715, 772, 1044, 1209, 3391 | at most 88 | `small_halt`, `small_safe`, kernel |
| 10^12 | 55 | at most 440 | `sizes_12`, kernel |
| 10^40 | 403 | at most 3,224 | `sizes_40`, compiled code |
| 10^10000 | 161,118 | at most 1,288,944 | `sizes_10000`, compiled code |

So of the sizes up to 10^10000 fewer than one in 10^9993 can halt the machine before its zeros are nearly used up. The 11 sizes are those that direct runs of the machine found (`c/gapdirect.c`), and 403
is the number of restarts and spawns below 10^40 that `py/tgram.py` found.

This counts sizes. It does not say which sizes the real run makes, so the three machines with this table stay open: a block of a halting size may still come.

## For later

* A decision. The only halting round start found among small words is a stretch of exactly two zeros after a `1`
  or a copy of `01`, reached with no ones left: `W Z2 | (q, 0)` halts 4q+8 steps later (D reads 1; `fatal`, `Fatal.halts`). The block system
  gets there in two ways: a spawn that turns its ones into zeros with exactly r = 3 (it leaves Z2 and r = 0), or a
  stretch of zeros entered with an even number of ones r and exactly r+2 zeros (the zero rounds end at Z2, r = 0).
  Both are coincidences of the counts, not of the block patterns: in the run, zero-stretches are entered with r even
  about 290,000 times, with Z − r almost always hugely negative but once equal to 5 (in the first cycles), and the
  smallest r at a zero-making spawn is 124. No parity or size invariant rules them out (both parities of Z occur when
  r = 0), so a never-halts proof needs to control these numbers, which looks Collatz-like; a halt would be found by
  following the block system. Other words no rule covers (a lone `01` after fewer than 8 zeros, a spawn with r = 2,
  ...) do not halt by themselves but would need more rules; the run has not reached any of them. A lead: the near
  misses come from a finite repertoire of local configurations that recur in every cycle (`py/lrhand.py`, `runs/`);
  an invariant describing the words near the head block might show that the counts there never line up.
* The two holdouts with the same table started in another state (below) run on the same rules: `py/handsim.py`
  with START = C or E reproduces their direct runs round by round to about 10⁹ steps (`py/roundcheck.py`), and goes
  on for 28 and 32 cycles without an uncovered round start. A decision of the block system from their first round
  starts decides them too (in Lean: their `Mirror.lean`).

## Pages

- [`pages/holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/explainer.html`](../../pages/holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/explainer.html)
- [`pages/holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/proof-status.html`](../../pages/holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/lean/check.sh
gcc -O2 -o cycles holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/c/cycles.c && ./cycles 60000000000
g++ -O2 -o wrsim holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/c/wrsim.cpp && ./wrsim 1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD 01 1e30 1500 10000000 > ev.txt
python3 holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/py/counter.py ev.txt
gcc -O2 -o plainev holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/c/plainev.c && ./plainev 1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD 3000000000 100000 > p.txt
./wrsim 1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD 01 3e9 100 100000 0 1000000000 > w.txt && python3 holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/py/wrcheck.py w.txt p.txt
python3 holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/py/handsim.py 29 3600
python3 holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/py/nearmiss.py 22 && python3 holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/py/nearmiss.py 22 --screen A
gcc -O2 -o rtrace holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/c/rtrace.c && ./rtrace 28900000000 > rt.txt && python3 holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/py/roundcheck.py rt.txt
./rtrace 1000000000 4 > rtE.txt && python3 holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/py/roundcheck.py rtE.txt E
python3 holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/py/tgram.py 14 && python3 holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/py/handsim.py 14 60
python3 holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/py/farrun.py A 1000000 1500 far-A.json   # also C, E
python3 holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/py/tstats.py 300 A 60
gcc -O2 -o gapdirect holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/c/gapdirect.c && ./gapdirect 4000 4000000000
python3 holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/py/port_siblings.py && holdouts/1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB/lean/check.sh && holdouts/1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB`](../1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB/README.md): rename A→D, B→E, C→A, D→B, E→C, F→F and exchange left and right; it is this table started in state C, in a mirror
- [`1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE`](../1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE/README.md): rename A→B, B→C, C→D, D→E, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror

<!-- end of related machines -->

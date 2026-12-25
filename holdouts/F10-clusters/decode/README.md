# One decode per remaining F10 cluster (23 December)

The clustering of the 14 F10 machines (`../README.md`) left four clusters without a decode: C3, C4, C6 and C7.
This folder holds one decode attempt for one machine of each. Two came out complete at the level of an exact,
checked model (C4, C3); C7 was completed on 25 December, C6 is partial. Nothing here is a proof and nothing is in Lean: every statement
below **rests on trusted computation** (plain simulation, or a model compared with plain simulation), and each one
says how far it was checked. No machine changes status.

| cluster | machine | result |
|---|---|---|
| C4 | `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC` | complete trip rule, halting condition, model checked against 4·10^10 direct steps, run to 3.4·10^17 steps without a halt; the front block follows a square-root law with bounded error |
| C3 | `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA` | three-counter machine with a Collatz-like outer map; fitted rule tables reproduce 1,275 of 1,275 edge events; the set of shapes does not close |
| C6 | `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA` | partial: kink encoding and the three common regimes of a left-end turn; collisions not decoded |
| C7 | `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE` | exact tested phase map: [`phase/`](../../1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE/phase/README.md); the laws below were the first pass |

## C4: `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC`

**Canonical tape.** `0 1^k [D] R`: a run of k ones at the left, the head in state D on the first cell of R, and R a
word that parses into the tokens `11` and `100`.

**One trip** (from one such tape to the next). k decreases by 2, and R is rewritten at the first place where the greedy
parse into `11` | `100` fails:

* next cell is `0`: that `0` becomes `111`;
* next cells are `101`: they become `10010`

(cells beyond the right end are 0). A trip takes 8·(tokens passed) + 2 steps in the first case and + 8 in the
second. The fit of this step formula has residual 0 on 14,743 trips.

**Visit.** When k reaches −1 the head visits the left end (tape `0 R`, state E on a new left cell), one extra step.
After a visit the tape is `0 1^n1 00100 1^n2 …` and the next round starts with k = n1 and R = `1^(n2+5) …`.

**Queue picture.** In run-length form R is a list of pairs (n ones, z zeros), and a trip does one of

| first pair that is not (odd, 2) | effect |
|---|---|
| n even | n += 3, z −= 1 (merge with the next pair when z reaches 0) |
| n odd, z = 1 | (n,1)(n',z') becomes (n,2)(1,1)(n'−1,z') |
| n odd, z ≥ 3 | (n,z) becomes (n,2)(3,z−3) |

So the tape is a queue of odd blocks `1^odd` separated by `00100`. Each visit creates one even block (a carrier) at
the second block; the carrier moves right, three trips per block, adding 3 to a block on entering and 3 on leaving.
The front block of size n1 pays for (n1+1)/2 trips. Carriers often stop mid-queue and are absorbed by the next
carrier. Leftover trips extend a reservoir `(00111)*` at the right end.

**Halting condition.** The only halting transition is B reading 1. It is reached exactly when, at a visit, the first
run of 1s is followed by exactly one 0 and then a 1. With the normal separator `00100` that needs a front block of a
single 1 followed by an odd second block (oracle: n1 = 1 with n2 odd halts at the next visit; n1 = 1 with n2 even
and n1 = 2…8 do not).

**Checks.**

* `c4/model4.py` (cell-level Python model): 855 of 855 visits of a direct run to 2·10^8 steps.
* `c4/qsim2.cpp` (run-length model, exact step count in 128-bit integers) against `c4/direct.c`: all 7,083 visits
  compared up to step 39,987,820,256 agree in tape hash and in step count (visit 7,086 is at exactly that step in
  both).
* Long model run (`c4/run_4M.txt`): 4,194,304 visits, 17,045,235,573 trips, 3.382477·10^17 steps, no halt and no
  configuration outside the rule table. At the end the tape has 12,403,081 cells, the queue 4,098 pairs, and the
  front block is 12,197. The smallest front block over the last doubling of visits was 8,597 (6,071 and 4,283 in
  the two doublings before). The front block grows like 5.95·sqrt(visits).

**What would settle it.** Non-halting follows from "the front block at a visit is never 1". Empirically the front
block is about 6 times the number of blocks and its minimum over each doubling grows by √2, so the halt is very
unlikely, but the proof needs an invariant of the queue (a lower bound on the second block in terms of the queue
length), which is not found yet. The model makes that question cheap to study.

**Block weights (24 December): why no simple invariant was found.** Call the first L blocks *clean* when they are
odd and separated by `00100` (pairs (n_j,2)(1,2)). Three exact facts, checked on visits 60 to 2,500 with
`c4/pairmodel.py` (a Python pair model that agrees with the cell model on every visit up to 400) and
`c4/frontier_stats.py`:

1. *Carrier law.* Inside the clean prefix the carrier of a visit spends exactly 3 trips per block and never stops. A
   block that it passes moves one place forward and gains exactly 6, or 8 when it becomes the front block (74,088
   and 2,440 cases, no other value). The other 1,229 old clean blocks were not clean at their new place, because
   the carrier ran out of trips before it reached them.
2. *Weight.* So w_j = j + (n_j − 1)/6 does not change while block j walks to the front (it gains 1/3 at the last
   step). The front block gives T = (n_1 + 1)/2 = 3·w_1 − 2 trips, and the carrier needs 3·(L − 1) of them to reach
   the end of the clean prefix: the trips left for the frontier are 3·(w_1 − L) + 1.
3. *Halting.* The halt needs a front block of 1, that is a block of weight about 1 at the front. Weights are fixed at
   birth, and blocks are born only at the frontier, so the question is only how small the weight of a new block can be
   compared with the weight w_1 of the front block at that moment.

The answer in the data is "anything from w_1 − 6 to w_1 + 8", with a bell-shaped spread (3,715 births: mean +0.02,
variance 2.6). The frontier (the junk words such as `7 1_3 9 1 1 1 9_1 3 3 3` before the reservoir) behaves like a
pseudo-random source, driven by a leftover trip count that itself ranges from below −12 to +21. So the weight of the front block is a
walk over generations (one generation is about w_1 visits) with a small upward drift, about +0.4 per generation
including the 1/3 above, which matches the measured growth front = 5.95·sqrt(visits). No inequality between
neighbouring blocks is preserved, which is why the thresholds tried (n_j ≥ 6·(L − j) + c) do not close: they lose
one block of clean prefix per visit unless the frontier supplies one.

*Heuristic odds.* At visit 4,194,304 the front weight is about 2,000. For a walk with drift 0.4 and variance 2.6 per
generation the chance of ever coming down to 1 is about exp(−2·0.4·2000/2.6), below 10^−200. This is a heuristic
estimate from a random-walk picture, not a bound. A proof would need a deterministic lower bound on birth weights from
an exact description of the frontier words, and nothing found so far suggests that the frontier is regular.

**The level is regulated (24 December, second pass).** Three measurements that change the picture above. All rest on
trusted computation with the run-length model `c4/qsim2.cpp` (new mode 4: one line per visit) and `c4/level_law.py`;
the full output for 4,194,304 visits is `c4/level_4M.txt`.

1. *The front block does not walk.* Write T = (n_1 + 1)/2 for the trips a front block pays for. Following one line of
   descent (a block, then the block that was at the front when it was born, and so on) through 4,106 generations, T
   changes by +1.476 per generation on average with standard deviation 5.0, but the changes cancel: the line never
   strays more than 17.8 below or 19.3 above a straight line. A walk with independent steps of that size would stray
   about 320. The lag-1 autocorrelation of the changes is −0.43 (−0.5 is the value for noise around a fixed line).
2. *A square-root law with bounded error.* Over all visits, T² = 8.863·visits − 5,229 fits with a residual that does
   not grow: in each of the twelve doublings from visit 1,024 to 4,194,304 the standard deviation of T − sqrt(fit) is
   between 4.4 and 5.1 trips, and since visit 8,192 its extremes stay inside −18.4 … +35.8 trips while T grows from
   257 to 6,099.
3. *Where the law comes from.* The number of ones on the tape pins the level: T stays within 35 trips of
   sqrt(3·ones) at every visit after 1,024, because the weights in the queue are nearly equal (at visit 199,000 the
   443 blocks in the queue will pay between 1,314 and 1,351 trips). The ones obey exact bookkeeping: a visit with Z
   stops of the kind `0` → `111` and B stops of the kind `101` → `10010` changes the number of ones by 5 + Z − 2B
   (4,194,298 of 4,194,300 visits; the other two differ by 3). Passing a block costs Z, B, Z and is neutral, so only work
   at the frontier changes the count. The ones grow by 2.955 per visit, with 0.687 trips per visit writing on the
   blank end.

So the random-walk picture in the paragraph above is too pessimistic about the mechanism: the weight of the front
block is noise of fixed size around a deterministic square-root curve, not a walk. The heuristic odds only get
smaller. The halt still needs T = 1.

*What does not work.* The block sizes cannot be dropped from a proof. `c4/adversary.py` replaces the trip count of
every visit by a random number (the same as replacing the front block), on the cell-level model. With 4 or more trips
per visit the normal shape almost always survives (no failure in 400 runs of 300 visits for trips fixed at 4, 5, 6 or
7, or drawn from 4 to 5), but not always: one run in 400 halts for trips drawn from 4 to 6, from 4 to 7 and from 4 to
12, each time from junk two or three blocks behind the front, such as `17 1 9_1 7_1 1_1 1 3 3 …`. With 3 or fewer
trips allowed the halt is common. So no invariant that forgets the sizes ("at least 4 trips, any tape of this
grammar") is closed, which agrees with the failed closed-language searches.

*What a proof would need now.* Two statements, both about sums and not about single blocks: (a) the ones grow at
least linearly in the visits, which by the bookkeeping is a bound on B stops against Z stops at the frontier; (b) the
smallest block weight in the queue stays within a constant of the average. Statement (b) is the smoothing seen in
measurement 3. Neither is proved.

**Towards the two bounds (24 December, third pass).** Neither bound is proved. What is new: the exceptions are
explained, bound (a) is reduced to a statement about gaps, and bound (b) is replaced by a sharper measured law.

*The two exceptions* to the ones bookkeeping are visits 4 and 9 of the run, the only visits where the front block is
not followed by the separator (`11 3` and `29 3 3 3`: the reservoir comes straight after the front block). The visits
after them, 5 and 10, have a front block of 3, the smallest of the run. From visit 10 to visit 4,194,304 the rule
5 + Z − 2B is exact.

*Bound (a), ones at least linear in the visits.* With T = Z + B trips in a visit the rule reads 5 + T − 3B: the ones
grow as long as fewer than a third of the stops are B stops, plus 5. Passing a block is exactly one third B, so the
margin is the 5 free ones per visit against the extra B stops at the frontier, which cost 2.045 ones per visit on
average. A worst-case bound on those is missing. One exact tool, `c4/potential.py`: for the list right of the counter,
Ω = ones − zeros + 2·(pairs with finitely many zeros) − 2·(pairs with exactly one zero) is not decreased by any trip
(by cases on the four trip rules; 111,022 trips checked, changes 0 to 6). It gives zeros ≤ 3·ones − Ω, so (a) would
follow from "no gap is much wider than the blocks around it". That is not a local fact: a separator's gap grows by
one each time a carrier runs out of trips exactly there, and gaps of 3, 4, 5 and 6 zeros after a single 1 occur
(101,645, 3,939, 143 and 12 times at the visits of the first 300,000). After visit 20 the zeros never exceed 0.42 of the ones (first 300,000 visits).

*Bound (b), smallest block near the average.* Measured on the 4,194,304-visit log with `c4/genmin.py` (output in
`c4/genmin_4M.txt`), cutting the visits into 4,127 generations (stretches as long as the clean prefix):

* a front block pays at most 3 trips fewer than the smallest of the queue-length of front blocks before it (visits
  2,004 to 200,003: 12 cases of −3, 6 of −2, 76 of −1, all others 0 or more);
* the smallest T of a generation changes by −4 to +6 from one generation to the next, +1.47 on average; over any
  three generations it changes by at least −1 and over any five by at least +1.

So the conjecture to prove is "the generation minimum never falls by more than 4 and rises over five generations".
The reason it holds is that a new block's T is set by where the frontier is when it is born, and the frontier is
pushed by the pooled spare trips of all recent front blocks, so a child follows the average of its parents and a
low block leaves no low descendants. In the pure reservoir mode this is exact: from a flat queue with T = 59 the next
generations are 59 60 67 repeated, then 60 62 65/66/69, and the minimum never drops.

*Random clean queues do not halt.* `c4/random_queues.sh` starts the run-length model (new mode 6 of `qsim2.cpp`) from
queues of M = 2 to 40 clean blocks of equal weight, with a random spread of the sizes and 0, 3 or 20 reservoir units:
81 settings, 300 seeds each, 3,000 visits, no halt and no tape outside the model (`c4/random_queues.txt`; the seeds
of a setting coincide when the spread is 0). Even a queue of two blocks grows. With the free-trip test above this
places the danger exactly: a halt needs junk next to a front block that is too small for its place, and the machine's
own rule does not seem to produce that from any clean queue.

*The frontier is not finite-state (24 December, fourth pass).* The hope was that the frontier (the pairs between the
clean prefix and the reservoir: junk, stuck carriers and the blocks behind them) takes finitely many shapes, so that
the map from one generation to the next is a finite-state transducer. It does not. `c4/frontier_shapes.py` on
1,000,000 visits (new mode 9 of `qsim2.cpp`, output `c4/frontier_shapes_1M.txt`) counts the distinct frontier words
with sizes above 3 reduced to odd or even: 2,914 after 10,000 visits, 18,167 after 100,000, 104,097 after 1,000,000,
still growing by about one new word per ten visits. Collapsing runs of clean blocks and runs of unit blocks to one
letter each leaves 80,993. The 1,000 commonest words cover only 80% of the visits. The length of the frontier has a
geometric tail (12% of visits have 10 or more pairs, 0.8% have 20 or more, the longest has 48), the reservoir
reaches 82 pairs, and the spare trips T − 3·(clean blocks) range from −51 to +36.

So the frontier is an unbounded word with a thin tail, like the queue of a stable but busy server, and a proof of
the generation-minimum conjecture cannot be a finite case check. It would need a potential on frontier words of any
length (a drift argument), with the exact trip rules as its only input. The quantity Ω above is one such potential
for the gaps; none is known for the spare trips.

**A drift statement (24 December, fifth pass).** Still not a proof, but there is now a precise statement that would
give one. Let the number of trips of every visit be chosen freely, as a sequence T, and let F(T) be the sequence of
payoffs (n_1 + 1)/2 of the front blocks that result. The real machine is a sequence with T = F(T). Programs and output
are in `c4/forced/`; the model reproduces 19,000 visits of the real run when it is fed its own payoffs. Everything
below is trusted computation or random search.

* *Shift law.* F(T + 3) is F(T) + 3, one place later (1,183,200 entries compared, none different; m from 12 to 62).
  The reason is the carrier law: 3 more trips carry every carrier across one more clean block. So F does not depend on
  the level m, only on m mod 3, and a statement about it at one level is a statement at all levels.
* *Gain on average.* For random T at or above m, a single payoff can fall below m, but every 10 consecutive payoffs
  averaged at least m + 1 (32 settings, 200 sequences each).
* *Sums alone are not enough.* The rule "every window of T sums to at least its length times m, minus D" is not kept
  by F. Alternating inputs lose level: m − 13, m + 13 gives payoffs about 10 lower on average. All 859 periodic inputs
  of period up to 5 that stay within 2 of m gain at least 0.75. A potential has to punish large differences between
  neighbours; in the real run neighbours differ by 4.15 trips on average, by 43 at most (200,000 visits).
* *The statement (see the sixth pass: c is at least 12, and it is open whether any c works).* **Conjecture: there is a constant c such that if all of T is at or above m, then all of F(T),
  F(F(T)), … is at or above m − c.** F was defined from a flat clean
  queue here; for non-halting the same bound is needed from the tape of the real run at one visit where every block in
  the queue pays more than c + 1. In
  the hill climbs the lowest payoff was m − 4, m − 5 and m − 6 for m = 0, 1, 2 mod 3, and later generations (up to
  eight) did not go lower than the first. The same holds for the machine itself started from adversarial clean queues:
  with payoffs within 8 of 60, 61, 62 and 90 the lowest later payoff was 47, 47, 50 and 80, that is at most 6 below
  the lowest allowed start. These are searches, so the true constant may be larger.
* *A local rule?* To prove the conjecture by a finite check one wants a rule on L neighbouring payoffs that contains
  all sequences at or above m and is closed under F. `window_closure.cpp` grows such a rule by sampling. L up to 8
  fails or keeps drifting down (L = 2, 3, 4 run away within seconds; L = 8 reaches m − 9 and grows faster with time).
  L = 10 with payoffs above m + 3 lumped together stayed at m − 6 for 18 million sampled sequences, but the number of
  windows was still creeping up (55,840), so it is not closed yet either.

This corrects the hope in the third pass that the generation minimum could be handled alone, and the fourth pass's
remark that no candidate for a drift argument is known: the conjecture above is one.

**The drift conjecture, tested harder (24 December, sixth pass): the bound found above was wrong.** The fifth pass found
nothing below m − 6. Better searches do, so read its bullets "The statement" and "A local rule?" with this correction.

* *Genuine lows go to m − 12.* From an input with every trip count at or above m, one generation can hold a block at
  m − 9 and one at m − 12 (`c4/forced/lows.txt`; both recomputed with the separate cell-level program
  `c4/forced/check_low.py`). For m = 0 mod 3 a low of m − 7 was found, against m − 4 before. So the constant c of the
  conjecture is at least 12.
* *Whether any constant works is open.* The lowest value moved from m − 6 to m − 9 to m − 12 as the searches got better.
  No m − 15 case was found (31 million sequences started from the m − 12 case). The first examples sat behind large
  blocks (46 and 107 above m), which suggested a bound in terms of the largest block, but that is not needed: later
  runs found m − 12 behind a block only about 24 above m, and m − 9 behind other low blocks.
* *Later generations.* In the searches up to 12 generations ahead, later generations were not lower than the early
  ones, but those searches reached only m − 6, so they say little about the deeper lows.
* *No local rule was found.* `closure.cpp` grows a rule on L neighbouring payoffs from a work list, which covers cases
  much faster than the sampling of the fifth pass. All four runs stopped at the limit of 15 million windows, still
  growing (longrun jobs, notes in `c4/forced/closure_results.txt`):

| L | payoffs lumped from | full passes | sequences | lowest payoff | end |
|---|---|---|---|---|---|
| 10 | m + 3 | 6 | 71 million | m − 12 | 15 million windows, not closed |
| 11 | m + 3 | 7 | 104 million | m − 9 | 15 million windows, not closed |
| 12 | m + 3 | 7 | 146 million | m − 9 | 15 million windows, not closed |
| 11 | m + 5 | 1 | 81 million | m − 9 | 15 million windows, not closed |

  Since genuine lows reach m − 12, a rule that lumps all large payoffs together could only close with a floor at
  m − 12 or lower.

Rebuild: `g++ -O2 -o qsim2 c4/qsim2.cpp; ./qsim2 4194304 0`; `./qsim2 7090 2` prints the step of
every visit; `gcc -O2 -o direct c4/direct.c` is the plain simulator that prints the same hashes.

## C3: `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA`

**Alphabet.** a = `10`, b = `110`. All tapes at the events below are words in a, b with a few single cells.

**Inner rounds.** Between a left structure with u ones and the right end the machine runs rounds on three counters
(u, number of a's v, number of b's w):

* phase α: (u, v, w) → (u+1, v−2, w+1), until the a's run out, when `b^w` is rewritten to about `a^(3w/2)`;
* phase β: (u, v, w) → (u−3, v, w+1).

Together they give a Collatz-like map of two numbers, roughly (x, y) → (3x/4 + 3y/2 + c, x/6 + c') with the
constants depending on residues.

**Fitted rules at descent-turn events** (state B; exact affine rules by residue, each fitted and tested on random
samples with the cell-level oracle `gen/oracle4.c`):

| shape | rule |
|---|---|
| `0 a^x 0 a b^y 1`, x ≡ 0 (mod 6) | `0 a^2 b^(2x/3+y+1) 1` |
| x ≡ 1 | `0 a^(3x/4+3y/2+13/4 or 15/4) 0 a b^(x/6−7/6) 1` |
| x ≡ 2 | `0 a^2 b 0 a b^(2x/3+y−1/3) 1` |
| x ≡ 3 | `0 a^2 b a^(3x/4+3y/2+11/4 or 9/4) 0 a b^(x/6−3/2) 1` |
| x ≡ 4 | `0 a^2 b^(2x/3+y+4/3) 1` |
| x ≡ 5 | `0 a^(3x/4+3y/2+9/4 or 11/4) 0 a b^(x/6−5/6) 1` |
| `0 a^2 b^n 1`, n ≡ 0, 4 (mod 8) | `0 a^2 b a^(9n/8+3 or 7/2) 0 a b^(n/4−1) 1` |
| n ≡ 1, 2, 5, 6 | `0 a^2 b^(n+2) 1` |
| n ≡ 3, 7 | `0 a^(9n/8+29/8 or 33/8) 0 a b^(n/4−3/4) 1` |
| `0 a^2 b a^x 0 a b^y 1` | `0 a^2 b^4 a^(x−2) 0 a b^y 1` |
| main loop `a^x 0 a b^y a^z 0 a b^c 1` | (x+6, y+1, z−2, c) per cycle |

("or" stands for the two values that make the exponent an integer; the full residue is x mod 12, y mod 2.) The
complete tables for 500 shapes are in `c3/rules_bfs500.txt`.

**Phases.** Loop phases start at the shape `0 a^2 b^3 1 b a^z 0 a b^c 1` with (z, c) = (84, 18), (323, 71),
(1236, 274), (3846, 854), (11892, 2642), (36552, 8122), (112116, 24914), (343668, 76370), (1052616, 233914):
growth by 3.07 to 3.85 per phase, z/c about 4.5 (`c3/phases.txt`, from the model; the ninth phase starts at
model event 510,417, with no halt up to there).

**Halting.** The halt (A reading 1) needs C to read four 1s in a row. None of the 500 fitted shapes has a halting
branch.

**Checks.**

* `gen/model.py` (lazy model: fit a rule table for every shape met, cell-level oracle for small tapes, random spot
  checks): 1,300 events, 54 shapes, 1,278 rule steps, 22 oracle steps, 27 spot checks passed. It produced 1,275
  left-edge tapes, and all 1,275 are the first 1,275 state-B left-edge tapes, in order, of a direct run to 3·10^9
  steps.
* Breadth-first closure from the start shape (`gen/run_c3.py 500`): 500 shapes processed, every one fitted, no
  exception, no halting branch, 893 shapes still queued.

**What is missing.** The shape set does not close: the left part of the tape is a stack of segments
`a^x 0 a b^y`, and small constants (`b^3`, `b^4`, `a^2`) create new shapes without bound in the blind closure. A
proof needs the rules restated for "stack of segments + active segment" rather than per shape. The outer map is
Collatz-like, so even with that the machine would stay open; the gain is a fast exact model.

## C6 (partial): `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA`

**Encoding.** At left-end turns (state D) the tape is the background `0101…` with kinks K2 = `11` and K3 = `111`.
Write it as a list `[gap] kink [gap] kink …`, gap = number of isolated 1s between kinks (`c6/k6.py`). In 3·10^8
steps (11,454 left-end turns) no `00` ever appears inside the tape and no run of 1s longer than 3: only K2 (133,363
occurrences over all turns) and K3 (3,488,053). The halt (F reading 0, reached as D on `00`) therefore needs a
`00` that this run never forms. A comb is `K3 ([3] K3)*`.

**Three common regimes of one left-end turn** (counts over the run):

| before | after | count |
|---|---|---|
| `g K3 …` | `g−1 K2 1 K2 …` | 3,639 |
| `g1 K2 1 K2 g2 K2 g3 …` | `g1+3 K3 g2−2 K2 g3+2 …` | 3,517 |
| `g1 K2 1 K3 g2 (K2 3 K3 g)* K2 3 K3 0 K2 1 comb` | g1−2, g2−2, the comb gains one `K3 3` | about 3,900 |

A rightward sweep turns `(01)(01)` into `0111` and turns back at a kink depending on parity; most sweeps do not reach
the right end (312 right-end events against 2,703 left-end events in 3·10^7 steps). The right end is
`K3 [4] K2 [0]` or `K3 [5] K2 [4]`. At step 299,940,489 the tape has 708 kinks and the largest gap is 3,903.

**Not decoded.** When the gaps g1, g2 run out the kinks collide; `c6/k6b.py` finds 146 distinct local changes of
this kind and they are not yet a rule table. Without it there is no model, so this is a description, not a decode.

## C7 (partial): `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE`

Logged with the mirrored machine (`gen/mirror.py`, `gen/turns.c`), so "left" below is this machine's right end,
where nearly all activity is. Events are the turns after which the head goes further in than at the turn before.

**Shapes.** With P = `101`, Q = `011001`, S = `101011`, U = `010110`:

* B-shape: `| 0 P^p Q^q T` (nothing on the outer side), T a tail made of `(011)^5 U^r (110)^4 (101100)^s …`;
* E-shape: `S^n 1010 | 10 P^p Q^q T`.

**Inner laws** (3·10^8 steps, 13,103 turns):

| law | count |
|---|---|
| B-shape: (p, q) → (p+5, q−2) and (p+3, q−1) alternately, so 8 P for every 3 Q | 8,442 |
| E-shape: (n, p, q) → (n−1, p+4, q−1) or (n−1, p+6, q−2) | 3,733 |
| other turns (ends of a Q-block, the tail T, changes of shape) | 928 |

**Cycle.** In the B-shape the Q-block is eaten into the P-block (q Q become about 8q/3 P). When Q runs out the head
works through the tail T and builds the stack `S^n` on the outer side; the E-shape then takes the stack down one S per
turn while rebuilding P and Q from the tail side. When the stack is gone one long sweep rewrites `S^n` into `U^n` and
then `Q^n` (for example `S^322 101 | U^43 …` → `| U^323 …` → `| 0 P^5 Q^320 …`), and the B-shape starts again with a
larger q. This is the growth by about 4/3 per phase noted in the machine's README. The halt is C reading 0, after
B reads 0 and moves left.

**Since decoded (25 December).** The phase changes and the tail follow one rule on a list of numbers, see
[`phase/README.md`](../../1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE/phase/README.md): nested counters, two modes chosen by the first number mod 3, and a carry that runs down the list.

## Tools (`gen/`)

| file | use |
|---|---|
| `oracle4.c` | descent-turn oracle: stdin lines `MACHINE STATE G MAXSTEPS LEFT RIGHT`, prints the tape at the next turn |
| `oracle3.c` | the same for resting events at the edge |
| `turns.c` | log of major turns of a direct run |
| `fitlib.py`, `closure.py` | fit an exact affine rule per residue class for a shape (moduli up to 24), breadth-first closure over shapes |
| `model.py` | lazy model: fitted rules with oracle fallback and random spot checks |
| `c3model.py`, `run_c3.py` | the C3 model and closure run |
| `mirror.py`, `pc.py` | mirror a machine; compress a tape into periodic blocks for reading |

Build the oracles next to the scripts: `gcc -O2 -o gen/oracle4 gen/oracle4.c; gcc -O2 -o gen/oracle3 gen/oracle3.c;
gcc -O2 -o gen/turns gen/turns.c`.

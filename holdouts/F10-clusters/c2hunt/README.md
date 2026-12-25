# Hunting the one-number map of `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` (23 December 2026)

The decode in [`../README.md`](../README.md) (C2, parts 1 and 2) reduced the machine to a map f on single tapes:
from `0 0 (1 0)^(n-1) 1` with C on the left 0, the run reaches the next single tape with f(n) ones, and the run from
blank tape is the orbit 2 → 5 → 11 → 20 → 23 → … . The machine halts from blank tape exactly if some f-call on that
orbit halts before it returns. Everything here is trusted computation (C++ and Python), nothing is proved.

## Results

* **No start halts below 4·10^8.** f(n) was computed for every n from 1 to 400,000,000 (all residues, not only the
  orbit): every call returns to a single tape, with f(n) − n a positive multiple of 3. So the run from blank tape does
  not halt before its single tape passes n = 4·10^8, which is about 10^25 steps (the cost grows like n³: 1.3·10^21
  steps at n = 2·10^7).
* **A fast exact f.** `c2hunt.cpp` runs the repo's accelerator `tools/c/rleaccel.cpp` (block size 2 with the back
  symbol, every jump proved by a symbolic replay) from a single tape to the next: about 66,000 calls a second near
  n = 10^8. Direct simulation needs about n² steps per call. Checks: equal to `c/single.c` for every n ≤ 900 (value
  and step count, which is 9 higher here because the call is cut 9 steps later), equal to the Python accelerator
  (`lists.py`, a different sampling of the run) for n ≤ 5,082, and equal digests with the plain block-2 machine on
  n = 100,000 … 100,999.
* **What a halt looks like.** Write the tape at C-at-left-edge times as blocks of `10` separated by markers
  (`|` = `11`, `x` = `1000`, `y` = `100`). `halting_lists.py` runs every list of up to three blocks of length 0 to 6:
  the lists that halt before the next left-edge time are those where a sweep meets **an empty block between two
  markers** (`| |`, or `y |`, or a `|` at the very front), for example `[20 | 0 | 10]`. An empty block at the right end
  is harmless and does occur (`[62 | 1]` → `[62 x |]`). None of these patterns occurs in the 4,564 transitions logged from n ≤ 1,201.
* **f reads n in binary.** With j(n) = (f(n) − n)/3: j = 1 for even n, j = 2 for n ≡ 1 (mod 4), and in general j is
  constant on most residue classes mod 2^m, for all three residues mod 3 alike. The share of classes mod 2^m on which
  j still varies (n ≤ 3·10^6) is 25% at m = 3, 9.4% at m = 5, 2.7% at m = 10, 0.71% at m = 15, 0.34% at m = 18,
  a factor of about 0.77 per digit. The counts in the scan are exact dyadic fractions: of every 10^8 consecutive n,
  exactly 5·10^7 have j = 1, 2.5·10^7 have j = 2, 1.25·10^7 have j = 3, 3,125,000 have j = 4 and as many j = 5. The
  largest j below 4·10^8 is 55 (n = 332,562,223). On the orbit the mean j is 3.0 (2,205,115 calls to n = 2·10^7).
* **The deep cases do not halt either, as far as sampled.** A number is "deep" when the call has to read all of
  its binary digits. `c2deep.cpp` walks down the tree of undecided classes, choosing a random undecided digit at each
  level, and checks every value it evaluates: 3,000 walks to 60 digits (650,735 calls, j around 45 at the bottom)
  and 1,300 walks to 90 digits (424,072 calls, j around 66). No halt. An undecided child existed at nearly every
  level (2,994 of 3,000 walks reached 60 digits).

## What this says about halting

No single tape below 1.02·10^9 halts, and no sampled deep one up to 2^96. The next two sections say how a halt
would have to happen and why that makes a longer run pointless and a simple invariant impossible.

## The sweeps as phases (23 December, later)

`sweeps.py` and `phases.py` print the tape at the head's long turns as blocks and markers with the head's place.
Every call is a chain of two kinds of phase (observed on all traces looked at; stated here as a description, not
yet as a checked rule table):

* **Pinch.** `K | m x R`: the head bounces between a `|` and the `x` to its right. Each bounce moves `|` one unit
  right and `x` one unit left: K + 1, m − 2, R + 1. If m is even the block is used up and the markers swap:
  `(K + m/2) x | (R + m/2)`. If m is odd they fuse into a `y`: `(K + (m−1)/2) y (R + (m+3)/2)`.
* **Walk.** `W a x R`: the head bounces between a wall W on the left (the blank tape, or a `y`) and the `x`, which
  moves one unit left per bounce (a − 1, R + 1) until it reaches the wall. At the blank end this leaves a `|` at
  the front, `| (a + R + 3) | …`. At a `y` the blocks on both sides of the `y` merge into one.
* **Between phases** the head runs to the right end and turns the last block c into `(c − 1) x`, and the `x` then
  works against the nearest marker on its left: a pinch if that is `|`, a walk if it is `y` or the blank end. After a
  merge at a `y`, a `|` on the left of the merged block turns into the next `x`.

So the only tests are parities of block lengths, and the only arithmetic is halving and adding. That is why
(f(n) − n)/3 is a function of the binary digits of n.

## The route to a halt

The first block is what dies. After a pinch at the front ends odd, the list is `J y …` with J about half the old
first block. If the rest of the list then merges at a second `y` further right, the front becomes `| J x | …` and J
is pinched again: J → (J − 1)/2. If instead the `x` walks back to the first `y`, the first block is merged with its
neighbour and is large again. A call halts when the first block is halved down to 1 or 0 before such a merge
(the last steps are `1 y …` → `x | …` → `| | …` → halt).

* **Lists of the same shape as real ones do halt.** `python3 trajectory.py 3 "6 x | 38 | 31 x"` halts after seven
  list steps, `"2 x | 8"` after five (`lists.py` semantics, state 3 = three blank cells before the first 1). Of 1,500 random lists with two to five blocks of length 5 to 40, one halts; of
  3,000 with lengths 1 to 12, 29 do. So no invariant on the shape of the list (which markers, which blocks are
  non-empty) can prove the machine, and the idea at the end of the first version of this note was too simple: the
  proof has to use the values.
* **Real calls do come close.** For n = 73,743 = 2^16 + 2^13 + 15 the list reaches `28766 x | 13982 | 13182 | 11230 |
  6619`, and the first block then goes 28766 → 14382 → 7190 → 3594 → 1796 → 897 → 452 → 226 → 113 → 57 → 29 before
  the last merge (28766 + 2 = 2^5 · 899, and the five even steps are a → a/2 − 1). The call returns f = 73,818.
  `c2first.cpp` records the smallest first block of each call. Writing depth = log2(n / (a_min + 2)): for n from
  1,000 to 3·10^7 the depth is below 5 for all but 549 starts, 6 or more for 105, 7 or more for 7, and 11.2 and 11.5
  for two (n = 73,743 and n = 26,819,167). A halt needs a depth of about log2 n.
* **Depth does not grow with n inside a residue class.** The start n ≡ 834,559 = 0b11001011101111111111 (mod 2^20) has depth
  6.63 for each of the ten values of the higher digits below 3·10^7: the smallest first block is n/99. So only starts whose whole binary expansion is
  read can go deep, and among 400 random such starts with 50 digits the largest depth is 7.7 (typical 4).

**Heuristic.** A halt needs two things at once: the first block plus 2 must be a power of two when a chain
starts, and the rest of the list must merge at a second `y` at every one of the about log2 n stages. If each stage
succeeds with probability p < 1, the expected number of halting starts is a convergent sum dominated by small n,
and small n are all checked. On this picture no start halts, the machine never halts, and nothing short of an
arithmetic argument about those parities will prove it. That is the same kind of obstacle as for the F10 doubled
pair (`../../F10-doubling`), where a halt needs a wall chain to start at a power of two.

## The halving chain in the three-block form

The near miss runs through lists `a x | c x | d x` (form T) and `a x | c x | d` (form U), in the notation of
`lists.py` with three blank cells in front. For a even and c even the next list of that kind is, exactly:

| form | d | next |
|---|---|---|
| T | even | T: `(a/2 − 1) x | ((a + c)/2) x | (d + c/2 + 4) x` |
| T | ≡ 1 (mod 4) | U: `(a/2 − 1) x | (a/2 + c + 3(d − 1)/4 + 6) x | (d − 1)/4` |
| T | ≡ 3 (mod 4) | the single tape with a + c + d + 12 ones: the call is over |
| U | even | T: `(a/2 − 1) x | ((a + c)/2) x | (d + c/2 + 3) x` |
| U | ≡ 3 (mod 4) | U: `(a/2 − 1) x | (a/2 + c + 3(d − 3)/4 + 7) x | (d − 3)/4` |
| U | ≡ 1 (mod 4) | the single tape with a + c + d + 11 ones: the call is over |

For c odd the first block is merged and grows (for example `76 x | 53 x | 36 x` → `106 x 66`). Both forms are
checked by `chain_check.py` (and `chain_check.py U`) against the exact stepper on 3,584 lists each (a = 8, 14, …,
44, c even from 8 to 38, d from 8 to 39), with no mismatch. This is a check on a grid, not a proof for all lengths.

So each stage of a chain needs a even, c even, and d outside one class mod 4. With A = a + 2 the first block obeys
A → A/2, which is why a chain that never fails ends at a = 2 exactly when a + 2 is a power of two.

One small consequence: two T stages with d even cannot follow each other. After the first, a' = a/2 − 1 even
needs a ≡ 2 (mod 4), then c' = (a + c)/2 even needs c ≡ 2 (mod 4), and d' = d + c/2 + 4 even needs c ≡ 0
(mod 4). So d turns odd at least every second stage, and the chain then either ends or divides d by 4. This does
not bound the chain: c grows by what d loses, and other forms (two blocks, four and more blocks) take over, as in
the n = 73,743 call.

**What a proof would need.** (1) The phase rules above as an exact table, including the small cases (blocks of
length 0 to 3 and every neighbour), checked against `lists.py`. (2) The same closed forms for the other recurrent
shapes (two blocks, four and more), so that "the first block is halved k times in a row" becomes a set of
congruences on the list. (3) A reason those congruences cannot hold about log2 n times for a list that comes from
a single tape. Step (3) is the hard part and may be out of reach.

## The whole call as arithmetic on the list (`model.py`)

`model.py` is the machine between two single tapes with every bounce done in closed form. The tape is a list of
blocks (k units `10`) and markers (`|`, `y`, `x`), and a state is that list with the head in one of three places:

* `EV2 list`: the head in state C two cells left of the first 1, about to sweep right;
* `P(L, K, m, R)`: the tape `L K | m x R`, the head in state D at the `|` (a pinch);
* `W(L, K, a, R)`: the tape `L K y a x R`, the head in state E in the `y` (a walk).

The rules, with `R + n` meaning n more units on the block that starts R (a new block if R starts with a marker):

| from | to |
|---|---|
| `P`, m even | m/2 bounces give `L (K + m/2) | x (R + m/2)`; the head then runs **left** through the block K + m/2 + 1, with `| (R + m/2)` behind it |
| `P`, m odd | (m − 1)/2 bounces, then the markers fuse: `L (K + (m−1)/2) y (R + (m+3)/2)`, and the head sweeps **right** over the rest |
| `W` | a bounces, then the `y` and the `x` cancel: the blocks K and R + a merge into one of K + (first block of R) + a + 3 units, and the head runs **left** out of it |
| sweep right | passes blocks and `|`. At the right end the last block c becomes `(c − 1) x`. At a `y` after a block J: the `y` becomes `|` and J becomes `(J − 1) x`. At an `x` after a block J: J becomes `(J − 1) x` with one unit moved to its right. In all three the head then runs left through that block. A lone 1 at the right end starts a walk of length 0. |
| run left through a block of b + 1 units, meeting `|` | a pinch `P` with m = b (K is the block before the `|`) |
| run left through a block of b + 1 units, meeting `y` | a walk `W` with a = b |
| run left through a block of b + 1 units, meeting the blank end | a walk against the blank end: the block goes over to its right neighbour, `EV2 (b + 2 + next block) …` |
| leaving a merged block B to the left | blank end: `EV2 B …`. A `|`: the head passes it and runs on through the block before it. A `y`: the `y` turns into `| |`, the head sweeps right from there and comes back as a pinch with K = 0, which turns `Q | | m x` into `Q y (m − 1) x` and leaves through Q. |
| `EV2 a …` | sweep right over `| (a + 1) …` |

So every test is "block or which marker" or the parity of one block, and every number is a sum or a half. The
machine halts in exactly two places of this model: a sweep to the right that **runs into `| |`**, and a pinch
`| | m x` at the blank end. Both need a block between two markers to be used up first, which is the route of the
section above.

**Checks.** (1) `model_micro.py` takes random small states of each kind (lists of up to five blocks with `|` and
`y`, lengths up to 9), runs the machine itself from the exact configuration of the state and tests that it reaches
the exact configuration the rule gives: 7,938 of 8,000 states have a rule and all 7,938 are reached, none
differs (and the same with lengths up to 54, `model_micro.py 9 3000 6`: 2,999 of 3,000, none differs). (2) `c2hunt table 5 3000000 | python3 model_check.py`: f(n) of the model equals the accelerator's value
for **every n from 5 to 3,000,000** (2,999,996 starts, no mismatch, no state without a rule). (3) `model_check.py
lists 1500`: for 1,500 random lists the model and the exact stepper agree, 1,427 on the next single tape and 73
on a halt. These are checks on many cases; the rules are not proved for all lengths, and a few degenerate
situations (an empty block under a sweep, `| |` under a pinch away from the blank end) have no rule: the model
raises `Unknown` there, and no single tape in the range reaches one.

## Whole residue classes at once (`classes.py`, `c2classes.cpp`)

Because the model only tests parities and compares block lengths with small constants, it can be run on a whole
class n = r + 2^d t (every t ≥ 1) with each block length kept as c0 + c1·t. While c1 is even the parity of the
block is the same for all t and the run goes on. When a class reaches a single tape, **f(n) = n + 3j holds for all
its members** as a derivation from the rules of the model; when a rule needs the parity of a block with c1 odd (or
a comparison that depends on t), the class is split into its two halves modulo 2^(d+1). The first classes:

    n ≡ 0 (mod 2):                  f(n) = n + 3        (one pinch, one walk)
    n ≡ 1 (mod 4):                  f(n) = n + 6
    n ≡ 11 (mod 16), 7, 23 (mod 32): f(n) = n + 9
    n ≡ 3 (mod 32):                 f(n) = n + 12

This explains the dyadic counts of the Results section (1/2, 1/4, 1/8, 1/32, 1/32 for j = 1 to 5 are sums of
decided classes), and it gives the undecided share exactly: 25% modulo 2^3, 9.375% modulo 2^5, 2.73% modulo 2^10,
0.714% modulo 2^15, 0.184% modulo 2^20 (1,930 classes). The number of undecided classes grows by a factor of about
1.52 per binary digit, so the starts whose call is not settled by their low digits form a set of dimension about
log2(1.52) = 0.6, and no depth settles all of them: the classes show no repeating pattern (the stuck states have
unrelated odd slopes), which is the Collatz-like core of this machine.

**Every single tape below 2^K.** A number n with 2^d ≤ n < 2^(d+1) is covered by the class of its low d digits if
that class is decided at some depth ≤ d. So the search goes down the tree of undecided classes, and for each class
r modulo 2^d that must be split it also runs the one number n = r + 2^d that no deeper class covers. With that,
every n from 2 up to 2^K is settled by about 3·1.52^K class runs instead of 2^K calls. `c2classes K D0 PART NPARTS`
does this (the halves of a class continue from the state where the class got stuck):

| K | classes run | numbers run | largest j | halts | time |
|---|---|---|---|---|---|
| 21 | 7,574 | 5,716 | 38 | 0 | 0.1 s |
| 30 | 336,956 | 254,905 | 55 | 0 | 1 s |
| 36 | 4,148,536 | 3,167,412 | 63 (n = 61,605,503,103) | 0 | 11 s |
| 56 | 18,808,183,936 | 14,357,988,738 | 103 (n = 37,784,707,407,297,363) | 0 | 15 core-hours |

So **every single tape with fewer than 2^56 = 72,057,594,037,927,936 ones returns** (relative to the rules of the
model), which also carries the run from the blank tape past n = 7.2·10^16 without following it. The K = 56 row
is the sum of four checkpointed jobs (`…-c2-classes56-0` to `-3`, `./c2classes 56 24 PART 4`, 23 December), each
finished with `stops=0`; their digests are `f28976b052382836`, `9d8fad0b646e170b`, `2086d30c475894b8` and
`6f516bd29b9261af`. Checks: the Python and
C++ versions agree on the number of undecided classes at every depth to 20; the C++ search gives the same digest
with and without the "continue from the stuck state" shortcut (K = 21 `eed001b88961045e`, K = 36
`53e1033fa8abfc82`); the four parts of a split run add up to the unsplit run.

`c2model.cpp` is the model for single numbers in C++ with the commands, checkpoint and digest of `c2hunt.cpp`. Its
table equals the accelerator's for every n from 2 to 3,000,000, and `c2model orbit 20000000` ends with the same
`calls=2205115 dig=12999c317109a1ee` as the exact run, at about ten times the speed.

## Checks at full size, and how close calls come to a halt (24 December)

**The model against the exact accelerator at block lengths up to 2^60.** `c2lists.cpp` starts the exact
accelerator on any block list, so the model can be tested far beyond what a step-by-step run reaches.
`model_big.py` runs random lists (one to six blocks, `|` and `y` between them, lengths up to 2^30, 2^50 and 2^60)
to the next single tape with both: of 60,000 lists, 58,990 agree on the single tape, 1,005 agree on a halt, none
differs (5 start in a degenerate situation where the model has no rule). And for 300,005 single tapes with up to
2^60 ones (200,000 random sizes from 20 to 60 bits, 100,000 in the two deepest known classes n ≡ 73,743 mod 2^17
and n ≡ 834,559 mod 2^20, and the record numbers of the class search) `c2model` and the accelerator give the same
f(n). The rules are still not proved for all lengths, but they are now tested at the sizes the class search uses.

**Closeness to a halt is scale-free.** `c2near` records, per call, the smallest A = (first block + 2) at a state
`a x | …` at the blank end; a halt needs A to be halved down to about 2. For 2,000,000 random n of each size from
16 to 60 bits (b bits) the share of calls with smallest A below 2^(b−2) is 2.7%, below 2^(b−4) it is 3.2·10^-5,
below 2^(b−6) about 5·10^-7 (one call in 2,000,000), the same at every size. So for a typical n each further halving costs a factor of about 5.4, and a halt
at b bits would need about b of them: by this count the expected number of halting single tapes above 2^56 is far
below 10^-20. The exact maximum over **all** n below 2^38 (`NEAR=1 ./c2classes 38 20 0 1`, 4 minutes; only the numbers the
class search runs directly can come close, the decided classes return) grows much more slowly than the size:

| bits of n | 17 | 20 | 25 | 30 | 33 | 36 | 38 |
|---|---|---|---|---|---|---|---|
| most halvings, log2(n / smallest A) | 9.35 (n = 73,743) | 4.63 | 10.45 (n = 26,819,167) | 11.36 | 12.09 (n = 6,151,594,451) | 11.10 | 11.43 |

A halt at b bits needs about b halvings; the record is 12 at 33 bits and the early outlier n = 73,743 stays the
closest relative to its size (one halving per 1.8 digits; above 2^25 every number needs more than 2.6 digits per
halving). Nothing here excludes a class that halves faster than one digit per halving at some larger size; that
is the gap a proof would have to close. One structural fact helps: at the start of a chain A is
α·n + β on the class, and it must be halved to nothing, so on each class, for each length s and each small end value u, at
most one number n = (2^s·u − β)/α can complete the chain. Halting numbers, if any, are that rigid.

## Long runs

Four checkpointed jobs (`notes/long-runs.md`) ran for two chunks on 23 December and were then paused, with no halt:

* `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA----c2-orbit` followed the orbit from n = 2 to **n = 3,678,880,307**
  (405,600,000 returns, mean j = 3.02, largest j = 53 at n = 446,698,511). By the n³ scaling that is about 8·10^27
  steps of the machine. `PROGRESS`: `calls=405600000 stops=0 maxj=53 dig=1e2f15e48f762a0d`.
* `…-c2-scan-0`, `-1`, `-2` computed f for every n in [400,000,001, 1,022,860,000], [2,400,000,001, 3,023,120,000]
  and [4,400,000,001, 5,017,640,000]: 1.86·10^9 more starts, none halts, largest j = 53. With the first scan, **every
  n up to 1,022,860,000** returns to a single tape. The dyadic counts hold exactly on aligned ranges (of the
  623,120,000 starts of the second range: 311,560,000 with j = 1, 155,780,000 with j = 2, 77,890,000 with j = 3,
  19,472,500 each with j = 4 and j = 5).

The jobs are resumable (`longrun.py retry`, then `run`; a checkpoint is a few kilobytes): the orbit toward 10^11
and the scans to 6.4·10^9. Each `PROGRESS` line carries an FNV digest of the f values for independent reruns.

Later on 23 December the exact orbit job went on to **n = 6,000,853,547** (661,600,000 returns, no halt,
`dig=f26f43c1804d3a85`), and the first two scans to n = 1,423,440,000 and 3,417,640,000. They now serve as the
reference for the model: `c2model orbit 3678880307` ends with `calls=405600000 dig=1e2f15e48f762a0d`, the digest
of the exact job at the same point, so the model and the accelerator agree on all 405,600,000 returns of the run
from the blank tape up to there. The exact orbit job was then paused at **n = 6,603,844,643** (728,080,000 returns, no halt,
`dig=e55a2d5978372654`), and `c2model orbit 6603844643` ends with the same count and digest. On the third scan range
`c2model scan 4400000001 5017640001` gives the exact job's `calls=617640000 dig=513fa0f5a347513d`. The exact jobs
stay paused; the class search above replaces them.

## The list rules are theorems (24 December)

Until now the list model (`model.py`) was a description fitted to traces and then tested against the machine.
Its rules are now proved for every block length, as single events (one bounce, one turn) that the model strings together.

`prover.py` runs the machine on a tape whose blocks have symbolic lengths (`(01)^K` with K any number above a
stated bound). It steps the machine exactly and does only two things to a block: it crosses it in one go when
one copy is crossed in the same state (induction on the length), with or without a few cells of pattern that
travel with the head, and otherwise it takes one copy off when the bounds say there is one. A tape end is blank
or a WALL, cells the run is not allowed to touch, so a statement proved next to a wall holds whatever is behind it.

`rules.py` lists 49 rules of the form "this state reaches that state" (two of them "this state halts") and
`python3 rules.py prove` proves all 49 (under a second). Besides the three states of `model.py` (EV2, pinch P, walk W) there
are three in-between ones: the sweep S, the state M right after a walk has merged two blocks, and the walk B
against the blank end. The rules are single events:

| group | rules |
|---|---|
| sweep | start; pass a `\|` in front of a block; run into `\| \|` (halt); lone 1 at the right end; turn at the right end, at a `y` or at an `x`, back to a `\|` (pinch) or a `y` (walk) |
| pinch | one bounce `K \| (m+2) x r` to `(K+1) \| m x (r+1)`; the end with m = 1 (a `y` and a sweep) and with m = 0 (the head leaves left to a `\|`, a `y` or the blank end); `Q \| \| m x` fuses the two `\|`; `\| \| m x` at the blank end halts |
| walk | one bounce `K y (a+1) x r` to `K y a x (r+1)`; the merge into one block of K + r + 3 units |
| after a merge | at the blank end, under `\|`, under `\| \|`, under `Q \|` (three left contexts), under `Q \| \|`, under `y` |
| blank end | one bounce of `m x r`, and the end with m = 0 |

Each closed form of `model.py` is one of these bounces repeated (m/2 pinch bounces, a walk bounces, the walk
against the blank end), so it follows by induction on the count.

Three checks tie this together, all passing:

* `python3 rules.py test 300`: every rule on the plain machine (no prover) with random numbers and random tokens
  behind each wall, 14,700 runs.
* `python3 rules.py check 4000` (4 minutes): applying the rules one at a time gives the same f(n) as `model.py`
  for n = 5 to 3,999, and from 40,000 random states the rules reach the state `model.py` gives in all 35,551
  cases where `model.py` has a rule (0 different, 0 without a rule here).
* The class search above stops whenever the model has no rule; it had 0 stops below 2^56.

The closed forms no longer need `model.py` at all. `rules.jump` repeats a rule that applies again and again in
one go: if the rule takes s to t and t to t + d (same tokens, numbers shifted by d), it takes t + j d to
t + (j+1) d as long as its left side matches, because a rule is linear in its variables, so by induction it takes
s to t + J d; J is found by bisection and the last application is done for real. `rules.f(n)` therefore computes
f(n) from the 49 proved rules and this one induction, at any size. `python3 rules.py big 40000 400 200` (5 minutes)
compares it with `model.py`: no difference for n = 5 to 40,000 and for 18,400 random n between 2^19 and 2^200.

**The class search from the rule table.** `c2rules.cpp` is the class search of `c2classes.cpp` with no model in
it: `python3 rules.py emit` writes the 49 rules as data (`rules.inc`), and a step looks up the first rule whose
left side matches and builds its right side, with block lengths c0 + c1 t for a class. A bounce is repeated by
the induction above (the count J is the largest for which every number of the left side stays above its bound;
the last application is done for real and compared). `c2rules f 5 3000000` prints the same f(n) as `c2model` for
every n (same md5), and `c2rules 36 20 0 1` finds no halt and no missing rule below 2^36. It splits a few more
classes than `c2classes` (7,596 class runs against 7,574 below 2^21), so its digests are its own.

**The 2^56 bound from the rule table.** `c2rules 56 24 PART 4` ran over all four parts (jobs `...-c2-rules56-0` to
`-3`, 24 and 25 December): 18,808,184,006 class runs and 14,357,988,773 numbers run directly, no halt and no missing
rule. So every single tape with 2 <= n < 2^56 ones returns, and this now rests on the 49 proved rules and on the
programs that apply them, not on the list model.

| part | class runs | numbers run directly | digest |
|---|---|---|---|
| 0 | 4,696,328,490 | 3,584,825,309 | 33f27f67fab590d7 |
| 1 | 4,723,656,072 | 3,606,037,229 | 91c4e19a093388ae |
| 2 | 4,679,860,997 | 3,572,319,672 | 2c32b9f2e848ca7d |
| 3 | 4,708,338,447 | 3,594,806,563 | 6f516bd29b9261af |

`c2classes` made 70 class runs fewer in all; part 3 agrees with it to the digest, and both leave the same
4,953,896,771 classes split at the last depth. The first fifth of the run used a slower build of the same search
(rule table looked up at run time, 128-bit numbers); the two builds gave the same counts and digests below 2^36 and
on one work unit of the 2^56 run, where a build that traps on overflow agreed as well.

**Almost every number returns.** A decided class n = r mod 2^d is decided for all its members, not only those
below 2^56. So the numbers that are not known to return lie in the classes still split at the last depth, and
their share of all numbers is 4,953,896,771 / 2^55 = 1.4·10^-7 (the same count from both searches). The count of split classes grows by a factor 1.53 per bit against 2
for all classes, so the share keeps falling by about a quarter per bit as far as it was followed, but nothing proves
that it goes to 0, and the orbit from the blank tape is one single sequence: a density statement says nothing
about it.

What is proved: each of the 49 rules, for all block lengths, and with them every value `rules.f(n)` returns and
every class `c2rules` decides (given that `prover.py`, the 60 lines of matching in `rules.py` and their C++ copy in
`c2rules.cpp` are right; the plain-machine test guards the first, the f(n) comparison the others). What is tested, not
proved: that `model.py`, `c2model` and `c2classes` compute the same thing; they agree with the rules wherever compared.
What stays open is unchanged: nobody knows that the rules never lead to one of the two halting rules from the blank tape.

## Files and checks

    g++ -O2 -w -o c2hunt holdouts/F10-clusters/c2hunt/c2hunt.cpp
    ./c2hunt table 1 900              # n f(n) steps; compare with c/single.c
    ./c2hunt scan 100000 101000       # FINAL ... dig=38d11a462b283426
    ./c2hunt orbit 20000000           # FINAL orbit n=20000009 calls=2205115 ... dig=12999c317109a1ee (40 s)
    g++ -O2 -w -o c2deep holdouts/F10-clusters/c2hunt/c2deep.cpp && ./c2deep 7 3000 60
    python3 holdouts/F10-clusters/c2hunt/lists.py 47         # the block lists of one call
    python3 holdouts/F10-clusters/c2hunt/halting_lists.py    # which small lists halt (about 2 minutes)
    ./c2hunt table 5 200000 | python3 holdouts/F10-clusters/c2hunt/model_check.py   # agree 199996 mismatch 0 no rule 0
    python3 holdouts/F10-clusters/c2hunt/model_micro.py 4 8000   # every rule against the machine (2 minutes)
    python3 holdouts/F10-clusters/c2hunt/model.py 73743 400      # the states of the near-miss call
    python3 holdouts/F10-clusters/c2hunt/classes.py 14 list      # the decided classes modulo 2^14 (20 s)
    g++ -O2 -w -o c2model holdouts/F10-clusters/c2hunt/c2model.cpp && ./c2model orbit 20000000   # same FINAL line as c2hunt, 2 s
    (cd holdouts/F10-clusters/c2hunt && g++ -O2 -w -o c2lists c2lists.cpp && python3 model_big.py 20000 60 8)   # 4 s
    g++ -O2 -w -o c2near holdouts/F10-clusters/c2hunt/c2near.cpp && ./c2near 1 2000000   # 30 s
    g++ -O2 -w -o c2classes holdouts/F10-clusters/c2hunt/c2classes.cpp && ./c2classes 36 20 0 1  # dig=53e1033fa8abfc82 (11 s)
    (cd holdouts/F10-clusters/c2hunt && python3 rules.py emit > rules.inc && g++ -std=c++17 -O3 -march=native -w -o c2rules c2rules.cpp && ./c2rules 36 20 0 1)   # 25 s, stops=0
    (cd holdouts/F10-clusters/c2hunt && python3 rules.py prove && python3 rules.py test 300 && python3 rules.py big 2000 20 200)   # 49 of 49 rules proved

`orbit` and `scan` write `state.txt` and `PROGRESS` in the current directory (or `$LR_CKPT`) and resume from them;
`verify.py` checks a checkpoint. `c2first N0 N1` prints the smallest first block per call (`c2first -1 0 1 < list`
reads starts from a file), `phases.py Z "LIST" STEPS` the phases from any list. `scan400M.txt` holds the summaries of the four scan parts below 4·10^8 (j histograms
and digests).

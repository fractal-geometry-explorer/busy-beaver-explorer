# F10 block-splitting machines: clusters of the undecoded ones (item 22, brainstorm of 21 December)

Thread "Cluster and decode F10 block-splitting machines", started 21 December 2026. The C programs are in `c/`
(`gcc -O2`); the snapshot and sweep data they wrote (about 20 MB) stay in the shared work folder and are not
committed: rerun `c/snap <machine> 3e10 80 out.txt` and `c/rounds <machine> 3e9 24 out.txt` to remake them.

## Which machines

F10 has 39 machines in `holdouts/families.json` (residual list, 9 December). 14 of them have halting-odds route
`decode` in their `status.json` on main at #952; those are the ones clustered here (`machines.txt`). The brainstorm
said 16; the three F10 machines with no route at all (`1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE`,
`1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB`, `1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD`) each have their own folder
with a pass map proved in Lean, so they are not "undecoded" and are left out.

## How the statistics were taken

* `c/snap.c`: direct simulation to 3·10^10 steps, 80 tape snapshots at log-spaced times, each taken when the head next
  stands at an edge of the visited region .
* `c/rounds.c`: direct simulation to 3·10^9 steps, the whole tape printed at every full sweep (head reaches one edge
  after the other), compressed greedily into periodic domains `word^count` (period up to 24, at least 8 copies)
  .
* Per machine: growth exponent of the tape width against steps (last half of the snapshots), the best background
  period and its coverage, the number of domains, the share of the largest domain, the ratio of the second largest
  to the largest (r12), and how often the largest domain drops by more than 25% between snapshots (split rate).
  A plain hierarchical clustering on these numbers does not separate the machines cleanly (the numbers are noisy at
  80 snapshots), so the clusters below combine those numbers with the domain words read off the round files.
  Every cluster with two or more machines is confirmed by identical domain words (and, for C4 and C5, by the
  machines sharing a table set).

| machine | width ~ t^x | period | domains | largest share | r12 | split rate |
|---|---|---|---|---|---|---|
| `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA` | 0.330 | 1 | 2 | 0.75 | 0.29 | 0.21 |
| `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE` | 0.336 | 1 | 2 | 0.73 | 0.33 | 0.08 |
| `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB` | 0.335 | 1 | 2 | 0.71 | 0.34 | 0.10 |
| `1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB` | 0.331 | 1 | 2 | 0.72 | 0.33 | 0.21 |
| `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` | 0.334 | 2 | 2 | 0.50 | 0.91 | 0.15 |
| `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA` | 0.350 | 6 | 4 | 0.63 | 0.25 | 0.00 |
| `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC` | 0.390 | 2 | 35 | 0.05 | 0.98 | 0.00 |
| `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA` | 0.486 | 2 | 2 | 0.61 | 0.26 | 0.13 |
| `1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE` | 0.411 | 4 | 3 | 0.69 | 0.33 | 0.23 |
| `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA` | 0.496 | 10 | 6 | 0.44 | 0.55 | 0.13 |
| `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA` | 0.505 | 20 | 4 | 0.44 | 0.72 | 0.21 |
| `1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD` | 0.489 | 3 | 11 | 0.57 | 0.34 | 0.10 |
| `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB` | 0.488 | 7 | 2 | 0.58 | 0.71 | 0.03 |
| `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE` | 0.480 | 6 | 4 | 0.64 | 0.40 | 0.23 |

(Trusted computation, C + Python; not in Lean.)

## The clusters

**C1. Hole gliders on solid 1s (cubic, 4 machines).** Tape is 2 to 3 blocks of 1s split by single 0s; width grows
as t^(1/3); the second block is about a third of the first (r12 ≈ 0.33). The triple
`1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA`, `..._1RA0RE`, `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB` (rounds already
decoded and proved per round by an earlier thread) and `1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB` (already reduced in
Lean to a rewriting system on block lists). At full sweeps the last one shows a single `(1001)^n` ↔ `(11101)^n`, so its
round is different from the triple's even though the block statistics match. **Representative: none needed for a
decode;** what is missing for all four is the long-run map on block lists, not the round.

**C2. Halving marker in a 10 sea (cubic, 1 machine).** `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`. The tape
alternates between `(001)^n` and `(10)^n` phases; one or two markers cut the sea into near-halves
(`001^2558` → `110^2557 111` → `01^1279 001^1280`), so r12 ≈ 0.91. Representative: itself.

**C3. Two-word counter loop (cubic-ish, t^0.35, 1 machine).** `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA`. Words
`10` and `110`, 4 counters, a simple loop then a ×3.9 transition. Representative: itself.

**C4. FIFO queue of near-equal blocks (t^0.39, 1 machine).** `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC`. 35 to 76
domains of `110` (written `001` after the other sweep) with lengths slowly decreasing along the queue (143, 140, 136,
... 86). Representative: itself.

**C5. Bouncer with a 3/2 rewriting word and an era counter (quadratic, 2 machines, table set T81).**
`1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA` and `1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE`. Both end in the same
counter `111010101^k 10` ↔ `010101010^k 01010100` with k going up by 1 per era, and to its left a word of blocks
`1110^a 1^b 01^c` (written `11000^a 10^b 0100^c` after the other sweep). In the early eras of the second machine
the solid block grows by 3/2 per era (66, 103, 151, 223, 331, 493). **Representative: `1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE`**
(its x → 3a sweep is already in Lean); a decode transfers to its partner.

**C6. Swept domains with a period-10 comb (quadratic, 2 machines, table set T104).**
`1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA` and `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA`. Domains of
`1101010101110` / `11010110` / `111010110` and their mirror-like words; few full sweeps (100 to 130 in 3·10^9 steps),
so most of the work is local. Representative: `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA`.

**C7. Quadratic phase-defect machines (3 machines, loosely grouped).** `1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD`
(digits `1 0^5`, lists `0001^k`), `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB` (words `011111`, `111110001`),
`1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE` (period-6 words with phase defects). They share only the statistics
(t^(1/2), few long domains, large split rate) and not their words; each needs its own decode. Representative for a
first try: `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE` (cleanest round tape: `0010111^a 01010010111^b`).

## Decode order chosen

C5 first (one decode, two machines, Lean pieces already there), then C2, C3, C4, C6, C7. C1 needs a long-run map,
not a decode.

**C5, 25 December 2026: decoded.** The table of `1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE` and
`1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA` is a set of exact rules on two lists of numbers, proved in Lean in both directions (halts if and only if the rules run
out): [`1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE/README.md`](../1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE/README.md#the-table-as-rules-on-two-lists-25-december-2026). It replaces the fitted round rules
below, and its big-number run puts the odds of a halt below 10^-800 instead of 10^-28.

## C5 decode, part 1: `1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE` (21 December)

**Coding.** Read the tape as the list of gaps after each 1: gap 1 = token `a` (= `10`), gap 3 = `x` (= `1000`),
gap 2 = `|` (= `100`, an `a` followed by one extra 0), the last 1 = `e`. The existing README's `0` separators are the
`|` tokens here, and its `y = a^4 0` is `a^3 |`. At every time the head is at the left edge in state E (24,782
times in 2·10^9 steps, `c/gaps.c`) the tape is `0` followed by a word over `a`, `x`, `|`; only once (one `g4`) is
another gap seen.

**Oracle.** `c/oracle.c` (generic, any machine): put a 0/1 tape, start in a state on its first cell, run until the
head is again at the left edge in that state. Coding a token word, running the oracle and decoding the result
reproduces the next E-at-left-end tape of the real run in 896 of 896 sampled cases (all of the first 400 and
every 50th after). Rules below were fitted by running the oracle on random parameter values (lstsq with
half-integer coefficients, exact on every sample), so they are trusted computation, not proofs.

**R1 (24,495 of 24,782 transitions, exact on all):** `a^p | x^(q+1) W → a^(p+3) | x^q W` (the Lean rule `ra`).

**The level rule, shape `| a^p | x^q` followed by `a^3 |` (1,500 random samples), with d = p − q:**

| case | result |
|---|---|
| q ≥ p + 2 | `| a^(3p+4) | x^(q−p−1)` |
| q = p + 1 | `| a^(3p+4) |` |
| q = p | `| a^(3p+2) x` |
| q = p − 1 | `a^(3p+1) |` |
| q = p − 2, p even | `x^(p−1) a^3 |` (p odd: a `g4` token appears) |
| q = p − 4 | `a^2 | a^(3p−8) |` |
| d ≥ 3 odd | `a x^((d−1)/2) a^(3q+3) |` |
| d ≥ 6 even | `a^2 | x^(d/2−2) a^(3q+3) |` |

So the x-block is used up three-for-one (x → a^3) and the d left-over a's are halved into x's, with the parity of d
choosing whether the leading block is `a |` or `a x`. This halving is the "block splitting".

Other shapes fitted the same way: `a^p x^q → | a^(p+1) | x^(q−1)`; `a^p | a → a^(p+1) x a`;
`a^P | a^R | x^s → | a^(P+3R+4) | x^(s−R−1)` when s ≥ R + 1, and in the other cases (by R − s and its parity) the same
halving pattern as above.

**Where a halt comes from (trusted, scans of the oracle).** Over every observed leading shape with parameters up
to 30, a halt within one E-to-E step happens only from `a^1 | a^m | …`; from `a^1 | a^m | x^q` it halts exactly when
m − q is even and at least 2. Longer scans also found halts from leading `a^4 |` and `a^7 |`. In the real run the
leading a-block in front of a `|` is ≡ 2 (mod 3) at 24,190 E-left-end times, ≡ 0 at 345, and ≡ 1 only once, at step
171 (`a^4 | a^2 e`, too short to halt). R1 adds 3, so it keeps the residue. **Conjecture:** a halt needs a leading
`a^p |` with p ≡ 1 (mod 3), and after step 171 the run never makes one. The rule q = p − 1 above does make one
(`a^(3p+1) |`), so the conjecture needs that case to be unreachable, or harmless when it follows.

**The partner `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA`** (same table, its A is the other machine's E) has the
same token world at every A-at-left-end time (33,882 times in 2·10^9 steps), and the same residue pattern: the
leading a-block before `|` is ≡ 2 (mod 3) at 33,521 times, ≡ 0 at 38, and ≡ 1 once, at step 260 (`a^7 | a^2 e`).
So one proof of the mod-3 invariant would settle both, provided it also covers each machine's first few hundred steps.

**A sampled closure of the mod-3 abstraction is not enough.** Abstracting every run length to its residue mod 3
(exact up to 4) and sampling 30 tapes per abstract word for 6 rounds (10,205 abstract words) found two halts, both
from `a^4 | y^2 x^(3k) y^K a^2 e`. That word has a leading block ≡ 1, and the abstraction made it reachable because
mod 3 forgets the parities that the halving reads. An invariant that can prove non-halting has to keep parity
too (mod 6 at least), or use the exact rule table.

**Next for C5.** (1) Find the abstract step that makes a leading block ≡ 1 in the sampled closure, and check whether
any word the real run uses can lead to it. (2) Redo the closure mod 6. (3) If it closes, turn the language into a
closed-tape-language certificate (the repo's `ctl` tools) and check it in Lean.

**Mod 6 closure (21 December, later).** Same sampling with run lengths kept mod 6 (exact up to 6), started from
the 891 abstract words of both runs: 6 rounds, 279,900 sampled tapes, 38,690 abstract words, **no halt**. It still
does not close, though: words get longer every round, and the sampled set drifts into tokens the real runs never
show (`g0` = two adjacent 1s, `g4`), with leading `a^p |` of every residue. So the sampling over-approximates too
loosely to serve as an invariant. The next attempt should build the language from the exact rule table (cases by
d = p − q and parity), not from samples, and keep the segment list as a regular expression over segment types.

## C2 decode, part 1: `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` (21 December)

**A one-number map.** Call a tape *single* when it is `0 0 (1 0)^(n-1) 1` with the head on the left 0 in
state C. From blank tape the run passes through single tapes again and again (n = 2, 5, 11, 20, 23, 32, 35, 47, 80,
83, …; in the gap logger's notation, n is one more than the printed `1^k`). From a single tape with n ones the
machine reaches the next single tape with f(n) ones, and the run is just n → f(n) → f(f(n)) → … .
`c/single.c` computes f by direct simulation; it matches the blank-tape run at every single tape checked.

* **Computed (trusted, C):** for every n ≤ 900 (all residues), and every n ≡ 2 (mod 3) up to 2,600, the next
  single tape is reached, with no halt and nothing else in between (limit 4·10^10 steps each; `c2/sall.txt`,
  `c2/single_all.txt`, in the shared work folder). Along the run n ≡ 2 (mod 3) always, and f(n) − n is a positive multiple of 3.
* **The increment.** With n = 3k + 2 and f(n) = n + 3j: j = 1 when k is even, j = 2 when k ≡ 1 (mod 4), j = 3 for
  every k with exactly three trailing 1 bits, j = 5 for exactly six. For two, four or five trailing 1 bits, j depends
  on higher bits (e.g. two trailing 1s: j = 3 when (k+1)/4 ≡ 1 (mod 4), and otherwise 4, 5, 6, 12, 18, …). So f
  behaves like a binary counter: k increases, and the work of each return grows with the carry that the trailing
  1s of k cause.

**The inner process (between single tapes).** At every C-at-left-edge time the tape is a list of blocks of `10`,
separated by single `11` markers, plus at most a few `1000` (gap 3) and `100` (gap 2) tokens. Rules fitted exactly
on 1,544 transitions from n = 20 … 260 (b, a, c are block lengths counted as `10`s):

| from | to |
|---|---|
| `[b]` | `[b−1, x]` (a sweep that leaves one `1000`) |
| `[b, x]`, b even | single `[b+4]` |
| `[b, x]`, b odd | `[(b+5)/2, (b+1)/2]` (the block is halved) |
| `[a, c]`, c even | single `[a+c+4]` (merge) |
| `[a, c]`, c odd | `[a+(c−1)/2, x, (c−1)/2]` |
| `[a, x, c]`, a odd | `[(a+5)/2, (a+1)/2, c]` (halve the first block again) |
| `[a, x, c]`, a even, c odd | `[a+(c+9)/2, (c−1)/2]` |
| `[a, x, c]`, a even, c even | `[a/2, |, a/2+c+3, x]` (a `100` token appears) |

The rarer shapes (three blocks, gap-2 tokens) cover about 10% of the transitions and are listed with counts in
the session's working notes (`c2/inner.txt` holds the raw transitions).

So the machine repeatedly halves the first block while it is odd, and merges when a parity comes out even: it
reads n in binary, which is why the increment depends on the trailing 1 bits of k.

**What would settle it.** The machine never halts if f(n) exists for every n ≡ 2 (mod 3) reached. That needs (1) a
complete rule table for the inner process, including the rare shapes, and (2) a proof that the inner process always
returns to a single tape, for example by a measure that decreases, such as the first block's length while the
halving lasts.

**C2, part 2 (21 December, later).** `c2/inner_all.txt` logs every C-at-left-edge tape between single tapes for all
867 values n ≡ 2 (mod 3), 5 ≤ n ≤ 2,600 (3,772 transitions). The generic oracle reproduces 300 of 300 logged
transitions. Grouped by shape and by the parities of the block lengths, every one- and two-block shape fits an exact
affine rule (the table above); the gap-2/gap-3 shapes `[b, |, c, x]` do too. **What does not fit with parity
alone:** the three-block shapes `[a, c, d]` (markers `11` between) and everything longer. The list can grow (up to five
blocks seen by n = 2,600, each about half the one before), so the rules for those shapes need either residues mod 4
or more, or comparisons between neighbouring blocks. A blind closure over all shapes from random lengths blew up (too
many shapes the run never uses), so the next step is to learn the three-block rules with the oracle at mod 4 and mod 8,
restricted to shapes in `inner_all.txt`, and then look for one recursive rule for a list of halving blocks.

**Three blocks are exact mod 4** (oracle, 640 samples: all 64 residue classes of (a, b, c) mod 4 fit exact affine
rules). From z2 `[a, b, c]` (markers `11`):

| c mod 4 | b | result |
|---|---|---|
| 0 or 2 | any | `[a−1, x, b+c+2]` (merge the last two) |
| 1 | odd | `[a+b/2+c/4+5/4, \|, b/2+3c/4+7/4, x]` (halves rounded as the residues force) |
| 1 | even | `[a+b/2+c/4−1/4, x, b/2+c/4−1/4, (c−1)/2]` (halve again, list stays at 3) |
| 3 | odd | same as c ≡ 1 with b even |
| 3 | even | `[a+b+3c/4+19/4, (c−3)/4]` |

The result depends on the last block's low binary digits, one more digit per block in the list. That is the
binary-counter behaviour seen in f(n). Expected next: k blocks need the last block mod 2^(k−1). Then one recursive
rule "the list is the binary expansion of a number that the head reads from the right" would cover every length,
and a termination proof would follow from that number going down.

**Four blocks** `[a, b, c, d]`, learned with a and b mod 2, c mod 4 and d mod 8 (128 classes, 8 samples each): 126
classes fit exact affine rules, and the outcome depends on b's parity as well as on (c mod 4, d mod 8). The two
classes left, (b, c, d) ≡ (1, 1, 7), mix two outcomes, so they need d mod 16 or more. That fits the guess that block
i matters mod 2^(i−1). The exact recursive form is still to be written down.

**Decodes of C3, C4, C6, C7 (23 December).** `decode/README.md` has one decode per remaining cluster: an exact,
checked model for the C4 machine (trip rule, halting condition "a front block of one 1", no halt in 3.4·10^17 steps)
and for the C3 machine (three counters, Collatz-like outer map), and partial descriptions for C6 and C7. All of it
rests on trusted computation.

## T81 pair: where a halt could come from (2026-12-24)

Machines `1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE` and its renamed partner `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA`.
Token oracle and helpers: `c/t81.py` (oracle re-checked: 207/207 trace steps match).

1. **Halt gate (one visit).** 40,000 random fronts built from a, x, | runs with a y-context tail.
   Only fronts `a^n | ...` with n ≡ 1 (mod 3) halted within one left-edge visit (108 halts, all of that class).
   Fronts with n ≡ 0 or 2, `a^n x`, `x ...` and `| ...` never halted.
2. **Halting needs small, structured W.** Random search over `a^n | W` (W up to 6 runs, counts ≤ 12, 6,000 per n):
   halting W found for n=4 (92), n=7 (8), n=10 (1: `a10 | a8 | a6 x6 | [y6] a2 e`), none for n=13 or 16.
   For n=1: `a | a^m |` halts iff m is even and ≥ 2; `a | a^m x^k |` halts iff m odd (k=1,3) or m odd ≥ 3 (k=2).
3. **Only one way into the gate in the trace.** Front classes over the 24,782 E-left configs of the 40254 trace:
   `a^n |` with n≡2: 24,190; n≡0: 345; `| a`: 187; `a x`: 55; n≡1: **1** (step 171, `a4 | a2 e`, which did not halt).
   R1 (`a^p | x^(q+1) W -> a^(p+3) | x^q W`) keeps n mod 3, so the residue only changes at a `| a^p | x^q` level step.
   The usual way to get n ≡ 1 is d = q - p = -1, with the x-run followed by an a-run:
   `| a^p | x^(p-1) a^5 | ... -> a^(3p+1) | x ...` (checked p = 1..8). *Corrected in the evening:* it is not the only
   way. Of 328 random steps that made such a front, 293 had q = p - 1 and 35 came from an equality between deeper blocks.
   In the trace d = -1 happened 3 times: once at the start (p=1), twice with a long a-run after the x's (outputs `x5 ...`, `g4 ...`, safe).
4. **So a halt needs two coincidences:** a level step with q = p - 1 exactly and an `a^m |` right after the x-run,
   and then a front `a^(3p+4) | W` whose W matches one of the rare halting patterns, which get rarer quickly as p grows
   (no halting W found for n ≥ 13 in the random search). Front p values in late trace level steps are in the tens to thousands.
   This is the usual Collatz-style "probabilistically safe" picture, not a proof.

Not done: an exact description of the halting W for general n (looks recursive, like the 3n/2 maps), and a closed
invariant on the whole tape. A closed invariant would have to rule out `| a^p | x^(p-1) a^m |` with the right tail,
which depends on deep tape content, so a simple front-only invariant cannot work.

### T81 pair: exact form of the halting condition (2026-12-24, later)

Code: `c/t81_rounds.py`; raw fitted round rules: `c/t81_round_rules.txt`.

**Inside one visit.** From a front `a^n | W` (E on the leading 0), the head first turns `0 a^n |` into a run of
L = 2n+4 ones. It then eats that run 3 cells per round. Each round rewrites the tape W to the right of the run by a map
R. In 2,513 (W, R(W)) pairs taken from visits, R(W) depends on W only, never on L (0 conflicts). A round can also
*stop*: the run is written back as a's and the visit returns. That happens when R cannot go on, and also depends on W
only. If the rounds bring L down to 3, the machine halts. L reaches 3 exactly when 2n+4 ≡ 0 (mod 3), that is
n ≡ 1 (mod 3). That is where the mod-3 gate comes from.

**Halting rule.** Let S(W) be the number of rounds W survives (measured with n = 301). Then

    a^n | W halts within one visit  <=>  n ≡ 1 (mod 3)  and  S(W) >= (2n+4)/3.

Checked against the oracle on 13,500 cases (1,500 random W, n = 1, 4, ..., 25): every case agrees. Cases one short
of the bound (86) all return, and cases at the bound (212) all halt.

**The round map R is the machine's own dynamics in small.** Main rules (W's first runs; Z is the rest, unchanged):

| W | R(W) |
|---|---|
| `x^p Z` | `a2 \| x^(p-1) Z` |
| `a^(2j) x^q Z` | `x^j a2 \| x^(q-1) Z` |
| `a^(2j+1) x^q Z`, j ≥ 1 | `a2 \| x^(j-1) a2 \| x^(q-1) Z` |
| `a^(2j+1) \| a3 \| Z` | `x^j a3 \| a3 \| Z` |
| `a^(2j) \| a3 \| Z`, j ≥ 2 | `a2 \| x^(j-2) a3 \| a3 \| Z` |
| `a^(2j) \| a^q \| x^r Z`, r > q | `x^j a^(3q+5) \| x^(r-q-1) Z` |

So a round halves a leading a-run into x's, turns each x back into `a2 |`, and contains a 3q+5 level rule like the
outer `| a^p | x^q -> | a^(3p+4) | x^(q-p-1)`. Two rounds on `a2 | a^m | x^k` give `a2 | a^(3m+5) | x^(k-m-1)`
(that is where the thresholds for `a^n | a3 x^k` come from: k must reach 1+3+12+39+120+..., one term per round pair,
so k >= 1, 4, 16, 55, 175 for n = 1, 4, 7, 10, 13, matching the oracle up to edge effects at the last term).
The full table (`c/t81_round_rules.txt`) is a raw least-squares fit. Its main classes are exact, but some groups mix
sub-cases and are marked NOT EXACT or UNDERDETERMINED. It still needs splitting by hand.

**Halting is therefore recursive:** a^(3k+1) | W halts only if W survives 2k+2 rounds of a map that itself
contains a Collatz-style level rule. There is no finite pattern for the halting W.

**Distance from halting along the real run (corrected in the evening).** The first version of this paragraph said that W
fails within two rounds in all 982 sampled configurations. That was true but empty: nearly all of them have W starting
with x, and such a W never lasts two rounds. The fair question is about W once those x's are used up. Over the direct
traces of both machines there are 73 such W (30 and 43 distinct ones with less than 4,000 tokens). 24 of them (5 and 19)
have S(W) = 2 or 3, so they would halt behind `a |`; none has S(W) >= 4, which the next front `a^4 |` needs.

Possible next step toward a proof: describe {W : S(W) >= 2} exactly (a condition on W's first few runs), and show that the
outer step never produces a front `a^(3k+1) |` followed by such a W. That is narrower than the earlier closure
attempts, which tracked the whole front.

### T81 pair: trying to rule out a halt behind the gate (2026-12-24, later)

Goal: describe {W : S(W) >= 2} exactly, then show the main step never puts such a W behind a front `a^(3k+1) |`.
Both parts fail as a cheap argument:

1. **The tapes the run reaches form a small regular language D, but D is not enough.** Away from the first two runs,
   the 24,782 trace configurations use only five run-bigrams: `a |`, `| a`, `| x`, `x a`, `a e`. So there is never `||`,
   never `x |` and never `a x` deep in the tape. A random step from a `||`-free tape creates `||` (87 of 5,995 cases,
   from `x |`), so D is a real restriction. But fronts `a^n | W` with W in D still halt: 70 of 5,000 random W at
   n = 4, 5 at n = 7, 1 at n = 10, none at n = 13. Example: `a4 | a4 | a7 | a2 e`.
2. **S(W) >= 2 is not a local condition.** For W in D starting with an a-block, whether `a | W` halts (that is,
   S(W) >= 2) still mixes outcomes after splitting by the first three blocks' counts mod 8 (43 mixed classes).
   Each inner round is a full sweep of the tape, so the stop decision can come from deep in W.
   W starting with x never has S(W) >= 2 (the outer R1 step applies instead): 0 of 3,163.
3. **The gate output is itself the deep dynamics.** From `| a^p | x^(p-1) a^m | Z` the outer step applies 3q+5-type
   level rules to Z's blocks. Example: `| a2 | x a2 | a2 | x6 a8 | ...` -> `a7 | a11 | x3 a8 | ...`. So the W behind a
   new `a^(3k+1) |` front is whatever the deep dynamics make of Z, not a fixed pattern.
   No halt was seen: 3,000 starts `| a^p | x^(p-1) a^m | Z` with Z random in D, and 4,000 with random tokens after
   the x's. Each was followed only while the front stayed `a^n |` with n ≡ 1 (at most 40 and 10 visits). In the
   second set only 876 starts made such a front at all.

So ruling out the halt needs an invariant on the whole deep tape, in D plus count conditions, that is closed under
the outer step and excludes the halting W. That is a Collatz-type problem of the same kind as the machine itself.
The cheap route is closed.

### T81 pair: accelerated run to 10^60 steps, and the odds (2026-12-24, evening)

`c/t81_gate.py` repeats this section. `c/gatelog.cpp` runs the repo's `tools/c/rleaccel.cpp` (blocks of 4 cells) and prints the left end of the tape each time
the head enters the blank on the left. Decoded to token words, all 318 (first machine) and 418 (second machine) logged
visits that fall inside the direct traces occur in those traces. Repeats jumped by a proved cycle rule are not
listed; the repeats of R1 keep n mod 3.

| machine | steps reached | logged visits | fronts `a^n \|` with n ≡ 1 (mod 3) |
|---|---|---|---|
| `1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE` | 3.6·10^61 | 23,010 | 1 (`a4 \| a2 e`, step 10^2.2) |
| `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA` | 6.0·10^60 | 25,074 | 1 (`a7 \| a2 e`, step 10^2.4) |

Both runs stopped at the simulator's limit (run lengths near 2^100), not at a halt.

**Why the front does not come back.** It needs an exact equality between two block lengths. On tapes with the block
patterns of the real runs and random lengths up to N, one step makes such a front with chance about 0.26/N:

| N | 12 | 25 | 50 | 100 | 200 | 400 |
|---|---|---|---|---|---|---|
| steps tried | 6,000 | 6,000 | 6,000 | 6,000 | 3,000 | 1,500 |
| halting-type fronts made | 141 | 61 | 31 | 14 | 4 | 2 |

The longest run grows exponentially in the number of logged visits (about 412 and 451 visits per factor e). So the
expected number of such fronts is a convergent sum. Taking 0.26/(longest run) per visit gives about 1.1 and 0.8 expected so
far (1 and 1 seen), and about 10^-28 for all time after these runs. Even then a halt needs S(W) >= (2n+4)/3.
**Heuristic, not a proof:** it treats the block lengths as random. It says that a halt hunt is pointless, and that the
missing statement is one about equalities (q = p - 1 and its deeper versions), not about residues alone.

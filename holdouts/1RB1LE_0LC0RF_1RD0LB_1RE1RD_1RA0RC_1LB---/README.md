# 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---

bbchallenge id 76942. One of the six-state holdouts whose halting from blank tape is open (group G09: the visited tape grows like the square root of the step count on both sides).

**What it does.** A bouncer whose tape, just after a rightward sweep, is a list of blocks of ones separated by single 0s, almost every block of length 4k+3: a list of numbers in unary. The leftward sweep turns each block of 4k+3 ones into 2k+1 single 1s; the rightward sweep zigzags over the list and rebuilds blocks of 4k+3 ones, but different ones: each round trip rewrites the list. The rewrite is decoded (section "The round trip as an XOR rule", proved in Lean): in 4-cell letters s = `0111`, c = `1111` the round trip replaces the word by its running XOR, so backwards in time it is the XOR cellular automaton (rule 102). Only a thin layer at the right end of the tape is not decoded, and a halt can only come from the ends. It halts only if B reads two adjacent 1s, which no run has shown. Decision: open. Twin of [1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---](../1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---/README.md): renaming the states A, B, C, D, E, F here to C, D, E, A, B, F gives that machine's table, so this one is it started in its state C (without the two 1s that machine writes first). The runs differ cell by cell but have the same structure.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LE |
| B | 0LC | 0RF |
| C | 1RD | 0LB |
| D | 1RE | 1RD |
| E | 1RA | 0RC |
| F | 1LB | --- |

## The tape as words

At the first new cell of a visit to the right end, write the tape as the lengths of its blocks of 1s between single 0s. Almost all are 4k+3
(553,908 of 554,278 blocks at every 7th such visit in the first 3·10^8 steps); the exceptions sit where the head was still working. The
k's for a few consecutive visits of the twin 1RB1RA_1RC0RE (this machine's lists differ in detail) (first entry: the partial block at the left end):

```
[2] 1 0 0 3 1 0 0 3 0 1 0 1 5 2 0 0 0 1 0 0 0 0 3 1 0 0 0 0 5 0 0 3 2 1 0 0 0 1 0 2 1 0 0 0 1 3 ...
[10] 0 0 0 2 0 0 4 1 0 0 0 1 0 0 1 0 1 1 0 0 0 1 1 0 0 1 0 1 0 3 3 1 2 1 1 2 0 0 3 0 0 0 0 0 1 1 ...
[2] 0 1 1 0 0 1 5 0 1 1 0 1 2 2 0 1 1 0 2 1 0 1 0 1 0 0 0 4 0 3 0 2 0 0 1 4 1 1 2 0 3 0 5 0 3 0 ...
```

The leftward sweep (state B, rule `left_pairs`) turns each `11` of a block into `10` and the block's left end `0111` into `00010`
(`block_end`): a block of 4k+3 ones becomes `000 (10)^(2k+1)`, so after a leftward sweep the tape is groups of 2k+1 single 1s separated by `000`.
The rightward sweep zigzags: at every block boundary the head backs up a few cells, and inside a group it turns `001`, `010`, `100` into `110`, `101`,
`011` (states C, D, E). A visit adds 1 to 4 cells at the left end and 3 to 8 at the right.

The rewriting of the list is decoded in the next section.

## The round trip as an XOR rule (`lean/Sweep.lean`, `lean/Bulk.lean`)

Cut the tape into 4-cell letters counted from the left end. After a rightward sweep every letter is s = `0111` (a block starts) or
c = `1111` (the block goes on); a block of 4k+3 ones with the 0 before it is s c^k. Write G_k = `1 (0101)^k 000`, the group of 2k+1 single 1s
the leftward sweep makes of it.

| rule | from | to | steps |
|---|---|---|---|
| `block_B` | `L 0111 (1111)^n B> 0 R` | `L B> 0 0001 0 (1010)^n R` | 8n + 6 |
| `group_E` | `L E> 1 (0101)^n 000 R` | `L (0111)^(n+1) A> R` | 4n + 4 |
| `group_A` | `L 0111 A> 1 (0101)^n 000 R` | `L 1111 (1111)^n 0111 E> R` | 28n + 30 |

`left_sweep` chains `block_B` over any list of blocks, `right_sweep` chains `group_E`, `group_A` over any list of pairs of groups: the
rightward sweep reads the groups in E and A in turn, with no exception, writes s^(k+1) for a group read in E, and c^(k+1) for a group read
in A, which also turns the s behind it into c. `outL_eq_pxor`: what the rightward sweep writes is the running XOR (`pxor`) of the letter word
it read, with s = 1. Its inverse is the XOR of neighbours (`xdiff_pxor`). So, with z = 1 for s,

    z_before(n) = z_after(n) XOR z_after(n-1)

at every letter n away from the ends: backwards in time the word evolves by the XOR cellular automaton (elementary rule 102, Pascal's
triangle mod 2), forwards by its inverse, the running XOR. On the list of numbers: read in pairs (a, b), each pair becomes a zeros and
then b + 1.

The ends (observed, not proved):

- The tape grows by exactly one cell at the left end each round trip, and the letter grid moves with it, so the letter index from the
  left end is fixed and the left end is a fixed boundary for the rule. The first 2^j letters repeat with period 2^(j+1) round trips
  (checked for j = 2..7): this is the short cycle of the first numbers.
- At the right end a layer of the last few groups is not in letter form: 13 cells on average and at most about 100 in the first 10^9
  steps, not growing between the first and last third of that run. In about 9% of round trips the rightward sweep turns back before the
  end of the tape. This layer is decoded in the next section.
- Information moves only to the right: a letter after a round trip depends only on the letters left of it.

`py/ca_check.py` checks the rule on the run: at every return to the left end, every letter that two consecutive round trips have in common,
up to the right-end layer. To 2·10^8 steps: 4,159 round trips, 8,492,322 letters, no exception, and the same for the five other machines
with these tapes (listed in that script).

Where a halt can come from: the three rules take a fixed number of steps for every n, so no halt happens in the bulk; a halt (B on two
adjacent 1s) has to come from one of the two ends, and the left end has been periodic in every run so far. The open question is the
right-end layer, fed by the running XOR that arrives from the left.

## The right-end layer (`py/endlayer.py`, `lean/EndRules.lean`)

**Tokens.** Read the tape at a return of the head to the left end (group form) as a list of tokens: `m` is a group
`1 (01)^(m-1)` of m single 1s followed by `000`; `m_2` a group followed by only `00`; `m_0` a group that touches the next
one (`... 1 1 ...`); `m$` the last group of the tape. In the bulk every token is an odd `m`, and the rightward sweep reads
the groups in pairs (a, b), in states E and A; a round trip turns the pair into `1` repeated (a-1)/2 times, then `b+2`
(the XOR rule above, in this notation). The **tail** is what follows the last pair of two odd groups.

**The tail evolves on its own.** Let `G(tail)` be one round trip of the machine on 16 bulk pairs followed by the tail, the
head arriving at the tail in E, until it is back on the bulk: a finite run. It never looks at the pairs except to sweep
them (every call checks that they come back as they should). So after a round trip the right end is (image of the
pairs) + `G(tail)`, and the only input from the rest of the tape is one bit: whether the first token of `G(tail)` is the
first or the second member of a pair at the next round trip (the parity of the running XOR there). The next tail is
`G(tail)` cut after its leading pairs of odd groups (`split` in the script; in the second case the bulk's odd group
in front of it only adds single 1s, so it is written as `1`). The right end is a machine of its own, fed one bit per
round trip by the bulk.

Checked against the runs (`endlayer.py check 1e10`, with `c/endtails.c`): at every round trip of the six machines to
10^10 steps, the tape after the round trip is the image of the pairs followed by `G(tail)`:

| machine | round trips checked | different tails | exceptions |
|---|---|---|---|
| 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB--- | 29,363 | 416 | 0 |
| 1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE | 28,725 | 339 | 0 |
| 1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE | 29,331 | 339 | 0 |
| 1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE--- | 28,755 | 409 | 0 |
| 1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- | 28,833 | 387 | 0 |
| 1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- | 29,483 | 387 | 0 |

(About 35 round trips per machine are skipped by the check, near the start of the run, where the tape is too short for
its reference point.)

**One model for six machines.** The six machines give the same image of every tail tried (3,000 tails, `endlayer.py
same`), except one: `1 3_0 2_0 1$` becomes `5 3_0 1 2$` for the table of this machine (and its renamings
1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE, 1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---) and `8 1 2$` for the other table
(1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE, 1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---,
1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---). That tail occurs in the runs of 1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---
and 1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---.

**The rules at the front of the tail.** Each is checked on 1,500 random tails for all six machines (`endlayer.py rules`);
the sweep step behind each is a theorem of `lean/EndRules.lean` for every size of group (table below). The same theorems, with the same names, are proved for the five other machines in their own states (`py/endrules.py write`: their `lean/EndRules.lean`, or `lean/EndMirror.lean` through the mirror for the two 1RB---_0RC0LA machines), so the end-layer model is in Lean for all six.

- *Pair*: `a b X` with a odd becomes `1`×(a-1)/2, `b+2`, then `G(X)`, for b odd or even. An even group in a second slot
  joins the block behind it (`even_A`) and grows by 2 per round trip: even groups are counters.
- *Even group in a first slot*: `2j b X` becomes `1`×(j-1), `1 3_0 b-1`, then X unchanged (b = 1: `1`×(j-1), `1 3_2`, X).
  The rightward sweep turns back at the even group (`even_E`), so everything right of it skips this round trip. The
  counter is paid out as single groups.
- *Touching group*: `3_0 c X` (c ≥ 2) becomes `1 1 c-1`, then X unchanged; the sweep turns back there too (`touch_E`).
- *Short gap*: at `3_2` the sweep goes on one cell off the grid (`gap2_E`) and leaves a block `11`; the leftward sweep turns
  right again at that block (`even_block_B`), so the part of the tail right of it gets a second round trip in the same
  visit. A short gap in a second slot turns the sweep back (`gap2_A`).
- *The end*: `2$` becomes `1 2$`, `1$` becomes `2 2$`, `3_0 1$` becomes `1 1$`, and a pair `a 2$` becomes its image
  followed by a new `2$`.

So the layer is a handful of particles: even counters that grow in second slots and are paid out in first slots,
stretches frozen for a round trip behind a turn, stretches that run twice as fast behind a short gap, and the end, which
emits new groups. The six runs keep it within about 100 cells of the end.

| rule | from | to |
|---|---|---|
| `even_E` | `L E> 1 (0101)^n 0 1 0 0 0 R` | `L (0111)^n 0 1 1 1 1 1 B> R` |
| `even_A` | `L 0 1 1 1 A> 1 (0101)^n 0 1 0 0 0 R` | `L 1 1 (1111)^n 1 1 1 1 0 1 1 1 E> R` |
| `gap2_E` | `L E> 1 (0101)^n 0 0 R` | `L (0111)^n 0 1 1 E> R` |
| `gap2_A` | `L 0 1 1 1 A> 1 (0101)^n 0 0 R` | `L 1 1 (1111)^n 0 1 1 1 1 B> R` |
| `touch_E` | `L E> 1 (0101)^n 1 R` | `L B> 0 0 (0100)^n R` |
| `touch_A` | `L 0 1 1 1 A> 1 (0101)^n 1 R` | `L 1 1 (1111)^n 0 1 1 0 C> R` |
| `even_block_B` | `L 0 1 1 (11)^n B> 0 R` | `L 1 1 0 1 D> (10)^n R` |
| `halt_even_touch` | `L E> 1 (0101)^n 0 1 0 0 0 1 1 R` | halts (F reads a 1) |

**What a halt needs.** An even group in a first slot followed by a single 1 that touches the next group, `2j 1_0`, halts
(`halt_even_touch`, for every j: E reads the even group, turns back, and F lands on the touching 1). Among all 1,205 tails of at most three tokens (groups up to 5, gaps `000`, `00`, none) these
are the only ones that halt (`endlayer.py halts`), and every random tail that halts contains this pattern.

**Every parity input.** Following the tail from `2$` with both parities allowed at every round trip, so for any content
of the bulk at all, 100,000 different tails are reached (groups up to 60, tails up to 264 cells), for each of the two
tables, and none halts or leaves the model (`endlayer.py explore 100000 60`). This suggested that the right end cannot
halt whatever the bulk does; that is false, a halt needs 93 bits (section "The right end can halt").

**Open.** A finite description of the reachable tails for every parity sequence (a regular language of token lists
closed under `G` and `split`, without `2j 1_0` in a first slot), and the same for the left end, would prove that the
machine never halts. The reachable set is infinite (counters, frozen stretches), so this needs an abstraction of the
counters and of the stretches of odd groups between defects.

**The round trip as a recursion** (`py/endlaws.py`, `c/roundtrip.c`). Write a tail as `p y`, with `p` the front
pattern (one group in a first slot, or an odd group and the next group) and `y` the rest. Then `G(p y)` is `h y[1:]`
(*freeze*: the sweep turns back at `p`), `h G(y)` (*continue*) or `h G(G(y))[1:]` (*double*: the part right of `p` gets
two round trips in one visit), with a head `h` whose sizes are affine in those of `p` and of the first token of `y`,
`G(y)` or `G(G(y))`. For example `G(3_2 y) = 1 (a+1) rest`, where `a rest = G(G(y))`. The laws are in `law()`;
`endlaws.py check 30000 I` finds them exact on 30,000 random front patterns for each of the six machines, with
about a fifth not covered (an even group touching the next one). `endlaws.py cover 100000 I` computes G from the laws
alone (the rests by the laws too) on the first 100,000 tails reached with every parity input: the same as the
simulated G for all six machines, and the only tail outside the laws is `2_0 1$` itself (whose image is `2 2 2$`).
A sound abstract interpretation of these laws (sizes mod 4, tails merged by their first and last few tokens)
finds no halt but does not close: the abstract tails jump from about 130 to over
100,000 at the tenth round trip, so first/last-token windows are not the invariant.
Since short gaps nest and each doubles the speed of what follows, G is not a finite-state map, which is why no
small automaton describes the reachable tails. `endlaws.py bfs 1500000` (the round trip in C) reaches 1,500,000
tails, 46 round trips deep, with every parity input and no halt.

**Particles and fuses** (`py/fuses.py`, December 2026). Over 300,000 tails reached with every parity input (both
tables give the same counts):

- *Four particles.* At least 7 tokens from the end only regular groups, even groups, `3_0` and `3_2` occur, in a short
  list of neighbourhoods: a `3_0` is always followed by an even group, a `3_2` by an odd group, and a `3_0` or `3_2`
  in a second slot always has `1` as its partner (`fuses.py stats`, part 1). The other tokens (`1_0`, `1_2`, `1_5`,
  `2_0`) occur only within 5 tokens of the end, or among the first two tokens of a short tail.
- *Where the touching 1 is born.* A `1_0` (the halting ingredient of `2j 1_0`) appears when the sweep reaches end
  forms such as `1 3_2 3_0 1$`, `e 1 3_0 1$`, `3_0 e 3_0 1$`, `1 3_0 2_0 1$`, and then sits as `... odd 1 1_0 1$`
  until the next sweep that gets there; or, rarely, near the front when a fuse (below) runs into a `1 3_0` pair.
  The nearest even group before a `1_0` is at least 5 tokens away.
- *Fuses.* An even group e = 2 (mod 4) in a first slot followed by a group c = 3 (mod 4) writes `1^j 3_0 (c-1)`
  with j = e/2 odd, so the `3_0` lands in a second slot behind a `1` and the pair `(1, 3_0)` doubles what follows;
  the new even group c - 1 is again 2 (mod 4). So at the next visit the even group runs through the whole stretch
  of groups = 3 (mod 4) after it in one visit, one nested double per group (`1 3_0 2 3 3 3 5 1 2$ -> 23 1 5 2$`).
  It stops at the first group = 1 (mod 4). If that group is the `1` in front of a `1_0`, the machine halts
  (`2 3 3 3 1 1_0 1$` halts two round trips later; `2 5 1 1_0 1$` does not). With e = 0 (mod 4) the `3_0` lands in
  a first slot and the next visit turns `3_0 (c-1)` into `1 (c-2)`, ending the even group.
- In the 300,000 tails no even group is followed by a run of groups = 3 (mod 4) and then `1 1_0` (part 4).

So a halt needs a fuse aimed at a `1_0`, and whether a fuse can form depends on the sizes of the groups mod 4, not
only on their parity. This is why coarser abstractions fail: replacing each run of regular groups by arbitrary odd
groups, or keeping only token n-grams with sizes mod 4 (n up to 5), lets a search build such fuses and reach a halt.
The search logs, and an end-zone closure that does close (the last 10 tokens, sizes mod 4, 64,922 zones for each
table, no halt) when the left side is restricted to the token 5-grams seen in the search but whose 5-gram grammar
itself keeps growing, are in the project notes `rule102-endlayer/NOTES.md`.

**Finite invariants tried, all negative** (December 2026). Every check below runs the laws of "The round trip as a
recursion" on abstract tails, with group sizes kept as 1, 2, 3, 4 or their class mod 4 above 4, so it can only add
behaviour (sound). None closes without a false halt:

- *A free left side.* Keep the last 5 to 8 tokens and let anything at all sit left of them. With no restriction
  the gaps grow without bound. With only the four interior kinds of token allowed there, the check finds thousands of
  halts at 5 tokens and runs out of memory at 6 and 8. The left side can freeze the zone with an even group whenever
  it likes, so it builds `3_2 3_0`, which makes a `1_0` far from the end.
- *A sea of odd groups.* Merge the odd groups farther than T tokens from every other token into one token
  standing for any run of odd groups. With T = 0 or 1 there are false halts at once: the guard `x 1 1_0` needs two
  exact tokens. With T = 2 there is no halt in 16 full round trips, nor in 80 random walks 80 round trips deep, but
  the count of abstract tails keeps doubling. The other tokens are not bounded in number (up to 7 in the real tails at
  depth 40). Keeping only the last P of them exactly gives false halts for P = 2 and no closure for P = 3, 4 (past
  500,000 abstract words, one with 133,000 images). Around each of those tokens the space is about 10<sup>10</sup>.
- *Counting even groups.* Even groups reach the end constantly: one is second to last in 24% of the tails. The
  lifetime of a `1_0` with its guard is not safe against a free left side either, because that side makes new
  `1_0`s and even groups at will.

So the missing piece is a proved constraint on what the bulk side can hand to the end zone (which tokens, and how
often an even group), not more search. The XOR "Pascal depth" of the 1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB
holdout does not bound fuses here: the runs of groups of size 3 (mod 4) behind a group of size 2 (mod 4) grow with
depth (up to 7 by depth 40).

## What the bulk has to deliver (8 December 2026, `lean/Fuse.lean`, `py/bulkrule.py`)

Brainstorm item 4 of 8 December asked for a proved rule on what the XOR bulk can hand to the end zone, trying the
"Pascal depth" of 1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB. Three results.

**The bit from the bulk is a fair coin.** In the real run (first 10^9 steps, 9,270 round trips) the tail is followed
by both parities: of the 248 different tails, 129 are seen with each, and the most common ones are close to 50:50
(`2$`: 410 and 487). So a proof cannot lean on the parity sequence; it has to hold for every parity input, which is
the system `endlaws.py bfs` explores. The "bulk" that matters is the stretch of odd groups and particles inside the
tail, left of the end zone.

**Pascal depth here is a fuse length, kept by two passes (kernel).** In letters (s = 1), a stretch of odd groups is a
fuse (every group 3 mod 4) exactly when no `s` stands at an odd position (`odds_groups3`). Split a letter word into its
odd-position letters and the XOR of each aligned pair. One pass of the bulk swaps the two halves and takes a prefix
XOR of one of them (`odds_pxor`, `pairx_pxor`), so two passes act on the odd-position letters by one prefix XOR
(`odds_two_passes`). Hence a fuse at the front of a stretch has the same length after two passes when the stretch
starts in a first slot, and turns into the opposite pattern (every odd position `s`) when it starts in a second slot
(`fuse_two_passes`, `fuse_two_passes_carry`). This is the rule-102 form of the Pascal depth: only turns and slot
changes at particles change a fuse. It does not bound fuses, though: behind even groups of size 2 (mod 4) in 100,000
tails reached with every parity input, the fuse length (letter pairs) is 0, 1, 2, ... in 34,175, 12,878, 6,083,
2,947, 1,482, 621, 286, 82, 35, 8 tails, halving like a fair coin (`bulkrule.py fuses`), the same picture as that
machine's depth.

**What a fresh touching 1 can be killed by.** A `1_0` only occurs in six birth windows (`bulkrule.py windows`:
`5 3 5 1 1_0 1$`, `3 7 1 1 1_0 1$`, `9 3 5 1 1_0 1$`, `3 3 5 1 1_0 1$`, `1 3 1 1 1_0 1$`, `3 3 1 1 1_0 1$`).
While it lives, the stretch before it gets no pass (a pass reaching it destroys it), so it only changes from the
left, by payouts and fuses. `bulkrule.py classify 8 4` puts every left side of up to 4 tokens (groups 1 to 9, `3_0`,
`3_2`, with and without a partner 1 in front) before each window and tries every parity sequence for 8 round trips:
2,856 of 193,260 reach a halt, and every one of them has a `3_0` followed by something other than an even group, or an
even group directly followed by `3_2`. With four local rules (a `3_0` is followed by an even group, a `3_2` by an odd
group, a `3_2` comes right after a `1`, no three even groups in a row), none of 872,448 left sides of up to 5 tokens (the rule on three even groups is needed: without it 192 of them halt, e.g. `1 2 4 2 3_0 2 5 3 5 1 1_0 1$`)
reaches a halt in 8 round trips (`bulkrule.py doom 8 5 local`). In the tails reached from `2$`, every left side of a
`1_0` obeys these rules (148 tails of 300,001). They are not all true of every reachable tail: a `3_0` is followed
by an odd group in 8,102 of them (68 at least two tokens from the front and four from the end). An even group directly
before a `3_2`, on the other hand, occurs in none. Neither rule is inductive on its own: on random tails over the
interior tokens that obey all four rules, a round trip breaks one of them in about a fifth of the images (adjacent
even groups pay out into `3_0` and an odd group, `e 1 x` pays out into `3_2` and a particle), although "even then
`3_2`" itself never appeared broken. So **the bulk rule to prove is: left of a touching 1, a `3_0` is always followed
by an even group and no even group is followed by `3_2`.** It is a statement about the moment of birth plus how
payouts and fuses change the stretch while the `1_0` lives (that stretch gets no pass), not a closed language of
whole tails.

## Halting needs a collision (9 December 2026, `py/collisions.py`)

Follow-up of the bulk rule above. Four results, from searches with the exact round trip (`endlaws.FastModel`), every
parity sequence, 8 round trips; "doomed" means that some sequence halts while a `1_0` is present.

**A touching 1 lives at most 4 round trips.** In the first 1,000,000 tails of the search from `2$` (every parity
input), the tails with a `1_0` are a front of one particle (`e`, `3_2`, `3_0 e`, rarely two or three), a stretch of
0 to 16 odd groups, and one of the windows `3 5 1 1_0 1$`, `7 1 1 1_0 1$`, `3 1 1 1_0 1$` (or the whole tail is `1_0 1$`); whatever the parities,
the `1_0` is gone after at most 4 round trips (only the front's payouts freeze the sweep in front of it).

**The odd groups in between matter only as fuses.** One particle (`2`, `4`, `6`, `8`, `3_0`, `3_0 2`, `3_0 4`,
`3_2`, with or without a partner `1`), then *any* stretch of 0 to 4 odd groups of sizes 1, 3, 5, 7, then a window:
none of 12,276 is doomed (`collisions.py seas`). With two particles and any stretches of up to 2 groups
(`collisions.py skeleton 2`), 205 of 95,256 left sides are doomed, and they are exactly these: an even group, or a
`3_0` at the front (which turns the next group into an even group), sees a `3_0` through a fuse (groups of size
3 mod 4, possibly none), with nothing or a single `3` between that `3_0` and the window. So the sizes of the odd groups
enter only through the fuse condition, and an arbitrary sea is harmless in front of a lone particle.

**Every doomed left side has a `3_0` that is not followed by an even group.** Three particles, stretches of up to one
group (`collisions.py skeleton 3`): 3,943 of 162,000 left sides are doomed, all with such a `3_0`; none of the
99,750 left sides in which every `3_0` is directly followed by an even group is doomed. The rule "no even group before
`3_2`" is not needed at this size. A weaker rule, "a `3_0` not followed by an even group comes right after a `1`"
(true of every such `3_0` in the middle of the reachable tails, more than 3 tokens from the end and not at the front: the `1` stops fuses), is not enough:
`2 1 2 1 3_0 3 5 1 1_0 1$` is doomed.

**Each halting route goes through a collision that the reachable tails never show.** A *law instance* is the front
pattern a law of "The round trip as a recursion" is applied to: slot, class of the group and class of the next token
(sizes 1 to 4 exact, mod 4 above), counting the nested round trips of doubles. On the first 1,000,000 tails of the
search, G uses 213 law instances (211 for the other table), and the laws give exactly G on every one of them
(`collisions.py census`). Every halting path of the doomed left sides above (4,148 of them for this table) applies a
law instance outside that list (`collisions.py routes 2`, `routes 3`), and the first one on the path is always a
collision of two particles:

| collision | what it makes |
|---|---|
| an even group meets a `3_0` | an even group touching the next one (`2_0`, the one case the laws do not cover) |
| `3_0 1 3_0` | `1_5 3_0` |
| `3_0` meets `3_0` | `3_0 3_0` in a first slot |
| `e 1 e 1 3_0` | `3_2 3_0` in a second slot, which makes a fresh `1_0` far from the end, then `3_2 1_0` |
| an even group meets `3_2` | `e 3_2` in a first slot |

The tables differ here: for 1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE--- (the table of `8 1 2$`), the first collision
(even group meets `3_0`) does not lead to a halt, so none of the 95,256 two-particle left sides is doomed and only
277 of the 162,000 three-particle ones are (all through the other collisions).

So the bulk-side lemma can be stated as a list of collisions that never happen away from the end: no even group
reaches a `3_0` (through a fuse or by payouts), no `3_0` reaches a `3_0`, and the `3_2 3_0` that makes a `1_0`
only forms at the end. Proving it still needs an invariant: a sound abstraction that keeps the particles exact and
lets every stretch of odd groups be anything (nonempty), with the last 3 to 5 tokens exact, finds no halt in 15
abstract round trips but keeps growing by a factor of about 1.5 per round trip, and starts to produce even groups
touching the next group at round trip 12 to 16 (project notes `rule102-endlayer/bulk-rule/NOTES.md`).

## Abstract tail graphs do not close (9 December 2026, `c/absg2.c`)

An attempt to turn the collision picture into a finite invariant: the least fixpoint of the end-layer laws over a
graph of abstract tails, for every parity input. A node stands for all tails with the same key: the first F and last R
class tokens (sizes 1 to 4 exact, larger sizes mod 4). Runs of regular odd groups away from the end merge into one
symbol `S_q`, where q records chosen XOR parities of the run's letters (s = 1, c = 0 for the odd group 2k+1 = s c^k).
`c/absg2.c` is a C port of the Python prototype and gives identical counts on it; it checkpoints for `longrun`.
A fixpoint with no halt would be a checkable certificate. None was found:

- With a free stretch (q empty), false halts appear at keys (2,4) and (2,5) (`4 1_0 ..` in a first slot). This is the
  same leak as the arbitrary-sea searches above.
- With q = letter count mod 2 plus the carry now and after one more sweep (`DFAMASK=7`), the false halts disappear at
  (2,4) and (2,5). So the slot parity carried through the stretches is the information the invariant needs. Smaller keys
  ((1,3), (1,4), (1,5), (2,3)) still halt falsely.
- The (2,5) graph does not close: nodes roughly double each round (293,000 at round 13, against 7,060 distinct (2,5)
  keys among 1,000,000 real tails of `1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---`), and the double law G(G(y)) makes
  evaluation quadratic in the set sizes. The fuse and pair flags (`DFAMASK=63`) add junk shapes outside the laws'
  domain.

So stretches have to be tracked by their XOR structure, not by any finite summary of fronts and ends.

## Halting reduced to the right end (`lean/EndReduce.lean`, 14 December 2026)

**Update, 26 December 2026: `EndSafe` is false** (section "The right end can halt" below), so this reduction cannot decide the
machines.

A proved reduction, kernel only, of the halting question to one statement about the right end of the tape
(`EndSafe`), in which the whole rest of the tape is replaced by one free bit per round trip. This turns the "one named
piece missing" of `ONE_LEMMA_AWAY.md` into a precise statement with a proved reduction, for this machine and the two
other machines of the trio, 1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- (this table started in another state) and
1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- (the same tapes at another pace). All three files are written by
`py/endreduce.py write`.

**Checkpoints.** `K w u`: the left end `0^inf 1 1`, then the *bulk*, a word `w` of the 4-cell letters s = `0111`,
c = `1111`, then the head in B on a `0`, then cells `u` and blank tape. The bulk keeps its length for ever (the run is
at `K [s, s] u0` with `u0 = 1 0 1 1` at step 137); everything else, including all the regular groups the right end
emits, is in `u`.

**One round trip** (`round`), for any bulk of two or more letters:

- the leftward sweep is letter by letter: s becomes `0 0 1 0`, c becomes `1 0 1 0` (`lsweep`, 6 and 8 steps);
- the turn at the left end and the first two letters are one rule (`start`), and the rightward sweep is one rule per
  letter and state (`mstep`, four cases): the state is E when the running XOR (with carry `true`) is s and A when it
  is c; the letter just behind the head is always written as s first, and changed to c by the next letter when the
  state is A (`msweep`);
- the head arrives at `1 0 u` in E or A with the bulk's last letter pending (`0111` on its left). The *visit* to the
  right end, `Visit u c u'`, is `TM.MR.lrun` on the window (pending letter | `1 0 u` and some blank cells): a bounded
  run that never looks left of the pending letter. It must leave on the left in C with the pending letter's image in
  front (`0 0 0 1 0 u'` after E, `0 1 0 1 0 u'` after A).

That exit is one step into the leftward sweep of the next round trip, one letter in (`back`): so the next checkpoint
is `K o u'`, with the new bulk `o` of the same length (it is the running XOR of `w`, which the proof does not need).
That checkpoint is not itself on the run, but the run passes the configuration 7 or 9 steps after it, which is enough
(`never_of_meet`).

**What is left.** `Reach` is the set of right ends reachable from `u0` when the bit of every round trip (the state in
which the head arrives) is free; `EndSafe` says that every `u` in `Reach` makes a `Visit` in both states, and
`endSafe_never_halts : EndSafe → ¬ HaltsFromBlank`. A visit is the machine itself on a finite window, so `EndSafe` is
the end-layer model of "The right-end layer" above, run without moving the leading pairs of odd groups into the bulk
(the tails there are the ends of the `u` here) and with the bit free. A proof of it would have decided all three
machines; it is now refuted. The evidence at the time: the checkpoints agree with the real runs for the first 300 round trips of each machine
(`endreduce.py check 300`), every visit had the required form on 30,001 model tails in both states, and on 20 walks
of 500 round trips with random bits per machine (10,000 visits each, right ends up to about 2,050 cells, `endreduce.py walk 20 500 7`), together with the 1,500,000 tails
of `endlaws.py bfs` above. `c/endwalk.c` runs the same walks in C (it gives the same right end as `endreduce.py` after
400 visits on a dumped bit sequence): 30 walks of 6,000 round trips per machine, 540,000 visits in all, right ends up
to about 24,000 cells, no halt and no visit of the wrong form (`endwalk MACHINE EAC D 1011 30 6000 2`, with `BCE A
10100101 30 6000 3` and `4` for the two other machines).

**`EndSafe` cannot rule out `1 D>1` of the G08 pair.** The G08 machines 1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE and
1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE halt together if either run avoids `1 D>1` (their `lean/D1Tie.lean`). They
are this table mirrored, so in the trio's orientation the configuration is D (A in the two other machines) reading
a 1 with a 1 on its right. The right-end system with free bits reaches it: `endwalk` finds it in 1 of 180,000 visits
of this machine (round trip 2,823 of a walk) and in 3 of 180,000 of 1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---, and the
real runs of 1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- and 1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- reach it at
the right end at steps 307,395,491 and 320,502,323 (`...1 1 0 1 A>1 1 0^inf` in the first; this machine's run does not in its
first 10^9 steps). So a proof of `EndSafe`, which allows every bit sequence, says nothing about `1 D>1`; for the
G08 pair it would have to use the bits their own bulk actually delivers.

The `pdsexit` route of brainstorm-50-dec14 item 13 (a pushdown run with the bulk as an opaque stack) is what this
does without the tool: the visit is a window run whose only unknown is the bit, so no pushdown abstraction is needed
for the reduction. For `EndSafe` itself a pushdown or regular abstraction would have to keep the right end exact, and
the attempts above show that finite abstractions of it either leak or do not close.

## The right end can halt (26 December 2026)

`EndSafe` is **false**: there is a bit sequence from the bulk that makes the right end halt. So the proof planned in the
sections above (a closed set of right ends, for every bit sequence) cannot exist, for any of the six machines. The question
from blank tape stays open, and it now depends on what the bulk delivers.

**The halt.** From the tail `2$` the 93 bits in `py/endhalt.py` lead to the tail `1 3_2 1_0 2 3 1 5 2$`, whose next round trip
halts. `endhalt.py check` runs them with `endlayer.py` for all six machines: the same 93 round trips and the same halt in each.
`c/endbeam.cpp`, a separate program, found them by beam search and finds other halts, after 93 to 95 bits, from other seeds.
The searches by breadth had stopped at 46 to 55 bits (up to 13,200,000 tails).

**A whole tape that halts.** The bits are the running XOR of a bulk, so a bulk that delivers them can be written down.
The checkpoint `K bulk u0`, with the left end and the right end that the run from blank tape has at its checkpoint
`K [s, s] u0` and only a longer bulk in between, halts:

| machine | letters in the bulk | halts after |
|---|---|---|
| 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB--- | 95 | 341,962 steps |
| 1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- | 92 | 336,549 steps |
| 1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- | 92 | 351,373 steps |

`lean/EndHalt.lean`, in the folders of these three machines, proves `not_endSafe : ¬ EndSafe` (kernel: propext, Quot.sound) and
`halts_with_bulk`, the halt of the machine from that tape (`native_decide`).

**What the right end is made of.** Between the front and the last group the tail is a word over two letters and a few
defects (observed on the tails of the searches, not proved). Letters `s = 0010`, `c = 1010`; a letter keeps the running XOR of
its inputs (E changes it, A does not) and hands its new value on. Defects:

| defect | cells | lag |
|---|---|---|
| D | `10` | 2 cells |
| T | `101` | 3 cells |
| d | `00` | 2 cells |
| t | `001` | 3 cells |

D stays on input A. On input E, `D c^k s` becomes `s^(k+1) T` and hands nothing on. T moves right through the letters and
becomes a D again. Two T next to each other make `s t`, and with a `t` behind it `D c^j t 1` halts on input E, and
`T (c x)^i t 1` on input A. So a halt needs three defects close together away from the end, which is why short searches do not
meet it.

**How often.** With fair random bits the tail comes back to `2$` about once in 11.5 round trips. By multilevel splitting
(`longend rate` of `c/longend.cpp`, a heuristic estimate; it agrees with the counts of 6.0·10^9 excursions with random bits), about one
such excursion in 6·10^8 brings three defects close together (score 9 or less), and none of 100,000,000 continuations from
there halted. So a halt is rarer than about one in 10^16 excursions. The machine makes its n-th round trip near step 11.6 n^2, so
if the real bits behave like fair ones, a halt would come after more than about 10^35 steps, though the chance per excursion does not
shrink and a halt would come in the end. (The first version of this estimate, of 26 December, skipped excursions that jump over a
level and put the close approaches at one in 10^11.) The next section compares the real bits with fair ones.

**Consequences.** What could still prove that the run never halts is a property of the bits that this bulk delivers, a
rule-102 question about the whole history of the tape. The theorem `EndSafe → ¬ HaltsFromBlank` stays true and is now empty.

## The runs to 3·10^21 steps (27 December 2026, `c/longend.cpp`, `py/longend.py`)

**No halt in the first 17,179,869,384 round trips of any of the six machines, about 3.4·10^21 steps** (trusted computation).

**The state.** At a return to the left end the whole tape is one letter s, a word of letters and the tail. A round trip replaces the
word by its running XOR and the tail by its image, and the word's parity is the tail's next bit. This is the complete run,
not a sample of it.

**The jump.** As a power series the running XOR `v` of the word is divided by `1+x` in every round trip, and
`(1+x)^(2^k) = 1+x^(2^k)` over GF(2). So all that an old word sends to the right end in the next N = 2^k round trips is
fixed by the last N letters of `v/(1+x^N)`, and a block of N round trips splits into two blocks of N/2 with an XOR of two halves in between.
The cost is O(N log N / 64) word operations and one table lookup per round trip for the tail: 2^34 round trips take 5.5 minutes
and 9.5 GB on one core.

**Checks.** `longend.py check 14` (and 15): after 16,384 (32,768) more round trips from round trip 200, the whole tape, every letter of the word and
the tail, is that of the machine simulated step by step, for all six machines, at steps 3.1·10^9 to 3.3·10^9 (1.2·10^10 to
1.3·10^10). The program agrees with itself run one round trip at a time (`longend naive`).

The six runs are six different runs: machines 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB--- and 1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---, which have the same tapes at the start, part
when the tail `1 3_0 2_0 1$` first comes up, the only one met on which the two tables differ.

**The real bits against fair ones.** An excursion is the time between two visits of the tail `2$`; its closest approach is
the smallest `score` (`c/endbeam.cpp`: small when three defects are close together; the halting path of 93 bits reaches 5).

| closest approach at most | six runs, 8,951,373,150 excursions | scaled from random bits, 5,967,268,929 excursions |
|---|---|---|
| 30 | 55,255,188 | 55,296,000 |
| 20 | 24,251,600 | 24,243,500 |
| 17 | 5,640,096 | 5,632,700 |
| 16 | 2,791,033 | 2,785,200 |
| 15 | 24,542 | 24,868 |
| 13 | 338 | 374 |
| 11 | 64 | 51 |
| 9 | 24 | 13.5 |

Excursions last 11.515 round trips on average in both. So as far as these counts can tell, the bulk feeds the right end with fair coin
flips: nothing in the run keeps the defects apart. This supports the reading that the machines halt in the end, far beyond
any computation; it proves nothing.

## Whole round trips in Lean (27 December 2026, `lean/EndRun.lean`, `lean/BoundRun.lean`, `py/endrun.py`)

**No halt in the first 4.9·10^12 steps (Lean with `native_decide`, 10^6 round trips).**

`lean/EndRun.lean` (kernel only) is a checked simulator of whole round trips, built on the checkpoints `K w u` of
`lean/EndReduce.lean`. There the bulk `w` stays two letters long and everything else goes into the right end `u`. Here, at every
round trip, the letter images at the front of `u` (cells `b 0 1 0`) are moved into the bulk (`round2`): the rightward sweep
crosses them by `msweep` just as it crosses the bulk, so only the rest of `u`, a few tens of cells, is run cell by cell
(`MR.lrun`). The bulk is one number whose bits are the letters, and the next bulk is the complement of the running XOR of
the old bulk followed by the moved letters, computed with shifts by 1, 2, 4, ... and XOR (`pxd_spec`, `nb_eq`). `go`
adds up a lower bound on the steps of each round trip (10 per letter of the bulk, plus the steps of the visit; the true
count is about 23 per letter), and `go_sound` and `no_halt_of_go` turn a run that checks out into "no halt in that many
steps".

`lean/BoundRun.lean` runs `go` for 10^6 round trips from the first checkpoint with compiled code (`lean/check_big.sh`,
about 11 minutes): the step sum is 4,919,437,043,796 for this machine and 4,922,097,095,628 for the other, the bulk ends
with about 10^6 letters, and the right end that is run cell by cell never has more than 56 cells (`py/endrun.py proto`
gives the same run in Python). The same files, written by `py/endrun.py write`, are in the folders of
1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB--- and 1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---, and also of
1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- (step sum 4,922,632,427,510) and 1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---
(4,919,420,735,426), whose right end run cell by cell reaches 71 cells. The two mirrored machines 1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE and
1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE get it through their mirror: their run is the run of the table of
1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- (1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---) started in F, so `py/endreduce.py write` and
`py/endrun.py write` write `EndReduce.lean` and `EndRun.lean` for that start into their copy folders `lean/P<id>/`, and
their `lean/BoundRun.lean` carries the run of 10^6 round trips back through the mirror (step sums 4,914,828,324,724 and
4,916,235,846,676). For the second,
`py/endreduce.py write` now writes its `lean/EndReduce.lean` too (states C, D, E, exit state A).

The jump over 2^k round trips that took the trusted run to 3·10^21 steps is not in Lean. It would need the identity
(1+x)^(2^k) = 1+x^(2^k) over GF(2) for the bulk, with the letters the right end adds during the jump. The cost here is
about N/64·log N word operations for a round trip with a bulk of N letters, so the time grows a bit faster than the
square of the number of round trips.

## Halting

F1 is the only halting transition; F is entered only by B1 (write 0, move right), so the machine halts exactly when B reads a 1 followed by a
1. In the first 10^9 steps F is entered 117,032,159 times and reads 0 every time.

## Sweep rules (`lean/Rules.lean`)

Generated by `py/rules.py` with `tools/py/bbtools/symtm.py`; every rule holds for all values of `n` and every tape `L`, `R`, with the exact step count. `S>` is the head in state S on the next cell, `(w)^n` is n copies of w, `0^inf` is blank tape.

| rule | from | to | steps |
|---|---|---|---|
| `left_pairs` | `L (11)^n B> 0 R` | `L B> 0 (10)^n R` | 4 · n |
| `left_pairs_C` | `L (11)^n C> 1 R` | `L C> 1 (01)^n R` | 4 · n |
| `right_C` | `L C> (001)^n R` | `L (110)^n C> R` | 3 · n |
| `right_D` | `L D> (010)^n R` | `L (101)^n D> R` | 3 · n |
| `right_E` | `L E> (100)^n R` | `L (011)^n E> R` | 3 · n |
| `block_end` | `L 0 1 1 1 B> 0 R` | `L B> 0 0 0 1 0 R` | 6 |
| `right_end` | `L 0 D> 0^inf` | `L B> 0 0 0 1 0 0^inf` | 9 |
| `right_end_A` | `L 0 A> 0^inf` | `L B> 0 0 0 0^inf` | 3 |
| `left_end` | `0^inf C> 0 0 1 R` | `0^inf 1 1 0 C> R` | 3 |
| `ones` | `L D> 1^n R` | `L (1)^n D> R` | n |

## Status

Open. Lean, kernel only: the halting configurations (`step_none_iff`), no halt in 10,000 steps (`lean/Blank.lean`), the sweep rules (`lean/Rules.lean`), the round trip on the bulk as a running XOR (`lean/Sweep.lean`, `lean/Bulk.lean`), the sweep at the defects of the right-end layer and its halting pattern (`lean/EndRules.lean`). Lean with `native_decide`: no halt in 10^7 steps (`lean/Blank.lean`) and in 4.9·10^12 steps (whole round trips, `lean/BoundRun.lean`). C: no halt in 10^10 steps (`tools/c/tmrun.c`). Observed: the unary-list structure; the blocks of 4k+3 ones.

**For later.** The right-end layer is decoded as a machine of its own fed one parity bit per round trip (section "The right-end layer"); no halt in 100,000 of its tails reached under every parity input. But 93 chosen bits do make it halt (section "The right end can halt"), so no invariant of the tails for every bit sequence exists. What is left is a property of the bits the real bulk delivers, and the runs to 3·10^21 steps show no such property: the bits look like fair coins.

## First look

Growth class **sqrt/sqrt** (left: sqrt, exponent 0.496; right: sqrt,
exponent 0.503). After 1,000,000,000 steps: 36,588 cells visited (6,817 left of the
start, 20,161 right), 21,207 ones.

- left, step 972,061,182: `C>0 0 1 0^3 1 0^3 1 0 1 0 1 0^3 1 0^3 1 0^3 1 0^3 1 0 1 0 1 0^3 1 0 1 0 1 0 1 0 1 0^3 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^3 1 0^3 1 0 1 0 1 0 1 0 1 0^3 1 0 1 0 1 0^3 1 0^3 1 0 1 0 1 0^3 1 0 1 0 1 0 1 0 1 0 1 0 1 0^3 1 0^3 1 0 1 0 1 0^3 1 0^3 1 0 1 0 1 0^3 1 0 1 0 1 0 1 0 1 0^3 1 0 1 0 1 0^3 1 0 1 0 `
- left, step 987,812,176: `C>0 0 1 0^3 1 0 1 0 1 0^3 1 0^3 1 0 1 0 1 0 1 0 1 0^3 1 0^3 1 0^3 1 0 1 0 1 0^3 1 0 1 0 1 0 1 0 1 0^3 1 0^3 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^3 1 0 1 0 1 0^3 1 0^3 1 0 1 0 1 0^3 1 0 1 0 1 0^3 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^3 1 0 1 0 1 0^3 1 0 1 0 1 0^3 1 0^3 1 `
- right, step 976,869,914: `1^10 0 1^3 0 1^19 0 1^3 0 1^3 0 1^7 0 1^11 0 1^7 0 1^3 0 1^3 0 1^7 0 1^3 0 1^11 0 1^11 0 1^7 0 1^11 0 1^3 0 1^7 0 1^3 0 1^3 0 1^7 0 1^11 0 1^3 0 1^3 0 1^3 0 1^11 0 1^7 0 1^11 0 1^3 0 1^3 0 1^11 0 1^3 0 1^15 0 1^3 0 1^7 0 1^3 0 1^11 0 1^3 0 1^3 0 1^7 0 1^7 0 1^3 0 1^3 0 1^3 0 1^7 0 1^27 0 1^3 0 1^3 0`
- right, step 992,885,655: `1^2 0 1^7 0 1^3 0 1^11 0 1^19 0 1^7 0 1^7 0 1^3 0 1^7 0 1^15 0 1^3 0 1^3 0 1^7 0 1^7 0 1^3 0 1^27 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^27 0 1^3 0 1^15 0 1^19 0 1^27 0 1^7 0 1^3 0 1^3 0 1^11 0 1^3 0 1^7 0 1^7 0 1^3 0 1^3 0 1^15 0 1^15 0 1^11 0 1^3 0 1^3 0 1^7 0 1^27 0 1^3 0 1^3 0 1^7 0 1^7 0 1^23 `

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 24, history 2 up to width 24, history 3 up to width 24, LRU history up to width 7 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: A with 0 under the head, 1 right, 1 two right; F with 1 left, 0 under the head.

## Pages

- [`pages/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/explainer.html`](../../pages/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/explainer.html)
- [`pages/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/proof-status.html`](../../pages/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/lean/check.sh
python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/rules.py | diff - holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/lean/Rules.lean
python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/ca.py | diff - holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/lean/Sweep.lean
python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/ca_check.py 200000000
holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/lean/check_big.sh   # BoundRun.lean, compiled code, about 11 minutes
```

## 10^18 steps (27 December 2026, `lean/ParityRun.lean`, `lean/ParityFar.lean`)

Lean proves that the first 10^18 steps have no halt: `blank_runs_1e18` in `lean/ParityFar.lean` (`lean/check_far.sh`, compiled code,
about 5 minutes), and `blank_runs_1e13` in `lean/ParityRun.lean`, which `lean/check.sh` checks. The five other machines with these tapes have the
same theorem from the same library file, `tools/lean/TM/ParitySweep.lean`. The C++ run to 3·10^21 steps above goes further, but is trusted, not proved.

**The rule.** From step 17,233 on, the tape at the start of a round trip is: fixed left end, a row of 4-cell letters, zone. Write the
letters as a number `u`, the one nearest to the fixed end in the lowest bit, with a 1 below them for the fixed end itself. One
round trip makes the letters `u / (1 + z)` over GF(2), their running XOR, and gives the last bit of it to the zone. The zone
changes, appends 0 or more letters, and never takes one away.

**Many round trips at once.** `2^k` round trips make `u / (1 + z^(2^k))`, plus the appended letters: `log n` shifts and XORs. The bits
that the zone gets meanwhile depend only on the top `2^k` bits of that quotient, by a recursion (`rec_ok`): with `J = 2^(k-1)` and
the top bits cut into halves `lo` and `hi`, the first `J` round trips are the same problem for `lo XOR hi`; the letters appended in
them go on top of `hi`, and dividing that by `1 + z^J` gives the bits for the other `J`.

**The zones.** The moves of the zone are in a table. A search builds it (all zones within 26 round trips of the first, then those that
the run asks for), and Lean checks each move by running the machine on the zone alone. A missing or wrong move would make the run
fail; it did not.

**What this does not do.** It is a bound, not a step towards an answer. The right end can halt (see above), after 93 bits that the
bulk has not delivered in 4.5·10^8 round trips.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE`](../1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE/README.md): rename A→F, B→B, C→C, D→D, E→E, F→A and exchange left and right; it is this table started in state F, in a mirror
- [`1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---`](../1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---/README.md): rename A→C, B→D, C→E, D→A, E→B, F→F; it is this table started in state D

**Same tapes at another pace (observed, not proved).** Leave the states aside and compare only the tape and the place of the head. Then a large part of the first 10^7 configurations of this machine are configurations of the machines below, in the same order and up to the end of the run. The steps at which they occur differ, the tables are not renamings of each other, and equal tapes with different states may be continued differently, so this does not tie the halting questions together.

- [`1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---`](../1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---/README.md): 9,589,851 configurations, the last at step 9,589,854 here and step 10,000,000 there

<!-- end of related machines -->

## Exact long run (stack family "halving", December 2026)

`c/chunkrun.c` runs the machine exactly with 16-cell chunks whose transitions (state, entry side, content) are
computed once by single steps and memoised: about 1.5·10^9 steps a second, ten times `tools/c/tmrun.c`. It agrees
with its own single-step mode (`PLAIN=1`, same tape hash after 1,234,567,891 steps) on this machine and the seven
other sweeping machines of the family. **No halt in the first 180,000,000,004 steps** (trusted; 265,894 ones,
tape hash 6ae95abaea5898fd). The run is registered as the longrun job `1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB----chunkrun-1e13` (to 10^13 steps, checkpointed;
`python3 /mnt/project-files/tools/longrun/longrun.py run 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB----chunkrun-1e13 --who ...`).

```sh
gcc -O2 -o chunkrun holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/c/chunkrun.c && ./chunkrun 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB--- 180000000004 1e10
```

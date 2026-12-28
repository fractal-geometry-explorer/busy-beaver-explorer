# 1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA

bbchallenge id 176216. One of the six-state holdouts whose halting from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LD |
| B | 0LC | 1RC |
| C | 1RA | 1RD |
| D | 1LE | 0RB |
| E | --- | 1LF |
| F | 0LC | 0LA |

Three zones, and phases that grow by about 4/3. Seven sweeps over the left zone are proved in Lean for all sizes; the
phase structure is read off simulation.

## What it does

Read from the left end, the tape is `0 0 (0 1^5)^a [gadget] 0 1^15 (0 1^11)^b [tail]`. The gadget is a few blocks of
length 5…17 and the tail a few odd blocks.

- **Visits.** The head walks from the left end to the gadget and back. On each walk it crosses the run of short
  blocks several times and re-encodes it: pairs `011111011111` become `101011011011`, then other 12-cell words, and
  finally pairs again. These crossings are the seven shift rules in `lean/Rules.lean`.
- **One period.** Every 12 visits (counted when the head is in state C at the left end) the gadget is back in the same
  shape, a has grown by 16 and b has shrunk by 6: three long blocks become eight short ones. `bbtools.cycles` (block
  size 12) proves these cycles symbolically, but each needs about 1 MB of Lean, so they are not kept.
- **Phase change.** When the long run is used up, the short run is folded into about half as many long blocks and a
  new tail is written. A new phase then starts with a = 9. The values of b at the start of each phase are 24, 33, 53,
  78, 111, 143, 196, 269, 374, 500, 661, 900, 1197, 1604, 2147, 2868, 3834 and 5113, the last at step 2,251,904,944. A
  phase ends with about 8b/3 short blocks and the next one starts with about half of that, a ratio of about 4/3; the
  offsets and the tail differ from phase to phase.

A phase costs about the square of the tape length, which gives the sqrt growth on the left; the right end hardly moves.

## Six short rules, and why the middle of the tape never halts (28 December 2026)

Two kinds of moments describe the whole machine. X, Y, Z are whatever lies to the left, [q> is the head on the next cell.

- **Anchor:** the head is in D on the 0 in front of a run of ones. The end of the tape to its left decides:

      Y 011  [D> 0   ->   Y 1   [D> 0 11           Z 1111 [D> 0   ->   Z 010 [B> 11
      Z 0111 [D> 0   ->   Z     [D> 0 1 0 11       Z 001  [D> 0   ->   Z 11  [B> 11
      Z 101  [D> 0   ->   Z 1   [D> 0 11           X 0    [D> 0   halts

- **Sweep:** the head is in B on the first cell of a run of m ones. Three ones become `110`, again and again. Then, with m modulo 3:
  rest 0: the last three ones and the gap become `1111`, and the next run is swept; rest 1: `1` and the gap become `10`, and the
  next run is swept; rest 2: the head stops at the gap, which is an anchor. At the last run: `1111`, `111` or `11`, then an anchor
  with nothing to its right.

So a visit to the left end is a game on two lists, and a halt is an anchor with a 0 just left of the head. `lean/Pairs.lean` proves
each rule for every tape around it, and `c/short_rules.cpp` compares the rules with the machine (300 random lists, 89,348 rules).

**Cut the tape left of the head into pairs of cells.** An anchor looks at one or two pairs, a halt needs `10` as the last pair,
and as long as all runs are odd every rule respects the cut. Call the tape *good* if no pair is `00` and every `10` is followed by `11` and then by `01`.
A sweep writes `10 11 01 10 11 01 ...`, so it writes good pairs. An anchor takes pairs away, merges `10 11` into `11`,
or turns `11 11` into `01` and starts a sweep.
Hence (`never_halts` in `lean/Pairs.lean`, kernel only):

> If the left half is good and the right half is an endless row of odd runs of length at least 3, the machine never halts.

This holds for every such tape, without any limit on lengths. It has no blank ends, so it does not decide the machine. For the real run it says that
a halt can only come from the two ends: the few pairs at the left end, or the last run. The last run has even length, so passing it can
shift the cut by one cell. With the shifted cut the good pairs no longer protect against a halt, until a new sweep has written new ones.

**Longer lists.** With the short rules one visit is quick to follow. `c/short_rules.cpp` runs it from every list (next section) of
at most 106 cells, 825,604,415 of them. Only the same five halt.

**What is missing.** All five halts happen in the same way: the cut is shifted at the last run, and the head then goes left through the whole
tape without a sweep that ends the shift. A proof has to show that this does not happen for longer lists. Searches with the left half exact and the
right half known by its first 1 to 7 runs, a lower bound on the rest (up to 60 cells), and whether the rest is all runs of 1 modulo 3, or all sevens,
still report a halt that does not happen. After a long trip to the left they no longer know what the head wrote on the right,
and so allow a right half that begins the next long trip at once.

## What a halt away from the left end needs (28 December 2026)

This follows the shifted cut of the section above away from the left end. A halt is an anchor with a 0 just left of the head. After four of the five anchor
rules, and after every sweep that ends in an anchor, there is a 1 there. Only the rule `0111` can uncover a 0, so a halt needs the word `00111` at the end
of the left half. Start with no `00` in the left half. Then (by hand, from the rules):

1. `00` is written only by the rule `1111` after a 0: `0 1111` becomes `0 010`, a *double zero* followed by `10`.
2. The rule `001` removes a double zero again. It leaves `00 11` only from `00 1001`, that is, from `0010 010`, which is written from `0010 1111`.
3. So a halt needs the word `0010 1111` at an anchor: a double zero right after an older one.

**It was never seen.** `c/double_zeros.cpp` follows one visit from random lists of up to 61 blocks: 312,790,472 lists, 219,297,102 double zeros away
from the left end. None stood on `0010`, `0010 110` or `0010 110 110`, and only the five known lists halted, all at the left end itself. What stands to the
right just after a double zero is very limited: a last run 2 (65%) or 12 (12%), or a run of 7 (in 23%), rarely 5 or 9. With the next two
runs there are 31 patterns in all. The left half is limited too: away from the end it has only 734 different words of 16 cells, the same for lists
up to 56 and up to 64 cells.

**Not proved.** With a wall in place of the left end and any list to the right, these searches do not show it:

- the left half exact, the right half by its first 1 to 6 runs, with rows of the same run shortened or a lower bound on the rest: they report a halt that does not happen;
- the nearest K cells on the left with the nearest J runs on the right: K = 8, 12, 16 with J = 2 or 3 report such a halt; K = 16 with J = 6, K = 24
  with J = 4 and K = 28 with J = 3 were still growing at 4 to 9 million configurations.

A proof would leave only the left end: there the blank tape itself is the double zero, so the words above occur there, and the five halts come from them.

## Double zeros as walls (28 December 2026)

A reformulation of the open question away from the left end. Observed and argued by hand, not proved in Lean.

Write both halves as run lengths: closed runs of ones on the left, then the *tail* that touches the head; runs of ones on the right, all odd except the last one.
Let m be the next run on the right. The short rules become:

- **tail 4 or more** (t): it splits into t-4, 1 and an empty tail, and the head sweeps m+2 ones. t = 4 writes a double zero;
- **tail 3, 2, 1:** the tail goes, the run below it becomes the tail, one longer if the tail was 2, and m grows by 2. After tail 3 a new run of a single 1 is put in front of it;
- **tail 1 on a double zero:** both go, the run below grows by 2, and a sweep of m+2 follows.

**A call.** What happens after a split does not depend on anything left of the new 1 until the head comes back to it with a tail of 1, 2 or 3. So it is a call that takes
the right half and returns a tail and a new right half. A halt away from the left end needs a call after a double zero whose first run ends as a tail of exactly 4.
Call that *unsafe*. The first run is 2 as soon as m is not 1. To become a tail of 4, a double zero has to be written directly over it first, and removed again. So it is enough to show

1. from m = 0 or m of at least 2 no call is unsafe, for any list on the right;
2. a new double zero never has m = 1.

**Both hold in every test** (`c/calls.cpp`, whose game agrees with the machine on 300 random lists):

- 77,276,221 calls from random lists of up to 30 runs: none unsafe, no halt. At the 13.8 million new double zeros m was 0, 3, 5, 7 or 10, never 1;
- all lists of at most 72 cells with odd runs of at least 5: with first run 7, 1,106,981 calls, of which only 54 wrote a double zero over the first run; with first run 5, 1,692,522 calls, none did.
  With first run 7 the lists that do are few and have no plain pattern, such as (7,5,16), (7,7,5,10) and (7,5,15,9,5,9,12).

A useful fact for a proof: modulo 4, a run on the left changes only when a tail of 2 above it is removed, and then by 1.

**Not proved.** A sweep stops at the first run of length 2 modulo 3, so the number of such runs on the right says how far the last run is. A search with the left half exact and the right
half known by its first J runs, by that number up to K, and by its last run still reports an unsafe call that does not happen, for (J,K) = (1,1), (1,3), (1,6), (1,12), (2,2), (2,4), (2,8) and (3,3).
In the false runs the head passes the last run several times in a row, which needs a right half freshly written without such stopping runs. What a trip to the left writes there is the information still missing.

## Exactly five halting lists up to 72 cells (25 December 2026)

A narrower set than class V (see "A class of tapes the machine stays in"): look only at the visits where the head is in state F on a
fresh blank. There the tape is a *list*

    0^inf F>0 1^k1 0 1^k2 0 ... 1^kn 0^inf      k1 .. k(n-1) odd and at least 5, kn even and at least 2

(the first visits of the run from blank tape are lists too, with one or two blocks). This describes every gadget and
every tail at once. `c/lists.cpp` runs the machine from every list of at most 72 cells (1,243,523 of them) until the next
visit to the left end:

- the result is again a list, except for five lists from which the machine halts first:
  (15,4), (13,7,2), (7,18), (13,12) and (15,13,13,6);
- none of the five is the result of a visit from another list. A visit adds cells, so only shorter lists had to be tried.

So the lists other than these five look like a closed set without a halt. **If that holds for all lengths, this machine
never halts, and neither does `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB`,** which has the same table and another start.
This is not proved. Automata that see only a bounded number of blocks next to the head are too coarse: with 2 to 12 blocks
on each side they either report a halt that does not happen or grow past 30 million configurations.

**Where the danger sits.** Within a visit the head can reach fresh cells at the left end several times before it arrives in
F. The five halts pass through a stage where the head is in C and the list starts with a block of 3. From such 3-lists
halts are common, and up to 70 cells they are of the form 3 7..7 5 e or 3 7..7 5 5 7..7 followed by a short ending. No
list tried reaches one of those, except the five.

## A smaller set that also seems closed (25 December 2026)

`c/closed_set.cpp` tests a set of lists described by their beginning only: at least 98 blocks of five, or one of 77 fixed
fronts (the images of `9 5 11 9 5 9 5 7, 11^41` until 108 fives have formed), followed by any list. The precise condition
for 98 to 107 fives is in the program. Of 52 million random moves from lists in the set, none left it and none halted, and the
real run was in the set at every visit to the left end after step 256,743 (up to step 6*10^7). With a limit of 90 fives
instead of 98 the set is not closed: 8 of 39 million random moves left it, none by a halt, because a front came out with 38
blocks of eleven where 39 are needed. This is a random test, not a proof.

Behind many fives, a list uses up a few of them before a full pass turns them into elevens. The net loss was at most 9
in about 1 million lists, most of them found by a search that looks for large losses. A proof of such a bound, and that no halt occurs
meanwhile, is what is missing.

**Searches that did not close.** Half tapes described by their nearest 20 to 40 cells on the left and 16 to 30 on the right,
with periodic stretches of 24 cells or more shortened, reach a halt that does not happen, for all 14 window sizes that
finished (1 to 84 million configurations). A search for a pair of automata guided by counterexamples was still growing at
about 3,500 left states, 10,700 right states and 48 million configurations.

## Behind many fives, only the rest of the list counts (27 December 2026)

Take a list `5^n X`, where X does not start with 5. `c/fives.cpp` compares one visit for eight values of n in a row, for
random lists X with up to 17 blocks of up to 31 cells, 850,000 lists in all, with n between 13 and 47. For n of 16 and more
no visit halted, and every visit ended in one of two ways:

- **plain:** `5^(n+g) X'`, with g at least -9;
- **reset:** `9 5 11 9 5 9 5 7, 11^M, Y` with 2M = n + c, and c between -15 and -1.

X', g, Y and c were the same for all n of the same parity, without exception. So once there are enough fives, a visit is a
map on X alone (one map for each parity of n), and the number of fives is a counter that is only added to. This is why the
phase map above depends on the tail and on a remainder of M. (From n = 13, 27 lists gave another kind of result, and g = -10
came up twice: 13 fives are too few.) A proof that this map is defined for every X would do most of the work for this machine.
Random tests, not a proof.

**The left half looks simple.** At all 11.3 million places where the tape left of the head had two zeros in a row, more than
20 fives in from the left end, with at least 7 more cells before the head, `1011011` followed. Sorted by which right halves
make the machine halt, the left halves that occur in such runs fell into 9 to 11 classes, whether 100 or 1,000 right halves were used.

**But no closed description was found.** With the left end replaced by endless fives, all of these reported a halt that does not
happen, or were still growing when stopped:

- the left half exact, the right half known by its nearest 10 to 34 cells or its nearest 2 to 6 groups of equal blocks: halt;
- the right half exact, the left half known by its class (9 to 51 states): the closure needs steps that never occur, and no way to
  fill them in worked, with at most one extra state (searches of up to 4 seconds each);
- the same, refined automatically from each false halt: 1,300 to 4,700 left states after 40 to 60 seconds and still growing,
  also when tape patterns that real runs never show (windows of 6 or 10 cells on both sides) were ruled out first.

The reason seems to be the zigzag near the end of a reset: the head moves left with a swing that showed no fixed bound (over
300 cells at most in 3.6 million visits; each further 20 cells is about three times rarer).

## From fives to elevens: an exact rule (25 December 2026)

On its way right over a run of fives the head rolls them up, two at a time, into `110111010110`. Write

    F = 0 1^5 0 1^11 0 1^9 0 1^5 0 1^9 0 1^5 0 1^4      (55 cells)

Then for every left tape X and every right tape Y, in 346 steps,

    X 110111010110 [A>1] F Y   -->   X [A>1] F 111011111111 Y

The run stays inside the 68 cells shown, so one run proves it (`py/eleven_rule.py`). Lean proves it too, for one use and
for any number in a row (`eleven_one` and `eleven_many` in `lean/Eleven.lean`, kernel only). Each use turns two fives into one block
of eleven, and the tape behind F is never read. This explains why the fronts do not depend on what follows them.

What is missing is that the head always gets to this pattern. From 40 or 41 fives and a random list behind them, all of 1,500
runs reached it without a halt, within 77 visits to the left end and after using up at most 12 fives. Three
ways to prove it failed. A search for a pair of automata that stops at the pattern had 24,600 right classes after 39
refinements, since the number of fives used up depends on the whole list. The head goes back into the list up to its full
length in the first few steps, so a fixed number of nearby cells cannot describe it. The n-gram closure with cells that
remember their last 1 to 5 visits, started from endless rolled-up fives with any list on the right, reported a halt
that does not happen for all 18 sizes tried (2 to 16 cells on the left, 2 to 12 on the right).

## The phase map (25 December 2026)

A phase starts as `9 5 11 9 5 9 5 7, 11^M, tail`. With M = 6q + r the next one starts with M' = 8q + c; c and the new tail
depend only on r and the old tail. The other machine's page had this map first (`c/round.c` there). `c/phases.cpp`
follows it for the real run from the phase start at step 23,623: 10,000,000 phases without a halt, M about 10^1,249,374 at the
end. Each entry of the rule comes from three direct runs with M between 30 and 47 that agree; that it holds for all larger
M is not proved.

## Does it halt?

The halting transition is E0. E is entered only from D0 (`1LE`), so a halt needs D to read a 0 with a 0 to its left.
Inside a phase the 12 shapes repeat (by the computed period rule), so a halt could only come at a phase change.
Whether one ever produces that pattern is open.

## A class of tapes the machine stays in (25 December 2026)

Computed, not proved (`c/visit_class.cpp`). Look at the tape when the head is in state C on a 0 with only blanks to its
left (a *visit* to the left end). Write it as the list of block lengths r1, r2, ..., rk of
`0 0 1^r1 0 1^r2 0 ... 0 1^rk` (the head is on the first 0). Class **V**: at least two blocks, r1 odd and at least 3, every inner block odd and
at least 5, the last block of any length.

- **Both machines of this table are in V.** This run from step 37 on and the run of
  `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB` (the same table started in state C) from step 14 on: all later visits of
  the first 10^9 steps (21,079 and 20,245 visits). The first block is 5 in all but about 20 visits of each run, else 3, 7 or 9.
- **A round trip keeps V.** All 81,224 lists of V with r1 at most 17, the other blocks at most 13 and at most 6 blocks: the next visit is
  in V again, or the machine halts before it (47 lists, all with r1 = 3). One exception: `3 2` and `5 2` give the single block `14`.
- **A halt comes within two round trips or not at all.** 400,000 random lists (up to 9 blocks, lengths up to 25), each followed for
  30 round trips: 3,663 halt, all in the first round trip (r1 = 3 or 7) or the second (r1 = 13 or 15). None halts later.

So the conjecture to prove is: *the lists of V that do not halt within two round trips are closed under the round trip.*
It would show that neither machine halts. It does not depend on the phases, on the ratio 4/3 or on the tail: any list will do.
The conditions "inner blocks at least 5" and "odd" are needed: some lists that start with `5 4 4` halt.

What did not prove it (all with one side of the tape exact, as a regular language found by saturation, and the other side
summarised by a finite automaton; none closes): the nearest n cells (n up to 40); all automata with up to 4 states and samples of those with 5,
together with the nearest 1 to 12 cells; the first p and last n cells of the left side (p up to 16, n up to 20); automata learned from
which left halves make a right half halt (16,801 states and still growing). In a round trip the head sometimes turns back
after any distance, and the number of different crossing sequences keeps growing with the sample (9,754 after 81,000 lists), so a round trip is not visibly
a finite transducer. With inner blocks 5 and 7 only and a last block of at most 9 the count levels off at about 1,055.

    g++ -O2 -o visit_class holdouts/1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/c/visit_class.cpp
    ./visit_class run 1e9; ./visit_class all 13 6; ./visit_class sample 3e5 15 8 1 15; ./visit_class sample 1e5 25 5 2 60

## For later

- Prove the closed class above (one round trip from any list of V).
- Prove for all lengths that a list other than the five leads to a list other than the five. The number of times the head
  crosses a cell during one visit stayed below 100 in every test, so a pair of finite automata is not ruled out.
- Prove the 12-visit period in Lean in a compact form, as a composition of the shift rules, instead of one
  `bbtools.cycles` proof of about 1 MB.

## Files

- `lean/Pairs.lean`: the six short rules and the theorem on the middle of the tape. `c/short_rules.cpp`: the rules as a program, checked against the machine,
  and one visit from every list up to a given length (faster than `c/lists.cpp`).
- `c/double_zeros.cpp`: counts of the double zeros that a halt away from the left end needs.
- `c/calls.cpp`: the game on run lengths, checked against the machine; calls from a double zero for all or random right halves.
- `c/lists.cpp`: one visit from every list up to a given length. `c/closed_set.cpp`: random test of the smaller set. `c/phases.cpp`: the run phase by phase.
- `c/fives.cpp`: one visit from `5^n X` for several n (section "Behind many fives").
- `lean/Eleven.lean`: two fives into one eleven, for every tape on both sides.
- `lean/Rules.lean`: the seven shift rules, generated by `py/gen_rules.py` (`bbtools.symtm`).
- `py/eleven_rule.py`: exact check of the rule that turns two fives into one eleven.
- `c/tok.c`: prints the tape at events (here: state C at the left end). `py/blocks.py` turns that output into lists
  of block lengths.

## Status

Open. Lean: `step_none_iff`, no halt in 10,000 steps by the kernel and in 10^7 by `native_decide` (`lean/Blank.lean`),
the shift rules (`lean/Rules.lean`, kernel), and the short rules with the theorem that the middle of the tape
never halts (`lean/Pairs.lean`, kernel). C (`tools/c/triage.c`): no halt in 10^9 steps.

## Pages

- [`pages/holdouts/1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/explainer.html`](../../pages/holdouts/1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/explainer.html)
- [`pages/holdouts/1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/proof-status.html`](../../pages/holdouts/1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/lean/check.sh
PYTHONPATH=tools/py python3 holdouts/1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/py/gen_rules.py
g++ -O2 -o fives holdouts/1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/c/fives.cpp && ./fives 200000 20 1
gcc -O2 -o tok holdouts/1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/c/tok.c && ./tok 1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA 300000000 at C L '' 100000000 | python3 holdouts/1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/py/blocks.py
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB`](../1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB/README.md): rename A→B, B→C, C→A, D→D, E→E, F→F; it is this table started in state C

<!-- end of related machines -->

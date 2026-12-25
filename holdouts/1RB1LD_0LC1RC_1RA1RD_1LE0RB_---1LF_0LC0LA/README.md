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
- Work out the phase change exactly: how the tail and the residue of b mod 3 give the next tail and the next b. Prove
  it with symtm, at least for the tails seen so far, and iterate the map.
- Prove the 12-visit period in Lean in a compact form, as a composition of the shift rules, instead of one
  `bbtools.cycles` proof of about 1 MB.

## Files

- `lean/Rules.lean`: the seven shift rules, generated by `py/gen_rules.py` (`bbtools.symtm`).
- `c/tok.c`: prints the tape at events (here: state C at the left end). `py/blocks.py` turns that output into lists
  of block lengths.

## Status

Open. Lean: `step_none_iff`, no halt in 10,000 steps by the kernel and in 10^7 by `native_decide` (`lean/Blank.lean`),
and the shift rules (`lean/Rules.lean`, kernel). C (`tools/c/triage.c`): no halt in 10^9 steps.

## Pages

- [`pages/holdouts/1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/explainer.html`](../../pages/holdouts/1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/explainer.html)
- [`pages/holdouts/1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/proof-status.html`](../../pages/holdouts/1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/lean/check.sh
PYTHONPATH=tools/py python3 holdouts/1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/py/gen_rules.py
gcc -O2 -o tok holdouts/1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/c/tok.c && ./tok 1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA 300000000 at C L '' 100000000 | python3 holdouts/1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/py/blocks.py
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB`](../1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB/README.md): rename A→B, B→C, C→A, D→D, E→E, F→F; it is this table started in state C

<!-- end of related machines -->

# 1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA

bbchallenge id 179721. One of the six-state holdouts whose halting from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LD |
| B | 0RC | 1RC |
| C | 1RD | 0RE |
| D | 0LA | 0LF |
| E | 0RF | --- |
| F | 1RA | 1LA |

## What it does

Almost all of the tape is the word `110` repeated. The head is a **bouncer** with a **front**: the front starts at
the right end of the tape and walks left through the block of `110` units; on every sweep the head runs from the
front to the right end and back (right in a zigzag of states A B C E F, 13 steps per 3 cells; left fast, A D F
turning `111` into `101`). At the front it eats the last units of the untouched block and leaves a block of ones.

There are two kinds of phase and the run alternates them strictly:

- **growth**: two sweeps eat four units and leave 18 ones, and each sweep adds 3 cells at the right end;
- **stall**: two sweeps eat four units and leave 12 ones; the right end does not move.

The rules, proved in Lean for all values (`L` is anything left of the units, `j` counts triples of ones):

```
growth:  L (110)^(n+4) (111)^j 11 001 A> 0^inf    ->  L (110)^n (111)^(j+6) 11 001 A> 0^inf     in 32j+186 steps
stall:   L (110)^(n+4) (111)^j 11 0111 D> 0^inf   ->  L (110)^n (111)^(j+4) 11 0111 D> 0^inf    in 32j+124 steps
```

When the front reaches the left end it runs into the **zone**: fewer than 50 cells holding phase defects (walls
like `1110`, runs of ones). The head rewrites the zone, a left pass turns the ones back into `110` units, and the
next phase starts at the right end. A growth phase turns k units into about 1.5k; a stall phase keeps the length.
So each round (growth + stall) multiplies the length by about 3/2, minus a few cells taken by the zone, and costs a
number of steps proportional to the square of the length. That is the triage shape: the right side grows like the
square root of the step count, the zone (which creeps left by one or two cells a round) like its logarithm.

Lengths at the stall-phase starts (direct simulation): 252, 372, 546, 817, 1221, 1824, 2731, 4087, 6114, 9162, 13727,
20592, 30881, 46319, 69474, 104203.

## Does it halt?

The machine stops only in E reading 1: the right-moving zigzag comes out of C on a 1 and finds a second 1 where the
3-periodic tape has its 0. Inside the body that cannot happen (the phase rules above cover it), so a halt can only
come from the zone. The zone's successor depends on how the front arrives, i.e. on the residue of the length: the
same zone word (`1110 (110)^5 1110`) has led to different successors at lengths 371 and 69,473. It is a
Collatz-like problem; its map is computed in "Whole rounds in one step" below. **Open.**

## Closed-set attempt (13 November 2026)

Same method as for id 31480 (big count free, remainders only, finite set of nodes). **It does not close, and no
halting class was found.**

- Checkpoint: the start of a growth phase, `0^inf Z (110)^n 01 A> 0^inf`, Z the zone. `c/round.c` runs one round
  (growth + stall) from such a tape.
- The next zone and the next length depend on (Z, n mod 8), and `n' = (3n + k)/2` with k between -28 and 23 in the
  cases seen (checked for n = 240..287 on the first zones).
- With every residue allowed the zones are unbounded: a zone is walls (`1110`, runs of ones) around inner segments
  `(110)^k`, and a round rescales the inner segments too (k = 8 becomes 11, 15, 16 or 22 for n even, and is absorbed
  into the body for n odd). `py/zones_bfs.py`: 1,513 zones x 8 residues without a halt and without closing; with
  inner segments of 4 or more units replaced by a wildcard, 3,900 templates and 14,500 unexplored when stopped.
- So the real run keeps its zone under 50 cells only because of the particular residues it meets; the map on
  (zone, n mod 8) with n -> 3n/2 is a Collatz-like problem on a growing structure. The n-gram and run-length
  pushdown closures of `../1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB/c/pds.cpp` report false halts at every size tried.

## A rule modulo 3 at the right end, and why it is not enough (25 December 2026)

Look at the tape each time the head arrives at the blank right end. Write it from its first 1 as runs of ones separated by single 0s
(`00` is a run of length 0). Call such a word **good** if

- the first run, and every run right after an empty run, has a length divisible by 3 and is not empty;
- every other run has length 0 or 2 mod 3 (so never 1 mod 3);
- the last run is not empty, and the word ends with the 0 after it.

**In the real run** every arrival from step 100 to step 10^8 is `w 01 A>` or `w 11 C>` with w good (in 1 out of about 40,000 trips from other
good tapes the last run is an empty one followed by `111`).

**It looks closed for short tapes.** `c/good_words.cpp` starts from every good w of up to 46 cells, in the forms `w 01 A>`, `w 11 C>` and
`w 111 C>`: 25,223,775 tapes. None halts before the next arrival at the right end, and all but 598 arrive in one of the three forms.

**But good tapes can halt.** Of 12,000,000 random good words (up to 23 runs with lengths up to 14; seeds 2, 3 and 4), 63 halt within six trips, about
one in 190,000. The shortest one found has 90 cells, runs 3 2 11 2 2 2 5 14 2 9 11 2 6 5, and halts after 3,317 steps. So no proof can rest on this property
alone: any closed set that contains all good tapes contains halting ones. A proof needs a further property of the tapes that the real run makes. That
run has long stretches of runs of length 2 and only a few others near the left end, so it may never meet a bad mixture, but nothing here shows that.

## Whole rounds in one step (27 December 2026)

Write the zone as runs of ones separated by single 0s ("blocks"; the last block includes the first two ones of the body). The next zone and the
next length depend only on the zone and on n mod 8. `c/round_map.cpp` computes one round from a small tape with the same remainders and extends the
result linearly to the real n and to long blocks or long repeats inside the zone; a further simulation has to agree before the result is used.
The extension is checked, not proved.

- **Checks.** The zones and lengths of all 17 rounds of a direct run from blank tape agree (n = 35, 50, 78, 113, 179, 266, 399, 602, ... 23150;
  step 6,432,103,180 at the last), and so do 3,491 further rounds simulated in full (`check 1 45`), 74 of them with a long block in the zone.
- **Real run.** 3,082,551 rounds in 540 seconds without a halt; n has 1,803,182 binary digits, which is about 10^1,085,600 steps (a run to length n
  takes about 12 n^2 steps). Remainders modulo 8 were always enough.
- **Random rounds** (corrected, see "The next length is fixed modulo 4"). n mod 4 is taken from the round before and the rest of n is random:
  12,111,786 rounds (seeds 11, 12, 13, 200 seconds each) met no halt. The zone keeps returning to short shapes: 47% of the rounds have at most three blocks
  other than `11`. Each extra block makes a zone about two times rarer; the most seen is 24. (An earlier version drew n mod 8 freely, 23,303,853 rounds
  without a halt, and gave a factor of four to five; that was too optimistic about how rare varied zones are.)
- **Aimed search.** `c/zone_search.cpp` expands zones that can really be reached with all 8 remainders, richest zones first. About 1.5 million rounds,
  up to 33 blocks other than `11`: no halt.
- **Local rules are not enough.** `c/local_rule.cpp` collects the pieces of K neighbouring blocks that occur and then searches the zones made only
  of such pieces. For K = 4 and K = 5 it finds zones that halt in the next round, for example (K = 5) blocks 12 5 11 5 11 2^15 3 2 8 5 17 2 2 6 20 12
  with n = 0 mod 8. Not every seed finds one in 90 seconds (K = 4: seed 6 of 6 and 24; K = 5: seeds 21 and 23 of 3, 8, 21, 22, 23), and the search
  depends on timing. None of these zones is known to be reachable.
- **An empty zone halts for one length in four (Lean).** `lean/PureHalt.lean`: the tape `(110)^n 01 A>` halts for every n = 4i+1 (`pure_halts`). In
  the first 300,000 rounds of the run the first block of the zone is always a multiple of 3, so the zone is never empty there.

So halting zones exist, and the question is whether the run can reach one. If it can, the returning zone makes a halt very likely in the end; if it
cannot, the reason must be a property of the whole zone and not of a few neighbouring blocks.

## The zone is a stack (27 December 2026)

A round rewrites only the right end of the zone: it takes some blocks off that end and puts others on. The blocks further left are not read. So the
zone is a stack, and all zones the machine can reach can be followed at once as a pushdown system. `c/zone_stack.cpp` does this. Its only limit is D,
the number of zone cells one round may read.

**The next length is fixed modulo 4.** A round gives n' = (3n + k)/2, where k depends on the zone and on n mod 8. If n grows by 8, n' grows by 12, so
n' mod 4 is already fixed and only one bit of n' mod 8 is new. The first version of the program let n mod 8 be free in every round. That allows more than
the machine can do, so its result (complete for D = 125, 6,752,477 rounds, no halt) still holds, but most of its zones are not reachable. The program now
carries n mod 4 along:

| D | nodes | rounds tried | halts | time, 4 cores |
|---|---|---|---|---|
| 60 | 3,896 | 5,516 | 0 | 1 s |
| 85 | 19,008 | 28,987 | 0 | 5 s |
| 115 | 73,979 | 117,516 | 0 | 27 s |
| 160 | 283,137 | 443,993 | 0 | 140 s |
| 220 | 1,027,516 | 1,549,337 | 0 | 671 s |

Every search in the table ran to its end. So the machine cannot halt before some round reads more than 220 cells of its zone, whatever the free bits are and
however long the zone is. This rests on a program: each round is simulated on a body of 16 units or more, and longer bodies are taken to act the
same. With 40 units more, the first version gave the same automaton for D = 60.

- **Check on the real run.** Of its first 3,000 zones (with n mod 4), 2,996 are in the automaton for D = 220. The other 4 need a longer read earlier on.
- **A false alarm.** With n mod 8 free, a deeper search found a chain of 18 rounds from the zone 3 to a halt (3 11 2^12 5 3 2^15 3 8 3, n = 1 mod 8). Every round
  of it is right on its own, but no length n gives the remainders it needs, one after the other. This is how the missing condition was noticed.
- **Deeper on risky endings.** `./zone_stack 130 1700 4 out risky_endings.txt` (list in `c/`) goes on past D = 130 with those endings first that lead to endings which often
  halt behind random left parts (15 such endings of about 42 cells). 6,661,949 simulated rounds, reads up to about 310 cells, no halt; not complete.
- **Check of the first version.** Its automaton for D = 60 contains all 2,488 zones that a direct search finds up to 45 cells.
- **Short halting zones.** No zone up to 41 cells without an empty block, whose first block is a multiple of 3, whose other blocks are 0 or 2 mod 3
  and whose last is at least 3, halts in the next round, reachable or not.
- **Not a proof for all D.** The list keeps growing with D, by a factor of about 1.2 to 1.3 for every 10 cells between 160 and 220. Different endings of 42
  cells: 632 (D = 60), 1,535 (85), 2,384 (115), 2,900 (160), 3,458 (220). So there is no finite list of cases yet, and a halt that needs a longer read is not
  excluded.

## Halting zones against reachable zones (27 December 2026)

`c/halting_zones.cpp` walks at random among zones whose next round halts. From eight starting zones it collected 146,064 different ones, and it marks how
much of each the automaton of `c/zone_stack.cpp` can build, read from the right end. No zone that halts is known to be reachable. The numbers here were
found with n mod 8 free, except where it says "true rule".

- **Short halting zones.** The shortest found has 68 cells: blocks 3 8 3 11 2 2 12 2 2 6 2 3, n = 6 mod 8. (Up to 41 cells there is none, see above; in
  between is not searched completely.)
- **Longer reads, mostly 2s.** Halting zones contain long runs of 2s, so an earlier version of `c/zone_stack.cpp` also had a mode that counts a 2 as 1 and
  a block x as 4 + x/6 and allows weight 55. It is complete: 553,653 nodes, 3,500,765 rounds, reads up to about 260 cells, no halt (25 rounds were given up at the
  program's size limits).
- **Near misses.** For 18 2 8 2^13 3 2^5 3 2 2 11 3 (n = 1 mod 8, halts) the machine can build everything but the first two blocks. For 24 collected
  zones only a longer run of 2s is missing, for example a run of 28 in front of 3 2^6 5 3 2 2 2 3, where the automaton for D = 125 has runs up to 15.
- **Near misses, true rule** (D = 220). Of the 146,064 zones, 3 lack only 2s, for example 28 of them in front of 3 2^6 5 3 2 2 2 3 (n = 5 mod 8); 156 lack one other
  block, for example 2^13 8 in front of 3 3 2^5 3 2 2 11 3 (n = 1 mod 8). The ending of 122 cells in the next point can still be built.
- **No rule about short endings.** The machine can build endings of 93 and 122 cells that halt behind other left parts. The ending
  3 2^5 3 2 2 11 3 is reachable, and 276 of 7,040 tested left parts in front of it halt; none of those reachable up to 139 cells does. So a proof that the
  machine never halts cannot look at the last 122 cells only.
- **Long runs of 2s are harmless where they were seen.** The machine builds runs of 14 or more 2s in front of 812 endings of up to 60 cells.
  With random blocks to the left and runs of 8 to 57, about 260,000 test rounds met no halt.
- **Bias modulo 4.** In front of 3 2 2 11 3 the run of 2s after a block 8 has length 5, 9, 17, 29 (1 mod 4, or 0), while the halting zones of that family need
  2 mod 4. For other blocks there are exceptions, so this is a strong tendency and not a rule.

## How likely is a halt? (27 December 2026)

If the new bit of n mod 8 in each round is taken as a fair coin, a halt has some chance h per round, and h could be 0. Two estimates:

- **Weighted copies.** `c/halt_rate.cpp` follows 2,400 zones at once, each with a weight, and keeps equally many for every number of blocks other than 2, so
  rare, varied zones get as much work as common ones. Four runs of 27 minutes made 12,340,800 rounds, about 397,000 for each number of such blocks up to 29.
  No halt. The shares agree between the runs: 0.2% of the rounds have 13 or more such blocks, 4 in 10^7 have 25.
- **How often a round reads far.** By the search above only a round that reads more than 220 cells can halt. That is about 4 rounds in 1,000 (0.15% read
  300 or more; four runs of 75 s, which differ by a factor of up to 2).

So h is below about 2.5·10^-7 (95%, from the 12,111,786 plain random rounds), and no halt has been seen from which to tell more. If h has any value
above 0, the machine halts with probability 1 in this model, typically after millions of rounds, which is more than 10^1,000,000 steps. If no reachable
zone halts, it never does. The estimate does not favour either.

## The stack search in Lean (27 December 2026)

`lean/Round.lean` has a simulator for one whole round in which every move is proved: `round_ok` gives the round for all n = 168 + r + 8x at once and for any
tape to the left of the blocks that were read. It uses the growth and stall phases of `lean/Phase.lean`. So the point left open above, whether long bodies
act like the short ones simulated, is settled for every round it computes.

`lean/Stack.lean` proves the search: if `check D A = some cuts`, then for every zone the automaton `A` accepts the next round ends in an accepted zone
again, unless the zone's right end is one of the words in the finite list `cuts`, all longer than D cells (`check_sound`). `build D` finds the automaton
and needs no proof. The automata have the same size as those of `c/zone_stack.cpp`, for example 73,979 nodes for D = 115.

- `halts_beyond_160` (`lean/Stack160.lean`): if the machine halts from blank tape, some round starts on a zone whose right end is one of the words
  `cuts 160`, each longer than 160 cells. It is made of exactly the endings on which a round was still reading at that bound.
- `long_200000` (`lean/RealRunLong.lean`): 200,000 rounds of the real run with the same proved round, so no halt in the first 2^116900 steps, more than
  10^35,190. The largest zones met there have more than 690 cells.

Both evaluations use `native_decide`, so they trust Lean's compiler (`lean/check_big.sh`, about 8 and 2 minutes). `lean/check.sh` has D = 30 and 200 rounds.

## A learned rule does not close (27 December 2026)

A finite rule (DFA) that accepts every reachable zone, rejects every zone that halts next and is kept by every round would be a proof. `c/learn_rule.cpp`
looks for one: it merges the states of a tree of examples (5,000 zones the machine builds, 4,000 zones that halt), draws 2,000 random zones the rule
accepts, and rejects from then on those that lead to a halt within 6 rounds, or whose next zone the rule does not accept while the automaton for D = 160
cannot build them. Then it learns again.

- **Halting zones are easy to tell apart at first.** 14 states (reading from the left) or 23 (from the right) separate the examples and accept more than 99% of
  1,250 built zones that were not used for learning.
- **The rule does not settle.** After 41 and 46 repetitions the rule had 80 and 51 states, a third to a half of the rounds still left it (between 13% and
  74% over the run), and 2 to 29% of the drawn zones still led to a halt.
- Counting zones with no known halt as allowed instead made the rule grow faster: 160 states after 7 and 10 repetitions.

So there is no sign of a small rule of this kind. This is a trial by sampling, not a proof that none exists.

## Long runs of 2s counted cheaply, and short pieces (27 December 2026)

Halting zones often contain long runs of 2s, which cost 3 cells each in the search with a bound on cells. Built with `-DCHEAP_RUNS`, `c/zone_stack.cpp` bounds
a cost instead: 3 to 8 for a block, 2m for a run of m <= 4 blocks 2, 8 + 4 log2(m/4) for a longer run. This reaches rounds that read up to about 1,100 cells.

| bound on the cost | nodes | rounds tried | halts | strings over 1,100 cells, set aside | time, 4 cores |
|---|---|---|---|---|---|
| 40 | 13,723 | 18,935 | 0 | 0 | 9 s |
| 46 | 33,826 | 47,041 | 0 | 5 | 56 s |
| 52 | 78,130 | 107,808 | 0 | 9 | 168 s |
| 62 | 223,783 | 318,791 | 0 | 226 | 800 s |

Of the 146,064 collected halting zones, 33,294 have a cost of at most 62. The search meets none of them, so apart from what lies behind the 226
strings set aside they are not reachable with rounds of at most this cost.

**Short pieces do not exclude a halt.** `c/pieces.cpp` writes a zone as tokens (a block other than 2 with the number of 2s next to it, exact below 8, then only
its remainder modulo 4) and collects all pieces of K tokens that occur: first from random runs, then from zones that rounds make out of zones built of
collected pieces. In runs of 4 minutes the collection kept growing for K = 4, 5 and 6 (about 230,000 to 360,000 pieces, 21 to 44% of the last results brought a new
one). For K = 4 and 5 some zones built of such pieces halt, for example 3 3 8 2^29 3 2^6 5 3 2 2 2 3 (n = 1 mod 4; found with K = 5 and remainders modulo 8).
For K = 6 none of about 530,000 sampled zones did. So a rule needs pieces of 6 tokens or more, and there is no sign that the collection ends.

## Many rounds at once (27 December 2026)

A round fixes n mod 4 for the next one. So with n = 4m + c a round reads only the last binary digit b of m = 2q + b, and m becomes 3q + a, where a, the new c
and the change of the zone depend on b, c and the last blocks of the zone. The last K digits of m then decide the next K rounds, and K rounds are computed as K/2
rounds twice, with products of long numbers. Each kind of round is simulated once, on a short body, and kept in a table that is a tree over the blocks read.

- **Real run (`c/many_rounds.cpp`).** 603,979,400 rounds in 2.6 hours **without a halt**; m has 353,305,306 binary digits, about 10^212,700,000 steps. (Before: 3,082,551 rounds.) The run agrees
  with the 17 rounds of the direct run from blank tape, and with a run of 400 rounds made one by one.
- The table does not close: 296,742 different kinds of round so far, and new ones still come. The longest stretch of zone read in one round has 111,070 cells.
- **Lean (`lean/Far.lean`, `lean/FarRun.lean`).** The same with a proof for every table entry (`Entry.ok`, by the proved round of `lean/Round.lean`); the jumps are those of
  `tools/lean/TM/MixedWalk.lean`. 37.7 million rounds: **no halt in the first 10^13,280,000 steps** (`no_halt_far`, `native_decide`, 27 minutes, `lean/check_far.sh`). Before: 10^35,190.

If the new digit behaves like a fair coin, a halt is rarer than about 1 in 117 million rounds of this run (95%; at a fixed number of rounds). That says nothing about whether a halting zone can be reached at all.

## For later

Stopped at: the round map is computed and each round used in the search is proved, but no reachable halting zone is known. Next steps:

1. Look for a property that every string readable from the right end has and every halting one lacks. Finite rules on blocks were tried (above) and do not
   settle; inner runs of 2s are scaled by about 3/2 in a round, so a rule may have to follow their lengths.
2. Raise D in Lean to 220, the bound the C++ search reached (about four times the work of 160).
3. Classes of blocks (runs of 2s of any length, long blocks modulo 3m) in the proved round, so that a finite list could close.

## Status

Open. Lean, `native_decide`: `lean/Stack160.lean` (no halt before a round starts on one of finitely many zone endings longer than 160 cells),
`lean/FarRun.lean` (no halt in the first 10^13,280,000 steps). Lean, kernel only: `lean/Rules.lean` (`growth_two_sweeps`, `stall_two_sweeps`, generated by `py/gen_rules.py`),
`lean/Phase.lean` (`growth_phase`, `stall_phase`: any number of sweeps, by induction). `lean/PureHalt.lean`: an empty
zone halts for n = 1 mod 4. `lean/Blank.lean`: the halting configurations (`step_none_iff`), no halt in 10,000 steps by the kernel, in 10,000,000 by `native_decide`. C
(`tools/c/triage.c`): no halt in 10^9 steps; `c/phases.c`: no halt in 1.5·10^10 steps (32 phases). `py/fastsim.py`
(macro simulator with unproved linear-cycle jumps): no halt to about 6·10^15 steps, length 7·10^7. `c/round_map.cpp`: no
halt in 3,082,551 rounds; `c/many_rounds.cpp`: none in 603,979,400 rounds, about 10^212,700,000 steps. `c/zone_stack.cpp`: no halt before a round reads more than 220 cells of the zone.

## Pages

- [`pages/holdouts/1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA/explainer.html`](../../pages/holdouts/1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA/explainer.html)
- [`pages/holdouts/1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA/proof-status.html`](../../pages/holdouts/1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA/proof-status.html)

## Check

```sh
g++ -O2 -o round_map holdouts/1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA/c/round_map.cpp -lgmpxx -lgmp && ./round_map check 1 45 && ./round_map real 60 "6 3" 35   # needs libgmp-dev
g++ -O2 -std=c++17 -o good_words holdouts/1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA/c/good_words.cpp && ./good_words all 40 && ./good_words random 2 4000000 6   # about 90 s
. /etc/profile.d/lean.sh && holdouts/1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA/lean/check.sh
holdouts/1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA/lean/check_far.sh   # 10^13,280,000 steps, compiled code, 27 minutes
g++ -O2 -std=c++17 -o many_rounds holdouts/1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA/c/many_rounds.cpp -lgmpxx -lgmp && ./many_rounds 12   # 2.4 million rounds; 18 takes an hour; needs libgmp-dev
PYTHONPATH=tools/py python3 holdouts/1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA/py/gen_rules.py   # regenerates lean/Rules.lean
```

## A long run by Lean's kernel alone (27 December 2026)

No halt in the first 10^54 steps (`long_run`, `lean/LongKernel.lean`, kernel). `tools/py/ruletable/ruletable.py` finds a table of
475 rules, each rewriting a stretch of tape around the head (words and runs with open counts), whatever lies beyond it.
The kernel checks every rule against the machine and then runs the table for 4,096 uses of rules from the blank tape
(`tools/lean/TM/RuleTable.lean`). There are longer runs with compiled code (`native_decide`); this one trusts only the kernel.
